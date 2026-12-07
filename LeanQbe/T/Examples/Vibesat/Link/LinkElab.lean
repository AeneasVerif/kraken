/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Link.Common
public import LeanQbe.T.Examples.Vibesat.Link.TailInl
public meta import Lean

/-!
# Arch-Parametric Linked Certificate Elaborator for `Vibesat` (`Vibesat.Link.LinkElab`)

Defines `def_vibesat_link_cert` to generate the per-ISA `Vibesat.Link.{Amd64,Arm64}` linked
certificates, kernel `Eq.refl` bounds/link checks, and Kraken UNSAT soundness theorems without
duplicating ~390 lines across `Amd64.lean` and `Arm64.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Link.LinkElab

open Lean Elab Command Meta

private meta def parseKvs (ks : TSyntaxArray `ident) (vs : TSyntaxArray `term) :
    CommandElabM (Array (Name × Term)) := do
  let allowed : List Name :=
    [`isaTag, `thmTag, `target, `layout, `legalTarget, `labelClean, `kissatAbi,
     `allSegChunks, `tail0, `tail1, `tail2, `tail3, `guestBound, `solveBytesBound]
  let mut out : Array (Name × Term) := #[]
  for kStx in ks, v in vs do
    let k := kStx.getId
    if !allowed.contains k then
      throwErrorAt kStx "def_vibesat_link_cert: unknown option '{k}'"
    if out.any (·.1 == k) then
      throwErrorAt kStx "def_vibesat_link_cert: duplicate option '{k}'"
    out := out.push (k, v)
  return out

private meta def reqTerm (kvs : Array (Name × Term)) (k : Name) : CommandElabM Term := do
  let some (_, v) := kvs.find? (·.1 == k)
    | throwError "def_vibesat_link_cert: missing required option '{k}'"
  return v

private meta def reqIdent (kvs : Array (Name × Term)) (k : Name) : CommandElabM Ident := do
  let t ← reqTerm kvs k
  if t.raw.isIdent then return ⟨t.raw⟩
  throwErrorAt t "def_vibesat_link_cert: '{k}' must be an identifier"

private meta def addKernelEqRefl (thmName : Name) (lhsId : Ident) (rhsExpr : _root_.Lean.Expr) :
    CommandElabM Unit := do
  let lhsName ← liftCoreM <| Lean.resolveGlobalConstNoOverload lhsId
  let ty ← liftCoreM <| Meta.MetaM.run' <| Meta.mkEq (mkConst lhsName) rhsExpr
  let pf ← liftCoreM <| Meta.MetaM.run' <| Meta.mkEqRefl rhsExpr
  liftCoreM <| Lean.addDecl (.thmDecl {
    name := thmName, levelParams := [], type := ty, value := pf
  })

private meta def mkRwRule (t : Term) :
    CommandElabM (TSyntax ``Lean.Parser.Tactic.rwRule) :=
  `(Lean.Parser.Tactic.rwRule| $t:term)

private meta def elabAll (cmds : Array (TSyntax `command)) : CommandElabM Unit := do
  for c in cmds do elabCommand c

private meta def mkPreLinkCmds
    (target layout lt : Term) (allSegs tail0 tail1 tail2 tail3 guestBound : Term)
    (guestBoundId hostExtId leafSegsId tailSegsId segsId chunksId leafFnsId linkBoolId : Ident) :
    CommandElabM (Array (TSyntax `command)) :=
  return #[
    ← `(command| @[expose] public def $guestBoundId : Nat := $guestBound),
    ← `(command| @[expose] public def $hostExtId : List (LeanQbe.T.SigEntry × Nat) :=
      [(LeanQbe.T.Examples.Vibesat.Link.Common.vibesatWasmExtSig, $guestBoundId)]),
    ← `(command| @[expose] public noncomputable def $leafSegsId :
        List (LeanQbe.T.SegChunks $target $lt [] 0 2048) := ($allSegs).dropLast),
    ← `(command| @[expose] public noncomputable def $tailSegsId :
        List (LeanQbe.T.SegChunks $target $lt [] 0 2048) := [$tail0, $tail1, $tail2, $tail3]),
    ← `(command| @[expose] public noncomputable def $segsId :
        List (LeanQbe.T.SegChunks $target $lt [] 0 2048) := $leafSegsId ++ $tailSegsId),
    ← `(command| @[expose] public noncomputable def $chunksId :
        List (LeanQbe.T.CompiledChunk $target $lt [] 0) :=
      LeanQbe.T.SegChunks.allChunks $segsId),
    ← `(command| private noncomputable def $leafFnsId : List LeanQbe.T.Fn :=
      LeanQbe.T.SegChunks.allFns $leafSegsId),
    ← `(command| private noncomputable def $linkBoolId : Bool :=
      LeanQbe.T.checkLinkList $layout $hostExtId $chunksId)
  ]

private meta def mkHostCertCmds
    (target layout lt hcl : Term)
    (hostExtId tailSegsId segsId chunksId leafFnsEqId linkBoolEqId tailFnsEqId
      fnsEqId supportsAllId linkCheckId hostCertId boundValId : Ident) :
    CommandElabM (Array (TSyntax `command)) := do
  let rwChunks ← mkRwRule chunksId
  let rwSegs ← mkRwRule segsId
  let rwFnsEq ← mkRwRule fnsEqId
  return #[
    ← `(command|
      private theorem $tailFnsEqId :
          LeanQbe.T.SegChunks.allFns $tailSegsId =
            LeanQbe.T.Examples.Vibesat.Link.Common.vibesatTailInlFns := by
        have h1 : LeanQbe.T.Examples.Vibesat.Link.TailInl.inl.fns =
            LeanQbe.T.Examples.Vibesat.Link.Common.vibesatTailInlFns := by
          rw [LeanQbe.T.Examples.Vibesat.Link.TailInl.inl.inl_eq]
          exact LeanQbe.T.Examples.Vibesat.Link.Common.inlineFnsPlan_nil_plan []
            LeanQbe.T.Examples.Vibesat.Link.TailInl.tailSrcFns
        rw [← h1, LeanQbe.T.Examples.Vibesat.Link.TailInl.inl_fns_split_eq]
        rfl),
    ← `(command|
      public theorem $fnsEqId :
          LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod.fns =
            LeanQbe.T.chunksFns $chunksId := by
        rw [LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod_fns_eq,
          ← $leafFnsEqId, ← $tailFnsEqId, $rwChunks,
          ← LeanQbe.T.SegChunks.allFns_eq_chunksFns, $rwSegs,
          LeanQbe.T.SegChunks.allFns_append]
        rfl),
    ← `(command|
      public theorem $supportsAllId :
          ∀ f ∈ LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod.fns,
            LeanQbe.T.Func.supportsSource $lt f.earlyOpt.body = true := by
        intro f hf
        rw [$rwFnsEq, $rwChunks, ← LeanQbe.T.SegChunks.allFns_eq_chunksFns] at hf
        exact LeanQbe.T.SegChunks.supportsAll_allFns $segsId f hf),
    ← `(command|
      public theorem $linkCheckId :
          LeanQbe.T.checkLinkList $layout $hostExtId $chunksId = true := $linkBoolEqId),
    ← `(command|
      @[expose] public noncomputable def $hostCertId :
          LeanQbe.T.LinkedCert $target $layout $lt $hcl
            LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod $hostExtId [] 0 2048 :=
        { chunks := $chunksId
          linkCheck := $linkCheckId
          fns_eq := $fnsEqId
          supportsAll := $supportsAllId
          maxBound_le := LeanQbe.T.SegChunks.maxBound_allChunks $segsId }),
    ← `(command|
      private noncomputable def $boundValId : Nat :=
        ($hostCertId).bound "vibesat_solve_bytes")
  ]

private meta def mkHostSpecCmds
    (target kissatAbi solveBytesBound : Term)
    (guestBoundId hostCertId boundValEqId boundId boundLeId hostFnSpecId : Ident) :
    CommandElabM (Array (TSyntax `command)) :=
  return #[
    ← `(command|
      public theorem $boundId :
          ($hostCertId).bound "vibesat_solve_bytes" = $solveBytesBound := $boundValEqId),
    ← `(command|
      public theorem $boundLeId :
          ($hostCertId).bound "vibesat_solve_bytes" ≤ ($kissatAbi).maxStack := by
        have hge := ($kissatAbi).maxStack_ge
        have hbd := $boundId
        omega),
    ← `(command|
      public theorem $hostFnSpecId
          (h : ($target).mach.Host) (k_h : Nat)
          (hc_h : ($hostCertId).code.IsInfixAt (($target).mach.prog h) k_h)
          (hu : ($target).LabelsUnique h)
          (hguest : ($target).FnSpec h "vibesat_wasm_xorgauss"
            LeanQbe.T.Examples.Vibesat.Spec.vibesatWasmExternSpec $guestBoundId 0) :
          ($target).Defined h "vibesat_solve_bytes" ∧
            ($target).FnSpec h "vibesat_solve_bytes"
              (LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
                [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64]
                [LeanQbe.T.i64])
              (($hostCertId).bound "vibesat_solve_bytes") 0 :=
        LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_hostCert_solve_bytes_fnSpec
          $hostCertId h k_h hc_h hu rfl rfl hguest)
  ]

private meta def mkSccSpecCmds
    (target layout lt hcl : Term)
    (guestBoundId hostCertId sccFnSpecId certSccFnSpecId linkedFnSpecId closedFnSpecId : Ident) :
    CommandElabM (Array (TSyntax `command)) :=
  return #[
    ← `(command|
      public theorem $sccFnSpecId
          {cfg : LeanQbe.T.Wasm.WNormConfig} {bs : ByteArray}
          {wm : LeanQbe.T.Wasm.WModule} {qm : LeanQbe.T.Module}
          (hdec : LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
          (haux : wm.auxBytes = 0)
          {wf : LeanQbe.T.Wasm.WFunc} (hwf : wf ∈ wm.funcs)
          (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
          (hty : wm.types[wf.typeIdx]?.getD {} =
            { params := [LeanQbe.T.Wasm.WValTy.i32, LeanQbe.T.Wasm.WValTy.i32,
                LeanQbe.T.Wasm.WValTy.i32],
              results := [LeanQbe.T.Wasm.WValTy.i32] })
          (guestChunks : List (LeanQbe.T.Chunk $target $lt [] 0))
          (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = LeanQbe.T.Chunk.acyc cc)
          (hsub : ∀ f ∈ LeanQbe.T.sccChunksFns guestChunks, f ∈ qm.fns)
          (hext : LeanQbe.T.checkSccChunksExt [] guestChunks = true)
          (hcalls : LeanQbe.T.checkChunksCalls [] [] guestChunks = true)
          (hnd : ((LeanQbe.T.sccChunksFns guestChunks).map LeanQbe.T.Fn.name).Nodup)
          {cEntry : LeanQbe.T.Chunk $target $lt [] 0} (hcEntry : cEntry ∈ guestChunks)
          (hfEntry : LeanQbe.T.Wasm.lowerFn wm wf ∈ cEntry.fns)
          (hble : cEntry.bound "vibesat_wasm_xorgauss" ≤ $guestBoundId)
          (h : ($target).mach.Host) (k_g k_h : Nat)
          (hc_g : (LeanQbe.T.sccChunksCode guestChunks).IsInfixAt (($target).mach.prog h) k_g)
          (hc_h : ($hostCertId).code.IsInfixAt (($target).mach.prog h) k_h)
          (hu : ($target).LabelsUnique h) :
          ($target).Defined h "vibesat_solve_bytes" ∧
            ($target).FnSpec h "vibesat_solve_bytes"
              (LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
                [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64]
                [LeanQbe.T.i64])
              (($hostCertId).bound "vibesat_solve_bytes") 0 :=
        LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_linked_scc_chunks_fnSpec
          hdec haux hwf hnm hmem hty guestChunks hacyc hsub hext hcalls hnd
          hcEntry hfEntry hble (by decide) $hostCertId h k_g k_h hc_g hc_h hu rfl rfl),
    ← `(command|
      public theorem $certSccFnSpecId
          {maxBG : Nat} {cfg : LeanQbe.T.Wasm.WNormConfig} {bs : ByteArray}
          {wm : LeanQbe.T.Wasm.WModule} {qm topoMod : LeanQbe.T.Module}
          (hdec : LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
          (haux : wm.auxBytes = 0)
          (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
          {wf : LeanQbe.T.Wasm.WFunc} (hwf : wf ∈ wm.funcs)
          (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
          (hty : wm.types[wf.typeIdx]?.getD {} =
            { params := [LeanQbe.T.Wasm.WValTy.i32, LeanQbe.T.Wasm.WValTy.i32,
                LeanQbe.T.Wasm.WValTy.i32],
              results := [LeanQbe.T.Wasm.WValTy.i32] })
          (hfEntry : LeanQbe.T.Wasm.lowerFn wm wf ∈ topoMod.fns)
          (guestCert : LeanQbe.T.LinkedCertScc $target $layout $lt $hcl topoMod [] [] 0
            maxBG [])
          (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = LeanQbe.T.Chunk.acyc cc)
          (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ $guestBoundId)
          (h : ($target).mach.Host) (k_g k_h : Nat)
          (hc_g : guestCert.code.IsInfixAt (($target).mach.prog h) k_g)
          (hc_h : ($hostCertId).code.IsInfixAt (($target).mach.prog h) k_h)
          (hu : ($target).LabelsUnique h) :
          ($target).Defined h "vibesat_solve_bytes" ∧
            ($target).FnSpec h "vibesat_solve_bytes"
              (LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
                [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64]
                [LeanQbe.T.i64])
              (($hostCertId).bound "vibesat_solve_bytes") 0 :=
        LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_linked_certScc_fnSpec
          hdec haux hsub hwf hnm hmem hty hfEntry guestCert hacyc hble
          (by decide) $hostCertId h k_g k_h hc_g hc_h hu rfl rfl),
    ← `(command|
      public theorem $linkedFnSpecId
          {maxBG : Nat} {cfg : LeanQbe.T.Wasm.WNormConfig} {bs : ByteArray}
          {wm : LeanQbe.T.Wasm.WModule} {qm topoMod : LeanQbe.T.Module}
          (hdec : LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
          (haux : wm.auxBytes = 0)
          (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
          (hacyc : topoMod.checkAcyclic = true)
          (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
          {wf : LeanQbe.T.Wasm.WFunc} (hwf : wf ∈ wm.funcs)
          (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
          (hty : wm.types[wf.typeIdx]?.getD {} =
            { params := [LeanQbe.T.Wasm.WValTy.i32, LeanQbe.T.Wasm.WValTy.i32,
                LeanQbe.T.Wasm.WValTy.i32],
              results := [LeanQbe.T.Wasm.WValTy.i32] })
          (hfEntry : LeanQbe.T.Wasm.lowerFn wm wf ∈ topoMod.fns)
          (guestCert : LeanQbe.T.LinkedCert $target $layout $lt $hcl topoMod [] [] 0 maxBG)
          (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ $guestBoundId)
          (h : ($target).mach.Host) (k_g k_h : Nat)
          (hc_g : guestCert.code.IsInfixAt (($target).mach.prog h) k_g)
          (hc_h : ($hostCertId).code.IsInfixAt (($target).mach.prog h) k_h)
          (hu : ($target).LabelsUnique h) :
          ($target).Defined h "vibesat_solve_bytes" ∧
            ($target).FnSpec h "vibesat_solve_bytes"
              (LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
                [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64]
                [LeanQbe.T.i64])
              (($hostCertId).bound "vibesat_solve_bytes") 0 :=
        LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_linked_fnSpec
          hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry guestCert hble
          (by decide) $hostCertId h k_g k_h hc_g hc_h hu rfl rfl),
    ← `(command|
      public theorem $closedFnSpecId
          {maxBG : Nat} {cfg : LeanQbe.T.Wasm.WNormConfig} {bs : ByteArray}
          {wm : LeanQbe.T.Wasm.WModule} {qm topoMod : LeanQbe.T.Module}
          (hdec : LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
          (haux : wm.auxBytes = 0)
          (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
          (hacyc : topoMod.checkAcyclic = true)
          (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
          {wf : LeanQbe.T.Wasm.WFunc} (hwf : wf ∈ wm.funcs)
          (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
          (hty : wm.types[wf.typeIdx]?.getD {} =
            { params := [LeanQbe.T.Wasm.WValTy.i32, LeanQbe.T.Wasm.WValTy.i32,
                LeanQbe.T.Wasm.WValTy.i32],
              results := [LeanQbe.T.Wasm.WValTy.i32] })
          (hfEntry : LeanQbe.T.Wasm.lowerFn wm wf ∈ topoMod.fns)
          (guestCert : LeanQbe.T.LinkedCert $target $layout $lt $hcl topoMod [] [] 0 maxBG)
          (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ $guestBoundId)
          (hsmall : ($layout).progSmall (guestCert.code ++ ($hostCertId).code) = true)
          (hndG : (topoMod.fns.map LeanQbe.T.Fn.name).Nodup)
          (hokG : (topoMod.fns.all fun f => LeanQbe.T.fnNameOk f.name) = true)
          (hdisj : ∀ nm ∈ topoMod.fns.map LeanQbe.T.Fn.name,
            ¬nm ∈ LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod.fns.map
              LeanQbe.T.Fn.name) :
          let h := LeanQbe.T.Examples.Vibesat.Link.Common.vibesatClosedHost
            $layout guestCert $hostCertId hsmall
          ($target).Defined h "vibesat_solve_bytes" ∧
            ($target).FnSpec h "vibesat_solve_bytes"
              (LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
                [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64]
                [LeanQbe.T.i64])
              (($hostCertId).bound "vibesat_solve_bytes") 0 :=
        LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_closed_linked_fnSpec
          $layout $hcl hdec haux hsub hacyc hext hexits hwf hnm hmem hty
          hfEntry guestCert hble (by decide) $hostCertId hsmall hndG hokG hdisj rfl rfl)
  ]

private meta def mkUnsatCmds
    (target layout lt hcl kissatAbi : Term)
    (guestBoundId hostCertId boundLeId closedFnSpecId
      solveUnsatId unsatCorrectId runUnsatId : Ident) :
    CommandElabM (Array (TSyntax `command)) := do
  let kMem := mkIdent `Mem
  let kBytes := mkIdent `LeanQbe.T.bytes
  let kRegion := mkIdent `LeanQbe.T.region
  let kEv := mkIdent `Eventually
  return #[
    ← `(command|
      public theorem $solveUnsatId
          {maxBG : Nat} {cfg : LeanQbe.T.Wasm.WNormConfig} {bs : ByteArray}
          {wm : LeanQbe.T.Wasm.WModule} {qm topoMod : LeanQbe.T.Module}
          (hdec : LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
          (haux : wm.auxBytes = 0)
          (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
          (hacyc : topoMod.checkAcyclic = true)
          (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
          {wf : LeanQbe.T.Wasm.WFunc} (hwf : wf ∈ wm.funcs)
          (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
          (hty : wm.types[wf.typeIdx]?.getD {} =
            { params := [LeanQbe.T.Wasm.WValTy.i32, LeanQbe.T.Wasm.WValTy.i32,
                LeanQbe.T.Wasm.WValTy.i32],
              results := [LeanQbe.T.Wasm.WValTy.i32] })
          (hfEntry : LeanQbe.T.Wasm.lowerFn wm wf ∈ topoMod.fns)
          (guestCert : LeanQbe.T.LinkedCert $target $layout $lt $hcl topoMod [] [] 0 maxBG)
          (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ $guestBoundId)
          (hsmall : ($layout).progSmall (guestCert.code ++ ($hostCertId).code) = true)
          (hndG : (topoMod.fns.map LeanQbe.T.Fn.name).Nodup)
          (hokG : (topoMod.fns.all fun f => LeanQbe.T.fnNameOk f.name) = true)
          (hdisj : ∀ nm ∈ topoMod.fns.map LeanQbe.T.Fn.name,
            ¬nm ∈ LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod.fns.map
              LeanQbe.T.Fn.name)
          (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
          (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
          (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
          (s : ($target).mach.MData) (ra : ($target).mach.Addr)
          (R : $kMem 64 → Prop)
          (hargs : ($kissatAbi).args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
            (BitVec.ofNat 64 wlen) fuel)
          (hsp : ($kissatAbi).stackPre s ra)
          (hmemPre : ($kBytes cnf_ptr cnfBytes ⋆ $kRegion work_ptr wlen ⋆
            ($kissatAbi).entryFrame s ra (($hostCertId).bound "vibesat_solve_bytes") ⋆ R)
            (($target).mach.mem s)) :
          let hh := LeanQbe.T.Examples.Vibesat.Link.Common.vibesatClosedHost
            $layout guestCert $hostCertId hsmall
          $kEv (($target).mach.step hh) (fun st =>
            ($target).mach.pc st = ra ∧
              (($kissatAbi).retGpr (($target).mach.data st) = 0#64 ∨
               ($kissatAbi).retGpr (($target).mach.data st) = 10#64 ∨
               ($kissatAbi).retGpr (($target).mach.data st) = 20#64) ∧
              (($kissatAbi).retGpr (($target).mach.data st) = 20#64 →
                ∃ cnf, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧
                  cnf.Unsat) ∧
              (($kissatAbi).retGpr (($target).mach.data st) = 10#64 →
                ∃ cnf α, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧
                  cnf.Sat α) ∧
              ($kissatAbi).calleeSpOk s (($target).mach.data st) ∧
              ($kBytes cnf_ptr cnfBytes ⋆ $kRegion work_ptr wlen ⋆
                ($kissatAbi).exitFrame s (($hostCertId).bound "vibesat_solve_bytes") ⋆ R)
                (($target).mach.mem (($target).mach.data st)))
            (($target).mach.mkState s
              (($target).mach.labelAddr hh "vibesat_solve_bytes")) :=
        LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_solve_bytes_unsat_of_fnspec $kissatAbi
          (LeanQbe.T.Examples.Vibesat.Link.Common.vibesatClosedHost
            $layout guestCert $hostCertId hsmall)
          ($closedFnSpecId hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
            guestCert hble hsmall hndG hokG hdisj).2
          cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R hargs hsp hmemPre),
    ← `(command|
      public theorem $unsatCorrectId
          {maxBG : Nat} {cfg : LeanQbe.T.Wasm.WNormConfig} {bs : ByteArray}
          {wm : LeanQbe.T.Wasm.WModule} {qm topoMod : LeanQbe.T.Module}
          (hdec : LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
          (haux : wm.auxBytes = 0)
          (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
          (hacyc : topoMod.checkAcyclic = true)
          (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
          {wf : LeanQbe.T.Wasm.WFunc} (hwf : wf ∈ wm.funcs)
          (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
          (hty : wm.types[wf.typeIdx]?.getD {} =
            { params := [LeanQbe.T.Wasm.WValTy.i32, LeanQbe.T.Wasm.WValTy.i32,
                LeanQbe.T.Wasm.WValTy.i32],
              results := [LeanQbe.T.Wasm.WValTy.i32] })
          (hfEntry : LeanQbe.T.Wasm.lowerFn wm wf ∈ topoMod.fns)
          (guestCert : LeanQbe.T.LinkedCert $target $layout $lt $hcl topoMod [] [] 0 maxBG)
          (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ $guestBoundId)
          (hsmall : ($layout).progSmall (guestCert.code ++ ($hostCertId).code) = true)
          (hndG : (topoMod.fns.map LeanQbe.T.Fn.name).Nodup)
          (hokG : (topoMod.fns.all fun f => LeanQbe.T.fnNameOk f.name) = true)
          (hdisj : ∀ nm ∈ topoMod.fns.map LeanQbe.T.Fn.name,
            ¬nm ∈ LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod.fns.map
              LeanQbe.T.Fn.name)
          (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
          (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
          (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
          (s : ($target).mach.MData) (ra : ($target).mach.Addr)
          (R : $kMem 64 → Prop)
          (hargs : ($kissatAbi).args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
            (BitVec.ofNat 64 wlen) fuel)
          (hsp : ($kissatAbi).stackPre s ra)
          (hmemPre : ($kBytes cnf_ptr cnfBytes ⋆ $kRegion work_ptr wlen ⋆
            ($kissatAbi).entryFrame s ra (($hostCertId).bound "vibesat_solve_bytes") ⋆ R)
            (($target).mach.mem s)) :
          let hh := LeanQbe.T.Examples.Vibesat.Link.Common.vibesatClosedHost
            $layout guestCert $hostCertId hsmall
          $kEv (($target).mach.step hh) (fun st =>
            ($target).mach.pc st = ra ∧
              (($kissatAbi).retGpr (($target).mach.data st) = 0#64 ∨
               ($kissatAbi).retGpr (($target).mach.data st) = 10#64 ∨
               ($kissatAbi).retGpr (($target).mach.data st) = 20#64) ∧
              (($kissatAbi).retGpr (($target).mach.data st) = 20#64 →
                ∃ cnf, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧
                  cnf.Unsat) ∧
              (($kissatAbi).retGpr (($target).mach.data st) = 10#64 →
                ∃ cnf α, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧
                  cnf.Sat α))
            (($target).mach.mkState s
              (($target).mach.labelAddr hh "vibesat_solve_bytes")) :=
        LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_unsat_correct_of_fnspec $kissatAbi
          (LeanQbe.T.Examples.Vibesat.Link.Common.vibesatClosedHost
            $layout guestCert $hostCertId hsmall)
          ($closedFnSpecId hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
            guestCert hble hsmall hndG hokG hdisj).2
          cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R hargs hsp hmemPre),
    ← `(command|
      public theorem $runUnsatId
          {maxBG : Nat} {cfg : LeanQbe.T.Wasm.WNormConfig} {bs : ByteArray}
          {wm : LeanQbe.T.Wasm.WModule} {qm topoMod : LeanQbe.T.Module}
          (hdec : LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
          (haux : wm.auxBytes = 0)
          (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
          (hacyc : topoMod.checkAcyclic = true)
          (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
          {wf : LeanQbe.T.Wasm.WFunc} (hwf : wf ∈ wm.funcs)
          (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
          (hty : wm.types[wf.typeIdx]?.getD {} =
            { params := [LeanQbe.T.Wasm.WValTy.i32, LeanQbe.T.Wasm.WValTy.i32,
                LeanQbe.T.Wasm.WValTy.i32],
              results := [LeanQbe.T.Wasm.WValTy.i32] })
          (hfEntry : LeanQbe.T.Wasm.lowerFn wm wf ∈ topoMod.fns)
          (guestCert : LeanQbe.T.LinkedCert $target $layout $lt $hcl topoMod [] [] 0 maxBG)
          (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ $guestBoundId)
          (hsmall : ($layout).progSmall (guestCert.code ++ ($hostCertId).code) = true)
          (hndG : (topoMod.fns.map LeanQbe.T.Fn.name).Nodup)
          (hokG : (topoMod.fns.all fun f => LeanQbe.T.fnNameOk f.name) = true)
          (hdisj : ∀ nm ∈ topoMod.fns.map LeanQbe.T.Fn.name,
            ¬nm ∈ LeanQbe.T.Examples.Vibesat.Link.Common.vibesatHostInlMod.fns.map
              LeanQbe.T.Fn.name) :
          let hh := LeanQbe.T.Examples.Vibesat.Link.Common.vibesatClosedHost
            $layout guestCert $hostCertId hsmall
          let b := ($hostCertId).bound "vibesat_solve_bytes"
          $kEv (($kissatAbi).T.mach.step hh) (fun st =>
            ($kissatAbi).T.mach.pc st = ($kissatAbi).init.ra0 ∧
              ($kissatAbi).T.mach.getGpr (($kissatAbi).T.mach.data st)
                ($kissatAbi).init.ret0 = 20#64 ∧
              ((fun m' => LeanQbe.T.Examples.Kissat.Spec.nvM6UnsatCnf.Unsat ∧
                  ($kBytes LeanQbe.T.Examples.Kissat.Spec.nvM6CnfPtr
                      LeanQbe.T.Examples.Kissat.Spec.nvM6UnsatBytes ⋆
                    $kRegion LeanQbe.T.Examples.Kissat.Spec.nvM6UnsatWorkPtr
                      LeanQbe.T.Examples.Kissat.Spec.m6NvWorkLen ⋆
                    Std.ExtHashMap.emp) m') ⋆
                ($kissatAbi).T.Exit ($kissatAbi).init.sp0 b ⋆ Std.ExtHashMap.emp)
                (($kissatAbi).T.mach.mem (($kissatAbi).T.mach.data st)))
            (($kissatAbi).T.mach.mkState
              (($kissatAbi).init.initState b
                (LeanQbe.T.Examples.Kissat.Spec.m6NvPayload
                  LeanQbe.T.Examples.Kissat.Spec.nvM6UnsatBytes)
                (as := [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64,
                  LeanQbe.T.i64])
                (LeanQbe.T.Examples.Kissat.Spec.nvM6CnfPtr,
                 BitVec.ofNat 64 LeanQbe.T.Examples.Kissat.Spec.nvM6UnsatBytes.length,
                 LeanQbe.T.Examples.Kissat.Spec.nvM6UnsatWorkPtr,
                 BitVec.ofNat 64 LeanQbe.T.Examples.Kissat.Spec.m6NvWorkLen, 16#64, ()))
              (($kissatAbi).T.mach.labelAddr hh "vibesat_solve_bytes")) :=
        LeanQbe.T.Examples.Vibesat.Link.Common.vibesat_run_unsat_of_fnspec $kissatAbi
          (LeanQbe.T.Examples.Vibesat.Link.Common.vibesatClosedHost
            $layout guestCert $hostCertId hsmall)
          ($closedFnSpecId hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
            guestCert hble hsmall hndG hokG hdisj).2
          $boundLeId)
  ]

/-- Declares the complete per-ISA `Vibesat.Link.{Amd64,Arm64}` certificate and UNSAT suite. -/
syntax "def_vibesat_link_cert " ("(" ident " := " term ")")* : command

elab_rules : command
  | `(command| def_vibesat_link_cert $[($ks:ident := $vs:term)]*) => do
    let kvs ← parseKvs ks vs
    let isaTag := (← reqIdent kvs `isaTag).getId.toString
    let thmTag := (← reqIdent kvs `thmTag).getId.toString
    let target ← reqTerm kvs `target; let layout ← reqTerm kvs `layout
    let lt ← reqTerm kvs `legalTarget; let hcl ← reqTerm kvs `labelClean
    let kissatAbi ← reqTerm kvs `kissatAbi; let allSegs ← reqTerm kvs `allSegChunks
    let tail0 ← reqTerm kvs `tail0; let tail1 ← reqTerm kvs `tail1
    let tail2 ← reqTerm kvs `tail2; let tail3 ← reqTerm kvs `tail3
    let guestBound ← reqTerm kvs `guestBound
    let solveBytesBound ← reqTerm kvs `solveBytesBound
    let mkNm (s : String) : Ident := mkIdent (Name.mkSimple s)
    let guestBoundId := mkNm s!"vibesat{isaTag}GuestBound"
    let hostExtId := mkNm s!"vibesat{isaTag}HostExt"
    let leafSegsId := mkNm s!"vibesat{isaTag}LeafSegs"
    let tailSegsId := mkNm s!"vibesat{isaTag}TailSegs"
    let segsId := mkNm s!"vibesat{isaTag}Segs"
    let chunksId := mkNm s!"vibesat{isaTag}Chunks"
    let leafFnsId := mkNm s!"leafFns{isaTag}"
    let leafFnsEqId := mkNm s!"leafFns{isaTag}_eq"
    let linkBoolId := mkNm s!"linkCheckBool{isaTag}"
    let linkBoolEqId := mkNm s!"linkCheckBool{isaTag}_eq"
    let tailFnsEqId := mkNm s!"vibesat{isaTag}_tail_fns_eq"
    let fnsEqId := mkNm s!"vibesat{isaTag}_fns_eq"
    let supportsAllId := mkNm s!"vibesat{isaTag}_supportsAll"
    let linkCheckId := mkNm s!"vibesat{isaTag}_linkCheck"
    let hostCertId := mkNm s!"vibesat{isaTag}HostCert"
    let boundValId := mkNm s!"solveBytesBoundVal{isaTag}"
    let boundValEqId := mkNm s!"solveBytesBoundVal{isaTag}_eq"
    let boundId := mkNm s!"vibesat_{thmTag}_solve_bytes_bound"
    let boundLeId := mkNm s!"vibesat_{thmTag}_solve_bytes_bound_le"
    let hostFnSpecId := mkNm s!"vibesat_{thmTag}_hostCert_solve_bytes_fnSpec"
    let sccFnSpecId := mkNm s!"vibesat_{thmTag}_linked_scc_chunks_fnSpec"
    let certSccFnSpecId := mkNm s!"vibesat_{thmTag}_linked_certScc_fnSpec"
    let linkedFnSpecId := mkNm s!"vibesat_{thmTag}_linked_fnSpec"
    let closedFnSpecId := mkNm s!"vibesat_{thmTag}_closed_linked_fnSpec"
    let solveUnsatId := mkNm s!"vibesat_{thmTag}_solve_bytes_unsat"
    let unsatCorrectId := mkNm s!"vibesat_{thmTag}_unsat_correct"
    let runUnsatId := mkNm s!"vibesat_{thmTag}_run_unsat"
    let ns ← getCurrNamespace
    elabAll (← mkPreLinkCmds target layout lt allSegs tail0 tail1 tail2 tail3 guestBound
      guestBoundId hostExtId leafSegsId tailSegsId segsId chunksId leafFnsId linkBoolId)
    addKernelEqRefl (ns ++ leafFnsEqId.getId) leafFnsId
      (mkConst ``LeanQbe.T.Examples.Vibesat.Link.Common.vibesatLeafInlFns)
    addKernelEqRefl (ns ++ linkBoolEqId.getId) linkBoolId (mkConst ``Bool.true)
    elabAll (← mkHostCertCmds target layout lt hcl hostExtId tailSegsId segsId chunksId
      leafFnsEqId linkBoolEqId tailFnsEqId fnsEqId supportsAllId linkCheckId hostCertId boundValId)
    let boundLit ←
      if let some n := solveBytesBound.raw.isNatLit? then
        pure (mkNatLit n)
      else
        let boundExpr ← liftTermElabM do
          let e ← Elab.Term.elabTerm solveBytesBound (some (mkConst ``Nat))
          Elab.Term.synthesizeSyntheticMVarsNoPostponing
          return e
        liftCoreM <| Meta.MetaM.run' <| do
          let v ← Meta.whnf (← instantiateMVars boundExpr)
          let some n := v.rawNatLit? | throwError "solveBytesBound must reduce to a Nat literal"
          return mkNatLit n
    addKernelEqRefl (ns ++ boundValEqId.getId) boundValId boundLit
    elabAll (← mkHostSpecCmds target kissatAbi solveBytesBound
      guestBoundId hostCertId boundValEqId boundId boundLeId hostFnSpecId)
    elabAll (← mkSccSpecCmds target layout lt hcl
      guestBoundId hostCertId sccFnSpecId certSccFnSpecId linkedFnSpecId closedFnSpecId)
    elabAll (← mkUnsatCmds target layout lt hcl kissatAbi
      guestBoundId hostCertId boundLeId closedFnSpecId solveUnsatId unsatCorrectId runUnsatId)

end LeanQbe.T.Examples.Vibesat.Link.LinkElab
