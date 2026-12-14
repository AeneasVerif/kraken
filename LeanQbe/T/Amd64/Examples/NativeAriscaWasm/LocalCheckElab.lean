/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck
public meta import Lean
public meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

/-!
# Chunk-Local `x64_check_shard_local` Elaborator (`NativeAriscaWasm.LocalCheckElab`)

Emits `ImageCheck.DirChunkOk` theorems proved via `LocalCheck.dirChunkOk_of_local`: slices
`img.textNat` **once** per chunk (`natSlice img.textNat pc0 (pc1 - pc0) = enc.rawNat`) and runs
`checkDirsLocal` on `enc.rawNat` (~7 KiB) instead of `img.textNat` (>1 MiB), cutting kernel RSS
from ~6.4 GiB to <1.2 GiB with zero `unsafe`, zero `sorry`, and identical `DirChunkOk` type.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

meta section

open Lean Meta Elab Command
open LeanQbe.T.Native LeanQbe.T.AsmV2.ImageCheckElabCore LeanQbe.T.Amd64.AsmV2.ImageCheck

private def elabRc? (rc? : Option Term) : TermElabM Lean.Expr := do
  match rc? with
  | some rc => elabChecked rc (mkConst ``LeanQbe.T.Asm.RelaxChoices)
  | none => pure (mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32)

/-- Emit kernel-checked `DirChunkOk` theorem `chkNm` for chunk `idx` using `dirChunkOk_of_local`. -/
def emitX64CheckShardLocal (chkNm : Name) (rcE progE : Lean.Expr)
    (encNm imgNm metaNm : Name) (idx : Nat) : MetaM Unit := do
  let starts ← readStarts3 "x64_check_shard_local" metaNm
  let ((pc0, br0, li0), (pc1, br1, li1)) ← checkShardRange "x64_check_shard_local" starts idx
  let (labelsC, nLabelsC, textC) :=
    (mkConst (metaNm ++ `labels), mkConst (metaNm ++ `nLabels), mkConst (imgNm ++ `textNat))
  let rawVal ← natOf "x64_check_shard_local" "chunk rawNat" (mkConst (encNm ++ `rawNat))
  let (chunkC, hintsC, symsC) :=
    (lit rawVal, mkConst (encNm ++ `hints), mkConst (encNm ++ `syms))
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let chunkLhs := mkApp3 (mkConst ``natSlice) textC (lit pc0) (lit (pc1 - pc0))
  let chunkPf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) natTy chunkLhs
  let lenPf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) natTy
    (mkApp (mkConst ``List.length [.zero]) natTy |>.app hintsC)
  let dirsLhs := mkAppN (mkConst ``checkDirsLocal)
    #[rcE, labelsC, nLabelsC, chunkC, lit pc0, progE, hintsC, lit pc0, lit br0, lit li0,
      mkApp (mkConst ``List.nil [.zero]) pairTy]
  let dirsTy := mkApp (mkConst ``Option [.zero])
    (mkPairTy natTy (mkPairTy natTy (mkPairTy natTy (mkListTy pairTy))))
  let dirsPf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) dirsTy dirsLhs
  let ty := mkAppN (mkConst ``DirChunkOk)
    #[rcE, labelsC, nLabelsC, textC, progE, hintsC, lit pc0, lit pc1, lit br0, lit br1,
      lit li0, lit li1, symsC]
  let val := mkAppN (mkConst ``dirChunkOk_of_local)
    #[rcE, labelsC, nLabelsC, textC, chunkC, progE, hintsC, lit pc0, lit pc1, lit br0, lit br1,
      lit li0, lit li1, symsC, chunkPf, lenPf, dirsPf]
  addThm chkNm val (some ty)

/-- Chunk-local Pass-3 kernel shard command:
`x64_check_shard_local chk [(rc := ...)] := ds with enc on img using m at i`. -/
scoped syntax "x64_check_shard_local " ident ("(" &"rc" " := " term ")")?
  " := " term " with " ident " on " ident " using " ident " at " num : command

scoped elab_rules : command
  | `(x64_check_shard_local $name:ident $[(rc := $rc?)]? := $prog with $encId on $imgId
        using $metaId at $idx) => do
    let chkNm := (← getCurrNamespace) ++ name.getId
    let encBase ← resolveNsPrefix encId `rawNat
    let imgBase ← resolveNsPrefix imgId `textNat
    let metaBase ← resolveNsPrefix metaId `len
    liftTermElabM do
      let rcE ← elabRc? rc?
      let progE ← elabChecked prog (mkConst ``_root_.Program)
      emitX64CheckShardLocal chkNm rcE progE encBase imgBase metaBase idx.getNat

end

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

end
