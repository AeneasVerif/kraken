module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
public import LeanQbe.T.Examples.Bitblast.Build.CertElab
public import LeanQbe.T.FlatLemmas
public meta import Lean

/-!
Arch-parametric linking certificate assembly helpers and command elaborators.

Shared by per-ISA `*Linked*.lean` modules under `Bitblast/Build/{Amd64,Arm64}` and
`Cec/Build/{Amd64,Arm64}` to eliminate boilerplate while preserving independent per-ISA `.olean`
compilation and identical exported declarations and type fingerprints.
-/

namespace LeanQbe.T.Examples.Bitblast.Build.LinkedElab

open LeanQbe.T

public section

/-- Entry stack bound of any `LinkedCert` is bounded by its `maxBound` parameter. -/
theorem bound_le_maxBound
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {mod : Module} {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) (sym : Sym) :
    cert.bound sym ≤ maxBound :=
  Nat.le_trans (chunks_bound_le cert.chunks sym) cert.maxBound_le

/-- Convenience specialization of `Nat.le_trans` from an exact stack-bound equality. -/
theorem bound_le_of_eq {n k m : Nat} (heq : n = k) (hle : k ≤ m) : n ≤ m :=
  heq ▸ hle

/-- Every entry in `cert.bounds` satisfies `Nat.ble p.2 maxBound = true`. -/
theorem bounds_all_ble_maxBound
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {mod : Module} {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) :
    cert.bounds.all (fun p => Nat.ble p.2 maxBound) = true := by
  have hnodupFns : (List.map Fn.name mod.fns).Nodup := by
    have h1 := (List.nodup_append.mp (checkLinkList_parts cert.linkCheck).2.2.2.1).1
    simpa [cert.fns_eq] using h1
  have hnodup := cert.bounds_nodup hnodupFns
  rw [List.all_eq_true]
  intro p hp
  rw [Nat.ble_eq]
  have hfind : lookupFnBound (chunksBounds cert.chunks) p.1 = some p.2 :=
    lookupFnBound_of_mem_nodup hnodup hp
  have hle := chunks_bound_le cert.chunks p.1
  rw [hfind, Option.getD_some] at hle
  exact Nat.le_trans hle cert.maxBound_le

/-- Derives `compileModule ... = Except.ok (cert.code, cert.bounds)` from `fns`/`hints` eqs. -/
theorem compileModule_of_linkedCert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {mod : Module} {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    {fns : List Fn} {hints : List T.toIsa.Hints}
    (hfns : fns = chunksFns cert.chunks)
    (hhints : hints = chunksHints cert.chunks) :
    compileModule T.toIsa lt T.frame.raBytes ext₀ exits nX fns hints =
      Except.ok (cert.code, cert.bounds) := by
  rw [hfns, hhints]
  rcases checkLinkList_parts cert.linkCheck with ⟨hchk, _, _, hnodup, _⟩
  exact compileModule_chunks_eq cert.chunks hchk (List.nodup_append.mp hnodup).1

/-- `chunksNextExt` distributes over chunk list concatenation. -/
theorem chunksNextExt_append
    {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (acc : List (SigEntry × Nat)) (cs₁ cs₂ : List (CompiledChunk T lt exits nX)) :
    chunksNextExt acc (cs₁ ++ cs₂) = chunksNextExt (chunksNextExt acc cs₁) cs₂ := by
  induction cs₁ generalizing acc with
  | nil => rfl
  | cons c rest ih => simp [chunksNextExt, ih]

/-- Chains `checkChunksExt` sequentially across four concatenated chunk lists. -/
theorem checkChunksExt_append4
    {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (acc₀ : List (SigEntry × Nat))
    (c₁ c₂ c₃ c₄ : List (CompiledChunk T lt exits nX))
    (h₁ : checkChunksExt acc₀ c₁ = true)
    (h₂ : checkChunksExt (chunksNextExt acc₀ c₁) c₂ = true)
    (h₃ : checkChunksExt (chunksNextExt (chunksNextExt acc₀ c₁) c₂) c₃ = true)
    (h₄ : checkChunksExt (chunksNextExt (chunksNextExt (chunksNextExt acc₀ c₁) c₂) c₃) c₄ = true) :
    checkChunksExt acc₀ (c₁ ++ c₂ ++ c₃ ++ c₄) = true := by
  simp only [checkChunksExt_append, chunksNextExt_append, h₁, h₂, h₃, h₄, Bool.true_and]

/-- Upper-bounds `chunksMaxBound` across four concatenated chunk lists. -/
theorem chunksMaxBound_append4_le
    {T : Target} {lt : LegalTarget} {exits : List Sym} {nX B₁ B₂ B₃ B₄ B : Nat}
    {c₁ c₂ c₃ c₄ : List (CompiledChunk T lt exits nX)}
    (h₁ : chunksMaxBound c₁ ≤ B₁) (h₂ : chunksMaxBound c₂ ≤ B₂)
    (h₃ : chunksMaxBound c₃ ≤ B₃) (h₄ : chunksMaxBound c₄ ≤ B₄)
    (hB : B₁ ≤ B ∧ B₂ ≤ B ∧ B₃ ≤ B ∧ B₄ ≤ B) :
    chunksMaxBound (c₁ ++ c₂ ++ c₃ ++ c₄) ≤ B := by
  have h12 := Nat.le_trans (chunksMaxBound_append_le h₁ h₂) (Nat.max_le.mpr ⟨hB.1, hB.2.1⟩)
  have h123 :=
    Nat.le_trans (chunksMaxBound_append_le h12 h₃) (Nat.max_le.mpr ⟨Nat.le_refl _, hB.2.2.1⟩)
  exact Nat.le_trans (chunksMaxBound_append_le h123 h₄) (Nat.max_le.mpr ⟨Nat.le_refl _, hB.2.2.2⟩)

/-- Lifts `Func.supportsSource` across four concatenated function lists. -/
theorem supportsAll_append4
    {lt : LegalTarget} {fs fs₁ fs₂ fs₃ fs₄ : List Fn}
    (heq : fs = fs₁ ++ fs₂ ++ fs₃ ++ fs₄)
    (h₁ : ∀ f, f ∈ fs₁ → Func.supportsSource lt f.earlyOpt.body = true)
    (h₂ : ∀ f, f ∈ fs₂ → Func.supportsSource lt f.earlyOpt.body = true)
    (h₃ : ∀ f, f ∈ fs₃ → Func.supportsSource lt f.earlyOpt.body = true)
    (h₄ : ∀ f, f ∈ fs₄ → Func.supportsSource lt f.earlyOpt.body = true) :
    ∀ f, f ∈ fs → Func.supportsSource lt f.earlyOpt.body = true := by
  rw [heq]
  intro f hf
  simp only [List.mem_append] at hf
  rcases hf with ((hf | hf) | hf) | hf
  · exact h₁ f hf
  · exact h₂ f hf
  · exact h₃ f hf
  · exact h₄ f hf

section CommandElab

open Lean Elab Command

private meta abbrev KvList := Array (Name × Term)

private meta def parseKvs (cmd : String) (allowed : List Name)
    (ks : TSyntaxArray `ident) (vs : TSyntaxArray `term) : CommandElabM KvList := do
  let mut out : KvList := #[]
  for kStx in ks, v in vs do
    let k := kStx.getId
    if !allowed.contains k then
      throwErrorAt kStx "{cmd}: unknown option '{k}'"
    if out.any (·.1 == k) then
      throwErrorAt kStx "{cmd}: duplicate option '{k}'"
    out := out.push (k, v)
  return out

private meta def optTerm (kvs : KvList) (k : Name) : Option Term :=
  (kvs.find? (·.1 == k)).map (·.2)

private meta def reqTerm (cmd : String) (kvs : KvList) (k : Name) : CommandElabM Term := do
  let some v := optTerm kvs k | throwError "{cmd}: missing required option '{k}'"
  return v

private meta def asIdent (cmd : String) (k : Name) (t : Term) : CommandElabM Ident := do
  if t.raw.isIdent then
    return ⟨t.raw⟩
  throwErrorAt t "{cmd}: '{k}' must be an identifier"

private meta def optIdent (cmd : String) (kvs : KvList) (k : Name) :
    CommandElabM (Option Ident) := do
  match optTerm kvs k with
  | some t => return some (← asIdent cmd k t)
  | none => return none

private meta def reqIdent (cmd : String) (kvs : KvList) (k : Name) : CommandElabM Ident := do
  asIdent cmd k (← reqTerm cmd kvs k)

private meta def hybHelpersId (s : String) : Ident :=
  mkIdent (Name.str `LeanQbe.T.Examples.Cec.Build.HybHelpers s)

private meta def hybLinkId (s : String) : Ident :=
  mkIdent (Name.str `LeanQbe.T.Examples.Cec.HybLink s)

private meta def suffixedIdent (pfx : Ident) (suffix : String) : Ident :=
  mkIdent (Name.mkSimple s!"{pfx.getId}{suffix}")

private meta def elabCommands (cmds : Array (TSyntax `command)) : CommandElabM Unit := do
  for c in cmds do
    elabCommand c

private meta def mkAppendStepCmds
    (target layout lt hcl ext maxB prevMod segMod prevCert segCert : Term)
    (modName certName hFnsName hLinkName : Ident) (modExpr? : Option Term := none) :
    CommandElabM (Array (TSyntax `command)) := do
  let mut cmds : Array (TSyntax `command) := #[]
  if let some modExpr := modExpr? then
    cmds := cmds.push <| ← `(command| @[expose] def $modName : LeanQbe.T.Module := $modExpr)
  cmds := cmds ++ #[
    ← `(command|
      theorem $hFnsName : ($modName).fns = ($prevMod).fns ++ ($segMod).fns := rfl),
    ← `(command|
      theorem $hLinkName :
          LeanQbe.T.checkLinkList $layout $ext
              (($prevCert).chunks ++ ($segCert).chunks) = true := by
        t_kernel_rfl),
    ← `(command|
      @[expose] noncomputable def $certName :
          LeanQbe.T.LinkedCert $target $layout $lt $hcl $modName $ext [] 0 $maxB :=
        ($prevCert).append $segCert $hFnsName $hLinkName)
  ]
  return cmds

private meta def mkEmitBundleCmds
    (isa target lt ext maxB emitFns emitHints entrySym : Term)
    (cert pfx : Ident) (exactBound? : Option Term) (le2048? : Option Ident)
    (hintsSeq : TSyntax `Lean.Parser.Tactic.tacticSeq) :
    CommandElabM (Array (TSyntax `command)) := do
  let fnsEqId := suffixedIdent pfx "_fns_eq"
  let boundLeId := suffixedIdent pfx "_bound_le"
  let boundEqId := suffixedIdent pfx "_bound_eq"
  let boundsLeId := suffixedIdent pfx "_bounds_le"
  let hintsEqId := suffixedIdent pfx "_hints_eq"
  let emitEqId := suffixedIdent pfx "_emit_eq"
  let pId := mkIdent `p
  let mut cmds : Array (TSyntax `command) := #[
    ← `(command|
      theorem $fnsEqId : $emitFns = LeanQbe.T.chunksFns ($cert).chunks := ($cert).fns_eq),
    ← `(command|
      theorem $boundLeId : ($cert).bound $entrySym ≤ $maxB :=
        LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bound_le_maxBound $cert $entrySym)
  ]
  if let some exactBound := exactBound? then
    cmds := cmds.push <| ← `(command|
      theorem $boundEqId : ($cert).bound $entrySym = $exactBound := by t_kernel_rfl)
  if let some le2048Id := le2048? then
    cmds := cmds.push <| ← `(command|
      theorem $le2048Id : ($cert).bound $entrySym ≤ 2048 :=
        LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bound_le_of_eq $boundEqId (by decide))
  cmds := cmds ++ #[
    ← `(command|
      theorem $boundsLeId :
          (($cert).bounds.all fun $pId => Nat.ble ($pId).2 $maxB) = true :=
        LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bounds_all_ble_maxBound $cert),
    ← `(command|
      theorem $hintsEqId : $emitHints = LeanQbe.T.chunksHints ($cert).chunks := by $hintsSeq),
    ← `(command|
      theorem $emitEqId :
          LeanQbe.T.compileModule $isa $lt ($target).frame.raBytes $ext [] 0
              $emitFns $emitHints = Except.ok (($cert).code, ($cert).bounds) :=
        LeanQbe.T.Examples.Bitblast.Build.LinkedElab.compileModule_of_linkedCert
          $cert $fnsEqId $hintsEqId)
  ]
  return cmds

private meta def mkSimpLemma (t : Term) :
    CommandElabM (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
  `(Lean.Parser.Tactic.simpLemma| $t:term)

private meta def mkRwRule (t : Term) :
    CommandElabM (TSyntax ``Lean.Parser.Tactic.rwRule) :=
  `(Lean.Parser.Tactic.rwRule| $t:term)

private meta def mkHybMonoTac (cMonoAll : Ident) (lc : Term) :
    CommandElabM (TSyntax `Lean.Parser.Tactic.tacticSeq) :=
  `(Lean.Parser.Tactic.tacticSeq|
    refine $cMonoAll
      (LeanQbe.T.checkLinkList_parts ($lc).linkCheck).1
      (of_decide_eq_true (by t_kernel_rfl))
      (List.nodup_append.mp (LeanQbe.T.checkLinkList_parts ($lc).linkCheck).2.2.2.1).1
      ?_ (by t_kernel_rfl)
    rw [← ($lc).fns_eq]
    exact of_decide_eq_true (by t_kernel_rfl))

private meta def appendLinkedKeys : List Name :=
  [`isa, `target, `layout, `legalTarget, `labelClean, `ext, `maxBound,
   `mod, `modExpr, `prevMod, `segMod, `prevCert, `segCert, `cert, `hFns, `hLink,
   `pfx, `emitFns, `emitHints, `entrySym, `exactBound, `boundLe2048]

/-- Declares an appended `LinkedCert` together with its full emission verification tail. -/
syntax "def_append_linked_cert " ("(" ident " := " term ")")*
    "hints " "by " tacticSeq : command

elab_rules : command
  | `(command| def_append_linked_cert $[($ks:ident := $vs:term)]*
      hints by $hintsSeq:tacticSeq) => do
    let kvs ← parseKvs "def_append_linked_cert" appendLinkedKeys ks vs
    let r := reqTerm "def_append_linked_cert" kvs
    let rId := reqIdent "def_append_linked_cert" kvs
    let cert ← rId `cert
    let stepCmds ← mkAppendStepCmds
      (← r `target) (← r `layout) (← r `legalTarget) (← r `labelClean)
      (← r `ext) (← r `maxBound) (← r `prevMod) (← r `segMod) (← r `prevCert) (← r `segCert)
      (← rId `mod) cert (← rId `hFns) (← rId `hLink) (optTerm kvs `modExpr)
    let le2048? ← optIdent "def_append_linked_cert" kvs `boundLe2048
    let tailCmds ← mkEmitBundleCmds
      (← r `isa) (← r `target) (← r `legalTarget) (← r `ext) (← r `maxBound)
      (← r `emitFns) (← r `emitHints) (← r `entrySym)
      cert (← rId `pfx) (optTerm kvs `exactBound) le2048? hintsSeq
    elabCommands (stepCmds ++ tailCmds)

private meta def baKeys : List Name :=
  [`isa, `target, `layout, `legalTarget, `labelClean,
   `ariscaCert, `ariscaExt, `ariscaRelinked, `ariscaWrapper, `wrapperLC,
   `hintsOracle, `wasmFullOracle, `coreLC, `coreOracle, `coreHintsEq, `artLC, `artOracle,
   `emitFns, `emitHints]

/-- Declares the 2-stage Bitblast+ARiSCA linked certificate and its verification tail. -/
syntax "def_ba_linked_cert " ("(" ident " := " term ")")* : command

elab_rules : command
  | `(command| def_ba_linked_cert $[($ks:ident := $vs:term)]*) => do
    let kvs ← parseKvs "def_ba_linked_cert" baKeys ks vs
    let r := reqTerm "def_ba_linked_cert" kvs
    let rId := reqIdent "def_ba_linked_cert" kvs
    let isa ← r `isa; let target ← r `target; let layout ← r `layout
    let lt ← r `legalTarget; let hcl ← r `labelClean
    let ariscaCert ← r `ariscaCert; let ariscaExt ← r `ariscaExt
    let ariscaRelinked ← r `ariscaRelinked; let ariscaWrapper ← r `ariscaWrapper
    let wrapperLC ← r `wrapperLC
    let hintsOr ← rId `hintsOracle; let wfOr ← rId `wasmFullOracle
    let coreLC ← r `coreLC; let coreOr ← rId `coreOracle; let coreHintsEq ← r `coreHintsEq
    let artLC ← r `artLC; let artOr ← rId `artOracle
    let emitFns ← r `emitFns; let emitHints ← r `emitHints
    let baExtId := mkIdent `baExt; let baCoreModId := mkIdent `baCoreMod
    let baModId := mkIdent `baMod; let baCoreCertId := mkIdent `baCoreCert
    let baCertId := mkIdent `baCert; let hCoreFns := mkIdent `h_baCore_fns
    let hCoreLink := mkIdent `h_baCore_link; let hBaFns := mkIdent `h_ba_fns
    let hBaLink := mkIdent `h_ba_link; let maxB ← `(32768)
    let hostModId := mkIdent `LeanQbe.T.Examples.Arisca.WasmFull.hostAriscaFullMod
    let wasmExtId := mkIdent `LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern
    let bbCoreFnsId := mkIdent `LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns
    let bbCoreModId := mkIdent `LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule
    let bvArtModId := mkIdent `LeanQbe.T.Examples.Bitblast.Src.ArtSolver.bvAriscaModule
    let baHostModId := mkIdent `LeanQbe.T.Examples.Bitblast.Src.ArtSolver.baHostMod
    let relinkChunksId := mkIdent `LeanQbe.T.relinkLinkedCertCover_chunks
    let relinkCoverId := mkIdent <|
      Name.str `LeanQbe.T.Examples.Bitblast.Build.BaCommon "relinkChunkListCover_hints"
    let ofSegsS ← mkSimpLemma (mkIdent `LeanQbe.T.LinkedCert.ofSegs)
    let modDefs : Array (TSyntax `command) := #[
      ← `(command| @[expose] def $baExtId : List (LeanQbe.T.SigEntry × Nat) := $ariscaExt),
      ← `(command| @[expose] def $baCoreModId : LeanQbe.T.Module :=
        { fns := ($hostModId).fns ++ $bbCoreFnsId, externs := [$wasmExtId], exits := [] }),
      ← `(command| @[expose] def $baModId : LeanQbe.T.Module := $baHostModId)
    ]
    let step1 ← mkAppendStepCmds target layout lt hcl baExtId maxB
      hostModId bbCoreModId ariscaCert coreLC baCoreModId baCoreCertId hCoreFns hCoreLink
    let step2 ← mkAppendStepCmds target layout lt hcl baExtId maxB
      baCoreModId bvArtModId baCoreCertId artLC baModId baCertId hBaFns hBaLink
    let s1 ← mkSimpLemma ariscaRelinked
    let s2a ← mkSimpLemma ariscaWrapper; let s2b ← mkSimpLemma wrapperLC
    let s3 ← mkSimpLemma coreLC; let s4 ← mkSimpLemma artLC
    let sEh ← mkSimpLemma emitHints; let sBc ← mkSimpLemma baCertId
    let sBcc ← mkSimpLemma baCoreCertId; let sAc ← mkSimpLemma ariscaCert
    let sApp ← mkSimpLemma (mkIdent `LeanQbe.T.LinkedCert.append)
    let h1Id := mkIdent `h1; let h2Id := mkIdent `h2
    let h3Id := mkIdent `h3; let h4Id := mkIdent `h4
    let rw1 ← mkRwRule relinkChunksId
    let rw2 ← mkRwRule relinkCoverId
    let hintsMod1 := mkIdent (Name.str hintsOr.getId "hints")
    let hintsMod2 := mkIdent (Name.str wfOr.getId "hints")
    let hintsMod3 := mkIdent (Name.str coreOr.getId "hints")
    let hintsMod4 := mkIdent (Name.str artOr.getId "hints")
    let hintsSeq ← `(Lean.Parser.Tactic.tacticSeq|
      have $h1Id : $hintsMod1 = LeanQbe.T.chunksHints ($ariscaRelinked).chunks := by
        dsimp only [$s1]
        rw [$rw1, $rw2]
        kb_hints_unfold $hintsOr
      have $h2Id : $hintsMod2 = LeanQbe.T.chunksHints ($ariscaWrapper).chunks := by
        dsimp only [$s2a, $s2b, $ofSegsS]
        kb_hints_unfold $wfOr
      have $h3Id : $hintsMod3 = LeanQbe.T.chunksHints ($coreLC).chunks := by
        dsimp only [$s3, $ofSegsS]
        exact $coreHintsEq
      have $h4Id : $hintsMod4 = LeanQbe.T.chunksHints ($artLC).chunks := by
        dsimp only [$s4, $ofSegsS]
        kb_hints_unfold $artOr
      dsimp only [$sEh, $sBc, $sBcc, $sApp, $sAc]
      rw [LeanQbe.T.Examples.Bitblast.Build.CertHelpers.chunksHints_append,
        LeanQbe.T.Examples.Bitblast.Build.CertHelpers.chunksHints_append,
        LeanQbe.T.Examples.Bitblast.Build.CertHelpers.chunksHints_append,
        ← $h1Id, ← $h2Id, ← $h3Id, ← $h4Id])
    let tailCmds ← mkEmitBundleCmds isa target lt baExtId maxB
      emitFns emitHints (← `("bv_solve_bytes_arisca")) baCertId (mkIdent `ba) none none hintsSeq
    elabCommands (modDefs ++ step1 ++ step2 ++ tailCmds)

private meta def hybKeys : List Name :=
  [`isa, `target, `layout, `legalTarget, `labelClean,
   `baCert, `baMod, `baExt, `baHintsEq, `fullCert, `fullInlMod, `kissatHintsEq,
   `coreLC, `coreOracle, `artLC, `artOracle, `emitFns, `emitHints, `exactBound]

/-- Declares the hybrid CEC deduplicated-Kissat linked certificate and its verification tail. -/
syntax "def_hyb_linked_cert " ("(" ident " := " term ")")* : command

elab_rules : command
  | `(command| def_hyb_linked_cert $[($ks:ident := $vs:term)]*) => do
    let kvs ← parseKvs "def_hyb_linked_cert" hybKeys ks vs
    let r := reqTerm "def_hyb_linked_cert" kvs
    let rId := reqIdent "def_hyb_linked_cert" kvs
    let isa ← r `isa; let target ← r `target; let layout ← r `layout
    let lt ← r `legalTarget; let hcl ← r `labelClean
    let baCert ← r `baCert; let baMod ← r `baMod; let baExt ← r `baExt
    let baHintsEq ← r `baHintsEq
    let fullCert ← r `fullCert; let fullInlMod ← r `fullInlMod
    let kissatHintsEq ← r `kissatHintsEq
    let coreLC ← r `coreLC; let coreOr ← rId `coreOracle
    let artLC ← r `artLC; let artOr ← rId `artOracle
    let emitFns ← r `emitFns; let emitHints ← r `emitHints
    let exactBound ← r `exactBound
    let kNoMulId := mkIdent `kissatNoMul128Chunks
    let baKModId := mkIdent `baKMod
    let baKCecCoreModId := mkIdent `baKCecCoreMod
    let hybModId := mkIdent `cecHybMod
    let hybChunksId := mkIdent `cecHybChunks
    let hLinkId := mkIdent `h_cecHyb_link
    let hModFnsId := mkIdent `h_cecHyb_mod_fns
    let hybCertId := mkIdent `cecHybCert
    let fId := mkIdent `f; let hfId := mkIdent `hf; let h11Id := mkIdent `h11
    let fnId := mkIdent `fn
    let cecCoreFnsId := mkIdent `LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns
    let cDropAt := hybHelpersId "checkChunksExt_dropAt_of_chunks"
    let cMonoAll := hybHelpersId "checkChunksExt_mono_of_all"
    let cTakeDropFns := hybHelpersId "take_drop_chunksFns_eq"
    let cTakeDropHints := hybHelpersId "take_drop_chunksHints_eq"
    let cKissatFilter := hybHelpersId "kissat_inl_filter_u64_mul128"
    let cDropBound := hybHelpersId "chunksMaxBound_dropAt_le"
    let cBaKOf := hybLinkId "cecBaKModOf"
    let cHybPlanMod := hybLinkId "cecHybPlanLinkedMod"
    let coreMonoTac ← mkHybMonoTac cMonoAll coreLC
    let artMonoTac ← mkHybMonoTac cMonoAll artLC
    let sHybChunks ← mkSimpLemma hybChunksId
    let sKNoMul ← mkSimpLemma kNoMulId
    let sHybCert ← mkSimpLemma hybCertId
    let sEmitHints ← mkSimpLemma emitHints
    let sHybMod ← mkSimpLemma hybModId
    let sHybPlan ← mkSimpLemma cHybPlanMod
    let sHybModOf ← mkSimpLemma (hybLinkId "cecHybLinkedModOf")
    let sBaKOf ← mkSimpLemma cBaKOf
    let sNoMulOf ← mkSimpLemma (hybLinkId "kissatNoMul128ModOf")
    let sBaMod ← mkSimpLemma baMod
    let sFullInl ← mkSimpLemma fullInlMod
    let sModLink ← mkSimpLemma (mkIdent `LeanQbe.T.Module.link)
    let sHybM ← mkSimpLemma (mkIdent `LeanQbe.T.Examples.Cec.Src.HybModule.cecHybModule)
    let sHybF ← mkSimpLemma (mkIdent `LeanQbe.T.Examples.Cec.Src.HybModule.cecHybFns)
    let cecCoreModId := mkIdent `LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule
    let cecArtModId := mkIdent `LeanQbe.T.Examples.Cec.Build.cecArtModule
    let sCoreM ← mkSimpLemma cecCoreModId
    let sArtM ← mkSimpLemma cecArtModId
    let rwModFns ← mkRwRule hModFnsId
    let rwH11 ← mkRwRule h11Id
    let preDefs : Array (TSyntax `command) := #[
      ← `(command|
        @[expose] noncomputable def $kNoMulId :
            List (LeanQbe.T.CompiledChunk $target $lt [] 0) :=
          List.take 10 ($fullCert).chunks ++ List.drop 11 ($fullCert).chunks),
      ← `(command|
        @[expose] def $baKModId : LeanQbe.T.Module := $cBaKOf $fullInlMod),
      ← `(command|
        @[expose] def $baKCecCoreModId : LeanQbe.T.Module :=
          { fns := ($baKModId).fns ++ $cecCoreFnsId,
            externs := ($baKModId).externs, exits := [] }),
      ← `(command|
        @[expose] def $hybModId : LeanQbe.T.Module := $cHybPlanMod),
      ← `(command|
        @[expose] noncomputable def $hybChunksId :
            List (LeanQbe.T.CompiledChunk $target $lt [] 0) :=
          ($baCert).chunks ++ $kNoMulId ++ ($coreLC).chunks ++ ($artLC).chunks),
      ← `(command|
        theorem $hLinkId : LeanQbe.T.checkLinkList $layout $baExt $hybChunksId = true := by
          apply LeanQbe.T.checkLinkList_of_checkChunksExt _ (by t_kernel_rfl)
          refine LeanQbe.T.Examples.Bitblast.Build.LinkedElab.checkChunksExt_append4
            $baExt ($baCert).chunks $kNoMulId ($coreLC).chunks ($artLC).chunks ?_ ?_ ?_ ?_
          · exact (LeanQbe.T.checkLinkList_parts ($baCert).linkCheck).1
          · exact $cDropAt ($fullCert).chunks 10 (of_decide_eq_true (by t_kernel_rfl))
              (LeanQbe.T.checkLinkList_parts ($fullCert).linkCheck).1
              (List.nodup_append.mp
                (LeanQbe.T.checkLinkList_parts ($fullCert).linkCheck).2.2.2.1).1
              (LeanQbe.T.chunksNextExt $baExt ($baCert).chunks) (by t_kernel_rfl)
          · $coreMonoTac
          · $artMonoTac),
      ← `(command|
        private theorem $hModFnsId :
            ($hybModId).fns =
              (($baMod).fns ++
                  (List.filter (fun $fnId => ($fnId).name != "u64_mul128") ($fullInlMod).fns)) ++
                ($cecCoreModId).fns ++ ($cecArtModId).fns := by
          dsimp only [$sHybMod, $sHybPlan, $sHybModOf, $sBaKOf, $sNoMulOf,
            $sModLink, $sHybM, $sHybF, $sBaMod, $sFullInl, $sCoreM, $sArtM]
          rw [← List.append_assoc]),
      ← `(command|
        @[expose] noncomputable def $hybCertId :
            LeanQbe.T.LinkedCert $target $layout $lt $hcl
              $hybModId $baExt [] 0 34816 :=
          { chunks := $hybChunksId
            linkCheck := $hLinkId
            fns_eq := by
              dsimp only [$sHybChunks, $sKNoMul]
              rw [$rwModFns, LeanQbe.T.chunksFns_append, LeanQbe.T.chunksFns_append,
                LeanQbe.T.chunksFns_append, ← ($baCert).fns_eq,
                $cTakeDropFns (k := 10) (by t_kernel_rfl),
                ← ($fullCert).fns_eq]
              have $h11Id : (10 + 1 : Nat) = 11 := rfl
              rw [$rwH11]
              dsimp only [$sFullInl]
              rw [← $cKissatFilter, ← ($coreLC).fns_eq, ← ($artLC).fns_eq]
            supportsAll := by
              refine LeanQbe.T.Examples.Bitblast.Build.LinkedElab.supportsAll_append4
                $hModFnsId ($baCert).supportsAll ?_ ($coreLC).supportsAll ($artLC).supportsAll
              intro $fId $hfId
              exact ($fullCert).supportsAll $fId (List.mem_filter.mp $hfId).1
            maxBound_le := by
              dsimp only [$sHybChunks, $sKNoMul]
              exact LeanQbe.T.Examples.Bitblast.Build.LinkedElab.chunksMaxBound_append4_le
                ($baCert).maxBound_le
                ($cDropBound ($fullCert).chunks 10 ($fullCert).maxBound_le)
                ($coreLC).maxBound_le ($artLC).maxBound_le
                ⟨by decide, by decide, by decide, by decide⟩ })
    ]
    let ofSegsS ← mkSimpLemma (mkIdent `LeanQbe.T.LinkedCert.ofSegs)
    let sCoreLC ← mkSimpLemma coreLC
    let sArtLC ← mkSimpLemma artLC
    let hCoreId := mkIdent `hCore
    let hArtId := mkIdent `hArt
    let coreHintsM := mkIdent (Name.str coreOr.getId "hints")
    let artHintsM := mkIdent (Name.str artOr.getId "hints")
    let hintsSeq ← `(Lean.Parser.Tactic.tacticSeq|
      have $hCoreId : $coreHintsM = LeanQbe.T.chunksHints ($coreLC).chunks := by
        dsimp only [$sCoreLC, $ofSegsS]
        kb_hints_unfold $coreOr
      have $hArtId : $artHintsM = LeanQbe.T.chunksHints ($artLC).chunks := by
        dsimp only [$sArtLC, $ofSegsS]
        kb_hints_unfold $artOr
      dsimp only [$sEmitHints, $sHybCert, $sHybChunks, $sKNoMul]
      rw [LeanQbe.T.Examples.Bitblast.Build.CertHelpers.chunksHints_append,
        LeanQbe.T.Examples.Bitblast.Build.CertHelpers.chunksHints_append,
        LeanQbe.T.Examples.Bitblast.Build.CertHelpers.chunksHints_append,
        ← $baHintsEq,
        $cTakeDropHints (k := 10) (by t_kernel_rfl)]
      have $h11Id : (10 + 1 : Nat) = 11 := rfl
      rw [$rwH11, ← $kissatHintsEq, ← $hCoreId, ← $hArtId])
    let tailCmds ← mkEmitBundleCmds isa target lt baExt (← `(34816))
      emitFns emitHints (← `("cec_check_bytes_hybrid")) hybCertId (mkIdent `cecHyb)
      (some exactBound) none hintsSeq
    elabCommands (preDefs ++ tailCmds)

private meta def dotName (parts : List String) : Name :=
  parts.foldl Name.str .anonymous

private meta def kbLinkedKeys : List Name :=
  [`arch, `isa, `target, `layout, `legalTarget, `labelClean, `dirSize, `kissatHintsEq]

/-- Declares the modular `Kissat + Bitblast` linked certificate (`kbCert`), `kb_fns_eq`,
`kb_bound_le`, `h_kissat_hints`, `kb_hints_eq`, and `kb_emit_eq` for an ISA. -/
syntax "def_kb_linked_cert " ("(" ident " := " term ")")* : command

elab_rules : command
  | `(command| def_kb_linked_cert $[($ks:ident := $vs:term)]*) => do
    let kvs ← parseKvs "def_kb_linked_cert" kbLinkedKeys ks vs
    let r := reqTerm "def_kb_linked_cert" kvs
    let rId := reqIdent "def_kb_linked_cert" kvs
    let archTag := (← rId `arch).getId.toString
    let isa ← r `isa; let target ← r `target; let layout ← r `layout
    let lt ← r `legalTarget; let hcl ← r `labelClean
    let dirSize ← r `dirSize; let kissatHintsEq ← r `kissatHintsEq
    let kBuild := fun p => mkIdent (dotName (["LeanQbe", "T", "Examples", "Kissat", "Build",
      archTag] ++ p))
    let bBuild := fun p => mkIdent (dotName (["LeanQbe", "T", "Examples", "Bitblast", "Build",
      archTag] ++ p))
    let bOr := fun m => mkIdent (dotName ["LeanQbe", "T", "Examples", "Bitblast", "Build",
      "Oracle", archTag, m, "hints"])
    let chId := fun s => mkIdent (Name.str `LeanQbe.T.Examples.Bitblast.Build.CertHelpers s)
    let inlMod := kBuild ["Full", "inlMod"]
    let fullCert := kBuild ["Full", "fullCert"]
    let coreLC := bBuild ["Core", "coreLC"]
    let kEntryLC := bBuild ["KEntry", "kEntryLC"]
    let emitFns := bBuild ["KEmitData", "fns"]
    let emitKissatHints := bBuild ["KEmitData", "kissatHints"]
    let emitHints := bBuild ["KEmitData", "hints"]
    let coreHintsEq := bBuild ["KHints", "S15", "core_hints_eq"]
    let kEntryHintsEq := bBuild ["KHints", "S15", "kEntry_hints_eq"]
    let kissatMod := mkIdent `LeanQbe.T.Examples.Kissat.Src.Full.kissatModule
    let fullPlan := mkIdent `LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan
    let bbCoreFns := mkIdent `LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns
    let bbCoreMod := mkIdent `LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule
    let bbKEntryMod := mkIdent `LeanQbe.T.Examples.Bitblast.Src.Split.bbKEntryModule
    let bbMod := mkIdent `LeanQbe.T.Examples.Bitblast.Src.Split.bitblastModule
    let bvSolveFn := mkIdent `LeanQbe.T.Examples.Bitblast.Src.Split.bvSolveBytesFn
    let kbCoreModId := mkIdent `kbCoreMod; let kbModId := mkIdent `kbMod
    let clAppendDisjId := mkIdent `checkLinkList_append_disj
    let psAppendLt63Id := mkIdent `progSmall_append_lt63
    let disjPredId := mkIdent `disj_of_pred
    let disjSingId := mkIdent `disj_singleton_of_not_contains
    let fullCertCodeLtId := mkIdent `fullCert_code_lt
    let coreLCCodeLtId := mkIdent `coreLC_code_lt
    let kbCoreCodeLtId := mkIdent `kbCore_code_lt
    let kEntryLCCodeLtId := mkIdent `kEntryLC_code_lt
    let hCoreFns := mkIdent `h_kbCore_fns; let hCoreLink := mkIdent `h_kbCore_link
    let kbCoreCertId := mkIdent `kbCoreCert
    let hKbFns := mkIdent `h_kb_fns; let hKbLink := mkIdent `h_kb_link
    let kbCertId := mkIdent `kbCert
    let kbFnsEq := mkIdent `kb_fns_eq; let kbBoundLe := mkIdent `kb_bound_le
    let hKissatHints := mkIdent `h_kissat_hints; let kbHintsEq := mkIdent `kb_hints_eq
    let kbEmitEq := mkIdent `kb_emit_eq
    let coreCmds : Array (TSyntax `command) := #[
      ← `(command| @[expose] def $kbCoreModId : LeanQbe.T.Module :=
        { fns := (($kissatMod).inlinePlan $fullPlan).fns ++ $bbCoreFns,
          externs := [], exits := [] }),
      ← `(command| @[expose] def $kbModId : LeanQbe.T.Module :=
        { fns := (($kissatMod).inlinePlan $fullPlan).fns ++ ($bbMod).fns,
          externs := [], exits := [] }),
      ← `(command| theorem $clAppendDisjId
          {T : LeanQbe.T.Target} {L : LeanQbe.T.TargetLayout T} {lt : LeanQbe.T.LegalTarget}
          {nX : Nat} {ext₀ ext₂ : List (LeanQbe.T.SigEntry × Nat)}
          (c₁ c₂ : List (LeanQbe.T.CompiledChunk T lt [] nX))
          (h₁ : LeanQbe.T.checkLinkList L ext₀ c₁ = true)
          (h₂ : LeanQbe.T.checkLinkList L ext₂ c₂ = true)
          (hext : LeanQbe.T.checkChunksExt (LeanQbe.T.chunksNextExt ext₀ c₁) c₂ = true)
          (hdisj : ∀ s ∈ (LeanQbe.T.chunksFns c₂).map LeanQbe.T.Fn.name,
            s ∉ (LeanQbe.T.chunksFns c₁).map LeanQbe.T.Fn.name)
          (hsmall : L.progSmall (LeanQbe.T.chunksCode (c₁ ++ c₂) ++
            ([] : List LeanQbe.T.Sym).map T.frame.label) = true) :
          LeanQbe.T.checkLinkList L ext₀ (c₁ ++ c₂) = true :=
        $(chId "checkLinkList_append_disj") c₁ c₂ h₁ h₂ hext hdisj hsmall),
      ← `(command| theorem $psAppendLt63Id
          {T : LeanQbe.T.Target} {L : LeanQbe.T.TargetLayout T} {lt : LeanQbe.T.LegalTarget}
          {nX : Nat} (dirSize : T.Directive → Nat)
          (hps : ∀ p, L.progSmall p = decide ((p.map dirSize).sum < 2 ^ 64))
          (c₁ c₂ : List (LeanQbe.T.CompiledChunk T lt [] nX))
          (h1 : (LeanQbe.T.chunksCode c₁ |>.map dirSize).sum < 2 ^ 63)
          (h2 : (LeanQbe.T.chunksCode c₂ |>.map dirSize).sum < 2 ^ 63) :
          L.progSmall (LeanQbe.T.chunksCode (c₁ ++ c₂) ++
            ([] : List LeanQbe.T.Sym).map T.frame.label) = true :=
        $(chId "progSmall_append_lt63") dirSize hps c₁ c₂ h1 h2),
      ← `(command| theorem $disjPredId (p : String → Bool) {fs₁ fs₂ : List LeanQbe.T.Fn}
          (h1 : (fs₁.map LeanQbe.T.Fn.name).all (fun s => !p s) = true)
          (h2 : (fs₂.map LeanQbe.T.Fn.name).all p = true) :
          ∀ s ∈ fs₂.map LeanQbe.T.Fn.name, s ∉ fs₁.map LeanQbe.T.Fn.name :=
        $(chId "disj_of_pred") p h1 h2),
      ← `(command| theorem $disjSingId {fs₁ : List LeanQbe.T.Fn} {f₂ : LeanQbe.T.Fn}
          (h : !(fs₁.map LeanQbe.T.Fn.name).contains f₂.name = true) :
          ∀ s ∈ ([f₂] : List LeanQbe.T.Fn).map LeanQbe.T.Fn.name,
            s ∉ fs₁.map LeanQbe.T.Fn.name :=
        $(chId "disj_singleton_of_not_contains") h),
      ← `(command| theorem $hCoreFns :
          ($kbCoreModId).fns = ($inlMod).fns ++ ($bbCoreMod).fns := rfl),
      ← `(command| private theorem $fullCertCodeLtId :
          ((LeanQbe.T.chunksCode ($fullCert).chunks).map $dirSize).sum < 2 ^ 62 :=
        of_decide_eq_true (by t_kernel_rfl)),
      ← `(command| private theorem $coreLCCodeLtId :
          ((LeanQbe.T.chunksCode ($coreLC).chunks).map $dirSize).sum < 2 ^ 62 :=
        of_decide_eq_true (by t_kernel_rfl)),
      ← `(command| theorem $hCoreLink :
          LeanQbe.T.checkLinkList $layout [] (($fullCert).chunks ++ ($coreLC).chunks) = true := by
        refine $clAppendDisjId ($fullCert).chunks ($coreLC).chunks
          ($fullCert).linkCheck ($coreLC).linkCheck (by t_kernel_rfl) ?_ ?_
        · rw [← ($fullCert).fns_eq, ← ($coreLC).fns_eq]
          exact $disjPredId $(chId "isBvName") (by t_kernel_rfl) (by t_kernel_rfl)
        · exact $psAppendLt63Id $dirSize (fun _ => rfl) _ _
            (Nat.lt_trans $fullCertCodeLtId (by decide))
            (Nat.lt_trans $coreLCCodeLtId (by decide))),
      ← `(command| @[expose] noncomputable def $kbCoreCertId :
          LeanQbe.T.LinkedCert $target $layout $lt $hcl $kbCoreModId [] [] 0 2048 :=
        ($fullCert).append $coreLC $hCoreFns $hCoreLink),
      ← `(command| theorem $kbCoreCodeLtId :
          ((LeanQbe.T.chunksCode ($kbCoreCertId).chunks).map $dirSize).sum < 2 ^ 63 := by
        have hsum :
            ((LeanQbe.T.chunksCode ($kbCoreCertId).chunks).map $dirSize).sum =
              ((LeanQbe.T.chunksCode ($fullCert).chunks).map $dirSize).sum +
                ((LeanQbe.T.chunksCode ($coreLC).chunks).map $dirSize).sum := by
          change ((LeanQbe.T.chunksCode (($fullCert).chunks ++ ($coreLC).chunks)).map
            $dirSize).sum = _
          rw [LeanQbe.T.SegChunks.chunksCode_append, List.map_append, List.sum_append]
        rw [hsum]
        exact Nat.lt_trans (Nat.add_lt_add $fullCertCodeLtId $coreLCCodeLtId) (by decide)),
      ← `(command| theorem $hKbFns :
          ($kbModId).fns = ($kbCoreModId).fns ++ ($bbKEntryMod).fns := by
        change (($kissatMod).inlinePlan $fullPlan).fns ++ ($bbCoreFns ++ [$bvSolveFn]) =
          ((($kissatMod).inlinePlan $fullPlan).fns ++ $bbCoreFns) ++ [$bvSolveFn]
        exact (List.append_assoc _ _ _).symm),
      ← `(command| private theorem $kEntryLCCodeLtId :
          ((LeanQbe.T.chunksCode ($kEntryLC).chunks).map $dirSize).sum < 2 ^ 63 :=
        of_decide_eq_true (by t_kernel_rfl)),
      ← `(command| theorem $hKbLink :
          LeanQbe.T.checkLinkList $layout [] (($kbCoreCertId).chunks ++ ($kEntryLC).chunks) =
            true := by
        refine $clAppendDisjId ($kbCoreCertId).chunks ($kEntryLC).chunks
          ($kbCoreCertId).linkCheck ($kEntryLC).linkCheck (by t_kernel_rfl) ?_ ?_
        · rw [← ($kbCoreCertId).fns_eq, ← ($kEntryLC).fns_eq]
          change ∀ s ∈ ([$bvSolveFn] : List LeanQbe.T.Fn).map LeanQbe.T.Fn.name,
            s ∉ ($kbCoreModId).fns.map LeanQbe.T.Fn.name
          exact $disjSingId (by t_kernel_rfl)
        · exact $psAppendLt63Id $dirSize (fun _ => rfl) _ _
            $kbCoreCodeLtId $kEntryLCCodeLtId),
      ← `(command| @[expose] noncomputable def $kbCertId :
          LeanQbe.T.LinkedCert $target $layout $lt $hcl $kbModId [] [] 0 2048 :=
        ($kbCoreCertId).append $kEntryLC $hKbFns $hKbLink),
      ← `(command| theorem $kbFnsEq : $emitFns = LeanQbe.T.chunksFns ($kbCertId).chunks := by
        have h0 : $emitFns = ($kbModId).fns := by
          change ((($kissatMod).inlinePlan $fullPlan).fns ++ $bbCoreFns) ++ [$bvSolveFn] =
            (($kissatMod).inlinePlan $fullPlan).fns ++ ($bbCoreFns ++ [$bvSolveFn])
          exact List.append_assoc _ _ _
        rw [h0]
        exact ($kbCertId).fns_eq),
      ← `(command| theorem $kbBoundLe : ($kbCertId).bound "bv_solve_bytes" ≤ 2048 :=
        ($kbCertId).bound_le_max "bv_solve_bytes")
    ]
    elabCommands coreCmds
    let hintsCmds : Array (TSyntax `command) := #[
      ← `(command| theorem $hKissatHints :
          $emitKissatHints = LeanQbe.T.chunksHints ($fullCert).chunks :=
        $kissatHintsEq),
      ← `(command| theorem $kbHintsEq :
          $emitHints = LeanQbe.T.chunksHints ($kbCertId).chunks := by
        have h1 : $emitHints = $emitKissatHints ++ ($(bOr "Core") ++ $(bOr "KEntry")) := by
          change ($emitKissatHints ++ $(bOr "Core")) ++ $(bOr "KEntry") = _
          exact List.append_assoc _ _ _
        have h2 : ($kbCertId).chunks = ($kbCoreCertId).chunks ++ ($kEntryLC).chunks := rfl
        have h3 : ($kbCoreCertId).chunks = ($fullCert).chunks ++ ($coreLC).chunks := rfl
        rw [h1, h2, h3, LeanQbe.T.Examples.Bitblast.Build.CertHelpers.chunksHints_append,
          LeanQbe.T.Examples.Bitblast.Build.CertHelpers.chunksHints_append, List.append_assoc,
          $(← mkRwRule hKissatHints)]
        have htail : $(bOr "Core") ++ $(bOr "KEntry") =
            LeanQbe.T.chunksHints ($coreLC).chunks ++
              LeanQbe.T.chunksHints ($kEntryLC).chunks := by
          rw [$(← mkRwRule coreHintsEq), $(← mkRwRule kEntryHintsEq)]
          rfl
        rw [htail]),
      ← `(command| theorem $kbEmitEq :
          LeanQbe.T.compileModule $isa $lt ($target).frame.raBytes [] [] 0
              $emitFns $emitHints =
            Except.ok (($kbCertId).code, ($kbCertId).bounds) := by
        rw [$(← mkRwRule kbFnsEq), $(← mkRwRule kbHintsEq)]
        exact ($kbCertId).compiled.compileModule_eq)
    ]
    elabCommands hintsCmds

end CommandElab

end

end LeanQbe.T.Examples.Bitblast.Build.LinkedElab
