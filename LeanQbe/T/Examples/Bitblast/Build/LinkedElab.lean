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
    rw [cert.fns_eq]
    exact h1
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
  | cons c rest ih =>
    show chunksNextExt acc ((c :: rest) ++ cs₂) = _
    rw [List.cons_append]
    dsimp only [chunksNextExt]
    rw [ih]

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
  rw [checkChunksExt_append, checkChunksExt_append, checkChunksExt_append,
    h₁, chunksNextExt_append, h₂, chunksNextExt_append, chunksNextExt_append, h₃, h₄]
  rfl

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
  rw [List.mem_append, List.mem_append, List.mem_append] at hf
  rcases hf with ((hf | hf) | hf) | hf
  · exact h₁ f hf
  · exact h₂ f hf
  · exact h₃ f hf
  · exact h₄ f hf

end

section CommandElab

open Lean Elab Command

private meta abbrev KvList := Array (String × Term)
private meta abbrev SubstList := Array (String × Syntax)

private meta def parseKvs (cmd : String) (allowed : String)
    (ks : TSyntaxArray `ident) (vs : TSyntaxArray `term) : CommandElabM KvList := do
  let allowedList := allowed.splitOn " "
  let mut out : KvList := #[]
  for kStx in ks, v in vs do
    let k := kStx.getId.toString
    if !allowedList.contains k then
      throwErrorAt kStx "{cmd}: unknown option '{k}'"
    if out.any (·.1 == k) then
      throwErrorAt kStx "{cmd}: duplicate option '{k}'"
    out := out.push (k, v)
  return out

private meta def optTerm (kvs : KvList) (k : String) : Option Term :=
  (kvs.find? (·.1 == k)).map (·.2)

private meta def reqTerm (cmd : String) (kvs : KvList) (k : String) : CommandElabM Term := do
  let some v := optTerm kvs k | throwError "{cmd}: missing required option '{k}'"
  return v

private meta def asIdent (cmd : String) (k : String) (t : Term) : CommandElabM Ident := do
  if t.raw.isIdent then
    return ⟨t.raw⟩
  throwErrorAt t "{cmd}: '{k}' must be an identifier"

private meta def optIdent (cmd : String) (kvs : KvList) (k : String) :
    CommandElabM (Option Ident) := do
  match optTerm kvs k with
  | some t => return some (← asIdent cmd k t)
  | none => return none

private meta def reqIdent (cmd : String) (kvs : KvList) (k : String) : CommandElabM Ident := do
  asIdent cmd k (← reqTerm cmd kvs k)

private meta def mkId (s : String) : Ident :=
  mkIdent (Name.mkSimple s)

private meta def sufId (pfx : Ident) (suffix : String) : Ident :=
  mkId s!"{pfx.getId}{suffix}"

private meta def substTpl (subs : SubstList) (stx : Syntax) : Syntax :=
  Id.run <| stx.replaceM fun node => do
    match node with
    | .ident _ _ (.str .anonymous s) _ =>
      if let some (_, rep) := subs.find? (·.1 == s) then
        return some rep
      return none
    | _ => return none

private meta def elabCmdsTpl (cmds : Array String) (subs : SubstList) :
    CommandElabM Unit := do
  let env ← getEnv
  for cmd in cmds do
    let .ok stx := Parser.runParserCategory env `command cmd "<LinkedElab>"
      | throwError "LinkedElab: failed to parse template command:\n{cmd}"
    elabCommand (substTpl subs stx)

private meta def appendStepCmds
    (hasModExpr : Bool) : Array String :=
  let head := if hasModExpr then
    #["@[expose] def __mod : _root_.LeanQbe.T.Module := __modExpr"]
  else #[]
  head ++ #[
    "theorem __hFns : (__mod).fns = (__prevMod).fns ++ (__segMod).fns := rfl",
    "theorem __hLink : _root_.LeanQbe.T.checkLinkList __layout __ext " ++
      "((__prevCert).chunks ++ (__segCert).chunks) = true := by t_kernel_rfl",
    "@[expose] noncomputable def __cert : _root_.LeanQbe.T.LinkedCert " ++
      "__target __layout __lt __hcl __mod __ext [] 0 __maxB := " ++
      "(__prevCert).append __segCert __hFns __hLink"
  ]

private meta def emitBundlePreHintsCmds (hasExactBound hasLe2048 : Bool) : Array String :=
  let b := #[
    "theorem __fnsEq : __emitFns = _root_.LeanQbe.T.chunksFns (__cert).chunks := (__cert).fns_eq",
    "theorem __boundLe : (__cert).bound __entrySym ≤ __maxB := " ++
      "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bound_le_maxBound __cert __entrySym"
  ]
  let b := if hasExactBound then
    b.push "theorem __boundEq : (__cert).bound __entrySym = __exactBound := by t_kernel_rfl"
  else b
  let b := if hasLe2048 then
    b.push <| "theorem __le2048 : (__cert).bound __entrySym ≤ 2048 := " ++
      "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bound_le_of_eq __boundEq (by decide)"
  else b
  b.push <| "theorem __boundsLe : ((__cert).bounds.all fun p => Nat.ble p.2 __maxB) = true := " ++
    "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bounds_all_ble_maxBound __cert"

private meta def emitBundleEmitEqCmd : String :=
  "theorem __emitEq : _root_.LeanQbe.T.compileModule __isa __lt (__target).frame.raBytes " ++
    "__ext [] 0 __emitFns __emitHints = Except.ok ((__cert).code, (__cert).bounds) := " ++
    "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.compileModule_of_linkedCert " ++
    "__cert __fnsEq __hintsEq"

private meta def mkBundleSubs
    (isa target lt ext maxB emitFns emitHints entrySym : Term)
    (cert pfx : Ident) (exactBound? : Option Term) (le2048? : Option Ident) : SubstList :=
  let base : SubstList := #[
    ("__isa", isa), ("__target", target), ("__lt", lt), ("__ext", ext), ("__maxB", maxB),
    ("__emitFns", emitFns), ("__emitHints", emitHints), ("__entrySym", entrySym),
    ("__cert", cert),
    ("__fnsEq", sufId pfx "_fns_eq"), ("__boundLe", sufId pfx "_bound_le"),
    ("__boundEq", sufId pfx "_bound_eq"), ("__boundsLe", sufId pfx "_bounds_le"),
    ("__hintsEq", sufId pfx "_hints_eq"), ("__emitEq", sufId pfx "_emit_eq")
  ]
  let base := match exactBound? with
    | some eb => base.push ("__exactBound", eb)
    | none => base
  match le2048? with
  | some id => base.push ("__le2048", id)
  | none => base

private meta def appendLinkedKeys : String :=
  "isa target layout legalTarget labelClean ext maxBound " ++
  "mod modExpr prevMod segMod prevCert segCert cert hFns hLink " ++
  "pfx emitFns emitHints entrySym exactBound boundLe2048"

private meta def baKeys : String :=
  "isa target layout legalTarget labelClean " ++
  "ariscaCert ariscaExt ariscaRelinked ariscaWrapper wrapperLC " ++
  "hintsOracle wasmFullOracle coreLC coreOracle coreHintsEq artLC artOracle " ++
  "emitFns emitHints"

private meta def hybKeys : String :=
  "isa target layout legalTarget labelClean " ++
  "baCert baMod baExt baHintsEq fullCert fullInlMod kissatHintsEq " ++
  "coreLC coreOracle artLC artOracle emitFns emitHints exactBound"

private meta def kbLinkedKeys : String :=
  "arch isa target layout legalTarget labelClean dirSize kissatHintsEq"

private meta def elabAppendLinkedCert (ks : TSyntaxArray `ident) (vs : TSyntaxArray `term)
    (hintsSeq : TSyntax `Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
  let kvs ← parseKvs "def_append_linked_cert" appendLinkedKeys ks vs
  let r := reqTerm "def_append_linked_cert" kvs
  let rId := reqIdent "def_append_linked_cert" kvs
  let isa ← r "isa"; let target ← r "target"; let layout ← r "layout"
  let lt ← r "legalTarget"; let hcl ← r "labelClean"; let ext ← r "ext"
  let maxB ← r "maxBound"; let prevMod ← r "prevMod"; let segMod ← r "segMod"
  let prevCert ← r "prevCert"; let segCert ← r "segCert"
  let modId ← rId "mod"; let cert ← rId "cert"; let hFns ← rId "hFns"; let hLink ← rId "hLink"
  let pfx ← rId "pfx"; let emitFns ← r "emitFns"; let emitHints ← r "emitHints"
  let entrySym ← r "entrySym"; let exactBound? := optTerm kvs "exactBound"
  let le2048? ← optIdent "def_append_linked_cert" kvs "boundLe2048"
  let modExpr? := optTerm kvs "modExpr"
  let stepSubs : SubstList := #[
    ("__target", target), ("__layout", layout), ("__lt", lt), ("__hcl", hcl),
    ("__ext", ext), ("__maxB", maxB), ("__prevMod", prevMod), ("__segMod", segMod),
    ("__prevCert", prevCert), ("__segCert", segCert), ("__mod", modId),
    ("__cert", cert), ("__hFns", hFns), ("__hLink", hLink)
  ]
  let stepSubs := match modExpr? with
    | some me => stepSubs.push ("__modExpr", me)
    | none => stepSubs
  let bSubs := mkBundleSubs isa target lt ext maxB emitFns emitHints entrySym
    cert pfx exactBound? le2048?
  elabCmdsTpl (appendStepCmds modExpr?.isSome ++
    emitBundlePreHintsCmds exactBound?.isSome le2048?.isSome) (stepSubs ++ bSubs)
  let hintsEqId := sufId pfx "_hints_eq"
  elabCommand <| ← `(command|
    theorem $hintsEqId : $emitHints = _root_.LeanQbe.T.chunksHints ($cert).chunks := by $hintsSeq)
  elabCmdsTpl #[emitBundleEmitEqCmd] bSubs

private meta def elabBaLinkedCert (ks : TSyntaxArray `ident) (vs : TSyntaxArray `term) :
    CommandElabM Unit := do
  let kvs ← parseKvs "def_ba_linked_cert" baKeys ks vs
  let r := reqTerm "def_ba_linked_cert" kvs
  let rId := reqIdent "def_ba_linked_cert" kvs
  let isa ← r "isa"; let target ← r "target"; let layout ← r "layout"
  let lt ← r "legalTarget"; let hcl ← r "labelClean"
  let ariscaCert ← r "ariscaCert"; let ariscaExt ← r "ariscaExt"
  let ariscaRelinked ← r "ariscaRelinked"; let ariscaWrapper ← r "ariscaWrapper"
  let wrapperLC ← r "wrapperLC"
  let hintsOr ← rId "hintsOracle"; let wfOr ← rId "wasmFullOracle"
  let coreLC ← r "coreLC"; let coreOr ← rId "coreOracle"; let coreHintsEq ← r "coreHintsEq"
  let artLC ← r "artLC"; let artOr ← rId "artOracle"
  let emitFns ← r "emitFns"; let emitHints ← r "emitHints"
  let hostPfx := "_root_.LeanQbe.T.Examples.Arisca.WasmFull"
  let bbPfx := "_root_.LeanQbe.T.Examples.Bitblast.Src"
  let chPfx := "_root_.LeanQbe.T.Examples.Bitblast.Build.CertHelpers"
  let baCom := "_root_.LeanQbe.T.Examples.Bitblast.Build.BaCommon"
  let h1Mod := s!"_root_.{hintsOr.getId}.hints"
  let h2Mod := s!"_root_.{wfOr.getId}.hints"
  let h3Mod := s!"_root_.{coreOr.getId}.hints"
  let h4Mod := s!"_root_.{artOr.getId}.hints"
  let cmds : Array String := #[
    "@[expose] def baExt : List (_root_.LeanQbe.T.SigEntry × Nat) := __ariscaExt",
    s!"@[expose] def baCoreMod : _root_.LeanQbe.T.Module := " ++
      s!"\{ fns := ({hostPfx}.hostAriscaFullMod).fns ++ {bbPfx}.Split.bbCoreFns, " ++
      s!"externs := [{hostPfx}.wasmGuestExtern], exits := [] }",
    s!"@[expose] def baMod : _root_.LeanQbe.T.Module := {bbPfx}.ArtSolver.baHostMod",
    s!"theorem h_baCore_fns : (baCoreMod).fns = " ++
      s!"({hostPfx}.hostAriscaFullMod).fns ++ ({bbPfx}.Split.bbCoreModule).fns := rfl",
    "theorem h_baCore_link : _root_.LeanQbe.T.checkLinkList __layout baExt " ++
      "((__ariscaCert).chunks ++ (__coreLC).chunks) = true := by t_kernel_rfl",
    "@[expose] noncomputable def baCoreCert : _root_.LeanQbe.T.LinkedCert " ++
      "__target __layout __lt __hcl baCoreMod baExt [] 0 32768 := " ++
      "(__ariscaCert).append __coreLC h_baCore_fns h_baCore_link",
    s!"theorem h_ba_fns : (baMod).fns = " ++
      s!"(baCoreMod).fns ++ ({bbPfx}.ArtSolver.bvAriscaModule).fns := rfl",
    "theorem h_ba_link : _root_.LeanQbe.T.checkLinkList __layout baExt " ++
      "((baCoreCert).chunks ++ (__artLC).chunks) = true := by t_kernel_rfl",
    "@[expose] noncomputable def baCert : _root_.LeanQbe.T.LinkedCert " ++
      "__target __layout __lt __hcl baMod baExt [] 0 32768 := " ++
      "(baCoreCert).append __artLC h_ba_fns h_ba_link",
    "theorem ba_fns_eq : __emitFns = _root_.LeanQbe.T.chunksFns (baCert).chunks := (baCert).fns_eq",
    "theorem ba_bound_le : (baCert).bound \"bv_solve_bytes_arisca\" ≤ 32768 := " ++
      "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bound_le_maxBound " ++
      "baCert \"bv_solve_bytes_arisca\"",
    "theorem ba_bounds_le : ((baCert).bounds.all fun p => Nat.ble p.2 32768) = true := " ++
      "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bounds_all_ble_maxBound baCert",
    "theorem ba_hints_eq : __emitHints = _root_.LeanQbe.T.chunksHints (baCert).chunks := by\n" ++
      s!"  have h1 : {h1Mod} = _root_.LeanQbe.T.chunksHints (__ariscaRelinked).chunks := by\n" ++
      "    dsimp only [__ariscaRelinked]\n" ++
      s!"    rw [_root_.LeanQbe.T.Examples.Arisca.Build.CertWasmKit.mkAriscaRelinked_chunks, " ++
      s!"{baCom}.relinkChunkListCover_hints]\n" ++
      "    kb_hints_unfold __hintsOr\n" ++
      s!"  have h2 : {h2Mod} = _root_.LeanQbe.T.chunksHints (__ariscaWrapper).chunks := by\n" ++
      "    dsimp only [__ariscaWrapper, __wrapperLC, _root_.LeanQbe.T.LinkedCert.ofSegs]\n" ++
      "    kb_hints_unfold __wfOr\n" ++
      s!"  have h3 : {h3Mod} = _root_.LeanQbe.T.chunksHints (__coreLC).chunks := by\n" ++
      "    dsimp only [__coreLC, _root_.LeanQbe.T.LinkedCert.ofSegs]\n" ++
      "    exact __coreHintsEq\n" ++
      s!"  have h4 : {h4Mod} = _root_.LeanQbe.T.chunksHints (__artLC).chunks := by\n" ++
      "    dsimp only [__artLC, _root_.LeanQbe.T.LinkedCert.ofSegs]\n" ++
      "    kb_hints_unfold __artOr\n" ++
      "  dsimp only [__emitHints, baCert, baCoreCert, _root_.LeanQbe.T.LinkedCert.append, " ++
      "__ariscaCert]\n" ++
      s!"  rw [{chPfx}.chunksHints_append, {chPfx}.chunksHints_append, " ++
      s!"{chPfx}.chunksHints_append, ← h1, ← h2, ← h3, ← h4]",
    "theorem ba_emit_eq : _root_.LeanQbe.T.compileModule __isa __lt " ++
      "(__target).frame.raBytes baExt [] 0 __emitFns __emitHints = " ++
      "Except.ok ((baCert).code, (baCert).bounds) := " ++
      "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.compileModule_of_linkedCert " ++
      "baCert ba_fns_eq ba_hints_eq"
  ]
  let subs : SubstList := #[
    ("__isa", isa), ("__target", target), ("__layout", layout), ("__lt", lt), ("__hcl", hcl),
    ("__ariscaCert", ariscaCert), ("__ariscaExt", ariscaExt),
    ("__ariscaRelinked", ariscaRelinked), ("__ariscaWrapper", ariscaWrapper),
    ("__wrapperLC", wrapperLC), ("__hintsOr", hintsOr), ("__wfOr", wfOr),
    ("__coreLC", coreLC), ("__coreHintsEq", coreHintsEq),
    ("__artLC", artLC), ("__artOr", artOr),
    ("__emitFns", emitFns), ("__emitHints", emitHints)
  ]
  elabCmdsTpl cmds subs

private meta def hybMonoTacStr (lc : String) : String :=
  let hh := "_root_.LeanQbe.T.Examples.Cec.Build.HybHelpers"
  s!"refine {hh}.checkChunksExt_mono_of_all " ++
    s!"(_root_.LeanQbe.T.checkLinkList_parts ({lc}).linkCheck).1 " ++
    "(of_decide_eq_true (by t_kernel_rfl)) " ++
    s!"(List.nodup_append.mp (_root_.LeanQbe.T.checkLinkList_parts ({lc}).linkCheck).2.2.2.1).1 " ++
    "?_ (by t_kernel_rfl)\n" ++
    s!"    rw [← ({lc}).fns_eq]\n" ++
    "    exact of_decide_eq_true (by t_kernel_rfl)"

private meta def elabHybLinkedCert (ks : TSyntaxArray `ident) (vs : TSyntaxArray `term) :
    CommandElabM Unit := do
  let kvs ← parseKvs "def_hyb_linked_cert" hybKeys ks vs
  let r := reqTerm "def_hyb_linked_cert" kvs
  let rId := reqIdent "def_hyb_linked_cert" kvs
  let isa ← r "isa"; let target ← r "target"; let layout ← r "layout"
  let lt ← r "legalTarget"; let hcl ← r "labelClean"
  let baCert ← r "baCert"; let baMod ← r "baMod"; let baExt ← r "baExt"
  let baHintsEq ← r "baHintsEq"
  let fullCert ← r "fullCert"; let fullInlMod ← r "fullInlMod"
  let kissatHintsEq ← r "kissatHintsEq"
  let coreLC ← r "coreLC"; let coreOr ← rId "coreOracle"
  let artLC ← r "artLC"; let artOr ← rId "artOracle"
  let emitFns ← r "emitFns"; let emitHints ← r "emitHints"
  let exactBound ← r "exactBound"
  let hh := "_root_.LeanQbe.T.Examples.Cec.Build.HybHelpers"
  let hl := "_root_.LeanQbe.T.Examples.Cec.HybLink"
  let chPfx := "_root_.LeanQbe.T.Examples.Bitblast.Build.CertHelpers"
  let cecCoreMod := "_root_.LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule"
  let cecCoreFns := "_root_.LeanQbe.T.Examples.Cec.Src.Module.cecCoreFns"
  let cecArtMod := "_root_.LeanQbe.T.Examples.Cec.Build.cecArtModule"
  let hybSrc := "_root_.LeanQbe.T.Examples.Cec.Src.HybModule"
  let coreHm := s!"_root_.{coreOr.getId}.hints"
  let artHm := s!"_root_.{artOr.getId}.hints"
  let cmds : Array String := #[
    "@[expose] noncomputable def kissatNoMul128Chunks : " ++
      "List (_root_.LeanQbe.T.CompiledChunk __target __lt [] 0) := " ++
      "List.take 10 (__fullCert).chunks ++ List.drop 11 (__fullCert).chunks",
    s!"@[expose] def baKMod : _root_.LeanQbe.T.Module := {hl}.cecBaKModOf __fullInlMod",
    "@[expose] def baKCecCoreMod : _root_.LeanQbe.T.Module := " ++
      s!"\{ fns := (baKMod).fns ++ {cecCoreFns}, externs := (baKMod).externs, exits := [] }",
    s!"@[expose] def cecHybMod : _root_.LeanQbe.T.Module := {hl}.cecHybPlanLinkedMod",
    "@[expose] noncomputable def cecHybChunks : " ++
      "List (_root_.LeanQbe.T.CompiledChunk __target __lt [] 0) := " ++
      "(__baCert).chunks ++ kissatNoMul128Chunks ++ (__coreLC).chunks ++ (__artLC).chunks",
    "theorem h_cecHyb_link : _root_.LeanQbe.T.checkLinkList __layout __baExt " ++
      "cecHybChunks = true := by\n" ++
      "  apply _root_.LeanQbe.T.checkLinkList_of_checkChunksExt _ (by t_kernel_rfl)\n" ++
      "  refine _root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.checkChunksExt_append4 " ++
      "__baExt (__baCert).chunks kissatNoMul128Chunks (__coreLC).chunks (__artLC).chunks " ++
      "?_ ?_ ?_ ?_\n" ++
      "  · exact (_root_.LeanQbe.T.checkLinkList_parts (__baCert).linkCheck).1\n" ++
      s!"  · exact {hh}.checkChunksExt_dropAt_of_chunks (__fullCert).chunks 10 " ++
      "(of_decide_eq_true (by t_kernel_rfl)) " ++
      "(_root_.LeanQbe.T.checkLinkList_parts (__fullCert).linkCheck).1 " ++
      "(List.nodup_append.mp (_root_.LeanQbe.T.checkLinkList_parts " ++
      "(__fullCert).linkCheck).2.2.2.1).1 " ++
      "(_root_.LeanQbe.T.chunksNextExt __baExt (__baCert).chunks) (by t_kernel_rfl)\n" ++
      s!"  · {hybMonoTacStr "__coreLC"}\n" ++
      s!"  · {hybMonoTacStr "__artLC"}",
    "private theorem h_cecHyb_mod_fns : (cecHybMod).fns = ((__baMod).fns ++ " ++
      "(List.filter (fun fn => (fn).name != \"u64_mul128\") (__fullInlMod).fns)) ++ " ++
      s!"({cecCoreMod}).fns ++ ({cecArtMod}).fns := by\n" ++
      s!"  dsimp only [cecHybMod, {hl}.cecHybPlanLinkedMod, {hl}.cecHybLinkedModOf, " ++
      s!"{hl}.cecBaKModOf, {hl}.kissatNoMul128ModOf, _root_.LeanQbe.T.Module.link, " ++
      s!"{hybSrc}.cecHybModule, {hybSrc}.cecHybFns, __baMod, __fullInlMod, " ++
      s!"{cecCoreMod}, {cecArtMod}, " ++
      "_root_.LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan.fullPlan, " ++
      "_root_.LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan]\n" ++
      "  rw [← List.append_assoc]",
    "@[expose] noncomputable def cecHybCert : _root_.LeanQbe.T.LinkedCert " ++
      "__target __layout __lt __hcl cecHybMod __baExt [] 0 34816 := {\n" ++
      "  chunks := cecHybChunks\n  linkCheck := h_cecHyb_link\n  fns_eq := by\n" ++
      "    dsimp only [cecHybChunks, kissatNoMul128Chunks]\n" ++
      "    rw [h_cecHyb_mod_fns, _root_.LeanQbe.T.chunksFns_append, " ++
      "_root_.LeanQbe.T.chunksFns_append, _root_.LeanQbe.T.chunksFns_append, " ++
      s!"← (__baCert).fns_eq, {hh}.take_drop_chunksFns_eq (k := 10) (by t_kernel_rfl), " ++
      "← (__fullCert).fns_eq]\n" ++
      "    have h11 : (10 + 1 : Nat) = 11 := rfl\n" ++
      s!"    rw [h11]; dsimp only [__fullInlMod]; rw [← {hh}.kissat_inl_filter_u64_mul128, " ++
      "← (__coreLC).fns_eq, ← (__artLC).fns_eq]\n  supportsAll := by\n" ++
      "    refine _root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.supportsAll_append4 " ++
      "h_cecHyb_mod_fns (__baCert).supportsAll ?_ (__coreLC).supportsAll " ++
      "(__artLC).supportsAll\n" ++
      "    intro f hf; exact (__fullCert).supportsAll f (List.mem_filter.mp hf).1\n" ++
      "  maxBound_le := by\n" ++
      "    dsimp only [cecHybChunks, kissatNoMul128Chunks]\n" ++
      "    exact _root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.chunksMaxBound_append4_le " ++
      s!"(__baCert).maxBound_le ({hh}.chunksMaxBound_dropAt_le (__fullCert).chunks 10 " ++
      "(__fullCert).maxBound_le) (__coreLC).maxBound_le (__artLC).maxBound_le " ++
      "⟨by decide, by decide, by decide, by decide⟩ }",
    "theorem cecHyb_fns_eq : __emitFns = _root_.LeanQbe.T.chunksFns (cecHybCert).chunks := " ++
      "(cecHybCert).fns_eq",
    "theorem cecHyb_bound_le : (cecHybCert).bound \"cec_check_bytes_hybrid\" ≤ 34816 := " ++
      "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bound_le_maxBound " ++
      "cecHybCert \"cec_check_bytes_hybrid\"",
    "theorem cecHyb_bound_eq : (cecHybCert).bound \"cec_check_bytes_hybrid\" = __exactBound := " ++
      "by t_kernel_rfl",
    "theorem cecHyb_bounds_le : ((cecHybCert).bounds.all fun p => Nat.ble p.2 34816) = true := " ++
      "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.bounds_all_ble_maxBound cecHybCert",
    "theorem cecHyb_hints_eq : __emitHints = " ++
      "_root_.LeanQbe.T.chunksHints (cecHybCert).chunks := by\n" ++
      s!"  have hCore : {coreHm} = _root_.LeanQbe.T.chunksHints (__coreLC).chunks := by\n" ++
      "    dsimp only [__coreLC, _root_.LeanQbe.T.LinkedCert.ofSegs]; kb_hints_unfold __coreOr\n" ++
      s!"  have hArt : {artHm} = _root_.LeanQbe.T.chunksHints (__artLC).chunks := by\n" ++
      "    dsimp only [__artLC, _root_.LeanQbe.T.LinkedCert.ofSegs]; kb_hints_unfold __artOr\n" ++
      "  dsimp only [__emitHints, cecHybCert, cecHybChunks, kissatNoMul128Chunks]\n" ++
      s!"  rw [{chPfx}.chunksHints_append, {chPfx}.chunksHints_append, " ++
      s!"{chPfx}.chunksHints_append, ← __baHintsEq, " ++
      s!"{hh}.take_drop_chunksHints_eq (k := 10) (by t_kernel_rfl)]\n" ++
      "  have h11 : (10 + 1 : Nat) = 11 := rfl\n" ++
      "  rw [h11, ← __kissatHintsEq, ← hCore, ← hArt]",
    "theorem cecHyb_emit_eq : _root_.LeanQbe.T.compileModule __isa __lt " ++
      "(__target).frame.raBytes __baExt [] 0 __emitFns __emitHints = " ++
      "Except.ok ((cecHybCert).code, (cecHybCert).bounds) := " ++
      "_root_.LeanQbe.T.Examples.Bitblast.Build.LinkedElab.compileModule_of_linkedCert " ++
      "cecHybCert cecHyb_fns_eq cecHyb_hints_eq"
  ]
  let subs : SubstList := #[
    ("__isa", isa), ("__target", target), ("__layout", layout), ("__lt", lt), ("__hcl", hcl),
    ("__baCert", baCert), ("__baMod", baMod), ("__baExt", baExt), ("__baHintsEq", baHintsEq),
    ("__fullCert", fullCert), ("__fullInlMod", fullInlMod), ("__kissatHintsEq", kissatHintsEq),
    ("__coreLC", coreLC), ("__coreOr", coreOr), ("__artLC", artLC), ("__artOr", artOr),
    ("__emitFns", emitFns), ("__emitHints", emitHints), ("__exactBound", exactBound)
  ]
  elabCmdsTpl cmds subs

private meta def elabKbLinkedCert (ks : TSyntaxArray `ident) (vs : TSyntaxArray `term) :
    CommandElabM Unit := do
  let kvs ← parseKvs "def_kb_linked_cert" kbLinkedKeys ks vs
  let r := reqTerm "def_kb_linked_cert" kvs
  let rId := reqIdent "def_kb_linked_cert" kvs
  let archTag := (← rId "arch").getId.toString
  let isa ← r "isa"; let target ← r "target"; let layout ← r "layout"
  let lt ← r "legalTarget"; let hcl ← r "labelClean"
  let dirSize ← r "dirSize"; let kissatHintsEq ← r "kissatHintsEq"
  let kb := s!"_root_.LeanQbe.T.Examples.Kissat.Build.{archTag}"
  let bb := s!"_root_.LeanQbe.T.Examples.Bitblast.Build.{archTag}"
  let bo := s!"_root_.LeanQbe.T.Examples.Bitblast.Build.Oracle.{archTag}"
  let ch := "_root_.LeanQbe.T.Examples.Bitblast.Build.CertHelpers"
  let kissatMod := "_root_.LeanQbe.T.Examples.Kissat.Src.Full.kissatModule"
  let fullPlan := "_root_.LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan"
  let bbSplit := "_root_.LeanQbe.T.Examples.Bitblast.Src.Split"
  let bbFull := "_root_.LeanQbe.T.Examples.Bitblast.Src.Full"
  let inlMod := s!"{kb}.Full.inlMod"; let fullCert := s!"{kb}.Full.fullCert"
  let coreLC := s!"{bb}.Core.coreLC"; let kEntryLC := s!"{bb}.KEntry.kEntryLC"
  let emitFns := s!"{bb}.KEmitData.fns"; let emitKH := s!"{bb}.KEmitData.kissatHints"
  let emitHints := s!"{bb}.KEmitData.hints"
  let coreHE := s!"{bb}.KHints.S15.core_hints_eq"
  let kEntryHE := s!"{bb}.KHints.S15.kEntry_hints_eq"
  let bCore := s!"{bo}.Core.hints"; let bKEnt := s!"{bo}.KEntry.hints"
  let ltBase := "(_root_.LeanQbe.T.chunksCode ("
  let cmds : Array String := #[
    s!"@[expose] def kbCoreMod : _root_.LeanQbe.T.Module := " ++
      s!"\{ fns := (({kissatMod}).inlinePlan {fullPlan}).fns ++ {bbSplit}.bbCoreFns, " ++
      "externs := [], exits := [] }",
    s!"@[expose] def kbMod : _root_.LeanQbe.T.Module := " ++
      s!"\{ fns := (({kissatMod}).inlinePlan {fullPlan}).fns ++ ({bbFull}.bitblastModule).fns, " ++
      "externs := [], exits := [] }",
    "theorem checkLinkList_append_disj " ++
      "{T : _root_.LeanQbe.T.Target} {L : _root_.LeanQbe.T.TargetLayout T} " ++
      "{lt : _root_.LeanQbe.T.LegalTarget} {nX : Nat} " ++
      "{ext₀ ext₂ : List (_root_.LeanQbe.T.SigEntry × Nat)} " ++
      "(c₁ c₂ : List (_root_.LeanQbe.T.CompiledChunk T lt [] nX)) " ++
      "(h₁ : _root_.LeanQbe.T.checkLinkList L ext₀ c₁ = true) " ++
      "(h₂ : _root_.LeanQbe.T.checkLinkList L ext₂ c₂ = true) " ++
      "(hext : _root_.LeanQbe.T.checkChunksExt (_root_.LeanQbe.T.chunksNextExt ext₀ c₁) c₂ " ++
      "= true) (hdisj : ∀ s ∈ (_root_.LeanQbe.T.chunksFns c₂).map _root_.LeanQbe.T.Fn.name, " ++
      "s ∉ (_root_.LeanQbe.T.chunksFns c₁).map _root_.LeanQbe.T.Fn.name) " ++
      "(hsmall : L.progSmall (_root_.LeanQbe.T.chunksCode (c₁ ++ c₂) ++ " ++
      "([] : List _root_.LeanQbe.T.Sym).map T.frame.label) = true) : " ++
      "_root_.LeanQbe.T.checkLinkList L ext₀ (c₁ ++ c₂) = true := " ++
      s!"{ch}.checkLinkList_append_disj c₁ c₂ h₁ h₂ hext hdisj hsmall",
    "theorem progSmall_append_lt63 " ++
      "{T : _root_.LeanQbe.T.Target} {L : _root_.LeanQbe.T.TargetLayout T} " ++
      "{lt : _root_.LeanQbe.T.LegalTarget} {nX : Nat} (dirSize : T.Directive → Nat) " ++
      "(hps : ∀ p, L.progSmall p = decide ((p.map dirSize).sum < 2 ^ 64)) " ++
      "(c₁ c₂ : List (_root_.LeanQbe.T.CompiledChunk T lt [] nX)) " ++
      "(h1 : (_root_.LeanQbe.T.chunksCode c₁ |>.map dirSize).sum < 2 ^ 63) " ++
      "(h2 : (_root_.LeanQbe.T.chunksCode c₂ |>.map dirSize).sum < 2 ^ 63) : " ++
      "L.progSmall (_root_.LeanQbe.T.chunksCode (c₁ ++ c₂) ++ " ++
      s!"([] : List _root_.LeanQbe.T.Sym).map T.frame.label) = true := " ++
      s!"{ch}.progSmall_append_lt63 dirSize hps c₁ c₂ h1 h2",
    "theorem disj_of_pred (p : String → Bool) {fs₁ fs₂ : List _root_.LeanQbe.T.Fn} " ++
      "(h1 : (fs₁.map _root_.LeanQbe.T.Fn.name).all (fun s => !p s) = true) " ++
      "(h2 : (fs₂.map _root_.LeanQbe.T.Fn.name).all p = true) : " ++
      "∀ s ∈ fs₂.map _root_.LeanQbe.T.Fn.name, s ∉ fs₁.map _root_.LeanQbe.T.Fn.name := " ++
      s!"{ch}.disj_of_pred p h1 h2",
    "theorem disj_singleton_of_not_contains {fs₁ : List _root_.LeanQbe.T.Fn} " ++
      "{f₂ : _root_.LeanQbe.T.Fn} " ++
      "(h : !(fs₁.map _root_.LeanQbe.T.Fn.name).contains f₂.name = true) : " ++
      "∀ s ∈ ([f₂] : List _root_.LeanQbe.T.Fn).map _root_.LeanQbe.T.Fn.name, " ++
      s!"s ∉ fs₁.map _root_.LeanQbe.T.Fn.name := {ch}.disj_singleton_of_not_contains h",
    s!"theorem h_kbCore_fns : (kbCoreMod).fns = ({inlMod}).fns ++ " ++
      s!"({bbSplit}.bbCoreModule).fns := rfl",
    s!"private theorem fullCert_code_lt : ({ltBase}{fullCert}).chunks).map __dirSize).sum " ++
      "< 2 ^ 62 := of_decide_eq_true (by t_kernel_rfl)",
    s!"private theorem coreLC_code_lt : ({ltBase}{coreLC}).chunks).map __dirSize).sum " ++
      "< 2 ^ 62 := of_decide_eq_true (by t_kernel_rfl)",
    "theorem h_kbCore_link : _root_.LeanQbe.T.checkLinkList __layout [] " ++
      s!"(({fullCert}).chunks ++ ({coreLC}).chunks) = true := by\n" ++
      s!"  refine checkLinkList_append_disj ({fullCert}).chunks ({coreLC}).chunks " ++
      s!"({fullCert}).linkCheck ({coreLC}).linkCheck (by t_kernel_rfl) ?_ ?_\n" ++
      s!"  · rw [← ({fullCert}).fns_eq, ← ({coreLC}).fns_eq]\n" ++
      s!"    exact disj_of_pred {ch}.isBvName (by t_kernel_rfl) (by t_kernel_rfl)\n" ++
      "  · refine progSmall_append_lt63 __dirSize (fun _ => rfl) _ _ ?_ ?_\n" ++
      "    · exact Nat.lt_trans fullCert_code_lt (by decide)\n" ++
      "    · exact Nat.lt_trans coreLC_code_lt (by decide)",
    "@[expose] noncomputable def kbCoreCert : _root_.LeanQbe.T.LinkedCert " ++
      "__target __layout __lt __hcl kbCoreMod [] [] 0 2048 := " ++
      s!"({fullCert}).append {coreLC} h_kbCore_fns h_kbCore_link",
    "theorem kbCore_code_lt : " ++
      "((_root_.LeanQbe.T.chunksCode (kbCoreCert).chunks).map __dirSize).sum < 2 ^ 63 := by\n" ++
      "  have hsum : ((_root_.LeanQbe.T.chunksCode (kbCoreCert).chunks).map __dirSize).sum = " ++
      s!"({ltBase}{fullCert}).chunks).map __dirSize).sum + " ++
      s!"({ltBase}{coreLC}).chunks).map __dirSize).sum := by\n" ++
      s!"    change ((_root_.LeanQbe.T.chunksCode " ++
      s!"(({fullCert}).chunks ++ ({coreLC}).chunks)).map " ++
      "__dirSize).sum = _\n" ++
      "    rw [_root_.LeanQbe.T.SegChunks.chunksCode_append, List.map_append, List.sum_append]\n" ++
      "  rw [hsum]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add fullCert_code_lt coreLC_code_lt) " ++
      "(by decide)",
    s!"theorem h_kb_fns : (kbMod).fns = " ++
      s!"(kbCoreMod).fns ++ ({bbSplit}.bbKEntryModule).fns := by\n" ++
      s!"  change (({kissatMod}).inlinePlan {fullPlan}).fns ++ " ++
      s!"({bbSplit}.bbCoreFns ++ [{bbSplit}.bvSolveBytesFn]) = " ++
      s!"((({kissatMod}).inlinePlan {fullPlan}).fns ++ {bbSplit}.bbCoreFns) ++ " ++
      s!"[{bbSplit}.bvSolveBytesFn]\n  exact (List.append_assoc _ _ _).symm",
    s!"private theorem kEntryLC_code_lt : ({ltBase}{kEntryLC}).chunks).map __dirSize).sum " ++
      "< 2 ^ 63 := of_decide_eq_true (by t_kernel_rfl)",
    "theorem h_kb_link : _root_.LeanQbe.T.checkLinkList __layout [] " ++
      s!"((kbCoreCert).chunks ++ ({kEntryLC}).chunks) = true := by\n" ++
      s!"  refine checkLinkList_append_disj (kbCoreCert).chunks ({kEntryLC}).chunks " ++
      s!"(kbCoreCert).linkCheck ({kEntryLC}).linkCheck (by t_kernel_rfl) ?_ ?_\n" ++
      s!"  · rw [← (kbCoreCert).fns_eq, ← ({kEntryLC}).fns_eq]\n" ++
      s!"    change ∀ s ∈ ([{bbSplit}.bvSolveBytesFn] : List _root_.LeanQbe.T.Fn).map " ++
      "_root_.LeanQbe.T.Fn.name, s ∉ (kbCoreMod).fns.map _root_.LeanQbe.T.Fn.name\n" ++
      "    exact disj_singleton_of_not_contains (by t_kernel_rfl)\n" ++
      "  · refine progSmall_append_lt63 __dirSize (fun _ => rfl) _ _ ?_ ?_\n" ++
      "    · exact kbCore_code_lt\n" ++
      "    · exact kEntryLC_code_lt",
    "@[expose] noncomputable def kbCert : _root_.LeanQbe.T.LinkedCert " ++
      "__target __layout __lt __hcl kbMod [] [] 0 2048 := " ++
      s!"(kbCoreCert).append {kEntryLC} h_kb_fns h_kb_link",
    s!"theorem kb_fns_eq : {emitFns} = _root_.LeanQbe.T.chunksFns (kbCert).chunks := by\n" ++
      s!"  have h0 : {emitFns} = (kbMod).fns := by\n" ++
      s!"    change ((({kissatMod}).inlinePlan {fullPlan}).fns ++ {bbSplit}.bbCoreFns) ++ " ++
      s!"[{bbSplit}.bvSolveBytesFn] = (({kissatMod}).inlinePlan {fullPlan}).fns ++ " ++
      s!"({bbSplit}.bbCoreFns ++ [{bbSplit}.bvSolveBytesFn])\n" ++
      "    exact List.append_assoc _ _ _\n  rw [h0]; exact (kbCert).fns_eq",
    "theorem kb_bound_le : (kbCert).bound \"bv_solve_bytes\" ≤ 2048 := " ++
      "(kbCert).bound_le_max \"bv_solve_bytes\"",
    s!"theorem h_kissat_hints : {emitKH} = _root_.LeanQbe.T.chunksHints ({fullCert}).chunks := " ++
      "__kissatHintsEq",
    s!"theorem kb_hints_eq : {emitHints} = _root_.LeanQbe.T.chunksHints (kbCert).chunks := by\n" ++
      s!"  have h1 : {emitHints} = {emitKH} ++ ({bCore} ++ {bKEnt}) := by\n" ++
      s!"    change ({emitKH} ++ {bCore}) ++ {bKEnt} = _; exact List.append_assoc _ _ _\n" ++
      s!"  have h2 : (kbCert).chunks = (kbCoreCert).chunks ++ ({kEntryLC}).chunks := rfl\n" ++
      s!"  have h3 : (kbCoreCert).chunks = ({fullCert}).chunks ++ ({coreLC}).chunks := rfl\n" ++
      s!"  rw [h1, h2, h3, {ch}.chunksHints_append, {ch}.chunksHints_append, List.append_assoc, " ++
      "h_kissat_hints]\n" ++
      s!"  have htail : {bCore} ++ {bKEnt} = _root_.LeanQbe.T.chunksHints ({coreLC}).chunks ++ " ++
      s!"_root_.LeanQbe.T.chunksHints ({kEntryLC}).chunks := by\n" ++
      s!"    rw [{coreHE}, {kEntryHE}]; rfl\n  rw [htail]",
    "theorem kb_emit_eq : _root_.LeanQbe.T.compileModule __isa __lt (__target).frame.raBytes " ++
      s!"[] [] 0 {emitFns} {emitHints} = Except.ok ((kbCert).code, (kbCert).bounds) := by\n" ++
      "  rw [kb_fns_eq, kb_hints_eq]; exact (kbCert).compiled.compileModule_eq"
  ]
  let subs : SubstList := #[
    ("__isa", isa), ("__target", target), ("__layout", layout), ("__lt", lt), ("__hcl", hcl),
    ("__dirSize", dirSize), ("__kissatHintsEq", kissatHintsEq)
  ]
  elabCmdsTpl cmds subs

public section

/-- Declares an appended `LinkedCert` together with its full emission verification tail. -/
syntax "def_append_linked_cert " ("(" ident " := " term ")")*
    "hints " "by " tacticSeq : command

elab_rules : command
  | `(command| def_append_linked_cert $[($ks:ident := $vs:term)]*
      hints by $hintsSeq:tacticSeq) =>
    elabAppendLinkedCert ks vs hintsSeq

/-- Declares the 2-stage Bitblast+ARiSCA linked certificate and its verification tail. -/
syntax "def_ba_linked_cert " ("(" ident " := " term ")")* : command

elab_rules : command
  | `(command| def_ba_linked_cert $[($ks:ident := $vs:term)]*) =>
    elabBaLinkedCert ks vs

/-- Declares the hybrid CEC deduplicated-Kissat linked certificate and its verification tail. -/
syntax "def_hyb_linked_cert " ("(" ident " := " term ")")* : command

elab_rules : command
  | `(command| def_hyb_linked_cert $[($ks:ident := $vs:term)]*) =>
    elabHybLinkedCert ks vs

/-- Declares the modular `Kissat + Bitblast` linked certificate (`kbCert`), `kb_fns_eq`,
`kb_bound_le`, `h_kissat_hints`, `kb_hints_eq`, and `kb_emit_eq` for an ISA. -/
syntax "def_kb_linked_cert " ("(" ident " := " term ")")* : command

elab_rules : command
  | `(command| def_kb_linked_cert $[($ks:ident := $vs:term)]*) =>
    elabKbLinkedCert ks vs

end

end CommandElab

end LeanQbe.T.Examples.Bitblast.Build.LinkedElab
