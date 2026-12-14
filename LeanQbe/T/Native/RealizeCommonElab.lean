module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FlatLemmas
public meta import Lean
public meta import LeanQbe.T.MainCertSegElab
public meta import LeanQbe.T.MainHints
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.Native.Portable
public meta import LeanQbe.T.FlatLemmas
public meta import LeanQbe.T.AsmV2.ImageCheckElabCore

/-!
# Shared `qbe_realize` Command Elaboration Helpers (`LeanQbe.T.Native.RealizeCommonElab`)

Arch-free command elaborator infrastructure powering `LeanQbe.T.Amd64.Native.RealizeElab` and
`LeanQbe.T.Arm64.Native.RealizeElab`: derives certificate/image/theorem/realization names from
`unitId` (with optional `(name := pfx)` override), runs `linked_seg_cert! ... (hints := live)`,
runs the target image checker, proves ABI cleanliness & reloc/literal cleanliness, and registers
`@[native_realization]` `<base>Real`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Native.RealizeCommonElab

/-- Base case for sharded `List.flatten` membership proofs (`<= std3`). -/
theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

/-- Inductive step for sharded `List.flatten` membership proofs (`<= std3`). -/
theorem forall_mem_cons {α : Type} {P : α → Prop} {a : α} {as : List α}
    (ha : P a) (has : ∀ x ∈ as, P x) : ∀ x ∈ a :: as, P x :=
  fun _ h => match List.mem_cons.mp h with
    | .inl rfl => ha
    | .inr h' => has _ h'

/-- Transport a `Bool` predicate along a sharded `List.flatten` equality (`<= std3`). -/
theorem bool_pred_of_eq {α : Type} (p : α → Bool) {a b : α}
    (heq : a = b) (hb : p b = true) : p a = true :=
  heq ▸ hb

section ChunkLemmas

open LeanQbe.T

/-- Transport `chunksCode` along a chunk-list equality (`<= std3`). -/
theorem chunksCode_eq_of_chunks_eq {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} {cs₁ cs₂ : List (CompiledChunk T lt exits nX)} {p : List T.Directive}
    (hcs : cs₁ = cs₂) (hp : chunksCode cs₂ = p) : chunksCode cs₁ = p :=
  hcs ▸ hp

/-- Base case for chunk-aligned `chunksCode` flattening (`<= std3`). -/
theorem chunksCode_nil_eq_flatten {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} :
    chunksCode ([] : List (CompiledChunk T lt exits nX)) =
      ([] : List (List T.Directive)).flatten :=
  rfl

/-- Grouped-chunk step: `chunksCode g = ds` prepends `ds` onto `tail.flatten` (`<= std3`). -/
theorem chunksCode_append_cons_flatten {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} {g rest : List (CompiledChunk T lt exits nX)} {ds : List T.Directive}
    {tail : List (List T.Directive)}
    (hg : chunksCode g = ds) (hrest : chunksCode rest = tail.flatten) :
    chunksCode (g ++ rest) = (ds :: tail).flatten := by
  rw [SegChunks.chunksCode_append, hg, hrest, List.flatten_cons]

/-- Single-chunk split step: `c.compiled.code = slices.flatten` prepends `slices` (`<= std3`). -/
theorem chunksCode_cons_split_flatten {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} {c : CompiledChunk T lt exits nX} {rest : List (CompiledChunk T lt exits nX)}
    {slices tail : List (List T.Directive)}
    (hc : c.compiled.code = slices.flatten) (hrest : chunksCode rest = tail.flatten) :
    chunksCode (c :: rest) = (slices ++ tail).flatten := by
  change c.compiled.code ++ chunksCode rest = _
  rw [hc, hrest, List.flatten_append]

/-- Position uniqueness of `T.frame.label` in `cert.code` for any zero-exit `LinkedCert`
(`<= std3`, `O(1)` kernel cost without quadratic label-key scanning). -/
theorem linkedCert_code_labelsUnique {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {ext₀ : List (SigEntry × Nat)} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ [] nX maxBound) :
    ∀ (i j : Nat) (l : Sym),
      cert.code[i]? = some (T.frame.label l) →
      cert.code[j]? = some (T.frame.label l) → i = j := by
  have hpart := checkLinkList_parts cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique hcl cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

end ChunkLemmas

meta section

open Lean Elab Command Meta
open LeanQbe.T.AsmV2.ImageCheckElabCore
open scoped LeanQbe.T

/-- Default directive-count threshold above which `qbe_realize` auto-shards image checking. -/
def defaultAutoShardDirThreshold : Nat := 600

/-- Count elements of a kernel-reducible `List` expression in `O(N)` without allocating an element
array and skipping `Kernel.whnf` on already-syntactic `List.cons`/`List.nil` nodes. -/
def countListExpr (e : Lean.Expr) : MetaM (Option Nat) := do
  let mut cur := e.consumeMData
  let mut n : Nat := 0
  while true do
    if cur.isAppOfArity ``List.cons 3 then
      n := n + 1
      cur := (cur.getArg! 2).consumeMData
    else if cur.isAppOfArity ``List.nil 1 then
      return some n
    else
      let w ← match Lean.Kernel.whnf (← getEnv) (← getLCtx) cur with
        | .ok w => pure w.consumeMData
        | .error _ => return none
      if w.isAppOfArity ``List.cons 3 then
        n := n + 1
        cur := (w.getArg! 2).consumeMData
      else if w.isAppOfArity ``List.nil 1 then
        return some n
      else
        return none
  return none

/-- Non-throwing list spine peeler skipping `Kernel.whnf` on syntactic `List.cons`/`List.nil`. -/
def tryPeelList (e : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let mut cur := e.consumeMData
  let mut acc : Array Lean.Expr := #[]
  while true do
    if cur.isAppOfArity ``List.cons 3 then
      acc := acc.push (cur.getArg! 1)
      cur := (cur.getArg! 2).consumeMData
    else if cur.isAppOfArity ``List.nil 1 then
      return some acc
    else
      let w ← match Lean.Kernel.whnf (← getEnv) (← getLCtx) cur with
        | .ok w => pure w.consumeMData
        | .error _ => return none
      if w.isAppOfArity ``List.cons 3 then
        acc := acc.push (w.getArg! 1)
        cur := (w.getArg! 2).consumeMData
      else if w.isAppOfArity ``List.nil 1 then
        return some acc
      else
        return none
  return none

/-- Build `c.compiled.code` for a `CompiledChunk` expression `cE`. -/
def mkChunkCodeExpr (cE : Lean.Expr) : MetaM Lean.Expr := do
  let compiledE ← mkAppM ``LeanQbe.T.CompiledChunk.compiled #[cE]
  mkAppM ``LeanQbe.T.Compiled.code #[compiledE]

/-- Compute `(start, count)` pairs splitting `n` items evenly into `k ≥ 1` slices. -/
def evenSlices (n k : Nat) : Array (Nat × Nat) := Id.run do
  let s := max 1 (min k n)
  let mut out : Array (Nat × Nat) := Array.mkEmpty s
  let mut pos := 0
  for j in [:s] do
    let rem := n - pos
    let remS := s - j
    let cnt := (rem + remS - 1) / remS
    out := out.push (pos, cnt)
    pos := pos + cnt
  return out

/-- Compute target shard count from directive count `nDirs` and optional `(imageShards := k)`. -/
def computeTargetShards (nDirs : Nat) (imageShards? : Option Nat)
    (autoThreshold : Nat := defaultAutoShardDirThreshold) : Nat :=
  match imageShards? with
  | some k => if k ≤ 1 || nDirs == 0 then 1 else min k nDirs
  | none =>
    if nDirs > autoThreshold then
      (nDirs + autoThreshold - 1) / autoThreshold
    else 1

/-- One segment in a chunk-aligned sharding plan over `cert.chunks`. -/
inductive ShardSegment where
  /-- One shard covering `cs` via `chunksCode cs` (zero `List.drop`/`List.take`). -/
  | group (cs : Array Lean.Expr)
  /-- `slices.size ≥ 2` shards slicing a single oversized chunk `c` via `c.compiled.code`. -/
  | split (c : Lean.Expr) (slices : Array (Nat × Nat))
  deriving Inhabited

/-- Number of emitted directive shards contributed by a `ShardSegment`. -/
def ShardSegment.numShards : ShardSegment → Nat
  | .group _ => 1
  | .split _ slices => slices.size

/-- Planned directive sharding strategy for `qbe_realize`. -/
inductive ProgShardPlan where
  | unsharded
  | chunked (targE ltE exitsE nXE chunksE : Lean.Expr) (segs : Array ShardSegment)
  | fallbackSlices (slices : Array (Nat × Nat))
  deriving Inhabited

/-- True iff `plan` requires no sharding. -/
def ProgShardPlan.isUnsharded : ProgShardPlan → Bool
  | .unsharded => true
  | _ => false

/-- Partition `chunks` (with directive counts `counts`) into balanced `ShardSegment`s targeting
`~totalDirs / targetShards` directives per shard, grouping whole `CompiledChunk`s whenever possible
and slicing only individual oversized chunks. -/
def planChunkShards (chunks : Array Lean.Expr) (counts : Array Nat) (targetShards : Nat) :
    Array ShardSegment := Id.run do
  let totalDirs := counts.foldl (· + ·) 0
  let targetPerShard := max 1 ((totalDirs + targetShards - 1) / targetShards)
  let splitThresh := max (targetPerShard + targetPerShard / 4) 1
  if chunks.size == 1 && targetShards ≥ 2 && counts[0]! ≥ 2 then
    return #[.split chunks[0]! (evenSlices counts[0]! (min targetShards counts[0]!))]
  let mut segs : Array ShardSegment := #[]
  let mut cur : Array Lean.Expr := #[]
  let mut curDirs : Nat := 0
  for i in [:chunks.size] do
    let c := chunks[i]!
    let cnt := counts[i]!
    if cnt > splitThresh && cnt ≥ 2 then
      if !cur.isEmpty then
        segs := segs.push (.group cur)
        cur := #[]
        curDirs := 0
      let m := max 2 ((cnt + targetPerShard - 1) / targetPerShard)
      segs := segs.push (.split c (evenSlices cnt m))
    else
      if !cur.isEmpty && cnt > 0 && curDirs + cnt > targetPerShard then
        segs := segs.push (.group cur)
        cur := #[c]
        curDirs := cnt
      else
        cur := cur.push c
        curDirs := curDirs + cnt
  if !cur.isEmpty then
    segs := segs.push (.group cur)
  return segs

/-- Inspect `progE` (preferring `LinkedCert.chunks` for `O(N)` chunk-aligned sharding) and decide
whether and how to shard image verification. -/
def planProgShards (progE : Lean.Expr) (imageShards? : Option Nat)
    (autoThreshold : Nat := defaultAutoShardDirThreshold) : MetaM ProgShardPlan := do
  let progE' := progE.consumeMData
  if progE'.isAppOfArity ``LeanQbe.T.LinkedCert.code 10 then
    let args := progE'.getAppArgs
    let (targE, ltE, exitsE, nXE) := (args[0]!, args[2]!, args[6]!, args[7]!)
    let chunksE := mkAppN (mkConst ``LeanQbe.T.LinkedCert.chunks) args
    if let some chunkEs ← withCurrHeartbeats <| tryPeelList chunksE then
      let mut counts : Array Nat := Array.mkEmpty chunkEs.size
      let mut allCounted := true
      for cE in chunkEs do
        let cCodeE ← withCurrHeartbeats <| mkChunkCodeExpr cE
        match ← withCurrHeartbeats <| countListExpr cCodeE with
        | some n => counts := counts.push n
        | none =>
          allCounted := false
          break
      if allCounted then
        let nDirs := counts.foldl (· + ·) 0
        let targetShards := computeTargetShards nDirs imageShards? autoThreshold
        if targetShards ≤ 1 then
          return .unsharded
        let segs := planChunkShards chunkEs counts targetShards
        let totalShards : Nat := segs.foldl (fun acc s => acc + s.numShards) 0
        if totalShards ≤ 1 then
          return .unsharded
        return .chunked targE ltE exitsE nXE chunksE segs
  let some nDirs ← withCurrHeartbeats <| countListExpr progE
    | throwError "qbe_realize: program does not reduce to a list literal:{indentExpr progE}"
  let targetShards := computeTargetShards nDirs imageShards? autoThreshold
  if targetShards ≤ 1 then
    return .unsharded
  return .fallbackSlices (evenSlices nDirs targetShards)

/-- Emitted shard definitions and structural flattening proof produced by `emitProgShards`. -/
structure EmittedShards where
  dsNames : Array Name
  dsConsts : Array Lean.Expr
  chunksListE : Lean.Expr
  codeEqFlatNm : Name
  deriving Inhabited

/-- Build a proof `baseE = sliceConsts.flatten` from contiguous `mkSliceExpr` slices. -/
private def mkSliceChainProof (dirTy baseE : Lean.Expr) (slices : Array (Nat × Nat))
    (sliceConsts : Array Lean.Expr) : Lean.Expr := Id.run do
  let m := slices.size
  let mut flatPf : Lean.Expr := default
  let mut restE := mkApp (mkConst ``List.nil [.zero]) dirTy
  for revIdx in [:m] do
    let k := m - 1 - revIdx
    let (st, cnt) := slices[k]!
    flatPf := if revIdx == 0 then
      mkApp3 (mkConst ``LeanQbe.T.slice_last_eq [.zero]) dirTy baseE (lit st)
    else
      mkApp6 (mkConst ``LeanQbe.T.slice_cons_eq [.zero])
        dirTy baseE restE (lit st) (lit cnt) flatPf
    restE := mkApp3 (mkConst ``List.append [.zero]) dirTy sliceConsts[k]! restE
  return flatPf

/-- Emit `shardNs.ds0..ds{S-1}` and `shardNs.code_eq_flatten : progE = [ds0, ...].flatten` in
`O(K + S)` kernel work (zero whole-program `List.drop`/`List.take` when `plan` is `.chunked`). -/
def emitProgShards (shardNs : Name) (dirTy progTy progE : Lean.Expr)
    (plan : ProgShardPlan) : MetaM EmittedShards := do
  match plan with
  | .unsharded =>
    throwError "qbe_realize: internal error (emitProgShards called on unsharded plan)"
  | .chunked targE ltE exitsE nXE chunksE segs =>
    let chunkTy := mkAppN (mkConst ``LeanQbe.T.CompiledChunk) #[targE, ltE, exitsE, nXE]
    let mut dsNames : Array Name := #[]
    let mut dsConsts : Array Lean.Expr := #[]
    let mut segRanges : Array (Nat × Nat) := Array.mkEmpty segs.size
    let mut splitCodes : Array (Option Lean.Expr) := Array.mkEmpty segs.size
    for seg in segs do
      match seg with
      | .group cs =>
        let j0 := dsConsts.size
        let gE := LeanQbe.T.mkExprList .one chunkTy cs.toList
        let dsVal := mkAppN (mkConst ``LeanQbe.T.chunksCode) #[targE, ltE, exitsE, nXE, gE]
        let dsNm := shardNs ++ Name.mkSimple s!"ds{j0}"
        withCurrHeartbeats <| addDef dsNm progTy dsVal false (expose := false)
        dsNames := dsNames.push dsNm
        dsConsts := dsConsts.push (mkConst dsNm)
        segRanges := segRanges.push (j0, 1)
        splitCodes := splitCodes.push none
      | .split c slices =>
        let j0 := dsConsts.size
        let cCodeE ← withCurrHeartbeats <| mkChunkCodeExpr c
        let m := slices.size
        for k in [:m] do
          let (st, cnt) := slices[k]!
          let sliceE := LeanQbe.T.mkSliceExpr dirTy cCodeE st cnt (k + 1 == m) .zero
          let dsNm := shardNs ++ Name.mkSimple s!"ds{j0 + k}"
          withCurrHeartbeats <| addDef dsNm progTy sliceE false (expose := false)
          dsNames := dsNames.push dsNm
          dsConsts := dsConsts.push (mkConst dsNm)
        segRanges := segRanges.push (j0, m)
        splitCodes := splitCodes.push (some cCodeE)
    let chunksListE := mkListExpr progTy dsConsts.toList
    let mut restChunksE := mkApp (mkConst ``List.nil [.one]) chunkTy
    let mut tailDsE := mkApp (mkConst ``List.nil [.zero]) progTy
    let mut flatPf := mkAppN (mkConst ``chunksCode_nil_eq_flatten) #[targE, ltE, exitsE, nXE]
    for revIdx in [:segs.size] do
      let sIdx := segs.size - 1 - revIdx
      let (j0, m) := segRanges[sIdx]!
      match segs[sIdx]! with
      | .group cs =>
        let gE := LeanQbe.T.mkExprList .one chunkTy cs.toList
        let dsC := dsConsts[j0]!
        let hg := mkApp2 (mkConst ``Eq.refl [.succ .zero]) progTy dsC
        flatPf := mkAppN (mkConst ``chunksCode_append_cons_flatten)
          #[targE, ltE, exitsE, nXE, gE, restChunksE, dsC, tailDsE, hg, flatPf]
        restChunksE := cs.foldr
          (fun c acc => mkApp3 (mkConst ``List.cons [.one]) chunkTy c acc) restChunksE
        tailDsE := mkApp3 (mkConst ``List.cons [.zero]) progTy dsC tailDsE
      | .split c slices =>
        let cCodeE := splitCodes[sIdx]!.get!
        let sliceConsts := dsConsts.extract j0 (j0 + m)
        let slicesListE := mkListExpr progTy sliceConsts.toList
        let hcPf := mkSliceChainProof dirTy cCodeE slices sliceConsts
        flatPf := mkAppN (mkConst ``chunksCode_cons_split_flatten)
          #[targE, ltE, exitsE, nXE, c, restChunksE, slicesListE, tailDsE, hcPf, flatPf]
        restChunksE := mkApp3 (mkConst ``List.cons [.one]) chunkTy c restChunksE
        tailDsE := sliceConsts.foldr
          (fun d acc => mkApp3 (mkConst ``List.cons [.zero]) progTy d acc) tailDsE
    let listChunkTy := mkApp (mkConst ``List [.one]) chunkTy
    let chunksEqNm := shardNs ++ `chunks_eq
    withCurrHeartbeats <| addDecl (.thmDecl {
      name := chunksEqNm, levelParams := [],
      type := mkApp3 (mkConst ``Eq [.succ .one]) listChunkTy chunksE restChunksE,
      value := mkApp2 (mkConst ``Eq.refl [.succ .one]) listChunkTy chunksE })
    let flatE := mkApp2 (mkConst ``List.flatten [.zero]) dirTy chunksListE
    let fullPf := mkAppN (mkConst ``chunksCode_eq_of_chunks_eq)
      #[targE, ltE, exitsE, nXE, chunksE, restChunksE, flatE, mkConst chunksEqNm, flatPf]
    let codeEqFlatNm := shardNs ++ `code_eq_flatten
    let flatEqTy := mkApp3 (mkConst ``Eq [.succ .zero]) progTy progE flatE
    withCurrHeartbeats <| addThm codeEqFlatNm fullPf (some flatEqTy)
    return { dsNames, dsConsts, chunksListE, codeEqFlatNm }
  | .fallbackSlices slices =>
    let numShards := slices.size
    let mut dsNames : Array Name := Array.mkEmpty numShards
    let mut dsConsts : Array Lean.Expr := Array.mkEmpty numShards
    for j in [:numShards] do
      let (st, cnt) := slices[j]!
      let dsNm := shardNs ++ Name.mkSimple s!"ds{j}"
      let sliceE := LeanQbe.T.mkSliceExpr dirTy progE st cnt (j + 1 == numShards) .zero
      withCurrHeartbeats <| addDef dsNm progTy sliceE false (expose := false)
      dsNames := dsNames.push dsNm
      dsConsts := dsConsts.push (mkConst dsNm)
    let chunksListE := mkListExpr progTy dsConsts.toList
    let flatPf := mkSliceChainProof dirTy progE slices dsConsts
    let codeEqFlatNm := shardNs ++ `code_eq_flatten
    let flatEqTy := mkApp3 (mkConst ``Eq [.succ .zero]) progTy progE
      (mkApp2 (mkConst ``List.flatten [.zero]) dirTy chunksListE)
    withCurrHeartbeats <| addThm codeEqFlatNm flatPf (some flatEqTy)
    return { dsNames, dsConsts, chunksListE, codeEqFlatNm }

/-- Assemble `∀ ds ∈ chunks, predFn ds = true` from per-shard `predFn ds_j = true` proofs. -/
def mkForallMemBoolPf (progTy predFnE : Lean.Expr)
    (dsConsts : Array Lean.Expr) (shardThms : Array Name) : Lean.Expr := Id.run do
  let boolTy := mkConst ``Bool
  let predLam := Lean.mkLambda `ds .default progTy
    (mkApp3 (mkConst ``Eq [.succ .zero]) boolTy (mkApp predFnE (Lean.mkBVar 0))
      (mkConst ``Bool.true))
  let mut tailE := mkApp (mkConst ``List.nil [.zero]) progTy
  let mut pf := mkApp2 (mkConst ``LeanQbe.T.Native.RealizeCommonElab.forall_mem_nil)
    progTy predLam
  for revIdx in [:dsConsts.size] do
    let j := dsConsts.size - 1 - revIdx
    let dsE := dsConsts[j]!
    pf := mkAppN (mkConst ``LeanQbe.T.Native.RealizeCommonElab.forall_mem_cons)
      #[progTy, predLam, dsE, tailE, mkConst shardThms[j]!, pf]
    tailE := mkApp3 (mkConst ``List.cons [.zero]) progTy dsE tailE
  return pf

/-- Prove `predFn progE = true` by checking each shard `ds_j` independently under
`withCurrHeartbeats` and assembling via `flattenThm` + `bool_pred_of_eq`. -/
def emitShardedBoolPred (shardNs : Name) (pfx : String) (dirTy progTy progE : Lean.Expr)
    (predFnNm flattenThmNm : Name) (shards : EmittedShards) : MetaM Name := do
  let predFnE := mkConst predFnNm
  let mut shardThms : Array Name := Array.mkEmpty shards.dsConsts.size
  for j in [:shards.dsConsts.size] do
    let sNm := shardNs ++ Name.mkSimple s!"{pfx}_{j}"
    withCurrHeartbeats <| addEqTrue sNm (mkApp predFnE shards.dsConsts[j]!)
    shardThms := shardThms.push sNm
  let allPf := mkForallMemBoolPf progTy predFnE shards.dsConsts shardThms
  let flatE := mkApp2 (mkConst ``List.flatten [.zero]) dirTy shards.chunksListE
  let flatPf := mkApp2 (mkConst flattenThmNm) shards.chunksListE allPf
  let progNm := shardNs ++ Name.mkSimple s!"{pfx}_prog"
  withCurrHeartbeats <| addThm progNm
    (mkAppN (mkConst ``LeanQbe.T.Native.RealizeCommonElab.bool_pred_of_eq)
      #[progTy, predFnE, progE, flatE, mkConst shards.codeEqFlatNm, flatPf])
  return progNm

/-- Default base identifier prefix derived from `unitId` when `(name := ...)` is omitted. -/
def unitBaseName (unitId : Ident) : String :=
  match unitId.getId.eraseMacroScopes with
  | .str _ s => s
  | n => n.toString

/-- Parsed optional key-value clauses for `qbe_realize`. -/
structure RealizeOptions where
  name? : Option Ident := none
  chunk? : Option Term := none
  staged? : Option Term := none
  cert? : Option Term := none
  imageShards? : Option Nat := none
  deriving Inhabited

/-- Parse optional `(name := ...)`, `(chunkSize := ...)`, `(staged := ...)`, `(cert := ...)`,
and `(imageShards := ...)` clauses for `qbe_realize`. -/
def parseRealizeOptions (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) :
    CommandElabM RealizeOptions := do
  let mut opts : RealizeOptions := {}
  for i in [:optKeys.size] do
    let k := optKeys[i]!.getId.eraseMacroScopes
    let v := optVals[i]!
    match k with
    | `name =>
      unless v.raw.isIdent do
        throwErrorAt v "qbe_realize: `(name := ...)` expects an identifier"
      opts := { opts with name? := some (mkIdentFrom v v.raw.getId) }
    | `chunkSize =>
      opts := { opts with chunk? := some v }
    | `staged =>
      opts := { opts with staged? := some v }
    | `cert =>
      opts := { opts with cert? := some v }
    | `imageShards =>
      let n ← liftTermElabM do
        let e ← Term.elabTerm v (some (mkConst ``Nat))
        Term.synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        let some n ← (Meta.evalNat e).run
          | throwErrorAt v "qbe_realize: `(imageShards := ...)` expects a concrete Nat literal"
        return n
      opts := { opts with imageShards? := some n }
    | _ =>
      throwErrorAt optKeys[i]!
        "qbe_realize: unknown option '{k}'; expected name, chunkSize, staged, cert, imageShards"
  return opts

/-- Emit a public (inside `module`) or private-header theorem proved by `tac`. -/
def emitThm (isMod : Bool) (id : Ident) (ty : Term)
    (tac : TSyntax `Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
  let cmd ← if isMod then `(command| public theorem $id : $ty := by $tac)
    else `(command| theorem $id : $ty := by $tac)
  elabCommand cmd

/-- Emit `@[expose, native_realization] public noncomputable def <realId> : <realTy> := <realVal>`
(or non-`public` outside `module` files). -/
def emitRealDef (isMod : Bool) (realId : Ident) (realTy realVal : Term) :
    CommandElabM Unit := do
  let realCmd ← if isMod then
    `(command| @[expose, native_realization] public noncomputable def $realId : $realTy :=
      $realVal)
  else
    `(command| @[native_realization] noncomputable def $realId : $realTy := $realVal)
  elabCommand realCmd

/-- Target-specific configuration supplied by each architecture's `RealizeElab`. -/
structure RealizeBackend where
  targ : Ident
  layout : Ident
  legalTarget : Ident
  labelClean : Ident
  relSuffix : String
  emitImageAndReal : Bool → Ident → Term → Ident → Ident → Ident → Ident →
    TSyntaxArray `str → Option Nat → CommandElabM Unit

/-- Shared `qbe_realize` elaboration driver: compiles `unitId.mod` via
`linked_seg_cert! ... (hints := live)` (unless `(cert := existingCert)` is supplied),
invokes `B.emitImageAndReal`, and registers `<base>Real`. -/
def elabQbeRealize (B : RealizeBackend) (unitId : Ident) (gs : TSyntaxArray `str)
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) : CommandElabM Unit := do
  let opts ← parseRealizeOptions optKeys optVals
  let base := match opts.name? with
    | some nid => nid.getId.eraseMacroScopes.toString
    | none => unitBaseName unitId
  let imgId := mkIdentFrom unitId (.mkSimple s!"{base}Img")
  let abiId := mkIdentFrom unitId (.mkSimple s!"{base}_abiClean")
  let relId := mkIdentFrom unitId (.mkSimple s!"{base}_{B.relSuffix}")
  let realId := mkIdentFrom unitId (.mkSimple s!"{base}Real")
  let isMod ← do
    let env ← getEnv
    if !env.header.isModule then pure false
    else
      let pubEnv := env.setExporting true
      let uOk ← try
        let nm ← liftCoreM (Lean.resolveGlobalConstNoOverload unitId)
        pure (pubEnv.contains nm)
      catch _ => pure true
      let cOk ← match opts.cert? with
        | some cT =>
          if cT.raw.isIdent then
            try
              let nm ← liftCoreM (Lean.resolveGlobalConstNoOverload (mkIdentFrom cT cT.raw.getId))
              pure (pubEnv.contains nm)
            catch _ => pure true
          else pure true
        | none => pure true
      pure (uOk && cOk)
  let certTerm : Term ← match opts.cert? with
    | some existingCertT => pure existingCertT
    | none =>
      let certId := mkIdentFrom unitId (.mkSimple s!"{base}Cert")
      let cs : Term := opts.chunk?.getD (Syntax.mkNumLit "1")
      let tId := B.targ
      let lId := B.layout
      let ltId := B.legalTarget
      let clId := B.labelClean
      let hintsKey := mkIdent `hints
      let liveId := mkIdent `live
      let csKey := mkIdent `chunkSize
      match opts.staged? with
      | some st =>
        let stagedKey := mkIdent `staged
        elabCommand <| ← `(command|
          open scoped LeanQbe.T in
          linked_seg_cert! $certId $tId $lId $ltId $clId
            (LeanQbe.T.Native.QbeUnit.mod $unitId) ($hintsKey := $liveId) ($csKey := $cs)
            ($stagedKey := $st))
      | none =>
        elabCommand <| ← `(command|
          open scoped LeanQbe.T in
          linked_seg_cert! $certId $tId $lId $ltId $clId
            (LeanQbe.T.Native.QbeUnit.mod $unitId) ($hintsKey := $liveId) ($csKey := $cs))
      pure (certId : Term)
  B.emitImageAndReal isMod unitId certTerm imgId abiId relId realId gs opts.imageShards?

end

end LeanQbe.T.Native.RealizeCommonElab
