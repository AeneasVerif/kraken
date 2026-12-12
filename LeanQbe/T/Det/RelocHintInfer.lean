/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCheck

/-!
# Untrusted CFG `BlockHints` Inference (`LeanQbe.T.Det.RelocHintInfer`)

Pure, computable, kernel-`rfl`-friendly (`0` `sorry`, `0` `unsafe`, `<= std3`) abstract-dataflow
inference of `BlockHints` over compiled `TFlat` CFGs for `Fn.relocCheck`:
- Assigns sequential block-visit IDs `hid` identically to `relocCheckFlatAux`.
- Traverses `.group` entry continuations before loop bodies whenever the continuation allocates no
  nested groups (covering standard C0 `while` loops in a single forward pass), skips recording
  jumps from unreached block bodies so placeholder `.scal .any` values never pollute downstream
  pointer hints, and iterates to a widened fixed point over back-edges.
- Completely **untrusted**: its output is validated by the verified `Fn.relocCheck` checker, so
  adding, removing, or reordering CFG blocks inside C0 functions requires zero manual hint edits
  and zero extra proof burden.
-/

set_option autoImplicit false

namespace LeanQbe.T

@[expose] public section

/-! ## 1. Widened Lattice Join for Block-Parameter Hints -/

/-- Normalize an incoming `RKind` before recording it in a block-parameter hint slot.
When `preserveScalRanges = false` (default, fast pointer-hint mode), collapses all scalar
refinements to `.scal .any` so loop induction variables converge immediately without creating
spurious singleton-range hints. When `preserveScalRanges = true`, keeps small scalar ranges
(`hi ≤ 256`). -/
def normalizeHintKind (preserveScalRanges : Bool := false) : RKind → RKind
  | .scal (.range lo hi s) =>
      if preserveScalRanges && hi ≤ 256 then .scal (.range lo hi s) else .scal .any
  | .scal _ => .scal .any
  | k => k

/-- Widened join on `RKind` for loop/join block-parameter hint inference.
- Preserves identical kinds.
- When `preserveScalRanges = true`, joins small singleton scalar ranges (`hi ≤ 256`) and widens
  growing loop ranges to `.scal .any`.
- Preserves tight bounded pointer offsets (`slack ≤ 8`) within the same region and widens other
  differing pointer bounds to `.ptr r .unbnd`.
- Promotes mixed pointer/scalar joins to `.optPtrOff r`. -/
def joinRKindForHint (preserveScalRanges : Bool) (a b : RKind) : RKind :=
  let a := normalizeHintKind preserveScalRanges a
  let b := normalizeHintKind preserveScalRanges b
  if a == b then a
  else
    match a, b with
    | .scal (.range lo₁ hi₁ s₁), .scal (.range lo₂ hi₂ s₂) =>
        if preserveScalRanges && ScalInfo.le (.range lo₂ hi₂ s₂) (.range lo₁ hi₁ s₁) then
          .scal (.range lo₁ hi₁ s₁)
        else if preserveScalRanges && hi₂ ≤ 256 &&
            ScalInfo.le (.range lo₁ hi₁ s₁) (.range lo₂ hi₂ s₂) then
          .scal (.range lo₂ hi₂ s₂)
        else if preserveScalRanges && lo₁ == hi₁ && lo₂ == hi₂ && hi₁ ≤ 256 && hi₂ ≤ 256 then
          let lo := min lo₁ lo₂
          let hi := max hi₁ hi₂
          let diff := if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂
          .scal (.range lo hi diff)
        else .scal .any
    | .ptr r₁ (.bnd lo₁ sl₁), .ptr r₂ (.bnd lo₂ sl₂) =>
        if r₁ == r₂ then
          let sl := max sl₁ sl₂
          if sl ≤ 8 then .ptr r₁ (.bnd (min lo₁ lo₂) sl) else .ptr r₁ .unbnd
        else .scal .any
    | _, _ =>
        match a.join b with
        | some (.scal _) => .scal .any
        | some (.ptr r (.bnd _ sl)) => if sl ≤ 8 then .ptr r (.bnd 0 sl) else .ptr r .unbnd
        | some (.ptr r .strictInReg) => .ptr r .unbnd
        | some k => k
        | none =>
            match a, b with
            | .ptr r _, .scal _ | .scal _, .ptr r _
            | .hdr r _ _ _, .scal _ | .scal _, .hdr r _ _ _
            | .optPtr r _, .scal _ | .scal _, .optPtr r _
            | .optHdr r _, .scal _ | .scal _, .optHdr r _ => .optPtrOff r
            | _, _ => .scal .any

/-- Join an incoming `RKind` into a bottom-lifted `Option RKind` slot. Returns `(next, changed)`. -/
def joinOptRKind (preserveScalRanges : Bool) (cur : Option RKind) (incoming : RKind) :
    Option RKind × Bool :=
  let inc := normalizeHintKind preserveScalRanges incoming
  match cur with
  | none => (some inc, true)
  | some k =>
      if k == inc then (some k, false)
      else
        let k' := joinRKindForHint preserveScalRanges k inc
        (some k', k' != k)

/-- Join a tuple of jump arguments into a block's current `List (Option RKind)` slot vector. -/
def joinJumpArgs (preserveScalRanges : Bool) (nv : Nat) (env : Trie VarInfo) :
    {ts : List Ty} → List (Option RKind) → Tup (Arg K) ts → List (Option RKind) × Bool
  | [], cur, () => (cur, false)
  | t :: _, [], (a, as) =>
      let ok := (argInfo nv env t a).map (fun vi => normalizeHintKind preserveScalRanges vi.kind)
      let (rest, ch) := joinJumpArgs preserveScalRanges nv env [] as
      (ok :: rest, ok.isSome || ch)
  | t :: _, c :: cs, (a, as) =>
      let (c', ch1) :=
        match argInfo nv env t a with
        | some vi => joinOptRKind preserveScalRanges c vi.kind
        | none => (c, false)
      let (cs', ch2) := joinJumpArgs preserveScalRanges nv env cs as
      (c' :: cs', ch1 || ch2)

/-! ## 2. Block-ID Frame Stack & Structural `.group` Presence Test -/

/-- Per-label entry `(paramTypes, hintId)` mirroring `LabelSpec` without fixed kinds. -/
abbrev LabelIdEntry := List Ty × Nat

/-- Look up label `j` in the inference label-ID frame stack (exact mirror of `lookupLabelSpec`). -/
def lookupLabelId : List (List LabelIdEntry) → Nat → Option LabelIdEntry
  | [], _ => none
  | frame :: rest, j =>
      if j < frame.length then listGet? frame j
      else lookupLabelId rest (j - frame.length)

/-- Build label-ID frame for `sig` at sequential IDs `hid .. hid + sig.length - 1` in reverse
order (exact mirror of `pushLabelSpecs`). -/
def pushLabelIds : List (List Ty) → Nat → List LabelIdEntry → List LabelIdEntry
  | [], _, acc => acc
  | ts :: rest, hid, acc => pushLabelIds rest (hid + 1) ((ts, hid) :: acc)

/-- Fast structural check: true iff `tf` contains any nested `.group` constructor. -/
def hasGroupFlat {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k => hasGroupFlat k
  | .roAddr _ k | .fnAddr _ k => hasGroupFlat k
  | .load _ _ k => hasGroupFlat k
  | .store _ _ k => hasGroupFlat k
  | .call _ _ _ k _ => hasGroupFlat k
  | .callTable _ _ _ _ k | .callInd _ _ _ k => hasGroupFlat k
  | .stackalloc _ _ _ body k => hasGroupFlat body || hasGroupFlat k
  | .jnz _ t e => hasGroupFlat t || hasGroupFlat e
  | .jump _ _ => false
  | .ret _ => false
  | .exit _ _ => false
  | .hlt => false
  | .group _ _ => true

/-! ## 3. Single-Pass Abstract Dataflow Inference over `TFlat` -/

/-- Accumulated per-block parameter hint slots (`none` = unreached / bottom). -/
abbrev HintAcc := Trie (List (Option RKind))

/-- Resolve current `RKind`s for block `hid` (defaulting unvisited slots to `.scal .any`). -/
def resolveBlockKinds (acc : HintAcc) (hid : Nat) (ts : List Ty) : List RKind :=
  match acc.find? hid with
  | some opts =>
      if opts.length == ts.length then opts.map fun o => o.getD (.scal .any)
      else ts.map fun _ => .scal .any
  | none => ts.map fun _ => .scal .any

/-- Record a jump's argument kinds into `acc` at block `hid`. -/
def recordJumpHint (preserveScalRanges : Bool) (nv : Nat) (env : Trie VarInfo) (hid : Nat)
    {ts : List Ty} (args : Tup (Arg K) ts) (acc : HintAcc) (changed : Bool) :
    HintAcc × Bool :=
  match acc.find? hid with
  | none =>
      let (next, _) := joinJumpArgs preserveScalRanges nv env (ts.map fun _ => none) args
      (acc.insert hid next, true)
  | some cur =>
      let (next, ch) := joinJumpArgs preserveScalRanges nv env cur args
      if ch then (acc.insert hid next, true) else (acc, changed)

mutual
/-- Fast structural `hid` counter for skipping unreached block bodies without losing exact
sequential `hid` alignment with `relocCheckFlatAux`. -/
def countHidsFlat {rs : List Ty} (hid : Nat) : TFlat rs → Nat
  | .let_ _ k => countHidsFlat hid k
  | .roAddr _ k | .fnAddr _ k => countHidsFlat hid k
  | .load _ _ k => countHidsFlat hid k
  | .store _ _ k => countHidsFlat hid k
  | .call _ _ _ k _ => countHidsFlat hid k
  | .callTable _ _ _ _ k | .callInd _ _ _ k => countHidsFlat hid k
  | .stackalloc _ _ _ body k => countHidsFlat (countHidsFlat hid body) k
  | .jnz _ t e => countHidsFlat (countHidsFlat hid t) e
  | .jump _ _ => hid
  | .ret _ => hid
  | .exit _ _ => hid
  | .hlt => hid
  | .group (sig := bsig) bodies k =>
      countHidsFlat (countHidsBlocks (hid + bsig.length) bodies) k

def countHidsBlocks {rs : List Ty} (hid : Nat) : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | [], .nil => hid
  | _ :: _, .cons b rest => countHidsBlocks (countHidsFlat hid b) rest
end

mutual
/-- One forward inference pass over `TFlat rs`, threading sequential `hid`, accumulated `HintAcc`,
and a convergence flag `changed`. Mirrors `relocCheckFlatAux`'s exact `hid` assignment and branch
refinements, skipping unreached block bodies until at least one jump reaches them. -/
def inferHintFlatPass (cfg : RelocCfg) (sigs : SigLookup) (preserveScalRanges : Bool) {rs : List Ty}
    (ls : List (List LabelIdEntry)) (nv : Nat) (env : Trie VarInfo) (hid : Nat)
    (acc : HintAcc) (changed : Bool) (tf : TFlat rs) : Nat × HintAcc × Bool :=
  match tf with
  | .let_ (ts := ts) op k =>
      let vis :=
        match checkOp cfg nv env op with
        | some v => if v.length == ts.length then v else ts.map fun _ => .ofKind (.scal .any)
        | none => ts.map fun _ => .ofKind (.scal .any)
      inferHintFlatPass cfg sigs preserveScalRanges ls (nv + ts.length)
        (insertVarInfos env nv vis) hid acc changed k
  | .roAddr _ k | .fnAddr _ k =>
      inferHintFlatPass cfg sigs preserveScalRanges ls (nv + 1)
        (env.insert nv (.ofKind (.scal .any))) hid acc changed k
  | .load t a k =>
      let (resK, env') :=
        match argInfo nv env i64 a with
        | some ai =>
            match checkLoadAddr cfg t ai.kind with
            | some (rk, refK?) => (rk, applyAddrRef env (argLevel? nv a) refK?)
            | none => (.scal .any, env)
        | none => (.scal .any, env)
      inferHintFlatPass cfg sigs preserveScalRanges ls (nv + 1)
        (env'.insert nv (.ofKind resK)) hid acc changed k
  | .store (t := t) v a k =>
      let env' :=
        match argInfo nv env t v, argInfo nv env i64 a with
        | some vi, some ai =>
            match checkStoreAddr cfg t vi.kind ai.kind with
            | some refK? => applyAddrRef env (argLevel? nv a) refK?
            | none => env
        | _, _ => env
      inferHintFlatPass cfg sigs preserveScalRanges ls nv env' hid acc changed k
  | .call f bs _ k _ =>
      let rks :=
        match sigs f with
        | some sig =>
            if sig.retKinds.length == bs.length then sig.retKinds
            else bs.map fun _ => .scal .any
        | none => bs.map fun _ => .scal .any
      inferHintFlatPass cfg sigs preserveScalRanges ls (nv + bs.length)
        (insertRKinds env nv rks) hid acc changed k
  | .callTable tbl bs _ _ k =>
      let rks := match inferCallTableRetKinds sigs bs tbl.targets with
        | some ks => ks
        | none => bs.map fun _ => .scal .any
      inferHintFlatPass cfg sigs preserveScalRanges ls (nv + bs.length)
        (insertRKinds env nv rks) hid acc changed k
  | .callInd fn bs _ k =>
      let rks := match argInfo nv env i64 fn with
        | some ⟨.codePtr _ _ _ retKs, _, _, _⟩ =>
            if retKs.length == bs.length then retKs else bs.map fun _ => .scal .any
        | _ => bs.map fun _ => .scal .any
      inferHintFlatPass cfg sigs preserveScalRanges ls (nv + bs.length)
        (insertRKinds env nv rks) hid acc changed k
  | .stackalloc _ _ _ _ _ => (hid, acc, changed)
  | .jnz c t e =>
      match argInfo nv env .bool c with
      | some ci =>
          let envT := applyBranchRefs env ci.trueRefs
          let envF := applyBranchRefs env ci.falseRefs
          let (hid1, acc1, ch1) :=
            inferHintFlatPass cfg sigs preserveScalRanges ls nv envT hid acc changed t
          inferHintFlatPass cfg sigs preserveScalRanges ls nv envF hid1 acc1 ch1 e
      | none =>
          let (hid1, acc1, ch1) :=
            inferHintFlatPass cfg sigs preserveScalRanges ls nv env hid acc changed t
          inferHintFlatPass cfg sigs preserveScalRanges ls nv env hid1 acc1 ch1 e
  | .jump (ts := ts) j args =>
      match lookupLabelId ls j with
      | some (ts', targetHid) =>
          if Ty.listBeq ts' ts then
            let (acc', ch') :=
              recordJumpHint preserveScalRanges nv env targetHid args acc changed
            (hid, acc', ch')
          else (hid, acc, changed)
      | none => (hid, acc, changed)
  | .ret _ => (hid, acc, changed)
  | .exit _ _ => (hid, acc, changed)
  | .hlt => (hid, acc, changed)
  | .group (sig := bsig) bodies k =>
      let frame := pushLabelIds bsig hid []
      let ls' := frame :: ls
      let hid₁ := hid + bsig.length
      if !hasGroupFlat k then
        let (_, acc0, ch0) :=
          inferHintFlatPass cfg sigs preserveScalRanges ls' nv env hid acc changed k
        inferHintBlocksPass cfg sigs preserveScalRanges ls' nv env hid hid₁ acc0 ch0 bodies
      else
        let (hid₂, acc1, ch1) :=
          inferHintBlocksPass cfg sigs preserveScalRanges ls' nv env hid hid₁ acc changed bodies
        inferHintFlatPass cfg sigs preserveScalRanges ls' nv env hid₂ acc1 ch1 k

/-- Visit every block body in `TBlocks rs sig` using current accumulated parameter kinds; unreached
blocks (`acc.find? hintId = none`) advance `curHid` structurally without recording spurious
placeholder jumps. -/
def inferHintBlocksPass (cfg : RelocCfg) (sigs : SigLookup) (preserveScalRanges : Bool)
    {rs : List Ty}
    (ls : List (List LabelIdEntry)) (nv : Nat) (env : Trie VarInfo)
    (hintId curHid : Nat) (acc : HintAcc) (changed : Bool)
    {sig : List (List Ty)} (bs : TBlocks rs sig) : Nat × HintAcc × Bool :=
  match sig, bs with
  | [], .nil => (curHid, acc, changed)
  | ts :: _, .cons b rest =>
      match acc.find? hintId with
      | some _ =>
          let ks := resolveBlockKinds acc hintId ts
          let (nextHid, acc1, ch1) :=
            inferHintFlatPass cfg sigs preserveScalRanges ls (nv + ts.length)
              (insertRKinds env nv ks) curHid acc changed b
          inferHintBlocksPass cfg sigs preserveScalRanges ls nv env (hintId + 1) nextHid acc1 ch1
            rest
      | none =>
          let nextHid := countHidsFlat curHid b
          inferHintBlocksPass cfg sigs preserveScalRanges ls nv env (hintId + 1) nextHid acc changed
            rest
end

/-- Iterate `inferHintFlatPass` until fixed point or `fuel = 0`. -/
def inferFlatFix (cfg : RelocCfg) (sigs : SigLookup) (preserveScalRanges : Bool) {rs : List Ty}
    (nv : Nat) (env : Trie VarInfo) (tf : TFlat rs) : Nat → HintAcc → HintAcc
  | 0, acc => acc
  | fuel + 1, acc =>
      let (_, acc', changed) :=
        inferHintFlatPass cfg sigs preserveScalRanges [] nv env 0 acc false tf
      if changed then inferFlatFix cfg sigs preserveScalRanges nv env tf fuel acc' else acc'

/-- Convert a `HintAcc` trie into a `BlockHints` trie, replacing any unvisited `none` slots with
`.scal .any` and omitting trivial all-`.scal .any` entries. -/
def finalizeHintAcc : HintAcc → BlockHints
  | .empty => .empty
  | .node v l r =>
      let v' :=
        match v with
        | some opts =>
            let ks := opts.map fun o => o.getD (.scal .any)
            if ks.any (fun k => k != .scal .any) then some ks else none
        | none => none
      let l' := finalizeHintAcc l
      let r' := finalizeHintAcc r
      match v', l', r' with
      | none, .empty, .empty => .empty
      | _, _, _ => .node v' l' r'

/-- Untrusted CFG `BlockHints` inference for a single `TFlat` body. -/
def inferBlockHintsFlat (cfg : RelocCfg) (sigs : SigLookup)
    {as rs : List Ty} (sig : RelocSig) (tf : TFlat rs) (maxIter : Nat := 12)
    (preserveScalRanges : Bool := false) : BlockHints :=
  if sig.argKinds.length == as.length && sig.retKinds.length == rs.length then
    let env0 := insertRKinds .empty 0 sig.argKinds
    finalizeHintAcc (inferFlatFix cfg sigs preserveScalRanges as.length env0 tf maxIter .empty)
  else .empty

/-- Untrusted CFG `BlockHints` inference for a `Fn` under `(cfg, sigs, sig)`. -/
def inferBlockHintsFn (cfg : RelocCfg) (sigs : SigLookup) (sig : RelocSig) (fn : Fn)
    (maxIter : Nat := 12) (preserveScalRanges : Bool := false) : BlockHints :=
  inferBlockHintsFlat (as := fn.as) cfg sigs sig (reifyFunc fn.body) maxIter preserveScalRanges

/-- Untrusted CFG `BlockHints` inference for a `Fn` using a `SigTable`. -/
def inferBlockHintsTbl (cfg : RelocCfg) (tbl : SigTable) (fn : Fn)
    (maxIter : Nat := 12) (preserveScalRanges : Bool := false) : BlockHints :=
  match tbl.lookup fn.name with
  | some sig => inferBlockHintsFn cfg tbl.lookup sig fn maxIter preserveScalRanges
  | none => .empty

/-- Build a `Sym → BlockHints` oracle that infers hints on demand for functions in `inferFns`
(falling back to `fallback` for all other functions). -/
def inferHintsForFns (cfg : RelocCfg) (tbl : SigTable) (inferFns : List Fn)
    (fallback : Sym → BlockHints := fun _ => .empty) (maxIter : Nat := 12)
    (preserveScalRanges : Bool := false) : Sym → BlockHints :=
  fun name =>
    match inferFns.find? fun fn => fn.name == name with
    | some fn => inferBlockHintsTbl cfg tbl fn maxIter preserveScalRanges
    | none => fallback name

end

end LeanQbe.T
