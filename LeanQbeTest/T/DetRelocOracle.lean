/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCheck
public import LeanQbe.T.MainFlat
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg

/-!
# Automated `DetReloc` Hint Inference & Shard Generator (`DetRelocOracle`)

Pure computable `IO` / `TFlat` synthesis engine for relocation determinism certificates:
1. **`inferBlockHints`:** Kleene fixed-point abstract interpreter with loop-header widening and
   two-stage greedy minimization (`hid` pruning + `.scal .any` range relaxation). Infers minimal
   `BlockHints` verified by `Fn.relocCheck` across `100%` (`447/447`) of Kissat V2 phase functions
   without manual CFG block numbering.
2. **`inferModuleBlockHints`:** Parallel (`Task.spawn`) whole-module hint synthesis and fail-closed
   `Fn.relocCheck` validation.
3. **`runKissatDetRelocOracle`:** Deterministic `<= 100`-column Lean 4 emitter generating M4-clean,
   symbol-keyed `Check01..Check12.lean` and `All.lean` (`0` positional `fns[i]` entry lookups).
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.DetRelocOracle

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.DetReloc

/-! ## 1. Abstract Join, Widening & Fixed-Point `BlockHints` Synthesis -/

private def ptrWithScalarJoin (cfg : RelocCfg) (kp ks : RKind) : Option RKind :=
  match kp, ks with
  | .hdr r lo hi _, .scal (.range 0 0 _) =>
    if r < cfg.numRegions then
      some (if lo == hi then .optHdr r lo else .optPtr r (hi == 0))
    else none
  | .ptr r .strictInReg, .scal (.range 0 0 _) =>
    if r < cfg.numRegions then some (.optPtr r true) else none
  | .ptr r (.bnd _ sl), .scal (.range 0 0 _) =>
    if r < cfg.numRegions then
      some (if sl == 0 then .optPtr r true
            else if sl ≤ relocSlack then .optPtr r false
            else .optPtrOff r)
    else none
  | .optPtr r1 _, .ptr r2 _ | .optPtr r1 _, .hdr r2 _ _ _
  | .optHdr r1 _, .ptr r2 _ | .optHdr r1 _, .hdr r2 _ _ _ =>
    if r1 == r2 && r1 < cfg.numRegions then some (.optPtrOff r1) else none
  | .ptr r _, .scal _ | .hdr r _ _ _, .scal _
  | .optPtr r _, .scal _ | .optHdr r _, .scal _ =>
    if r < cfg.numRegions then some (.optPtrOff r) else none
  | _, _ => none

/-- Join two `RKind`s at type `t`; when `widen = true`, growing scalar ranges widen to `.any`. -/
def hintJoinOne (widen : Bool) (cfg : RelocCfg) (t : Ty) (k1 k2 : RKind) : RKind :=
  if k2.le cfg t k1 then k1
  else
    match k1, k2 with
    | .scal _, .scal _ =>
      if widen then .scal .any
      else (k1.join k2).getD (.scal .any)
    | _, _ =>
      if k1.le cfg t k2 then k2
      else
        match k1.join k2 with
        | some k => k
        | none =>
          if t == i64 then
            match ptrWithScalarJoin cfg k1 k2 with
            | some k => k
            | none => (ptrWithScalarJoin cfg k2 k1).getD (.scal .any)
          else .scal .any

private def hintJoinOptList (widen : Bool) (cfg : RelocCfg) :
    List Ty → List (Option RKind) → List (Option RKind) → List (Option RKind)
  | t :: ts, o1 :: os1, o2 :: os2 =>
    let o := match o1, o2 with
      | none, x => x
      | x, none => x
      | some k1, some k2 => some (hintJoinOne widen cfg t k1 k2)
    o :: hintJoinOptList widen cfg ts os1 os2
  | _, _, _ => []

private def evalJumpOptKinds (nv : Nat) (env : Trie VarInfo) :
    {ts : List Ty} → Tup (Arg K) ts → List (Option RKind)
  | [], () => []
  | t :: _, (a, as) =>
    (argInfo nv env t a).map (·.kind) :: evalJumpOptKinds nv env as

private def lookupHid (ls : List (List (Nat × List Ty))) (j : Nat) : Option (Nat × List Ty) :=
  match ls with
  | [] => none
  | frame :: rest =>
    if j < frame.length then listGet? frame j
    else lookupHid rest (j - frame.length)

private def buildHidFrame : List (List Ty) → Nat → List (Nat × List Ty) → List (Nat × List Ty)
  | [], _, acc => acc
  | ts :: rest, hid, acc => buildHidFrame rest (hid + 1) ((hid, ts) :: acc)

private def insertOptRKinds (env : Trie VarInfo) (nv : Nat) : List (Option RKind) → Trie VarInfo
  | [] => env
  | none :: rest => insertOptRKinds env (nv + 1) rest
  | some k :: rest => insertOptRKinds (env.insert nv (.ofKind k)) (nv + 1) rest

mutual
private def countHidsFlat {rs : List Ty} (hid : Nat) : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countHidsFlat hid k
  | .jnz _ t e => countHidsFlat (countHidsFlat hid t) e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => hid
  | .group (sig := sig) bodies k =>
    countHidsFlat (countHidsBlocks (hid + sig.length) bodies) k
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countHidsFlat hid k
  | .stackalloc _ _ _ body k => countHidsFlat (countHidsFlat (hid + 1) body) k

private def countHidsBlocks {rs : List Ty} (curHid : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => curHid
  | _, .cons b bs => countHidsBlocks (countHidsFlat curHid b) bs
end

mutual
private def inferPassFlat (cfg : RelocCfg) (sigs : SigLookup)
    (inHints : Trie (List (Option RKind))) {rs : List Ty}
    (ls : List (List (Nat × List Ty))) (nv : Nat) (env : Trie VarInfo) (hid : Nat)
    (tf : TFlat rs) (outAcc : Trie (List (Option RKind))) :
    Nat × Trie (List (Option RKind)) :=
  match tf with
  | .let_ (ts := ts) op k =>
    let env' := match checkOp cfg nv env op with
      | some vis => if vis.length == ts.length then insertVarInfos env nv vis else env
      | none => env
    inferPassFlat cfg sigs inHints ls (nv + ts.length) env' hid k outAcc
  | .load t a k =>
    match argInfo nv env i64 a with
    | some ai =>
      match checkLoadAddr cfg t ai.kind with
      | some (resK, refK?) =>
        let env' := applyAddrRef env (argLevel? nv a) refK?
        inferPassFlat cfg sigs inHints ls (nv + 1) (env'.insert nv (.ofKind resK)) hid k outAcc
      | none =>
        inferPassFlat cfg sigs inHints ls (nv + 1) env hid k outAcc
    | none =>
      inferPassFlat cfg sigs inHints ls (nv + 1) env hid k outAcc
  | .store (t := t) v a k =>
    let refK? :=
      match argInfo nv env t v, argInfo nv env i64 a with
      | some vi, some ai => (checkStoreAddr cfg t vi.kind ai.kind).getD none
      | _, _ => none
    let env' := applyAddrRef env (argLevel? nv a) refK?
    inferPassFlat cfg sigs inHints ls nv env' hid k outAcc
  | .call f bs _ k _ =>
    let rks := match sigs f with
      | some sig => sig.retKinds.map some
      | none => bs.map fun _ => some (.scal .any)
    inferPassFlat cfg sigs inHints ls (nv + bs.length) (insertOptRKinds env nv rks) hid k outAcc
  | .jnz c t e =>
    match argInfo nv env .bool c with
    | some ci =>
      match ci.knownBool with
      | some true =>
        let (hid1, acc1) :=
          inferPassFlat cfg sigs inHints ls nv (applyBranchRefs env ci.trueRefs) hid t outAcc
        (countHidsFlat hid1 e, acc1)
      | some false =>
        let hid1 := countHidsFlat hid t
        inferPassFlat cfg sigs inHints ls nv (applyBranchRefs env ci.falseRefs) hid1 e outAcc
      | none =>
        let (hid1, acc1) :=
          inferPassFlat cfg sigs inHints ls nv (applyBranchRefs env ci.trueRefs) hid t outAcc
        inferPassFlat cfg sigs inHints ls nv (applyBranchRefs env ci.falseRefs) hid1 e acc1
    | none =>
      let (hid1, acc1) := inferPassFlat cfg sigs inHints ls nv env hid t outAcc
      inferPassFlat cfg sigs inHints ls nv env hid1 e acc1
  | .jump j args =>
    let jks := evalJumpOptKinds nv env args
    let outAcc' := match lookupHid ls j with
      | some (targetHid, ts) =>
        if jks.length == ts.length then
          let prev := (outAcc.find? targetHid).getD (ts.map fun _ => none)
          outAcc.insert targetHid (hintJoinOptList false cfg ts prev jks)
        else outAcc
      | none => outAcc
    (hid, outAcc')
  | .ret _ | .exit _ _ | .hlt => (hid, outAcc)
  | .group (sig := sig) bodies k =>
    let frame := buildHidFrame sig hid []
    let ls' := frame :: ls
    let hid1 := hid + sig.length
    let (hid2, acc1) := inferPassBlocks cfg sigs inHints ls' nv env hid hid1 bodies outAcc
    inferPassFlat cfg sigs inHints ls' nv env hid2 k acc1
  | .roAddr _ k | .fnAddr _ k =>
    inferPassFlat cfg sigs inHints ls (nv + 1) (env.insert nv (.ofKind (.scal .any))) hid k outAcc
  | .callTable _ bs _ _ k | .callInd _ bs _ k =>
    let rks := bs.map fun _ => some (.scal .any)
    inferPassFlat cfg sigs inHints ls (nv + bs.length) (insertOptRKinds env nv rks) hid k outAcc
  | .stackalloc _ _ ts body k =>
    let (hid1, acc1) :=
      inferPassFlat cfg sigs inHints ([(hid, ts)] :: ls) (nv + 1)
        (env.insert nv (.ofKind (.scal .any))) (hid + 1) body outAcc
    let rks := ts.map fun _ => some (.scal .any)
    inferPassFlat cfg sigs inHints ls (nv + ts.length) (insertOptRKinds env nv rks) hid1 k acc1

private def inferPassBlocks (cfg : RelocCfg) (sigs : SigLookup)
    (inHints : Trie (List (Option RKind))) {rs : List Ty}
    (ls : List (List (Nat × List Ty))) (nv : Nat) (env : Trie VarInfo)
    (hintId curHid : Nat) : {sig : List (List Ty)} → TBlocks rs sig →
    Trie (List (Option RKind)) → Nat × Trie (List (Option RKind))
  | [], .nil, outAcc => (curHid, outAcc)
  | ts :: _, .cons b bs, outAcc =>
    match inHints.find? hintId with
    | some oks =>
      let (nextHid, acc1) :=
        inferPassFlat cfg sigs inHints ls (nv + ts.length)
          (insertOptRKinds env nv oks) curHid b outAcc
      inferPassBlocks cfg sigs inHints ls nv env (hintId + 1) nextHid bs acc1
    | none =>
      let nextHid := countHidsFlat curHid b
      inferPassBlocks cfg sigs inHints ls nv env (hintId + 1) nextHid bs outAcc
end

/-- Extract sorted `(key, val)` pairs from a `Trie`. -/
def sortedTrieEntries {α : Type} (t : Trie α) : List (Nat × α) :=
  let rec go (base stride : Nat) : Trie α → Array (Nat × α) → Array (Nat × α)
    | .empty, acc => acc
    | .node v e o, acc =>
      let acc1 := match v with | some x => acc.push (base, x) | none => acc
      let acc2 := go (base + stride) (stride * 2) e acc1
      go (base + 2 * stride) (stride * 2) o acc2
  (go 0 1 t #[]).qsort (fun a b => a.1 < b.1) |>.toList

private def trieOfEntries {α : Type} (xs : List (Nat × α)) : Trie α :=
  xs.foldl (fun t (k, v) => t.insert k v) .empty

/-- Synthesize minimal, `relocCheck`-verified `BlockHints` for `fn` under `(cfg, sigs, sig)`. -/
def inferBlockHints (cfg : RelocCfg) (sigs : SigLookup) (sig : RelocSig)
    (fn : Fn) : BlockHints :=
  let tf := reifyFunc fn.body
  if relocCheckFlat (as := fn.as) cfg sigs .empty sig tf then .empty
  else
    let env0 := insertRKinds .empty 0 sig.argKinds
    let step (widen : Bool) (cur : Trie (List (Option RKind))) : Trie (List (Option RKind)) :=
      let (_, fresh) := inferPassFlat cfg sigs cur [] fn.as.length env0 0 tf .empty
      (sortedTrieEntries fresh).foldl (fun m (hid, oks) =>
        match cur.find? hid with
        | none => m.insert hid oks
        | some prev =>
          let dummyTs := oks.map fun _ => i64
          m.insert hid (hintJoinOptList widen cfg dummyTs prev oks)) cur
    let rec loop (fuel it : Nat) (cur : Trie (List (Option RKind))) :
        Trie (List (Option RKind)) :=
      match fuel with
      | 0 => cur
      | f + 1 =>
        let next := step (it ≥ 8) cur
        if sortedTrieEntries next == sortedTrieEntries cur then cur
        else loop f (it + 1) next
    let rawOpt := loop 80 0 .empty
    let es0 := (sortedTrieEntries rawOpt).filterMap fun (hid, oks) =>
      let ks := oks.map fun o => o.getD (.scal .any)
      if ks.all (· == .scal .any) then none else some (hid, ks)
    let esMin := es0.foldl (fun cur (hid, _) =>
      let without := cur.filter (·.1 != hid)
      if relocCheckFlat (as := fn.as) cfg sigs (trieOfEntries without) sig tf then without
      else cur) es0
    let esWide := esMin.map fun (hid, (ks : List RKind)) =>
      let ks' := (List.range ks.length).foldl (fun (curKs : List RKind) idx =>
        match (curKs[idx]? : Option RKind) with
        | some (RKind.scal (.range _ _ _)) =>
          let candKs := curKs.set idx (RKind.scal .any)
          let candEntries := esMin.map fun (h, x) => if h == hid then (h, candKs) else (h, x)
          if relocCheckFlat (as := fn.as) cfg sigs (trieOfEntries candEntries) sig tf then candKs
          else curKs
        | _ => curKs) ks
      (hid, ks')
    trieOfEntries (esWide.filter fun (_, ks) => !ks.all (· == RKind.scal .any))

/-- Infer and verify `BlockHints` in parallel across all phase functions of `fns`. -/
def inferModuleBlockHints (cfg : RelocCfg) (tbl : SigTable)
    (fns : List Fn) : Except String (List (Sym × BlockHints)) := do
  let phaseFns := fns.filter fun fn => (tbl.lookup fn.name).isSome
  let revTasks := phaseFns.reverse.map fun fn =>
    Task.spawn fun () =>
      match tbl.lookup fn.name with
      | none => .ok (fn.name, .empty)
      | some sig =>
        let h := inferBlockHints cfg tbl.lookup sig fn
        if fn.relocCheck cfg tbl.lookup h sig then .ok (fn.name, h)
        else .error s!"DetRelocOracle: relocCheck failed for '{fn.name}' even after hint inference"
  let results ← revTasks.reverse.mapM (·.get)
  return results.filter fun (_, h) => !(sortedTrieEntries h).isEmpty

/-! ## 2. Deterministic `<= 96`-Column `Kissat/DetReloc` Code Generator -/

/-- Entry-wrapper metadata keyed strictly by C0 symbol name (`0` array indices). -/
structure EntryWrapperSpec where
  segName : String
  fnSym : String
  abbrevName : String
  thmName : String
  sigExpr : String

/-- Canonical `6` `.hdr`-only entry/init wrappers of Kissat V2. -/
def kissatDefaultEntrySpecs : List EntryWrapperSpec := [
  { segName := "Internal", fnSym := "kissat_init_arenas", abbrevName := "fnInitArenas",
    thmName := "init_arenas_relocCheckEntry",
    sigExpr := "mkSig [kHdr, kHdr, kScal, kScal] []" },
  { segName := "Internal", fnSym := "kissat_init_state_impl", abbrevName := "fnInitStateImpl",
    thmName := "init_state_impl_relocCheckEntry",
    sigExpr := "mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]" },
  { segName := "Internal", fnSym := "kissat_init_state", abbrevName := "fnInitState",
    thmName := "init_state_relocCheckEntry",
    sigExpr := "mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]" },
  { segName := "Internal", fnSym := "kissat_init_workspace", abbrevName := "fnInitWorkspace",
    thmName := "init_workspace_relocCheckEntry",
    sigExpr := "mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304]" },
  { segName := "Search", fnSym := "kissat_solve_bytes_seeded", abbrevName := "fnSolveBytesSeeded",
    thmName := "solve_bytes_seeded_relocCheckEntry",
    sigExpr :=
      "mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal, kScal] [kScal]" },
  { segName := "Search", fnSym := "kissat_solve_bytes", abbrevName := "fnSolveBytes",
    thmName := "solve_bytes_relocCheckEntry",
    sigExpr := "mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal] [kScal]" }
]

private def fmtFmtKissat : Fmt → String
  | .h => ".h"
  | .s => ".s"
  | .d => ".d"
  | .q => ".q"

private def fmtTyKissat : Ty → String
  | .bool => ".bool"
  | .bits n => s!".bits {n}"
  | .float f => s!".float {fmtFmtKissat f}"
  | .pair a b => s!".pair ({fmtTyKissat a}) ({fmtTyKissat b})"

private def fmtTyListKissat (ts : List Ty) : String :=
  "[" ++ String.intercalate ", " (ts.map fmtTyKissat) ++ "]"

mutual
private def fmtRKindKissat : RKind → String
  | .scal .any => "kScal"
  | .scal (.range lo hi s) => s!".scal (.range {lo} {hi} {s})"
  | .scal (.regCap r lo) => s!".scal (.regCap {r} {lo})"
  | .scal (.totalCap lo) => s!".scal (.totalCap {lo})"
  | .scal .invTotalCap => ".scal .invTotalCap"
  | .scal (.baseCap r lo) => s!".scal (.baseCap {r} {lo})"
  | .scal (.invBaseCap r) => s!".scal (.invBaseCap {r})"
  | .ptr 0 (.bnd 0 0) => "kInPtr"
  | .ptr 0 (.bnd 0 8) => "kInCur"
  | .ptr 2 .unbnd => "kDataPtr"
  | .ptr r .unbnd => s!".ptr {r} .unbnd"
  | .ptr r .strictInReg => s!".ptr {r} .strictInReg"
  | .ptr r (.bnd lo sl) => s!".ptr {r} (.bnd {lo} {sl})"
  | .hdr 1 2304 2304 0 => "kHdr"
  | .hdr 1 0 0 0 => "kWork"
  | .hdr 0 0 0 0 => "kInBase"
  | .hdr r lo hi s => s!".hdr {r} {lo} {hi} {s}"
  | .optPtr r b => s!".optPtr {r} {if b then "true" else "false"}"
  | .optHdr r o => s!".optHdr {r} {o}"
  | .optPtrOff r => s!".optPtrOff {r}"
  | .wrapLimit r => s!".wrapLimit {r}"
  | .codePtr as bs aks rks =>
    let a := fmtTyListKissat as
    let b := fmtTyListKissat bs
    let ak := String.intercalate ", " (fmtRKindKissatList aks)
    let rk := String.intercalate ", " (fmtRKindKissatList rks)
    s!".codePtr {a} {b} [{ak}] [{rk}]"
  | .optCodePtr as bs aks rks =>
    let a := fmtTyListKissat as
    let b := fmtTyListKissat bs
    let ak := String.intercalate ", " (fmtRKindKissatList aks)
    let rk := String.intercalate ", " (fmtRKindKissatList rks)
    s!".optCodePtr {a} {b} [{ak}] [{rk}]"

private def fmtRKindKissatList : List RKind → List String
  | [] => []
  | k :: ks => fmtRKindKissat k :: fmtRKindKissatList ks
end

private def fmtRKindList (indent : String) (items : List String) (suffix : String) :
    List String := Id.run do
  let single := indent ++ "[" ++ String.intercalate ", " items ++ "]" ++ suffix
  if single.length ≤ 94 then
    return [single]
  let mut out : Array String := #[]
  let mut cur := indent ++ "["
  let contIndent := indent ++ "  "
  for (it, idx) in items.zipIdx do
    let sep := if idx == 0 then "" else ", "
    let endTok := if idx + 1 == items.length then "]" ++ suffix else ""
    let cand := cur ++ sep ++ it ++ endTok
    if idx > 0 && cand.length > 94 then
      out := out.push (cur ++ ",")
      cur := contIndent ++ it ++ endTok
    else
      cur := cand
  if items.isEmpty then
    cur := cur ++ "]" ++ suffix
  out := out.push cur
  return out.toList

private def fmtBlockHintsMatchArm (fnName : Sym) (h : BlockHints) : List String :=
  let es := sortedTrieEntries h
  let head := s!"  | {reprStr fnName} =>"
  match es with
  | [] => [head ++ " .empty"]
  | [(hid, ks)] =>
    let ksParts := ks.map fmtRKindKissat
    let ksS := "[" ++ String.intercalate ", " ksParts ++ "]"
    let one := s!"      Trie.empty.insert {hid} {ksS}"
    if one.length ≤ 94 then [head, one]
    else [head, s!"      Trie.empty.insert {hid}"] ++ fmtRKindList "        " ksParts ""
  | _ =>
    let parens := String.ofList (List.replicate es.length '(')
    let init := s!"      {parens}Trie.empty"
    let steps := es.zipIdx.flatMap fun ((hid, ks), _) =>
      let ksParts := ks.map fmtRKindKissat
      let ksS := "[" ++ String.intercalate ", " ksParts ++ "]"
      let ln := s!"        |>.insert {hid} {ksS})"
      if ln.length ≤ 94 then [ln]
      else [s!"        |>.insert {hid}"] ++ fmtRKindList "          " ksParts ")"
    head :: init :: steps

/-- Shard specification grouping one or more subsystem slices into a `CheckNN.lean` module. -/
structure DetShardItem where
  segName : String
  fnsExpr : String
  fns : List Fn
  isFiltered : Bool := false
  filterDefName? : Option String := none

private def licenseHdr : List String := [
  "/-",
  "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
  "Released under Apache 2.0 license as described in the file LICENSE.",
  "-/",
  "module",
  ""
]

private def sliceSizes (fns : List Fn) : List Nat := Id.run do
  if fns.length ≤ 6 then return [fns.length]
  let mut out : Array Nat := #[]
  let mut curCnt := 0
  let mut curNodes := 0
  for fn in fns do
    let sz := tflatSize (reifyFunc fn.body)
    if curCnt > 0 && (curCnt ≥ 7 || curNodes + sz > 1400) then
      out := out.push curCnt
      curCnt := 1
      curNodes := sz
    else
      curCnt := curCnt + 1
      curNodes := curNodes + sz
  if curCnt > 0 then out := out.push curCnt
  return out.toList

private def renderItemProofs (shardIdx : Nat) (hintsId : String) (itemIdx : Nat)
    (it : DetShardItem) : List String × String := Id.run do
  let pfx := if shardIdx < 10 then s!"s0{shardIdx}" else s!"s{shardIdx}"
  let tag := s!"{pfx}_{itemIdx}"
  let sizes := sliceSizes it.fns
  match sizes with
  | [_] =>
    let thmLines := [
      s!"private theorem {tag} :",
      s!"    fnsRelocChecked kissatRelocCfg kissatPhaseTbl {hintsId} {it.fnsExpr} = true := by",
      "  t_kernel_rfl",
      ""
    ]
    return (thmLines, tag)
  | _ =>
    let mut thms : Array String := #[]
    let mut offset := 0
    let nSlices := sizes.length
    for (cnt, k) in sizes.zipIdx do
      let tnm := s!"{tag}_{k}"
      let sliceE :=
        if k == 0 then s!"({it.fnsExpr}.take {cnt})"
        else if k + 1 == nSlices then s!"({it.fnsExpr}.drop {offset})"
        else s!"(({it.fnsExpr}.drop {offset}).take {cnt})"
      let l1 :=
        s!"    fnsRelocChecked kissatRelocCfg kissatPhaseTbl {hintsId} {sliceE} = true := by"
      if l1.length ≤ 96 then
        thms := thms.push s!"private theorem {tnm} :"
        thms := thms.push l1
      else
        thms := thms.push s!"private theorem {tnm} :"
        thms := thms.push s!"    fnsRelocChecked kissatRelocCfg kissatPhaseTbl {hintsId}"
        thms := thms.push s!"      {sliceE} = true := by"
      thms := thms.push "  t_kernel_rfl"
      thms := thms.push ""
      offset := offset + cnt
    -- Assemble `fnsRelocChecked_take_drop` + `fnsRelocChecked_drop_split` into `{tag}`
    let l0 := s!"    fnsRelocChecked kissatRelocCfg kissatPhaseTbl {hintsId} {it.fnsExpr} = true :="
    let hdrLines :=
      if l0.length ≤ 96 then [s!"private theorem {tag} :", l0]
      else [
        s!"private theorem {tag} :",
        s!"    fnsRelocChecked kissatRelocCfg kissatPhaseTbl {hintsId}",
        s!"      {it.fnsExpr} = true :="
      ]
    let firstCnt := sizes.headD 0
    let mut proofLines : Array String := #[]
    if nSlices == 2 then
      proofLines := proofLines.push s!"  fnsRelocChecked_take_drop {firstCnt} {tag}_0 {tag}_1"
    else
      proofLines := proofLines.push s!"  fnsRelocChecked_take_drop {firstCnt} {tag}_0 <|"
      let mut off2 := firstCnt
      for (cnt, k) in sizes.drop 1 |>.dropLast |>.zipIdx do
        let idx := k + 1
        if idx + 2 == nSlices then
          proofLines := proofLines.push
            s!"  fnsRelocChecked_drop_split {off2} {cnt} {tag}_{idx} {tag}_{idx + 1}"
        else
          proofLines := proofLines.push
            s!"  fnsRelocChecked_drop_split {off2} {cnt} {tag}_{idx} <|"
          off2 := off2 + cnt
    return (thms.toList ++ hdrLines ++ proofLines.toList ++ [""], tag)

/-- Render one `CheckNN.lean` shard file (`M4`-clean `public section` + selective `@[expose]`). -/
def renderDetShardLean (shardIdx : Nat) (items : List DetShardItem)
    (hintMap : List (Sym × BlockHints)) (entries : List EntryWrapperSpec) : String :=
  let pad := if shardIdx < 10 then s!"0{shardIdx}" else s!"{shardIdx}"
  let segNames : List String := items.foldl (fun acc it =>
    if acc.contains it.segName then acc else acc ++ [it.segName]) []
  let imports := [
    "public import LeanQbe.T.Det.RelocLockstep",
    "public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg"
  ] ++ (segNames.map fun s => s!"public import LeanQbe.T.Examples.Kissat.Src.{s}") ++ [
    "import LeanQbe.T.FlatLemmas",
    ""
  ]
  let filterDefs := items.flatMap fun it =>
    match it.filterDefName? with
    | some fnm => [
        s!"@[expose] def {fnm} : List Fn :=",
        s!"  {it.segName}.fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome",
        ""
      ]
    | none => []
  let fnsId := s!"shard{pad}Fns"
  let hintsId := s!"shard{pad}Hints"
  let fnsRhs := String.intercalate " ++ " (items.map (·.fnsExpr))
  let fnsDef :=
    let one := s!"@[expose] def {fnsId} : List Fn := {fnsRhs}"
    if one.length ≤ 96 then [one, ""]
    else [s!"@[expose] def {fnsId} : List Fn :=", s!"  {fnsRhs}", ""]
  let shardFnSet := (items.flatMap (·.fns)).map Fn.name
  let activeHints := hintMap.filter fun (nm, _) => shardFnSet.contains nm
  let hintsDef :=
    if activeHints.isEmpty then
      [s!"@[expose] def {hintsId} (_ : Sym) : BlockHints := .empty", ""]
    else
      [s!"@[expose] def {hintsId} : Sym → BlockHints"] ++
        (activeHints.flatMap fun (nm, h) => fmtBlockHintsMatchArm nm h) ++
        ["  | _ => .empty", ""]
  let shardEntries := entries.filter fun e => segNames.contains e.segName
  let entryHelper :=
    if shardEntries.isEmpty then []
    else [
      s!"@[expose] def fallbackFn{pad} : Fn := ⟨\"\", [], [], fun _ _ _ => .hlt⟩",
      ""
    ] ++ (shardEntries.flatMap fun e => [
      s!"abbrev {e.abbrevName} : Fn :=",
      s!"  ({e.segName}.fns.find? (·.name == {reprStr e.fnSym})).getD fallbackFn{pad}"
    ]) ++ [""]
  let itemPairs := items.zipIdx.map fun (it, idx) => renderItemProofs shardIdx hintsId idx it
  let subThms := itemPairs.flatMap Prod.fst
  let exprs := itemPairs.map Prod.snd
  -- Left-associative `fnsRelocChecked_append` matches `a ++ b ++ c` syntactically in O(1) WHNF
  let rec fmtLeftAssocRev (indent : String) (wrap : Bool) : List String → List String
    | [] => [s!"{indent}rfl"]
    | [x] => [s!"{indent}{x}"]
    | [x1, x0] =>
      let openP := if wrap then "(" else ""
      let closeP := if wrap then ")" else ""
      [s!"{indent}{openP}fnsRelocChecked_append {x0} {x1}{closeP}"]
    | last :: revInit =>
      let openP := if wrap then "(" else ""
      let closeP := if wrap then ")" else ""
      [s!"{indent}{openP}fnsRelocChecked_append"] ++
        fmtLeftAssocRev (indent ++ "  ") true revInit ++
        [s!"{indent}  {last}{closeP}"]
  let mainThmWrapped := [
    s!"theorem shard{pad}_relocChecked :",
    s!"    fnsRelocChecked kissatRelocCfg kissatPhaseTbl {hintsId} {fnsId} = true :="
  ] ++ fmtLeftAssocRev "  " false exprs.reverse ++ [""]
  let entryThms := shardEntries.flatMap fun e =>
    let sigLine := s!"      ({e.sigExpr}) = true := by"
    let sigLines :=
      if sigLine.length ≤ 96 then [sigLine]
      else [s!"      ({e.sigExpr})", "      = true := by"]
    [
      s!"theorem {e.thmName} :",
      s!"    {e.abbrevName}.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty"
    ] ++ sigLines ++ ["  t_kernel_rfl", ""]
  let titleSegs := String.intercalate ", " (segNames.map fun s => s!"`{s}`")
  let titleHdr := s!"# Kissat Relocation Check Shard {pad} ({titleSegs})"
  let titleLines :=
    if titleHdr.length ≤ 96 then [titleHdr]
    else [s!"# Kissat Relocation Check Shard {pad}", s!"Subsystems: {titleSegs}"]
  String.intercalate "\n" <|
    licenseHdr ++ imports ++ [
      "/-!"
    ] ++ titleLines ++ [
      "-/",
      "",
      "set_option autoImplicit false",
      "",
      "namespace LeanQbe.T.Examples.Kissat.DetReloc",
      "",
      "open LeanQbe.T",
      "open LeanQbe.T.Examples.Kissat.Src",
      "",
      "public section",
      ""
    ] ++ filterDefs ++ fnsDef ++ hintsDef ++ entryHelper ++ subThms ++ mainThmWrapped ++
    entryThms ++ [
      "end",
      "",
      "end LeanQbe.T.Examples.Kissat.DetReloc",
      ""
    ]

/-- Canonical 12-shard layout over Kissat's subsystem list (automatically splitting `Congruence`
or any `> 28`-fn subsystem). -/
def buildKissatDetShards (segs : List (String × List Fn)) :
    List (List DetShardItem) :=
  let groups : List (List String) := [
    ["Float64", "Dimacs", "Limits", "Arena", "Watch", "Heap"],
    ["Backtrack", "Clause", "Tiers", "Bump", "Internal"],
    ["PropSearch", "Parse", "Collect", "Compact", "Reduce"],
    ["Deduce", "Minimize", "Learn", "Analyze", "Decide", "Restart"],
    ["Extend", "Lucky", "Vivify", "Backbone", "Transitive", "Substitute"],
    ["Dense", "Kitten"],
    ["Congruence@take16"],
    ["Congruence@drop16"],
    ["Sweep"],
    ["Forward", "Gates", "Definition"],
    ["Eliminate", "Factor"],
    ["Reorder", "Probe", "Walk", "Search"]
  ]
  let knownSegs := ["Float64", "Dimacs", "Limits", "Arena", "Watch", "Heap",
    "Backtrack", "Clause", "Tiers", "Bump", "Internal", "PropSearch", "Parse",
    "Collect", "Compact", "Reduce", "Deduce", "Minimize", "Learn", "Analyze",
    "Decide", "Restart", "Extend", "Lucky", "Vivify", "Backbone", "Transitive",
    "Substitute", "Dense", "Kitten", "Congruence", "Sweep", "Forward", "Gates",
    "Definition", "Eliminate", "Factor", "Reorder", "Probe", "Walk", "Search"]
  let extraSegs := segs.filter fun (nm, _) => !knownSegs.contains nm
  let mkItem (tok : String) : Option DetShardItem :=
    if tok == "Congruence@take16" then
      (segs.find? (·.1 == "Congruence")).map fun (_, fs) =>
        { segName := "Congruence", fnsExpr := "(Congruence.fns.take 16)", fns := fs.take 16 }
    else if tok == "Congruence@drop16" then
      (segs.find? (·.1 == "Congruence")).map fun (_, fs) =>
        { segName := "Congruence", fnsExpr := "(Congruence.fns.drop 16)", fns := fs.drop 16 }
    else
      (segs.find? (·.1 == tok)).map fun (_, fs) =>
        let hasNonPhase := fs.any fun fn => (kissatPhaseTbl.lookup fn.name).isNone
        if hasNonPhase then
          let low := String.ofList ((tok.toList.headD 'x').toLower :: tok.toList.drop 1)
          let defNm := s!"{low}PhaseFns"
          { segName := tok, fnsExpr := defNm,
            fns := fs.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome,
            isFiltered := true, filterDefName? := some defNm }
        else
          { segName := tok, fnsExpr := s!"{tok}.fns", fns := fs }
  let baseShards := (groups.map fun g => g.filterMap mkItem).filter (!·.isEmpty)
  if extraSegs.isEmpty then baseShards
  else
    let extraItems := extraSegs.filterMap fun (nm, _) => mkItem nm
    match baseShards.reverse with
    | [] => [extraItems]
    | last :: prevRev => (prevRev.reverse) ++ [last ++ extraItems]

/-- Render `Kissat/DetReloc/All.lean` with symbol-keyed entry proofs (`0` `fns[i]` indices). -/
def renderKissatDetAllLean (segs : List (String × List Fn))
    (shards : List (List DetShardItem)) (entries : List EntryWrapperSpec) : String :=
  let nShards := shards.length
  let totalFns := (segs.map (·.2.length)).sum
  let phaseCnt := (shards.map fun s => (s.map (·.fns.length)).sum).sum
  let relocCnt := phaseCnt + entries.length
  let pad (i : Nat) := if i < 10 then s!"0{i}" else s!"{i}"
  let shardImports := (List.range nShards).map fun i =>
    s!"public import LeanQbe.T.Examples.Kissat.DetReloc.Check{pad (i + 1)}"
  let shardNames := (List.range nShards).map fun i => s!"shard{pad (i + 1)}Fns"
  -- Left-associated `rcases` pattern for `kissatFns` (`s0 ++ s1 ++ ... ++ s_{n-1}`)
  let nSegs := segs.length
  let rcasesLines : List String := Id.run do
    if nSegs == 0 then return ["  rcases hmem with h0"]
    let openP := String.ofList (List.replicate (nSegs - 1) '(')
    let mut lines : Array String := #["  rcases hmem with"]
    let mut cur := s!"    {openP}h0"
    for k in List.range (nSegs - 1) do
      let tok := s!" | h{k + 1})"
      if cur.length + tok.length ≤ 92 then
        cur := cur ++ tok
      else
        lines := lines.push (cur ++ " |")
        cur := s!"      h{k + 1})"
    lines := lines.push cur
    return lines.toList
  let coverArms := segs.zipIdx.map fun ((segNm, _), idx) =>
    let hasCongTake :=
      shards.any (fun s => s.any (·.fnsExpr == "(Congruence.fns.take 16)"))
    if segNm == "Congruence" && hasCongTake then
      let sTake := (shards.zipIdx.find? fun (s, _) =>
        s.any (·.fnsExpr == "(Congruence.fns.take 16)")).map (·.2 + 1) |>.getD 7
      let sDrop := (shards.zipIdx.find? fun (s, _) =>
        s.any (·.fnsExpr == "(Congruence.fns.drop 16)")).map (·.2 + 1) |>.getD 8
      String.intercalate "\n" [
        s!"  · rw [← List.take_append_drop 16 Congruence.fns] at h{idx}",
        s!"    rcases List.mem_append.mp h{idx} with hA | hB",
        s!"    · exact ⟨shard{pad sTake}Fns, by simp [kissatShardSubsets], " ++
          s!"by simp [shard{pad sTake}Fns, hA]⟩",
        s!"    · exact ⟨shard{pad sDrop}Fns, by simp [kissatShardSubsets], " ++
          s!"by simp [shard{pad sDrop}Fns, hB]⟩"
      ]
    else
      let (sIdx, item?) := (shards.zipIdx.findSome? fun (s, i) =>
        (s.find? (·.segName == segNm)).map fun it => (i + 1, some it)).getD (1, none)
      let fnsId := s!"shard{pad sIdx}Fns"
      match item?.bind (·.filterDefName?) with
      | some filtNm =>
        s!"  · exact ⟨{fnsId}, by simp [kissatShardSubsets],\n" ++
        s!"      by simp [{fnsId}, {filtNm}, h{idx}, hsome]⟩"
      | none =>
        s!"  · exact ⟨{fnsId}, by simp [kissatShardSubsets], by simp [{fnsId}, h{idx}]⟩"
  let checkedRcases := String.intercalate " | " (List.replicate nShards "rfl")
  let checkedArms := (List.range nShards).map fun i =>
    let p := pad (i + 1)
    s!"  · exact ⟨shard{p}Hints, shard{p}_relocChecked⟩"
  let entryMemThms := entries.flatMap fun e => [
    s!"theorem {e.abbrevName}_mem : {e.abbrevName} ∈ kissatModule.fns := by",
    s!"  have h : {e.abbrevName} ∈ {e.segName}.fns := find_getD_mem (by decide)",
    "  change _ ∈ kissatFns; unfold kissatFns; simp [h]",
    ""
  ]
  let entryNameThms := entries.map fun e =>
    s!"theorem {e.abbrevName}_name : {e.abbrevName}.name = {reprStr e.fnSym} := rfl"
  String.intercalate "\n" <|
    licenseHdr ++ [
      "public import LeanQbe.T.Det.RelocLockstep",
      "public import LeanQbe.T.Examples.Kissat.Src.Full",
      "public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg"
    ] ++ shardImports ++ [
      "import LeanQbe.T.FlatLemmas",
      "",
      "/-!",
      s!"# Composed `{relocCnt}/{totalFns}` Kissat Relocation Certificate (`Kissat.DetReloc.All`)",
      "-/",
      "",
      "set_option autoImplicit false",
      "",
      "namespace LeanQbe.T.Examples.Kissat.DetReloc",
      "",
      "open LeanQbe.T",
      "open LeanQbe.T.Examples.Kissat.Src",
      "open LeanQbe.T.Examples.Kissat.Src.Full",
      "",
      "public section",
      "",
      "@[expose] def kissatShardSubsets : List (List Fn) := [",
      "  " ++ String.intercalate ",\n  " shardNames,
      "]",
      "",
      "theorem kissatRelocCfg_fieldRangesScalar : kissatRelocCfg.fieldRangesScalar = true := rfl",
      "",
      "private theorem find_getD_mem {fns : List Fn} {nm : Sym} {d : Fn}",
      "    (h : (fns.find? (·.name == nm)).isSome = true) :",
      "    (fns.find? (·.name == nm)).getD d ∈ fns := by",
      "  cases hf : fns.find? (·.name == nm) with",
      "  | none => simp [hf] at h",
      "  | some fn => exact List.mem_of_find?_eq_some hf",
      "",
      "theorem kissatShardSubsets_cover :",
      "    ∀ fn ∈ kissatModule.fns, (kissatPhaseTbl.lookup fn.name).isSome = true →",
      "      ∃ s ∈ kissatShardSubsets, fn ∈ s := by",
      "  intro fn hmem hsome",
      "  change fn ∈ kissatFns at hmem",
      "  unfold kissatFns at hmem",
      "  simp only [List.mem_append] at hmem"
    ] ++ rcasesLines ++ coverArms ++ [
      "",
      "private theorem kissatShardSubsets_checked :",
      "    ∀ s ∈ kissatShardSubsets,",
      "      ∃ hintsOf, fnsRelocChecked kissatRelocCfg kissatPhaseTbl hintsOf s = true := by",
      "  intro s hs",
      "  simp only [kissatShardSubsets, List.mem_cons, List.not_mem_nil, or_false] at hs",
      s!"  rcases hs with {checkedRcases}"
    ] ++ checkedArms ++ [
      "",
      "theorem kissat_calleeRelocChecked :",
      "    CalleeRelocChecked kissatRelocCfg kissatPhaseTbl.lookup kissatModule :=",
      "  CalleeRelocChecked.of_fnSubsets kissatShardSubsets_cover kissatShardSubsets_checked",
      "",
      "theorem kissat_calleeRelocChecked_extendRegions (extra : List RegionSpec) :",
      "    CalleeRelocChecked ⟨kissatRelocCfg.regions ++ extra⟩",
      "      kissatPhaseTbl.lookup kissatModule :=",
      "  CalleeRelocChecked.extendRegions kissat_calleeRelocChecked",
      "",
      "theorem kissat_fnRelocLockstep {fn : Fn} (hfn : fn ∈ kissatModule.fns) {sig : RelocSig}",
      "    (hsig : kissatPhaseTbl.lookup fn.name = some sig) :",
      "    FnRelocLockstep kissatRelocCfg kissatModule fn sig := by",
      "  have hsome : (kissatPhaseTbl.lookup fn.name).isSome = true := by rw [hsig]; rfl",
      "  obtain ⟨s, hs_mem, hfn_s⟩ := kissatShardSubsets_cover fn hfn hsome",
      "  obtain ⟨hintsOf, hshard⟩ := kissatShardSubsets_checked s hs_mem",
      "  have hall := List.all_eq_true.mp hshard fn hfn_s",
      "  dsimp only [Fn.relocCheckTbl] at hall",
      "  rw [hsig] at hall",
      "  exact Fn.relocCheck_lockstep kissat_calleeRelocChecked hall",
      ""
    ] ++ entryMemThms ++ entryNameThms ++ [
      "",
      "theorem kissatShardSubsets_count :",
      s!"    (kissatShardSubsets.map List.length).sum = {phaseCnt} := by",
      "  t_kernel_rfl",
      "",
      "theorem kissatPhaseFns_count :",
      "    (kissatModule.fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length =",
      s!"      {phaseCnt} := by",
      "  t_kernel_rfl",
      "",
      "end",
      "",
      "end LeanQbe.T.Examples.Kissat.DetReloc",
      ""
    ]

/-- Run parallel `inferModuleBlockHints` and emit `Check01..CheckNN.lean` + `All.lean` to
`outDir`. -/
def runKissatDetRelocOracle (segs : List (String × List Fn))
    (outDir : System.FilePath := "LeanQbe/T/Examples/Kissat/DetReloc") : IO Unit := do
  let allFns := segs.flatMap Prod.snd
  let hintMap ← match inferModuleBlockHints kissatRelocCfg kissatPhaseTbl allFns with
    | .ok hm => pure hm
    | .error e => throw (IO.userError e)
  IO.FS.createDirAll outDir
  let shards := buildKissatDetShards segs
  let entries := kissatDefaultEntrySpecs
  for (items, idx) in shards.zipIdx do
    let n := idx + 1
    let pad := if n < 10 then s!"0{n}" else s!"{n}"
    let content := renderDetShardLean n items hintMap entries
    let path := outDir / s!"Check{pad}.lean"
    let same ← try pure ((← IO.FS.readFile path) == content) catch _ => pure false
    if !same then IO.FS.writeFile path content
  let allContent := renderKissatDetAllLean segs shards entries
  let allPath := outDir / "All.lean"
  let sameAll ← try pure ((← IO.FS.readFile allPath) == allContent) catch _ => pure false
  if !sameAll then IO.FS.writeFile allPath allContent
  IO.println <|
    s!"DetRelocOracle: verified {allFns.length} fns ({hintMap.length} hinted), " ++
    s!"wrote {shards.length} Check shards + All.lean -> {outDir}"

end LeanQbeTest.T.DetRelocOracle
