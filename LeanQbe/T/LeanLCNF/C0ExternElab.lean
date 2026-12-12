module

public import LeanQbe.T.LeanLCNF.C0Extern
public meta import Lean
public meta import LeanQbe.T.LeanLCNF.BasicElab
public meta import LeanQbe.T.LeanLCNF.C0Extern
public meta import LeanQbe.T.LeanLCNF.Lower1Fast
public meta import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public meta import LeanQbe.T.Bootstrap0.Splice0

/-!
# Elaboration-Time `C0Extern` Borrow-Parity Check, Extraction & Splicing (`C0ExternElab`)

Meta-only elaborator half of `LeanQbe.T.LeanLCNF.C0Extern`:
- `verifyC0ExternBorrowMeta`: checks `@&` borrow parity and `LcTy` signature against Lean's
  compiled LCNF signature (`getImpureSignature?`) or local impure LCNF decl (`getLocalImpureDecl?`).
- `readLcModuleWithExts`: extracts a closed `LcModule`, stopping BFS expansion at registered
  `C0Extern` callees.
- `lcnf_of_lean_with_exts!` and `splice_lcnf_tflat_with_exts!`: command elaborators splicing
  kernel-checked `LcModule` and `TFlatFn` lists with `_lower` / `_perm` proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.Frontend.C0

public meta section

open Lean Elab Command Meta Compiler LCNF
open LeanQbe.T.Frontend.C0 (addExposedDecl)

/-- Meta-local `C0Extern` helpers (`C0Extern` is `public meta import`ed so its public defs and
`Basic.mangleLc` are meta-usable here). -/
def mStringToName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous

def mMatchesSym (e : C0Extern) (sym : String) : Bool :=
  sym == e.leanName || sym == mangleLc e.leanName

def mArgCapOk (e : C0Extern) : Bool :=
  let n := e.params.length + if e.passRt then 1 else 0
  !e.leanName.isEmpty && !e.c0Sym.isEmpty && e.params.length == e.borrows.length && n ≤ 6

def mLookupExt (exts : List C0Extern) (sym : String) : Option C0Extern :=
  exts.find? (mMatchesSym · sym)

def mMatchesDecl (e : C0Extern) (d : LcDecl) : Bool :=
  mMatchesSym e d.name &&
  d.params.map (·.ty) == e.params &&
  d.params.map (·.borrow) == e.borrows &&
  d.retTy == e.retTy

def mValidateExts (exts : List C0Extern) : Except String Unit := do
  for e in exts do
    if !mArgCapOk e then
      throw s!"C0Extern `{e.leanName}` -> `{e.c0Sym}` failed wf/arity check"
  if !symsNodupFast (exts.map (·.leanName)) then
    throw "validateC0Externs: duplicate leanName"
  if !symsNodupFast (exts.map (fun e => mangleLc e.leanName)) then
    throw "validateC0Externs: duplicate mangled lcnfSym"

/-- Check `@&` borrow parity and parameter/return `LcTy` parity for one `C0Extern` against Lean's
compiled LCNF signature (`getImpureSignature?`) or local impure LCNF decl (`getLocalImpureDecl?`).
-/
def verifyC0ExternBorrowMeta (ext : C0Extern) : CoreM Unit := do
  if !mArgCapOk ext then
    throwError "C0Extern `{ext.leanName}` -> `{ext.c0Sym}` failed wf/arity check"
  let nm := mStringToName ext.leanName
  if let some sig ← getImpureSignature? nm then
    let ps ← sig.params.toList.mapM fun p => ofExcept (xTy p.type)
    let bs := sig.params.toList.map (·.borrow)
    let rTy ← ofExcept (xTy sig.type)
    if ps != ext.params then
      throwError
        "C0Extern `{ext.leanName}` param mismatch: expected {repr ext.params}, got {repr ps}"
    if bs != ext.borrows then
      throwError
        "C0Extern `{ext.leanName}` @& borrow mismatch: expected {repr ext.borrows}, got {repr bs}"
    if rTy != ext.retTy then
      throwError
        "C0Extern `{ext.leanName}` ret mismatch: expected {repr ext.retTy}, got {repr rTy}"
  else if let some d ← getLocalImpureDecl? nm then
    let ld ← ofExcept (xDecl d)
    if !mMatchesDecl ext ld then
      throwError "C0Extern `{ext.leanName}` decl type/borrow mismatch against `{ld.name}`"
  else
    throwError "C0Extern `{ext.leanName}` not found in Lean LCNF signature environment"

/-- Verify `@&` borrow parity for all `C0Extern` entries (requiring every entry when
`verifyAll = true`, or every entry present in the Lean environment plus all BFS-reached externs
when `verifyAll = false`) and read a closed `LcModule` stopping BFS expansion at registered
`C0Extern` callees. -/
partial def readLcModuleWithExts (modName : String) (roots : List Name) (exts : List C0Extern)
    (verifyAll : Bool := false) : CoreM LcModule := do
  if let .error msg := mValidateExts exts then
    throwError msg
  let env ← getEnv
  for ext in exts do
    if verifyAll || env.contains (mStringToName ext.leanName) then
      verifyC0ExternBorrowMeta ext
  let mut queue := roots
  let mut seen : NameSet := {}
  let mut decls : Array LcDecl := #[]
  let mut lcExts : Array LcExtern := #[]
  let mut snaps : Array LcSnap := #[]
  while true do
    match queue with
    | [] => break
    | nm :: rest =>
      queue := rest
      if seen.contains nm then continue
      seen := seen.insert nm
      if let some ext := mLookupExt exts nm.toString then
        verifyC0ExternBorrowMeta ext
        lcExts := lcExts.push { name := nm.toString, params := ext.params, retTy := ext.retTy }
        continue
      let mut found : Option LcDecl := none
      if let some d ← getLocalImpureDecl? nm then
        match xDecl d with
        | .ok ld => found := some ld
        | .error e => throwError e
        let imp := toString (← ppDecl' d .impure)
        let mono ← match ← getMonoDecl? nm with
          | some m => pure (toString (← ppDecl' m .mono))
          | none => pure ""
        snaps := snaps.push { name := nm.toString, mono, impure := imp }
      else if let .str base "_boxed" := nm then
        if let some sig ← getImpureSignature? base then
          match synthBoxed sig with
          | .ok ld => found := some ld
          | .error e => throwError e
      match found with
      | some ld =>
        decls := decls.push ld
        for c in mRefs ld.body do
          let cn := c.toName
          if !seen.contains cn then queue := queue ++ [cn]
      | none =>
        match ← getImpureSignature? nm with
        | some sig =>
          let ps ← sig.params.toList.mapM fun p => ofExcept (xTy p.type)
          let rTy ← ofExcept (xTy sig.type)
          lcExts := lcExts.push { name := nm.toString, params := ps, retTy := rTy }
        | none => throwError m!"LeanLCNF: no impure LCNF decl or signature for '{nm}'"
  let m : LcModule :=
    { name := modName, roots := roots.map (·.toString), decls := decls.toList,
      externs := lcExts.toList, snaps := snaps.toList }
  for d in m.decls do
    if let some ext := mLookupExt exts d.name then
      if !mMatchesDecl ext d then
        throwError "LcDecl `{d.name}` borrow/type mismatch against `{ext.c0Sym}`"
  for ext in m.externs do
    if let some ce := mLookupExt exts ext.name then
      if !(ext.params == ce.params && ext.retTy == ce.retTy) then
        throwError "LcExtern `{ext.name}` type mismatch against `{ce.c0Sym}`"
  pure m

/-- `lcnf_of_lean_with_exts! m exts [f, g, ...]` extracts `m : LcModule` with `@&` borrow parity
checked on every `C0Extern` in `exts`, stopping BFS at those stubs. -/
elab "lcnf_of_lean_with_exts! " modId:ident extsT:term:arg "[" roots:ident,* "]" :
    command => do
  let ns ← getCurrNamespace
  let rs ← liftTermElabM <| roots.getElems.toList.mapM fun r =>
    Lean.resolveGlobalConstNoOverload r.raw
  let exts ← liftTermElabM do
    let listC0Ty := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``C0Extern)
    let e ← Term.elabTerm extsT (some listC0Ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    unsafe Meta.evalExpr (List C0Extern) listC0Ty e
  let fullNm := ns ++ modId.getId
  let m ← liftCoreM <| readLcModuleWithExts modId.getId.toString rs exts
  liftCoreM do
    let mut dNames : Array Lean.Expr := #[]
    for (d, i) in m.decls.zip (List.range m.decls.length) do
      let nm := fullNm.str s!"d{i}"
      addLcConst nm (mkConst ``LcDecl) (eDecl d)
      dNames := dNames.push (mkConst nm)
    let mut sNames : Array Lean.Expr := #[]
    for (s, i) in m.snaps.zip (List.range m.snaps.length) do
      let nm := fullNm.str s!"s{i}"
      addLcConst nm (mkConst ``LcSnap) (eSnap s)
      sNames := sNames.push (mkConst nm)
    let strT := mkConst ``String
    let eList' := fun (tyE : Lean.Expr) (xs : List Lean.Expr) =>
      xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) tyE x acc)
        (mkApp (mkConst ``List.nil [.zero]) tyE)
    let val := mkAppN (mkConst ``LcModule.mk) #[mkStrLit m.name,
      eList' strT (m.roots.map mkStrLit), eList' (mkConst ``LcDecl) dNames.toList,
      eList' (mkConst ``LcExtern) (m.externs.map eExtern),
      eList' (mkConst ``LcSnap) sNames.toList]
    addLcConst fullNm (mkConst ``LcModule) val
    enableRealizationsForConst fullNm

/-- Add `thmNm : lowerModuleWithExts lcE extsE = .ok rawE`, checked purely by kernel `Eq.refl`. -/
def addLowerWithExtsThm (thmNm : Name) (lcE extsE rawE : Lean.Expr) : CoreM Unit := do
  let exTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero])
    (Lean.mkConst ``String) Bootstrap0.tflatFnListTy
  let lhs := mkApp2 (Lean.mkConst ``LeanQbe.T.LeanLCNF.lowerModuleWithExts) lcE extsE
  let rhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
    (Lean.mkConst ``String) Bootstrap0.tflatFnListTy rawE
  addDecl <| .thmDecl {
    name := thmNm, levelParams := []
    type := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) exTy lhs rhs
    value := mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) exTy rhs }

/-- Splices `lowerModuleWithExts lcMod exts` (callees-first topologically sorted) as kernel
`TFlatFn` defs, emitting kernel-checked `<tfs>_lower` and `<tfs>_perm`. -/
elab "splice_lcnf_tflat_with_exts! " modId:ident lcModT:term:arg extsT:term:arg :
    command => do
  let ns ← getCurrNamespace
  let outNm := ns ++ modId.getId
  let listC0Ty := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``C0Extern)
  let tflatListTy := Bootstrap0.tflatFnListTy
  let exTflatTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero])
    (Lean.mkConst ``String) tflatListTy
  let (lcE, extsE, tfsRes) ← liftTermElabM do
    let lcTerm ← Term.elabTerm lcModT (some (Lean.mkConst ``LeanQbe.T.LeanLCNF.LcModule))
    let exTerm ← Term.elabTerm extsT (some listC0Ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let lcE ← instantiateMVars lcTerm
    let extsE ← instantiateMVars exTerm
    let callE := mkApp2 (Lean.mkConst ``LeanQbe.T.LeanLCNF.lowerModuleWithExts) lcE extsE
    let res ← unsafe Meta.evalExpr (Except String (List Frontend.C0.TFlatFn)) exTflatTy callE
    pure (lcE, extsE, res)
  let tfsRaw ← match tfsRes with
    | .ok tfs => pure tfs
    | .error e => throwError "splice_lcnf_tflat_with_exts!: {e}"
  let tfs ← match Bootstrap0.topoSortTFlat tfsRaw with
    | .ok sorted => pure sorted
    | .error e => throwError "splice_lcnf_tflat_with_exts!: {e}"
  for tf in tfs do
    if !tf.flat.wfCheck (pushTypes tf.as []) [] then
      throwError "splice_lcnf_tflat_with_exts!: wfCheck failed for {tf.name}"
  let mut fnNames : List Name := []
  let c0TfConst := Lean.mkConst ``LeanQbe.T.Frontend.C0.TFlatFn
  for (tf, i) in tfs.zip (List.range tfs.length) do
    let e ← match Bootstrap0.spliceTFlatFn tf with
      | .ok e => pure e
      | .error err => throwError "splice_lcnf_tflat_with_exts!: {err}"
    let nm := outNm ++ Name.mkSimple s!"tf_{i}"
    liftCoreM <| addExposedDecl nm c0TfConst e (forceExpose := true)
    fnNames := fnNames ++ [nm]
  let tfsTy := Lean.mkApp (Lean.mkConst ``List [.zero]) c0TfConst
  liftCoreM <| addExposedDecl outNm tfsTy
    (Bootstrap0.tflatFnListLit fnNames) (forceExpose := true)
  let posIn (xs : List Frontend.C0.TFlatFn) (nm : String) : Nat :=
    (xs.findIdx? (·.name == nm)).getD 0
  let rawNames := tfsRaw.map fun tf => fnNames.getD (posIn tfs tf.name) outNm
  let rawNm := outNm.appendAfter "_raw"
  liftCoreM <| addExposedDecl rawNm tflatListTy
    (Bootstrap0.tflatFnListLit rawNames) (forceExpose := true)
  liftCoreM <| addLowerWithExtsThm (outNm.appendAfter "_lower") lcE extsE (Lean.mkConst rawNm)
  liftTermElabM <| Bootstrap0.addPermThm (outNm.appendAfter "_perm")
    (tfs.map fun tf => posIn tfsRaw tf.name) (Lean.mkConst outNm) (Lean.mkConst rawNm)

/-- Extract impure LCNF via `readLcModule`, lower via `lowerModule`, and splice cyclic/SCC
`TFlatFn`s into exposed kernel definitions (without topological acyclicity rejection). -/
elab "splice_lcnf_tflat_scc! " modId:ident "[" roots:ident,* "]" : command => do
  let ns ← getCurrNamespace
  let outNm := ns ++ modId.getId
  let rs ← liftTermElabM <| roots.getElems.toList.mapM fun r =>
    resolveGlobalConstNoOverload r.raw
  let lcMod ← liftCoreM <| readLcModule modId.getId.toString rs
  let tfs ← match lowerModuleFast lcMod with
    | .ok tfs => pure tfs
    | .error e => throwError "splice_lcnf_tflat_scc!: {e}"
  for tf in tfs do
    if !tf.flat.wfCheck (pushTypes tf.as []) [] then
      throwError "splice_lcnf_tflat_scc!: wfCheck failed for {tf.name}"
  let mut fnNames : List Name := []
  let c0TfConst := Lean.mkConst ``LeanQbe.T.Frontend.C0.TFlatFn
  for (tf, i) in tfs.zip (List.range tfs.length) do
    let e ← match Bootstrap0.spliceTFlatFn tf with
      | .ok e => pure e
      | .error err => throwError "splice_lcnf_tflat_scc!: {err}"
    let nm := outNm ++ Name.mkSimple s!"tf_{i}"
    liftCoreM <| addExposedDecl nm c0TfConst e (forceExpose := true)
    fnNames := fnNames ++ [nm]
  let tfsTy := Lean.mkApp (Lean.mkConst ``List [.zero]) c0TfConst
  liftCoreM <| addExposedDecl outNm tfsTy
    (Bootstrap0.tflatFnListLit fnNames) (forceExpose := true)

end

end LeanQbe.T.LeanLCNF
