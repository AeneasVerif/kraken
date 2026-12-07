/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm

/-!
# Pure C++ Kernel Benchmark (`BenchKernel`): `grind` vs Linear `hypsHoldK`/`orderHypsHoldK`

Executed via `lake env lean BenchKernel.lean` (pinned single core) to time in the real Lean 4
C++ kernel (`Environment.addDeclCore`):
- `grind_tac_ms`: `grind` tactic wall-clock ms (best-of-5)
- `grind_kern_ms`: pure C++ kernel `addDeclCore` checking `grind`'s proof term (best-of-5)
- `denoteK_kern_ms`: pure C++ kernel `Environment.addDeclCore` checking our `O(1)` `SizedBytes`
  sentinel + linear `O(|prob|)` `hypsHoldK`/`orderHypsHoldK` + `lfk_unsat_sound` /
  `order_neg_cycle_sound` open-term proof (best-of-5).

Zero `unsafe`, zero `sorry`.
-/

set_option autoImplicit false

open Lean Meta Elab
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.Linarith

private def mkWeightedCycle (n : Nat) : List LinHyp × List Int := Id.run do
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:n] do
    let kind : HypKind := if i + 1 == n then .lt else .le
    hs := hs ++ [⟨kind, [⟨i, 3⟩, ⟨(i + 1) % n, -2⟩, ⟨(i + 2) % n, -1⟩]⟩]
    ws := ws ++ [1]
  return (hs, ws)

private def mkPow3Chain (k : Nat) : Nat × List LinHyp × List Int := Id.run do
  let nVars := 2 * k + 2
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:k] do
    hs := hs ++ [⟨.le, [⟨i, 1⟩, ⟨i + 1, -3⟩]⟩]
    ws := ws ++ [(3 : Int) ^ i]
  for j in [0:k] do
    hs := hs ++ [⟨.le, [⟨k + 1 + j, 3⟩, ⟨k + 1 + j + 1, -1⟩]⟩]
    ws := ws ++ [(3 : Int) ^ (k - 1 - j)]
  hs := hs ++ [⟨.le, [⟨k, 1⟩, ⟨k + 1, -1⟩]⟩]
  ws := ws ++ [(3 : Int) ^ k]
  hs := hs ++ [⟨.lt, [⟨2 * k + 1, 1⟩, ⟨0, -1⟩]⟩]
  ws := ws ++ [1]
  return (nVars, hs, ws)

private def mkOrderNegCycle (n : Nat) : List OrdEdge := Id.run do
  let mut es : List OrdEdge := []
  for i in [0:n] do
    if i + 1 < n then es := es ++ [⟨i, i + 1, 1⟩]
    else es := es ++ [⟨i, 0, -(Int.ofNat n)⟩]
  return es

private def genLinarithCycleGoalStr (n : Nat) : String := Id.run do
  let mut binders := "(α : Type) [Lean.Grind.IntModule α] [LE α] [LT α] " ++
    "[Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedAdd α] "
  for i in [0:n] do binders := binders ++ s!"(x{i} : α) "
  let mut hyps := ""
  for i in [0:n - 1] do
    let j := (i + 1) % n
    let k := (i + 2) % n
    hyps := hyps ++ s!"((3 : Int) • x{i} ≤ (2 : Int) • x{j} + x{k}) → "
  hyps := hyps ++ s!"((3 : Int) • x{n - 1} < (2 : Int) • x0 + x1) → False"
  return s!"∀ {binders}, {hyps}"

private def genPow3ChainGoalStr (k : Nat) : String := Id.run do
  let mut binders := "(α : Type) [Lean.Grind.IntModule α] [LE α] [LT α] " ++
    "[Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedAdd α] "
  for i in [0:k + 1] do binders := binders ++ s!"(x{i} : α) "
  for j in [0:k + 1] do binders := binders ++ s!"(y{j} : α) "
  let mut hyps := ""
  for i in [0:k] do
    hyps := hyps ++ s!"((1 : Int) • x{i} ≤ (3 : Int) • x{i + 1}) → "
  for j in [0:k] do
    hyps := hyps ++ s!"((3 : Int) • y{j} ≤ (1 : Int) • y{j + 1}) → "
  hyps := hyps ++ s!"((1 : Int) • x{k} ≤ (1 : Int) • y0) → "
  hyps := hyps ++ s!"((1 : Int) • y{k} < (1 : Int) • x0) → False"
  return s!"∀ {binders}, {hyps}"

private def genOrderCycleGoalStr (n : Nat) : String := Id.run do
  let mut binders := ""
  for i in [0:n] do binders := binders ++ s!"(x{i} : Int) "
  let mut hyps := ""
  for i in [0:n - 1] do
    hyps := hyps ++ s!"(x{i} ≤ x{i + 1} + 1) → "
  hyps := hyps ++ s!"(x{n - 1} ≤ x0 - {n}) → False"
  return s!"∀ {binders}, {hyps}"

private def elabGoalStr (code : String) : MetaM Expr := do
  let env ← getEnv
  match Parser.runParserCategory env `term code with
  | .error e => throwError "parse error: {e}"
  | .ok stx =>
    let (e, _) ← (do
      let e ← Elab.Term.elabTerm stx (some (mkSort Level.zero))
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e).run {} {}
    return e

private partial def collectNewConsts (envBefore envAfter : Environment) (e : Expr) :
    Array Name := Id.run do
  let rec visitConst (n : Name) (st : Std.HashSet Name × Array Name) :
      Std.HashSet Name × Array Name :=
    if envBefore.contains n || st.1.contains n then st
    else
      let st := (st.1.insert n, st.2)
      match envAfter.find? n with
      | some cinfo =>
        let st := cinfo.type.getUsedConstants.foldl (fun s c => visitConst c s) st
        let st := match cinfo.value? (allowOpaque := true) with
          | some v => v.getUsedConstants.foldl (fun s c => visitConst c s) st
          | none => st
        (st.1, st.2.push n)
      | none => st
  (e.getUsedConstants.foldl (fun s c => visitConst c s) ({}, #[])).2

private def mkRArrayExpr (αExpr : Expr) (xs : Array Expr) (lo hi : Nat) : Expr :=
  if lo + 1 ≥ hi then
    mkApp2 (.const ``Lean.RArray.leaf [Level.zero]) αExpr xs[lo]!
  else
    let mid := (lo + hi) / 2
    let l := mkRArrayExpr αExpr xs lo mid
    let r := mkRArrayExpr αExpr xs mid hi
    mkApp4 (.const ``Lean.RArray.branch [Level.zero]) αExpr (mkNatLit mid) l r

private def mkSizedBytesExpr (ba : ByteArray) : Expr :=
  mkApp2 (.const ``SizedBytes.mk []) (mkNatLit ba.size) (mkNatLit (encodeByteArray ba))

private def mkSizedBytesValidDecl (nm : Name) (sbExpr : Expr) : Declaration :=
  let lhs := mkApp (.const ``SizedBytes.valid []) sbExpr
  let rhs := .const ``Bool.true []
  let ty := mkApp3 (.const ``Eq [Level.succ Level.zero]) (.const ``Bool []) lhs rhs
  let pf := mkApp2 (.const ``Eq.refl [Level.succ Level.zero]) (.const ``Bool []) rhs
  .thmDecl { name := nm, levelParams := [], type := ty, value := pf }

private def mkAndChain (pfs : Array Expr) : MetaM Expr := do
  let mut acc : Expr := .const ``True.intro []
  for pf in pfs.reverse do
    acc ← mkAppM ``And.intro #[pf, acc]
  return acc

private def buildLfkCycleDecls (tag : String) (n : Nat) (goalTy : Expr)
    (probBA certBA : ByteArray) : MetaM (Array Declaration) := do
  let probExpr := mkSizedBytesExpr probBA
  let certExpr := mkSizedBytesExpr certBA
  let insExpr ← mkAppM ``sizedInputs #[← mkArrayLit (.const ``SizedBytes []) [probExpr, certExpr]]
  let obsVal ← mkAppM ``NativeObs.mk #[mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1),
    ← mkArrayLit (mkApp (.const ``List [Level.zero]) (.const ``UInt8 [])) []]
  let obsTy := mkApp2 (.const ``lfkPost []) insExpr obsVal
  let vProb := mkSizedBytesValidDecl (Name.mkSimple s!"_vprob_{tag}") probExpr
  let vCert := mkSizedBytesValidDecl (Name.mkSimple s!"_vcert_{tag}") certExpr
  let fullTy := Expr.forallE `hObs obsTy goalTy .default
  let pf ← forallTelescope fullTy fun fvars _ => do
    let hObs := fvars[0]!
    let α := fvars[1]!
    let xs := fvars[8 : 8 + n].toArray
    let hs := fvars[8 + n : 8 + 2 * n].toArray
    let ctx := mkRArrayExpr α xs 0 n
    let mut normPfs : Array Expr := Array.mkEmpty n
    for i in [0:n] do
      let h := hs[i]!
      let np ← if i + 1 < n then mkAppM ``lfk_norm_le_3_2_1 #[h]
               else mkAppM ``lfk_norm_lt_3_2_1 #[h]
      normPfs := normPfs.push np
    let hhyps ← mkAndChain normPfs
    let hrc := mkApp2 (.const ``Eq.refl [Level.succ Level.zero])
      (mkApp (.const ``BitVec []) (mkNatLit 64))
      (mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1))
    let body ← mkAppM ``lfk_unsat_sound #[hObs, hrc, ctx, hhyps]
    mkLambdaFVars fvars body
  let mainDecl : Declaration := .thmDecl {
    name := Name.mkSimple s!"_thm_{tag}", levelParams := [], type := fullTy, value := pf
  }
  return #[vProb, vCert, mainDecl]

private def buildLfkChainDecls (tag : String) (k : Nat) (goalTy : Expr)
    (probBA certBA : ByteArray) : MetaM (Array Declaration) := do
  let probExpr := mkSizedBytesExpr probBA
  let certExpr := mkSizedBytesExpr certBA
  let insExpr ← mkAppM ``sizedInputs #[← mkArrayLit (.const ``SizedBytes []) [probExpr, certExpr]]
  let obsVal ← mkAppM ``NativeObs.mk #[mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1),
    ← mkArrayLit (mkApp (.const ``List [Level.zero]) (.const ``UInt8 [])) []]
  let obsTy := mkApp2 (.const ``lfkPost []) insExpr obsVal
  let vProb := mkSizedBytesValidDecl (Name.mkSimple s!"_vprob_{tag}") probExpr
  let vCert := mkSizedBytesValidDecl (Name.mkSimple s!"_vcert_{tag}") certExpr
  let nVars := 2 * k + 2
  let nHyps := 2 * k + 2
  let fullTy := Expr.forallE `hObs obsTy goalTy .default
  let pf ← forallTelescope fullTy fun fvars _ => do
    let hObs := fvars[0]!
    let α := fvars[1]!
    let xs := fvars[8 : 8 + nVars].toArray
    let hs := fvars[8 + nVars : 8 + nVars + nHyps].toArray
    let ctx := mkRArrayExpr α xs 0 nVars
    let mut normPfs : Array Expr := Array.mkEmpty nHyps
    for i in [0:nHyps] do
      let h := hs[i]!
      let np ← if i + 1 < nHyps then mkAppM ``lfk_norm_le_pq #[h]
               else mkAppM ``lfk_norm_lt_pq #[h]
      normPfs := normPfs.push np
    let hhyps ← mkAndChain normPfs
    let hrc := mkApp2 (.const ``Eq.refl [Level.succ Level.zero])
      (mkApp (.const ``BitVec []) (mkNatLit 64))
      (mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1))
    let body ← mkAppM ``lfk_unsat_sound #[hObs, hrc, ctx, hhyps]
    mkLambdaFVars fvars body
  let mainDecl : Declaration := .thmDecl {
    name := Name.mkSimple s!"_thm_{tag}", levelParams := [], type := fullTy, value := pf
  }
  return #[vProb, vCert, mainDecl]

private def buildOrderCycleDecls (tag : String) (n : Nat) (goalTy : Expr)
    (probBA : ByteArray) : MetaM (Array Declaration) := do
  let probExpr := mkSizedBytesExpr probBA
  let emptyExpr := mkSizedBytesExpr ByteArray.empty
  let insExpr ← mkAppM ``sizedInputs #[← mkArrayLit (.const ``SizedBytes []) [probExpr, emptyExpr]]
  let obsVal ← mkAppM ``NativeObs.mk #[mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1),
    ← mkArrayLit (mkApp (.const ``List [Level.zero]) (.const ``UInt8 [])) []]
  let obsTy := mkApp2 (.const ``orderPost []) insExpr obsVal
  let vProb := mkSizedBytesValidDecl (Name.mkSimple s!"_vprob_{tag}") probExpr
  let fullTy := Expr.forallE `hObs obsTy goalTy .default
  let pf ← forallTelescope fullTy fun fvars _ => do
    let hObs := fvars[0]!
    let xs := fvars[1 : 1 + n].toArray
    let hs := fvars[1 + n : 1 + 2 * n].toArray
    let ctx := mkRArrayExpr (.const ``Int []) xs 0 n
    let mut normPfs : Array Expr := Array.mkEmpty n
    for i in [0:n] do
      let h := hs[i]!
      let np ← if i + 1 < n then mkAppM ``ord_norm_le_add_int #[h]
               else mkAppM ``ord_norm_le_sub_int #[h]
      normPfs := normPfs.push np
    let hhyps ← mkAndChain normPfs
    let hrc := mkApp2 (.const ``Eq.refl [Level.succ Level.zero])
      (mkApp (.const ``BitVec []) (mkNatLit 64))
      (mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1))
    let body ← mkAppM ``order_neg_cycle_sound #[hObs, hrc, ctx, hhyps]
    mkLambdaFVars fvars body
  let mainDecl : Declaration := .thmDecl {
    name := Name.mkSimple s!"_thm_{tag}", levelParams := [], type := fullTy, value := pf
  }
  return #[vProb, mainDecl]

private def checkDeclsBest5 (env0 : Environment) (decls : Array Declaration) : IO Float := do
  let mut bestNs : Nat := 1000000000000
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    let mut cur := env0
    for d in decls do
      match cur.addDeclCore 0 0 d none with
      | .ok e' => cur := e'
      | .error err =>
        throw (IO.userError s!"KERNEL ERROR: {← (err.toMessageData {}).toString}")
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return Float.ofNat bestNs / 1e6

private def benchDenkOnly (label : String) (goalStr : String)
    (mkDenDecls : Expr → MetaM (Array Declaration)) : MetaM Unit := do
  let env0 ← getEnv
  let goalTy ← elabGoalStr goalStr
  let denDecls ← mkDenDecls goalTy
  setEnv env0
  let denMs ← checkDeclsBest5 env0 denDecls
  IO.println s!"DENK\t{label}\t{denMs}"

private def benchGrindOnly (label : String) (goalStr : String) : MetaM Unit := do
  let env0 ← getEnv
  let goalTy ← elabGoalStr goalStr
  let mut gTacStr := "FAIL"
  let mut gKerStr := "FAIL"
  let mut bestTac : Float := 1e18
  let mut savedDecls : Option (Array Declaration) := none
  let mut ok := true
  for r in [0:5] do
    setEnv env0
    let t0 ← IO.monoNanosNow
    let mvar ← mkFreshExprMVar goalTy
    let tacOk ←
      try
        Core.withCurrHeartbeats do
          let stx ← `(tactic| grind)
          let (goals, _) ← Elab.runTactic mvar.mvarId! stx
          pure goals.isEmpty
      catch _ =>
        pure false
    let t1 ← IO.monoNanosNow
    if !tacOk then
      ok := false; break
    let tacMs := Float.ofNat (t1 - t0) / 1e6
    if tacMs < bestTac then bestTac := tacMs
    if r == 0 then
      let envAfter ← getEnv
      let pf ← instantiateMVars mvar
      let newConsts := collectNewConsts env0 envAfter pf
      let mut decls : Array Declaration := #[]
      for n in newConsts do
        if let some ci := envAfter.find? n then
          if let some v := ci.value? (allowOpaque := true) then
            decls := decls.push (.thmDecl {
              name := n, levelParams := ci.levelParams, type := ci.type, value := v
            })
      decls := decls.push (.thmDecl {
        name := Name.mkSimple s!"_grind_{label}_{t1}"
        levelParams := [], type := goalTy, value := pf
      })
      savedDecls := some decls
    if tacMs > 500.0 && r ≥ 1 then break
  setEnv env0
  if ok then
    if let some gDecls := savedDecls then
      let kerMs ← checkDeclsBest5 env0 gDecls
      gTacStr := s!"{bestTac}"
      gKerStr := s!"{kerMs}"
  IO.println s!"GRIND\t{label}\t{gTacStr}\t{gKerStr}"

public def runLfkCycleDenk (n : Nat) : MetaM Unit := do
  let (hs, ws) := mkWeightedCycle n
  let p := encodeLfkProb n hs
  let c := encodeLfkCertI64 ws
  benchDenkOnly s!"lin_cycle_{n}" (genLinarithCycleGoalStr n)
    (fun g => buildLfkCycleDecls s!"lincyc_{n}" n g p c)

public def runLfkCycleGrind (n : Nat) : MetaM Unit :=
  benchGrindOnly s!"lin_cycle_{n}" (genLinarithCycleGoalStr n)

public def runLfkChainDenk (k : Nat) : MetaM Unit := do
  let (nv, hs, ws) := mkPow3Chain k
  let maxLimbs := (2 * k) / 64 + 1
  let p := encodeLfkProb nv hs
  let c := encodeLfkCertBig ws maxLimbs
  benchDenkOnly s!"lin_bigchain3_{k}" (genPow3ChainGoalStr k)
    (fun g => buildLfkChainDecls s!"linbig_{k}" k g p c)

public def runLfkChainGrind (k : Nat) : MetaM Unit :=
  benchGrindOnly s!"lin_bigchain3_{k}" (genPow3ChainGoalStr k)

public def runOrdCycleDenk (n : Nat) : MetaM Unit := do
  let p := encodeOrderProb n (mkOrderNegCycle n)
  benchDenkOnly s!"ord_cycle_{n}" (genOrderCycleGoalStr n)
    (fun g => buildOrderCycleDecls s!"ordcyc_{n}" n g p)

public def runOrdCycleGrind (n : Nat) : MetaM Unit :=
  benchGrindOnly s!"ord_cycle_{n}" (genOrderCycleGoalStr n)
