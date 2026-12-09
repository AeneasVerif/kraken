module

public import LeanQbe.T.Amd64.AsmV2.Sound
public import LeanQbe.T.Amd64.AsmV2.RuleTableData
import LeanQbe.T.Amd64.AsmV2.PacketSound
meta import Lean.Elab.Tactic

/-!
# x86-64 Byte-Fetching Decoder & XED Prefix Matching
(`LeanQbe.T.Amd64.Native.ByteSemDecode`)

Pure, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
constructive x86-64 XED decoder grounded in the `292` verbatim Intel XED blocks (`XedSubsetText` /
`XedDecodes`), together with kernel `decide` coverage (`chunkCov0..17`), pairwise rule
disjointness (`chunkDisj0..17`), and the pattern/prefix invariant `matchPatToks_scanPatToks_prefix`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Kraken
open LeanQbe.T
open LeanQbe.T.Amd64.AsmV2

section PatNoSplit

open Lean Meta Elab Tactic

private meta def bsdWhnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .yes })
    (whnfCore e)

private meta def bsdUnfoldConst? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let env ← getEnv
  let some ci := env.find? nm | return none
  let some val := ci.value? | return none
  let val' := val.instantiateLevelParams ci.levelParams fn.constLevels!
  return some (val'.betaRev e.getAppRevArgs)

private meta def bsdShouldUnfold (nm : Lean.Name) (args : Array Lean.Expr) : MetaM Bool := do
  if nm == ``applyGuardState || nm == ``ntImmShape? || nm == ``parseRegPat? ||
      nm == ``evalPatternNt || nm == ``stepLegacyPrefix ||
      nm == ``List.brecOn || nm == ``List.brecOn.go then
    return true
  if nm.toString.endsWith "tokIsNon64OrRex2" then
    return true
  let s := nm.toString
  if s.contains ".match_" || s.endsWith "._f" then
    return true
  if s.contains "_sparseCasesOn_" then
    if args.any (·.isFVar) then
      return false
    for a in args do
      let a' ← bsdWhnf a
      if (← isConstructorApp a') then
        return true
    return false
  return false

private meta partial def bsdReduceLhs (e : Lean.Expr) : MetaM Lean.Expr := do
  let mut cur ← bsdWhnf e
  for _ in [:24] do
    let fn := cur.getAppFn
    let args := cur.getAppArgs
    if let .proj tName idx s := fn then
      let sFn := s.getAppFn
      let sArgs := s.getAppArgs
      if let some nm := sFn.constName? then
        if ← bsdShouldUnfold nm sArgs then
          if let some u ← bsdUnfoldConst? s then
            cur ← bsdWhnf (mkAppN (.proj tName idx u) args)
            continue
    if let some nm := fn.constName? then
      if ← bsdShouldUnfold nm args then
        if let some u ← bsdUnfoldConst? cur then
          cur ← bsdWhnf u
          continue
    break
  return cur

private meta def bsdCongrFunN (eqPrf : Lean.Expr) (extra : Array Lean.Expr) : MetaM Lean.Expr := do
  let mut p := eqPrf
  for a in extra do
    p ← mkCongrFun p a
  return p

private meta def bsdReplaceHypEq (g : MVarId) (fvarId : FVarId) (userName : Lean.Name)
    (lhsEq : Lean.Expr) (rhs : Lean.Expr) : MetaM (FVarId × MVarId) :=
  g.withContext do
    let eqTy ← inferType lhsEq
    let some (_, _, newLhs) := eqTy.eq? | throwError "bsdReplaceHypEq: expected Eq"
    let newHypTy ← mkEq newLhs rhs
    let prf ← mkEqTrans (← mkEqSymm lhsEq) (mkFVar fvarId)
    let g1 ← g.assert userName newHypTy prf
    let (fv', g2) ← g1.intro1P
    let g3 ← g2.tryClear fvarId
    return (fv', g3)

private meta partial def bsdElimEqCore (fuel : Nat) (g : MVarId) (userName : Lean.Name) :
    MetaM (List MVarId) := do
  if fuel == 0 then return [g]
  g.withContext do
    let some ld := (← getLCtx).findFromUserName? userName | return [g]
    let fvarId := ld.fvarId
    let ty ← instantiateMVars ld.type
    let some (_, lhs0, rhs) := ty.eq? | return [g]
    let isSomeRhs := rhs.isAppOf ``Option.some
    let isTrueRhs := rhs.isConstOf ``Bool.true
    if !isSomeRhs && !isTrueRhs then return [g]
    let lhs ← bsdReduceLhs lhs0
    let (fvarId, g) ← if lhs != lhs0 then
      let newTy ← mkEq lhs rhs
      let g1 ← g.assert userName newTy (mkFVar fvarId)
      let (fv', g2) ← g1.intro1P
      let g3 ← g2.tryClear fvarId
      pure (fv', g3)
    else
      pure (fvarId, g)
    g.withContext do
      let fn := lhs.getAppFn
      let args := lhs.getAppArgs
      if (isSomeRhs && lhs.isAppOf ``Option.none) ||
          (isTrueRhs && lhs.isConstOf ``Bool.false) then
        let tgt ← instantiateMVars (← g.getType)
        let prf ← mkNoConfusion tgt (mkFVar fvarId)
        g.assign prf
        return []
      if fn.isConstOf ``dite && args.size >= 5 then
        let c := args[1]!
        let extra := args.extract 5 args.size
        if let some (_, l, r) := c.eq? then
          if ← isDefEq l r then
            let eq0 ← mkAppOptM ``dite_eq_left #[c, args[2]!, ← mkEqRefl l, args[0]!,
              args[3]!, args[4]!]
            let eq1 ← bsdCongrFunN eq0 extra
            let (_, g1) ← bsdReplaceHypEq g fvarId userName eq1 rhs
            return ← bsdElimEqCore (fuel - 1) g1 userName
        let (subT, subF) ← g.byCases c `hc
        let gsT ← subT.mvarId.withContext do
          if let some (_, l, r) := c.eq? then
            if l.isFVar || r.isFVar then
              let s ← saveState
              try
                let (fsubst, gSub) ← substCore subT.mvarId subT.fvarId (symm := !l.isFVar)
                  (tryToSkip := false)
                return ← gSub.withContext do
                  let some ld' := (← getLCtx).findFromUserName? userName | return [gSub]
                  let ty' ← instantiateMVars ld'.type
                  let some (_, lhs', rhs') := ty'.eq? | return [gSub]
                  let fn' := lhs'.getAppFn
                  let args' := lhs'.getAppArgs
                  if fn'.isConstOf ``dite && args'.size >= 5 then
                    let c' := args'[1]!
                    let extra' := args'.extract 5 args'.size
                    let reflTerm := if l.isFVar then fsubst.apply r else fsubst.apply l
                    let eq0 ← mkAppOptM ``dite_eq_left #[c', args'[2]!, ← mkEqRefl reflTerm,
                      args'[0]!, args'[3]!, args'[4]!]
                    let eq1 ← bsdCongrFunN eq0 extra'
                    let (_, gT1) ← bsdReplaceHypEq gSub ld'.fvarId userName eq1 rhs'
                    bsdElimEqCore (fuel - 1) gT1 userName
                  else
                    bsdElimEqCore (fuel - 1) gSub userName
              catch _ =>
                restoreState s
          let eq0 ← mkAppOptM ``dite_eq_left #[c, args[2]!, mkFVar subT.fvarId, args[0]!,
            args[3]!, args[4]!]
          let eq1 ← bsdCongrFunN eq0 extra
          let (_, gT1) ← bsdReplaceHypEq subT.mvarId fvarId userName eq1 rhs
          bsdElimEqCore (fuel - 1) gT1 userName
        let gsF ← subF.mvarId.withContext do
          let eq0 ← mkAppOptM ``dite_eq_right #[c, args[2]!, mkFVar subF.fvarId, args[0]!,
            args[3]!, args[4]!]
          let eq1 ← bsdCongrFunN eq0 extra
          let (_, gF1) ← bsdReplaceHypEq subF.mvarId fvarId userName eq1 rhs
          bsdElimEqCore (fuel - 1) gF1 userName
        return gsT ++ gsF
      if fn.isConstOf ``ite && args.size >= 5 then
        let c := args[1]!
        let extra := args.extract 5 args.size
        let (subT, subF) ← g.byCases c `hc
        let gsT ← subT.mvarId.withContext do
          let eq0 ← mkAppOptM ``ite_eq_left #[c, args[2]!, mkFVar subT.fvarId, args[0]!,
            args[3]!, args[4]!]
          let eq1 ← bsdCongrFunN eq0 extra
          let (_, gT1) ← bsdReplaceHypEq subT.mvarId fvarId userName eq1 rhs
          bsdElimEqCore (fuel - 1) gT1 userName
        let gsF ← subF.mvarId.withContext do
          let eq0 ← mkAppOptM ``ite_eq_right #[c, args[2]!, mkFVar subF.fvarId, args[0]!,
            args[3]!, args[4]!]
          let eq1 ← bsdCongrFunN eq0 extra
          let (_, gF1) ← bsdReplaceHypEq subF.mvarId fvarId userName eq1 rhs
          bsdElimEqCore (fuel - 1) gF1 userName
        return gsT ++ gsF
      if let some nm := fn.constName? then
        let s := nm.toString
        if s.contains "_sparseCasesOn_" || s.endsWith ".casesOn" || s.endsWith ".rec" then
          if let some fvArg := args.find? (·.isFVar) then
            let subgoals ← g.cases fvArg.fvarId!
            let mut out := []
            for sg in subgoals do
              out := out ++ (← bsdElimEqCore (fuel - 1) sg.mvarId userName)
            return out
      return [g]

private meta def bsdElimEqTac (id : Lean.Ident) : TacticM Unit := do
  let g ← getMainGoal
  let gs ← bsdElimEqCore 64 g id.getId
  replaceMainGoal gs

end PatNoSplit

local syntax "bsd_elim_eq " ident : tactic
local elab_rules : tactic
  | `(tactic| bsd_elim_eq $h:ident) => bsdElimEqTac h

/-! ## 1. XED Prefix Matching & Complete Coverage of `xedSubsetBlocks` -/

/-- Check whether `bytes` matches `opcodes` starting at byte offset `off`. -/
@[expose] public def bytesMatchOpcodes (bytes : ByteArray) (off : Nat) : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    match readByteAt? bytes off with
    | some b' => (b == b') && bytesMatchOpcodes bytes (off + 1) rest
    | none => false

/-- Legacy iclasses whose XED pattern carries `REP = 0` (`osz_refining_prefix`) and shares an
opcode byte with an `f3_refining_prefix` (`REP = 3`) instruction (`ADCX`/`ADOX`, `MOVDQA`/
`MOVDQU`). -/
@[expose] public def iclassRequiresRep0 (ic : String) : Bool :=
  ic == "ADCX" || ic == "MOVDQA"

/-- Check whether `XedFormDesc` matches the deterministic spine `(isVex, mp, env₁)` and
opcode/ModRM/SRM prefix bytes at `off₀`. -/
@[expose] public def descMatchesPrefix (d : XedFormDesc) (isVex : Bool) (mp : Nat)
    (env₁ : FieldEnv) (bytes : ByteArray) (off₀ : Nat) : Bool :=
  (d.key.isVex == isVex) &&
  (d.mapNo == mp) &&
  d.key.req66?.all (· == (env₁.get "OSZ" == 1)) &&
  (!d.key.reqF3 || env₁.get "REP" == 3) &&
  (if iclassRequiresRep0 d.key.iclass then env₁.get "REP" == 0 else true) &&
  d.key.reqRexW?.all (· == (env₁.get "REXW" == 1)) &&
  (if d.key.isVex then d.key.vexPp == env₁.get "VEX_PREFIX" else true) &&
  (if d.key.isVex then env₁.get "VL" == (if rolesUseYmm d.roles then 1 else 0) else true) &&
  (if d.reqNovsr then env₁.get "VEXDEST3" == 1 && env₁.get "VEXDEST210" == 7 else true) &&
  bytesMatchOpcodes bytes off₀ d.key.opcodes &&
  (match d.key.srmBase? with
   | none => true
   | some base =>
     match readByteAt? bytes (off₀ + d.key.opcodes.length) with
     | some b => decide (base.toNat ≤ b.toNat ∧ b.toNat < base.toNat + 8)
     | none => false) &&
  (match d.key.modIs3?, d.key.regFixed? with
   | none, none => true
   | m?, r? =>
     match readByteAt? bytes (off₀ + d.key.opcodes.length) with
     | some b =>
       m?.all (· == (b.toNat / 64 == 3)) && r?.all (· == ((b.toNat / 8) % 8))
     | none => false)

/-- Constructive XED decoder over all `409` 64-bit forms of `xedSubsetBlocks`. -/
@[expose] public def decodeXed? (bytes : ByteArray) : Option XedDecodedInst :=
  match evalSpinePrefix bytes with
  | none => none
  | some (sp, mp, env₁, off₀) =>
    let isVex := match sp with | .vex => true | .legacy => false
    match allRuleEntries.find? (fun e => descMatchesPrefix e.desc isVex mp env₁ bytes off₀) with
    | none => none
    | some e => decodeWithForm (entryBlkIdx e) e.formIdx bytes

public theorem decodeXed?_sound {bytes : ByteArray} {x : XedDecodedInst}
    (h : decodeXed? bytes = some x) : XedDecodes bytes x := by
  unfold decodeXed? at h
  cases hs : evalSpinePrefix bytes with
  | none => rw [hs] at h; cases h
  | some r =>
    rw [hs] at h
    rcases r with ⟨sp, mp, env₁, off₀⟩
    dsimp only at h
    cases hf : allRuleEntries.find?
        (fun e => descMatchesPrefix e.desc (match sp with | .vex => true | .legacy => false)
          mp env₁ bytes off₀) with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      exact decodeWithForm_sound h

/-- True iff `form` carries a guard `MODE != 2` or `REX2 = 1` impossible after `evalSpinePrefix`. -/
@[expose] public def formIsNon64OrRex2 (form : XedForm) : Bool :=
  form.pattern.any fun
    | .guard "MODE" .neq 2 => true
    | .guard "REX2" .eq 1 => true
    | _ => false

/-- True iff `toks` contains no `OSZ` guard. -/
@[expose] public def noOszGuard (toks : List XedPatTok) : Bool :=
  toks.all fun
    | .guard "OSZ" _ _ => false
    | _ => true

/-- True iff no `OSZ` guard appears after `FORCE64()`, `IMMUNE66()`, `IMMUNE66_LOOP64()`,
`REFINING66()`, or `IGNORE66()`. -/
@[expose] public def noOszAfterReset : List XedPatTok → Bool
  | [] => true
  | .nt nm :: rest =>
    if nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
        nm == "REFINING66" || nm == "IGNORE66" then
      noOszGuard rest
    else
      noOszAfterReset rest
  | _ :: rest => noOszAfterReset rest

/-- True iff `form.pattern` never modifies `MODE`, `REX2`, `OSZ`, `REP`, `REXW`, `VEX_PREFIX`,
`VL`, `VEXDEST3`, `VEXDEST210` and never guards `OSZ` after `FORCE64`/`IMMUNE66`/`REFINING66`/
`IGNORE66`. -/
@[expose] public def formPrefixSafe (form : XedForm) : Bool :=
  form.pattern.all (fun
    | .capture fld _ =>
      fld != "MODE" && fld != "REX2" && fld != "OSZ" && fld != "REP" &&
      fld != "REXW" && fld != "VEX_PREFIX" && fld != "VL" &&
      fld != "VEXDEST3" && fld != "VEXDEST210"
    | _ => true) &&
  noOszAfterReset form.pattern

@[expose] public def checkFormCovered (ci : Nat) (chunkRules : List XedRuleEntry) (bi fi : Nat)
    (form : XedForm) : Bool :=
  formPrefixSafe form &&
  (formIsNon64OrRex2 form ||
    match extractFormDesc form with
    | none => false
    | some d =>
      (if d.key.isVex then
        match scanPatToks {} form.pattern with
        | some st => st.seenVexPp
        | none => false
       else true) &&
      (if iclassRequiresRep0 d.key.iclass then
        match scanPatToks {} form.pattern with
        | some st => st.seenRep0
        | none => false
       else true) &&
      (if d.reqNovsr then
        (form.pattern.any fun | .guard "VEXDEST3" .eq 1 => true | _ => false) &&
        (form.pattern.any fun | .guard "VEXDEST210" .eq 7 => true | _ => false)
       else true) &&
      chunkRules.any (fun e => e.chunkIdx == ci && e.blkInChunk == bi &&
        e.formIdx == fi && eqFormDesc e.desc d))

@[expose] public def checkChunkCovered (ci : Nat) (chunk : List (String × List String))
    (chunkRules : List XedRuleEntry) : Bool :=
  (List.range chunk.length).all fun bi =>
    match chunk[bi]? with
    | none => false
    | some (_, lines) =>
      match lines with
      | [] => false
      | a :: rest =>
        rawBlockNoNewline (a :: rest) &&
        match parseXedLinesAux "" "" none none [] ((a :: rest).map (·.toByteArray.data.toList)) with
        | .error _ => false
        | .ok forms =>
          (List.range forms.length).all fun fi =>
            match forms[fi]? with
            | none => false
            | some form => checkFormCovered ci chunkRules bi fi form

public theorem chunkCov0 :
    checkChunkCovered 0 (xedSubsetRawChunks[0]'(by decide)) ruleChunk0 = true := by decide
public theorem chunkCov1 :
    checkChunkCovered 1 (xedSubsetRawChunks[1]'(by decide)) ruleChunk1 = true := by decide
public theorem chunkCov2 :
    checkChunkCovered 2 (xedSubsetRawChunks[2]'(by decide)) ruleChunk2 = true := by decide
public theorem chunkCov3 :
    checkChunkCovered 3 (xedSubsetRawChunks[3]'(by decide)) ruleChunk3 = true := by decide
public theorem chunkCov4 :
    checkChunkCovered 4 (xedSubsetRawChunks[4]'(by decide)) ruleChunk4 = true := by decide
public theorem chunkCov5 :
    checkChunkCovered 5 (xedSubsetRawChunks[5]'(by decide)) ruleChunk5 = true := by decide
public theorem chunkCov6 :
    checkChunkCovered 6 (xedSubsetRawChunks[6]'(by decide)) ruleChunk6 = true := by decide
public theorem chunkCov7 :
    checkChunkCovered 7 (xedSubsetRawChunks[7]'(by decide)) ruleChunk7 = true := by decide
public theorem chunkCov8 :
    checkChunkCovered 8 (xedSubsetRawChunks[8]'(by decide)) ruleChunk8 = true := by decide
public theorem chunkCov9 :
    checkChunkCovered 9 (xedSubsetRawChunks[9]'(by decide)) ruleChunk9 = true := by decide
public theorem chunkCov10 :
    checkChunkCovered 10 (xedSubsetRawChunks[10]'(by decide)) ruleChunk10 = true := by decide
public theorem chunkCov11 :
    checkChunkCovered 11 (xedSubsetRawChunks[11]'(by decide)) ruleChunk11 = true := by decide
public theorem chunkCov12 :
    checkChunkCovered 12 (xedSubsetRawChunks[12]'(by decide)) ruleChunk12 = true := by decide
public theorem chunkCov13 :
    checkChunkCovered 13 (xedSubsetRawChunks[13]'(by decide))
      (ruleChunk13 ++ ruleChunkVecSse) = true := by decide
public theorem chunkCov14 :
    checkChunkCovered 14 (xedSubsetRawChunks[14]'(by decide)) ruleChunk14 = true := by decide
public theorem chunkCov15 :
    checkChunkCovered 15 (xedSubsetRawChunks[15]'(by decide)) ruleChunk15 = true := by decide
public theorem chunkCov16 :
    checkChunkCovered 16 (xedSubsetRawChunks[16]'(by decide)) ruleChunk16 = true := by decide
public theorem chunkCov17 :
    checkChunkCovered 17 (xedSubsetRawChunks[17]'(by decide))
      (ruleChunk17 ++ ruleChunkVecAvx) = true := by decide

/-! ## 3. Pairwise Disjointness of All `409` XED Rules -/

@[expose] public def optCompat {α : Type} [BEq α] : Option α → Option α → Bool
  | some a, some b => a == b
  | _, _ => true

@[expose] public def opcodesCompat (ops1 : List UInt8) (srm1 : Option UInt8)
    (ops2 : List UInt8) (srm2 : Option UInt8) : Bool :=
  match ops1, ops2 with
  | b1 :: r1, b2 :: r2 => b1 == b2 && opcodesCompat r1 srm1 r2 srm2
  | [], [] =>
    match srm1, srm2 with
    | some base1, some base2 =>
      decide (base1.toNat < base2.toNat + 8 ∧ base2.toNat < base1.toNat + 8)
    | _, _ => true
  | [], b2 :: _ =>
    match srm1 with
    | some base1 => decide (base1.toNat ≤ b2.toNat ∧ b2.toNat < base1.toNat + 8)
    | none => true
  | b1 :: _, [] =>
    match srm2 with
    | some base2 => decide (base2.toNat ≤ b1.toNat ∧ b1.toNat < base2.toNat + 8)
    | none => true

@[expose] public def descsCompat (d₁ d₂ : XedFormDesc) : Bool :=
  (d₁.key.isVex == d₂.key.isVex) &&
  (d₁.mapNo == d₂.mapNo) &&
  optCompat d₁.key.req66? d₂.key.req66? &&
  (if (d₁.key.reqF3 && iclassRequiresRep0 d₂.key.iclass) ||
      (d₂.key.reqF3 && iclassRequiresRep0 d₁.key.iclass) then false else true) &&
  optCompat d₁.key.reqRexW? d₂.key.reqRexW? &&
  (!d₁.key.isVex || d₁.key.vexPp == d₂.key.vexPp) &&
  (!d₁.key.isVex || rolesUseYmm d₁.roles == rolesUseYmm d₂.roles) &&
  opcodesCompat d₁.key.opcodes d₁.key.srmBase? d₂.key.opcodes d₂.key.srmBase? &&
  (if d₁.key.opcodes.length == d₂.key.opcodes.length &&
      d₁.key.srmBase?.isNone && d₂.key.srmBase?.isNone then
    optCompat d₁.key.modIs3? d₂.key.modIs3? &&
    optCompat d₁.key.regFixed? d₂.key.regFixed?
  else true)

@[expose] public def entryIdEq (e₁ e₂ : XedRuleEntry) : Bool :=
  e₁.chunkIdx == e₂.chunkIdx && e₁.blkInChunk == e₂.blkInChunk && e₁.formIdx == e₂.formIdx

@[expose] public def chunkDisjointChunk (c₁ c₂ : List XedRuleEntry) : Bool :=
  c₁.all fun e₁ =>
    c₂.all fun e₂ =>
      entryIdEq e₁ e₂ || !descsCompat e₁.desc e₂.desc

@[expose] public def chunkDisjointAll (chunk : List XedRuleEntry) : Bool :=
  ruleChunksList.all fun c₂ => chunkDisjointChunk chunk c₂

public theorem chunkDisj0 : chunkDisjointAll ruleChunk0 = true := by decide
public theorem chunkDisj1 : chunkDisjointAll ruleChunk1 = true := by decide
public theorem chunkDisj2 : chunkDisjointAll ruleChunk2 = true := by decide
public theorem chunkDisj3 : chunkDisjointAll ruleChunk3 = true := by decide
public theorem chunkDisj4 : chunkDisjointAll ruleChunk4 = true := by decide
public theorem chunkDisj5 : chunkDisjointAll ruleChunk5 = true := by decide
public theorem chunkDisj6 : chunkDisjointAll ruleChunk6 = true := by decide
public theorem chunkDisj7 : chunkDisjointAll ruleChunk7 = true := by decide
public theorem chunkDisj8 : chunkDisjointAll ruleChunk8 = true := by decide
public theorem chunkDisj9 : chunkDisjointAll ruleChunk9 = true := by decide
public theorem chunkDisj10 : chunkDisjointAll ruleChunk10 = true := by decide
public theorem chunkDisj11 : chunkDisjointAll ruleChunk11 = true := by decide
public theorem chunkDisj12 : chunkDisjointAll ruleChunk12 = true := by decide
public theorem chunkDisj13 : chunkDisjointAll ruleChunk13 = true := by decide
public theorem chunkDisj14 : chunkDisjointAll ruleChunk14 = true := by decide
public theorem chunkDisj15 : chunkDisjointAll ruleChunk15 = true := by decide
public theorem chunkDisj16 : chunkDisjointAll ruleChunk16 = true := by decide
public theorem chunkDisj17 : chunkDisjointAll ruleChunk17 = true := by decide
public theorem chunkDisjVecSse : chunkDisjointAll ruleChunkVecSse = true := by decide
public theorem chunkDisjVecAvx : chunkDisjointAll ruleChunkVecAvx = true := by decide

/-! ## 4. Completeness of `decodeXed?` & `xedDecodes_deterministic` -/

private theorem resetRex_preserves (env : FieldEnv) {k : String}
    (hk : k ∉ ["REX", "REXW", "REXR", "REXX", "REXB"]) :
    (resetRex env).get k = env.get k := by
  dsimp only [resetRex]
  by_cases hr : (env.get "REX" == 0) = true
  · rw [ite_eq_left hr]
  · rw [ite_eq_right hr]
    repeat rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]

private theorem scanLegacyPrefixes_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (fuel : Nat) {k : String}
    (hk : k ∉ ["OSZ", "PREFIX66", "ASZ", "LOCK", "REP", "SEG_OVD", "HINT",
      "REX", "REXW", "REXR", "REXX", "REXB"]) :
    (scanLegacyPrefixes bytes off env fuel).1.get k = env.get k := by
  induction fuel generalizing off env with
  | zero => rfl
  | succ f ih =>
    unfold scanLegacyPrefixes
    cases readByteAt? bytes off with
    | none => rfl
    | some b =>
      dsimp only
      cases hs : stepLegacyPrefix env b with
      | none => rfl
      | some env' =>
        rw [ih _ _]
        have hkr : k ∉ ["REX", "REXW", "REXR", "REXX", "REXB"] :=
          fun hm => hk (by rcases List.mem_cons.mp hm with rfl | hm <;> simp_all)
        dsimp only [stepLegacyPrefix] at hs
        generalize b.toNat = n at hs
        bsd_elim_eq hs
        all_goals
          cases hs
          repeat rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]
          try exact resetRex_preserves env hkr
          try rfl

private theorem setLong64Sizes_get_ne (env : FieldEnv) {k : String}
    (hk : k ∉ ["EASZ", "EOSZ", "SMODE"]) :
    (setLong64Sizes env).get k = env.get k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  unfold setLong64Sizes; simp [FieldEnv.get_set_ne, hk]

public theorem evalSpinePrefix_mode_rex2 {bytes : ByteArray} {sp : XedSpace} {mp off₀ : Nat}
    {env₁ : FieldEnv} (h : evalSpinePrefix bytes = some (sp, mp, env₁, off₀)) :
    env₁.get "MODE" = 2 ∧ env₁.get "REX2" = 0 := by
  dsimp only [evalSpinePrefix] at h
  let resP := scanLegacyPrefixes bytes 0
    (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14
  change (match readByteAt? bytes resP.2 with | none => none | some b => _) = _ at h
  cases hb : readByteAt? bytes resP.2 with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h; dsimp only at h
    have hscanM : (scanLegacyPrefixes bytes 0
        (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14).1.get "MODE" = 2 := by
      rw [scanLegacyPrefixes_preserves _ _ _ _ (by decide)]
      simp [FieldEnv.get_set_ne, FieldEnv.get_set_eq]
    have hscanR : (scanLegacyPrefixes bytes 0
        (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14).1.get "REX2" = 0 := by
      rw [scanLegacyPrefixes_preserves _ _ _ _ (by decide)]
      simp [FieldEnv.get_set_ne, FieldEnv.get_empty]
    by_cases hc4 : (b == (0xC4 : UInt8) &&
        !(resP.1.get "PREFIX66" != 0 || resP.1.get "OSZ" != 0 ||
          resP.1.get "REP" != 0 || resP.1.get "LOCK" != 0 || resP.1.get "REX" != 0)) = true
    · rw [ite_eq_left hc4] at h
      cases hp1 : readByteAt? bytes (resP.2 + 1) with
      | none => rw [hp1] at h; cases h
      | some p1 =>
        cases hp2 : readByteAt? bytes (resP.2 + 2) with
        | none => rw [hp1, hp2] at h; cases h
        | some p2 =>
          rw [hp1, hp2] at h
          have hEq := Option.some.inj h
          have hP := Prod.mk.inj hEq
          rcases hP with ⟨_, _, rfl, _⟩
          refine ⟨?_, ?_⟩ <;> (
            unfold decodeVex3; rw [setLong64Sizes_get_ne _ (by decide)]
            simp [FieldEnv.get_set_ne, hscanM, hscanR])
    · rw [ite_eq_right hc4] at h
      by_cases hc5 : (b == (0xC5 : UInt8) &&
          !(resP.1.get "PREFIX66" != 0 || resP.1.get "OSZ" != 0 ||
            resP.1.get "REP" != 0 || resP.1.get "LOCK" != 0 || resP.1.get "REX" != 0)) = true
      · rw [ite_eq_left hc5] at h
        cases hp1 : readByteAt? bytes (resP.2 + 1) with
        | none => rw [hp1] at h; cases h
        | some p1 =>
          rw [hp1] at h
          have hEq := Option.some.inj h
          have hP := Prod.mk.inj hEq
          rcases hP with ⟨_, _, rfl, _⟩
          refine ⟨?_, ?_⟩ <;> (
            unfold decodeVex2 decodeVex3; rw [setLong64Sizes_get_ne _ (by decide)]
            simp [FieldEnv.get_set_ne, hscanM, hscanR])
      · rw [ite_eq_right hc5] at h
        cases hpm : peekLegacyMap bytes resP.2 with
        | none => rw [hpm] at h; cases h
        | some mp' =>
          rw [hpm] at h; dsimp only at h
          have hEq := Option.some.inj h
          have hP := Prod.mk.inj hEq
          rcases hP with ⟨_, _, rfl, _⟩
          refine ⟨?_, ?_⟩ <;> (
            rw [setLong64Sizes_get_ne _ (by decide)]
            simp [FieldEnv.get_set_ne, hscanM, hscanR])

private theorem evalModrmTail_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"])
    (h : evalModrmTail bytes off env = some (env', off')) :
    env'.get k = env.get k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  dsimp only [evalModrmTail] at h
  by_cases hm3 : (env.get "MOD" == 3) = true
  · rw [ite_eq_left hm3] at h; cases h; rfl
  · rw [ite_eq_right hm3] at h
    have htail : ∀ (env1 : FieldEnv) (off1 : Nat) (nd : Bool),
        env1.get k = env.get k →
        (if env.get "MOD" == 1 then
          match readUIntLE? bytes off1 1 with
          | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
          | none => none
        else if env.get "MOD" == 2 || nd then
          match readUIntLE? bytes off1 4 with
          | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
          | none => none
        else some (env1, off1)) = some (env', off') →
        env'.get k = env.get k := by
      intro env1 off1 nd he1 ht
      by_cases hm1 : (env.get "MOD" == 1) = true
      · rw [ite_eq_left hm1] at ht
        cases hd : readUIntLE? bytes off1 1 with
        | none => rw [hd] at ht; cases ht
        | some d => rw [hd] at ht; cases ht; simp [FieldEnv.get_set_ne, hk, he1]
      · rw [ite_eq_right hm1] at ht
        by_cases hm2 : (env.get "MOD" == 2 || nd) = true
        · rw [ite_eq_left hm2] at ht
          cases hd : readUIntLE? bytes off1 4 with
          | none => rw [hd] at ht; cases ht
          | some d => rw [hd] at ht; cases ht; simp [FieldEnv.get_set_ne, hk, he1]
        · rw [ite_eq_right hm2] at ht; cases ht; exact he1
    by_cases hrm4 : (env.get "RM" == 4) = true
    · rw [ite_eq_left hrm4] at h
      cases hsb : readByteAt? bytes off with
      | none => rw [hsb] at h; cases h
      | some sib =>
        rw [hsb] at h; dsimp only at h
        exact htail _ _ _ (by simp [FieldEnv.get_set_ne, hk]) h
    · rw [ite_eq_right hrm4] at h; dsimp only at h
      exact htail _ _ _ rfl h

public theorem evalPatternNt_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
      "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH"])
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    env'.get k = env.get k := by
  bsd_elim_eq h
  · exact evalModrmTail_preserves bytes off env
      (fun hm => hk (by rcases List.mem_cons.mp hm with rfl | hm <;> simp_all)) h
  all_goals
    first
    | (cases h; rfl; done)
    | (cases h; exact FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide)) _; done)
    | (cases h; rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide)),
        FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]; done)
    | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, hv⟩; cases hv
       rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide)),
         FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]; done)

private theorem evalPatternNt_preserves_osz (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) {env' : FieldEnv} {off' : Nat}
    (hnm : (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
        nm == "REFINING66" || nm == "IGNORE66") = false)
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    env'.get "OSZ" = env.get "OSZ" := by
  bsd_elim_eq h
  · exact evalModrmTail_preserves bytes off env (by decide) h
  all_goals
    first
    | (simp at hnm; done)
    | (cases h; rfl; done)
    | (cases h; exact FieldEnv.get_set_ne _ (by decide) _; done)
    | (cases h; rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; done)
    | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, hv⟩; cases hv
       rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; done)

private theorem matchPatToks_preserves (bytes : ByteArray) {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
      "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH"]) :
    ∀ (toks : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
      {env' : FieldEnv} {off' : Nat},
      (∀ t ∈ toks, match t with | .capture fld _ => fld ≠ k | _ => true) →
      matchPatToks bytes toks env off buf = some (env', off') →
      env'.get k = env.get k
  | [], env, off, buf, env', off', _, h => by
    dsimp only [matchPatToks] at h
    cases he : buf.isEmpty with
    | false => rw [he] at h; cases h
    | true => rw [he] at h; cases h; rfl
  | tok :: rest, env, off, buf, env', off', hsafe, h => by
    have ht := hsafe tok List.mem_cons_self
    have hr : ∀ t ∈ rest, match t with | .capture fld _ => fld ≠ k | _ => true :=
      fun t hm => hsafe t (List.mem_cons_of_mem _ hm)
    cases tok with
    | bits bs =>
      dsimp only [matchPatToks] at h
      cases htk : takeBits bytes off buf bs.length with
      | none => rw [htk] at h; cases h
      | some r1 =>
        rw [htk] at h; dsimp only at h
        cases hm : matchBitVals bs r1.1 with
        | none => rw [hm] at h; cases h
        | some _ => rw [hm] at h; exact matchPatToks_preserves bytes hk rest env r1.2.1 r1.2.2 hr h
    | capture fld bs =>
      dsimp only [matchPatToks] at h
      cases htk : takeBits bytes off buf bs.length with
      | none => rw [htk] at h; cases h
      | some r1 =>
        rw [htk] at h; dsimp only at h
        cases hm : matchBitVals bs r1.1 with
        | none => rw [hm] at h; cases h
        | some v =>
          rw [hm] at h
          have ih := matchPatToks_preserves bytes hk rest (env.set fld v) r1.2.1 r1.2.2 hr h
          have hne : k ≠ fld := fun he => ht he.symm
          exact ih.trans (FieldEnv.get_set_ne env hne v)
    | guard fld op v =>
      dsimp only [matchPatToks] at h
      cases hge : evalGuard env fld op v with
      | false => rw [hge] at h; cases h
      | true =>
        rw [hge, ite_eq_left rfl] at h
        exact matchPatToks_preserves bytes hk rest env off buf hr h
    | nt nm =>
      dsimp only [matchPatToks] at h
      cases hne : buf.isEmpty with
      | false => rw [hne] at h; cases h
      | true =>
        rw [hne] at h
        rw [ite_eq_right (by decide)] at h
        cases he : evalPatternNt bytes off env nm with
        | none => rw [he] at h; cases h
        | some r1 =>
          rw [he] at h; dsimp only at h
          exact (matchPatToks_preserves bytes hk rest r1.1 r1.2 [] hr h).trans
            (evalPatternNt_preserves bytes off env nm hk he)

public theorem formPrefixSafe_no_cap (form : XedForm) (hsafe : formPrefixSafe form = true)
    {k : String}
    (hk : k ∈ ["MODE", "REX2", "OSZ", "REP", "REXW", "VEX_PREFIX", "VL",
      "VEXDEST3", "VEXDEST210"]) :
    ∀ t ∈ form.pattern, match t with | .capture fld _ => fld ≠ k | _ => true := by
  intro t hm
  have hsafe1 := (Bool.and_eq_true _ _ |>.mp hsafe).1
  have ht := List.all_eq_true.mp hsafe1 t hm
  cases t with
  | capture fld _ =>
    intro heq; subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  | bits _ | guard _ _ _ | nt _ => trivial

public theorem formPrefixSafe_noOszAfterReset (form : XedForm)
    (hsafe : formPrefixSafe form = true) :
    noOszAfterReset form.pattern = true :=
  (Bool.and_eq_true _ _ |>.mp hsafe).2

private theorem noOszGuard_tail {t : XedPatTok} {rest : List XedPatTok}
    (h : noOszGuard (t :: rest) = true) : noOszGuard rest = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

private theorem noOszAfterReset_of_noOszGuard :
    ∀ (ts : List XedPatTok), noOszGuard ts = true → noOszAfterReset ts = true
  | [], _ => rfl
  | t :: rest, h => by
    have hr := noOszGuard_tail h
    cases t with
    | nt nm =>
      dsimp only [noOszAfterReset]
      cases (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
          nm == "REFINING66" || nm == "IGNORE66")
      · exact noOszAfterReset_of_noOszGuard rest hr
      · exact hr
    | bits _ | capture _ _ | guard _ _ _ =>
      exact noOszAfterReset_of_noOszGuard rest hr

private theorem noOszAfterReset_tail {t : XedPatTok} {rest : List XedPatTok}
    (h : noOszAfterReset (t :: rest) = true) : noOszAfterReset rest = true := by
  cases t with
  | nt nm =>
    dsimp only [noOszAfterReset] at h
    cases hc : (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
        nm == "REFINING66" || nm == "IGNORE66")
    · rw [hc] at h; exact h
    · rw [hc] at h; simp only [↓reduceIte] at h; exact noOszAfterReset_of_noOszGuard rest h
  | bits _ | capture _ _ | guard _ _ _ => exact h

@[expose] public def safePrefixToks (toks : List XedPatTok) : Prop :=
  (∀ t ∈ toks, match t with
    | .capture fld _ => fld ∉ ["MODE", "REX2", "OSZ", "REP", "REXW",
        "VEX_PREFIX", "VL", "VEXDEST3", "VEXDEST210"]
    | _ => true) ∧
  noOszAfterReset toks = true

private theorem safePrefixToks_tail {t : XedPatTok} {rest : List XedPatTok}
    (h : safePrefixToks (t :: rest)) : safePrefixToks rest :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), noOszAfterReset_tail h.2⟩

@[expose] public def envPrefixOk (env₁ env : FieldEnv) (toks : List XedPatTok) : Prop :=
  (∀ fld ∈ ["REP", "REXW", "VEX_PREFIX", "VL", "VEXDEST3", "VEXDEST210"],
    env.get fld = env₁.get fld) ∧
  (noOszGuard toks = true ∨ env.get "OSZ" = env₁.get "OSZ")

private theorem envPrefixOk_tail {env₁ env : FieldEnv} {t : XedPatTok} {rest : List XedPatTok}
    (h : envPrefixOk env₁ env (t :: rest)) : envPrefixOk env₁ env rest :=
  ⟨h.1, h.2.elim (fun hg => Or.inl (noOszGuard_tail hg)) Or.inr⟩

private theorem envPrefixOk_set_ne {env₁ env : FieldEnv} {toks : List XedPatTok}
    {fld : String} {v : Nat}
    (hne : fld ∉ ["OSZ", "REP", "REXW", "VEX_PREFIX", "VL", "VEXDEST3", "VEXDEST210"])
    (h : envPrefixOk env₁ env toks) : envPrefixOk env₁ (env.set fld v) toks := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk' : k ≠ fld := fun he => by
      subst he; exact hne (List.mem_cons_of_mem _ hk)
    exact (FieldEnv.get_set_ne env hk' v).trans (h.1 k hk)
  · rcases h.2 with hg | ho
    · exact Or.inl hg
    · have ho' : ("OSZ" : String) ≠ fld := fun he => hne (he ▸ List.mem_cons_self)
      exact Or.inr ((FieldEnv.get_set_ne env ho' v).trans ho)

@[expose] public def tokIsNon64OrRex2 : XedPatTok → Bool
  | .guard "MODE" .neq 2 => true
  | .guard "REX2" .eq 1 => true
  | _ => false

public theorem matchPatToks_non64_false (bytes : ByteArray) :
    ∀ (toks : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool),
      (∀ t ∈ toks, match t with
        | .capture fld _ => fld ≠ "MODE" ∧ fld ≠ "REX2"
        | _ => true) →
      env.get "MODE" = 2 →
      env.get "REX2" = 0 →
      toks.any tokIsNon64OrRex2 = true →
      matchPatToks bytes toks env off buf = none
  | [], _, _, _, _, _, _, hany => by simp at hany
  | tok :: rest, env, off, buf, hsafe, hmode, hrex2, hany => by
    have hsafeR : ∀ t ∈ rest, match t with
        | .capture fld _ => fld ≠ "MODE" ∧ fld ≠ "REX2"
        | _ => true := fun t hm => hsafe t (List.mem_cons_of_mem _ hm)
    simp only [List.any_cons, Bool.or_eq_true] at hany
    cases tok with
    | bits bs =>
      have hanyR : rest.any tokIsNon64OrRex2 = true := by
        rcases hany with hbad | hr; · cases hbad
        exact hr
      dsimp only [matchPatToks]
      cases takeBits bytes off buf bs.length with
      | none => rfl
      | some r1 =>
        dsimp only
        cases matchBitVals bs r1.1 with
        | none => rfl
        | some _ =>
          exact matchPatToks_non64_false bytes rest env r1.2.1 r1.2.2 hsafeR hmode hrex2 hanyR
    | capture fld bs =>
      have hanyR : rest.any tokIsNon64OrRex2 = true := by
        rcases hany with hbad | hr; · cases hbad
        exact hr
      have hne := hsafe (.capture fld bs) List.mem_cons_self
      simp only at hne
      dsimp only [matchPatToks]
      cases takeBits bytes off buf bs.length with
      | none => rfl
      | some r1 =>
        dsimp only
        cases matchBitVals bs r1.1 with
        | none => rfl
        | some v =>
          exact matchPatToks_non64_false bytes rest (env.set fld v) r1.2.1 r1.2.2 hsafeR
            (by rw [FieldEnv.get_set_ne env hne.1.symm]; exact hmode)
            (by rw [FieldEnv.get_set_ne env hne.2.symm]; exact hrex2) hanyR
    | guard fld op v =>
      dsimp only [matchPatToks]
      by_cases hbad : ((fld == "MODE" && op == .neq && v == 2) ||
          (fld == "REX2" && op == .eq && v == 1)) = true
      · have hgF : evalGuard env fld op v = false := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbad
          rcases hbad with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
          · simp [evalGuard, hmode]
          · simp [evalGuard, hrex2]
        rw [hgF]; rfl
      · have hnot : tokIsNon64OrRex2 (.guard fld op v) = false := by
          cases htok : tokIsNon64OrRex2 (.guard fld op v) with
          | false => rfl
          | true =>
            exfalso; apply hbad
            bsd_elim_eq htok <;> decide
        rw [hnot] at hany
        have hanyR : rest.any tokIsNon64OrRex2 = true := by
          rcases hany with h | hr; · cases h
          exact hr
        cases hev : evalGuard env fld op v with
        | false => rfl
        | true =>
          rw [ite_eq_left rfl]
          exact matchPatToks_non64_false bytes rest env off buf hsafeR hmode hrex2 hanyR
    | nt nm =>
      have hanyR : rest.any tokIsNon64OrRex2 = true := by
        rcases hany with hbad | hr; · cases hbad
        exact hr
      dsimp only [matchPatToks]
      cases buf.isEmpty
      · rfl
      · rw [ite_eq_right (by decide)]
        cases he : evalPatternNt bytes off env nm with
        | none => rfl
        | some r1 =>
          exact matchPatToks_non64_false bytes rest r1.1 r1.2 [] hsafeR
            (by rw [evalPatternNt_preserves bytes off env nm (by decide) he]; exact hmode)
            (by rw [evalPatternNt_preserves bytes off env nm (by decide) he]; exact hrex2)
            hanyR

private theorem takeBits_buf_le (bytes : ByteArray) (off : Nat) (n : Nat) :
    ∀ buf : List Bool, n ≤ buf.length →
      takeBits bytes off buf n = some (buf.take n, off, buf.drop n)
  | buf, hle => by
    induction n generalizing buf with
    | zero => simp [takeBits]
    | succ k ih =>
      cases buf with
      | nil => simp at hle
      | cons b rest =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hle
        simp only [takeBits, ih rest hle, List.take_succ_cons, List.drop_succ_cons]

private theorem takeBits_empty_pos (bytes : ByteArray) (off : Nat) {n : Nat}
    (h1 : 0 < n) (h8 : n ≤ 8) :
    takeBits bytes off [] n =
      match readByteAt? bytes off with
      | none => none
      | some byte => some ((byteBitsMSB byte).take n, off + 1, (byteBitsMSB byte).drop n) := by
  cases n with
  | zero => omega
  | succ k =>
    unfold takeBits
    cases hb : readByteAt? bytes off with
    | none => rfl
    | some byte =>
      dsimp only [byteBitsMSB]
      have hk7 : k ≤ [((byte.toNat / 64) % 2 == 1), ((byte.toNat / 32) % 2 == 1),
          ((byte.toNat / 16) % 2 == 1), ((byte.toNat / 8) % 2 == 1),
          ((byte.toNat / 4) % 2 == 1), ((byte.toNat / 2) % 2 == 1),
          (byte.toNat % 2 == 1)].length := by simp; omega
      rw [takeBits_buf_le bytes (off + 1) k _ hk7]
      simp

private def foldBitsBool (l : List Bool) : Nat :=
  l.foldl (fun a bit => a * 2 + if bit then 1 else 0) 0

private theorem byteBitsMSB_folds_aux :
    (List.range 16).all (fun hi => (List.range 16).all (fun lo =>
      (foldBitsBool (byteBitsMSB (UInt8.ofNat (hi * 16 + lo))) == hi * 16 + lo) &&
      (foldBitsBool ((byteBitsMSB (UInt8.ofNat (hi * 16 + lo))).take 5) == (hi * 16 + lo) / 8) &&
      (foldBitsBool ((byteBitsMSB (UInt8.ofNat (hi * 16 + lo))).take 2) == (hi * 16 + lo) / 64) &&
      (foldBitsBool (((byteBitsMSB (UInt8.ofNat (hi * 16 + lo))).drop 2).take 3) ==
        ((hi * 16 + lo) / 8) % 8))) = true := by
  decide

private theorem byteBitsMSB_folds_mem (b : UInt8) :
    (foldBitsBool (byteBitsMSB b) = b.toNat) ∧
    (foldBitsBool ((byteBitsMSB b).take 5) = b.toNat / 8) ∧
    (foldBitsBool ((byteBitsMSB b).take 2) = b.toNat / 64) ∧
    (foldBitsBool (((byteBitsMSB b).drop 2).take 3) = (b.toNat / 8) % 8) := by
  have hlt := b.toNat_lt
  have hhi : b.toNat / 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hlo : b.toNat % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp byteBitsMSB_folds_aux (b.toNat / 16) hhi
  have h2 := List.all_eq_true.mp h1 (b.toNat % 16) hlo
  have hmul : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
  have hbyte : UInt8.ofNat b.toNat = b := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp
  rw [hmul, hbyte] at h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

private theorem foldl_byteBitsMSB_eq (b : UInt8) :
    (byteBitsMSB b).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 = b.toNat :=
  (byteBitsMSB_folds_mem b).1

private theorem matchBitVals_go_eq_foldl :
    ∀ (pat : List XedBitVal) (bits : List Bool) (acc v : Nat),
      pat.length = bits.length →
      matchBitVals.go acc pat bits = some v →
      v = bits.foldl (fun a bit => a * 2 + if bit then 1 else 0) acc
  | [], [], _, _, _, h => by simp [matchBitVals.go] at h; exact h.symm
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl
  | .b0 :: ps, false :: bs, acc, v, hl, h => by
    simp only [matchBitVals.go] at h
    simpa [List.foldl_cons] using
      matchBitVals_go_eq_foldl ps bs (acc * 2) v (by simpa using hl) h
  | .b0 :: _, true :: _, _, _, _, h => by simp [matchBitVals.go] at h
  | .b1 :: _, false :: _, _, _, _, h => by simp [matchBitVals.go] at h
  | .b1 :: ps, true :: bs, acc, v, hl, h => by
    simp only [matchBitVals.go] at h
    simpa [List.foldl_cons] using
      matchBitVals_go_eq_foldl ps bs (acc * 2 + 1) v (by simpa using hl) h
  | .wild :: ps, b :: bs, acc, v, hl, h => by
    simp only [matchBitVals.go] at h
    simpa [List.foldl_cons] using
      matchBitVals_go_eq_foldl ps bs (acc * 2 + if b then 1 else 0) v (by simpa using hl) h

private theorem matchBitVals_go_bitsToNatAux_eq :
    ∀ (pat : List XedBitVal) (bits : List Bool) (acc k v : Nat),
      bitsToNatAux acc pat = some k →
      matchBitVals.go acc pat bits = some v →
      bits = pat.map (fun | .b1 => true | _ => false) ∧ v = k
  | [], [], _, _, _, hk, hv =>
    ⟨rfl, (Option.some.inj hv).symm.trans (Option.some.inj hk)⟩
  | [], _ :: _, _, _, _, _, hv => by cases hv
  | x :: _, [], _, _, _, _, hv => by cases x <;> dsimp only [matchBitVals.go] at hv <;> cases hv
  | .b0 :: ps, false :: bs, acc, k, v, hk, hv => by
    dsimp only [bitsToNatAux] at hk; dsimp only [matchBitVals.go] at hv
    obtain ⟨hb, he⟩ := matchBitVals_go_bitsToNatAux_eq ps bs (acc * 2) k v hk hv
    exact ⟨by simp [hb], he⟩
  | .b0 :: _, true :: _, _, _, _, _, hv => by dsimp only [matchBitVals.go] at hv; cases hv
  | .b1 :: _, false :: _, _, _, _, _, hv => by dsimp only [matchBitVals.go] at hv; cases hv
  | .b1 :: ps, true :: bs, acc, k, v, hk, hv => by
    dsimp only [bitsToNatAux] at hk; dsimp only [matchBitVals.go] at hv
    obtain ⟨hb, he⟩ := matchBitVals_go_bitsToNatAux_eq ps bs (acc * 2 + 1) k v hk hv
    exact ⟨by simp [hb], he⟩
  | .wild :: _, _, _, _, _, hk, _ => by dsimp only [bitsToNatAux] at hk; cases hk

private theorem matchBitVals_bits8_eq {bs : List XedBitVal} {b byte : UInt8} {v : Nat}
    (hb : bits8ToByte? bs = some b) (hm : matchBitVals bs (byteBitsMSB byte) = some v) :
    byte = b := by
  unfold bits8ToByte? at hb
  cases hlen : (bs.length == 8) with
  | false => simp [hlen] at hb
  | true =>
    simp only [hlen, ↓reduceIte, Option.map_eq_some_iff] at hb
    rcases hb with ⟨n, hn, rfl⟩
    have h8 : bs.length = 8 := beq_iff_eq.mp hlen
    obtain ⟨hbits, rfl⟩ := matchBitVals_go_bitsToNatAux_eq bs (byteBitsMSB byte) 0 n v hn hm
    have hfold : (byteBitsMSB byte).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 =
        byte.toNat := foldl_byteBitsMSB_eq byte
    have hval := matchBitVals_go_eq_foldl bs (byteBitsMSB byte) 0 v (by simp [byteBitsMSB, h8]) hm
    have heq : byte.toNat = v := hfold.symm.trans hval.symm
    have hbv : (UInt8.ofNat v).toNat = v := by
      have hlt : v < 256 := by rw [← heq]; exact byte.toNat_lt
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (heq.trans hbv.symm))

private theorem bitsToNatAux_bound :
    ∀ (bs : List XedBitVal) (acc n : Nat),
      bitsToNatAux acc bs = some n →
      acc * 2 ^ bs.length ≤ n ∧ n < (acc + 1) * 2 ^ bs.length
  | [], acc, n, h => by dsimp only [bitsToNatAux] at h; injection h with h; subst h; simp
  | .b0 :: rest, acc, n, h => by
    dsimp only [bitsToNatAux] at h
    obtain ⟨h1, h2⟩ := bitsToNatAux_bound rest (acc * 2) n h
    have hp : 2 ^ (XedBitVal.b0 :: rest).length = 2 * 2 ^ rest.length := by
      simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [hp, ← Nat.mul_assoc]
    have hmul : (acc * 2 + 1) * 2 ^ rest.length ≤ (acc + 1) * (2 * 2 ^ rest.length) := by
      have heq : acc * 2 + 2 = (acc + 1) * 2 := by omega
      calc (acc * 2 + 1) * 2 ^ rest.length
        _ ≤ (acc * 2 + 2) * 2 ^ rest.length := Nat.mul_le_mul_right _ (by omega)
        _ = (acc + 1) * (2 * 2 ^ rest.length) := by rw [heq, Nat.mul_assoc]
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hmul⟩
  | .b1 :: rest, acc, n, h => by
    dsimp only [bitsToNatAux] at h
    obtain ⟨h1, h2⟩ := bitsToNatAux_bound rest (acc * 2 + 1) n h
    have hp : 2 ^ (XedBitVal.b1 :: rest).length = 2 * 2 ^ rest.length := by
      simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [hp]
    have hmul1 : acc * (2 * 2 ^ rest.length) ≤ (acc * 2 + 1) * 2 ^ rest.length := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have hmul2 : (acc * 2 + 1 + 1) * 2 ^ rest.length = (acc + 1) * (2 * 2 ^ rest.length) := by
      have heq : acc * 2 + 1 + 1 = (acc + 1) * 2 := by omega
      rw [heq, Nat.mul_assoc]
    exact ⟨Nat.le_trans hmul1 h1, hmul2 ▸ h2⟩
  | .wild :: _, _, _, h => by dsimp only [bitsToNatAux] at h; cases h

private theorem matchBitVals_bits5_eq {bs : List XedBitVal} {hi v : Nat} {bits5 : List Bool}
    (h5 : bits5ToNat? bs = some hi) (_hlen : bits5.length = 5)
    (hm : matchBitVals bs bits5 = some v) : v = hi := by
  dsimp only [bits5ToNat?] at h5
  cases hl : (bs.length == 5) with
  | false => rw [hl] at h5; cases h5
  | true =>
    simp only [hl, ↓reduceIte] at h5
    exact (matchBitVals_go_bitsToNatAux_eq bs bits5 0 hi v h5 hm).2

private theorem parseRegPat?_len {rp : List XedBitVal} {rf : Option Nat}
    (hrp : parseRegPat? rp = some rf) : rp.length = 3 := by
  dsimp only [parseRegPat?] at hrp
  by_cases hw : (rp == [.wild, .wild, .wild]) = true
  · rw [beq_iff_eq.mp hw]; rfl
  · rw [ite_eq_right hw] at hrp
    by_cases h3 : (rp.length == 3) = true
    · exact beq_iff_eq.mp h3
    · rw [ite_eq_right h3] at hrp; cases hrp

private theorem matchBitVals_regPat_eq {rp : List XedBitVal} {rf : Option Nat}
    {bits3 : List Bool} {v : Nat} (hrp : parseRegPat? rp = some rf)
    (_hlen : bits3.length = 3) (hm : matchBitVals rp bits3 = some v) :
    rf.all (· == v) = true := by
  dsimp only [parseRegPat?] at hrp
  by_cases hw : (rp == [.wild, .wild, .wild]) = true
  · rw [ite_eq_left hw] at hrp; cases hrp; rfl
  · rw [ite_eq_right hw] at hrp
    by_cases h3 : (rp.length == 3) = true
    · rw [ite_eq_left h3, Option.map_eq_some_iff] at hrp
      rcases hrp with ⟨n, hn, rfl⟩
      have heq := (matchBitVals_go_bitsToNatAux_eq rp bits3 0 n v hn hm).2
      simp [heq]
    · rw [ite_eq_right h3] at hrp; cases hrp

private theorem byteBitsMSB_take5_fold (b : UInt8) :
    ((byteBitsMSB b).take 5).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 = b.toNat / 8 :=
  (byteBitsMSB_folds_mem b).2.1

private theorem byteBitsMSB_take2_fold (b : UInt8) :
    ((byteBitsMSB b).take 2).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 = b.toNat / 64 :=
  (byteBitsMSB_folds_mem b).2.2.1

private theorem byteBitsMSB_mid3_fold (b : UInt8) :
    (((byteBitsMSB b).drop 2).take 3).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 =
      (b.toNat / 8) % 8 :=
  (byteBitsMSB_folds_mem b).2.2.2

private theorem bytesMatchOpcodes_append_singleton (bytes : ByteArray) (off₀ : Nat)
    (ops : List UInt8) (b : UInt8)
    (h1 : bytesMatchOpcodes bytes off₀ ops = true)
    (h2 : readByteAt? bytes (off₀ + ops.length) = some b) :
    bytesMatchOpcodes bytes off₀ (ops ++ [b]) = true := by
  induction ops generalizing off₀ with
  | nil =>
    dsimp only [List.length_nil] at h2; rw [Nat.add_zero] at h2
    dsimp only [List.nil_append, bytesMatchOpcodes]
    rw [h2]; dsimp only; rw [beq_self_eq_true]; rfl
  | cons x xs ih =>
    dsimp only [List.cons_append, bytesMatchOpcodes] at h1 ⊢
    cases hr : readByteAt? bytes off₀ with
    | none => rw [hr] at h1; cases h1
    | some b' =>
      rw [hr] at h1; dsimp only at h1 ⊢
      obtain ⟨hx, hxs⟩ := Bool.and_eq_true _ _ |>.mp h1
      refine Bool.and_eq_true _ _ |>.mpr ⟨hx, ?_⟩
      have h2' : readByteAt? bytes ((off₀ + 1) + xs.length) = some b := by
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length] using h2
      exact ih (off₀ + 1) hxs h2'

private theorem matchBitVals_b0_3_byte (byte : UInt8) {v3 : Nat}
    (hm : matchBitVals [.b0, .b0, .b0] (((byteBitsMSB byte).drop 5).take 3) = some v3) :
    byte.toNat % 8 = 0 := by
  unfold byteBitsMSB matchBitVals matchBitVals.go at hm
  cases h4 : ((byte.toNat / 4) % 2 == 1) <;>
    cases h2 : ((byte.toNat / 2) % 2 == 1) <;>
    cases h1 : (byte.toNat % 2 == 1) <;>
    simp only [h4, h2, h1, List.drop, List.take] at hm
  all_goals first
    | (cases hm; done)
    | (simp only [beq_eq_false_iff_ne] at h4 h2 h1; omega)

public theorem evalGuard_eq_iff {env : FieldEnv} {fld : String} {op : XedGuardOp} {v : Nat} :
    evalGuard env fld op v = true ↔
      match op with | .eq => env.get fld = v | .neq => env.get fld ≠ v := by
  cases op <;> simp [evalGuard]

public structure ScanPrefixInv (st : PatScanState) (env₁ : FieldEnv)
    (bytes : ByteArray) (off₀ : Nat) : Prop where
  seen_nt_mod : st.seenModrmNt = true → st.modIs3? = some false
  mod_none_reg : st.modIs3? = none → st.regFixed? = none
  opcodes_ok : bytesMatchOpcodes bytes off₀ st.opcodes = true
  srm_ok : ∀ base, st.srmBase? = some base →
    ∃ b, readByteAt? bytes (off₀ + st.opcodes.length) = some b ∧
      base.toNat ≤ b.toNat ∧ b.toNat < base.toNat + 8
  mod_ok : ∀ m, st.modIs3? = some m →
    ∃ b, readByteAt? bytes (off₀ + st.opcodes.length) = some b ∧
      (b.toNat / 64 == 3) = m ∧ st.regFixed?.all (· == ((b.toNat / 8) % 8)) = true
  osz_ok : ∀ b, st.req66? = some b → (env₁.get "OSZ" == 1) = b
  rep_f3 : st.reqF3 = true → env₁.get "REP" = 3
  rep_0 : st.seenRep0 = true → env₁.get "REP" = 0
  rexw_ok : ∀ b, st.reqRexW? = some b → (env₁.get "REXW" == 1) = b
  vexpp_ok : st.seenVexPp = true → env₁.get "VEX_PREFIX" = st.vexPp
  vexvl_ok : st.seenVexVl = true → env₁.get "VL" = st.vexVl

@[expose] public def scanCurOk (st : PatScanState) (off₀ curOff : Nat) : Prop :=
  (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) = false →
  curOff = off₀ + st.opcodes.length + (if st.srmBase?.isSome then 1 else 0)

private theorem applyGuardState_inv {st st' : PatScanState} {env env₁ : FieldEnv}
    {bytes : ByteArray} {off₀ : Nat} {fld : String} {op : XedGuardOp} {v : Nat}
    {rest : List XedPatTok}
    (henv : envPrefixOk env₁ env (.guard fld op v :: rest))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (heval : evalGuard env fld op v = true)
    (hg : applyGuardState st fld op v = some st') :
    ScanPrefixInv st' env₁ bytes off₀ := by
  have hgEq := evalGuard_eq_iff.mp heval
  have hosz : fld = "OSZ" → env.get "OSZ" = env₁.get "OSZ" := by
    intro hfld; subst hfld
    rcases henv.2 with hno | ho
    · cases hno
    · exact ho
  have hrep := henv.1 "REP" (by decide)
  have hrexw := henv.1 "REXW" (by decide)
  have hvpp := henv.1 "VEX_PREFIX" (by decide)
  have hvl := henv.1 "VL" (by decide)
  bsd_elim_eq hg
  all_goals
    first
    | (cases hg; exact { hinv with }; done)
    | (cases hg; exact { hinv with vexpp_ok := fun _ => hvpp ▸ hgEq }; done)
    | (cases hg; exact { hinv with vexvl_ok := fun _ => hvl ▸ hgEq }; done)
    | (cases hg
       refine { hinv with
         osz_ok := ?_, rep_f3 := ?_, rep_0 := ?_, rexw_ok := ?_, vexpp_ok := ?_,
         vexvl_ok := ?_ } <;>
       first
       | exact hinv.osz_ok
       | exact hinv.rep_f3
       | exact hinv.rep_0
       | exact hinv.rexw_ok
       | exact hinv.vexpp_ok
       | exact hinv.vexvl_ok
       | (intro b hb; cases hb; simp [← hosz rfl, hgEq]; done)
       | (intro _; exact hrep ▸ hgEq; done)
       | (intro b hb; cases hb; simp [← hrexw, hgEq]; done)
       | (intro _; exact hvpp ▸ hgEq; done)
       | (intro _; exact hvl ▸ hgEq; done))
    | (cases hq : st.reqMap? with
       | none => rw [hq] at hg; cases hg; exact { hinv with }
       | some m0 =>
         rw [hq] at hg; dsimp only at hg
         by_cases hm : (v == m0) = true
         · rw [ite_eq_left hm] at hg; cases hg; exact hinv
         · rw [ite_eq_right hm] at hg; cases hg)

private theorem applyGuardState_curOk {st st' : PatScanState} {off₀ curOff : Nat}
    {fld : String} {op : XedGuardOp} {v : Nat}
    (hcur : scanCurOk st off₀ curOff) (hg : applyGuardState st fld op v = some st') :
    scanCurOk st' off₀ curOff := by
  bsd_elim_eq hg
  all_goals
    first
    | (cases hg; exact hcur; done)
    | (cases hq : st.reqMap? with
       | none => rw [hq] at hg; cases hg; exact hcur
       | some m0 =>
         rw [hq] at hg; dsimp only at hg
         by_cases hm : (v == m0) = true
         · rw [ite_eq_left hm] at hg; cases hg; exact hcur
         · rw [ite_eq_right hm] at hg; cases hg)

private theorem step_bits_srm0_prefix (bytes : ByteArray) (env₁ : FieldEnv) (off₀ : Nat)
    (bs : List XedBitVal) (rest2 : List XedPatTok) (st stEnd : PatScanState)
    (env : FieldEnv) (curOff : Nat) {env₂ : FieldEnv} {off₂ : Nat} {hi : Nat}
    (hcur : scanCurOk st off₀ curOff)
    (henv : envPrefixOk env₁ env
      (.bits bs :: .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (hb5 : bits5ToNat? bs = some hi)
    (hnotB : !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none ||
      st.seenModrmNt) = true)
    (hscan : scanPatToks { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] } rest2 =
      some stEnd)
    (hmat : matchPatToks bytes
      (.bits bs :: .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2)
      env curOff [] = some (env₂, off₂)) :
    ∃ st1 env1 curOff1,
      scanPatToks st1 rest2 = some stEnd ∧
      matchPatToks bytes rest2 env1 curOff1 [] = some (env₂, off₂) ∧
      envPrefixOk env₁ env1 rest2 ∧
      ScanPrefixInv st1 env₁ bytes off₀ ∧ scanCurOk st1 off₀ curOff1 := by
  have hnot : st.srmBase?.isSome = false ∧ st.modIs3?.isSome = false ∧
      (st.immShape != .none) = false ∧ st.seenModrmNt = false := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
      not_or, Bool.not_eq_true] at hnotB
    exact ⟨hnotB.1.1.1, hnotB.1.1.2, hnotB.1.2, hnotB.2⟩
  have hcurOff : curOff = off₀ + st.opcodes.length := by
    have ho := hcur (by simp [hnot.2.1, hnot.2.2.2, hnot.2.2.1])
    simp [hnot.1] at ho; exact ho
  obtain ⟨hlen5, hhi32, _⟩ := bits5ToNat?_spec hb5
  dsimp only [matchPatToks] at hmat
  rw [hlen5, takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
  cases hrb : readByteAt? bytes curOff with
  | none => rw [hrb] at hmat; cases hmat
  | some byte =>
    rw [hrb] at hmat; dsimp only at hmat
    cases hm5 : matchBitVals bs ((byteBitsMSB byte).take 5) with
    | none => rw [hm5] at hmat; cases hmat
    | some v5 =>
      rw [hm5] at hmat; dsimp only at hmat
      have hv5Eq : v5 = hi := matchBitVals_bits5_eq hb5 (by simp [byteBitsMSB]) hm5
      have hval5 := matchBitVals_go_eq_foldl bs ((byteBitsMSB byte).take 5) 0 v5
        (by simp [hlen5, byteBitsMSB]) hm5
      have hdiv : byte.toNat / 8 = hi := by
        rw [← hv5Eq, hval5, byteBitsMSB_take5_fold]
      have hlen3 : ([XedBitVal.b0, .b0, .b0] : List XedBitVal).length = 3 := rfl
      have hdrop5len : ((byteBitsMSB byte).drop 5).length = 3 := by simp [byteBitsMSB]
      rw [hlen3, takeBits_buf_le bytes (curOff + 1) 3 _ (by omega)] at hmat
      dsimp only at hmat
      cases hm3 : matchBitVals [.b0, .b0, .b0] (((byteBitsMSB byte).drop 5).take 3) with
      | none => rw [hm3] at hmat; cases hmat
      | some v3 =>
        rw [hm3] at hmat; dsimp only at hmat
        have hdrop8 : ((byteBitsMSB byte).drop 5).drop 3 = [] := by simp [byteBitsMSB]
        rw [hdrop8] at hmat
        cases hge : evalGuard (env.set "SRM" v3) "SRM" .eq 0 with
        | false => rw [hge] at hmat; cases hmat
        | true =>
          rw [hge, ite_eq_left rfl] at hmat
          have hmod0 : byte.toNat % 8 = 0 := matchBitVals_b0_3_byte byte hm3
          have hbyteEq : byte = UInt8.ofNat (hi * 8) := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            have hnat : (UInt8.ofNat (hi * 8)).toNat = hi * 8 :=
              toNat_ofNat_lt_256 (by omega)
            simp only [UInt8.toNat_toBitVec]; rw [hnat]; omega
          subst hbyteEq
          have henv' : envPrefixOk env₁ (env.set "SRM" v3) rest2 :=
            envPrefixOk_set_ne (by decide)
              (envPrefixOk_tail (envPrefixOk_tail (envPrefixOk_tail henv)))
          have hinv' : ScanPrefixInv { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] }
              env₁ bytes off₀ :=
            { hinv with
              opcodes_ok := bytesMatchOpcodes_append_singleton bytes off₀ st.opcodes
                (UInt8.ofNat (hi * 8)) hinv.opcodes_ok (hcurOff ▸ hrb)
              srm_ok := fun base hs => by
                have h := hnot.1; rw [hs] at h; cases h
              mod_ok := fun m hm => by
                have h := hnot.2.1; rw [hm] at h; cases h }
          have hcur' : scanCurOk { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] }
              off₀ (curOff + 1) := fun _ => by
            simp only [List.length_append, List.length_singleton, hnot.1,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
          exact ⟨{ st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] },
            env.set "SRM" v3, curOff + 1, hscan, hmat, henv', hinv', hcur'⟩

local macro "xed_scan_step!" ih:term "," rest:term "," st:term "," env:term "," off:term ","
    hsafe:term "," henv:term "," hinv:term "," hcur:term "," hscan:term "," hmat:term : tactic =>
  `(tactic| exact $ih _ _ _ $rest $st _ $env $off $hsafe $henv $hinv $hcur $hscan $hmat)

private theorem scanStep_nt_prefix (bytes : ByteArray) (env₁ : FieldEnv) (off₀ : Nat)
    (nm : String) (rest : List XedPatTok) (st stEnd : PatScanState) (env : FieldEnv)
    (curOff : Nat) {env₂ : FieldEnv} {off₂ : Nat}
    (hsafe : safePrefixToks (.nt nm :: rest))
    (henv : envPrefixOk env₁ env (.nt nm :: rest))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (hcur : scanCurOk st off₀ curOff)
    (hscan : scanPatToks st (.nt nm :: rest) = some stEnd)
    (hmat : matchPatToks bytes (.nt nm :: rest) env curOff [] = some (env₂, off₂)) :
    ∃ st1 env1 curOff1,
      scanPatToks st1 rest = some stEnd ∧
      matchPatToks bytes rest env1 curOff1 [] = some (env₂, off₂) ∧
      envPrefixOk env₁ env1 rest ∧
      ScanPrefixInv st1 env₁ bytes off₀ ∧
      scanCurOk st1 off₀ curOff1 := by
  dsimp only [matchPatToks, List.isEmpty] at hmat
  rw [ite_eq_right (by decide)] at hmat
  cases hev : evalPatternNt bytes curOff env nm with
  | none => rw [hev] at hmat; cases hmat
  | some r1 =>
    rw [hev] at hmat; dsimp only at hmat
    have henv' : envPrefixOk env₁ r1.1 rest := by
      refine ⟨fun fld hmem => ?_, ?_⟩
      · have henvF := henv.1 fld hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hne : fld ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
            "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH"] := by
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (evalPatternNt_preserves bytes curOff env nm hne hev).trans henvF
      · cases hres : (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
            nm == "REFINING66" || nm == "IGNORE66")
        · have hoszEq := evalPatternNt_preserves_osz bytes curOff env nm hres hev
          exact (envPrefixOk_tail henv).2.elim Or.inl (fun ho => Or.inr (hoszEq.trans ho))
        · have hno := hsafe.2
          dsimp only [noOszAfterReset] at hno
          rw [hres] at hno; simp only [↓reduceIte] at hno
          exact Or.inl hno
    change (if nm == "MODRM" then
      if st.modIs3? != some false || st.seenModrmNt || st.immShape != .none then none
      else scanPatToks { st with seenModrmNt := true } rest
    else if nm == "DF64" then
      scanPatToks { st with hasDf64 := true } rest
    else if nm == "FORCE64" then
      scanPatToks { st with hasForce64 := true } rest
    else if nm == "IMMUNE66" then
      scanPatToks { st with seenImmune66 := true } rest
    else if nm == "REFINING66" || nm == "IGNORE66" then
      scanPatToks { st with seenRefining66 := true } rest
    else if nm == "IMMUNE66_LOOP64" then
      if !st.hasDf64 then none else scanPatToks st rest
    else if nm == "BRANCH_HINT" || nm == "CET_NO_TRACK" || nm == "REMOVE_SEGMENT" then
      scanPatToks st rest
    else
      match ntImmShape? nm with
      | some ish =>
        if st.immShape != .none then none
        else scanPatToks { st with immShape := ish } rest
      | none => none) = some stEnd at hscan
    by_cases h1 : (nm == "MODRM") = true
    · rw [ite_eq_left h1] at hscan
      by_cases hnot : (st.modIs3? != some false || st.seenModrmNt || st.immShape != .none) = true
      · rw [ite_eq_left hnot] at hscan; cases hscan
      · rw [ite_eq_right hnot] at hscan
        have hinv' : ScanPrefixInv { st with seenModrmNt := true } env₁ bytes off₀ :=
          { hinv with
            seen_nt_mod := fun _ => by
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hnot
              exact hnot.1.1 }
        have hcur' : scanCurOk { st with seenModrmNt := true } off₀ r1.2 := fun hf => by simp at hf
        exact ⟨_, r1.1, r1.2, hscan, hmat, henv', hinv', hcur'⟩
    · rw [ite_eq_right h1] at hscan
      by_cases hm : (nm == "DF64") = true
      · rw [ite_eq_left hm] at hscan
        have heq : nm = "DF64" := beq_iff_eq.mp hm
        have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
        exact ⟨{ st with hasDf64 := true }, r1.1, r1.2, hscan, hmat, henv', { hinv with },
          fun hf => hr1 ▸ hcur hf⟩
      · rw [ite_eq_right hm] at hscan
        by_cases hf64 : (nm == "FORCE64") = true
        · rw [ite_eq_left hf64] at hscan
          have heq : nm = "FORCE64" := beq_iff_eq.mp hf64
          have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
          exact ⟨{ st with hasForce64 := true }, r1.1, r1.2, hscan, hmat, henv', { hinv with },
            fun hf => hr1 ▸ hcur hf⟩
        · rw [ite_eq_right hf64] at hscan
          by_cases him66 : (nm == "IMMUNE66") = true
          · rw [ite_eq_left him66] at hscan
            have heq : nm = "IMMUNE66" := beq_iff_eq.mp him66
            have hr1 : r1.2 = curOff := by
              rw [heq] at hev; dsimp only [evalPatternNt] at hev
              by_cases hrc : (env.get "REP" != 0 && env.get "OSZ" != 0) = true
              · rw [ite_eq_left hrc] at hev; cases hev
              · rw [ite_eq_right hrc] at hev; cases hev; rfl
            exact ⟨{ st with seenImmune66 := true }, r1.1, r1.2, hscan, hmat, henv',
              { hinv with }, fun hf => hr1 ▸ hcur hf⟩
          · rw [ite_eq_right him66] at hscan
            by_cases href66 : (nm == "REFINING66" || nm == "IGNORE66") = true
            · rw [ite_eq_left href66] at hscan
              have hr1 : r1.2 = curOff := by
                simp only [Bool.or_eq_true, beq_iff_eq] at href66
                rcases href66 with rfl | rfl <;> (cases hev; rfl)
              exact ⟨{ st with seenRefining66 := true }, r1.1, r1.2, hscan, hmat, henv',
                { hinv with }, fun hf => hr1 ▸ hcur hf⟩
            · rw [ite_eq_right href66] at hscan
              by_cases hloop : (nm == "IMMUNE66_LOOP64") = true
              · rw [ite_eq_left hloop] at hscan
                cases hdf : st.hasDf64
                · rw [hdf] at hscan; cases hscan
                · rw [hdf] at hscan
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hscan
                  have heq : nm = "IMMUNE66_LOOP64" := beq_iff_eq.mp hloop
                  have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
                  exact ⟨st, r1.1, r1.2, hscan, hmat, henv', hinv, fun hf => hr1 ▸ hcur hf⟩
              · rw [ite_eq_right hloop] at hscan
                by_cases himm :
                    (nm == "BRANCH_HINT" || nm == "CET_NO_TRACK" || nm == "REMOVE_SEGMENT") = true
                · rw [ite_eq_left himm] at hscan
                  have hr1 : r1.2 = curOff := by
                    simp only [Bool.or_eq_true, beq_iff_eq] at himm
                    rcases himm with (rfl | rfl) | rfl <;> (cases hev; rfl)
                  exact ⟨st, r1.1, r1.2, hscan, hmat, henv', hinv, fun hf => hr1 ▸ hcur hf⟩
                · rw [ite_eq_right himm] at hscan
                  cases hnt : ntImmShape? nm with
                  | none => rw [hnt] at hscan; cases hscan
                  | some ish =>
                    rw [hnt] at hscan; dsimp only at hscan
                    by_cases hisn : (st.immShape != .none) = true
                    · rw [ite_eq_left hisn] at hscan; cases hscan
                    · rw [ite_eq_right hisn] at hscan
                      have hcur' : scanCurOk { st with immShape := ish } off₀ r1.2 := fun hf => by
                        have hne : ish ≠ .none := by
                          bsd_elim_eq hnt
                          all_goals (injection hnt with hnt; subst hnt; decide)
                        simp [hne] at hf
                      exact ⟨{ st with immShape := ish }, r1.1, r1.2, hscan, hmat, henv',
                        { hinv with }, hcur'⟩

private theorem scanStep_bits_prefix (bytes : ByteArray) (env₁ : FieldEnv) (off₀ : Nat)
    (bs : List XedBitVal) (rest : List XedPatTok) (st stEnd : PatScanState) (env : FieldEnv)
    (curOff : Nat) {env₂ : FieldEnv} {off₂ : Nat}
    (hsafe : safePrefixToks (.bits bs :: rest))
    (henv : envPrefixOk env₁ env (.bits bs :: rest))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (hcur : scanCurOk st off₀ curOff)
    (hscan : scanPatToks st (.bits bs :: rest) = some stEnd)
    (hmat : matchPatToks bytes (.bits bs :: rest) env curOff [] = some (env₂, off₂)) :
    ∃ st1 env1 curOff1 rest',
      rest'.length ≤ rest.length ∧
      safePrefixToks rest' ∧
      envPrefixOk env₁ env1 rest' ∧
      ScanPrefixInv st1 env₁ bytes off₀ ∧
      scanCurOk st1 off₀ curOff1 ∧
      scanPatToks st1 rest' = some stEnd ∧
      matchPatToks bytes rest' env1 curOff1 [] = some (env₂, off₂) := by
  rcases scanPatToks_bits_elim hscan with
    ⟨b, hb8, hnotB, hscan'⟩ | ⟨hi, rest2, _, hb5, rfl, hnotB, hscan'⟩ |
      ⟨hi, rest2, _, hb5, rfl, hnotB, hscan'⟩
  · have hnot : st.srmBase?.isSome = false ∧ st.modIs3?.isSome = false ∧
        (st.immShape != .none) = false ∧ st.seenModrmNt = false := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
        not_or, Bool.not_eq_true] at hnotB
      exact ⟨hnotB.1.1.1, hnotB.1.1.2, hnotB.1.2, hnotB.2⟩
    obtain ⟨hlen8, _⟩ := bits8ToByte?_spec hb8
    have hcurOff : curOff = off₀ + st.opcodes.length := by
      have ho := hcur (by simp [hnot.2.1, hnot.2.2.2, hnot.2.2.1])
      simp [hnot.1] at ho; exact ho
    dsimp only [matchPatToks] at hmat
    rw [hlen8, takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
    cases hrb : readByteAt? bytes curOff with
    | none => rw [hrb] at hmat; cases hmat
    | some byte =>
      rw [hrb] at hmat; dsimp only at hmat
      have htake8 : (byteBitsMSB byte).take 8 = byteBitsMSB byte :=
        List.take_of_length_le (by simp [byteBitsMSB])
      have hdrop8 : (byteBitsMSB byte).drop 8 = [] :=
        List.drop_of_length_le (by simp [byteBitsMSB])
      rw [htake8, hdrop8] at hmat
      cases hm : matchBitVals bs (byteBitsMSB byte) with
      | none => rw [hm] at hmat; cases hmat
      | some _ =>
        rw [hm] at hmat; dsimp only at hmat
        have hbyteEq : byte = b := matchBitVals_bits8_eq hb8 hm
        subst hbyteEq
        have hinv' : ScanPrefixInv { st with opcodes := st.opcodes ++ [byte] } env₁
            bytes off₀ :=
          { hinv with
            opcodes_ok := bytesMatchOpcodes_append_singleton bytes off₀ st.opcodes byte
              hinv.opcodes_ok (hcurOff ▸ hrb)
            srm_ok := fun base hs => by
              have h := hnot.1; rw [hs] at h; cases h
            mod_ok := fun m hm => by
              have h := hnot.2.1; rw [hm] at h; cases h }
        have hcur' : scanCurOk { st with opcodes := st.opcodes ++ [byte] } off₀ (curOff + 1) :=
          fun _ => by
            simp only [List.length_append, List.length_singleton, hnot.1,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
        exact ⟨_, env, curOff + 1, rest, Nat.le_refl _, safePrefixToks_tail hsafe,
          envPrefixOk_tail henv, hinv', hcur', hscan', hmat⟩
  · have hnot : st.srmBase?.isSome = false ∧ st.modIs3?.isSome = false ∧
        (st.immShape != .none) = false := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
        not_or, Bool.not_eq_true] at hnotB
      exact ⟨hnotB.1.1, hnotB.1.2, hnotB.2⟩
    have hsntF : st.seenModrmNt = false := by
      cases hsn : st.seenModrmNt
      · rfl
      · have hm := hinv.seen_nt_mod hsn; simp [hm] at hnot
    have hcurOff : curOff = off₀ + st.opcodes.length := by
      have ho := hcur (by simp [hnot.2.1, hsntF, hnot.2.2])
      simp [hnot.1] at ho; exact ho
    obtain ⟨hlen5, hhi32, _⟩ := bits5ToNat?_spec hb5
    dsimp only [matchPatToks] at hmat
    rw [hlen5, takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
    cases hrb : readByteAt? bytes curOff with
    | none => rw [hrb] at hmat; cases hmat
    | some byte =>
      rw [hrb] at hmat; dsimp only at hmat
      cases hm5 : matchBitVals bs ((byteBitsMSB byte).take 5) with
      | none => rw [hm5] at hmat; cases hmat
      | some v5 =>
        rw [hm5] at hmat; dsimp only at hmat
        have hv5Eq : v5 = hi := matchBitVals_bits5_eq hb5 (by simp [byteBitsMSB]) hm5
        have hval5 := matchBitVals_go_eq_foldl bs ((byteBitsMSB byte).take 5) 0 v5
          (by simp [hlen5, byteBitsMSB]) hm5
        have hdiv : byte.toNat / 8 = hi := by rw [← hv5Eq, hval5, byteBitsMSB_take5_fold]
        have hlen3 : ([XedBitVal.wild, .wild, .wild] : List XedBitVal).length = 3 := rfl
        have hdrop5len : ((byteBitsMSB byte).drop 5).length = 3 := by simp [byteBitsMSB]
        rw [hlen3, takeBits_buf_le bytes (curOff + 1) 3 _ (by omega)] at hmat
        dsimp only at hmat
        cases hm3 : matchBitVals [.wild, .wild, .wild]
            (((byteBitsMSB byte).drop 5).take 3) with
        | none => rw [hm3] at hmat; cases hmat
        | some v3 =>
          rw [hm3] at hmat; dsimp only at hmat
          have hdrop8 : ((byteBitsMSB byte).drop 5).drop 3 = [] := by simp [byteBitsMSB]
          rw [hdrop8] at hmat
          have henv' : envPrefixOk env₁ (env.set "SRM" v3) rest2 :=
            envPrefixOk_set_ne (by decide) (envPrefixOk_tail (envPrefixOk_tail henv))
          have hbaseNat : (UInt8.ofNat (hi * 8)).toNat = hi * 8 :=
            toNat_ofNat_lt_256 (by omega)
          have hinv' : ScanPrefixInv { st with srmBase? := some (UInt8.ofNat (hi * 8)) }
              env₁ bytes off₀ :=
            { hinv with
              srm_ok := fun base hs => by
                cases hs
                exact ⟨byte, hcurOff ▸ hrb, by rw [hbaseNat]; omega,
                  by rw [hbaseNat]; omega⟩ }
          have hcur' : scanCurOk { st with srmBase? := some (UInt8.ofNat (hi * 8)) }
              off₀ (curOff + 1) := fun _ => by simp [hcurOff]
          exact ⟨_, env.set "SRM" v3, curOff + 1, rest2, Nat.le_succ _,
            safePrefixToks_tail (safePrefixToks_tail hsafe), henv', hinv', hcur', hscan', hmat⟩
  · obtain ⟨st1, env1, curOff1, hscan'', hmat', henv', hinv', hcur'⟩ :=
      step_bits_srm0_prefix bytes env₁ off₀ bs rest2 st stEnd env curOff hcur henv hinv
        hb5 hnotB hscan' hmat
    exact ⟨st1, env1, curOff1, rest2, by dsimp only [List.length]; omega,
      safePrefixToks_tail (safePrefixToks_tail (safePrefixToks_tail hsafe)),
      henv', hinv', hcur', hscan'', hmat'⟩

private theorem scanStep_capture_prefix (bytes : ByteArray) (env₁ : FieldEnv) (off₀ : Nat)
    (fld : String) (modPat : List XedBitVal) (rest : List XedPatTok) (st stEnd : PatScanState)
    (env : FieldEnv) (curOff : Nat) {env₂ : FieldEnv} {off₂ : Nat}
    (hsafe : safePrefixToks (.capture fld modPat :: rest))
    (henv : envPrefixOk env₁ env (.capture fld modPat :: rest))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (hcur : scanCurOk st off₀ curOff)
    (hscan : scanPatToks st (.capture fld modPat :: rest) = some stEnd)
    (hmat : matchPatToks bytes (.capture fld modPat :: rest) env curOff [] = some (env₂, off₂)) :
    ∃ st1 env1 curOff1 rest2,
      rest2.length ≤ rest.length ∧
      safePrefixToks rest2 ∧
      envPrefixOk env₁ env1 rest2 ∧
      ScanPrefixInv st1 env₁ bytes off₀ ∧
      scanCurOk st1 off₀ curOff1 ∧
      scanPatToks st1 rest2 = some stEnd ∧
      matchPatToks bytes rest2 env1 curOff1 [] = some (env₂, off₂) := by
  have hcase : ∃ (op : XedGuardOp) (rp : List XedBitVal) (rf : Option Nat)
      (rest2 : List XedPatTok),
      fld = "MOD" ∧
      ((modPat = [.b1, .b1] ∧ op = .eq) ∨ (modPat = [.wild, .wild] ∧ op = .neq)) ∧
      rest = .guard "MOD" op 3 :: .capture "REG" rp ::
        .capture "RM" [.wild, .wild, .wild] :: rest2 ∧
      (st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = false ∧
      parseRegPat? rp = some rf ∧
      scanPatToks { st with modIs3? := some (op == .eq), regFixed? := rf } rest2 =
        some stEnd := by
    rcases scanPatToks_capture_elim hscan with
      ⟨rp, rest2, rf, rfl, rfl, rfl, hnotB, hrp, hs⟩ |
        ⟨rp, rest2, rf, rfl, rfl, rfl, hnotB, hrp, hs⟩
    · exact ⟨.eq, rp, rf, rest2, rfl, Or.inl ⟨rfl, rfl⟩, rfl, by simpa using hnotB, hrp, hs⟩
    · exact ⟨.neq, rp, rf, rest2, rfl, Or.inr ⟨rfl, rfl⟩, rfl, by simpa using hnotB, hrp, hs⟩
  rcases hcase with ⟨op, rp, rf, rest2, rfl, hmodOp, rfl, hnotT, hrp, hmodEq⟩
  have hnot : st.modIs3?.isSome = false ∧ st.srmBase?.isSome = false ∧
      (st.immShape != .none) = false := by
    simp only [Bool.or_eq_false_iff] at hnotT
    exact ⟨hnotT.1.1, hnotT.1.2, hnotT.2⟩
  have hsntF : st.seenModrmNt = false := by
    cases hsn : st.seenModrmNt
    · rfl
    · have hm := hinv.seen_nt_mod hsn; simp [hm] at hnot
  have hcurOff : curOff = off₀ + st.opcodes.length := by
    have ho := hcur (by simp [hnot.1, hsntF, hnot.2.2])
    simp [hnot.2.1] at ho; exact ho
  have hlenMod : modPat.length = 2 := by
    rcases hmodOp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  dsimp only [matchPatToks] at hmat
  rw [hlenMod, takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
  cases hrb : readByteAt? bytes curOff with
  | none => rw [hrb] at hmat; cases hmat
  | some byte =>
    rw [hrb] at hmat; dsimp only at hmat
    cases hmm : matchBitVals modPat ((byteBitsMSB byte).take 2) with
    | none => rw [hmm] at hmat; cases hmat
    | some vMod =>
      rw [hmm] at hmat; dsimp only at hmat
      have hvModEq : vMod = byte.toNat / 64 := by
        have hv := matchBitVals_go_eq_foldl modPat ((byteBitsMSB byte).take 2) 0 vMod
          (by simp [hlenMod, byteBitsMSB]) hmm
        rw [hv, byteBitsMSB_take2_fold]
      cases hevg : evalGuard (env.set "MOD" vMod) "MOD" op 3 with
      | false => rw [hevg] at hmat; cases hmat
      | true =>
        rw [hevg, ite_eq_left rfl] at hmat
        have hge := evalGuard_eq_iff.mp hevg
        rw [FieldEnv.get_set_eq, hvModEq] at hge
        have hm3 : (byte.toNat / 64 == 3) = (op == .eq) := by
          rcases hmodOp with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · simp only at hge; simp [hge]
          · simp only at hge; simp [beq_false_of_ne hge]
        have hdrop2 : ((byteBitsMSB byte).drop 2).length = 6 := by simp [byteBitsMSB]
        have hrpLen : rp.length = 3 := parseRegPat?_len hrp
        rw [hrpLen, takeBits_buf_le bytes (curOff + 1) 3 _ (by rw [hdrop2]; omega)] at hmat
        dsimp only at hmat
        cases hmr : matchBitVals rp (((byteBitsMSB byte).drop 2).take 3) with
        | none => rw [hmr] at hmat; cases hmat
        | some vReg =>
          rw [hmr] at hmat; dsimp only at hmat
          have hregAll : rf.all (· == ((byte.toNat / 8) % 8)) = true := by
            have hv := matchBitVals_go_eq_foldl rp (((byteBitsMSB byte).drop 2).take 3)
              0 vReg (by simp [hrpLen, byteBitsMSB]) hmr
            have hvEq : vReg = (byte.toNat / 8) % 8 := hv.trans (byteBitsMSB_mid3_fold byte)
            rw [← hvEq]
            exact matchBitVals_regPat_eq hrp (by simp [byteBitsMSB]) hmr
          have hdrop5 : (((byteBitsMSB byte).drop 2).drop 3).length = 3 := by simp [byteBitsMSB]
          have hlen3 : ([XedBitVal.wild, .wild, .wild] : List XedBitVal).length = 3 := rfl
          rw [hlen3, takeBits_buf_le bytes (curOff + 1) 3 _ (by rw [hdrop5]; omega)] at hmat
          dsimp only at hmat
          cases hmrm : matchBitVals [.wild, .wild, .wild]
              ((((byteBitsMSB byte).drop 2).drop 3).take 3) with
          | none => rw [hmrm] at hmat; cases hmat
          | some vRm =>
            rw [hmrm] at hmat; dsimp only at hmat
            have hdrop8 : (((byteBitsMSB byte).drop 2).drop 3).drop 3 = [] := by
              simp [byteBitsMSB]
            rw [hdrop8] at hmat
            have henv' : envPrefixOk env₁
                (((env.set "MOD" vMod).set "REG" vReg).set "RM" vRm) rest2 :=
              envPrefixOk_set_ne (by decide) (envPrefixOk_set_ne (by decide)
                (envPrefixOk_set_ne (by decide)
                  (envPrefixOk_tail (envPrefixOk_tail
                    (envPrefixOk_tail (envPrefixOk_tail henv))))))
            have hinv' : ScanPrefixInv
                { st with modIs3? := some (op == .eq), regFixed? := rf }
                env₁ bytes off₀ :=
              { hinv with
                seen_nt_mod := fun h => absurd h (by simp [hsntF])
                mod_none_reg := fun h => by simp at h
                mod_ok := fun m hm => by
                  cases hm
                  exact ⟨byte, hcurOff ▸ hrb, hm3, hregAll⟩ }
            have hcur' : scanCurOk { st with modIs3? := some (op == .eq), regFixed? := rf }
                off₀ (curOff + 1) := fun hf => by simp at hf
            exact ⟨_, (((env.set "MOD" vMod).set "REG" vReg).set "RM" vRm), curOff + 1, rest2,
              by dsimp only [List.length]; omega, safePrefixToks_tail (safePrefixToks_tail
                (safePrefixToks_tail (safePrefixToks_tail hsafe))),
              henv', hinv', hcur', hmodEq, hmat⟩

public theorem matchPatToks_scanPatToks_prefix (bytes : ByteArray) (env₁ : FieldEnv)
    (off₀ : Nat) :
    ∀ (toks : List XedPatTok) (st stEnd : PatScanState) (env : FieldEnv) (curOff : Nat)
      {env₂ : FieldEnv} {off₂ : Nat},
      safePrefixToks toks →
      envPrefixOk env₁ env toks →
      ScanPrefixInv st env₁ bytes off₀ →
      scanCurOk st off₀ curOff →
      scanPatToks st toks = some stEnd →
      matchPatToks bytes toks env curOff [] = some (env₂, off₂) →
      ScanPrefixInv stEnd env₁ bytes off₀
  | [], st, stEnd, env, curOff, env₂, off₂, _, _, hinv, _, hscan, _ => by
    change some st = some stEnd at hscan; injection hscan with hscan
    subst hscan; exact hinv
  | .guard fld op v :: rest, st, stEnd, env, curOff, env₂, off₂,
      hsafe, henv, hinv, hcur, hscan, hmat => by
    change ((applyGuardState st fld op v).bind fun st' => scanPatToks st' rest) =
      some stEnd at hscan
    cases hg : applyGuardState st fld op v with
    | none => rw [hg] at hscan; cases hscan
    | some st' =>
      rw [hg] at hscan; dsimp only [Option.bind] at hscan
      dsimp only [matchPatToks] at hmat
      cases heval : evalGuard env fld op v with
      | false => rw [heval] at hmat; cases hmat
      | true =>
        rw [heval, ite_eq_left rfl] at hmat
        xed_scan_step! matchPatToks_scanPatToks_prefix, rest, st', env, curOff,
          (safePrefixToks_tail hsafe), (envPrefixOk_tail henv),
          (applyGuardState_inv henv hinv heval hg), (applyGuardState_curOk hcur hg), hscan, hmat
  | .nt nm :: rest, st, stEnd, env, curOff, env₂, off₂, hsafe, henv, hinv, hcur, hscan, hmat => by
    obtain ⟨st1, env1, curOff1, hscan', hmat', henv', hinv', hcur'⟩ :=
      scanStep_nt_prefix bytes env₁ off₀ nm rest st stEnd env curOff
        hsafe henv hinv hcur hscan hmat
    xed_scan_step! matchPatToks_scanPatToks_prefix, rest, st1, env1, curOff1,
      (safePrefixToks_tail hsafe), henv', hinv', hcur', hscan', hmat'
  | .bits bs :: rest, st, stEnd, env, curOff, env₂, off₂, hsafe, henv, hinv, hcur, hscan, hmat => by
    obtain ⟨st1, env1, curOff1, rest', hlen, hsafe', henv', hinv', hcur', hscan', hmat'⟩ :=
      scanStep_bits_prefix bytes env₁ off₀ bs rest st stEnd env curOff
        hsafe henv hinv hcur hscan hmat
    have _ : rest'.length < (XedPatTok.bits bs :: rest).length := Nat.lt_succ_of_le hlen
    xed_scan_step! matchPatToks_scanPatToks_prefix, rest', st1, env1, curOff1,
      hsafe', henv', hinv', hcur', hscan', hmat'
  | .capture fld modPat :: rest, st, stEnd, env, curOff, env₂, off₂,
      hsafe, henv, hinv, hcur, hscan, hmat => by
    obtain ⟨st1, env1, curOff1, rest', hlen, hsafe', henv', hinv', hcur', hscan', hmat'⟩ :=
      scanStep_capture_prefix bytes env₁ off₀ fld modPat rest st stEnd env curOff
        hsafe henv hinv hcur hscan hmat
    have _ : rest'.length < (XedPatTok.capture fld modPat :: rest).length :=
      Nat.lt_succ_of_le hlen
    xed_scan_step! matchPatToks_scanPatToks_prefix, rest', st1, env1, curOff1,
      hsafe', henv', hinv', hcur', hscan', hmat'
termination_by toks => toks.length

/-! ## 5. Chunk Coverage, Rule Disjointness & Prefix Compatibility Helpers -/

public theorem exists_chunk_of_flat :
    ∀ (cs : List (List (String × List String))) (idx : Nat)
      (hlt : idx < (cs.flatten.map fun p => (p.1, xedJoinLines p.2)).length),
      ∃ (ci bi : Nat) (hci : ci < cs.length) (hbi : bi < (cs[ci]'hci).length),
        idx = chunkPrefixSum cs ci + bi ∧
        (cs.flatten.map fun p => (p.1, xedJoinLines p.2))[idx]'hlt =
          ((cs[ci]'hci)[bi].1, xedJoinLines (cs[ci]'hci)[bi].2)
  | [], _, hlt => by simp at hlt
  | c :: rest, idx, hlt => by
    simp only [List.flatten_cons, List.map_append, List.length_append, List.length_map] at hlt
    by_cases hc : idx < c.length
    · refine ⟨0, idx, Nat.zero_lt_succ _, hc, by dsimp only [chunkPrefixSum]; omega, ?_⟩
      simp only [List.flatten_cons, List.map_append]
      rw [List.getElem_append_left (by simpa using hc), List.getElem_map]; rfl
    · have hlt' : idx - c.length < (rest.flatten.map fun p => (p.1, xedJoinLines p.2)).length := by
        simp only [List.length_map]; omega
      obtain ⟨ci, bi, hci, hbi, heq, hget⟩ := exists_chunk_of_flat rest (idx - c.length) hlt'
      refine ⟨ci + 1, bi, Nat.succ_lt_succ hci, hbi, by dsimp only [chunkPrefixSum]; omega, ?_⟩
      simp only [List.flatten_cons, List.map_append]
      rw [List.getElem_append_right (by simp; omega)]
      simpa [List.length_map] using hget

@[expose] public def rulesForChunk : Nat → List XedRuleEntry
  | 0 => ruleChunk0 | 1 => ruleChunk1 | 2 => ruleChunk2 | 3 => ruleChunk3
  | 4 => ruleChunk4 | 5 => ruleChunk5 | 6 => ruleChunk6 | 7 => ruleChunk7
  | 8 => ruleChunk8 | 9 => ruleChunk9 | 10 => ruleChunk10 | 11 => ruleChunk11
  | 12 => ruleChunk12 | 13 => ruleChunk13 ++ ruleChunkVecSse | 14 => ruleChunk14
  | 15 => ruleChunk15 | 16 => ruleChunk16 | 17 => ruleChunk17 ++ ruleChunkVecAvx
  | _ => []

public theorem mem_allRuleEntries_of_mem_rulesForChunk {ci : Nat} (hci : ci < 18)
    {e : XedRuleEntry} (he : e ∈ rulesForChunk ci) : e ∈ allRuleEntries := by
  have hmemChunk : ∀ c ∈ ruleChunksList, e ∈ c → e ∈ allRuleEntries := fun c hc hm =>
    List.mem_flatten.mpr ⟨c, hc, hm⟩
  match ci, he with
  | 0, h => exact hmemChunk ruleChunk0 (by simp [ruleChunksList]) h
  | 1, h => exact hmemChunk ruleChunk1 (by simp [ruleChunksList]) h
  | 2, h => exact hmemChunk ruleChunk2 (by simp [ruleChunksList]) h
  | 3, h => exact hmemChunk ruleChunk3 (by simp [ruleChunksList]) h
  | 4, h => exact hmemChunk ruleChunk4 (by simp [ruleChunksList]) h
  | 5, h => exact hmemChunk ruleChunk5 (by simp [ruleChunksList]) h
  | 6, h => exact hmemChunk ruleChunk6 (by simp [ruleChunksList]) h
  | 7, h => exact hmemChunk ruleChunk7 (by simp [ruleChunksList]) h
  | 8, h => exact hmemChunk ruleChunk8 (by simp [ruleChunksList]) h
  | 9, h => exact hmemChunk ruleChunk9 (by simp [ruleChunksList]) h
  | 10, h => exact hmemChunk ruleChunk10 (by simp [ruleChunksList]) h
  | 11, h => exact hmemChunk ruleChunk11 (by simp [ruleChunksList]) h
  | 12, h => exact hmemChunk ruleChunk12 (by simp [ruleChunksList]) h
  | 13, h =>
    rcases List.mem_append.mp h with h1 | h2
    · exact hmemChunk ruleChunk13 (by simp [ruleChunksList]) h1
    · exact hmemChunk ruleChunkVecSse (by simp [ruleChunksList]) h2
  | 14, h => exact hmemChunk ruleChunk14 (by simp [ruleChunksList]) h
  | 15, h => exact hmemChunk ruleChunk15 (by simp [ruleChunksList]) h
  | 16, h => exact hmemChunk ruleChunk16 (by simp [ruleChunksList]) h
  | 17, h =>
    rcases List.mem_append.mp h with h1 | h2
    · exact hmemChunk ruleChunk17 (by simp [ruleChunksList]) h1
    · exact hmemChunk ruleChunkVecAvx (by simp [ruleChunksList]) h2
  | _ + 18, _ => exact absurd hci (by omega)

public theorem chunkCovAll : ∀ (ci : Nat) (hci : ci < 18),
    checkChunkCovered ci (xedSubsetRawChunks[ci]'(by show ci < 18; exact hci))
      (rulesForChunk ci) = true
  | 0, _ => chunkCov0 | 1, _ => chunkCov1 | 2, _ => chunkCov2 | 3, _ => chunkCov3
  | 4, _ => chunkCov4 | 5, _ => chunkCov5 | 6, _ => chunkCov6 | 7, _ => chunkCov7
  | 8, _ => chunkCov8 | 9, _ => chunkCov9 | 10, _ => chunkCov10 | 11, _ => chunkCov11
  | 12, _ => chunkCov12 | 13, _ => chunkCov13 | 14, _ => chunkCov14 | 15, _ => chunkCov15
  | 16, _ => chunkCov16 | 17, _ => chunkCov17 | _ + 18, h => absurd h (by omega)

public theorem chunkDisjAll (e₁ e₂ : XedRuleEntry)
    (he₁ : e₁ ∈ allRuleEntries) (he₂ : e₂ ∈ allRuleEntries) :
    entryIdEq e₁ e₂ = true ∨ descsCompat e₁.desc e₂.desc = false := by
  have hall : ∀ c ∈ ruleChunksList, chunkDisjointAll c = true := by
    intro c hc
    simp only [ruleChunksList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact chunkDisj0
    · exact chunkDisj1
    · exact chunkDisj2
    · exact chunkDisj3
    · exact chunkDisj4
    · exact chunkDisj5
    · exact chunkDisj6
    · exact chunkDisj7
    · exact chunkDisj8
    · exact chunkDisj9
    · exact chunkDisj10
    · exact chunkDisj11
    · exact chunkDisj12
    · exact chunkDisj13
    · exact chunkDisj14
    · exact chunkDisj15
    · exact chunkDisj16
    · exact chunkDisj17
    · exact chunkDisjVecSse
    · exact chunkDisjVecAvx
  obtain ⟨c₁, hc₁, hm₁⟩ := List.mem_flatten.mp he₁
  obtain ⟨c₂, hc₂, hm₂⟩ := List.mem_flatten.mp he₂
  have hd := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (hall c₁ hc₁) c₂ hc₂) e₁ hm₁) e₂ hm₂
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hd
  exact hd

private def srmOk (bytes : ByteArray) (off : Nat) : Option UInt8 → Bool
  | none => true
  | some base => match readByteAt? bytes off with
    | some b => decide (base.toNat ≤ b.toNat ∧ b.toNat < base.toNat + 8)
    | none => false

private theorem opcodesCompat_of_matches (bytes : ByteArray) :
    ∀ (off₀ : Nat) (ops1 ops2 : List UInt8) (srm1 srm2 : Option UInt8),
      bytesMatchOpcodes bytes off₀ ops1 = true → srmOk bytes (off₀ + ops1.length) srm1 = true →
      bytesMatchOpcodes bytes off₀ ops2 = true → srmOk bytes (off₀ + ops2.length) srm2 = true →
      opcodesCompat ops1 srm1 ops2 srm2 = true
  | off₀, [], [], srm1, srm2, _, hs1, _, hs2 => by
    cases srm1 <;> cases srm2 <;> try rfl
    next b1 b2 =>
      dsimp only [opcodesCompat]
      dsimp only [srmOk, List.length_nil] at hs1 hs2
      rw [Nat.add_zero] at hs1 hs2
      cases hr : readByteAt? bytes off₀ with
      | none => rw [hr] at hs1; cases hs1
      | some b =>
        rw [hr] at hs1 hs2; dsimp only at hs1 hs2
        have h1 := of_decide_eq_true hs1; have h2 := of_decide_eq_true hs2
        exact decide_eq_true (by omega)
  | off₀, [], b2 :: r2, srm1, _, _, hs1, hm2, _ => by
    cases srm1 with
    | none => rfl
    | some b1 =>
      dsimp only [srmOk, List.length_nil] at hs1; rw [Nat.add_zero] at hs1
      dsimp only [bytesMatchOpcodes] at hm2
      cases hr : readByteAt? bytes off₀ with
      | none => rw [hr] at hs1; cases hs1
      | some b =>
        rw [hr] at hs1 hm2; dsimp only at hs1 hm2
        obtain ⟨hb2, _⟩ := Bool.and_eq_true _ _ |>.mp hm2
        rw [beq_iff_eq.mp hb2]; dsimp only [opcodesCompat]; exact hs1
  | off₀, b1 :: r1, [], _, srm2, hm1, _, _, hs2 => by
    cases srm2 with
    | none => rfl
    | some b2 =>
      dsimp only [srmOk, List.length_nil] at hs2; rw [Nat.add_zero] at hs2
      dsimp only [bytesMatchOpcodes] at hm1
      cases hr : readByteAt? bytes off₀ with
      | none => rw [hr] at hs2; cases hs2
      | some b =>
        rw [hr] at hm1 hs2; dsimp only at hm1 hs2
        obtain ⟨hb1, _⟩ := Bool.and_eq_true _ _ |>.mp hm1
        rw [beq_iff_eq.mp hb1]; dsimp only [opcodesCompat]; exact hs2
  | off₀, b1 :: r1, b2 :: r2, srm1, srm2, hm1, hs1, hm2, hs2 => by
    dsimp only [bytesMatchOpcodes] at hm1 hm2
    cases hr : readByteAt? bytes off₀ with
    | none => rw [hr] at hm1; cases hm1
    | some b =>
      rw [hr] at hm1 hm2; dsimp only at hm1 hm2
      obtain ⟨h1a, h1b⟩ := Bool.and_eq_true _ _ |>.mp hm1
      obtain ⟨h2a, h2b⟩ := Bool.and_eq_true _ _ |>.mp hm2
      have hbeq : b1 = b2 := (beq_iff_eq.mp h1a).trans (beq_iff_eq.mp h2a).symm; subst hbeq
      dsimp only [opcodesCompat]
      rw [beq_self_eq_true, Bool.true_and]
      exact opcodesCompat_of_matches bytes (off₀ + 1) r1 r2 srm1 srm2 h1b
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm r1.length 1] using hs1)
        h2b
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm r2.length 1] using hs2)

private theorem optCompat_of_all_eq {α : Type} [BEq α] [LawfulBEq α]
    {o1 o2 : Option α} {x : α}
    (h1 : o1.all (· == x) = true) (h2 : o2.all (· == x) = true) :
    optCompat o1 o2 = true := by
  cases o1 <;> cases o2 <;> first | rfl | (dsimp only [optCompat]; simp_all)

private theorem mod_reg_all_of_match (bytes : ByteArray) (pos : Nat)
    (modIs3? : Option Bool) (regFixed? : Option Nat)
    (h : (match modIs3?, regFixed? with
      | none, none => true
      | m?, r? => match readByteAt? bytes pos with
        | some b => Option.all (fun x => x == (b.toNat / 64 == 3)) m? &&
                    Option.all (fun x => x == b.toNat / 8 % 8) r?
        | none => false) = true) :
    modIs3?.all (· == (match readByteAt? bytes pos with
      | some b => (b.toNat / 64 == 3) | none => false)) = true ∧
    regFixed?.all (· == (match readByteAt? bytes pos with
      | some b => ((b.toNat / 8) % 8) | none => 9)) = true := by
  cases hm : modIs3? <;> cases hr : regFixed?
  · simp
  all_goals
    cases hrb : readByteAt? bytes pos with
    | none => simp [hm, hr, hrb] at h
    | some b => simp only [hm, hr, hrb, Bool.and_eq_true] at h; simp [h]

private theorem descMatchesPrefix_elim {d : XedFormDesc} {isVex : Bool} {mp : Nat}
    {env₁ : FieldEnv} {bytes : ByteArray} {off₀ : Nat}
    (h : descMatchesPrefix d isVex mp env₁ bytes off₀ = true) :
    (d.key.isVex == isVex) = true ∧ (d.mapNo == mp) = true ∧
    d.key.req66?.all (· == (env₁.get "OSZ" == 1)) = true ∧
    (!d.key.reqF3 || env₁.get "REP" == 3) = true ∧
    (if iclassRequiresRep0 d.key.iclass then env₁.get "REP" == 0 else true) = true ∧
    d.key.reqRexW?.all (· == (env₁.get "REXW" == 1)) = true ∧
    (if d.key.isVex then d.key.vexPp == env₁.get "VEX_PREFIX" else true) = true ∧
    (if d.key.isVex then env₁.get "VL" == (if rolesUseYmm d.roles then 1 else 0) else true) = true ∧
    (if d.reqNovsr then env₁.get "VEXDEST3" == 1 && env₁.get "VEXDEST210" == 7 else true) = true ∧
    bytesMatchOpcodes bytes off₀ d.key.opcodes = true ∧
    srmOk bytes (off₀ + d.key.opcodes.length) d.key.srmBase? = true ∧
    (match d.key.modIs3?, d.key.regFixed? with
     | none, none => true
     | m?, r? =>
       match readByteAt? bytes (off₀ + d.key.opcodes.length) with
       | some b => m?.all (· == (b.toNat / 64 == 3)) && r?.all (· == ((b.toNat / 8) % 8))
       | none => false) = true := by
  dsimp only [descMatchesPrefix] at h
  obtain ⟨h, h12⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h11⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h10⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h9⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h8⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h7⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h6⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

public theorem descsCompat_of_matches {d₁ d₂ : XedFormDesc} {isVex : Bool} {mp : Nat}
    {env₁ : FieldEnv} {bytes : ByteArray} {off₀ : Nat}
    (h1 : descMatchesPrefix d₁ isVex mp env₁ bytes off₀ = true)
    (h2 : descMatchesPrefix d₂ isVex mp env₁ bytes off₀ = true) :
    descsCompat d₁ d₂ = true := by
  rcases descMatchesPrefix_elim h1 with ⟨h1_vis, h1_mp, h1_66, h1_f3, h1_rep0, h1_rw, h1_vpp,
    h1_vl, _, h1_opc, h1_srm, h1_mod⟩
  rcases descMatchesPrefix_elim h2 with ⟨h2_vis, h2_mp, h2_66, h2_f3, h2_rep0, h2_rw, h2_vpp,
    h2_vl, _, h2_opc, h2_srm, h2_mod⟩
  have hvis : d₁.key.isVex = d₂.key.isVex :=
    (beq_iff_eq.mp h1_vis).trans (beq_iff_eq.mp h2_vis).symm
  have hmp : d₁.mapNo = d₂.mapNo := (beq_iff_eq.mp h1_mp).trans (beq_iff_eq.mp h2_mp).symm
  have hf3 : (if (d₁.key.reqF3 && iclassRequiresRep0 d₂.key.iclass) ||
      (d₂.key.reqF3 && iclassRequiresRep0 d₁.key.iclass) then false else true) = true := by
    by_cases hbad : ((d₁.key.reqF3 && iclassRequiresRep0 d₂.key.iclass) ||
        (d₂.key.reqF3 && iclassRequiresRep0 d₁.key.iclass)) = true
    · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true] at hbad
      rcases hbad with ⟨hf, hic⟩ | ⟨hf, hic⟩
      · simp [hf] at h1_f3; simp [hic] at h2_rep0; omega
      · simp [hf] at h2_f3; simp [hic] at h1_rep0; omega
    · simp [hbad]
  have hvpp : (!d₁.key.isVex || d₁.key.vexPp == d₂.key.vexPp) = true := by
    cases hv1 : d₁.key.isVex
    · rfl
    · have hv2 : d₂.key.isVex = true := hvis ▸ hv1
      have hisV : isVex = true := (beq_iff_eq.mp h1_vis) ▸ hv1; subst hisV
      simp [hv1] at h1_vpp; simp [hv2] at h2_vpp; simp [h1_vpp, h2_vpp]
  have hvl : (!d₁.key.isVex || rolesUseYmm d₁.roles == rolesUseYmm d₂.roles) = true := by
    cases hv1 : d₁.key.isVex
    · rfl
    · have hv2 : d₂.key.isVex = true := hvis ▸ hv1
      simp only [hv1, ↓reduceIte, beq_iff_eq] at h1_vl
      simp only [hv2, ↓reduceIte, beq_iff_eq] at h2_vl
      cases hy1 : rolesUseYmm d₁.roles <;> cases hy2 : rolesUseYmm d₂.roles <;>
        simp [hy1] at h1_vl <;> simp [hy2] at h2_vl <;> first | rfl | omega
  have hopc := opcodesCompat_of_matches bytes off₀ d₁.key.opcodes d₂.key.opcodes
    d₁.key.srmBase? d₂.key.srmBase? h1_opc h1_srm h2_opc h2_srm
  have hmod : (if (d₁.key.opcodes.length == d₂.key.opcodes.length) &&
      d₁.key.srmBase?.isNone && d₂.key.srmBase?.isNone then
      optCompat d₁.key.modIs3? d₂.key.modIs3? && optCompat d₁.key.regFixed? d₂.key.regFixed?
    else true) = true := by
    by_cases hc : ((d₁.key.opcodes.length == d₂.key.opcodes.length) &&
        d₁.key.srmBase?.isNone && d₂.key.srmBase?.isNone) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hm1' := mod_reg_all_of_match bytes (off₀ + d₁.key.opcodes.length)
        d₁.key.modIs3? d₁.key.regFixed? h1_mod
      have hm2' := mod_reg_all_of_match bytes (off₀ + d₁.key.opcodes.length)
        d₂.key.modIs3? d₂.key.regFixed? (hc.1.1 ▸ h2_mod)
      rw [optCompat_of_all_eq hm1'.1 hm2'.1, optCompat_of_all_eq hm1'.2 hm2'.2]; rfl
    · rw [ite_eq_right hc]
  dsimp only [descsCompat]
  rw [hvpp, hvl, hvis, hmp, beq_self_eq_true, beq_self_eq_true,
    optCompat_of_all_eq h1_66 h2_66, hf3,
    optCompat_of_all_eq h1_rw h2_rw, hopc, hmod]; rfl

/-! ## 6. No-Bare-Relative-Label Predicates -/

/-- True iff `c` is not a bare `.label _` (used for `.rel` and RIP-relative `AddrExpr`s). -/
@[expose] public def noBareRelLabelConst : ConstExpr → Bool
  | .label _ => false
  | _ => true

/-- True iff `a` does not combine `some .rip` with a bare `.label _` displacement. -/
@[expose] public def noBareRelLabelAddr (a : AddrExpr) : Bool :=
  match a.base with
  | some .rip => noBareRelLabelConst a.disp
  | _ => true

/-- True iff `rm` has no bare RIP-relative `.label _`. -/
@[expose] public def noBareRelLabelRm {w : Width} : RegOrMem w → Bool
  | .reg _ => true
  | .mem a => noBareRelLabelAddr a

/-- True iff `opd` has no bare RIP-relative `.label _`. -/
@[expose] public def noBareRelLabelOpd {w : Width} : Operand w → Bool
  | .regOrMem rm => noBareRelLabelRm rm
  | .imm _ => true

/-- True iff `op` uses no bare `.label _` in `.jmp (.rel _)`, `.call (.rel _)`, or RIP-relative
addresses. -/
@[expose] public def noBareRelLabelOp {w : Width} : Operation w → Bool
  | .mov d s => noBareRelLabelRm d && noBareRelLabelOpd s
  | .movsx d s | .movzx d s => noBareRelLabelRm d && noBareRelLabelRm s
  | .push s => noBareRelLabelOpd s
  | .pop d | .setcc _ d | .not d | .neg d | .mul d | .imul1 d | .div d | .idiv d
  | .inc d | .dec d | .rol d _ | .ror d _ | .shl d _ | .shr d _ | .sar d _
  | .shld d _ _ | .shrd d _ _ | .rcl d _ | .rcr d _ => noBareRelLabelRm d
  | .cmovcc _ _ s | .adcx _ s | .adox _ s | .popcnt _ s | .tzcnt _ s | .lzcnt _ s
  | .shlx _ s _ | .shrx _ s _ | .sarx _ s _ | .rorx _ s _ | .mulx _ _ s =>
    noBareRelLabelRm s
  | .lea _ a => noBareRelLabelAddr a
  | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s
  | .or d s | .xor d s => noBareRelLabelRm d && noBareRelLabelOpd s
  | .imul dst s1 s2 =>
    (match dst with | some d => noBareRelLabelRm d | none => true) &&
    noBareRelLabelRm s1 && noBareRelLabelOpd s2
  | .jmp t | .call t =>
    match t with
    | .rel c => noBareRelLabelConst c
    | .mem a => noBareRelLabelAddr a
    | .reg _ => true
  | .bswap _ | .cld | .std | .movs _ | .stos _ | .ret
  | .jcc _ _ | .nop _ | .nopalign _ _ | .prefetch _ _ => true

@[expose] public def noBareRelLabelAvxRm {w : AvxWidth} : AvxRegOrMem w → Bool
  | .avx _ => true
  | .mem a => noBareRelLabelAddr a

/-- True iff `ins` has no bare `.label _` in `.jmp (.rel _)`, `.call (.rel _)`, or RIP-relative
memory operands, and is not an MXCSR-unsafe SSE FP arithmetic instruction (`addps`/`subps`). -/
@[expose] public def noBareRelLabelInstr : _root_.Instr → Bool
  | .regular _ _ op => noBareRelLabelOp op
  | .avx _ _ op =>
    match op with
    | .addps _ _ | .subps _ _ => false
    | .movups d s | .movaps d s | .movdqu d s | .movdqa d s
    | .paddd d s | .pshufb d s | .sha256rnds2 d s | .sha256msg1 d s | .sha256msg2 d s
    | .pshufd d s _ | .palignr d s _ | .pblendw d s _
    | .vmovups d s | .vmovdqu d s | .vpsrld d s _ =>
      noBareRelLabelAvxRm d && noBareRelLabelAvxRm s
    | .vpaddd d s1 s2 =>
      noBareRelLabelAvxRm d && noBareRelLabelAvxRm s1 && noBareRelLabelAvxRm s2
    | .vmovIn _ _ s => noBareRelLabelRm s
    | .vmovOut _ d _ => noBareRelLabelRm d
    | .vmovdqu32 _ _ | .vmovdqa32 _ _ | .vprord _ _ _
    | .vmovq _ _ | .vzeroupper | .vpternlogd _ _ _ _ => true

/-- True iff no instruction in `prog` uses bare `.label _` in `.jmp`/`.call`/RIP-relative ops. -/
@[expose] public def noBareRelLabelProg (prog : _root_.Program) : Bool :=
  prog.all fun
    | .instr ins => noBareRelLabelInstr ins
    | _ => true

public theorem noBareRelLabelProg_append (a b : _root_.Program) :
    noBareRelLabelProg (a ++ b) = (noBareRelLabelProg a && noBareRelLabelProg b) :=
  List.all_append

/-- `noBareRelLabelProg` distributes over `List.flatten` for `O(K)` chunked composition. -/
public theorem noBareRelLabelProg_flatten :
    ∀ {chunks : List _root_.Program},
      (∀ ds ∈ chunks, noBareRelLabelProg ds = true) →
      noBareRelLabelProg chunks.flatten = true
  | [], _ => rfl
  | ds :: rest, h => by
    simp only [List.flatten_cons, noBareRelLabelProg_append, Bool.and_eq_true]
    exact ⟨h ds List.mem_cons_self,
      noBareRelLabelProg_flatten fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

public theorem noBareRelLabelInstr_of_mem {prog : _root_.Program} {ins : _root_.Instr}
    (hprog : noBareRelLabelProg prog = true) (hmem : Kraken.Directive.instr ins ∈ prog) :
    noBareRelLabelInstr ins = true :=
  (List.all_eq_true.mp hprog) (.instr ins) hmem

public theorem noBareRelLabelInstr_of_getElem? {prog : _root_.Program} {i : Nat}
    {ins : _root_.Instr} (hprog : noBareRelLabelProg prog = true)
    (hi : prog[i]? = some (.instr ins)) :
    noBareRelLabelInstr ins = true :=
  noBareRelLabelInstr_of_mem hprog (List.mem_of_getElem? hi)

end LeanQbe.T.Amd64.Native
