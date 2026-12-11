module

public import LeanQbe.T.Amd64.AsmV2.PacketSound
meta import Lean.Elab.Tactic

/-!
# Generic Pattern-to-Decode Bridge (`DecodeSound`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. `matchPatToks_of_scanPatToks`: one generic structural induction handling ALL `409` usable
   64-bit forms verified in `RuleTableData` uniformly regardless of guard/NT order.
2. `encodePacket_decodes_of_lookup`: any valid `EncPacket` matching a `XedRuleEntry` in
   `RuleTableData` satisfies `XedSpec.XedDecodes` with exact `FinalEnvAt` & `evalFormOperands`.
3. `evalFormOperands_of_collectOpRoles`: maps `OpRole` list to decoded `XedDecOp`s.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2


section PatNoSplit

open Lean Meta Elab Tactic

private meta def pmWhnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .yes })
    (whnfCore e)

private meta def pmUnfoldConst? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let env ← getEnv
  let some ci := env.find? nm | return none
  let some val := ci.value? | return none
  let val' := val.instantiateLevelParams ci.levelParams fn.constLevels!
  return some (val'.betaRev e.getAppRevArgs)

private meta def pmShouldUnfold (nm : Lean.Name) (args : Array Lean.Expr) : MetaM Bool := do
  if nm == ``applyGuardState || nm == ``ntImmShape? || nm == ``evalPatternNt then
    return true
  let s := nm.toString
  if s.contains ".match_" || s.endsWith "._f" then
    return true
  if s.contains "_sparseCasesOn_" then
    if args.any (·.isFVar) then
      return false
    for a in args do
      let a' ← pmWhnf a
      if (← isConstructorApp a') then
        return true
    return false
  return false

private meta partial def pmReduceLhs (e : Lean.Expr) : MetaM Lean.Expr := do
  let mut cur ← pmWhnf e
  for _ in [:24] do
    let fn := cur.getAppFn
    let args := cur.getAppArgs
    if let some nm := fn.constName? then
      if ← pmShouldUnfold nm args then
        if let some u ← pmUnfoldConst? cur then
          cur ← pmWhnf u
          continue
    break
  return cur

private meta def pmCongrFunN (eqPrf : Lean.Expr) (extra : Array Lean.Expr) : MetaM Lean.Expr := do
  let mut p := eqPrf
  for a in extra do
    p ← mkCongrFun p a
  return p

private meta def pmReplaceHypEq (g : MVarId) (fvarId : FVarId) (userName : Lean.Name)
    (lhsEq : Lean.Expr) (rhs : Lean.Expr) : MetaM (FVarId × MVarId) :=
  g.withContext do
    let eqTy ← inferType lhsEq
    let some (_, _, newLhs) := eqTy.eq? | throwError "pmReplaceHypEq: expected Eq"
    let newHypTy ← mkEq newLhs rhs
    let prf ← mkEqTrans (← mkEqSymm lhsEq) (mkFVar fvarId)
    let g1 ← g.assert userName newHypTy prf
    let (fv', g2) ← g1.intro1P
    let g3 ← g2.tryClear fvarId
    return (fv', g3)

private meta partial def pmElimSomeCore (fuel : Nat) (g : MVarId) (userName : Lean.Name) :
    MetaM (List MVarId) := do
  if fuel == 0 then return [g]
  g.withContext do
    let some ld := (← getLCtx).findFromUserName? userName | return [g]
    let fvarId := ld.fvarId
    let ty ← instantiateMVars ld.type
    let some (_, lhs0, rhs) := ty.eq? | return [g]
    if !rhs.isAppOf ``Option.some then return [g]
    let lhs ← pmReduceLhs lhs0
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
      if lhs.isAppOf ``Option.none then
        let tgt ← instantiateMVars (← g.getType)
        let prf ← mkNoConfusion tgt (mkFVar fvarId)
        g.assign prf
        return []
      if fn.isConstOf ``dite && args.size >= 5 then
        let c := args[1]!
        let extra := args.extract 5 args.size
        let (subT, subF) ← g.byCases c `hc
        let gsT ← subT.mvarId.withContext do
          let eq0 ← mkAppOptM ``dite_eq_left #[c, args[2]!, mkFVar subT.fvarId, args[0]!,
            args[3]!, args[4]!]
          let eq1 ← pmCongrFunN eq0 extra
          let (_, gT1) ← pmReplaceHypEq subT.mvarId fvarId userName eq1 rhs
          let gT2 ← gT1.withContext do
            if let some (_, l, r) := c.eq? then
              if l.isFVar || r.isFVar then
                try return (← substCore gT1 subT.fvarId (symm := !l.isFVar) (tryToSkip := true)).2
                catch _ => return gT1
            return gT1
          pmElimSomeCore (fuel - 1) gT2 userName
        let gsF ← subF.mvarId.withContext do
          let eq0 ← mkAppOptM ``dite_eq_right #[c, args[2]!, mkFVar subF.fvarId, args[0]!,
            args[3]!, args[4]!]
          let eq1 ← pmCongrFunN eq0 extra
          let (_, gF1) ← pmReplaceHypEq subF.mvarId fvarId userName eq1 rhs
          pmElimSomeCore (fuel - 1) gF1 userName
        return gsT ++ gsF
      if fn.isConstOf ``ite && args.size >= 5 then
        let c := args[1]!
        let extra := args.extract 5 args.size
        let (subT, subF) ← g.byCases c `hc
        let gsT ← subT.mvarId.withContext do
          let eq0 ← mkAppOptM ``ite_eq_left #[c, args[2]!, mkFVar subT.fvarId, args[0]!,
            args[3]!, args[4]!]
          let eq1 ← pmCongrFunN eq0 extra
          let (_, gT1) ← pmReplaceHypEq subT.mvarId fvarId userName eq1 rhs
          pmElimSomeCore (fuel - 1) gT1 userName
        let gsF ← subF.mvarId.withContext do
          let eq0 ← mkAppOptM ``ite_eq_right #[c, args[2]!, mkFVar subF.fvarId, args[0]!,
            args[3]!, args[4]!]
          let eq1 ← pmCongrFunN eq0 extra
          let (_, gF1) ← pmReplaceHypEq subF.mvarId fvarId userName eq1 rhs
          pmElimSomeCore (fuel - 1) gF1 userName
        return gsT ++ gsF
      if let some nm := fn.constName? then
        let s := nm.toString
        if s.contains "_sparseCasesOn_" || s.endsWith ".casesOn" || s.endsWith ".rec" then
          if let some fvArg := args.find? (·.isFVar) then
            let subgoals ← g.cases fvArg.fvarId!
            let mut out := []
            for sg in subgoals do
              out := out ++ (← pmElimSomeCore (fuel - 1) sg.mvarId userName)
            return out
      return [g]

private meta def pmElimSomeTac (id : Lean.Ident) : TacticM Unit := do
  let g ← getMainGoal
  let gs ← pmElimSomeCore 64 g id.getId
  replaceMainGoal gs

private meta def pmReduceEqLhsTac : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := tgt.eq? | throwError "expected Eq goal"
    let lhs' ← pmReduceLhs lhs
    if lhs' != lhs then
      replaceMainGoal [← g.replaceTargetDefEq (← Meta.mkEq lhs' rhs)]

end PatNoSplit

local syntax "pm_elim_some " ident : tactic
local elab_rules : tactic
  | `(tactic| pm_elim_some $h:ident) => pmElimSomeTac h

local syntax "pm_reduce_eq_lhs" : tactic
local elab_rules : tactic
  | `(tactic| pm_reduce_eq_lhs) => pmReduceEqLhsTac

/-! ## 1. Byte-Cursor & Environment Invariants (`EnvAt`, `FinalEnvAt`) -/

@[expose] public def scanPreBytes (p : EncPacket) (st : PatScanState) : List UInt8 :=
  encodeSpine p.spine ++ st.opcodes ++
    (if st.srmBase?.isSome then srmBytes p else []) ++
    (if st.modIs3?.isSome then modrmHeadBytes p else []) ++
    (if st.seenModrmNt then modrmTailBytes p else []) ++
    (if st.immShape != .none then encodeImm p.imm else [])

@[expose] public def scanRemBytes (p : EncPacket) (st : PatScanState) : List UInt8 :=
  (if st.srmBase?.isSome || st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none then []
   else p.opcodes.drop st.opcodes.length) ++
    (if st.srmBase?.isSome then [] else srmBytes p) ++
    (if st.modIs3?.isSome then [] else modrmHeadBytes p) ++
    (if st.seenModrmNt then [] else modrmTailBytes p) ++
    (if st.immShape != .none then [] else encodeImm p.imm)

private theorem scanPre_append_rem_priv (p : EncPacket) (st : PatScanState) (extra : List UInt8)
    (hop : p.opcodes = st.opcodes ++ extra)
    (hfroz : (st.srmBase?.isSome || st.modIs3?.isSome || st.seenModrmNt ||
      st.immShape != .none) = true → extra = [])
    (hsrmE : st.srmBase?.isSome = false →
      (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) = true → srmBytes p = [])
    (hmodE : st.modIs3?.isSome = false →
      (st.seenModrmNt || st.immShape != .none) = true → modrmHeadBytes p = [])
    (htailE : st.seenModrmNt = false →
      (st.immShape != .none) = true → modrmTailBytes p = [])
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true) :
    scanPreBytes p st ++ scanRemBytes p st = encodePacket p := by
  have hdrop : (st.opcodes ++ extra).drop st.opcodes.length = extra := List.drop_left
  have hS : st.srmBase?.isSome = true ∨
      (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) = false ∨ srmBytes p = [] := by
    by_cases a : st.srmBase?.isSome = true
    · exact Or.inl a
    · by_cases b : (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) = true
      · exact Or.inr (Or.inr (hsrmE (Bool.eq_false_iff.mpr a) b))
      · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr b))
  have hM : st.modIs3?.isSome = true ∨
      (st.seenModrmNt || st.immShape != .none) = false ∨ modrmHeadBytes p = [] := by
    by_cases a : st.modIs3?.isSome = true
    · exact Or.inl a
    · by_cases b : (st.seenModrmNt || st.immShape != .none) = true
      · exact Or.inr (Or.inr (hmodE (Bool.eq_false_iff.mpr a) b))
      · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr b))
  have hT : st.seenModrmNt = true ∨ (st.immShape != .none) = false ∨ modrmTailBytes p = [] := by
    by_cases a : st.seenModrmNt = true
    · exact Or.inl a
    · by_cases b : (st.immShape != .none) = true
      · exact Or.inr (Or.inr (htailE (Bool.eq_false_iff.mpr a) b))
      · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr b))
  delta scanPreBytes scanRemBytes
  rw [encodePacket_split, hop]
  cases hsrm : st.srmBase?.isSome <;> cases hmod : st.modIs3?.isSome <;>
    cases hnt : st.seenModrmNt <;> cases himm : (st.immShape != .none)
  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, Bool.or_self, List.append_nil,
      List.append_assoc]
  all_goals
    first
    | (have hbad := hmnt hnt; rw [hmod] at hbad; cases hbad; done)
    | (have hex : extra = [] := hfroz (by simp only [hsrm, hmod, hnt, himm, Bool.or_true,
         Bool.true_or])
       subst hex
       have hdl : (st.opcodes ++ []).drop st.opcodes.length = [] := by simp
       simp only [hsrm, hmod, hnt, himm, Bool.or_self, Bool.or_true, Bool.true_or,
         Bool.false_eq_true, Bool.true_eq_false, false_or, true_or] at hS hM hT
       rw [hdl]
       simp [hS, hM, hT, List.append_assoc])

public theorem scanPre_append_rem (p : EncPacket) (st : PatScanState) (extra : List UInt8)
    (hop : p.opcodes = st.opcodes ++ extra)
    (hfroz : (st.srmBase?.isSome || st.modIs3?.isSome || st.seenModrmNt ||
      st.immShape != .none) = true → extra = [])
    (hsrmE : st.srmBase?.isSome = false →
      (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) = true → srmBytes p = [])
    (hmodE : st.modIs3?.isSome = false →
      (st.seenModrmNt || st.immShape != .none) = true → modrmHeadBytes p = [])
    (htailE : st.seenModrmNt = false →
      (st.immShape != .none) = true → modrmTailBytes p = [])
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true) :
    scanPreBytes p st ++ scanRemBytes p st = encodePacket p :=
  scanPre_append_rem_priv p st extra hop hfroz hsrmE hmodE htailE hmnt

private theorem and_left_true {a b : Bool} (h : (a && b) = true) : a = true :=
  ((Bool.and_eq_true a b).mp h).1

private theorem and_right_true {a b : Bool} (h : (a && b) = true) : b = true :=
  ((Bool.and_eq_true a b).mp h).2

public theorem hmatch_opcodes {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) : p.opcodes = d.key.opcodes :=
  beq_iff_eq.mp (and_right_true (and_left_true (and_left_true (and_left_true
    (and_left_true (and_left_true h))))))

public section
attribute [scoped grind =] FieldEnv.get_set_iff FieldEnv.get_set_eq FieldEnv.get_set_ne
  FieldEnv.get_empty
end

public theorem hmatch_srm {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) : p.srm?.map Prod.fst = d.key.srmBase? :=
  beq_iff_eq.mp (and_right_true (and_left_true (and_left_true (and_left_true (and_left_true h)))))

public theorem hmatch_modOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (match p.modrm? with
     | none => d.key.modIs3?.isNone && d.key.regFixed?.isNone
     | some (reg3, .reg _) => d.key.modIs3? == some true && d.key.regFixed?.all (· == reg3.toNat)
     | some (reg3, .mem _) =>
       d.key.modIs3? == some false && d.key.regFixed?.all (· == reg3.toNat)) =
      true :=
  and_right_true (and_left_true (and_left_true (and_left_true h)))

public theorem hmatch_spineOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (match p.spine with
     | .legacy h66 hF3 rex? =>
       !d.key.isVex && !rolesUseZmm d.roles &&
       d.mapNo == expectedLegacyMap p.opcodes &&
       d.key.req66?.all (· == h66) &&
       (d.key.reqF3 == hF3) &&
       (d.key.vexPp == 0) &&
       (match rex? with
        | none => d.key.reqRexW?.all (· == false)
        | some (w, _, _, b) => d.key.reqRexW?.all (· == w) &&
            (!(d.roles.isEmpty && d.key.opcodes == [0x90] && d.key.iclass == "NOP") || !b)) &&
       !d.reqNovsr
     | .vex3 _ _ _ mmmmm w vvvv pp =>
       d.key.isVex &&
       d.mapNo == mmmmm.toNat &&
       !rolesUseYmm d.roles &&
       d.key.req66?.isNone &&
       !d.key.reqF3 &&
       d.key.reqRexW?.all (· == w) &&
       d.key.vexPp == decodeVexPp pp.toNat &&
       (!d.reqNovsr || vvvv == 0#4)
     | .vexAvx _ _ _ mmmmm w vvvv l pp =>
       d.key.isVex &&
       d.mapNo == mmmmm.toNat &&
       (rolesUseYmm d.roles == l) &&
       d.key.req66?.isNone &&
       !d.key.reqF3 &&
       d.key.reqRexW?.all (· == w) &&
       d.key.vexPp == decodeVexPp pp.toNat &&
       (!d.reqNovsr || vvvv == 0#4)
     | .evex _ r4 _ _ map w vvvv v4 pp z vl bcrc aaa =>
       !d.key.isVex && rolesUseZmm d.roles &&
       d.mapNo == map.toNat &&
       d.key.req66?.isNone &&
       !d.key.reqF3 &&
       d.key.reqRexW?.all (· == w) &&
       d.key.vexPp == decodeVexPp pp.toNat &&
       (!d.reqNovsr || (vvvv == 0#4 && !v4)) &&
       !r4 && !v4 && !z && vl == 2#2 && !bcrc && aaa == 0#3) = true :=
  and_right_true (and_left_true (and_left_true h))

public theorem hmatch_dfOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (!(d.hasDf64 || d.hasForce64) ||
      ((match p.spine with | .legacy true _ _ => false | _ => true) &&
        d.key.immShape != .simmz && d.key.immShape != .uimmv)) = true :=
  and_right_true (and_left_true h)

public theorem hmatch_immOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (if isOne then
       p.imm == .none && d.key.immShape == .one
     else if isRel then
       p.modrm?.isNone && p.srm?.isNone &&
       ((match p.imm with | .u8 _ => d.key.immShape == .brdisp8 | _ => false) ||
        (match p.imm with | .u32 _ => d.key.immShape == .brdisp32 | _ => false))
     else
       let e := expectedEosz p.spine
       match p.imm, d.key.immShape with
       | .none, .none => true
       | .u8 _, .simm8 => true
       | .u8 _, .uimm8 => true
       | .u16 _, .simmz => e == 1
       | .u32 _, .simmz => e != 1
       | .u16 _, .uimmv => e == 1
       | .u32 _, .uimmv => e == 2
       | .u64 _, .uimmv => e == 3
       | _, _ => false) = true :=
  and_right_true h

@[expose] public def ImmEnvAt (p : EncPacket) (isOne isRel : Bool) (env : FieldEnv) : Prop :=
  if isOne then env.get "UIMM0" = 1
  else if isRel then
    match p.imm with
    | .u8 v => env.get "DISP" = v.toNat ∧ env.get "DISP_WIDTH" = 8
    | .u32 v => env.get "DISP" = v.toNat ∧ env.get "DISP_WIDTH" = 32
    | _ => True
  else
    match p.imm with
    | .u8 v => env.get "UIMM0" = v.toNat ∧ env.get "IMM_WIDTH" = 8
    | .u16 v => env.get "UIMM0" = v.toNat ∧ env.get "IMM_WIDTH" = 16
    | .u32 v => env.get "UIMM0" = v.toNat ∧ env.get "IMM_WIDTH" = 32
    | .u64 v => env.get "UIMM0" = v.toNat ∧ env.get "IMM_WIDTH" = 64
    | .none => True

@[expose] public def EnvAt (p : EncPacket) (d : XedFormDesc) (isOne isRel : Bool)
    (st : PatScanState) (env : FieldEnv) : Prop :=
  SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env (st.seenImmune66 || st.seenRefining66) ∧
  ((st.hasDf64 || st.hasForce64) = true → env.get "OSZ" = 0 → env.get "EOSZ" = 3) ∧
  (match p.srm?, st.srmBase? with
   | some (_, r), some _ => env.get "SRM" = (regLo3 r).toNat
   | _, _ => True) ∧
  (match p.modrm?, st.modIs3? with
   | some (reg3, rm), some _ =>
     env.get "MOD" = rmModVal rm ∧ env.get "REG" = reg3.toNat ∧ env.get "RM" = rmRmVal rm
   | _, _ => True) ∧
  (!st.seenModrmNt = true → !isRel = true →
    env.get "DISP" = 0 ∧ env.get "DISP_WIDTH" = 0) ∧
  (match p.modrm?, st.seenModrmNt with
   | some (_, .mem a), true =>
     env.get "REXX" = (if (addrRexXB a).1 then 1 else 0) →
     env.get "REXB" = (if (addrRexXB a).2 then 1 else 0) →
     evalXedMem env =
       expectedXedMemScaled
         (if env.get "VEXVALID" == 2 then (st.evexEsize * st.evexNelem) / 8 else 1) a
   | _, _ => True) ∧
  (st.immShape != .none → ImmEnvAt p isOne isRel env) ∧
  (env.get "ELEMENT_SIZE" = st.evexEsize ∧ env.get "NELEM" = st.evexNelem)

@[expose] public def FinalEnvAt (p : EncPacket) (d : XedFormDesc) (isOne isRel : Bool)
    (env : FieldEnv) : Prop :=
  SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env
    (d.key.iclass == "ADCX" || d.key.iclass == "ADOX" ||
      (rolesHasVec d.roles && isRefining66Iclass d.key.iclass)) ∧
  ((d.hasDf64 || d.hasForce64) = true → env.get "OSZ" = 0 → env.get "EOSZ" = 3) ∧
  (match p.srm? with | some (_, r) => env.get "SRM" = (regLo3 r).toNat | none => True) ∧
  (match p.modrm? with
   | some (reg3, rm) =>
     env.get "MOD" = rmModVal rm ∧ env.get "REG" = reg3.toNat ∧ env.get "RM" = rmRmVal rm
   | none => True) ∧
  (match p.modrm? with
   | some (_, .mem a) =>
     env.get "REXX" = (if (addrRexXB a).1 then 1 else 0) →
     env.get "REXB" = (if (addrRexXB a).2 then 1 else 0) →
     evalXedMem env =
       expectedXedMemScaled
         (if rolesUseZmm d.roles then descExpectedDispScale d.key.iclass else 1) a
   | _ => True) ∧
  ImmEnvAt p isOne isRel env

private theorem expectedMemEnv_get_of_ne_priv (env : FieldEnv) (a : MemAddr) {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"]) :
    (expectedMemEnv env a).get k = env.get k := by
  have hdisp : ∀ (e : FieldEnv) (d : Disp), (applyDispEnv e d).get k = e.get k := by
    intro e d
    cases d with
    | none => rfl
    | disp8 _ | disp32 _ =>
      dsimp only [applyDispEnv]
      repeat rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hk (by decide))]
  rcases a with ⟨base, disp⟩ | ⟨base, idx, sc, disp⟩ | ⟨idx, sc, d32⟩ | ⟨d32⟩
  · delta expectedMemEnv; dsimp only; rw [hdisp]
    by_cases hsp : (base == .rsp || base == .r12) = true
    · rw [ite_eq_left hsp]
      repeat rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hk (by decide))]
    · rw [ite_eq_right hsp]
  · delta expectedMemEnv; dsimp only; rw [hdisp]
    repeat rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hk (by decide))]
  · delta expectedMemEnv; dsimp only
    repeat rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hk (by decide))]
  · delta expectedMemEnv; dsimp only
    repeat rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hk (by decide))]

public theorem expectedMemEnv_get_of_ne (env : FieldEnv) (a : MemAddr) {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"]) :
    (expectedMemEnv env a).get k = env.get k :=
  expectedMemEnv_get_of_ne_priv env a hk

private theorem evalXedMem_congr {env1 env2 : FieldEnv}
    (hg : ∀ f ∈ ["ASZ", "MOD", "RM", "REXB", "REXX", "SIBSCALE", "SIBINDEX", "SIBBASE",
      "DISP", "DISP_WIDTH", "VEXVALID", "ELEMENT_SIZE", "NELEM"], env1.get f = env2.get f) :
    evalXedMem env1 = evalXedMem env2 := by
  delta evalXedMem
  rw [hg "ASZ" (by decide), hg "MOD" (by decide), hg "RM" (by decide),
    hg "REXB" (by decide), hg "REXX" (by decide), hg "SIBSCALE" (by decide),
    hg "SIBINDEX" (by decide), hg "SIBBASE" (by decide), hg "DISP" (by decide),
    hg "DISP_WIDTH" (by decide), hg "VEXVALID" (by decide),
    hg "ELEMENT_SIZE" (by decide), hg "NELEM" (by decide)]

public theorem evalXedMem_set_of_ne (env : FieldEnv) {k : String}
    (hk : k ∉ ["ASZ", "MOD", "RM", "REXB", "REXX", "SIBSCALE", "SIBINDEX", "SIBBASE",
      "DISP", "DISP_WIDTH", "VEXVALID", "ELEMENT_SIZE", "NELEM"]) (v : Nat) :
    evalXedMem (env.set k v) = evalXedMem env :=
  evalXedMem_congr fun f hf =>
    FieldEnv.get_set_ne env (fun he => by subst he; exact hk hf) v

private theorem evalXedMem_set_evex_meta (env : FieldEnv) {k : String}
    (hk : k = "ELEMENT_SIZE" ∨ k = "NELEM") (v : Nat) :
    evalXedMem (env.set k v) =
      { evalXedMem env with
        dispScale :=
          if env.get "VEXVALID" == 2 then
            ((env.set k v).get "ELEMENT_SIZE" * (env.set k v).get "NELEM") / 8
          else 1 } := by
  rcases hk with rfl | rfl <;>
    (delta evalXedMem; dsimp only
     simp only [FieldEnv.get_set_iff, beq_iff_eq, String.reduceEq, ↓reduceIte]
     split <;> rfl)

private theorem spineField_not_mem (f : String) (hf : f ∈ spineFieldNames) :
    f ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"] := by
  have h : ∀ s ∈ spineFieldNames,
      s ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"] := by decide
  exact h f hf

private theorem spineEnvInv_congr {p : EncPacket} {ce imm66 : Bool} {env1 env2 : FieldEnv}
    (h : SpineEnvInv p ce env2 imm66)
    (hget : ∀ f ∈ spineFieldNames, env1.get f = env2.get f)
    (hEOSZ : ce = true → env1.get "EOSZ" = env2.get "EOSZ") :
    SpineEnvInv p ce env1 imm66 := by
  rcases h with ⟨hm, hr2, hl, hlz, htz, heosz, hsp⟩
  refine ⟨by rw [hget "MODE" (by decide)]; exact hm,
    ⟨by rw [hget "REX2" (by decide)]; exact hr2.1,
     by rw [hget "REXB4" (by decide)]; exact hr2.2⟩,
    ⟨by rw [hget "LOCK" (by decide)]; exact hl.1,
     by rw [hget "ASZ" (by decide)]; exact hl.2.1,
     by rw [hget "SEG_OVD" (by decide)]; exact hl.2.2⟩,
    by rw [hget "LZCNT" (by decide)]; exact hlz,
    by rw [hget "TZCNT" (by decide)]; exact htz,
    fun hce => by rw [hEOSZ hce, hget "REXW" (by decide)]; exact heosz hce, ?_⟩
  cases hs : p.spine with
  | legacy h66 hF3 rex? =>
    rw [hs] at hsp
    rcases hsp with ⟨hvv, hmp, hvpp, ⟨hvl, hp66⟩, hosz, hrep, hrex, hrx⟩
    refine ⟨by rw [hget "VEXVALID" (by decide)]; exact hvv,
      by rw [hget "MAP" (by decide)]; exact hmp,
      by rw [hget "VEX_PREFIX" (by decide)]; exact hvpp,
      ⟨by rw [hget "VL" (by decide)]; exact hvl,
       by rw [hget "PREFIX66" (by decide)]; exact hp66⟩,
      by rw [hget "OSZ" (by decide)]; exact hosz,
      by rw [hget "REP" (by decide)]; exact hrep,
      by rw [hget "REX" (by decide)]; exact hrex, ?_⟩
    cases rex? with
    | none =>
      rcases hrx with ⟨hw, hr, hx, hb⟩
      exact ⟨by rw [hget "REXW" (by decide)]; exact hw,
        by rw [hget "REXR" (by decide)]; exact hr,
        by rw [hget "REXX" (by decide)]; exact hx,
        by rw [hget "REXB" (by decide)]; exact hb⟩
    | some rx =>
      rcases rx with ⟨w, r, x, b⟩
      rcases hrx with ⟨hw, hr, hx, hb⟩
      exact ⟨by rw [hget "REXW" (by decide)]; exact hw,
        by rw [hget "REXR" (by decide)]; exact hr,
        by rw [hget "REXX" (by decide)]; exact hx,
        by rw [hget "REXB" (by decide)]; exact hb⟩
  | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
    rw [hs] at hsp
    rcases hsp with ⟨hvv, hmp, ⟨hvl, hp66⟩, hosz, hrep, hrex, hvpp, hw, hr, hx, hb, hd3, hd210⟩
    exact ⟨by rw [hget "VEXVALID" (by decide)]; exact hvv,
      by rw [hget "MAP" (by decide)]; exact hmp,
      ⟨by rw [hget "VL" (by decide)]; exact hvl,
       by rw [hget "PREFIX66" (by decide)]; exact hp66⟩,
      by rw [hget "OSZ" (by decide)]; exact hosz,
      by rw [hget "REP" (by decide)]; exact hrep,
      by rw [hget "REX" (by decide)]; exact hrex,
      by rw [hget "VEX_PREFIX" (by decide)]; exact hvpp,
      by rw [hget "REXW" (by decide)]; exact hw,
      by rw [hget "REXR" (by decide)]; exact hr,
      by rw [hget "REXX" (by decide)]; exact hx,
      by rw [hget "REXB" (by decide)]; exact hb,
      by rw [hget "VEXDEST3" (by decide)]; exact hd3,
      by rw [hget "VEXDEST210" (by decide)]; exact hd210⟩
  | evex r r4 x b map w vvvv v4 pp z vl bcrc aaa =>
    rw [hs] at hsp
    rcases hsp with ⟨hvv, hmp, ⟨hvl, hp66⟩, hosz, hrep, hrex, hvpp, hw, hr, hr4, hx, hb,
      hd3, hd210, hv4, hub, hz, hbc, hmsk⟩
    exact ⟨by rw [hget "VEXVALID" (by decide)]; exact hvv,
      by rw [hget "MAP" (by decide)]; exact hmp,
      ⟨by rw [hget "VL" (by decide)]; exact hvl,
       by rw [hget "PREFIX66" (by decide)]; exact hp66⟩,
      by rw [hget "OSZ" (by decide)]; exact hosz,
      by rw [hget "REP" (by decide)]; exact hrep,
      by rw [hget "REX" (by decide)]; exact hrex,
      by rw [hget "VEX_PREFIX" (by decide)]; exact hvpp,
      by rw [hget "REXW" (by decide)]; exact hw,
      by rw [hget "REXR" (by decide)]; exact hr,
      by rw [hget "REXR4" (by decide)]; exact hr4,
      by rw [hget "REXX" (by decide)]; exact hx,
      by rw [hget "REXB" (by decide)]; exact hb,
      by rw [hget "VEXDEST3" (by decide)]; exact hd3,
      by rw [hget "VEXDEST210" (by decide)]; exact hd210,
      by rw [hget "VEXDEST4" (by decide)]; exact hv4,
      by rw [hget "UBIT" (by decide)]; exact hub,
      by rw [hget "ZEROING" (by decide)]; exact hz,
      by rw [hget "BCRC" (by decide)]; exact hbc,
      by rw [hget "MASK" (by decide)]; exact hmsk⟩

public theorem spineEnvInv_expectedMemEnv {p : EncPacket} {ce imm66 : Bool} {env : FieldEnv}
    (h : SpineEnvInv p ce env imm66) (a : MemAddr) :
    SpineEnvInv p ce (expectedMemEnv env a) imm66 :=
  spineEnvInv_congr h
    (fun f hf => expectedMemEnv_get_of_ne_priv env a (spineField_not_mem f hf))
    (fun _ => expectedMemEnv_get_of_ne_priv env a (by decide))

private theorem uimm_disjoint : ∀ k ∈ ["UIMM0", "IMM_WIDTH"],
    k ∉ spineFieldNames ∧ k ≠ "EOSZ" ∧
    k ∉ ["ASZ", "MOD", "RM", "REXB", "REXX", "SIBSCALE", "SIBINDEX", "SIBBASE",
      "DISP", "DISP_WIDTH", "VEXVALID", "ELEMENT_SIZE", "NELEM"] ∧
    k ≠ "SRM" ∧ k ≠ "MOD" ∧ k ≠ "REG" ∧ k ≠ "RM" ∧ k ≠ "OSZ" ∧
    k ≠ "DISP" ∧ k ≠ "DISP_WIDTH" := by
  decide

private theorem immEnvAt_congr {p : EncPacket} {isOne isRel : Bool} {env1 env2 : FieldEnv}
    (hi : ImmEnvAt p isOne isRel env2)
    (hu : env1.get "UIMM0" = env2.get "UIMM0")
    (hiw : env1.get "IMM_WIDTH" = env2.get "IMM_WIDTH")
    (hd : env1.get "DISP" = env2.get "DISP")
    (hdw : env1.get "DISP_WIDTH" = env2.get "DISP_WIDTH") :
    ImmEnvAt p isOne isRel env1 := by
  dsimp only [ImmEnvAt] at hi ⊢
  cases isOne
  · rw [ite_eq_right Bool.false_ne_true] at hi ⊢
    cases isRel
    · rw [ite_eq_right Bool.false_ne_true] at hi ⊢
      revert hi
      cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try exact trivial
      all_goals rw [hu, hiw]; exact hi
    · rw [ite_eq_left rfl] at hi ⊢
      revert hi
      cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try exact trivial
      all_goals rw [hd, hdw]; exact hi
  · rw [ite_eq_left rfl] at hi ⊢; rw [hu]; exact hi

private theorem envAt_set_uimm_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv} {ish : ImmShape}
    (hEnv : EnvAt p d isOne isRel st env) (k1 k2 : String) (v1 v2 : Nat)
    (hk1 : k1 ∈ ["UIMM0", "IMM_WIDTH"]) (hk2 : k2 ∈ ["UIMM0", "IMM_WIDTH"])
    (himm : ImmEnvAt p isOne isRel ((env.set k1 v1).set k2 v2)) :
    EnvAt p d isOne isRel { st with immShape := ish } ((env.set k1 v1).set k2 v2) := by
  obtain ⟨hsp1, he1, hxm1, hsr1, hm1, hrg1, hrm1, ho1, hd1, hdw1⟩ := uimm_disjoint k1 hk1
  obtain ⟨hsp2, he2, hxm2, hsr2, hm2, hrg2, hrm2, ho2, hd2, hdw2⟩ := uimm_disjoint k2 hk2
  refine ⟨spineEnvInv_set (spineEnvInv_set hEnv.1 hsp1 (fun _ => he1) v1) hsp2
      (fun _ => he2) v2, ?_, ?_, ?_, ?_, ?_, fun _ => himm, ?_⟩
  · intro hdf ho
    rw [FieldEnv.get_set_ne _ he2.symm, FieldEnv.get_set_ne _ he1.symm]
    rw [FieldEnv.get_set_ne _ ho2.symm, FieldEnv.get_set_ne _ ho1.symm] at ho
    exact hEnv.2.1 hdf ho
  · cases hs : p.srm? <;> cases hsb : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs, hsb] at h3
    rw [FieldEnv.get_set_ne _ hsr2.symm, FieldEnv.get_set_ne _ hsr1.symm]; exact h3
  · cases hm : p.modrm? <;> cases hmi : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm, hmi] at h4
    rw [FieldEnv.get_set_ne _ hm2.symm, FieldEnv.get_set_ne _ hm1.symm,
      FieldEnv.get_set_ne _ hrg2.symm, FieldEnv.get_set_ne _ hrg1.symm,
      FieldEnv.get_set_ne _ hrm2.symm, FieldEnv.get_set_ne _ hrm1.symm]
    exact h4
  · intro hnt hnr
    rw [FieldEnv.get_set_ne _ hd2.symm, FieldEnv.get_set_ne _ hd1.symm,
      FieldEnv.get_set_ne _ hdw2.symm, FieldEnv.get_set_ne _ hdw1.symm]
    exact hEnv.2.2.2.2.1 hnt hnr
  · dsimp only
    cases hm : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [evalXedMem_set_of_ne _ hxm2, evalXedMem_set_of_ne _ hxm1]
          rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm2 (by decide)),
            FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm1 (by decide))] at hxx hxb ⊢
          have h5 := hEnv.2.2.2.2.2.1; rw [hm, hnt] at h5; exact h5 hxx hxb
  · rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm2 (by decide)),
      FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm1 (by decide)),
      FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm2 (by decide)),
      FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm1 (by decide))]
    exact hEnv.2.2.2.2.2.2.2

public theorem envAt_set_uimm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv} {ish : ImmShape}
    (hEnv : EnvAt p d isOne isRel st env) (k1 k2 : String) (v1 v2 : Nat)
    (hk1 : k1 ∈ ["UIMM0", "IMM_WIDTH"]) (hk2 : k2 ∈ ["UIMM0", "IMM_WIDTH"])
    (himm : ImmEnvAt p isOne isRel ((env.set k1 v1).set k2 v2)) :
    EnvAt p d isOne isRel { st with immShape := ish } ((env.set k1 v1).set k2 v2) :=
  envAt_set_uimm_priv hEnv k1 k2 v1 v2 hk1 hk2 himm

private theorem envAt_set_one_priv {p : EncPacket} {d : XedFormDesc} {isRel : Bool}
    {st : PatScanState} {env : FieldEnv} (hEnv : EnvAt p d true isRel st env) :
    EnvAt p d true isRel { st with immShape := .one } (env.set "UIMM0" 1) := by
  obtain ⟨hsp, he1, hxm, hsr, hm, hrg, hrm, ho, hd, hdw⟩ := uimm_disjoint "UIMM0" (by decide)
  refine ⟨spineEnvInv_set hEnv.1 hsp (fun _ => he1) 1,
    fun hdf ho0 => by
      rw [FieldEnv.get_set_ne _ he1.symm]; rw [FieldEnv.get_set_ne _ ho.symm] at ho0
      exact hEnv.2.1 hdf ho0,
    ?_, ?_,
    fun hnt hnr => by
      rw [FieldEnv.get_set_ne _ hd.symm, FieldEnv.get_set_ne _ hdw.symm]
      exact hEnv.2.2.2.2.1 hnt hnr,
    ?_, fun _ => by dsimp only [ImmEnvAt]; exact FieldEnv.get_set_eq env "UIMM0" 1,
    by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
       exact hEnv.2.2.2.2.2.2.2⟩
  · cases hs : p.srm? <;> cases hsb : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs, hsb] at h3
    rw [FieldEnv.get_set_ne _ hsr.symm]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, hmi] at h4
    rw [FieldEnv.get_set_ne _ hm.symm, FieldEnv.get_set_ne _ hrg.symm,
      FieldEnv.get_set_ne _ hrm.symm]
    exact h4
  · cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [evalXedMem_set_of_ne _ hxm]
          rw [FieldEnv.get_set_ne _ (fun h => absurd h (by decide))] at hxx hxb ⊢
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt] at h5; exact h5 hxx hxb

public theorem envAt_set_one {p : EncPacket} {d : XedFormDesc} {isRel : Bool}
    {st : PatScanState} {env : FieldEnv} (hEnv : EnvAt p d true isRel st env) :
    EnvAt p d true isRel { st with immShape := .one } (env.set "UIMM0" 1) :=
  envAt_set_one_priv hEnv

private theorem envAt_set_disp_priv {p : EncPacket} {d : XedFormDesc} {isOne : Bool}
    {st : PatScanState} {env : FieldEnv} {ish : ImmShape}
    (hEnv : EnvAt p d isOne true st env) (hpmod : p.modrm? = none) (v w : Nat)
    (himm : ImmEnvAt p isOne true ((env.set "DISP" v).set "DISP_WIDTH" w)) :
    EnvAt p d isOne true { st with immShape := ish } ((env.set "DISP" v).set "DISP_WIDTH" w) := by
  dsimp only [EnvAt]
  refine ⟨spineEnvInv_set (spineEnvInv_set hEnv.1 (by decide) (fun _ => by decide) v)
      (by decide) (fun _ => by decide) w,
    fun hdf ho => by
      rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
      rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)] at ho
      exact hEnv.2.1 hdf ho,
    ?_, (by rw [hpmod]; trivial), (fun _ hbad => by cases hbad),
    (by rw [hpmod]; trivial), fun _ => himm,
    by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
         FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
       exact hEnv.2.2.2.2.2.2.2⟩
  cases hs0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
  have h3 := hEnv.2.2.1; rw [hs0, hsb0] at h3
  rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact h3

public theorem envAt_set_disp {p : EncPacket} {d : XedFormDesc} {isOne : Bool}
    {st : PatScanState} {env : FieldEnv} {ish : ImmShape}
    (hEnv : EnvAt p d isOne true st env) (hpmod : p.modrm? = none) (v w : Nat)
    (himm : ImmEnvAt p isOne true ((env.set "DISP" v).set "DISP_WIDTH" w)) :
    EnvAt p d isOne true { st with immShape := ish } ((env.set "DISP" v).set "DISP_WIDTH" w) :=
  envAt_set_disp_priv hEnv hpmod v w himm

private theorem envAt_set_df64_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st st1 : PatScanState} {env : FieldEnv} {hdf : d.hasDf64 = true ∨ d.hasForce64 = true}
    (hEnv : EnvAt p d isOne isRel st env) (k : String) (hk : k ∈ ["DF64", "EOSZ"])
    (hval1 : k = "DF64" → st1 = { st with hasDf64 := true })
    (hval2 : k = "EOSZ" → st1 = { st with hasForce64 := true })
    (env1 : FieldEnv)
    (henv1 : (k = "DF64" ∧ env1 = (env.set "DF64" 1).set "EOSZ" 3) ∨
      (k = "EOSZ" ∧ env1 = env.set "EOSZ" 3)) :
    EnvAt p d isOne isRel st1 env1 := by
  let _ := hk
  have hceF : (!d.hasDf64 && !d.hasForce64) = false := by
    rcases hdf with h | h <;> simp [h]
  have heqFlags : st1.srmBase? = st.srmBase? ∧ st1.modIs3? = st.modIs3? ∧
      st1.seenModrmNt = st.seenModrmNt ∧ st1.immShape = st.immShape ∧
      (st1.seenImmune66 || st1.seenRefining66) = (st.seenImmune66 || st.seenRefining66) ∧
      (st1.hasDf64 || st1.hasForce64) = true := by
    rcases henv1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hs := hval1 rfl; subst hs; exact ⟨rfl, rfl, rfl, rfl, rfl, Bool.true_or _⟩
    · have hs := hval2 rfl; subst hs; exact ⟨rfl, rfl, rfl, rfl, rfl, Bool.or_true _⟩
  have hsp1 : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env1
      (st1.seenImmune66 || st1.seenRefining66) := by
    rw [heqFlags.2.2.2.2.1]
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact spineEnvInv_set (spineEnvInv_set hEnv.1 (by decide) (by simp [hceF]) 1)
        (by decide) (by simp [hceF]) 3
    · exact spineEnvInv_set hEnv.1 (by decide) (by simp [hceF]) 3
  have heosz3 : env1.get "EOSZ" = 3 := by
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact FieldEnv.get_set_eq _ "EOSZ" 3
  have hget : ∀ f, f ∉ ["DF64", "EOSZ"] → env1.get f = env.get f := by
    intro f hf
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide)),
        FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide))]
    · exact FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide)) _
  have hmem1 : evalXedMem env1 = evalXedMem env := by
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [evalXedMem_set_of_ne _ (by decide), evalXedMem_set_of_ne _ (by decide)]
    · exact evalXedMem_set_of_ne _ (by decide) _
  refine ⟨hsp1, fun _ _ => heosz3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hs0 : p.srm? <;> cases hsb0 : st1.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs0, ← heqFlags.1, hsb0] at h3
    dsimp only; rw [hget "SRM" (by decide)]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi0 : st1.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, ← heqFlags.2.1, hmi0] at h4
    dsimp only; rw [hget "MOD" (by decide), hget "REG" (by decide), hget "RM" (by decide)]
    exact h4
  · intro hnt hnr
    rw [hget "DISP" (by decide), hget "DISP_WIDTH" (by decide)]
    exact hEnv.2.2.2.2.1 (by rw [← heqFlags.2.2.1]; exact hnt) hnr
  · rw [heqFlags.2.2.1]
    cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt0 : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [hget "REXX" (by decide)] at hxx
          rw [hget "REXB" (by decide)] at hxb
          rw [hget "VEXVALID" (by decide), hmem1]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5
          have hes : st1.evexEsize = st.evexEsize ∧ st1.evexNelem = st.evexNelem := by
            rcases henv1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rw [hval1 rfl]; exact ⟨rfl, rfl⟩
            · rw [hval2 rfl]; exact ⟨rfl, rfl⟩
          rw [hes.1, hes.2]
          exact h5 hxx hxb
  · intro himm
    rw [heqFlags.2.2.2.1] at himm
    exact immEnvAt_congr (hEnv.2.2.2.2.2.2.1 himm)
      (hget "UIMM0" (by decide)) (hget "IMM_WIDTH" (by decide))
      (hget "DISP" (by decide)) (hget "DISP_WIDTH" (by decide))
  · have hes : st1.evexEsize = st.evexEsize ∧ st1.evexNelem = st.evexNelem := by
      rcases henv1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [hval1 rfl]; exact ⟨rfl, rfl⟩
      · rw [hval2 rfl]; exact ⟨rfl, rfl⟩
    rw [hget "ELEMENT_SIZE" (by decide), hget "NELEM" (by decide), hes.1, hes.2]
    exact hEnv.2.2.2.2.2.2.2

public theorem envAt_set_df64 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st st1 : PatScanState} {env : FieldEnv} {hdf : d.hasDf64 = true ∨ d.hasForce64 = true}
    (hEnv : EnvAt p d isOne isRel st env) (k : String) (hk : k ∈ ["DF64", "EOSZ"])
    (hval1 : k = "DF64" → st1 = { st with hasDf64 := true })
    (hval2 : k = "EOSZ" → st1 = { st with hasForce64 := true })
    (env1 : FieldEnv)
    (henv1 : (k = "DF64" ∧ env1 = (env.set "DF64" 1).set "EOSZ" 3) ∨
      (k = "EOSZ" ∧ env1 = env.set "EOSZ" 3)) :
    EnvAt p d isOne isRel st1 env1 :=
  envAt_set_df64_priv (hdf := hdf) hEnv k hk hval1 hval2 env1 henv1

private theorem fieldEnv_get_set_noop_priv (env : FieldEnv) {k : String} {v : Nat}
    (hk : env.get k = v) (f : String) : (env.set k v).get f = env.get f := by
  rw [FieldEnv.get_set_iff]
  by_cases h : f = k
  · subst h; rw [beq_self_eq_true, ite_eq_left rfl, hk]
  · rw [beq_false_of_ne h, ite_eq_right Bool.false_ne_true]

public theorem fieldEnv_get_set_noop (env : FieldEnv) {k : String} {v : Nat}
    (hk : env.get k = v) (f : String) : (env.set k v).get f = env.get f :=
  fieldEnv_get_set_noop_priv env hk f

public theorem evalXedMem_set_noop (env : FieldEnv) {k : String} {v : Nat}
    (hk : env.get k = v) : evalXedMem (env.set k v) = evalXedMem env :=
  evalXedMem_congr fun f _ => fieldEnv_get_set_noop_priv env hk f

public theorem spineEnvInv_set_noop {p : EncPacket} {ce imm66 : Bool} {env : FieldEnv}
    {k : String} {v : Nat} (hk : env.get k = v) (h : SpineEnvInv p ce env imm66) :
    SpineEnvInv p ce (env.set k v) imm66 :=
  spineEnvInv_congr h
    (fun f _ => fieldEnv_get_set_noop_priv env hk f)
    (fun _ => fieldEnv_get_set_noop_priv env hk "EOSZ")

private theorem envAt_set_noop_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv} {k : String} {v : Nat}
    (hk : env.get k = v) (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel st (env.set k v) := by
  have hg := fieldEnv_get_set_noop_priv env hk
  refine ⟨spineEnvInv_set_noop hk hEnv.1,
    fun hdf ho => by rw [hg]; rw [hg] at ho; exact hEnv.2.1 hdf ho,
    ?_, ?_, fun hnt hnr => by rw [hg, hg]; exact hEnv.2.2.2.2.1 hnt hnr, ?_, ?_,
    by rw [hg, hg]; exact hEnv.2.2.2.2.2.2.2⟩
  · cases hs0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs0, hsb0] at h3; rw [hg]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi0 : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, hmi0] at h4; rw [hg, hg, hg]; exact h4
  · cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt0 : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [hg] at hxx hxb; rw [hg "VEXVALID", evalXedMem_set_noop env hk]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5; exact h5 hxx hxb
  · intro himm
    exact immEnvAt_congr (hEnv.2.2.2.2.2.2.1 himm) (hg "UIMM0") (hg "IMM_WIDTH")
      (hg "DISP") (hg "DISP_WIDTH")

public theorem envAt_set_noop {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv} {k : String} {v : Nat}
    (hk : env.get k = v) (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel st (env.set k v) :=
  envAt_set_noop_priv hk hEnv

private theorem envAt_set_immune66_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv}
    (hdfF : st.hasDf64 = false) (hf64F : st.hasForce64 = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel { st with seenImmune66 := true }
      ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0) := by
  let eVal := if env.get "REXW" == 1 then 3 else 2
  let env1 := (env.set "EOSZ" eVal).set "OSZ" 0
  have hget : ∀ f, f ∉ ["EOSZ", "OSZ"] → env1.get f = env.get f := fun f hf => by
    dsimp only [env1]
    rw [FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide)),
      FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide))]
  have hmem1 : evalXedMem env1 = evalXedMem env := by
    dsimp only [env1]
    rw [evalXedMem_set_of_ne _ (by decide), evalXedMem_set_of_ne _ (by decide)]
  have hosz1 : env1.get "OSZ" = 0 := FieldEnv.get_set_eq _ "OSZ" 0
  have heosz1 : env1.get "EOSZ" = eVal := by
    dsimp only [env1]; rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq]
  have hsp1 : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env1 true := by
    rcases hEnv.1 with ⟨hm, hr2, hl, hlz, htz, _, hsp⟩
    refine ⟨by rw [hget "MODE" (by decide)]; exact hm,
      ⟨by rw [hget "REX2" (by decide)]; exact hr2.1,
       by rw [hget "REXB4" (by decide)]; exact hr2.2⟩,
      ⟨by rw [hget "LOCK" (by decide)]; exact hl.1,
       by rw [hget "ASZ" (by decide)]; exact hl.2.1,
       by rw [hget "SEG_OVD" (by decide)]; exact hl.2.2⟩,
      by rw [hget "LZCNT" (by decide)]; exact hlz,
      by rw [hget "TZCNT" (by decide)]; exact htz, ?_, ?_⟩
    · intro _
      rw [heosz1, hget "REXW" (by decide)]
      dsimp only [eVal]
      cases hs : p.spine with
      | legacy h66 hF3 rex? =>
        rw [hs] at hsp
        rcases hsp with ⟨_, _, _, _, _, _, _, hrx⟩
        cases rex? with
        | none =>
          dsimp only [expectedEosz]; rw [hrx.1]; rfl
        | some rx =>
          rcases rx with ⟨w, r, x, b⟩
          cases w <;> (dsimp only [expectedEosz]; rw [hrx.1]; rfl)
      | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
        rw [hs] at hsp
        rcases hsp with ⟨_, _, _, _, _, _, _, hw, _⟩
        cases w <;> (dsimp only [expectedEosz]; rw [hw]; rfl)
      | evex r r4 x b map w vvvv v4 pp z vl bcrc aaa =>
        rw [hs] at hsp
        rcases hsp with ⟨_, _, _, _, _, _, _, hw, _⟩
        cases w <;> (dsimp only [expectedEosz]; rw [hw]; rfl)
    · cases hs : p.spine with
      | legacy h66 hF3 rex? =>
        rw [hs] at hsp
        rcases hsp with ⟨hvv, hmp, hvpp, ⟨hvl, hp66⟩, _, hrep, hrex, hrx⟩
        refine ⟨by rw [hget "VEXVALID" (by decide)]; exact hvv,
          by rw [hget "MAP" (by decide)]; exact hmp,
          by rw [hget "VEX_PREFIX" (by decide)]; exact hvpp,
          ⟨by rw [hget "VL" (by decide)]; exact hvl,
           by rw [hget "PREFIX66" (by decide)]; exact hp66⟩,
          hosz1,
          by rw [hget "REP" (by decide)]; exact hrep,
          by rw [hget "REX" (by decide)]; exact hrex, ?_⟩
        cases rex? with
        | none =>
          rcases hrx with ⟨hw, hr, hx, hb⟩
          exact ⟨by rw [hget "REXW" (by decide)]; exact hw,
            by rw [hget "REXR" (by decide)]; exact hr,
            by rw [hget "REXX" (by decide)]; exact hx,
            by rw [hget "REXB" (by decide)]; exact hb⟩
        | some rx =>
          rcases rx with ⟨w, r, x, b⟩
          rcases hrx with ⟨hw, hr, hx, hb⟩
          exact ⟨by rw [hget "REXW" (by decide)]; exact hw,
            by rw [hget "REXR" (by decide)]; exact hr,
            by rw [hget "REXX" (by decide)]; exact hx,
            by rw [hget "REXB" (by decide)]; exact hb⟩
      | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
        rw [hs] at hsp
        rcases hsp with ⟨hvv, hmp, ⟨hvl, hp66⟩, _, hrep, hrex, hvpp, hw, hr, hx, hb, hd3, hd210⟩
        exact ⟨by rw [hget "VEXVALID" (by decide)]; exact hvv,
          by rw [hget "MAP" (by decide)]; exact hmp,
          ⟨by rw [hget "VL" (by decide)]; exact hvl,
           by rw [hget "PREFIX66" (by decide)]; exact hp66⟩,
          hosz1,
          by rw [hget "REP" (by decide)]; exact hrep,
          by rw [hget "REX" (by decide)]; exact hrex,
          by rw [hget "VEX_PREFIX" (by decide)]; exact hvpp,
          by rw [hget "REXW" (by decide)]; exact hw,
          by rw [hget "REXR" (by decide)]; exact hr,
          by rw [hget "REXX" (by decide)]; exact hx,
          by rw [hget "REXB" (by decide)]; exact hb,
          by rw [hget "VEXDEST3" (by decide)]; exact hd3,
          by rw [hget "VEXDEST210" (by decide)]; exact hd210⟩
      | evex r r4 x b map w vvvv v4 pp z vl bcrc aaa =>
        rw [hs] at hsp
        rcases hsp with ⟨hvv, hmp, ⟨hvl, hp66⟩, _, hrep, hrex, hvpp, hw, hr, hr4, hx, hb,
          hd3, hd210, hv4, hub, hz, hbc, hmsk⟩
        exact ⟨by rw [hget "VEXVALID" (by decide)]; exact hvv,
          by rw [hget "MAP" (by decide)]; exact hmp,
          ⟨by rw [hget "VL" (by decide)]; exact hvl,
           by rw [hget "PREFIX66" (by decide)]; exact hp66⟩,
          hosz1,
          by rw [hget "REP" (by decide)]; exact hrep,
          by rw [hget "REX" (by decide)]; exact hrex,
          by rw [hget "VEX_PREFIX" (by decide)]; exact hvpp,
          by rw [hget "REXW" (by decide)]; exact hw,
          by rw [hget "REXR" (by decide)]; exact hr,
          by rw [hget "REXR4" (by decide)]; exact hr4,
          by rw [hget "REXX" (by decide)]; exact hx,
          by rw [hget "REXB" (by decide)]; exact hb,
          by rw [hget "VEXDEST3" (by decide)]; exact hd3,
          by rw [hget "VEXDEST210" (by decide)]; exact hd210,
          by rw [hget "VEXDEST4" (by decide)]; exact hv4,
          by rw [hget "UBIT" (by decide)]; exact hub,
          by rw [hget "ZEROING" (by decide)]; exact hz,
          by rw [hget "BCRC" (by decide)]; exact hbc,
          by rw [hget "MASK" (by decide)]; exact hmsk⟩
  dsimp only [EnvAt]
  rw [Bool.true_or]
  refine ⟨hsp1, (fun hdf _ => by rw [hdfF, hf64F] at hdf; cases hdf),
    ?_, ?_, ?_, ?_, ?_,
    by rw [hget "ELEMENT_SIZE" (by decide), hget "NELEM" (by decide)]; exact hEnv.2.2.2.2.2.2.2⟩
  · cases hs0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs0, hsb0] at h3
    rw [hget "SRM" (by decide)]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi0 : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, hmi0] at h4
    rw [hget "MOD" (by decide), hget "REG" (by decide), hget "RM" (by decide)]; exact h4
  · intro hnt hnr
    rw [hget "DISP" (by decide), hget "DISP_WIDTH" (by decide)]
    exact hEnv.2.2.2.2.1 hnt hnr
  · cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt0 : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [hget "REXX" (by decide)] at hxx
          rw [hget "REXB" (by decide)] at hxb
          rw [hget "VEXVALID" (by decide), hmem1]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5; exact h5 hxx hxb
  · intro himm
    exact immEnvAt_congr (hEnv.2.2.2.2.2.2.1 himm)
      (hget "UIMM0" (by decide)) (hget "IMM_WIDTH" (by decide))
      (hget "DISP" (by decide)) (hget "DISP_WIDTH" (by decide))

public theorem envAt_set_immune66 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv}
    (hdfF : st.hasDf64 = false) (hf64F : st.hasForce64 = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel { st with seenImmune66 := true }
      ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0) :=
  envAt_set_immune66_priv hdfF hf64F hEnv

public theorem envAt_set_refining66 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv}
    (hdfF : st.hasDf64 = false) (hf64F : st.hasForce64 = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel { st with seenRefining66 := true }
      ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0) := by
  have h1 := envAt_set_immune66_priv hdfF hf64F hEnv
  dsimp only [EnvAt] at h1 ⊢
  refine ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2⟩
  rw [Bool.or_true]; rw [Bool.true_or] at h1; exact h1.1

public theorem envAt_set_evex_meta {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st st1 : PatScanState} {env : FieldEnv} {k : String}
    (hk : k = "ELEMENT_SIZE" ∨ k = "NELEM") (v : Nat)
    (hst : (k = "ELEMENT_SIZE" ∧ st1 = { st with seenEvex := true, evexEsize := v }) ∨
           (k = "NELEM" ∧ st1 = { st with seenEvex := true, evexNelem := v }))
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel st1 (env.set k v) := by
  have hsp : k ∉ spineFieldNames := by rcases hk with rfl | rfl <;> decide
  have heosz : k ≠ "EOSZ" := by rcases hk with rfl | rfl <;> decide
  have hget : ∀ f, f ≠ k → (env.set k v).get f = env.get f :=
    fun f hf => FieldEnv.get_set_ne env hf v
  have hflags : st1.seenImmune66 = st.seenImmune66 ∧ st1.seenRefining66 = st.seenRefining66 ∧
      st1.hasDf64 = st.hasDf64 ∧ st1.hasForce64 = st.hasForce64 ∧
      st1.srmBase? = st.srmBase? ∧ st1.modIs3? = st.modIs3? ∧
      st1.seenModrmNt = st.seenModrmNt ∧ st1.immShape = st.immShape := by
    rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmeta : (env.set k v).get "ELEMENT_SIZE" = st1.evexEsize ∧
      (env.set k v).get "NELEM" = st1.evexNelem := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨FieldEnv.get_set_eq _ _ _,
        by rw [hget "NELEM" (by decide)]; exact hEnv.2.2.2.2.2.2.2.2⟩
    · exact ⟨by rw [hget "ELEMENT_SIZE" (by decide)]; exact hEnv.2.2.2.2.2.2.2.1,
        FieldEnv.get_set_eq _ _ _⟩
  dsimp only [EnvAt]
  rw [hflags.1, hflags.2.1, hflags.2.2.1, hflags.2.2.2.1, hflags.2.2.2.2.1,
    hflags.2.2.2.2.2.1, hflags.2.2.2.2.2.2.1, hflags.2.2.2.2.2.2.2]
  refine ⟨spineEnvInv_set hEnv.1 hsp (fun _ => heosz) v,
    fun hdf ho => by
      rw [hget "EOSZ" heosz.symm]
      rw [hget "OSZ" (by rcases hk with rfl | rfl <;> decide)] at ho
      exact hEnv.2.1 hdf ho,
    ?_, ?_,
    fun hnt hnr => by
      rw [hget "DISP" (by rcases hk with rfl | rfl <;> decide),
          hget "DISP_WIDTH" (by rcases hk with rfl | rfl <;> decide)]
      exact hEnv.2.2.2.2.1 hnt hnr,
    ?_,
    fun himm => immEnvAt_congr (hEnv.2.2.2.2.2.2.1 himm)
      (hget "UIMM0" (by rcases hk with rfl | rfl <;> decide))
      (hget "IMM_WIDTH" (by rcases hk with rfl | rfl <;> decide))
      (hget "DISP" (by rcases hk with rfl | rfl <;> decide))
      (hget "DISP_WIDTH" (by rcases hk with rfl | rfl <;> decide)),
    hmeta⟩
  · cases hs0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs0, hsb0] at h3
    rw [hget "SRM" (by rcases hk with rfl | rfl <;> decide)]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi0 : st.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, hmi0] at h4
    rw [hget "MOD" (by rcases hk with rfl | rfl <;> decide),
        hget "REG" (by rcases hk with rfl | rfl <;> decide),
        hget "RM" (by rcases hk with rfl | rfl <;> decide)]
    exact h4
  · cases hm0 : p.modrm? with
    | none => trivial
    | some pr =>
      rcases pr with ⟨_, rm⟩
      cases rm with
      | reg _ => trivial
      | mem a =>
        cases hnt0 : st.seenModrmNt
        · trivial
        · dsimp only; intro hxx hxb
          rw [hget "REXX" (by rcases hk with rfl | rfl <;> decide)] at hxx
          rw [hget "REXB" (by rcases hk with rfl | rfl <;> decide)] at hxb
          rw [hget "VEXVALID" (by rcases hk with rfl | rfl <;> decide),
              evalXedMem_set_evex_meta env hk v, hmeta.1, hmeta.2]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5
          rw [h5 hxx hxb]
          cases a <;> rfl

/-! ## 2. Guard Evaluation & Immediate Nonterminal Helpers -/

private theorem evalGuard_noRexB_arm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hnr : (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
      d.key.opcodes == [0x90] && d.key.iclass == "NOP") = true) :
    (env.get "REXB" == 0) = true := by
  have hso := hmatch_spineOk hmatch
  rcases hsp with ⟨_, _, _, _, _, _, hspin⟩
  cases hsp0 : p.spine with
  | legacy h66p hF3p rex? =>
    rw [hsp0] at hso hspin
    have hrex := and_right_true (and_left_true hso)
    rcases hspin with ⟨_, _, _, _, _, _, _, hrx⟩
    cases rex? with
    | none => rw [hrx.2.2.2]; rfl
    | some rx =>
      rcases rx with ⟨w0, r0, x0, b0⟩
      dsimp only at hrex
      have hrex2 := and_right_true hrex
      have hcond :
          (d.roles.isEmpty && d.key.opcodes == [0x90] && d.key.iclass == "NOP") = true := by
        simp only [Bool.and_eq_true] at hnr ⊢
        exact ⟨⟨hnr.1.1.2, hnr.1.2⟩, hnr.2⟩
      rw [hcond] at hrex2
      cases b0
      · rw [hrx.2.2.2]; rfl
      · cases hrex2
  | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
    rw [hsp0] at hso
    have hvx : d.key.isVex = true :=
      and_left_true (and_left_true (and_left_true (and_left_true
        (and_left_true (and_left_true (and_left_true hso))))))
    rw [hvx] at hnr; cases hnr
  | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hsp0] at hso
    simp only [Bool.and_eq_true] at hso hnr
    have hz : rolesUseZmm d.roles = true := hso.1.1.1.1.1.1.1.1.1.1.1.1.2
    rw [hz] at hnr; simp at hnr

private theorem evalGuard_osz_arm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool} (b66 : Bool)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (himmF : imm66 = false)
    (h66 : d.key.req66? = some b66) :
    (env.get "OSZ" == (if b66 then 1 else 0)) = true := by
  have hso := hmatch_spineOk hmatch
  rcases hsp with ⟨_, _, _, _, _, _, hspin⟩
  cases hsp0 : p.spine with
  | legacy h66p hF3p rex? =>
    rw [hsp0] at hso hspin
    have ha66 := and_right_true (and_left_true (and_left_true (and_left_true (and_left_true hso))))
    rw [h66] at ha66; dsimp only [Option.all] at ha66
    have heq66 : b66 = h66p := beq_iff_eq.mp ha66
    rcases hspin with ⟨_, _, _, _, hsz, _⟩
    rw [hsz, himmF, heq66]; cases h66p <;> rfl
  | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
    rw [hsp0] at hso
    have hnone : d.key.req66?.isNone = true :=
      and_right_true (and_left_true (and_left_true (and_left_true (and_left_true hso))))
    rw [h66] at hnone; cases hnone
  | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hsp0] at hso
    simp only [Bool.and_eq_true] at hso
    have hnone : d.key.req66?.isNone = true := hso.1.1.1.1.1.1.1.1.1.1.2
    rw [h66] at hnone; cases hnone

private theorem evalGuard_rep_arm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool} (bF3 : Bool)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hf3 : d.key.reqF3 = bF3) :
    env.get "REP" = (if bF3 then 3 else 0) := by
  have hso := hmatch_spineOk hmatch
  rcases hsp with ⟨_, _, _, _, _, _, hspin⟩
  cases hsp0 : p.spine with
  | legacy h66p hF3p rex? =>
    rw [hsp0] at hso hspin
    have haF3 := and_right_true (and_left_true (and_left_true (and_left_true hso)))
    rw [hf3] at haF3
    have heqF3 : bF3 = hF3p := beq_iff_eq.mp haF3
    rcases hspin with ⟨_, _, _, _, _, hrep, _⟩
    rw [hrep, heqF3]
  | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
    rw [hsp0] at hso hspin
    have hnf3 : (!d.key.reqF3) = true :=
      and_right_true (and_left_true (and_left_true (and_left_true hso)))
    rw [hf3] at hnf3
    cases bF3
    · rcases hspin with ⟨_, _, _, _, hrep, _⟩; exact hrep
    · cases hnf3
  | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hsp0] at hso hspin
    simp only [Bool.and_eq_true] at hso
    have hnf3 : (!d.key.reqF3) = true := hso.1.1.1.1.1.1.1.1.1.2
    rw [hf3] at hnf3
    cases bF3
    · rcases hspin with ⟨_, _, _, _, hrep, _⟩; exact hrep
    · cases hnf3

private theorem evalGuard_rexw_arm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool} (bw : Bool)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hw : d.key.reqRexW? = some bw) :
    (env.get "REXW" == (if bw then 1 else 0)) = true := by
  have hso := hmatch_spineOk hmatch
  rcases hsp with ⟨_, _, _, _, _, _, hspin⟩
  cases hsp0 : p.spine with
  | legacy h66p hF3p rx =>
    rw [hsp0] at hso hspin
    have harw := and_right_true (and_left_true hso)
    rcases hspin with ⟨_, _, _, _, _, _, _, hrx⟩
    cases rx with
    | none =>
      dsimp only at harw; rw [hw] at harw; dsimp only [Option.all] at harw
      cases bw
      · rw [hrx.1]; rfl
      · cases harw
    | some rx =>
      rcases rx with ⟨w, r0, x0, b0⟩
      dsimp only at harw
      have harw1 := and_left_true harw
      rw [hw] at harw1; dsimp only [Option.all] at harw1
      rw [hrx.1, ← beq_iff_eq.mp harw1]; cases bw <;> rfl
  | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
    rw [hsp0] at hso hspin
    have harw := and_right_true (and_left_true (and_left_true hso))
    rw [hw] at harw; dsimp only [Option.all] at harw
    rcases hspin with ⟨_, _, _, _, _, _, _, hrw, _⟩
    rw [hrw, ← beq_iff_eq.mp harw]; cases bw <;> rfl
  | evex _ _ _ _ _ w _ _ _ _ _ _ _ =>
    rw [hsp0] at hso hspin
    simp only [Bool.and_eq_true] at hso
    have harw := hso.1.1.1.1.1.1.1.1.2
    rw [hw] at harw; dsimp only [Option.all] at harw
    rcases hspin with ⟨_, _, _, _, _, _, _, hrw, _⟩
    rw [hrw, ← beq_iff_eq.mp harw]; cases bw <;> rfl

private theorem evalGuard_vex_arms {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hdisj : !(d.key.isVex && rolesUseZmm d.roles) = true) :
    (d.key.isVex = true → (env.get "VEXVALID" == 1) = true) ∧
    (rolesUseZmm d.roles = true → (env.get "VEXVALID" == 2) = true) ∧
    (∀ v, (if d.key.isVex || rolesUseZmm d.roles then d.mapNo = v else (v == d.mapNo) = true) →
      (env.get "MAP" == v) = true) ∧
    (∀ v, d.key.vexPp = v → (env.get "VEX_PREFIX" == v) = true) ∧
    (∀ v, (if rolesUseZmm d.roles then v = 2
           else if d.key.isVex then v = (if rolesUseYmm d.roles then 1 else 0)
           else False) →
      (env.get "VL" == v) = true) ∧
    (d.reqNovsr = true →
      (env.get "VEXDEST3" == 1) = true ∧ (env.get "VEXDEST210" == 7) = true ∧
      (rolesUseZmm d.roles = true → (env.get "VEXDEST4" == 0) = true)) ∧
    (rolesUseZmm d.roles = true →
      (env.get "UBIT" == 1) = true ∧ (env.get "BCRC" == 0) = true ∧
      (env.get "ZEROING" == 0) = true) := by
  have hso := hmatch_spineOk hmatch
  rcases hsp with ⟨_, _, _, _, _, _, hspin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv
    cases hsp0 : p.spine with
    | legacy _ _ _ =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
      rw [hv] at hso; simp at hso
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hspin; rw [hspin.1]; rfl
    | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
      rw [hv] at hso; simp at hso
  · intro hz
    cases hsp0 : p.spine with
    | legacy _ _ _ =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
      rw [hz] at hso; simp at hso
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
      have hvx : d.key.isVex = true := hso.1.1.1.1.1.1.1
      rw [hvx, hz] at hdisj; cases hdisj
    | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hspin; rw [hspin.1]; rfl
  · intro v hmap
    cases hsp0 : p.spine with
    | legacy _ _ _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hso
      have hvx : d.key.isVex = false := hso.1.1.1.1.1.1.1
      have hnz : rolesUseZmm d.roles = false := hso.1.1.1.1.1.1.2
      have hmp : d.mapNo = expectedLegacyMap p.opcodes := hso.1.1.1.1.1.2
      rw [hvx, hnz] at hmap; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hmap
      rw [hspin.2.1, ← hmp, beq_iff_eq.mp hmap]; exact beq_self_eq_true _
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, beq_iff_eq] at hso
      have hvx : d.key.isVex = true := hso.1.1.1.1.1.1.1
      have hmp : d.mapNo = _ := hso.1.1.1.1.1.1.2
      rw [hvx] at hmap; simp only [Bool.true_or, ↓reduceIte] at hmap
      rw [hspin.2.1, ← hmp, ← hmap]; exact beq_self_eq_true _
    | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, beq_iff_eq] at hso
      have hz : rolesUseZmm d.roles = true := hso.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hmp : d.mapNo = _ := hso.1.1.1.1.1.1.1.1.1.1.1.2
      rw [hz] at hmap; simp only [Bool.or_true, ↓reduceIte] at hmap
      rw [hspin.2.1, ← hmp, ← hmap]; exact beq_self_eq_true _
  · intro v hpp
    cases hsp0 : p.spine with
    | legacy _ _ _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, beq_iff_eq] at hso
      have hvpp : d.key.vexPp = 0 := hso.1.1.2
      rcases hspin with ⟨_, _, hv1, _⟩
      rw [hv1, ← hvpp, hpp]; exact beq_self_eq_true _
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, beq_iff_eq] at hso
      have hvpp := hso.1.2
      rcases hspin with ⟨_, _, _, _, _, _, hvpp2, _⟩
      rw [hvpp2, ← hvpp, hpp]; exact beq_self_eq_true _
    | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, beq_iff_eq] at hso
      have hvpp := hso.1.1.1.1.1.1.1.2
      rcases hspin with ⟨_, _, _, _, _, _, hvpp2, _⟩
      rw [hvpp2, ← hvpp, hpp]; exact beq_self_eq_true _
  · intro v hvlIn
    cases hsp0 : p.spine with
    | legacy _ _ _ =>
      rw [hsp0] at hso
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hso
      rw [hso.1.1.1.1.1.1.1, hso.1.1.1.1.1.1.2] at hvlIn
      simp at hvlIn
    | vex3 _ _ _ _ _ _ _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hso
      have hvx : d.key.isVex = true := hso.1.1.1.1.1.1.1
      have hnz : rolesUseZmm d.roles = false := by
        cases h : rolesUseZmm d.roles <;> simp [hvx, h] at hdisj ⊢
      have hnymm : rolesUseYmm d.roles = false := hso.1.1.1.1.1.2
      rw [hnz, hvx, hnymm] at hvlIn; simp at hvlIn
      rcases hspin with ⟨_, _, ⟨hvl, _⟩, _⟩
      rw [hvl, hvlIn]; rfl
    | vexAvx r x b mmmmm w vvvv l pp =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, beq_iff_eq] at hso
      have hvx : d.key.isVex = true := hso.1.1.1.1.1.1.1
      have hnz : rolesUseZmm d.roles = false := by
        cases h : rolesUseZmm d.roles <;> simp [hvx, h] at hdisj ⊢
      have hymm : rolesUseYmm d.roles = l := hso.1.1.1.1.1.2
      rw [hnz, hvx, hymm] at hvlIn; simp at hvlIn
      rcases hspin with ⟨_, _, ⟨hvl, _⟩, _⟩
      rw [hvl, hvlIn]; exact beq_self_eq_true _
    | evex _ _ _ _ _ _ _ _ _ _ vl _ _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, beq_iff_eq] at hso
      have hz : rolesUseZmm d.roles = true := hso.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hvl2 : vl = 2#2 := hso.1.1.2
      rw [hz] at hvlIn; simp at hvlIn
      rcases hspin with ⟨_, _, ⟨hvl, _⟩, _⟩
      rw [hvl, hvl2, hvlIn]; rfl
  · intro hnv
    cases hsp0 : p.spine with
    | legacy _ _ _ =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hso
      rw [hnv] at hso; simp at hso
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso hspin
      have hok := and_right_true hso
      rw [hnv] at hok
      have hv0 : _ = 0#4 := beq_iff_eq.mp hok
      have hvx : d.key.isVex = true := by
        simp only [Bool.and_eq_true] at hso; exact hso.1.1.1.1.1.1.1
      rcases hspin with ⟨_, _, _, _, _, _, _, _, _, _, _, hd3, hd210⟩
      rw [hd3, hd210, hv0]
      exact ⟨rfl, rfl, fun hz => by rw [hvx, hz] at hdisj; cases hdisj⟩
    | evex _ _ _ _ _ _ vvvv v4 _ _ _ _ _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hso
      have hok := hso.1.1.1.1.1.1.2
      rw [hnv] at hok; simp only [Bool.true_eq_false, false_or] at hok
      rcases hspin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd3, hd210, hv4, _⟩
      rw [hd3, hd210, hv4, hok.1, hok.2]
      exact ⟨rfl, rfl, fun _ => rfl⟩
  · intro hz
    cases hsp0 : p.spine with
    | legacy _ _ _ =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
      rw [hz] at hso; simp at hso
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
      have hvx : d.key.isVex = true := hso.1.1.1.1.1.1.1
      rw [hvx, hz] at hdisj; cases hdisj
    | evex _ _ _ _ _ _ _ _ _ z _ bcrc _ =>
      rw [hsp0] at hso hspin
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hso
      have hz0 : z = false := hso.1.1.1.2
      have hbc0 : bcrc = false := hso.1.2
      rcases hspin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hub, hzr, hbc, _⟩
      rw [hub, hbc, hzr, hbc0, hz0]; exact ⟨rfl, rfl, rfl⟩

private theorem evalGuard_of_applyGuardState_priv {p : EncPacket} {d : XedFormDesc}
    {isOne isRel : Bool} {st st1 stEnd : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat} {env : FieldEnv}
    (hg : applyGuardState st fld op v = some st1)
    (hmono : ScanMono st1 stEnd)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env (st.seenImmune66 || st.seenRefining66))
    (hdisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (heVex : stEnd.seenVex = d.key.isVex)
    (heEvex : stEnd.seenEvex = rolesUseZmm d.roles)
    (heMap : if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
      else stEnd.reqMap?.all (· == d.mapNo) = true)
    (heVl : if rolesUseZmm d.roles then stEnd.vexVl = 2
      else if d.key.isVex && !isVexLigIclass d.key.iclass then
        stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
      else stEnd.seenVexVl = false)
    (he66 : stEnd.req66? = d.key.req66?)
    (heF3 : stEnd.reqF3 = d.key.reqF3)
    (heW : stEnd.reqRexW? = d.key.reqRexW?)
    (hePp : stEnd.vexPp = d.key.vexPp)
    (heNovsr : stEnd.reqNovsr = d.reqNovsr)
    (heNoRexB : stEnd.reqNoRexB =
      (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
        d.key.opcodes == [0x90] && d.key.iclass == "NOP")) :
    evalGuard env fld op v = true := by
  have hvxArms := evalGuard_vex_arms hmatch hsp hdisj
  pm_elim_some hg <;> dsimp only [evalGuard]
  · rw [hsp.1]; rfl
  · rw [hsp.2.1.1]; rfl
  · rcases hsp with ⟨_, _, hl, _⟩; simp [hl]
  · rw [hsp.2.2.2.1]; rfl
  · rw [hsp.2.2.2.2.1]; rfl
  · rw [hsp.2.1.2]; rfl
  · injection hg with hg; subst hg
    exact evalGuard_noRexB_arm hmatch hsp (heNoRexB ▸ hmono.noRexB rfl)
  · injection hg with hg; subst hg
    have himmF : (st.seenImmune66 || st.seenRefining66) = false := by
      cases h1 : st.seenImmune66 <;> cases h2 : st.seenRefining66 <;> simp [h1, h2] at hc ⊢
    exact evalGuard_osz_arm true hmatch hsp himmF (he66 ▸ hmono.req66 rfl)
  · injection hg with hg; subst hg
    have himmF : (st.seenImmune66 || st.seenRefining66) = false := by
      cases h1 : st.seenImmune66 <;> cases h2 : st.seenRefining66 <;> simp [h1, h2] at hc ⊢
    exact evalGuard_osz_arm false hmatch hsp himmF (he66 ▸ hmono.req66 rfl)
  · injection hg with hg; subst hg
    rw [evalGuard_rep_arm false hmatch hsp (heF3 ▸ (hmono.rep0 rfl).2)]; rfl
  · injection hg with hg; subst hg
    rw [evalGuard_rep_arm true hmatch hsp (heF3 ▸ hmono.reqF3 rfl)]; rfl
  · injection hg with hg; subst hg
    rw [evalGuard_rep_arm false hmatch hsp (heF3 ▸ (hmono.repNot3 rfl).2)]; rfl
  · injection hg with hg; subst hg
    exact evalGuard_rexw_arm false hmatch hsp (heW ▸ hmono.rexW rfl)
  · injection hg with hg; subst hg
    exact evalGuard_rexw_arm true hmatch hsp (heW ▸ hmono.rexW rfl)
  · injection hg with hg; subst hg
    exact hvxArms.1 (heVex ▸ hmono.vex rfl)
  · injection hg with hg; subst hg
    exact hvxArms.2.1 (heEvex ▸ hmono.evex rfl)
  · have hm1 : st1.reqMap? = some v := by
      cases hq : st.reqMap? with
      | some m0 =>
        rw [hq] at hg; dsimp only at hg
        by_cases hm : (v == m0) = true
        · rw [ite_eq_left hm] at hg; injection hg with hg; subst hg
          rw [beq_iff_eq.mp hm]; exact hq
        · rw [ite_eq_right hm] at hg; cases hg
      | none =>
        rw [hq] at hg; injection hg with hg; subst hg; rfl
    have hmEnd : stEnd.reqMap? = some v := (hmono.reqMap (by rw [hm1]; rfl)).trans hm1
    rw [hmEnd] at heMap; dsimp only [Option.getD, Option.all] at heMap
    exact hvxArms.2.2.1 v heMap
  · injection hg with hg; subst hg
    exact hvxArms.2.2.2.1 v (hePp.symm.trans (hmono.vexPp rfl).2)
  · injection hg with hg; subst hg
    have ⟨hvlSeen, hvlEq⟩ := hmono.vexVl rfl; dsimp only at hvlEq
    refine hvxArms.2.2.2.2.1 v ?_
    cases hz : rolesUseZmm d.roles
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at heVl ⊢
      cases hvx : d.key.isVex
      · simp only [hvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at heVl
        rw [hvlSeen] at heVl; cases heVl
      · cases hlig : isVexLigIclass d.key.iclass
        · simp only [hvx, hlig, Bool.not_false, Bool.and_self, ↓reduceIte] at heVl ⊢
          exact hvlEq.symm.trans heVl
        · simp only [hvx, hlig, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte] at heVl
          rw [hvlSeen] at heVl; cases heVl
    · simp only [hz, ↓reduceIte] at heVl ⊢
      exact hvlEq.symm.trans heVl
  · injection hg with hg; subst hg
    exact (hvxArms.2.2.2.2.2.1 (heNovsr ▸ hmono.novsr rfl)).1
  · injection hg with hg; subst hg
    exact (hvxArms.2.2.2.2.2.1 (heNovsr ▸ hmono.novsr rfl)).2.1
  · injection hg with hg; subst hg
    exact (hvxArms.2.2.2.2.2.1 (heNovsr ▸ hmono.novsr rfl)).2.2 (heEvex ▸ hmono.evex rfl)
  · injection hg with hg; subst hg
    exact (hvxArms.2.2.2.2.2.2 (heEvex ▸ hmono.evex rfl)).1
  · injection hg with hg; subst hg
    exact (hvxArms.2.2.2.2.2.2 (heEvex ▸ hmono.evex rfl)).2.1
  · injection hg with hg; subst hg
    exact (hvxArms.2.2.2.2.2.2 (heEvex ▸ hmono.evex rfl)).2.2

public theorem evalGuard_of_applyGuardState {p : EncPacket} {d : XedFormDesc}
    {isOne isRel : Bool} {st st1 stEnd : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat} {env : FieldEnv}
    (hg : applyGuardState st fld op v = some st1)
    (hmono : ScanMono st1 stEnd)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env (st.seenImmune66 || st.seenRefining66))
    (hdisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (heVex : stEnd.seenVex = d.key.isVex)
    (heEvex : stEnd.seenEvex = rolesUseZmm d.roles)
    (heMap : if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
      else stEnd.reqMap?.all (· == d.mapNo) = true)
    (heVl : if rolesUseZmm d.roles then stEnd.vexVl = 2
      else if d.key.isVex && !isVexLigIclass d.key.iclass then
        stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
      else stEnd.seenVexVl = false)
    (he66 : stEnd.req66? = d.key.req66?)
    (heF3 : stEnd.reqF3 = d.key.reqF3)
    (heW : stEnd.reqRexW? = d.key.reqRexW?)
    (hePp : stEnd.vexPp = d.key.vexPp)
    (heNovsr : stEnd.reqNovsr = d.reqNovsr)
    (heNoRexB : stEnd.reqNoRexB =
      (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
        d.key.opcodes == [0x90] && d.key.iclass == "NOP")) :
    evalGuard env fld op v = true :=
  evalGuard_of_applyGuardState_priv hg hmono hmatch hsp hdisj heVex heEvex heMap heVl he66 heF3
    heW hePp heNovsr heNoRexB

private theorem applyGuardState_preserved_priv {st st1 : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat}
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hg : applyGuardState st fld op v = some st1) :
    !((st1.seenRep0 || st1.reqNotF3) && st1.reqF3) = true ∧
    (st1.seenModrmNt = true → st1.modIs3?.isSome = true) ∧
    st1.opcodes = st.opcodes ∧
    st1.hasDf64 = st.hasDf64 ∧ st1.hasForce64 = st.hasForce64 ∧
    st1.srmBase? = st.srmBase? ∧ st1.modIs3? = st.modIs3? ∧
    st1.seenModrmNt = st.seenModrmNt ∧ st1.immShape = st.immShape ∧
    st1.seenImmune66 = st.seenImmune66 ∧ st1.seenRefining66 = st.seenRefining66 ∧
    st1.evexEsize = st.evexEsize ∧ st1.evexNelem = st.evexNelem := by
  pm_elim_some hg
  all_goals first
    | (injection hg with hg; subst hg
       exact ⟨hnb, hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (injection hg with hg; subst hg
       simp only [Bool.or_eq_true, not_or] at hc
       exact ⟨by simp [hc], hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (injection hg with hg; subst hg
       have hcF := Bool.eq_false_iff.mpr hc
       exact ⟨by simp [hcF], hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (cases hq : st.reqMap? with
       | none =>
         rw [hq] at hg; injection hg with hg; subst hg
         exact ⟨hnb, hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
       | some m0 =>
         rw [hq] at hg; dsimp only at hg
         by_cases hm : (v == m0) = true
         · rw [ite_eq_left hm] at hg; injection hg with hg; subst hg
           exact ⟨hnb, hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
         · rw [ite_eq_right hm] at hg; cases hg)

public theorem applyGuardState_preserved {st st1 : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat}
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hg : applyGuardState st fld op v = some st1) :
    !((st1.seenRep0 || st1.reqNotF3) && st1.reqF3) = true ∧
    (st1.seenModrmNt = true → st1.modIs3?.isSome = true) ∧
    st1.opcodes = st.opcodes ∧
    st1.hasDf64 = st.hasDf64 ∧ st1.hasForce64 = st.hasForce64 ∧
    st1.srmBase? = st.srmBase? ∧ st1.modIs3? = st.modIs3? ∧
    st1.seenModrmNt = st.seenModrmNt ∧ st1.immShape = st.immShape ∧
    st1.seenImmune66 = st.seenImmune66 ∧ st1.seenRefining66 = st.seenRefining66 ∧
    st1.evexEsize = st.evexEsize ∧ st1.evexNelem = st.evexNelem :=
  applyGuardState_preserved_priv hnb hmnt hg

private theorem evalImm_u8 {p : EncPacket} {d : XedFormDesc} {st : PatScanState} {env : FieldEnv}
    {pre tail : List UInt8} {nm : String} {ish : ImmShape}
    (hnm : (nm = "UIMM8" ∧ ish = .uimm8) ∨ (nm = "SIMM8" ∧ ish = .simm8))
    (v : BitVec 8) (hp : p.imm = .u8 v) (hEnv : EnvAt p d false false st env) :
    ∃ env',
      evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray) pre.length env nm =
        some (env', pre.length + (encodeImm p.imm).length) ∧
      EnvAt p d false false { st with immShape := ish } env' := by
  have hu1 := readUIntLE?_1 pre (u8 v) tail
  have hd8 : (u8 v).toNat = v.toNat := by simp [u8]
  refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 8, ?_, ?_⟩
  · rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      rw [hp]; pm_reduce_eq_lhs; simp only [String.reduceEq, ↓reduceDIte]
      dsimp only [encodeImm]
      rw [List.append_assoc]; dsimp only [List.cons_append, List.nil_append,
        List.length_cons, List.length_nil]
      rw [hu1]; dsimp only [Option.map]; rw [hd8])
  · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 8 (by decide) (by decide)
      (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
          exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                 FieldEnv.get_set_eq _ _ _⟩)

private theorem evalImm_u16 {p : EncPacket} {d : XedFormDesc} {st : PatScanState} {env : FieldEnv}
    {pre tail : List UInt8} {nm : String} {ish : ImmShape}
    (hnm : (nm = "SIMMz" ∧ ish = .simmz) ∨ (nm = "UIMMv" ∧ ish = .uimmv))
    (v : BitVec 16) (hp : p.imm = .u16 v) (he1 : env.get "EOSZ" = 1)
    (hEnv : EnvAt p d false false st env) :
    ∃ env',
      evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray) pre.length env nm =
        some (env', pre.length + (encodeImm p.imm).length) ∧
      EnvAt p d false false { st with immShape := ish } env' := by
  have hu2 := readUIntLE?_2 pre v tail
  have hlen2 : (u16LE v).length = 2 := rfl
  refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 16, ?_, ?_⟩
  · rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      rw [hp]; pm_reduce_eq_lhs; simp only [String.reduceEq, ↓reduceDIte]
      dsimp only [encodeImm]
      rw [he1]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [hu2, hlen2]; rfl)
  · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 16 (by decide) (by decide)
      (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
          exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                 FieldEnv.get_set_eq _ _ _⟩)

private theorem evalImm_u32_u64 {p : EncPacket} {d : XedFormDesc} {st : PatScanState}
    {env : FieldEnv} {pre tail : List UInt8} :
    (∀ (v : BitVec 32), p.imm = .u32 v → (env.get "EOSZ" == 1) = false →
      EnvAt p d false false st env →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "SIMMz" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false false { st with immShape := .simmz } env') ∧
    (∀ (v : BitVec 32), p.imm = .u32 v → env.get "EOSZ" = 2 →
      EnvAt p d false false st env →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "UIMMv" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false false { st with immShape := .uimmv } env') ∧
    (∀ (v : BitVec 64), p.imm = .u64 v → env.get "EOSZ" = 3 →
      EnvAt p d false false st env →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "UIMMv" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false false { st with immShape := .uimmv } env') := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hp hne1b hEnv
    have hu4 := readUIntLE?_4 pre v tail
    have hlen4 : (u32LE v).length = 4 := rfl
    refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 32, ?_, ?_⟩
    · rw [hp]; pm_reduce_eq_lhs; simp only [String.reduceEq, ↓reduceDIte]
      dsimp only [encodeImm]
      rw [hne1b, ite_eq_right Bool.false_ne_true, hu4, hlen4]; rfl
    · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 32 (by decide) (by decide)
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)
  · intro v hp he2 hEnv
    have hu4 := readUIntLE?_4 pre v tail
    have hlen4 : (u32LE v).length = 4 := rfl
    refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 32, ?_, ?_⟩
    · rw [hp]; pm_reduce_eq_lhs; simp only [String.reduceEq, ↓reduceDIte]
      dsimp only [encodeImm]
      rw [he2, show (2 == 1) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (2 == 3) = false from rfl, ite_eq_right Bool.false_ne_true, hu4, hlen4]; rfl
    · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 32 (by decide) (by decide)
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)
  · intro v hp he3 hEnv
    have hu8 := readUIntLE?_8 pre v tail
    have hlen8 : (u64LE v).length = 8 := rfl
    refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 64, ?_, ?_⟩
    · rw [hp]; pm_reduce_eq_lhs; simp only [String.reduceEq, ↓reduceDIte]
      dsimp only [encodeImm]
      rw [he3, show (3 == 1) = false from rfl, ite_eq_right Bool.false_ne_true,
        show (3 == 3) = true from rfl, ite_eq_left rfl, hu8, hlen8]; rfl
    · exact envAt_set_uimm_priv hEnv "UIMM0" "IMM_WIDTH" v.toNat 64 (by decide) (by decide)
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)

private theorem evalImm_brdisp {p : EncPacket} {d : XedFormDesc} {st : PatScanState}
    {env : FieldEnv} {pre tail : List UInt8} (hpmod : p.modrm? = none)
    (hEnv : EnvAt p d false true st env) :
    (∀ (v : BitVec 8), p.imm = .u8 v →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "BRDISP8" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false true { st with immShape := .brdisp8 } env') ∧
    (∀ (v : BitVec 32), p.imm = .u32 v →
      ∃ env',
        evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray)
          pre.length env "BRDISP32" = some (env', pre.length + (encodeImm p.imm).length) ∧
        EnvAt p d false true { st with immShape := .brdisp32 } env') := by
  refine ⟨?_, ?_⟩
  · intro v hp
    have hu1 := readUIntLE?_1 pre (u8 v) tail
    have hd8 : (u8 v).toNat = v.toNat := by simp [u8]
    refine ⟨(env.set "DISP" v.toNat).set "DISP_WIDTH" 8, ?_, ?_⟩
    · rw [hp]; pm_reduce_eq_lhs; simp only [String.reduceEq, ↓reduceDIte]
      dsimp only [encodeImm]
      rw [List.append_assoc]; dsimp only [List.cons_append, List.nil_append,
        List.length_cons, List.length_nil]
      rw [hu1]; dsimp only [Option.map]; rw [hd8]
    · exact envAt_set_disp_priv hEnv hpmod v.toNat 8
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)
  · intro v hp
    have hu4 := readUIntLE?_4 pre v tail
    have hlen4 : (u32LE v).length = 4 := rfl
    refine ⟨(env.set "DISP" v.toNat).set "DISP_WIDTH" 32, ?_, ?_⟩
    · rw [hp]; pm_reduce_eq_lhs; simp only [String.reduceEq, ↓reduceDIte]
      dsimp only [encodeImm]
      rw [hu4, hlen4]; rfl
    · exact envAt_set_disp_priv hEnv hpmod v.toNat 32
        (by dsimp only [ImmEnvAt]; rw [hp]; dsimp only
            exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                   FieldEnv.get_set_eq _ _ _⟩)

private theorem evalPatternNt_imm_priv {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {nm : String} {ish : ImmShape} {env : FieldEnv}
    {pre tail : List UInt8}
    (hni : ntImmShape? nm = some ish)
    (hmono : ScanMono { st with immShape := ish } stEnd)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (heImm : stEnd.immShape = d.key.immShape)
    (hnoImm66 : (ish = .simmz ∨ ish = .uimmv) → (st.seenImmune66 || st.seenRefining66) = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ env',
      evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray) pre.length env nm =
        some (env', pre.length + (encodeImm p.imm).length) ∧
      EnvAt p d isOne isRel { st with immShape := ish } env' := by
  have hcases : (nm = "ONE" ∧ ish = .one) ∨ (nm = "SIMM8" ∧ ish = .simm8) ∨
      (nm = "UIMM8" ∧ ish = .uimm8) ∨ (nm = "SIMMz" ∧ ish = .simmz) ∨
      (nm = "UIMMv" ∧ ish = .uimmv) ∨ (nm = "BRDISP8" ∧ ish = .brdisp8) ∨
      (nm = "BRDISP32" ∧ ish = .brdisp32) := by
    pm_elim_some hni
    · injection hni with hni; exact Or.inl ⟨rfl, hni.symm⟩
    · injection hni with hni; exact Or.inr (Or.inl ⟨rfl, hni.symm⟩)
    · injection hni with hni; exact Or.inr (Or.inr (Or.inl ⟨rfl, hni.symm⟩))
    · injection hni with hni; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hni.symm⟩)))
    · injection hni with hni; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hni.symm⟩))))
    · injection hni with hni
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hni.symm⟩)))))
    · injection hni with hni
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hni.symm⟩)))))
  have hishNe : ish ≠ .none := by
    rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have himmEnd : d.key.immShape = ish := heImm.symm.trans (hmono.immEq (by simp [hishNe]))
  have himmOk := hmatch_immOk hmatch
  rw [himmEnd] at himmOk
  have hdfOk := hmatch_dfOk hmatch
  have heosz : (ish = .simmz ∨ ish = .uimmv) → env.get "EOSZ" = expectedEosz p.spine := by
    intro hzu
    have hnf : (!d.hasDf64 && !d.hasForce64) = true := by
      cases hd64 : d.hasDf64 <;> cases hf64 : d.hasForce64
      · rfl
      all_goals
        rw [hd64, hf64, himmEnd] at hdfOk
        rcases hzu with rfl | rfl <;>
          (cases hsp : p.spine with
           | legacy b66 _ _ => cases b66 <;> (rw [hsp] at hdfOk; cases hdfOk)
           | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _
           | evex _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hsp] at hdfOk; cases hdfOk)
    have h6 := hEnv.1.2.2.2.2.2.1 hnf
    rw [hnoImm66 hzu] at h6
    rw [Bool.false_and, ite_eq_right Bool.false_ne_true] at h6
    exact h6
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases isOne
    · cases isRel
      · cases hp : p.imm <;> (rw [hp] at himmOk; cases himmOk)
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · have hp : p.imm = .none := beq_iff_eq.mp (and_left_true himmOk)
      refine ⟨env.set "UIMM0" 1, ?_, envAt_set_one_priv hEnv⟩
      rw [hp]; pm_reduce_eq_lhs; simp only [String.reduceEq, ↓reduceDIte]
      dsimp only [encodeImm]; simp only [List.length_nil, Nat.add_zero]
  · cases isOne
    · cases isRel
      · cases him : p.imm with
        | u8 v =>
          rw [← him]; exact evalImm_u8 (pre := pre) (tail := tail) (Or.inr ⟨rfl, rfl⟩) v him hEnv
        | _ => rw [him] at himmOk; cases himmOk
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · cases him : p.imm with
        | u8 v =>
          rw [← him]; exact evalImm_u8 (pre := pre) (tail := tail) (Or.inl ⟨rfl, rfl⟩) v him hEnv
        | _ => rw [him] at himmOk; cases himmOk
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · have he := heosz (Or.inl rfl)
        cases him : p.imm with
        | u16 v =>
          rw [him] at himmOk; rw [← him]
          exact evalImm_u16 (pre := pre) (tail := tail) (Or.inl ⟨rfl, rfl⟩) v him
            (he.trans (beq_iff_eq.mp himmOk)) hEnv
        | u32 v =>
          rw [him] at himmOk; rw [← him]
          have hne1 : expectedEosz p.spine ≠ 1 := bne_iff_ne.mp himmOk
          exact (evalImm_u32_u64 (pre := pre) (tail := tail)).1 v him
            (beq_false_of_ne (he ▸ hne1)) hEnv
        | _ => rw [him] at himmOk; cases himmOk
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · have he := heosz (Or.inr rfl)
        cases him : p.imm with
        | u16 v =>
          rw [him] at himmOk; rw [← him]
          exact evalImm_u16 (pre := pre) (tail := tail) (Or.inr ⟨rfl, rfl⟩) v him
            (he.trans (beq_iff_eq.mp himmOk)) hEnv
        | u32 v =>
          rw [him] at himmOk; rw [← him]
          exact (evalImm_u32_u64 (pre := pre) (tail := tail)).2.1 v him
            (he.trans (beq_iff_eq.mp himmOk)) hEnv
        | u64 v =>
          rw [him] at himmOk; rw [← him]
          exact (evalImm_u32_u64 (pre := pre) (tail := tail)).2.2 v him
            (he.trans (beq_iff_eq.mp himmOk)) hEnv
        | _ => rw [him] at himmOk; cases himmOk
      · have hr := and_right_true himmOk
        cases hp : p.imm <;> (rw [hp] at hr; cases hr)
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · cases hp : p.imm <;> (rw [hp] at himmOk; cases himmOk)
      · have hpmod : p.modrm? = none :=
          Option.isNone_iff_eq_none.mp (and_left_true (and_left_true himmOk))
        have hr := and_right_true himmOk
        cases him : p.imm with
        | u8 v =>
          rw [← him]; exact (evalImm_brdisp (pre := pre) (tail := tail) hpmod hEnv).1 v him
        | _ => rw [him] at hr; cases hr
    · exact nomatch and_right_true himmOk
  · cases isOne
    · cases isRel
      · cases hp : p.imm <;> (rw [hp] at himmOk; cases himmOk)
      · have hpmod : p.modrm? = none :=
          Option.isNone_iff_eq_none.mp (and_left_true (and_left_true himmOk))
        have hr := and_right_true himmOk
        cases him : p.imm with
        | u32 v =>
          rw [← him]; exact (evalImm_brdisp (pre := pre) (tail := tail) hpmod hEnv).2 v him
        | _ => rw [him] at hr; cases hr
    · exact nomatch and_right_true himmOk

public theorem evalPatternNt_imm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {nm : String} {ish : ImmShape} {env : FieldEnv}
    {pre tail : List UInt8}
    (hni : ntImmShape? nm = some ish)
    (hmono : ScanMono { st with immShape := ish } stEnd)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (heImm : stEnd.immShape = d.key.immShape)
    (hnoImm66 : (ish = .simmz ∨ ish = .uimmv) → (st.seenImmune66 || st.seenRefining66) = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ env',
      evalPatternNt (ByteArray.mk (pre ++ encodeImm p.imm ++ tail).toArray) pre.length env nm =
        some (env', pre.length + (encodeImm p.imm).length) ∧
      EnvAt p d isOne isRel { st with immShape := ish } env' :=
  evalPatternNt_imm_priv hni hmono hmatch heImm hnoImm66 hEnv

end LeanQbe.T.Amd64.AsmV2
