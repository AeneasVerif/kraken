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

open Kraken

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
  unfold scanPreBytes scanRemBytes
  rw [encodePacket_split, hop]
  cases hsrm : st.srmBase?.isSome <;> cases hmod : st.modIs3?.isSome <;>
    cases hnt : st.seenModrmNt <;> cases himm : (st.immShape != .none)
  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, Bool.or_self, List.append_nil,
      List.append_assoc]
  all_goals
    first
    | (have hbad := hmnt hnt; simp [hmod] at hbad; done)
    | (have hex : extra = [] := hfroz (by simp [hsrm, hmod, hnt, himm])
       subst hex
       have hdl : (st.opcodes ++ []).drop st.opcodes.length = [] := by simp
       simp [hsrm, hmod, hnt, himm] at hS hM hT
       rw [hdl]
       simp [hS, hM, hT, List.append_assoc])

public theorem hmatch_opcodes {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) : p.opcodes = d.key.opcodes := by
  dsimp only [PacketMatchesDesc] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2

public section
attribute [scoped grind =] FieldEnv.get_set_iff FieldEnv.get_set_eq FieldEnv.get_set_ne
  FieldEnv.get_empty
end

public theorem hmatch_srm {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) : p.srm?.map Prod.fst = d.key.srmBase? := by
  dsimp only [PacketMatchesDesc] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2

public theorem hmatch_modOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (match p.modrm? with
     | none => d.key.modIs3?.isNone && d.key.regFixed?.isNone
     | some (reg3, .reg _) => d.key.modIs3? == some true && d.key.regFixed?.all (· == reg3.toNat)
     | some (reg3, .mem _) =>
       d.key.modIs3? == some false && d.key.regFixed?.all (· == reg3.toNat)) =
      true := by
  dsimp only [PacketMatchesDesc] at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.2

public theorem hmatch_spineOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (match p.spine with
     | .legacy h66 hF3 rex? =>
       !d.key.isVex &&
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
       (!d.reqNovsr || vvvv == 0#4)) = true := by
  dsimp only [PacketMatchesDesc] at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.2

public theorem hmatch_dfOk {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    (h : PacketMatchesDesc p isOne isRel d = true) :
    (!(d.hasDf64 || d.hasForce64) ||
      ((match p.spine with | .legacy true _ _ => false | _ => true) &&
        d.key.immShape != .simmz && d.key.immShape != .uimmv)) = true := by
  dsimp only [PacketMatchesDesc] at h
  simp only [Bool.and_eq_true] at h; exact h.1.2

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
       | _, _ => false) = true := by
  dsimp only [PacketMatchesDesc] at h
  simp only [Bool.and_eq_true] at h; exact h.2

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
     evalXedMem env = expectedXedMem a
   | _, _ => True) ∧
  (st.immShape != .none → ImmEnvAt p isOne isRel env)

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
     evalXedMem env = expectedXedMem a
   | _ => True) ∧
  ImmEnvAt p isOne isRel env

public theorem expectedMemEnv_get_of_ne (env : FieldEnv) (a : MemAddr) {k : String}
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
  · unfold expectedMemEnv; dsimp only; rw [hdisp]
    by_cases hsp : (base == .rsp || base == .r12) = true
    · rw [ite_eq_left hsp]
      repeat rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hk (by decide))]
    · rw [ite_eq_right hsp]
  · unfold expectedMemEnv; dsimp only; rw [hdisp]
    repeat rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hk (by decide))]
  · unfold expectedMemEnv; dsimp only
    repeat rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hk (by decide))]
  · unfold expectedMemEnv; dsimp only
    repeat rw [FieldEnv.get_set_ne _ (fun h => by subst h; exact hk (by decide))]

public theorem evalXedMem_set_of_ne (env : FieldEnv) {k : String}
    (hk : k ∉ ["ASZ", "MOD", "RM", "REXB", "REXX", "SIBSCALE", "SIBINDEX", "SIBBASE",
      "DISP", "DISP_WIDTH"]) (v : Nat) :
    evalXedMem (env.set k v) = evalXedMem env := by
  have hg : ∀ f ∈ ["ASZ", "MOD", "RM", "REXB", "REXX", "SIBSCALE", "SIBINDEX", "SIBBASE",
      "DISP", "DISP_WIDTH"], (env.set k v).get f = env.get f := fun f hf =>
    FieldEnv.get_set_ne env (fun he => by subst he; exact hk hf) v
  unfold evalXedMem
  simp only [hg "ASZ" (by decide), hg "MOD" (by decide), hg "RM" (by decide),
    hg "REXB" (by decide), hg "REXX" (by decide), hg "SIBSCALE" (by decide),
    hg "SIBINDEX" (by decide), hg "SIBBASE" (by decide), hg "DISP" (by decide),
    hg "DISP_WIDTH" (by decide)]

private theorem spineField_not_mem (f : String) (hf : f ∈ spineFieldNames) :
    f ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"] := by
  have h : ∀ s ∈ spineFieldNames,
      s ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"] := by decide
  exact h f hf

public theorem spineEnvInv_expectedMemEnv {p : EncPacket} {ce imm66 : Bool} {env : FieldEnv}
    (h : SpineEnvInv p ce env imm66) (a : MemAddr) :
    SpineEnvInv p ce (expectedMemEnv env a) imm66 := by
  have hget : ∀ f ∈ spineFieldNames, (expectedMemEnv env a).get f = env.get f := fun f hf =>
    expectedMemEnv_get_of_ne env a (spineField_not_mem f hf)
  have hEOSZ : (expectedMemEnv env a).get "EOSZ" = env.get "EOSZ" :=
    expectedMemEnv_get_of_ne env a (by decide)
  rcases h with ⟨hm, hr2, hl, hlz, htz, heosz, hsp⟩
  refine ⟨by rw [hget "MODE" (by decide)]; exact hm,
    ⟨by rw [hget "REX2" (by decide)]; exact hr2.1,
     by rw [hget "REXB4" (by decide)]; exact hr2.2⟩,
    ⟨by rw [hget "LOCK" (by decide)]; exact hl.1,
     by rw [hget "ASZ" (by decide)]; exact hl.2.1,
     by rw [hget "SEG_OVD" (by decide)]; exact hl.2.2⟩,
    by rw [hget "LZCNT" (by decide)]; exact hlz,
    by rw [hget "TZCNT" (by decide)]; exact htz,
    fun hce => by rw [hEOSZ, hget "REXW" (by decide)]; exact heosz hce, ?_⟩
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

private theorem uimm_disjoint : ∀ k ∈ ["UIMM0", "IMM_WIDTH"],
    k ∉ spineFieldNames ∧ k ≠ "EOSZ" ∧
    k ∉ ["ASZ", "MOD", "RM", "REXB", "REXX", "SIBSCALE", "SIBINDEX", "SIBBASE",
      "DISP", "DISP_WIDTH"] ∧
    k ≠ "SRM" ∧ k ≠ "MOD" ∧ k ≠ "REG" ∧ k ≠ "RM" ∧ k ≠ "OSZ" ∧
    k ≠ "DISP" ∧ k ≠ "DISP_WIDTH" := by
  decide

public theorem envAt_set_uimm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv} {ish : ImmShape}
    (hEnv : EnvAt p d isOne isRel st env) (k1 k2 : String) (v1 v2 : Nat)
    (hk1 : k1 ∈ ["UIMM0", "IMM_WIDTH"]) (hk2 : k2 ∈ ["UIMM0", "IMM_WIDTH"])
    (himm : ImmEnvAt p isOne isRel ((env.set k1 v1).set k2 v2)) :
    EnvAt p d isOne isRel { st with immShape := ish } ((env.set k1 v1).set k2 v2) := by
  obtain ⟨hsp1, he1, hxm1, hsr1, hm1, hrg1, hrm1, ho1, hd1, hdw1⟩ := uimm_disjoint k1 hk1
  obtain ⟨hsp2, he2, hxm2, hsr2, hm2, hrg2, hrm2, ho2, hd2, hdw2⟩ := uimm_disjoint k2 hk2
  refine ⟨spineEnvInv_set (spineEnvInv_set hEnv.1 hsp1 (fun _ => he1) v1) hsp2
      (fun _ => he2) v2, ?_, ?_, ?_, ?_, ?_, fun _ => himm⟩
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
            FieldEnv.get_set_ne _ (fun h => by subst h; exact hxm1 (by decide))] at hxx hxb
          have h5 := hEnv.2.2.2.2.2.1; rw [hm, hnt] at h5; exact h5 hxx hxb

public theorem envAt_set_one {p : EncPacket} {d : XedFormDesc} {isRel : Bool}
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
    ?_, fun _ => by dsimp only [ImmEnvAt]; simp [FieldEnv.get_set_eq]⟩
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
          rw [FieldEnv.get_set_ne _ (fun h => absurd h (by decide))] at hxx hxb
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt] at h5; exact h5 hxx hxb

public theorem envAt_set_disp {p : EncPacket} {d : XedFormDesc} {isOne : Bool}
    {st : PatScanState} {env : FieldEnv} {ish : ImmShape}
    (hEnv : EnvAt p d isOne true st env) (hpmod : p.modrm? = none) (v w : Nat)
    (himm : ImmEnvAt p isOne true ((env.set "DISP" v).set "DISP_WIDTH" w)) :
    EnvAt p d isOne true { st with immShape := ish } ((env.set "DISP" v).set "DISP_WIDTH" w) := by
  refine ⟨spineEnvInv_set (spineEnvInv_set hEnv.1 (by decide) (fun _ => by decide) v)
      (by decide) (fun _ => by decide) w,
    fun hdf ho => by
      rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
      rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)] at ho
      exact hEnv.2.1 hdf ho,
    ?_, by simp [hpmod], fun _ hbad => by simp at hbad, by simp [hpmod], fun _ => himm⟩
  cases hs0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
  have h3 := hEnv.2.2.1; rw [hs0, hsb0] at h3
  rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact h3

public theorem envAt_set_df64 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st st1 : PatScanState} {env : FieldEnv} {hdf : d.hasDf64 = true ∨ d.hasForce64 = true}
    (hEnv : EnvAt p d isOne isRel st env) (k : String) (hk : k ∈ ["DF64", "EOSZ"])
    (hval1 : k = "DF64" → st1 = { st with hasDf64 := true })
    (hval2 : k = "EOSZ" → st1 = { st with hasForce64 := true })
    (env1 : FieldEnv)
    (henv1 : (k = "DF64" ∧ env1 = (env.set "DF64" 1).set "EOSZ" 3) ∨
      (k = "EOSZ" ∧ env1 = env.set "EOSZ" 3)) :
    EnvAt p d isOne isRel st1 env1 := by
  have hceF : (!d.hasDf64 && !d.hasForce64) = false := by
    rcases hdf with h | h <;> simp [h]
  have heqFlags : st1.srmBase? = st.srmBase? ∧ st1.modIs3? = st.modIs3? ∧
      st1.seenModrmNt = st.seenModrmNt ∧ st1.immShape = st.immShape ∧
      (st1.seenImmune66 || st1.seenRefining66) = (st.seenImmune66 || st.seenRefining66) ∧
      (st1.hasDf64 || st1.hasForce64) = true := by
    rcases henv1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hs := hval1 rfl; subst hs; simp
    · have hs := hval2 rfl; subst hs; simp
  have hsp1 : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env1
      (st1.seenImmune66 || st1.seenRefining66) := by
    rw [heqFlags.2.2.2.2.1]
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact spineEnvInv_set (spineEnvInv_set hEnv.1 (by decide) (by simp [hceF]) 1)
        (by decide) (by simp [hceF]) 3
    · exact spineEnvInv_set hEnv.1 (by decide) (by simp [hceF]) 3
  have heosz3 : env1.get "EOSZ" = 3 := by
    rcases henv1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [FieldEnv.get_set_eq]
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
  refine ⟨hsp1, fun _ _ => heosz3, ?_, ?_, ?_, ?_, ?_⟩
  · cases hs0 : p.srm? <;> cases hsb0 : st1.srmBase? <;> try trivial
    have h3 := hEnv.2.2.1; rw [hs0, ← heqFlags.1, hsb0] at h3
    dsimp only; rw [hget "SRM" (by decide)]; exact h3
  · cases hm0 : p.modrm? <;> cases hmi0 : st1.modIs3? <;> try trivial
    have h4 := hEnv.2.2.2.1; rw [hm0, ← heqFlags.2.1, hmi0] at h4
    dsimp only; rw [hget "MOD" (by decide), hget "REG" (by decide), hget "RM" (by decide)]
    exact h4
  · intro hnt hnr
    rw [hget "DISP" (by decide), hget "DISP_WIDTH" (by decide)]
    exact hEnv.2.2.2.2.1 (by simpa [heqFlags.2.2.1] using hnt) hnr
  · try dsimp only
    rw [heqFlags.2.2.1]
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
          rw [hmem1]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5
          exact h5 hxx hxb
  · intro himm
    have hi := hEnv.2.2.2.2.2.2 (by simpa [heqFlags.2.2.2.1] using himm)
    unfold ImmEnvAt at hi ⊢
    by_cases h1 : isOne = true
    · simp only [h1, ↓reduceIte] at hi ⊢; rw [hget "UIMM0" (by decide)]; exact hi
    · have h1b : isOne = false := Bool.eq_false_iff.mpr h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      by_cases hr : isRel = true
      · simp only [hr, ↓reduceIte] at hi ⊢
        revert hi; cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try trivial
        · rw [hget "DISP" (by decide), hget "DISP_WIDTH" (by decide)]; exact hi
        · rw [hget "DISP" (by decide), hget "DISP_WIDTH" (by decide)]; exact hi
      · have hrb : isRel = false := Bool.eq_false_iff.mpr hr
        simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        revert hi; cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try trivial
        all_goals rw [hget "UIMM0" (by decide), hget "IMM_WIDTH" (by decide)]; exact hi

public theorem fieldEnv_get_set_noop (env : FieldEnv) {k : String} {v : Nat}
    (hk : env.get k = v) (f : String) : (env.set k v).get f = env.get f := by
  rw [FieldEnv.get_set_iff]
  by_cases h : f = k
  · subst h; simp [hk]
  · simp [beq_false_of_ne h]

public theorem evalXedMem_set_noop (env : FieldEnv) {k : String} {v : Nat}
    (hk : env.get k = v) : evalXedMem (env.set k v) = evalXedMem env := by
  have hg := fieldEnv_get_set_noop env hk
  unfold evalXedMem
  simp only [hg]

public theorem spineEnvInv_set_noop {p : EncPacket} {ce imm66 : Bool} {env : FieldEnv}
    {k : String} {v : Nat} (hk : env.get k = v) (h : SpineEnvInv p ce env imm66) :
    SpineEnvInv p ce (env.set k v) imm66 := by
  have hg := fieldEnv_get_set_noop env hk
  rcases h with ⟨hm, hr2, hl, hlz, htz, heosz, hsp⟩
  refine ⟨by rw [hg]; exact hm, ⟨by rw [hg]; exact hr2.1, by rw [hg]; exact hr2.2⟩,
    ⟨by rw [hg]; exact hl.1, by rw [hg]; exact hl.2.1, by rw [hg]; exact hl.2.2⟩,
    by rw [hg]; exact hlz, by rw [hg]; exact htz,
    fun hce => by rw [hg, hg]; exact heosz hce, ?_⟩
  cases hs : p.spine with
  | legacy h66 hF3 rex? =>
    rw [hs] at hsp
    rcases hsp with ⟨hvv, hmp, hvpp, ⟨hvl, hp66⟩, hosz, hrep, hrex, hrx⟩
    refine ⟨by rw [hg]; exact hvv, by rw [hg]; exact hmp, by rw [hg]; exact hvpp,
      ⟨by rw [hg]; exact hvl, by rw [hg]; exact hp66⟩, by rw [hg]; exact hosz,
      by rw [hg]; exact hrep, by rw [hg]; exact hrex, ?_⟩
    cases rex? with
    | none =>
      rcases hrx with ⟨hw, hr, hx, hb⟩
      exact ⟨by rw [hg]; exact hw, by rw [hg]; exact hr, by rw [hg]; exact hx, by rw [hg]; exact hb⟩
    | some rx =>
      rcases rx with ⟨w, r, x, b⟩
      rcases hrx with ⟨hw, hr, hx, hb⟩
      exact ⟨by rw [hg]; exact hw, by rw [hg]; exact hr, by rw [hg]; exact hx, by rw [hg]; exact hb⟩
  | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
    rw [hs] at hsp
    rcases hsp with ⟨hvv, hmp, ⟨hvl, hp66⟩, hosz, hrep, hrex, hvpp, hw, hr, hx, hb, hd3, hd210⟩
    exact ⟨by rw [hg]; exact hvv, by rw [hg]; exact hmp,
      ⟨by rw [hg]; exact hvl, by rw [hg]; exact hp66⟩,
      by rw [hg]; exact hosz, by rw [hg]; exact hrep, by rw [hg]; exact hrex,
      by rw [hg]; exact hvpp, by rw [hg]; exact hw, by rw [hg]; exact hr,
      by rw [hg]; exact hx, by rw [hg]; exact hb, by rw [hg]; exact hd3, by rw [hg]; exact hd210⟩

public theorem envAt_set_noop {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv} {k : String} {v : Nat}
    (hk : env.get k = v) (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel st (env.set k v) := by
  have hg := fieldEnv_get_set_noop env hk
  refine ⟨spineEnvInv_set_noop hk hEnv.1,
    fun hdf ho => by rw [hg]; rw [hg] at ho; exact hEnv.2.1 hdf ho,
    ?_, ?_, fun hnt hnr => by rw [hg, hg]; exact hEnv.2.2.2.2.1 hnt hnr, ?_, ?_⟩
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
          rw [hg] at hxx hxb; rw [evalXedMem_set_noop env hk]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5; exact h5 hxx hxb
  · intro himm
    have hi := hEnv.2.2.2.2.2.2 himm
    unfold ImmEnvAt at hi ⊢
    by_cases h1 : isOne = true
    · simp only [h1, ↓reduceIte] at hi ⊢; rw [hg]; exact hi
    · have h1b : isOne = false := Bool.eq_false_iff.mpr h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      by_cases hr : isRel = true
      · simp only [hr, ↓reduceIte] at hi ⊢
        revert hi; cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try trivial
        all_goals rw [hg, hg]; exact hi
      · have hrb : isRel = false := Bool.eq_false_iff.mpr hr
        simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        revert hi; cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try trivial
        all_goals rw [hg, hg]; exact hi

public theorem envAt_set_immune66 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv}
    (hdfF : st.hasDf64 = false) (hf64F : st.hasForce64 = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel { st with seenImmune66 := true }
      ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0) := by
  let eVal := if env.get "REXW" == 1 then 3 else 2
  let env1 := (env.set "EOSZ" eVal).set "OSZ" 0
  have hget : ∀ f, f ∉ ["EOSZ", "OSZ"] → env1.get f = env.get f := fun f hf => by
    simp only [env1]
    rw [FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide)),
      FieldEnv.get_set_ne _ (fun h => hf (by subst h; decide))]
  have hmem1 : evalXedMem env1 = evalXedMem env := by
    simp only [env1]
    rw [evalXedMem_set_of_ne _ (by decide), evalXedMem_set_of_ne _ (by decide)]
  have hosz1 : env1.get "OSZ" = 0 := by simp [env1, FieldEnv.get_set_eq]
  have heosz1 : env1.get "EOSZ" = eVal := by
    simp only [env1]; rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq]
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
        | none => simp [hrx.1]
        | some rx =>
          rcases rx with ⟨w, r, x, b⟩
          dsimp only [expectedEosz]; cases w <;> simp [hrx.1]
      | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
        rw [hs] at hsp
        rcases hsp with ⟨_, _, _, _, _, _, _, hw, _⟩
        dsimp only [expectedEosz]; cases w <;> simp [hw]
    · cases hs : p.spine with
      | legacy h66 hF3 rex? =>
        rw [hs] at hsp
        rcases hsp with ⟨hvv, hmp, hvpp, ⟨hvl, hp66⟩, _, hrep, hrex, hrx⟩
        refine ⟨by rw [hget "VEXVALID" (by decide)]; exact hvv,
          by rw [hget "MAP" (by decide)]; exact hmp,
          by rw [hget "VEX_PREFIX" (by decide)]; exact hvpp,
          ⟨by rw [hget "VL" (by decide)]; exact hvl,
           by rw [hget "PREFIX66" (by decide)]; exact hp66⟩,
          by simpa using hosz1,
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
  refine ⟨hsp1, fun hdf => by simp [hdfF, hf64F] at hdf, ?_, ?_, ?_, ?_, ?_⟩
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
          rw [hmem1]
          have h5 := hEnv.2.2.2.2.2.1; rw [hm0, hnt0] at h5; exact h5 hxx hxb
  · intro himm
    have hi := hEnv.2.2.2.2.2.2 himm
    unfold ImmEnvAt at hi ⊢
    by_cases h1 : isOne = true
    · simp only [h1, ↓reduceIte] at hi ⊢; rw [hget "UIMM0" (by decide)]; exact hi
    · have h1b : isOne = false := Bool.eq_false_iff.mpr h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      by_cases hr : isRel = true
      · simp only [hr, ↓reduceIte] at hi ⊢
        revert hi; cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try trivial
        all_goals rw [hget "DISP" (by decide), hget "DISP_WIDTH" (by decide)]; exact hi
      · have hrb : isRel = false := Bool.eq_false_iff.mpr hr
        simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        revert hi; cases p.imm <;> intro hi <;> dsimp only at hi ⊢ <;> try trivial
        all_goals rw [hget "UIMM0" (by decide), hget "IMM_WIDTH" (by decide)]; exact hi

public theorem envAt_set_refining66 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st : PatScanState} {env : FieldEnv}
    (hdfF : st.hasDf64 = false) (hf64F : st.hasForce64 = false)
    (hEnv : EnvAt p d isOne isRel st env) :
    EnvAt p d isOne isRel { st with seenRefining66 := true }
      ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0) := by
  have h1 := envAt_set_immune66 hdfF hf64F hEnv
  refine ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩
  simpa using h1.1

public theorem evalGuard_of_applyGuardState {p : EncPacket} {d : XedFormDesc}
    {isOne isRel : Bool} {st st1 stEnd : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat} {env : FieldEnv}
    (hg : applyGuardState st fld op v = some st1)
    (hmono : ScanMono st1 stEnd)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env (st.seenImmune66 || st.seenRefining66))
    (heVex : stEnd.seenVex = d.key.isVex)
    (heMap : if d.key.isVex then d.mapNo = stEnd.reqMap?.getD 1
      else stEnd.reqMap?.all (· == d.mapNo) = true)
    (heVl : if d.key.isVex then stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
      else stEnd.seenVexVl = false)
    (he66 : stEnd.req66? = d.key.req66?)
    (heF3 : stEnd.reqF3 = d.key.reqF3)
    (heW : stEnd.reqRexW? = d.key.reqRexW?)
    (hePp : stEnd.vexPp = d.key.vexPp)
    (heNovsr : stEnd.reqNovsr = d.reqNovsr)
    (heNoRexB : stEnd.reqNoRexB =
      (!d.key.isVex && d.roles.isEmpty && d.key.opcodes == [0x90] && d.key.iclass == "NOP")) :
    evalGuard env fld op v = true := by
  rcases hsp with ⟨hm, hr2, hl, hlz, htz, _, hspin⟩
  have hso := hmatch_spineOk hmatch
  pm_elim_some hg <;> dsimp only [evalGuard]
  · simp [hm]
  · simp [hr2.1]
  · simp [hl]
  · simp [hlz]
  · simp [htz]
  · simp [hr2.2]
  · injection hg with hg; subst hg
    have hnr := hmono.noRexB (by simp); rw [heNoRexB] at hnr
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnr
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hrex⟩, _⟩
      rcases hspin with ⟨_, _, _, _, _, _, _, hrx⟩
      cases rex? with
      | none => simp [hrx.2.2.2]
      | some rx =>
        rcases rx with ⟨w0, r0, x0, b0⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrex
        have hb0 : b0 = false := by cases b0 <;> simp [hnr] at hrex ⊢
        simp [hrx.2.2.2, hb0]
    | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
      have hvx : d.key.isVex = true := hso.1.1.1.1.1.1.1
      simp [hvx] at hnr
  · injection hg with hg; subst hg
    have himmF : (st.seenImmune66 || st.seenRefining66) = false := by
      cases h1 : st.seenImmune66 <;> cases h2 : st.seenRefining66 <;> simp [h1, h2] at hc ⊢
    have h66 : stEnd.req66? = some true := hmono.req66 (by simp); rw [he66] at h66
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨_, _⟩, ha66⟩, _⟩, _⟩, _⟩, _⟩
      simp only [h66, Option.all_some, beq_iff_eq] at ha66
      rcases hspin with ⟨_, _, _, _, hsz, _⟩
      simp [hsz, himmF, ha66]
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso; simp [h66] at hso
  · injection hg with hg; subst hg
    have himmF : (st.seenImmune66 || st.seenRefining66) = false := by
      cases h1 : st.seenImmune66 <;> cases h2 : st.seenRefining66 <;> simp [h1, h2] at hc ⊢
    have h66 : stEnd.req66? = some false := hmono.req66 (by simp); rw [he66] at h66
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨_, _⟩, ha66⟩, _⟩, _⟩, _⟩, _⟩
      simp only [h66, Option.all_some, beq_iff_eq] at ha66
      rcases hspin with ⟨_, _, _, _, hsz, _⟩
      simp [hsz, himmF, ha66]
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso; simp [h66] at hso
  · injection hg with hg; subst hg
    have hf3 := (hmono.rep0 (by simp)).2; rw [heF3] at hf3
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, haF3⟩, _⟩, _⟩, _⟩
      simp only [hf3, beq_iff_eq] at haF3
      rcases hspin with ⟨_, _, _, _, _, hrep, _⟩
      simp [hrep, haF3]
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hspin
      rcases hspin with ⟨_, _, _, _, hrep, _⟩
      simp [hrep]
  · injection hg with hg; subst hg
    have hf3 := hmono.reqF3 (by simp); rw [heF3] at hf3
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, haF3⟩, _⟩, _⟩, _⟩
      simp only [hf3, beq_iff_eq] at haF3
      rcases hspin with ⟨_, _, _, _, _, hrep, _⟩
      simp [hrep, haF3]
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hso; simp [hf3] at hso
  · injection hg with hg; subst hg
    have hf3 := (hmono.repNot3 (by simp)).2; rw [heF3] at hf3
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, haF3⟩, _⟩, _⟩, _⟩
      simp only [hf3, beq_iff_eq] at haF3
      rcases hspin with ⟨_, _, _, _, _, hrep, _⟩
      simp [hrep, haF3]
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hspin
      rcases hspin with ⟨_, _, _, _, hrep, _⟩
      simp [hrep]
  · injection hg with hg; subst hg
    have hw : stEnd.reqRexW? = some false := hmono.rexW (by simp); rw [heW] at hw
    cases hsp0 : p.spine with
    | legacy h66p hF3p rx =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, harw⟩, _⟩
      rcases hspin with ⟨_, _, _, _, _, _, _, hrx⟩
      cases rx with
      | none => simp [hrx.1]
      | some rx =>
        rcases rx with ⟨w, r0, x0, b0⟩
        simp only [hw, Option.all_some, Bool.and_eq_true, beq_iff_eq] at harw
        simp [hrx.1, harw.1]
    | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨_, harw⟩, _⟩, _⟩
      simp only [hw, Option.all_some, beq_iff_eq] at harw
      rcases hspin with ⟨_, _, _, _, _, _, _, hrw, _⟩
      simp [hrw, harw]
  · injection hg with hg; subst hg
    have hw : stEnd.reqRexW? = some true := hmono.rexW (by simp); rw [heW] at hw
    cases hsp0 : p.spine with
    | legacy h66p hF3p rx =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, harw⟩, _⟩
      rcases hspin with ⟨_, _, _, _, _, _, _, hrx⟩
      cases rx with
      | none => simp [hw] at harw
      | some rx =>
        rcases rx with ⟨w, r0, x0, b0⟩
        simp only [hw, Option.all_some, Bool.and_eq_true, beq_iff_eq] at harw
        simp [hrx.1, harw.1]
    | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨_, harw⟩, _⟩, _⟩
      simp only [hw, Option.all_some, beq_iff_eq] at harw
      rcases hspin with ⟨_, _, _, _, _, _, _, hrw, _⟩
      simp [hrw, harw]
  · injection hg with hg; subst hg
    have hv := hmono.vex (by simp); rw [heVex] at hv
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? => rw [hsp0] at hso; simp [hv] at hso
    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
      rw [hsp0] at hspin; simp [hspin.1]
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
    have hmEnd : stEnd.reqMap? = some v := (hmono.reqMap (by simp [hm1])).trans hm1
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨hnv, hmp⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have hvx : d.key.isVex = false := Bool.eq_false_iff.mpr (by simpa using hnv)
      rw [hvx] at heMap
      simp only [Bool.false_eq_true, ↓reduceIte, hmEnd, Option.all_some, beq_iff_eq] at heMap
      simp only [beq_iff_eq] at hmp
      rw [hspin.2.1, ← hmp, heMap]; simp
    | vex3 r x b mm w vvvv pp | vexAvx r x b mm w vvvv _ pp =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨⟨hvx, hmp⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      rw [hvx] at heMap
      simp only [↓reduceIte, hmEnd, Option.getD_some] at heMap
      simp only [beq_iff_eq] at hmp
      rw [hspin.2.1, ← hmp, heMap]; simp
  · injection hg with hg; subst hg
    have hpp := (hmono.vexPp (by simp)).2; rw [hePp] at hpp
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hvpp⟩, _⟩, _⟩
      simp only [beq_iff_eq] at hvpp
      rcases hspin with ⟨_, _, hv1, _⟩
      rw [hv1, ← hvpp, hpp]; simp
    | vex3 r x b mmmmm w vvvv pp0 | vexAvx r x b mmmmm w vvvv _ pp0 =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨⟨_, hvpp⟩, _⟩
      simp only [beq_iff_eq] at hvpp
      rcases hspin with ⟨_, _, _, _, _, _, hvpp2, _⟩
      rw [hvpp2, ← hvpp, hpp]; simp
  · injection hg with hg; subst hg
    have ⟨hvlSeen, hvlEq⟩ := hmono.vexVl (by simp); dsimp only at hvlEq
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hso
      have hvxF : d.key.isVex = false := hso.1.1.1.1.1.1
      rw [hvxF] at heVl; simp [hvlSeen] at heVl
    | vex3 r x b mmmmm w vvvv pp =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hso
      have hvxT : d.key.isVex = true := hso.1.1.1.1.1.1.1
      have hnymm : rolesUseYmm d.roles = false := hso.1.1.1.1.1.2
      rw [hvxT, hnymm] at heVl; simp only [↓reduceIte, Bool.false_eq_true] at heVl
      rcases hspin with ⟨_, _, ⟨hvl, _⟩, _⟩
      rw [hvl, ← hvlEq, heVl]; simp
    | vexAvx r x b mmmmm w vvvv l pp =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true, beq_iff_eq] at hso
      have hvxT : d.key.isVex = true := hso.1.1.1.1.1.1.1
      have hymm : rolesUseYmm d.roles = l := hso.1.1.1.1.1.2
      rw [hvxT, hymm] at heVl; simp only [↓reduceIte] at heVl
      rcases hspin with ⟨_, _, ⟨hvl, _⟩, _⟩
      rw [hvl, ← hvlEq, heVl]; simp
  · injection hg with hg; subst hg
    have hnv := hmono.novsr (by simp); rw [heNovsr] at hnv
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨_, hbad⟩
      simp [hnv] at hbad
    | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨_, hok⟩
      simp only [hnv, Bool.not_true, Bool.false_or, beq_iff_eq] at hok
      rcases hspin with ⟨_, _, _, _, _, _, _, _, _, _, _, hd3, _⟩
      simp [hd3, hok]
  · injection hg with hg; subst hg
    have hnv := hmono.novsr (by simp); rw [heNovsr] at hnv
    cases hsp0 : p.spine with
    | legacy h66p hF3p rex? =>
      rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨_, hbad⟩
      simp [hnv] at hbad
    | vex3 r x b mmmmm w vvvv pp | vexAvx r x b mmmmm w vvvv _ pp =>
      rw [hsp0] at hso hspin; simp only [Bool.and_eq_true] at hso
      rcases hso with ⟨_, hok⟩
      simp only [hnv, Bool.not_true, Bool.false_or, beq_iff_eq] at hok
      rcases hspin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd210⟩
      simp [hd210, hok]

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
    st1.seenImmune66 = st.seenImmune66 ∧ st1.seenRefining66 = st.seenRefining66 := by
  pm_elim_some hg
  all_goals first
    | (injection hg with hg; subst hg
       exact ⟨hnb, hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (injection hg with hg; subst hg
       simp only [Bool.or_eq_true, not_or] at hc
       exact ⟨by simp [hc], hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (injection hg with hg; subst hg
       have hcF := Bool.eq_false_iff.mpr hc
       exact ⟨by simp [hcF], hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (cases hq : st.reqMap? with
       | none =>
         rw [hq] at hg; injection hg with hg; subst hg
         exact ⟨hnb, hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
       | some m0 =>
         rw [hq] at hg; dsimp only at hg
         by_cases hm : (v == m0) = true
         · rw [ite_eq_left hm] at hg; injection hg with hg; subst hg
           exact ⟨hnb, hmnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
         · rw [ite_eq_right hm] at hg; cases hg)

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
      rw [hp]; pm_reduce_eq_lhs; dsimp only [encodeImm]
      simp [List.append_assoc, hu1, hd8])
  · exact envAt_set_uimm hEnv "UIMM0" "IMM_WIDTH" v.toNat 8 (by decide) (by decide)
      (by dsimp only [ImmEnvAt]; rw [hp]; simp [FieldEnv.get_set_eq, FieldEnv.get_set_ne])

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
        rcases hzu with rfl | rfl <;> cases hsp : p.spine <;> rw [hsp] at hdfOk <;> simp at hdfOk
    have h6 := hEnv.1.2.2.2.2.2.1 hnf
    simpa [hnoImm66 hzu] using h6
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases isOne
    · cases isRel <;> cases hp : p.imm <;> rw [hp] at himmOk <;> dsimp only at himmOk <;>
        simp at himmOk
    · have hp : p.imm = .none := by simpa using himmOk
      refine ⟨env.set "UIMM0" 1, ?_, envAt_set_one hEnv⟩
      rw [hp]; pm_reduce_eq_lhs; dsimp only [encodeImm]; simp
  · cases isOne <;> cases isRel
    case false.false =>
      cases him : p.imm with
      | u8 v =>
        rw [← him]; exact evalImm_u8 (pre := pre) (tail := tail) (Or.inr ⟨rfl, rfl⟩) v him hEnv
      | _ => rw [him] at himmOk; dsimp only at himmOk; simp at himmOk
    all_goals cases hp : p.imm <;> rw [hp] at himmOk <;> dsimp only at himmOk <;> simp at himmOk
  · cases isOne <;> cases isRel
    case false.false =>
      cases him : p.imm with
      | u8 v =>
        rw [← him]; exact evalImm_u8 (pre := pre) (tail := tail) (Or.inl ⟨rfl, rfl⟩) v him hEnv
      | _ => rw [him] at himmOk; dsimp only at himmOk; simp at himmOk
    all_goals cases hp : p.imm <;> rw [hp] at himmOk <;> dsimp only at himmOk <;> simp at himmOk
  · cases isOne <;> cases isRel
    case false.false =>
      have he := heosz (Or.inl rfl)
      cases him : p.imm with
      | u16 v =>
        rw [him] at himmOk; dsimp only at himmOk
        have he1 : expectedEosz p.spine = 1 := by simpa using himmOk
        rw [he1] at he; have hu2 := readUIntLE?_2 pre v tail
        refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 16, ?_, ?_⟩
        · pm_reduce_eq_lhs; dsimp only [encodeImm]
          simp [he]; rw [← List.append_assoc, hu2]; simp [u16LE]
        · exact envAt_set_uimm hEnv "UIMM0" "IMM_WIDTH" v.toNat 16 (by decide) (by decide)
            (by dsimp only [ImmEnvAt]; rw [him]; simp [FieldEnv.get_set_eq, FieldEnv.get_set_ne])
      | u32 v =>
        rw [him] at himmOk; dsimp only at himmOk
        have hne1 : expectedEosz p.spine ≠ 1 := by simpa using himmOk
        have hne1b : (env.get "EOSZ" == 1) = false := beq_false_of_ne (he ▸ hne1)
        have hu4 := readUIntLE?_4 pre v tail
        refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 32, ?_, ?_⟩
        · pm_reduce_eq_lhs; dsimp only [encodeImm]
          simp [hne1b]; rw [← List.append_assoc, hu4]; simp [u32LE]
        · exact envAt_set_uimm hEnv "UIMM0" "IMM_WIDTH" v.toNat 32 (by decide) (by decide)
            (by dsimp only [ImmEnvAt]; rw [him]; simp [FieldEnv.get_set_eq, FieldEnv.get_set_ne])
      | _ => rw [him] at himmOk; dsimp only at himmOk; simp at himmOk
    all_goals cases hp : p.imm <;> rw [hp] at himmOk <;> dsimp only at himmOk <;> simp at himmOk
  · cases isOne <;> cases isRel
    case false.false =>
      have he := heosz (Or.inr rfl)
      cases him : p.imm with
      | u16 v =>
        rw [him] at himmOk; dsimp only at himmOk
        have he1 : expectedEosz p.spine = 1 := by simpa using himmOk
        rw [he1] at he; have hu2 := readUIntLE?_2 pre v tail
        refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 16, ?_, ?_⟩
        · pm_reduce_eq_lhs; dsimp only [encodeImm]
          simp [he]; rw [← List.append_assoc, hu2]; simp [u16LE]
        · exact envAt_set_uimm hEnv "UIMM0" "IMM_WIDTH" v.toNat 16 (by decide) (by decide)
            (by dsimp only [ImmEnvAt]; rw [him]; simp [FieldEnv.get_set_eq, FieldEnv.get_set_ne])
      | u32 v =>
        rw [him] at himmOk; dsimp only at himmOk
        have he2 : expectedEosz p.spine = 2 := by simpa using himmOk
        rw [he2] at he; have hu4 := readUIntLE?_4 pre v tail
        refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 32, ?_, ?_⟩
        · pm_reduce_eq_lhs; dsimp only [encodeImm]
          simp [he]; rw [← List.append_assoc, hu4]; simp [u32LE]
        · exact envAt_set_uimm hEnv "UIMM0" "IMM_WIDTH" v.toNat 32 (by decide) (by decide)
            (by dsimp only [ImmEnvAt]; rw [him]; simp [FieldEnv.get_set_eq, FieldEnv.get_set_ne])
      | u64 v =>
        rw [him] at himmOk; dsimp only at himmOk
        have he3 : expectedEosz p.spine = 3 := by simpa using himmOk
        rw [he3] at he; have hu8 := readUIntLE?_8 pre v tail
        refine ⟨(env.set "UIMM0" v.toNat).set "IMM_WIDTH" 64, ?_, ?_⟩
        · pm_reduce_eq_lhs; dsimp only [encodeImm]
          simp [he]; rw [← List.append_assoc, hu8]; simp [u64LE, u32LE]
        · exact envAt_set_uimm hEnv "UIMM0" "IMM_WIDTH" v.toNat 64 (by decide) (by decide)
            (by dsimp only [ImmEnvAt]; rw [him]; simp [FieldEnv.get_set_eq, FieldEnv.get_set_ne])
      | _ => rw [him] at himmOk; dsimp only at himmOk; simp at himmOk
    all_goals cases hp : p.imm <;> rw [hp] at himmOk <;> dsimp only at himmOk <;> simp at himmOk
  · cases isOne <;> cases isRel
    case false.true =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Option.isNone_iff_eq_none] at himmOk
      cases him : p.imm with
      | u8 v =>
        have hu1 := readUIntLE?_1 pre (u8 v) tail
        have hd8 : (u8 v).toNat = v.toNat := by simp [u8]
        refine ⟨(env.set "DISP" v.toNat).set "DISP_WIDTH" 8, ?_, ?_⟩
        · pm_reduce_eq_lhs; dsimp only [encodeImm]; simp [List.append_assoc, hu1, hd8]
        · exact envAt_set_disp hEnv himmOk.1.1 v.toNat 8
            (by dsimp only [ImmEnvAt]; rw [him]; simp [FieldEnv.get_set_eq, FieldEnv.get_set_ne])
      | _ => rw [him] at himmOk; dsimp only at himmOk; simp at himmOk
    all_goals cases hp : p.imm <;> rw [hp] at himmOk <;> dsimp only at himmOk <;> simp at himmOk
  · cases isOne <;> cases isRel
    case false.true =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Option.isNone_iff_eq_none] at himmOk
      cases him : p.imm with
      | u32 v =>
        have hu4 := readUIntLE?_4 pre v tail
        refine ⟨(env.set "DISP" v.toNat).set "DISP_WIDTH" 32, ?_, ?_⟩
        · pm_reduce_eq_lhs; simp only [String.reduceEq, ↓reduceDIte]
          dsimp only [encodeImm]; rw [hu4]; simp [u32LE]
        · exact envAt_set_disp hEnv himmOk.1.1 v.toNat 32
            (by dsimp only [ImmEnvAt]; rw [him]; simp [FieldEnv.get_set_eq, FieldEnv.get_set_ne])
      | _ => rw [him] at himmOk; dsimp only at himmOk; simp at himmOk
    all_goals cases hp : p.imm <;> rw [hp] at himmOk <;> dsimp only at himmOk <;> simp at himmOk

end LeanQbe.T.Amd64.AsmV2
