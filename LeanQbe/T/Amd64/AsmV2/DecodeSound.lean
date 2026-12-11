module

public import LeanQbe.T.Amd64.AsmV2.DecodeEnv
meta import Lean.Elab.Tactic

/-!
# Generic Pattern-to-Decode Bridge (`DecodeSound`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves `matchPatToks_of_scanPatToks`:
one generic structural induction handling ALL `409` usable 64-bit forms verified in
`RuleTableData` uniformly regardless of guard/NT order.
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
  if nm == ``ntImmShape? || nm == ``evalPatternNt then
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

/-! ## 3. Per-Token Step Lemmas (`stepPatTok_*`) & `matchPatToks_of_scanPatToks` -/

private structure DescEndRel (d : XedFormDesc) (stEnd : PatScanState) : Prop where
  opc : d.key.opcodes = stEnd.opcodes
  srm : d.key.srmBase? = stEnd.srmBase?
  mod : d.key.modIs3? = stEnd.modIs3?
  reg : d.key.regFixed? = stEnd.regFixed?
  imm : d.key.immShape = stEnd.immShape
  disj : !(d.key.isVex && rolesUseZmm d.roles) = true
  vex : stEnd.seenVex = d.key.isVex
  evex : stEnd.seenEvex = rolesUseZmm d.roles
  map : if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
    else stEnd.reqMap?.all (· == d.mapNo) = true
  vl : if rolesUseZmm d.roles then stEnd.vexVl = 2
    else if d.key.isVex && !isVexLigIclass d.key.iclass then
      stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
    else stEnd.seenVexVl = false
  req66 : stEnd.req66? = d.key.req66?
  reqF3 : stEnd.reqF3 = d.key.reqF3
  rexW : stEnd.reqRexW? = d.key.reqRexW?
  pp : stEnd.vexPp = d.key.vexPp
  novsr : stEnd.reqNovsr = d.reqNovsr
  noRexB : stEnd.reqNoRexB =
    (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
      d.key.opcodes == [0x90] && d.key.iclass == "NOP")
  df : stEnd.hasDf64 = d.hasDf64
  f64 : stEnd.hasForce64 = d.hasForce64
  modNt : (stEnd.modIs3? == some false) = stEnd.seenModrmNt
  imm66 : stEnd.seenImmune66 = (d.key.iclass == "ADCX" || d.key.iclass == "ADOX")
  imm66Ok : (stEnd.seenImmune66 &&
    (stEnd.hasDf64 || stEnd.hasForce64 || stEnd.immShape != .none ||
     stEnd.opcodes != [0x0F, 0x38, 0xF6])) = false
  ref66 : stEnd.seenRefining66 = (rolesHasVec d.roles && isRefining66Iclass d.key.iclass)
  ref66Ok : (stEnd.seenRefining66 &&
    (stEnd.seenVex || stEnd.seenEvex || stEnd.hasDf64 || stEnd.hasForce64 ||
     stEnd.immShape == .simmz || stEnd.immShape == .uimmv)) = false
  scale : (if rolesUseZmm d.roles && stEnd.modIs3? == some false then
      (stEnd.evexEsize * stEnd.evexNelem) / 8 == descExpectedDispScale d.key.iclass
    else stEnd.evexEsize == 0 && stEnd.evexNelem == 0) = true

private theorem matchPatToks_nil_of_end {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {stEnd : PatScanState} {env : FieldEnv} {tail : List UInt8}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd) (hEnv : EnvAt p d isOne isRel stEnd env) :
    matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) [] env
      (scanPreBytes p stEnd).length [] = some (env, (encodePacket p).length) ∧
    FinalEnvAt p d isOne isRel env := by
  have hOpc : p.opcodes = stEnd.opcodes := (hmatch_opcodes hmatch).trans he.opc
  have hsrmEq : p.srm?.map Prod.fst = stEnd.srmBase? := (hmatch_srm hmatch).trans he.srm
  have hmodEq : p.modrm?.isSome = stEnd.modIs3?.isSome ∧
      (stEnd.seenModrmNt = true ↔ ∃ reg3 a, p.modrm? = some (reg3, .mem a)) := by
    have hmm := hmatch_modOk hmatch
    cases hpm : p.modrm? with
    | none =>
      rw [hpm] at hmm; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hmm
      rw [he.mod] at hmm; simp [hmm.1, ← he.modNt]
    | some pr =>
      rcases pr with ⟨reg3, rm⟩; cases rm with
      | reg _ =>
        rw [hpm] at hmm; simp only [Bool.and_eq_true, beq_iff_eq] at hmm
        have he3 : stEnd.modIs3? = some true := he.mod ▸ hmm.1
        simp [he3, ← he.modNt]
      | mem _ =>
        rw [hpm] at hmm; simp only [Bool.and_eq_true, beq_iff_eq] at hmm
        have he3 : stEnd.modIs3? = some false := he.mod ▸ hmm.1
        simp [he3, ← he.modNt]
  have himmEq : stEnd.immShape = .none → encodeImm p.imm = [] := by
    intro hnone
    have himmD : d.key.immShape = .none := he.imm.trans hnone
    have hi := hmatch_immOk hmatch
    rw [himmD] at hi
    cases h1 : isOne <;> cases hr : isRel <;> cases hp : p.imm <;>
      rw [h1, hr, hp] at hi <;> dsimp only [encodeImm] at hi ⊢ <;> first | rfl | (simp at hi; done)
  have hmnt : stEnd.seenModrmNt = true → stEnd.modIs3?.isSome = true := by
    intro hnt; cases hmm : stEnd.modIs3? <;> simp [hmm, ← he.modNt] at hnt ⊢
  have hpreLen : (scanPreBytes p stEnd).length = (encodePacket p).length := by
    have hsb : stEnd.srmBase?.isSome = false → srmBytes p = [] := by
      intro hf; cases hsr : p.srm?
      · dsimp only [srmBytes]; rw [hsr]
      · rw [hsr, Option.map_some] at hsrmEq; simp [← hsrmEq] at hf
    have hmb : stEnd.modIs3?.isSome = false → modrmHeadBytes p = [] := by
      intro hf; cases hpm : p.modrm?
      · dsimp only [modrmHeadBytes]; rw [hpm]
      · rw [hpm] at hmodEq; simp [hf] at hmodEq
    have htb : stEnd.seenModrmNt = false → modrmTailBytes p = [] := by
      intro hf; cases hpm : p.modrm?
      · dsimp only [modrmTailBytes]; rw [hpm]
      · next pr => rcases pr with ⟨_, rm⟩; cases rm with
        | reg _ => dsimp only [modrmTailBytes]; rw [hpm]; rfl
        | mem _ => exfalso; have h2 := hmodEq.2.mpr ⟨_, _, hpm⟩; simp [h2] at hf
    have henc := scanPre_append_rem p stEnd [] (by simpa using hOpc) (fun _ => rfl)
      (fun hf _ => hsb hf) (fun hf _ => hmb hf) (fun hf _ => htb hf) hmnt
    have hrem : scanRemBytes p stEnd = [] := by
      unfold scanRemBytes
      have hd : p.opcodes.drop stEnd.opcodes.length = [] := by rw [hOpc]; exact List.drop_length
      cases hs1 : stEnd.srmBase?.isSome <;> cases hm1 : stEnd.modIs3?.isSome <;>
        cases hn1 : stEnd.seenModrmNt <;> cases hi1 : (stEnd.immShape != .none)
      all_goals
        simp only [hd, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
          Bool.or_true, List.append_nil, List.nil_append]
        try rw [hsb hs1]
        try rw [hmb hm1]
        try rw [htb hn1]
        try rw [himmEq (by simpa using hi1)]
        try simp
    rw [hrem, List.append_nil] at henc; rw [henc]
  have hclrEq : (stEnd.seenImmune66 || stEnd.seenRefining66) =
      (d.key.iclass == "ADCX" || d.key.iclass == "ADOX" ||
        (rolesHasVec d.roles && isRefining66Iclass d.key.iclass)) := by
    rw [he.imm66, he.ref66, Bool.or_assoc]
  refine ⟨by dsimp only [matchPatToks]; rw [hpreLen]; simp, ?_⟩
  refine ⟨hclrEq ▸ hEnv.1, fun hdf ho => hEnv.2.1 (by simpa [← he.df, ← he.f64] using hdf) ho,
    ?_, ?_, ?_, ?_⟩
  · cases hsr : p.srm? <;> try trivial
    have h3 := hEnv.2.2.1
    cases hs : stEnd.srmBase?
    · rw [hsr] at hsrmEq; simp [hs] at hsrmEq
    · rw [hsr, hs] at h3; exact h3
  · cases hpm : p.modrm? <;> try trivial
    have h4 := hEnv.2.2.2.1
    cases hmi : stEnd.modIs3?
    · rw [hpm] at hmodEq; simp [hmi] at hmodEq
    · rw [hpm, hmi] at h4; exact h4
  · cases hpm : p.modrm? with
    | none => trivial
    | some pr => rcases pr with ⟨_, rm⟩; cases rm with
      | reg _ => trivial
      | mem a =>
        have h5 := hEnv.2.2.2.2.2.1
        have hnt : stEnd.seenModrmNt = true := hmodEq.2.mpr ⟨_, _, hpm⟩
        rw [hpm, hnt] at h5
        have hdsEq :
            (if env.get "VEXVALID" == 2 then (stEnd.evexEsize * stEnd.evexNelem) / 8 else 1) =
            (if rolesUseZmm d.roles then descExpectedDispScale d.key.iclass else 1) := by
          have hso := hmatch_spineOk hmatch
          have hspInv := hEnv.1.2.2.2.2.2.2
          have hmF : (stEnd.modIs3? == some false) = true := by rw [he.modNt, hnt]
          cases hsp0 : p.spine with
          | legacy _ _ _ =>
            rw [hsp0] at hso hspInv; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hso
            rw [hspInv.1, hso.1.1.1.1.1.1.2]; rfl
          | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
            rw [hsp0] at hso hspInv; simp only [Bool.and_eq_true] at hso
            have hvx : d.key.isVex = true := hso.1.1.1.1.1.1.1
            have hdisj := he.disj
            have hnz : rolesUseZmm d.roles = false := by
              cases h : rolesUseZmm d.roles <;> simp [hvx, h] at hdisj ⊢
            rw [hspInv.1, hnz]; rfl
          | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            rw [hsp0] at hso hspInv; simp only [Bool.and_eq_true] at hso
            have hz : rolesUseZmm d.roles = true := hso.1.1.1.1.1.1.1.1.1.1.1.1.2
            have hsc := he.scale
            rw [hz, hmF] at hsc; simp only [Bool.and_self, ↓reduceIte, beq_iff_eq] at hsc
            rw [hspInv.1, hz]; exact hsc
        rw [hdsEq] at h5; exact h5
  · by_cases hi : stEnd.immShape = .none
    · have hzero := himmEq hi
      have himmOk := hmatch_immOk hmatch
      rw [he.imm, hi] at himmOk
      by_cases h1 : isOne = true
      · rw [h1] at himmOk; dsimp only at himmOk; simp at himmOk
      · have h1b : isOne = false := Bool.eq_false_iff.mpr h1
        by_cases hr : isRel = true
        · dsimp only [ImmEnvAt]
          rw [h1b, ite_eq_right Bool.false_ne_true, hr, ite_eq_left rfl]
          cases hp : p.imm <;> rw [hp] at hzero <;> dsimp only [encodeImm] at hzero ⊢ <;>
            first | trivial | (simp at hzero; done)
        · have hrb : isRel = false := Bool.eq_false_iff.mpr hr
          dsimp only [ImmEnvAt]
          rw [h1b, ite_eq_right Bool.false_ne_true, hrb, ite_eq_right Bool.false_ne_true]
          cases hp : p.imm <;> rw [hp] at hzero <;> dsimp only [encodeImm] at hzero ⊢ <;>
            first | trivial | (simp at hzero; done)
    · exact hEnv.2.2.2.2.2.2.1 (by simp [hi])

private theorem stepPatTok_bits {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {bs : List XedBitVal} {rest : List XedPatTok}
    {tail : List UInt8}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hs : scanPatToks st (.bits bs :: rest) = some stEnd)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ rest' st' env', rest'.length < (.bits bs :: rest).length ∧
      !((st'.seenRep0 || st'.reqNotF3) && st'.reqF3) = true ∧
      (st'.seenModrmNt = true → st'.modIs3?.isSome = true) ∧
      scanPatToks st' rest' = some stEnd ∧ ScanMono st' stEnd ∧
      EnvAt p d isOne isRel st' env' ∧
      (∀ env₂, matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) rest' env'
          (scanPreBytes p st').length [] = some (env₂, (encodePacket p).length) →
        matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) (.bits bs :: rest) env
          (scanPreBytes p st).length [] = some (env₂, (encodePacket p).length)) := by
  rcases scanPatToks_bits_elim hs with
    ⟨b, hb, hok, hs'⟩ | ⟨hi, rest2, _, h5s, hrest, hok, hs'⟩ | ⟨hi, rest2, _, h5s, hrest, hok, hs'⟩
  · simp only [Bool.not_eq_true', Bool.or_eq_true] at hok
    have hokF : st.srmBase?.isSome = false ∧ st.modIs3?.isSome = false ∧
        (st.immShape != .none) = false ∧ st.seenModrmNt = false := by
      cases a1 : st.srmBase?.isSome <;> cases a2 : st.modIs3?.isSome <;>
        cases a3 : (st.immShape != .none) <;> cases a4 : st.seenModrmNt <;> simp_all
    let st1 := { st with opcodes := st.opcodes ++ [b] }
    have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb)
      (by simpa [st1] using hmnt) hs'
    have hOpcEnd : p.opcodes = st.opcodes ++ b :: (stEnd.opcodes.drop st1.opcodes.length) := by
      have hpo := hmatch_opcodes hmatch
      rcases hmono1.opPrefix with ⟨ex1, hex1⟩
      rw [hpo, he.opc, hex1]; simp [st1, List.append_assoc]
    have hpreEq : encodePacket p ++ tail =
        scanPreBytes p st ++ b ::
          ((stEnd.opcodes.drop st1.opcodes.length ++ srmBytes p ++ modrmHeadBytes p ++
            modrmTailBytes p ++ encodeImm p.imm) ++ tail) := by
      have henc := scanPre_append_rem p st (b :: stEnd.opcodes.drop st1.opcodes.length)
        hOpcEnd (fun hbad => by exfalso; simp [hokF] at hbad)
        (fun _ h => by exfalso; simp [hokF] at h) (fun _ h => by exfalso; simp [hokF] at h)
        (fun _ h => by exfalso; simp [hokF] at h) hmnt
      rw [← henc]
      have hrem : scanRemBytes p st =
          b :: (stEnd.opcodes.drop st1.opcodes.length ++ srmBytes p ++ modrmHeadBytes p ++
            modrmTailBytes p ++ encodeImm p.imm) := by
        unfold scanRemBytes
        rw [hokF.1, hokF.2.1, hokF.2.2.1, hokF.2.2.2, hOpcEnd]
        simp [List.append_assoc]
      rw [hrem]; simp [List.append_assoc]
    have hstep : matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) [.bits bs] env
        (scanPreBytes p st).length [] = some (env, (scanPreBytes p st1).length) := by
      have hlen1 : (scanPreBytes p st1).length = (scanPreBytes p st).length + 1 := by
        dsimp only [scanPreBytes, st1]
        simp [hokF.1, hokF.2.1, hokF.2.2.1, hokF.2.2.2,
          List.length_append, Nat.add_assoc]
      rw [hpreEq, hlen1]
      exact matchPatToks_byte_single (scanPreBytes p st) b _ env hb
    refine ⟨rest, st1, env, by simp, by simpa [st1] using hnb, by simpa [st1] using hmnt,
      hs', hmono1, by dsimp only [st1, EnvAt]; exact hEnv, fun env₂ hm => ?_⟩
    rw [show (XedPatTok.bits bs :: rest) = [.bits bs] ++ rest from rfl,
      matchPatToks_append _ [.bits bs] rest env (scanPreBytes p st).length [] hstep]
    exact hm
  · subst hrest
    simp only [Bool.not_eq_true', Bool.or_eq_true] at hok
    have hokF : st.srmBase?.isSome = false ∧ st.modIs3?.isSome = false ∧
        (st.immShape != .none) = false := by
      cases a1 : st.srmBase?.isSome <;> cases a2 : st.modIs3?.isSome <;>
        cases a3 : (st.immShape != .none) <;> simp_all
    have hntF : st.seenModrmNt = false := by
      by_cases hnt : st.seenModrmNt = true
      · exact absurd (hmnt hnt) (by simp [hokF.2.1])
      · exact Bool.eq_false_iff.mpr hnt
    let base := UInt8.ofNat (hi * 8)
    let st1 := { st with srmBase? := some base }
    have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb)
      (by simpa [st1] using hmnt) hs'
    have hOpcEq : p.opcodes = st.opcodes := by
      rw [hmatch_opcodes hmatch, he.opc]; exact hmono1.opFrozen (by simp [st1])
    have hsrmEnd : d.key.srmBase? = some base := he.srm.trans (hmono1.srmEq (by simp [st1]))
    have hpSrm : ∃ r, p.srm? = some (base, r) := by
      have hps := hmatch_srm hmatch
      rw [hsrmEnd] at hps
      cases hs0 : p.srm? with
      | none => rw [hs0] at hps; cases hps
      | some sr => rcases sr with ⟨b0, r⟩; rw [hs0] at hps; simp at hps; subst hps; exact ⟨r, rfl⟩
    rcases hpSrm with ⟨r, hr⟩
    have hbaseEq : base.toNat = hi * 8 :=
      toNat_ofNat_lt_256 (by have := (bits5ToNat?_spec h5s).2.1; omega)
    have hpreEq : encodePacket p ++ tail =
        scanPreBytes p st ++ (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) ::
          ((modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm) ++ tail) := by
      have henc := scanPre_append_rem p st [] (by simpa using hOpcEq)
        (fun _ => rfl) (fun _ h => by exfalso; simp [hokF, hntF] at h)
        (fun _ h => by exfalso; simp [hokF, hntF] at h)
        (fun _ h => by exfalso; simp [hokF] at h)
        (fun h => by simp [h] at hntF)
      rw [← henc]
      have hrem : scanRemBytes p st =
          (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) ::
            (modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm) := by
        unfold scanRemBytes
        rw [hokF.1, hokF.2.1, hokF.2.2, hntF, hOpcEq]
        dsimp only [srmBytes]; rw [hr]; simp [List.drop_length, List.append_assoc]
      rw [hrem]; simp [List.append_assoc]
    let env1 := env.set "SRM" (regLo3 r).toNat
    have hstep : matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray)
        [.bits bs, .capture "SRM" [.wild, .wild, .wild]] env (scanPreBytes p st).length [] =
        some (env1, (scanPreBytes p st1).length) := by
      have hlen1 : (scanPreBytes p st1).length = (scanPreBytes p st).length + 1 := by
        dsimp only [scanPreBytes, st1, srmBytes]; rw [hr]
        simp [hokF.1, hokF.2.1, hokF.2.2, hntF,
          List.length_append, Nat.add_assoc]
      rw [hpreEq, hlen1]
      exact matchPatToks_srm_pair (scanPreBytes p st) base r _ env h5s hbaseEq
    have hEnv1 : EnvAt p d isOne isRel st1 env1 := by
      have hmodN : st.modIs3? = none := by cases hm0 : st.modIs3? <;> simp [hm0] at hokF ⊢
      refine ⟨spineEnvInv_set hEnv.1 (by decide) (fun _ => by decide) _,
        fun hdf ho => by
          rw [FieldEnv.get_set_ne _ (by decide)]
          rw [FieldEnv.get_set_ne _ (by decide)] at ho; exact hEnv.2.1 hdf ho,
        by simp [st1, hr, env1, FieldEnv.get_set_eq],
        by cases hm0 : p.modrm? <;> simp [st1, hmodN],
        fun hnt hnr => by
          rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
          exact hEnv.2.2.2.2.1 hnt hnr,
        by simp [st1, hntF],
        fun himm => by simp [st1, hokF.2.2] at himm,
        by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
           exact hEnv.2.2.2.2.2.2.2⟩
    refine ⟨rest2, st1, env1, by simp; omega, by simpa [st1] using hnb,
      by simpa [st1] using hmnt, hs', hmono1, hEnv1, fun env₂ hm => ?_⟩
    rw [show (XedPatTok.bits bs :: .capture "SRM" [.wild, .wild, .wild] :: rest2) =
        [.bits bs, .capture "SRM" [.wild, .wild, .wild]] ++ rest2 from rfl,
      matchPatToks_append _ _ rest2 env (scanPreBytes p st).length [] hstep]
    exact hm
  · subst hrest
    simp only [Bool.not_eq_true', Bool.or_eq_true] at hok
    have hokF : st.srmBase?.isSome = false ∧ st.modIs3?.isSome = false ∧
        (st.immShape != .none) = false ∧ st.seenModrmNt = false := by
      cases a1 : st.srmBase?.isSome <;> cases a2 : st.modIs3?.isSome <;>
        cases a3 : (st.immShape != .none) <;> cases a4 : st.seenModrmNt <;> simp_all
    let b := UInt8.ofNat (hi * 8)
    let st1 := { st with opcodes := st.opcodes ++ [b] }
    have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb)
      (by simpa [st1] using hmnt) hs'
    have hOpcEnd : p.opcodes = st.opcodes ++ b :: (stEnd.opcodes.drop st1.opcodes.length) := by
      have hpo := hmatch_opcodes hmatch
      rcases hmono1.opPrefix with ⟨ex1, hex1⟩
      rw [hpo, he.opc, hex1]; simp [st1, List.append_assoc]
    have hpreEq : encodePacket p ++ tail =
        scanPreBytes p st ++ b ::
          ((stEnd.opcodes.drop st1.opcodes.length ++ srmBytes p ++ modrmHeadBytes p ++
            modrmTailBytes p ++ encodeImm p.imm) ++ tail) := by
      have henc := scanPre_append_rem p st (b :: stEnd.opcodes.drop st1.opcodes.length)
        hOpcEnd (fun hbad => by exfalso; simp [hokF] at hbad)
        (fun _ h => by exfalso; simp [hokF] at h) (fun _ h => by exfalso; simp [hokF] at h)
        (fun _ h => by exfalso; simp [hokF] at h) hmnt
      rw [← henc]
      have hrem : scanRemBytes p st =
          b :: (stEnd.opcodes.drop st1.opcodes.length ++ srmBytes p ++ modrmHeadBytes p ++
            modrmTailBytes p ++ encodeImm p.imm) := by
        unfold scanRemBytes
        rw [hokF.1, hokF.2.1, hokF.2.2.1, hokF.2.2.2, hOpcEnd]
        simp [List.append_assoc]
      rw [hrem]; simp [List.append_assoc]
    let env1 := env.set "SRM" 0
    have hstep : matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray)
        [.bits bs, .capture "SRM" [.b0, .b0, .b0], .guard "SRM" .eq 0] env
          (scanPreBytes p st).length [] =
        some (env1, (scanPreBytes p st1).length) := by
      have hlen1 : (scanPreBytes p st1).length = (scanPreBytes p st).length + 1 := by
        dsimp only [scanPreBytes, st1]
        simp [hokF.1, hokF.2.1, hokF.2.2.1, hokF.2.2.2,
          List.length_append, Nat.add_assoc]
      rw [hpreEq, hlen1]
      exact matchPatToks_srm0_pair (scanPreBytes p st) hi _ env h5s
    have hEnv1 : EnvAt p d isOne isRel st1 env1 := by
      have hsrmN : st.srmBase? = none := by cases hs0 : st.srmBase? <;> simp [hs0] at hokF ⊢
      have hmodN : st.modIs3? = none := by cases hm0 : st.modIs3? <;> simp [hm0] at hokF ⊢
      refine ⟨spineEnvInv_set hEnv.1 (by decide) (fun _ => by decide) _,
        fun hdf ho => by
          rw [FieldEnv.get_set_ne _ (by decide)]
          rw [FieldEnv.get_set_ne _ (by decide)] at ho; exact hEnv.2.1 hdf ho,
        by cases hs0 : p.srm? <;> simp [st1, hsrmN],
        by cases hm0 : p.modrm? <;> simp [st1, hmodN],
        fun hnt hnr => by
          rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
          exact hEnv.2.2.2.2.1 hnt hnr,
        by simp [st1, hokF.2.2.2],
        fun himm => by simp [st1, hokF.2.2.1] at himm,
        by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
           exact hEnv.2.2.2.2.2.2.2⟩
    refine ⟨rest2, st1, env1, by simp; omega, by simpa [st1] using hnb,
      by simpa [st1] using hmnt, hs', hmono1, hEnv1, fun env₂ hm => ?_⟩
    rw [show (XedPatTok.bits bs :: .capture "SRM" [.b0, .b0, .b0] ::
          .guard "SRM" .eq 0 :: rest2) =
        [.bits bs, .capture "SRM" [.b0, .b0, .b0], .guard "SRM" .eq 0] ++ rest2 from rfl,
      matchPatToks_append _ _ rest2 env (scanPreBytes p st).length [] hstep]
    exact hm

private theorem matchPatToks_insert_guards (bytes : ByteArray)
    (gs rest : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
    (hgs : ∀ g ∈ gs, ∃ f op v, g = .guard f op v ∧ evalGuard env f op v = true) :
    matchPatToks bytes (gs ++ rest) env off buf = matchPatToks bytes rest env off buf := by
  induction gs with
  | nil => rfl
  | cons g tl ih =>
    rcases hgs g (List.mem_cons_self ..) with ⟨f, op, v, rfl, hev⟩
    dsimp only [List.cons_append, matchPatToks]
    rw [hev, ite_eq_left rfl]
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))

private theorem matchPatToks_modrm_seq_mid (bytes : ByteArray) (modPat rp : List XedBitVal)
    (gop : XedGuardOp) (mid : List XedPatTok) (env : FieldEnv) (off : Nat)
    (hgs : ∀ g ∈ mid, ∃ f op v, g = .guard f op v ∧
      ∀ m, evalGuard (env.set "MOD" m) f op v = true) :
    matchPatToks bytes
      (.capture "MOD" modPat :: .guard "MOD" gop 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) env off [] =
    matchPatToks bytes
      [.capture "MOD" modPat, .guard "MOD" gop 3, .capture "REG" rp,
       .capture "RM" [.wild, .wild, .wild]] env off [] := by
  simp only [List.cons_append]
  unfold matchPatToks
  dsimp only
  cases takeBits bytes off [] modPat.length with
  | none => rfl
  | some r =>
    rcases r with ⟨bits, off', buf'⟩
    dsimp only
    cases matchBitVals modPat bits with
    | none => rfl
    | some m =>
      unfold matchPatToks
      dsimp only
      cases evalGuard (env.set "MOD" m) "MOD" gop 3
      · rfl
      · simp only [↓reduceIte]
        exact matchPatToks_insert_guards bytes mid _ (env.set "MOD" m) off' buf'
          (fun g hg => let ⟨f, op, v, heq, hev⟩ := hgs g hg; ⟨f, op, v, heq, hev m⟩)

private theorem stepPatTok_capture_core {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {mid : List XedPatTok} {rp : List XedBitVal}
    {rest2 : List XedPatTok} {rf : Option Nat} {tail : List UInt8}
    (is3 : Bool) (modPat : List XedBitVal) (gop : XedGuardOp)
    (reg3 : BitVec 3) (rm : Rm)
    (hmod1 : match rm with
      | .reg _ => modPat = [.b1, .b1] ∧ gop = .eq ∧ 3 = 3
      | .mem _ => modPat = [.wild, .wild] ∧ gop = .neq ∧ 3 = 3)
    (hgs : ∀ g ∈ mid, ∃ f op v, g = .guard f op v ∧
      ∀ m, evalGuard (env.set "MOD" m) f op v = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hok : !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true)
    (hntF : st.seenModrmNt = false)
    (hrp : parseRegPat? rp = some rf)
    (hs' : scanPatToks { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some is3, regFixed? := rf } rest2 = some stEnd)
    (hpm : p.modrm? = some (reg3, rm)) (hrf : rf.all (· == reg3.toNat) = true)
    (hEnv : EnvAt p d isOne isRel st env) :
    let st1 := { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some is3, regFixed? := rf }
    let env1 := ((env.set "MOD" (rmModVal rm)).set "REG" reg3.toNat).set "RM" (rmRmVal rm)
    !((st1.seenRep0 || st1.reqNotF3) && st1.reqF3) = true ∧
    (st1.seenModrmNt = true → st1.modIs3?.isSome = true) ∧
    ScanMono st1 stEnd ∧ EnvAt p d isOne isRel st1 env1 ∧
    matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray)
      (.capture "MOD" modPat :: .guard "MOD" gop 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) env (scanPreBytes p st).length [] =
      some (env1, (scanPreBytes p st1).length) := by
  intro st1 env1
  simp only [Bool.not_eq_true', Bool.or_eq_true] at hok
  have hokF : st.modIs3?.isSome = false ∧ st.srmBase?.isSome = false ∧
      (st.immShape != .none) = false := by
    cases a1 : st.modIs3?.isSome <;> cases a2 : st.srmBase?.isSome <;>
      cases a3 : (st.immShape != .none) <;> simp_all
  have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb) (by simp [st1]) hs'
  have hOpcEq : p.opcodes = st.opcodes := by
    rw [hmatch_opcodes hmatch, he.opc]; exact hmono1.opFrozen (by simp [st1])
  have hsrmNone : p.srm? = none := by
    have hps := hmatch_srm hmatch
    have hs0N : st.srmBase? = none := by cases hs0 : st.srmBase? <;> simp [hs0] at hokF ⊢
    have hse : stEnd.srmBase? = none := (hmono1.srmFrozen (by simp [st1])).trans hs0N
    rw [he.srm, hse] at hps; cases hs0 : p.srm? <;> simp [hs0] at hps ⊢
  have hpreEq : encodePacket p ++ tail =
      scanPreBytes p st ++
        rmModRMByte reg3 rm :: ((modrmTailBytes p ++ encodeImm p.imm) ++ tail) := by
    have henc := scanPre_append_rem p st [] (by simpa using hOpcEq) (fun _ => rfl)
      (fun _ _ => by dsimp only [srmBytes]; rw [hsrmNone])
      (fun _ h => by exfalso; simp [hokF, hntF] at h)
      (fun _ h => by exfalso; simp [hokF] at h) (fun h => by simp [h] at hntF)
    rw [← henc]
    have hrem :
        scanRemBytes p st = rmModRMByte reg3 rm :: (modrmTailBytes p ++ encodeImm p.imm) := by
      unfold scanRemBytes; rw [hokF.1, hokF.2.1, hokF.2.2, hntF, hOpcEq]
      dsimp only [srmBytes, modrmHeadBytes]; rw [hsrmNone, hpm]; simp [List.drop_length]
    rw [hrem]; simp [List.append_assoc]
  have hstep : matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray)
      (.capture "MOD" modPat :: .guard "MOD" gop 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) env (scanPreBytes p st).length [] =
      some (env1, (scanPreBytes p st1).length) := by
    rw [matchPatToks_modrm_seq_mid _ modPat rp gop mid env _ hgs]
    have hlen1 : (scanPreBytes p st1).length = (scanPreBytes p st).length + 1 := by
      dsimp only [scanPreBytes, st1, modrmHeadBytes]; rw [hpm]
      simp [hokF.1, hokF.2.1, hokF.2.2, hntF,
        List.length_append, Nat.add_assoc]
    rw [hpreEq, hlen1]
    exact matchPatToks_modrm_seq (scanPreBytes p st) reg3 rm _ env modPat rp gop 3 rf hmod1 hrp hrf
  have hEnv1 : EnvAt p d isOne isRel st1 env1 := by
    refine ⟨spineEnvInv_set (spineEnvInv_set (spineEnvInv_set hEnv.1 (by decide)
          (fun _ => by decide) _) (by decide) (fun _ => by decide) _)
        (by decide) (fun _ => by decide) _,
      fun hdf ho => by
        dsimp only [env1] at ho ⊢
        rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
          FieldEnv.get_set_ne _ (by decide)] at ho ⊢
        exact hEnv.2.1 hdf ho,
      by simp [hsrmNone],
      by simp [st1, hpm, env1, FieldEnv.get_set_eq, FieldEnv.get_set_ne],
      fun _ hnr => by
        dsimp only [env1]
        rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
          FieldEnv.get_set_ne _ (by decide)]
        rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
          FieldEnv.get_set_ne _ (by decide)]
        exact hEnv.2.2.2.2.1 (by simp [hntF]) hnr,
      by simp [st1, hntF], fun himm => by simp [st1, hokF.2.2] at himm,
      by dsimp only [env1, st1]
         rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
           FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
           FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
         exact hEnv.2.2.2.2.2.2.2⟩
  exact ⟨by simpa [st1] using hnb, by simp [st1], hmono1, hEnv1, hstep⟩

private theorem evex_bcrc_ubit_of_zmm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {imm66 : Bool}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hdisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (hsp : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env imm66)
    (hz : rolesUseZmm d.roles = true) :
    env.get "BCRC" = 0 ∧ env.get "UBIT" = 1 ∧ env.get "VL" = 2 := by
  have hso := hmatch_spineOk hmatch
  rcases hsp with ⟨_, _, _, _, _, _, hspin⟩
  cases hsp0 : p.spine with
  | legacy _ _ _ =>
    rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso; rw [hz] at hso; simp at hso
  | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
    rw [hsp0] at hso; simp only [Bool.and_eq_true] at hso
    have hvx : d.key.isVex = true := hso.1.1.1.1.1.1.1
    rw [hvx, hz] at hdisj; cases hdisj
  | evex _ _ _ _ _ _ _ _ _ _ vl bcrc _ =>
    rw [hsp0] at hso hspin
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hso
    have hvl2 : vl = 2#2 := hso.1.1.2
    have hbc0 : bcrc = false := hso.1.2
    rcases hspin with ⟨_, _, ⟨hvl, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, hub, _, hbc, _⟩
    rw [hbc, hbc0, hub, hvl, hvl2]; exact ⟨rfl, rfl, rfl⟩

private theorem stepPatTok_capture {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {fld : String} {bs : List XedBitVal}
    {rest : List XedPatTok} {tail : List UInt8}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hs : scanPatToks st (.capture fld bs :: rest) = some stEnd)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ rest' st' env', rest'.length < (.capture fld bs :: rest).length ∧
      !((st'.seenRep0 || st'.reqNotF3) && st'.reqF3) = true ∧
      (st'.seenModrmNt = true → st'.modIs3?.isSome = true) ∧
      scanPatToks st' rest' = some stEnd ∧ ScanMono st' stEnd ∧
      EnvAt p d isOne isRel st' env' ∧
      (∀ env₂, matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) rest' env'
          (scanPreBytes p st').length [] = some (env₂, (encodePacket p).length) →
        matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) (.capture fld bs :: rest) env
          (scanPreBytes p st).length [] = some (env₂, (encodePacket p).length)) := by
  rcases scanPatToks_capture_elim hs with
    ⟨mid, rp, rest2, rf, hmid, hfl, hbs, hrest, hok, hrp, hs'⟩ |
    ⟨mid, rp, rest2, rf, hmid, hfl, hbs, hrest, hok, hrp, hs'⟩
  all_goals
    subst hfl; subst hbs; subst hrest
    have hmodF : st.modIs3?.isSome = false := by
      simp only [Bool.not_eq_true', Bool.or_eq_true] at hok
      cases a1 : st.modIs3?.isSome <;> simp_all
    have hntF : st.seenModrmNt = false := by
      by_cases hnt : st.seenModrmNt = true
      · exact absurd (hmnt hnt) (by simp [hmodF])
      · exact Bool.eq_false_iff.mpr hnt
  · let st1 := { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some true, regFixed? := rf }
    have hmono0 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb) (by simp [st1]) hs'
    have hmodEnd : d.key.modIs3? = some true ∧ d.key.regFixed? = rf := by
      have hm := hmono0.modEq (by simp [st1]); exact ⟨he.mod.trans hm.1, he.reg.trans hm.2⟩
    have hgs : ∀ g ∈ mid, ∃ f op v, g = .guard f op v ∧
        ∀ m, evalGuard (env.set "MOD" m) f op v = true := by
      rcases hmid with rfl | rfl
      · intro g hg; cases hg
      · have hz : rolesUseZmm d.roles = true := he.evex ▸ hmono0.evex (by simp [st1])
        have ⟨hbc, hub, _⟩ := evex_bcrc_ubit_of_zmm hmatch he.disj hEnv.1 hz
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨"BCRC", .eq, 0, rfl, fun m => by
            dsimp only [evalGuard]; rw [FieldEnv.get_set_ne _ (by decide), hbc]; rfl⟩
        · exact ⟨"UBIT", .eq, 1, rfl, fun m => by
            dsimp only [evalGuard]; rw [FieldEnv.get_set_ne _ (by decide), hub]; rfl⟩
    have hpMod : ∃ reg3 r, p.modrm? = some (reg3, .reg r) ∧ rf.all (· == reg3.toNat) = true := by
      have hm := hmatch_modOk hmatch
      cases hpm : p.modrm? with
      | none => rw [hpm] at hm; simp [hmodEnd.1] at hm
      | some pr => rcases pr with ⟨reg3, rm⟩; cases rm with
        | reg r =>
          rw [hpm] at hm; simp only [Bool.and_eq_true] at hm; exact ⟨reg3, r, rfl, hmodEnd.2 ▸ hm.2⟩
        | mem _ => rw [hpm] at hm; simp [hmodEnd.1] at hm
    rcases hpMod with ⟨reg3, r, hpm, hrf⟩
    obtain ⟨hnb1, hmnt1, hmono1, hEnv1, hstep⟩ := stepPatTok_capture_core true [.b1, .b1] .eq reg3
      (.reg r) ⟨rfl, rfl, rfl⟩ hgs hmatch he hnb hok hntF hrp hs' hpm hrf hEnv
    refine ⟨rest2, st1, _, by simp; omega, hnb1, hmnt1, hs', hmono1, hEnv1, fun env₂ hm => ?_⟩
    have hap := matchPatToks_append (ByteArray.mk (encodePacket p ++ tail).toArray)
      (.capture "MOD" [.b1, .b1] :: .guard "MOD" .eq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) rest2 env
      (scanPreBytes p st).length [] hstep
    simpa [List.cons_append, List.append_assoc] using hap.trans hm
  · let st1 := { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some false, regFixed? := rf }
    have hmono0 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb) (by simp [st1]) hs'
    have hmodEnd : d.key.modIs3? = some false ∧ d.key.regFixed? = rf := by
      have hm := hmono0.modEq (by simp [st1]); exact ⟨he.mod.trans hm.1, he.reg.trans hm.2⟩
    have hgs : ∀ g ∈ mid, ∃ f op v, g = .guard f op v ∧
        ∀ m, evalGuard (env.set "MOD" m) f op v = true := by
      rcases hmid with rfl | rfl
      · intro g hg; cases hg
      · have hz : rolesUseZmm d.roles = true := he.evex ▸ hmono0.evex (by simp [st1])
        have ⟨_, hub, _⟩ := evex_bcrc_ubit_of_zmm hmatch he.disj hEnv.1 hz
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg
        exact ⟨"UBIT", .eq, 1, rfl, fun m => by
          dsimp only [evalGuard]; rw [FieldEnv.get_set_ne _ (by decide), hub]; rfl⟩
    have hpMod : ∃ reg3 a, p.modrm? = some (reg3, .mem a) ∧ rf.all (· == reg3.toNat) = true := by
      have hm := hmatch_modOk hmatch
      cases hpm : p.modrm? with
      | none => rw [hpm] at hm; simp [hmodEnd.1] at hm
      | some pr => rcases pr with ⟨reg3, rm⟩; cases rm with
        | reg _ => rw [hpm] at hm; simp [hmodEnd.1] at hm
        | mem a =>
          rw [hpm] at hm; simp only [Bool.and_eq_true] at hm; exact ⟨reg3, a, rfl, hmodEnd.2 ▸ hm.2⟩
    rcases hpMod with ⟨reg3, a, hpm, hrf⟩
    obtain ⟨hnb1, hmnt1, hmono1, hEnv1, hstep⟩ :=
      stepPatTok_capture_core false [.wild, .wild] .neq reg3
      (.mem a) ⟨rfl, rfl, rfl⟩ hgs hmatch he hnb hok hntF hrp hs' hpm hrf hEnv
    refine ⟨rest2, st1, _, by simp; omega, hnb1, hmnt1, hs', hmono1, hEnv1, fun env₂ hm => ?_⟩
    have hap := matchPatToks_append (ByteArray.mk (encodePacket p ++ tail).toArray)
      (.capture "MOD" [.wild, .wild] :: .guard "MOD" .neq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) rest2 env
      (scanPreBytes p st).length [] hstep
    simpa [List.cons_append, List.append_assoc] using hap.trans hm

private theorem stepPatTok_modrm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {rest : List XedPatTok} {tail : List UInt8}
    (hval : validPacket p = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hnBoth : isOne = true → isRel = false)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hs : (if (st.modIs3? != some false || st.seenModrmNt || st.immShape != .none) = true then none
      else scanPatToks { st with seenModrmNt := true } rest) = some stEnd)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ st' env',
      !((st'.seenRep0 || st'.reqNotF3) && st'.reqF3) = true ∧
      (st'.seenModrmNt = true → st'.modIs3?.isSome = true) ∧
      scanPatToks st' rest = some stEnd ∧ ScanMono st' stEnd ∧
      EnvAt p d isOne isRel st' env' ∧
      evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray) (scanPreBytes p st).length
        env "MODRM" =
        some (env', (scanPreBytes p st').length) := by
  by_cases hok : (st.modIs3? != some false || st.seenModrmNt || st.immShape != .none) = true
  · rw [ite_eq_left hok] at hs; cases hs
  · rw [ite_eq_right hok] at hs
    simp only [Bool.or_eq_true, not_or] at hok
    have hmodF : st.modIs3? = some false := by
      cases hm : st.modIs3? <;> simp [hm] at hok ⊢
      next b => cases b <;> simp at hok ⊢
    have hntF : st.seenModrmNt = false := by cases h : st.seenModrmNt <;> simp [h] at hok ⊢
    have himmF : st.immShape = .none := by cases h : st.immShape <;> simp [h] at hok ⊢
    let st1 := { st with seenModrmNt := true }
    have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb) (by simp [st1, hmodF]) hs
    have hOpcEq : p.opcodes = st.opcodes := by
      rw [hmatch_opcodes hmatch, he.opc]; exact hmono1.opFrozen (by simp [st1])
    have hmodEnd : d.key.modIs3? = some false :=
      he.mod.trans ((hmono1.modEq (by simp [st1, hmodF])).1.trans hmodF)
    have hpMod : ∃ reg3 a, p.modrm? = some (reg3, .mem a) ∧ validMemAddr a = true := by
      have hm := hmatch_modOk hmatch
      have hv := hval
      dsimp only [validPacket] at hv; simp only [Bool.and_eq_true] at hv
      have hvm := hv.1.2
      cases hpm : p.modrm? with
      | none => rw [hpm] at hm; simp [hmodEnd] at hm
      | some pr => rcases pr with ⟨reg3, rm⟩; cases rm with
        | reg _ => rw [hpm] at hm; simp [hmodEnd] at hm
        | mem a => rw [hpm] at hvm; dsimp only [validRm] at hvm; exact ⟨reg3, a, rfl, hvm⟩
    rcases hpMod with ⟨reg3, a, hpm, hvalA⟩
    have hnr : isRel = false := by
      cases hr : isRel
      · rfl
      · cases h1 : isOne
        · have hi := hmatch_immOk hmatch
          rw [h1, hr, hpm] at hi; dsimp only at hi; simp at hi
        · exact absurd (hnBoth h1) (by simp [hr])
    let pre0 := encodeSpine p.spine ++ st.opcodes ++ (if st.srmBase?.isSome then srmBytes p else [])
    have hpreEq0 : scanPreBytes p st = pre0 ++ [rmModRMByte reg3 (.mem a)] := by
      dsimp only [scanPreBytes, pre0, modrmHeadBytes]; rw [hpm]
      simp [hmodF, hntF, himmF, List.append_assoc]
    have hpreEq1 : (scanPreBytes p st1).length = pre0.length + (encodeRm reg3 (.mem a)).length := by
      dsimp only [scanPreBytes, st1, pre0, modrmHeadBytes, modrmTailBytes]; rw [hpm]
      simp [hmodF, himmF, encodeRm_eq, List.length_append, Nat.add_assoc]
    have hsrmRem : st.srmBase?.isSome = false → srmBytes p = [] := by
      intro hs0
      have hs0N : st.srmBase? = none := by cases hx : st.srmBase? <;> simp [hx] at hs0 ⊢
      have hps := hmatch_srm hmatch
      have hse : stEnd.srmBase? = none := (hmono1.srmFrozen (by simp [st1])).trans hs0N
      rw [he.srm, hse] at hps
      cases hsr0 : p.srm? <;> dsimp only [srmBytes] <;> simp [hsr0] at hps ⊢
    have hbuf :
        encodePacket p ++ tail = pre0 ++ encodeRm reg3 (.mem a) ++ (encodeImm p.imm ++ tail) := by
      have henc := scanPre_append_rem p st [] (by simpa using hOpcEq) (fun _ => rfl)
        (fun hf _ => hsrmRem hf) (fun hf _ => by simp [hmodF] at hf)
        (fun _ h => by exfalso; simp [himmF] at h) hmnt
      rw [← henc]
      have hrem : scanRemBytes p st = rmTailBytes (.mem a) ++ encodeImm p.imm := by
        unfold scanRemBytes; rw [hOpcEq, List.drop_length]
        dsimp only [modrmTailBytes]; rw [hpm]
        simp only [hmodF, hntF, himmF, Option.isSome_some,
          Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_false, List.nil_append,
          List.append_assoc]
        cases hs0 : st.srmBase?.isSome
        · simp [hsrmRem hs0]
        · simp
      rw [hrem, hpreEq0, encodeRm_eq]; simp [List.append_assoc]
    have hmod4 := hEnv.2.2.2.1; rw [hpm, hmodF] at hmod4
    have hd0 := hEnv.2.2.2.2.1 (by simp [hntF]) (by simp [hnr])
    have hevM := evalModrmTail_mem pre0 reg3 a (encodeImm p.imm ++ tail) env hvalA hmod4.1 hmod4.2.2
    have hlenPre : (scanPreBytes p st).length = pre0.length + 1 := by
      rw [hpreEq0, List.length_append, List.length_singleton]
    let env1 := expectedMemEnv env a
    have hEnv1 : EnvAt p d isOne isRel st1 env1 := by
      refine ⟨spineEnvInv_expectedMemEnv hEnv.1 a,
        fun hdf ho => by
          rw [expectedMemEnv_get_of_ne _ a (by decide)]
          rw [expectedMemEnv_get_of_ne _ a (by decide)] at ho; exact hEnv.2.1 hdf ho,
        ?_, ?_, fun hbad => by simp [st1] at hbad, ?_, fun himm => by simp [st1, himmF] at himm,
        by rw [expectedMemEnv_get_of_ne _ a (by decide),
               expectedMemEnv_get_of_ne _ a (by decide)]
           exact hEnv.2.2.2.2.2.2.2⟩
      · cases hsr0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
        have h3 := hEnv.2.2.1; rw [hsr0, hsb0] at h3
        rw [expectedMemEnv_get_of_ne _ a (by decide)]; exact h3
      · simp only [st1, hpm, hmodF]
        rw [expectedMemEnv_get_of_ne _ a (by decide), expectedMemEnv_get_of_ne _ a (by decide),
          expectedMemEnv_get_of_ne _ a (by decide)]
        exact hmod4
      · simp only [st1, hpm]; intro hxx hxb
        rw [expectedMemEnv_get_of_ne _ a (by decide)] at hxx hxb
        rw [expectedMemEnv_get_of_ne _ a (by decide)]
        have hres := evalXedMem_expectedMemEnv env a hvalA hEnv.1.2.2.1.2.1
          hmod4.1 hmod4.2.2 hxx hxb hd0.1 hd0.2
        rw [hEnv.2.2.2.2.2.2.2.1, hEnv.2.2.2.2.2.2.2.2] at hres
        exact hres
    refine ⟨st1, env1, by simpa [st1] using hnb, by simp [st1, hmodF], hs, hmono1, hEnv1, ?_⟩
    pm_reduce_eq_lhs; simp only [↓reduceDIte]
    rw [hbuf, hlenPre, hpreEq1]; exact hevM

private theorem stepPatTok_imm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {nm : String} {ish : ImmShape}
    {rest : List XedPatTok} {tail : List UInt8}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hni : ntImmShape? nm = some ish)
    (hs : (if (st.immShape != .none) = true then none
      else scanPatToks { st with immShape := ish } rest) = some stEnd)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ st' env',
      !((st'.seenRep0 || st'.reqNotF3) && st'.reqF3) = true ∧
      (st'.seenModrmNt = true → st'.modIs3?.isSome = true) ∧
      scanPatToks st' rest = some stEnd ∧ ScanMono st' stEnd ∧
      EnvAt p d isOne isRel st' env' ∧
      evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray) (scanPreBytes p st).length
        env nm =
        some (env', (scanPreBytes p st').length) := by
  by_cases himm : st.immShape = .none
  · have himmF : (st.immShape != .none) = false := by simp [himm]
    simp only [himmF, Bool.false_eq_true, ↓reduceIte] at hs
    have hishNe : ish ≠ .none := by
      pm_elim_some hni
      all_goals (injection hni with hni; subst hni; decide)
    let st1 := { st with immShape := ish }
    have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb)
      (by simpa [st1] using hmnt) hs
    have hOpcEq : p.opcodes = st.opcodes := by
      rw [hmatch_opcodes hmatch, he.opc]; exact hmono1.opFrozen (by simp [st1, hishNe])
    have hsrmRem : (if st.srmBase?.isSome then [] else srmBytes p) = [] := by
      cases hs0 : st.srmBase?.isSome
      · have hs0N : st.srmBase? = none := by cases hx : st.srmBase? <;> simp [hx] at hs0 ⊢
        have hps := hmatch_srm hmatch
        have hse : stEnd.srmBase? = none := (hmono1.srmFrozen (by simp [st1, hishNe])).trans hs0N
        rw [he.srm, hse] at hps
        cases hsr : p.srm? <;> dsimp only [srmBytes] <;> simp [hsr] at hps ⊢
      · rfl
    have hmodRem : (if st.modIs3?.isSome then [] else modrmHeadBytes p) = [] := by
      cases hm0 : st.modIs3?.isSome
      · have hm0N : st.modIs3? = none := by cases hx : st.modIs3? <;> simp [hx] at hm0 ⊢
        have hm := hmatch_modOk hmatch
        have hme : stEnd.modIs3? = none := (hmono1.modFrozen (by simp [st1, hishNe])).1.trans hm0N
        rw [he.mod, hme] at hm
        cases hpm : p.modrm? with
        | none => dsimp only [modrmHeadBytes]; rw [hpm]; rfl
        | some pr => rcases pr with ⟨_, rm⟩; cases rm <;> simp [hpm] at hm
      · rfl
    have htailRem : (if st.seenModrmNt then [] else modrmTailBytes p) = [] := by
      cases hnt0 : st.seenModrmNt
      · have hntE : stEnd.seenModrmNt = false :=
          (hmono1.modrmNtFrozen (by simp [st1, hishNe])).trans hnt0
        have hmodNE : stEnd.modIs3? ≠ some false := by
          intro hbad; have hntm := he.modNt; rw [hbad] at hntm; simp [hntE] at hntm
        have hm := hmatch_modOk hmatch
        cases hpm : p.modrm? with
        | none => dsimp only [modrmTailBytes]; rw [hpm]; rfl
        | some pr => rcases pr with ⟨_, rm⟩; cases rm with
          | reg _ => dsimp only [modrmTailBytes]; rw [hpm]; rfl
          | mem _ => rw [hpm] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
                     exact absurd (he.mod ▸ hm.1) hmodNE
      · rfl
    have hbuf : encodePacket p ++ tail = scanPreBytes p st ++ encodeImm p.imm ++ tail := by
      have hsE : st.srmBase?.isSome = false → srmBytes p = [] :=
        fun h => by simpa [h] using hsrmRem
      have hmE : st.modIs3?.isSome = false → modrmHeadBytes p = [] :=
        fun h => by simpa [h] using hmodRem
      have htE : st.seenModrmNt = false → modrmTailBytes p = [] :=
        fun h => by simpa [h] using htailRem
      have henc := scanPre_append_rem p st [] (by simpa using hOpcEq) (fun _ => rfl)
        (fun h _ => hsE h) (fun h _ => hmE h) (fun h _ => htE h) hmnt
      rw [← henc]
      have hrem : scanRemBytes p st = encodeImm p.imm := by
        unfold scanRemBytes; rw [hOpcEq, List.drop_length]
        simp [hsrmRem, hmodRem, htailRem, himm]
      rw [hrem]
    have hpre1Len :
        (scanPreBytes p st1).length = (scanPreBytes p st).length + (encodeImm p.imm).length := by
      dsimp only [scanPreBytes, st1]; simp [himm, hishNe, List.length_append, Nat.add_assoc]
    have hnoImm66 : (ish = .simmz ∨ ish = .uimmv) →
        (st.seenImmune66 || st.seenRefining66) = false := by
      intro hzu
      have himmEnd : stEnd.immShape = ish := hmono1.immEq (by simp [st1, hishNe])
      have h1 : st.seenImmune66 = false := by
        have hok := he.imm66Ok
        cases hse : stEnd.seenImmune66
        · cases hs0 : st.seenImmune66
          · rfl
          · have := hmono1.immune66 (by simp [st1, hs0]); simp [hse] at this
        · simp [hse, himmEnd, hishNe] at hok
      have h2 : st.seenRefining66 = false := by
        have hok := he.ref66Ok
        cases hse : stEnd.seenRefining66
        · cases hs0 : st.seenRefining66
          · rfl
          · have := hmono1.refining66 (by simp [st1, hs0]); simp [hse] at this
        · rcases hzu with rfl | rfl <;> simp [hse, himmEnd] at hok
      simp [h1, h2]
    obtain ⟨env1, hevI, hEnv1⟩ :=
      evalPatternNt_imm (pre := scanPreBytes p st) (tail := tail) hni hmono1 hmatch
        he.imm.symm hnoImm66 hEnv
    refine ⟨st1, env1, by simpa [st1] using hnb, by simpa [st1] using hmnt, hs, hmono1, hEnv1, ?_⟩
    rw [hbuf, hpre1Len]; exact hevI
  · have himmT : (st.immShape != .none) = true := by simp [himm]
    simp only [himmT, ↓reduceIte] at hs; cases hs

private theorem matchPatToks_of_scanPatToks_aux {p : EncPacket} {d : XedFormDesc}
    {isOne isRel : Bool} {stEnd : PatScanState} {tail : List UInt8}
    (hval : validPacket p = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hnBoth : isOne = true → isRel = false)
    (heOpc : d.key.opcodes = stEnd.opcodes) (heSrm : d.key.srmBase? = stEnd.srmBase?)
    (heMod : d.key.modIs3? = stEnd.modIs3?) (heReg : d.key.regFixed? = stEnd.regFixed?)
    (heImm : d.key.immShape = stEnd.immShape)
    (heDisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (heVex : stEnd.seenVex = d.key.isVex)
    (heEvex : stEnd.seenEvex = rolesUseZmm d.roles)
    (heMap : if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
      else stEnd.reqMap?.all (· == d.mapNo) = true)
    (heVl : if rolesUseZmm d.roles then stEnd.vexVl = 2
      else if d.key.isVex && !isVexLigIclass d.key.iclass then
        stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
      else stEnd.seenVexVl = false)
    (he66 : stEnd.req66? = d.key.req66?) (heF3 : stEnd.reqF3 = d.key.reqF3)
    (heW : stEnd.reqRexW? = d.key.reqRexW?) (hePp : stEnd.vexPp = d.key.vexPp)
    (heNovsr : stEnd.reqNovsr = d.reqNovsr)
    (heNoRexB : stEnd.reqNoRexB =
      (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
        d.key.opcodes == [0x90] && d.key.iclass == "NOP"))
    (heDf : stEnd.hasDf64 = d.hasDf64)
    (heF64 : stEnd.hasForce64 = d.hasForce64)
    (heModNt : (stEnd.modIs3? == some false) = stEnd.seenModrmNt)
    (heImm66 : stEnd.seenImmune66 = (d.key.iclass == "ADCX" || d.key.iclass == "ADOX"))
    (heImm66Ok : (stEnd.seenImmune66 &&
      (stEnd.hasDf64 || stEnd.hasForce64 || stEnd.immShape != .none ||
       stEnd.opcodes != [0x0F, 0x38, 0xF6])) = false)
    (heRef66 : stEnd.seenRefining66 = (rolesHasVec d.roles && isRefining66Iclass d.key.iclass))
    (heRef66Ok : (stEnd.seenRefining66 &&
      (stEnd.seenVex || stEnd.seenEvex || stEnd.hasDf64 || stEnd.hasForce64 ||
       stEnd.immShape == .simmz || stEnd.immShape == .uimmv)) = false)
    (heScale : (if rolesUseZmm d.roles && stEnd.modIs3? == some false then
        (stEnd.evexEsize * stEnd.evexNelem) / 8 == descExpectedDispScale d.key.iclass
      else stEnd.evexEsize == 0 && stEnd.evexNelem == 0) = true) :
    ∀ (toks : List XedPatTok) (st : PatScanState) (env : FieldEnv),
      !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd → ScanMono st stEnd →
      EnvAt p d isOne isRel st env →
      ∃ env₂,
        matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) toks env
          (scanPreBytes p st).length [] = some (env₂, (encodePacket p).length) ∧
        FinalEnvAt p d isOne isRel env₂
  | [], st, env, _, _, hs, _, hEnv => by
    change some st = some stEnd at hs; injection hs with hs; subst hs
    have he : DescEndRel d st := ⟨heOpc, heSrm, heMod, heReg, heImm, heDisj, heVex, heEvex,
      heMap, heVl, he66, heF3, heW, hePp, heNovsr, heNoRexB, heDf, heF64, heModNt, heImm66,
      heImm66Ok, heRef66, heRef66Ok, heScale⟩
    exact ⟨env, matchPatToks_nil_of_end hmatch he hEnv⟩
  | .guard fld op v :: rest, st, env, hnb, hmnt, hs, _, hEnv => by
    change ((applyGuardState st fld op v).bind fun st' => scanPatToks st' rest) = some stEnd at hs
    cases hg : applyGuardState st fld op v with
    | none => rw [hg] at hs; cases hs
    | some st1 =>
      rw [hg] at hs; dsimp only [Option.bind] at hs
      have ⟨hnb1, hmnt1, hop1, hdf1, hf641, hsrm1, hmod1, hmntEq1, himm1, himm661, href661,
          hes1, hne1⟩ :=
        applyGuardState_preserved hnb hmnt hg
      have hmono1 := scanPatToks_mono hnb1 hmnt1 hs
      have hevG := evalGuard_of_applyGuardState hg hmono1 hmatch hEnv.1 heDisj heVex heEvex heMap
        heVl he66 heF3 heW hePp heNovsr heNoRexB
      have hpreEq1 : scanPreBytes p st1 = scanPreBytes p st := by
        dsimp only [scanPreBytes]; rw [hop1, hsrm1, hmod1, hmntEq1, himm1]
      have hEnv1 : EnvAt p d isOne isRel st1 env := by
        have hclr1 : (st1.seenImmune66 || st1.seenRefining66) =
            (st.seenImmune66 || st.seenRefining66) := by rw [himm661, href661]
        refine ⟨hclr1 ▸ hEnv.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hdf1, hf641] using hEnv.2.1
        · simpa [hsrm1] using hEnv.2.2.1
        · simpa [hmod1] using hEnv.2.2.2.1
        · simpa [hmntEq1] using hEnv.2.2.2.2.1
        · simpa [hmntEq1, hes1, hne1] using hEnv.2.2.2.2.2.1
        · simpa [himm1] using hEnv.2.2.2.2.2.2.1
        · simpa [hes1, hne1] using hEnv.2.2.2.2.2.2.2
      obtain ⟨env₂, hmRec, hfin⟩ :=
        matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm heDisj
          heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64 heModNt heImm66
          heImm66Ok heRef66 heRef66Ok heScale rest st1 env hnb1 hmnt1 hs hmono1 hEnv1
      refine ⟨env₂, ?_, hfin⟩
      dsimp only [matchPatToks]; rw [hevG, ite_eq_left rfl, ← hpreEq1]; exact hmRec
  | .bits bs :: rest, st, env, hnb, hmnt, hs, _, hEnv => by
    have he : DescEndRel d stEnd := ⟨heOpc, heSrm, heMod, heReg, heImm, heDisj, heVex, heEvex,
      heMap, heVl, he66, heF3, heW, hePp, heNovsr, heNoRexB, heDf, heF64, heModNt, heImm66,
      heImm66Ok, heRef66, heRef66Ok, heScale⟩
    obtain ⟨rest', st', env', hlt, hnb', hmnt', hs', hmono', hEnv', hwrap⟩ :=
      stepPatTok_bits (tail := tail) hmatch he hnb hmnt hs hEnv
    obtain ⟨env₂, hmRec, hfin⟩ :=
      matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm heDisj
        heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64 heModNt heImm66
        heImm66Ok heRef66 heRef66Ok heScale rest' st' env' hnb' hmnt' hs' hmono' hEnv'
    exact ⟨env₂, hwrap env₂ hmRec, hfin⟩
  | .capture fld bs :: rest, st, env, hnb, hmnt, hs, _, hEnv => by
    have he : DescEndRel d stEnd := ⟨heOpc, heSrm, heMod, heReg, heImm, heDisj, heVex, heEvex,
      heMap, heVl, he66, heF3, heW, hePp, heNovsr, heNoRexB, heDf, heF64, heModNt, heImm66,
      heImm66Ok, heRef66, heRef66Ok, heScale⟩
    obtain ⟨rest', st', env', hlt, hnb', hmnt', hs', hmono', hEnv', hwrap⟩ :=
      stepPatTok_capture (tail := tail) hmatch he hnb hmnt hs hEnv
    obtain ⟨env₂, hmRec, hfin⟩ :=
      matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm heDisj
        heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64 heModNt heImm66
        heImm66Ok heRef66 heRef66Ok heScale rest' st' env' hnb' hmnt' hs' hmono' hEnv'
    exact ⟨env₂, hwrap env₂ hmRec, hfin⟩
  | .nt nm :: rest, st, env, hnb, hmnt, hs, _, hEnv => by
    have he : DescEndRel d stEnd := ⟨heOpc, heSrm, heMod, heReg, heImm, heDisj, heVex, heEvex,
      heMap, heVl, he66, heF3, heW, hePp, heNovsr, heNoRexB, heDf, heF64, heModNt, heImm66,
      heImm66Ok, heRef66, heRef66Ok, heScale⟩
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
    else if nm == "ESIZE_32_BITS" then
      scanPatToks { st with seenEvex := true, evexEsize := 32 } rest
    else if nm == "ESIZE_64_BITS" then
      scanPatToks { st with seenEvex := true, evexEsize := 64 } rest
    else if nm == "NELEM_FULL" || nm == "NELEM_FULLMEM" then
      let ne := if st.evexEsize == 64 then 8 else 16
      scanPatToks { st with seenEvex := true, evexNelem := ne } rest
    else if nm == "NELEM_ONE" then
      scanPatToks { st with seenEvex := true, evexNelem := 1 } rest
    else if nm == "NELEM_TUPLE4" then
      scanPatToks { st with seenEvex := true, evexNelem := 4 } rest
    else
      match ntImmShape? nm with
      | some ish =>
        if st.immShape != .none then none
        else scanPatToks { st with immShape := ish } rest
      | none => none) = some stEnd at hs
    by_cases h1 : nm = "MODRM"
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at hs
      obtain ⟨st', env', hnb', hmnt', hs', hmono', hEnv', hevM⟩ :=
        stepPatTok_modrm (tail := tail) hval hmatch hnBoth he hnb hmnt hs hEnv
      obtain ⟨env₂, hmRec, hfin⟩ :=
        matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm heDisj
          heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64 heModNt heImm66
          heImm66Ok heRef66 heRef66Ok heScale rest st' env' hnb' hmnt' hs' hmono' hEnv'
      exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevM]; exact hmRec, hfin⟩
    · have h1b : (nm == "MODRM") = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hs
      by_cases h2 : nm = "DF64"
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at hs
        let st1 := { st with hasDf64 := true }
        have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb)
          (by simpa [st1] using hmnt) hs
        have hdfTrue : d.hasDf64 = true := heDf ▸ hmono1.df64 (by simp [st1])
        have hosz0 : env.get "OSZ" = 0 := by
          have hdfOk := hmatch_dfOk hmatch
          simp only [hdfTrue, Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hdfOk
          cases hsp0 : p.spine with
          | legacy h66 hF3p rex? =>
            rw [hsp0] at hdfOk
            have h66F : h66 = false := by cases h66 <;> simp at hdfOk ⊢
            have hspInv := hEnv.1.2.2.2.2.2.2; rw [hsp0] at hspInv; simp [hspInv.2.2.2.2.1, h66F]
          | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            have hspInv := hEnv.1.2.2.2.2.2.2; rw [hsp0] at hspInv; exact hspInv.2.2.2.1
        let env1 := (env.set "DF64" 1).set "EOSZ" 3
        have hEnv1 := envAt_set_df64 (hdf := Or.inl hdfTrue) hEnv "DF64" (by decide)
          (fun _ => rfl) (fun h => absurd h (by decide)) env1 (Or.inl ⟨rfl, rfl⟩)
        have hevD : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
            (scanPreBytes p st).length env "DF64" = some (env1, (scanPreBytes p st1).length) := by
          pm_reduce_eq_lhs; dsimp only [env1, st1, scanPreBytes]; simp [hosz0]
        obtain ⟨env₂, hmRec, hfin⟩ :=
          matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm heDisj
            heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64 heModNt heImm66
            heImm66Ok heRef66 heRef66Ok heScale rest st1 env1
            (by simpa [st1] using hnb) (by simpa [st1] using hmnt) hs hmono1 hEnv1
        exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevD]; exact hmRec, hfin⟩
      · have h2b : (nm == "DF64") = false := beq_false_of_ne h2
        simp only [h2b, Bool.false_eq_true, ↓reduceIte] at hs
        by_cases h3 : nm = "FORCE64"
        · subst h3; simp only [beq_self_eq_true, ↓reduceIte] at hs
          let st1 := { st with hasForce64 := true }
          have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb)
            (by simpa [st1] using hmnt) hs
          have hf64True : d.hasForce64 = true := heF64 ▸ hmono1.force64 (by simp [st1])
          have hosz0 : env.get "OSZ" = 0 := by
            have hdfOk := hmatch_dfOk hmatch
            simp only [hf64True, Bool.or_true, Bool.not_true, Bool.false_or,
              Bool.and_eq_true] at hdfOk
            cases hsp0 : p.spine with
            | legacy h66 hF3p rex? =>
              rw [hsp0] at hdfOk
              have h66F : h66 = false := by cases h66 <;> simp at hdfOk ⊢
              have hspInv := hEnv.1.2.2.2.2.2.2; rw [hsp0] at hspInv; simp [hspInv.2.2.2.2.1, h66F]
            | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              have hspInv := hEnv.1.2.2.2.2.2.2; rw [hsp0] at hspInv; exact hspInv.2.2.2.1
          let env0 := env.set "EOSZ" 3
          let env1 := env0.set "OSZ" 0
          have hEnv0 := envAt_set_df64 (hdf := Or.inr hf64True) hEnv "EOSZ" (by decide)
            (fun h => absurd h (by decide)) (fun _ => rfl) env0 (Or.inr ⟨rfl, rfl⟩)
          have hEnv1 : EnvAt p d isOne isRel st1 env1 :=
            envAt_set_noop (by dsimp [env0]; rw [FieldEnv.get_set_ne _ (by decide)]; exact hosz0)
              hEnv0
          have hevF : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
              (scanPreBytes p st).length env "FORCE64" =
                some (env1, (scanPreBytes p st1).length) := by
            pm_reduce_eq_lhs; dsimp only [env1, env0, st1, scanPreBytes]; simp
          obtain ⟨env₂, hmRec, hfin⟩ :=
            matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm heDisj
              heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64 heModNt
              heImm66 heImm66Ok heRef66 heRef66Ok heScale rest st1 env1
              (by simpa [st1] using hnb) (by simpa [st1] using hmnt) hs hmono1 hEnv1
          exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevF]; exact hmRec, hfin⟩
        · have h3b : (nm == "FORCE64") = false := beq_false_of_ne h3
          simp only [h3b, Bool.false_eq_true, ↓reduceIte] at hs
          by_cases h4 : nm = "IMMUNE66"
          · subst h4; simp only [beq_self_eq_true, ↓reduceIte] at hs
            let st1 := { st with seenImmune66 := true }
            have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb)
              (by simpa [st1] using hmnt) hs
            have himmEnd : stEnd.seenImmune66 = true := hmono1.immune66 (by simp [st1])
            have hok := heImm66Ok
            rw [himmEnd] at hok
            simp only [Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hok
            have hdfF : st.hasDf64 = false := by
              cases h : st.hasDf64
              · rfl
              · have := hmono1.df64 (by simp [st1, h]); simp [hok.1.1.1] at this
            have hf64F : st.hasForce64 = false := by
              cases h : st.hasForce64
              · rfl
              · have := hmono1.force64 (by simp [st1, h]); simp [hok.1.1.2] at this
            have hopcAdx : p.opcodes = [0x0F, 0x38, 0xF6] :=
              (hmatch_opcodes hmatch).trans (heOpc.trans hok.2)
            have hnoBoth : (env.get "REP" != 0 && env.get "OSZ" != 0) = false := by
              have hspInv := hEnv.1.2.2.2.2.2.2
              cases hsp0 : p.spine with
              | legacy h66 hF3 rex? =>
                rw [hsp0] at hspInv
                have hv := hval; dsimp only [validPacket] at hv
                rw [hsp0, hopcAdx] at hv; dsimp only at hv
                simp only [Bool.and_eq_true] at hv
                have hnbAdx := hv.1.1.1.2
                cases h66 <;> cases hF3
                · simp [hspInv.2.2.2.2.2.1]
                · simp [hspInv.2.2.2.2.1]
                · simp [hspInv.2.2.2.2.2.1]
                · simp at hnbAdx
              | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                rw [hsp0] at hspInv
                simp [hspInv.2.2.2.1]
            let env1 := (env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0
            have hEnv1 : EnvAt p d isOne isRel st1 env1 :=
              envAt_set_immune66 hdfF hf64F hEnv
            have hevImm : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
                (scanPreBytes p st).length env "IMMUNE66" =
                  some (env1, (scanPreBytes p st1).length) := by
              pm_reduce_eq_lhs; dsimp only [env1, st1, scanPreBytes]; simp [hnoBoth]
            obtain ⟨env₂, hmRec, hfin⟩ :=
              matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm
                heDisj heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64
                heModNt heImm66 heImm66Ok heRef66 heRef66Ok heScale rest st1 env1
                (by simpa [st1] using hnb) (by simpa [st1] using hmnt) hs hmono1 hEnv1
            exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevImm]; exact hmRec, hfin⟩
          · have h4b : (nm == "IMMUNE66") = false := beq_false_of_ne h4
            simp only [h4b, Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h4r : (nm == "REFINING66" || nm == "IGNORE66") = true
            · simp only [h4r, ↓reduceIte] at hs
              let st1 := { st with seenRefining66 := true }
              have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb)
                (by simpa [st1] using hmnt) hs
              have hrefEnd : stEnd.seenRefining66 = true := hmono1.refining66 (by simp [st1])
              have hok := heRef66Ok
              rw [hrefEnd] at hok
              simp only [Bool.true_and, Bool.or_eq_false_iff] at hok
              have hdfF : st.hasDf64 = false := by
                cases h : st.hasDf64
                · rfl
                · have := hmono1.df64 (by simp [st1, h]); simp [hok.1.1.1.2] at this
              have hf64F : st.hasForce64 = false := by
                cases h : st.hasForce64
                · rfl
                · have := hmono1.force64 (by simp [st1, h]); simp [hok.1.1.2] at this
              let env1 := (env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0
              have hEnv1 : EnvAt p d isOne isRel st1 env1 :=
                envAt_set_refining66 hdfF hf64F hEnv
              have hevRef : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
                  (scanPreBytes p st).length env nm =
                    some (env1, (scanPreBytes p st1).length) := by
                simp only [Bool.or_eq_true, beq_iff_eq] at h4r
                rcases h4r with rfl | rfl <;> (
                  pm_reduce_eq_lhs; dsimp only [env1, st1, scanPreBytes]; simp)
              obtain ⟨env₂, hmRec, hfin⟩ :=
                matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm
                  heDisj heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64
                  heModNt heImm66 heImm66Ok heRef66 heRef66Ok heScale rest st1 env1
                  (by simpa [st1] using hnb) (by simpa [st1] using hmnt) hs hmono1 hEnv1
              exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevRef]; exact hmRec, hfin⟩
            · have h4rf : (nm == "REFINING66" || nm == "IGNORE66") = false :=
                Bool.eq_false_iff.mpr h4r
              simp only [h4rf, Bool.false_eq_true, ↓reduceIte] at hs
              by_cases h5 : nm = "IMMUNE66_LOOP64"
              · subst h5; simp only [beq_self_eq_true, ↓reduceIte] at hs
                cases hdfS : st.hasDf64
                · rw [hdfS] at hs; cases hs
                · rw [hdfS] at hs; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
                  have hmono1 := scanPatToks_mono hnb hmnt hs
                  have hdfTrue : d.hasDf64 = true := heDf ▸ hmono1.df64 hdfS
                  have hosz0 : env.get "OSZ" = 0 := by
                    have hdfOk := hmatch_dfOk hmatch
                    simp only [hdfTrue, Bool.true_or, Bool.not_true, Bool.false_or,
                      Bool.and_eq_true] at hdfOk
                    cases hsp0 : p.spine with
                    | legacy h66 hF3p rex? =>
                      rw [hsp0] at hdfOk
                      have h66F : h66 = false := by cases h66 <;> simp at hdfOk ⊢
                      have hspInv := hEnv.1.2.2.2.2.2.2
                      rw [hsp0] at hspInv; simp [hspInv.2.2.2.2.1, h66F]
                    | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                      have hspInv := hEnv.1.2.2.2.2.2.2; rw [hsp0] at hspInv; exact hspInv.2.2.2.1
                  have heosz3 : env.get "EOSZ" = 3 := hEnv.2.1 (by simp [hdfS]) hosz0
                  let env1 := (env.set "EOSZ" 3).set "OSZ" 0
                  have hEnv1 : EnvAt p d isOne isRel st env1 :=
                    envAt_set_noop
                      (by rw [FieldEnv.get_set_ne _ (by decide)]; exact hosz0)
                      (envAt_set_noop heosz3 hEnv)
                  have hevL : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
                      (scanPreBytes p st).length env "IMMUNE66_LOOP64" =
                        some (env1, (scanPreBytes p st).length) := by
                    pm_reduce_eq_lhs; dsimp only [env1]; simp
                  obtain ⟨env₂, hmRec, hfin⟩ :=
                    matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm
                      heDisj heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64
                      heModNt heImm66 heImm66Ok heRef66 heRef66Ok heScale rest st env1 hnb hmnt hs
                      hmono1 hEnv1
                  exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevL]; exact hmRec, hfin⟩
              · have h5b : (nm == "IMMUNE66_LOOP64") = false := beq_false_of_ne h5
                simp only [h5b, Bool.false_eq_true, ↓reduceIte] at hs
                by_cases hign :
                    (nm == "BRANCH_HINT" || nm == "CET_NO_TRACK" || nm == "REMOVE_SEGMENT") = true
                · rw [ite_eq_left hign] at hs
                  have hevI : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
                      (scanPreBytes p st).length env nm =
                        some (env, (scanPreBytes p st).length) := by
                    simp only [Bool.or_eq_true, beq_iff_eq] at hign
                    rcases hign with (rfl | rfl) | rfl <;> (pm_reduce_eq_lhs; simp)
                  obtain ⟨env₂, hmRec, hfin⟩ :=
                    matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm
                      heDisj heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64
                      heModNt heImm66 heImm66Ok heRef66 heRef66Ok heScale rest st env hnb hmnt
                      hs (scanPatToks_mono hnb hmnt hs) hEnv
                  exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevI]; exact hmRec, hfin⟩
                · rw [ite_eq_right hign] at hs
                  by_cases he32 : nm = "ESIZE_32_BITS"
                  · subst he32; simp only [beq_self_eq_true, ↓reduceIte] at hs
                    let st1 := { st with seenEvex := true, evexEsize := 32 }
                    have hEnv1 := envAt_set_evex_meta (Or.inl rfl) 32 (Or.inl ⟨rfl, rfl⟩) hEnv
                    have hevE : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
                        (scanPreBytes p st).length env "ESIZE_32_BITS" =
                          some (env.set "ELEMENT_SIZE" 32, (scanPreBytes p st1).length) := by
                      pm_reduce_eq_lhs; simp [st1, scanPreBytes]
                    obtain ⟨env₂, hmRec, hfin⟩ :=
                      matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg
                        heImm heDisj heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB
                        heDf heF64 heModNt heImm66 heImm66Ok heRef66 heRef66Ok heScale rest st1
                        (env.set "ELEMENT_SIZE" 32) (by simpa [st1] using hnb)
                        (by simpa [st1] using hmnt) hs
                        (scanPatToks_mono (by simpa [st1] using hnb) (by simpa [st1] using hmnt) hs)
                        hEnv1
                    exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevE]; exact hmRec, hfin⟩
                  · have he32b : (nm == "ESIZE_32_BITS") = false := beq_false_of_ne he32
                    simp only [he32b, Bool.false_eq_true, ↓reduceIte] at hs
                    by_cases he64 : nm = "ESIZE_64_BITS"
                    · subst he64; simp only [beq_self_eq_true, ↓reduceIte] at hs
                      let st1 := { st with seenEvex := true, evexEsize := 64 }
                      have hEnv1 := envAt_set_evex_meta (Or.inl rfl) 64 (Or.inl ⟨rfl, rfl⟩) hEnv
                      have hevE : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
                          (scanPreBytes p st).length env "ESIZE_64_BITS" =
                            some (env.set "ELEMENT_SIZE" 64, (scanPreBytes p st1).length) := by
                        pm_reduce_eq_lhs; simp [st1, scanPreBytes]
                      obtain ⟨env₂, hmRec, hfin⟩ :=
                        matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg
                          heImm heDisj heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB
                          heDf heF64 heModNt heImm66 heImm66Ok heRef66 heRef66Ok heScale rest st1
                          (env.set "ELEMENT_SIZE" 64) (by simpa [st1] using hnb)
                          (by simpa [st1] using hmnt) hs
                          (scanPatToks_mono (by simpa [st1] using hnb) (by simpa [st1] using hmnt) hs)
                          hEnv1
                      exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevE]; exact hmRec, hfin⟩
                    · have he64b : (nm == "ESIZE_64_BITS") = false := beq_false_of_ne he64
                      simp only [he64b, Bool.false_eq_true, ↓reduceIte] at hs
                      by_cases hnf : (nm == "NELEM_FULL" || nm == "NELEM_FULLMEM") = true
                      · simp only [hnf, ↓reduceIte] at hs
                        let ne := if st.evexEsize == 64 then 8 else 16
                        let st1 := { st with seenEvex := true, evexNelem := ne }
                        have hmono1 := scanPatToks_mono (st := st1) (by simpa [st1] using hnb)
                          (by simpa [st1] using hmnt) hs
                        have hz : rolesUseZmm d.roles = true := heEvex ▸ hmono1.evex (by simp [st1])
                        have ⟨hbc, _, hvl2⟩ := evex_bcrc_ubit_of_zmm hmatch heDisj hEnv.1 hz
                        have hEnv1 := envAt_set_evex_meta (Or.inr rfl) ne (Or.inr ⟨rfl, rfl⟩) hEnv
                        have hevN : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
                            (scanPreBytes p st).length env nm =
                              some (env.set "NELEM" ne, (scanPreBytes p st1).length) := by
                          simp only [Bool.or_eq_true, beq_iff_eq] at hnf
                          rcases hnf with rfl | rfl <;> (
                            pm_reduce_eq_lhs
                            simp [hvl2, hbc, hEnv.2.2.2.2.2.2.2.1, ne, st1, scanPreBytes])
                        obtain ⟨env₂, hmRec, hfin⟩ :=
                          matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg
                            heImm heDisj heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB
                            heDf heF64 heModNt heImm66 heImm66Ok heRef66 heRef66Ok heScale rest st1
                            (env.set "NELEM" ne) (by simpa [st1] using hnb)
                            (by simpa [st1] using hmnt) hs hmono1 hEnv1
                        exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevN]; exact hmRec, hfin⟩
                      · have hnfb : (nm == "NELEM_FULL" || nm == "NELEM_FULLMEM") = false :=
                          Bool.eq_false_iff.mpr hnf
                        simp only [hnfb, Bool.false_eq_true, ↓reduceIte] at hs
                        by_cases hno : nm = "NELEM_ONE"
                        · subst hno; simp only [beq_self_eq_true, ↓reduceIte] at hs
                          let st1 := { st with seenEvex := true, evexNelem := 1 }
                          have hEnv1 := envAt_set_evex_meta (Or.inr rfl) 1 (Or.inr ⟨rfl, rfl⟩) hEnv
                          have hevN : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
                              (scanPreBytes p st).length env "NELEM_ONE" =
                                some (env.set "NELEM" 1, (scanPreBytes p st1).length) := by
                            pm_reduce_eq_lhs; simp [st1, scanPreBytes]
                          obtain ⟨env₂, hmRec, hfin⟩ :=
                            matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod
                              heReg heImm heDisj heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr
                              heNoRexB heDf heF64 heModNt heImm66 heImm66Ok heRef66 heRef66Ok
                              heScale rest st1 (env.set "NELEM" 1) (by simpa [st1] using hnb)
                              (by simpa [st1] using hmnt) hs
                              (scanPatToks_mono (by simpa [st1] using hnb)
                                (by simpa [st1] using hmnt) hs) hEnv1
                          exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevN]; exact hmRec, hfin⟩
                        · have hnob : (nm == "NELEM_ONE") = false := beq_false_of_ne hno
                          simp only [hnob, Bool.false_eq_true, ↓reduceIte] at hs
                          by_cases hnt4 : nm = "NELEM_TUPLE4"
                          · subst hnt4; simp only [beq_self_eq_true, ↓reduceIte] at hs
                            let st1 := { st with seenEvex := true, evexNelem := 4 }
                            have hEnv1 :=
                              envAt_set_evex_meta (Or.inr rfl) 4 (Or.inr ⟨rfl, rfl⟩) hEnv
                            have hevN : evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray)
                                (scanPreBytes p st).length env "NELEM_TUPLE4" =
                                  some (env.set "NELEM" 4, (scanPreBytes p st1).length) := by
                              pm_reduce_eq_lhs; simp [st1, scanPreBytes]
                            obtain ⟨env₂, hmRec, hfin⟩ :=
                              matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod
                                heReg heImm heDisj heVex heEvex heMap heVl he66 heF3 heW hePp
                                heNovsr heNoRexB heDf heF64 heModNt heImm66 heImm66Ok heRef66
                                heRef66Ok heScale rest st1 (env.set "NELEM" 4)
                                (by simpa [st1] using hnb) (by simpa [st1] using hmnt) hs
                                (scanPatToks_mono (by simpa [st1] using hnb)
                                  (by simpa [st1] using hmnt) hs) hEnv1
                            exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevN]; exact hmRec, hfin⟩
                          · have hnt4b : (nm == "NELEM_TUPLE4") = false := beq_false_of_ne hnt4
                            simp only [hnt4b, Bool.false_eq_true, ↓reduceIte] at hs
                            cases hni : ntImmShape? nm with
                            | none => rw [hni] at hs; cases hs
                            | some ish =>
                              rw [hni] at hs; dsimp only at hs
                              obtain ⟨st', env', hnb', hmnt', hs', hmono', hEnv', hevI⟩ :=
                                stepPatTok_imm (tail := tail) hmatch he hnb hmnt hni hs hEnv
                              obtain ⟨env₂, hmRec, hfin⟩ :=
                                matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod
                                  heReg heImm heDisj heVex heEvex heMap heVl he66 heF3 heW hePp
                                  heNovsr heNoRexB heDf heF64 heModNt heImm66 heImm66Ok heRef66
                                  heRef66Ok heScale rest st' env' hnb' hmnt' hs' hmono' hEnv'
                              exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevI]; exact hmRec, hfin⟩
termination_by toks => toks.length
decreasing_by all_goals (simp_wf; try (first | (simp; omega) | assumption))

public theorem matchPatToks_of_scanPatToks {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {stEnd : PatScanState} {tail : List UInt8}
    (hval : validPacket p = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hnBoth : isOne = true → isRel = false)
    (heOpc : d.key.opcodes = stEnd.opcodes) (heSrm : d.key.srmBase? = stEnd.srmBase?)
    (heMod : d.key.modIs3? = stEnd.modIs3?) (heReg : d.key.regFixed? = stEnd.regFixed?)
    (heImm : d.key.immShape = stEnd.immShape)
    (heDisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (heVex : stEnd.seenVex = d.key.isVex)
    (heEvex : stEnd.seenEvex = rolesUseZmm d.roles)
    (heMap : if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
      else stEnd.reqMap?.all (· == d.mapNo) = true)
    (heVl : if rolesUseZmm d.roles then stEnd.vexVl = 2
      else if d.key.isVex && !isVexLigIclass d.key.iclass then
        stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
      else stEnd.seenVexVl = false)
    (he66 : stEnd.req66? = d.key.req66?) (heF3 : stEnd.reqF3 = d.key.reqF3)
    (heW : stEnd.reqRexW? = d.key.reqRexW?) (hePp : stEnd.vexPp = d.key.vexPp)
    (heNovsr : stEnd.reqNovsr = d.reqNovsr)
    (heNoRexB : stEnd.reqNoRexB =
      (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
        d.key.opcodes == [0x90] && d.key.iclass == "NOP"))
    (heDf : stEnd.hasDf64 = d.hasDf64)
    (heF64 : stEnd.hasForce64 = d.hasForce64)
    (heModNt : (stEnd.modIs3? == some false) = stEnd.seenModrmNt)
    (heImm66 : stEnd.seenImmune66 = (d.key.iclass == "ADCX" || d.key.iclass == "ADOX"))
    (heImm66Ok : (stEnd.seenImmune66 &&
      (stEnd.hasDf64 || stEnd.hasForce64 || stEnd.immShape != .none ||
       stEnd.opcodes != [0x0F, 0x38, 0xF6])) = false)
    (heRef66 : stEnd.seenRefining66 = (rolesHasVec d.roles && isRefining66Iclass d.key.iclass))
    (heRef66Ok : (stEnd.seenRefining66 &&
      (stEnd.seenVex || stEnd.seenEvex || stEnd.hasDf64 || stEnd.hasForce64 ||
       stEnd.immShape == .simmz || stEnd.immShape == .uimmv)) = false)
    (heScale : (if rolesUseZmm d.roles && stEnd.modIs3? == some false then
        (stEnd.evexEsize * stEnd.evexNelem) / 8 == descExpectedDispScale d.key.iclass
      else stEnd.evexEsize == 0 && stEnd.evexNelem == 0) = true) :
    ∀ (toks : List XedPatTok) (st : PatScanState) (env : FieldEnv),
      !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd → ScanMono st stEnd →
      EnvAt p d isOne isRel st env →
      ∃ env₂,
        matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) toks env
          (scanPreBytes p st).length [] = some (env₂, (encodePacket p).length) ∧
        FinalEnvAt p d isOne isRel env₂ :=
  matchPatToks_of_scanPatToks_aux hval hmatch hnBoth heOpc heSrm heMod heReg heImm heDisj heVex
    heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64 heModNt heImm66 heImm66Ok
    heRef66 heRef66Ok heScale

end LeanQbe.T.Amd64.AsmV2
