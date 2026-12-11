module

public import LeanQbe.T.Amd64.AsmV2.RuleTableData
meta import Lean.Elab.Tactic

/-!
# Generic Packet Soundness: `encodePacket` → `XedDecodes` & `XedMatchesKraken` (`PacketSound`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. `matchPatToks_of_scanPatToks`: one generic structural induction handling ALL `409` usable
   64-bit forms verified in `RuleTableData` uniformly regardless of guard/NT order.
2. `encodePacket_decodes_of_desc`: any valid `EncPacket` matching a `XedFormDesc` in
   `RuleTableData` satisfies `XedSpec.XedDecodes` with exact `evalFormOperands`.
3. Per-family `XedKrakenDecodeRel` lemmas for all `encodeNonBranchPacket`, `resolveBranchPacket`,
   and `call rel32` emitters in `Codec`.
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
  if nm == ``applyGuardState || nm == ``ntImmShape? || nm == ``parseRegPat? ||
      nm == ``expectedLegacyMap || nm == ``List.brecOn || nm == ``List.brecOn.go then
    return true
  if nm == ``scanPatToks then
    if h : 1 < args.size then
      let a ← pmWhnf args[1]
      return a.isAppOf ``List.nil || a.isAppOf ``List.cons
    return false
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
    if let .proj tName idx s := fn then
      let sFn := s.getAppFn
      let sArgs := s.getAppArgs
      if let some nm := sFn.constName? then
        if ← pmShouldUnfold nm sArgs then
          if let some u ← pmUnfoldConst? s then
            cur ← pmWhnf (mkAppN (.proj tName idx u) args)
            continue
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

/-! ## 1. Bitfield Inversion Helpers (`bits8ToByte?`, `bits5ToNat?`, `parseRegPat?`) -/

private theorem arith_b0 (a p n : Nat) (h1 : a * 2 * p ≤ n) (h2 : n < (a * 2 + 1) * p) :
    a * (2 * p) ≤ n ∧ n < (a + 1) * (2 * p) := by
  simp only [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at h1 h2 ⊢
  omega

private theorem arith_b1 (a p n : Nat) (h1 : (a * 2 + 1) * p ≤ n) (h2 : n < (a * 2 + 1 + 1) * p) :
    a * (2 * p) ≤ n ∧ n < (a + 1) * (2 * p) := by
  simp only [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at h1 h2 ⊢
  omega

private theorem bitsToNatAux_bound :
    ∀ (bs : List XedBitVal) (acc n : Nat),
      bitsToNatAux acc bs = some n →
      acc * 2 ^ bs.length ≤ n ∧ n < (acc + 1) * 2 ^ bs.length
  | [], acc, n, h => by
    dsimp only [bitsToNatAux] at h; injection h with h; subst h; simp
  | .b0 :: rest, acc, n, h => by
    dsimp only [bitsToNatAux] at h
    have ih := bitsToNatAux_bound rest (acc * 2) n h
    simp only [List.length_cons, Nat.pow_succ']
    exact arith_b0 acc (2 ^ rest.length) n ih.1 ih.2
  | .b1 :: rest, acc, n, h => by
    dsimp only [bitsToNatAux] at h
    have ih := bitsToNatAux_bound rest (acc * 2 + 1) n h
    simp only [List.length_cons, Nat.pow_succ']
    exact arith_b1 acc (2 ^ rest.length) n ih.1 ih.2
  | .wild :: _, _, _, h => by dsimp only [bitsToNatAux] at h; cases h

private theorem matchBitVals_go_bitsToNatAux :
    ∀ (bs : List XedBitVal) (acc n : Nat) (bits : List Bool),
      bitsToNatAux acc bs = some n →
      bits.length = bs.length →
      (matchBitVals.go acc bs bits = some n ↔
        bits = bs.map fun | .b1 => true | _ => false)
  | [], acc, n, [], h, _ => by
    dsimp only [bitsToNatAux] at h; injection h with h; subst h
    dsimp only [matchBitVals.go, List.map]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _, _, _ :: _, _, hl => by cases hl
  | _ :: _, _, _, [], _, hl => by cases hl
  | .b0 :: ps, acc, n, b :: bits, h, hl => by
    dsimp only [bitsToNatAux] at h
    have hl' : bits.length = ps.length := Nat.succ.inj hl
    have ih := matchBitVals_go_bitsToNatAux ps (acc * 2) n bits h hl'
    cases b with
    | false =>
      dsimp only [matchBitVals.go, List.map]
      exact ⟨fun hm => congrArg (false :: ·) (ih.mp hm), fun he => ih.mpr (List.cons.inj he).2⟩
    | true =>
      dsimp only [matchBitVals.go, List.map]
      exact Iff.intro (fun hm => nomatch hm) (fun he => nomatch he)
  | .b1 :: ps, acc, n, b :: bits, h, hl => by
    dsimp only [bitsToNatAux] at h
    have hl' : bits.length = ps.length := Nat.succ.inj hl
    have ih := matchBitVals_go_bitsToNatAux ps (acc * 2 + 1) n bits h hl'
    cases b with
    | true =>
      dsimp only [matchBitVals.go, List.map]
      exact ⟨fun hm => congrArg (true :: ·) (ih.mp hm), fun he => ih.mpr (List.cons.inj he).2⟩
    | false =>
      dsimp only [matchBitVals.go, List.map]
      exact Iff.intro (fun hm => nomatch hm) (fun he => nomatch he)
  | .wild :: _, _, _, _ :: _, h, _ => by dsimp only [bitsToNatAux] at h; cases h

private theorem bitsToNatAux_fold :
    ∀ (ps : List XedBitVal) (acc m : Nat),
      bitsToNatAux acc ps = some m →
      (ps.map fun | .b1 => true | _ => false).foldl
        (fun a bit => a * 2 + if bit then 1 else 0) acc = m
  | [], acc, m, hm => Option.some.inj hm
  | .b0 :: xs, acc, m, hm => by
    dsimp only [bitsToNatAux] at hm; exact bitsToNatAux_fold xs (acc * 2) m hm
  | .b1 :: xs, acc, m, hm => by
    dsimp only [bitsToNatAux] at hm; exact bitsToNatAux_fold xs (acc * 2 + 1) m hm
  | .wild :: _, _, _, hm => by dsimp only [bitsToNatAux] at hm; cases hm

private theorem bits8ToByte?_spec_priv {bs : List XedBitVal} {b : UInt8}
    (h : bits8ToByte? bs = some b) :
    bs.length = 8 ∧ matchBitVals bs (byteBitsMSB b) = some b.toNat := by
  dsimp only [bits8ToByte?] at h
  cases hlen : (bs.length == 8) with
  | false => rw [hlen] at h; cases h
  | true =>
    simp only [hlen, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨n, hn, rfl⟩
    have hb := bitsToNatAux_bound bs 0 n hn
    have h8 : bs.length = 8 := beq_iff_eq.mp hlen
    rw [h8] at hb
    have hlt256 : n < 256 := by simpa using hb.2
    have hbn : (UInt8.ofNat n).toNat = n := toNat_ofNat_lt_256 hlt256
    have hlenBits : (byteBitsMSB (UInt8.ofNat n)).length = bs.length := by
      dsimp only [byteBitsMSB]; rw [h8]; rfl
    have h1 := (matchBitVals_go_bitsToNatAux bs 0 n (byteBitsMSB (UInt8.ofNat n)) hn hlenBits).mpr
    have hbits : byteBitsMSB (UInt8.ofNat n) = bs.map fun | .b1 => true | _ => false := by
      have hfm := bitsToNatAux_fold bs 0 n hn
      have hmn : (byteBitsMSB (UInt8.ofNat n)) =
          [ (n / 128) % 2 == 1, (n / 64) % 2 == 1, (n / 32) % 2 == 1, (n / 16) % 2 == 1
          , (n / 8) % 2 == 1, (n / 4) % 2 == 1, (n / 2) % 2 == 1, n % 2 == 1 ] := by
        dsimp only [byteBitsMSB]; rw [hbn]
      rw [hmn]
      rcases bs with
        _ | ⟨p7, _ | ⟨p6, _ | ⟨p5, _ | ⟨p4, _ | ⟨p3, _ | ⟨p2, _ | ⟨p1, _ | ⟨p0, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (cases h8; done)
      have hfb : ∀ b7 b6 b5 b4 b3 b2 b1 b0 : Bool,
          let v := [b7, b6, b5, b4, b3, b2, b1, b0].foldl
            (fun a bit => a * 2 + if bit then 1 else 0) 0
          [ (v / 128) % 2 == 1, (v / 64) % 2 == 1, (v / 32) % 2 == 1, (v / 16) % 2 == 1
          , (v / 8) % 2 == 1, (v / 4) % 2 == 1, (v / 2) % 2 == 1, v % 2 == 1 ] =
            [b7, b6, b5, b4, b3, b2, b1, b0] := by
        intro b7 b6 b5 b4 b3 b2 b1 b0
        cases b7 <;> cases b6 <;> cases b5 <;> cases b4 <;>
        cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> rfl
      rw [← hfm]
      exact hfb _ _ _ _ _ _ _ _
    exact ⟨h8, by delta matchBitVals; rw [hbn]; exact h1 hbits⟩

public theorem bits8ToByte?_spec {bs : List XedBitVal} {b : UInt8} (h : bits8ToByte? bs = some b) :
    bs.length = 8 ∧ matchBitVals bs (byteBitsMSB b) = some b.toNat :=
  bits8ToByte?_spec_priv h

private theorem bits5ToNat?_spec_priv {bs : List XedBitVal} {hi : Nat}
    (h : bits5ToNat? bs = some hi) :
    bs.length = 5 ∧ hi < 32 ∧ matchBitVals bs (bits5 hi) = some hi := by
  dsimp only [bits5ToNat?] at h
  cases hlen : (bs.length == 5) with
  | false => rw [hlen] at h; cases h
  | true =>
    rw [hlen, ite_eq_left rfl] at h
    have hb := bitsToNatAux_bound bs 0 hi h
    have h5 : bs.length = 5 := beq_iff_eq.mp hlen
    rw [h5] at hb
    have hlt32 : hi < 32 := by simpa using hb.2
    have hlenBits : (bits5 hi).length = bs.length := by dsimp only [bits5]; rw [h5]; rfl
    have h1 := (matchBitVals_go_bitsToNatAux bs 0 hi (bits5 hi) h hlenBits).mpr
    have hbits : bits5 hi = bs.map fun | .b1 => true | _ => false := by
      have hfm := bitsToNatAux_fold bs 0 hi h
      rcases bs with _ | ⟨p4, _ | ⟨p3, _ | ⟨p2, _ | ⟨p1, _ | ⟨p0, _ | _⟩⟩⟩⟩⟩
      all_goals try (cases h5; done)
      have hfb : ∀ b4 b3 b2 b1 b0 : Bool,
          let v := [b4, b3, b2, b1, b0].foldl (fun a bit => a * 2 + if bit then 1 else 0) 0
          bits5 v = [b4, b3, b2, b1, b0] := by
        intro b4 b3 b2 b1 b0
        cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> rfl
      rw [← hfm]
      exact hfb _ _ _ _ _
    exact ⟨h5, hlt32, by delta matchBitVals; exact h1 hbits⟩

public theorem bits5ToNat?_spec {bs : List XedBitVal} {hi : Nat} (h : bits5ToNat? bs = some hi) :
    bs.length = 5 ∧ hi < 32 ∧ matchBitVals bs (bits5 hi) = some hi :=
  bits5ToNat?_spec_priv h

private theorem parseRegPat?_spec_priv {rp : List XedBitVal} {rf : Option Nat} {r : Nat}
    (hr : r < 8) (h : parseRegPat? rp = some rf) (hrf : rf.all (· == r) = true) :
    rp.length = 3 ∧ matchBitVals rp (bits3 r) = some r := by
  dsimp only [parseRegPat?] at h
  by_cases hw : (rp == [.wild, .wild, .wild]) = true
  · rw [ite_eq_left hw] at h
    injection h with h
    have hw' := beq_iff_eq.mp hw
    subst hw'; subst h
    exact ⟨rfl, matchBitVals_wild3 hr⟩
  · rw [ite_eq_right hw] at h
    by_cases hlen : (rp.length == 3) = true
    · rw [ite_eq_left hlen, Option.map_eq_some_iff] at h
      rcases h with ⟨n, hn, rfl⟩
      simp only [Option.all_some, beq_iff_eq] at hrf
      subst hrf
      have h3 : rp.length = 3 := beq_iff_eq.mp hlen
      rcases rp with _ | ⟨p2, _ | ⟨p1, _ | ⟨p0, _ | _⟩⟩⟩
      all_goals try (cases h3; done)
      cases p2 <;> cases p1 <;> cases p0 <;>
        (dsimp only [bitsToNatAux] at hn; cases hn; try decide)
    · rw [ite_eq_right hlen] at h; cases h

public theorem parseRegPat?_spec {rp : List XedBitVal} {rf : Option Nat} {r : Nat} (hr : r < 8)
    (h : parseRegPat? rp = some rf) (hrf : rf.all (· == r) = true) :
    rp.length = 3 ∧ matchBitVals rp (bits3 r) = some r :=
  parseRegPat?_spec_priv hr h hrf

/-! ## 2. `matchPatToks_append` & Atomic Pattern Step Lemmas -/

private theorem matchPatToks_append_priv (bytes : ByteArray) :
    ∀ (p1 p2 : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
      {env' : FieldEnv} {off' : Nat},
      matchPatToks bytes p1 env off buf = some (env', off') →
      matchPatToks bytes (p1 ++ p2) env off buf = matchPatToks bytes p2 env' off' []
  | [], p2, env, off, buf, env', off', h => by
    dsimp only [matchPatToks] at h
    cases he : buf.isEmpty with
    | false => rw [he] at h; cases h
    | true =>
      rw [he, ite_eq_left rfl] at h
      injection h with h
      have h1 : env = env' := congrArg Prod.fst h
      have h2 : off = off' := congrArg Prod.snd h
      have hnil : buf = [] := List.isEmpty_iff.mp he
      rw [hnil, h1, h2]; rfl
  | tok :: rest, p2, env, off, buf, env', off', h => by
    cases tok with
    | bits bs =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases ht : takeBits bytes off buf bs.length with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h; rcases res with ⟨bits, off1, buf1⟩; dsimp only at h ⊢
        cases hm : matchBitVals bs bits with
        | none => rw [hm] at h; cases h
        | some _ =>
          rw [hm] at h; dsimp only at h ⊢
          exact matchPatToks_append_priv bytes rest p2 env off1 buf1 h
    | capture fld bs =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases ht : takeBits bytes off buf bs.length with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h; rcases res with ⟨bits, off1, buf1⟩; dsimp only at h ⊢
        cases hm : matchBitVals bs bits with
        | none => rw [hm] at h; cases h
        | some v =>
          rw [hm] at h; dsimp only at h ⊢
          exact matchPatToks_append_priv bytes rest p2 (env.set fld v) off1 buf1 h
    | guard fld op v =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases hge : evalGuard env fld op v with
      | false => rw [hge] at h; cases h
      | true =>
        rw [hge] at h; rw [ite_eq_left rfl] at h ⊢
        exact matchPatToks_append_priv bytes rest p2 env off buf h
    | nt nm =>
      dsimp only [List.cons_append, matchPatToks] at h ⊢
      cases hne : buf.isEmpty with
      | false => rw [hne] at h; cases h
      | true =>
        rw [hne] at h
        rw [show (!true) = false from rfl, ite_eq_right Bool.false_ne_true] at h ⊢
        cases he : evalPatternNt bytes off env nm with
        | none => rw [he] at h; cases h
        | some res =>
          rw [he] at h; rcases res with ⟨env1, off1⟩; dsimp only at h ⊢
          exact matchPatToks_append_priv bytes rest p2 env1 off1 [] h

public theorem matchPatToks_append (bytes : ByteArray) :
    ∀ (p1 p2 : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
      {env' : FieldEnv} {off' : Nat},
      matchPatToks bytes p1 env off buf = some (env', off') →
      matchPatToks bytes (p1 ++ p2) env off buf = matchPatToks bytes p2 env' off' [] :=
  matchPatToks_append_priv bytes

private theorem takeBits_buf_exact_len (bytes : ByteArray) (off : Nat) (bs1 bs2 : List Bool) :
    takeBits bytes off (bs1 ++ bs2) bs1.length = some (bs1, off, bs2) := by
  induction bs1 with
  | nil => rfl
  | cons b rest ih =>
    dsimp only [List.length_cons, List.cons_append, takeBits]; rw [ih]

private theorem matchPatToks_byte_single_priv (pre : List UInt8) (b : UInt8) (tail : List UInt8)
    (env : FieldEnv) {bs : List XedBitVal} (hb : bits8ToByte? bs = some b) :
    matchPatToks (ByteArray.mk (pre ++ b :: tail).toArray) [.bits bs] env pre.length [] =
      some (env, pre.length + 1) := by
  obtain ⟨hlen, hm⟩ := bits8ToByte?_spec_priv hb
  dsimp only [matchPatToks]
  rw [hlen, takeBits_8 pre b tail]; dsimp only
  rw [hm]; rfl

public theorem matchPatToks_byte_single (pre : List UInt8) (b : UInt8) (tail : List UInt8)
    (env : FieldEnv) {bs : List XedBitVal} (hb : bits8ToByte? bs = some b) :
    matchPatToks (ByteArray.mk (pre ++ b :: tail).toArray) [.bits bs] env pre.length [] =
      some (env, pre.length + 1) :=
  matchPatToks_byte_single_priv pre b tail env hb

private theorem takeBits_empty_succ (pre : List UInt8) (b : UInt8) (tail : List UInt8)
    (y0 : Bool) (ys zs : List Bool) (hbyte : byteBitsMSB b = y0 :: (ys ++ zs)) :
    takeBits (ByteArray.mk (pre ++ b :: tail).toArray) pre.length [] (ys.length + 1) =
      some (y0 :: ys, pre.length + 1, zs) := by
  let bytes := ByteArray.mk (pre ++ b :: tail).toArray
  change (match readByteAt? bytes pre.length with
    | none => none
    | some byte =>
      match byteBitsMSB byte with
      | b1 :: rest =>
        match takeBits bytes (pre.length + 1) rest ys.length with
        | some (tl, off', buf') => some (b1 :: tl, off', buf')
        | none => none
      | [] => none) = some (y0 :: ys, pre.length + 1, zs)
  have hb0 := readByteAt?_append_0 pre (b :: tail)
  simp only [List.getElem?_cons_zero] at hb0
  rw [hb0]; dsimp only; rw [hbyte]; dsimp only
  rw [takeBits_buf_exact_len bytes (pre.length + 1) ys zs]

private theorem takeBits_5_of_byteBitsMSB (pre : List UInt8) (b : UInt8) (tail : List UInt8)
    (hi lo : Nat) (hbyte : byteBitsMSB b = bits5 hi ++ bits3 lo) :
    takeBits (ByteArray.mk (pre ++ b :: tail).toArray) pre.length [] 5 =
      some (bits5 hi, pre.length + 1, bits3 lo) := by
  have hlen5' : (bits5 hi).length = 5 := rfl
  cases hb5 : bits5 hi with
  | nil => rw [hb5] at hlen5'; cases hlen5'
  | cons y0 ys =>
    rw [hb5, List.cons_append] at hbyte
    have hys : ys.length = 4 := by rw [hb5, List.length_cons] at hlen5'; omega
    have htk := takeBits_empty_succ pre b tail y0 ys (bits3 lo) hbyte
    rw [hys] at htk; exact htk

private theorem matchPatToks_srm_pair_priv (pre : List UInt8) (base : UInt8) (r : Reg64)
    (tail : List UInt8) (env : FieldEnv) {bs : List XedBitVal} {hi : Nat}
    (hbs : bits5ToNat? bs = some hi) (hbase : base.toNat = hi * 8) :
    let b := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
    matchPatToks (ByteArray.mk (pre ++ b :: tail).toArray)
      [.bits bs, .capture "SRM" [.wild, .wild, .wild]] env pre.length [] =
      some (env.set "SRM" (regLo3 r).toNat, pre.length + 1) := by
  intro b
  obtain ⟨hlen5, hlt32, hm5⟩ := bits5ToNat?_spec_priv hbs
  have hlo : (regLo3 r).toNat < 8 := (regLo3 r).isLt
  have hbyte : byteBitsMSB b = bits5 hi ++ bits3 (regLo3 r).toNat := by
    dsimp only [b]; rw [hbase]; exact byteBitsMSB_ofNat_5_3 hlt32 hlo
  have ht5 := takeBits_5_of_byteBitsMSB pre b tail hi (regLo3 r).toNat hbyte
  have ht3 : takeBits (ByteArray.mk (pre ++ b :: tail).toArray) (pre.length + 1)
      (bits3 (regLo3 r).toNat) 3 =
      some (bits3 (regLo3 r).toNat, pre.length + 1, []) :=
    takeBits_buf_exact_len (ByteArray.mk (pre ++ b :: tail).toArray)
      (pre.length + 1) (bits3 (regLo3 r).toNat) []
  have hlen3 : ([XedBitVal.wild, .wild, .wild] : List XedBitVal).length = 3 := rfl
  dsimp only [matchPatToks]
  rw [hlen5, ht5]; dsimp only
  rw [hm5]; dsimp only
  rw [hlen3, ht3]; dsimp only
  rw [matchBitVals_wild3 hlo]; rfl

public theorem matchPatToks_srm_pair (pre : List UInt8) (base : UInt8) (r : Reg64)
    (tail : List UInt8) (env : FieldEnv) {bs : List XedBitVal} {hi : Nat}
    (hbs : bits5ToNat? bs = some hi) (hbase : base.toNat = hi * 8) :
    let b := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
    matchPatToks (ByteArray.mk (pre ++ b :: tail).toArray)
      [.bits bs, .capture "SRM" [.wild, .wild, .wild]] env pre.length [] =
      some (env.set "SRM" (regLo3 r).toNat, pre.length + 1) :=
  matchPatToks_srm_pair_priv pre base r tail env hbs hbase

private theorem matchPatToks_srm0_pair_priv (pre : List UInt8) (hi : Nat) (tail : List UInt8)
    (env : FieldEnv) {bs : List XedBitVal} (hbs : bits5ToNat? bs = some hi) :
    let b := UInt8.ofNat (hi * 8)
    matchPatToks (ByteArray.mk (pre ++ b :: tail).toArray)
      [.bits bs, .capture "SRM" [.b0, .b0, .b0], .guard "SRM" .eq 0] env pre.length [] =
      some (env.set "SRM" 0, pre.length + 1) := by
  intro b
  obtain ⟨hlen5, hlt32, hm5⟩ := bits5ToNat?_spec_priv hbs
  have hbyte : byteBitsMSB b = bits5 hi ++ bits3 0 := by
    rw [show b = UInt8.ofNat (hi * 8 + 0) from rfl]
    exact byteBitsMSB_ofNat_5_3 hlt32 (by omega)
  have ht5 := takeBits_5_of_byteBitsMSB pre b tail hi 0 hbyte
  have ht3 : takeBits (ByteArray.mk (pre ++ b :: tail).toArray) (pre.length + 1) (bits3 0) 3 =
      some (bits3 0, pre.length + 1, []) :=
    takeBits_buf_exact_len (ByteArray.mk (pre ++ b :: tail).toArray)
      (pre.length + 1) (bits3 0) []
  have hm0 : matchBitVals [.b0, .b0, .b0] (bits3 0) = some 0 := rfl
  have hlen3 : ([XedBitVal.b0, .b0, .b0] : List XedBitVal).length = 3 := rfl
  have hev : evalGuard (env.set "SRM" 0) "SRM" .eq 0 = true := by
    dsimp only [evalGuard]; rw [FieldEnv.get_set_eq]; rfl
  dsimp only [matchPatToks]
  rw [hlen5, ht5]; dsimp only
  rw [hm5]; dsimp only
  rw [hlen3, ht3]; dsimp only
  rw [hm0]; dsimp only
  rw [hev]; rfl

public theorem matchPatToks_srm0_pair (pre : List UInt8) (hi : Nat) (tail : List UInt8)
    (env : FieldEnv) {bs : List XedBitVal} (hbs : bits5ToNat? bs = some hi) :
    let b := UInt8.ofNat (hi * 8)
    matchPatToks (ByteArray.mk (pre ++ b :: tail).toArray)
      [.bits bs, .capture "SRM" [.b0, .b0, .b0], .guard "SRM" .eq 0] env pre.length [] =
      some (env.set "SRM" 0, pre.length + 1) :=
  matchPatToks_srm0_pair_priv pre hi tail env hbs

private theorem matchPatToks_modrm_seq_priv (pre : List UInt8) (reg3 : BitVec 3) (rm : Rm)
    (tail : List UInt8) (env : FieldEnv) (modPat rp : List XedBitVal) (op : XedGuardOp)
    (mv : Nat) (rf : Option Nat)
    (hmod : match rm with
      | .reg _ => modPat = [.b1, .b1] ∧ op = .eq ∧ mv = 3
      | .mem _ => modPat = [.wild, .wild] ∧ op = .neq ∧ mv = 3)
    (hrp : parseRegPat? rp = some rf) (hrf : rf.all (· == reg3.toNat) = true) :
    matchPatToks (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
      [.capture "MOD" modPat, .guard "MOD" op mv, .capture "REG" rp,
       .capture "RM" [.wild, .wild, .wild]] env pre.length [] =
      some ((((env.set "MOD" (rmModVal rm)).set "REG" reg3.toNat).set "RM" (rmRmVal rm)),
        pre.length + 1) := by
  have hm4 : rmModVal rm < 4 := by
    cases rm with
    | reg r => dsimp only [rmModVal]; decide
    | mem a =>
      cases a <;> dsimp only [rmModVal] <;> first | decide | exact (dispMod _).isLt
  have hreg8 : reg3.toNat < 8 := reg3.isLt
  have hrm8 : rmRmVal rm < 8 := by
    cases rm with
    | reg r => exact (regLo3 r).isLt
    | mem a =>
      cases a with
      | baseDisp b _ =>
        dsimp only [rmRmVal]
        cases (b == .rsp || b == .r12)
        · rw [ite_eq_right Bool.false_ne_true]; exact (regLo3 b).isLt
        · rw [ite_eq_left rfl]; decide
      | sib _ _ _ _ => dsimp only [rmRmVal]; decide
      | idxOnly _ _ _ => dsimp only [rmRmVal]; decide
      | ripRel _ => dsimp only [rmRmVal]; decide
  have hbyte : byteBitsMSB (rmModRMByte reg3 rm) =
      bits2 (rmModVal rm) ++ bits3 reg3.toNat ++ bits3 (rmRmVal rm) := by
    delta rmModRMByte mkModRM
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm4, Nat.mod_eq_of_lt hrm8]
    exact byteBitsMSB_ofNat_2_3_3 hm4 hreg8 hrm8
  have hlenMod : modPat.length = 2 := by
    cases rm <;> rcases hmod with ⟨rfl, _⟩ <;> rfl
  obtain ⟨hlenRp, hmRp⟩ := parseRegPat?_spec_priv hreg8 hrp hrf
  have hmMod : matchBitVals modPat (bits2 (rmModVal rm)) = some (rmModVal rm) := by
    cases rm
    · rcases hmod with ⟨rfl, _⟩; dsimp only [rmModVal]; decide
    · rcases hmod with ⟨rfl, _⟩; exact matchBitVals_wild2 hm4
  have hguard : evalGuard (env.set "MOD" (rmModVal rm)) "MOD" op mv = true := by
    cases rm with
    | reg _ =>
      rcases hmod with ⟨_, rfl, rfl⟩
      dsimp only [evalGuard, rmModVal]; rw [FieldEnv.get_set_eq]; rfl
    | mem a =>
      rcases hmod with ⟨_, rfl, rfl⟩
      have hne3 : rmModVal (.mem a) ≠ 3 := by
        cases a with
        | baseDisp _ d => cases d <;> dsimp only [rmModVal, dispMod] <;> decide
        | sib _ _ _ d => cases d <;> dsimp only [rmModVal, dispMod] <;> decide
        | idxOnly _ _ _ => dsimp only [rmModVal]; decide
        | ripRel _ => dsimp only [rmModVal]; decide
      dsimp only [evalGuard]; rw [FieldEnv.get_set_eq]
      exact bne_iff_ne.mpr hne3
  cases hb2 : bits2 (rmModVal rm) with
  | nil => have : (bits2 (rmModVal rm)).length = 2 := rfl; rw [hb2] at this; cases this
  | cons x0 rest2 =>
    have hb2len : rest2.length = 1 := by
      have : (bits2 (rmModVal rm)).length = 2 := rfl; rw [hb2, List.length_cons] at this; omega
    have hb_eq : byteBitsMSB (rmModRMByte reg3 rm) =
        x0 :: (rest2 ++ (bits3 reg3.toNat ++ bits3 (rmRmVal rm))) := by
      rw [hbyte, hb2]; simp only [List.cons_append, List.append_assoc]
    have htk2 :
        takeBits (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray) pre.length [] 2 =
        some (bits2 (rmModVal rm), pre.length + 1, bits3 reg3.toNat ++ bits3 (rmRmVal rm)) := by
      have htk1 := takeBits_empty_succ pre (rmModRMByte reg3 rm) tail x0 rest2
        (bits3 reg3.toNat ++ bits3 (rmRmVal rm)) hb_eq
      rw [hb2len, ← hb2] at htk1; exact htk1
    have htk3a : takeBits (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
        (pre.length + 1) (bits3 reg3.toNat ++ bits3 (rmRmVal rm)) 3 =
        some (bits3 reg3.toNat, pre.length + 1, bits3 (rmRmVal rm)) :=
      takeBits_buf_exact_len (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
        (pre.length + 1) (bits3 reg3.toNat) (bits3 (rmRmVal rm))
    have htk3b : takeBits (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
        (pre.length + 1) (bits3 (rmRmVal rm)) 3 =
        some (bits3 (rmRmVal rm), pre.length + 1, []) :=
      takeBits_buf_exact_len (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
        (pre.length + 1) (bits3 (rmRmVal rm)) []
    have hlen3 : ([XedBitVal.wild, .wild, .wild] : List XedBitVal).length = 3 := rfl
    dsimp only [matchPatToks]
    rw [hlenMod, htk2]; dsimp only
    rw [hmMod]; dsimp only
    rw [hguard, ite_eq_left rfl]
    rw [hlenRp, htk3a]; dsimp only
    rw [hmRp]; dsimp only
    rw [hlen3, htk3b]; dsimp only
    rw [matchBitVals_wild3 hrm8]; rfl

public theorem matchPatToks_modrm_seq (pre : List UInt8) (reg3 : BitVec 3) (rm : Rm)
    (tail : List UInt8) (env : FieldEnv) (modPat rp : List XedBitVal) (op : XedGuardOp)
    (mv : Nat) (rf : Option Nat)
    (hmod : match rm with
      | .reg _ => modPat = [.b1, .b1] ∧ op = .eq ∧ mv = 3
      | .mem _ => modPat = [.wild, .wild] ∧ op = .neq ∧ mv = 3)
    (hrp : parseRegPat? rp = some rf) (hrf : rf.all (· == reg3.toNat) = true) :
    matchPatToks (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
      [.capture "MOD" modPat, .guard "MOD" op mv, .capture "REG" rp,
       .capture "RM" [.wild, .wild, .wild]] env pre.length [] =
      some ((((env.set "MOD" (rmModVal rm)).set "REG" reg3.toNat).set "RM" (rmRmVal rm)),
        pre.length + 1) :=
  matchPatToks_modrm_seq_priv pre reg3 rm tail env modPat rp op mv rf hmod hrp hrf

/-! ## 3. Generic `scanPatToks` → `matchPatToks` & `encodePacket_decodes_of_desc` -/

@[expose] public def srmBytes (p : EncPacket) : List UInt8 :=
  match p.srm? with
  | none => []
  | some (base, r) => [UInt8.ofNat (base.toNat + (regLo3 r).toNat)]

@[expose] public def modrmHeadBytes (p : EncPacket) : List UInt8 :=
  match p.modrm? with
  | none => []
  | some (reg3, rm) => [rmModRMByte reg3 rm]

@[expose] public def modrmTailBytes (p : EncPacket) : List UInt8 :=
  match p.modrm? with
  | none => []
  | some (_, rm) => rmTailBytes rm

private theorem encodePacket_split_priv (p : EncPacket) :
    encodePacket p =
      encodeSpine p.spine ++ p.opcodes ++ srmBytes p ++
        modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm := by
  delta encodePacket srmBytes modrmHeadBytes modrmTailBytes
  cases p.srm? with
  | none =>
    cases p.modrm? with
    | none => dsimp only; simp only [List.append_nil, List.append_assoc]
    | some pr =>
      rcases pr with ⟨reg3, rm⟩
      dsimp only; rw [encodeRm_eq]
      simp only [List.singleton_append, List.append_nil, List.append_assoc]
  | some sr =>
    rcases sr with ⟨base, r⟩
    cases p.modrm? with
    | none => dsimp only; simp only [List.append_nil, List.append_assoc]
    | some pr =>
      rcases pr with ⟨reg3, rm⟩
      dsimp only; rw [encodeRm_eq]
      simp only [List.cons_append, List.nil_append, List.append_assoc]

public theorem encodePacket_split (p : EncPacket) :
    encodePacket p =
      encodeSpine p.spine ++ p.opcodes ++ srmBytes p ++
        modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm :=
  encodePacket_split_priv p

@[expose] public def validPacket (p : EncPacket) : Bool :=
  let spineOk := match p.spine with
    | .legacy h66 hF3 _ =>
      let headOk := match p.opcodes, p.srm? with
        | b0 :: brest, _ =>
          isOpcodeHeadByte b0 &&
          (if b0 == 0x0F && brest.isEmpty then
            match p.srm? with
            | some (base, r) =>
              let b1 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
              b1 != 0x38 && b1 != 0x3A
            | none => false
          else true)
        | [], some (base, r) =>
          let b0 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
          isOpcodeHeadByte b0 && b0 != 0x0F
        | [], none => false
      headOk && !(h66 && hF3 && p.opcodes == [0x0F, 0x38, 0xF6])
    | .vex3 .. => !p.opcodes.isEmpty
    | .vexAvx .. => !p.opcodes.isEmpty
    | .evex _ _ _ _ map .. => !p.opcodes.isEmpty && map.toNat < 4
  spineOk &&
  p.srm?.all (fun (base, _) => base.toNat % 8 == 0 && base.toNat / 8 < 32) &&
  p.modrm?.all (fun (_, rm) => validRm rm) &&
  (1 ≤ (encodePacket p).length && (encodePacket p).length ≤ 15)

@[expose] public def expectedEosz (sp : Spine) : Nat :=
  match sp with
  | .legacy h66 _ rex? =>
    match rex? with
    | some (true, _, _, _) => 3
    | _ => if h66 then 1 else 2
  | .vex3 _ _ _ _ w _ _ => if w then 3 else 2
  | .vexAvx _ _ _ _ w _ _ _ => if w then 3 else 2
  | .evex _ _ _ _ _ w _ _ _ _ _ _ _ => if w then 3 else 2

@[expose] public def PacketMatchesDesc (p : EncPacket) (isOne isRel : Bool) (d : XedFormDesc) :
    Bool :=
  let immOk :=
    if isOne then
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
      | _, _ => false
  let modOk := match p.modrm? with
    | none => d.key.modIs3?.isNone && d.key.regFixed?.isNone
    | some (reg3, .reg _) => d.key.modIs3? == some true && d.key.regFixed?.all (· == reg3.toNat)
    | some (reg3, .mem _) => d.key.modIs3? == some false && d.key.regFixed?.all (· == reg3.toNat)
  let spineOk := match p.spine with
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
      !r4 && !v4 && !z && vl == 2#2 && !bcrc && aaa == 0#3
  let dfOk := !(d.hasDf64 || d.hasForce64) ||
    ((match p.spine with | .legacy true _ _ => false | _ => true) &&
      d.key.immShape != .simmz && d.key.immShape != .uimmv)
  (p.iclass == d.key.iclass) &&
  (p.opcodes == d.key.opcodes) &&
  (p.srm?.map Prod.fst == d.key.srmBase?) &&
  modOk &&
  spineOk &&
  dfOk &&
  immOk

public structure ScanMono (st stEnd : PatScanState) : Prop where
  opPrefix : ∃ extra, stEnd.opcodes = st.opcodes ++ extra
  opFrozen : (st.srmBase?.isSome || st.modIs3?.isSome || st.seenModrmNt ||
    st.immShape != .none) → stEnd.opcodes = st.opcodes
  srmEq : st.srmBase?.isSome → stEnd.srmBase? = st.srmBase?
  srmFrozen : (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) →
    stEnd.srmBase? = st.srmBase?
  modEq : st.modIs3?.isSome → stEnd.modIs3? = st.modIs3? ∧ stEnd.regFixed? = st.regFixed?
  modFrozen : (st.srmBase?.isSome || st.seenModrmNt || st.immShape != .none) →
    stEnd.modIs3? = st.modIs3? ∧ stEnd.regFixed? = st.regFixed?
  modrmNt : st.seenModrmNt → stEnd.seenModrmNt = true
  modrmNtFrozen : st.immShape != .none → stEnd.seenModrmNt = st.seenModrmNt
  immEq : st.immShape != .none → stEnd.immShape = st.immShape
  df64 : st.hasDf64 → stEnd.hasDf64 = true
  force64 : st.hasForce64 → stEnd.hasForce64 = true
  vex : st.seenVex → stEnd.seenVex = true
  evex : st.seenEvex → stEnd.seenEvex = true
  req66 : st.req66?.isSome → stEnd.req66? = st.req66?
  rep0 : st.seenRep0 → stEnd.seenRep0 = true ∧ stEnd.reqF3 = false
  repNot3 : st.reqNotF3 → stEnd.reqNotF3 = true ∧ stEnd.reqF3 = false
  reqF3 : st.reqF3 → stEnd.reqF3 = true
  rexW : st.reqRexW?.isSome → stEnd.reqRexW? = st.reqRexW?
  reqMap : st.reqMap?.isSome → stEnd.reqMap? = st.reqMap?
  vexPp : st.seenVexPp → stEnd.seenVexPp = true ∧ stEnd.vexPp = st.vexPp
  vexVl : st.seenVexVl → stEnd.seenVexVl = true ∧ stEnd.vexVl = st.vexVl
  novsr : st.reqNovsr → stEnd.reqNovsr = true
  noRexB : st.reqNoRexB → stEnd.reqNoRexB = true
  immune66 : st.seenImmune66 → stEnd.seenImmune66 = true
  refining66 : st.seenRefining66 → stEnd.seenRefining66 = true

private theorem applyGuardState_modrmNt {st st1 : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat}
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hg : applyGuardState st fld op v = some st1) :
    st1.seenModrmNt = true → st1.modIs3?.isSome = true := by
  intro hm1
  pm_elim_some hg
  all_goals first
    | (injection hg with hg; subst hg; exact hmnt hm1)
    | (cases hq : st.reqMap? with
       | none => rw [hq] at hg; injection hg with hg; subst hg; exact hmnt hm1
       | some m0 =>
         rw [hq] at hg; dsimp only at hg
         by_cases hm : (v == m0) = true
         · rw [ite_eq_left hm] at hg; injection hg with hg; subst hg; exact hmnt hm1
         · rw [ite_eq_right hm] at hg; cases hg)

private theorem applyGuardState_mono {st st1 stEnd : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat}
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hg : applyGuardState st fld op v = some st1)
    (hnb1 : !((st1.seenRep0 || st1.reqNotF3) && st1.reqF3) = true → ScanMono st1 stEnd) :
    ScanMono st stEnd := by
  pm_elim_some hg
  · injection hg with hg; subst hg; exact hnb1 hnb
  · injection hg with hg; subst hg; exact hnb1 hnb
  · injection hg with hg; subst hg; exact hnb1 hnb
  · injection hg with hg; subst hg; exact hnb1 hnb
  · injection hg with hg; subst hg; exact hnb1 hnb
  · injection hg with hg; subst hg; exact hnb1 hnb
  · injection hg with hg; subst hg
    have ih := hnb1 hnb; exact { ih with noRexB := fun _ => ih.noRexB rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 hnb
    refine { ih with req66 := fun hsome => ?_ }
    have heq := ih.req66 rfl
    cases hq : st.req66? with
    | none => simp [hq] at hsome
    | some b => cases b <;> simp [hq] at hc heq ⊢; exact heq
  · injection hg with hg; subst hg
    have ih := hnb1 hnb
    refine { ih with req66 := fun hsome => ?_ }
    have heq := ih.req66 rfl
    cases hq : st.req66? with
    | none => simp [hq] at hsome
    | some b => cases b <;> simp [hq] at hc heq ⊢; exact heq
  · injection hg with hg; subst hg
    have ih := hnb1 (by simp [hc])
    exact { ih with rep0 := fun _ => ih.rep0 rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 (by
      simp only [Bool.or_eq_true, not_or] at hc
      simp [hc])
    exact { ih with reqF3 := fun _ => ih.reqF3 rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 (by simp [hc])
    exact { ih with repNot3 := fun _ => ih.repNot3 rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 hnb
    refine { ih with rexW := fun hsome => ?_ }
    have heq := ih.rexW rfl
    cases hq : st.reqRexW? with
    | none => simp [hq] at hsome
    | some b => cases b <;> simp [hq] at hc heq ⊢; exact heq
  · injection hg with hg; subst hg
    have ih := hnb1 hnb
    refine { ih with rexW := fun hsome => ?_ }
    have heq := ih.rexW rfl
    cases hq : st.reqRexW? with
    | none => simp [hq] at hsome
    | some b => cases b <;> simp [hq] at hc heq ⊢; exact heq
  · injection hg with hg; subst hg
    have ih := hnb1 hnb; exact { ih with vex := fun _ => ih.vex rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 hnb; exact { ih with evex := fun _ => ih.evex rfl }
  · cases hq : st.reqMap? with
    | some m0 =>
      rw [hq] at hg; dsimp only at hg
      by_cases hm : (v == m0) = true
      · rw [ite_eq_left hm] at hg; injection hg with hg; subst hg; exact hnb1 hnb
      · rw [ite_eq_right hm] at hg; cases hg
    | none =>
      rw [hq] at hg; injection hg with hg; subst hg
      have ih := hnb1 hnb
      exact { ih with reqMap := fun hsome => by simp [hq] at hsome }
  · injection hg with hg; subst hg
    have ih := hnb1 hnb
    refine { ih with vexPp := fun hs => ?_ }
    have ⟨h1, h2⟩ := ih.vexPp rfl
    simp only [bne_iff_ne, hs, Bool.true_and, Decidable.not_not] at hc
    exact ⟨h1, h2.trans hc.symm⟩
  · injection hg with hg; subst hg
    have ih := hnb1 hnb
    refine { ih with vexVl := fun hs => ?_ }
    have ⟨h1, h2⟩ := ih.vexVl rfl
    simp only [Bool.or_eq_true, not_or, bne_iff_ne, hs, Bool.true_and,
      Decidable.not_not] at hc
    exact ⟨h1, h2.trans hc.2.symm⟩
  · injection hg with hg; subst hg
    have ih := hnb1 hnb; exact { ih with novsr := fun _ => ih.novsr rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 hnb; exact { ih with novsr := fun _ => ih.novsr rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 hnb
    exact { ih with evex := fun _ => ih.evex rfl, novsr := fun _ => ih.novsr rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 hnb; exact { ih with evex := fun _ => ih.evex rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 hnb; exact { ih with evex := fun _ => ih.evex rfl }
  · injection hg with hg; subst hg
    have ih := hnb1 hnb; exact { ih with evex := fun _ => ih.evex rfl }

private theorem bool_false_of_not_true {b : Bool} (h : ¬b = true) : !b = true := by
  cases b <;> simp at h ⊢

private theorem scanPatToks_brec_eq (xs : List XedPatTok) :
    List.rec (motive := fun l =>
        (PatScanState → Option PatScanState) ×'
          List.below (motive := fun _ => PatScanState → Option PatScanState) l)
      ⟨scanPatToks._f [] .unit, .unit⟩
      (fun head tail ih => ⟨scanPatToks._f (head :: tail) ih, ih⟩) xs =
    List.brecOn.go (motive := fun _ => PatScanState → Option PatScanState) xs scanPatToks._f :=
  rfl

private theorem scanPatToks_go_fst {xs : List XedPatTok} {s stEnd : PatScanState}
    (h : (List.brecOn.go (motive := fun _ => PatScanState → Option PatScanState)
      xs scanPatToks._f).1 s = some stEnd) :
    scanPatToks s xs = some stEnd := by
  delta scanPatToks List.brecOn; exact h

private theorem scanPatToks_bits_elim_priv {st stEnd : PatScanState}
    {bs : List XedBitVal} {rest : List XedPatTok}
    (h : scanPatToks st (.bits bs :: rest) = some stEnd) :
    (∃ b, bits8ToByte? bs = some b ∧
      !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt) = true ∧
      scanPatToks { st with opcodes := st.opcodes ++ [b] } rest = some stEnd) ∨
    (∃ hi rest2, bits8ToByte? bs = none ∧ bits5ToNat? bs = some hi ∧
      rest = .capture "SRM" [.wild, .wild, .wild] :: rest2 ∧
      !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none) = true ∧
      scanPatToks { st with srmBase? := some (UInt8.ofNat (hi * 8)) } rest2 = some stEnd) ∨
    (∃ hi rest2, bits8ToByte? bs = none ∧ bits5ToNat? bs = some hi ∧
      rest = .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2 ∧
      !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt) = true ∧
      scanPatToks { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] }
        rest2 = some stEnd) := by
  pm_elim_some h
  cases hb : bits8ToByte? bs with
  | some b =>
    rw [hb] at h
    pm_elim_some h
    try dsimp only at h
    rw [scanPatToks_brec_eq] at h
    exact Or.inl ⟨b, rfl, bool_false_of_not_true hc, scanPatToks_go_fst h⟩
  | none =>
    rw [hb] at h
    pm_elim_some h
    · cases h5s : bits5ToNat? bs with
      | none => rw [h5s] at h; cases h
      | some hi =>
        rw [h5s] at h
        pm_elim_some h
        try dsimp only at h
        rw [scanPatToks_brec_eq] at h
        exact Or.inr (Or.inr ⟨hi, _, rfl, rfl, rfl, bool_false_of_not_true hc,
          scanPatToks_go_fst h⟩)
    · cases h5s : bits5ToNat? bs with
      | none => rw [h5s] at h; cases h
      | some hi =>
        rw [h5s] at h
        pm_elim_some h
        try dsimp only at h
        rw [scanPatToks_brec_eq] at h
        exact Or.inr (Or.inl ⟨hi, _, rfl, rfl, rfl, bool_false_of_not_true hc,
          scanPatToks_go_fst h⟩)

public theorem scanPatToks_bits_elim {st stEnd : PatScanState}
    {bs : List XedBitVal} {rest : List XedPatTok}
    (h : scanPatToks st (.bits bs :: rest) = some stEnd) :
    (∃ b, bits8ToByte? bs = some b ∧
      !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt) = true ∧
      scanPatToks { st with opcodes := st.opcodes ++ [b] } rest = some stEnd) ∨
    (∃ hi rest2, bits8ToByte? bs = none ∧ bits5ToNat? bs = some hi ∧
      rest = .capture "SRM" [.wild, .wild, .wild] :: rest2 ∧
      !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none) = true ∧
      scanPatToks { st with srmBase? := some (UInt8.ofNat (hi * 8)) } rest2 = some stEnd) ∨
    (∃ hi rest2, bits8ToByte? bs = none ∧ bits5ToNat? bs = some hi ∧
      rest = .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2 ∧
      !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt) = true ∧
      scanPatToks { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] }
        rest2 = some stEnd) :=
  scanPatToks_bits_elim_priv h

private theorem scanPatToks_capture_elim_priv {st stEnd : PatScanState} {fld : String}
    {bs : List XedBitVal} {rest : List XedPatTok}
    (h : scanPatToks st (.capture fld bs :: rest) = some stEnd) :
    (∃ mid rp rest2 rf,
      (mid = [] ∨ mid = [.guard "BCRC" .eq 0, .guard "UBIT" .eq 1]) ∧
      fld = "MOD" ∧ bs = [.b1, .b1] ∧
      rest = .guard "MOD" .eq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]] ++ rest2 ∧
      !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
      parseRegPat? rp = some rf ∧
      scanPatToks { st with
        seenEvex := st.seenEvex || !mid.isEmpty
        modIs3? := some true, regFixed? := rf } rest2 = some stEnd) ∨
    (∃ mid rp rest2 rf,
      (mid = [] ∨ mid = [.guard "UBIT" .eq 1]) ∧
      fld = "MOD" ∧ bs = [.wild, .wild] ∧
      rest = .guard "MOD" .neq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]] ++ rest2 ∧
      !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
      parseRegPat? rp = some rf ∧
      scanPatToks { st with
        seenEvex := st.seenEvex || !mid.isEmpty
        modIs3? := some false, regFixed? := rf } rest2 = some stEnd) := by
  pm_elim_some h
  · dsimp only [bind, Option.bind] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨rf, hp, hrec⟩
    try dsimp only at hrec
    rw [scanPatToks_brec_eq] at hrec
    exact Or.inl ⟨[], _, _, rf, Or.inl rfl, rfl, rfl, rfl,
      bool_false_of_not_true hc, hp, by simpa using scanPatToks_go_fst hrec⟩
  · dsimp only [bind, Option.bind] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨rf, hp, hrec⟩
    try dsimp only at hrec
    rw [scanPatToks_brec_eq] at hrec
    exact Or.inl ⟨[.guard "BCRC" .eq 0, .guard "UBIT" .eq 1], _, _, rf, Or.inr rfl, rfl, rfl, rfl,
      bool_false_of_not_true hc, hp, by simpa using scanPatToks_go_fst hrec⟩
  · dsimp only [bind, Option.bind] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨rf, hp, hrec⟩
    try dsimp only at hrec
    rw [scanPatToks_brec_eq] at hrec
    exact Or.inr ⟨[], _, _, rf, Or.inl rfl, rfl, rfl, rfl,
      bool_false_of_not_true hc, hp, by simpa using scanPatToks_go_fst hrec⟩
  · dsimp only [bind, Option.bind] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨rf, hp, hrec⟩
    try dsimp only at hrec
    rw [scanPatToks_brec_eq] at hrec
    exact Or.inr ⟨[.guard "UBIT" .eq 1], _, _, rf, Or.inr rfl, rfl, rfl, rfl,
      bool_false_of_not_true hc, hp, by simpa using scanPatToks_go_fst hrec⟩

public theorem scanPatToks_capture_elim {st stEnd : PatScanState} {fld : String}
    {bs : List XedBitVal} {rest : List XedPatTok}
    (h : scanPatToks st (.capture fld bs :: rest) = some stEnd) :
    (∃ mid rp rest2 rf,
      (mid = [] ∨ mid = [.guard "BCRC" .eq 0, .guard "UBIT" .eq 1]) ∧
      fld = "MOD" ∧ bs = [.b1, .b1] ∧
      rest = .guard "MOD" .eq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]] ++ rest2 ∧
      !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
      parseRegPat? rp = some rf ∧
      scanPatToks { st with
        seenEvex := st.seenEvex || !mid.isEmpty
        modIs3? := some true, regFixed? := rf } rest2 = some stEnd) ∨
    (∃ mid rp rest2 rf,
      (mid = [] ∨ mid = [.guard "UBIT" .eq 1]) ∧
      fld = "MOD" ∧ bs = [.wild, .wild] ∧
      rest = .guard "MOD" .neq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]] ++ rest2 ∧
      !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true ∧
      parseRegPat? rp = some rf ∧
      scanPatToks { st with
        seenEvex := st.seenEvex || !mid.isEmpty
        modIs3? := some false, regFixed? := rf } rest2 = some stEnd) :=
  scanPatToks_capture_elim_priv h

private theorem scanPatToks_mono_priv :
    ∀ {st : PatScanState} {toks : List XedPatTok} {stEnd : PatScanState},
      !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd →
      ScanMono st stEnd
  | st, [], stEnd, hnb, _, h => by
    change some st = some stEnd at h; injection h with h; subst h
    refine ⟨⟨[], by simp⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
      fun _ => ⟨rfl, rfl⟩, id, fun _ => rfl, fun _ => rfl, id, id, id, id, fun _ => rfl,
      fun h0 => ⟨h0, ?_⟩, fun h0 => ⟨h0, ?_⟩, id, fun _ => rfl, fun _ => rfl,
      fun h0 => ⟨h0, rfl⟩, fun h0 => ⟨h0, rfl⟩, id, id, id, id⟩
    · simp only [h0, Bool.true_or, Bool.true_and, Bool.not_eq_true'] at hnb; exact hnb
    · simp only [h0, Bool.or_true, Bool.true_and, Bool.not_eq_true'] at hnb; exact hnb
  | st, tok :: rest, stEnd, hnb, hmnt, h => by
    cases tok with
    | guard fld op v =>
      change ((applyGuardState st fld op v).bind fun st' => scanPatToks st' rest) = some stEnd at h
      cases hg : applyGuardState st fld op v with
      | none => rw [hg] at h; cases h
      | some st1 =>
        rw [hg] at h; dsimp only [Option.bind] at h
        have hmnt1 := applyGuardState_modrmNt hmnt hg
        exact applyGuardState_mono hnb hg (fun hnb1 => scanPatToks_mono_priv hnb1 hmnt1 h)
    | bits bs =>
      rcases scanPatToks_bits_elim_priv h with
        ⟨b, _, hok, hrec⟩ | ⟨hi, rest2, _, _, _, hok, hrec⟩ | ⟨hi, rest2, _, _, _, hok, hrec⟩
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        rcases ih.opPrefix with ⟨ex, hex⟩
        exact { ih with
          opPrefix := ⟨b :: ex, by simpa [List.append_assoc] using hex⟩
          opFrozen := fun hbad => by
            exfalso
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hok hbad
            rcases hbad with ((h1 | h2) | h3) | h4 <;> simp_all }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        have hopEq := ih.opFrozen (by simp)
        have hmodEq := ih.modFrozen (by simp)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, not_or] at hok
        exact { ih with
          opPrefix := ⟨[], by simpa using hopEq⟩
          opFrozen := fun _ => hopEq
          srmEq := fun hsrm => absurd hsrm hok.1.1
          srmFrozen := fun hbad => by
            exfalso
            simp only [Bool.or_eq_true] at hbad
            rcases hbad with (h1 | h2) | h3
            · exact hok.1.2 h1
            · exact hok.1.2 (hmnt h2)
            · exact hok.2 h3
          modEq := fun _ => hmodEq
          modFrozen := fun _ => hmodEq
          modrmNtFrozen := fun him => absurd him hok.2 }
      · have ih := (scanPatToks_mono_priv · · hrec) hnb hmnt
        rcases ih.opPrefix with ⟨ex, hex⟩
        exact { ih with
          opPrefix := ⟨UInt8.ofNat (hi * 8) :: ex, by simpa [List.append_assoc] using hex⟩
          opFrozen := fun hbad => by
            exfalso
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hok hbad
            rcases hbad with ((h1 | h2) | h3) | h4 <;> simp_all }
    | capture fld bs =>
      rcases scanPatToks_capture_elim_priv h with
        ⟨mid, rp, rest2, rf, hmid, _, _, hrest, hok, _, hrec⟩ |
        ⟨mid, rp, rest2, rf, hmid, _, _, hrest, hok, _, hrec⟩
      · have ih : ScanMono { st with
            seenEvex := st.seenEvex || !mid.isEmpty
            modIs3? := some true, regFixed? := rf } stEnd := by
          rcases hmid with rfl | rfl <;>
            (subst hrest; exact scanPatToks_mono_priv hnb (fun _ => rfl) hrec)
        have hopEq := ih.opFrozen (by simp)
        have hsrmEq := ih.srmFrozen (by simp)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, not_or] at hok
        exact { ih with
          evex := fun hev => ih.evex (by simp [hev])
          opPrefix := ⟨[], by simpa using hopEq⟩
          opFrozen := fun _ => hopEq
          srmEq := fun _ => hsrmEq
          srmFrozen := fun _ => hsrmEq
          modEq := fun hmod => absurd hmod hok.1.1
          modFrozen := fun hbad => by
            exfalso
            simp only [Bool.or_eq_true] at hbad
            rcases hbad with (h1 | h2) | h3
            · exact hok.1.2 h1
            · exact hok.1.1 (hmnt h2)
            · exact hok.2 h3
          modrmNtFrozen := fun him => absurd him hok.2 }
      · have ih : ScanMono { st with
            seenEvex := st.seenEvex || !mid.isEmpty
            modIs3? := some false, regFixed? := rf } stEnd := by
          rcases hmid with rfl | rfl <;>
            (subst hrest; exact scanPatToks_mono_priv hnb (fun _ => rfl) hrec)
        have hopEq := ih.opFrozen (by simp)
        have hsrmEq := ih.srmFrozen (by simp)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, not_or] at hok
        exact { ih with
          evex := fun hev => ih.evex (by simp [hev])
          opPrefix := ⟨[], by simpa using hopEq⟩
          opFrozen := fun _ => hopEq
          srmEq := fun _ => hsrmEq
          srmFrozen := fun _ => hsrmEq
          modEq := fun hmod => absurd hmod hok.1.1
          modFrozen := fun hbad => by
            exfalso
            simp only [Bool.or_eq_true] at hbad
            rcases hbad with (h1 | h2) | h3
            · exact hok.1.2 h1
            · exact hok.1.1 (hmnt h2)
            · exact hok.2 h3
          modrmNtFrozen := fun him => absurd him hok.2 }
    | nt nm =>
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
        | none => none) = some stEnd at h
      by_cases h1 : nm = "MODRM"
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at h
        by_cases hok : (st.modIs3? != some false || st.seenModrmNt || st.immShape != .none) = true
        · rw [ite_eq_left hok] at h; cases h
        · rw [ite_eq_right hok] at h
          simp only [Bool.or_eq_true] at hok
          have hmodF : st.modIs3? = some false := by
            cases hm : st.modIs3? with
            | none => simp [hm] at hok
            | some b => cases b <;> simp [hm] at hok ⊢
          have ih := scanPatToks_mono_priv (st := { st with seenModrmNt := true })
            hnb (fun _ => by rw [hmodF]; rfl) h
          have hopEq := ih.opFrozen (by simp)
          have hsrmEq := ih.srmFrozen (by simp)
          have hmodEq := ih.modEq (by simp [hmodF])
          exact { ih with
            opPrefix := ⟨[], by simpa using hopEq⟩
            opFrozen := fun _ => hopEq
            srmEq := fun _ => hsrmEq
            srmFrozen := fun _ => hsrmEq
            modEq := fun _ => hmodEq
            modFrozen := fun _ => hmodEq
            modrmNt := fun hnt => by simp [hnt] at hok
            modrmNtFrozen := fun him => by simp [him] at hok }
      · have h1b : (nm == "MODRM") = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h2 : nm = "DF64"
        · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at h
          have ih := scanPatToks_mono_priv (st := { st with hasDf64 := true }) hnb hmnt h
          exact { ih with df64 := fun _ => ih.df64 rfl }
        · have h2b : (nm == "DF64") = false := beq_false_of_ne h2
          simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h3 : nm = "FORCE64"
          · subst h3; simp only [beq_self_eq_true, ↓reduceIte] at h
            have ih := scanPatToks_mono_priv (st := { st with hasForce64 := true }) hnb hmnt h
            exact { ih with force64 := fun _ => ih.force64 rfl }
          · have h3b : (nm == "FORCE64") = false := beq_false_of_ne h3
            simp only [h3b, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h4 : nm = "IMMUNE66"
            · subst h4; simp only [beq_self_eq_true, ↓reduceIte] at h
              have ih := scanPatToks_mono_priv (st := { st with seenImmune66 := true }) hnb hmnt h
              exact { ih with immune66 := fun _ => ih.immune66 rfl }
            · have h4b : (nm == "IMMUNE66") = false := beq_false_of_ne h4
              simp only [h4b, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h4r : (nm == "REFINING66" || nm == "IGNORE66") = true
              · simp only [h4r, ↓reduceIte] at h
                have ih := scanPatToks_mono_priv
                  (st := { st with seenRefining66 := true }) hnb hmnt h
                exact { ih with refining66 := fun _ => ih.refining66 rfl }
              · have h4rf : (nm == "REFINING66" || nm == "IGNORE66") = false :=
                  Bool.eq_false_iff.mpr h4r
                simp only [h4rf, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h5 : nm = "IMMUNE66_LOOP64"
                · subst h5; simp only [beq_self_eq_true, ↓reduceIte] at h
                  cases hdf : st.hasDf64
                  · rw [hdf] at h; cases h
                  · rw [hdf, show (!true) = false from rfl, ite_eq_right Bool.false_ne_true] at h
                    exact scanPatToks_mono_priv hnb hmnt h
                · have h5b : (nm == "IMMUNE66_LOOP64") = false := beq_false_of_ne h5
                  simp only [h5b, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hbh :
                      (nm == "BRANCH_HINT" || nm == "CET_NO_TRACK" || nm == "REMOVE_SEGMENT") = true
                  · rw [ite_eq_left hbh] at h; exact scanPatToks_mono_priv hnb hmnt h
                  · rw [ite_eq_right hbh] at h
                    by_cases he32 : nm = "ESIZE_32_BITS"
                    · subst he32; simp only [beq_self_eq_true, ↓reduceIte] at h
                      have ih := scanPatToks_mono_priv
                        (st := { st with seenEvex := true, evexEsize := 32 }) hnb hmnt h
                      exact { ih with evex := fun _ => ih.evex rfl }
                    · have he32b : (nm == "ESIZE_32_BITS") = false := beq_false_of_ne he32
                      simp only [he32b, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases he64 : nm = "ESIZE_64_BITS"
                      · subst he64; simp only [beq_self_eq_true, ↓reduceIte] at h
                        have ih := scanPatToks_mono_priv
                          (st := { st with seenEvex := true, evexEsize := 64 }) hnb hmnt h
                        exact { ih with evex := fun _ => ih.evex rfl }
                      · have he64b : (nm == "ESIZE_64_BITS") = false := beq_false_of_ne he64
                        simp only [he64b, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases hnf : (nm == "NELEM_FULL" || nm == "NELEM_FULLMEM") = true
                        · simp only [hnf, ↓reduceIte] at h
                          let ne := if st.evexEsize == 64 then 8 else 16
                          have ih := scanPatToks_mono_priv
                            (st := { st with seenEvex := true, evexNelem := ne }) hnb hmnt h
                          exact { ih with evex := fun _ => ih.evex rfl }
                        · have hnfb : (nm == "NELEM_FULL" || nm == "NELEM_FULLMEM") = false :=
                            Bool.eq_false_iff.mpr hnf
                          simp only [hnfb, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases hno : nm = "NELEM_ONE"
                          · subst hno; simp only [beq_self_eq_true, ↓reduceIte] at h
                            have ih := scanPatToks_mono_priv
                              (st := { st with seenEvex := true, evexNelem := 1 }) hnb hmnt h
                            exact { ih with evex := fun _ => ih.evex rfl }
                          · have hnob : (nm == "NELEM_ONE") = false := beq_false_of_ne hno
                            simp only [hnob, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases hnt4 : nm = "NELEM_TUPLE4"
                            · subst hnt4; simp only [beq_self_eq_true, ↓reduceIte] at h
                              have ih := scanPatToks_mono_priv
                                (st := { st with seenEvex := true, evexNelem := 4 }) hnb hmnt h
                              exact { ih with evex := fun _ => ih.evex rfl }
                            · have hnt4b : (nm == "NELEM_TUPLE4") = false := beq_false_of_ne hnt4
                              simp only [hnt4b, Bool.false_eq_true, ↓reduceIte] at h
                              cases hni : ntImmShape? nm with
                              | none => rw [hni] at h; cases h
                              | some ish =>
                                rw [hni] at h; dsimp only at h
                                by_cases himm : st.immShape = .none
                                · have himmF : (st.immShape != .none) = false := by simp [himm]
                                  simp only [himmF, Bool.false_eq_true, ↓reduceIte] at h
                                  have hishNe : ish ≠ .none := by
                                    pm_elim_some hni
                                    all_goals (injection hni with hni; subst hni; decide)
                                  have ih := scanPatToks_mono_priv
                                    (st := { st with immShape := ish }) hnb hmnt h
                                  have hopEq := ih.opFrozen (by simp [hishNe])
                                  have hsrmEq := ih.srmFrozen (by simp [hishNe])
                                  have hmodEq := ih.modFrozen (by simp [hishNe])
                                  have hntEq := ih.modrmNtFrozen (by simp [hishNe])
                                  exact { ih with
                                    opPrefix := ⟨[], by simpa using hopEq⟩
                                    opFrozen := fun _ => hopEq
                                    srmEq := fun _ => hsrmEq
                                    srmFrozen := fun _ => hsrmEq
                                    modEq := fun _ => hmodEq
                                    modFrozen := fun _ => hmodEq
                                    modrmNtFrozen := fun _ => hntEq
                                    immEq := fun hbad => by simp [himm] at hbad }
                                · have himmT : (st.immShape != .none) = true := by simp [himm]
                                  simp only [himmT, ↓reduceIte] at h; cases h

public theorem scanPatToks_mono :
    ∀ {st : PatScanState} {toks : List XedPatTok} {stEnd : PatScanState},
      !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd →
      ScanMono st stEnd :=
  @scanPatToks_mono_priv

@[expose] public def spineFieldNames : List String :=
  [ "MODE", "REX2", "REXB4", "LOCK", "ASZ", "SEG_OVD", "LZCNT", "TZCNT", "OSZ", "PREFIX66",
    "REP", "REX", "REXW", "REXR", "REXX", "REXB", "VEXVALID", "MAP", "VEX_PREFIX",
    "VL", "VEXDEST3", "VEXDEST210", "REXR4", "UBIT", "ZEROING", "BCRC", "VEXDEST4", "MASK" ]

@[expose] public def SpineEnvInv (p : EncPacket) (checkEosz : Bool) (env : FieldEnv)
    (imm66 : Bool := false) : Prop :=
  env.get "MODE" = 2 ∧ (env.get "REX2" = 0 ∧ env.get "REXB4" = 0) ∧
  (env.get "LOCK" = 0 ∧ env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0) ∧
  env.get "LZCNT" = 1 ∧ env.get "TZCNT" = 1 ∧
  (checkEosz → env.get "EOSZ" =
    (if imm66 && env.get "REXW" == 0 then 2 else expectedEosz p.spine)) ∧
  match p.spine with
  | .legacy h66 hF3 rex? =>
    env.get "VEXVALID" = 0 ∧ env.get "MAP" = expectedLegacyMap p.opcodes ∧
    env.get "VEX_PREFIX" = 0 ∧
    (env.get "VL" = 0 ∧ env.get "PREFIX66" = (if h66 then 1 else 0)) ∧
    env.get "OSZ" = (if !imm66 && h66 then 1 else 0) ∧
    env.get "REP" = (if hF3 then 3 else 0) ∧
    env.get "REX" = (if rex?.isSome then 1 else 0) ∧
    match rex? with
    | none =>
      env.get "REXW" = 0 ∧ env.get "REXR" = 0 ∧ env.get "REXX" = 0 ∧ env.get "REXB" = 0
    | some (w, r, x, b) =>
      env.get "REXW" = (if w then 1 else 0) ∧
      env.get "REXR" = (if r then 1 else 0) ∧
      env.get "REXX" = (if x then 1 else 0) ∧
      env.get "REXB" = (if b then 1 else 0)
  | .vex3 r x b mmmmm w vvvv pp =>
    env.get "VEXVALID" = 1 ∧ env.get "MAP" = mmmmm.toNat ∧
    (env.get "VL" = 0 ∧ env.get "PREFIX66" = 0) ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧ env.get "REX" = 0 ∧
    env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
    env.get "REXW" = (if w then 1 else 0) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8
  | .vexAvx r x b mmmmm w vvvv l pp =>
    env.get "VEXVALID" = 1 ∧ env.get "MAP" = mmmmm.toNat ∧
    (env.get "VL" = (if l then 1 else 0) ∧ env.get "PREFIX66" = 0) ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧ env.get "REX" = 0 ∧
    env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
    env.get "REXW" = (if w then 1 else 0) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8
  | .evex r r4 x b map w vvvv v4 pp z vl bcrc aaa =>
    env.get "VEXVALID" = 2 ∧ env.get "MAP" = map.toNat ∧
    (env.get "VL" = vl.toNat ∧ env.get "PREFIX66" = 0) ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧ env.get "REX" = 0 ∧
    env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
    env.get "REXW" = (if w then 1 else 0) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXR4" = (if r4 then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8 ∧
    env.get "VEXDEST4" = (if v4 then 1 else 0) ∧
    env.get "UBIT" = 1 ∧
    env.get "ZEROING" = (if z then 1 else 0) ∧
    env.get "BCRC" = (if bcrc then 1 else 0) ∧
    env.get "MASK" = aaa.toNat

private theorem spineEnvInv_set_priv {p : EncPacket} {ce imm66 : Bool} {env : FieldEnv}
    (h : SpineEnvInv p ce env imm66) {k : String} (hk : k ∉ spineFieldNames)
    (he : ce = true → k ≠ "EOSZ") (v : Nat) :
    SpineEnvInv p ce (env.set k v) imm66 := by
  have hk' : ∀ f ∈ spineFieldNames, f ≠ k := fun f hf heq => hk (heq ▸ hf)
  have hget : ∀ f ∈ spineFieldNames, (env.set k v).get f = env.get f :=
    fun f hf => FieldEnv.get_set_ne env (hk' f hf) v
  have hEOSZ : ce → (env.set k v).get "EOSZ" = env.get "EOSZ" :=
    fun hce => FieldEnv.get_set_ne env (Ne.symm (he hce)) v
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

public theorem spineEnvInv_set {p : EncPacket} {ce imm66 : Bool} {env : FieldEnv}
    (h : SpineEnvInv p ce env imm66) {k : String} (hk : k ∉ spineFieldNames)
    (he : ce = true → k ≠ "EOSZ") (v : Nat) :
    SpineEnvInv p ce (env.set k v) imm66 :=
  spineEnvInv_set_priv h hk he v

private theorem expectedLegacyMap_cons_ne {b0 : UInt8} (hne : b0 ≠ 0x0F) (brest : List UInt8) :
    expectedLegacyMap (b0 :: brest) = 0 := by
  pm_reduce_eq_lhs
  rw [dite_eq_right hne]

private theorem and_left_of_true {a b : Bool} (h : (a && b) = true) : a = true :=
  ((Bool.and_eq_true a b).mp h).1

private theorem validPacket_legacy_headOk {p : EncPacket} {h66 hF3 : Bool}
    {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy h66 hF3 rex?) (hval : validPacket p = true) :
    (match p.opcodes, p.srm? with
      | b0 :: brest, _ =>
        isOpcodeHeadByte b0 &&
        (if b0 == 0x0F && brest.isEmpty then
          match p.srm? with
          | some (base, r) =>
            let b1 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
            b1 != 0x38 && b1 != 0x3A
          | none => false
        else true)
      | [], some (base, r) =>
        let b0 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
        isOpcodeHeadByte b0 && b0 != 0x0F
      | [], none => false) = true := by
  have h1 := and_left_of_true (and_left_of_true (and_left_of_true hval))
  rw [hsp] at h1
  exact and_left_of_true h1

private theorem peekLegacyMap_of_validPacket {p : EncPacket} {tail : List UInt8}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy h66 hF3 rex?) (hval : validPacket p = true) :
    peekLegacyMap (ByteArray.mk (encodePacket p ++ tail).toArray)
      (encodeSpine p.spine).length = some (expectedLegacyMap p.opcodes) := by
  have henc : encodePacket p ++ tail =
      encodeSpine p.spine ++
        (p.opcodes ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
          (encodeImm p.imm ++ tail))))) := by
    rw [encodePacket_split]; simp only [List.append_assoc]
  rw [henc]
  have hhead := validPacket_legacy_headOk hsp hval
  cases hop : p.opcodes with
  | nil =>
    rw [hop] at hhead
    cases hsrm : p.srm? with
    | none => rw [hsrm] at hhead; cases hhead
    | some sr =>
      rw [hsrm] at hhead
      rcases sr with ⟨base, r⟩
      dsimp only at hhead
      simp only [Bool.and_eq_true, bne_iff_ne] at hhead
      have hrb0 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++
          ([] ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
            (encodeImm p.imm ++ tail)))))).toArray) (encodeSpine p.spine).length =
          some (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) := by
        rw [readByteAt?_append_0]; dsimp only [srmBytes]; rw [hsrm]; rfl
      have hne0f : ((UInt8.ofNat (base.toNat + (regLo3 r).toNat)) == 0x0F) = false :=
        beq_false_of_ne hhead.2
      dsimp only [peekLegacyMap, expectedLegacyMap]
      rw [hrb0]; dsimp only
      rw [hne0f]; rfl
  | cons b0 brest =>
    have hrb0 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++
        ((b0 :: brest) ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
          (encodeImm p.imm ++ tail)))))).toArray) (encodeSpine p.spine).length = some b0 := by
      rw [readByteAt?_append_0]; rfl
    by_cases h0f : b0 = 0x0F
    · subst h0f
      cases brest with
      | nil =>
        rw [hop] at hhead
        have hhead2 := ((Bool.and_eq_true _ _).mp hhead).2
        rw [ite_eq_left (by decide)] at hhead2
        cases hsrm : p.srm? with
        | none => rw [hsrm] at hhead2; cases hhead2
        | some sr =>
          rw [hsrm] at hhead2
          rcases sr with ⟨base, r⟩
          dsimp only at hhead2
          simp only [Bool.and_eq_true, bne_iff_ne] at hhead2
          have hrb1 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++
              ((0x0F :: []) ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
                (encodeImm p.imm ++ tail)))))).toArray) ((encodeSpine p.spine).length + 1) =
              some (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) := by
            rw [readByteAt?_append_at]; dsimp only [srmBytes]; rw [hsrm]; rfl
          have hn38 : ((UInt8.ofNat (base.toNat + (regLo3 r).toNat)) == 0x38) = false :=
            beq_false_of_ne hhead2.1
          have hn3A : ((UInt8.ofNat (base.toNat + (regLo3 r).toNat)) == 0x3A) = false :=
            beq_false_of_ne hhead2.2
          delta peekLegacyMap; rw [hrb0]; dsimp only
          rw [show ((0x0F : UInt8) == 0x0F) = true from rfl, ite_eq_left rfl]
          rw [hrb1]; dsimp only
          rw [hn38, hn3A]; rfl
      | cons b1 brest2 =>
        have hrb1 : readByteAt? (ByteArray.mk (encodeSpine p.spine ++
            ((0x0F :: b1 :: brest2) ++ (srmBytes p ++ (modrmHeadBytes p ++ (modrmTailBytes p ++
              (encodeImm p.imm ++ tail)))))).toArray) ((encodeSpine p.spine).length + 1) =
            some b1 := by
          rw [readByteAt?_append_at]; rfl
        delta peekLegacyMap; rw [hrb0]; dsimp only
        rw [show ((0x0F : UInt8) == 0x0F) = true from rfl, ite_eq_left rfl]
        rw [hrb1]; dsimp only
        by_cases h38 : b1 = 0x38
        · subst h38; rfl
        · by_cases h3A : b1 = 0x3A
          · subst h3A
            rw [beq_false_of_ne h38]; rfl
          · rw [beq_false_of_ne h38, beq_false_of_ne h3A,
              ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
            apply congrArg some
            symm
            pm_reduce_eq_lhs
            rw [dite_eq_left (rfl : (0x0F : UInt8) = 0x0F)]
            pm_reduce_eq_lhs
            rw [dite_eq_right h38, dite_eq_right h3A]
    · have h0fb : (b0 == 0x0F) = false := beq_false_of_ne h0f
      rw [expectedLegacyMap_cons_ne h0f]
      delta peekLegacyMap; rw [hrb0]; dsimp only
      rw [h0fb]; rfl

private theorem decodeVex3_raw (p1 p2 : UInt8) :
    let n1 := p1.toNat
    let n2 := p2.toNat
    let env := decodeVex3 (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) p1 p2
    env.get "MODE" = 2 ∧ (env.get "REX2" = 0 ∧ env.get "REXB4" = 0) ∧
    (env.get "LOCK" = 0 ∧ env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0) ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧
    env.get "LZCNT" = 1 ∧ env.get "TZCNT" = 1 ∧
    env.get "EOSZ" = (if (n2 / 128) % 2 == 1 then 3 else 2) ∧
    env.get "VEXVALID" = 1 ∧ env.get "MAP" = n1 % 32 ∧
    env.get "REXW" = (n2 / 128) % 2 ∧
    env.get "REXR" = 1 - (n1 / 128) % 2 ∧
    env.get "REXX" = 1 - (n1 / 64) % 2 ∧
    env.get "REXB" = 1 - (n1 / 32) % 2 ∧
    env.get "VEXDEST3" = (((n2 / 8) % 16) / 8) % 2 ∧
    env.get "VEXDEST210" = ((n2 / 8) % 16) % 8 ∧
    env.get "VEX_PREFIX" = decodeVexPp (n2 % 4) ∧
    env.get "VL" = (n2 / 4) % 2 ∧ env.get "REX" = 0 ∧
    env.get "DISP" = 0 ∧ env.get "DISP_WIDTH" = 0 ∧
    env.get "PREFIX66" = 0 := by
  intro n1 n2 env
  dsimp only [n1, n2, env, decodeVex3, setLong64Sizes]
  simp only [FieldEnv.get_set_iff, FieldEnv.get_empty, beq_iff_eq, String.reduceEq,
    ↓reduceIte, beq_self_eq_true]
  exact ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial,
    trivial, by cases (p2.toNat / 128 % 2 == 1) <;> rfl,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩

private theorem vex_p1_arith {bR bX bB mm : Nat}
    (hR : bR < 2) (hX : bX < 2) (hB : bB < 2) (hM : mm < 32) :
    let v1 := bR * 128 + bX * 64 + bB * 32 + mm
    v1 < 256 ∧ v1 % 32 = mm ∧ (v1 / 128) % 2 = bR ∧
      (v1 / 64) % 2 = bX ∧ (v1 / 32) % 2 = bB := by
  omega

private theorem vex_p2_arith {bW vn bL ppn : Nat}
    (hV : vn < 16) (hP : ppn < 4) :
    let v2 := bW + (15 - vn) * 8 + bL + ppn
    (bW = 0 ∨ bW = 128) → (bL = 0 ∨ bL = 4) →
    v2 < 256 ∧ (v2 / 128) % 2 = bW / 128 ∧ (v2 / 8) % 16 = 15 - vn ∧
      (v2 / 4) % 2 = bL / 4 ∧ v2 % 4 = ppn := by
  omega

private theorem bool_inv_bit (b : Bool) :
    (if b then 0 else 1) < 2 ∧ 1 - (if b then 0 else 1) = (if b then 1 else 0) := by
  cases b <;> decide

private theorem decodeVex3_fields (r x b : Bool) (mmmmm : BitVec 5)
    (w : Bool) (vvvv : BitVec 4) (l : Bool) (pp : BitVec 2) :
    let env := decodeVex3
      (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1)
      (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
        (if b then 0 else 1) * 32 + mmmmm.toNat))
      (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 +
        (if l then 4 else 0) + pp.toNat))
    env.get "MODE" = 2 ∧ (env.get "REX2" = 0 ∧ env.get "REXB4" = 0) ∧
    (env.get "LOCK" = 0 ∧ env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0) ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧
    env.get "LZCNT" = 1 ∧ env.get "TZCNT" = 1 ∧
    env.get "EOSZ" = (if w then 3 else 2) ∧
    env.get "VEXVALID" = 1 ∧ env.get "MAP" = mmmmm.toNat ∧
    env.get "REXW" = (if w then 1 else 0) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8 ∧
    env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
    env.get "VL" = (if l then 1 else 0) ∧ env.get "REX" = 0 ∧
    env.get "DISP" = 0 ∧ env.get "DISP_WIDTH" = 0 := by
  intro env
  have ⟨hp1lt, hrm, hrr0, hrx0, hrb0⟩ := vex_p1_arith
    (bool_inv_bit r).1 (bool_inv_bit x).1 (bool_inv_bit b).1 mmmmm.isLt
  have hbW : (if w then 128 else 0) = 0 ∨ (if w then 128 else 0) = 128 := by cases w <;> decide
  have hbL : (if l then 4 else 0) = 0 ∨ (if l then 4 else 0) = 4 := by cases l <;> decide
  have ⟨hp2lt, hw0, hvraw, hvl0, hpp⟩ := vex_p2_arith (bW := if w then 128 else 0)
    (bL := if l then 4 else 0) vvvv.isLt pp.isLt hbW hbL
  have hraw := decodeVex3_raw
    (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + mmmmm.toNat))
    (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 +
      (if l then 4 else 0) + pp.toNat))
  dsimp only at hraw hp1lt hrm hrr0 hrx0 hrb0 hp2lt hw0 hvraw hvl0 hpp
  rw [toNat_ofNat_lt_256 hp1lt, toNat_ofNat_lt_256 hp2lt] at hraw
  rcases hraw with ⟨hm2, hrex2, hlock, hosz, hrep, hlz, htz, heosz, hvv, hmp, hrw, hrr, hrx, hrb,
    hv3, hv210, hvpp, hvl, hrex, hdisp, hdw, _⟩
  have hw1 : (if w then 128 else 0) / 128 = if w then 1 else 0 := by cases w <;> rfl
  have hl1 : (if l then 4 else 0) / 4 = if l then 1 else 0 := by cases l <;> rfl
  rw [hrm] at hmp
  rw [hrr0, (bool_inv_bit r).2] at hrr
  rw [hrx0, (bool_inv_bit x).2] at hrx
  rw [hrb0, (bool_inv_bit b).2] at hrb
  rw [hw0, hw1] at hrw heosz
  rw [hvraw] at hv3 hv210
  rw [hvl0, hl1] at hvl
  rw [hpp] at hvpp
  have heosz' : (if (if w then 1 else 0) == 1 then 3 else 2) = (if w then 3 else 2) := by
    cases w <;> rfl
  rw [heosz'] at heosz
  exact ⟨hm2, hrex2, hlock, hosz, hrep, hlz, htz, heosz, hvv, hmp, hrw, hrr, hrx, hrb,
    hv3, hv210, hvpp, hvl, hrex, hdisp, hdw⟩

private theorem decodeEvex_fields (r r4 x b : Bool) (map : BitVec 3) (w : Bool)
    (vvvv : BitVec 4) (v4 : Bool) (pp : BitVec 2)
    (z : Bool) (vl : BitVec 2) (bcrc : Bool) (aaa : BitVec 3) (hmap : map.toNat < 4) :
    let env := decodeEvex
      (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1)
      (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
        (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat))
      (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 + 4 + pp.toNat))
      (UInt8.ofNat ((if z then 128 else 0) + vl.toNat * 32 +
        (if bcrc then 16 else 0) + (if v4 then 0 else 1) * 8 + aaa.toNat))
    env.get "MODE" = 2 ∧ (env.get "REX2" = 0 ∧ env.get "REXB4" = 0) ∧
    (env.get "LOCK" = 0 ∧ env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0) ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧
    env.get "LZCNT" = 1 ∧ env.get "TZCNT" = 1 ∧
    env.get "EOSZ" = (if w then 3 else 2) ∧
    env.get "VEXVALID" = 2 ∧ env.get "MAP" = map.toNat ∧
    env.get "REXW" = (if w then 1 else 0) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXR4" = (if r4 then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8 ∧
    env.get "VEXDEST4" = (if v4 then 1 else 0) ∧
    env.get "UBIT" = 1 ∧
    env.get "VEX_PREFIX" = decodeVexPp pp.toNat ∧
    env.get "ZEROING" = (if z then 1 else 0) ∧
    env.get "VL" = vl.toNat ∧
    env.get "BCRC" = (if bcrc then 1 else 0) ∧
    env.get "MASK" = aaa.toNat ∧
    env.get "REX" = 0 ∧ env.get "PREFIX66" = 0 ∧
    env.get "DISP" = 0 ∧ env.get "DISP_WIDTH" = 0 := by
  intro env
  have hv := vvvv.isLt; have hp := pp.isLt; have hvl := vl.isLt; have ha := aaa.isLt
  have hp0lt : (if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat < 256 := by
    cases r <;> cases x <;> cases b <;> cases r4 <;> simp <;> omega
  have hp1lt : (if w then 128 else 0) + (15 - vvvv.toNat) * 8 + 4 + pp.toNat < 256 := by
    cases w <;> simp <;> omega
  have hp2lt : (if z then 128 else 0) + vl.toNat * 32 +
      (if bcrc then 16 else 0) + (if v4 then 0 else 1) * 8 + aaa.toNat < 256 := by
    cases z <;> cases bcrc <;> cases v4 <;> simp <;> omega
  have hp0n := toNat_ofNat_lt_256 hp0lt
  have hp1n := toNat_ofNat_lt_256 hp1lt
  have hp2n := toNat_ofNat_lt_256 hp2lt
  dsimp only [env, decodeEvex, setLong64Sizes]
  simp only [FieldEnv.get_set_iff, FieldEnv.get_empty, beq_iff_eq, String.reduceEq,
    ↓reduceIte, beq_self_eq_true, hp0n, hp1n, hp2n]
  refine ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial,
    trivial, ?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial, trivial, trivial, trivial⟩
  · cases w <;> simp <;> omega
  · cases r <;> cases x <;> cases b <;> cases r4 <;> simp <;> omega
  · cases w <;> simp <;> omega
  · cases r <;> cases x <;> cases b <;> cases r4 <;> simp <;> omega
  · cases r <;> cases x <;> cases b <;> cases r4 <;> simp <;> omega
  · cases r <;> cases x <;> cases b <;> cases r4 <;> simp <;> omega
  · cases r <;> cases x <;> cases b <;> cases r4 <;> simp <;> omega
  · cases w <;> simp <;> omega
  · cases w <;> simp <;> omega
  · cases z <;> cases bcrc <;> cases v4 <;> simp <;> omega
  · cases w <;> simp <;> omega
  · cases w <;> simp <;> congr 1 <;> omega
  · cases z <;> cases bcrc <;> cases v4 <;> simp <;> omega
  · cases z <;> cases bcrc <;> cases v4 <;> simp <;> omega
  · cases z <;> cases bcrc <;> cases v4 <;> simp <;> omega
  · cases z <;> cases bcrc <;> cases v4 <;> simp <;> omega

private theorem evalSpinePrefix_of_validPacket_priv (p : EncPacket) (tail : List UInt8)
    (hval : validPacket p = true) :
    ∃ (sp : XedSpace) (mp : Nat) (env₁ : FieldEnv),
      evalSpinePrefix (ByteArray.mk (encodePacket p ++ tail).toArray) =
        some (sp, mp, env₁, (encodeSpine p.spine).length) ∧
      sp = (match p.spine with
            | .legacy .. => .legacy | .vex3 .. => .vex | .vexAvx .. => .vex
            | .evex .. => .evex) ∧
      mp = (match p.spine with
            | .legacy .. => expectedLegacyMap p.opcodes
            | .vex3 _ _ _ mmmmm _ _ _ => mmmmm.toNat
            | .vexAvx _ _ _ mmmmm _ _ _ _ => mmmmm.toNat
            | .evex _ _ _ _ map _ _ _ _ _ _ _ _ => map.toNat) ∧
      SpineEnvInv p true env₁ ∧
      env₁.get "DISP" = 0 ∧ env₁.get "DISP_WIDTH" = 0 := by
  have henc : encodePacket p ++ tail =
      encodeSpine p.spine ++
        (p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++
          encodeImm p.imm ++ tail) := by
    rw [encodePacket_split]; simp only [List.append_assoc]
  cases hsp : p.spine with
  | legacy h66 hF3 rex? =>
    have hpm := peekLegacyMap_of_validPacket (tail := tail) hsp hval
    have hhead := validPacket_legacy_headOk hsp hval
    have ⟨b0, brest, hbody, hopb0⟩ : ∃ b0 brest,
        p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail =
          b0 :: brest ∧ isOpcodeHeadByte b0 = true := by
      cases hop : p.opcodes with
      | nil =>
        rw [hop] at hhead
        cases hsrm : p.srm? with
        | none => rw [hsrm] at hhead; cases hhead
        | some sr =>
          rw [hsrm] at hhead; rcases sr with ⟨base, r⟩
          dsimp only at hhead
          exact ⟨UInt8.ofNat (base.toNat + (regLo3 r).toNat),
            modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail,
            by dsimp only [srmBytes]; rw [hsrm]; simp only [List.nil_append, List.cons_append],
            and_left_of_true hhead⟩
      | cons a as =>
        rw [hop] at hhead
        exact ⟨a,
          as ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail,
          by simp only [List.cons_append, List.append_assoc], and_left_of_true hhead⟩
    rw [henc, hsp, hbody] at hpm ⊢
    have hev := evalSpinePrefix_legacy h66 hF3 rex? b0 brest hopb0 hpm
    refine ⟨.legacy, expectedLegacyMap p.opcodes,
      expectedLegacyEnv h66 hF3 rex? (expectedLegacyMap p.opcodes), hev, rfl, rfl, ?_⟩
    dsimp only [SpineEnvInv]
    rw [hsp]
    dsimp only [expectedEosz]
    generalize expectedLegacyMap p.opcodes = mp
    cases h66 <;> cases hF3 <;> cases rex? with
    | none =>
      dsimp only [expectedLegacyEnv, setLong64Sizes, Option.isSome]
      simp only [FieldEnv.get_set_iff, FieldEnv.get_empty, beq_iff_eq, String.reduceEq,
        Bool.false_eq_true, Bool.not_false, Bool.and_false, Bool.and_true,
        ↓reduceIte, beq_self_eq_true]
      exact ⟨⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, trivial,
        fun _ => rfl, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩, trivial, trivial⟩
    | some rx =>
      rcases rx with ⟨w, r, x, b⟩
      cases w <;> (
        dsimp only [expectedLegacyEnv, setLong64Sizes, Option.isSome]
        simp only [FieldEnv.get_set_iff, FieldEnv.get_empty, beq_iff_eq, String.reduceEq,
          Bool.false_eq_true, Bool.not_false, Bool.and_false, Bool.and_true,
          ↓reduceIte, beq_self_eq_true]
        exact ⟨⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, trivial,
          fun _ => rfl, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial⟩, trivial, trivial⟩)
  | vex3 r x b mmmmm w vvvv pp =>
    rw [henc, hsp]
    have hev := evalSpinePrefix_vex3 r x b mmmmm w vvvv pp
      (p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail)
    dsimp only at hev
    let p1 := UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
      (if b then 0 else 1) * 32 + mmmmm.toNat)
    have ⟨hp1lt, hrm, _, _, _⟩ := vex_p1_arith
      (bool_inv_bit r).1 (bool_inv_bit x).1 (bool_inv_bit b).1 mmmmm.isLt
    have hmap : p1.toNat % 32 = mmmmm.toNat := by
      rw [show p1.toNat = _ from toNat_ofNat_lt_256 hp1lt]; exact hrm
    have hencLen : (encodeSpine (.vex3 r x b mmmmm w vvvv pp)).length = 3 := rfl
    rw [hmap] at hev
    have hf := decodeVex3_fields r x b mmmmm w vvvv false pp
    dsimp only at hf
    rcases hf with ⟨hm2, hrex2, hlock, hosz, hrep, hlz, htz, heosz, hvv, hmp, hrw, hrr, hrx, hrb,
      hv3, hv210, hpp, hvl, hrex, hdisp, hdw⟩
    refine ⟨.vex, mmmmm.toNat,
      decodeVex3 (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1)
        (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
          (if b then 0 else 1) * 32 + mmmmm.toNat))
        (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 + pp.toNat)),
      by rw [hencLen]; exact hev, rfl, rfl, ?_, hdisp, hdw⟩
    refine ⟨hm2, hrex2, hlock, hlz, htz, ?_, ?_⟩
    · intro _; rw [hsp]; dsimp only [expectedEosz]; exact heosz
    · rw [hsp]
      exact ⟨hvv, hmp, ⟨hvl, rfl⟩, hosz, hrep, hrex, hpp, hrw, hrr, hrx, hrb, hv3, hv210⟩
  | vexAvx r x b mmmmm w vvvv l pp =>
    rw [henc, hsp]
    have hev := evalSpinePrefix_vexAvx r x b mmmmm w vvvv l pp
      (p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail)
    dsimp only at hev
    have hf := decodeVex3_fields r x b mmmmm w vvvv l pp
    dsimp only at hf
    rcases hf with ⟨hm2, hrex2, hlock, hosz, hrep, hlz, htz, heosz, hvv, hmp, hrw, hrr, hrx, hrb,
      hv3, hv210, hpp, hvl, hrex, hdisp, hdw⟩
    refine ⟨.vex, mmmmm.toNat,
      decodeVex3 (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1)
        (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
          (if b then 0 else 1) * 32 + mmmmm.toNat))
        (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 +
          (if l then 4 else 0) + pp.toNat)),
      hev, rfl, rfl, ?_, hdisp, hdw⟩
    refine ⟨hm2, hrex2, hlock, hlz, htz, ?_, ?_⟩
    · intro _; rw [hsp]; dsimp only [expectedEosz]; exact heosz
    · rw [hsp]
      exact ⟨hvv, hmp, ⟨hvl, rfl⟩, hosz, hrep, hrex, hpp, hrw, hrr, hrx, hrb, hv3, hv210⟩
  | evex r r4 x b map w vvvv v4 pp z vl bcrc aaa =>
    have hmapLt : map.toNat < 4 := by
      unfold validPacket at hval
      rw [hsp] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      exact hval.1.1.1.2
    rw [henc, hsp]
    have hev := evalSpinePrefix_evex r r4 x b map w vvvv v4 pp z vl bcrc aaa hmapLt
      (p.opcodes ++ srmBytes p ++ modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm ++ tail)
    dsimp only at hev
    have hf := decodeEvex_fields r r4 x b map w vvvv v4 pp z vl bcrc aaa hmapLt
    dsimp only at hf
    rcases hf with ⟨hm2, hrex2, hlock, hosz, hrep, hlz, htz, heosz, hvv, hmp, hrw, hrr, hrr4,
      hrx, hrb, hv3, hv210, hv4, hub, hpp, hz, hvl, hbc, hmsk, hrex, hp66, hdisp, hdw⟩
    refine ⟨.evex, map.toNat,
      decodeEvex (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1)
        (UInt8.ofNat ((if r then 0 else 1) * 128 + (if x then 0 else 1) * 64 +
          (if b then 0 else 1) * 32 + (if r4 then 0 else 1) * 16 + map.toNat))
        (UInt8.ofNat ((if w then 128 else 0) + (15 - vvvv.toNat) * 8 + 4 + pp.toNat))
        (UInt8.ofNat ((if z then 128 else 0) + vl.toNat * 32 +
          (if bcrc then 16 else 0) + (if v4 then 0 else 1) * 8 + aaa.toNat)),
      hev, rfl, rfl, ?_, hdisp, hdw⟩
    refine ⟨hm2, hrex2, hlock, hlz, htz, ?_, ?_⟩
    · intro _; rw [hsp]; dsimp only [expectedEosz]; exact heosz
    · rw [hsp]
      exact ⟨hvv, hmp, ⟨hvl, hp66⟩, hosz, hrep, hrex, hpp, hrw, hrr, hrr4, hrx, hrb,
        hv3, hv210, hv4, hub, hz, hbc, hmsk⟩

public theorem evalSpinePrefix_of_validPacket (p : EncPacket) (tail : List UInt8)
    (hval : validPacket p = true) :
    ∃ (sp : XedSpace) (mp : Nat) (env₁ : FieldEnv),
      evalSpinePrefix (ByteArray.mk (encodePacket p ++ tail).toArray) =
        some (sp, mp, env₁, (encodeSpine p.spine).length) ∧
      sp = (match p.spine with
            | .legacy .. => .legacy | .vex3 .. => .vex | .vexAvx .. => .vex
            | .evex .. => .evex) ∧
      mp = (match p.spine with
            | .legacy .. => expectedLegacyMap p.opcodes
            | .vex3 _ _ _ mmmmm _ _ _ => mmmmm.toNat
            | .vexAvx _ _ _ mmmmm _ _ _ _ => mmmmm.toNat
            | .evex _ _ _ _ map _ _ _ _ _ _ _ _ => map.toNat) ∧
      SpineEnvInv p true env₁ ∧
      env₁.get "DISP" = 0 ∧ env₁.get "DISP_WIDTH" = 0 :=
  evalSpinePrefix_of_validPacket_priv p tail hval

end LeanQbe.T.Amd64.AsmV2
