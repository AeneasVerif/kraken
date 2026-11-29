module

public import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.Std
public import LeanQbe.T.Logic.C0HeadStep
public meta import LeanQbe.T.Logic.C0HeadStep
public import Kraken.SeparationMem

/-!
# `framecalc` hybrid C0 stepper

`fstep` looks at the head of the program in a `wp Γ Q X e m` goal:

* `.load t a k` and `.store v a k` are stepped in one framecalc session: frame the footprint first,
  then apply `wp_load_of` / `wp_store_of` (or `wp_store_bits_of`). When a load frames bytes spelled
  `Int.toBytes k x.toInt` (`x : BitVec n`), it returns `x` directly without adding `ld`; otherwise
  it adds `ld := BitVec.ofInt n (Int.ofBytes bs)`. For byte-aligned `.bits n` stores (`n = 8 * k`),
  `m' := Mem.storeInt m a k v.toInt` and the stored integer is `v.toInt` (justified by
  `storeMem_bits_eq`); other types keep `storeMem`. For **every** hypothesis about `m` that frames
  the footprint, `stepStore` adds the repacked hypothesis about `m'`, with carved payloads named as
  `let`s / `pk` atoms.
* Anything else is one `c0_hstep` (pure operations, groups, branches, returns).

`fsteps` repeats `fstep` on all goals until none is a `wp` goal it can step. Both are `sym =>`
tactics: every goal carries its E-graph, so a step adds only its own declarations. Stores name the
updated buffer (`FC.atomizeHyp`: opaque `pk` with `hpk : pk.length = …`), so heap terms and
side goals stay over atoms and every memory step costs about the same.

`set_option trace.fstep true`: one trace node per step (program head, number of goals), with the
resulting goals and the session's traces (e.g. `trace.framecalc.solver`) nested under it.
-/

set_option autoImplicit false

@[expose] public section

namespace FC.C0Stepper

open Std Std.ExtHashMap LeanQbe.T

theorem wp_load_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (t : Ty) (a : Arg Val i64)
    (k : Val t → Expr Val Cont rs) (m : Mem 64) (v : Val t)
    (hl : loadVal m t a.val = some v) (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t a k) m :=
  ⟨v, hl, hk⟩

theorem fc_ite_pos {α : Sort _} (c : Prop) (dec : Decidable c) (t e : α) (hc : c) :
    @ite α c dec t e = t := by
  haveI := dec; simp [hc]

theorem fc_ite_neg {α : Sort _} (c : Prop) (dec : Decidable c) (t e : α) (hnc : ¬c) :
    @ite α c dec t e = e := by
  haveI := dec; simp [hnc]

theorem wp_store_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (t : Ty) (v : Arg Val t)
    (a : Arg Val i64) (k : Expr Val Cont rs) (m : Mem 64)
    (hok : storeOk m t a.val) (hk : wp Γ Q X k (storeMem m t a.val v.val)) :
    wp Γ Q X (.store v a k) m :=
  ⟨hok, hk⟩

theorem loadVal_bits_of_sep {n : Nat} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m) (hl : bs.length = (Ty.bits n).bytes)
    (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some (BitVec.ofInt n (Int.ofBytes bs)) := by
  unfold loadVal
  rw [Mem.loadInt_sep bs a _ R m h hl hw]
  rfl

theorem loadVal_toBytes_bv_of_sep {n : Nat} {m : Mem 64} {a : BitVec 64} {x : BitVec n}
    {R : Mem 64 → Prop} (h : (Eq ((Int.toBytes (Ty.bits n).bytes x.toInt).At a) ⋆ R) m)
    (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some x := by
  rw [loadVal_toBytes_bits hw h, BitVec.ofInt_toInt]

theorem loadVal_toBytes_bv_of_sep_eq {n : Nat} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {x : BitVec n} {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m)
    (heq : bs = Int.toBytes (Ty.bits n).bytes x.toInt) (hw : (Ty.bits n).bytes ≤ 2 ^ 64) :
    loadVal m (.bits n) a = some x := by
  rw [heq] at h
  exact loadVal_toBytes_bv_of_sep h hw

theorem storeOk_of_sep {t : Ty} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (h : (Eq (bs.At a) ⋆ R) m) (hl : bs.length = t.bytes)
    (hw : t.bytes ≤ 2 ^ 64) : storeOk m t a :=
  ⟨_, Mem.loadInt_sep bs a t.bytes R m h hl hw⟩

theorem storeMem_bits_eq {m : Mem 64} {n k : Nat} {a : BitVec 64} {v : BitVec n}
    (hn : n = 8 * k) :
    storeMem m (.bits n) a v = Mem.storeInt m a k v.toInt := by
  subst hn
  have hk : (Ty.bits (8 * k)).bytes = k := by simp only [Ty.bytes, Ty.size]; omega
  simp only [storeMem, toBits]
  rw [hk, BitVec.setWidth_eq]

theorem wp_store_bits_of {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost) (n k : Nat)
    (v : Arg Val (.bits n)) (a : Arg Val i64) (cont : Expr Val Cont rs) (m : Mem 64)
    (hn : n = 8 * k) (hok : storeOk m (.bits n) a.val)
    (hk : wp Γ Q X cont (Mem.storeInt m a.val k v.val.toInt)) :
    wp Γ Q X (.store v a cont) m :=
  ⟨hok, (storeMem_bits_eq hn) ▸ hk⟩

end FC.C0Stepper

end

public meta section

namespace FC.C0Stepper

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

initialize registerTraceClass `fstep

/-- Regression gate: the heartbeat budget (thousands) of a single `fstep`; `0` is off. A step over
budget means per-step cost is growing with the program (terms or contexts blowing up). -/
register_option fstep.stepBudget : Nat := {
  defValue := 0
  descr := "fsteps: fail when a single step uses more than this many thousand heartbeats (0 = off)"
}

/-- The value of an argument: `Arg.var x` / `Arg.imm v` with tuple projections reduced. -/
def argVal (a : Expr) : Sym.SymM Expr := do
  let v ← if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
    pure a.appArg!
  else withDefault do
    let v ← mkAppM ``LeanQbe.T.Arg.val #[a]
    let v ← withReducible (whnf v)
    match ← unfoldDefinition? v with
    | some v' => whnfCore v'
    | none => pure v
  FC.normMemSym v

def natVal (e : Expr) : MetaM Nat := do
  let e ← whnf e
  match e.nat? <|> e.rawNatLit? with
  | some n => return n
  | none => throwError "fstep: not a numeral{indentExpr e}"

/-- Matches `bs = Int.toBytes n (BitVec.toInt x)` with `x : BitVec w` and returns `some x`. -/
private def toBytesBv? (bs : Expr) (n : Nat) (w : Expr) : MetaM (Option Expr) := do
  let bs := bs.consumeMData
  unless bs.isAppOfArity ``Int.toBytes 2 do return none
  unless FC.natLit? (bs.getArg! 0) == some n do return none
  let xInt := bs.getArg! 1
  unless xInt.isAppOfArity ``BitVec.toInt 2 do return none
  unless ← withNewMCtxDepth (withReducible (isDefEq (xInt.getArg! 0) w)) do return none
  return some (xInt.getArg! 1)

/-- One load step in the session; returns the root's proof skeleton. -/
def stepLoad (wpArgs : Array Expr) (t a k : Expr) (using? : Option Expr) :
    FC.GrindContextM Expr := do
  let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
  let (addr, n, w) ← FC.withCtx do
    let t' ← whnfR t
    unless t'.isAppOfArity ``LeanQbe.T.Ty.bits 1 do
      throwError "fstep: load of a non-bits type {t}"
    let addr ← Elab.Tactic.Grind.liftGrindM (argVal a)
    pure (addr, ← natVal (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t), t'.appArg!)
  let f ← FC.Store.frameAccess m addr (mkNatLit n) using?
  FC.Store.keepOpening f
  let bytesT := mkApp (mkConst ``LeanQbe.T.Ty.bytes) (mkApp (mkConst ``LeanQbe.T.Ty.bits) w)
  let hw ← FC.withCtx do
    let u64Bound ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let pf ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, u64Bound])
    mkExpectedTypeHint pf (← mkAppM ``LE.le #[bytesT, u64Bound])
  let (hl, v, decoded) ← match ← FC.withCtx (toBytesBv? f.bs n w) with
    | some x =>
      let (hl, x') ← FC.withCtx do
        match ← FC.reduceRecordProjChainProof? x with
        | some (x', hx) =>
          let bs0 := f.bs.consumeMData
          let hInt ← mkCongrArg (bs0.getArg! 1).appFn! hx
          let hToB ← mkCongrArg bs0.appFn! hInt
          let toB' ← mkAppM ``Int.toBytes #[bytesT, ← mkAppM ``BitVec.toInt #[x']]
          let heq' ← mkExpectedTypeHint hToB (← mkEq f.bs toB')
          let hl ← mkAppM ``loadVal_toBytes_bv_of_sep_eq #[f.hmem, heq', hw]
          pure (hl, x')
        | none =>
          let toB ← mkAppM ``Int.toBytes #[bytesT, ← mkAppM ``BitVec.toInt #[x]]
          let at_ ← mkAppM ``List.At #[toB, addr]
          let eqAtom := mkApp2 (mkConst ``Eq [1]) (← inferType m) at_
          let sepE ← mkAppM ``Std.ExtHashMap.sep #[eqAtom, f.R]
          let hmem' ← mkExpectedTypeHint f.hmem (mkApp sepE m)
          let hl ← mkAppM ``loadVal_toBytes_bv_of_sep #[hmem', hw]
          pure (hl, x)
      pure (hl, x', false)
    | none =>
      let whole? ← FC.withCtx do
        let some (mid, hmid) ← Elab.Tactic.Grind.liftGrindM (FC.Bytes.rewriteWholeSliceSym? f.bs)
          | return none
        let some x ← toBytesBv? mid n w | return none
        let (x', hmid') ← match ← FC.reduceRecordProjChainProof? x with
          | some (x', hx) =>
            let mid0 := mid.consumeMData
            let hInt ← mkCongrArg (mid0.getArg! 1).appFn! hx
            let hToB ← mkCongrArg mid0.appFn! hInt
            pure (x', ← mkEqTrans hmid hToB)
          | none => pure (x, hmid)
        let toB ← mkAppM ``Int.toBytes #[bytesT, ← mkAppM ``BitVec.toInt #[x']]
        let heq' ← mkExpectedTypeHint hmid' (← mkEq f.bs toB)
        let hl ← mkAppM ``loadVal_toBytes_bv_of_sep_eq #[f.hmem, heq', hw]
        return some (hl, x')
      match whole? with
      | some (hl, x) => pure (hl, x, false)
      | none =>
        let (hl, v) ← FC.withCtx do
          let hlen' ← mkExpectedTypeHint f.hlen (← mkEq (← mkAppM ``List.length #[f.bs]) bytesT)
          let hl ← mkAppM ``loadVal_bits_of_sep #[f.hmem, hlen', hw]
          let some (_, _, rhs) := (← inferType hl).eq? | throwError "fstep: unexpected load lemma"
          pure (hl, rhs.appArg!)
        pure (hl, v, true)
  let ld ← if decoded then
      FC.addLet (← MonadQuotation.addMacroScope `ld) (← FC.withCtx (inferType v)) v
    else pure v
  let cont ← FC.newCont (← FC.withCtx do
    return mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k ld).headBeta m)
  FC.withCtx do
    let lhs ← mkAppM ``LeanQbe.T.loadVal #[m, t, ← mkAppM ``LeanQbe.T.Arg.val #[a]]
    let hl' ← mkExpectedTypeHint hl (← mkEq lhs (← mkAppM ``Option.some #[v]))
    return mkAppN (mkConst ``wp_load_of) #[rs, Γ, Q, X, t, a, k, m, v, hl', cont]

/-- One store step: transport every framing hypothesis about `m` to `m'`. For byte-aligned
`.bits n` (`n = 8 * k`), `m' := Mem.storeInt m a k v.toInt` and the stored integer is `v.toInt`;
other types keep `storeMem`. -/
def stepStore (wpArgs : Array Expr) (t v a k : Expr) (using? : Option Expr) :
    FC.GrindContextM Expr := do
  let (Γ, rs, Q, X, m) := (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!)
  let (addr, val, n, bitsWidth?) ← FC.withCtx do
    let t' ← whnfR t
    let n ← natVal (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t)
    let bitsWidth? ←
      if t'.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
        let w := t'.appArg!
        let wN ← natVal w
        pure (if wN == 8 * n then some (w, wN) else none)
      else pure none
    let addr ← Elab.Tactic.Grind.liftGrindM (argVal a)
    let val ← Elab.Tactic.Grind.liftGrindM (argVal v)
    pure (addr, val, n, bitsWidth?)
  let (newMem, vInt) ← FC.withCtx do
    if bitsWidth?.isSome then
      let vInt ← mkAppM ``BitVec.toInt #[val]
      let newMem ← mkAppM ``Mem.storeInt #[m, addr, mkNatLit n, vInt]
      pure (newMem, vInt)
    else
      let newMem ← mkAppM ``LeanQbe.T.storeMem #[m, t, addr, val]
      let some unf ← unfoldDefinition? newMem | throwError "fstep: cannot unfold storeMem"
      pure (newMem, unf.appArg!)
  let framed ← FC.Store.frameAccessAll m addr (mkNatLit n) using?
  let some f0 := framed[0]? |
    throwError "fstep: no hypothesis about the heap frames the store at {addr}"
  let hok ← FC.withCtx do
    let u64Bound ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hw ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, u64Bound])
    let hlen' ← mkExpectedTypeHint f0.hlen
      (← mkEq (← mkAppM ``List.length #[f0.bs]) (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t))
    let hw' ← mkExpectedTypeHint hw
      (← mkAppM ``LE.le #[mkApp (mkConst ``LeanQbe.T.Ty.bytes) t, u64Bound])
    mkAppM ``storeOk_of_sep #[f0.hmem, hlen', hw']
  let memTy ← FC.withCtx (inferType m)
  let m' ← FC.addLet (← MonadQuotation.addMacroScope `m') memTy newMem
  FC.Store.addPostFacts m addr (mkNatLit n) vInt m' framed
  let cont ← FC.newCont (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k m')
  FC.withCtx do
    let aVal ← mkAppM ``LeanQbe.T.Arg.val #[a]
    let hok' ← mkExpectedTypeHint hok (← mkAppM ``LeanQbe.T.storeOk #[m, t, aVal])
    if let some (w, wN) := bitsWidth? then
      let hn ← mkExpectedTypeHint (← mkEqRefl (mkNatLit wN))
        (← mkEq w (← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit n]))
      let hk' ← mkExpectedTypeHint cont (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k
        (← mkAppM ``Mem.storeInt
          #[m, aVal, mkNatLit n,
            ← mkAppM ``BitVec.toInt #[← mkAppM ``LeanQbe.T.Arg.val #[v]]]))
      return mkAppN (mkConst ``wp_store_bits_of)
        #[rs, Γ, Q, X, w, mkNatLit n, v, a, k, m, hn, hok', hk']
    else
      return mkAppN (mkConst ``wp_store_of) #[rs, Γ, Q, X, t, v, a, k, m, hok', cont]

/-- Is `e` already headed by an `Expr` constructor? -/
private def isExprHead (e : Expr) : Bool :=
  match e.getAppFn.consumeMData.constName? with
  | some ``LeanQbe.T.Expr.let_ | some ``LeanQbe.T.Expr.load | some ``LeanQbe.T.Expr.store
  | some ``LeanQbe.T.Expr.jnz | some ``LeanQbe.T.Expr.jump | some ``LeanQbe.T.Expr.ret
  | some ``LeanQbe.T.Expr.exit | some ``LeanQbe.T.Expr.group | some ``LeanQbe.T.Expr.call
  | some ``LeanQbe.T.Expr.hlt => true
  | _ => false

/-- The `wp` goal's arguments and its program head, if any. Mirrors `C0HeadStep.whnfHeadExpr`:
peels `Blocks.get` both before and after `whnfR`. -/
def wpHead? (g : MVarId) : MetaM (Option (Array Expr × Expr)) := do
  -- `have`/`show` leave annotations on the goal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return none
  let args := ty.getAppArgs
  let e := LeanQbe.T.C0HeadStep.peelBlocksGet args[4]!
  if isExprHead e then
    return some (args, e)
  let e' := LeanQbe.T.C0HeadStep.peelBlocksGet (← whnfR e)
  let e'' ← if isExprHead e' then pure e' else whnfR e'
  return some (args, e'')

/-- Split the existential and conjunctive hypotheses that are not in `parent` (an invariant
`∃ bs', … ∧ (bytes a bs' ⋆ R) m ∧ …` becomes `bs'` and its parts), so heap facts are hypotheses of
the form `P m` and pure facts reach the E-graph one by one. -/
partial def splitNew (m : MVarId) (parent : LocalContext) : MetaM MVarId := m.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
    -- reducible only: `(P ⋆ R) m` must stay a heap fact, not become `∃ a b, …`
    let ty ← whnfR (← instantiateMVars d.type)
    if ← FC.isSpatialHyp ty then continue
    if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
      let m ← m.replaceLocalDeclDefEq d.fvarId ty
      let #[sg] ← m.cases d.fvarId | return m
      return ← splitNew sg.mvarId parent
  return m

/-- Structural normalisation of C0 terms in `SymM` without `simp` or unfolding:
- `Arg.val (.var _ x)` and `Arg.val (.imm _ v)` reduce to `x` / `v`;
- `Prod` projections of pair literals (`Prod.fst`/`Prod.snd`/`.1`/`.2`) reduce to their fields;
- when `valToBitVec` is set (declaration types), `Val t` where `t` reduces at reducible
  transparency to `Ty.bits n` is rewritten to `BitVec n`. Grind matches types syntactically, and
  its bit-vector rules do not fire at `Val (.bits n)`. -/
private def normC0Step (valToBitVec : Bool) : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``Prod.fst 3 then
    let st := e.appArg!
    if st.isAppOfArity ``Prod.mk 4 then
      return .step (st.getArg! 2) (done := true)
  if e.isAppOfArity ``Prod.snd 3 then
    let st := e.appArg!
    if st.isAppOfArity ``Prod.mk 4 then
      return .step (st.getArg! 3) (done := true)
  if e.isAppOfArity ``LeanQbe.T.Arg.val 2 then
    let a := e.appArg!
    if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
      return .step a.appArg! (done := true)
  if e.isAppOfArity ``LeanQbe.T.vals 2 then
    let ts := (e.getArg! 0).consumeMData
    let xs := e.getArg! 1
    if ts.isAppOf ``List.nil then
      return .step (mkConst ``Unit.unit) (done := true)
    else if ts.isAppOfArity ``List.cons 3 && xs.isAppOfArity ``Prod.mk 4 then
      let t := ts.getArg! 1
      let restTs := ts.getArg! 2
      let hd := mkApp2 (mkConst ``LeanQbe.T.Arg.val) t (xs.getArg! 2)
      let tl := mkApp2 (mkConst ``LeanQbe.T.vals) restTs (xs.getArg! 3)
      let valT := mkApp (mkConst ``LeanQbe.T.Val) t
      let tupTl := mkApp3 (mkConst ``LeanQbe.T.Tup)
        (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) restTs
      let prod := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) valT tupTl hd tl
      return .step prod (done := false)
  if valToBitVec && e.isAppOfArity ``LeanQbe.T.Val 1 && !e.appArg!.hasLooseBVars then
    let t ← withReducible (whnf e.appArg!)
    if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
      let bv ← Sym.shareCommonWithoutChecks (mkApp (mkConst ``BitVec) t.appArg!)
      return .step bv (done := true)
  return .rfl

private def normC0Term (e : Expr) (valToBitVec := false) : Sym.SymM Expr := do
  let e ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e)
  Sym.dsimp e (methods := { post := normC0Step valToBitVec })

/-- Normalise C0 terms in new local declarations (including `Val (.bits n)` → `BitVec n`) and, for
non-`wp` goals, in the target (where call-spec instantiations leave `Arg.val` terms). -/
private def normNewGoal (m : MVarId) (parent : LocalContext) : Sym.SymM MVarId := m.withContext do
  let mut m := m
  for d in (← m.getDecl).lctx do
    if d.isImplementationDetail || parent.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    let ty' ← normC0Term ty (valToBitVec := true)
    if ty' != ty then
      m ← m.replaceLocalDeclDefEq d.fvarId ty'
  if (← wpHead? m).isNone then
    let target ← instantiateMVars (← m.getType)
    let target' ← normC0Term target
    if target' != target then
      m ← m.replaceTargetDefEq target'
  return m

/-- A goal produced by a `TacticM` step from the Grind goal `g` (whose context is `parent`): its new
hypotheses are split (`splitNew`), and it keeps `g`'s E-graph, internalising only the declarations
it added. A goal whose context dropped some of `parent`'s declarations gets a fresh E-graph. -/
def childGoal (g : Meta.Grind.Goal) (parent : LocalContext) (m : MVarId) :
    GrindTacticM Meta.Grind.Goal := do
  let m ← Elab.Tactic.Grind.liftGrindM (normNewGoal m parent)
  let m ← splitNew m parent
  let d ← m.getDecl
  let extends_ := parent.foldl (fun ok x => ok && d.lctx.contains x.fvarId) true
  Elab.Tactic.Grind.liftGrindM do
    let (g0, known) ← if extends_ then pure ({ g with mvarId := m }, parent)
      else pure (← Meta.Grind.mkGoal m, {})
    Meta.Grind.GoalM.run' g0 <| withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx known)

/-- A jump to a loop head or join point whose hypothesis is in context (`hJ : ∀ xs m, Inv xs m → J
xs m` from `wp_loop_inv`, or the back-edge `ih`): apply it only when the choice is forced —
exactly one local hypothesis has the goal's head predicate as its conclusion, and applying it
leaves only proof obligations — with the tuple `match`es reduced via `Sym.dsimp`. -/
def applyJoinHyp? (m : MVarId) : Sym.SymM (Option (List MVarId)) := m.withContext do
  let ty ← instantiateMVars (← m.getType)
  let .fvar j := ty.getAppFn | return none
  let some gs ← withDefault do
    let mut cands : Array LocalDecl := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let concl ← forallTelescopeReducing d.type fun _ c => pure c
      if concl.getAppFn == .fvar j then
        cands := cands.push d
    let #[d] := cands | return none
    (observing? (do
      let gs ← m.apply d.toExpr
      let gs ← gs.filterM fun g => return !(← g.isAssigned)
      unless ← gs.allM (fun g => g.withContext do isProp (← instantiateMVars (← g.getType))) do
        throwError "applyJoinHyp?: unresolved non-proof argument"
      pure gs) : MetaM _)
    | return none
  let dsimpMethods : Sym.DSimp.Methods := {
    pre := Sym.DSimp.zeta >> Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.zeta >>
      Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch
  }
  let gs' ← gs.mapM fun g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    let tShared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs t)
    let t' ← Sym.dsimp tShared (methods := dsimpMethods)
    if t' != t then g.replaceTargetDefEq t' else pure g
  return some gs'

/-- Internalise the new declarations of `gs` into `g`'s E-graph. -/
def childGoals (g : Meta.Grind.Goal) (parent : LocalContext) (gs : List MVarId) :
    GrindTacticM (List Meta.Grind.Goal) :=
  withTraceNode `fstep (fun _ => return m!"child goals: {gs.length}") do
    gs.mapM (childGoal g parent)

/-- Outcome of trying one hybrid step on a Grind goal. -/
inductive StepResult where
  | stepped (goals : List Meta.Grind.Goal)
  | notSteppable
  | stuck (report : MessageData)

private def runMemStep (g : Meta.Grind.Goal) (k : FC.GrindContextM Expr) :
    GrindTacticM StepResult := do
  let b : Elab.Tactic.Grind.SavedState ← saveState
  try
    return .stepped (← FC.runSessionOn g {} k)
  catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    restoreState b
    return .stuck e.toMessageData

/-- One hybrid step on a Grind goal (`sym =>` mode). Memory steps run a framecalc session on the
goal's E-graph, returning `.stuck` when framing fails; anything else is one `c0_hstep`, whose new
declarations (`J`, `hJ`, branch facts, lets) are added to the goal's E-graph. Nothing is ever
re-internalised, and the ambient `Sym` state (hash-consing table, caches) spans the whole run.
When `unrollGroup := false`, stepping stops before `Expr.group` (matching `c0_hsteps_nogrp`). -/
def fstepGoal (g : Meta.Grind.Goal) (using? : Option Expr := none) (unrollGroup : Bool := true) :
    GrindTacticM StepResult := do
  if let some (args, e) ← g.mvarId.withContext (wpHead? g.mvarId) then
    if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      let ea := e.getAppArgs
      return ← runMemStep g (stepLoad args ea[3]! ea[4]! ea[5]! using?)
    if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      let ea := e.getAppArgs
      return ← runMemStep g (stepStore args ea[3]! ea[4]! ea[5]! ea[6]! using?)
    if !unrollGroup && e.isAppOf ``LeanQbe.T.Expr.group then
      return .notSteppable
  if let some u := using? then
    throwError "fstep: `using {u}` applies to loads and stores; the next step is not one"
  let parent := (← g.mvarId.getDecl).lctx
  -- a jump to a loop head / join point with its hypothesis in context
  let joined? ← withTraceNode `fstep (fun _ => return m!"join hypothesis") do
    Elab.Tactic.Grind.liftGrindM (applyJoinHyp? g.mvarId)
  if let some gs := joined? then return .stepped (← childGoals g parent gs)
  let gs? ← withTraceNode `fstep (fun _ => return m!"c0_hstep") do
    try
      some <$> Tactic.run g.mvarId (Tactic.withoutRecover do
        unless ← LeanQbe.T.C0HeadStep.headStepOnce { unrollGroup } do
          throwError "c0_hstep: no step applies")
    catch e =>
      trace[framecalc.match] "fstep: c0_hstep failed: {e.toMessageData}"
      pure none
  let some gs := gs? | return .notSteppable
  if gs == [g.mvarId] then return .notSteppable
  return .stepped (← childGoals g parent gs)

/-- `ftactic => tac`: run an ordinary tactic on the main goal and keep the goals it leaves, each
with the parent's E-graph plus its new declarations (unlike `tactic =>`, which must close the
goal). The interface for steps the stepper does not take itself, e.g. a loop rule with a user
invariant: `ftactic => refine wp_loop_inv Inv μ ?_ ?_`. -/
syntax (name := ftacticTac) "ftactic" " => " tacticSeq : grind

@[grind_tactic ftacticTac] def evalFtactic : GrindTactic := fun stx => do
  let `(grind| ftactic => $seq:tacticSeq) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← Tactic.run g.mvarId (Tactic.evalTactic seq)
  Elab.Tactic.Grind.replaceMainGoal (← gs.mapM (childGoal g parent))

syntax (name := fstepTac) "fstep" (" using " term)? : grind
syntax (name := fstepsTac) "fsteps" : grind
syntax (name := fstepsNogrpTac) "fsteps_nogrp" : grind

@[grind_tactic fstepTac] def evalFstep : GrindTactic := fun stx => do
  let `(grind| fstep $[using $u]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let using? ← g.mvarId.withContext do u.mapM (fun t => FC.elabUsing t)
  match ← g.mvarId.withContext (fstepGoal g using?) with
  | .stepped gs => Elab.Tactic.Grind.replaceMainGoal gs
  | .notSteppable => throwError "fstep: nothing to step"
  | .stuck report => throwError report

private def runFsteps (unrollGroup : Bool) : GrindTacticM Unit := do
  let mut fuel := 10000
  let mut todo ← Elab.Tactic.Grind.getGoals
  let mut done : List Meta.Grind.Goal := []
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g := todo.head!
    todo := todo.tail!
    if ← g.mvarId.isAssigned then continue
    let kind ← g.mvarId.withContext do
      match ← wpHead? g.mvarId with
      | some (_, e) => addMessageContext m!"{e.getAppFn}"
      | none => addMessageContext m!"{(← instantiateMVars (← g.mvarId.getType)).getAppFn}"
    -- one trace node per step; the session's framecalc and solver traces nest under it
    let mark : Except Exception StepResult → MessageData
      | .ok (.stepped gs) => m!"{kind} ⟶ {gs.length} goal(s)"
      | .ok .notSteppable => m!"{kind}: not steppable"
      | .ok (.stuck _) => m!"{kind}: stuck"
      | .error _ => m!"{kind}: failed"
    let budget := fstep.stepBudget.get (← getOptions)
    let h0 ← IO.getNumHeartbeats
    let r ← withTraceNode `fstep (fun r => return mark r) do
      let r ← g.mvarId.withContext (fstepGoal g (unrollGroup := unrollGroup))
      let used := ((← IO.getNumHeartbeats) - h0) / 1000
      if budget > 0 && used > budget then
        throwError "fsteps: a step on{indentD kind}\nused {used}k heartbeats, over \
          fstep.stepBudget = {budget}k"
      match r with
      | .stepped gs =>
        for g' in gs do trace[fstep] "{MessageData.ofGoal g'.mvarId}"
      | .stuck report =>
        trace[fstep] "{report}"
      | .notSteppable => pure ()
      return r
    match r with
    | .stepped gs => todo := gs ++ todo
    | .notSteppable | .stuck _ => done := done ++ [g]
  Elab.Tactic.Grind.setGoals (done ++ todo)

/-- `fstep` on all goals to a fixpoint: what is left is the goals it cannot step (postconditions
or stuck memory steps). -/
@[grind_tactic fstepsTac] def evalFsteps : GrindTactic := fun _ =>
  runFsteps (unrollGroup := true)

/-- `fsteps` stopping before `Expr.group` (matching `c0_hsteps_nogrp`). -/
@[grind_tactic fstepsNogrpTac] def evalFstepsNogrp : GrindTactic := fun _ =>
  runFsteps (unrollGroup := false)

/-! ## Callee auto-framing (`fcall`) -/

private def resolveCalleeHyp (Γ f : Expr) : MetaM Expr := do
  let mut cands : Array (Name × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ok ← forallTelescopeReducing ty fun _ concl => do
      let concl := concl.consumeMData
      unless concl.getAppNumArgs == 7 do return false
      unless ← withNewMCtxDepth (withReducible (isDefEq concl.getAppFn Γ)) do return false
      withNewMCtxDepth (withDefault (isDefEq (concl.getArg! 0) f))
    if ok then cands := cands.push (d.userName, d.toExpr)
  match cands with
  | #[(_, e)] => return e
  | #[] => throwError "fcall: no callee hypothesis for {f} in context"
  | _ =>
    let names := MessageData.joinSep (cands.toList.map (m!"{·.1}")) ", "
    throwError "fcall: multiple callee hypotheses for {f} ({names}); pass one with `fcall h`"

private def stepCallSite (g : MVarId) (wpArgs : Array Expr) (callExpr : Expr)
    (hSpec : Expr) : Sym.SymM (MVarId × List MVarId × Expr) := g.withContext do
  let Γ := wpArgs[0]!
  let rs := wpArgs[1]!
  let Q := wpArgs[2]!
  let X := wpArgs[3]!
  let m := wpArgs[5]!
  let f := callExpr.getArg! 3
  let as := callExpr.getArg! 4
  let bs := callExpr.getArg! 5
  let args := callExpr.getArg! 6
  let k := callExpr.getArg! 7
  let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) as args
  let vs ← normC0Term valsRaw
  let hvs ← mkExpectedTypeHint (← mkEqRefl vs) (← mkEq valsRaw vs)
  let contLam ← withLocalDeclD `r (mkApp3 (mkConst ``LeanQbe.T.Tup)
      (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) bs) fun r => do
    let mTy ← inferType m
    withLocalDeclD `m' mTy fun m' => do
      mkLambdaFVars #[r, m'] (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k r).headBeta m')
  let mv ← mkFreshExprSyntheticOpaqueMVar (mkAppN Γ #[f, as, bs, vs, m, contLam, X])
  let pf ← mkAppOptM ``LeanQbe.T.C0HeadStep.head_wp_call
    #[some Γ, some rs, some Q, some X, some m, some as, some bs, some f, some args,
      some vs, some k, some hvs, some mv]
  g.assign pf
  let gCall := mv.mvarId!
  let subgoals ← gCall.apply hSpec
  let subgoals ← subgoals.filterM fun sg => return !(← sg.isAssigned)
  let some gSpec := subgoals.head? | throwError "fcall: spec lemma left no spec goal"
  return (gSpec, subgoals.tail, mkConst ``LeanQbe.T.wp)

private partial def unfoldSpecHead (ty : Expr) : MetaM Expr :=
  withTransparency .default do
    let mut cur := ty.cleanupAnnotations.headBeta
    for _ in [:16] do
      let fn := cur.getAppFn
      if cur.isForall || fn.isConstOf ``Exists || fn.isConstOf ``And ||
          fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``LeanQbe.T.wp ||
          fn.isConstOf ``Std.ExtHashMap.sep || fn.isConstOf ``Eq ||
          fn.isConstOf ``LeanQbe.T.bytes || fn.isConstOf ``LeanQbe.T.region ||
          fn.isConstOf ``LeanQbe.T.cell || fn.isConstOf ``LeanQbe.T.cell64 ||
          fn.isConstOf ``LeanQbe.T.array || fn.isConstOf ``LeanQbe.T.array64 then
        break
      if ← FC.isSpatialHyp cur then break
      let curW ← whnfR cur
      if curW != cur then
        cur := curW.cleanupAnnotations.headBeta
        continue
      match ← unfoldDefinition? cur with
      | some next => cur := next.cleanupAnnotations.headBeta
      | none => break
    return cur

private def normCallSpecGoal (gSpec : MVarId) : Sym.SymM MVarId := gSpec.withContext do
  let ty0 ← instantiateMVars (← gSpec.getType)
  let ty1 ← unfoldSpecHead ty0
  let dsimpMethods : Sym.DSimp.Methods := {
    pre := Sym.DSimp.zeta >> Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.zeta >>
      Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch >> normC0Step false
  }
  let shared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty1)
  let ty2 ← Sym.dsimp shared (methods := dsimpMethods)
  let ty3 ← unfoldSpecHead ty2
  let ty4 ← if ty3 != ty2 then
      Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty3)) (methods := dsimpMethods)
    else pure ty2
  if ty4 != ty0 then
    gSpec.replaceTargetDefEq ty4
  else
    pure gSpec

private partial def isCallCont (postHead : Expr) (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (ty.cleanupAnnotations.headBeta)
  if ty.isForall then
    forallTelescopeReducing ty fun _ body => isCallCont postHead body
  else if ty.isAppOfArity ``ite 5 || ty.isAppOfArity ``dite 5 then
    let t := ty.getArg! 3
    let e := ty.getArg! 4
    return (← isCallCont postHead t) || (← isCallCont postHead e)
  else
    let fn := ty.getAppFn
    if fn.isConstOf ``LeanQbe.T.wp then return true
    return fn == postHead

private partial def peelCallSpec (postHead : Expr) (ty : Expr) :
    FC.GrindContextM Expr := FC.withCtx do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  let ty' ← whnfR ty
  match_expr ty' with
  | Exists α p =>
    let n := match p with | .lam n .. => n | _ => `w
    let w ← FC.newUnknown α n
    let body ← peelCallSpec postHead (mkApp p w).headBeta
    let u ← getLevel α
    return mkApp4 (mkConst ``Exists.intro [u]) α p w body
  | And a b =>
    let pa ← peelCallSpec postHead a
    let pb ← peelCallSpec postHead b
    return mkApp4 (mkConst ``And.intro) a b pa pb
  | _ =>
    if ← isCallCont postHead ty' then
      return ← FC.newCont ty'
    if let some (_, m) ← FC.spatialView? ty' then
      discard <| FC.ensureSC (← inferType m)
      let g ← FC.newUnknown ty' (kind := .syntheticOpaque)
      modify fun s => { s with tasks := s.tasks.push g.mvarId! }
      return g
    FC.newPure ty'

private def tryResolveIteGoal (g : Meta.Grind.Goal) : GrindTacticM Meta.Grind.Goal := do
  let ty ← g.mvarId.withContext do
    return (← instantiateMVars (← g.mvarId.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``ite 5 do return g
  let α := ty.getArg! 0
  let cond := ty.getArg! 1
  let dec := ty.getArg! 2
  let tBranch := ty.getArg! 3
  let eBranch := ty.getArg! 4
  let b ← saveState
  try
    let pickedRef ← IO.mkRef (none : Option (Expr × Expr))
    discard <| FC.runOn g {} do
      if let some hc ← FC.discharge? cond then
        let eq ← FC.withCtx <| mkAppOptM ``fc_ite_pos
          #[some α, some cond, some dec, some tBranch, some eBranch, some hc]
        pickedRef.set (some (tBranch, eq))
      else if let some hnc ← FC.discharge? (mkNot cond) then
        let eq ← FC.withCtx <| mkAppOptM ``fc_ite_neg
          #[some α, some cond, some dec, some tBranch, some eBranch, some hnc]
        pickedRef.set (some (eBranch, eq))
      return #[]
    let some (tgt, eq) ← pickedRef.get | throwError "undecided"
    let m' ← g.mvarId.withContext (g.mvarId.replaceTargetEq tgt eq)
    return { g with mvarId := m' }
  catch _ =>
    restoreState b
    return g

private def repackPostHeap (g : Meta.Grind.Goal) (parent : LocalContext)
    (savedSteps : Array (Array FC.Step)) : GrindTacticM Meta.Grind.Goal := do
  if savedSteps.all (·.isEmpty) then return g
  let opts ← getOptions
  let cfg : FC.Config := {
    check := framecalc.check.get opts
    fastProp := framecalc.fastProp.get opts
  }
  let mut cur := g
  let decls := (← cur.mvarId.getDecl).lctx
  let mut spatialFVars : Array FVarId := #[]
  for d in decls do
    if d.isImplementationDetail || parent.contains d.fvarId then continue
    if ← cur.mvarId.withContext (FC.isSpatialHyp (← instantiateMVars d.type)) then
      spatialFVars := spatialFVars.push d.fvarId
  for fid in spatialFVars do
    let d ← cur.mvarId.withContext (fid.getDecl)
    let dTy ← cur.mvarId.withContext do return (← instantiateMVars d.type).headBeta
    let some (_, mem) ← cur.mvarId.withContext (FC.spatialView? dTy) | continue
    let mut repacked? : Option (Expr × Expr) := none
    for steps in savedSteps do
      if steps.isEmpty then continue
      let b ← saveState
      try
        let decl ← cur.mvarId.getDecl
        let st : FC.FrameState := {
          lctx := decl.lctx
          insts := decl.localInstances
          egoal := cur
          cfg
        }
        let (out?, _) ← cur.mvarId.withContext do
          (do
            discard <| FC.ensureSC (← FC.withCtx (inferType mem))
            let pf' ← FC.repackIn steps d.toExpr
            let ty' ← FC.withCtx do return (← instantiateMVars (← inferType pf')).headBeta
            let residuals ← FC.closePures
            if !residuals.isEmpty || ty' == dTy then return none
            return some (pf', ty')).run st
        restoreState b
        if let some pair := out? then
          repacked? := some pair
          break
      catch e =>
        trace[framecalc.repack] "repackPostHeap failed: {e.toMessageData}"
        restoreState b
    if let some (pf', ty') := repacked? then
      let mNext ← cur.mvarId.withContext do
        let mAssert ← cur.mvarId.assert `hm ty' pf'
        let (_, mIntro) ← mAssert.intro1P
        let dIntro ← mIntro.getDecl
        let lctx' := dIntro.lctx.setKind fid .implDetail
        let mClean ← mkFreshExprMVarAt lctx' dIntro.localInstances dIntro.type
          .syntheticOpaque dIntro.userName
        mIntro.assign mClean
        return mClean.mvarId!
      cur := { cur with mvarId := mNext }
  return cur

def runFcallGoal (g : Meta.Grind.Goal) (spec? : Option Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let some (wpArgs, callExpr) ← g.mvarId.withContext (wpHead? g.mvarId) |
    throwError "fcall: goal is not a `wp … (.call …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.call 8 do
    throwError "fcall: head expression is not a function call"
  let parent := (← g.mvarId.getDecl).lctx
  let hSpec ← g.mvarId.withContext do
    match spec? with
    | some h => pure h
    | none => resolveCalleeHyp wpArgs[0]! (callExpr.getArg! 3)
  let (gSpec, extraGoals, postHead) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallSite g.mvarId wpArgs callExpr hSpec
  let gSpec ← Elab.Tactic.Grind.liftGrindM (normCallSpecGoal gSpec)
  let contCountRef ← IO.mkRef (0 : Nat)
  let savedStepsRef ← IO.mkRef (#[] : Array (Array FC.Step))
  let cfg : FC.Config := { using? }
  let gs ← FC.runOn { g with mvarId := gSpec } cfg (pendingDecls? := pendingDecls?) do
    let ty ← FC.withCtx do instantiateMVars (← gSpec.getType)
    let sk ← peelCallSpec postHead ty
    let s ← get
    contCountRef.set s.conts.size
    for ge in s.predEqs do FC.solvePredEq ge
    let mut stepTraces : Array (Array FC.Step) := #[]
    for gt in s.tasks do
      let (_, steps) ← FC.solveTask gt
      stepTraces := stepTraces.push steps
    savedStepsRef.set stepTraces
    return #[(gSpec, sk)]
  let nConts ← contCountRef.get
  let savedSteps ← savedStepsRef.get
  let contGoals := gs.take nConts
  let pureGoals := gs.drop nConts
  let finalConts ← contGoals.mapM fun cg => do
    let cg ← tryResolveIteGoal cg
    let (_, m1) ← cg.mvarId.intros
    let cg1 ← childGoal g parent m1
    repackPostHeap cg1 parent savedSteps
  let extraGrindGoals ← extraGoals.mapM (childGoal g parent)
  return finalConts ++ pureGoals ++ extraGrindGoals

syntax (name := grindFcallTac) "fcall" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcall) "fcall" (ppSpace colGt term)? (" using " term)? : tactic

@[grind_tactic grindFcallTac] def evalGrindFcall : GrindTactic := fun stx => do
  let `(grind| fcall $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let spec? ← g.mvarId.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.mvarId.withContext do u.mapM (FC.elabUsing ·)
  let res ← runFcallGoal g spec? using?
  Elab.Tactic.Grind.replaceMainGoal res

@[tactic tacFcall] def evalTacFcall : Tactic := fun stx => do
  let `(tactic| fcall $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let decl ← g.getDecl
  let spec? ← g.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.withContext do u.mapM (FC.elabUsing ·)
  let residual ← FC.runIsolated g fun eg => do
    let gs ← runFcallGoal { eg with mvarId := g } spec? using?
      (pendingDecls? := some (decl.lctx, decl.localInstances, {}))
    return gs.map (·.mvarId)
  replaceMainGoal residual

end FC.C0Stepper

end
