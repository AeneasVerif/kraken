module

public import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.Std
public meta import Lean.Meta.Sym.Simp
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

theorem normIdx_toNat_shiftLeft_nat {w : Nat} (x : BitVec w) (n : Nat) :
    (x <<< n).toNat = (2 ^ n * x.toNat) % 2 ^ w := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem normIdx_toNat_shiftLeft_bv {w w' : Nat} (x : BitVec w) (y : BitVec w') :
    (x <<< y).toNat = (2 ^ y.toNat * x.toNat) % 2 ^ w := by
  rw [BitVec.shiftLeft_eq', normIdx_toNat_shiftLeft_nat]

theorem normIdx_toNat_ushiftRight_nat {w : Nat} (x : BitVec w) (n : Nat) :
    (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem normIdx_toNat_ushiftRight_bv {w w' : Nat} (x : BitVec w) (y : BitVec w') :
    (x >>> y).toNat = x.toNat / 2 ^ y.toNat := by
  rw [BitVec.ushiftRight_eq', normIdx_toNat_ushiftRight_nat]

theorem normIdx_toNat_OfNat (w a : Nat) :
    (OfNat.ofNat a : BitVec w).toNat = a % 2 ^ w := by
  change (BitVec.ofNat w a).toNat = a % 2 ^ w
  exact BitVec.toNat_ofNat a w

theorem normIdx_toNat_zeroExtend {w v : Nat} (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat % 2 ^ v := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]

theorem normIdx_bv32_setWidth64_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem normIdx_bv32_shr1_nat_toNat (x : BitVec 32) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem normIdx_bv32_shr1_toNat (x : BitVec 32) :
    (x >>> 1#32).toNat = x.toNat / 2 := by
  rw [BitVec.ushiftRight_eq', show (1#32).toNat = 1 from rfl]
  exact normIdx_bv32_shr1_nat_toNat x

theorem normIdx_bv32_and_7fffffff_toNat (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem normIdx_nat_not_le (a b : Nat) : (¬a ≤ b) = (b < a) :=
  propext Nat.not_le

theorem normIdx_nat_not_lt (a b : Nat) : (¬a < b) = (b ≤ a) :=
  propext Nat.not_lt

theorem normIdx_not_not_lt (a b : Nat) : (¬¬a < b) = (a < b) :=
  propext Classical.not_not

theorem normIdx_not_not_le (a b : Nat) : (¬¬a ≤ b) = (a ≤ b) :=
  propext Classical.not_not

theorem normIdx_bv_lt {w : Nat} (x y : BitVec w) : (x < y) = (x.toNat < y.toNat) :=
  propext BitVec.lt_def

theorem normIdx_bv_le {w : Nat} (x y : BitVec w) : (x ≤ y) = (x.toNat ≤ y.toNat) :=
  propext BitVec.le_def

theorem normIdx_wrap_elim {t m : Nat} (h : t < m) : t % m = t :=
  Nat.mod_eq_of_lt h

theorem normIdx_mul_div_cancel_left {c t : Nat} (hc : 0 < c) : c * t / c = t :=
  Nat.mul_div_cancel_left t hc

theorem normIdx_mul_div_cancel_right {c t : Nat} (hc : 0 < c) : t * c / c = t :=
  Nat.mul_div_cancel t hc

theorem normIdx_mod_add_mod (a m b : Nat) : (a % m + b) % m = (a + b) % m := by
  simp [Nat.add_mod]

theorem normIdx_add_mod_mod (a b m : Nat) : (a + b % m) % m = (a + b) % m := by
  simp [Nat.add_mod]

theorem normIdx_mod_mul_mod (a m b : Nat) : (a % m * b) % m = (a * b) % m := by
  simp [Nat.mul_mod]

theorem normIdx_mul_mod_mod (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  simp [Nat.mul_mod]

theorem normIdx_mod_mod (a m : Nat) : a % m % m = a % m :=
  Nat.mod_mod a m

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

private def hasConstAny (e : Expr) (targets : Array Name) : Bool :=
  (e.find? fun sub =>
    match sub.constName? with
    | some n => targets.contains n
    | none => false).isSome

private def mentionsSpatialOrWp (e : Expr) : Bool :=
  hasConstAny e #[
    ``Std.ExtHashMap, ``Std.ExtHashMap.sep,
    `LeanQbe.T.Mem, `Kraken.Mem,
    `LeanQbe.T.wp, `LeanQbe.T.Func.wp, `LeanQbe.T.Post, `LeanQbe.T.XPost,
    ``LeanQbe.T.bytes, ``LeanQbe.T.region, ``LeanQbe.T.cell, ``LeanQbe.T.cell64,
    ``LeanQbe.T.array, ``LeanQbe.T.array64
  ]

private def needsBvIdxNorm (ty : Expr) : Bool :=
  if ty.hasExprMVar then false
  else
    let nonDep := match ty.consumeMData with
      | .forallE _ _ b _ => !b.hasLooseBVar 0
      | _ => true
    nonDep && !mentionsSpatialOrWp ty &&
      hasConstAny ty #[``BitVec.toNat] &&
      hasConstAny ty #[
        ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight,
        ``HMul.hMul, ``BitVec.setWidth, ``BitVec.zeroExtend, ``HAnd.hAnd
      ]

private partial def evalNormIdxNat? (e0 : Expr) : Option Nat := do
  let e := e0.consumeMData
  if let some n := e.rawNatLit? then return n
  if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Nat then
    return ← evalNormIdxNat? (e.getArg! 1)
  if e.isAppOfArity ``Nat.succ 1 then
    return (← evalNormIdxNat? e.appArg!) + 1
  if e.isAppOfArity ``BitVec.toNat 2 then
    let w ← evalNormIdxNat? (e.getArg! 0)
    if w > 256 then failure
    let v := (e.getArg! 1).consumeMData
    if v.isAppOfArity ``BitVec.ofNat 2 || v.isAppOfArity ``OfNat.ofNat 3 then
      return (← evalNormIdxNat? (v.getArg! 1)) % 2 ^ w
    failure
  let fn := e.getAppFn
  let args := e.getAppArgs
  if args.size == 6 && (args[0]!).isConstOf ``Nat then
    let a ← evalNormIdxNat? args[4]!
    let b ← evalNormIdxNat? args[5]!
    if fn.isConstOf ``HAdd.hAdd then return a + b
    if fn.isConstOf ``HSub.hSub then return a - b
    if fn.isConstOf ``HMul.hMul then return a * b
    if fn.isConstOf ``HDiv.hDiv then return a / b
    if fn.isConstOf ``HMod.hMod then return a % b
    if fn.isConstOf ``HPow.hPow then if b ≤ 256 then return a ^ b else failure
  if args.size == 2 then
    let a ← evalNormIdxNat? args[0]!
    let b ← evalNormIdxNat? args[1]!
    if fn.isConstOf ``Nat.add then return a + b
    if fn.isConstOf ``Nat.sub then return a - b
    if fn.isConstOf ``Nat.mul then return a * b
    if fn.isConstOf ``Nat.div then return a / b
    if fn.isConstOf ``Nat.mod then return a % b
    if fn.isConstOf ``Nat.pow then if b ≤ 256 then return a ^ b else failure
  failure

private def twoPowExp? (e0 : Expr) : Option Nat :=
  let e := e0.consumeMData
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat &&
      evalNormIdxNat? (e.getArg! 4) == some 2 then
    evalNormIdxNat? (e.getArg! 5)
  else if e.isAppOfArity ``Nat.pow 2 && evalNormIdxNat? (e.getArg! 0) == some 2 then
    evalNormIdxNat? (e.getArg! 1)
  else none

private def normIdxEvalGround : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  if e0.hasFVar || e0.hasMVar || e0.hasLooseBVars then return .rfl
  if e0.isAppOfArity ``Eq 3 || e0.isAppOfArity ``Ne 3 || e0.isAppOfArity ``Iff 2 ||
     e0.isAppOfArity ``LT.lt 4 || e0.isAppOfArity ``LE.le 4 ||
     e0.isAppOfArity ``GT.gt 4 || e0.isAppOfArity ``GE.ge 4 then
    return .rfl
  if let some w := twoPowExp? e0 then
    if w > 8 then return .rfl
  if e0.isAppOfArity ``HSub.hSub 6 && (e0.getArg! 0).isConstOf ``Nat then
    if (twoPowExp? (e0.getArg! 4)).any (· > 8) then return .rfl
  if !e0.isRawNatLit && (← inferType e0).isConstOf ``Nat then
    if let some v := evalNormIdxNat? e0 then
      if v ≤ 65536 then
        let vE ← Sym.share (mkNatLit v)
        if Sym.isSameExpr e vE then return .rfl
        let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) vE
        return .step vE pf (done := true)
    return .rfl
  Sym.Simp.evalGround {} e0

private def normIdxGrindConfig (base : Lean.Grind.Config := {}) : Lean.Grind.Config :=
  { base with
    ematch := 0
    branches := 0
    splits := 0
    splitIte := false
    splitMatch := false
    splitIndPred := false
    splitImp := false
    ext := false
    funext := false
    mbtc := false }

private def runChildBoundedGrind? (goal1 : Meta.Grind.Goal) (prop : Expr)
    (methods : Meta.Grind.MethodsRef) (ctx : Meta.Grind.Context) (st : Meta.Grind.State) :
    Sym.SymM (Option Expr) := do
  let prop ← Sym.instantiateMVarsS prop
  if prop.hasExprMVar then return none
  let ctx' : Meta.Grind.Context := { ctx with config := normIdxGrindConfig ctx.config }
  let savedIssues ← Sym.getIssues
  try
    let res ← (do
      let decl ← goal1.mvarId.getDecl
      let mvar ← mkFreshExprMVarAt decl.lctx decl.localInstances prop .syntheticOpaque
      let some mContra ← mvar.mvarId!.byContra? | return none
      let (fvar, mContra) ← mContra.intro1
      let g2 := { goal1 with mvarId := mContra }
      let g2 ← Meta.Grind.GoalM.run' g2 do
        let d ← fvar.getDecl
        let r ← Meta.Grind.preprocess d.type
        let pf ← r.getProof
        Meta.Grind.add r.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) d.type r.expr pf d.toExpr)
      if (← Meta.Grind.solve g2).isSome then
        return none
      let pf ← instantiateMVars mvar
      if pf.hasSyntheticSorry || pf.hasExprMVar then return none
      return some pf : Meta.Grind.GrindM (Option Expr)) methods ctx' |>.run' st
    return res
  catch _ =>
    return none
  finally
    modifyThe Sym.State fun s => { s with issues := savedIssues }

private abbrev ChildTier2Cache :=
  Option (MVarId × Meta.Grind.Goal × Meta.Grind.State × Std.HashMap Expr (Option Expr))

private def mkChildTier2Factory :
    Meta.Grind.GrindM (MVarId → Expr → Sym.SymM (Option Expr)) := do
  let methods ← Meta.Grind.getMethodsRef
  let ctx ← readThe Meta.Grind.Context
  let st0 ← get
  let cacheRef ← IO.mkRef (none : ChildTier2Cache)
  let buildFor (cur : MVarId) : Sym.SymM (Meta.Grind.Goal × Meta.Grind.State) := do
    let decl ← cur.getDecl
    (do
      let pm ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False)
      let g0 ← Meta.Grind.mkGoal pm.mvarId!
      let g1 ← Meta.Grind.GoalM.run' g0 <|
        withLCtx decl.lctx decl.localInstances (FC.internaliseDecls decl.lctx {})
      return (g1, ← get) : Meta.Grind.GrindM _) methods ctx |>.run' st0
  return fun cur prop => do
    let (goal1, st, memo) ← match ← cacheRef.get with
      | some (mid, g1, s1, m) =>
        if mid == cur then pure (g1, s1, m)
        else
          let (g1', s1') ← buildFor cur
          cacheRef.set (some (cur, g1', s1', {}))
          pure (g1', s1', {})
      | none =>
        let (g1', s1') ← buildFor cur
        cacheRef.set (some (cur, g1', s1', {}))
        pure (g1', s1', {})
    if let some cached := memo[prop]? then return cached
    let res ← runChildBoundedGrind? goal1 prop methods ctx st
    cacheRef.set (some (cur, goal1, st, memo.insert prop res))
    return res

private initialize normIdxThmsRef : IO.Ref (Option Sym.Simp.Theorems) ← IO.mkRef none

private def normIdxThmNames : Array Name := #[
  ``BitVec.toNat_add, ``BitVec.toNat_sub, ``BitVec.toNat_mul,
  ``BitVec.toNat_udiv, ``BitVec.toNat_umod, ``BitVec.toNat_and,
  ``BitVec.toNat_setWidth, ``BitVec.toNat_ofNat,
  ``normIdx_toNat_zeroExtend,
  ``normIdx_toNat_shiftLeft_nat, ``normIdx_toNat_shiftLeft_bv,
  ``normIdx_toNat_ushiftRight_nat, ``normIdx_toNat_ushiftRight_bv,
  ``normIdx_toNat_OfNat,
  ``normIdx_bv32_setWidth64_toNat,
  ``normIdx_bv32_shr1_nat_toNat, ``normIdx_bv32_shr1_toNat,
  ``normIdx_bv32_and_7fffffff_toNat,
  ``Nat.add_zero, ``Nat.zero_add, ``Nat.mul_one, ``Nat.one_mul,
  ``Nat.mul_zero, ``Nat.zero_mul, ``Nat.sub_zero, ``Nat.div_one,
  ``Nat.shiftLeft_eq, ``Nat.shiftRight_eq_div_pow,
  ``normIdx_mod_add_mod, ``normIdx_add_mod_mod,
  ``normIdx_mod_mul_mod, ``normIdx_mul_mod_mod, ``normIdx_mod_mod,
  ``normIdx_nat_not_le, ``normIdx_nat_not_lt,
  ``normIdx_not_not_lt, ``normIdx_not_not_le,
  ``normIdx_bv_lt, ``normIdx_bv_le
]

private def getNormIdxThms : MetaM Sym.Simp.Theorems := do
  if let some thms ← normIdxThmsRef.get then return thms
  let mut thms : Sym.Simp.Theorems := {}
  for d in normIdxThmNames do
    thms := thms.insert (← Sym.Simp.mkTheoremFromDecl d)
  normIdxThmsRef.set (some thms)
  return thms

private def normIdxDivAndMask : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  let div? :=
    if e0.isAppOfArity ``HDiv.hDiv 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.div 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  if let some (num, den) := div? then
    if let some cv := evalNormIdxNat? den then
      if cv > 0 then
        let mul? :=
          let n0 := num.consumeMData
          if n0.isAppOfArity ``HMul.hMul 6 && (n0.getArg! 0).isConstOf ``Nat then
            some (n0.getArg! 4, n0.getArg! 5)
          else if n0.isAppOfArity ``Nat.mul 2 then
            some (n0.getArg! 0, n0.getArg! 1)
          else none
        if let some (a, b) := mul? then
          if evalNormIdxNat? a == some cv then
            let hPos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, den])
            let pf ← mkExpectedTypeHint
              (mkApp3 (mkConst ``normIdx_mul_div_cancel_left) den b hPos) (← mkEq e b)
            return .step b pf
          if evalNormIdxNat? b == some cv then
            let hPos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, den])
            let pf ← mkExpectedTypeHint
              (mkApp3 (mkConst ``normIdx_mul_div_cancel_right) den a hPos) (← mkEq e a)
            return .step a pf
  let and? :=
    if e0.isAppOfArity ``HAnd.hAnd 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.land 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  if let some (a, m) := and? then
    if let some mv := evalNormIdxNat? m then
      if mv > 0 && (mv &&& (mv + 1)) == 0 then
        let k := Nat.log2 (mv + 1)
        let kE := mkNatLit k
        let powE ← mkAppM ``HPow.hPow #[mkNatLit 2, kE]
        let e' ← mkAppM ``HMod.hMod #[a, powE]
        let pf ← mkExpectedTypeHint
          (mkApp2 (mkConst ``Nat.and_two_pow_sub_one_eq_mod) a kE) (← mkEq e e')
        return .step e' pf
  return .rfl

private def normIdxWrapElim (tier2 : Expr → Sym.SymM (Option Expr)) : Sym.Simp.Simproc :=
    fun e => do
  let e0 := e.consumeMData
  let mod? :=
    if e0.isAppOfArity ``HMod.hMod 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.mod 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  let some (t, m) := mod? | return .rfl
  if (twoPowExp? m).isSome || (evalNormIdxNat? m).any (· > 0) then
    let prop ← mkAppM ``LT.lt #[t, m]
    if let some hLt ← tier2 prop then
      return .step t (mkApp3 (mkConst ``normIdx_wrap_elim) t m hLt)
  return .rfl

private def collapseNestedOfNatStep : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty := e.getArg! 0
    let val := e.getArg! 1
    let inst := e.getArg! 2
    if ty.isConstOf ``Nat && val.isAppOfArity ``OfNat.ofNat 3 &&
       inst.isAppOfArity ``instOfNatNat 1 then
      return .step val
  return .rfl

private def runNormIdxSym (ty : Expr) (methods : Sym.Simp.Methods) :
    Sym.SymM (Expr × Option Expr) := do
  let run1 (e : Expr) : Sym.SymM (Expr × Option Expr) := do
    let e0 ← instantiateMVars e
    let ePre ← Sym.preprocessExpr e0
    match ← Sym.simp ePre methods with
    | .rfl _ _ => return (e0, none)
    | .step e' h _ _ => return (e', some h)
  let (ty1, pf1?) ← run1 ty
  let some h1 := pf1? | return (ty1, none)
  let (ty2, pf2?) ← run1 ty1
  match pf2? with
  | none => return (ty1, some h1)
  | some h2 => return (ty2, some (← mkEqTrans h1 h2))

/-- Normalise C0 terms in new local declarations (including `Val (.bits n)` → `BitVec n`) and, for
non-`wp` goals, in the target (where call-spec instantiations leave `Arg.val` terms).
When `framecalc.normIdx = true`, also splits new `Exists`/`And` declarations and normalizes
new non-spatial pure `Prop` hypotheses containing `BitVec.toNat` with bitvector/scaling ops. -/
private def normNewGoal (m : MVarId) (parent : LocalContext) :
    Meta.Grind.GrindM MVarId := m.withContext do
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
  unless FC.framecalc.normIdx.get (← getOptions) do
    return m
  for d in (← m.getDecl).lctx do
    if d.isImplementationDetail || parent.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    let ty' ← Sym.dsimp (← Sym.shareCommonWithoutChecks ty)
      (methods := { post := collapseNestedOfNatStep })
    if ty' != ty then
      m ← m.replaceLocalDeclDefEq d.fvarId ty'
  let mut cur ← splitNew m parent
  let mut candIds : Array FVarId := #[]
  for d in (← cur.getDecl).lctx do
    if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
    let ty ← instantiateMVars d.type
    if !(← cur.withContext (isProp ty)) then continue
    if ← cur.withContext (FC.isSpatialHyp ty) then continue
    if needsBvIdxNorm ty then
      candIds := candIds.push d.fvarId
  if candIds.isEmpty then
    return cur
  let thms ← getNormIdxThms
  let tier2For ← mkChildTier2Factory
  for i in [:candIds.size] do
    let fid := candIds[i]!
    let (cur', subst) ← cur.withContext do
      let some decl := (← getLCtx).find? fid | return (cur, ({} : FVarSubst))
      let ty ← instantiateMVars decl.type
      let methods : Sym.Simp.Methods := {
        pre := Sym.Simp.simpControl >> Sym.Simp.simpArrowTelescope
        post := normIdxEvalGround <|> thms.rewrite <|> normIdxDivAndMask <|>
          normIdxWrapElim (tier2For cur)
      }
      let (ty', pf?) ← runNormIdxSym ty methods
      let some hEq := pf? | return (cur, ({} : FVarSubst))
      let res ← cur.replaceLocalDecl fid ty' hEq
      return (res.mvarId, res.subst)
    if cur' != cur then
      for j in [i + 1 : candIds.size] do
        if let .fvar newId := subst.get candIds[j]! then
          candIds := candIds.set! j newId
    cur := cur'
  return cur

/-- A goal produced by a `TacticM` step from the Grind goal `g` (whose context is `parent`): its new
hypotheses are split (`splitNew`), and it keeps `g`'s E-graph, internalising only the declarations
it added. A goal whose context dropped some of `parent`'s declarations gets a fresh E-graph. -/
def childGoal (g : Meta.Grind.Goal) (parent : LocalContext) (m : MVarId) :
    GrindTacticM Meta.Grind.Goal := do
  let normIdx := FC.framecalc.normIdx.get (← getOptions)
  let m ← Elab.Tactic.Grind.liftGrindM (normNewGoal m parent)
  let m ← if normIdx then pure m else splitNew m parent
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

private def foldPkChains (g : Meta.Grind.Goal) (entryFVars : Std.HashSet FVarId) :
    GrindTacticM (Option Meta.Grind.Goal) := do
  let (mNew?, lctxChanged) ← Elab.Tactic.Grind.liftGrindM <|
    FC.foldPkOnGoal g.mvarId .wildcard (egoal? := some g) (entryFVars? := some entryFVars)
  match mNew? with
  | none => return none
  | some mNew =>
    if mNew == g.mvarId then
      return some g
    else if lctxChanged then
      let g' ← Elab.Tactic.Grind.liftGrindM do
        let g0 ← Meta.Grind.mkGoal mNew
        let d ← mNew.getDecl
        Meta.Grind.GoalM.run' g0 <|
          withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx {})
      return some g'
    else
      return some { g with mvarId := mNew }

private def runFsteps (unrollGroup : Bool) : GrindTacticM Unit := do
  let mut fuel := 10000
  let mut todo ← Elab.Tactic.Grind.getGoals
  let mut done : List Meta.Grind.Goal := []
  let doFoldPk := FC.framecalc.foldPk.get (← getOptions)
  let entryFVars ← if doFoldPk then
    todo.foldlM (init := ({} : Std.HashSet FVarId)) fun acc g => do
      let d ← g.mvarId.getDecl
      return d.lctx.foldl (init := acc) fun s ld => s.insert ld.fvarId
  else
    pure {}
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
    | .notSteppable =>
      if doFoldPk then
        if let some g' ← foldPkChains g entryFVars then
          done := done ++ [g']
      else
        done := done ++ [g]
    | .stuck _ => done := done ++ [g]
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
