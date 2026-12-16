module

public import LeanQbe.T.OptUtil

/-!
# Diamond `jnz` → `select` If-Conversion (`Func.ifOpt` / `Func.ifOptBits`)

Pure 100%-PHOAS if-conversion pass (`ifOpt` / `Func.ifOpt` / `Func.ifOptBits`) using local label
tagging `JLabel L ts` (no `reify`/`TFlat`):

* Recognizes 1-block join groups `.group (sig := [ts]) (.cons joinBlk .nil) k` and (under
  `bitsOnly = true`) arbitrary-position `.jnz c thenArm elseArm` diamonds targeting a tagged
  `.group` binder or `.ret`:
  - **Pure diamonds**: each arm has `≤ 4` pure, total, non-UB `isSafeOp` `.let_` instructions and
    `≤ 2` nested `.jnz` levels (excluding `udiv`/`sdiv`/`urem`/`srem`, `udiv0`..`srem0`, float ops,
    `.load`, `.store`, `.call`),
  - **Same-address store-sinking diamonds**: both arms compute `≤ 12` `isSafeOp` `.let_`s and `≤ 2`
    matched pre-store `.load`s (via `SymTbl` GVN) leading to a `.store` of identical non-float type
    and symbolic address key (`fKeyBeq`), sinking one branchless `.select` + `.store`,
  - **Short-circuit guarded diamonds & multi-way store chains (`bitsOnly = true`)**: forwards
    0-parameter non-recursive `.group (sig := [[]])` shared `else`/`then` blocks into guarded inner
    `&&`/`||` diamonds without speculating guarded bounds loads, and runs 3 peeling rounds to
    collapse multi-way `if / else if / else` store chains, followed by `Func.cmpSink`.
* Preserves `.group` structure for `SimplifyGroupPlan` and never turns `.select` into `.jnz`.

Correctness (`LeanQbe/T/IfOptLemmas.lean`): `ifOpt_wp`, `ifOpt_wf`, `Func.ifOpt_wf`,
`Func.ifOpt_spec`, `Func.ifOptBits_wf`, `Func.ifOptBits_spec`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

public section

namespace LeanQbe.T

namespace IfOptImpl

/-! ## Local PHOAS label tagging and symbolic value keys -/

set_option genInjectivity true in set_option genCtorIdx true in
/-- Label representation for `IfOpt`: `outer` preserves enclosing labels, `loc` tags the current
1-block `.group` binder for `checkDiamondWith`, and `tag` tags every `.group` binder with a unique
binder `id` alongside its PHOAS label `lbl` for arbitrary-position diamond conversion. -/
inductive JLabel (L : List Ty → Type) : List Ty → Type
  | outer {ts : List Ty} : L ts → JLabel L ts
  | loc {ts : List Ty} (id : Nat) : JLabel L ts
  | tag {ts : List Ty} (id : Nat) (lbl : L ts) : JLabel L ts

/-- Tag every binder in a `.group` label tuple `Js` with consecutive IDs starting at `depth`. -/
@[expose] def tagLabels {L : List Ty → Type} (depth : Nat) :
    {sig : List (List Ty)} → Tup L sig → Tup (JLabel L) sig
  | [], () => ()
  | _ :: _, (j, Js) => (.tag depth j, tagLabels (depth + 1) Js)

/-- Extract the underlying PHOAS label from `JLabel` (`loc` has no underlying label). -/
@[expose] def unwrapJLabel {L : List Ty → Type} {ts : List Ty} : JLabel L ts → Option (L ts)
  | .outer l => some l
  | .tag _ l => some l
  | .loc _ => none

/-- Input variable representation in `ifOpt`: output operand paired with symbolic `FKey`. -/
abbrev IVal (V : Ty → Type) (t : Ty) : Type := Arg V t × FKey t

/-- Output operand of an `Arg (IVal V) t`. -/
@[expose] def iout {V : Ty → Type} {t : Ty} : Arg (IVal V) t → Arg V t
  | .var p => p.1
  | .imm c => .imm c

/-- Symbolic key of an `Arg (IVal V) t`. -/
@[expose] def ikey {V : Ty → Type} {t : Ty} : Arg (IVal V) t → FKey t
  | .var p => p.2
  | .imm c => .imm c

/-- Map `iout` across an operand tuple. -/
abbrev tupIOut {V : Ty → Type} :
    {ts : List Ty} → Tup (Arg (IVal V)) ts → Tup (Arg V) ts :=
  tupMapArg fun _ => iout

/-- Wrap bound output variables `xs : Tup V ts` into fresh `IVal V`s starting at `next`. -/
abbrev freshIVals {V : Ty → Type} : (ts : List Ty) → Tup V ts → Nat → Tup (IVal V) ts :=
  tupFreshWith fun x next => (.var x, .var next)

/-- Inhabited dummy `IVal V` tuple for speculative diamond inspection (never emitted). -/
@[expose] def dummyIVals {V : Ty → Type} : (ts : List Ty) → Nat → Tup (IVal V) ts
  | [], _ => ()
  | _ :: ts, next => ((.imm default, .var next), dummyIVals ts (next + 1))

/-! ## Safe speculative opcode whitelist and diamond pattern checker -/

/-- Whitelist of pure, total, non-UB opcodes eligible for speculative hoisting in `IfOpt`. -/
@[expose] def isSafeOp {sig rs : List Ty} (code : OpCode sig rs) : Bool :=
  let nf (t : Ty) : Bool := !t.hasFloat
  let tr1 : Ty → Bool := fun _ => true
  let tr2 : Ty → Ty → Bool := fun _ _ => true
  let trn : Nat → Bool := fun _ => true
  let fl1 : Ty → Bool := fun _ => false
  let fln : Nat → Bool := fun _ => false
  let s128 (t : Ty) : Bool := t.size != 0 && t.size % 128 == 0
  let s128b (t : Ty) (_ : BitVec 8) : Bool := s128 t
  let trb : Ty → BitVec 8 → Bool := fun _ _ => true
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    tr1 nf nf nf nf tr1 tr1 tr1 tr1 trb nf nf nf nf nf trn trn Ty.bswapOk trn trn trn trn trn
    (fun _ t _ _ => nf t) tr1 (fun _ _ _ => true) Nat.ble Nat.ble (fun m n => Nat.ble n m) trn
    trn trn trn trn fln fln fln fln fln fln fln fln tr2 tr2 (fun _ _ _ => true) s128b s128 s128b
    s128b true true true (fun _ _ => true) tr1 tr2 (fun _ _ _ => true) (fun _ _ _ => true) trb tr2
    fl1 fl1 fl1 fl1 fl1 fl1 fl1 fl1 (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ => false) fl1

/-- Type eligible for `select` conversion (leaves are `.bool` and `.bits`, no floats). -/
@[expose] def isSelectTy (t : Ty) : Bool := !t.hasFloat

/-- Signature eligible for `select` conversion. -/
@[expose] def isSelectSig (ts : List Ty) : Bool := ts.all isSelectTy

/-- Variant of `isSelectTy` optionally restricting to machine `.bits` (`8`/`16`/`32`/`64`) so
post-`Legal` targets never see `.select .bool` or `.select (.pair ..)`. -/
@[expose] def isSelectTyWith (bitsOnly : Bool) (t : Ty) : Bool :=
  if bitsOnly then
    Ty.casesOn t false (fun n => [8, 16, 32, 64].contains n) (fun _ => false) (fun _ _ => false)
  else isSelectTy t

/-- Signature filter parameterized by `bitsOnly`. -/
@[expose] def isSelectSigWith (bitsOnly : Bool) (ts : List Ty) : Bool :=
  ts.all (isSelectTyWith bitsOnly)

set_option genInjectivity true in set_option genCtorIdx true in
/-- Target recognized by `checkArm`: a local `.group` binder `loc`, an arbitrary-position tagged
binder `tag`, or function return `ret`. -/
inductive ArmTarget : Type
  | loc (jId : Nat) (jTs : List Ty)
  | tag (jId : Nat) (jTs : List Ty)
  | ret

set_option genInjectivity true in set_option genCtorIdx true in
/-- Plan for one arm of a matched diamond, permitting pure `.let_`s and bounded nested `.jnz`
sub-diamonds up to `.jump` or `.ret`. -/
inductive ArmPlan : Type
  | jump
  | ret
  | let_ (rest : ArmPlan)
  | jnz (pT pE : ArmPlan)

set_option genInjectivity true in set_option genCtorIdx true in
/-- Post-store pure tail plan up to `.jump` or `.ret`. -/
inductive StoreTail : Type
  | jump
  | ret
  | let_ (rest : StoreTail)

set_option genInjectivity true in set_option genCtorIdx true in
/-- Per-instruction action for hoisting a store-diamond arm prefix up to `.store`. -/
inductive StoreStep : Type
  | let_ (rest : StoreStep)
  | loadEmit (rest : StoreStep)
  | loadReuse (slot : Nat) (rest : StoreStep)
  | store (tail : StoreTail)

/-- Matched two-arm common-address store-sinking diamond plan at `.jnz c t e`. -/
structure StoreDiamondPlan : Type where
  armT : StoreStep
  armE : StoreStep
  storeTy : Ty
  numLoads : Nat

set_option genInjectivity true in set_option genCtorIdx true in
/-- Structural plan for a matched diamond inside a 1-block `.group` continuation. -/
inductive DiamondPlan : Type
  | jnz (pT pE : ArmPlan)
  | jnzStore (sp : StoreDiamondPlan)
  | let_ (rest : DiamondPlan)
  | load (rest : DiamondPlan)
  | store (rest : DiamondPlan)
  | call (rest : DiamondPlan)

set_option genInjectivity true in
/-- Tagged jump target discovered in a `jnz` arm during arbitrary-position conversion. -/
structure TaggedTarget (L : List Ty → Type) where
  jTs : List Ty
  jId : Nat
  lbl : L jTs

/-- Find the leftmost `.jump (.tag id lbl)` in an arm along `.let_` and `then` branches. -/
@[expose] def findFirstJump {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → Expr (IVal V) (JLabel L) rs → Option (TaggedTarget L)
  | 0, _ => none
  | _ + 1, .jump (ts := ts) (.tag id lbl) _ => some ⟨ts, id, lbl⟩
  | fuel + 1, .let_ (ts := ts) _ k => findFirstJump fuel (k (dummyIVals ts 0))
  | fuel + 1, .jnz _ t _ => findFirstJump fuel t
  | _ + 1, _ => none

/-- Check that `e` consists of at most `letFuel` total safe `.let_` bindings and at most
`jnzFuel` nested `.jnz` levels terminating at `tgt`. -/
@[expose] def checkArm {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tgt : ArmTarget) :
    Nat → Nat → Nat → Expr (IVal V) (JLabel L) rs → Option (ArmPlan × Nat)
  | jnzFuel, letFuel, next, .let_ (ts := ts) op k =>
    if isSafeOp op.code then
      match letFuel with
      | 0 => none
      | lf + 1 =>
        (checkArm tgt jnzFuel lf (next + ts.length) (k (dummyIVals ts next))).map
          fun (p, rem) => (.let_ p, rem)
    else none
  | _, letFuel, _, .jump (ts := ts) j _ =>
    ArmTarget.casesOn tgt
      (fun jId jTs => JLabel.casesOn (motive := fun _ => Option (ArmPlan × Nat)) j
        (fun _ => none)
        (fun id => if id == jId && Ty.listBeq ts jTs then some (.jump, letFuel) else none)
        (fun _ _ => none))
      (fun jId jTs => JLabel.casesOn (motive := fun _ => Option (ArmPlan × Nat)) j
        (fun _ => none) (fun _ => none)
        (fun id _ => if id == jId && Ty.listBeq ts jTs then some (.jump, letFuel) else none))
      none
  | _, letFuel, _, .ret _ =>
    ArmTarget.casesOn tgt (fun _ _ => none) (fun _ _ => none) (some (.ret, letFuel))
  | jnzFuel + 1, letFuel, next, .jnz _ t e' => do
    let (pT, rem1) ← checkArm tgt jnzFuel letFuel next t
    let (pE, rem2) ← checkArm tgt jnzFuel rem1 next e'
    pure (.jnz pT pE, rem2)
  | _, _, _, _ => none

/-- Pointwise `fKeyBeq` on a tuple of `FKey`s. -/
@[expose] def fKeysBeq : {ts : List Ty} → Tup FKey ts → Tup FKey ts → Bool
  | [], (), () => true
  | _ :: _, (a, as), (b, bs) => fKeyBeq a b && fKeysBeq as bs

/-- Fresh variable `FKey` tuple starting at `next`. -/
@[expose] def freshFKeys : (ts : List Ty) → Nat → Tup FKey ts
  | [], _ => ()
  | _ :: ts, next => (.var next, freshFKeys ts (next + 1))

/-- Inhabited dummy `IVal V` tuple carrying explicit symbolic `FKey`s. -/
@[expose] def dummyKeyIVals {V : Ty → Type} : (ts : List Ty) → Tup FKey ts → Tup (IVal V) ts
  | [], () => ()
  | _ :: ts, (k, ks) => ((.imm default, k), dummyKeyIVals ts ks)

/-- Map `ikey` across an operand tuple. -/
abbrev tupIKeys {V : Ty → Type} : {ts : List Ty} → Tup (Arg (IVal V)) ts → Tup FKey ts :=
  tupMapArg fun _ => ikey

/-- Symbolic safe operation entry mapping `(sig, ts, code, args)` to canonical `FKey` outputs. -/
structure SymOpEntry : Type where
  sig : List Ty
  ts : List Ty
  code : OpCode sig ts
  args : Tup FKey sig
  res : Tup FKey ts

/-- Symbolic pre-store load entry mapping `(lt, addr)` to canonical load slot & `FKey`. -/
structure SymLoadEntry : Type where
  slot : Nat
  lt : Ty
  addr : FKey i64
  vn : Nat

/-- Value-numbering table used during store-diamond checking across `T` and `E`. -/
structure SymTbl : Type where
  vnNext : Nat
  ops : List SymOpEntry
  loads : List SymLoadEntry

/-- Look up a matching safe op `(sig, ts, code, args)` in `ops`. -/
@[expose] def findSymOp : List SymOpEntry → (sig ts : List Ty) → OpCode sig ts → Tup FKey sig →
    Option (Tup FKey ts)
  | [], _, _, _, _ => none
  | e :: es, sig, ts, code, args =>
    match listTyDecEq e.sig sig, listTyDecEq e.ts ts with
    | isTrue hs, isTrue hr =>
      let eArgs : Tup FKey sig := hs ▸ e.args
      let eCode : OpCode sig ts := hs ▸ hr ▸ e.code
      if fKeysBeq eArgs args then
        match decEq eCode code with
        | isTrue _ => some (hr ▸ e.res)
        | isFalse _ => findSymOp es sig ts code args
      else findSymOp es sig ts code args
    | _, _ => findSymOp es sig ts code args

set_option backward.match.sparseCases true in
/-- Intern a safe op into `tbl`, treating `.copy` transparently as an alias to its input key. -/
@[expose] def SymTbl.internOp (tbl : SymTbl) : {sig ts : List Ty} →
    OpCode sig ts → Tup FKey sig → Tup FKey ts × SymTbl
  | _, _, .copy _, (k, ()) => ((k, ()), tbl)
  | sig, ts, code, args =>
    match findSymOp tbl.ops sig ts code args with
    | some res => (res, tbl)
    | none =>
      let res := freshFKeys ts tbl.vnNext
      let entry : SymOpEntry := ⟨sig, ts, code, args, res⟩
      (res, { tbl with vnNext := tbl.vnNext + ts.length, ops := entry :: tbl.ops })

/-- Look up a matching pre-store load `(lt, addr)` in `loads`. -/
@[expose] def findSymLoad : List SymLoadEntry → (lt : Ty) → FKey i64 → Option SymLoadEntry
  | [], _, _ => none
  | e :: es, lt, addr =>
    match tyDecEq e.lt lt with
    | isTrue _ => if fKeyBeq e.addr addr then some e else findSymLoad es lt addr
    | isFalse _ => findSymLoad es lt addr

/-- Result of checking one arm of a store-sinking diamond. -/
structure StoreArmPlan : Type where
  step : StoreStep
  storeTy : Ty
  storeAddr : FKey i64
  hitSlots : List Nat

/-- Find the leftmost `.jump (.tag id lbl)` in a store-diamond arm along
`.let_`, `.load`, `.store`. -/
@[expose] def findFirstJumpStore {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → Expr (IVal V) (JLabel L) rs → Option (TaggedTarget L)
  | 0, _ => none
  | _ + 1, .jump (ts := ts) (.tag id lbl) _ => some ⟨ts, id, lbl⟩
  | fuel + 1, .let_ (ts := ts) _ k => findFirstJumpStore fuel (k (dummyIVals ts 0))
  | fuel + 1, .load _ _ k => findFirstJumpStore fuel (k (.imm default, .var 0))
  | fuel + 1, .store _ _ k => findFirstJumpStore fuel k
  | _ + 1, _ => none

/-- Check that a post-`.store` tail consists of at most `letFuel` safe `.let_`s up to `tgt`. -/
@[expose] def checkStoreTail {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tgt : ArmTarget) : Nat → Expr (IVal V) (JLabel L) rs → Option StoreTail
  | letFuel, .let_ (ts := ts) op k =>
    if isSafeOp op.code then
      match letFuel with
      | 0 => none
      | lf + 1 => (checkStoreTail tgt lf (k (dummyIVals ts 0))).map .let_
    else none
  | _, .jump (ts := ts) j _ =>
    ArmTarget.casesOn tgt
      (fun jId jTs => JLabel.casesOn (motive := fun _ => Option StoreTail) j (fun _ => none)
        (fun id => if id == jId && Ty.listBeq ts jTs then some .jump else none) (fun _ _ => none))
      (fun jId jTs => JLabel.casesOn (motive := fun _ => Option StoreTail) j
        (fun _ => none) (fun _ => none)
        (fun id _ => if id == jId && Ty.listBeq ts jTs then some .jump else none))
      none
  | _, .ret _ =>
    ArmTarget.casesOn tgt (fun _ _ => none) (fun _ _ => none) (some .ret)
  | _, _ => none

/-- Check that an arm computes pure `isSafeOp` `.let_`s and matched pre-store `.load`s leading to a
single terminal `.store` followed by `checkStoreTail`. -/
@[expose] def checkStoreArm {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (tgt : ArmTarget) (allowNewLoads : Bool) :
    Nat → Nat → SymTbl → List Nat → Expr (IVal V) (JLabel L) rs →
    Option (StoreArmPlan × SymTbl)
  | letFuel, loadFuel, tbl, hits, .let_ (ts := ts) op k =>
    if isSafeOp op.code then
      match letFuel with
      | 0 => none
      | lf + 1 =>
        let (resKeys, tbl') := tbl.internOp op.code (tupIKeys op.args)
        (checkStoreArm tgt allowNewLoads lf loadFuel tbl' hits
          (k (dummyKeyIVals ts resKeys))).map fun (ap, t') =>
            ({ ap with step := .let_ ap.step }, t')
    else none
  | letFuel, loadFuel, tbl, hits, .load t a k =>
    let aKey := ikey a
    match findSymLoad tbl.loads t aKey with
    | some entry =>
      let hits' := if hits.contains entry.slot then hits else entry.slot :: hits
      let lv : IVal V t := (.imm default, .var entry.vn)
      (checkStoreArm tgt allowNewLoads letFuel loadFuel tbl hits' (k lv)).map
        fun (ap, t') => ({ ap with step := .loadReuse entry.slot ap.step }, t')
    | none =>
      if allowNewLoads then
        match loadFuel with
        | 0 => none
        | ldf + 1 =>
          let slot := tbl.loads.length
          let vn := tbl.vnNext
          let entry : SymLoadEntry := ⟨slot, t, aKey, vn⟩
          let tbl' : SymTbl := { tbl with vnNext := vn + 1, loads := tbl.loads ++ [entry] }
          let lv : IVal V t := (.imm default, .var vn)
          (checkStoreArm tgt allowNewLoads letFuel ldf tbl' (slot :: hits) (k lv)).map
            fun (ap, t') => ({ ap with step := .loadEmit ap.step }, t')
      else none
  | letFuel, _, tbl, hits, .store (t := st) _ a tail =>
    (checkStoreTail tgt letFuel tail).map fun tailPlan =>
      ({ step := .store tailPlan, storeTy := st, storeAddr := ikey a, hitSlots := hits }, tbl)
  | _, _, _, _, _ => none

/-- Match a common-address store-sinking diamond (RMW or pure store) across both arms of `.jnz`. -/
@[expose] def checkStoreArms {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bitsOnly : Bool) (tgt : ArmTarget) (next : Nat)
    (t e : Expr (IVal V) (JLabel L) rs) : Option StoreDiamondPlan := do
  let tbl0 : SymTbl := ⟨next, [], []⟩
  let (apT, tbl1) ← checkStoreArm tgt true 12 2 tbl0 [] t
  guard (isSelectTyWith bitsOnly apT.storeTy)
  let (apE, _) ← checkStoreArm tgt false 12 0 tbl1 [] e
  match tyDecEq apT.storeTy apE.storeTy with
  | isFalse _ => none
  | isTrue _ =>
    guard (fKeyBeq apT.storeAddr apE.storeAddr)
    let numLoads := tbl1.loads.length
    guard ((List.range numLoads).all fun s => apE.hitSlots.contains s)
    pure ⟨apT.step, apE.step, apT.storeTy, numLoads⟩

/-- Check whether `e` is a straight-line entry prefix ending in a diamond `.jnz` whose arms each
have `≤ 4` total safe `.let_`s and `≤ 2` nested `.jnz` levels jumping to `(.loc jId)` with
`select`-compatible signature `jTs`, or a common-address store-sinking diamond. -/
@[expose] def checkDiamondWith {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bitsOnly : Bool) (jId : Nat) (jTs : List Ty) (next : Nat) :
    Expr (IVal V) (JLabel L) rs → Option DiamondPlan
  | .let_ (ts := ts) _ k =>
    (checkDiamondWith bitsOnly jId jTs (next + ts.length) (k (dummyIVals ts next))).map .let_
  | .load _ _ k =>
    (checkDiamondWith bitsOnly jId jTs (next + 1) (k (.imm default, .var next))).map .load
  | .store _ _ k => (checkDiamondWith bitsOnly jId jTs next k).map .store
  | .call _ (bs := bs) _ k _ =>
    (checkDiamondWith bitsOnly jId jTs (next + bs.length) (k (dummyIVals bs next))).map .call
  | .jnz _ t e' =>
    if isSelectSigWith bitsOnly jTs then
      let fallback (_ : Unit) := (checkStoreArms bitsOnly (.loc jId jTs) next t e').map .jnzStore
      Option.casesOn (checkArm (.loc jId jTs) 2 4 next t) (fallback ()) fun rT =>
        Option.casesOn (checkArm (.loc jId jTs) 2 4 next e') (fallback ()) fun rE =>
          some (.jnz rT.1 rE.1)
    else none
  | _ => none

/-- Default (`bitsOnly = false`) alias for `checkDiamondWith`. -/
abbrev checkDiamond {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :=
  @checkDiamondWith V L rs false

/-! ## Hoisting pure arm prefixes and emitting scalar/pair `select`s -/

/-- Recombine pair components without emitting `mkpair` when both components are immediates. -/
@[expose] def mkPairIValArg {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {a b : Ty}
    (next : Nat) (x : Arg (IVal V) a) (y : Arg (IVal V) b)
    (cont : Nat → Arg (IVal V) (.pair a b) → Expr V L rs) : Expr V L rs :=
  match iout x, iout y with
  | .imm cx, .imm cy => cont next (.imm (cx, cy))
  | vx, vy =>
    .let_ (op2 (.mkpair a b) vx vy) fun (p, ()) =>
      cont (next + 1) (.var (.var p, .var next))

/-- Decompose a pair `Arg (IVal V) (.pair a b)` into component `Arg (IVal V)`s. -/
@[expose] def splitPairIVal {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {a b : Ty}
    (next : Nat) (p : Arg (IVal V) (.pair a b))
    (cont : Nat → Arg (IVal V) a → Arg (IVal V) b → Expr V L rs) : Expr V L rs :=
  match iout p with
  | .imm (c₁, c₂) => cont next (Arg.imm c₁) (Arg.imm c₂)
  | .var v =>
    .let_ (op1 (.unpair a b) (.var v)) fun (v₁, v₂, ()) =>
      cont (next + 2) (Arg.var (.var v₁, .var next)) (Arg.var (.var v₂, .var (next + 1)))

/-- Emit nested `.select`s across a single non-float type `t`, producing a fresh `Arg (IVal V) t`
with key deduplication when `fKeyBeq (ikey aT) (ikey aE)`. -/
@[expose] def emitSelectTyIVal {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) : (t : Ty) → Nat → Arg (IVal V) t → Arg (IVal V) t →
    (Nat → Arg (IVal V) t → Expr V L rs) → Expr V L rs
  | .bool, next, aT, aE, cont
  | .bits _, next, aT, aE, cont =>
    if fKeyBeq (ikey aT) (ikey aE) then cont next aT
    else
      .let_ (op3 (.select _) c (iout aT) (iout aE)) fun (r, ()) =>
        cont (next + 1) (.var (.var r, .var next))
  | .float _, next, aT, _, cont => cont next aT
  | .pair a b, next, aT, aE, cont =>
    if fKeyBeq (ikey aT) (ikey aE) then cont next aT
    else
      splitPairIVal next aT fun next₁ aT₁ aT₂ =>
      splitPairIVal next₁ aE fun next₂ aE₁ aE₂ =>
      emitSelectTyIVal c a next₂ aT₁ aE₁ fun next₃ r₁ =>
      emitSelectTyIVal c b next₃ aT₂ aE₂ fun next₄ r₂ =>
      mkPairIValArg next₄ r₁ r₂ cont

/-- Emit elementwise `.select`s over a tuple returning `Arg (IVal V)`s for composable nesting. -/
@[expose] def emitSelectTupIVal {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) : (ts : List Ty) → Nat →
    Tup (Arg (IVal V)) ts → Tup (Arg (IVal V)) ts →
    (Nat → Tup (Arg (IVal V)) ts → Expr V L rs) → Expr V L rs
  | [], next, (), (), cont => cont next ()
  | t :: ts, next, (aT, asT), (aE, asE), cont =>
    emitSelectTyIVal c t next aT aE fun next' r =>
    emitSelectTupIVal c ts next' asT asE fun next'' rs' =>
    cont next'' (r, rs')

/-- Emit nested `.select`s across a single non-float type `t`, returning an `Arg V t`. -/
@[expose] def emitSelectTy {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t : Ty) (next : Nat) (aT aE : Arg (IVal V) t)
    (cont : Nat → Arg V t → Expr V L rs) : Expr V L rs :=
  emitSelectTyIVal c t next aT aE fun next' r => cont next' (iout r)

/-- Emit elementwise `.select`s over a tuple of arguments `(argsT, argsE)`. -/
@[expose] def emitSelectTup {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (ts : List Ty) (next : Nat)
    (asT asE : Tup (Arg (IVal V)) ts)
    (cont : Tup (Arg V) ts → Expr V L rs) : Expr V L rs :=
  emitSelectTupIVal c ts next asT asE fun _ sel => cont (tupIOut sel)

/-- Hoist safe `.let_` instructions and bounded nested `.jnz` selects from a validated arm and
pass its final argument tuple to `cont`. -/
@[expose] def hoistArm {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (jTs : List Ty)
    (plan : ArmPlan) (next : Nat) (e : Expr (IVal V) (JLabel L) rs)
    (cont : Nat → Tup (Arg (IVal V)) jTs → Expr V L rs) : Expr V L rs :=
  let h := Expr.hlt (V := V) (L := L) (rs := rs)
  ArmPlan.casesOn plan
    (Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h)
      (fun {ts} _ args => dite (ts = jTs) (h := listTyDecEq ts jTs)
        (fun eq => cont next (eq ▸ args)) fun _ => h)
      (fun _ => h) (fun _ {_} _ => h) h (fun _ _ => h))
    (Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h)
      (fun vs => dite (rs = jTs) (h := listTyDecEq rs jTs)
        (fun eq => cont next (eq ▸ vs)) fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
    (fun rest => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun {ts} op k => .let_ ⟨op.code, tupIOut op.args⟩ fun xs =>
        hoistArm jTs rest (next + ts.length) (k (freshIVals ts xs next)) cont)
      (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h) (fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
    (fun pT pE => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h)
      (fun c t e' => hoistArm jTs pT next t fun next₁ argsT =>
        hoistArm jTs pE next₁ e' fun next₂ argsE =>
          emitSelectTupIVal (iout c) jTs next₂ argsT argsE cont)
      (fun _ _ => h) (fun _ => h) (fun _ {_} _ => h) h (fun _ _ => h))
  termination_by structural plan

/-- Hoist two planned `.jnz` arms, emit elementwise `.select`s, and pass selected args to `fin`. -/
@[expose] def hoistJnzArms {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (jTs : List Ty)
    (pT pE : ArmPlan) (next : Nat) (c : Arg (IVal V) .bool)
    (t e : Expr (IVal V) (JLabel L) rs) (fin : Tup (Arg V) jTs → Expr V L rs) : Expr V L rs :=
  hoistArm jTs pT next t fun next₁ argsT =>
  hoistArm jTs pE next₁ e fun next₂ argsE =>
  emitSelectTup (iout c) jTs next₂ argsT argsE fin

/-- Hoist a planned post-store pure tail up to `.jump` or `.ret`. -/
@[expose] def hoistStoreTail {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (jTs : List Ty)
    (plan : StoreTail) (next : Nat) (e : Expr (IVal V) (JLabel L) rs)
    (cont : Nat → Tup (Arg (IVal V)) jTs → Expr V L rs) : Expr V L rs :=
  let h := Expr.hlt (V := V) (L := L) (rs := rs)
  StoreTail.casesOn plan
    (Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h)
      (fun {ts} _ args => dite (ts = jTs) (h := listTyDecEq ts jTs)
        (fun eq => cont next (eq ▸ args)) fun _ => h)
      (fun _ => h) (fun _ {_} _ => h) h (fun _ _ => h))
    (Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h)
      (fun vs => dite (rs = jTs) (h := listTyDecEq rs jTs)
        (fun eq => cont next (eq ▸ vs)) fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
    (fun rest => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun {ts} op k => .let_ ⟨op.code, tupIOut op.args⟩ fun xs =>
        hoistStoreTail jTs rest (next + ts.length) (k (freshIVals ts xs next)) cont)
      (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h) (fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
  termination_by structural plan

/-- Hoist a planned store-diamond arm prefix, emitting/reusing matched pre-store `.load`s and
extracting the final `.store` value/address plus exit arguments. -/
@[expose] def hoistStoreStep {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (jTs : List Ty) (st : Ty) (plan : StoreStep) (next : Nat)
    (loads : List ((t : Ty) × IVal V t)) (e : Expr (IVal V) (JLabel L) rs)
    (cont : Nat → List ((t : Ty) × IVal V t) → Arg (IVal V) st → Arg (IVal V) i64 →
      Tup (Arg (IVal V)) jTs → Expr V L rs) : Expr V L rs :=
  let h := Expr.hlt (V := V) (L := L) (rs := rs)
  StoreStep.casesOn plan
    (fun rest => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun {ts} op k => .let_ ⟨op.code, tupIOut op.args⟩ fun xs =>
        hoistStoreStep jTs st rest (next + ts.length) loads (k (freshIVals ts xs next)) cont)
      (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h) (fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
    (fun rest => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h)
      (fun t a k => .load t (iout a) fun v =>
        let iv : IVal V t := (.var v, .var next)
        hoistStoreStep jTs st rest (next + 1) (loads ++ [⟨t, iv⟩]) (k iv) cont)
      (fun _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h) (fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
    (fun slot rest => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h)
      (fun t _ k => Option.casesOn loads[slot]? h fun p =>
        dite (p.1 = t) (h := tyDecEq p.1 t)
          (fun eq => hoistStoreStep jTs st rest next loads (k (eq ▸ p.2)) cont) fun _ => h)
      (fun _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h) (fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
    (fun tail => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h)
      (fun {st'} v a k => dite (st' = st) (h := tyDecEq st' st) (fun eq =>
        hoistStoreTail jTs tail next k fun next' exitArgs =>
          cont next' loads (eq ▸ v) a exitArgs) fun _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h) (fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
  termination_by structural plan

/-- Hoist two planned store-diamond arms, select the stored value, emit a single sunk `.store`,
and pass selected exit args to `fin`. -/
@[expose] def hoistStoreArms {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (jTs : List Ty)
    (sp : StoreDiamondPlan) (next : Nat) (c : Arg (IVal V) .bool)
    (t e : Expr (IVal V) (JLabel L) rs) (fin : Tup (Arg V) jTs → Expr V L rs) : Expr V L rs :=
  hoistStoreStep jTs sp.storeTy sp.armT next [] t fun next₁ loads₁ vT aT argsT =>
  hoistStoreStep jTs sp.storeTy sp.armE next₁ loads₁ e fun next₂ _ vE _ argsE =>
  emitSelectTy (iout c) sp.storeTy next₂ vT vE fun next₃ selVal =>
  .store selVal (iout aT) (emitSelectTup (iout c) jTs next₃ argsT argsE fin)

/-- Rewrite a planned diamond entry into hoisted `.let_`s + `.select`s + `.jump jLbl`. -/
@[expose] def hoistDiamond {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {jTs : List Ty}
    (jLbl : L jTs) (plan : DiamondPlan) (next : Nat)
    (e : Expr (IVal V) (JLabel L) rs) : Expr V L rs :=
  let h := Expr.hlt (V := V) (L := L) (rs := rs)
  DiamondPlan.casesOn plan
    (fun pT pE => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h)
      (fun c t e' => hoistJnzArms jTs pT pE next c t e' fun selArgs => .jump jLbl selArgs)
      (fun _ _ => h) (fun _ => h) (fun _ {_} _ => h) h (fun _ _ => h))
    (fun sp => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h)
      (fun c t e' => hoistStoreArms jTs sp next c t e' fun selArgs => .jump jLbl selArgs)
      (fun _ _ => h) (fun _ => h) (fun _ {_} _ => h) h (fun _ _ => h))
    (fun rest => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun {ts} op k => .let_ ⟨op.code, tupIOut op.args⟩ fun xs =>
        hoistDiamond jLbl rest (next + ts.length) (k (freshIVals ts xs next)))
      (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h) (fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
    (fun rest => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h)
      (fun t a k => .load t (iout a) fun v =>
        hoistDiamond jLbl rest (next + 1) (k (.var v, .var next)))
      (fun _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h) (fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
    (fun rest => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h)
      (fun v a k => .store (iout v) (iout a) (hoistDiamond jLbl rest next k))
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h)
      (fun _ _ {_} _ _ => h) (fun _ _ _ => h) (fun _ _ => h) (fun _ => h)
      (fun _ {_} _ => h) h (fun _ _ => h))
    (fun rest => Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => h) (fun _ _ => h) (fun _ _ => h) (fun _ _ _ => h) (fun _ _ _ => h)
      (fun f {_ bs} args k hint => .call f (hint := hint) (tupIOut args) fun xs =>
        hoistDiamond jLbl rest (next + bs.length) (k (freshIVals bs xs next)))
      (fun _ {_ _} _ _ _ => h) (fun _ {_ _} _ _ => h) (fun _ _ {_} _ _ => h)
      (fun _ _ _ => h) (fun _ _ => h) (fun _ => h) (fun _ {_} _ => h) h (fun _ _ => h))
  termination_by structural plan

set_option backward.match.sparseCases true in
/-- Attempt pure arbitrary-position `.jnz` diamond if-conversion. -/
@[expose] def tryPureJnzDiamond {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bitsOnly : Bool) (next : Nat) (c : Arg (IVal V) .bool)
    (t e : Expr (IVal V) (JLabel L) rs) : Option (Expr V L rs) :=
  match findFirstJump 8 t with
  | some ⟨jTs, jId, jLbl⟩ =>
    if isSelectSigWith bitsOnly jTs then
      match checkArm (.tag jId jTs) 2 4 next t, checkArm (.tag jId jTs) 2 4 next e with
      | some (pT, _), some (pE, _) =>
        some (hoistJnzArms jTs pT pE next c t e fun selArgs => .jump jLbl selArgs)
      | _, _ => none
    else none
  | none =>
    if isSelectSigWith bitsOnly rs then
      match checkArm .ret 2 4 next t, checkArm .ret 2 4 next e with
      | some (pT, _), some (pE, _) =>
        some (hoistJnzArms rs pT pE next c t e fun selArgs => .ret selArgs)
      | _, _ => none
    else none

/-- Attempt common-address store-sinking `.jnz` diamond if-conversion. -/
@[expose] def tryStoreJnzDiamond {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bitsOnly : Bool) (next : Nat) (c : Arg (IVal V) .bool)
    (t e : Expr (IVal V) (JLabel L) rs) : Option (Expr V L rs) :=
  match findFirstJumpStore 16 t with
  | some ⟨jTs, jId, jLbl⟩ =>
    if isSelectSigWith bitsOnly jTs then
      (checkStoreArms bitsOnly (.tag jId jTs) next t e).map fun sp =>
        hoistStoreArms jTs sp next c t e fun selArgs => .jump jLbl selArgs
    else none
  | none =>
    if isSelectSigWith bitsOnly rs then
      (checkStoreArms bitsOnly .ret next t e).map fun sp =>
        hoistStoreArms rs sp next c t e fun selArgs => .ret selArgs
    else none

/-- Attempt arbitrary-position `.jnz` diamond if-conversion at `.jnz c t e` targeting either a
tagged `.group` label or `.ret` (pure arms or common-address store-sinking diamond). -/
@[expose] def tryJnzDiamond {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bitsOnly : Bool) (next : Nat) (c : Arg (IVal V) .bool)
    (t e : Expr (IVal V) (JLabel L) rs) : Option (Expr V L rs) :=
  match tryPureJnzDiamond bitsOnly next c t e with
  | some e' => some e'
  | none => tryStoreJnzDiamond bitsOnly next c t e

/-- True iff `e` is `.jump (ts := []) (.tag id _) ()` with `id == bId`. -/
@[expose] def isJumpTag0 {V : Ty → Type} {L : List Ty → Type} (bId : Nat) {rs : List Ty}
    (e : Expr (IVal V) (JLabel L) rs) : Bool :=
  Expr.casesOn (motive_1 := fun _ => Bool) e
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ => false) (fun _ {_ _} _ _ _ => false) (fun _ {_ _} _ _ _ => false)
    (fun _ {_ _} _ _ => false) (fun _ _ {_} _ _ => false) (fun _ _ _ => false)
    (fun {ts} j _ => List.casesOn (motive := fun ts => JLabel L ts → Bool) ts
      (fun j => JLabel.casesOn (motive := fun _ => Bool) j
        (fun _ => false) (fun _ => false) (fun id _ => id == bId))
      (fun _ _ _ => false) j)
    (fun _ => false) (fun _ {_} _ => false) false (fun _ _ => false)

/-- True iff `e` has depth `< fuel`, contains no `.group`, and never jumps to `.tag bId _`. -/
@[expose] def noTagJump {V : Ty → Type} {L : List Ty → Type} :
    Nat → Nat → {rs : List Ty} → Expr (IVal V) (JLabel L) rs → Bool
  | 0, _, _, _ => false
  | fuel + 1, bId, _, .let_ (ts := ts) _ k => noTagJump fuel bId (k (dummyIVals ts 0))
  | fuel + 1, bId, _, .roAddr _ k => noTagJump fuel bId (k (.imm default, .var 0))
  | fuel + 1, bId, _, .fnAddr _ k => noTagJump fuel bId (k (.imm default, .var 0))
  | fuel + 1, bId, _, .load _ _ k => noTagJump fuel bId (k (.imm default, .var 0))
  | fuel + 1, bId, _, .store _ _ k => noTagJump fuel bId k
  | fuel + 1, bId, _, .call _ (bs := bs) _ k _ => noTagJump fuel bId (k (dummyIVals bs 0))
  | fuel + 1, bId, _, .callTable _ (bs := bs) _ _ k => noTagJump fuel bId (k (dummyIVals bs 0))
  | fuel + 1, bId, _, .callInd _ (bs := bs) _ k => noTagJump fuel bId (k (dummyIVals bs 0))
  | fuel + 1, bId, _, .jnz _ t e => noTagJump fuel bId t && noTagJump fuel bId e
  | _ + 1, bId, _, .jump j _ =>
    JLabel.casesOn (motive := fun _ => Bool) j
      (fun _ => true) (fun _ => true) (fun id _ => id != bId)
  | _ + 1, _, _, .ret _ | _ + 1, _, _, .exit _ _ | _ + 1, _, _, .hlt => true
  | _ + 1, _, _, .stackalloc _ _ _ _ | _ + 1, _, _, .group _ _ => false

/-- True iff `e` has depth `< fuel` and contains no `.group`. -/
@[expose] def noGroupExpr {V : Ty → Type} {L : List Ty → Type} :
    Nat → {rs : List Ty} → Expr (IVal V) (JLabel L) rs → Bool
  | 0, _, _ => false
  | fuel + 1, _, .let_ (ts := ts) _ k => noGroupExpr fuel (k (dummyIVals ts 0))
  | fuel + 1, _, .roAddr _ k => noGroupExpr fuel (k (.imm default, .var 0))
  | fuel + 1, _, .fnAddr _ k => noGroupExpr fuel (k (.imm default, .var 0))
  | fuel + 1, _, .load _ _ k => noGroupExpr fuel (k (.imm default, .var 0))
  | fuel + 1, _, .store _ _ k => noGroupExpr fuel k
  | fuel + 1, _, .call _ (bs := bs) _ k _ => noGroupExpr fuel (k (dummyIVals bs 0))
  | fuel + 1, _, .callTable _ (bs := bs) _ _ k => noGroupExpr fuel (k (dummyIVals bs 0))
  | fuel + 1, _, .callInd _ (bs := bs) _ k => noGroupExpr fuel (k (dummyIVals bs 0))
  | fuel + 1, _, .jnz _ t e => noGroupExpr fuel t && noGroupExpr fuel e
  | _ + 1, _, .jump _ _ | _ + 1, _, .ret _ | _ + 1, _, .exit _ _ | _ + 1, _, .hlt => true
  | _ + 1, _, .stackalloc _ _ _ _ | _ + 1, _, .group _ _ => false

/-- Attempt `.jnz` diamond conversion inside a 0-parameter `.group (sig := [[]])` with shared
non-recursive fallback block `b0` tagged at `bId`. -/
@[expose] def tryShortJnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bId : Nat) (b0 : Expr (IVal V) (JLabel L) rs) (next : Nat)
    (c : Arg (IVal V) .bool) (t e : Expr (IVal V) (JLabel L) rs) : Option (Expr V L rs) :=
  if noTagJump 32 bId t && noTagJump 32 bId e then
    tryJnzDiamond true next c t e
  else if isJumpTag0 bId e && noTagJump 32 bId t then
    tryJnzDiamond true next c t b0
  else if isJumpTag0 bId t && noTagJump 32 bId e then
    tryJnzDiamond true next c b0 e
  else none

/-- True iff `e` contains at least one short-circuit `(t, b0)` or `(b0, e)` diamond conversion. -/
@[expose] def hasShortCand {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bId : Nat) (b0 : Expr (IVal V) (JLabel L) rs) :
    Nat → Nat → Expr (IVal V) (JLabel L) rs → Bool
  | 0, _, _ => false
  | fuel + 1, next, .let_ (ts := ts) _ k =>
    hasShortCand bId b0 fuel (next + ts.length) (k (dummyIVals ts next))
  | fuel + 1, next, .load _ _ k =>
    hasShortCand bId b0 fuel (next + 1) (k (.imm default, .var next))
  | fuel + 1, next, .store _ _ k => hasShortCand bId b0 fuel next k
  | fuel + 1, next, .call _ (bs := bs) _ k _ =>
    hasShortCand bId b0 fuel (next + bs.length) (k (dummyIVals bs next))
  | fuel + 1, next, .callTable _ (bs := bs) _ _ k =>
    hasShortCand bId b0 fuel (next + bs.length) (k (dummyIVals bs next))
  | fuel + 1, next, .callInd _ (bs := bs) _ k =>
    hasShortCand bId b0 fuel (next + bs.length) (k (dummyIVals bs next))
  | fuel + 1, next, .jnz c t e =>
    if noTagJump 32 bId t && noTagJump 32 bId e then
      if (tryJnzDiamond true next c t e).isSome then false
      else hasShortCand bId b0 fuel next t || hasShortCand bId b0 fuel next e
    else if isJumpTag0 bId e && noTagJump 32 bId t then
      (tryJnzDiamond true next c t b0).isSome || hasShortCand bId b0 fuel next t
    else if isJumpTag0 bId t && noTagJump 32 bId e then
      (tryJnzDiamond true next c b0 e).isSome || hasShortCand bId b0 fuel next e
    else hasShortCand bId b0 fuel next t || hasShortCand bId b0 fuel next e
  | _ + 1, _, _ => false

/-- Check whether `.group (sig := [[]])` with block `b0` and entry `k` has an eligible
short-circuit guarded diamond. -/
@[expose] def canShortGroup {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bId : Nat) (b0 : Expr (IVal V) (JLabel L) rs) (next : Nat)
    (k : Expr (IVal V) (JLabel L) rs) : Bool :=
  noTagJump 32 bId b0 && noGroupExpr 32 k && hasShortCand bId b0 32 next k

/-- Convert short-circuit guarded diamonds inside a `.group`-free entry `e` against shared
0-parameter fallback block `b0` tagged at `bId`. -/
@[expose] def ifOptShort {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bId : Nat) (b0 : Expr (IVal V) (JLabel L) rs) :
    Nat → Nat → Expr (IVal V) (JLabel L) rs → Expr V L rs
  | 0, _, _ => .hlt
  | fuel + 1, next, .let_ (ts := ts) op k =>
    .let_ ⟨op.code, tupIOut op.args⟩ fun xs =>
      ifOptShort bId b0 fuel (next + ts.length) (k (freshIVals ts xs next))
  | fuel + 1, next, .roAddr sym k =>
    .roAddr sym fun p => ifOptShort bId b0 fuel (next + 1) (k (.var p, .var next))
  | fuel + 1, next, .fnAddr sym k =>
    .fnAddr sym fun p => ifOptShort bId b0 fuel (next + 1) (k (.var p, .var next))
  | fuel + 1, next, .load t a k =>
    .load t (iout a) fun v => ifOptShort bId b0 fuel (next + 1) (k (.var v, .var next))
  | fuel + 1, next, .store v a k => .store (iout v) (iout a) (ifOptShort bId b0 fuel next k)
  | fuel + 1, next, .call f (bs := bs) (hint := h) args k =>
    .call f (hint := h) (tupIOut args) fun xs =>
      ifOptShort bId b0 fuel (next + bs.length) (k (freshIVals bs xs next))
  | fuel + 1, next, .callTable tbl (bs := bs) idx args k =>
    .callTable tbl (iout idx) (tupIOut args) fun xs =>
      ifOptShort bId b0 fuel (next + bs.length) (k (freshIVals bs xs next))
  | fuel + 1, next, .callInd (bs := bs) fn args k =>
    .callInd (iout fn) (tupIOut args) fun xs =>
      ifOptShort bId b0 fuel (next + bs.length) (k (freshIVals bs xs next))
  | fuel + 1, next, .jnz c t e =>
    let fallback (_ : Unit) :=
      .jnz (iout c) (ifOptShort bId b0 fuel next t) (ifOptShort bId b0 fuel next e)
    Option.casesOn (tryShortJnz bId b0 next c t e) (fallback ()) id
  | _ + 1, _, .jump j args =>
    Option.casesOn (unwrapJLabel j) .hlt fun l => .jump l (tupIOut args)
  | _ + 1, _, .ret vs => .ret (tupIOut vs)
  | _ + 1, _, .exit f args => .exit f (tupIOut args)
  | _ + 1, _, .hlt => .hlt
  | _ + 1, _, .stackalloc _ _ _ _ | _ + 1, _, .group _ _ => .hlt

/-- Attempt short-circuit guarded diamond conversion on a 1-block `.group (sig := [ts])` when
`ts = []` and `canShortGroup` holds. -/
@[expose] def tryShortGroup {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (depth next : Nat) : {ts : List Ty} →
    Blocks (IVal V) (JLabel L) rs [ts] → Expr (IVal V) (JLabel L) rs → Option (Expr V L rs)
  | [], bs, kt =>
    let b0 := (bs.get .here) ()
    if canShortGroup depth b0 next kt then some (ifOptShort depth b0 32 next kt) else none
  | _ :: _, _, _ => none

/-! ## Pure integer compare sinking (`cmpSink`) next to `.select` consumers -/

/-- Deferred pure integer `.bits` comparison awaiting materialization right before its
`.select` consumer. -/
structure DeferCmp (V : Ty → Type) where
  id : Nat
  n : Nat
  co : CmpOp
  lhs : Arg V (.bits n)
  rhs : Arg V (.bits n)

set_option genInjectivity true in set_option genCtorIdx true in
/-- Variable representation in `cmpSink`: either a regular bound operand tagged with a unique
binder `id`, or a deferred `.bits` comparison (of type `.bool`). -/
inductive SVal (V : Ty → Type) : Ty → Type
  | val {t : Ty} (a : Arg V t) (id : Nat) : SVal V t
  | defer (d : DeferCmp V) : SVal V .bool

/-- Unique binder identifier of an `SVal`. -/
@[expose] def svalId {V : Ty → Type} {t : Ty} : SVal V t → Nat
  | .val _ id => id
  | .defer d => d.id

/-- True iff `a` is a variable with binder identifier `cid`. -/
@[expose] def sargIsId {V : Ty → Type} {t : Ty} (cid : Nat) : Arg (SVal V) t → Bool
  | .var sv => svalId sv == cid
  | .imm _ => false

/-- True iff any argument in `args` is a variable with binder identifier `cid`. -/
@[expose] def sargsHasId {V : Ty → Type} (cid : Nat) : {ts : List Ty} → Tup (Arg (SVal V)) ts → Bool
  | [], () => false
  | _ :: _, (a, as) => sargIsId cid a || sargsHasId cid as

/-- Wrap bound output variables `xs` into fresh `SVal V`s starting at `next`. -/
@[expose] def freshSVals {V : Ty → Type} : (ts : List Ty) → Tup V ts → Nat → Tup (SVal V) ts
  | [], (), _ => ()
  | _ :: ts, (x, xs), next => (.val (.var x) next, freshSVals ts xs (next + 1))

/-- Inhabited dummy `SVal V` tuple for straight-line lookahead (never emitted). -/
@[expose] def dummySVals {V : Ty → Type} : (ts : List Ty) → Nat → Tup (SVal V) ts
  | [], _ => ()
  | _ :: ts, next => (.val (.imm default) next, dummySVals ts (next + 1))

/-- Extract the underlying `Arg V (.bits n)` from `Arg (SVal V) (.bits n)`. -/
@[expose] def soutBits {V : Ty → Type} {n : Nat} : Arg (SVal V) (.bits n) → Arg V (.bits n)
  | .imm c => .imm c
  | .var (.val a _) => a

/-- True iff `code` clobbers CPU condition flags on x86-64 (or Arm64): another compare,
carry arithmetic, `.select`, shifts, bitwise logic, `mul`, `neg`, div/rem, or bit-count ops
(leaving `add`/`sub` out since they often lower to flag-free `lea`). -/
@[expose] def isCmpClobberOp {sig rs : List Ty} (code : OpCode sig rs) : Bool :=
  let t1 : Ty → Bool := fun _ => true
  let f1 : Ty → Bool := fun _ => false
  let tn : Nat → Bool := fun _ => true
  let fn : Nat → Bool := fun _ => false
  let f2 : Ty → Ty → Bool := fun _ _ => false
  let fb : Ty → BitVec 8 → Bool := fun _ _ => false
  let fn2 : Nat → Nat → Bool := fun _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    f1 f1 f1 t1 t1 t1 t1 t1 f1 fb t1 t1 t1 f1 f1 fn fn f1 tn tn fn tn tn
    (fun _ _ _ _ => true) t1 (fun _ _ _ => false) fn2 fn2 fn2 fn
    tn tn fn fn tn tn tn tn fn fn fn fn f2 f2 (fun _ _ _ => false) fb f1 fb fb false false false
    (fun _ _ => false) f1 f2 (fun _ _ _ => false) (fun _ _ _ => false) fb f2
    f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) f2 (fun _ => false) f1

/-- Non-recursive `.let_` step for `shouldDeferCmp`. -/
@[expose] def shouldDeferCmpStep {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (cid : Nat) (sawClobber : Bool) (next : Nat)
    (rec : Bool → Nat → Expr (SVal V) L rs → Bool)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg (SVal V)) sig)
    (k : Tup (SVal V) ts → Expr (SVal V) L rs) : Bool :=
  let n1 : ∀ t, Tup (Arg (SVal V)) [t] → Option (Bool × Bool × Bool) := fun _ _ => none
  let n2 : ∀ t, Tup (Arg (SVal V)) [t, t] → Option (Bool × Bool × Bool) := fun _ _ => none
  let n3 : ∀ t, Tup (Arg (SVal V)) [t, t, t] → Option (Bool × Bool × Bool) := fun _ _ => none
  let nb1 : ∀ n, Tup (Arg (SVal V)) [.bits n] → Option (Bool × Bool × Bool) := fun _ _ => none
  let nb2 : ∀ n, Tup (Arg (SVal V)) [.bits n, .bits n] → Option (Bool × Bool × Bool) :=
    fun _ _ => none
  let nb3 : ∀ n, Tup (Arg (SVal V)) [.bits n, .bits n, .bits n] → Option (Bool × Bool × Bool) :=
    fun _ _ => none
  let nc : ∀ n, Tup (Arg (SVal V)) [.bits n, .bits n, .bool] → Option (Bool × Bool × Bool) :=
    fun _ _ => none
  let nx : ∀ m (_ : Nat), Tup (Arg (SVal V)) [.bits m] → Option (Bool × Bool × Bool) :=
    fun _ _ _ => none
  let ns2 : ∀ t (_ : BitVec 8), Tup (Arg (SVal V)) [t, t] → Option (Bool × Bool × Bool) :=
    fun _ _ _ => none
  let nf1 : ∀ f (_ : Nat), Tup (Arg (SVal V)) [.float f] → Option (Bool × Bool × Bool) :=
    fun _ _ _ => none
  let ni1 : ∀ n (_ : Fmt), Tup (Arg (SVal V)) [.bits n] → Option (Bool × Bool × Bool) :=
    fun _ _ _ => none
  let sel? : Option (Bool × Bool × Bool) :=
    OpCode.casesOn (motive := fun sig _ _ => Tup (Arg (SVal V)) sig → Option (Bool × Bool × Bool))
      code n1 n2 n2 n2 n1 n2 n2 n2 n1 (fun _ _ _ => none) n2 n2 n2 n2 n2 nb3 nb3 n1
      nb1 nb1 nb1 nb1 nb1 (fun _ _ _ _ _ => none)
      (fun _ a => some (sargIsId cid a.1, sargIsId cid a.2.1, sargIsId cid a.2.2.1))
      (fun _ _ _ _ => none) nx nx nx (fun _ _ => none) nc nc nb2 nb2 nb2 nb2 nb2 nb2
      nb2 nb2 nb2 nb2 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
      (fun _ _ _ => none) n2 ns2 ns2 (fun _ => none) (fun _ => none) (fun _ => none)
      (fun _ _ _ => none) n1 (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
      ns2 (fun _ _ _ => none) n2 n2 n2 n2 n3 n1 n1 n1 (fun _ _ _ _ _ => none)
      nf1 nf1 ni1 ni1 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none) n1 args
  Option.casesOn sel?
    (if sargsHasId cid args then false
     else rec (sawClobber || isCmpClobberOp code) (next + ts.length) (k (dummySVals ts next)))
    (fun b =>
      if b.1 && !b.2.1 && !b.2.2 then sawClobber
      else if b.1 || b.2.1 || b.2.2 then false
      else rec true (next + 1) (k (dummySVals ts next)))

/-- Straight-line `.let_` lookahead: true iff `.bool` binder `cid` is first consumed as the
condition of a `.select` (not as its value operands) after at least one flag-clobbering op
within `fuel` `.let_` bindings. -/
@[expose] def shouldDeferCmp {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (cid : Nat) : Nat → Bool → Nat → Expr (SVal V) L rs → Bool
  | 0, _, _, _ => false
  | f + 1, sawClobber, next, e =>
    Expr.casesOn (motive_1 := fun _ => Bool) e
      (fun op k => shouldDeferCmpStep cid sawClobber next (shouldDeferCmp cid f) op.code op.args k)
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
      (fun _ {_ _} _ _ _ => false) (fun _ {_ _} _ _ _ => false) (fun _ {_ _} _ _ => false)
      (fun _ _ {_} _ _ => false) (fun _ _ _ => false) (fun _ _ => false) (fun _ => false)
      (fun _ {_} _ => false) false (fun _ _ => false)

/-- Look up an already-materialized deferred comparison by binder `id`. -/
@[expose] def lookupMat {V : Ty → Type} (id : Nat) : List (Nat × V .bool) → Option (V .bool)
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupMat id rest

/-- Materialize `a : Arg (SVal V) t`, emitting a deferred `.cmp` once on first use. -/
@[expose] def matArg {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (mat : List (Nat × V .bool)) : {t : Ty} → Arg (SVal V) t →
    (List (Nat × V .bool) → Arg V t → Expr V L rs) → Expr V L rs
  | _, .imm c, cont => cont mat (.imm c)
  | _, .var (.val a _), cont => cont mat a
  | .bool, .var (.defer d), cont =>
    match lookupMat d.id mat with
    | some v => cont mat (.var v)
    | none =>
      .let_ (op2 (.cmp d.co (.bits d.n) .bool rfl) d.lhs d.rhs) fun (v, ()) =>
        cont ((d.id, v) :: mat) (.var v)

/-- Materialize a tuple of `Arg (SVal V)` operands left-to-right. -/
@[expose] def matArgs {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (mat : List (Nat × V .bool)) : {ts : List Ty} → Tup (Arg (SVal V)) ts →
    (List (Nat × V .bool) → Tup (Arg V) ts → Expr V L rs) → Expr V L rs
  | [], (), cont => cont mat ()
  | _ :: _, (a, as), cont =>
    matArg mat a fun mat' a' =>
    matArgs mat' as fun mat'' as' =>
    cont mat'' (a', as')

end IfOptImpl

open IfOptImpl

mutual
/-- PHOAS straight-line pure `.bits` compare sinking: defers `.cmp` ops whose first use is a
`.select` condition past intervening flag-clobbering ops, materializing them directly before
that `.select`. -/
@[expose] def cmpSink {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (mat : List (Nat × V .bool)) (e : Expr (SVal V) L rs) : Expr V L rs :=
  Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
    (fun {ts} op k =>
      let code := op.code
      let args := op.args
      let R := Option ((n : Nat) × CmpOp × Arg (SVal V) (.bits n) × Arg (SVal V) (.bits n) ×
        PLift (ts = [.bool]))
      let onCmp (co : CmpOp) (t m : Ty) (h : m = t.mask) :
          Tup (Arg (SVal V)) [t, t] → Option ((n : Nat) × CmpOp × Arg (SVal V) (.bits n) ×
            Arg (SVal V) (.bits n) × PLift ([m] = [.bool])) :=
        Ty.casesOn (motive := fun t => (m : Ty) → m = t.mask → Tup (Arg (SVal V)) [t, t] →
            Option ((n : Nat) × CmpOp × Arg (SVal V) (.bits n) × Arg (SVal V) (.bits n) ×
              PLift ([m] = [.bool]))) t
          (fun _ _ _ => none)
          (fun n _ h a => some ⟨n, co, a.1, a.2.1, ⟨congrArg (fun x => [x]) h⟩⟩)
          (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) m h
      let cmp? : R :=
        let A := Arg (SVal V)
        let Out (ts : List Ty) := Option ((n : Nat) × CmpOp × A (.bits n) × A (.bits n) ×
          PLift (ts = [.bool]))
        let M (sig ts : List Ty) (_ : OpCode sig ts) := Tup A sig → Out ts
        let t1 : ∀ t, Tup A [t] → Out [t] := fun _ _ => none
        let t2 : ∀ t, Tup A [t, t] → Out [t] := fun _ _ => none
        let b1 : ∀ n, Tup A [.bits n] → Out [.bits n] := fun _ _ => none
        let b2 : ∀ n, Tup A [.bits n, .bits n] → Out [.bits n] := fun _ _ => none
        let bx : ∀ m n, Tup A [.bits m] → Out [.bits n] := fun _ _ _ => none
        let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → Out [t] := fun _ _ _ => none
        OpCode.casesOn (motive := M) code
          t1 t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ _ => none) t2 t2 t2 t2 t2 (fun _ _ => none)
          (fun _ _ => none) t1 b1 b1 b1 b1 b1 onCmp (fun _ _ => none) (fun _ _ _ _ => none) bx bx bx
          (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
          b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
          (fun _ _ _ => none) t2 s2 s2 (fun _ => none) (fun _ => none) (fun _ => none)
          (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
          (fun _ _ _ _ => none) s2
          (fun _ _ _ => none) t2 t2 t2 t2 (fun _ _ => none) t1 t1 t1 (fun _ _ _ _ _ => none)
          (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
          (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none) t1 args
      Option.casesOn cmp?
        (matArgs mat args fun mat' args' =>
          .let_ ⟨code, args'⟩ fun xs => cmpSink (next + ts.length) mat' (k (freshSVals ts xs next)))
        (fun p =>
          if shouldDeferCmp next 16 false (next + 1)
              (k (p.2.2.2.2.down.symm ▸
                ((.val (.imm default) next, ()) : Tup (SVal V) [.bool]))) then
            let d : DeferCmp V := ⟨next, p.1, p.2.1, soutBits p.2.2.1, soutBits p.2.2.2.1⟩
            cmpSink (next + 1) mat
              (k (p.2.2.2.2.down.symm ▸ ((.defer d, ()) : Tup (SVal V) [.bool])))
          else
            .let_ (op2 (.cmp p.2.1 (.bits p.1) .bool rfl) (soutBits p.2.2.1) (soutBits p.2.2.2.1))
              fun r => cmpSink (next + 1) mat
                (k (p.2.2.2.2.down.symm ▸ ((.val (.var r.1) next, ()) : Tup (SVal V) [.bool])))))
    (fun sym k => .roAddr sym fun p => cmpSink (next + 1) mat (k (.val (.var p) next)))
    (fun sym k => .fnAddr sym fun p => cmpSink (next + 1) mat (k (.val (.var p) next)))
    (fun t a k => matArg mat a fun mat' a' =>
      .load t a' fun v => cmpSink (next + 1) mat' (k (.val (.var v) next)))
    (fun v a k => matArg mat v fun mat₁ v' => matArg mat₁ a fun mat₂ a' =>
      .store v' a' (cmpSink next mat₂ k))
    (fun f {_ bs} args k h => matArgs mat args fun mat' args' =>
      .call f (hint := h) args' fun xs =>
        cmpSink (next + bs.length) mat' (k (freshSVals bs xs next)))
    (fun tbl {_ bs} idx args k => matArg mat idx fun mat₁ idx' =>
      matArgs mat₁ args fun mat' args' => .callTable tbl idx' args' fun xs =>
        cmpSink (next + bs.length) mat' (k (freshSVals bs xs next)))
    (fun fn {_ bs} args k => matArg mat fn fun mat₁ fn' =>
      matArgs mat₁ args fun mat' args' => .callInd fn' args' fun xs =>
        cmpSink (next + bs.length) mat' (k (freshSVals bs xs next)))
    (fun size align {ts} body k => .stackalloc size align
      (fun p d => cmpSink (next + 1) mat (body (.val (.var p) next) d))
      (fun xs => cmpSink (next + ts.length) mat (k (freshSVals ts xs next))))
    (fun c t e' => matArg mat c fun mat' c' => .jnz c' (cmpSink next mat' t) (cmpSink next mat' e'))
    (fun j args => matArgs mat args fun _ args' => .jump j args')
    (fun vs => matArgs mat vs fun _ vs' => .ret vs')
    (fun f {_} args => matArgs mat args fun _ args' => .exit f args')
    .hlt
    (fun bodies k => .group (fun Js => cmpSinkB next mat (bodies Js))
      (fun Js => cmpSink next mat (k Js)))
  termination_by structural e

/-- Block-list companion of `cmpSink`. -/
@[expose] def cmpSinkB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (mat : List (Nat × V .bool)) :
    {sig : List (List Ty)} → Blocks (SVal V) L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (fun xs => cmpSink (next + ts.length) mat (b (freshSVals ts xs next)))
      (cmpSinkB next mat bs)
  termination_by structural _ bs => bs
end

/-- Closed-function pure `.bits` compare sinking next to `.select` consumers. -/
@[expose] def Func.cmpSink {as rs : List Ty} (f : Func as rs) : Func as rs :=
  fun V L xs => _root_.LeanQbe.T.cmpSink as.length [] (f (SVal V) L (freshSVals as xs 0))

mutual
/-- PHOAS-to-PHOAS if-conversion pass (diamond `jnz` → `select`), preserving `.group`
block structure. When `bitsOnly = true`, only `.bits` (`8/16/32/64`) join values are converted,
and diamonds at arbitrary AST positions (`.group` targets and `.ret`) are converted. -/
@[expose] def ifOptWith {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bitsOnly : Bool) (depth next : Nat) : Expr (IVal V) (JLabel L) rs → Expr V L rs
  | .let_ (ts := ts) op k =>
    .let_ ⟨op.code, tupIOut op.args⟩ fun xs =>
      ifOptWith bitsOnly depth (next + ts.length) (k (freshIVals ts xs next))
  | .roAddr sym k =>
    .roAddr sym fun p => ifOptWith bitsOnly depth (next + 1) (k (.var p, .var next))
  | .fnAddr sym k =>
    .fnAddr sym fun p => ifOptWith bitsOnly depth (next + 1) (k (.var p, .var next))
  | .load t a k =>
    .load t (iout a) fun v => ifOptWith bitsOnly depth (next + 1) (k (.var v, .var next))
  | .store v a k =>
    .store (iout v) (iout a) (ifOptWith bitsOnly depth next k)
  | .call f (bs := bs) (hint := h) args k =>
    .call f (hint := h) (tupIOut args) fun xs =>
      ifOptWith bitsOnly depth (next + bs.length) (k (freshIVals bs xs next))
  | .callTable tbl (bs := bs) idx args k =>
    .callTable tbl (iout idx) (tupIOut args) fun xs =>
      ifOptWith bitsOnly depth (next + bs.length) (k (freshIVals bs xs next))
  | .callInd (bs := bs) fn args k =>
    .callInd (iout fn) (tupIOut args) fun xs =>
      ifOptWith bitsOnly depth (next + bs.length) (k (freshIVals bs xs next))
  | .stackalloc size align (ts := ts) body k =>
    .stackalloc size align
      (fun p d => ifOptWith bitsOnly depth (next + 1) (body (.var p, .var next) (.outer d)))
      (fun xs => ifOptWith bitsOnly depth (next + ts.length) (k (freshIVals ts xs next)))
  | .jnz c t e =>
    let fallback (_ : Unit) :=
      .jnz (iout c) (ifOptWith bitsOnly depth next t) (ifOptWith bitsOnly depth next e)
    if bitsOnly then Option.casesOn (tryJnzDiamond bitsOnly next c t e) (fallback ()) id
    else fallback ()
  | .jump j args =>
    Option.casesOn (unwrapJLabel j) .hlt fun l => .jump l (tupIOut args)
  | .ret vs => .ret (tupIOut vs)
  | .exit f args => .exit f (tupIOut args)
  | .hlt => .hlt
  | .group (sig := sig) bodies k =>
    if bitsOnly then
      match sig with
      | [] =>
        .group (fun Js => ifOptBWith true depth next (bodies (tagLabels depth Js)))
          (fun Js => ifOptWith true depth next (k (tagLabels depth Js)))
      | [ts] =>
        .group (sig := [ts])
          (fun Js => ifOptBWith true (depth + 1) next (bodies (tagLabels depth Js)))
          (fun Js =>
            Option.casesOn (tryShortGroup depth next (bodies (tagLabels depth Js))
              (k (tagLabels depth Js)))
              (ifOptWith true (depth + 1) next (k (tagLabels depth Js))) id)
      | _ :: _ :: rest =>
        .group
          (fun Js => ifOptBWith true (depth + rest.length + 2) next (bodies (tagLabels depth Js)))
          (fun Js => ifOptWith true (depth + rest.length + 2) next (k (tagLabels depth Js)))
    else
      match sig with
      | [] =>
        .group (fun Js => ifOptBWith false depth next (bodies (Js.map fun _ l => .outer l)))
          (fun Js => ifOptWith false depth next (k (Js.map fun _ l => .outer l)))
      | [ts] =>
        let plan? := checkDiamondWith false depth ts next (k (.loc depth, ()))
        .group (sig := [ts])
          (fun Js => ifOptBWith false (depth + 1) next (bodies (Js.map fun _ l => .outer l)))
          (fun Js =>
            match plan? with
            | some plan => hoistDiamond Js.1 plan next (k (.outer Js.1, ()))
            | none => ifOptWith false (depth + 1) next (k (.outer Js.1, ())))
      | _ :: _ :: rest =>
        .group
          (fun Js => ifOptBWith false (depth + rest.length + 2) next
            (bodies (Js.map fun _ l => .outer l)))
          (fun Js => ifOptWith false (depth + rest.length + 2) next
            (k (Js.map fun _ l => .outer l)))

/-- Block-list companion of `ifOptWith`. -/
@[expose] def ifOptBWith {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bitsOnly : Bool) (depth next : Nat) : {sig : List (List Ty)} →
    Blocks (IVal V) (JLabel L) rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (fun xs => ifOptWith bitsOnly depth (next + ts.length) (b (freshIVals ts xs next)))
      (ifOptBWith bitsOnly depth next bs)
end

/-- Default (`bitsOnly = false`) alias for `ifOptWith`. -/
abbrev ifOpt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :=
  @ifOptWith V L rs false

/-- Default (`bitsOnly = false`) alias for `ifOptBWith`. -/
abbrev ifOptB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :=
  @ifOptBWith V L rs false

/-- Core if-conversion pass without post-conversion compare sinking. -/
@[expose] def Func.ifOptCore (bitsOnly : Bool) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  fun V L xs =>
    _root_.LeanQbe.T.ifOptWith bitsOnly 0 as.length (f (IVal V) (JLabel L) (freshIVals as xs 0))

/-- Convert eligible diamond `jnz` patterns into `.select`s on a closed typed function `Func`
(followed by pure `.bits` compare sinking `Func.cmpSink` when `bitsOnly = true`). -/
@[expose] def Func.ifOptWith (bitsOnly : Bool) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  if bitsOnly then
    Func.cmpSink (Func.ifOptCore true (Func.ifOptCore true (Func.ifOptCore true f)))
  else Func.ifOptCore false f

/-- Pre-`Legal` if-conversion allowing `.bool`/`.bits`/`.pair` select values. -/
abbrev Func.ifOpt {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.ifOptWith false f

/-- Post-`Legal` if-conversion restricted to machine `.bits` (`8/16/32/64`) select values. -/
@[expose] def Func.ifOptBits {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.ifOptWith true f

end LeanQbe.T
