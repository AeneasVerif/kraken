module

public import LeanQbe.T.Logic.FrameCalc.Std.Cell
public meta import LeanQbe.T.Logic.FrameCalc.Std.Cell
public import LeanQbe.T.Logic.FrameCalc.Std.Addr
public meta import LeanQbe.T.Logic.FrameCalc.Std.Addr
public import LeanQbe.T.Logic.MemLemmas

/-!
# `framecalc` standard module: `Array`

Generic array-focusing procedure `FC.Array.proc` parameterised by `FC.Array.Kind`, plus its
`array64` instance:

* `IsArray`: generic layout predicate and `append` / `split` / `split_replace` / `slice` /
  `slice_replace` theorems proved once for any array family.
* `FC.Array.View` / `FC.Array.Kind`: recogniser for array atoms of one family.
* `FC.Array.proc`: focuses an element (for an element target or a `bytes` target inside an
  element) or a slice (with direct or scaled coupled length).
* `array64` instance: tags `LeanQbe.T.array64_nil` / `LeanQbe.T.array64_cons` with `@[framecalc]`,
  proves `array64_isArray`, and registers `@[frameproc LeanQbe.T.array64] array64Slice`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

@[expose] public section

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

/-- `arr a xs` lays out `xs` as consecutive `n`-byte elements `elem` starting at `a`. -/
structure IsArray {α : Type} (n : Nat) (elem : BitVec 64 → α → Mem 64 → Prop)
    (arr : BitVec 64 → List α → Mem 64 → Prop) : Prop where
  nil : ∀ a, arr a [] = emp
  cons : ∀ a x xs, arr a (x :: xs) = (elem a x ⋆ arr (a + BitVec.ofNat 64 n) xs)

theorem IsArray.append {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs ys : List α) :
    arr a (xs ++ ys) = (arr a xs ⋆ arr (a + BitVec.ofNat 64 (n * xs.length)) ys) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.nil_append, h.nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, emp_sep]
  | cons x xs ih =>
    rw [List.cons_append, h.cons, h.cons, ih, sep_assoc, BitVec.add_assoc,
      List.length_cons, Nat.mul_succ, Nat.add_comm (n * xs.length) n, BitVec.ofNat_add]

theorem IsArray.split {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs : List α) (off : Nat) (hm : off % n = 0) (hk : off / n < xs.length) :
    arr a xs =
      (elem (a + BitVec.ofNat 64 off) xs[off / n] ⋆
        (arr a (xs.take (off / n)) ⋆
          arr (a + BitVec.ofNat 64 (off + n)) (xs.drop (off / n + 1)))) := by
  conv => lhs; rw [← List.take_append_drop (off / n) xs, List.drop_eq_getElem_cons hk]
  rw [h.append, h.cons, List.length_take_of_le (Nat.le_of_lt hk), sep_comm_l]
  have h1 : n * (off / n) = off := by rw [← Nat.add_zero (n * (off / n)), ← hm, Nat.div_add_mod]
  rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.split_replace {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs : List α) (v : α) (off : Nat)
    (hm : off % n = 0) (hk : off / n < xs.length) :
    arr a (xs.set (off / n) v) =
      (elem (a + BitVec.ofNat 64 off) v ⋆
        (arr a (xs.take (off / n)) ⋆
          arr (a + BitVec.ofNat 64 (off + n)) (xs.drop (off / n + 1)))) := by
  simp only [List.set_eq_take_append_cons_drop, hk, ↓reduceIte]
  rw [h.append, h.cons, List.length_take_of_le (Nat.le_of_lt hk), sep_comm_l]
  have h1 : n * (off / n) = off := by rw [← Nat.add_zero (n * (off / n)), ← hm, Nat.div_add_mod]
  rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.split_mul {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs : List α) (k : Nat) (hk : k < xs.length) :
    arr a xs =
      (elem (a + BitVec.ofNat 64 (n * k)) xs[k] ⋆
        (arr a (xs.take k) ⋆
          arr (a + BitVec.ofNat 64 (n * k + n)) (xs.drop (k + 1)))) := by
  conv => lhs; rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons hk]
  rw [h.append, h.cons, List.length_take_of_le (Nat.le_of_lt hk), sep_comm_l]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.split_replace_mul {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs : List α) (v : α) (k : Nat) (hk : k < xs.length) :
    arr a (xs.set k v) =
      (elem (a + BitVec.ofNat 64 (n * k)) v ⋆
        (arr a (xs.take k) ⋆
          arr (a + BitVec.ofNat 64 (n * k + n)) (xs.drop (k + 1)))) := by
  simp only [List.set_eq_take_append_cons_drop, hk, ↓reduceIte]
  rw [h.append, h.cons, List.length_take_of_le (Nat.le_of_lt hk), sep_comm_l]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.slice_replace {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs ys : List α) (off len : Nat)
    (hm : off % n = 0) (hk : off / n + len ≤ xs.length) (hy : ys.length = len) :
    arr a (xs.take (off / n) ++ ys ++ xs.drop (off / n + len)) =
      (arr (a + BitVec.ofNat 64 off) ys ⋆
        (arr a (xs.take (off / n)) ⋆
          arr (a + BitVec.ofNat 64 (off + n * len)) (xs.drop (off / n + len)))) := by
  have h1 : n * (off / n) = off := by rw [← Nat.add_zero (n * (off / n)), ← hm, Nat.div_add_mod]
  have hlen1 : (xs.take (off / n)).length = off / n :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hk)
  rw [List.append_assoc, h.append, h.append, hlen1, hy, h1]
  rw [← sep_assoc, sep_comm (arr a (xs.take (off / n))), sep_assoc,
    BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.slice {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs : List α) (off len : Nat)
    (hm : off % n = 0) (hk : off / n + len ≤ xs.length) :
    arr a xs =
      (arr (a + BitVec.ofNat 64 off) ((xs.drop (off / n)).take len) ⋆
        (arr a (xs.take (off / n)) ⋆
          arr (a + BitVec.ofNat 64 (off + n * len)) (xs.drop (off / n + len)))) := by
  have hsplit :
      xs = xs.take (off / n) ++ (xs.drop (off / n)).take len ++ xs.drop (off / n + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen : ((xs.drop (off / n)).take len).length = len :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hk)
  conv => lhs; rw [hsplit]
  exact h.slice_replace a xs ((xs.drop (off / n)).take len) off len hm hk hlen

theorem IsArray.split_mul_at {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (b a : BitVec 64) (xs : List α) (k : Nat)
    (haddr : a = b + BitVec.ofNat 64 (n * k)) (hk : k < xs.length) :
    arr b xs =
      (elem a xs[k] ⋆
        (arr b (xs.take k) ⋆
          arr (b + BitVec.ofNat 64 (n * k + n)) (xs.drop (k + 1)))) := by
  rw [haddr]
  exact h.split_mul b xs k hk

theorem IsArray.split_replace_mul_at {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (b a : BitVec 64) (xs : List α) (v : α) (k : Nat)
    (haddr : a = b + BitVec.ofNat 64 (n * k)) (hk : k < xs.length) :
    arr b (xs.set k v) =
      (elem a v ⋆
        (arr b (xs.take k) ⋆
          arr (b + BitVec.ofNat 64 (n * k + n)) (xs.drop (k + 1)))) := by
  rw [haddr]
  exact h.split_replace_mul b xs v k hk

theorem IsArray.slice_replace_mul_at {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (b a : BitVec 64) (xs ys : List α) (k len : Nat)
    (haddr : a = b + BitVec.ofNat 64 (n * k)) (hk : k + len ≤ xs.length) (hy : ys.length = len) :
    arr b (xs.take k ++ ys ++ xs.drop (k + len)) =
      (arr a ys ⋆
        (arr b (xs.take k) ⋆
          arr (b + BitVec.ofNat 64 (n * k + n * len)) (xs.drop (k + len)))) := by
  rw [haddr]
  have hlen1 : (xs.take k).length = k :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hk)
  rw [List.append_assoc, h.append, h.append, hlen1, hy]
  rw [← sep_assoc, sep_comm (arr b (xs.take k)), sep_assoc,
    BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.slice_mul_at {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (b a : BitVec 64) (xs : List α) (k len : Nat)
    (haddr : a = b + BitVec.ofNat 64 (n * k)) (hk : k + len ≤ xs.length) :
    arr b xs =
      (arr a ((xs.drop k).take len) ⋆
        (arr b (xs.take k) ⋆
          arr (b + BitVec.ofNat 64 (n * k + n * len)) (xs.drop (k + len)))) := by
  have hsplit : xs = xs.take k ++ (xs.drop k).take len ++ xs.drop (k + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen2 : ((xs.drop k).take len).length = len :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hk)
  conv => lhs; rw [hsplit]
  exact h.slice_replace_mul_at b a xs ((xs.drop k).take len) k len haddr hk hlen2

attribute [framecalc] LeanQbe.T.array64_nil LeanQbe.T.array64_cons

theorem array64_isArray : IsArray 8 cell64 array64 :=
  ⟨array64_nil, array64_cons⟩

end LeanQbe.T.FC

end

public meta section

namespace FC.Array

open Lean Meta

/-- An array atom `arr a xs` of a family with `IsArray n elem arr`. -/
structure View where
  addr : Expr
  list : Expr
  elemBytes : Nat   -- `n`, a numeral
  elem : Expr       -- takes an address and a value
  arr : Expr        -- takes an address and a list
  isArray : Expr    -- a proof of `IsArray n elem arr`

/-- Recognises the array atoms of one family. -/
abbrev Kind := Expr → MetaM (Option View)

@[noinline] private def isArrayNm (s : String) : Name :=
  Name.mkStr5 "LeanQbe" "T" "FC" "IsArray" s

@[noinline] private def natBinE (op hInst inst : Name) (a b : Expr) : Expr :=
  let n := mkConst ``Nat
  mkApp6 (mkConst op [.zero, .zero, .zero]) n n n
    (mkApp2 (mkConst hInst [.zero]) n (mkConst inst)) a b

@[noinline] private def natRelE (op inst : Name) (a b : Expr) : Expr :=
  mkApp4 (mkConst op [.zero]) (mkConst ``Nat) (mkConst inst) a b

@[noinline] private def natEqE (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.one]) (mkConst ``Nat) a b

private def natAddE (a b : Expr) : Expr := natBinE ``HAdd.hAdd ``instHAdd ``instAddNat a b
private def natMulE (a b : Expr) : Expr := natBinE ``HMul.hMul ``instHMul ``instMulNat a b
private def natDivE (a b : Expr) : Expr := natBinE ``HDiv.hDiv ``instHDiv ``Nat.instDiv a b
private def natModE (a b : Expr) : Expr := natBinE ``HMod.hMod ``instHMod ``Nat.instMod a b
private def natLtE (a b : Expr) : Expr := natRelE ``LT.lt ``instLTNat a b
private def natLeE (a b : Expr) : Expr := natRelE ``LE.le ``instLENat a b

@[noinline] private def ctxListLen (xs : Expr) : FC.GrindContextM Expr :=
  FC.withCtx (mkAppM ``List.length #[xs])

@[noinline] private def blockedGuard (c : Expr) (tag : String := "guard") : FC.ProcResult :=
  .blocked #[m!"{c} ({tag})"]

@[noinline] private def natLitEq (e : Expr) (n : Nat) : Bool :=
  match FC.natLit? e with
  | some v => v == n
  | none => false

@[noinline] private def twoArgApp? (fn e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isApp && e.appFn!.isApp do return none
  let f := e.appFn!.appFn!
  if f == fn || (← withNewMCtxDepth (withReducible (isDefEq f fn))) then
    return some (e.appFn!.appArg!, e.appArg!)
  return none

private def scaledEqLen? (ys lhs rhs : Expr) : Option Expr :=
  if lhs.isAppOfArity ``List.length 2 && lhs.appArg! == ys then some rhs
  else if lhs.isAppOfArity ``HMul.hMul 6 then
    let c := lhs.appFn!.appArg!
    let lenApp := lhs.appArg!
    if lenApp.isAppOfArity ``List.length 2 && lenApp.appArg! == ys then
      match FC.natLit? c, FC.natLit? rhs with
      | some cn, some rn => if cn > 0 && rn % cn == 0 then some (mkNatLit (rn / cn)) else none
      | _, _ =>
        if rhs.isAppOfArity ``HMul.hMul 6 && rhs.appFn!.appArg! == c then some rhs.appArg!
        else none
    else none
  else none

private partial def findTargetLenGo (ys : Expr) (tys : Array Expr) (i : Nat) : Option Expr :=
  if h : i < tys.size then
    match tys[i].eq? with
    | some (_, l, r) =>
      match scaledEqLen? ys l r <|> scaledEqLen? ys r l with
      | some len => some len
      | none => findTargetLenGo ys tys (i + 1)
    | none => findTargetLenGo ys tys (i + 1)
  else none

/-- The length a target array slice asks for: its own length, or a direct/scaled coupled pending
goal (`?ys.length = k` or `c * ?ys.length = c * k`). -/
def targetLen? (ys : Expr) : FC.GrindContextM (Option Expr) := do
  let ys ← instantiateMVars ys
  unless ys.hasExprMVar do return some (← ctxListLen ys)
  return findTargetLenGo ys (← FC.pendingMentioning ys) 0

private def listEq (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withReducible (isDefEq a b)

@[noinline] private def matchRest (view : View) (k delta xs pre suf : Expr) : MetaM Bool := do
  let some (_, preXs) ← twoArgApp? view.arr pre | return false
  let some (_, sufXs) ← twoArgApp? view.arr suf | return false
  unless ← listEq preXs (← mkAppM ``List.take #[k, xs]) do return false
  listEq sufXs (← mkAppM ``List.drop #[natAddE k delta, xs])

@[noinline] private def foldFocus (memTy : Expr) (view : View) (k delta : Expr) (isSlice : Bool)
    (replaceThm : Name) (preArgs postArgs : Array Expr) : FC.Fold := fun outs => do
  if h : outs.size = 3 then
    let some (_, v') ← twoArgApp? (if isSlice then view.arr else view.elem)
      (outs[0]'(h ▸ Nat.zero_lt_succ 2)) | return none
    unless ← matchRest view k delta view.list
        (outs[1]'(h ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 1)))
        (outs[2]'(h ▸ Nat.lt_succ_self 2)) do return none
    let (args, extra) ←
      if isSlice then
        let hy ← mkFreshExprMVar (natEqE (← mkAppM ``List.length #[v']) delta)
        pure (((preArgs.push v') ++ postArgs).push hy, #[hy])
      else
        pure ((preArgs.push v') ++ postArgs, #[])
    let eqR ← mkAppM replaceThm args
    let some (_, lhs, rhs) := (← inferType eqR).eq? | return none
    return some (lhs, ← FC.eqImp memTy rhs eqR, extra)
  return none

@[noinline] private def finishFocus (view : View) (a? : Option Expr) (k delta : Expr)
    (isSlice : Bool) (splitS replS : String) (postArgs : Array Expr)
    (desc : MessageData) : FC.GrindContextM FC.ProcResult := do
  let preArgs := match a? with
    | some a => #[view.isArray, view.addr, a, view.list]
    | none => #[view.isArray, view.addr, view.list]
  let some (eq, rhs) ← FC.withCtx do
      let eq ← mkAppM (isArrayNm splitS) (preArgs ++ postArgs)
      let some (_, _, rhs) := (← inferType eq).eq? | return none
      return some (eq, rhs)
    | return .noProgress
  let sc ← FC.getSC
  return .rewrite rhs eq desc
    (foldFocus sc.memTy view k delta isSlice (isArrayNm replS) preArgs postArgs)

@[noinline] private def finishBound (view : View) (a? : Option Expr) (k delta : Expr)
    (isSlice : Bool) (splitS replS : String) (postPrefix : Array Expr) (c2 : Expr)
    (desc : MessageData) (proveAddrEq? : Option (FC.GrindContextM (Option Expr)) := none)
    (guardMsg? : Option MessageData := none) : FC.GrindContextM FC.ProcResult := do
  let some pBound ← FC.discharge? c2 |
    return match guardMsg? with
      | some msg => .blocked #[msg]
      | none => blockedGuard c2
  let postArgs ← match proveAddrEq? with
    | some proveAddrEq =>
      let some haddr ← proveAddrEq | return .noProgress
      pure ((postPrefix.push haddr).push pBound)
    | none => pure (postPrefix.push pBound)
  finishFocus view a? k delta isSlice splitS replS postArgs desc

@[noinline] private def skipConsHead? (xs idx minPast : Expr) : FC.GrindContextM Bool := do
  if !xs.isAppOf ``List.cons then return false
  if (FC.natLit? idx).isSome then return true
  if (← FC.discharge? (natEqE idx (mkNatLit 0))).isSome then return true
  return (← FC.discharge? (natLeE minPast idx)).isSome

@[noinline] private def finishSlice (view : View) (a? : Option Expr) (idx k len : Expr)
    (splitS replS : String) (postPrefix : Array Expr) (desc : MessageData)
    (proveAddrEq? : Option (FC.GrindContextM (Option Expr)) := none)
    (sliceBounds : Bool := false) (c1? : Option Expr := none) :
    FC.GrindContextM FC.ProcResult := do
  let xsLen ← ctxListLen view.list
  if natLitEq idx 0 then
    if len == xsLen then return .noProgress
    if (← FC.discharge? (natEqE len xsLen)).isSome then return .noProgress
  let post0 ← match c1? with
    | some c1 =>
      let some pMod ← FC.discharge? c1 | return blockedGuard c1
      pure (postPrefix.push pMod)
    | none => pure postPrefix
  let c2 := natLeE (natAddE k len) xsLen
  finishBound view a? k len true splitS replS post0 c2 desc proveAddrEq?
    (if sliceBounds then some m!"{c2} (slice bounds)" else none)

@[noinline] private def canonIndex (b a : Expr) (n : Nat) :
    FC.GrindContextM FC.Addr.FocusIndexResult := do
  (← FC.Addr.canonFocusIndexHookRef.get) b a n

@[noinline] private def runWithPruneCheck (tag : String) (b a : Expr)
    (act : FC.GrindContextM FC.ProcResult) : FC.GrindContextM FC.ProcResult := do
  let mayOwnAddr ← FC.addrMayOwnAddrHookRef.get
  unless ← mayOwnAddr b a do
    if framecalc.addr.pruneCheck.get (← getOptions) then
      let st0 ← get
      let b0 : Lean.Elab.Tactic.Grind.SavedState ←
        (saveState : Lean.Elab.Tactic.Grind.GrindTacticM _)
      let res ← act
      FC.rollbackTo st0 b0
      if let .rewrite .. := res then
        FC.recordFalsePrune m!"{tag} pruned {b} vs {a} but succeeded"
    return .noProgress
  act

private def isBvToNatWidth (e : Expr) (allowBv64 : Bool) : Bool :=
  if e.isAppOfArity ``BitVec.toNat 2 then
    match FC.natLit? e.appFn!.appArg! with
    | some 32 => true
    | some 64 => allowBv64
    | _ => false
  else false

private def scaledBvToNatIdx? (n : Nat) (off : Expr) (allowBv64 : Bool := false) :
    Option Expr :=
  if n == 1 && isBvToNatWidth off allowBv64 then some off
  else if off.isAppOfArity ``HMul.hMul 6 && natLitEq off.appFn!.appArg! n then
    let k := off.appArg!
    if isBvToNatWidth k allowBv64 then some k else none
  else none

private def focusElem (view : View) (off pMod : Expr) : FC.GrindContextM FC.ProcResult := do
  let k := natDivE off (mkNatLit view.elemBytes)
  finishBound view none k (mkNatLit 1) false "split" "split_replace" #[off, pMod]
    (natLtE k (← ctxListLen view.list)) m!"array element at offset {off}"

private def focusSliceBody (view : View) (a len : Expr) : FC.GrindContextM FC.ProcResult := do
  let some off ← FC.Addr.offsetChecked? view.addr a | return .noProgress
  let nE := mkNatLit view.elemBytes
  let k := natDivE off nE
  let c1 := natEqE (natModE off nE) (mkNatLit 0)
  finishSlice view none off k len "slice" "slice_replace" #[off, len]
    m!"array slice at offset {off}, len {len}" none false (some c1)

private def focusSliceCanon (view : View) (a len : Expr) : FC.GrindContextM FC.ProcResult := do
  match ← canonIndex view.addr a view.elemBytes with
  | .notCandidate => return .noProgress
  | .blocked _ msg => return .blocked #[msg]
  | .winner k proveAddrEq =>
    finishSlice view (some a) k k len "slice_mul_at" "slice_replace_mul_at" #[k, len]
      m!"canonical array slice [{k} .. +{len}]" (some proveAddrEq) true

private def procElemBody (view : View) (a : Expr) (bs? : Option Expr) :
    FC.GrindContextM FC.ProcResult := do
  let n := view.elemBytes
  let some off ← FC.Addr.offsetChecked? view.addr a | return .noProgress
  let nE := mkNatLit n
  -- A `cons`-prefixed list at a literal offset or a provably past-head offset (`n ≤ off`) is
  -- left to the `cons` equation, which peels the head cell and refolds to `c :: ...`,
  -- whereas focusing would hide the head inside `xs[k]` and `take`/`drop`.
  if ← skipConsHead? view.list off nE then return .noProgress
  let allowBv64 := FC.framecalc.normIdx.get (← getOptions)
  if let some k := scaledBvToNatIdx? n off allowBv64 then
    return ← finishBound view none k (mkNatLit 1) false "split_mul" "split_replace_mul" #[k]
      (natLtE k (← ctxListLen view.list)) m!"array element at offset {off}"
  let c1 := natEqE (natModE off nE) (mkNatLit 0)
  if let some pMod ← FC.discharge? c1 then
    return ← focusElem view off pMod
  if let some bs := bs? then
    if let some len ← FC.Bytes.targetLen? bs then
      -- An inner-element byte read requires `len < n`; when `len ≥ n`, `off % n + len ≤ n`
      -- either reduces to `off % n = 0` (already failed above) or is impossible.
      if (FC.natLit? len).all (· < n) then
        if (← FC.discharge? (natLeE (natAddE (natModE off nE) len) nE)).isSome then
          let elemOff := match FC.natLit? off with
            | some offN => mkNatLit (n * (offN / n))
            | none => natMulE nE (natDivE off nE)
          let c1' := natEqE (natModE elemOff nE) (mkNatLit 0)
          if let some pMod ← FC.discharge? c1' then
            return ← focusElem view elemOff pMod
  return blockedGuard c1

private def focusElemCanon (view : View) (a : Expr) (bs? : Option Expr) :
    FC.GrindContextM FC.ProcResult := do
  match ← canonIndex view.addr a view.elemBytes with
  | .notCandidate => return .noProgress
  | .blocked rem msg =>
    if rem > 0 && bs?.isSome then
      match ← procElemBody view a bs? with
      | .rewrite d p desc f => return .rewrite d p desc f
      | _ => return .blocked #[msg]
    return .blocked #[msg]
  | .winner k proveAddrEq =>
    if ← skipConsHead? view.list k (mkNatLit 1) then return .noProgress
    let c2 := natLtE k (← ctxListLen view.list)
    finishBound view (some a) k (mkNatLit 1) false "split_mul_at" "split_replace_mul_at" #[k] c2
      m!"canonical array element [{k}]" (some proveAddrEq) (some m!"{c2} (index {k} bounds)")

/-- Generic source procedure for an array family described by `kind`. Focuses an element for an
element target or a `bytes` target inside an element, or a slice for an array target. -/
def proc (kind : Kind) : FC.FrameProc := fun inp => FC.withSolverCaller .array do
  let some (view, isElem, a, extra?) ← FC.withCtx do
      let some view ← kind inp.src | return none
      if view.elemBytes == 0 then return none
      let tgt ← instantiateMVars inp.tgt
      if let some (a, _) ← twoArgApp? view.elem tgt then return some (view, true, a, none)
      if let some (a, bs) := FC.Bytes.bytesView? tgt then return some (view, true, a, some bs)
      if let some (a, ys) ← twoArgApp? view.arr tgt then return some (view, false, a, some ys)
      return none
    | return .noProgress
  let doCanon := FC.framecalc.canonAddr.get (← getOptions)
  if isElem then
    runWithPruneCheck "Array.proc" view.addr a <|
      if doCanon then focusElemCanon view a extra? else procElemBody view a extra?
  else
    let some ys := extra? | return .noProgress
    let some len ← targetLen? ys | return .noProgress
    runWithPruneCheck "Array.focusSlice" view.addr a <|
      if doCanon then focusSliceCanon view a len else focusSliceBody view a len

def array64Kind : Kind := fun e => do
  unless e.isAppOfArity ``LeanQbe.T.array64 2 do return none
  return some {
    addr := e.appFn!.appArg!
    list := e.appArg!
    elemBytes := 8
    elem := mkConst ``LeanQbe.T.cell64
    arr := mkConst ``LeanQbe.T.array64
    isArray := mkConst ``LeanQbe.T.FC.array64_isArray
  }

@[frameproc LeanQbe.T.array64] def array64Slice : FC.FrameProc :=
  proc array64Kind

end FC.Array

end
