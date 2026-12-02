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
  rw [h.append, h.cons, List.length_take_of_le (by omega), sep_comm_l]
  have h1 : n * (off / n) = off := by have := Nat.div_add_mod off n; omega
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
  rw [h.append, h.cons, List.length_take_of_le (by omega), sep_comm_l]
  have h1 : n * (off / n) = off := by have := Nat.div_add_mod off n; omega
  rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.split_mul {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs : List α) (k : Nat) (hk : k < xs.length) :
    arr a xs =
      (elem (a + BitVec.ofNat 64 (n * k)) xs[k] ⋆
        (arr a (xs.take k) ⋆
          arr (a + BitVec.ofNat 64 (n * k + n)) (xs.drop (k + 1)))) := by
  conv => lhs; rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons hk]
  rw [h.append, h.cons, List.length_take_of_le (by omega), sep_comm_l]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.split_replace_mul {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs : List α) (v : α) (k : Nat) (hk : k < xs.length) :
    arr a (xs.set k v) =
      (elem (a + BitVec.ofNat 64 (n * k)) v ⋆
        (arr a (xs.take k) ⋆
          arr (a + BitVec.ofNat 64 (n * k + n)) (xs.drop (k + 1)))) := by
  simp only [List.set_eq_take_append_cons_drop, hk, ↓reduceIte]
  rw [h.append, h.cons, List.length_take_of_le (by omega), sep_comm_l]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.slice_replace {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (a : BitVec 64) (xs ys : List α) (off len : Nat)
    (hm : off % n = 0) (hk : off / n + len ≤ xs.length) (hy : ys.length = len) :
    arr a (xs.take (off / n) ++ ys ++ xs.drop (off / n + len)) =
      (arr (a + BitVec.ofNat 64 off) ys ⋆
        (arr a (xs.take (off / n)) ⋆
          arr (a + BitVec.ofNat 64 (off + n * len)) (xs.drop (off / n + len)))) := by
  have h1 : n * (off / n) = off := by have := Nat.div_add_mod off n; omega
  have hlen1 : (xs.take (off / n)).length = off / n := List.length_take_of_le (by omega)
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
    List.length_take_of_le (by simp only [List.length_drop]; omega)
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

theorem IsArray.slice_mul_at {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (b a : BitVec 64) (xs : List α) (k len : Nat)
    (haddr : a = b + BitVec.ofNat 64 (n * k)) (hk : k + len ≤ xs.length) :
    arr b xs =
      (arr a ((xs.drop k).take len) ⋆
        (arr b (xs.take k) ⋆
          arr (b + BitVec.ofNat 64 (n * k + n * len)) (xs.drop (k + len)))) := by
  rw [haddr]
  have hsplit : xs = xs.take k ++ (xs.drop k).take len ++ xs.drop (k + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen1 : (xs.take k).length = k := List.length_take_of_le (by omega)
  have hlen2 : ((xs.drop k).take len).length = len :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  conv => lhs; rw [hsplit]
  rw [List.append_assoc, h.append, h.append, hlen1, hlen2]
  rw [← sep_assoc, sep_comm (arr b (xs.take k)), sep_assoc,
    BitVec.add_assoc, ← BitVec.ofNat_add]

theorem IsArray.slice_replace_mul_at {α : Type} {n : Nat} {elem : BitVec 64 → α → Mem 64 → Prop}
    {arr : BitVec 64 → List α → Mem 64 → Prop} (h : IsArray n elem arr)
    (b a : BitVec 64) (xs ys : List α) (k len : Nat)
    (haddr : a = b + BitVec.ofNat 64 (n * k)) (hk : k + len ≤ xs.length) (hy : ys.length = len) :
    arr b (xs.take k ++ ys ++ xs.drop (k + len)) =
      (arr a ys ⋆
        (arr b (xs.take k) ⋆
          arr (b + BitVec.ofNat 64 (n * k + n * len)) (xs.drop (k + len)))) := by
  rw [haddr]
  have hlen1 : (xs.take k).length = k := List.length_take_of_le (by omega)
  rw [List.append_assoc, h.append, h.append, hlen1, hy]
  rw [← sep_assoc, sep_comm (arr b (xs.take k)), sep_assoc,
    BitVec.add_assoc, ← BitVec.ofNat_add]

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

private def twoArgApp? (fn e : Expr) : MetaM (Option (Expr × Expr)) := do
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

/-- The length a target array slice asks for: its own length, or a direct/scaled coupled pending
goal (`?ys.length = k` or `c * ?ys.length = c * k`). -/
def targetLen? (ys : Expr) : FC.GrindContextM (Option Expr) := do
  let ys ← instantiateMVars ys
  unless ys.hasExprMVar do return some (← mkAppM ``List.length #[ys])
  for ty in ← FC.pendingMentioning ys do
    if let some (_, l, r) := ty.eq? then
      if let some len := scaledEqLen? ys l r <|> scaledEqLen? ys r l then
        return some len
  return none

private def listEq (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withReducible (isDefEq a b)

private def matchRest (view : View) (k delta xs pre suf : Expr) : MetaM Bool := do
  let some (_, preXs) ← twoArgApp? view.arr pre | return false
  let some (_, sufXs) ← twoArgApp? view.arr suf | return false
  unless ← listEq preXs (← mkAppM ``List.take #[k, xs]) do return false
  listEq sufXs (← mkAppM ``List.drop #[← mkAppM ``HAdd.hAdd #[k, delta], xs])

private def focusElemMul (view : View) (off k : Expr) :
    FC.GrindContextM FC.ProcResult := do
  let b := view.addr
  let xs := view.list
  let c2 ← FC.withCtx do mkAppM ``LT.lt #[k, ← mkAppM ``List.length #[xs]]
  let some pLt ← FC.discharge? c2 | return .blocked #[m!"{c2} (guard)"]
  let eq ← FC.withCtx (mkAppM ``LeanQbe.T.FC.IsArray.split_mul
    #[view.isArray, b, xs, k, pLt])
  let some (_, _, rhs) := (← FC.withCtx (inferType eq)).eq? | return .noProgress
  let sc ← FC.getSC
  let fold : FC.Fold := fun outs => do
    let #[mid, pre, suf] := outs | return none
    let some (_, v') ← twoArgApp? view.elem mid | return none
    unless ← matchRest view k (mkNatLit 1) xs pre suf do return none
    let eq ← mkAppM ``LeanQbe.T.FC.IsArray.split_replace_mul
      #[view.isArray, b, xs, v', k, pLt]
    let some (_, lhs, rhs) := (← inferType eq).eq? | return none
    return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[])
  return .rewrite rhs eq m!"array element at offset {off}" fold

private def scaledBvToNatIdx? (n : Nat) (off : Expr) (allowBv64 : Bool := false) :
    Option Expr :=
  let isWidthOk (wE : Expr) : Bool :=
    match FC.natLit? wE with
    | some 32 => true
    | some 64 => allowBv64
    | _ => false
  if n == 1 && off.isAppOfArity ``BitVec.toNat 2 && isWidthOk off.appFn!.appArg! then
    some off
  else if off.isAppOfArity ``HMul.hMul 6 && FC.natLit? (off.getArg! 4) == some n then
    let k := off.getArg! 5
    if k.isAppOfArity ``BitVec.toNat 2 && isWidthOk k.appFn!.appArg! then
      some k
    else none
  else none

private def focusElem (view : View) (off : Expr) (pMod : Expr) :
    FC.GrindContextM FC.ProcResult := do
  let b := view.addr
  let xs := view.list
  let nE := mkNatLit view.elemBytes
  let k ← FC.withCtx (mkAppM ``HDiv.hDiv #[off, nE])
  let c2 ← FC.withCtx do mkAppM ``LT.lt #[k, ← mkAppM ``List.length #[xs]]
  let some pLt ← FC.discharge? c2 | return .blocked #[m!"{c2} (guard)"]
  let eq ← FC.withCtx (mkAppM ``LeanQbe.T.FC.IsArray.split
    #[view.isArray, b, xs, off, pMod, pLt])
  let some (_, _, rhs) := (← FC.withCtx (inferType eq)).eq? | return .noProgress
  let sc ← FC.getSC
  let fold : FC.Fold := fun outs => do
    let #[mid, pre, suf] := outs | return none
    let some (_, v') ← twoArgApp? view.elem mid | return none
    unless ← matchRest view k (mkNatLit 1) xs pre suf do return none
    let eq ← mkAppM ``LeanQbe.T.FC.IsArray.split_replace
      #[view.isArray, b, xs, v', off, pMod, pLt]
    let some (_, lhs, rhs) := (← inferType eq).eq? | return none
    return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[])
  return .rewrite rhs eq m!"array element at offset {off}" fold

private def focusSliceBody (view : View) (b xs a len : Expr) :
    FC.GrindContextM FC.ProcResult := do
  let some off ← FC.Addr.offsetChecked? b a | return .noProgress
  let isZero := FC.natLit? off == some 0
  let xsLen ← FC.withCtx (mkAppM ``List.length #[xs])
  if isZero && len == xsLen then return .noProgress
  if isZero then
    if (← FC.discharge? (← FC.withCtx (mkEq len xsLen))).isSome then return .noProgress
  let nE := mkNatLit view.elemBytes
  let k ← FC.withCtx (mkAppM ``HDiv.hDiv #[off, nE])
  let c1 ← FC.withCtx do mkEq (← mkAppM ``HMod.hMod #[off, nE]) (mkNatLit 0)
  let c2 ← FC.withCtx do mkAppM ``LE.le #[← FC.withCtx (mkAppM ``HAdd.hAdd #[k, len]), xsLen]
  let some pMod ← FC.discharge? c1 | return .blocked #[m!"{c1} (guard)"]
  let some pLe ← FC.discharge? c2 | return .blocked #[m!"{c2} (guard)"]
  let eq ← FC.withCtx (mkAppM ``LeanQbe.T.FC.IsArray.slice
    #[view.isArray, b, xs, off, len, pMod, pLe])
  let some (_, _, rhs) := (← FC.withCtx (inferType eq)).eq? | return .noProgress
  let sc ← FC.getSC
  let fold : FC.Fold := fun outs => do
    let #[mid, pre, suf] := outs | return none
    let some (_, ys') ← twoArgApp? view.arr mid | return none
    unless ← matchRest view k len xs pre suf do return none
    let hy ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[ys']) len)
    let eq ← mkAppM ``LeanQbe.T.FC.IsArray.slice_replace
      #[view.isArray, b, xs, ys', off, len, pMod, pLe, hy]
    let some (_, lhs, rhs) := (← inferType eq).eq? | return none
    return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hy])
  return .rewrite rhs eq m!"array slice at offset {off}, len {len}" fold

private def focusSliceCanon (view : View) (b xs a len : Expr) :
    FC.GrindContextM FC.ProcResult := do
  match ← (← FC.Addr.canonFocusIndexHookRef.get) b a view.elemBytes with
  | .notCandidate => return .noProgress
  | .blocked _ msg => return .blocked #[msg]
  | .winner k proveAddrEq =>
    let isZero := FC.natLit? k == some 0
    let xsLen ← FC.withCtx (mkAppM ``List.length #[xs])
    if isZero && len == xsLen then return .noProgress
    if isZero then
      if (← FC.discharge? (← FC.withCtx (mkEq len xsLen))).isSome then return .noProgress
    let c2 ← FC.withCtx do mkAppM ``LE.le #[← FC.withCtx (mkAppM ``HAdd.hAdd #[k, len]), xsLen]
    let some pLe ← FC.discharge? c2 | return .blocked #[m!"{c2} (slice bounds)"]
    let some haddr ← proveAddrEq | return .noProgress
    let eq ← FC.withCtx (mkAppM ``LeanQbe.T.FC.IsArray.slice_mul_at
      #[view.isArray, b, a, xs, k, len, haddr, pLe])
    let some (_, _, rhs) := (← FC.withCtx (inferType eq)).eq? | return .noProgress
    let sc ← FC.getSC
    let fold : FC.Fold := fun outs => do
      let #[mid, pre, suf] := outs | return none
      let some (_, ys') ← twoArgApp? view.arr mid | return none
      unless ← matchRest view k len xs pre suf do return none
      let hy ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[ys']) len)
      let eq ← mkAppM ``LeanQbe.T.FC.IsArray.slice_replace_mul_at
        #[view.isArray, b, a, xs, ys', k, len, haddr, pLe, hy]
      let some (_, lhs, rhs) := (← inferType eq).eq? | return none
      return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hy])
    return .rewrite rhs eq m!"canonical array slice [{k} .. +{len}]" fold

private def focusSlice (view : View) (a ys : Expr) : FC.GrindContextM FC.ProcResult :=
    FC.withSolverCaller .array do
  let b := view.addr
  let xs := view.list
  let some len ← targetLen? ys | return .noProgress
  let doCanon := FC.framecalc.canonAddr.get (← getOptions)
  let mayOwnAddr ← FC.addrMayOwnAddrHookRef.get
  unless ← mayOwnAddr b a do
    if framecalc.addr.pruneCheck.get (← getOptions) then
      let st0 ← get
      let b0 : Lean.Elab.Tactic.Grind.SavedState ←
        (saveState : Lean.Elab.Tactic.Grind.GrindTacticM _)
      let res ← if doCanon then focusSliceCanon view b xs a len else focusSliceBody view b xs a len
      FC.rollbackTo st0 b0
      if let .rewrite .. := res then
        FC.recordFalsePrune m!"Array.focusSlice pruned {b} vs {a} but succeeded"
    return .noProgress
  if doCanon then focusSliceCanon view b xs a len else focusSliceBody view b xs a len

private def procElemBody (view : View) (n : Nat) (b xs a : Expr) (bs? : Option Expr) :
    FC.GrindContextM FC.ProcResult := do
  let some off ← FC.Addr.offsetChecked? b a | return .noProgress
  let nE := mkNatLit n
  -- A `cons`-prefixed list at a literal offset or a provably past-head offset (`n ≤ off`) is
  -- left to the `cons` equation, which peels the head cell and refolds to `c :: ...`,
  -- whereas focusing would hide the head inside `xs[k]` and `take`/`drop`.
  if xs.isAppOf ``List.cons then
    if (FC.natLit? off).isSome then return .noProgress
    if (← FC.discharge? (← FC.withCtx (mkEq off (mkNatLit 0)))).isSome then
      return .noProgress
    if (← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[nE, off]))).isSome then
      return .noProgress
  let allowBv64 := FC.framecalc.normIdx.get (← getOptions)
  if let some k := scaledBvToNatIdx? n off allowBv64 then
    return ← focusElemMul view off k
  let c1 ← FC.withCtx do mkEq (← mkAppM ``HMod.hMod #[off, nE]) (mkNatLit 0)
  if let some pMod ← FC.discharge? c1 then
    return ← focusElem view off pMod
  if let some bs := bs? then
    if let some len ← FC.Bytes.targetLen? bs then
      -- An inner-element byte read requires `len < n`; when `len ≥ n`, `off % n + len ≤ n`
      -- either reduces to `off % n = 0` (already failed above) or is impossible.
      if (FC.natLit? len).all (· < n) then
        let cIn ← FC.withCtx do
          mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[off, nE], len], nE]
        if (← FC.discharge? cIn).isSome then
          let elemOff ← FC.withCtx do
            match FC.natLit? off with
            | some offN => pure (mkNatLit (n * (offN / n)))
            | none => mkAppM ``HMul.hMul #[nE, ← mkAppM ``HDiv.hDiv #[off, nE]]
          let c1' ← FC.withCtx do mkEq (← mkAppM ``HMod.hMod #[elemOff, nE]) (mkNatLit 0)
          if let some pMod ← FC.discharge? c1' then
            return ← focusElem view elemOff pMod
  return .blocked #[m!"{c1} (guard)"]

private def focusElemCanon (view : View) (n : Nat) (b xs a : Expr) (bs? : Option Expr) :
    FC.GrindContextM FC.ProcResult := do
  match ← (← FC.Addr.canonFocusIndexHookRef.get) b a n with
  | .notCandidate => return .noProgress
  | .blocked rem msg =>
    if rem > 0 && bs?.isSome then
      match ← procElemBody view n b xs a bs? with
      | .rewrite d p desc f => return .rewrite d p desc f
      | _ => return .blocked #[msg]
    return .blocked #[msg]
  | .winner k proveAddrEq =>
    if xs.isAppOf ``List.cons then
      if (FC.natLit? k).isSome then return .noProgress
      if (← FC.discharge? (← FC.withCtx (mkEq k (mkNatLit 0)))).isSome then return .noProgress
      if (← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[mkNatLit 1, k]))).isSome then
        return .noProgress
    let c2 ← FC.withCtx do mkAppM ``LT.lt #[k, ← mkAppM ``List.length #[xs]]
    let some pLt ← FC.discharge? c2 | return .blocked #[m!"{c2} (index {k} bounds)"]
    let some haddr ← proveAddrEq | return .noProgress
    let eq ← FC.withCtx (mkAppM ``LeanQbe.T.FC.IsArray.split_mul_at
      #[view.isArray, b, a, xs, k, haddr, pLt])
    let some (_, _, rhs) := (← FC.withCtx (inferType eq)).eq? | return .noProgress
    let sc ← FC.getSC
    let fold : FC.Fold := fun outs => do
      let #[mid, pre, suf] := outs | return none
      let some (_, v') ← twoArgApp? view.elem mid | return none
      unless ← matchRest view k (mkNatLit 1) xs pre suf do return none
      let eq ← mkAppM ``LeanQbe.T.FC.IsArray.split_replace_mul_at
        #[view.isArray, b, a, xs, v', k, haddr, pLt]
      let some (_, lhs, rhs) := (← inferType eq).eq? | return none
      return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[])
    return .rewrite rhs eq m!"canonical array element [{k}]" fold

/-- Generic source procedure for an array family described by `kind`. Focuses an element for an
element target or a `bytes` target inside an element, or a slice for an array target. -/
def proc (kind : Kind) : FC.FrameProc := fun inp => FC.withSolverCaller .array do
  let some view ← FC.withCtx (kind inp.src) | return .noProgress
  let n := view.elemBytes
  if n == 0 then return .noProgress
  let b := view.addr
  let xs := view.list
  let tgt ← instantiateMVars inp.tgt
  let elemTgt? : Option (Expr × Option Expr) ← FC.withCtx do
    if let some (a, _) ← twoArgApp? view.elem tgt then return some (a, none)
    if let some (a, bs) := FC.Bytes.bytesView? tgt then return some (a, some bs)
    return none
  if let some (a, bs?) := elemTgt? then
    let doCanon := FC.framecalc.canonAddr.get (← getOptions)
    let mayOwnAddr ← FC.addrMayOwnAddrHookRef.get
    unless ← mayOwnAddr b a do
      if framecalc.addr.pruneCheck.get (← getOptions) then
        let st0 ← get
        let b0 : Lean.Elab.Tactic.Grind.SavedState ←
          (saveState : Lean.Elab.Tactic.Grind.GrindTacticM _)
        let res ← if doCanon then focusElemCanon view n b xs a bs?
          else procElemBody view n b xs a bs?
        FC.rollbackTo st0 b0
        if let .rewrite .. := res then
          FC.recordFalsePrune m!"Array.proc pruned {b} vs {a} but succeeded"
      return .noProgress
    return ← if doCanon then focusElemCanon view n b xs a bs?
      else procElemBody view n b xs a bs?
  if let some (a, ys) ← FC.withCtx (twoArgApp? view.arr tgt) then
    return ← focusSlice view a ys
  return .noProgress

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
