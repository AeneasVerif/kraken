module

public import Kraken.ToBytes
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Meta.Tactic.Grind.Main

/-!
# `framecalc` fast E-graph `Nat` and affine `BitVec` decision procedures

Read-only decision procedures over a `Meta.Grind.Goal` E-graph, avoiding `Meta.Grind.solve` on
common ground `Nat` and affine `BitVec` side conditions:

* `FC.BV`: small kernel-checked `BitVec` affine-normalisation and inequality lemmas.
* `FC.FastProp.evalNatViaEGraph?`: evaluates `Nat` expressions via literals, E-graph equivalence
  classes, `Nat` arithmetic, and `List.length` lemmas.
* `FC.FastProp.fastBitVecEq?`: decides exact affine `BitVec` equalities/disequalities.
* `FC.FastProp.fastProp?`: decides E-graph-known propositions, ground `Nat` relations, and affine
  `BitVec` equalities/disequalities without mutating the E-graph.
-/

set_option autoImplicit false

public section

namespace FC.BV

theorem ofNat_mod (w n c : Nat) (h : n % 2 ^ w = c) :
    BitVec.ofNat w n = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp

theorem natCast_ofNat (w n c : Nat) (h : n % 2 ^ w = c) :
    (n : BitVec w) = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp

theorem neg_ofNat (w a c : Nat) (h : (2 ^ w - a % 2 ^ w) % 2 ^ w = c) :
    -BitVec.ofNat w a = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp

theorem ofNat_add (w a b c : Nat) (h : (a + b) % 2 ^ w = c) :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp [Nat.add_mod]

theorem ofNat_sub (w a b c : Nat) (h : (a + (2 ^ w - b % 2 ^ w)) % 2 ^ w = c) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.add_comm, Nat.add_mod]

theorem add_zero (w : Nat) (x : BitVec w) :
    x + BitVec.ofNat w 0 = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem zero_add (w : Nat) (x : BitVec w) :
    BitVec.ofNat w 0 + x = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem sub_zero (w : Nat) (x : BitVec w) :
    x - BitVec.ofNat w 0 = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem comm_add (w c : Nat) (x : BitVec w) :
    BitVec.ofNat w c + x = x + BitVec.ofNat w c :=
  BitVec.add_comm _ _

theorem add_add_ofNat (w : Nat) (x : BitVec w) (a b c : Nat) (h : (a + b) % 2 ^ w = c) :
    (x + BitVec.ofNat w a) + BitVec.ofNat w b = x + BitVec.ofNat w c := by
  rw [BitVec.add_assoc, ofNat_add w a b c h]

theorem add_add_ofNat_zero (w : Nat) (x : BitVec w) (a b : Nat) (h : (a + b) % 2 ^ w = 0) :
    (x + BitVec.ofNat w a) + BitVec.ofNat w b = x := by
  rw [add_add_ofNat w x a b 0 h, add_zero]

theorem ofNat_add_add (w : Nat) (x : BitVec w) (a b c : Nat) (h : (a + b) % 2 ^ w = c) :
    BitVec.ofNat w a + (x + BitVec.ofNat w b) = x + BitVec.ofNat w c := by
  rw [BitVec.add_comm (BitVec.ofNat w a),
      add_add_ofNat w x b a c (by rw [Nat.add_comm]; exact h)]

theorem ofNat_add_add_zero (w : Nat) (x : BitVec w) (a b : Nat) (h : (a + b) % 2 ^ w = 0) :
    BitVec.ofNat w a + (x + BitVec.ofNat w b) = x := by
  rw [ofNat_add_add w x a b 0 h, add_zero]

theorem sub_ofNat (w : Nat) (x : BitVec w) (b c : Nat)
    (h : (2 ^ w - b % 2 ^ w) % 2 ^ w = c) :
    x - BitVec.ofNat w b = x + BitVec.ofNat w c := by
  rw [BitVec.sub_eq_add_neg, neg_ofNat w b c h]

theorem add_sub_ofNat (w : Nat) (x : BitVec w) (a b c : Nat)
    (h : (a + (2 ^ w - b % 2 ^ w)) % 2 ^ w = c) :
    (x + BitVec.ofNat w a) - BitVec.ofNat w b = x + BitVec.ofNat w c := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1
  rw [← BitVec.sub_eq_add_neg, ofNat_sub w a b c h]

theorem add_sub_ofNat_zero (w : Nat) (x : BitVec w) (a b : Nat)
    (h : (a + (2 ^ w - b % 2 ^ w)) % 2 ^ w = 0) :
    (x + BitVec.ofNat w a) - BitVec.ofNat w b = x := by
  rw [add_sub_ofNat w x a b 0 h, add_zero]

theorem ofNat_ne (w a b : Nat) (ha : Nat.ble (a + 1) (2 ^ w) = true)
    (hb : Nat.ble (b + 1) (2 ^ w) = true) (hne : Nat.beq a b = false) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro h
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true ha),
      Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hb)] at h1
  exact Nat.ne_of_beq_eq_false hne h1

theorem add_ofNat_ne (w : Nat) (x : BitVec w) (a b : Nat)
    (ha : Nat.ble (a + 1) (2 ^ w) = true) (hb : Nat.ble (b + 1) (2 ^ w) = true)
    (hne : Nat.beq a b = false) :
    x + BitVec.ofNat w a ≠ x + BitVec.ofNat w b := by
  intro h
  have h1 : BitVec.ofNat w a = BitVec.ofNat w b := by
    have := congrArg (fun y => y - x) h
    simpa [BitVec.add_comm] using this
  exact ofNat_ne w a b ha hb hne h1

theorem add_ofNat_ne_self (w : Nat) (x : BitVec w) (a : Nat)
    (ha : Nat.ble (a + 1) (2 ^ w) = true) (hne : Nat.beq a 0 = false) :
    x + BitVec.ofNat w a ≠ x := by
  intro h
  have h0 : x + BitVec.ofNat w a = x + BitVec.ofNat w 0 := by rw [add_zero]; exact h
  have h2 : Nat.ble (0 + 1) (2 ^ w) = true := Nat.ble_eq_true_of_le (Nat.two_pow_pos w)
  exact add_ofNat_ne w x a 0 ha h2 hne h0

theorem self_ne_add_ofNat (w : Nat) (x : BitVec w) (a : Nat)
    (ha : Nat.ble (a + 1) (2 ^ w) = true) (hne : Nat.beq a 0 = false) :
    x ≠ x + BitVec.ofNat w a :=
  fun h => add_ofNat_ne_self w x a ha hne h.symm

theorem setWidth_self (w : Nat) (x : BitVec w) :
    BitVec.setWidth w x = x := by
  simp

theorem zeroExtend_self (w : Nat) (x : BitVec w) :
    BitVec.zeroExtend w x = x := by
  simp

theorem truncate_self (w : Nat) (x : BitVec w) :
    BitVec.truncate w x = x := by
  simp [BitVec.truncate_eq_setWidth]

theorem ofNat_mul (w a b c : Nat) (h : (a * b) % 2 ^ w = c) :
    BitVec.ofNat w a * BitVec.ofNat w b = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mul_mod]

theorem mul_zero_right (w : Nat) (x : BitVec w) :
    x * BitVec.ofNat w 0 = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem mul_zero_left (w : Nat) (x : BitVec w) :
    BitVec.ofNat w 0 * x = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem mul_one_right (w : Nat) (x : BitVec w) :
    x * BitVec.ofNat w 1 = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem mul_one_left (w : Nat) (x : BitVec w) :
    BitVec.ofNat w 1 * x = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem comm_mul (w c : Nat) (x : BitVec w) :
    BitVec.ofNat w c * x = x * BitVec.ofNat w c :=
  BitVec.mul_comm _ _

theorem add_mul_ofNat (w : Nat) (x : BitVec w) (a b c : Nat)
    (h : (a * b) % 2 ^ w = c) :
    (x + BitVec.ofNat w a) * BitVec.ofNat w b =
      x * BitVec.ofNat w b + BitVec.ofNat w c := by
  rw [BitVec.add_mul, ofNat_mul w a b c h]

theorem add_mul_ofNat_zero (w : Nat) (x : BitVec w) (a b : Nat)
    (h : (a * b) % 2 ^ w = 0) :
    (x + BitVec.ofNat w a) * BitVec.ofNat w b = x * BitVec.ofNat w b := by
  rw [add_mul_ofNat w x a b 0 h, add_zero]

theorem ofNat_mul_add (w : Nat) (x : BitVec w) (b a c : Nat)
    (h : (a * b) % 2 ^ w = c) :
    BitVec.ofNat w b * (x + BitVec.ofNat w a) =
      x * BitVec.ofNat w b + BitVec.ofNat w c := by
  rw [BitVec.mul_comm (BitVec.ofNat w b), add_mul_ofNat w x a b c h]

theorem ofNat_mul_add_zero (w : Nat) (x : BitVec w) (b a : Nat)
    (h : (a * b) % 2 ^ w = 0) :
    BitVec.ofNat w b * (x + BitVec.ofNat w a) = x * BitVec.ofNat w b := by
  rw [ofNat_mul_add w x b a 0 h, add_zero]

theorem shl_nat_eq_mul_pow2 (w : Nat) (x : BitVec w) (s p : Nat)
    (hp : (2 ^ s) % 2 ^ w = p) :
    x <<< s = x * BitVec.ofNat w p := by
  subst hp
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod]

theorem shl_bv_eq_shl_nat (w ws : Nat) (x : BitVec w) (s : Nat)
    (hs : Nat.ble (s + 1) (2 ^ ws) = true) :
    x <<< BitVec.ofNat ws s = x <<< s := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hs)]

theorem add_right_add (w : Nat) (x y : BitVec w) (b : Nat) :
    x + (y + BitVec.ofNat w b) = (x + y) + BitVec.ofNat w b :=
  (BitVec.add_assoc x y _).symm

theorem add_left_add (w : Nat) (x : BitVec w) (a : Nat) (y : BitVec w) :
    (x + BitVec.ofNat w a) + y = (x + y) + BitVec.ofNat w a := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat w a) y, ← BitVec.add_assoc]

theorem add_both_add (w : Nat) (x y : BitVec w) (a b c : Nat) (h : (a + b) % 2 ^ w = c) :
    (x + BitVec.ofNat w a) + (y + BitVec.ofNat w b) = (x + y) + BitVec.ofNat w c := by
  rw [add_left_add w x a (y + BitVec.ofNat w b), ← BitVec.add_assoc x y,
    add_add_ofNat w (x + y) b a c (by rw [Nat.add_comm]; exact h)]

theorem add_both_add_zero (w : Nat) (x y : BitVec w) (a b : Nat) (h : (a + b) % 2 ^ w = 0) :
    (x + BitVec.ofNat w a) + (y + BitVec.ofNat w b) = x + y := by
  rw [add_both_add w x y a b 0 h, add_zero]

end FC.BV

end

public meta section

namespace FC.FastProp

open Lean Meta
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ### Fast E-graph `Nat` evaluation and proposition decision -/

private def mkNatRefl (a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) a

private def mkNatTrans (a b c h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat) a b c h1 h2

private def mkBoolRefl (b : Name) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst b)

/-- Read-only lookup of a `Nat` literal in `e`'s E-graph equivalence class. Returns `(n, pf)` where
`pf : e = mkNatLit n`, without mutating `egoal`. -/
private def egraphNat? (egoal : Meta.Grind.Goal) (e : Expr) :
    GrindTacticM (Option (Nat × Expr)) := do
  let (res, _) ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run egoal do
    let mut key ← Meta.Grind.shareCommon e
    unless ← Meta.Grind.alreadyInternalized key do
      key ← Meta.Grind.shareCommon (← Meta.Grind.canon e)
      unless ← Meta.Grind.alreadyInternalized key do
        return none
    let found? ← Meta.Grind.foldEqc key (none : Option (Nat × Expr)) fun node acc => do
      if acc.isSome then return acc
      if let some n := node.self.nat? <|> node.self.rawNatLit? then
        return some (n, node.self)
      return none
    let some (n, lit) := found? | return none
    let pf ← Meta.Grind.mkEqProof key lit
    return some (n, pf)
  return res

/-- Combine proofs `a = na` and `b = nb` for a binary `Nat → Nat → Nat` operation `f`.
Returns `none` when both sides are already defEq to literals. -/
private def combineBinNat (f a b : Expr) (na nb : Nat) (ha? hb? : Option Expr) : Option Expr :=
  let natTy := mkConst ``Nat
  let natFnTy := mkForall `_ .default natTy natTy
  let la := mkNatLit na
  let lb := mkNatLit nb
  match ha?, hb? with
  | none, none => none
  | some ha, none =>
    let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy natFnTy a la f ha
    let beta := Expr.lam `_ natTy natTy .default
    some <| mkApp6 (mkConst ``congrFun [Level.one, Level.one])
      natTy beta (mkApp f a) (mkApp f la) hf b
  | none, some hb =>
    some <| mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy natTy b lb (mkApp f a) hb
  | some ha, some hb =>
    let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy natFnTy a la f ha
    some <| mkApp8 (mkConst ``congr [Level.one, Level.one])
      natTy natTy (mkApp f a) (mkApp f la) b lb hf hb

/-- Evaluate a `Nat`-typed expression `e` using literals, read-only E-graph equivalence-class
lookup, `Nat` arithmetic, and common `List.length` lemmas. Returns `(n, pf?)` where `none` means
`e` is already defEq to `mkNatLit n`, and `some pf` is a kernel proof of `e = mkNatLit n`. -/
partial def evalNatViaEGraph? (egoal : Meta.Grind.Goal) (e : Expr) :
    GrindTacticM (Option (Nat × Option Expr)) := do
  if let some n := e.nat? <|> e.rawNatLit? then
    return some (n, none)
  if let some (n, pf) ← egraphNat? egoal e then
    return some (n, some pf)
  if e.isAppOfArity ``List.length 2 then
    return ← evalListLength? e
  if e.isAppOfArity ``Nat.succ 1 then
    let a := e.appArg!
    let some (na, ha?) ← evalNatViaEGraph? egoal a | return none
    let pf? := ha?.map fun ha =>
      mkApp6 (mkConst ``congrArg [Level.one, Level.one])
        (mkConst ``Nat) (mkConst ``Nat) a (mkNatLit na) (mkConst ``Nat.succ) ha
    return some (na + 1, pf?)
  let some (fn, a, b, isPow) := natBinOp? e | return none
  let some (na, ha?) ← evalNatViaEGraph? egoal a | return none
  let some (nb, hb?) ← evalNatViaEGraph? egoal b | return none
  if isPow && nb > 128 then return none
  let f := e.appFn!.appFn!
  return some (fn na nb, combineBinNat f a b na nb ha? hb?)
where
  natBinOp? (e : Expr) : Option ((Nat → Nat → Nat) × Expr × Expr × Bool) :=
    let fn := e.getAppFn
    let args := e.getAppArgs
    if args.size == 6 && args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``Nat &&
        args[2]!.isConstOf ``Nat then
      let a := args[4]!
      let b := args[5]!
      if fn.isConstOf ``HAdd.hAdd then some ((· + ·), a, b, false)
      else if fn.isConstOf ``HSub.hSub then some ((· - ·), a, b, false)
      else if fn.isConstOf ``HMul.hMul then some ((· * ·), a, b, false)
      else if fn.isConstOf ``HDiv.hDiv then some ((· / ·), a, b, false)
      else if fn.isConstOf ``HMod.hMod then some ((· % ·), a, b, false)
      else if fn.isConstOf ``HPow.hPow then some ((· ^ ·), a, b, true)
      else none
    else if args.size == 4 && args[0]!.isConstOf ``Nat then
      let a := args[2]!
      let b := args[3]!
      if fn.isConstOf ``Min.min then some (min, a, b, false)
      else if fn.isConstOf ``Max.max then some (max, a, b, false)
      else none
    else if args.size == 2 then
      let a := args[0]!
      let b := args[1]!
      if fn.isConstOf ``Nat.add then some ((· + ·), a, b, false)
      else if fn.isConstOf ``Nat.sub then some ((· - ·), a, b, false)
      else if fn.isConstOf ``Nat.mul then some ((· * ·), a, b, false)
      else if fn.isConstOf ``Nat.div then some ((· / ·), a, b, false)
      else if fn.isConstOf ``Nat.mod then some ((· % ·), a, b, false)
      else if fn.isConstOf ``Nat.pow then some ((· ^ ·), a, b, true)
      else none
    else none
  evalListLength? (e : Expr) : GrindTacticM (Option (Nat × Option Expr)) := do
    let u := e.getAppFn.constLevels![0]!
    let α := e.appFn!.appArg!
    let xs := e.appArg!
    let mkLen (l : Expr) := mkApp2 (mkConst ``List.length [u]) α l
    if xs.isAppOfArity ``List.nil 1 then
      return some (0, some (mkApp (mkConst ``List.length_nil [u]) α))
    if xs.isAppOfArity ``List.cons 3 then
      let a := xs.appFn!.appArg!
      let as := xs.appArg!
      let asLen := mkLen as
      let some (n, h?) ← evalNatViaEGraph? egoal asLen | return none
      let hCons := mkApp3 (mkConst ``List.length_cons [u]) α a as
      match h? with
      | none => return some (n + 1, some hCons)
      | some h =>
        let addOne := mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
          (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
          (mkApp2 (mkConst ``instHAdd [Level.zero]) (mkConst ``Nat) (mkConst ``instAddNat))
        let h2 := combineBinNat addOne asLen (mkNatLit 1) n 1 (some h) none |>.get!
        let mid := mkApp2 addOne asLen (mkNatLit 1)
        return some (n + 1, some (mkNatTrans e mid (mkNatLit (n + 1)) hCons h2))
    if xs.isAppOfArity ``HAppend.hAppend 6 then
      let args := xs.getAppArgs
      let listTy := mkApp (mkConst ``List [u]) α
      let stdInst := mkApp2 (mkConst ``instHAppendOfAppend [u]) listTy
        (mkApp (mkConst ``List.instAppend [u]) α)
      if args[0]! == listTy && args[1]! == listTy && args[2]! == listTy &&
          args[3]! == stdInst then
        let as := args[4]!
        let bs := args[5]!
        let asLen := mkLen as
        let bsLen := mkLen bs
        let some (na, ha?) ← evalNatViaEGraph? egoal asLen | return none
        let some (nb, hb?) ← evalNatViaEGraph? egoal bsLen | return none
        let hApp := mkApp3 (mkConst ``List.length_append [u]) α as bs
        let addFn := mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
          (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
          (mkApp2 (mkConst ``instHAdd [Level.zero]) (mkConst ``Nat) (mkConst ``instAddNat))
        match combineBinNat addFn asLen bsLen na nb ha? hb? with
        | none => return some (na + nb, some hApp)
        | some h2 =>
          let mid := mkApp2 addFn asLen bsLen
          return some (na + nb, some (mkNatTrans e mid (mkNatLit (na + nb)) hApp h2))
    if xs.isAppOfArity ``List.take 3 then
      let i := xs.appFn!.appArg!
      let l := xs.appArg!
      let lLen := mkLen l
      let some (ni, hi?) ← evalNatViaEGraph? egoal i | return none
      let some (nl, hl?) ← evalNatViaEGraph? egoal lLen | return none
      let hTake := mkApp3 (mkConst ``List.length_take [u]) α i l
      let minFn := mkApp2 (mkConst ``Min.min [Level.zero]) (mkConst ``Nat) (mkConst ``instMinNat)
      let res := min ni nl
      match combineBinNat minFn i lLen ni nl hi? hl? with
      | none => return some (res, some hTake)
      | some h2 =>
        let mid := mkApp2 minFn i lLen
        return some (res, some (mkNatTrans e mid (mkNatLit res) hTake h2))
    if xs.isAppOfArity ``List.drop 3 then
      let i := xs.appFn!.appArg!
      let l := xs.appArg!
      let lLen := mkLen l
      let some (ni, hi?) ← evalNatViaEGraph? egoal i | return none
      let some (nl, hl?) ← evalNatViaEGraph? egoal lLen | return none
      let hDrop := mkApp3 (mkConst ``List.length_drop [u]) α i l
      let subFn := mkApp4 (mkConst ``HSub.hSub [Level.zero, Level.zero, Level.zero])
        (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
        (mkApp2 (mkConst ``instHSub [Level.zero]) (mkConst ``Nat) (mkConst ``instSubNat))
      let res := nl - ni
      match combineBinNat subFn lLen i nl ni hl? hi? with
      | none => return some (res, some hDrop)
      | some h2 =>
        let mid := mkApp2 subFn lLen i
        return some (res, some (mkNatTrans e mid (mkNatLit res) hDrop h2))
    let env ← getEnv
    if xs.isAppOfArity `Int.toBytes 2 && env.contains `Int.toBytes_length then
      let k := xs.appFn!.appArg!
      let v := xs.appArg!
      let some (nk, hk?) ← evalNatViaEGraph? egoal k | return none
      let hLen := mkApp2 (mkConst `Int.toBytes_length) k v
      match hk? with
      | none => return some (nk, some hLen)
      | some hk => return some (nk, some (mkNatTrans e k (mkNatLit nk) hLen hk))
    if xs.isAppOfArity `Nat.toBytes 2 && env.contains `Nat.toBytes_length then
      let k := xs.appFn!.appArg!
      let v := xs.appArg!
      let some (nk, hk?) ← evalNatViaEGraph? egoal k | return none
      let hLen := mkApp2 (mkConst `Nat.toBytes_length) k v
      match hk? with
      | none => return some (nk, some hLen)
      | some hk => return some (nk, some (mkNatTrans e k (mkNatLit nk) hLen hk))
    for (fnNm, thmNm, sz) in
        #[(`UInt64.toBytes, `UInt64.toBytes_length, 8),
          (`UInt32.toBytes, `UInt32.toBytes_length, 4),
          (`UInt16.toBytes, `UInt16.toBytes_length, 2),
          (`UInt8.toBytes, `UInt8.toBytes_length, 1)] do
      if xs.isAppOfArity fnNm 1 && env.contains thmNm then
        return some (sz, some (mkApp (mkConst thmNm) xs.appArg!))
    if xs.isApp && xs.appFn!.isConst then
      let fnNm := xs.appFn!.constName!
      let thmNm := fnNm.appendAfter "_length"
      if let some ci := env.find? thmNm then
        if ci.levelParams.isEmpty then
          if let .forallE _ _ body _ := ci.type then
            if let some (_, lhs, rhs) := body.eq? then
              if lhs.isAppOfArity ``List.length 2 && lhs.appArg!.isAppOfArity fnNm 1 &&
                  lhs.appArg!.appArg! == mkBVar 0 then
                if let some sz := rhs.nat? <|> rhs.rawNatLit? then
                  return some (sz, some (mkApp (mkConst thmNm) xs.appArg!))
    return none

/-- Read-only check whether `prop` is already equivalent to `True` or `False` in `egoal`. -/
private def egraphProp? (egoal : Meta.Grind.Goal) (prop : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  let (res, _) ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run egoal do
    let mut key ← Meta.Grind.shareCommon prop
    unless ← Meta.Grind.alreadyInternalized key do
      key ← Meta.Grind.shareCommon (← Meta.Grind.canon prop)
      unless ← Meta.Grind.alreadyInternalized key do
        return none
    if ← Meta.Grind.isEqTrue key then
      let h ← Meta.Grind.mkEqTrueProof key
      return some (true, mkApp2 (mkConst ``of_eq_true) key h)
    if ← Meta.Grind.isEqFalse key then
      let h ← Meta.Grind.mkEqFalseProof key
      return some (false, mkApp2 (mkConst ``of_eq_false) key h)
    return none
  return res

/-- Transport a proof of `rel (mkNatLit na) (mkNatLit nb)` (or its negation when `neg`) along
side equalities `a = mkNatLit na` and `b = mkNatLit nb`. -/
private def transportNatRel (rel a b : Expr) (na nb : Nat) (ha? hb? : Option Expr)
    (litPf : Expr) (neg : Bool) : Expr :=
  let natTy := mkConst ``Nat
  let propTy := mkSort Level.zero
  let relPropTy := mkForall `_ .default natTy propTy
  let la := mkNatLit na
  let lb := mkNatLit nb
  let hEq? : Option Expr := match ha?, hb? with
    | none, none => none
    | some ha, none =>
      let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy relPropTy a la rel ha
      let beta := Expr.lam `_ natTy propTy .default
      some <| mkApp6 (mkConst ``congrFun [Level.one, Level.one])
        natTy beta (mkApp rel a) (mkApp rel la) hf b
    | none, some hb =>
      some <| mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy propTy b lb (mkApp rel a) hb
    | some ha, some hb =>
      let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy relPropTy a la rel ha
      some <| mkApp8 (mkConst ``congr [Level.one, Level.one])
        natTy propTy (mkApp rel a) (mkApp rel la) b lb hf hb
  match hEq? with
  | none => litPf
  | some hEq =>
    let lhsP := mkApp2 rel a b
    let rhsP := mkApp2 rel la lb
    if !neg then
      mkApp4 (mkConst ``Eq.mpr [Level.zero]) lhsP rhsP hEq litPf
    else
      let mp := mkApp4 (mkConst ``Eq.mp [Level.zero]) lhsP rhsP hEq (mkBVar 0)
      Expr.lam `h lhsP (mkApp litPf mp) .default

/-! ### Fast direct proof builder for exact affine `BitVec` equalities -/

def bitVecWidth? (ty : Expr) : Option Nat :=
  if ty.isAppOfArity ``BitVec 1 then
    match ty.appArg!.nat? <|> ty.appArg!.rawNatLit? with
    | some w => if w > 0 && w ≤ 128 then some w else none
    | none => none
  else none

private def mkBVTy (w : Nat) : Expr :=
  mkApp (mkConst ``BitVec) (mkNatLit w)

private def mkBVOfNat (w n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)

private def mkBVAddFn (w : Nat) : Expr :=
  let bvTy := mkBVTy w
  let inst := mkApp2 (mkConst ``instHAdd [Level.zero]) bvTy
    (mkApp (mkConst ``BitVec.instAdd) (mkNatLit w))
  mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) bvTy bvTy bvTy inst

private def mkBVAdd (w : Nat) (x y : Expr) : Expr :=
  mkApp2 (mkBVAddFn w) x y

private def mkBVMulFn (w : Nat) : Expr :=
  let bvTy := mkBVTy w
  let inst := mkApp2 (mkConst ``instHMul [Level.zero]) bvTy
    (mkApp (mkConst ``BitVec.instMul) (mkNatLit w))
  mkApp4 (mkConst ``HMul.hMul [Level.zero, Level.zero, Level.zero]) bvTy bvTy bvTy inst

private def mkBVMul (w : Nat) (x y : Expr) : Expr :=
  mkApp2 (mkBVMulFn w) x y

private def mkBVNatShlFn (w : Nat) : Expr :=
  let bvTy := mkBVTy w
  let natTy := mkConst ``Nat
  let inst := mkApp (mkConst ``BitVec.instHShiftLeftNat) (mkNatLit w)
  mkApp4 (mkConst ``HShiftLeft.hShiftLeft [Level.zero, Level.zero, Level.zero])
    bvTy natTy bvTy inst

private def mkBVBvShlFn (w ws : Nat) : Expr :=
  let bvTy := mkBVTy w
  let sTy := mkBVTy ws
  let inst := mkApp2 (mkConst ``BitVec.instHShiftLeft) (mkNatLit w) (mkNatLit ws)
  mkApp4 (mkConst ``HShiftLeft.hShiftLeft [Level.zero, Level.zero, Level.zero])
    bvTy sTy bvTy inst

private def mkBVRefl (bvTy a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) bvTy a

private def mkBVSymm (bvTy a b h : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) bvTy a b h

private def mkBVTrans (bvTy a b c h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) bvTy a b c h1 h2

private def chainBVEq (bvTy a b c : Expr) (h1? h2? : Option Expr) : Option Expr :=
  match h1?, h2? with
  | none, none => none
  | some h1, none => some h1
  | none, some h2 => some h2
  | some h1, some h2 => some (mkBVTrans bvTy a b c h1 h2)

private def combineBinBV (bvTy f a a' b b' : Expr) (ha? hb? : Option Expr) : Option Expr :=
  let bvFnTy := mkForall `_ .default bvTy bvTy
  match ha?, hb? with
  | none, none => none
  | some ha, none =>
    let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) bvTy bvFnTy a a' f ha
    let beta := Expr.lam `_ bvTy bvTy .default
    some <| mkApp6 (mkConst ``congrFun [Level.one, Level.one])
      bvTy beta (mkApp f a) (mkApp f a') hf b
  | none, some hb =>
    some <| mkApp6 (mkConst ``congrArg [Level.one, Level.one]) bvTy bvTy b b' (mkApp f a) hb
  | some ha, some hb =>
    let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) bvTy bvFnTy a a' f ha
    some <| mkApp8 (mkConst ``congr [Level.one, Level.one])
      bvTy bvTy (mkApp f a) (mkApp f a') b b' hf hb

private def isBVLitHead (w : Nat) (e : Expr) : Bool :=
  (e.isAppOfArity ``OfNat.ofNat 3 && bitVecWidth? (e.getArg! 0) == some w) ||
  (e.isAppOfArity ``BitVec.ofNat 2 &&
    ((e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit?) == some w) ||
  ((e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3) &&
    bitVecWidth? (e.getArg! 0) == some w)

private def isBVAddSub (w : Nat) (e : Expr) : Bool :=
  (e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6) &&
    bitVecWidth? (e.getArg! 0) == some w &&
    e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0

/-- Read-only lookup of `e`'s internalized key in the E-graph. Never mutates `egoal`. -/
private def findKey? (e : Expr) : Meta.Grind.GoalM (Option Expr) := do
  let k ← Meta.Grind.shareCommon e
  if ← Meta.Grind.alreadyInternalized k then return some k
  let k' ← Meta.Grind.shareCommon (← Meta.Grind.canon e)
  if ← Meta.Grind.alreadyInternalized k' then return some k'
  return none

/-- Read-only E-graph check whether `a` and `b` are already in the same equivalence class.
Never mutates `egoal`. -/
def egraphSameClass? (egoal : Meta.Grind.Goal) (a b : Expr) :
    GrindTacticM (Option Expr) := do
  let (res, _) ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run egoal do
    let some ka ← findKey? a | return none
    let some kb ← findKey? b | return none
    unless ← Meta.Grind.isEqv ka kb do return none
    return some (← Meta.Grind.mkEqProof ka kb)
  return res

/-- Read-only batched E-graph root lookup for `es`. Never mutates `egoal`. -/
def egraphRoots (egoal : Meta.Grind.Goal) (es : Array Expr) :
    GrindTacticM (Array (Option Expr)) := do
  if es.isEmpty then return #[]
  let (res, _) ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run egoal do
    es.mapM fun e => do
      let some k ← findKey? e | return none
      return some (← Meta.Grind.getRoot k)
  return res

/-- Read-only batched E-graph lookup: for each `e` in `es`, returns `some (root, siblings)` if `e`
is internalized, where `siblings` are up to `limit` address-like expressions (`HAdd`/`HSub`/
`BitVec.ofInt`/`BitVec.setWidth`) in `e`'s equivalence class. Never mutates `egoal`. -/
def egraphAddrClasses (egoal : Meta.Grind.Goal) (es : Array Expr) (limit : Nat := 16) :
    GrindTacticM (Array (Option (Expr × Array Expr))) := do
  if es.isEmpty then return #[]
  let (res, _) ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run egoal do
    es.mapM fun e => do
      let some k ← findKey? e | return none
      let root ← Meta.Grind.getRoot k
      let (sibs, _) ← Meta.Grind.foldEqc k ((#[], 0) : Array Expr × Nat) fun node (acc, n) => do
        if n ≥ limit then return (acc, n)
        let cand := node.self
        if cand == k || cand == e then return (acc, n + 1)
        if cand.isAppOfArity ``HAdd.hAdd 6 || cand.isAppOfArity ``HSub.hSub 6 ||
            cand.isAppOfArity ``BitVec.ofInt 2 || cand.isAppOfArity ``BitVec.setWidth 3 then
          return (acc.push cand, n + 1)
        return (acc, n + 1)
      return some (root, sibs)
  return res

/-- Read-only E-graph lookup of a simpler affine representative (a literal or `HAdd`/`HSub`)
in `e`'s equivalence class. Never mutates `egoal`. -/
private def egraphBVAlias? (egoal : Meta.Grind.Goal) (w : Nat) (e : Expr) :
    GrindTacticM (Option (Expr × Expr)) := do
  let (res, _) ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run egoal do
    let mut key ← Meta.Grind.shareCommon e
    unless ← Meta.Grind.alreadyInternalized key do
      key ← Meta.Grind.shareCommon (← Meta.Grind.canon e)
      unless ← Meta.Grind.alreadyInternalized key do
        return none
    let (lit?, addSub?) ← Meta.Grind.foldEqc key ((none, none) : Option Expr × Option Expr)
      fun node acc => do
        if acc.1.isSome then return acc
        let cand := node.self
        if cand == key || cand == e then return acc
        if isBVLitHead w cand then
          return (some cand, acc.2)
        if acc.2.isNone && isBVAddSub w cand then
          let a := cand.getArg! 4
          let b := cand.getArg! 5
          if a != key && a != e && b != key && b != e then
            return (acc.1, some cand)
        return acc
    let some alt := lit? <|> addSub? | return none
    let pf ← Meta.Grind.mkEqProof key alt
    return some (alt, pf)
  return res

/-- Canonical affine normal form of a `BitVec w` expression: either a pure constant
(`base? = none`, representing `BitVec.ofNat w off`) or `b + BitVec.ofNat w off` (`b` when
`off = 0`), with `off < 2 ^ w` and optional kernel proof `e = normExpr`. -/
private structure AffineNorm where
  base? : Option Expr
  off   : Nat
  pf?   : Option Expr

private def AffineNorm.normExpr (w : Nat) (n : AffineNorm) : Expr :=
  match n.base? with
  | none => mkBVOfNat w n.off
  | some b => if n.off == 0 then b else mkBVAdd w b (mkBVOfNat w n.off)

/-- Proof-producing affine normalizer for `BitVec w` expressions. Handles literals,
E-graph-known `BitVec.ofNat` / `Nat.cast` offsets, `HAdd` / `HSub` / `Neg`, and depth-bounded
read-only E-graph alias expansion. Never mutates `egoal`. -/
private partial def affineNorm (egoal : Meta.Grind.Goal) (w : Nat) (e : Expr) (fuel : Nat := 4)
    (visited : Array Expr := #[]) : GrindTacticM AffineNorm := do
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let wLit := mkNatLit w
  -- 1. `OfNat.ofNat (BitVec w) n inst`
  if e.isAppOfArity ``OfNat.ofNat 3 && bitVecWidth? (e.getArg! 0) == some w &&
      (e.getArg! 2).isAppOf ``BitVec.instOfNat then
    if let some n := (e.getArg! 1).nat? <|> (e.getArg! 1).rawNatLit? then
      let c := n % mod
      if n < mod then
        return { base? := none, off := n, pf? := none }
      else
        let pf := mkApp4 (mkConst ``FC.BV.ofNat_mod) wLit (mkNatLit n) (mkNatLit c)
          (mkNatRefl (mkNatLit c))
        return { base? := none, off := c, pf? := some pf }
  -- 2. `BitVec.ofNat w natExpr`
  if e.isAppOfArity ``BitVec.ofNat 2 &&
      ((e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit?) == some w then
    let nExpr := e.appArg!
    if let some (n, hn?) ← evalNatViaEGraph? egoal nExpr then
      let c := n % mod
      let h1? := hn?.map fun hn =>
        mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (mkConst ``Nat) bvTy
          nExpr (mkNatLit n) (mkApp (mkConst ``BitVec.ofNat) wLit) hn
      if n < mod then
        return { base? := none, off := n, pf? := h1? }
      else
        let h2 := mkApp4 (mkConst ``FC.BV.ofNat_mod) wLit (mkNatLit n) (mkNatLit c)
          (mkNatRefl (mkNatLit c))
        return { base? := none, off := c,
                 pf? := chainBVEq bvTy e (mkBVOfNat w n) (mkBVOfNat w c) h1? (some h2) }
  -- 3. `Nat.cast` / `NatCast.natCast` at `BitVec w`
  if (e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3) &&
      bitVecWidth? (e.getArg! 0) == some w then
    let nExpr := e.appArg!
    if let some (n, hn?) ← evalNatViaEGraph? egoal nExpr then
      let c := n % mod
      let castFn := e.appFn!
      let h1? := hn?.map fun hn =>
        mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (mkConst ``Nat) bvTy
          nExpr (mkNatLit n) castFn hn
      let h2 := mkApp4 (mkConst ``FC.BV.natCast_ofNat) wLit (mkNatLit n) (mkNatLit c)
        (mkNatRefl (mkNatLit c))
      return { base? := none, off := c,
               pf? := chainBVEq bvTy e (mkApp castFn (mkNatLit n)) (mkBVOfNat w c) h1? (some h2) }
  -- 3b. `BitVec.ofInt w (Int.ofBytes (Int.toBytes n (BitVec.toInt w x)))` with `w = 8 * n`
  if fuel > 0 && e.isAppOfArity ``BitVec.ofInt 2 &&
      ((e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit?) == some w then
    let arg := e.getArg! 1
    if arg.isAppOfArity ``Int.ofBytes 1 then
      let bs := arg.appArg!
      if bs.isAppOfArity ``Int.toBytes 2 then
        if let some n := (bs.getArg! 0).nat? <|> (bs.getArg! 0).rawNatLit? then
          if w == 8 * n then
            let vInt := bs.getArg! 1
            if vInt.isAppOfArity ``BitVec.toInt 2 &&
                ((vInt.getArg! 0).nat? <|> (vInt.getArg! 0).rawNatLit?) == some w then
              let x := vInt.getArg! 1
              let h := mkApp4 (mkConst ``BitVec.ofInt_ofBytes_toBytes)
                wLit (mkNatLit n) (mkNatRefl wLit) x
              let nx ← affineNorm egoal w x (fuel - 1) visited
              return { nx with pf? := chainBVEq bvTy e x (nx.normExpr w) (some h) nx.pf? }
  -- 3c. Identity `BitVec.{setWidth,zeroExtend,truncate} w x` when `x : BitVec w` (`w₁ = w₂ = w`)
  if fuel > 0 && (e.isAppOfArity ``BitVec.setWidth 3 ||
      e.isAppOfArity ``BitVec.zeroExtend 3 || e.isAppOfArity ``BitVec.truncate 3) then
    if ((e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit?) == some w &&
        ((e.getArg! 1).nat? <|> (e.getArg! 1).rawNatLit?) == some w then
      let x := e.getArg! 2
      let thm :=
        if e.isAppOfArity ``BitVec.setWidth 3 then ``FC.BV.setWidth_self
        else if e.isAppOfArity ``BitVec.zeroExtend 3 then ``FC.BV.zeroExtend_self
        else ``FC.BV.truncate_self
      let h := mkApp2 (mkConst thm) wLit x
      let nx ← affineNorm egoal w x (fuel - 1) visited
      return { nx with pf? := chainBVEq bvTy e x (nx.normExpr w) (some h) nx.pf? }
  -- 4. `Neg.neg` on a constant `BitVec w`
  if e.isAppOfArity ``Neg.neg 3 && bitVecWidth? (e.getArg! 0) == some w then
    let a := e.appArg!
    let na ← affineNorm egoal w a fuel visited
    if na.base?.isNone then
      let c := (mod - na.off) % mod
      let h1? := na.pf?.map fun ha =>
        mkApp6 (mkConst ``congrArg [Level.one, Level.one]) bvTy bvTy
          a (mkBVOfNat w na.off) e.appFn! ha
      let h2 := mkApp4 (mkConst ``FC.BV.neg_ofNat) wLit (mkNatLit na.off) (mkNatLit c)
        (mkNatRefl (mkNatLit c))
      return { base? := none, off := c,
               pf? := chainBVEq bvTy e (mkApp e.appFn! (mkBVOfNat w na.off))
                 (mkBVOfNat w c) h1? (some h2) }
  -- 5. `HAdd.hAdd` at `BitVec w`
  if e.isAppOfArity ``HAdd.hAdd 6 && bitVecWidth? (e.getArg! 0) == some w &&
      e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let f := e.appFn!.appFn!
    let na ← affineNorm egoal w a fuel visited
    let nb ← affineNorm egoal w b fuel visited
    let a' := na.normExpr w
    let b' := nb.normExpr w
    let hCongr? := combineBinBV bvTy f a a' b b' na.pf? nb.pf?
    let mid := mkApp2 f a' b'
    match na.base?, nb.base? with
    | none, none =>
      let c := (na.off + nb.off) % mod
      let hFold := mkApp5 (mkConst ``FC.BV.ofNat_add) wLit (mkNatLit na.off) (mkNatLit nb.off)
        (mkNatLit c) (mkNatRefl (mkNatLit c))
      return { base? := none, off := c,
               pf? := chainBVEq bvTy e mid (mkBVOfNat w c) hCongr? (some hFold) }
    | some x, none =>
      if nb.off == 0 then
        let hFold := mkApp2 (mkConst ``FC.BV.add_zero) wLit a'
        return { base? := some x, off := na.off,
                 pf? := chainBVEq bvTy e mid a' hCongr? (some hFold) }
      else if na.off == 0 then
        return { base? := some x, off := nb.off, pf? := hCongr? }
      else
        let c := (na.off + nb.off) % mod
        if c == 0 then
          let hFold := mkApp5 (mkConst ``FC.BV.add_add_ofNat_zero) wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
          return { base? := some x, off := 0,
                   pf? := chainBVEq bvTy e mid x hCongr? (some hFold) }
        else
          let hFold := mkApp6 (mkConst ``FC.BV.add_add_ofNat) wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
          return { base? := some x, off := c,
                   pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w c)) hCongr? (some hFold) }
    | none, some x =>
      if na.off == 0 then
        let hFold := mkApp2 (mkConst ``FC.BV.zero_add) wLit b'
        return { base? := some x, off := nb.off,
                 pf? := chainBVEq bvTy e mid b' hCongr? (some hFold) }
      else if nb.off == 0 then
        let hFold := mkApp3 (mkConst ``FC.BV.comm_add) wLit (mkNatLit na.off) x
        return { base? := some x, off := na.off,
                 pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w na.off))
                   hCongr? (some hFold) }
      else
        let c := (na.off + nb.off) % mod
        if c == 0 then
          let hFold := mkApp5 (mkConst ``FC.BV.ofNat_add_add_zero) wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
          return { base? := some x, off := 0,
                   pf? := chainBVEq bvTy e mid x hCongr? (some hFold) }
        else
          let hFold := mkApp6 (mkConst ``FC.BV.ofNat_add_add) wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
          return { base? := some x, off := c,
                   pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w c)) hCongr? (some hFold) }
    | some x1, some x2 =>
      if f == mkBVAddFn w && (na.pf?.isSome || nb.pf?.isSome || na.off != 0 || nb.off != 0) then
        let sumBase := mkBVAdd w x1 x2
        match na.off == 0, nb.off == 0 with
        | true, true =>
          return { base? := some sumBase, off := 0, pf? := hCongr? }
        | true, false =>
          let hFold := mkApp4 (mkConst ``FC.BV.add_right_add) wLit x1 x2 (mkNatLit nb.off)
          return { base? := some sumBase, off := nb.off,
                   pf? := chainBVEq bvTy e mid (mkBVAdd w sumBase (mkBVOfNat w nb.off))
                     hCongr? (some hFold) }
        | false, true =>
          let hFold := mkApp4 (mkConst ``FC.BV.add_left_add) wLit x1 (mkNatLit na.off) x2
          return { base? := some sumBase, off := na.off,
                   pf? := chainBVEq bvTy e mid (mkBVAdd w sumBase (mkBVOfNat w na.off))
                     hCongr? (some hFold) }
        | false, false =>
          let c := (na.off + nb.off) % mod
          if c == 0 then
            let hFold := mkApp6 (mkConst ``FC.BV.add_both_add_zero) wLit x1 x2
              (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
            return { base? := some sumBase, off := 0,
                     pf? := chainBVEq bvTy e mid sumBase hCongr? (some hFold) }
          else
            let hFold := mkApp7 (mkConst ``FC.BV.add_both_add) wLit x1 x2
              (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
            return { base? := some sumBase, off := c,
                     pf? := chainBVEq bvTy e mid (mkBVAdd w sumBase (mkBVOfNat w c))
                       hCongr? (some hFold) }
  -- 6. `HSub.hSub` at `BitVec w`
  if e.isAppOfArity ``HSub.hSub 6 && bitVecWidth? (e.getArg! 0) == some w &&
      e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let f := e.appFn!.appFn!
    let na ← affineNorm egoal w a fuel visited
    let nb ← affineNorm egoal w b fuel visited
    let a' := na.normExpr w
    let b' := nb.normExpr w
    let hCongr? := combineBinBV bvTy f a a' b b' na.pf? nb.pf?
    let mid := mkApp2 f a' b'
    match na.base?, nb.base? with
    | none, none =>
      let c := (na.off + (mod - nb.off)) % mod
      let hFold := mkApp5 (mkConst ``FC.BV.ofNat_sub) wLit (mkNatLit na.off) (mkNatLit nb.off)
        (mkNatLit c) (mkNatRefl (mkNatLit c))
      return { base? := none, off := c,
               pf? := chainBVEq bvTy e mid (mkBVOfNat w c) hCongr? (some hFold) }
    | some x, none =>
      if nb.off == 0 then
        let hFold := mkApp2 (mkConst ``FC.BV.sub_zero) wLit a'
        return { base? := some x, off := na.off,
                 pf? := chainBVEq bvTy e mid a' hCongr? (some hFold) }
      else if na.off == 0 then
        let c := (mod - nb.off) % mod
        let hFold := mkApp5 (mkConst ``FC.BV.sub_ofNat) wLit x (mkNatLit nb.off)
          (mkNatLit c) (mkNatRefl (mkNatLit c))
        return { base? := some x, off := c,
                 pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w c)) hCongr? (some hFold) }
      else
        let c := (na.off + (mod - nb.off)) % mod
        if c == 0 then
          let hFold := mkApp5 (mkConst ``FC.BV.add_sub_ofNat_zero) wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
          return { base? := some x, off := 0,
                   pf? := chainBVEq bvTy e mid x hCongr? (some hFold) }
        else
          let hFold := mkApp6 (mkConst ``FC.BV.add_sub_ofNat) wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
          return { base? := some x, off := c,
                   pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w c)) hCongr? (some hFold) }
    | _, some _ => pure ()
  -- 6b. `HMul.hMul` at `BitVec w` with at least one constant operand
  if e.isAppOfArity ``HMul.hMul 6 && bitVecWidth? (e.getArg! 0) == some w &&
      e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let f := e.appFn!.appFn!
    if f == mkBVMulFn w then
      let na ← affineNorm egoal w a fuel visited
      let nb ← affineNorm egoal w b fuel visited
      let a' := na.normExpr w
      let b' := nb.normExpr w
      let hCongr? := combineBinBV bvTy f a a' b b' na.pf? nb.pf?
      let mid := mkApp2 f a' b'
      match na.base?, nb.base? with
      | none, none =>
        let c := (na.off * nb.off) % mod
        let hFold := mkApp5 (mkConst ``FC.BV.ofNat_mul) wLit (mkNatLit na.off) (mkNatLit nb.off)
          (mkNatLit c) (mkNatRefl (mkNatLit c))
        return { base? := none, off := c,
                 pf? := chainBVEq bvTy e mid (mkBVOfNat w c) hCongr? (some hFold) }
      | some x, none =>
        if nb.off == 0 then
          let hFold := mkApp2 (mkConst ``FC.BV.mul_zero_right) wLit a'
          return { base? := none, off := 0,
                   pf? := chainBVEq bvTy e mid (mkBVOfNat w 0) hCongr? (some hFold) }
        else if nb.off == 1 then
          let hFold := mkApp2 (mkConst ``FC.BV.mul_one_right) wLit a'
          return { base? := some x, off := na.off,
                   pf? := chainBVEq bvTy e mid a' hCongr? (some hFold) }
        else
          let scaled := mkBVMul w x (mkBVOfNat w nb.off)
          if na.off == 0 then
            return { base? := some scaled, off := 0, pf? := hCongr? }
          else
            let c := (na.off * nb.off) % mod
            if c == 0 then
              let hFold := mkApp5 (mkConst ``FC.BV.add_mul_ofNat_zero) wLit x
                (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
              return { base? := some scaled, off := 0,
                       pf? := chainBVEq bvTy e mid scaled hCongr? (some hFold) }
            else
              let hFold := mkApp6 (mkConst ``FC.BV.add_mul_ofNat) wLit x
                (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
              return { base? := some scaled, off := c,
                       pf? := chainBVEq bvTy e mid (mkBVAdd w scaled (mkBVOfNat w c))
                         hCongr? (some hFold) }
      | none, some x =>
        if na.off == 0 then
          let hFold := mkApp2 (mkConst ``FC.BV.mul_zero_left) wLit b'
          return { base? := none, off := 0,
                   pf? := chainBVEq bvTy e mid (mkBVOfNat w 0) hCongr? (some hFold) }
        else if na.off == 1 then
          let hFold := mkApp2 (mkConst ``FC.BV.mul_one_left) wLit b'
          return { base? := some x, off := nb.off,
                   pf? := chainBVEq bvTy e mid b' hCongr? (some hFold) }
        else
          let scaled := mkBVMul w x (mkBVOfNat w na.off)
          if nb.off == 0 then
            let hFold := mkApp3 (mkConst ``FC.BV.comm_mul) wLit (mkNatLit na.off) x
            return { base? := some scaled, off := 0,
                     pf? := chainBVEq bvTy e mid scaled hCongr? (some hFold) }
          else
            let c := (nb.off * na.off) % mod
            if c == 0 then
              let hFold := mkApp5 (mkConst ``FC.BV.ofNat_mul_add_zero) wLit x
                (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
              return { base? := some scaled, off := 0,
                       pf? := chainBVEq bvTy e mid scaled hCongr? (some hFold) }
            else
              let hFold := mkApp6 (mkConst ``FC.BV.ofNat_mul_add) wLit x
                (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
              return { base? := some scaled, off := c,
                       pf? := chainBVEq bvTy e mid (mkBVAdd w scaled (mkBVOfNat w c))
                         hCongr? (some hFold) }
      | some _, some _ => pure ()
  -- 6c. `HShiftLeft.hShiftLeft` at `BitVec w` by a constant shift `< w`
  if fuel > 0 && e.isAppOfArity ``HShiftLeft.hShiftLeft 6 &&
      bitVecWidth? (e.getArg! 0) == some w && e.getArg! 2 == e.getArg! 0 then
    let a := e.getArg! 4
    let sArg := e.getArg! 5
    let sTy := e.getArg! 1
    let f := e.appFn!.appFn!
    if sTy.isConstOf ``Nat && f == mkBVNatShlFn w then
      if let some (sVal, hs?) ← evalNatViaEGraph? egoal sArg then
        if sVal < w then
          let p := (2 ^ sVal) % mod
          let shlLit := mkApp2 f a (mkNatLit sVal)
          let hSh? := hs?.map fun hs =>
            mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (mkConst ``Nat) bvTy
              sArg (mkNatLit sVal) (mkApp f a) hs
          let mulExpr := mkBVMul w a (mkBVOfNat w p)
          let hToMul := mkApp5 (mkConst ``FC.BV.shl_nat_eq_mul_pow2) wLit a
            (mkNatLit sVal) (mkNatLit p) (mkNatRefl (mkNatLit p))
          let hStep := chainBVEq bvTy e shlLit mulExpr hSh? (some hToMul)
          let nMul ← affineNorm egoal w mulExpr (fuel - 1) visited
          return { nMul with pf? := chainBVEq bvTy e mulExpr (nMul.normExpr w) hStep nMul.pf? }
    else if let some ws := bitVecWidth? sTy then
      if f == mkBVBvShlFn w ws then
        let ns ← affineNorm egoal ws sArg (fuel - 1) visited
        if ns.base?.isNone && ns.off < w then
          let sVal := ns.off
          let p := (2 ^ sVal) % mod
          let sBvLit := mkBVOfNat ws sVal
          let shlBvLit := mkApp2 f a sBvLit
          let hShBv? := ns.pf?.map fun hs =>
            mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (mkBVTy ws) bvTy
              sArg sBvLit (mkApp f a) hs
          let shlNat := mkApp2 (mkBVNatShlFn w) a (mkNatLit sVal)
          let hBvToNat := mkApp5 (mkConst ``FC.BV.shl_bv_eq_shl_nat) wLit (mkNatLit ws) a
            (mkNatLit sVal) (mkBoolRefl ``Bool.true)
          let mulExpr := mkBVMul w a (mkBVOfNat w p)
          let hToMul := mkApp5 (mkConst ``FC.BV.shl_nat_eq_mul_pow2) wLit a
            (mkNatLit sVal) (mkNatLit p) (mkNatRefl (mkNatLit p))
          let h1 := chainBVEq bvTy e shlBvLit shlNat hShBv? (some hBvToNat)
          let hStep := chainBVEq bvTy e shlNat mulExpr h1 (some hToMul)
          let nMul ← affineNorm egoal w mulExpr (fuel - 1) visited
          return { nMul with pf? := chainBVEq bvTy e mulExpr (nMul.normExpr w) hStep nMul.pf? }
  -- 7. Read-only E-graph alias expansion (depth-bounded, cycle-free)
  if fuel > 0 && !visited.contains e then
    if let some (alt, hEq) ← egraphBVAlias? egoal w e then
      let nAlt ← affineNorm egoal w alt (fuel - 1) (visited.push e)
      if nAlt.base? != some e then
        return { nAlt with pf? := chainBVEq bvTy e alt (nAlt.normExpr w) (some hEq) nAlt.pf? }
  return { base? := some e, off := 0, pf? := none }

/-- Build a proof of `¬(a = b)` from `hA? : a = a'`, `hB? : b = b'`, and `hNe : a' ≠ b'`. -/
private def mkBVNegProof (bvTy a b a' b' : Expr) (hA? hB? : Option Expr) (hNe : Expr) : Expr :=
  let eqAB := mkApp3 (mkConst ``Eq [Level.one]) bvTy a b
  let step1 := match hA? with
    | none => mkBVar 0
    | some hA => mkBVTrans bvTy a' a b (mkBVSymm bvTy a a' hA) (mkBVar 0)
  let step2 := match hB? with
    | none => step1
    | some hB => mkBVTrans bvTy a' b b' step1 hB
  Expr.lam `h eqAB (mkApp hNe step2) .default

/-- Decide exact affine `BitVec w` equality `a = b` without invoking `Meta.Grind.solve` or mutating
`egoal`. Returns `some (true, pf)` with `pf : a = b`, `some (false, npf)` with `npf : ¬(a = b)`,
or `none` if undecided. -/
def fastBitVecEq? (egoal : Meta.Grind.Goal) (w : Nat) (a b : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  unless w > 0 && w ≤ 128 do return none
  let na ← affineNorm egoal w a
  let nb ← affineNorm egoal w b
  let bvTy := mkBVTy w
  let wLit := mkNatLit w
  let a' := na.normExpr w
  let b' := nb.normExpr w
  match na.base?, nb.base? with
  | none, none =>
    if na.off == nb.off then
      let h? := chainBVEq bvTy a a' b na.pf? (nb.pf?.map (mkBVSymm bvTy b b' ·))
      return some (true, h?.getD (mkBVRefl bvTy a))
    else
      let hNe := mkApp6 (mkConst ``FC.BV.ofNat_ne) wLit (mkNatLit na.off) (mkNatLit nb.off)
        (mkBoolRefl ``Bool.true) (mkBoolRefl ``Bool.true) (mkBoolRefl ``Bool.false)
      return some (false, mkBVNegProof bvTy a b a' b' na.pf? nb.pf? hNe)
  | some baseA, some baseB =>
    let baseEq? : Option (Option Expr) ←
      if baseA == baseB then pure (some none)
      else pure ((← egraphSameClass? egoal baseA baseB).map some)
    let some hBase? := baseEq? | return none
    if na.off == nb.off then
      let hMid? : Option Expr := match hBase? with
        | none => none
        | some hBase =>
          if na.off == 0 then some hBase
          else
            let cLit := mkBVOfNat w na.off
            combineBinBV bvTy (mkBVAddFn w) baseA baseB cLit cLit (some hBase) none
      let h1? := chainBVEq bvTy a a' b' na.pf? hMid?
      let h2? := chainBVEq bvTy a b' b h1? (nb.pf?.map (mkBVSymm bvTy b b' ·))
      return some (true, h2?.getD (mkBVRefl bvTy a))
    else
      let a'' := if na.off == 0 then baseB else mkBVAdd w baseB (mkBVOfNat w na.off)
      let hBaseLift? : Option Expr := match hBase? with
        | none => none
        | some hBase =>
          if na.off == 0 then some hBase
          else
            let cLit := mkBVOfNat w na.off
            combineBinBV bvTy (mkBVAddFn w) baseA baseB cLit cLit (some hBase) none
      let hToA''? := chainBVEq bvTy a a' a'' na.pf? hBaseLift?
      let hNe :=
        if na.off == 0 then
          mkApp5 (mkConst ``FC.BV.self_ne_add_ofNat) wLit baseB (mkNatLit nb.off)
            (mkBoolRefl ``Bool.true) (mkBoolRefl ``Bool.false)
        else if nb.off == 0 then
          mkApp5 (mkConst ``FC.BV.add_ofNat_ne_self) wLit baseB (mkNatLit na.off)
            (mkBoolRefl ``Bool.true) (mkBoolRefl ``Bool.false)
        else
          mkApp7 (mkConst ``FC.BV.add_ofNat_ne) wLit baseB (mkNatLit na.off) (mkNatLit nb.off)
            (mkBoolRefl ``Bool.true) (mkBoolRefl ``Bool.true) (mkBoolRefl ``Bool.false)
      return some (false, mkBVNegProof bvTy a b a'' b' hToA''? nb.pf? hNe)
  | _, _ => return none

/-- Fast E-graph, ground `Nat`, and affine `BitVec` decision procedure: returns `some (true, pf)`
with `pf : prop`, `some (false, npf)` with `npf : ¬prop`, or `none` if undecided. Never mutates
`egoal` or invokes `Meta.Grind.solve`. -/
partial def fastProp? (egoal : Meta.Grind.Goal) (prop : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  if let some r ← egraphProp? egoal prop then
    return some r
  if prop.isAppOfArity ``Not 1 then
    let p := prop.appArg!
    match ← fastProp? egoal p with
    | some (false, npf) => return some (true, npf)
    | some (true, pf) =>
      return some (false, Expr.lam `h (mkNot p) (mkApp (mkBVar 0) pf) .default)
    | none => return none
  if let some (α, a, b) := prop.eq? then
    if α.isConstOf ``Nat then
      let some (na, ha?) ← evalNatViaEGraph? egoal a | return none
      let some (nb, hb?) ← evalNatViaEGraph? egoal b | return none
      let rel := prop.appFn!.appFn!
      let la := mkNatLit na
      let lb := mkNatLit nb
      if na == nb then
        return some (true, transportNatRel rel a b na nb ha? hb? (mkNatRefl la) false)
      else
        let litPf := mkApp3 (mkConst ``Nat.ne_of_beq_eq_false) la lb (mkBoolRefl ``Bool.false)
        return some (false, transportNatRel rel a b na nb ha? hb? litPf true)
    if let some w := bitVecWidth? α then
      return ← fastBitVecEq? egoal w a b
  if prop.isAppOfArity ``Ne 3 then
    let α := prop.appFn!.appFn!.appArg!
    let a := prop.appFn!.appArg!
    let b := prop.appArg!
    if α.isConstOf ``Nat then
      let some (na, ha?) ← evalNatViaEGraph? egoal a | return none
      let some (nb, hb?) ← evalNatViaEGraph? egoal b | return none
      let rel := prop.appFn!.appFn!
      let la := mkNatLit na
      let lb := mkNatLit nb
      if na != nb then
        let litPf := mkApp3 (mkConst ``Nat.ne_of_beq_eq_false) la lb (mkBoolRefl ``Bool.false)
        return some (true, transportNatRel rel a b na nb ha? hb? litPf false)
      else
        let litPf := Expr.lam `h (mkApp2 rel la lb) (mkApp (mkBVar 0) (mkNatRefl la)) .default
        return some (false, transportNatRel rel a b na nb ha? hb? litPf true)
    if let some w := bitVecWidth? α then
      if let some (ok, pf) ← fastBitVecEq? egoal w a b then
        if !ok then
          return some (true, pf)
        else
          return some (false, Expr.lam `h prop (mkApp (mkBVar 0) pf) .default)
  if prop.isAppOfArity ``LE.le 4 then
    let α := prop.appFn!.appFn!.appFn!.appArg!
    if α.isConstOf ``Nat then
      let a := prop.appFn!.appArg!
      let b := prop.appArg!
      let some (na, ha?) ← evalNatViaEGraph? egoal a | return none
      let some (nb, hb?) ← evalNatViaEGraph? egoal b | return none
      let rel := prop.appFn!.appFn!
      let la := mkNatLit na
      let lb := mkNatLit nb
      if na ≤ nb then
        let litPf := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) la lb (mkBoolRefl ``Bool.true)
        return some (true, transportNatRel rel a b na nb ha? hb? litPf false)
      else
        let hgt := mkApp3 (mkConst ``Nat.le_of_ble_eq_true)
          (mkNatLit (nb + 1)) la (mkBoolRefl ``Bool.true)
        let litPf := mkApp3 (mkConst ``Nat.not_le_of_gt) la lb hgt
        return some (false, transportNatRel rel a b na nb ha? hb? litPf true)
  if prop.isAppOfArity ``LT.lt 4 then
    let α := prop.appFn!.appFn!.appFn!.appArg!
    if α.isConstOf ``Nat then
      let a := prop.appFn!.appArg!
      let b := prop.appArg!
      let some (na, ha?) ← evalNatViaEGraph? egoal a | return none
      let some (nb, hb?) ← evalNatViaEGraph? egoal b | return none
      let rel := prop.appFn!.appFn!
      let la := mkNatLit na
      let lb := mkNatLit nb
      if na < nb then
        let litPf := mkApp3 (mkConst ``Nat.le_of_ble_eq_true)
          (mkNatLit (na + 1)) lb (mkBoolRefl ``Bool.true)
        return some (true, transportNatRel rel a b na nb ha? hb? litPf false)
      else
        let hge := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) lb la (mkBoolRefl ``Bool.true)
        let litPf := mkApp3 (mkConst ``Nat.not_lt_of_ge) lb la hge
        return some (false, transportNatRel rel a b na nb ha? hb? litPf true)
  return none

end FC.FastProp

end
