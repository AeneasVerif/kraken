/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.Join
public import LeanQbe.T.Logic.FrameCalc.HeadRules
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.Join
meta import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# Balanced `.ult`-Bisected Switch Dispatch (`C0Switch` / `c0_switch_dispatch`)

Sound kernel lemmas and `O(K)` MetaM tactic `c0_switch_dispatch` for C0 `switch` lowering
(`LowerSwitch.lean`, including OPT-12 balanced `.ult` bisection trees, dense zero-based and
shifted `.sub` dispatch with range guard, sparse `.ult` + leaf `.cmp .eq` dispatch, and
linear `.eq` fallback ladders).

* Tracks tight unsigned interval bounds `[lo, hi)` down `.ult` bisections with zero E-graph
  cloning and zero per-node `grind`/`omega` searches.
* Automatically infers per-arm preconditions `P_i` (`x = k`, disjunction `x = k₁ ∨ ...`,
  range guard `m ≤ (x - kLo).toNat`, or `∀ k ∈ keys, x ≠ k` proved in `O(1)` per leaf via
  `sortedKeys_ne_of_chain`) and discharges the `wp_join_multi` entry tree, leaving clean per-arm
  subgoals with `Blocks.get` reduced and case hypotheses destructed.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.C0Switch

open LeanQbe.T

/-! ## 1. Pure BitVec, Interval, and Sorted-Key Lemmas -/

theorem bv_eq_of_nat_interval {n idx : Nat} {x : BitVec n}
    (hltPow : idx < 2 ^ n) (hlo : idx ≤ x.toNat) (hhi : x.toNat < idx + 1) :
    x = BitVec.ofNat n idx := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltPow]
  omega

theorem bv_sub_eq_of_nat_interval {n kLo idx : Nat} {x : BitVec n}
    (hltPow : idx < 2 ^ n)
    (hlo : idx ≤ (x - BitVec.ofNat n kLo).toNat)
    (hhi : (x - BitVec.ofNat n kLo).toNat < idx + 1) :
    x = BitVec.ofNat n (kLo + idx) := by
  have hsub : x - BitVec.ofNat n kLo = BitVec.ofNat n idx :=
    bv_eq_of_nat_interval hltPow hlo hhi
  have hadd : (x - BitVec.ofNat n kLo) + BitVec.ofNat n kLo = x := BitVec.sub_add_cancel _ _
  rw [← hadd, hsub, ← BitVec.ofNat_add, Nat.add_comm idx kLo]

theorem bv_ne_of_sub_le {n kLo m idx : Nat} {x : BitVec n}
    (hm : m ≤ 2 ^ n) (hidx : idx < m) (hdef : m ≤ (x - BitVec.ofNat n kLo).toNat) :
    x ≠ BitVec.ofNat n (kLo + idx) := by
  intro heq
  subst heq
  have h1 : BitVec.ofNat n (kLo + idx) - BitVec.ofNat n kLo = BitVec.ofNat n idx := by
    rw [Nat.add_comm kLo idx, BitVec.ofNat_add, BitVec.add_sub_cancel]
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hidx hm)] at hdef
  omega

@[expose] def keysSortedBool {n : Nat} : List (BitVec n) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.toNat < b.toNat) && keysSortedBool (b :: rest)

private theorem keysSorted_lt_at {n : Nat} :
    ∀ (keys : List (BitVec n)),
      keysSortedBool keys = true →
      ∀ (i j : Nat) (hi : i < keys.length) (hj : j < keys.length),
        i < j → (keys[i]'hi).toNat < (keys[j]'hj).toNat
  | [], _, _, _, hi, _, _ => nomatch hi
  | [_], _, i, j, hi, hj, hij => by simp at hi hj; omega
  | a :: b :: rest, hch, i, j, hi, hj, hij => by
    simp only [keysSortedBool, Bool.and_eq_true, decide_eq_true_eq] at hch
    rcases hch with ⟨hab, htail⟩
    have ih := keysSorted_lt_at (b :: rest) htail
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < (b :: rest).length := by simpa using hj
        rcases Nat.eq_zero_or_pos j' with rfl | hjPos
        · simpa using hab
        · exact Nat.lt_trans hab (ih 0 j' (by simp) hj' hjPos)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < (b :: rest).length := by simpa using hi
        have hj' : j' < (b :: rest).length := by simpa using hj
        exact ih i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij)

theorem sortedKeys_ne_of_sorted {n : Nat} (keys : List (BitVec n))
    (hchain : keysSortedBool keys = true)
    (idx : Nat) (hidx : idx < keys.length) (x : BitVec n)
    (hlo : 0 < idx → (keys[idx]'hidx).toNat ≤ x.toNat)
    (hhi : ∀ h : idx + 1 < keys.length, x.toNat < (keys[idx + 1]'h).toNat)
    (hne : x ≠ keys[idx]'hidx) :
    ∀ k ∈ keys, x ≠ k := by
  intro k hk heq
  rw [List.mem_iff_getElem] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  rcases Nat.lt_trichotomy j idx with hlt | rfl | hgt
  · have hltVal := keysSorted_lt_at keys hchain j idx hj hidx hlt
    have hidxPos : 0 < idx := Nat.lt_of_le_of_lt (Nat.zero_le j) hlt
    have hkx : (keys[j]'hj).toNat < x.toNat := Nat.lt_of_lt_of_le hltVal (hlo hidxPos)
    rw [← heq] at hkx
    omega
  · exact hne heq
  · have hidxSucc : idx + 1 < keys.length := Nat.lt_of_le_of_lt hgt hj
    have hhiVal : x.toNat < (keys[idx + 1]'hidxSucc).toNat := hhi hidxSucc
    rcases Nat.eq_or_lt_of_le hgt with heqj | hgtSucc
    · subst heqj
      rw [← heq] at hhiVal
      omega
    · have hltVal := keysSorted_lt_at keys hchain (idx + 1) j hidxSucc hj hgtSucc
      rw [← heq] at hltVal
      omega

theorem hlo_zero_trivial {n : Nat} {keys : List (BitVec n)} {hidx : 0 < keys.length}
    {x : BitVec n} : 0 < 0 → (keys[0]'hidx).toNat ≤ x.toNat :=
  fun h => absurd h (Nat.lt_irrefl 0)

theorem hhi_end_trivial {n : Nat} {keys : List (BitVec n)} {idx : Nat} {x : BitVec n}
    (hnot : ¬ (idx + 1 < keys.length)) :
    ∀ h : idx + 1 < keys.length, x.toNat < (keys[idx + 1]'h).toNat :=
  fun h => absurd h hnot

theorem forall_mem_cons_ne {α : Type _} (x a : α) (xs : List α)
    (ha : x ≠ a) (hxs : ∀ k ∈ xs, x ≠ k) : ∀ k ∈ a :: xs, x ≠ k := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hmem
  · exact ha
  · exact hxs k hmem

theorem forall_mem_nil_ne {α : Type _} (x : α) : ∀ k ∈ ([] : List α), x ≠ k :=
  fun _ h => nomatch h

/-! ## 2. Head WP Lemmas for Switch Trees & `wp_join_multi` -/

section WpLemmas

variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

theorem wp_switch_sub {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb)
    (h : wp Γ Q X (k (va - vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (a, b, ())) k) m := by
  subst ha hb
  simpa only [wp_let_sub_eq, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2] using h

theorem wp_jnz_of_true {c : Arg Val .bool} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.val = true) (ht : wp Γ Q X e₁ m) : wp Γ Q X (.jnz c e₁ e₂) m :=
  ⟨fun _ => ht, fun h => False.elim (Bool.false_ne_true (hc ▸ h).symm)⟩

theorem wp_jnz_of_false {c : Arg Val .bool} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.val = false) (hf : wp Γ Q X e₂ m) : wp Γ Q X (.jnz c e₁ e₂) m :=
  ⟨fun h => False.elim (Bool.false_ne_true (hc ▸ h)), fun _ => hf⟩

theorem wp_switch_ult_split {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {vbNat : Nat}
    (ha : a.val = va) (hb : b.val = BitVec.ofNat n vbNat) (hbound : vbNat < 2 ^ n)
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (ht : va.toNat < vbNat → wp Γ Q X (k (true, ())) m)
    (hf : vbNat ≤ va.toNat → wp Γ Q X (k (false, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) k) m := by
  rw [wp_let_cmp_eq, ha, hb]
  simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, cast_eq, liftCmp, evalBits_ult_eq]
  have hvb : (BitVec.ofNat n vbNat).toNat = vbNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
  by_cases hlt : va.toNat < vbNat
  · have hult : va.ult (BitVec.ofNat n vbNat) = true := by simp [BitVec.ult, hvb, hlt]
    rw [hult]
    exact ht hlt
  · have hle : vbNat ≤ va.toNat := Nat.le_of_not_lt hlt
    have hult : va.ult (BitVec.ofNat n vbNat) = false := by simp [BitVec.ult, hvb, hlt]
    rw [hult]
    exact hf hle

theorem wp_switch_ult_true {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {vbNat : Nat}
    (ha : a.val = va) (hb : b.val = BitVec.ofNat n vbNat) (hbound : vbNat < 2 ^ n)
    (hlt : va.toNat < vbNat) {k : Tup Val [.bool] → Expr Val Cont rs}
    (ht : wp Γ Q X (k (true, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) k) m :=
  wp_switch_ult_split ha hb hbound (fun _ => ht) (fun hle => absurd hlt (Nat.not_lt_of_ge hle))

theorem wp_switch_ult_false {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {vbNat : Nat}
    (ha : a.val = va) (hb : b.val = BitVec.ofNat n vbNat) (hbound : vbNat < 2 ^ n)
    (hle : vbNat ≤ va.toNat) {k : Tup Val [.bool] → Expr Val Cont rs}
    (hf : wp Γ Q X (k (false, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) k) m :=
  wp_switch_ult_split ha hb hbound (fun hlt => absurd hlt (Nat.not_lt_of_ge hle)) (fun _ => hf)

theorem wp_switch_eq_split {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    (ha : a.val = va) (hb : b.val = vb) {k : Tup Val [.bool] → Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X (k (true, ())) m)
    (hf : va ≠ vb → wp Γ Q X (k (false, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) k) m := by
  rw [wp_let_cmp_eq, ha, hb]
  simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, cast_eq, liftCmp, evalBits_eq_beq]
  by_cases heq : va = vb
  · rw [beq_iff_eq.mpr heq]; exact ht heq
  · rw [beq_false_of_ne heq]; exact hf heq

theorem wp_jump_of_spec {ts : List Ty} {L : Cont ts} {P : Cont ts}
    {args : Tup (Arg Val) ts}
    (hJ : ∀ xs ml, P xs ml → L xs ml) (hp : P (vals args) m) :
    wp Γ Q X (.jump L args) m :=
  hJ (vals args) m hp

theorem member_here_elim {ts : List Ty} {sig : List (List Ty)}
    (P0 : Cont ts) (Ps : Tup Cont sig)
    (b0 : Tup Val ts → Expr Val Cont rs) (bs : Blocks Val Cont rs sig)
    (h0 : ∀ xs ml, P0 xs ml → wp Γ Q X (b0 xs) ml)
    (hRest : ∀ {ts'} (j : Member ts' sig) xs ml, Tup.get Ps j xs ml →
      wp Γ Q X (Blocks.get bs j xs) ml) :
    ∀ {ts'} (i : Member ts' (ts :: sig)) xs ml,
      Tup.get (f := Cont) (as := ts :: sig) (P0, Ps) i xs ml →
      wp Γ Q X ((Blocks.cons b0 bs).get i xs) ml
  | _, .here, xs, ml, hs => h0 xs ml hs
  | _, .there j, xs, ml, hs => hRest j xs ml hs

theorem member_nil_elim :
    ∀ {ts'} (i : Member ts' []) (xs : Tup Val ts') (ml : Mem 64),
      Tup.get (f := Cont) (as := []) () i xs ml → wp Γ Q X (Blocks.nil.get i xs) ml
  | _, i, _, _, _ => nomatch i

end WpLemmas

end LeanQbe.T.C0Switch

/-! ## 3. `O(K)` Balanced Switch Dispatch Tactic (`c0_switch_dispatch`) -/

public meta section

namespace C0SwitchMeta

open Lean Meta Elab Tactic

private def mkMem64Ty : Lean.Expr := mkApp (mkConst ``Mem) (mkNatLit 64)

private def evalNat? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some k := e.rawNatLit? <|> e.nat? then return some k
  let w := (← whnf e).consumeMData
  return w.rawNatLit? <|> w.nat?

/-- Extract `(bitWidth, valMod)` from `BitVec.ofNat n k`, `(k : BitVec n)`, or `-(k : BitVec n)`. -/
private partial def bvImmNat? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.ofNat 2 then
    let some n ← evalNat? (e.getArg! 0) | return none
    let some k ← evalNat? (e.getArg! 1) | return none
    return some (n, k % (2 ^ n))
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty ← whnf (e.getArg! 0)
    if ty.isAppOfArity ``BitVec 1 then
      let some n ← evalNat? ty.appArg! | return none
      let some k ← evalNat? (e.getArg! 1) | return none
      return some (n, k % (2 ^ n))
  if e.isAppOfArity ``Neg.neg 3 then
    if let some (n, k) ← bvImmNat? (e.getArg! 2) then
      let m := 2 ^ n
      return some (n, (m - (k % m)) % m)
  return none

/-- Unwrap `Prod.fst (a, b)` / `(a, b).1` to `a` when applied to a literal pair. -/
private def reducePairFst (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Prod.fst 3 then
    let p := (e.getArg! 2).consumeMData
    if p.isAppOfArity ``Prod.mk 4 then (p.getArg! 2).consumeMData else e
  else if let .proj ``Prod 0 s := e then
    let p := s.consumeMData
    if p.isAppOfArity ``Prod.mk 4 then (p.getArg! 2).consumeMData else e
  else e

/-- Unwrap `Arg.val` on `.var` / `.imm`, returning `(valExpr, rflEq)`. -/
private def unwrapArgVal (argTy argExpr : Expr) : MetaM (Expr × Expr) := do
  let e := argExpr.consumeMData
  if e.isAppOfArity ``LeanQbe.T.Arg.var 3 || e.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
    let v := reducePairFst e.appArg!
    return (v, mkApp2 (mkConst ``Eq.refl [.one]) argTy v)
  let lhs ← mkAppM ``LeanQbe.T.Arg.val #[argExpr]
  return (lhs, mkApp2 (mkConst ``Eq.refl [.one]) argTy lhs)

private partial def countSnd (jsId : FVarId) (e : Expr) (acc : Nat) : Option Nat :=
  let e := e.consumeMData
  if e.isFVarOf jsId then some acc
  else if e.isAppOfArity ``Prod.snd 3 then
    countSnd jsId (e.getArg! 2) (acc + 1)
  else if let .proj ``Prod 1 s := e then
    countSnd jsId s (acc + 1)
  else none

/-- Recover internal block index `idx` from `Js.2...2.1` when anchored at `jsId`. -/
private def targetBlockIdx? (jsId : FVarId) (jExpr : Expr) : Option Nat :=
  let e := jExpr.consumeMData
  if e.isAppOfArity ``Prod.fst 3 then
    countSnd jsId (e.getArg! 2) 0
  else if let .proj ``Prod 0 s := e then
    countSnd jsId s 0
  else none

/-- Extract bitwidth expression `n` from `Ty.bits n` or `i8`/`i16`/`i32`/`i64`. -/
private def bitsWidthExpr? (t : Expr) : Option Expr :=
  let t := t.consumeMData
  if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then some t.appArg!
  else if t.isConstOf ``LeanQbe.T.i8 then some (mkNatLit 8)
  else if t.isConstOf ``LeanQbe.T.i16 then some (mkNatLit 16)
  else if t.isConstOf ``LeanQbe.T.i32 then some (mkNatLit 32)
  else if t.isConstOf ``LeanQbe.T.i64 then some (mkNatLit 64)
  else none

private def matchLetCmp? (e : Expr) : Option (Name × Expr × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
    let op := (e.getArg! 4).consumeMData
    let k := e.getArg! 5
    if op.isAppOfArity ``LeanQbe.T.Op.mk 5 then
      let code := (op.getArg! 3).consumeMData
      let args := (op.getArg! 4).consumeMData
      if code.isAppOfArity ``LeanQbe.T.OpCode.cmp 4 then
        let o := (code.getArg! 0).consumeMData
        if let some nE := bitsWidthExpr? (code.getArg! 1) then
          if args.isAppOfArity ``Prod.mk 4 then
            let a := args.getArg! 2
            let tail := (args.getArg! 3).consumeMData
            if tail.isAppOfArity ``Prod.mk 4 then
              o.constName?.map fun oName => (oName, nE, a, tail.getArg! 2, k)
            else none
          else none
        else none
      else none
    else none
  else none

private def matchLetSub? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
    let op := (e.getArg! 4).consumeMData
    let k := e.getArg! 5
    if op.isAppOfArity ``LeanQbe.T.Op.mk 5 then
      let code := (op.getArg! 3).consumeMData
      let args := (op.getArg! 4).consumeMData
      if code.isAppOfArity ``LeanQbe.T.OpCode.sub 1 then
        if let some nE := bitsWidthExpr? code.appArg! then
          if args.isAppOfArity ``Prod.mk 4 then
            let a := args.getArg! 2
            let tail := (args.getArg! 3).consumeMData
            if tail.isAppOfArity ``Prod.mk 4 then
              some (nE, a, tail.getArg! 2, k)
            else none
          else none
        else none
      else none
    else none
  else none

private inductive BlkPredKind where
  | noneYet
  | keys (vals : Array (Nat × Expr))
  | rangeDefault (kLo count : Nat)
  | sparseDefault
  | keysOrDefault (vals : Array (Nat × Expr)) (isRange : Bool) (kLo count : Nat)
  deriving Inhabited

private def BlkPredKind.addKey (k : Nat × Expr) : BlkPredKind → BlkPredKind
  | .noneYet => .keys #[k]
  | .keys ks => .keys (ks.push k)
  | .rangeDefault kLo cnt => .keysOrDefault #[k] true kLo cnt
  | .sparseDefault => .keysOrDefault #[k] false 0 0
  | .keysOrDefault ks ir kLo cnt => .keysOrDefault (ks.push k) ir kLo cnt

private def BlkPredKind.addDefault (isRange : Bool) (kLo cnt : Nat) : BlkPredKind → BlkPredKind
  | .noneYet => if isRange then .rangeDefault kLo cnt else .sparseDefault
  | .keys ks => .keysOrDefault ks isRange kLo cnt
  | p => p

private structure SwitchAnalysis where
  width : Nat
  origScrut : Expr
  shift? : Option (Nat × Expr)
  denseRange? : Option Nat
  hasUlt : Bool
  hasEqLeaf : Bool
  sparseKeys : Array (Nat × Expr)
  blkPreds : Array BlkPredKind

private structure ScanAcc where
  blkPreds : Array BlkPredKind
  denseRange? : Option Nat := none
  scrutOpt? : Option (Nat × Expr) := none
  sparseKeys : Array (Nat × Expr) := #[]
  hasUlt : Bool := false
  hasEqLeaf : Bool := false

/-- Inspect `entryBody` (`Js` anchored at `jsId`) to infer every arm's exact precondition kind. -/
private partial def analyzeDispatch (numBlocks : Nat) (jsId : FVarId) (e0 : Expr) :
    MetaM (Option SwitchAnalysis) := do
  let mut cur := e0.consumeMData
  let mut shift? : Option (Nat × Expr) := none
  if let some (nE, a, b, k) := matchLetSub? cur then
    let (va, _) ← unwrapArgVal (mkApp (mkConst ``BitVec) nE) a
    let bVal := if b.isAppOfArity ``LeanQbe.T.Arg.imm 3 then b.appArg! else b
    if let some (n, kLo) ← bvImmNat? bVal then
      let subBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit kLo)
      shift? := some (kLo, subBv)
      let subVal ← mkAppM ``HSub.hSub #[va, subBv]
      let argTup ← mkAppM ``Prod.mk #[subVal, mkConst ``Unit.unit]
      cur := (mkApp k argTup).headBeta.consumeMData
  let stRef ← IO.mkRef ({ blkPreds := Array.replicate numBlocks .noneYet } : ScanAcc)
  let rec walk (expr : Expr) (loVal? hiVal? : Option Nat) (eqVal? : Option (Nat × Expr))
      (isRangeOut : Bool) : MetaM Bool := do
    let expr := expr.consumeMData
    if expr.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
      let jExpr := expr.getArg! 4
      let some blkIdx := targetBlockIdx? jsId jExpr | return true
      if blkIdx ≥ numBlocks then return false
      let st ← stRef.get
      let mut p := st.blkPreds[blkIdx]!
      if let some kv := eqVal? then
        p := p.addKey kv
      else if let (some lo, some hi) := (loVal?, hiVal?) then
        if lo + 1 == hi && !st.hasEqLeaf then
          let keyNat := match shift? with | some (kLo, _) => kLo + lo | none => lo
          let some (n, _) := st.scrutOpt? | return false
          let keyBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit keyNat)
          p := p.addKey (keyNat, keyBv)
        else
          let kLo := match shift? with | some (kl, _) => kl | none => 0
          p := p.addDefault isRangeOut kLo (st.denseRange?.getD 0)
      else
        let kLo := match shift? with | some (kl, _) => kl | none => 0
        p := p.addDefault isRangeOut kLo (st.denseRange?.getD 0)
      stRef.modify fun s => { s with blkPreds := s.blkPreds.set! blkIdx p }
      return true
    if expr.isAppOfArity ``LeanQbe.T.Expr.hlt 3 then
      return true
    if let some (oName, nE, a, b, k) := matchLetCmp? expr then
      let some n ← evalNat? nE | return false
      let bVal := if b.isAppOfArity ``LeanQbe.T.Arg.imm 3 then b.appArg! else b
      let some (nb, kv) ← bvImmNat? bVal | return false
      if nb != n then return false
      let (va, _) ← unwrapArgVal (mkApp (mkConst ``BitVec) nE) a
      let st ← stRef.get
      if st.scrutOpt?.isNone then
        let orig := if va.isAppOfArity ``HSub.hSub 6 && shift?.isSome then va.getArg! 4 else va
        stRef.modify fun s => { s with scrutOpt? := some (n, orig) }
      let tArg ← mkAppM ``Prod.mk #[mkConst ``Bool.true, mkConst ``Unit.unit]
      let fArg ← mkAppM ``Prod.mk #[mkConst ``Bool.false, mkConst ``Unit.unit]
      let kt := (mkApp k tArg).headBeta.consumeMData
      let kf := (mkApp k fArg).headBeta.consumeMData
      unless kt.isAppOfArity ``LeanQbe.T.Expr.jnz 6 && kf.isAppOfArity ``LeanQbe.T.Expr.jnz 6 do
        return false
      let tBranch := kt.getArg! 4
      let eBranch := kf.getArg! 5
      if oName == ``LeanQbe.T.CmpOp.ult then
        stRef.modify fun s => { s with hasUlt := true }
        let mut rangeCheckHere := false
        let st2 ← stRef.get
        if st2.denseRange?.isNone && loVal?.isNone && hiVal?.isNone then
          if shift?.isSome || !eBranch.consumeMData.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
            stRef.modify fun s => { s with denseRange? := some kv }
            rangeCheckHere := true
        let ok1 ← walk tBranch (loVal?.orElse (fun () => some 0)) (some kv) eqVal? false
        let ok2 ← walk eBranch (some kv) hiVal? eqVal? rangeCheckHere
        return ok1 && ok2
      else if oName == ``LeanQbe.T.CmpOp.eq then
        let keyBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit kv)
        stRef.modify fun s =>
          { s with hasEqLeaf := true, sparseKeys := s.sparseKeys.push (kv, keyBv) }
        let ok1 ← walk tBranch loVal? hiVal? (some (kv, keyBv)) false
        let ok2 ← walk eBranch loVal? hiVal? none false
        return ok1 && ok2
    return false
  let ok ← walk cur none none none false
  if !ok then return none
  let st ← stRef.get
  let some (width, origScrut) := st.scrutOpt? | return none
  return some {
    width, origScrut, shift?,
    denseRange? := st.denseRange?,
    hasUlt := st.hasUlt,
    hasEqLeaf := st.hasEqLeaf,
    sparseKeys := st.sparseKeys,
    blkPreds := st.blkPreds
  }

/-- Build `x = k₁ ∨ ... ∨ x = kᵣ` (for `keys.size > 0`). -/
private def mkKeyDisj (x : Expr) (keys : Array (Nat × Expr)) : MetaM Expr := do
  if keys.isEmpty then return mkConst ``False
  let mut acc ← mkEq x keys.back!.2
  for i in [:keys.size - 1] do
    let idx := keys.size - 2 - i
    let eqE ← mkEq x keys[idx]!.2
    acc := mkApp2 (mkConst ``Or) eqE acc
  return acc

/-- Inject `eqPf : x = k` into `x = k₁ ∨ ... ∨ x = kᵣ` matching `k` in `O(r)`. -/
private partial def mkOrInjProof (x : Expr) (keys : Array (Nat × Expr)) (targetNat : Nat)
    (eqPf : Expr) (pos : Nat) : MetaM (Option Expr) := do
  if pos ≥ keys.size then return none
  if pos + 1 == keys.size then
    if keys[pos]!.1 == targetNat then return some eqPf else return none
  let eqLeft ← mkEq x keys[pos]!.2
  let restDisj ← mkKeyDisj x (keys.extract (pos + 1) keys.size)
  if keys[pos]!.1 == targetNat then
    return some (mkApp3 (mkConst ``Or.inl) eqLeft restDisj eqPf)
  else
    let some sub ← mkOrInjProof x keys targetNat eqPf (pos + 1) | return none
    return some (mkApp3 (mkConst ``Or.inr) eqLeft restDisj sub)

/-- Prove `keysSortedBool keysList = true` by kernel `Eq.refl`. -/
private def mkSortedChainProof (n : Nat) (keyExprs : List Expr) : MetaM (Expr × Expr) := do
  let bvTy := mkApp (mkConst ``BitVec) (mkNatLit n)
  let listExpr ← mkListLit bvTy keyExprs
  let chainPf := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return (listExpr, chainPf)

/-- Build `Cont []` expression `fun _ ml => cond ∧ ml = m` (or `fun _ _ => False`). -/
private def mkBlkSpecCont (n : Nat) (origScrut m : Expr) (keysList? : Option Expr)
    (kind : BlkPredKind) : MetaM (Expr × Expr) := do
  let mem64Ty := mkMem64Ty
  let unitTy := mkConst ``Unit
  let contTy ← mkArrow unitTy (← mkArrow mem64Ty (mkSort .zero))
  let condProp ← match kind with
    | .noneYet => pure (mkConst ``False)
    | .keys ks => mkKeyDisj origScrut ks
    | .rangeDefault kLo cnt =>
      let cntE := mkNatLit cnt
      let lhs ← if kLo == 0 then
          mkAppM ``BitVec.toNat #[origScrut]
        else
          let kLoBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit kLo)
          mkAppM ``BitVec.toNat #[← mkAppM ``HSub.hSub #[origScrut, kLoBv]]
      mkAppM ``LE.le #[cntE, lhs]
    | .sparseDefault =>
      let some kl := keysList? | throwError "c0_switch_dispatch: missing sparse keys list"
      let bvTy := mkApp (mkConst ``BitVec) (mkNatLit n)
      withLocalDeclD `k bvTy fun k => do
        let hmem ← mkAppM ``Membership.mem #[kl, k]
        let neProp ← mkAppM ``Ne #[origScrut, k]
        mkForallFVars #[k] (← mkArrow hmem neProp)
    | .keysOrDefault ks isRange kLo cnt =>
      let kProp ← mkKeyDisj origScrut ks
      let dProp ← if isRange then
          let cntE := mkNatLit cnt
          let lhs ← if kLo == 0 then mkAppM ``BitVec.toNat #[origScrut]
            else mkAppM ``BitVec.toNat #[← mkAppM ``HSub.hSub #[origScrut,
              mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit kLo)]]
          mkAppM ``LE.le #[cntE, lhs]
        else
          let some kl := keysList? | throwError "c0_switch_dispatch: missing sparse keys list"
          let bvTy := mkApp (mkConst ``BitVec) (mkNatLit n)
          withLocalDeclD `k bvTy fun k => do
            let hmem ← mkAppM ``Membership.mem #[kl, k]
            let neProp ← mkAppM ``Ne #[origScrut, k]
            mkForallFVars #[k] (← mkArrow hmem neProp)
      pure (mkApp2 (mkConst ``Or) kProp dProp)
  if let .noneYet := kind then
    let lam ← withLocalDeclD `_xs unitTy fun xs => withLocalDeclD `ml mem64Ty fun ml =>
      mkLambdaFVars #[xs, ml] (mkConst ``False)
    return (contTy, lam)
  let lam ← withLocalDeclD `_xs unitTy fun xs => withLocalDeclD `ml mem64Ty fun ml => do
    let mlEq ← mkEq ml m
    mkLambdaFVars #[xs, ml] (mkApp2 (mkConst ``And) condProp mlEq)
  return (contTy, lam)

/-- Per-leaf path witness carried down `proveDispatchTree`. -/
private inductive LeafWitness where
  | eqTrue (keyNat : Nat) (keyBv : Expr) (eqPf : Expr)
  | sparseDef (idx : Nat) (nePf : Expr)
  | linearDef (nes : List (Nat × Expr × Expr))
  | denseUnit

/-- Prove `Spec` condition for block `blkIdx` at `(vals args, m)` using tracked bounds. -/
private def proveBlkCondition (n : Nat) (origScrut m : Expr)
    (shift? : Option (Nat × Expr))
    (sparseInfo? : Option (Expr × Expr × Array (Nat × Expr)))
    (kind : BlkPredKind) (lo hi : Nat) (hlo? hhi? : Option Expr)
    (witness : LeafWitness) : MetaM Expr := do
  let mRefl := mkApp2 (mkConst ``Eq.refl [.one]) mkMem64Ty m
  let mkConj (condPf : Expr) : MetaM Expr :=
    mkAppM ``And.intro #[condPf, mRefl]
  let wrapSpec (keyInfo? : Option (Nat × Expr)) (defPf? : Option Expr) : MetaM Expr := do
    match kind with
    | .keys ks =>
      let some (kn, eqPf) := keyInfo? | throwError "c0_switch_dispatch: missing key witness"
      let some p ← mkOrInjProof origScrut ks kn eqPf 0
        | throwError "c0_switch_dispatch: key {kn} not found in block spec"
      mkConj p
    | .rangeDefault _ _ =>
      let some dp := defPf? | throwError "c0_switch_dispatch: missing range default witness"
      mkConj dp
    | .sparseDefault =>
      let some dp := defPf? | throwError "c0_switch_dispatch: missing sparse default witness"
      mkConj dp
    | .keysOrDefault ks _ _ _ =>
      match keyInfo?, defPf? with
      | some (kn, eqPf), _ =>
        let some kp ← mkOrInjProof origScrut ks kn eqPf 0
          | throwError "c0_switch_dispatch: key {kn} not found in merged block spec"
        let full ← mkAppM ``Or.inl #[kp]
        mkConj full
      | none, some dp =>
        let p ← mkAppM ``Or.inr #[dp]
        mkConj p
      | none, none => throwError "c0_switch_dispatch: missing witness for merged block"
    | .noneYet => throwError "c0_switch_dispatch: jump to unreachable empty block"
  match witness with
  | .eqTrue keyNat _ eqPf =>
    -- Use `Or.inl`/`And.intro` cleanly via `mkAppM` where `Or` right side is needed.
    match kind with
    | .keys ks =>
      let some p ← mkOrInjProof origScrut ks keyNat eqPf 0
        | throwError "c0_switch_dispatch: key {keyNat} not found in block spec"
      mkConj p
    | .keysOrDefault ks isR kLo cnt =>
      let some kp ← mkOrInjProof origScrut ks keyNat eqPf 0
        | throwError "c0_switch_dispatch: key {keyNat} not found in merged block spec"
      let kProp ← mkKeyDisj origScrut ks
      let (_, specLam) ← mkBlkSpecCont n origScrut m (sparseInfo?.map (·.1))
        (.keysOrDefault ks isR kLo cnt)
      let condAnd := (mkApp2 specLam (mkConst ``Unit.unit) m).headBeta
      let dProp := condAnd.getArg! 0 |>.getArg! 1
      mkConj (mkApp3 (mkConst ``Or.inl) kProp dProp kp)
    | _ =>
      let some (kn, eqPf) := (some (keyNat, eqPf) : Option (Nat × Expr))
        | throwError "c0_switch_dispatch: missing key witness"
      wrapSpec (some (kn, eqPf)) none
  | .denseUnit =>
    let isKeyCell : Bool :=
      match kind with
      | .rangeDefault _ _ => false
      | .keys _ => true
      | .keysOrDefault _ _ _ cnt => hi ≤ cnt && lo + 1 == hi
      | .noneYet | .sparseDefault => false
    if !isKeyCell then
      -- Dense range-guard failure branch: `hlo?` proves `count ≤ (scr - kLo).toNat`.
      let some dp := hlo? | throwError "c0_switch_dispatch: missing dense default lower bound"
      match kind with
      | .rangeDefault _ _ => mkConj dp
      | .keysOrDefault ks isR kLo cnt =>
        let (_, specLam) ← mkBlkSpecCont n origScrut m (sparseInfo?.map (·.1))
          (.keysOrDefault ks isR kLo cnt)
        let condAnd := (mkApp2 specLam (mkConst ``Unit.unit) m).headBeta
        let kProp := condAnd.getArg! 0 |>.getArg! 0
        let dProp := condAnd.getArg! 0 |>.getArg! 1
        mkConj (mkApp3 (mkConst ``Or.inr) kProp dProp dp)
      | _ => throwError "c0_switch_dispatch: unexpected range default target"
    else
      let pow2n ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]
      let hltPow ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit lo, pow2n])
      let va ← match shift? with
        | some (_, kLoBv) => mkAppM ``HSub.hSub #[origScrut, kLoBv]
        | none => pure origScrut
      let hloPf ← match hlo? with
        | some p => pure p
        | none => pure (mkApp (mkConst ``Nat.zero_le) (← mkAppM ``BitVec.toNat #[va]))
      let hhiPf ← match hhi? with
        | some p => pure p
        | none =>
          -- When `hi = 2^n`, `va.toNat < 2^n` is `BitVec.isLt va`.
          pure (mkApp2 (mkConst ``BitVec.isLt) (mkNatLit n) va)
      let (keyNat, eqPf) ← match shift? with
        | some (kLo, _) =>
          let pf := mkAppN (mkConst ``LeanQbe.T.C0Switch.bv_sub_eq_of_nat_interval)
            #[mkNatLit n, mkNatLit kLo, mkNatLit lo, origScrut, hltPow, hloPf, hhiPf]
          pure (kLo + lo, pf)
        | none =>
          let pf := mkAppN (mkConst ``LeanQbe.T.C0Switch.bv_eq_of_nat_interval)
            #[mkNatLit n, mkNatLit lo, origScrut, hltPow, hloPf, hhiPf]
          pure (lo, pf)
      match kind with
      | .keys ks =>
        let some p ← mkOrInjProof origScrut ks keyNat eqPf 0
          | throwError "c0_switch_dispatch: dense key {keyNat} not in spec"
        mkConj p
      | .keysOrDefault ks isR kLo cnt =>
        let some kp ← mkOrInjProof origScrut ks keyNat eqPf 0
          | throwError "c0_switch_dispatch: dense key {keyNat} not in merged spec"
        let (_, specLam) ← mkBlkSpecCont n origScrut m (sparseInfo?.map (·.1))
          (.keysOrDefault ks isR kLo cnt)
        let condAnd := (mkApp2 specLam (mkConst ``Unit.unit) m).headBeta
        let kProp := condAnd.getArg! 0 |>.getArg! 0
        let dProp := condAnd.getArg! 0 |>.getArg! 1
        mkConj (mkApp3 (mkConst ``Or.inl) kProp dProp kp)
      | _ => throwError "c0_switch_dispatch: unexpected block kind at dense unit"
  | .sparseDef idx hnePf =>
    let some (keysList, chainPf, keysArr) := sparseInfo?
      | throwError "c0_switch_dispatch: missing sparse keys info"
    let keysListLen ← mkAppM ``List.length #[keysList]
    let idxE := mkNatLit idx
    let hidx ← mkDecideProof (← mkAppM ``LT.lt #[idxE, keysListLen])
    let hloArg ←
      if idx == 0 then
        pure (mkAppN (mkConst ``LeanQbe.T.C0Switch.hlo_zero_trivial)
          #[mkNatLit n, keysList, hidx, origScrut])
      else
        let some p := hlo? | throwError "c0_switch_dispatch: missing sparse lower bound at {idx}"
        let posProp ← mkAppM ``LT.lt #[mkNatLit 0, idxE]
        withLocalDeclD `hpos posProp fun hpos => do
          let lhs ← mkAppM ``BitVec.toNat #[keysArr[idx]!.2]
          let rhs ← mkAppM ``BitVec.toNat #[origScrut]
          let expTy ← mkAppM ``LE.le #[lhs, rhs]
          mkLambdaFVars #[hpos] (← mkExpectedTypeHint p expTy)
    let hhiArg ← do
      let condProp ← mkAppM ``LT.lt #[mkNatLit (idx + 1), keysListLen]
      if idx + 1 < keysArr.size then
        let some p := hhi? | throwError "c0_switch_dispatch: missing sparse upper bound at {idx}"
        withLocalDeclD `hnext condProp fun hnext => do
          let lhs ← mkAppM ``BitVec.toNat #[origScrut]
          let rhs ← mkAppM ``BitVec.toNat #[keysArr[idx + 1]!.2]
          let expTy ← mkAppM ``LT.lt #[lhs, rhs]
          mkLambdaFVars #[hnext] (← mkExpectedTypeHint p expTy)
      else
        let hnot ← mkDecideProof (mkNot condProp)
        pure (mkAppN (mkConst ``LeanQbe.T.C0Switch.hhi_end_trivial)
          #[mkNatLit n, keysList, idxE, origScrut, hnot])
    let hneExp ← mkAppM ``Ne #[origScrut, keysArr[idx]!.2]
    let hneHint ← mkExpectedTypeHint hnePf hneExp
    let allNePf := mkAppN (mkConst ``LeanQbe.T.C0Switch.sortedKeys_ne_of_sorted)
      #[mkNatLit n, keysList, chainPf, idxE, hidx, origScrut, hloArg, hhiArg, hneHint]
    match kind with
    | .sparseDefault => mkConj allNePf
    | .keysOrDefault ks isR kLo cnt =>
      let (_, specLam) ← mkBlkSpecCont n origScrut m (some keysList)
        (.keysOrDefault ks isR kLo cnt)
      let condAnd := (mkApp2 specLam (mkConst ``Unit.unit) m).headBeta
      let kProp := condAnd.getArg! 0 |>.getArg! 0
      let dProp := condAnd.getArg! 0 |>.getArg! 1
      mkConj (mkApp3 (mkConst ``Or.inr) kProp dProp allNePf)
    | _ => throwError "c0_switch_dispatch: unexpected block kind at sparse default"
  | .linearDef nes =>
    let bvTy := mkApp (mkConst ``BitVec) (mkNatLit n)
    let mut curList := mkApp (mkConst ``List.nil [.zero]) bvTy
    let mut curPf := mkApp2 (mkConst ``LeanQbe.T.C0Switch.forall_mem_nil_ne [.zero]) bvTy origScrut
    for (_, kBv, hnePf) in nes do
      let nextPf := mkAppN (mkConst ``LeanQbe.T.C0Switch.forall_mem_cons_ne [.zero])
        #[bvTy, origScrut, kBv, curList, hnePf, curPf]
      curList := mkApp3 (mkConst ``List.cons [.zero]) bvTy kBv curList
      curPf := nextPf
    match kind with
    | .sparseDefault => mkConj curPf
    | .keysOrDefault ks isR kLo cnt =>
      let (_, specLam) ← mkBlkSpecCont n origScrut m (sparseInfo?.map (·.1))
        (.keysOrDefault ks isR kLo cnt)
      let condAnd := (mkApp2 specLam (mkConst ``Unit.unit) m).headBeta
      let kProp := condAnd.getArg! 0 |>.getArg! 0
      let dProp := condAnd.getArg! 0 |>.getArg! 1
      mkConj (mkApp3 (mkConst ``Or.inr) kProp dProp curPf)
    | _ => throwError "c0_switch_dispatch: unexpected block kind at linear default"

/-- Prove an OPT-12 or linear `.eq` switch dispatch tree `e` recursively in `O(K)`. -/
private partial def proveDispatchTree
    (Γ rs Q X m : Expr) (n : Nat) (origScrut : Expr)
    (shift? : Option (Nat × Expr))
    (sparseInfo? : Option (Expr × Expr × Array (Nat × Expr)))
    (blkArr : Array (Expr × Expr × BlkPredKind))
    (jsId : FVarId)
    (extraLeavesRef : IO.Ref (Array MVarId))
    (e : Expr)
    (lo hi : Nat) (hlo? hhi? : Option Expr)
    (sparseIdx? : Option Nat) (linearNes : List (Nat × Expr × Expr)) : MetaM Expr := do
  let e := e.consumeMData
  if let some (nE, a, b, k) := matchLetSub? e then
    let bvTy := mkApp (mkConst ``BitVec) nE
    let (va, ha) ← unwrapArgVal bvTy a
    let (vb, hb) ← unwrapArgVal bvTy b
    let subVal ← mkAppM ``HSub.hSub #[va, vb]
    let argTup ← mkAppM ``Prod.mk #[subVal, mkConst ``Unit.unit]
    let kBody := (mkApp k argTup).headBeta
    let hk ← proveDispatchTree Γ rs Q X m n origScrut shift? sparseInfo? blkArr jsId extraLeavesRef
      kBody lo hi hlo? hhi? sparseIdx? linearNes
    return mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_switch_sub)
      #[Γ, rs, Q, X, m, nE, a, b, va, vb, k, ha, hb, hk]
  if let some (oName, nE, a, b, k) := matchLetCmp? e then
    let bvTy := mkApp (mkConst ``BitVec) nE
    let (va, ha) ← unwrapArgVal bvTy a
    let bVal := if b.isAppOfArity ``LeanQbe.T.Arg.imm 3 then b.appArg! else b
    let some (_, kv) ← bvImmNat? bVal
      | throwError "c0_switch_dispatch: non-constant switch comparison key{indentExpr b}"
    let tArg ← mkAppM ``Prod.mk #[mkConst ``Bool.true, mkConst ``Unit.unit]
    let fArg ← mkAppM ``Prod.mk #[mkConst ``Bool.false, mkConst ``Unit.unit]
    let kt := (mkApp k tArg).headBeta.consumeMData
    let kf := (mkApp k fArg).headBeta.consumeMData
    unless kt.isAppOfArity ``LeanQbe.T.Expr.jnz 6 && kf.isAppOfArity ``LeanQbe.T.Expr.jnz 6 do
      throwError "c0_switch_dispatch: expected `jnz` after switch comparison"
    let cTrue := kt.getArg! 3
    let cFalse := kf.getArg! 3
    let tBranch := kt.getArg! 4
    let eBranch := kf.getArg! 5
    let hcTrue := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let hcFalse := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.false)
    let wrapTrue (bodyPf : Expr) : Expr :=
      mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_jnz_of_true)
        #[Γ, rs, Q, X, m, cTrue, tBranch, eBranch, hcTrue, bodyPf]
    let wrapFalse (bodyPf : Expr) : Expr :=
      mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_jnz_of_false)
        #[Γ, rs, Q, X, m, cFalse, tBranch, eBranch, hcFalse, bodyPf]
    if oName == ``LeanQbe.T.CmpOp.ult then
      let kBv := mkApp2 (mkConst ``BitVec.ofNat) nE (mkNatLit kv)
      let hb ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [.one]) bvTy bVal)
        (← mkEq (← mkAppM ``LeanQbe.T.Arg.val #[b]) kBv)
      let pow2n ← mkAppM ``HPow.hPow #[mkNatLit 2, nE]
      let hbound ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit kv, pow2n])
      let vaNat ← mkAppM ``BitVec.toNat #[va]
      if hi ≤ kv then
        let hle ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit hi, mkNatLit kv])
        let some hhi := hhi? | throwError "c0_switch_dispatch: missing upper bound"
        let hltPf ← mkAppM ``Nat.lt_of_lt_of_le #[hhi, hle]
        let bodyPf ← proveDispatchTree Γ rs Q X m n origScrut shift? sparseInfo? blkArr
          jsId extraLeavesRef tBranch lo hi hlo? hhi? sparseIdx? linearNes
        return mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_switch_ult_true)
          #[Γ, rs, Q, X, m, nE, a, b, va, mkNatLit kv, ha, hb, hbound, hltPf, k, wrapTrue bodyPf]
      else if kv ≤ lo then
        let hle := match hlo? with
          | some p => p
          | none => mkApp (mkConst ``Nat.zero_le) vaNat
        let hloBase ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit kv, mkNatLit lo])
        let hgePf ← mkAppM ``Nat.le_trans #[hloBase, hle]
        let bodyPf ← proveDispatchTree Γ rs Q X m n origScrut shift? sparseInfo? blkArr
          jsId extraLeavesRef eBranch lo hi hlo? hhi? sparseIdx? linearNes
        return mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_switch_ult_false)
          #[Γ, rs, Q, X, m, nE, a, b, va, mkNatLit kv, ha, hb, hbound, hgePf, k, wrapFalse bodyPf]
      else
        let hltTy ← mkAppM ``LT.lt #[vaNat, mkNatLit kv]
        let hgeTy ← mkAppM ``LE.le #[mkNatLit kv, vaNat]
        let htPf ← withLocalDeclD `hult hltTy fun hlt => do
          let bodyPf ← proveDispatchTree Γ rs Q X m n origScrut shift? sparseInfo? blkArr
            jsId extraLeavesRef tBranch lo kv hlo? (some hlt) sparseIdx? linearNes
          mkLambdaFVars #[hlt] (wrapTrue bodyPf)
        let hfPf ← withLocalDeclD `hnult hgeTy fun hge => do
          let bodyPf ← proveDispatchTree Γ rs Q X m n origScrut shift? sparseInfo? blkArr
            jsId extraLeavesRef eBranch kv hi (some hge) hhi? sparseIdx? linearNes
          mkLambdaFVars #[hge] (wrapFalse bodyPf)
        return mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_switch_ult_split)
          #[Γ, rs, Q, X, m, nE, a, b, va, mkNatLit kv, ha, hb, hbound, k, htPf, hfPf]
    else if oName == ``LeanQbe.T.CmpOp.eq then
      let (vb, hb) ← unwrapArgVal bvTy b
      let heqTy ← mkEq va vb
      let hneTy := mkNot heqTy
      let keyBv := mkApp2 (mkConst ``BitVec.ofNat) nE (mkNatLit kv)
      let myIdx := match sparseInfo? with
        | some (_, _, arr) => (arr.findIdx? (·.1 == kv)).getD 0
        | none => 0
      let htPf ← withLocalDeclD `heq heqTy fun heq => do
        let tNode := tBranch.consumeMData
        if tNode.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
          let jExpr := tNode.getArg! 4
          if let some blkIdx := targetBlockIdx? jsId jExpr then
            let (specCont, hJ, kind) := blkArr[blkIdx]!
            let args := tNode.getArg! 5
            let condPf ← proveBlkCondition n origScrut m shift? sparseInfo? kind lo hi hlo? hhi?
              (.eqTrue kv keyBv heq)
            let jExprTy := mkAppN (mkConst ``LeanQbe.T.wp) #[Γ, rs, Q, X, tNode, m]
            let pf := mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_jump_of_spec)
              #[Γ, rs, Q, X, m, tNode.getArg! 3, jExpr, specCont, args, hJ, condPf]
            let pf' ← mkExpectedTypeHint pf jExprTy
            mkLambdaFVars #[heq] (wrapTrue pf')
          else
            let tgtTy := mkAppN (mkConst ``LeanQbe.T.wp) #[Γ, rs, Q, X, tNode, m]
            let mv ← mkFreshExprSyntheticOpaqueMVar tgtTy
            extraLeavesRef.modify (·.push mv.mvarId!)
            mkLambdaFVars #[heq] (wrapTrue mv)
        else
          let bodyPf ← proveDispatchTree Γ rs Q X m n origScrut shift? sparseInfo? blkArr
            jsId extraLeavesRef tBranch lo hi hlo? hhi? (some myIdx) linearNes
          mkLambdaFVars #[heq] (wrapTrue bodyPf)
      let hfPf ← withLocalDeclD `hne hneTy fun hne => do
        let eNode := eBranch.consumeMData
        if eNode.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
          let jExpr := eNode.getArg! 4
          if let some blkIdx := targetBlockIdx? jsId jExpr then
            let (specCont, hJ, kind) := blkArr[blkIdx]!
            let args := eNode.getArg! 5
            let witness :=
              if sparseInfo?.isSome then LeafWitness.sparseDef myIdx hne
              else LeafWitness.linearDef ((kv, keyBv, hne) :: linearNes)
            let condPf ← proveBlkCondition n origScrut m shift? sparseInfo? kind lo hi hlo? hhi?
              witness
            let jExprTy := mkAppN (mkConst ``LeanQbe.T.wp) #[Γ, rs, Q, X, eNode, m]
            let pf := mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_jump_of_spec)
              #[Γ, rs, Q, X, m, eNode.getArg! 3, jExpr, specCont, args, hJ, condPf]
            let pf' ← mkExpectedTypeHint pf jExprTy
            mkLambdaFVars #[hne] (wrapFalse pf')
          else
            let tgtTy := mkAppN (mkConst ``LeanQbe.T.wp) #[Γ, rs, Q, X, eNode, m]
            let mv ← mkFreshExprSyntheticOpaqueMVar tgtTy
            extraLeavesRef.modify (·.push mv.mvarId!)
            mkLambdaFVars #[hne] (wrapFalse mv)
        else
          let bodyPf ← proveDispatchTree Γ rs Q X m n origScrut shift? sparseInfo? blkArr
            jsId extraLeavesRef eBranch lo hi hlo? hhi? (some myIdx)
            ((kv, keyBv, hne) :: linearNes)
          mkLambdaFVars #[hne] (wrapFalse bodyPf)
      return mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_switch_eq_split)
        #[Γ, rs, Q, X, m, nE, a, b, va, vb, ha, hb, k, htPf, hfPf]
  if e.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
    let jExpr := e.getArg! 4
    if let some blkIdx := targetBlockIdx? jsId jExpr then
      let (specCont, hJ, kind) := blkArr[blkIdx]!
      let args := e.getArg! 5
      let condPf ← proveBlkCondition n origScrut m shift? sparseInfo? kind lo hi hlo? hhi?
        LeafWitness.denseUnit
      let jExprTy := mkAppN (mkConst ``LeanQbe.T.wp) #[Γ, rs, Q, X, e, m]
      let pf := mkAppN (mkConst ``LeanQbe.T.C0Switch.wp_jump_of_spec)
        #[Γ, rs, Q, X, m, e.getArg! 3, jExpr, specCont, args, hJ, condPf]
      return ← mkExpectedTypeHint pf jExprTy
  let tgtTy := mkAppN (mkConst ``LeanQbe.T.wp) #[Γ, rs, Q, X, e, m]
  let mv ← mkFreshExprSyntheticOpaqueMVar tgtTy
  extraLeavesRef.modify (·.push mv.mvarId!)
  return mv

/-- Exact `O(d)` block-goal builder applying `member_here_elim` / `member_nil_elim` directly
without metavariable matching heuristics. -/
private def buildBlocksProof (Γ rs Q X : Expr)
    (sigArr : Array Expr) (specArr : Array Expr) (bodyArr : Array Expr) :
    MetaM (Expr × Array MVarId) := do
  let tyListTy := mkApp (mkConst ``List [.zero]) (mkConst ``LeanQbe.T.Ty)
  let valTy := mkConst ``LeanQbe.T.Val
  let contTy := mkConst ``LeanQbe.T.Cont
  let nilSig := mkApp (mkConst ``List.nil [.zero]) tyListTy
  let nilSpecs := mkConst ``Unit.unit
  let nilBlocks := mkApp3 (mkConst ``LeanQbe.T.Blocks.nil) valTy contTy rs
  let mut curSig := nilSig
  let mut curSpecs := nilSpecs
  let mut curBlocks := nilBlocks
  let mut curPf := mkApp4 (mkConst ``LeanQbe.T.C0Switch.member_nil_elim) Γ rs Q X
  let mut armGoals : Array MVarId := #[]
  let mem64Ty := mkMem64Ty
  for revIdx in [:sigArr.size] do
    let idx := sigArr.size - 1 - revIdx
    let ts := sigArr[idx]!
    let pSpec := specArr[idx]!
    let bLam := bodyArr[idx]!
    let tupValTs ← mkAppM ``LeanQbe.T.Tup #[valTy, ts]
    let hGoalTy ← withLocalDeclD `xs tupValTs fun xs => withLocalDeclD `ml mem64Ty fun ml => do
      let hypTy := mkApp2 pSpec xs ml
      let bodyApplied := (mkApp bLam xs).headBeta
      let concl := mkAppN (mkConst ``LeanQbe.T.wp) #[Γ, rs, Q, X, bodyApplied, ml]
      mkForallFVars #[xs, ml] (← mkArrow hypTy concl)
    let mv ← mkFreshExprSyntheticOpaqueMVar hGoalTy
    armGoals := armGoals.push mv.mvarId!
    let tailSig := curSig
    curPf := mkAppN (mkConst ``LeanQbe.T.C0Switch.member_here_elim)
      #[Γ, rs, Q, X, ts, tailSig, pSpec, curSpecs, bLam, curBlocks, mv, curPf]
    curSig := mkApp3 (mkConst ``List.cons [.zero]) tyListTy ts tailSig
    curSpecs ← mkAppM ``Prod.mk #[pSpec, curSpecs]
    curBlocks := mkApp7 (mkConst ``LeanQbe.T.Blocks.cons) valTy contTy rs ts tailSig bLam curBlocks
  -- Reverse `armGoals` so subgoals appear in block order `0 .. d - 1`
  return (curPf, armGoals.reverse)

/-- Unwrap `Tup.cons`/`Blocks.cons` from `(bodies Js)`. -/
private def peelBlocksList (bodiesExpr : Expr) : Array Expr := Id.run do
  let mut cur := bodiesExpr.consumeMData
  let mut out : Array Expr := #[]
  while cur.isAppOfArity ``LeanQbe.T.Blocks.cons 7 do
    out := out.push (cur.getArg! 5)
    cur := (cur.getArg! 6).consumeMData
  return out

private def peelSigList (sigExpr : Expr) : Option (Array Expr) := Id.run do
  let mut cur := sigExpr.consumeMData
  let mut out : Array Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    out := out.push (cur.getArg! 1)
    cur := (cur.getArg! 2).consumeMData
  if cur.isAppOf ``List.nil then some out else none

/-- Destructure an arm subgoal `∀ xs ml, cond ∧ ml = m → wp ... ml` into `hsw` + `wp ... m`. -/
private def unpackArmGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let (xsId, g1) ← g.intro `xs
  let (_mlId, g2) ← g1.intro `ml
  let (hId, g3) ← g2.intro `hsw
  let mut gCur := g3
  let xsTy ← gCur.withContext do whnf (← xsId.getType)
  if xsTy.isConstOf ``Unit || xsTy.isConstOf ``PUnit then
    try
      let #[sg] ← gCur.cases xsId | pure ()
      gCur := sg.mvarId
    catch _ => pure ()
  let hTy ← gCur.withContext do instantiateMVars (← hId.getType)
  if hTy.isAppOfArity ``And 2 then
    let rhs := hTy.getArg! 1
    if rhs.isAppOfArity ``Eq 3 then
      try
        let #[sg] ← gCur.cases hId #[{ varNames := [`hsw, `_] }] | return gCur
        let sgId := sg.mvarId
        if let some eqFVar := sg.fields[1]? then
          try
            return ← Lean.Meta.subst sgId eqFVar.fvarId!
          catch _ => return sgId
        return sgId
      catch _ => return gCur
  return gCur

/-- Core `TacticM` implementation of `c0_switch_dispatch` (shared by `by` and `sym =>` modes). -/
def evalC0SwitchDispatchM : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty0 := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let ty ← whnfR ty0
    unless ty.isAppOfArity ``LeanQbe.T.wp 6 do
      throwError "c0_switch_dispatch: goal is not a `wp` judgment{indentExpr ty0}"
    let wpArgs := ty.getAppArgs
    let (Γ, rs, Q, X, expr, m) :=
      (wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[4]!, wpArgs[5]!)
    let expr := expr.consumeMData
    if expr.isAppOfArity ``LeanQbe.T.Expr.group 6 then
      let sigExpr := expr.getArg! 3
      let bodiesFn := expr.getArg! 4
      let entryFn := expr.getArg! 5
      let some sigArr := peelSigList sigExpr
        | throwError "c0_switch_dispatch: expected explicit `List (List Ty)` signature"
      let d := sigArr.size
      if d == 0 then
        throwError "c0_switch_dispatch: empty switch block group"
      let tupContTy ← mkAppM ``LeanQbe.T.Tup #[mkConst ``LeanQbe.T.Cont, sigExpr]
      withLocalDeclD `Js tupContTy fun jsFVar => do
        let entryBody := (mkApp entryFn jsFVar).headBeta
        let some analysis ← analyzeDispatch d jsFVar.fvarId! entryBody
          | throwError "c0_switch_dispatch: could not recognize switch dispatch in group entry"
        let sparseInfo? ←
          if analysis.hasEqLeaf && analysis.hasUlt then
            -- Reorder keys by ascending `toNat` (matching `LowerSwitch` OPT-12 sparse sort).
            let sorted := analysis.sparseKeys.qsort (fun a b => a.1 < b.1)
            let (kl, chPf) ← mkSortedChainProof analysis.width (sorted.toList.map (·.2))
            pure (some (kl, chPf, sorted))
          else
            pure none
        let keysListForPred? : Option Expr ←
          if analysis.hasEqLeaf && !analysis.hasUlt then
            let bvTy := mkApp (mkConst ``BitVec) (mkNatLit analysis.width)
            let kl ← mkListLit bvTy (analysis.sparseKeys.toList.map (·.2))
            pure (some kl)
          else
            pure (sparseInfo?.map (·.1))
        let mut specArr : Array Expr := #[]
        let mut specTup := mkConst ``Unit.unit
        for revIdx in [:d] do
          let idx := d - 1 - revIdx
          let (_, specLam) ← mkBlkSpecCont analysis.width analysis.origScrut m keysListForPred?
            analysis.blkPreds[idx]!
          specArr := specArr.push specLam
          specTup ← mkAppM ``Prod.mk #[specLam, specTup]
        specArr := specArr.reverse
        -- `hblocks` proof + arm subgoals
        let jsLamBlocks ← withLocalDeclD `Js2 tupContTy fun js2 => do
          let blocksVal := (mkApp bodiesFn js2).headBeta
          let bodyArr := peelBlocksList blocksVal
          unless bodyArr.size == d do
            throwError "c0_switch_dispatch: mismatched block count {bodyArr.size} vs {d}"
          let (blkPf, rawArmGoals) ← buildBlocksProof Γ rs Q X sigArr specArr bodyArr
          let blkLam ← mkLambdaFVars #[js2] blkPf
          pure (blkLam, rawArmGoals)
        let (hblocksLam, rawArmGoals) := jsLamBlocks
        -- `hentry` proof
        let extraLeavesRef ← IO.mkRef (#[] : Array MVarId)
        let tyListTy := mkApp (mkConst ``List [.zero]) (mkConst ``LeanQbe.T.Ty)
        let contTyC := mkConst ``LeanQbe.T.Cont
        let hJsTy ← do
          withLocalDecl `ts .implicit tyListTy fun ts => do
            let memTy ← mkAppM ``LeanQbe.T.Member #[ts, sigExpr]
            let valTs ← mkAppM ``LeanQbe.T.Tup #[mkConst ``LeanQbe.T.Val, ts]
            let mem64Ty := mkMem64Ty
            withLocalDeclD `i memTy fun i =>
              withLocalDeclD `xs valTs fun xs =>
                withLocalDeclD `ml mem64Ty fun ml => do
                  let hyp := mkAppN (mkConst ``LeanQbe.T.Tup.get)
                    #[tyListTy, contTyC, sigExpr, ts, specTup, i, xs, ml]
                  let concl := mkAppN (mkConst ``LeanQbe.T.Tup.get)
                    #[tyListTy, contTyC, sigExpr, ts, jsFVar, i, xs, ml]
                  mkForallFVars #[ts, i, xs, ml] (← mkArrow hyp concl)
        let hentryLam ← withLocalDeclD `hJs hJsTy fun hJsFVar => do
          let mut blkArr : Array (Expr × Expr × BlkPredKind) := #[]
          -- Build `Member` expressions for indices `0 .. d - 1`.
          let mut mExprs : Array Expr := Array.replicate d (mkConst ``Unit.unit)
          let mut suffixSigs : Array Expr := Array.replicate d (mkConst ``Unit.unit)
          let mut cs := sigExpr.consumeMData
          for idx in [:d] do
            suffixSigs := suffixSigs.set! idx cs
            cs := (cs.getArg! 2).consumeMData
          let mut idx := d
          while idx > 0 do
            idx := idx - 1
            let csHere := suffixSigs[idx]!
            let tsHere := csHere.getArg! 1
            let restHere := csHere.getArg! 2
            let hereE := mkApp3 (mkConst ``LeanQbe.T.Member.here) tyListTy tsHere restHere
            mExprs := mExprs.set! idx hereE
            -- Wrap all subsequent indices `j > idx` with `Member.there tsHere m_{j}`
            for j in [idx + 1 : d] do
              let wrapped := mkApp5 (mkConst ``LeanQbe.T.Member.there) tyListTy
                (suffixSigs[j]!.getArg! 1) tsHere restHere mExprs[j]!
              mExprs := mExprs.set! j wrapped
          for i in [:d] do
            let tsI := sigArr[i]!
            let hJi := mkApp2 hJsFVar tsI mExprs[i]!
            blkArr := blkArr.push (specArr[i]!, hJi, analysis.blkPreds[i]!)
          let powHi := 2 ^ analysis.width
          let dispatchPf ← proveDispatchTree Γ rs Q X m analysis.width analysis.origScrut
            analysis.shift? sparseInfo? blkArr jsFVar.fvarId! extraLeavesRef
            entryBody 0 powHi none none none []
          mkLambdaFVars #[jsFVar, hJsFVar] dispatchPf
        let fullPf := mkAppN (mkConst ``LeanQbe.T.wp_join_multi)
          #[Γ, rs, sigExpr, Q, X, m, bodiesFn, entryFn, specTup, hblocksLam, hentryLam]
        g.assign fullPf
        let unpacked ← (rawArmGoals.toList.mapM unpackArmGoal : MetaM _)
        let extra ← extraLeavesRef.get
        replaceMainGoal (unpacked ++ extra.toList)
    else
      -- Standalone dispatch expression (no enclosing `.group`, e.g., inside user `wp_join_multi`).
      throwError "c0_switch_dispatch: expected `Expr.group` switch expression{indentExpr expr}"

/-- `c0_switch_dispatch`: discharge an OPT-12 `.ult`-bisected (or linear `.eq`) `switch`
`Expr.group` dispatch tree in `O(K)` kernel steps and present clean per-arm `wp` goals
(usable in both `by` and `sym =>` modes). -/
syntax (name := tacC0SwitchDispatch) "c0_switch_dispatch" : tactic
syntax (name := grindC0SwitchDispatch) "c0_switch_dispatch" : grind

@[tactic tacC0SwitchDispatch] def evalTacC0SwitchDispatch : Tactic := fun _ =>
  evalC0SwitchDispatchM

@[grind_tactic grindC0SwitchDispatch] def evalGrindC0SwitchDispatch :
    Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| c0_switch_dispatch) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← Tactic.run g.mvarId evalC0SwitchDispatchM
  Elab.Tactic.Grind.replaceMainGoal (← gs.mapM (FC.C0Stepper.childGoal g parent))

end C0SwitchMeta

end
