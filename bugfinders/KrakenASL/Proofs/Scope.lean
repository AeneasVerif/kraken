module

public import KrakenASL.Scope
public meta import Lean

open Kraken.AArch64

/-!
# The scope ledger is the complement of the scope

`Instr.knownGap` (`Scope.lean`) lists the instructions outside `Instr.inScope` by reason. This file
proves that the list is exact: every instruction is in scope or in the ledger (`scope_total`), and
none is in both (`knownGap_not_inScope`). The proof splits on the constructor and on each operand
that `Instr.inScope` looks inside, so a new constructor or operand shape outside the scope and not
in the ledger breaks it.

It also proves that the dead shapes (`Instr.deadShape`) are exactly the shapes in scope that have no
encoding: a dead shape has none at any placement (`deadShape_not_encodable`), and a live one with
literal constants has one at every placement (`encodable_of_not_deadShape`).
-/

public section

namespace KrakenASL

/-- The ledger is exactly the complement of the scope. -/
theorem knownGap_eq (i : Instr) : i.knownGap = !i.inScope := by
  obtain ⟨w, op⟩ := i
  -- Split each operand that `Instr.inScope` looks inside into all of its forms.
  cases op with
  | LDR _ src | LDRSW _ src => rcases src with ⟨_, ⟨_, _ | ⟨_ | _⟩⟩ | _⟩ | (_ | _) <;> rfl
  | STR _ a | LDRB _ a | STRB _ a | LDRH _ a | STRH _ a | LDRSB _ a | LDRSH _ a | PRFM _ a
  | LDP _ _ a | STP _ _ a | LDPSW _ _ a => rcases a with ⟨_, ⟨_, _ | ⟨_ | _⟩⟩ | _⟩ <;> rfl
  | ADD_e _ _ s | ADDS_e _ _ s | SUB_e _ _ s | SUBS_e _ _ s => cases s <;> rfl
  | _ => rfl

/-- Every instruction is in the encoder's scope or in the ledger of known gaps, with its reason. -/
theorem scope_total (i : Instr) : i.inScope = true ∨ i.knownGap = true := by
  rw [knownGap_eq]; cases i.inScope <;> simp

/-- No instruction is both in scope and in the ledger. -/
theorem knownGap_not_inScope (i : Instr) (h : i.knownGap = true) : i.inScope = false := by
  rw [knownGap_eq] at h; simpa using h

open Lean Meta in
/-- Split every operand of the instruction that `Instr.isEncodable` matches on into its
constructors (but not constants, which are recursive). -/
meta partial def destrGoal (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let names := [``ExtOrImmReg, ``ImmExpr, ``AddrExpr, ``AddrOff, ``ImmAddrExpr, ``Option,
    ``AddrOrLit, ``Kraken.AArch64.Literal, ``LitAddrExpr, ``UnscaledAddrExpr]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some n := t.getAppFn.constName? then
      if names.contains n then
        let gs ← g.cases d.fvarId
        return (← gs.toList.mapM fun s => destrGoal s.mvarId).flatten
  return [g]

open Lean Elab Tactic in
/-- `destr` splits the operands, as `destrGoal`. -/
elab "destr" : tactic => do
  let gs ← getGoals
  setGoals (← gs.mapM fun g => destrGoal g).flatten

theorem eq_false_of_not {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

theorem deadLit_val {fits : Int64 → Bool} {c : ConstExpr} {val : ConstExpr → Int64}
    (hv : ∀ n, val (.int64 n) = n) (h : c.deadLit fits = true) : fits (val c) = false := by
  cases c <;> simp_all [ConstExpr.deadLit]

theorem deadLit_branch {fits : Int64 → Bool} {c : ConstExpr} {val : ConstExpr → Int64}
    (h : c.deadLit fits = true) : fits (branchOffset val c) = false := by
  cases c <;> simp_all [ConstExpr.deadLit, branchOffset]

theorem deadLit_adrp {fits : Int64 → Bool} {c : ConstExpr} {val : ConstExpr → Int64}
    (h : c.deadLit fits = true) : fits (adrpOffset val c) = false := by
  cases c <;> simp_all [ConstExpr.deadLit, adrpOffset]

theorem tb_dead {b : Bool} {t : ConstExpr} {val : ConstExpr → Int64}
    (hd : (!b || t.deadLit (offsetFits 14)) = true) :
    (b && offsetFits 14 (branchOffset val t)) = false := by
  cases b
  · rfl
  · simp only [Bool.not_true, Bool.false_or] at hd
    simp [deadLit_branch hd]

theorem not_encodable_of_dead (i : Instr) (val : ConstExpr → Int64) (hv : ∀ n, val (.int64 n) = n)
    (hd : i.deadShape = true) : i.isEncodable val = false := by
  obtain ⟨w, op⟩ := i
  cases op <;> destr
  all_goals simp only [Instr.deadShape, AddrOff.dead, AddrOrLit.dead, ExtOrImmReg.deadAddSub,
    Bool.false_eq_true] at hd
  all_goals dsimp only [Instr.isEncodable, Instr.isEncodableRegN, Instr.isEncodablePrfm,
    Instr.isEncodablePair, Instr.isEncodableBarrier]
  all_goals first
    | (guard_hyp hd :~ ConstExpr.deadLit _ _ = true
       first
         | (guard_hyp hd :~ ConstExpr.deadLit (offsetFits _) _ = true; exact deadLit_branch hd)
         | (guard_hyp hd :~ ConstExpr.deadLit adrFits _ = true; exact deadLit_branch hd)
         | (guard_hyp hd :~ ConstExpr.deadLit adrpFits _ = true; exact deadLit_adrp hd)
         | exact deadLit_val hv hd)
    | (guard_hyp hd :~ (!_) = true
       exact eq_false_of_not hd)
    | exact tb_dead hd

theorem eq_true_of_not {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> simp_all

theorem lit_val {fits : Int64 → Bool} {c : ConstExpr} {val : ConstExpr → Int64}
    (hv : ∀ n, val (.int64 n) = n) (hl : c.isLit = true) (h : c.deadLit fits = false) :
    fits (val c) = true := by
  cases c <;> simp_all [ConstExpr.deadLit, ConstExpr.isLit]

theorem lit_branch {fits : Int64 → Bool} {c : ConstExpr} {val : ConstExpr → Int64}
    (hl : c.isLit = true) (h : c.deadLit fits = false) : fits (branchOffset val c) = true := by
  cases c <;> simp_all [ConstExpr.deadLit, ConstExpr.isLit, branchOffset]

theorem lit_adrp {fits : Int64 → Bool} {c : ConstExpr} {val : ConstExpr → Int64}
    (hl : c.isLit = true) (h : c.deadLit fits = false) : fits (adrpOffset val c) = true := by
  cases c <;> simp_all [ConstExpr.deadLit, ConstExpr.isLit, adrpOffset]

theorem tb_live {b : Bool} {t : ConstExpr} {val : ConstExpr → Int64} (hl : t.isLit = true)
    (hd : (!b || t.deadLit (offsetFits 14)) = false) :
    (b && offsetFits 14 (branchOffset val t)) = true := by
  cases b
  · simp at hd
  · simp only [Bool.not_true, Bool.false_or] at hd
    simp [lit_branch hl hd]

theorem encodable_of_live (i : Instr) (val : ConstExpr → Int64) (hv : ∀ n, val (.int64 n) = n)
    (hs : i.inScope = true) (hl : i.literalOnly = true) (hd : i.deadShape = false) :
    i.isEncodable val = true := by
  obtain ⟨w, op⟩ := i
  cases op <;> destr
  all_goals simp only [Instr.literalOnly, AddrOff.literalOnly, AddrOrLit.literalOnly,
    Bool.false_eq_true] at hl
  all_goals simp only [Instr.deadShape, AddrOff.dead, AddrOrLit.dead, ExtOrImmReg.deadAddSub] at hd
  all_goals dsimp only [Instr.isEncodable, Instr.isEncodableRegN, Instr.isEncodablePrfm,
    Instr.isEncodablePair, Instr.isEncodableBarrier]
  all_goals first
    | rfl
    | (guard_hyp hd :~ ConstExpr.deadLit (offsetFits _) _ = false; exact lit_branch hl hd)
    | (guard_hyp hd :~ ConstExpr.deadLit adrFits _ = false; exact lit_branch hl hd)
    | (guard_hyp hd :~ ConstExpr.deadLit adrpFits _ = false; exact lit_adrp hl hd)
    | (guard_hyp hd :~ ConstExpr.deadLit _ _ = false; exact lit_val hv hl hd)
    | (guard_hyp hd :~ (!_) = false; exact eq_true_of_not hd)
    | exact tb_live hl hd
    | (dsimp only [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair,
        Instr.inScopeBarrier] at hs
       exact absurd hs Bool.false_ne_true)

/-- A dead shape has no encoding under the headline's valuation, for every labelling and every
placement of the instruction. -/
theorem deadShape_not_encodable (i : Instr) (h : i.deadShape = true) :
    ∀ (_ : Kraken.Labels) (p : Std.Rco Int64), p.upper = p.lower + 4 →
      i.isEncodable (·.interp! p) = false :=
  fun _ _ _ => not_encodable_of_dead i _ (fun _ => rfl) h

/-- A shape in scope that is not dead, with literal constants only, has an encoding under the
headline's valuation, for every labelling and every placement of the instruction. -/
theorem encodable_of_not_deadShape (i : Instr) (hs : i.inScope = true) (hl : i.literalOnly = true)
    (h : i.deadShape = false) :
    ∀ (_ : Kraken.Labels) (p : Std.Rco Int64), p.upper = p.lower + 4 →
      i.isEncodable (·.interp! p) = true :=
  fun _ _ _ => encodable_of_live i _ (fun _ => rfl) hs hl h

end KrakenASL
