/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPair
public import LeanQbe.T.CleanCode
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

/-!
# AArch64 Shared Purity & Non-Pairing Predicates (`Arm64.IselPure`)

Leaf module (importing only `Arm64.IselPair` and `CleanCode`) providing:
1. Structural PC-independence predicates (`isPureCE`, `isPureExtOrImm`, `isPureAddrExpr`,
   `isPureUnscaledAddr`, `isPureLit`, `isPureAddrOrLit`, `isPureOp`, `isPureInstr`, `isPureDir`).
2. Bounded purity and non-pairing predicates (`PureIns`, `PureB`, `NonPair`) and closure lemmas.
3. Extensible `pure_instr` / `pure_ins_raw` / `pure_ins` tactic automation so each Arm64
   subsystem (`FrameLemmas`, `IselLemmas*`, `IselShiftLemmas`, `IselNarrowLemmas`,
   `IselCcmpLemmas`, `IselFlagHooksLemmas`, `IselBitfieldLemmas`, `IselExtOpsLemmas`) can
   co-locate its own `PureB` / `NonPair` proofs without import cycles or shared monoliths.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

@[expose] public section

open LeanQbe.T

/-! ## 1. Structural PC-Independence Predicates -/

def isPureCE : ConstExpr → Bool
  | .int64 _ => true
  | .add a b | .sub a b => isPureCE a && isPureCE b
  | .pg_hi21 a | .lo12 a => isPureCE a
  | .label _ | .before_current_instruction | .after_current_instruction => false

def isPureExtOrImm : ExtOrImmReg → Bool
  | .ext _ => true
  | .imm i => isPureCE i.imm

def isPureAddrExpr (a : AddrExpr) : Bool :=
  match a.off with
  | .reg _ => true
  | .imm i => isPureCE i.imm

def isPureUnscaledAddr (a : UnscaledAddrExpr) : Bool :=
  isPureCE a.imm

def isPureLit : Literal → Bool
  | .addr _ => false
  | .pool lp => isPureCE lp.expr

def isPureAddrOrLit : AddrOrLit → Bool
  | .addr a => isPureAddrExpr a
  | .lit l => isPureLit l

def isPureOp {w : RegWidth} : Operation w → Bool
  | .LDR _ src | .LDRSW _ src => isPureAddrOrLit src
  | .STR _ dst | .LDP _ _ dst | .STP _ _ dst | .LDRB _ dst | .STRB _ dst
  | .LDRSB _ dst | .LDRH _ dst | .STRH _ dst | .LDRSH _ dst | .LDPSW _ _ dst =>
    isPureAddrExpr dst
  | .LDUR _ dst | .STUR _ dst | .LDURB _ dst | .STURB _ dst | .LDURSB _ dst
  | .LDURH _ dst | .STURH _ dst | .LDURSH _ dst | .LDURSW _ dst =>
    isPureUnscaledAddr dst
  | .ADD_e _ _ src2 | .ADDS_e _ _ src2 | .SUB_e _ _ src2 | .SUBS_e _ _ src2 =>
    isPureExtOrImm src2
  | .AND_i _ _ imm | .ANDS_i _ _ imm | .ORR_i _ _ imm | .EOR_i _ _ imm
  | .MOVZ _ imm _ | .MOVK _ imm _ | .MOVN _ imm _ => isPureCE imm
  | .ADR _ _ | .ADRP _ _ | .B _ | .B_cond _ _ | .BL _ | .BLR _ | .BR _ | .RET _
  | .CBZ _ _ | .CBNZ _ _ | .TBZ _ _ _ | .TBNZ _ _ _ => false
  | _ => true

def isPureInstr (i : Instr) : Bool :=
  isPureOp i.operation

def isPureDir : Directive → Bool
  | .instr i => isPureInstr i
  | _ => false

/-! ## 2. `PureIns`, `PureB`, and `NonPair` Combinators -/

/-- Pure instruction list with length at most `bound`. -/
def PureIns (bound : Nat) (is : List Instr) : Prop :=
  is.length ≤ bound ∧ ∀ i ∈ is, isPureInstr i = true

/-- Pure directive list of length `< 2 ^ 64` (ready for `lift_local_fallsTo`). -/
def PureB (c : List Directive) : Prop :=
  c.length < 2 ^ 64 ∧ ∀ d ∈ c, isPureDir d = true

/-- Non-empty directive list containing no pair-memory instruction and not ending in a
`pairStep3?` middle instruction (`nonpair_infix_map`). -/
def NonPair (c : List Directive) : Prop :=
  c ≠ [] ∧ (∀ d ∈ c, isPairMemDir d = false) ∧
    ∀ (hne : c ≠ []), isPairMidDir (c.getLast hne) = false

theorem PureIns.mono {m n : Nat} {is : List Instr} (hmn : m ≤ n) (h : PureIns m is) :
    PureIns n is :=
  ⟨Nat.le_trans h.1 hmn, h.2⟩

theorem PureIns.bound {m : Nat} (n : Nat) {is : List Instr} (h : PureIns m is) (hmn : m ≤ n) :
    PureIns n is :=
  ⟨Nat.le_trans h.1 hmn, h.2⟩

theorem PureIns.pad {m : Nat} (n : Nat) {is : List Instr}
    (h : PureIns m is) (hmn : m ≤ n := by omega) : PureIns n is :=
  PureIns.mono hmn h

theorem PureIns.nil {n : Nat} : PureIns n [] :=
  ⟨Nat.zero_le _, fun _ h => by simp at h⟩

theorem PureIns.single {i : Instr} (hi : isPureInstr i = true) : PureIns 1 [i] :=
  ⟨by simp, fun x hx => by simp_all⟩

theorem PureIns.two {a b : Instr} (ha : isPureInstr a = true) (hb : isPureInstr b = true) :
    PureIns 2 [a, b] :=
  ⟨by simp, fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · simp_all⟩

theorem PureIns.cons {n : Nat} {i : Instr} {is : List Instr}
    (hi : isPureInstr i = true) (his : PureIns n is) :
    PureIns (n + 1) (i :: is) := by
  dsimp only [PureIns] at his ⊢
  refine ⟨by simp; omega, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact hi
  · exact his.2 x hmem

theorem PureIns.append {m n : Nat} {a b : List Instr}
    (ha : PureIns m a) (hb : PureIns n b) : PureIns (m + n) (a ++ b) := by
  dsimp only [PureIns] at ha hb ⊢
  refine ⟨by simp; omega, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h | h
  · exact ha.2 x h
  · exact hb.2 x h

theorem PureIns.of_bound {m n : Nat} {is : List Instr} (h : PureIns m is) (hmn : m ≤ n) :
    PureIns n is :=
  ⟨Nat.le_trans h.1 hmn, h.2⟩

theorem PureIns.emitClean {n : Nat} {is : List Instr} (h : PureIns n is)
    (hn : n < 2 ^ 64 := by decide) :
    PureB (emitClean is) := by
  dsimp only [PureIns] at h
  refine ⟨?_, fun d hd => ?_⟩
  · rw [LeanQbe.T.emitClean, List.length_map]; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact h.2 i hi

theorem PureB.of_emitCleanPair {α : Type} {f : Option (List Instr × α)} {n : Nat}
    {c : List Directive} {cl : α} (hres : emitCleanPair f = some (c, cl))
    (hf : ∀ ci cl', f = some (ci, cl') → PureIns n ci)
    (hn : n < 2 ^ 64 := by decide) : PureB c := by
  dsimp only [emitCleanPair] at hres
  rcases Option.map_eq_some_iff.mp hres with ⟨⟨ci, cl'⟩, hsome, hpair⟩
  cases hpair
  exact (hf ci cl' hsome).emitClean hn

theorem PureB.of_map3 {α β : Type} {f : Option (List Instr × α × β)} {n : Nat}
    {c : List Directive} {a : α} {b : β}
    (h : f.map (fun (ci, x, y) => (emitClean ci, x, y)) = some (c, a, b))
    (hf : ∀ ci x y, f = some (ci, x, y) → PureIns n ci) (hn : n < 2 ^ 64 := by decide) :
    PureB c := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, x, y⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
  exact (hf ci x y h1).emitClean hn

theorem PureB.of_map4 {α β γ : Type} {f : Option (List Instr × α × β × γ)} {n : Nat}
    {c : List Directive} {a : α} {b : β} {g : γ}
    (h : f.map (fun (ci, x, y, z) => (emitClean ci, x, y, z)) = some (c, a, b, g))
    (hf : ∀ ci x y z, f = some (ci, x, y, z) → PureIns n ci)
    (hn : n < 2 ^ 64 := by decide) : PureB c := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, x, y, z⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
  exact (hf ci x y z h1).emitClean hn

theorem NonPair.of_emitClean {is : List Instr} (hne : is ≠ [])
    (hnp : ∀ i ∈ is, isPairMemDir (.instr i) = false)
    (hlast : isPairMidDir (.instr (is.getLast hne)) = false) : NonPair (emitClean is) := by
  refine ⟨by simp [emitClean, hne], fun d hd => ?_, fun hne' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (by simpa [emitClean] using hd)
    exact hnp i hi
  · simpa [emitClean, List.getLast_map] using hlast

theorem NonPair.of_emitCleanPair {α : Type} {f : Option (List Instr × α)}
    {c : List Directive} {cl : α} (h : emitCleanPair f = some (c, cl))
    (hf : ∀ ci cl', f = some (ci, cl') →
      ∃ hne : ci ≠ [], (∀ i ∈ ci, isPairMemDir (.instr i) = false) ∧
        isPairMidDir (.instr (ci.getLast hne)) = false) :
    NonPair c := by
  dsimp only [emitCleanPair] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, h1, h2⟩
  cases h2
  obtain ⟨hne, hnp, hlast⟩ := hf ci cl' h1
  exact NonPair.of_emitClean hne hnp hlast

/-! ## 3. Extensible `pure_instr` / `pure_ins_raw` / `pure_ins` Automation -/

theorem empty_elim_pure {P : Prop} (e : Empty) : P := e.elim

theorem ex_peel_pure {α : Type _} {P : α → Prop} {Q : Prop}
    (h : ∃ x, P x) (hk : ∀ x, P x → Q) : Q :=
  let ⟨x, hx⟩ := h; hk x hx

theorem and_peel_pure {A B Q : Prop} (h : A ∧ B) (hk : A → B → Q) : Q :=
  hk h.1 h.2

syntax (name := pureInstrTac) "pure_instr" : tactic
syntax (name := pureInsRawTac) "pure_ins_raw" : tactic
syntax (name := pureInsTac) "pure_ins" (colGt ident)? : tactic

fc_recipe! pureInstrR := "first | rfl | assumption | (split <;> pure_instr)"
fc_recipe! pureInsRawR := "first | exact PureIns.nil (n := 0) | assumption \
  | (apply PureIns.single; pure_instr) | (apply PureIns.cons; pure_instr; pure_ins_raw) \
  | (apply PureIns.append <;> pure_ins_raw)"
fc_recipe! pureIns0R := "(try dsimp only [Prod.fst, Prod.snd] at *); \
  first | (apply empty_elim_pure; assumption) | contradiction \
        | (apply PureIns.of_bound; pure_ins_raw; omega) | (split <;> pure_ins)"
fc_recipe! pureIns1R (h) := "(try dsimp only [Prod.fst, Prod.snd] at *); \
  repeat' (first | (apply empty_elim_pure; assumption) | contradiction \
    | (apply PureIns.of_bound; pure_ins_raw; omega) | (subst $h; pure_ins) \
    | (apply ex_peel_pure $h; intro _ $h) \
    | (apply and_peel_pure $h; intro h_eq $h; try subst h_eq) \
    | (simp only [Bind.bind, Option.bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, \
         Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at $h) \
    | (split at $h) | (split <;> pure_ins $h))"
end

meta section
open Lean Elab Tactic
private def runPureRecipe (nm : Name) (args : Array Syntax := #[]) : TacticM Unit :=
  LeanQbe.T.FC.Ext.evalTacFrecipeImpl (mkIdent (`LeanQbe.T.Arm64 ++ nm)) args
@[tactic pureInstrTac] public def evalPureInstr : Tactic := fun _ => runPureRecipe `pureInstrR
@[tactic pureInsRawTac] public def evalPureInsRaw : Tactic := fun _ => runPureRecipe `pureInsRawR
@[tactic pureInsTac] public def evalPureIns : Tactic := fun s =>
  if s[1].isNone then runPureRecipe `pureIns0R else runPureRecipe `pureIns1R #[s[1][0]]
end

end LeanQbe.T.Arm64
