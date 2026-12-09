/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Compile
public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Lower
public import LeanQbe.T.Flat
import LeanQbe.T.FastInterp.RB64.CompileLemmasCode
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.EnvRelLemmas

/-!
# Instruction-Level Well-Formedness and `privOk` Invariants (`WfLemmasOp`)

Proves that every instruction list emitted by `QbeToRB64.{emitOp, emitLoad, emitStore, emitRet,
emitJumpMoves, emitArgsTo}` satisfies:
* `RB64.Instr.wf` (slot bounds `< numSlots`, shift bounds `< 64` / `< 32`, target/call bounds),
* `RB64.Instr.privFree` (all slots `< privBase`) EXCEPT for `emitCmpRR` signed sub-64 (`8/16/32`),
  which emits an exact `IsW2pSeq` (`W2'`) window sequence recognized by `RB64.tryWindow`.
* `NoTgts` (zero branch/jump targets) for all non-control-flow emitters.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. Core Predicates (`ArgInScope`, `NoTgts`, `AllWfPrivFree`, `IsW2pSeq`) -/

/-- Every instruction in `xs` emits no branch/jump target (`tgt? = none`). -/
@[expose] def NoTgts (xs : List RB64.Instr) : Prop :=
  ∀ ins ∈ xs, ins.tgt? = none

/-- Every instruction in `xs` is both well-formed (`Instr.wf`) and private-slot-free
(`Instr.privFree`) inside `caller`. -/
@[expose] def AllWfPrivFree (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (xs : List RB64.Instr) : Prop :=
  ∀ ins ∈ xs, ins.wf fns caller = true ∧ ins.privFree fns caller = true

/-- Combined no-targets + `AllWfPrivFree` property for non-control-flow instruction slices. -/
abbrev WfPrivNoTgts (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (xs : List RB64.Instr) : Prop :=
  NoTgts xs ∧ AllWfPrivFree fns caller xs

/-- Exact 3- or 4-instruction `W2'` signed reg-reg comparison sequence emitted by `emitCmpRR`
for width `8`, `16`, or `32` using `caller.privBase` as the second sign-extension scratch slot. -/
@[expose] def IsW2pSeq (caller : RB64.FnInfo) (xs : List RB64.Instr) : Prop :=
  ∃ (sext : Slot → Slot → RB64.Instr) (d sa sb : Slot),
    (sext = RB64.Instr.sextb ∨ sext = RB64.Instr.sexth ∨ sext = RB64.Instr.sextw) ∧
    d.toNat < caller.privBase.toNat ∧
    sa.toNat < caller.privBase.toNat ∧
    sb.toNat < caller.privBase.toNat ∧
    d ≠ sb ∧
    (xs = [sext d sa, sext caller.privBase sb, .slt d d caller.privBase] ∨
     xs = [sext d sa, sext caller.privBase sb, .slt d caller.privBase d] ∨
     xs = [sext d sa, sext caller.privBase sb, .slt d d caller.privBase, .xori d d 1] ∨
     xs = [sext d sa, sext caller.privBase sb, .slt d caller.privBase d, .xori d d 1])

/-- Combined `emitOp` invariant: no branch targets, and either `AllWfPrivFree` or `IsW2pSeq`. -/
abbrev OpWfPriv (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (xs : List RB64.Instr) : Prop :=
  NoTgts xs ∧ (AllWfPrivFree fns caller xs ∨ IsW2pSeq caller xs)

/-- An `Arg K t` has its variable index strictly below `depth`. -/
@[expose] def ArgInScope (depth : Nat) {t : Ty} : Arg K t → Prop
  | .var i => i < depth
  | .imm _ => True

/-- Every `Arg K` in a tuple has its variable index strictly below `depth`. -/
@[expose] def ArgsInScope (depth : Nat) : {ts : List Ty} → Tup (Arg K) ts → Prop
  | [], () => True
  | _ :: _, (a, as) => ArgInScope depth a ∧ ArgsInScope depth as

theorem argInScope_of_checkArg {Γ : List Ty} {t : Ty} {a : Arg K t}
    (h : checkArg Γ t a = true) : ArgInScope Γ.length a := by
  cases a with
  | imm _ => trivial
  | var i =>
    dsimp only [checkArg] at h
    rw [listGet?_eq_getElem?] at h
    cases hg : Γ[i]? with
    | none => rw [hg] at h; cases h
    | some _ =>
      exact Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hg; cases hg)

theorem argsInScope_of_checkArgs {Γ : List Ty} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true → ArgsInScope Γ.length args
  | [], (), _ => trivial
  | _ :: _, (_, _), h => by
    simp only [checkArgs, Bool.and_eq_true] at h
    exact ⟨argInScope_of_checkArg h.1, argsInScope_of_checkArgs h.2⟩

theorem noTgts_nil : NoTgts [] := fun _ h => by cases h

theorem allWfPrivFree_nil {fns : Array RB64.FnInfo} {caller : RB64.FnInfo} :
    AllWfPrivFree fns caller [] := fun _ h => by cases h

theorem noTgts_append {xs ys : List RB64.Instr} (hx : NoTgts xs) (hy : NoTgts ys) :
    NoTgts (xs ++ ys) := fun ins hmem =>
  (List.mem_append.mp hmem).elim (hx ins) (hy ins)

theorem allWfPrivFree_append {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {xs ys : List RB64.Instr}
    (hx : AllWfPrivFree fns caller xs) (hy : AllWfPrivFree fns caller ys) :
    AllWfPrivFree fns caller (xs ++ ys) := fun ins hmem =>
  (List.mem_append.mp hmem).elim (hx ins) (hy ins)

theorem wfPrivNoTgts_nil {fns : Array RB64.FnInfo} {caller : RB64.FnInfo} :
    WfPrivNoTgts fns caller [] := ⟨noTgts_nil, allWfPrivFree_nil⟩

theorem wfPrivNoTgts_append {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {xs ys : List RB64.Instr}
    (hx : WfPrivNoTgts fns caller xs) (hy : WfPrivNoTgts fns caller ys) :
    WfPrivNoTgts fns caller (xs ++ ys) :=
  ⟨noTgts_append hx.1 hy.1, allWfPrivFree_append hx.2 hy.2⟩

theorem wfPrivNoTgts_singleton {fns : Array RB64.FnInfo} {caller : RB64.FnInfo} {ins : RB64.Instr}
    (ht : ins.tgt? = none) (hw : ins.wf fns caller = true) (hp : ins.privFree fns caller = true) :
    WfPrivNoTgts fns caller [ins] :=
  ⟨fun _ h => by simp only [List.mem_singleton] at h; subst h; exact ht,
   fun _ h => by simp only [List.mem_singleton] at h; subst h; exact ⟨hw, hp⟩⟩

theorem wfPrivNoTgts_cons {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {ins : RB64.Instr} {xs : List RB64.Instr}
    (ht : ins.tgt? = none) (hw : ins.wf fns caller = true) (hp : ins.privFree fns caller = true)
    (hxs : WfPrivNoTgts fns caller xs) :
    WfPrivNoTgts fns caller (ins :: xs) :=
  ⟨fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ht) (hxs.1 _),
   fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ⟨hw, hp⟩) (hxs.2 _)⟩

theorem opWfPriv_of_wfPrivNoTgts {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {xs : List RB64.Instr} (h : WfPrivNoTgts fns caller xs) :
    OpWfPriv fns caller xs :=
  ⟨h.1, Or.inl h.2⟩

theorem isW2pSeq_wf_noTgts {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat)
    {xs : List RB64.Instr} (hw : IsW2pSeq caller xs) :
    NoTgts xs ∧ ∀ ins ∈ xs, ins.wf fns caller = true := by
  rcases hw with ⟨sext, d, sa, sb, hsext, hd, hsa, hsb, _, hxs⟩
  have hsext_wf : ∀ x y, x.toNat < caller.numSlots.toNat → y.toNat < caller.numSlots.toNat →
      (sext x y).tgt? = none ∧ (sext x y).wf fns caller = true := by
    intro x y hx hy
    rcases hsext with rfl | rfl | rfl <;>
      exact ⟨rfl, by (try dsimp only); simp only [RB64.Instr.wf,
        Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hx, hy⟩⟩
  have h0 := hsext_wf d sa (by omega) (by omega)
  have h1 := hsext_wf caller.privBase sb hpb (by omega)
  rcases hxs with rfl | rfl | rfl | rfl <;>
    (constructor <;> intro ins hmem <;> simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hmem)
  · rcases hmem with rfl | rfl | rfl; exact h0.1; exact h1.1; rfl
  · rcases hmem with rfl | rfl | rfl
    · exact h0.2
    · exact h1.2
    · simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega
  · rcases hmem with rfl | rfl | rfl; exact h0.1; exact h1.1; rfl
  · rcases hmem with rfl | rfl | rfl
    · exact h0.2
    · exact h1.2
    · simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega
  · rcases hmem with rfl | rfl | rfl | rfl; exact h0.1; exact h1.1; rfl; rfl
  · rcases hmem with rfl | rfl | rfl | rfl
    · exact h0.2
    · exact h1.2
    · simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega
    · simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega
  · rcases hmem with rfl | rfl | rfl | rfl; exact h0.1; exact h1.1; rfl; rfl
  · rcases hmem with rfl | rfl | rfl | rfl
    · exact h0.2
    · exact h1.2
    · simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega
    · simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega

/-! ## 2. Slot-Bound Arithmetic & Single-Instruction Helpers -/

private theorem slotOf_lt_pb {depth i pb : Nat} (hi : i < depth) (hdp : depth ≤ pb)
    (h65 : pb < 65536) : (slotOf depth i).toNat < pb := by
  have := (slotOf_toNat hi (by omega)).2
  omega

private theorem u16_lt {k bound : Nat} (hk : k < bound) (h65 : bound < 65536) :
    (UInt16.ofNat k).toNat < bound := by
  rw [u16_toNat_ofNat_lt (by omega)]; exact hk

private theorem u8_lt_64 {n : Nat} (hn : n < 64) : (UInt8.ofNat n).toNat < 64 := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hn

private theorem materializeArg_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth scratch : Nat) {t : Ty} (a : Arg K t)
    (hin : ArgInScope depth a) (hd : depth ≤ caller.privBase.toNat)
    (hsc : scratch < caller.privBase.toNat) :
    let (pre, s, sc) := QbeToRB64.materializeArg depth scratch a
    WfPrivNoTgts fns caller pre ∧
    s.toNat < caller.privBase.toNat ∧
    sc = scratch + argImmCost a ∧
    sc ≤ scratch + 1 := by
  cases a with
  | var i =>
    dsimp only [QbeToRB64.materializeArg, argImmCost]
    exact ⟨wfPrivNoTgts_nil, slotOf_lt_pb hin hd (by omega), rfl, by omega⟩
  | imm c =>
    dsimp only [QbeToRB64.materializeArg, argImmCost]
    have hsl := u16_lt hsc (by omega)
    exact ⟨wfPrivNoTgts_singleton rfl
        (by simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega),
      hsl, rfl, Nat.le_refl _⟩

private theorem emitSrcMove_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat)
    {d : Slot} {src : JumpSrc}
    (hd : d.toNat < caller.privBase.toNat)
    (hsrc : ∀ s, src = .slot s → s.toNat < caller.privBase.toNat) :
    (QbeToRB64.emitSrcMove d src).tgt? = none ∧
    (QbeToRB64.emitSrcMove d src).wf fns caller = true ∧
    (QbeToRB64.emitSrcMove d src).privFree fns caller = true := by
  cases src with
  | slot s =>
    have hs := hsrc s rfl
    exact ⟨rfl,
      by simp only [QbeToRB64.emitSrcMove, RB64.Instr.wf,
        Bool.and_eq_true, decide_eq_true_eq]; omega,
      by simp only [QbeToRB64.emitSrcMove, RB64.Instr.privFree,
        Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  | imm _ =>
    exact ⟨rfl,
      by simp only [QbeToRB64.emitSrcMove, RB64.Instr.wf, decide_eq_true_eq]; omega,
      by simp only [QbeToRB64.emitSrcMove, RB64.Instr.privFree, decide_eq_true_eq]; omega⟩

private theorem emitMoveArg_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a : Arg K t)
    (hin : ArgInScope depth a) (hd : depth + 1 ≤ caller.privBase.toNat) :
    WfPrivNoTgts fns caller (QbeToRB64.emitMoveArg depth a) := by
  have hm := emitSrcMove_wf (fns := fns) hpb (d := UInt16.ofNat depth)
    (src := jumpSrcOfArg depth a) (u16_lt (by omega) (by omega)) (by
      intro s hs
      cases a with
      | var i =>
        dsimp only [jumpSrcOfArg] at hs; injection hs with h; subst h
        exact slotOf_lt_pb hin (by omega) (by omega)
      | imm _ => cases hs)
  exact wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2

private theorem emitUnary_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a : Arg K t) (mk : Slot → Slot → RB64.Instr)
    (hin : ArgInScope depth a) (hd : depth + 1 ≤ caller.privBase.toNat)
    (hmk : ∀ d sa, d.toNat < caller.privBase.toNat → sa.toNat < caller.privBase.toNat →
      (mk d sa).tgt? = none ∧ (mk d sa).wf fns caller = true ∧
      (mk d sa).privFree fns caller = true) :
    WfPrivNoTgts fns caller (QbeToRB64.emitUnary depth a mk) := by
  have hmat := materializeArg_wf (fns := fns) hpb h65 depth depth a hin (by omega) (by omega)
  have hm := hmk (UInt16.ofNat depth) _ (u16_lt (by omega) (by omega)) hmat.2.1
  exact wfPrivNoTgts_append hmat.1 (wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2)

private theorem emitBinComm_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt64 → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 1 ≤ caller.privBase.toNat)
    (hRR : ∀ d x y, d.toNat < caller.privBase.toNat → x.toNat < caller.privBase.toNat →
      y.toNat < caller.privBase.toNat →
      (mkRR d x y).tgt? = none ∧ (mkRR d x y).wf fns caller = true ∧
      (mkRR d x y).privFree fns caller = true)
    (hRI : ∀ d x imm, d.toNat < caller.privBase.toNat → x.toNat < caller.privBase.toNat →
      (mkRI d x imm).tgt? = none ∧ (mkRI d x imm).wf fns caller = true ∧
      (mkRI d x imm).privFree fns caller = true) :
    WfPrivNoTgts fns caller (QbeToRB64.emitBinComm depth a b mkRR mkRI) := by
  have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
  cases a with
  | var i =>
    have hi := slotOf_lt_pb ha (by omega : depth ≤ caller.privBase.toNat) (by omega)
    cases b with
    | var j =>
      have hj := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
      have hm := hRR _ _ _ hdl hi hj
      exact wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2
    | imm c =>
      have hm := hRI _ _ (encVal c) hdl hi
      exact wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2
  | imm c1 =>
    cases b with
    | var j =>
      have hj := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
      have hm := hRI _ _ (encVal c1) hdl hj
      exact wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2
    | imm c2 =>
      have hm := hRI _ _ (encVal c2) hdl hdl
      exact wfPrivNoTgts_cons rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
        (wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2)

private theorem emitSubW_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a b : Arg K t) (is32 : Bool)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 1 ≤ caller.privBase.toNat) :
    WfPrivNoTgts fns caller (QbeToRB64.emitSubW depth a b is32) := by
  have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
  cases a with
  | var i =>
    have hi := slotOf_lt_pb ha (by omega : depth ≤ caller.privBase.toNat) (by omega)
    cases b with
    | var j =>
      have hj := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
      cases is32 <;> dsimp only [QbeToRB64.emitSubW] <;> exact wfPrivNoTgts_singleton rfl
        (by simp only [Bool.false_eq_true, ↓reduceIte, RB64.Instr.wf,
          Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by simp only [Bool.false_eq_true, ↓reduceIte, RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega)
    | imm c =>
      cases is32 <;> dsimp only [QbeToRB64.emitSubW] <;> exact wfPrivNoTgts_singleton rfl
        (by simp only [Bool.false_eq_true, ↓reduceIte, RB64.Instr.wf,
          Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by simp only [Bool.false_eq_true, ↓reduceIte, RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega)
  | imm c1 =>
    cases b with
    | var j =>
      have hj := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
      dsimp only [QbeToRB64.emitSubW]
      split
      · exact wfPrivNoTgts_singleton rfl
          (by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
          (by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega)
      · cases is32 <;> exact wfPrivNoTgts_cons rfl
          (by simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
          (by simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
          (wfPrivNoTgts_singleton rfl
            (by simp only [Bool.false_eq_true, ↓reduceIte, RB64.Instr.wf,
              Bool.and_eq_true, decide_eq_true_eq]; omega)
            (by simp only [Bool.false_eq_true, ↓reduceIte, RB64.Instr.privFree,
              Bool.and_eq_true, decide_eq_true_eq]; omega))
    | imm c2 =>
      cases is32 <;> dsimp only [QbeToRB64.emitSubW] <;> exact wfPrivNoTgts_cons rfl
        (by simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
        (wfPrivNoTgts_singleton rfl
          (by simp only [Bool.false_eq_true, ↓reduceIte, RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega)
          (by simp only [Bool.false_eq_true, ↓reduceIte, RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega))

private theorem emitShiftFixed_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth n : Nat) (hn : 0 < n) (a b : Arg K (.bits n))
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt8 → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 1 ≤ caller.privBase.toNat)
    (hRR : ∀ d x y, d.toNat < caller.privBase.toNat → x.toNat < caller.privBase.toNat →
      y.toNat < caller.privBase.toNat →
      (mkRR d x y).tgt? = none ∧ (mkRR d x y).wf fns caller = true ∧
      (mkRR d x y).privFree fns caller = true)
    (hRI : ∀ d x amt, d.toNat < caller.privBase.toNat → x.toNat < caller.privBase.toNat →
      amt.toNat < n →
      (mkRI d x amt).tgt? = none ∧ (mkRI d x amt).wf fns caller = true ∧
      (mkRI d x amt).privFree fns caller = true) :
    WfPrivNoTgts fns caller (QbeToRB64.emitShiftFixed depth n a b mkRR mkRI) := by
  have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
  have hmod : ∀ (c : BitVec n), (UInt8.ofNat (c.toNat % n)).toNat < n := fun c => by
    rw [UInt8.toNat_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hn)
  cases a with
  | var i =>
    have hi := slotOf_lt_pb ha (by omega : depth ≤ caller.privBase.toNat) (by omega)
    cases b with
    | var j =>
      have hj := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
      have hm := hRR _ _ _ hdl hi hj
      exact wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2
    | imm c =>
      have hm := hRI _ _ _ hdl hi (hmod c)
      exact wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2
  | imm c1 =>
    cases b with
    | var j =>
      have hj := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
      have hm := hRR _ _ _ hdl hdl hj
      exact wfPrivNoTgts_cons rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
        (wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2)
    | imm c2 =>
      have hm := hRI _ _ _ hdl hdl (hmod c2)
      exact wfPrivNoTgts_cons rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
        (wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2)

private theorem emitBinNoImm_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2)
    (mkRR : Slot → Slot → Slot → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 2 ≤ caller.privBase.toNat)
    (hRR : ∀ d x y, d.toNat < caller.privBase.toNat → x.toNat < caller.privBase.toNat →
      y.toNat < caller.privBase.toNat →
      (mkRR d x y).tgt? = none ∧ (mkRR d x y).wf fns caller = true ∧
      (mkRR d x y).privFree fns caller = true) :
    WfPrivNoTgts fns caller (QbeToRB64.emitBinNoImm depth a b mkRR) := by
  have hm1 := materializeArg_wf (fns := fns) hpb h65 depth depth a ha (by omega) (by omega)
  rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre1, sa, sc1⟩
  rw [h1] at hm1
  have hm2 := materializeArg_wf (fns := fns) hpb h65 depth sc1 b hb (by omega) (by omega)
  rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb, sc2⟩
  rw [h2] at hm2
  have hm := hRR (UInt16.ofNat depth) sa sb (u16_lt (by omega) (by omega)) hm1.2.1 hm2.2.1
  dsimp only [QbeToRB64.emitBinNoImm]; rw [h1, h2]
  exact wfPrivNoTgts_append (wfPrivNoTgts_append hm1.1 hm2.1)
    (wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2)

private theorem emitBin2_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a b : Arg K t)
    (mk : Slot → Slot → Slot → Slot → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 2 ≤ caller.privBase.toNat)
    (hmk : ∀ d0 d1 x y, d0.toNat < caller.privBase.toNat → d1.toNat < caller.privBase.toNat →
      x.toNat < caller.privBase.toNat → y.toNat < caller.privBase.toNat →
      (mk d0 d1 x y).tgt? = none ∧ (mk d0 d1 x y).wf fns caller = true ∧
      (mk d0 d1 x y).privFree fns caller = true) :
    WfPrivNoTgts fns caller (QbeToRB64.emitBin2 depth a b mk) := by
  have hm1 := materializeArg_wf (fns := fns) hpb h65 depth depth a ha (by omega) (by omega)
  rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre1, sa, sc1⟩
  rw [h1] at hm1
  have hm2 := materializeArg_wf (fns := fns) hpb h65 depth sc1 b hb (by omega) (by omega)
  rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb, sc2⟩
  rw [h2] at hm2
  have hm := hmk (UInt16.ofNat depth) (UInt16.ofNat (depth + 1)) sa sb
    (u16_lt (by omega) (by omega)) (u16_lt (by omega) (by omega)) hm1.2.1 hm2.2.1
  dsimp only [QbeToRB64.emitBin2]; rw [h1, h2]
  exact wfPrivNoTgts_append (wfPrivNoTgts_append hm1.1 hm2.1)
    (wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2)

private theorem emitTern_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (mk : Slot → Slot → Slot → Slot → RB64.Instr)
    (h0 : ArgInScope depth a0) (h1 : ArgInScope depth a1) (h2 : ArgInScope depth a2)
    (hd : depth + 3 ≤ caller.privBase.toNat)
    (hmk : ∀ d x y z, d.toNat < caller.privBase.toNat → x.toNat < caller.privBase.toNat →
      y.toNat < caller.privBase.toNat → z.toNat < caller.privBase.toNat →
      (mk d x y z).tgt? = none ∧ (mk d x y z).wf fns caller = true ∧
      (mk d x y z).privFree fns caller = true) :
    WfPrivNoTgts fns caller (QbeToRB64.emitTern depth a0 a1 a2 mk) := by
  have hm0 := materializeArg_wf (fns := fns) hpb h65 depth depth a0 h0 (by omega) (by omega)
  rcases he0 : QbeToRB64.materializeArg depth depth a0 with ⟨pre0, s0, sc1⟩
  rw [he0] at hm0
  have hm1 := materializeArg_wf (fns := fns) hpb h65 depth sc1 a1 h1 (by omega) (by omega)
  rcases he1 : QbeToRB64.materializeArg depth sc1 a1 with ⟨pre1, s1, sc2⟩
  rw [he1] at hm1
  have hm2 := materializeArg_wf (fns := fns) hpb h65 depth sc2 a2 h2 (by omega) (by omega)
  rcases he2 : QbeToRB64.materializeArg depth sc2 a2 with ⟨pre2, s2, sc3⟩
  rw [he2] at hm2
  have hm := hmk (UInt16.ofNat depth) s0 s1 s2 (u16_lt (by omega) (by omega))
    hm0.2.1 hm1.2.1 hm2.2.1
  dsimp only [QbeToRB64.emitTern]; rw [he0, he1, he2]
  exact wfPrivNoTgts_append (wfPrivNoTgts_append (wfPrivNoTgts_append hm0.1 hm1.1) hm2.1)
    (wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2)

private theorem emitTern2_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (mk : Slot → Slot → Slot → Slot → Slot → RB64.Instr)
    (h0 : ArgInScope depth a0) (h1 : ArgInScope depth a1) (h2 : ArgInScope depth a2)
    (hd : depth + 3 ≤ caller.privBase.toNat)
    (hmk : ∀ d0 d1 x y z, d0.toNat < caller.privBase.toNat → d1.toNat < caller.privBase.toNat →
      x.toNat < caller.privBase.toNat → y.toNat < caller.privBase.toNat →
      z.toNat < caller.privBase.toNat →
      (mk d0 d1 x y z).tgt? = none ∧ (mk d0 d1 x y z).wf fns caller = true ∧
      (mk d0 d1 x y z).privFree fns caller = true) :
    WfPrivNoTgts fns caller (QbeToRB64.emitTern2 depth a0 a1 a2 mk) := by
  have hm0 := materializeArg_wf (fns := fns) hpb h65 depth depth a0 h0 (by omega) (by omega)
  rcases he0 : QbeToRB64.materializeArg depth depth a0 with ⟨pre0, s0, sc1⟩
  rw [he0] at hm0
  have hm1 := materializeArg_wf (fns := fns) hpb h65 depth sc1 a1 h1 (by omega) (by omega)
  rcases he1 : QbeToRB64.materializeArg depth sc1 a1 with ⟨pre1, s1, sc2⟩
  rw [he1] at hm1
  have hm2 := materializeArg_wf (fns := fns) hpb h65 depth sc2 a2 h2 (by omega) (by omega)
  rcases he2 : QbeToRB64.materializeArg depth sc2 a2 with ⟨pre2, s2, sc3⟩
  rw [he2] at hm2
  have hm := hmk (UInt16.ofNat depth) (UInt16.ofNat (depth + 1)) s0 s1 s2
    (u16_lt (by omega) (by omega)) (u16_lt (by omega) (by omega))
    hm0.2.1 hm1.2.1 hm2.2.1
  dsimp only [QbeToRB64.emitTern2]; rw [he0, he1, he2]
  exact wfPrivNoTgts_append (wfPrivNoTgts_append (wfPrivNoTgts_append hm0.1 hm1.1) hm2.1)
    (wfPrivNoTgts_singleton hm.1 hm.2.1 hm.2.2)

private theorem emitSextFixed_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat)
    {tmp src : Slot} {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64)
    (htmp : tmp.toNat < caller.privBase.toNat) (hsrc : src.toNat < caller.privBase.toNat) :
    let (pre, s) := QbeToRB64.emitSextFixed tmp src w
    WfPrivNoTgts fns caller pre ∧ s.toNat < caller.privBase.toNat := by
  dsimp only [QbeToRB64.emitSextFixed]
  split
  · exact ⟨wfPrivNoTgts_nil, hsrc⟩
  · split
    · exact ⟨wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega), htmp⟩
    · split
      · exact ⟨wfPrivNoTgts_singleton rfl
          (by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega)
          (by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega), htmp⟩
      · split
        · exact ⟨wfPrivNoTgts_singleton rfl
            (by (try dsimp only); simp only [RB64.Instr.wf,
              Bool.and_eq_true, decide_eq_true_eq]; omega)
            (by (try dsimp only); simp only [RB64.Instr.privFree,
              Bool.and_eq_true, decide_eq_true_eq]; omega), htmp⟩
        · have hsh : (UInt8.ofNat (64 - w)).toNat < 64 := u8_lt_64 (by omega)
          exact ⟨wfPrivNoTgts_cons rfl
              (by (try dsimp only); simp only [RB64.Instr.wf,
                Bool.and_eq_true, decide_eq_true_eq]; omega)
              (by (try dsimp only); simp only [RB64.Instr.privFree,
                Bool.and_eq_true, decide_eq_true_eq]; omega)
              (wfPrivNoTgts_singleton rfl
                (by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
                (by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)),
            htmp⟩

private theorem emitMaskTo_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat)
    {d : Slot} (n : Nat) (hd : d.toNat < caller.privBase.toNat) :
    WfPrivNoTgts fns caller (QbeToRB64.emitMaskTo d n) := by
  dsimp only [QbeToRB64.emitMaskTo]
  split; · exact wfPrivNoTgts_nil
  split
  · exact wfPrivNoTgts_singleton rfl
      (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
      (by (try dsimp only); simp only [RB64.Instr.privFree,
        Bool.and_eq_true, decide_eq_true_eq]; omega)
  split
  · exact wfPrivNoTgts_singleton rfl
      (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
      (by (try dsimp only); simp only [RB64.Instr.privFree,
        Bool.and_eq_true, decide_eq_true_eq]; omega)
  exact wfPrivNoTgts_singleton rfl
    (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
    (by (try dsimp only); simp only [RB64.Instr.privFree,
      Bool.and_eq_true, decide_eq_true_eq]; omega)

/-! ## 3. Comparisons (`emitCmpRI`, `emitCmpRR`, `emitCmp`) -/

private theorem emitCmpRI_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth w : Nat) (hw : w ≤ 64) (o : CmpOp) (sa : Slot) (rawImm : UInt64)
    (hd : depth + 1 ≤ caller.privBase.toNat) (hsa : sa.toNat < caller.privBase.toNat) :
    WfPrivNoTgts fns caller (QbeToRB64.emitCmpRI depth o w sa rawImm) := by
  have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
  dsimp only [QbeToRB64.emitCmpRI]
  split
  · cases o <;> dsimp only
    all_goals try split
    all_goals
      refine ⟨fun ins h => ?_, fun ins h => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;>
          exact ⟨by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; try omega,
            by (try dsimp only); simp only [RB64.Instr.privFree,
              Bool.and_eq_true, decide_eq_true_eq]; try omega⟩
  · split
    · exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
    · rename_i hne0
      have hw0 : 0 < w := Nat.pos_of_ne_zero (by simpa using hne0)
      have hse := emitSextFixed_wf (fns := fns) hpb hw0 hw hdl hsa
      have hta := hse.2
      cases o <;> dsimp only
      all_goals try split
      all_goals
        first
        | exact wfPrivNoTgts_singleton rfl
            (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; try omega)
            (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; try omega)
        | (refine wfPrivNoTgts_append hse.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
           · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
             rcases h with rfl | rfl <;> rfl
           · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
             rcases h with rfl | rfl <;>
               exact ⟨by (try dsimp only); simp only [RB64.Instr.wf,
                 Bool.and_eq_true, decide_eq_true_eq]; omega,
                 by (try dsimp only); simp only [RB64.Instr.privFree,
                   Bool.and_eq_true, decide_eq_true_eq]; omega⟩)

private theorem emitCmpRR_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth w : Nat) (hw : w ≤ 64) (o : CmpOp) (sa sb : Slot)
    (hd : depth + 2 ≤ caller.privBase.toNat)
    (hsa : sa.toNat < caller.privBase.toNat) (hsb : sb.toNat < caller.privBase.toNat)
    (hdsb : UInt16.ofNat depth ≠ sb) :
    OpWfPriv fns caller (QbeToRB64.emitCmpRR depth caller.privBase.toNat o w sa sb) := by
  have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
  have hdl1 := u16_lt (by omega : depth + 1 < caller.privBase.toNat) (by omega)
  dsimp only [QbeToRB64.emitCmpRR]
  split
  · refine ⟨?_, Or.inl ?_⟩
    · cases o <;> intro ins h <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
         rcases h with rfl | rfl <;> rfl)
    · cases o <;> intro ins h <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
         rcases h with rfl | rfl <;>
           exact ⟨by (try dsimp only); simp only [RB64.Instr.wf,
             Bool.and_eq_true, decide_eq_true_eq]; try omega,
             by (try dsimp only); simp only [RB64.Instr.privFree,
               Bool.and_eq_true, decide_eq_true_eq]; try omega⟩)
  · split
    · exact opWfPriv_of_wfPrivNoTgts (wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega))
    · rename_i hsg hne0
      have hw0 : 0 < w := Nat.pos_of_ne_zero (by simpa using hne0)
      by_cases hw8 : w = 8 ∨ w = 16 ∨ w = 32
      · have hwCond : (w == 8 || w == 16 || w == 32) = true := by
          rcases hw8 with rfl | rfl | rfl <;> decide
        have hpbEq : UInt16.ofNat caller.privBase.toNat = caller.privBase := by
          apply UInt16.toNat.inj; rw [u16_toNat_ofNat_lt (by omega)]
        simp only [hwCond, ↓reduceIte, hpbEq]
        refine (fun hW2p => ⟨(isW2pSeq_wf_noTgts (fns := fns) hpb hW2p).1, Or.inr hW2p⟩) ?_
        rcases hw8 with rfl | rfl | rfl
        · cases o with
          | eq | ne | ult | ule | ugt | uge => simp [QbeToRB64.isSignedCmp] at hsg
          | slt => exact ⟨RB64.Instr.sextb, _, sa, sb, Or.inl rfl, hdl, hsa, hsb, hdsb, Or.inl rfl⟩
          | sgt => exact ⟨RB64.Instr.sextb, _, sa, sb, Or.inl rfl, hdl, hsa, hsb, hdsb,
            Or.inr (Or.inl rfl)⟩
          | sge => exact ⟨RB64.Instr.sextb, _, sa, sb, Or.inl rfl, hdl, hsa, hsb, hdsb,
            Or.inr (Or.inr (Or.inl rfl))⟩
          | sle => exact ⟨RB64.Instr.sextb, _, sa, sb, Or.inl rfl, hdl, hsa, hsb, hdsb,
            Or.inr (Or.inr (Or.inr rfl))⟩
        · cases o with
          | eq | ne | ult | ule | ugt | uge => simp [QbeToRB64.isSignedCmp] at hsg
          | slt => exact ⟨RB64.Instr.sexth, _, sa, sb, Or.inr (Or.inl rfl), hdl, hsa, hsb, hdsb,
            Or.inl rfl⟩
          | sgt => exact ⟨RB64.Instr.sexth, _, sa, sb, Or.inr (Or.inl rfl), hdl, hsa, hsb, hdsb,
            Or.inr (Or.inl rfl)⟩
          | sge => exact ⟨RB64.Instr.sexth, _, sa, sb, Or.inr (Or.inl rfl), hdl, hsa, hsb, hdsb,
            Or.inr (Or.inr (Or.inl rfl))⟩
          | sle => exact ⟨RB64.Instr.sexth, _, sa, sb, Or.inr (Or.inl rfl), hdl, hsa, hsb, hdsb,
            Or.inr (Or.inr (Or.inr rfl))⟩
        · cases o with
          | eq | ne | ult | ule | ugt | uge => simp [QbeToRB64.isSignedCmp] at hsg
          | slt => exact ⟨RB64.Instr.sextw, _, sa, sb, Or.inr (Or.inr rfl), hdl, hsa, hsb, hdsb,
            Or.inl rfl⟩
          | sgt => exact ⟨RB64.Instr.sextw, _, sa, sb, Or.inr (Or.inr rfl), hdl, hsa, hsb, hdsb,
            Or.inr (Or.inl rfl)⟩
          | sge => exact ⟨RB64.Instr.sextw, _, sa, sb, Or.inr (Or.inr rfl), hdl, hsa, hsb, hdsb,
            Or.inr (Or.inr (Or.inl rfl))⟩
          | sle => exact ⟨RB64.Instr.sextw, _, sa, sb, Or.inr (Or.inr rfl), hdl, hsa, hsb, hdsb,
            Or.inr (Or.inr (Or.inr rfl))⟩
      · have hwCond : (w == 8 || w == 16 || w == 32) = false := by
          cases h8 : (w == 8) <;> cases h16 : (w == 16) <;> cases h32 : (w == 32)
          · rfl
          all_goals
            exfalso; apply hw8
            simp only [beq_iff_eq] at h8 h16 h32
            omega
        simp only [hwCond, Bool.false_eq_true, ↓reduceIte]
        have hs1 := emitSextFixed_wf (fns := fns) hpb hw0 hw hdl hsa
        have hs2 := emitSextFixed_wf (fns := fns) hpb hw0 hw hdl1 hsb
        have hta := hs1.2; have htb := hs2.2
        apply opWfPriv_of_wfPrivNoTgts
        refine wfPrivNoTgts_append (wfPrivNoTgts_append hs1.1 hs2.1) ⟨?_, ?_⟩
        · cases o <;> intro ins h <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
             rcases h with rfl | rfl <;> rfl)
        · cases o <;> intro ins h <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
             rcases h with rfl | rfl <;>
               exact ⟨by (try dsimp only); simp only [RB64.Instr.wf,
                 Bool.and_eq_true, decide_eq_true_eq]; try omega,
                 by (try dsimp only); simp only [RB64.Instr.privFree,
                   Bool.and_eq_true, decide_eq_true_eq]; try omega⟩)

private theorem emitCmp_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth w : Nat) (hw : w ≤ 64) (o : CmpOp) {t : Ty} (a b : Arg K t)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 2 ≤ caller.privBase.toNat) :
    OpWfPriv fns caller (QbeToRB64.emitCmp depth caller.privBase.toNat o w a b) := by
  have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
  cases a with
  | var i =>
    have hi := slotOf_lt_pb ha (by omega : depth ≤ caller.privBase.toNat) (by omega)
    cases b with
    | var j =>
      have hj := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
      have hne : UInt16.ofNat depth ≠ slotOf depth j := by
        intro heq
        have ht := congrArg UInt16.toNat heq
        rw [u16_toNat_ofNat_lt (by omega)] at ht
        have := (slotOf_toNat hb (by omega)).2; omega
      exact emitCmpRR_wf hpb h65 depth w hw o _ _ hd hi hj hne
    | imm c =>
      exact opWfPriv_of_wfPrivNoTgts
        (emitCmpRI_wf (fns := fns) hpb h65 depth w hw o (slotOf depth i) (encVal c) (by omega) hi)
  | imm c =>
    cases b with
    | var j =>
      have hj := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
      exact opWfPriv_of_wfPrivNoTgts
        (emitCmpRI_wf (fns := fns) hpb h65 depth w hw o.swap (slotOf depth j) (encVal c)
          (by omega) hj)
    | imm _ =>
      exact opWfPriv_of_wfPrivNoTgts (wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega))

/-! ## 4. `emitOp` Well-Formedness & `privOk` (Split by Category) -/

private theorem emitOp_wf_shift (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth n : Nat) (hn : n ≤ 64) (a b : Arg K (.bits n))
    (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : (if n == 0 || n == 32 || n == 64 then depth + 1 else depth + 3) ≤
      caller.privBase.toNat) :
    WfPrivNoTgts fns caller
      (QbeToRB64.emitOp depth caller.privBase.toNat ⟨.shl (.bits n), (a, b, ())⟩) ∧
    WfPrivNoTgts fns caller
      (QbeToRB64.emitOp depth caller.privBase.toNat ⟨.lshr (.bits n), (a, b, ())⟩) ∧
    WfPrivNoTgts fns caller
      (QbeToRB64.emitOp depth caller.privBase.toNat ⟨.ashr (.bits n), (a, b, ())⟩) := by
  have hd1 : depth + 1 ≤ caller.privBase.toNat := by split at hreq <;> omega
  have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨?_, ?_, ?_⟩ <;>
      exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
  · by_cases hn64 : n = 64
    · subst hn64
      refine ⟨?_, ?_, ?_⟩
      · exact emitShiftFixed_wf hpb h65 depth 64 (by decide) a b .sll .slli ha hb hd1
          (fun _ _ _ h1 h2 h3 => ⟨rfl,
            by (try dsimp only); simp only [RB64.Instr.wf,
              Bool.and_eq_true, decide_eq_true_eq]; omega,
            by (try dsimp only); simp only [RB64.Instr.privFree,
              Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
          (fun _ _ _ h1 h2 h3 => ⟨rfl,
            by (try dsimp only); simp only [RB64.Instr.wf,
              Bool.and_eq_true, decide_eq_true_eq]; omega,
            by (try dsimp only); simp only [RB64.Instr.privFree,
              Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      · exact emitShiftFixed_wf hpb h65 depth 64 (by decide) a b .srl .srli ha hb hd1
          (fun _ _ _ h1 h2 h3 => ⟨rfl,
            by (try dsimp only); simp only [RB64.Instr.wf,
              Bool.and_eq_true, decide_eq_true_eq]; omega,
            by (try dsimp only); simp only [RB64.Instr.privFree,
              Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
          (fun _ _ _ h1 h2 h3 => ⟨rfl,
            by (try dsimp only); simp only [RB64.Instr.wf,
              Bool.and_eq_true, decide_eq_true_eq]; omega,
            by (try dsimp only); simp only [RB64.Instr.privFree,
              Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      · exact emitShiftFixed_wf hpb h65 depth 64 (by decide) a b .sra .srai ha hb hd1
          (fun _ _ _ h1 h2 h3 => ⟨rfl,
            by (try dsimp only); simp only [RB64.Instr.wf,
              Bool.and_eq_true, decide_eq_true_eq]; omega,
            by (try dsimp only); simp only [RB64.Instr.privFree,
              Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
          (fun _ _ _ h1 h2 h3 => ⟨rfl,
            by (try dsimp only); simp only [RB64.Instr.wf,
              Bool.and_eq_true, decide_eq_true_eq]; omega,
            by (try dsimp only); simp only [RB64.Instr.privFree,
              Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    · by_cases hn32 : n = 32
      · subst hn32
        refine ⟨?_, ?_, ?_⟩
        · exact emitShiftFixed_wf hpb h65 depth 32 (by decide) a b .sllzw .sllizw ha hb hd1
            (fun _ _ _ h1 h2 h3 => ⟨rfl,
              by (try dsimp only); simp only [RB64.Instr.wf,
                Bool.and_eq_true, decide_eq_true_eq]; omega,
              by (try dsimp only); simp only [RB64.Instr.privFree,
                Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
            (fun _ _ _ h1 h2 h3 => ⟨rfl,
              by (try dsimp only); simp only [RB64.Instr.wf,
                Bool.and_eq_true, decide_eq_true_eq]; omega,
              by (try dsimp only); simp only [RB64.Instr.privFree,
                Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        · exact emitShiftFixed_wf hpb h65 depth 32 (by decide) a b .srlzw .srlizw ha hb hd1
            (fun _ _ _ h1 h2 h3 => ⟨rfl,
              by (try dsimp only); simp only [RB64.Instr.wf,
                Bool.and_eq_true, decide_eq_true_eq]; omega,
              by (try dsimp only); simp only [RB64.Instr.privFree,
                Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
            (fun _ _ _ h1 h2 h3 => ⟨rfl,
              by (try dsimp only); simp only [RB64.Instr.wf,
                Bool.and_eq_true, decide_eq_true_eq]; omega,
              by (try dsimp only); simp only [RB64.Instr.privFree,
                Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        · exact emitShiftFixed_wf hpb h65 depth 32 (by decide) a b .srazw .sraizw ha hb hd1
            (fun _ _ _ h1 h2 h3 => ⟨rfl,
              by (try dsimp only); simp only [RB64.Instr.wf,
                Bool.and_eq_true, decide_eq_true_eq]; omega,
              by (try dsimp only); simp only [RB64.Instr.privFree,
                Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
            (fun _ _ _ h1 h2 h3 => ⟨rfl,
              by (try dsimp only); simp only [RB64.Instr.wf,
                Bool.and_eq_true, decide_eq_true_eq]; omega,
              by (try dsimp only); simp only [RB64.Instr.privFree,
                Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      · have hcond : (n == 0 || n == 32 || n == 64) = false := by
          simp [beq_false_of_ne hn0, beq_false_of_ne hn32, beq_false_of_ne hn64]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hreq
        have hb0 : (n == 0) = false := beq_false_of_ne hn0
        have hb32 : (n == 32) = false := beq_false_of_ne hn32
        have hb64 : (n == 64) = false := beq_false_of_ne hn64
        have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
        have hsh64 : (UInt8.ofNat (64 - n)).toNat < 64 := u8_lt_64 (by omega)
        cases b with
        | imm c =>
          have hmat := materializeArg_wf (fns := fns) hpb h65 depth depth a ha (by omega) (by omega)
          have hsa := hmat.2.1
          have hmodLt : c.toNat % n < n := Nat.mod_lt c.toNat hnPos
          have hamt : (UInt8.ofNat (c.toNat % n)).toNat < 64 := u8_lt_64 (by omega)
          have hsum : (UInt8.ofNat (64 - n) + UInt8.ofNat (c.toNat % n)).toNat < 64 := by
            rw [UInt8.toNat_add, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
              Nat.mod_eq_of_lt (by omega : 64 - n < 256),
              Nat.mod_eq_of_lt (by omega : c.toNat % n < 256),
              Nat.mod_eq_of_lt (by omega : 64 - n + c.toNat % n < 256)]
            omega
          refine ⟨?_, ?_, ?_⟩
          · change WfPrivNoTgts fns caller
              (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
            simp only [hb0, hb64, hb32, Bool.false_eq_true, ↓reduceIte]
            exact wfPrivNoTgts_append hmat.1
              (wfPrivNoTgts_cons rfl
                (by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
                (by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
                (wfPrivNoTgts_singleton rfl
                  (by (try dsimp only); simp only [RB64.Instr.wf,
                    Bool.and_eq_true, decide_eq_true_eq]; omega)
                  (by (try dsimp only); simp only [RB64.Instr.privFree,
                    Bool.and_eq_true, decide_eq_true_eq]; omega)))
          · change WfPrivNoTgts fns caller
              (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
            simp only [hb0, hb64, hb32, Bool.false_eq_true, ↓reduceIte]
            exact wfPrivNoTgts_append hmat.1 (wfPrivNoTgts_singleton rfl
              (by (try dsimp only); simp only [RB64.Instr.wf,
                Bool.and_eq_true, decide_eq_true_eq]; omega)
              (by (try dsimp only); simp only [RB64.Instr.privFree,
                Bool.and_eq_true, decide_eq_true_eq]; omega))
          · change WfPrivNoTgts fns caller
              (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
            simp only [hb0, hb64, hb32, Bool.false_eq_true, ↓reduceIte]
            exact wfPrivNoTgts_append hmat.1
              (wfPrivNoTgts_cons rfl
                (by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
                (by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
                (wfPrivNoTgts_cons rfl
                  (by (try dsimp only); simp only [RB64.Instr.wf,
                    Bool.and_eq_true, decide_eq_true_eq]; omega)
                  (by (try dsimp only); simp only [RB64.Instr.privFree,
                    Bool.and_eq_true, decide_eq_true_eq]; omega)
                  (wfPrivNoTgts_singleton rfl
                    (by (try dsimp only); simp only [RB64.Instr.wf,
                      Bool.and_eq_true, decide_eq_true_eq]; omega)
                    (by (try dsimp only); simp only [RB64.Instr.privFree,
                      Bool.and_eq_true, decide_eq_true_eq]; omega))))
        | var j =>
          have hm1 := materializeArg_wf (fns := fns) hpb h65 depth (depth + 1) a ha
            (by omega) (by omega)
          rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
          rw [h1] at hm1
          have hsa := hm1.2.1; have hsc1 := hm1.2.2.2
          have hsb := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
          have htn := u16_lt (by omega : sc1 < caller.privBase.toNat) (by omega)
          refine ⟨?_, ?_, ?_⟩
          · change WfPrivNoTgts fns caller
              (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
            simp only [hb0, hb64, hb32, Bool.false_eq_true, ↓reduceIte]
            rw [h1]; dsimp only [QbeToRB64.materializeArg]; rw [List.append_nil]
            refine wfPrivNoTgts_append hm1.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl <;> rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl <;>
                exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                  by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
          · change WfPrivNoTgts fns caller
              (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
            simp only [hb0, hb64, hb32, Bool.false_eq_true, ↓reduceIte]
            rw [h1]; dsimp only [QbeToRB64.materializeArg]; rw [List.append_nil]
            refine wfPrivNoTgts_append hm1.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl <;> rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl <;>
                exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                  by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
          · change WfPrivNoTgts fns caller
              (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
            simp only [hb0, hb64, hb32, Bool.false_eq_true, ↓reduceIte]
            rw [h1]; dsimp only [QbeToRB64.materializeArg]; rw [List.append_nil]
            refine wfPrivNoTgts_append hm1.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                  by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩

private theorem emitOp_wf_rot (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth n : Nat) (hn : n ≤ 64) (a b : Arg K (.bits n))
    (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : (if n == 0 then depth + 1 else if n == 64 then depth + 2 else depth + 6) ≤
      caller.privBase.toNat) :
    WfPrivNoTgts fns caller
      (QbeToRB64.emitOp depth caller.privBase.toNat ⟨.rotl (.bits n), (a, b, ())⟩) ∧
    WfPrivNoTgts fns caller
      (QbeToRB64.emitOp depth caller.privBase.toNat ⟨.rotr (.bits n), (a, b, ())⟩) := by
  have hd1 : depth + 1 ≤ caller.privBase.toNat := by split at hreq; omega; split at hreq <;> omega
  have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨?_, ?_⟩ <;>
      exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
  · by_cases hn64 : n = 64
    · subst hn64
      have hd2 : depth + 2 ≤ caller.privBase.toNat := by simpa using hreq
      refine ⟨?_, ?_⟩
      · cases a with
        | imm c1 =>
          cases b with
          | imm c2 =>
            exact wfPrivNoTgts_singleton rfl
              (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
              (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
          | var j =>
            exact emitBinNoImm_wf hpb h65 depth (.imm c1) (.var j) .rol ha hb hd2
              (fun _ _ _ h1 h2 h3 => ⟨rfl,
                by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega,
                by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        | var i =>
          have hi := slotOf_lt_pb ha (by omega : depth ≤ caller.privBase.toNat) (by omega)
          cases b with
          | var j =>
            exact emitBinNoImm_wf hpb h65 depth (.var i) (.var j) .rol ha hb hd2
              (fun _ _ _ h1 h2 h3 => ⟨rfl,
                by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega,
                by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
          | imm c =>
            change WfPrivNoTgts fns caller (if (c.toNat % 64 == 0) = true then _ else _)
            split
            · exact wfPrivNoTgts_singleton rfl
                (by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
                (by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
            · rename_i hne0
              have hamt : 0 < c.toNat % 64 := Nat.pos_of_ne_zero (by simpa using hne0)
              have hlt64 := u8_lt_64 (n := 64 - c.toNat % 64)
                (by have := Nat.mod_lt c.toNat (by decide : 0 < 64); omega)
              exact wfPrivNoTgts_singleton rfl
                (by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
                (by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
      · cases a with
        | imm c1 =>
          cases b with
          | imm c2 =>
            exact wfPrivNoTgts_singleton rfl
              (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
              (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
          | var j =>
            exact emitBinNoImm_wf hpb h65 depth (.imm c1) (.var j) .ror ha hb hd2
              (fun _ _ _ h1 h2 h3 => ⟨rfl,
                by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega,
                by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        | var i =>
          have hi := slotOf_lt_pb ha (by omega : depth ≤ caller.privBase.toNat) (by omega)
          cases b with
          | var j =>
            exact emitBinNoImm_wf hpb h65 depth (.var i) (.var j) .ror ha hb hd2
              (fun _ _ _ h1 h2 h3 => ⟨rfl,
                by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega,
                by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
          | imm c =>
            change WfPrivNoTgts fns caller (if (c.toNat % 64 == 0) = true then _ else _)
            split
            · exact wfPrivNoTgts_singleton rfl
                (by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
                (by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
            · have hlt64 := u8_lt_64 (Nat.mod_lt c.toNat (by decide : 0 < 64))
              exact wfPrivNoTgts_singleton rfl
                (by (try dsimp only); simp only [RB64.Instr.wf,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
                (by (try dsimp only); simp only [RB64.Instr.privFree,
                  Bool.and_eq_true, decide_eq_true_eq]; omega)
    · have hb0 : (n == 0) = false := beq_false_of_ne hn0
      have hb64 : (n == 64) = false := beq_false_of_ne hn64
      simp only [hb0, hb64, Bool.false_eq_true, ↓reduceIte] at hreq
      have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
      cases b with
      | imm c =>
        have hmat := materializeArg_wf (fns := fns) hpb h65 depth (depth + 1) a ha
          (by omega) (by omega)
        rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
        rw [h1] at hmat
        have hsa := hmat.2.1; have hsc1 := hmat.2.2.2
        have htlo := u16_lt (by omega : sc1 < caller.privBase.toNat) (by omega)
        have hamtLt : c.toNat % n < n := Nat.mod_lt c.toNat hnPos
        have hu1 := u8_lt_64 (by omega : c.toNat % n < 64)
        have hu2 := u8_lt_64 (by omega : n - c.toNat % n < 64)
        refine ⟨?_, ?_⟩
        · change WfPrivNoTgts fns caller (if n == 0 then _ else if n == 64 then _ else _)
          simp only [hb0, hb64, Bool.false_eq_true, ↓reduceIte]
          split
          · exact emitMoveArg_wf hpb h65 depth a ha hd1
          · rw [h1]
            refine wfPrivNoTgts_append hmat.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl <;> rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl <;>
                exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                  by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        · change WfPrivNoTgts fns caller (if n == 0 then _ else if n == 64 then _ else _)
          simp only [hb0, hb64, Bool.false_eq_true, ↓reduceIte]
          split
          · exact emitMoveArg_wf hpb h65 depth a ha hd1
          · rw [h1]
            refine wfPrivNoTgts_append hmat.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl <;> rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl <;>
                exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                  by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      | var j =>
        have hm1 := materializeArg_wf (fns := fns) hpb h65 depth (depth + 1) a ha
          (by omega) (by omega)
        rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc2⟩
        rw [h1] at hm1
        have hsa := hm1.2.1; have hsc2 := hm1.2.2.2
        have hsb := slotOf_lt_pb hb (by omega : depth ≤ caller.privBase.toNat) (by omega)
        have ht0 := u16_lt (by omega : sc2 < caller.privBase.toNat) (by omega)
        have ht1 := u16_lt (by omega : sc2 + 1 < caller.privBase.toNat) (by omega)
        have ht2 := u16_lt (by omega : sc2 + 2 < caller.privBase.toNat) (by omega)
        have ht3 := u16_lt (by omega : sc2 + 3 < caller.privBase.toNat) (by omega)
        refine ⟨?_, ?_⟩
        · change WfPrivNoTgts fns caller (if n == 0 then _ else if n == 64 then _ else _)
          simp only [hb0, hb64, Bool.false_eq_true, ↓reduceIte]
          rw [h1]; dsimp only [QbeToRB64.materializeArg]; rw [List.append_nil]
          refine wfPrivNoTgts_append hm1.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        · change WfPrivNoTgts fns caller (if n == 0 then _ else if n == 64 then _ else _)
          simp only [hb0, hb64, Bool.false_eq_true, ↓reduceIte]
          rw [h1]; dsimp only [QbeToRB64.materializeArg]; rw [List.append_nil]
          refine wfPrivNoTgts_append hm1.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩

private theorem emitOp_wf_wide (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {as ts : List Ty} (c : OpCode as ts) (args : Tup (Arg K) as)
    (hsup : opCodeFiSupported c = true) (hin : ArgsInScope depth args)
    (hreq : opReqSlotsNorm depth c ≤ caller.privBase.toNat)
    (hkind : match as, ts, c with
      | _, _, .addc _ | _, _, .subb _ | _, _, .umulw _ | _, _, .smulw _ => True
      | _, _, _ => False) :
    WfPrivNoTgts fns caller (QbeToRB64.emitOp depth caller.privBase.toNat ⟨c, args⟩) := by
  cases c with
  | addc n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩; rcases hin with ⟨ha, hb, hc, _⟩
    simp only [opCodeFiSupported, decide_eq_true_eq] at hsup
    simp only [opReqSlotsNorm] at hreq
    by_cases hn64 : n = 64
    · subst hn64
      have hd3 : depth + 3 ≤ caller.privBase.toNat := by simpa using hreq
      exact emitTern2_wf hpb h65 depth a b c0 .addc ha hb hc hd3
        (fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    · have hb64 : (n == 64) = false := beq_false_of_ne hn64
      simp only [hb64, Bool.false_eq_true, ↓reduceIte] at hreq
      have hd0 := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
      have hd1 := u16_lt (by omega : depth + 1 < caller.privBase.toNat) (by omega)
      by_cases hn0 : n = 0
      · subst hn0
        have hmc := materializeArg_wf (fns := fns) hpb h65 depth (depth + 2) c0 hc
          (by omega) (by omega)
        rcases hcEq : QbeToRB64.materializeArg depth (depth + 2) c0 with ⟨preC, sc, sc1⟩
        rw [hcEq] at hmc
        have hsc := hmc.2.1
        change WfPrivNoTgts fns caller
          (let (pre, sc', _) := QbeToRB64.materializeArg depth (depth + 2) c0
           pre ++ [.movi (UInt16.ofNat depth) 0, .sltiu (UInt16.ofNat (depth + 1)) sc' 1,
             .xori (UInt16.ofNat (depth + 1)) (UInt16.ofNat (depth + 1)) 1])
        rw [hcEq]
        refine wfPrivNoTgts_append hmc.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;> rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;>
            exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
              by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      · have hb0 : (n == 0) = false := beq_false_of_ne hn0
        have hma := materializeArg_wf (fns := fns) hpb h65 depth (depth + 2) a ha
          (by omega) (by omega)
        rcases haEq : QbeToRB64.materializeArg depth (depth + 2) a with ⟨preA, sa, sc1⟩
        rw [haEq] at hma
        have hmb := materializeArg_wf (fns := fns) hpb h65 depth sc1 b hb
          (by omega) (by omega)
        rcases hbEq : QbeToRB64.materializeArg depth sc1 b with ⟨preB, sb, sc2⟩
        rw [hbEq] at hmb
        have hmc := materializeArg_wf (fns := fns) hpb h65 depth sc2 c0 hc
          (by omega) (by omega)
        rcases hcEq : QbeToRB64.materializeArg depth sc2 c0 with ⟨preC, sc, sc3⟩
        rw [hcEq] at hmc
        have hsa := hma.2.1; have hsb := hmb.2.1; have hsc := hmc.2.1
        have hu8 := u8_lt_64 (by omega : n < 64)
        change WfPrivNoTgts fns caller (if n == 64 then _ else if n == 0 then _ else _)
        simp only [hb64, hb0, Bool.false_eq_true, ↓reduceIte, haEq, hbEq, hcEq]
        refine wfPrivNoTgts_append (wfPrivNoTgts_append (wfPrivNoTgts_append hma.1 hmb.1) hmc.1)
          ⟨fun ins h => ?_, fun ins h => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
              by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  | subb n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩; rcases hin with ⟨ha, hb, hc, _⟩
    simp only [opReqSlotsNorm] at hreq
    have hd0 := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    have hd1 := u16_lt (by omega : depth + 1 < caller.privBase.toNat) (by omega)
    have hsub := emitTern2_wf (fns := fns) hpb h65 depth a b c0 .subb ha hb hc hreq
      (fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨rfl,
        by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
        by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    change WfPrivNoTgts fns caller (if n == 64 then _ else if n == 0 then _ else _)
    split; · exact hsub
    split
    · have hmc := materializeArg_wf (fns := fns) hpb h65 depth (depth + 2) c0 hc
        (by omega) (by omega)
      rcases hcEq : QbeToRB64.materializeArg depth (depth + 2) c0 with ⟨preC, sc, sc1⟩
      rw [hcEq] at hmc
      have hsc := hmc.2.1
      refine wfPrivNoTgts_append hmc.1 ⟨fun ins h => ?_, fun ins h => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;>
          exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
            by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
    · exact wfPrivNoTgts_append hsub (wfPrivNoTgts_singleton rfl
        (by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega))
  | umulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    simp only [opCodeFiSupported, decide_eq_true_eq] at hsup
    simp only [opReqSlotsNorm] at hreq
    have hd2 : depth + 2 ≤ caller.privBase.toNat := by split at hreq <;> omega
    have hd0 := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    have hd1 := u16_lt (by omega : depth + 1 < caller.privBase.toNat) (by omega)
    by_cases hn0 : n = 0
    · subst hn0
      exact wfPrivNoTgts_cons rfl
        (by simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
        (wfPrivNoTgts_singleton rfl
          (by simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
          (by simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega))
    · by_cases hn64 : n = 64
      · subst hn64
        exact emitBin2_wf hpb h65 depth a b .umulw ha hb hd2
          (fun _ _ _ _ h1 h2 h3 h4 => ⟨rfl,
            by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
            by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      · have hcond : (n == 0 || n == 64) = false := by
          simp [beq_false_of_ne hn0, beq_false_of_ne hn64]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hreq
        have hb0 : (n == 0) = false := beq_false_of_ne hn0
        have hb64 : (n == 64) = false := beq_false_of_ne hn64
        have hm1 := materializeArg_wf (fns := fns) hpb h65 depth (depth + 2) a ha
          (by omega) (by omega)
        rcases h1 : QbeToRB64.materializeArg depth (depth + 2) a with ⟨pre1, sa, sc1⟩
        rw [h1] at hm1
        have hm2 := materializeArg_wf (fns := fns) hpb h65 depth sc1 b hb
          (by omega) (by omega)
        rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb, sc2⟩
        rw [h2] at hm2
        have hsa := hm1.2.1; have hsb := hm2.2.1
        have ht := u16_lt (by omega : sc2 < caller.privBase.toNat) (by omega)
        have hu1 := u8_lt_64 (by omega : n < 64)
        have hu2 := u8_lt_64 (by omega : 64 - n < 64)
        have h32 : (32 : UInt8).toNat < 64 := by decide
        change WfPrivNoTgts fns caller
          (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else
          if n < 32 then _ else _)
        simp only [hb0, hb64, Bool.false_eq_true, ↓reduceIte, h1, h2]
        split
        · refine wfPrivNoTgts_append (wfPrivNoTgts_append hm1.1 hm2.1) ⟨fun ins h =>
          ?_, fun ins h => ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl <;> rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl <;>
              exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        · split
          · refine wfPrivNoTgts_append (wfPrivNoTgts_append hm1.1 hm2.1) ⟨fun ins h =>
            ?_, fun ins h => ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl <;> rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl <;>
                exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                  by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
          · refine wfPrivNoTgts_append (wfPrivNoTgts_append hm1.1 hm2.1) ⟨fun ins h =>
            ?_, fun ins h => ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                  by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  | smulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    simp only [opCodeFiSupported, decide_eq_true_eq] at hsup
    simp only [opReqSlotsNorm] at hreq
    by_cases hn0 : n = 0
    · subst hn0
      have hd2 : depth + 2 ≤ caller.privBase.toNat := by simpa using hreq
      have hd0 := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
      have hd1 := u16_lt (by omega : depth + 1 < caller.privBase.toNat) (by omega)
      exact wfPrivNoTgts_cons rfl
        (by simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
        (wfPrivNoTgts_singleton rfl
          (by simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
          (by simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega))
    · have hb0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hreq
      have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
      have hd0 := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
      have hd1 := u16_lt (by omega : depth + 1 < caller.privBase.toNat) (by omega)
      have hm1 := materializeArg_wf (fns := fns) hpb h65 depth (depth + 2) a ha
        (by omega) (by omega)
      rcases h1 : QbeToRB64.materializeArg depth (depth + 2) a with ⟨pre1, sa0, sc1⟩
      rw [h1] at hm1
      have hm2 := materializeArg_wf (fns := fns) hpb h65 depth sc1 b hb
        (by omega) (by omega)
      rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb0, sc2⟩
      rw [h2] at hm2
      have htsa := u16_lt (by omega : sc2 < caller.privBase.toNat) (by omega)
      have htsb := u16_lt (by omega : sc2 + 1 < caller.privBase.toNat) (by omega)
      have htm := u16_lt (by omega : sc2 + 2 < caller.privBase.toNat) (by omega)
      have hpA := emitSextFixed_wf (fns := fns) hpb hnPos hsup htsa hm1.2.1
      rcases hA : QbeToRB64.emitSextFixed (UInt16.ofNat sc2) sa0 n with ⟨pA, sa⟩
      rw [hA] at hpA
      have hpB := emitSextFixed_wf (fns := fns) hpb hnPos hsup htsb hm2.2.1
      rcases hB : QbeToRB64.emitSextFixed (UInt16.ofNat (sc2 + 1)) sb0 n with ⟨pB, sb⟩
      rw [hB] at hpB
      have hsa := hpA.2; have hsb := hpB.2
      have h63 : (63 : UInt8).toNat < 64 := by decide
      change WfPrivNoTgts fns caller (if n == 0 then _ else _)
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, h1, h2, hA, hB]
      refine wfPrivNoTgts_append (wfPrivNoTgts_append (wfPrivNoTgts_append (wfPrivNoTgts_append
          (wfPrivNoTgts_append hm1.1 hm2.1) hpA.1) hpB.1) ⟨fun ins h => ?_, fun ins h => ?_⟩) ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
            by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      · split
        · exact wfPrivNoTgts_nil
        · rename_i hne64
          have hne64' : n ≠ 64 := by simpa using hne64
          have hnLt64 : n < 64 := by omega
          have hu1 := u8_lt_64 (by omega : 64 - n < 64)
          have hu2 := u8_lt_64 hnLt64
          refine ⟨fun ins h => ?_, fun ins h => ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
                by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  | _ => exact False.elim hkind

private theorem emitOp_wf_arith (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {as ts : List Ty} (c : OpCode as ts) (args : Tup (Arg K) as)
    (hsup : opCodeFiSupported c = true) (hin : ArgsInScope depth args)
    (hreq : opReqSlotsNorm depth c ≤ caller.privBase.toNat)
    (hkind : match as, ts, c with
      | _, _, .add _ | _, _, .sub _ | _, _, .mul _ | _, _, .neg _
      | _, _, .and _ | _, _, .or _ | _, _, .xor _ | _, _, .not _ => True
      | _, _, _ => False) :
    WfPrivNoTgts fns caller (QbeToRB64.emitOp depth caller.privBase.toNat ⟨c, args⟩) := by
  cases c with
  | add t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    simp only [opReqSlotsNorm] at hreq
    cases t with
    | bool =>
      exact emitBinComm_wf hpb h65 depth a b .xor .xori ha hb hreq
        (fun _ _ _ h1 h2 h3 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        (fun _ _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
      have hbc1 := emitBinComm_wf (fns := fns) hpb h65 depth a b .add .addi ha hb hreq
        (fun _ _ _ h1 h2 h3 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        (fun _ _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      have hbc2 := emitBinComm_wf (fns := fns) hpb h65 depth a b .addzw .addizw ha hb hreq
        (fun _ _ _ h1 h2 h3 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        (fun _ _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      change WfPrivNoTgts fns caller
        (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split
      · exact wfPrivNoTgts_singleton rfl
          (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
          (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
      split; · exact hbc1
      split; · exact hbc2
      exact wfPrivNoTgts_append hbc1 (wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega))
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | sub t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    simp only [opReqSlotsNorm] at hreq
    cases t with
    | bool =>
      exact emitBinComm_wf hpb h65 depth a b .xor .xori ha hb hreq
        (fun _ _ _ h1 h2 h3 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        (fun _ _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
      have hsw0 := emitSubW_wf (fns := fns) hpb h65 depth a b false ha hb hreq
      have hsw1 := emitSubW_wf (fns := fns) hpb h65 depth a b true ha hb hreq
      change WfPrivNoTgts fns caller
        (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split
      · exact wfPrivNoTgts_singleton rfl
          (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
          (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
      split; · exact hsw0
      split; · exact hsw1
      exact wfPrivNoTgts_append hsw0 (wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega))
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | mul t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    simp only [opReqSlotsNorm] at hreq
    cases t with
    | bool =>
      exact emitBinComm_wf hpb h65 depth a b .and .andi ha hb (by omega)
        (fun _ _ _ h1 h2 h3 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        (fun _ _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
      have hm1 := emitBinNoImm_wf (fns := fns) hpb h65 depth a b .mul ha hb hreq
        (fun _ _ _ h1 h2 h3 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      have hm2 := emitBinNoImm_wf (fns := fns) hpb h65 depth a b .mulzw ha hb hreq
        (fun _ _ _ h1 h2 h3 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      change WfPrivNoTgts fns caller
        (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split
      · exact wfPrivNoTgts_singleton rfl
          (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
          (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
      split; · exact hm1
      split; · exact hm2
      exact wfPrivNoTgts_append hm1 (wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega))
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | neg t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    simp only [opReqSlotsNorm] at hreq
    cases t with
    | bool => exact emitMoveArg_wf hpb h65 depth a ha hreq
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
      have hu := emitUnary_wf (fns := fns) hpb h65 depth a .neg ha hreq
        (fun _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      have hmk := emitMaskTo_wf (fns := fns) hpb n hdl
      change WfPrivNoTgts fns caller (if n == 0 then _ else _ ++ _)
      split
      · exact wfPrivNoTgts_singleton rfl
          (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
          (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
      · exact wfPrivNoTgts_append hu hmk
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | and t | or t | xor t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    simp only [opReqSlotsNorm] at hreq
    cases t with
    | bool | bits _ =>
      exact emitBinComm_wf hpb h65 depth a b _ _ ha hb hreq
        (fun _ _ _ h1 h2 h3 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
        (fun _ _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | not t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    simp only [opReqSlotsNorm] at hreq
    cases t with
    | bool =>
      exact emitUnary_wf hpb h65 depth a (fun d sa => .xori d sa 1) ha hreq
        (fun _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
      have h1 := emitUnary_wf (fns := fns) hpb h65 depth a .not ha hreq
        (fun _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      have h2 := emitUnary_wf (fns := fns) hpb h65 depth a (fun d sa => .xori d sa (widthMask n))
        ha hreq (fun _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      change WfPrivNoTgts fns caller (if n == 0 then _ else if n == 64 then _ else _)
      split
      · exact wfPrivNoTgts_singleton rfl
          (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
          (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
      split; · exact h1
      exact h2
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | _ => exact False.elim hkind

private theorem emitOp_wf_bitCastDiv (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {as ts : List Ty} (c : OpCode as ts) (args : Tup (Arg K) as)
    (hsup : opCodeFiSupported c = true) (hin : ArgsInScope depth args)
    (hreq : opReqSlotsNorm depth c ≤ caller.privBase.toNat)
    (hkind : match as, ts, c with
      | _, _, .bswap _ | _, _, .clz _ | _, _, .ctz _ | _, _, .popcnt _
      | _, _, .zext _ _ | _, _, .sext _ _ | _, _, .trunc _ _ | _, _, .ofBool _
      | _, _, .udiv _ | _, _, .urem _ | _, _, .sdiv _ | _, _, .srem _
      | _, _, .udiv0 _ | _, _, .sdiv0 _ => True
      | _, _, _ => False) :
    WfPrivNoTgts fns caller (QbeToRB64.emitOp depth caller.privBase.toNat ⟨c, args⟩) := by
  cases c with
  | bswap t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    simp only [opReqSlotsNorm] at hreq
    cases t with
    | bool => exact wfPrivNoTgts_singleton rfl rfl rfl
    | bits n =>
      simp only [opCodeFiSupported, tyFiSupported, decide_eq_true_eq] at hsup
      have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
      have hu := emitUnary_wf (fns := fns) hpb h65 depth a .rev8 ha hreq
        (fun _ _ h1 h2 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
      change WfPrivNoTgts fns caller
        (if n % 8 != 0 then _ else if n == 0 then _ else if n == 64 then _ else _)
      split; · exact wfPrivNoTgts_singleton rfl rfl rfl
      split
      · exact wfPrivNoTgts_singleton rfl
          (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
          (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
      rename_i hne0
      split; · exact hu
      have hn0 : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
      have hsh := u8_lt_64 (by omega : 64 - n < 64)
      exact wfPrivNoTgts_append hu (wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega))
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | clz n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    simp only [opReqSlotsNorm] at hreq
    have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    have hu := emitUnary_wf (fns := fns) hpb h65 depth a .clz ha hreq
      (fun _ _ h1 h2 => ⟨rfl,
        by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
        by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    change WfPrivNoTgts fns caller (if n == 0 then _ else if n == 64 then _ else _)
    split
    · exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
    split; · exact hu
    exact wfPrivNoTgts_append hu (wfPrivNoTgts_singleton rfl
      (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
      (by (try dsimp only); simp only [RB64.Instr.privFree,
        Bool.and_eq_true, decide_eq_true_eq]; omega))
  | ctz n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    simp only [opReqSlotsNorm] at hreq
    have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    have hu := emitUnary_wf (fns := fns) hpb h65 depth a .ctz ha hreq
      (fun _ _ h1 h2 => ⟨rfl,
        by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
        by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    have hmat := materializeArg_wf (fns := fns) hpb h65 depth depth a ha (by omega) (by omega)
    rcases hmEq : QbeToRB64.materializeArg depth depth a with ⟨pre, sa, sc1⟩
    rw [hmEq] at hmat
    have hsa := hmat.2.1
    change WfPrivNoTgts fns caller (if n == 0 then _ else if n == 64 then _ else _)
    split
    · exact wfPrivNoTgts_singleton rfl
        (by simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
    split; · exact hu
    rw [hmEq]
    exact wfPrivNoTgts_append hmat.1
      (wfPrivNoTgts_cons rfl
        (by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (wfPrivNoTgts_singleton rfl
          (by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
          (by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega)))
  | popcnt n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    simp only [opReqSlotsNorm] at hreq
    have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    have hu := emitUnary_wf (fns := fns) hpb h65 depth a .cpop ha hreq
      (fun _ _ h1 h2 => ⟨rfl,
        by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
        by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    change WfPrivNoTgts fns caller (if n == 0 then _ else _)
    split
    · exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
    exact hu
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    simp only [opReqSlotsNorm] at hreq
    have hm := emitMoveArg_wf (fns := fns) hpb h65 depth a ha hreq
    change WfPrivNoTgts fns caller (if m ≤ n then _ else _)
    split; · exact hm
    exact wfPrivNoTgts_singleton rfl rfl rfl
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    simp only [opReqSlotsNorm] at hreq
    simp only [opCodeFiSupported, Bool.and_eq_true, decide_eq_true_eq] at hsup
    have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    have hmv := emitMoveArg_wf (fns := fns) hpb h65 depth a ha hreq
    have hmat := materializeArg_wf (fns := fns) hpb h65 depth depth a ha (by omega) (by omega)
    have hmk := emitMaskTo_wf (fns := fns) hpb n hdl
    change WfPrivNoTgts fns caller
      (if !(m ≤ n) then _ else if m == 0 then _ else if m == n then _ else _)
    split; · exact wfPrivNoTgts_singleton rfl rfl rfl
    split
    · exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
    rename_i hne0
    split; · exact hmv
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by simpa using hne0)
    have hse := emitSextFixed_wf (fns := fns) hpb hm0 hsup.1 hdl hmat.2.1
    exact wfPrivNoTgts_append (wfPrivNoTgts_append hmat.1 hse.1) hmk
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    simp only [opReqSlotsNorm] at hreq
    have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    have hmv := emitMoveArg_wf (fns := fns) hpb h65 depth a ha hreq
    have hu1 := emitUnary_wf (fns := fns) hpb h65 depth a .zextw ha hreq
      (fun _ _ h1 h2 => ⟨rfl,
        by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
        by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    have hu2 := emitUnary_wf (fns := fns) hpb h65 depth a .zexth ha hreq
      (fun _ _ h1 h2 => ⟨rfl,
        by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
        by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    have hu3 := emitUnary_wf (fns := fns) hpb h65 depth a (fun dst sa => .andi dst sa (widthMask n))
      ha hreq (fun _ _ h1 h2 => ⟨rfl,
        by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
        by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
    change WfPrivNoTgts fns caller (if !(n ≤ m) then _ else if n == 0 then _ else
      if n == m || n == 64 then _ else if n == 32 then _ else if n == 16 then _ else _)
    split; · exact wfPrivNoTgts_singleton rfl rfl rfl
    split
    · exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
    split; · exact hmv
    split; · exact hu1
    split; · exact hu2
    exact hu3
  | ofBool n =>
    rcases args with ⟨c0, ⟨⟩⟩; rcases hin with ⟨hc0, _⟩
    simp only [opReqSlotsNorm] at hreq
    have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    have hmv := emitMoveArg_wf (fns := fns) hpb h65 depth c0 hc0 hreq
    change WfPrivNoTgts fns caller (if n == 0 then _ else _)
    split
    · exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; omega)
    exact hmv
  | udiv n | urem n | udiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    simp only [opReqSlotsNorm] at hreq
    have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    change WfPrivNoTgts fns caller (if n == 0 then _ else _)
    split
    · exact wfPrivNoTgts_singleton rfl
        (by simp only [RB64.Instr.wf, decide_eq_true_eq]; try omega)
        (by simp only [RB64.Instr.privFree, decide_eq_true_eq]; try omega)
    exact emitBinNoImm_wf hpb h65 depth a b _ ha hb hreq
      (fun _ _ _ h1 h2 h3 => ⟨rfl,
        by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
        by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
  | sdiv n | srem n | sdiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    simp only [opReqSlotsNorm] at hreq
    simp only [opCodeFiSupported, decide_eq_true_eq] at hsup
    have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
    change WfPrivNoTgts fns caller (if n == 0 then _ else _)
    split
    · exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, decide_eq_true_eq]; try omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, decide_eq_true_eq]; try omega)
    rename_i hne0
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
    have hsh := u8_lt_64 (by omega : 64 - n < 64)
    exact emitBinNoImm_wf hpb h65 depth a b _ ha hb hreq
      (fun _ _ _ h1 h2 h3 => ⟨rfl,
        by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
        by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
  | _ => exact False.elim hkind

theorem emitOp_wf_priv (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {ts : List Ty} (op : Op K ts)
    (hsup : opCodeFiSupported op.code = true)
    (hin : ArgsInScope depth op.args)
    (hreq : QbeToRB64.opReqSlots depth op ≤ caller.privBase.toNat) :
    OpWfPriv fns caller (QbeToRB64.emitOp depth caller.privBase.toNat op) := by
  rw [opReqSlots_eq_norm] at hreq
  rcases op with ⟨c, args⟩
  cases c with
  | copy _ =>
    rcases args with ⟨a, ⟨⟩⟩
    exact opWfPriv_of_wfPrivNoTgts (emitMoveArg_wf hpb h65 depth a hin.1 hreq)
  | add _ | sub _ | mul _ | neg _ | and _ | or _ | xor _ | not _ =>
    exact opWfPriv_of_wfPrivNoTgts
      (emitOp_wf_arith fns caller hpb h65 depth _ args hsup hin hreq trivial)
  | shl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact opWfPriv_of_wfPrivNoTgts (emitMoveArg_wf hpb h65 depth a ha hreq)
    | bits n =>
      simp only [opCodeFiSupported, tyFiSupported, decide_eq_true_eq] at hsup
      exact opWfPriv_of_wfPrivNoTgts
        (emitOp_wf_shift fns caller hpb h65 depth n hsup a b ha hb hreq).1
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | lshr t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact opWfPriv_of_wfPrivNoTgts (emitMoveArg_wf hpb h65 depth a ha hreq)
    | bits n =>
      simp only [opCodeFiSupported, tyFiSupported, decide_eq_true_eq] at hsup
      exact opWfPriv_of_wfPrivNoTgts
        (emitOp_wf_shift fns caller hpb h65 depth n hsup a b ha hb hreq).2.1
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | ashr t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact opWfPriv_of_wfPrivNoTgts (emitMoveArg_wf hpb h65 depth a ha hreq)
    | bits n =>
      simp only [opCodeFiSupported, tyFiSupported, decide_eq_true_eq] at hsup
      exact opWfPriv_of_wfPrivNoTgts
        (emitOp_wf_shift fns caller hpb h65 depth n hsup a b ha hb hreq).2.2
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | rotl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact opWfPriv_of_wfPrivNoTgts (emitMoveArg_wf hpb h65 depth a ha hreq)
    | bits n =>
      simp only [opCodeFiSupported, tyFiSupported, decide_eq_true_eq] at hsup
      exact opWfPriv_of_wfPrivNoTgts
        (emitOp_wf_rot fns caller hpb h65 depth n hsup a b ha hb hreq).1
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | rotr t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact opWfPriv_of_wfPrivNoTgts (emitMoveArg_wf hpb h65 depth a ha hreq)
    | bits n =>
      simp only [opCodeFiSupported, tyFiSupported, decide_eq_true_eq] at hsup
      exact opWfPriv_of_wfPrivNoTgts
        (emitOp_wf_rot fns caller hpb h65 depth n hsup a b ha hb hreq).2
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | bswap _ | clz _ | ctz _ | popcnt _ | zext _ _ | sext _ _ | trunc _ _ | ofBool _
  | udiv _ | urem _ | sdiv _ | srem _ | udiv0 _ | sdiv0 _ =>
    exact opWfPriv_of_wfPrivNoTgts
      (emitOp_wf_bitCastDiv fns caller hpb h65 depth _ args hsup hin hreq trivial)
  | cmp o t _ hc =>
    cases hc; rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact emitCmp_wf hpb h65 depth 1 (by decide) o a b ha hb hreq
    | bits n =>
      simp only [opCodeFiSupported, tyFiSupported, decide_eq_true_eq] at hsup
      exact emitCmp_wf hpb h65 depth n hsup o a b ha hb hreq
    | float _ | pair _ _ => simp [opCodeFiSupported, tyFiSupported] at hsup
  | select t =>
    rcases args with ⟨c0, a, b, ⟨⟩⟩; rcases hin with ⟨hc0, ha, hb, _⟩
    simp only [opReqSlotsNorm] at hreq
    cases t <;>
      exact opWfPriv_of_wfPrivNoTgts (emitTern_wf hpb h65 depth c0 a b .select hc0 ha hb hreq
        (fun _ _ _ _ h1 h2 h3 h4 => ⟨rfl,
          by (try dsimp only); simp only [RB64.Instr.wf,
            Bool.and_eq_true, decide_eq_true_eq]; omega,
          by (try dsimp only); simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩))
  | addc _ | subb _ | umulw _ | smulw _ =>
    exact opWfPriv_of_wfPrivNoTgts
      (emitOp_wf_wide fns caller hpb h65 depth _ args hsup hin hreq trivial)
  | bitcast _ _ _ =>
    rcases args with ⟨a, ⟨⟩⟩
    exact opWfPriv_of_wfPrivNoTgts (emitMoveArg_wf hpb h65 depth a hin.1 hreq)
  | prefetch _ =>
    exact opWfPriv_of_wfPrivNoTgts wfPrivNoTgts_nil
  | ternlog _ _ | fshl _ | fshr _ | cls _ | rbit _ | blend _ _ _ | mkpair _ _ | unpair _ _
  | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _
  | fcmp _ _ _ _ | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _
  | urem0 _ | srem0 _ =>
    simp [opCodeFiSupported] at hsup

/-! ## 5. `emitLoad`, `emitStore`, `emitArgsTo`, `emitRet`, `emitJumpMoves` -/

theorem emitLoad_wf_priv (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) (t : Ty) (a : Arg K i64)
    (ha : ArgInScope depth a) (hd : depth + 1 ≤ caller.privBase.toNat) :
    WfPrivNoTgts fns caller (QbeToRB64.emitLoad depth t a) := by
  have hdl := u16_lt (by omega : depth < caller.privBase.toNat) (by omega)
  have hmat := materializeArg_wf (fns := fns) hpb h65 depth depth a ha (by omega) (by omega)
  have hsa := hmat.2.1
  dsimp only [QbeToRB64.emitLoad]
  refine wfPrivNoTgts_append hmat.1 ?_
  cases t with
  | bool =>
    exact wfPrivNoTgts_singleton rfl
      (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
      (by (try dsimp only); simp only [RB64.Instr.privFree,
        Bool.and_eq_true, decide_eq_true_eq]; omega)
  | float _ | pair _ _ =>
    exact wfPrivNoTgts_singleton rfl rfl rfl
  | bits n =>
    dsimp only
    match (n + 7) / 8 with
    | 1 | 2 | 4 | 8 =>
      refine wfPrivNoTgts_cons rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
      split; · exact wfPrivNoTgts_nil
      exact wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree,
          Bool.and_eq_true, decide_eq_true_eq]; omega)
    | 0 | 3 | 5 | 6 | 7 | _ + 9 =>
      exact wfPrivNoTgts_singleton rfl rfl rfl

theorem emitStore_wf_priv (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (v : Arg K t) (a : Arg K i64)
    (hv : ArgInScope depth v) (ha : ArgInScope depth a)
    (hd : depth + 2 ≤ caller.privBase.toNat) :
    WfPrivNoTgts fns caller (QbeToRB64.emitStore depth v a) := by
  have hm1 := materializeArg_wf (fns := fns) hpb h65 depth depth v hv (by omega) (by omega)
  rcases h1 : QbeToRB64.materializeArg depth depth v with ⟨pre1, sv, sc1⟩
  rw [h1] at hm1
  have hm2 := materializeArg_wf (fns := fns) hpb h65 depth sc1 a ha (by omega) (by omega)
  rcases h2 : QbeToRB64.materializeArg depth sc1 a with ⟨pre2, sa, sc2⟩
  rw [h2] at hm2
  have hsv := hm1.2.1; have hsa := hm2.2.1
  dsimp only [QbeToRB64.emitStore]; rw [h1, h2]
  refine wfPrivNoTgts_append (wfPrivNoTgts_append hm1.1 hm2.1) ?_
  cases t with
  | bool =>
    exact wfPrivNoTgts_singleton rfl
      (by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
      (by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega)
  | float _ | pair _ _ =>
    exact wfPrivNoTgts_singleton rfl rfl rfl
  | bits n =>
    dsimp only
    match (n + 7) / 8 with
    | 1 | 2 | 4 | 8 =>
      exact wfPrivNoTgts_singleton rfl
        (by simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq]; omega)
    | 0 | 3 | 5 | 6 | 7 | _ + 9 =>
      exact wfPrivNoTgts_singleton rfl rfl rfl

theorem emitArgsTo_wf_priv (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) :
    {ts : List Ty} → (dstBase : Nat) → (args : Tup (Arg K) ts) →
    ArgsInScope depth args → depth ≤ caller.privBase.toNat →
    dstBase + ts.length ≤ caller.privBase.toNat →
    WfPrivNoTgts fns caller (QbeToRB64.emitArgsTo depth dstBase args)
  | [], _, (), _, _, _ => wfPrivNoTgts_nil
  | _ :: _, dstBase, (a, as), ⟨ha, has⟩, hd, hdst => by
    have h1 := emitSrcMove_wf (fns := fns) hpb (d := UInt16.ofNat dstBase)
      (src := jumpSrcOfArg depth a) (u16_lt (by simp at hdst; omega) (by omega)) (by
        intro s hs
        cases a with
        | var i =>
          dsimp only [jumpSrcOfArg] at hs; injection hs with h; subst h
          exact slotOf_lt_pb ha hd (by omega)
        | imm _ => cases hs)
    have hrest := emitArgsTo_wf_priv fns caller hpb h65 depth (dstBase + 1) as has hd
      (by simp at hdst; omega)
    exact wfPrivNoTgts_cons h1.1 h1.2.1 h1.2.2 hrest

theorem emitRet_wf_priv (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {rs : List Ty} (hrc : caller.retCount.toNat = rs.length)
    (vs : Tup (Arg K) rs) (hvs : ArgsInScope depth vs)
    (hd : depth + rs.length ≤ caller.privBase.toNat) :
    WfPrivNoTgts fns caller (QbeToRB64.emitRet depth vs) := by
  cases rs with
  | nil =>
    rcases vs with ⟨⟩
    exact wfPrivNoTgts_singleton rfl
      (by (try dsimp only); simp only [RB64.Instr.wf, hrc, List.length_nil, UInt16.toNat_zero,
        decide_eq_true_eq]; omega)
      (by (try dsimp only); simp only [RB64.Instr.privFree, hrc, List.length_nil, UInt16.toNat_zero,
        decide_eq_true_eq]; omega)
  | cons r0 rs0 =>
    rcases vs with ⟨a0, as0⟩
    cases rs0 with
    | nil =>
      rcases as0 with ⟨⟩
      cases a0 with
      | var i =>
        have hi := slotOf_lt_pb hvs.1 (by omega : depth ≤ caller.privBase.toNat) (by omega)
        exact wfPrivNoTgts_singleton rfl
          (by (try dsimp only); simp only [RB64.Instr.wf, hrc, List.length_singleton,
            decide_eq_true_eq]; omega)
          (by (try dsimp only); simp only [RB64.Instr.privFree, hrc, List.length_singleton,
            decide_eq_true_eq]; omega)
      | imm c =>
        have hpre := emitArgsTo_wf_priv fns caller hpb h65 depth depth (ts := [r0]) (.imm c, ())
          hvs (by omega) hd
        have hdl := u16_toNat_ofNat_lt (by omega : depth < 65536)
        exact wfPrivNoTgts_append hpre (wfPrivNoTgts_singleton rfl
          (by (try dsimp only); simp only [RB64.Instr.wf, hrc, hdl, decide_eq_true_eq]; omega)
          (by (try dsimp only); simp only [RB64.Instr.privFree, hrc, hdl,
            decide_eq_true_eq]; omega))
    | cons r1 rs1 =>
      have hpre := emitArgsTo_wf_priv fns caller hpb h65 depth depth (ts := r0 :: r1 :: rs1)
        (a0, as0) hvs (by omega) hd
      have hdl := u16_toNat_ofNat_lt (by omega : depth < 65536)
      exact wfPrivNoTgts_append hpre (wfPrivNoTgts_singleton rfl
        (by (try dsimp only); simp only [RB64.Instr.wf, hrc, hdl, decide_eq_true_eq]; omega)
        (by (try dsimp only); simp only [RB64.Instr.privFree, hrc, hdl, decide_eq_true_eq]; omega))

private theorem collectJumpMoves_bounds {depth : Nat} (hd65 : depth < 65536) :
    {ts : List Ty} → (dstBase : Nat) → (args : Tup (Arg K) ts) →
    ArgsInScope depth args → dstBase + ts.length < 65536 →
    (collectJumpMoves depth dstBase args).length ≤ ts.length ∧
    ∀ m ∈ collectJumpMoves depth dstBase args,
      m.1.toNat < dstBase + ts.length ∧ ∀ s, m.2 = .slot s → s.toNat < depth
  | [], _, (), _, _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | _ :: ts, dstBase, (a, as), ⟨ha, has⟩, hbd => by
    have ih := collectJumpMoves_bounds hd65 (dstBase + 1) as has (by simp at hbd; omega)
    have hdst : (UInt16.ofNat dstBase).toNat = dstBase :=
      u16_toNat_ofNat_lt (by simp at hbd; omega)
    dsimp only [collectJumpMoves]
    cases hjs : jumpSrcOfArg depth a with
    | imm _ =>
      refine ⟨by simp only [List.length_cons]; omega, fun m hm => ?_⟩
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨by dsimp only; rw [hdst]; simp only [List.length_cons]; omega,
          fun _ hs => by cases hs⟩
      · have := ih.2 m hm; exact ⟨by simp only [List.length_cons]; omega, this.2⟩
    | slot sv =>
      have hsv : sv.toNat < depth := by
        cases a with
        | var i =>
          dsimp only [jumpSrcOfArg] at hjs; injection hjs with h; subst h
          exact (slotOf_toNat ha hd65).2
        | imm _ => cases hjs
      by_cases heq : UInt16.ofNat dstBase == sv
      · simp only [heq, ↓reduceIte]
        exact ⟨by simp only [List.length_cons]; omega,
          fun m hm => by have := ih.2 m hm; exact ⟨by simp only [List.length_cons]; omega, this.2⟩⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp only [List.length_cons]; omega, fun m hm => ?_⟩
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact ⟨by dsimp only; rw [hdst]; simp only [List.length_cons]; omega, fun s hs => by
            injection hs with h; subst h; exact hsv⟩
        · have := ih.2 m hm; exact ⟨by simp only [List.length_cons]; omega, this.2⟩

theorem emitJumpMoves_wf_priv (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (hpb : caller.privBase.toNat < caller.numSlots.toNat) (h65 : caller.numSlots.toNat < 65536)
    (depth dstBase tgtPc : Nat) {ts : List Ty} (args : Tup (Arg K) ts)
    (hargs : ArgsInScope depth args)
    (hreq : max depth (dstBase + ts.length) + ts.length ≤ caller.privBase.toNat)
    (htgt : RB64.tgtInRange caller (UInt32.ofNat tgtPc) = true) :
    (∀ ins ∈ QbeToRB64.emitJumpMoves depth dstBase tgtPc args,
      ins.tgt? = none ∨ ins.tgt? = some (UInt32.ofNat tgtPc)) ∧
    AllWfPrivFree fns caller (QbeToRB64.emitJumpMoves depth dstBase tgtPc args) := by
  have hcb := collectJumpMoves_bounds (by omega : depth < 65536) dstBase args hargs (by omega)
  dsimp only [QbeToRB64.emitJumpMoves]
  split
  · refine ⟨fun ins h => ?_, fun ins h => ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at h
      rcases h with ⟨⟨d, src⟩, _, rfl⟩ | rfl
      · exact Or.inl (by cases src <;> rfl)
      · exact Or.inr rfl
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at h
      rcases h with ⟨⟨d, src⟩, hm, rfl⟩ | rfl
      · have hm' := hcb.2 (d, src) hm
        dsimp only at hm'
        have he := emitSrcMove_wf (fns := fns) hpb (d := d) (src := src) (by omega)
          (fun s hs => by have := hm'.2 s hs; omega)
        exact ⟨he.2.1, he.2.2⟩
      · exact ⟨by (try dsimp only); simp only [RB64.Instr.wf, htgt], rfl⟩
  · let scratchBase := max depth (dstBase + ts.length)
    refine ⟨fun ins h => ?_, fun ins h => ?_⟩
    · simp only [List.mem_append, List.mem_mapIdx, List.mem_singleton] at h
      rcases h with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl
      · exact Or.inl (by cases (collectJumpMoves depth dstBase args)[k].2 <;> rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [List.mem_append, List.mem_mapIdx, List.mem_singleton] at h
      rcases h with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl
      · have hm' := hcb.2 _ (List.getElem_mem hk)
        have hdsc := u16_lt (by omega : scratchBase + k < caller.privBase.toNat) (by omega)
        have he := emitSrcMove_wf (fns := fns) hpb (d := UInt16.ofNat (scratchBase + k))
          (src := (collectJumpMoves depth dstBase args)[k].2) hdsc
          (fun s hs => by have := hm'.2 s hs; omega)
        exact ⟨he.2.1, he.2.2⟩
      · have hm' := hcb.2 _ (List.getElem_mem hk)
        have hdsc := u16_lt (by omega : max depth (dstBase + ts.length) + k < caller.privBase.toNat)
          (by omega)
        rcases hmk : (collectJumpMoves depth dstBase args)[k] with ⟨dk, srck⟩
        rw [hmk] at hm'
        have hmd : dk.toNat < dstBase + ts.length := hm'.1
        exact ⟨by dsimp only; simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]; omega,
          by dsimp only; simp only [RB64.Instr.privFree,
            Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      · exact ⟨by (try dsimp only); simp only [RB64.Instr.wf, htgt], rfl⟩

end LeanQbe.T.FastInterp.RB64
