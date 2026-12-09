/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundMain

/-!
# End-to-End Function & Program Compiler Soundness (`MiniRustSpec.CompileSoundThm`)

Proves the top-level compiler soundness theorems for curated AeneasBelt-convergent
`MiniRustSpec` → `LeanQbe.T`:
- `compileValue_wp`: expression refinement for scalar constants, locals, unary `Neg`,
  binary arithmetic (`Add`/`Sub`/`Mul`/unsigned `Div`/`Rem`), and comparisons (`RelOp`).
- `compileStmt_wp` & `compileStmts_wp`: statement refinement for `StorageLive`, `StorageDead`,
  `Validate` (no-op on `BasicMem`), `PlaceMention`, `Deinit`, and `Assign (.Local _)`.
- `compileTerm_wp`: terminator refinement for `Goto`, `Switch`, `Unreachable`, `Intrinsic .Abort`
  / `.Assume`, and `Return`.
- **`compileParsedBody_sound`** & **`compileFunc_sound`**: full Knaster-Tarski refinement
  from `RegFuncWp` to `LeanQbe.T.Func.wp` (`<= std3`, `0` sorry, `0` axiom).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr
open LeanQbe.T (Arg Tup Sym CmpOp OpCode Expr Blocks Fn Func Module ModuleOk Env Cont Post XPost
  Closed vals i8 i16 i32 i64)

public section

/-! ## 1. `LocalName` Order & `SpecMap` Lookup / Update Lemmas (0 `sorry`) -/

@[expose] def lnNat (a : LocalName) : Nat := a.raw.raw.toNat

private theorem localName_compare_eq_u32 (r1 r2 : UInt32) :
    compare (LocalName.mk (Name.mk r1)) (LocalName.mk (Name.mk r2)) = compare r1 r2 := rfl

private theorem localName_compare_lt_iff (a b : LocalName) :
    compare a b = .lt ↔ lnNat a < lnNat b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  rw [localName_compare_eq_u32]
  simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, lnNat]
  by_cases hlt : r1.toNat < r2.toNat
  · simp [hlt]
  · by_cases heq : r1 = r2
    · simp [heq]
    · simp [hlt, heq]

private theorem localName_compare_eq_iff (a b : LocalName) :
    compare a b = .eq ↔ a = b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  rw [localName_compare_eq_u32]
  simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt]
  by_cases hlt : r1.toNat < r2.toNat
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro h; cases h; omega
  · by_cases heq : r1 = r2
    · subst heq; simp [hlt]
    · simp only [hlt, heq, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; cases h; exact (heq rfl).elim

private theorem localName_compare_gt_iff (a b : LocalName) :
    compare a b = .gt ↔ lnNat b < lnNat a := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  rw [localName_compare_eq_u32]
  simp only [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, lnNat]
  by_cases hlt : r1.toNat < r2.toNat
  · simp only [hlt, ↓reduceIte]; constructor <;> intro h <;> (try cases h) <;> omega
  · by_cases heq : r1 = r2
    · subst heq; simp [hlt]
    · simp only [hlt, heq, ↓reduceIte, true_iff]
      have hne : r1.toNat ≠ r2.toNat := fun h =>
        heq (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      omega

private theorem localName_beq_iff (a b : LocalName) : (a == b) = true ↔ a = b := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  constructor
  · intro h
    have : (r1 == r2) = true := h
    have : r1 = r2 := beq_iff_eq.mp this
    subst this; rfl
  · intro h; cases h; change (r1 == r1) = true; exact beq_iff_eq.mpr rfl

/-- Strictly ascending key order invariant on `SpecMap LocalName V`. -/
@[expose] def LocalKeysSorted {V : Type} (m : SpecMap LocalName V) : Prop :=
  List.Pairwise (fun a b => lnNat a < lnNat b) (m.entries.map Prod.fst)

theorem localKeysSorted_empty {V : Type} : LocalKeysSorted (SpecMap.empty (K := LocalName) (V :=
  V)) :=
  List.Pairwise.nil

theorem localKeysSorted_insertOnly {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) (k : LocalName) (v : V) :
    LocalKeysSorted (m.insertOnly k v) := by
  unfold LocalKeysSorted at hs ⊢
  unfold SpecMap.insertOnly SpecMap.insert
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      List.Pairwise (fun a b => lnNat a < lnNat b) ((SpecMap.insertSorted k v xs).2.map Prod.fst) ∧
      ∀ x ∈ (SpecMap.insertSorted k v xs).2.map Prod.fst, x = k ∨ x ∈ xs.map Prod.fst := by
    intro xs
    induction xs with
    | nil =>
        intro _
        refine ⟨by simp [SpecMap.insertSorted],
          fun x hx => by simp [SpecMap.insertSorted] at hx; exact Or.inl hx⟩
    | cons hd tl ih =>
        intro hpw
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        dsimp only [SpecMap.insertSorted]
        cases hc : compare k ek with
        | lt =>
            have hlt : lnNat k < lnNat ek := (localName_compare_lt_iff k ek).mp hc
            refine ⟨?_, ?_⟩
            · rw [List.map_cons, List.map_cons, List.pairwise_cons]
              refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hpw⟩
              rcases List.mem_cons.mp hy with rfl | htl
              · exact hlt
              · exact Nat.lt_trans hlt (hpw.1 y htl)
            · intro x hx
              simp only [List.map_cons, List.mem_cons] at hx ⊢
              rcases hx with rfl | rfl | htl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr htl)
        | eq =>
            have heq : k = ek := (localName_compare_eq_iff k ek).mp hc
            subst heq
            refine ⟨List.pairwise_cons.mpr ⟨hpw.1, hpw.2⟩, ?_⟩
            intro x hx
            simp only [List.map_cons, List.mem_cons] at hx ⊢
            rcases hx with rfl | htl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htl)
        | gt =>
            have hgt : lnNat ek < lnNat k := (localName_compare_gt_iff k ek).mp hc
            obtain ⟨ih_pw, ih_mem⟩ := ih hpw.2
            refine ⟨?_, ?_⟩
            · rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun y hy => ?_, ih_pw⟩
              rcases ih_mem y hy with rfl | htl
              · exact hgt
              · exact hpw.1 y htl
            · intro x hx
              simp only [List.map_cons, List.mem_cons] at hx ⊢
              rcases hx with rfl | htl
              · exact Or.inr (Or.inl rfl)
              · rcases ih_mem x htl with rfl | htl'
                · exact Or.inl rfl
                · exact Or.inr (Or.inr htl')
  exact (go m.entries hs).1

theorem localKeysSorted_remove {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) (k : LocalName) :
    LocalKeysSorted (m.remove k).2 := by
  unfold LocalKeysSorted at hs ⊢
  unfold SpecMap.remove
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      List.Pairwise (fun a b => lnNat a < lnNat b) ((SpecMap.removeSorted k xs).2.map Prod.fst) ∧
      ∀ x ∈ (SpecMap.removeSorted k xs).2.map Prod.fst, x ∈ xs.map Prod.fst := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨List.Pairwise.nil, fun _ hx => nomatch hx⟩
    | cons hd tl ih =>
        intro hpw
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        dsimp only [SpecMap.removeSorted]
        cases compare k ek with
        | lt => exact ⟨List.pairwise_cons.mpr hpw, fun _ hx => hx⟩
        | eq => exact ⟨hpw.2, fun _ hx => List.mem_cons_of_mem _ hx⟩
        | gt =>
            obtain ⟨ih_pw, ih_mem⟩ := ih hpw.2
            refine ⟨List.pairwise_cons.mpr ⟨fun y hy => hpw.1 y (ih_mem y hy), ih_pw⟩, ?_⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih_mem x htl)
  exact (go m.entries hs).1

theorem specMap_get_insertOnly_eq {V : Type} (m : SpecMap LocalName V)
    (k : LocalName) (v : V) :
    (m.insertOnly k v).get k = some v := by
  unfold SpecMap.insertOnly SpecMap.insert SpecMap.get
  have hself : (compare k k == .eq) = true :=
    beq_iff_eq.mpr ((localName_compare_eq_iff k k).mpr rfl)
  have go : ∀ (xs : List (LocalName × V)),
      ((SpecMap.insertSorted k v xs).2.find? (fun (ek, _) => compare ek k == .eq)) = some (k,
        v) := by
    intro xs
    induction xs with
    | nil => simp [SpecMap.insertSorted, hself]
    | cons hd tl ih =>
        rcases hd with ⟨ek, ev⟩
        dsimp only [SpecMap.insertSorted]
        cases hc : compare k ek with
        | lt => simp [hself]
        | eq => simp [hself]
        | gt =>
            have hne : (compare ek k == .eq) = false :=
              Bool.eq_false_iff.mpr fun h => by
                have heq : ek = k := (localName_compare_eq_iff ek k).mp (beq_iff_eq.mp h)
                subst heq
                rw [(localName_compare_eq_iff ek ek).mpr rfl] at hc; cases hc
            dsimp only; rw [List.find?_cons, hne]; exact ih
  dsimp only
  rw [go m.entries]

theorem specMap_get_insertOnly_ne {V : Type} (m : SpecMap LocalName V)
    {k k' : LocalName} (hne : k' ≠ k) (v : V) :
    (m.insertOnly k v).get k' = m.get k' := by
  unfold SpecMap.insertOnly SpecMap.insert SpecMap.get
  have hkf : (compare k k' == .eq) = false :=
    Bool.eq_false_iff.mpr fun h =>
      hne ((localName_compare_eq_iff k k').mp (beq_iff_eq.mp h)).symm
  have go : ∀ (xs : List (LocalName × V)),
      ((SpecMap.insertSorted k v xs).2.find? (fun (ek, _) => compare ek k' == .eq)) =
        xs.find? (fun (ek, _) => compare ek k' == .eq) := by
    intro xs
    induction xs with
    | nil => simp [SpecMap.insertSorted, hkf]
    | cons hd tl ih =>
        rcases hd with ⟨ek, ev⟩
        dsimp only [SpecMap.insertSorted]
        cases hc : compare k ek with
        | lt => simp [hkf]
        | eq =>
            have heq : k = ek := (localName_compare_eq_iff k ek).mp hc
            subst heq; simp [hkf]
        | gt =>
            dsimp only [List.find?]
            cases compare ek k' == .eq with
            | true => rfl
            | false => exact ih
  dsimp only
  rw [go m.entries]

theorem specMap_get_remove_sub {V : Type} {m : SpecMap LocalName V}
    (hs : LocalKeysSorted m) (k k' : LocalName) (v : V)
    (h : (m.remove k).2.get k' = some v) : m.get k' = some v := by
  unfold LocalKeysSorted at hs
  unfold SpecMap.remove at h
  unfold SpecMap.get at h ⊢
  have go : ∀ (xs : List (LocalName × V)),
      List.Pairwise (fun a b => lnNat a < lnNat b) (xs.map Prod.fst) →
      ∀ (p : LocalName × V),
        ((SpecMap.removeSorted k xs).2.find? (fun (ek, _) => compare ek k' == .eq)) = some p →
        xs.find? (fun (ek, _) => compare ek k' == .eq) = some p := by
    intro xs
    induction xs with
    | nil => intro _ p hp; simp [SpecMap.removeSorted] at hp
    | cons hd tl ih =>
        intro hpw p hp
        rcases hd with ⟨ek, ev⟩
        rw [List.map_cons, List.pairwise_cons] at hpw
        dsimp only [SpecMap.removeSorted] at hp
        cases hc : compare k ek with
        | lt => rw [hc] at hp; exact hp
        | eq =>
            rw [hc] at hp; dsimp only at hp
            have hp_mem : p ∈ tl := List.mem_of_find?_eq_some hp
            have hps := List.find?_some hp
            have hp_k : p.1 = k' := (localName_compare_eq_iff p.1 k').mp (beq_iff_eq.mp hps)
            have hlt : lnNat ek < lnNat k' := by
              rw [← hp_k]; exact hpw.1 p.1 (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)
            have hf : (compare ek k' == .eq) = false :=
              Bool.eq_false_iff.mpr fun hb => by
                have heq : ek = k' := (localName_compare_eq_iff ek k').mp (beq_iff_eq.mp hb)
                subst heq; exact Nat.lt_irrefl _ hlt
            simp only [List.find?, hf]
            exact hp
        | gt =>
            rw [hc] at hp; dsimp only [List.find?] at hp ⊢
            cases hf : compare ek k' == .eq with
            | true => rw [hf] at hp; exact hp
            | false => rw [hf] at hp; exact ih hpw.2 p hp
  cases hf : (SpecMap.removeSorted k m.entries).2.find? (fun (ek, _) => compare ek k' == .eq) with
  | none => rw [hf] at h; cases h
  | some p =>
      rw [hf] at h; cases h
      rw [go m.entries hs p hf]

theorem findLocalIdx_inj {locs : List (LocalName × STy)} {nm1 nm2 : LocalName}
    {idx : Nat} {s1 s2 : STy}
    (h1 : findLocalIdx locs nm1 = some (idx, s1))
    (h2 : findLocalIdx locs nm2 = some (idx, s2)) :
    nm1 = nm2 ∧ s1 = s2 := by
  unfold findLocalIdx at h1 h2
  have go : ∀ (k : Nat) (xs : List (LocalName × STy)),
      findLocalIdx.go nm1 k xs = some (idx, s1) →
      findLocalIdx.go nm2 k xs = some (idx, s2) →
      nm1 = nm2 ∧ s1 = s2 := by
    intro k xs
    induction xs generalizing k with
    | nil => intro h _; simp [findLocalIdx.go] at h
    | cons hd tl ih =>
        intro ha hb
        rcases hd with ⟨k', s'⟩
        dsimp only [findLocalIdx.go] at ha hb
        by_cases h1e : (k' == nm1) = true
        · simp only [h1e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl⟩
          by_cases h2e : (k' == nm2) = true
          · simp only [h2e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
            rcases hb with ⟨_, rfl⟩
            exact ⟨((localName_beq_iff k' nm1).mp h1e).symm.trans ((localName_beq_iff k' nm2).mp
              h2e), rfl⟩
          · simp only [h2e] at hb
            have hge : ∀ (m : Nat) (ys : List (LocalName × STy)),
                findLocalIdx.go nm2 m ys = some (k, s2) → m ≤ k := by
              intro m ys
              induction ys generalizing m with
              | nil => intro h; simp [findLocalIdx.go] at h
              | cons y ys' ihy =>
                  intro h; rcases y with ⟨yk, ys_s⟩; dsimp only [findLocalIdx.go] at h
                  split at h
                  · cases h; exact Nat.le_refl _
                  · exact Nat.le_of_succ_le (ihy (m + 1) h)
            have := hge (k + 1) tl hb
            omega
        · simp only [h1e] at ha
          by_cases h2e : (k' == nm2) = true
          · simp only [h2e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
            rcases hb with ⟨rfl, rfl⟩
            have hge : ∀ (m : Nat) (ys : List (LocalName × STy)),
                findLocalIdx.go nm1 m ys = some (k, s1) → m ≤ k := by
              intro m ys
              induction ys generalizing m with
              | nil => intro h; simp [findLocalIdx.go] at h
              | cons y ys' ihy =>
                  intro h; rcases y with ⟨yk, ys_s⟩; dsimp only [findLocalIdx.go] at h
                  split at h
                  · cases h; exact Nat.le_refl _
                  · exact Nat.le_of_succ_le (ihy (m + 1) h)
            have := hge (k + 1) tl ha
            omega
          · simp only [h2e] at hb
            exact ih (k + 1) ha hb
  exact go 0 locs h1 h2

/-! ## 2. Clean `RegEnvRel` Preservation Under Local Updates -/

theorem regEnvRel_insert_none {pf : ParsedFn}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys}
    (h : RegEnvRel pf locals qEnv) (nm : LocalName) :
    RegEnvRel pf (locals.insertOnly nm none) qEnv := by
  intro nm' idx s hidx v hv
  by_cases heq : nm' = nm
  · subst heq; rw [specMap_get_insertOnly_eq] at hv; cases hv
  · rw [specMap_get_insertOnly_ne _ heq] at hv
    exact h nm' idx s hidx v hv

theorem regEnvRel_remove {pf : ParsedFn}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys}
    (hs : LocalKeysSorted locals)
    (h : RegEnvRel pf locals qEnv) (nm : LocalName) :
    RegEnvRel pf (locals.remove nm).2 qEnv := by
  intro nm' idx s hidx v hv
  exact h nm' idx s hidx v (specMap_get_remove_sub hs nm nm' (some v) hv)

theorem regEnvRel_assign_local {pf : ParsedFn}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys}
    (h : RegEnvRel pf locals qEnv)
    {nm : LocalName} {idx : Nat} {s : STy}
    (hidx : findLocalIdx pf.localEntries nm = some (idx, s))
    {v : Value BasicProv} {sv : SVal QVal s} (hv : ValRel s v sv.eval) :
    RegEnvRel pf (locals.insertOnly nm (some v)) (qEnv.set idx sv) := by
  intro nm' idx' s' hidx' v' hv'
  by_cases heq : nm' = nm
  · subst heq
    rw [hidx] at hidx'; cases hidx'
    rw [specMap_get_insertOnly_eq] at hv'; cases hv'
    have hloc : pf.localSTys[idx]? = some s := findLocalIdx_getElem_localSTys hidx
    exact ⟨sv, senv_get_set_eq qEnv idx sv hloc, hv⟩
  · rw [specMap_get_insertOnly_ne _ heq] at hv'
    obtain ⟨sv', hget', hval'⟩ := h nm' idx' s' hidx' v' hv'
    have hne_idx : idx ≠ idx' := by
      intro hEq; subst hEq
      exact heq (findLocalIdx_inj hidx' hidx).1
    exact ⟨sv', (senv_get_set_ne qEnv sv hne_idx).trans hget', hval'⟩

/-! ## 3. Core Expression Refinement (`compileValue_wp`) -/

/-- Decidable syntactic predicate for scalar expressions with unsigned div/rem and depth `<
  fuel`. -/
@[expose] def CoreExprWf : Nat → ValueExpr → Bool
  | 0, _ => false
  | _ + 1, .Constant (.Int _) (.Int it) => (STy.ofTy (.Int it)).isSome
  | _ + 1, .Constant (.Bool _) .Bool => true
  | _ + 1, .Constant (.PointerWithoutProvenance _) (.Ptr pt) => pt.metaKind == .None
  | _ + 1, .Tuple [] ty => STy.ofTy ty == some .unit
  | _ + 1, .Load (.Local _) => true
  | fuel + 1, .UnOp (.Int .Neg) arg => CoreExprWf fuel arg
  | fuel + 1, .BinOp (.Int op) lhs rhs =>
      (match op with
       | .Add | .AddUnchecked | .Sub | .SubUnchecked | .Mul | .MulUnchecked
       | .Div | .DivExact | .Rem => true
       | _ => false) && CoreExprWf fuel lhs && CoreExprWf fuel rhs
  | fuel + 1, .BinOp (.Rel _) lhs rhs => CoreExprWf fuel lhs && CoreExprWf fuel rhs
  | _, _ => false

/-- `CoreExprUnsignedDiv` ensures any `Div`/`DivExact`/`Rem` operates on unsigned ints. -/
@[expose] def CoreExprUnsignedDiv (pf : ParsedFn) (locals : SpecMap LocalName (Option (Value
  BasicProv)))
    (mem : BasicMem X86_64) : ValueExpr → Prop
  | .UnOp (.Int .Neg) arg => CoreExprUnsignedDiv pf locals mem arg
  | .BinOp (.Int op) lhs rhs =>
      CoreExprUnsignedDiv pf locals mem lhs ∧ CoreExprUnsignedDiv pf locals mem rhs ∧
      (∀ l it, regEvalVal pf.fn locals mem lhs = some ⟨.Int l, .Int it⟩ → CoreBinOpOk op it)
  | .BinOp (.Rel _) lhs rhs =>
      CoreExprUnsignedDiv pf locals mem lhs ∧ CoreExprUnsignedDiv pf locals mem rhs
  | _ => True

private theorem intType_beq_iff (a b : IntType) : (a == b) = true ↔ a = b := by
  rcases a with ⟨s1, ⟨n1⟩⟩; rcases b with ⟨s2, ⟨n2⟩⟩
  cases s1 <;> cases s2
  · change (true && (n1 == n2)) = true ↔ _
    simp only [Bool.true_and, beq_iff_eq]
    exact ⟨fun h => by subst h; rfl, fun h => by cases h; rfl⟩
  · change (false && (n1 == n2)) = true ↔ _
    simp
  · change (false && (n1 == n2)) = true ↔ _
    simp
  · change (true && (n1 == n2)) = true ↔ _
    simp only [Bool.true_and, beq_iff_eq]
    exact ⟨fun h => by subst h; rfl, fun h => by cases h; rfl⟩

theorem regEvalVal_hasSTy {pf : ParsedFn} {locals : SpecMap LocalName (Option (Value BasicProv))}
    {mm : BasicMem X86_64}
    (hlocs : ∀ nm ty, pf.fn.locals.get nm = some ty →
      ∃ idx s, findLocalIdx pf.localEntries nm = some (idx, s) ∧ STy.ofTy ty = some s) :
    ∀ (fuel : Nat) (ve : ValueExpr) {mv : Value BasicProv} {ty : Ty},
      CoreExprWf fuel ve = true →
      regEvalVal pf.fn locals mm ve = some ⟨mv, ty⟩ →
      ∃ s, STy.ofTy ty = some s
  | 0, _, _, _, hwf, _ => by cases hwf
  | _ + 1, .Constant c ty, _, _, hwf, heval => by
      cases c <;> cases ty <;> try cases heval
      · dsimp only [regEvalVal] at heval; split at heval <;> try cases heval
        dsimp only [CoreExprWf] at hwf
        cases hs : STy.ofTy _ with
        | none => rw [hs] at hwf; cases hwf
        | some s => exact ⟨s, rfl⟩
      · exact ⟨.bool, rfl⟩
      · dsimp only [CoreExprWf] at hwf
        dsimp only [regEvalVal] at heval; split at heval <;> try cases heval
        exact ⟨.ptr, by dsimp only [STy.ofTy]; rw [hwf]; rfl⟩
  | _ + 1, .Tuple elems ty, _, _, hwf, heval => by
      cases elems with
      | cons _ _ => cases heval
      | nil =>
          dsimp only [regEvalVal] at heval
          cases hs : STy.ofTy ty with
          | none => rw [hs] at heval; cases heval
          | some s =>
              cases s with
              | unit => rw [hs] at heval; cases heval; exact ⟨.unit, hs⟩
              | _ => rw [hs] at heval; cases heval
  | _ + 1, .Load pe, _, _, hwf, heval => by
      cases pe with
      | Local nm =>
          dsimp only [regEvalVal] at heval
          cases hloc : locals.get nm with
          | none => rw [hloc] at heval; cases heval
          | some optV =>
              rw [hloc] at heval
              cases optV with
              | none => cases heval
              | some _ =>
                  cases hty : pf.fn.locals.get nm with
                  | none => rw [hty] at heval; cases heval
                  | some ty0 =>
                      rw [hty] at heval; cases heval
                      obtain ⟨_, s, _, hs⟩ := hlocs nm _ hty
                      exact ⟨s, hs⟩
      | _ => cases hwf
  | fuel + 1, .UnOp op arg, _, _, hwf, heval => by
      cases op with
      | Cast _ => cases hwf
      | Int iop =>
          cases iop with
          | BitNot => cases hwf
          | Neg =>
              dsimp only [regEvalVal] at heval
              cases harg : regEvalVal pf.fn locals mm arg with
              | none => rw [harg] at heval; cases heval
              | some tv =>
                  rw [harg] at heval
                  rcases tv with ⟨av, aty⟩
                  cases av <;> cases aty <;> try cases heval
                  exact regEvalVal_hasSTy hlocs fuel arg hwf harg
  | fuel + 1, .BinOp op lhs rhs, _, _, hwf, heval => by
      cases op with
      | IntWithOverflow _ | PtrOffset _ => cases hwf
      | Int iop =>
          dsimp only [CoreExprWf] at hwf; simp only [Bool.and_eq_true] at hwf
          dsimp only [regEvalVal] at heval
          cases hl : regEvalVal pf.fn locals mm lhs with
          | none => rw [hl] at heval; cases heval
          | some ltv =>
              rw [hl] at heval
              cases hr : regEvalVal pf.fn locals mm rhs with
              | none => rw [hr] at heval; cases heval
              | some rtv =>
                  rw [hr] at heval
                  rcases ltv with ⟨lv, lty⟩; rcases rtv with ⟨rv, rty⟩
                  cases lv <;> cases lty <;> cases rv <;> cases rty <;>
                    simp only [Bind.bind, Option.bind] at heval <;> try cases heval
                  split at heval <;> try cases heval
                  cases hres : evalIntBinOp iop _ _ _ <;> rw [hres] at heval <;> cases heval
                  exact regEvalVal_hasSTy hlocs fuel lhs hwf.1.2 hl
      | Rel rop =>
          dsimp only [regEvalVal] at heval
          cases hl : regEvalVal pf.fn locals mm lhs with
          | none => rw [hl] at heval; cases heval
          | some ltv =>
              rw [hl] at heval
              cases hr : regEvalVal pf.fn locals mm rhs with
              | none => rw [hr] at heval; cases heval
              | some rtv =>
                  rw [hr] at heval
                  rcases ltv with ⟨lv, lty⟩; rcases rtv with ⟨rv, rty⟩
                  cases lv <;> cases lty <;> cases rv <;> cases rty <;>
                    simp only [Bind.bind, Option.bind] at heval <;> try cases heval
                  · split at heval <;> cases heval; exact ⟨.bool, rfl⟩
                  · exact ⟨.bool, rfl⟩
  | _ + 1, .Variant _ _ _, _, _, hwf, _ => by cases hwf
  | _ + 1, .GetDiscriminant _, _, _, hwf, _ => by cases hwf
  | _ + 1, .AddrOf _ _, _, _, hwf, _ => by cases hwf

theorem sty_ofTy_int_inv {it : IntType} {s : STy} (h : STy.ofTy (.Int it) = some s) :
    ∃ hsz, s = .int it hsz := by
  unfold STy.ofTy at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h

theorem compileExprAux_val_wp {Γ : Env} {rs : List QTy} {Q : Post rs} {X : XPost}
    {pf : ParsedFn} {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys} {mm : BasicMem X86_64} {km : Mem 64}
    (hlocs : ∀ nm ty, pf.fn.locals.get nm = some ty →
      ∃ idx s, findLocalIdx pf.localEntries nm = some (idx, s) ∧ STy.ofTy ty = some s)
    (henv : RegEnvRel pf locals qEnv) :
    ∀ (fuel : Nat) (ve : ValueExpr) {mv : Value BasicProv} {ty : Ty} {s : STy},
      CoreExprWf fuel ve = true →
      CoreExprUnsignedDiv pf locals mm ve →
      regEvalVal pf.fn locals mm ve = some ⟨mv, ty⟩ →
      STy.ofTy ty = some s →
      ∀ {k : Sum (Arg QVal i64 × Ty) ((s' : STy) × SVal QVal s') → Expr QVal Cont rs},
        (∀ sv : SVal QVal s, ValRel s mv sv.eval →
          LeanQbe.T.wp Γ Q X (k (.inr ⟨s, sv⟩)) km) →
        LeanQbe.T.wp Γ Q X (compileExprAux pf qEnv fuel (.inr ve) k) km
  | 0, _, _, _, _, hwf, _, _, _, _, _ => by cases hwf
  | fuel + 1, .Constant c ty, mv, ty', s, hwf, _, heval, hsty, k, hk => by
      cases c with
      | Int i =>
          cases ty with
          | Int it =>
              dsimp only [regEvalVal] at heval
              split at heval
              · rename_i hrep; cases heval
                obtain ⟨hsz, rfl⟩ := sty_ofTy_int_inv hsty
                dsimp only [compileExprAux]
                rw [hsty]
                exact hk (.int hsz (.imm (intToBitVec it i))) ⟨hrep, rfl⟩
              · cases heval
          | _ => cases heval
      | Bool b =>
          cases ty with
          | Bool =>
              dsimp only [regEvalVal] at heval; cases heval
              dsimp only [STy.ofTy] at hsty; cases hsty
              exact hk (.bool (.imm b)) rfl
          | _ => cases heval
      | PointerWithoutProvenance addr =>
          cases ty with
          | Ptr pt =>
              dsimp only [regEvalVal] at heval
              split at heval
              · rename_i hinb; cases heval
                dsimp only [STy.ofTy] at hsty
                split at hsty
                · cases hsty
                  dsimp only [compileExprAux]
                  have hsty' : STy.ofTy (.Ptr pt) = some .ptr := by
                    dsimp only [STy.ofTy]; split <;> trivial
                  rw [hsty']
                  exact hk (.ptr (.imm (BitVec.ofNat 64 addr.toNat))) ⟨rfl, hinb, rfl⟩
                · cases hsty
              · cases heval
          | _ => cases heval
      | FnPointer _ => cases heval
  | fuel + 1, .Tuple elems ty, mv, ty', s, hwf, _, heval, hsty, k, hk => by
      cases elems with
      | cons _ _ => cases heval
      | nil =>
          dsimp only [regEvalVal] at heval
          cases hs0 : STy.ofTy ty with
          | none => rw [hs0] at heval; cases heval
          | some s0 =>
              rw [hs0] at heval
              cases s0 with
              | unit =>
                  cases heval
                  rw [hs0] at hsty; cases hsty
                  dsimp only [compileExprAux]
                  rw [hs0]
                  exact hk .unit trivial
              | _ => cases heval
  | fuel + 1, .Load pe, mv, ty, s, hwf, _, heval, hsty, k, hk => by
      cases pe with
      | Local nm =>
          dsimp only [regEvalVal] at heval
          cases hloc : locals.get nm with
          | none => rw [hloc] at heval; cases heval
          | some optV =>
              rw [hloc] at heval
              cases optV with
              | none => cases heval
              | some v0 =>
                  cases hty : pf.fn.locals.get nm with
                  | none => rw [hty] at heval; cases heval
                  | some ty0 =>
                      rw [hty] at heval; cases heval
                      obtain ⟨idx, s0, hidx, hs0⟩ := hlocs nm ty hty
                      rw [hs0] at hsty; cases hsty
                      obtain ⟨sv, hget, hval⟩ := henv nm idx s hidx mv hloc
                      dsimp only [compileExprAux]
                      rw [hidx]; dsimp only; rw [hget]
                      exact hk sv hval
      | _ => cases hwf
  | fuel + 1, .UnOp op arg, mv, ty, s, hwf, hud, heval, hsty, k, hk => by
      cases op with
      | Cast _ => cases hwf
      | Int iop =>
          cases iop with
          | BitNot => cases hwf
          | Neg =>
              dsimp only [regEvalVal] at heval
              cases harg : regEvalVal pf.fn locals mm arg with
              | none => rw [harg] at heval; cases heval
              | some tv =>
                  rw [harg] at heval
                  rcases tv with ⟨av, aty⟩
                  cases av with
                  | Int v =>
                      cases aty with
                      | Int it =>
                          cases heval
                          obtain ⟨hsz, rfl⟩ := sty_ofTy_int_inv hsty
                          dsimp only [compileExprAux]
                          refine compileExprAux_val_wp hlocs henv fuel arg hwf hud harg hsty ?_
                          intro sv hsv
                          cases sv with
                          | int _ a =>
                              rcases hsv with ⟨_, ha⟩
                              dsimp only [compileUnOpVal, emitIntUnOp]
                              apply letOp1_wp
                              dsimp only [OpCode.wp, LeanQbe.T.lift1, LeanQbe.T.Ty.hasFloat]
                              refine hk (.int hsz (.var (-a.val))) ⟨canRepresent_bringInBounds it
                                (-v) hsz, ?_⟩
                              change -a.val = intToBitVec it (it.bringInBounds (-v))
                              rw [ha, intToBitVec_bringInBounds it (-v) hsz, intToBitVec_neg]
                      | _ => cases heval
                  | _ => cases heval
  | fuel + 1, .BinOp op lhs rhs, mv, ty, s, hwf, hud, heval, hsty, k, hk => by
      cases op with
      | IntWithOverflow _ | PtrOffset _ => cases hwf
      | Int iop =>
          dsimp only [CoreExprWf] at hwf
          simp only [Bool.and_eq_true] at hwf
          rcases hwf with ⟨⟨_, hwfL⟩, hwfR⟩
          rcases hud with ⟨hudL, hudR, hokOp⟩
          dsimp only [regEvalVal] at heval
          cases hl : regEvalVal pf.fn locals mm lhs with
          | none => rw [hl] at heval; cases heval
          | some ltv =>
              rw [hl] at heval
              cases hr : regEvalVal pf.fn locals mm rhs with
              | none => rw [hr] at heval; cases heval
              | some rtv =>
                  rw [hr] at heval
                  rcases ltv with ⟨lv, lty⟩; rcases rtv with ⟨rv, rty⟩
                  cases lv with
                  | Int li =>
                      cases lty with
                      | Int it1 =>
                          cases rv with
                          | Int ri =>
                              cases rty with
                              | Int it2 =>
                                  simp only [Bind.bind, Option.bind] at heval
                                  by_cases heq : (it2 == it1) = true
                                  · have hit : it2 = it1 := (intType_beq_iff it2 it1).mp heq
                                    cases hit
                                    simp only [heq, ↓reduceIte] at heval
                                    cases hres : evalIntBinOp iop it1 li ri with
                                    | none => rw [hres] at heval; cases heval
                                    | some res =>
                                        rw [hres] at heval; cases heval
                                        obtain ⟨hsz, rfl⟩ := sty_ofTy_int_inv hsty
                                        dsimp only [compileExprAux]
                                        refine compileExprAux_val_wp hlocs henv fuel lhs hwfL
                                          hudL hl hsty ?_
                                        intro lsv hlsv
                                        refine compileExprAux_val_wp hlocs henv fuel rhs hwfR
                                          hudR hr hsty ?_
                                        intro rsv hrsv
                                        cases lsv with
                                        | int _ la =>
                                            cases rsv with
                                            | int _ ra =>
                                                rcases hlsv with ⟨hlrep, hla⟩
                                                rcases hrsv with ⟨hrrep, hra⟩
                                                dsimp only [compileBinOpVal]
                                                simp only [↓reduceDIte]
                                                exact emitIntBinOp_wp iop hsz (hokOp li it1 hl)
                                                  hlrep hrrep hres hla hra hk
                                  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at heval
                                    cases heval
                              | _ => cases heval
                          | _ => cases heval
                      | _ => cases heval
                  | _ => cases heval
      | Rel rop =>
          dsimp only [CoreExprWf] at hwf
          simp only [Bool.and_eq_true] at hwf
          rcases hwf with ⟨hwfL, hwfR⟩
          rcases hud with ⟨hudL, hudR⟩
          dsimp only [regEvalVal] at heval
          cases hl : regEvalVal pf.fn locals mm lhs with
          | none => rw [hl] at heval; cases heval
          | some ltv =>
              rw [hl] at heval
              cases hr : regEvalVal pf.fn locals mm rhs with
              | none => rw [hr] at heval; cases heval
              | some rtv =>
                  rw [hr] at heval
                  rcases ltv with ⟨lv, lty⟩; rcases rtv with ⟨rv, rty⟩
                  cases lv with
                  | Int li =>
                      cases lty with
                      | Int it1 =>
                          cases rv with
                          | Int ri =>
                              cases rty with
                              | Int it2 =>
                                  simp only [Bind.bind, Option.bind] at heval
                                  by_cases heq : (it2 == it1) = true
                                  · have hit : it2 = it1 := (intType_beq_iff it2 it1).mp heq
                                    cases hit
                                    simp only [heq, ↓reduceIte] at heval
                                    cases heval
                                    dsimp only [STy.ofTy] at hsty; cases hsty
                                    cases hsty1 : STy.ofTy (.Int it1) with
                                    | none =>
                                        obtain ⟨s1, hs1⟩ := regEvalVal_hasSTy hlocs fuel lhs hwfL hl
                                        rw [hs1] at hsty1; cases hsty1
                                    | some s1 =>
                                        obtain ⟨hsz, rfl⟩ := sty_ofTy_int_inv hsty1
                                        dsimp only [compileExprAux]
                                        refine compileExprAux_val_wp hlocs henv fuel lhs hwfL
                                          hudL hl hsty1 ?_
                                        intro lsv hlsv
                                        refine compileExprAux_val_wp hlocs henv fuel rhs hwfR
                                          hudR hr hsty1 ?_
                                        intro rsv hrsv
                                        cases lsv with
                                        | int _ la =>
                                            cases rsv with
                                            | int _ ra =>
                                                rcases hlsv with ⟨hlrep, hla⟩
                                                rcases hrsv with ⟨hrrep, hra⟩
                                                dsimp only [compileBinOpVal]
                                                simp only [↓reduceDIte]
                                                apply letOp2_wp
                                                dsimp only [OpCode.wp, LeanQbe.T.liftCmp,
                                                  LeanQbe.T.Ty.hasFloat, Bool.false_eq_true,
                                                    ↓reduceIte]
                                                refine hk (.bool (.var _)) ?_
                                                change CmpOp.evalBits (relOpToCmpOp rop
                                                  it1.signed) la.val ra.val =
                                                  evalRelOp rop li ri
                                                rw [hla, hra]
                                                exact cmp_relOp_eq hsz rop hlrep hrrep
                                  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at heval
                                    cases heval
                              | _ => cases heval
                          | _ => cases heval
                      | _ => cases heval
                  | Ptr lp =>
                      cases lty with
                      | Ptr pt1 =>
                          cases rv with
                          | Ptr rp =>
                              cases rty with
                              | Ptr pt2 =>
                                  cases heval
                                  dsimp only [STy.ofTy] at hsty; cases hsty
                                  obtain ⟨s1, hs1⟩ := regEvalVal_hasSTy hlocs fuel lhs hwfL hl
                                  obtain ⟨s2, hs2⟩ := regEvalVal_hasSTy hlocs fuel rhs hwfR hr
                                  dsimp only [compileExprAux]
                                  refine compileExprAux_val_wp hlocs henv fuel lhs hwfL hudL hl
                                    hs1 ?_
                                  intro lsv hlsv
                                  refine compileExprAux_val_wp hlocs henv fuel rhs hwfR hudR hr
                                    hs2 ?_
                                  intro rsv hrsv
                                  cases lsv with
                                  | ptr la =>
                                      cases rsv with
                                      | ptr ra =>
                                          rcases hlsv with ⟨_, hlinb, hla⟩
                                          rcases hrsv with ⟨_, hrinb, hra⟩
                                          dsimp only [compileBinOpVal]
                                          apply letOp2_wp
                                          dsimp only [OpCode.wp, LeanQbe.T.liftCmp,
                                            LeanQbe.T.Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
                                          refine hk (.bool (.var _)) ?_
                                          change CmpOp.evalBits (relOpToCmpOp rop .Unsigned)
                                            la.val ra.val =
                                            evalRelOp rop lp.thin_pointer.addr rp.thin_pointer.addr
                                          rw [hla, hra]
                                          exact cmp_relOp_ptr_eq rop hlinb hrinb
                                      | unit | bool | int _ _ => exact hrsv.elim
                                  | unit | bool | int _ _ => exact hlsv.elim
                              | _ => cases heval
                          | _ => cases heval
                      | _ => cases heval
                  | _ => cases heval
  | _ + 1, .Variant _ _ _, _, _, _, hwf, _, _, _, _, _ => by cases hwf
  | _ + 1, .GetDiscriminant _, _, _, _, hwf, _, _, _, _, _ => by cases hwf
  | _ + 1, .AddrOf _ _, _, _, _, hwf, _, _, _, _, _ => by cases hwf

/-! ## 4. Statement, Terminator, Body & Function Refinement (`compileFunc_sound`) -/

/-- Decidable syntactic well-formedness for a statement in the core scalar fragment. -/
@[expose] def CoreStmtWf : Statement → Bool
  | .StorageLive _ | .StorageDead _ | .Validate _ _ | .PlaceMention _ | .Deinit (.Local _) => true
  | .Assign (.Local _) rhs => CoreExprWf 32 rhs
  | _ => false

/-- Decidable syntactic well-formedness for a terminator in the core scalar fragment. -/
@[expose] def CoreTermWf : Terminator → Bool
  | .Goto _ | .Unreachable | .Return | .Intrinsic .Abort _ _ _ => true
  | .Switch val _ _ => CoreExprWf 32 val
  | .Intrinsic .Assume [cond] _ (some _) => CoreExprWf 32 cond
  | _ => false

/-- Unsigned-div/rem condition on a single statement. -/
@[expose] def CoreStmtUnsignedDiv (pf : ParsedFn)
    (locals : SpecMap LocalName (Option (Value BasicProv))) (mem : BasicMem X86_64) :
    Statement → Prop
  | .Assign (.Local _) rhs => CoreExprUnsignedDiv pf locals mem rhs
  | _ => True

/-- Semantic unsigned-div/rem + switch-key-representability side-condition for a function body. -/
@[expose] def CoreFnOk (pf : ParsedFn) : Prop :=
  (∀ nm ty, pf.fn.locals.get nm = some ty →
    ∃ idx s, findLocalIdx pf.localEntries nm = some (idx, s) ∧ STy.ofTy ty = some s) ∧
  (∀ nm blk, pf.fn.blocks.get nm = some blk →
    ∃ idx, findBbIdx pf.bbEntries nm = some idx ∧ pf.bbEntries[idx]? = some (nm, blk)) ∧
  (∀ p ∈ pf.bbEntries,
    (∀ s ∈ p.2.statements, CoreStmtWf s = true) ∧ CoreTermWf p.2.terminator = true) ∧
  (∀ (st : RegFrameState) blk s, pf.fn.blocks.get st.bb = some blk → s ∈ blk.statements →
    CoreStmtUnsignedDiv pf st.locals st.mem s) ∧
  (∀ (st : RegFrameState) blk, pf.fn.blocks.get st.bb = some blk →
    match blk.terminator with
    | .Switch val cases _ =>
        CoreExprUnsignedDiv pf st.locals st.mem val ∧
        (∀ i it, regEvalVal pf.fn st.locals st.mem val = some ⟨.Int i, .Int it⟩ →
          ∀ k tgt, (k, tgt) ∈ cases.entries → it.canRepresent k = true) ∧
        (∀ b, regEvalVal pf.fn st.locals st.mem val = some ⟨.Bool b, .Bool⟩ →
          ∀ k tgt, (k, tgt) ∈ cases.entries → IntType.U8.canRepresent k = true)
    | .Intrinsic .Assume [cond] _ (some _) =>
        CoreExprUnsignedDiv pf st.locals st.mem cond
    | _ => True)

theorem compileStmt_wp {Γ : Env} {rs : List QTy} {Q : Post rs} {X : XPost}
    {pf : ParsedFn} {st st' : RegFrameState} {qEnv : SEnv QVal pf.localSTys} {km : Mem 64}
    (hlocs : ∀ nm ty, pf.fn.locals.get nm = some ty →
      ∃ idx s, findLocalIdx pf.localEntries nm = some (idx, s) ∧ STy.ofTy ty = some s)
    (hsort : LocalKeysSorted st.locals)
    (henv : RegEnvRel pf st.locals qEnv)
    (s : Statement) (hwf : CoreStmtWf s = true)
    (hud : CoreStmtUnsignedDiv pf st.locals st.mem s)
    (hstep : regStepStmt pf.fn st s = some st')
    {k : SEnv QVal pf.localSTys → Expr QVal Cont rs}
    (hk : ∀ qEnv', LocalKeysSorted st'.locals → RegEnvRel pf st'.locals qEnv' → st'.mem = st.mem →
      LeanQbe.T.wp Γ Q X (k qEnv') km) :
    LeanQbe.T.wp Γ Q X (compileStmt pf qEnv s k) km := by
  cases s with
  | StorageLive nm =>
      dsimp only [regStepStmt] at hstep
      split at hstep
      · cases hstep
      · cases hstep
        exact hk qEnv (localKeysSorted_insertOnly hsort nm none) (regEnvRel_insert_none henv nm) rfl
  | StorageDead nm =>
      dsimp only [regStepStmt] at hstep
      split at hstep
      · cases hstep
        exact hk qEnv (localKeysSorted_remove hsort nm) (regEnvRel_remove hsort henv nm) rfl
      · cases hstep
  | Validate _ _ | PlaceMention _ =>
      dsimp only [regStepStmt] at hstep; cases hstep
      exact hk qEnv hsort henv rfl
  | Deinit pe =>
      cases pe with
      | Local nm =>
          dsimp only [regStepStmt] at hstep
          split at hstep
          · cases hstep
            exact hk qEnv (localKeysSorted_insertOnly hsort nm none) (regEnvRel_insert_none henv
              nm) rfl
          · cases hstep
      | _ => cases hwf
  | SetDiscriminant _ _ => cases hwf
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          dsimp only [regStepStmt] at hstep
          split at hstep
          · cases hstep
          · cases hdstTy : pf.fn.locals.get nm with
            | none => rw [hdstTy] at hstep; cases hstep
            | some dstTy =>
                rw [hdstTy] at hstep
                cases hrhs : regEvalVal pf.fn st.locals st.mem rhs with
                | none => rw [hrhs] at hstep; cases hstep
                | some tv =>
                    rw [hrhs] at hstep
                    simp only [Bind.bind, Option.bind] at hstep
                    split at hstep
                    · cases hstep
                    · rename_i htyEq
                      cases hstep
                      rcases tv with ⟨mv, ty⟩
                      obtain ⟨idx, sDst, hidx, hsDst⟩ := hlocs nm dstTy hdstTy
                      obtain ⟨sVal, hsVal⟩ := regEvalVal_hasSTy hlocs 32 rhs hwf hrhs
                      have hsEq : sVal = sDst := by
                        have hnot : (STy.ofTy ty != STy.ofTy dstTy) = false :=
                          Bool.eq_false_iff.mpr htyEq
                        rw [hsVal, hsDst] at hnot
                        have hbeq : (some sVal == some sDst) = true := by
                          simpa [bne] using hnot
                        exact Option.some.inj (beq_iff_eq.mp hbeq)
                      subst hsEq
                      dsimp only [compileStmt]
                      rw [hidx]; dsimp only [compileValue]
                      refine compileExprAux_val_wp hlocs henv 32 rhs hwf hud hrhs hsVal ?_
                      intro sv hsv
                      exact hk (qEnv.set idx sv)
                        (localKeysSorted_insertOnly hsort nm (some mv))
                        (regEnvRel_assign_local henv hidx hsv) rfl
      | _ => cases hwf

private theorem regStepStmt_bb_stmtIdx {fn : Function} {st st' : RegFrameState} {s : Statement}
    (h : regStepStmt fn st s = some st') :
    st'.bb = st.bb ∧ st'.stmtIdx = st.stmtIdx + 1 := by
  cases s with
  | StorageLive nm => dsimp only [regStepStmt] at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
  | StorageDead nm => dsimp only [regStepStmt] at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
  | Validate _ _ | PlaceMention _ => dsimp only [regStepStmt] at h; cases h; exact ⟨rfl, rfl⟩
  | SetDiscriminant _ _ => cases h
  | Deinit pe =>
      cases pe with
      | Local nm => dsimp only [regStepStmt] at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
      | _ => cases h
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          dsimp only [regStepStmt] at h
          split at h
          · cases h
          · cases h1 : fn.locals.get nm <;> rw [h1] at h
            · cases h
            · cases h2 : regEvalVal fn st.locals st.mem rhs <;> rw [h2] at h
              · cases h
              · simp only [Bind.bind, Option.bind] at h
                split at h <;> cases h; exact ⟨rfl, rfl⟩
      | Deref ptrExpr ty =>
          dsimp only [regStepStmt] at h
          cases h1 : regEvalVal fn st.locals st.mem ptrExpr <;> rw [h1] at h
          · cases h
          · rename_i tv; rcases tv with ⟨v, _⟩
            cases v <;> simp only [Bind.bind, Option.bind] at h <;> try cases h
            cases h2 : regEvalVal fn st.locals st.mem rhs <;> rw [h2] at h
            · cases h
            · dsimp only at h
              cases h3 : memStoreVal X86_64 st.mem _ ty _ <;> rw [h3] at h <;> cases h
              exact ⟨rfl, rfl⟩
      | _ => cases h

/-- End-to-end refinement of `compileParsedBody`: any `RegSafeExec` proof on `pf.fn`
(with `CoreFnOk pf`) transfers directly to `LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf)`. -/
theorem compileParsedBody_sound {Γ : Env} {sigs : FnSigEnv} {pf : ParsedFn}
    (hok : CoreFnOk pf)
    (hargsLen : pf.fn.args.length = pf.argIdxs.length)
    (hargsMatch : ∀ i (h1 : i < pf.fn.args.length) (h2 : i < pf.argIdxs.length),
      findLocalIdx pf.localEntries pf.fn.args[i] = some pf.argIdxs[i])
    (hretIdx : findLocalIdx pf.localEntries pf.fn.ret = some (pf.retIdx, pf.retSTy))
    (hstart : findBbIdx pf.bbEntries pf.fn.start = some pf.startBbIdx)
    {args : List (Value BasicProv)} {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {mm : BasicMem X86_64} {km : Mem 64}
    {Qmr : Value BasicProv → BasicMem X86_64 → Prop} {Amr : BasicMem X86_64 → Prop}
    {Q : Post pf.retSTy.flatTys} {X : XPost}
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hMem : MemRel mm km)
    (hWp : RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args mm Qmr Amr)
    (hQ : ∀ mv mm' qr, ValRel pf.retSTy mv qr → MemRel mm' km → Qmr mv mm' → Q qr km)
    (hA : ∀ mm', MemRel mm' km → Amr mm' → X mrSpecAbortSym [] () km) :
    LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf) qArgs km Q X := by
  obtain ⟨hlocs, hbbs, hwfAll, hudStmt, hudTerm⟩ := hok
  dsimp only [LeanQbe.T.Func.wp, compileParsedBody, LeanQbe.T.wp]
  intro Js hClosed
  -- Build the initial `RegEnvRel` for `initRegFrame pf.fn args mm` and `initArgEnv`.
  have hInitEnv : LocalKeysSorted (initRegFrame pf.fn args mm).locals ∧
      RegEnvRel pf (initRegFrame pf.fn args mm).locals
        (initArgEnv (SEnv.default pf.localSTys) pf.argIdxs qArgs) := by
    unfold initRegFrame
    dsimp only
    have hbaseS : LocalKeysSorted
        ((SpecMap.empty (K := LocalName) (V :=
          Option (Value BasicProv))).insertOnly pf.fn.ret none) :=
      localKeysSorted_insertOnly localKeysSorted_empty pf.fn.ret none
    have hbaseR : RegEnvRel pf
        ((SpecMap.empty (K := LocalName) (V := Option (Value BasicProv))).insertOnly pf.fn.ret none)
        (SEnv.default pf.localSTys) := by
      intro nm idx s _ v hv
      by_cases heq : nm = pf.fn.ret
      · subst heq; rw [specMap_get_insertOnly_eq] at hv; cases hv
      · rw [specMap_get_insertOnly_ne _ heq] at hv; cases hv
    have go : ∀ (argNms : List LocalName) (argIdxs : List (Nat × STy))
        (vs : List (Value BasicProv)) (qvs : Tup QVal (flatTysList (argIdxs.map Prod.snd)))
        (locs : SpecMap LocalName (Option (Value BasicProv))) (qEnv : SEnv QVal pf.localSTys),
        argNms.length = argIdxs.length →
        (∀ i (h1 : i < argNms.length) (h2 : i < argIdxs.length),
          findLocalIdx pf.localEntries argNms[i] = some argIdxs[i]) →
        ValsRel (argIdxs.map Prod.snd) vs qvs →
        LocalKeysSorted locs →
        RegEnvRel pf locs qEnv →
        LocalKeysSorted ((argNms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) locs) ∧
        RegEnvRel pf ((argNms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) locs)
          (initArgEnv qEnv argIdxs qvs) := by
      intro argNms
      induction argNms with
      | nil =>
          intro argIdxs vs qvs locs qEnv hlen _ hvr hs hr
          cases argIdxs with
          | cons _ _ => simp at hlen
          | nil =>
              cases vs with
              | cons _ _ => exact hvr.elim
              | nil => cases qvs; exact ⟨hs, hr⟩
      | cons nm restNms ih =>
          intro argIdxs vs qvs locs qEnv hlen hmatch hvr hs hr
          cases argIdxs with
          | nil => simp at hlen
          | cons idxPair restIdxs =>
              rcases idxPair with ⟨idx0, s0⟩
              cases vs with
              | nil => exact hvr.elim
              | cons v0 restVs =>
                  dsimp only [List.zip_cons_cons, List.foldl_cons, initArgEnv, ValsRel,
                    List.map_cons] at hvr ⊢
                  rcases hvr with ⟨hv0, hrest⟩
                  have hidx0 : findLocalIdx pf.localEntries nm = some (idx0, s0) :=
                    hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                  have hsv0 : ValRel s0 v0 (SVal.ofTup (tupSplit s0.flatTys qvs).1).eval := by
                    cases s0 with
                    | unit => exact hv0
                    | bool => exact hv0
                    | int _ _ => exact hv0
                    | ptr => exact hv0
                  exact ih restIdxs restVs (tupSplit s0.flatTys qvs).2
                    (locs.insertOnly nm (some v0)) (qEnv.set idx0 (SVal.ofTup (tupSplit
                      s0.flatTys qvs).1))
                    (Nat.succ.inj hlen)
                    (fun i h1 h2 => hmatch (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
                    hrest
                    (localKeysSorted_insertOnly hs nm (some v0))
                    (regEnvRel_assign_local hr hidx0 hsv0)
    exact go pf.fn.args pf.argIdxs args qArgs _ _ hargsLen hargsMatch hArgsRel hbaseS hbaseR
  -- Knaster-Tarski induction invariant over `RegSafeExec` (scalar fragment preserves `km`).
  let Inv : RegFrameState → Prop := fun st =>
    LocalKeysSorted st.locals →
    ∀ (qEnv : SEnv QVal pf.localSTys),
      RegEnvRel pf st.locals qEnv →
      MemRel st.mem km →
      ∃ idx blk, findBbIdx pf.bbEntries st.bb = some idx ∧
        pf.bbEntries[idx]? = some (st.bb, blk) ∧
        LeanQbe.T.wp Γ Q X
          (compileStmts pf qEnv (blk.statements.drop st.stmtIdx) fun env' =>
            compileTerm sigs pf Js env' blk.terminator) km
  have hInv : Inv (initRegFrame pf.fn args mm) := by
    apply hWp Inv
    intro st hstep hsort qEnv henv hmem
    unfold regStep at hstep
    cases hblk : pf.fn.blocks.get st.bb with
    | none => rw [hblk] at hstep; exact hstep.elim
    | some blk =>
        rw [hblk] at hstep; dsimp only at hstep
        obtain ⟨idx, hidx, hgetBlk⟩ := hbbs st.bb blk hblk
        have hmemBb : (st.bb, blk) ∈ pf.bbEntries := List.mem_of_getElem? hgetBlk
        obtain ⟨hwfStmts, hwfTerm⟩ := hwfAll (st.bb, blk) hmemBb
        refine ⟨idx, blk, hidx, hgetBlk, ?_⟩
        cases hstmt : blk.statements[st.stmtIdx]? with
        | some s =>
            rw [hstmt] at hstep; dsimp only at hstep
            cases hst' : regStepStmt pf.fn st s with
            | none => rw [hst'] at hstep; exact hstep.elim
            | some st' =>
                rw [hst'] at hstep; dsimp only at hstep
                have hsMem : s ∈ blk.statements := List.mem_of_getElem? hstmt
                have hdrop : blk.statements.drop st.stmtIdx =
                  s :: blk.statements.drop (st.stmtIdx + 1) :=
                  List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hstmt).1 |> fun h => by
                    have heq : blk.statements[st.stmtIdx]'((List.getElem?_eq_some_iff.mp
                      hstmt).1) = s :=
                      (List.getElem?_eq_some_iff.mp hstmt).2
                    simpa [heq] using h
                rw [hdrop]
                dsimp only [compileStmts]
                refine compileStmt_wp hlocs hsort henv s (hwfStmts s hsMem)
                  (hudStmt st blk s hblk hsMem) hst' ?_
                intro qEnv' hsort' henv' hmemEq
                have hbbEq : st'.bb = st.bb ∧ st'.stmtIdx = st.stmtIdx + 1 :=
                  regStepStmt_bb_stmtIdx hst'
                obtain ⟨idx', blk', hidx', hgetBlk',
                  hcont⟩ := hstep hsort' qEnv' henv' (hmemEq ▸ hmem)
                rw [hbbEq.1] at hidx' hgetBlk'
                rw [hidx] at hidx'; cases hidx'
                rw [hgetBlk] at hgetBlk'; cases hgetBlk'
                rw [hbbEq.2] at hcont
                exact hcont
        | none =>
            rw [hstmt] at hstep; dsimp only at hstep
            have hdropNil : blk.statements.drop st.stmtIdx = [] :=
              List.drop_eq_nil_of_le (Nat.le_of_not_lt fun hlt => by
                have := List.getElem?_eq_getElem hlt; rw [this] at hstmt; cases hstmt)
            rw [hdropNil]
            dsimp only [compileStmts]
            -- Terminator refinement!
            have htermHud := hudTerm st blk hblk
            cases ht : blk.terminator with
            | Goto target =>
                rw [ht] at hstep; dsimp only [regStepTerm] at hstep
                obtain ⟨tIdx, tBlk, htIdx, htGet, htWp⟩ := hstep hsort qEnv henv hmem
                dsimp only [compileTerm]
                rw [htIdx]; dsimp only
                obtain ⟨lbl, hlbl, hlblClose⟩ := closed_lookupRepLabel sigs pf Js pf.bbEntries Js
                  tIdx target tBlk hClosed htGet
                rw [hlbl]; dsimp only [LeanQbe.T.wp]
                apply hlblClose
                have hdrop0 : tBlk.statements.drop 0 = tBlk.statements := List.drop_zero
                have htWp' := hstep hsort (SEnv.ofTup pf.localSTys (vals qEnv.toTup))
                  (regEnvRel_ofTup_toTup henv) hmem
                obtain ⟨tIdx2, tBlk2, htIdx2, htGet2, htWp2⟩ := htWp'
                rw [htIdx] at htIdx2; cases htIdx2
                rw [htGet] at htGet2; cases htGet2
                simpa [hdrop0] using htWp2
            | Unreachable =>
                rw [ht] at hstep; simp [regStepTerm] at hstep
            | Intrinsic intr args ret nextBb =>
                rw [ht] at hstep hwfTerm htermHud
                cases intr with
                | Abort =>
                    dsimp only [regStepTerm] at hstep
                    dsimp only [compileTerm, LeanQbe.T.wp]
                    exact hA st.mem hmem hstep
                | Assume =>
                    cases args with
                    | nil => cases hwfTerm
                    | cons cond rest =>
                        cases rest with
                        | cons _ _ => cases hwfTerm
                        | nil =>
                            cases nextBb with
                            | none => cases hwfTerm
                            | some nb =>
                                dsimp only [regStepTerm] at hstep
                                cases hcond : regEvalVal pf.fn st.locals st.mem cond with
                                | none => rw [hcond] at hstep; simp at hstep
                                | some tv =>
                                    rw [hcond] at hstep
                                    rcases tv with ⟨cv, cty⟩
                                    cases cv with
                                    | Bool b =>
                                        cases cty with
                                        | Bool =>
                                            cases b with
                                            | false => simp at hstep
                                            | true =>
                                                dsimp only at hstep
                                                dsimp only [compileTerm, compileValue]
                                                refine compileExprAux_val_wp hlocs henv 32 cond
                                                  hwfTerm htermHud hcond rfl ?_
                                                intro sv hsv
                                                cases sv with
                                                | bool bv =>
                                                    obtain ⟨tIdx, tBlk, htIdx, htGet,
                                                      _⟩ := hstep hsort qEnv henv hmem
                                                    rw [htIdx]; dsimp only
                                                    obtain ⟨lbl, hlbl,
                                                      hlblClose⟩ :=
                                                      closed_lookupRepLabel sigs pf Js
                                                      pf.bbEntries Js
                                                      tIdx nb tBlk hClosed htGet
                                                    rw [hlbl]; dsimp only [LeanQbe.T.wp]
                                                    refine ⟨fun _ => ?_,
                                                      fun hf => by rw [hsv] at hf; cases hf⟩
                                                    apply hlblClose
                                                    obtain ⟨tIdx2, tBlk2, htIdx2, htGet2, htWp2⟩ :=
                                                      hstep hsort (SEnv.ofTup pf.localSTys (vals
                                                        qEnv.toTup))
                                                        (regEnvRel_ofTup_toTup henv) hmem
                                                    rw [htIdx] at htIdx2; cases htIdx2
                                                    rw [htGet] at htGet2; cases htGet2
                                                    simpa using htWp2
                                        | _ => simp at hstep
                                    | _ => simp at hstep
            | Switch val cases fallback =>
                rw [ht] at hstep hwfTerm htermHud
                rcases htermHud with ⟨hudVal, hcasesInt, hcasesBool⟩
                dsimp only [regStepTerm] at hstep
                cases hval : regEvalVal pf.fn st.locals st.mem val with
                | none => rw [hval] at hstep; exact hstep.elim
                | some tv =>
                    rw [hval] at hstep
                    rcases tv with ⟨dv, dty⟩
                    cases dv with
                    | Int i =>
                        cases dty with
                        | Int it =>
                            obtain ⟨sD, hsD⟩ := regEvalVal_hasSTy hlocs 32 val hwfTerm hval
                            obtain ⟨hsz, rfl⟩ := sty_ofTy_int_inv hsD
                            dsimp only [compileTerm, compileValue]
                            refine compileExprAux_val_wp hlocs henv 32 val hwfTerm hudVal hval
                              hsD ?_
                            intro sv hsv
                            cases sv with
                            | int _ qdv =>
                                rcases hsv with ⟨hirep, hqdv⟩
                                refine compileSwitchCases_wp pf Js qEnv km hsz hirep hqdv
                                  fallback cases.entries
                                  (hcasesInt i it hval) ?_
                                dsimp only at hstep
                                obtain ⟨tIdx, tBlk, htIdx, htGet, _⟩ := hstep hsort qEnv henv hmem
                                have htargetEq : (cases.get i).getD fallback =
                                    match cases.entries.find? (fun (ek,
                                      _) => compare ek i == .eq) with
                                    | some (_, bb) => bb | none => fallback := by
                                  unfold SpecMap.get; cases cases.entries.find? _ <;> rfl
                                dsimp only at htIdx htGet
                                rw [htargetEq] at htIdx htGet
                                obtain ⟨lbl, hlbl,
                                  hlblClose⟩ := closed_lookupRepLabel sigs pf Js pf.bbEntries Js
                                  tIdx _ tBlk hClosed htGet
                                refine ⟨tIdx, lbl, htIdx, hlbl, hlblClose _ _ ?_⟩
                                obtain ⟨tIdx2, tBlk2, htIdx2, htGet2, htWp2⟩ :=
                                  hstep hsort (SEnv.ofTup pf.localSTys (vals qEnv.toTup))
                                    (regEnvRel_ofTup_toTup henv) hmem
                                dsimp only at htIdx2 htGet2; rw [htargetEq] at htIdx2 htGet2
                                rw [htIdx] at htIdx2; cases htIdx2
                                rw [htGet] at htGet2; cases htGet2
                                simpa using htWp2
                        | _ => simp at hstep
                    | Bool b =>
                        cases dty with
                        | Bool =>
                            dsimp only [compileTerm, compileValue]
                            refine compileExprAux_val_wp hlocs henv 32 val hwfTerm hudVal hval
                              rfl ?_
                            intro sv hsv
                            cases sv with
                            | bool qbv =>
                                apply letOp1_wp
                                dsimp only [OpCode.wp]
                                have hkeyRep : IntType.U8.canRepresent (if b then 1 else 0) =
                                  true := by
                                  cases b <;> decide
                                have hbvEq : (Arg.var (BitVec.ofNat 8 qbv.val.toNat) :
                                    Arg QVal (.bits (IntType.U8.size.raw * 8))).val =
                                    intToBitVec IntType.U8 (if b then 1 else 0) := by
                                  change BitVec.ofNat 8 qbv.val.toNat = _
                                  rw [hsv]; cases b <;> rfl
                                refine compileSwitchCases_wp pf Js qEnv km (Or.inl rfl) hkeyRep
                                  hbvEq fallback
                                  cases.entries (hcasesBool b hval) ?_
                                dsimp only at hstep
                                obtain ⟨tIdx, tBlk, htIdx, htGet, _⟩ := hstep hsort qEnv henv hmem
                                have htargetEq : (cases.get (if b then 1 else 0)).getD fallback =
                                    match cases.entries.find? (fun (ek,
                                      _) => compare ek (if b then 1 else 0) == .eq) with
                                    | some (_, bb) => bb | none => fallback := by
                                  unfold SpecMap.get; cases cases.entries.find? _ <;> rfl
                                dsimp only at htIdx htGet
                                rw [htargetEq] at htIdx htGet
                                obtain ⟨lbl, hlbl,
                                  hlblClose⟩ := closed_lookupRepLabel sigs pf Js pf.bbEntries Js
                                  tIdx _ tBlk hClosed htGet
                                refine ⟨tIdx, lbl, htIdx, hlbl, hlblClose _ _ ?_⟩
                                obtain ⟨tIdx2, tBlk2, htIdx2, htGet2, htWp2⟩ :=
                                  hstep hsort (SEnv.ofTup pf.localSTys (vals qEnv.toTup))
                                    (regEnvRel_ofTup_toTup henv) hmem
                                dsimp only at htIdx2 htGet2; rw [htargetEq] at htIdx2 htGet2
                                rw [htIdx] at htIdx2; cases htIdx2
                                rw [htGet] at htGet2; cases htGet2
                                simpa using htWp2
                        | _ => simp at hstep
                    | _ => simp at hstep
            | Call _ _ _ _ _ => rw [ht] at hwfTerm; cases hwfTerm
            | Return =>
                rw [ht] at hstep; dsimp only [regStepTerm] at hstep
                cases hret : st.locals.get pf.fn.ret with
                | none => rw [hret] at hstep; exact hstep.elim
                | some optV =>
                    rw [hret] at hstep
                    cases optV with
                    | none => exact hstep.elim
                    | some rv =>
                        obtain ⟨sv, hget,
                          hval⟩ := henv pf.fn.ret pf.retIdx pf.retSTy hretIdx rv hret
                        dsimp only [compileTerm]
                        rw [hget]; simp only [↓reduceDIte, LeanQbe.T.wp]
                        exact hQ rv st.mem sv.eval hval hmem hstep
  -- Apply `hInv` at `initRegFrame` and jump to `pf.startBbIdx` via `hClosed`.
  obtain ⟨sIdx, sBlk, hsIdx, hsGet, _⟩ := hInv hInitEnv.1 _ hInitEnv.2 hMem
  have hstartIdx : pf.startBbIdx = sIdx := Option.some.inj (hstart.symm.trans hsIdx)
  subst hstartIdx
  obtain ⟨lbl, hlbl, hlblClose⟩ := closed_lookupRepLabel sigs pf Js pf.bbEntries Js
    pf.startBbIdx pf.fn.start sBlk hClosed hsGet
  rw [hlbl]; dsimp only [LeanQbe.T.wp]
  apply hlblClose
  obtain ⟨sIdx2, sBlk2, hsIdx2, hsGet2, hsWp2⟩ :=
    hInv hInitEnv.1 (SEnv.ofTup pf.localSTys (vals (initArgEnv (SEnv.default pf.localSTys)
      pf.argIdxs qArgs).toTup))
      (regEnvRel_ofTup_toTup hInitEnv.2) hMem
  rw [hsIdx] at hsIdx2; cases hsIdx2
  rw [hsGet] at hsGet2; cases hsGet2
  simpa [initRegFrame] using hsWp2

end

end LeanQbe.T.Frontend.MiniRustSpec
