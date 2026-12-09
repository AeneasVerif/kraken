/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.FrontendCommon
public import LeanQbe.T.FlatInterp

/-!
# Shared Compiler Soundness & Frontend Helpers (`LeanQbe.T.FastInterp.CompileSoundCommon`)

Backend-independent helper lemmas extracted from `CompileSound`, `CodeAtLemmas`, and `CodeLemmas`
so `RB64` (`RB64/CompileLemmas`, `RB64/CompileLemmasCode`, `RB64/CompileLemmasRel`,
`RB64/WfLemmas`, `RB64/WfLemmasOp`) depends on zero legacy `QbeToFI` frontend/soundness modules:
* `nodup_getElem?_inj`: index injectivity for `List.Nodup`.
* `sizeRet_pos`, `sizeJumpMoves_pos`, `ctx_pushDepth_toDepth`, `listNatGet?_map_savedDepth`,
  `listLblGet?_eq_getElem?`, `listGet?_eq_getElem?`.
* `fnTableFrom`, `fnTable_eq`, `find?_fnTableFrom`, `find?_eq_some_of_sigs_any`, and
  `lookupFn_eq_lookupFnIdx`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## `List.Nodup` & Frontend Context / Lookup Helpers -/

theorem nodup_getElem?_inj {α : Type} :
    ∀ {l : List α} {i j : Nat} {x : α},
    l.Nodup → l[i]? = some x → l[j]? = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: xs, 0, 0, _, _, _, _ => rfl
  | _ :: xs, 0, j + 1, _, hnd, hi, hj => by
    simp only [List.nodup_cons] at hnd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    simp only [List.getElem?_cons_succ] at hj
    subst hi
    exact absurd (List.mem_of_getElem? hj) hnd.1
  | _ :: xs, i + 1, 0, _, hnd, hi, hj => by
    simp only [List.nodup_cons] at hnd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    simp only [List.getElem?_cons_succ] at hi
    subst hj
    exact absurd (List.mem_of_getElem? hi) hnd.1
  | _ :: xs, i + 1, j + 1, _, hnd, hi, hj => by
    simp only [List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_getElem?_inj hnd.2 hi hj)

theorem sizeRet_pos : {rs : List Ty} → (vs : Tup (Arg K) rs) → 0 < sizeRet vs
  | [], () => by simp [sizeRet]
  | [_], (.var _, ()) => by simp [sizeRet]
  | [_], (.imm _, ()) => by simp [sizeRet]
  | _ :: _ :: _, _ => by simp [sizeRet]

theorem listNatGet?_map_savedDepth :
    ∀ (lbls : List LblInfo) (j : Nat),
      listNatGet? (lbls.map (·.savedDepth)) j = (listLblGet? lbls j).map (·.savedDepth)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listNatGet?_map_savedDepth xs k

theorem sizeJumpMoves_pos (depth dstBase : Nat) {ts : List Ty} (args : Tup (Arg K) ts) :
    0 < sizeJumpMoves depth dstBase args := by
  dsimp only [sizeJumpMoves]
  split <;> omega

theorem ctx_pushDepth_toDepth (ctx : Ctx) (k : Nat) :
    (ctx.pushDepth k).toDepth = ctx.toDepth.pushDepth k := rfl

theorem listLblGet?_eq_getElem? : ∀ (l : List LblInfo) (i : Nat), listLblGet? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listLblGet?_eq_getElem? xs k

theorem listGet?_eq_getElem? {α : Type} : ∀ (l : List α) (i : Nat), listGet? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listGet?_eq_getElem? xs k

/-! ## Function Table Lookup Equivalence (`lookupFn_eq_lookupFnIdx`) -/

@[expose] def fnTableFrom (k : Nat) : List Fn → List FnEntry
  | [] => []
  | fn :: rest => (fn.name, k, fn.as, fn.rs) :: fnTableFrom (k + 1) rest

theorem getElem?_fnTableFrom : ∀ (k i : Nat) (fns : List Fn),
    (fnTableFrom k fns)[i]? = fns[i]?.map fun fn => (fn.name, k + i, fn.as, fn.rs)
  | _, _, [] => rfl
  | k, 0, _ :: _ => by simp [fnTableFrom]
  | k, i + 1, _ :: rest => by
    simp only [fnTableFrom, List.getElem?_cons_succ]; rw [getElem?_fnTableFrom (k + 1) i rest]
    simp [Nat.add_assoc, Nat.add_comm 1 i]

theorem fnTable_eq (fns : List Fn) :
    (fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) = fnTableFrom 0 fns := by
  apply List.ext_getElem?; intro i; rw [List.getElem?_mapIdx, getElem?_fnTableFrom]; simp

theorem find?_fnTableFrom (f : Sym) (as bs : List Ty) :
    ∀ (k : Nat) (fns : List Fn),
    match fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs),
          (fnTableFrom k fns).find? (fun (nm, _, as', bs') =>
            nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
    | some fn, some (nm, idx, as', bs') =>
      nm = fn.name ∧ as' = fn.as ∧ bs' = fn.rs ∧
      k ≤ idx ∧ idx < k + fns.length ∧ fns[idx - k]? = some fn
    | none, none => True
    | _, _ => False
  | _, [] => by simp [fnTableFrom]
  | k, x :: xs => by
    dsimp only [List.find?, fnTableFrom]
    cases hpred : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs)
    · dsimp only
      have ih := find?_fnTableFrom f as bs (k + 1) xs
      cases h1 : xs.find?
          (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) with
      | none =>
        cases h2 : (fnTableFrom (k + 1) xs).find? (fun (nm, _, as', bs') =>
            nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
        | none => simp
        | some _ => rw [h1, h2] at ih; exact False.elim ih
      | some fn1 =>
        cases h2 : (fnTableFrom (k + 1) xs).find? (fun (nm, _, as', bs') =>
            nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
        | none => rw [h1, h2] at ih; exact False.elim ih
        | some entry =>
          rw [h1, h2] at ih; rcases entry with ⟨nm', idx', as'', bs''⟩
          rcases ih with ⟨hnm, has, hbs, hk1, hlen, hget⟩
          refine ⟨hnm, has, hbs, by omega, by simp only [List.length_cons]; omega, ?_⟩
          have hpos : idx' - k = (idx' - (k + 1)) + 1 := by omega
          rw [hpos, List.getElem?_cons_succ]
          exact hget
    · dsimp only
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, by simp, by simp⟩

theorem find?_eq_some_of_sigs_any (f : Sym) (as bs : List Ty) :
    ∀ (fns : List Fn), (fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true →
    ∃ fn, fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) =
      some fn
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.map_cons, List.any_cons, Bool.or_eq_true] at h
    have hpred : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs) =
        SigEntry.beq (f, as, bs) x.sig := by
      cases hx : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs) <;>
        cases hs : SigEntry.beq (f, as, bs) x.sig
      · rfl
      · rw [SigEntry.beq_iff_eq] at hs
        have heq1 : f = x.name := congrArg Prod.fst hs
        have heq2 : as = x.as := congrArg (fun p => p.2.1) hs
        have heq3 : bs = x.rs := congrArg (fun p => p.2.2) hs
        have htrue : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs) = true := by
          simp [Bool.and_eq_true, Ty.listBeq_iff_eq, heq1, heq2, heq3]
        rw [htrue] at hx; cases hx
      · simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hx
        rcases hx with ⟨⟨hf', has'⟩, hbs'⟩
        have htrue : SigEntry.beq (f, as, bs) x.sig = true :=
          SigEntry.beq_iff_eq.mpr (by simp [Fn.sig, hf', has', hbs'])
        rw [htrue] at hs; exact hs
      · rfl
    dsimp only [List.find?]
    rw [hpred]
    cases hs : SigEntry.beq (f, as, bs) x.sig
    · rw [hs] at h
      rcases h with h1 | h2
      · cases h1
      · exact find?_eq_some_of_sigs_any f as bs xs h2
    · exact ⟨x, rfl⟩

/-- When `sigs.any (SigEntry.beq (f, as, bs)) = true`, `lookupFnIdx` and `FlatInterp.lookupFn`
resolve to the exact same `Fn` in `M.fns`. -/
theorem lookupFn_eq_lookupFnIdx (M : Module) (f : Sym) (as bs : List Ty)
    (hany : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true) :
    ∃ idx fn, idx < M.fns.length ∧ M.fns[idx]? = some fn ∧ fn ∈ M.fns ∧
      lookupFnIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) f as bs = some idx ∧
      (∃ (h1 : fn.as = as) (h2 : fn.rs = bs), lookupFn M f as bs = some (h1 ▸ h2 ▸ fn.body)) := by
  rcases find?_eq_some_of_sigs_any f as bs M.fns hany with ⟨fn, hfind⟩
  have hft := find?_fnTableFrom f as bs 0 M.fns; rw [hfind] at hft
  cases hft2 : (fnTableFrom 0 M.fns).find? (fun (nm, _, as', bs') =>
      nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
  | none => rw [hft2] at hft; exact False.elim hft
  | some entry =>
    rcases entry with ⟨nm, idx, as', bs'⟩; rw [hft2] at hft
    rcases hft with ⟨_, _, _, _, hlt, hget⟩
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    rcases hpred with ⟨⟨_, h1⟩, h2⟩
    refine ⟨idx, fn, by omega, hget, List.mem_of_getElem? hget, ?_, h1, h2, ?_⟩
    · dsimp only [lookupFnIdx]; rw [fnTable_eq, hft2]
    · dsimp only [lookupFn]; rw [hfind]; dsimp only
      have hl1 : listTyDecEq fn.as as = isTrue h1 := by
        cases listTyDecEq fn.as as with | isTrue _ => rfl | isFalse hc => exact False.elim (hc h1)
      have hl2 : listTyDecEq fn.rs bs = isTrue h2 := by
        cases listTyDecEq fn.rs bs with | isTrue _ => rfl | isFalse hc => exact False.elim (hc h2)
      rw [hl1, hl2]

end LeanQbe.T.FastInterp
