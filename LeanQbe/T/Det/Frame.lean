/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.FlatInterpDet
public import Kraken.Mem
public import Kraken.Separation
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Logic.MemLemmas

/-!
# Flat-Interpreter Framing & Module-Extension Monotonicity (`LeanQbe.T.Det.Frame`)

Solver-agnostic framing and module-extension lemmas for `interpFlat`, `interpFn`, and `detOutcome`:
- `interpFlat_frame` / `interpFlat_frame_sep` / `interpFn_frame` / `interpFn_frame_sep`
- `detOutcome_frame` / `detOutcome_frame_sep` / `detOutcome_frame_of_wp` / `detOutcome_frame_of_env`
- `interpFlat_mono_mod` / `interpFn_mono_mod` / `detOutcome_mono_mod`
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std.ExtHashMap

/-! ## 1. Heap Framing for `interpFlat` and `interpFn` -/

/-- Any terminating `.ok` execution of `interpFlat` frames an arbitrary disjoint heap `F`,
preserving disjointness and returning `m'.union F`. -/
public theorem interpFlat_frame {M : Module} :
    ∀ {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
      {vs : List ((t : Ty) × Val t)} {tf : TFlat rs} {m F m' : Mem 64} {r : Tup Val rs},
      m.inter F = ∅ →
      interpFlat M fuel ls vs tf m = .ok r m' →
      m'.inter F = ∅ ∧
      interpFlat M fuel ls vs tf (m.union F) = .ok r (m'.union F)
  | 0, _, _, _, _, _, _, _, _, _, hrun => by cases hrun
  | fuel + 1, _, ls, vs, tf, m, F, m', r, hdj, hrun => by
    cases tf with
    | let_ op _ =>
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => _ hev
      exact interpFlat_frame hdj hrun
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => dsimp only [interpFlat] at hrun; cases hrun
    | load t a _ =>
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => _ ha
      peel1 hrun => _ hl
      have hsep : (Eq m ⋆ Eq F) (m.union F) := sep_iff.mpr ⟨m, F, rfl, hdj, rfl, rfl⟩
      rw [loadVal_frame hsep hl]; exact interpFlat_frame hdj hrun
    | store v a _ =>
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => vv hv
      peel1 hrun => av ha
      peel1 hrun => iv hl
      have hsep : (Eq m ⋆ Eq F) (m.union F) := sep_iff.mpr ⟨m, F, rfl, hdj, rfl, rfl⟩
      have hst_ok : storeOk m _ av := ⟨iv, hl⟩
      obtain ⟨_, hl'⟩ := storeOk_frame hsep hst_ok
      rw [hl']; dsimp only
      obtain ⟨_, _, hu1, hdj1, rfl, rfl⟩ := sep_iff.mp (storeMem_frame hsep hst_ok vv)
      rw [← hu1]; exact interpFlat_frame hdj1 hrun
    | call f bs args _ =>
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => _ ha
      peel1 hrun => _ hlook
      cases hc : interpFlat M fuel [] (pushTup _ []) (reifyFunc _) m with
      | outOfFuel | ub | exit _ _ _ => rw [hc] at hrun; cases hrun
      | ok _ _ =>
        rw [hc] at hrun; dsimp only at hrun ⊢
        obtain ⟨hdj_mid, hc'⟩ := interpFlat_frame hdj hc
        rw [hc']; exact interpFlat_frame hdj_mid hrun
    | callTable tbl bs idx args _ =>
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => _ hi
      peel1 hrun => _ ha
      peel1 hrun => _ htgt
      peel1 hrun => _ hlook
      cases hc : interpFlat M fuel [] (pushTup _ []) (reifyFunc _) m with
      | outOfFuel | ub | exit _ _ _ => rw [hc] at hrun; cases hrun
      | ok _ _ =>
        rw [hc] at hrun; dsimp only at hrun ⊢
        obtain ⟨hdj_mid, hc'⟩ := interpFlat_frame hdj hc
        rw [hc']; exact interpFlat_frame hdj_mid hrun
    | stackalloc _ _ _ _ _ => dsimp only [interpFlat] at hrun; cases hrun
    | jnz c _ _ =>
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => b hc
      cases b <;> exact interpFlat_frame hdj hrun
    | jump j args =>
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => _ ha
      peel1 hrun => entry hl
      rcases entry with ⟨ts', _, _, _⟩; dsimp only at hrun ⊢
      cases hdec : listTyDecEq ts' _ <;> rw [hdec] at hrun; · cases hrun
      exact interpFlat_frame hdj hrun
    | ret vs' =>
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => _ ha
      cases hrun; exact ⟨hdj, rfl⟩
    | exit _ _ => dsimp only [interpFlat] at hrun; split at hrun <;> cases hrun
    | hlt => dsimp only [interpFlat] at hrun; cases hrun
    | group _ _ => dsimp only [interpFlat] at hrun ⊢; exact interpFlat_frame hdj hrun

/-- Separating-conjunction framing for `interpFlat`. -/
public theorem interpFlat_frame_sep {M : Module}
    {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
    {vs : List ((t : Ty) × Val t)} {tf : TFlat rs}
    {m_sub m : Mem 64} {F : Mem 64 → Prop} {r : Tup Val rs} {m_sub' : Mem 64}
    (hF : (Eq m_sub ⋆ F) m)
    (hrun : interpFlat M fuel ls vs tf m_sub = .ok r m_sub') :
    ∃ m', interpFlat M fuel ls vs tf m = .ok r m' ∧ (Eq m_sub' ⋆ F) m' := by
  obtain ⟨_, fF, rfl, hdj, rfl, hfF⟩ := sep_iff.mp hF
  obtain ⟨hdj', hrun'⟩ := interpFlat_frame hdj hrun
  exact ⟨m_sub'.union fF, hrun', sep_iff.mpr ⟨m_sub', fF, rfl, hdj', rfl, hfF⟩⟩

/-- Function-level disjoint-union framing for `interpFn`. -/
public theorem interpFn_frame {M : Module} {fuel : Nat} {fn : Fn} {args : Tup Val fn.as}
    {m F m' : Mem 64} {r : Tup Val fn.rs}
    (hdj : m.inter F = ∅) (hrun : interpFn M fuel fn args m = .ok r m') :
    m'.inter F = ∅ ∧ interpFn M fuel fn args (m.union F) = .ok r (m'.union F) :=
  interpFlat_frame hdj hrun

/-- Function-level separating-conjunction framing for `interpFn`. -/
public theorem interpFn_frame_sep {M : Module} {fuel : Nat} {fn : Fn} {args : Tup Val fn.as}
    {m_sub m : Mem 64} {F : Mem 64 → Prop} {r : Tup Val fn.rs} {m_sub' : Mem 64}
    (hF : (Eq m_sub ⋆ F) m) (hrun : interpFn M fuel fn args m_sub = .ok r m_sub') :
    ∃ m', interpFn M fuel fn args m = .ok r m' ∧ (Eq m_sub' ⋆ F) m' :=
  interpFlat_frame_sep hF hrun

/-! ## 2. Framing for `detOutcome` -/

/-- Disjoint-union framing for `detOutcome`: whenever `fn` terminates `.ok` on `(args, m)`,
running on `m.union F` preserves disjointness and returns `(res, m'.union F)`. -/
public theorem detOutcome_frame {M : Module} {fn : Fn} {args : Tup Val fn.as}
    {m F : Mem 64} (hdj : m.inter F = ∅)
    (hterm : ∃ fuel res m', interpFn M fuel fn args m = .ok res m') :
    (detOutcome M fn args m).2.inter F = ∅ ∧
    detOutcome M fn args (m.union F) =
      ((detOutcome M fn args m).1, (detOutcome M fn args m).2.union F) := by
  obtain ⟨fuel, res, m', hrun⟩ := hterm
  obtain ⟨hdj', hrun'⟩ := interpFn_frame hdj hrun
  rw [detOutcome_eq_of_interpFn hrun, detOutcome_eq_of_interpFn hrun']
  exact ⟨hdj', rfl⟩

/-- Separating-conjunction framing for `detOutcome`. -/
public theorem detOutcome_frame_sep {M : Module} {fn : Fn} {args : Tup Val fn.as}
    {m_sub m : Mem 64} {F : Mem 64 → Prop} (hF : (Eq m_sub ⋆ F) m)
    (hterm : ∃ fuel res m_sub', interpFn M fuel fn args m_sub = .ok res m_sub') :
    (detOutcome M fn args m).1 = (detOutcome M fn args m_sub).1 ∧
    (Eq (detOutcome M fn args m_sub).2 ⋆ F) (detOutcome M fn args m).2 := by
  obtain ⟨fuel, res, m_sub', hrun⟩ := hterm
  obtain ⟨m', hrun', hF'⟩ := interpFn_frame_sep hF hrun
  rw [detOutcome_eq_of_interpFn hrun, detOutcome_eq_of_interpFn hrun']
  exact ⟨rfl, hF'⟩

/-- Disjoint-union framing for `detOutcome` discharged directly from a total-correctness `wp`. -/
public theorem detOutcome_frame_of_wp {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as} {m F : Mem 64} {Q : Post fn.rs}
    (hdj : m.inter F = ∅)
    (hwp : Func.wp (Env.ofModule M Γ) fn.body args m Q (fun _ _ _ _ => False)) :
    (detOutcome M fn args m).2.inter F = ∅ ∧
    detOutcome M fn args (m.union F) =
      ((detOutcome M fn args m).1, (detOutcome M fn args m).2.union F) := by
  obtain ⟨fuel, res, m', hrun, _⟩ := interpFn_terminates_of_wp hM hext hfn hwp
  exact detOutcome_frame hdj ⟨fuel, res, m', hrun⟩

/-- Disjoint-union framing for `detOutcome` discharged from an environment contract `Γ`. -/
public theorem detOutcome_frame_of_env {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as} {m F : Mem 64} {Q : Post fn.rs}
    (hdj : m.inter F = ∅)
    (h : Γ fn.name fn.as fn.rs args m Q (fun _ _ _ _ => False)) :
    (detOutcome M fn args m).2.inter F = ∅ ∧
    detOutcome M fn args (m.union F) =
      ((detOutcome M fn args m).1, (detOutcome M fn args m).2.union F) :=
  detOutcome_frame_of_wp hM hext hfn hdj
    (hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h⟩)

/-! ## 3. Module-Extension Monotonicity for `interpFlat`, `interpFn`, and `detOutcome` -/

private theorem interpCore_mono_mod {M₁ M₂ : Module}
    (hsub : ∀ f as bs body, lookupFn M₁ f as bs = some body → lookupFn M₂ f as bs = some body) :
    ∀ {fuel sp : Nat} {doneSig? : Option (List Ty)} {rs : List Ty}
      {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
      {tf : TFlat rs} {m : Mem 64} {res : CoreResult rs},
      res ≠ .outOfFuel → res ≠ .ub →
      interpCore M₁ sp fuel doneSig? ls vs tf m = res →
      interpCore M₂ sp fuel doneSig? ls vs tf m = res
  | 0, _, _, _, _, _, _, _, _, hne, _, h => by dsimp only [interpCore] at h; exact absurd h.symm hne
  | fuel + 1, sp, doneSig?, rs, ls, vs, tf, m, res, hne, hnu, h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpCore] at h ⊢
      cases hop : evalOp vs op with
      | none => rw [hop] at h; exact absurd h.symm hnu
      | some v => rw [hop] at h; exact interpCore_mono_mod hsub hne hnu h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ =>
      dsimp only [interpCore] at h; exact absurd h.symm hnu
    | load t a k =>
      dsimp only [interpCore] at h ⊢
      cases ha : evalArg vs a with
      | none => rw [ha] at h; exact absurd h.symm hnu
      | some av =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : loadVal m t av with
        | none => rw [hl] at h; exact absurd h.symm hnu
        | some v => rw [hl] at h; exact interpCore_mono_mod hsub hne hnu h
    | store v a k =>
      dsimp only [interpCore] at h ⊢
      cases hv : evalArg vs v with
      | none => rw [hv] at h; exact absurd h.symm hnu
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; exact absurd h.symm hnu
        | some av =>
          rw [hv, ha] at h; dsimp only at h ⊢
          cases hl : m.loadInt av _ with
          | none => rw [hl] at h; exact absurd h.symm hnu
          | some _ => rw [hl] at h; exact interpCore_mono_mod hsub hne hnu h
    | call f bs args k =>
      dsimp only [interpCore] at h ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; exact absurd h.symm hnu
      | some vargs =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : lookupFn M₁ f _ bs with
        | none => rw [hl] at h; exact absurd h.symm hnu
        | some calleeBody =>
          rw [hl] at h; rw [hsub _ _ _ _ hl]; dsimp only at h ⊢
          cases hc : interpCore M₁ sp fuel none [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel => rw [hc] at h; exact absurd h.symm hne
          | ub | done _ _ _ => rw [hc] at h; exact absurd h.symm hnu
          | exit _ _ _ =>
            rw [hc] at h
            rw [interpCore_mono_mod hsub (by intro x; cases x) (by intro x; cases x) hc]
            exact h
          | ok _ _ =>
            rw [hc] at h
            rw [interpCore_mono_mod hsub (by intro x; cases x) (by intro x; cases x) hc]
            exact interpCore_mono_mod hsub hne hnu h
    | callTable tbl bs idx args k =>
      dsimp only [interpCore] at h ⊢
      cases hi : evalArg vs idx with
      | none => rw [hi] at h; exact absurd h.symm hnu
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rw [hi, ha] at h; exact absurd h.symm hnu
        | some vargs =>
          rw [hi, ha] at h; dsimp only at h ⊢
          cases htgt : tbl.targets[vidx.toNat]? with
          | none => rw [htgt] at h; exact absurd h.symm hnu
          | some f =>
            rw [htgt] at h; dsimp only at h ⊢
            cases hl : lookupFn M₁ f _ bs with
            | none => rw [hl] at h; exact absurd h.symm hnu
            | some calleeBody =>
              rw [hl] at h; rw [hsub _ _ _ _ hl]; dsimp only at h ⊢
              cases hc :
                  interpCore M₁ sp fuel none [] (pushTup vargs []) (reifyFunc calleeBody) m with
              | outOfFuel => rw [hc] at h; exact absurd h.symm hne
              | ub | done _ _ _ => rw [hc] at h; exact absurd h.symm hnu
              | exit _ _ _ =>
                rw [hc] at h
                rw [interpCore_mono_mod hsub (by intro x; cases x) (by intro x; cases x) hc]
                exact h
              | ok _ _ =>
                rw [hc] at h
                rw [interpCore_mono_mod hsub (by intro x; cases x) (by intro x; cases x) hc]
                exact interpCore_mono_mod hsub hne hnu h
    | stackalloc size align ts body k =>
      dsimp only [interpCore] at h ⊢
      cases hchk : checkStackAllocOk size align with
      | false =>
        rw [hchk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h.symm hnu
      | true =>
        simp only [hchk, ↓reduceIte] at h ⊢
        cases hsp : nextGuestSp sp size with
        | none => rw [hsp] at h; exact absurd h.symm hne
        | some pair =>
          rcases pair with ⟨sp', p⟩; rw [hsp] at h; dsimp only at h ⊢
          cases hfr : memRangeFree m p size with
          | false =>
            rw [hfr] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h.symm hne
          | true =>
            simp only [hfr, ↓reduceIte] at h ⊢
            cases hb : interpCore M₁ sp' fuel (some ts) [] (⟨i64, p⟩ :: vs) body
                (m.union ((List.replicate size (0 : UInt8)).At p)) with
            | outOfFuel => rw [hb] at h; exact absurd h.symm hne
            | ub => rw [hb] at h; exact absurd h.symm hnu
            | ok _ _ | exit _ _ _ =>
              rw [hb] at h
              rw [interpCore_mono_mod hsub (by intro x; cases x) (by intro x; cases x) hb]
              exact h
            | done ts' _ _ =>
              rw [hb] at h
              rw [interpCore_mono_mod hsub (by intro x; cases x) (by intro x; cases x) hb]
              dsimp only at h ⊢
              cases hd : listTyDecEq ts' ts with
              | isFalse => rw [hd] at h; exact absurd h.symm hnu
              | isTrue => rw [hd] at h; exact interpCore_mono_mod hsub hne hnu h
    | jnz c t e =>
      dsimp only [interpCore] at h ⊢
      cases hc : evalArg vs c with
      | none => rw [hc] at h; exact absurd h.symm hnu
      | some b => rw [hc] at h; cases b <;> exact interpCore_mono_mod hsub hne hnu h
    | jump j args =>
      dsimp only [interpCore] at h ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; exact absurd h.symm hnu
      | some vargs =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : lookupLabel ls j with
        | none => rw [hl] at h; exact h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at h; dsimp only at h ⊢
          cases hd : listTyDecEq ts' _ with
          | isFalse => rw [hd] at h; exact absurd h.symm hnu
          | isTrue => rw [hd] at h; exact interpCore_mono_mod hsub hne hnu h
    | ret _ | exit _ _ => exact h
    | hlt => dsimp only [interpCore] at h; exact absurd h.symm hnu
    | group _ _ => dsimp only [interpCore] at h ⊢; exact interpCore_mono_mod hsub hne hnu h

/-- Any `.ok` execution of `interpFlat` in `M₁` transfers unchanged to any module `M₂` whose
`lookupFn` extends `M₁`'s. -/
public theorem interpFlat_mono_mod {M₁ M₂ : Module}
    (hsub : ∀ f as bs body, lookupFn M₁ f as bs = some body → lookupFn M₂ f as bs = some body) :
    ∀ {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
      {vs : List ((t : Ty) × Val t)} {tf : TFlat rs} {m m' : Mem 64} {r : Tup Val rs},
      interpFlat M₁ fuel ls vs tf m = .ok r m' →
      interpFlat M₂ fuel ls vs tf m = .ok r m'
  | 0, _, _, _, _, _, _, _, hrun => by cases hrun
  | fuel + 1, _, ls, vs, tf, m, m', r, hrun => by
    cases tf with
    | let_ op _ =>
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ hev; exact interpFlat_mono_mod hsub hrun
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => dsimp only [interpFlat] at hrun; cases hrun
    | load t a _ =>
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ ha; peel1 hrun => _ hl
      exact interpFlat_mono_mod hsub hrun
    | store v a _ =>
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ hv; peel1 hrun => _ ha
      peel1 hrun => _ hl; exact interpFlat_mono_mod hsub hrun
    | call f bs args _ =>
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ ha; peel1 hrun => _ hlook
      rw [hsub _ _ _ _ hlook]; dsimp only at hrun ⊢
      cases hc : interpFlat M₁ fuel [] (pushTup _ []) (reifyFunc _) m with
      | outOfFuel | ub | exit _ _ _ => rw [hc] at hrun; cases hrun
      | ok _ _ =>
        rw [hc] at hrun; rw [interpFlat_mono_mod hsub hc]; exact interpFlat_mono_mod hsub hrun
    | callTable tbl bs idx args _ =>
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => _ hi; peel1 hrun => _ ha; peel1 hrun => _ htgt; peel1 hrun => _ hlook
      rw [hsub _ _ _ _ hlook]; dsimp only at hrun ⊢
      cases hc : interpFlat M₁ fuel [] (pushTup _ []) (reifyFunc _) m with
      | outOfFuel | ub | exit _ _ _ => rw [hc] at hrun; cases hrun
      | ok _ _ =>
        rw [hc] at hrun; rw [interpFlat_mono_mod hsub hc]; exact interpFlat_mono_mod hsub hrun
    | stackalloc _ _ _ _ _ => dsimp only [interpFlat] at hrun; cases hrun
    | jnz c _ _ =>
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => b hc
      cases b <;> exact interpFlat_mono_mod hsub hrun
    | jump j args =>
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ ha; peel1 hrun => entry hl
      rcases entry with ⟨ts', _, _, _⟩; dsimp only at hrun ⊢
      cases hdec : listTyDecEq ts' _ <;> rw [hdec] at hrun; · cases hrun
      exact interpFlat_mono_mod hsub hrun
    | ret _ => exact hrun
    | exit _ _ => dsimp only [interpFlat] at hrun; split at hrun <;> cases hrun
    | hlt => dsimp only [interpFlat] at hrun; cases hrun
    | group _ _ => dsimp only [interpFlat] at hrun ⊢; exact interpFlat_mono_mod hsub hrun

/-- Function-level module-extension monotonicity (`M₁.fns ⊆ M₂.fns`, `M₂.namesNodup`). -/
public theorem interpFn_mono_mod {M₁ M₂ : Module}
    (hnd : M₂.namesNodup) (hsub : ∀ fn ∈ M₁.fns, fn ∈ M₂.fns)
    {fuel : Nat} {fn : Fn} {args : Tup Val fn.as} {m m' : Mem 64} {r : Tup Val fn.rs}
    (hrun : interpFn M₁ fuel fn args m = .ok r m') :
    interpFn M₂ fuel fn args m = .ok r m' :=
  interpFlat_mono_mod (fun _ _ _ _ hl => by
    obtain ⟨g, hg, rfl, rfl, rfl, rfl⟩ := lookupFn_some hl
    exact lookupFn_of_mem hnd (hsub g hg)) hrun

/-- `detOutcome` agrees between `M₁` and any `Nodup` super-module `M₂` containing `M₁.fns`. -/
public theorem detOutcome_mono_mod {M₁ M₂ : Module}
    (hnd : M₂.namesNodup) (hsub : ∀ fn ∈ M₁.fns, fn ∈ M₂.fns)
    {fn : Fn} {args : Tup Val fn.as} {m : Mem 64}
    (hterm : ∃ fuel res m', interpFn M₁ fuel fn args m = .ok res m') :
    detOutcome M₂ fn args m = detOutcome M₁ fn args m := by
  obtain ⟨fuel, res, m', hrun⟩ := hterm
  rw [detOutcome_eq_of_interpFn hrun, detOutcome_eq_of_interpFn (interpFn_mono_mod hnd hsub hrun)]

end LeanQbe.T
