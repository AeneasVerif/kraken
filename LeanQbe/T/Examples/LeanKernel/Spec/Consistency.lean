/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
meta import LeanQbe.T.Native.Std3Guard

/-!
# Logical Consistency & Semantic Soundness of `LeanKernel/Spec` (`Spec/Consistency`)

Top-level semantic consistency theorems for the Layer 1A/1B declarative CIC specification
(`0` `sorry`, `0` custom `axiom` declarations, `100% <= std3`):

1. **Unconditional `<= std3` Bounded-Universe Consistency (`Sort 0 .. Sort 8`, `0` hypotheses)**:
   - `boundedHierarchy8 : SemHierarchy.{10} (fun k => k ≤ 8)` (concrete cumulative tower of 8
     Grothendieck universes in `ZFSet.{9}`, unconditionally constructed in `<= std3`),
   - `venv_wfStd3_consistent_bounded`: no closed term inhabits `False` in any bounded-universe
     `WFStd3B (fun k => k ≤ 8)` environment,
   - `trExpr_wfStd3_consistent_bounded`: Layer 1B composition with `TrExpr` / `TrEnvStd3`,
   - `nv_prelude_consistent_bounded` & `nv_prelude_quotSound_consistent_bounded`: unconditional
     consistency directly on `Spec/Cert.lean`'s concrete `envPrelude` and `envPreludeQuotSound`.

2. **Unbounded-Universe (`∀ u`) Consistency (parametric over `OmegaInaccessible`, `<= std3`)**:
   - `OmegaInaccessible.{u} := SemHierarchy.{u} (fun _ => True)` — explicit mathematical
     hypothesis marking the exact Gödel 2nd Incompleteness boundary (passed as a parameter,
     NOT a Lean `axiom`),
   - `venv_wfStd3_consistent_unbounded`: for ANY `env` with `WFStd3StdHooks env` containing
     `False`, `¬ ∃ t, env.HasType 0 [] t (.const stdFalseName [])`,
   - `trExpr_wfStd3_consistent_unbounded`: Layer 1B composition with `TrEnvStd3` and `TrExpr`,
   - `nv_prelude_consistent_unbounded` & `nv_prelude_quotSound_consistent_unbounded`: unbounded
     consistency directly on `Cert.envPrelude` and `Cert.envPreludeQuotSound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Consistency

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert

public section

/-! ## 1. Unconditional Concrete `Sort 0 .. Sort 8` Hierarchy (`boundedHierarchy8`, `<= std3`) -/

@[expose] noncomputable def u8_1 : ZFSet.{9} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift
    ZFSet.univSet.{0})))))))

@[expose] noncomputable def u8_2 : ZFSet.{9} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift
    ZFSet.univSet.{1}))))))

@[expose] noncomputable def u8_3 : ZFSet.{9} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift ZFSet.univSet.{2})))))

@[expose] noncomputable def u8_4 : ZFSet.{9} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift ZFSet.univSet.{3}))))

@[expose] noncomputable def u8_5 : ZFSet.{9} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift ZFSet.univSet.{4})))

@[expose] noncomputable def u8_6 : ZFSet.{9} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift ZFSet.univSet.{5}))

@[expose] noncomputable def u8_7 : ZFSet.{9} :=
  ZFSet.lift (ZFSet.lift ZFSet.univSet.{6})

@[expose] noncomputable def u8_8 : ZFSet.{9} :=
  ZFSet.lift ZFSet.univSet.{7}

@[expose] noncomputable def u8_top : ZFSet.{9} :=
  ZFSet.univSet.{8}

@[expose] noncomputable def boundedU8 (k : Nat) (_ : 1 ≤ k) (_ : k ≤ 8) : ZFSet.{9} :=
  match k with
  | 1 => u8_1
  | 2 => u8_2
  | 3 => u8_3
  | 4 => u8_4
  | 5 => u8_5
  | 6 => u8_6
  | 7 => u8_7
  | _ => u8_8

private theorem boundedU8_groth (k : Nat) (hk : 1 ≤ k) (hb : k ≤ 8) :
    ZFSet.IsGroth (boundedU8 k hk hb) := by
  have h1 : ZFSet.IsGroth u8_1 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
        ZFSet.isGroth_univSet)))))))
  have h2 : ZFSet.IsGroth u8_2 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet))))))
  have h3 : ZFSet.IsGroth u8_3 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      (ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet)))))
  have h4 : ZFSet.IsGroth u8_4 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      (ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet))))
  have h5 : ZFSet.IsGroth u8_5 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      ZFSet.isGroth_univSet)))
  have h6 : ZFSet.IsGroth u8_6 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet))
  have h7 : ZFSet.IsGroth u8_7 := ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet)
  have h8 : ZFSet.IsGroth u8_8 := ZFSet.isGroth_lift ZFSet.isGroth_univSet
  match k, hk, hb with
  | 1, _, _ => exact h1
  | 2, _, _ => exact h2
  | 3, _, _ => exact h3
  | 4, _, _ => exact h4
  | 5, _, _ => exact h5
  | 6, _, _ => exact h6
  | 7, _, _ => exact h7
  | 8, _, _ => exact h8

private theorem zfset_groth_to_wtype8 {Uset : ZFSet.{9}} (hG : ZFSet.IsGroth Uset)
    (S : ZFSet.{9}) (B : ZFSet.{9} → ZFSet.{9})
    (hS : ZFSet.mem S Uset) (hB : ∀ s, ZFSet.mem s S → ZFSet.mem (B s) Uset) :
    ∃ W, ZFSet.mem W Uset ∧
      (∀ s f, ZFSet.mem s S →
        (∀ p, ZFSet.mem p f → ∃ b, ZFSet.mem b (B s) ∧ ∃ z, ZFSet.mem z (ZFSet.sUnion W) ∧
          p = ZFSet.insert (ZFSet.insert b ZFSet.empty)
            (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) →
        (∀ b, ZFSet.mem b (B s) →
          ZFSet.mem (ZFSet.sep (fun z => ZFSet.mem (ZFSet.insert (ZFSet.insert b ZFSet.empty)
            (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) f)
            (ZFSet.sUnion (ZFSet.sUnion f))) W) →
        ZFSet.mem (ZFSet.insert (ZFSet.insert s ZFSet.empty)
          (ZFSet.insert (ZFSet.insert s (ZFSet.insert f ZFSet.empty)) ZFSet.empty)) W) ∧
      (∀ P : ZFSet.{9} → Prop,
        (∀ s f, ZFSet.mem s S →
          (∀ p, ZFSet.mem p f → ∃ b, ZFSet.mem b (B s) ∧ ∃ z, ZFSet.mem z (ZFSet.sUnion W) ∧
            p = ZFSet.insert (ZFSet.insert b ZFSet.empty)
              (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) →
          (∀ b, ZFSet.mem b (B s) →
            ZFSet.mem (ZFSet.sep (fun z => ZFSet.mem (ZFSet.insert (ZFSet.insert b ZFSet.empty)
              (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) f)
              (ZFSet.sUnion (ZFSet.sUnion f))) W) →
          (∀ b, ZFSet.mem b (B s) →
            P (ZFSet.sep (fun z => ZFSet.mem (ZFSet.insert (ZFSet.insert b ZFSet.empty)
              (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) f)
              (ZFSet.sUnion (ZFSet.sUnion f)))) →
          P (ZFSet.insert (ZFSet.insert s ZFSet.empty)
            (ZFSet.insert (ZFSet.insert s (ZFSet.insert f ZFSet.empty)) ZFSet.empty))) →
        ∀ w, ZFSet.mem w W → P w) := by
  obtain ⟨W, hWU, hWintro, hWind⟩ := hG.2.2.2.2.2.2.2 S B hS hB
  refine ⟨W, hWU, ?_, ?_⟩
  · intro s f hs hsub happ
    exact hWintro s f hs (ZFSet.mem_rawPi.mpr ⟨hsub, happ⟩)
  · intro P hstep w hw
    exact hWind P (fun s f hs hf ih =>
      let ⟨hsub, happ⟩ := ZFSet.mem_rawPi.mp hf
      hstep s f hs hsub happ ih) w hw

/-- Unconditional concrete `SemHierarchy` for universe levels `0 .. 8` (`Sort 0 .. Sort 8`, i.e.,
`Prop` and `Type 0 .. Type 7`) inside `ZFSet.{9}` (`<= std3`, `0` extra axioms, `0` `sorry`). -/
@[expose] noncomputable def boundedHierarchy8 : SemHierarchy.{10} (fun k => k ≤ 8) where
  Val := ZFSet.{9}
  mem := ZFSet.mem
  ext := ZFSet.ext
  empty := ZFSet.empty
  not_mem_empty := ZFSet.not_mem_empty
  insert := ZFSet.insert
  mem_insert := ZFSet.mem_insert
  sUnion := ZFSet.sUnion
  mem_sUnion := ZFSet.mem_sUnion
  sep := ZFSet.sep
  mem_sep := ZFSet.mem_sep
  powerset := ZFSet.powerset
  mem_powerset := ZFSet.mem_powerset
  image := ZFSet.image
  mem_image := ZFSet.mem_image
  inBound_down := fun h12 h2 => Nat.le_trans h12 h2
  inBound_zero := Nat.zero_le 8
  inBound_one := by decide
  U := boundedU8
  UTop := u8_top
  isGroth_UTop := by
    have h := ZFSet.isGroth_univSet.{8}
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  U_mem_UTop := fun k hk hb => by
    match k, hk, hb with
    | 1, _, _ => show ZFSet.mem u8_1 u8_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 2, _, _ => show ZFSet.mem u8_2 u8_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 3, _, _ => show ZFSet.mem u8_3 u8_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 4, _, _ => show ZFSet.mem u8_4 u8_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 5, _, _ => show ZFSet.mem u8_5 u8_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 6, _, _ => show ZFSet.mem u8_6 u8_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 7, _, _ => show ZFSet.mem u8_7 u8_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 8, _, _ => show ZFSet.mem u8_8 u8_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
  U_groth := fun k hk hb => by
    have h := boundedU8_groth k hk hb
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  U_succ := fun k hk hb hks => by
    match k, hk, hb, hks with
    | 1, _, _, _ =>
      show ZFSet.mem u8_1 u8_2; unfold u8_1 u8_2
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
        (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
          (ZFSet.mem_lift_iff.mpr (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩)))))))
    | 2, _, _, _ =>
      show ZFSet.mem u8_2 u8_3; unfold u8_2 u8_3
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
        (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
          (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩))))))
    | 3, _, _, _ =>
      show ZFSet.mem u8_3 u8_4; unfold u8_3 u8_4
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
        (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩)))))
    | 4, _, _, _ =>
      show ZFSet.mem u8_4 u8_5; unfold u8_4 u8_5
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
        (ZFSet.mem_lift_iff.mpr (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩))))
    | 5, _, _, _ =>
      show ZFSet.mem u8_5 u8_6; unfold u8_5 u8_6
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
        (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩)))
    | 6, _, _, _ =>
      show ZFSet.mem u8_6 u8_7; unfold u8_6 u8_7
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩))
    | 7, _, _, _ =>
      show ZFSet.mem u8_7 u8_8; unfold u8_7 u8_8
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩)
  wtype_exists := fun Uset hU S B hS hB => by
    rcases hU with rfl | ⟨k, hk, hb, rfl⟩
    · exact zfset_groth_to_wtype8 ZFSet.isGroth_univSet.{8} S B hS hB
    · exact zfset_groth_to_wtype8 (boundedU8_groth k hk hb) S B hS hB

/-- Explicit mathematical hypothesis for unbounded universe polymorphism (`∀ u : Nat, Sort u`):
existence of an $\omega$-chain of Grothendieck universes (`SemHierarchy (fun _ => True)`).
Passed as a theorem parameter (NOT a Lean `axiom`), keeping all theorems `100% <= std3`. -/
abbrev OmegaInaccessible.{u} := SemHierarchy.{u} (fun _ => True)

/-! ## 2. Top-Level Bounded & Unbounded Consistency Theorems -/

/-- **Unconditional `<= std3` Bounded-Universe Consistency (`Sort 0 .. Sort 8`, `0` hypotheses)**:
no closed term can inhabit `False` in any `WFStd3B (fun k => k ≤ 8)` environment. -/
theorem venv_wfStd3_consistent_bounded {bud : VBudget} {env : VEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] t (.const stdFalseName []) :=
  wfStd3B_consistent boundedHierarchy8 hwf hFalse

/-- Unconditional `<= std3` bounded-universe consistency at `Sort 0 .. Sort 6`. -/
theorem venv_wfStd3_consistent_bounded6 {bud : VBudget} {env : VEnv}
    (hwf : WFStd3B (fun k => k ≤ 6) bud env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 6) bud env 0 (fun _ => 0) [] t (.const stdFalseName []) :=
  wfStd3B_consistent boundedHierarchy6 hwf hFalse

/-- **Unconditional `<= std3` Layer 1B Bounded-Universe Consistency (`Sort 0 .. Sort 8`)**:
no closed `LkExpr` translating via `TrExpr` can type-check as `False` in any bounded-universe
`WFStd3B (fun k => k ≤ 8)` environment. -/
theorem trExpr_wfStd3_consistent_bounded {lkenv : LkEnv} {bud : VBudget} {env : VEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ (e : LkExpr) (e' : VExpr),
        TrExpr env lkenv [] .empty e e' ∧
        HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] e' (.const stdFalseName []) := by
  rintro ⟨_, e', _, hty⟩
  exact venv_wfStd3_consistent_bounded hwf hFalse ⟨e', hty⟩

/-- **Unbounded-Universe (`∀ u`) Consistency of Declarative CIC + `std3` (`<= std3`)**:
assuming `H : OmegaInaccessible` (the exact Gödel 2nd Incompleteness boundary), no closed term
can inhabit `False` in ANY `WFStd3StdHooks` environment under unmodified `VEnv.HasType`! -/
theorem venv_wfStd3_consistent_unbounded (H : OmegaInaccessible)
    {env : VEnv} (hwf : WFStd3StdHooks env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, env.HasType 0 [] t (.const stdFalseName []) := by
  rintro ⟨t, ht⟩
  exact wfStd3B_consistent H (wfStd3StdHooks_to_wfStd3B_top hwf).2 hFalse
    ⟨t, isDefEq_to_isDefEqB_unbounded ht⟩

/-- **Unbounded-Universe Layer 1B Consistency (`TrEnvStd3` + `TrExpr`, `<= std3`)**:
assuming `H : OmegaInaccessible`, no closed `LkExpr` can translate via `TrExpr` and type-check
as `False` in any `TrEnvStd3` environment obeying `WFStd3StdHooks`! -/
theorem trExpr_wfStd3_consistent_unbounded (H : OmegaInaccessible)
    {lkenv : LkEnv} {env : VEnv}
    (_htrenv : TrEnvStd3 lkenv env)
    (hwf : WFStd3StdHooks env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ (e : LkExpr) (e' : VExpr),
        TrExpr env lkenv [] .empty e e' ∧
        env.HasType 0 [] e' (.const stdFalseName []) := by
  rintro ⟨_, e', _, hty⟩
  exact venv_wfStd3_consistent_unbounded H hwf hFalse ⟨e', hty⟩

/-! ## 3. Concrete Consistency of `Spec/Cert.lean`'s `envPrelude` & `envPreludeQuotSound` -/

private theorem respectsStdHooks_of_root {d : VDecl} {root : String}
    (hroot : ∀ nm ∈ declDeclaredNames d, vNameRoot nm = some root.toUTF8.toList)
    (h1 : root ≠ "Eq") (h2 : root ≠ "Iff") (h3 : root ≠ "Nonempty")
    (h4 : root ≠ "Quot") (h5 : root ≠ "False") :
    RespectsStdHooks d := by
  have hne : ∀ nm ∈ declDeclaredNames d, ∀ s,
    vNameRoot nm = some s.toUTF8.toList → root ≠ s → False := by
    intro nm hnm s hs hne'
    have h0 := hroot nm hnm
    rw [h0] at hs; injection hs with heq
    exact hne' (String.toUTF8_toList_inj heq)
  refine ⟨fun hm => False.elim (hne _ hm "Eq" rfl h1),
          fun hm => False.elim (hne _ hm "Iff" rfl h2),
          fun hm => False.elim (hne _ hm "Nonempty" rfl h3),
          fun hm => False.elim (hne _ hm "Quot" rfl h4),
          fun hm => False.elim (hne _ hm "Quot" rfl h4),
          fun hm => False.elim (hne _ hm "False" rfl h5)⟩

private theorem ind_decl_roots {decl : VInductDecl} {root : String}
    (h : ∀ it ∈ decl.types, vNameRoot it.name = some root.toUTF8.toList ∧
      ∀ c ∈ it.ctors, vNameRoot c.name = some root.toUTF8.toList) :
    ∀ nm ∈ declDeclaredNames (.induct decl), vNameRoot nm = some root.toUTF8.toList := by
  intro nm hnm
  simp only [declDeclaredNames, VInductDecl.allDeclaredNames, List.mem_append, List.mem_map,
    List.mem_flatMap] at hnm
  rcases hnm with (⟨it, hit, rfl⟩ | ⟨it, hit, c, hc, rfl⟩) | ⟨it, hit, rfl⟩
  · exact (h it hit).1
  · exact (h it hit).2 c hc
  · have h1 := (h it hit).1
    cases hnm' : it.name with
    | anonymous => rw [hnm'] at h1; cases h1
    | str _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
    | num _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1

/-- `Cert.envPrelude` obeys `WFStd3StdHooks`! -/
theorem nv_prelude_wfStd3StdHooks : WFStd3StdHooks envPrelude := by
  have hEq : RespectsStdHooks (.induct vEqDecl) := by
    have hEqDef : vEqDecl = canonEqDecl := rfl
    rw [hEqDef]
    have hrt : ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
      vNameRoot nm = some "Eq".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    have hne : ∀ s, s ≠ "Eq" → ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
      vNameRoot nm = some s.toUTF8.toList → False := by
      intro s hs nm hnm h1
      rw [hrt nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun _ => rfl,
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  have hQuot : RespectsStdHooks .quot := by
    have hrt : ∀ nm ∈ declDeclaredNames .quot, vNameRoot nm = some "Quot".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl <;> rfl
    have hne : ∀ s, s ≠ "Quot" → ∀ nm ∈ declDeclaredNames .quot,
      vNameRoot nm = some s.toUTF8.toList → False := by
      intro s hs nm hnm h1
      rw [hrt nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun _ => rfl, fun _ => rfl,
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  have hFalse : RespectsStdHooks (.induct vFalseDecl) := by
    have hFDef : vFalseDecl = canonFalseDecl := rfl
    rw [hFDef]
    have hrt : ∀ nm ∈ declDeclaredNames (.induct canonFalseDecl),
      vNameRoot nm = some "False".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonFalseDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl <;> rfl
    have hne : ∀ s, s ≠ "False" → ∀ nm ∈ declDeclaredNames (.induct canonFalseDecl),
      vNameRoot nm = some s.toUTF8.toList → False := by
      intro s hs nm hnm h1
      rw [hrt nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun _ => rfl⟩
  have hNat : RespectsStdHooks (.induct vNatDecl) :=
    respectsStdHooks_of_root (root := "Nat")
      (ind_decl_roots fun it hit => by
        simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>

            by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
              rcases hc with rfl | rfl <;> rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBool : RespectsStdHooks (.induct vBoolDecl) :=
    respectsStdHooks_of_root (root := "Bool")
      (ind_decl_roots fun it hit => by
        simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>

            by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
              rcases hc with rfl | rfl <;> rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hProd : RespectsStdHooks (.induct vProdDecl) :=
    respectsStdHooks_of_root (root := "Prod")
      (ind_decl_roots fun it hit => by
        simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hPUnit : RespectsStdHooks (.induct vPUnitDecl) :=
    respectsStdHooks_of_root (root := "PUnit")
      (ind_decl_roots fun it hit => by
        simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTrue : RespectsStdHooks (.induct vTrueDecl) :=
    respectsStdHooks_of_root (root := "True")
      (ind_decl_roots fun it hit => by
        simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hId : RespectsStdHooks (.defn vNameId 1 vIdType vIdVal) :=
    respectsStdHooks_of_root (root := "id")
      (fun nm hnm => by simp only [declDeclaredNames, List.mem_singleton] at hnm; subst hnm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hIdRfl : RespectsStdHooks (.thm vNameIdRfl 1 vIdRflType vIdRflVal) :=
    respectsStdHooks_of_root (root := "id_rfl")
      (fun nm hnm => by simp only [declDeclaredNames, List.mem_singleton] at hnm; subst hnm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact
    .decl (d := .thm vNameIdRfl 1 vIdRflType vIdRflVal)
      (.decl (d := .defn vNameId 1 vIdType vIdVal)
        (.decl (d := .induct vTrueDecl)
          (.decl (d := .induct vFalseDecl)
            (.decl (d := .induct vPUnitDecl)
              (.decl (d := .induct vProdDecl)
                (.decl (d := .induct vBoolDecl)
                  (.decl (d := .induct vNatDecl)
                    (.decl (d := .quot)
                      (.decl (d := .induct vEqDecl) .empty trivial hEq (.induct vEqDecl_wf))
                      trivial hQuot (.quot nv_quot_precond))
                    trivial hNat (.induct vNatDecl_wf))
                  trivial hBool (.induct vBoolDecl_wf))
                trivial hProd (.induct vProdDecl_wf))
              trivial hPUnit (.induct vPUnitDecl_wf))
            trivial hFalse (.induct vFalseDecl_wf))
          trivial hTrue (.induct vTrueDecl_wf))
        trivial hId nv_id_addDecl)
      trivial hIdRfl nv_id_rfl_addDecl

/-- `False` is declared in `Cert.envPrelude` with type `Prop`. -/
theorem envPrelude_has_false :
    envPrelude.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  have hF0 : envFalse.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have h0 := (addInduct_const_lookup vFalseDecl_wf).1 0 (by simp [vFalseDecl])
    simpa [envFalse, vFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls,
      stdFalseName, vNameFalse] using h0
  have hle : envFalse.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
      (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le)
  exact hle.1 _ _ hF0

/-- **Unbounded Consistency of `Spec/Cert.lean`'s Concrete `envPrelude` (`<= std3`)**:
under `H : OmegaInaccessible`, no closed term can inhabit `False` in `envPrelude`! -/
theorem nv_prelude_consistent_unbounded (H : OmegaInaccessible) :
    ¬ ∃ t, envPrelude.HasType 0 [] t (.const vNameFalse []) :=
  venv_wfStd3_consistent_unbounded H nv_prelude_wfStd3StdHooks envPrelude_has_false

/-- Concrete bounded-universe `WFStd3B (fun k => k ≤ 8)` budget and proof for `envPrelude`!
Each polymorphic declaration (`Eq`, `Quot`, `Prod`, `PUnit`, `id`, `id_rfl`) is accepted at all
universe levels `u ≤ 6` (ensuring `u + 2 ≤ 8` in all typing derivations). -/
@[expose] def okLe6 (us : List Nat) : Prop := ∀ u ∈ us, u ≤ 6

@[expose] def budEq8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vEqDecl okLe6

@[expose] def budQuot8 : VBudget :=
  { okConst := fun c us =>
      if c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd then ∀ u ∈ us, u ≤ 6
      else if c = vNameQuotLift then ∀ u ∈ us, u ≤ 6
      else budEq8.okConst c us
  , okDefEq := fun df us =>
      if df = vQuotLiftDefEq ∨ df = vQuotIndDefEq then ∀ u ∈ us, u ≤ 6
      else budEq8.okDefEq df us }

@[expose] def budNat8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budQuot8 vNatDecl (fun _ => True)

@[expose] def budBool8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budNat8 vBoolDecl (fun _ => True)

@[expose] def budProd8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budBool8 vProdDecl okLe6

@[expose] def budPUnit8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budProd8 vPUnitDecl okLe6

@[expose] def budFalse8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budPUnit8 vFalseDecl (fun _ => True)

@[expose] def budTrue8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budFalse8 vTrueDecl (fun _ => True)

@[expose] def budId8 : VBudget :=
  { okConst := fun c us => if c = vNameId then okLe6 us else budTrue8.okConst c us
  , okDefEq := fun df us =>
      if df = ⟨1, .const vNameId (VLevel.params 1), vIdVal, vIdType⟩ then okLe6 us
      else budTrue8.okDefEq df us }

@[expose] def budPrelude8 : VBudget :=
  { okConst := fun c us => if c = vNameIdRfl then okLe6 us else budId8.okConst c us
  , okDefEq := budId8.okDefEq }

private theorem addInductBudget_okConst_of_ne_root {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {c : VName} {us : List Nat} {r1 r2 : String}
    (hc : vNameRoot c = some r1.toUTF8.toList)
    (hd : ∀ nm ∈ declDeclaredNames (.induct decl), vNameRoot nm = some r2.toUTF8.toList)
    (hne : r1 ≠ r2) (hok : bud.okConst c us) :
    (addInductBudget (InBound := InBound) bud decl okInd).okConst c us := by
  have hnotmem : c ∉ decl.allDeclaredNames := fun hmem => by
    have h0 := hd c hmem
    rw [hc] at h0; injection h0 with heq
    exact hne (String.toUTF8_toList_inj heq)
  have h1 : decl.indNames.contains c = false := by
    cases h : decl.indNames.contains c with
    | false => rfl
    | true =>
      exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_left _
        (List.elem_iff.mp h))))
  have h2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
    cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
    | false => rfl
    | true =>
      exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_right _
        (List.elem_iff.mp h))))
  have h3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
    cases h : (decl.types.map fun it => it.name.mkRec).contains c with
    | false => rfl
    | true =>
      exact False.elim (hnotmem (List.mem_append_right _ (List.elem_iff.mp h)))
  dsimp only [addInductBudget]
  rw [h1, h2, h3]
  exact hok

/-- Concrete proof that `Cert.envPrelude` satisfies bounded `WFStd3B (fun k => k ≤ 8) budPrelude8`!
-/
theorem nv_prelude_wfStd3B8 : WFStd3B (fun k => k ≤ 8) budPrelude8 envPrelude := by
  have hEqWFB : InductWFB (fun k => k ≤ 8) VBudget.empty VEnv.empty vEqDecl okLe6 := by
    refine ⟨vEqDecl_wf, fun us hlen hok => ?_⟩
    match us, hlen with
    | [u], _ =>
      have hu : u ≤ 6 := hok u List.mem_cons_self
      refine ⟨by simp [vEqDecl, VLevel.eval], ?_, ?_, ?_⟩
      · exact .cons (by simp [VLevel.eval]; omega)
          (.sortDF (Nat.zero_lt_one) (Nat.zero_lt_one) (fun _ =>
            rfl) (by simp [VLevel.eval]; omega))
          (.cons (by simp [VLevel.eval]; omega) (.bvar .zero) .nil)
      · intro it hit; simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit;
          subst hit
        exact .cons (by simp [VLevel.eval]; omega) (.bvar (.succ .zero)) .nil
      · intro it hit c hc
        simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact ⟨.nil, .cons (.bvar .zero) .nil⟩
  have hNatWFB : InductWFB (fun k => k ≤ 8) budQuot8 envQuot vNatDecl (fun _ => True) := by
    refine ⟨vNatDecl_wf, fun us hlen _ => ?_⟩
    have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    refine ⟨by simp [vNatDecl, VLevel.eval], .nil, fun it hit => by
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit; exact .nil,
      fun it hit c hc => ?_⟩
    simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.nil, .nil⟩
    · refine ⟨.cons trivial (Or.inl fun _ =>
        Nat.le_refl _) (by simp [VLevel.eval]) ?_ ?_ .nil, .nil⟩
      · have hNatLk : (vNatDecl.addIndTypes envQuot).constants vNameNat =
            some ⟨0, .sort (.succ .zero)⟩ := by
          simpa [vNatDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
            addIndTypes_lookup_getElem (d := 0) vNatDecl_wf (by simp [vNatDecl])
        have hokN : (addIndTypesBudget budQuot8 vNatDecl (fun _ => True)).okConst vNameNat [] := by
          simp [addIndTypesBudget, VInductDecl.indNames, vNatDecl]
        exact .constDF hNatLk rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
          VLevel.ListEquiv.nil hokN
      · right; simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
          VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl]
  have hBoolWFB : InductWFB (fun k => k ≤ 8) budNat8 envNat vBoolDecl (fun _ => True) := by
    refine ⟨vBoolDecl_wf, fun us hlen _ => ?_⟩
    have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    refine ⟨by simp [vBoolDecl, VLevel.eval], .nil, fun it hit => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit;
        exact .nil,
      fun it hit c hc => ?_⟩
    simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨.nil, .nil⟩
  have hProdWFB : InductWFB (fun k => k ≤ 8) budBool8 envBool vProdDecl okLe6 := by
    refine ⟨vProdDecl_wf, fun us hlen hok => ?_⟩
    match us, hlen with
    | [u, w], _ =>
      have hu : u ≤ 6 := hok u List.mem_cons_self
      have hw : w ≤ 6 := hok w (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨by
          simp only [vProdDecl, VLevel.eval, List.getD_cons_zero, List.getD_cons_succ]
          have hm : Nat.max u w ≤ 6 := Nat.max_le.mpr ⟨hu, hw⟩
          omega, ?_, fun it hit => by
        simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit;
          exact .nil,
        fun it hit c hc => ?_⟩
      · exact .cons (by simp [VLevel.eval]; omega)
          (.sortDF (l1 := (VLevel.param 0).succ) (l2 := (VLevel.param 0).succ)
            (by simp [vProdDecl, VLevel.WF]) (by simp [vProdDecl, VLevel.WF])
            (fun _ => rfl) (by simp [VLevel.eval]; omega))
          (.cons (by simp [VLevel.eval]; omega)
            (.sortDF (l1 := (VLevel.param 1).succ) (l2 := (VLevel.param 1).succ)
              (by simp [vProdDecl, VLevel.WF]) (by simp [vProdDecl, VLevel.WF])
              (fun _ => rfl) (by simp [VLevel.eval]; omega)) .nil)
      · simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        refine ⟨.cons (by simp [vProdDecl, VLevel.WF])
            (Or.inl fun v => by
              simp only [vProdDecl, VLevel.eval]
              exact Nat.succ_le_succ (Nat.le_max_left _ _))
            (by simp [VLevel.eval]; omega) (.bvar (.succ .zero)) (Or.inl rfl)
            (.cons (by simp [vProdDecl, VLevel.WF])
              (Or.inl fun v => by
                simp only [vProdDecl, VLevel.eval]
                exact Nat.succ_le_succ (Nat.le_max_right _ _))
              (by simp [VLevel.eval]; omega)
              (.bvar (.succ .zero)) (Or.inl rfl) .nil), .nil⟩
  have hPUnitWFB : InductWFB (fun k => k ≤ 8) budProd8 envProd vPUnitDecl okLe6 := by
    refine ⟨vPUnitDecl_wf, fun us hlen hok => ?_⟩
    match us, hlen with
    | [u], _ =>
      have hu : u ≤ 6 := hok u List.mem_cons_self
      refine ⟨by simp [vPUnitDecl, VLevel.eval]; omega, .nil, fun it hit => by
        simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit;
          exact .nil,
        fun it hit c hc => ?_⟩
      simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ⟨.nil, .nil⟩
  have hFalseWFB : InductWFB (fun k => k ≤ 8) budPUnit8 envPUnit vFalseDecl (fun _ => True) := by
    refine ⟨vFalseDecl_wf, fun us hlen _ => ?_⟩
    have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    refine ⟨by simp [vFalseDecl, VLevel.eval], .nil, fun it hit => by
      simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit;
        exact .nil,
      fun it hit c hc => by
        simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit;
          cases hc⟩
  have hTrueWFB : InductWFB (fun k => k ≤ 8) budFalse8 envFalse vTrueDecl (fun _ => True) := by
    refine ⟨vTrueDecl_wf, fun us hlen _ => ?_⟩
    have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    refine ⟨by simp [vTrueDecl, VLevel.eval], .nil, fun it hit => by
      simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit;
        exact .nil,
      fun it hit c hc => ?_⟩
    simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    exact ⟨.nil, .nil⟩
  -- Reuse hook proofs from `nv_prelude_wfStd3StdHooks`:
  have hEqB : WFStd3B (fun k => k ≤ 8) budEq8 envEq :=
    .decl .empty (.induct hEqWFB (by
      have h0 : vEqDecl = canonEqDecl := rfl; rw [h0]
      have hrt : ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
          vNameRoot nm = some "Eq".toUTF8.toList := by
        intro nm hnm
        simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons,
          List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl | rfl <;> rfl
      have hne : ∀ s, s ≠ "Eq" → ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
          vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
        rw [hrt nm hnm] at h1; injection h1 with heq
        exact hs (String.toUTF8_toList_inj heq).symm
      exact ⟨fun _ => rfl,
        fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
        fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
        fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
        fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
        fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩))
  have hQuotB : WFStd3B (fun k => k ≤ 8) budQuot8 envQuot :=
    .decl hEqB (.quot nv_quot_precond
      (fun c us h1 h2 h3 h4 hok => by simp [budQuot8, h1, h2, h3, h4] at hok; exact hok)
      (fun df us h1 h2 hok => by simp [budQuot8, h1, h2] at hok; exact hok)
      (fun u h => by
        rcases h with h | h | h | h <;> simp [budQuot8] at h <;> omega)
      (fun u w h => by
        rcases h with h | h
        · have hne1 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
          have hne2 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
          have hne3 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
          simp [budQuot8, hne1, hne2, hne3] at h
          exact ⟨by omega, by omega⟩
        · simp [budQuot8] at h; exact ⟨by omega, by omega⟩))
  have hNatB : WFStd3B (fun k => k ≤ 8) budNat8 envNat :=
    .decl hQuotB (.induct hNatWFB (respectsStdHooks_of_root (root := "Nat")
      (ind_decl_roots fun it hit => by
        simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>

            by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
              rcases hc with rfl | rfl <;> rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hBoolB : WFStd3B (fun k => k ≤ 8) budBool8 envBool :=
    .decl hNatB (.induct hBoolWFB (respectsStdHooks_of_root (root := "Bool")
      (ind_decl_roots fun it hit => by
        simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>

            by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
              rcases hc with rfl | rfl <;> rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hProdB : WFStd3B (fun k => k ≤ 8) budProd8 envProd :=
    .decl hBoolB (.induct hProdWFB (respectsStdHooks_of_root (root := "Prod")
      (ind_decl_roots fun it hit => by
        simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hPUnitB : WFStd3B (fun k => k ≤ 8) budPUnit8 envPUnit :=
    .decl hProdB (.induct hPUnitWFB (respectsStdHooks_of_root (root := "PUnit")
      (ind_decl_roots fun it hit => by
        simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hFalseB : WFStd3B (fun k => k ≤ 8) budFalse8 envFalse :=
    .decl hPUnitB (.induct hFalseWFB (by
      have h0 : vFalseDecl = canonFalseDecl := rfl; rw [h0]
      have hrt : ∀ nm ∈ declDeclaredNames (.induct canonFalseDecl),
          vNameRoot nm = some "False".toUTF8.toList := by
        intro nm hnm
        simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonFalseDecl, List.map_cons,
          List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl <;> rfl
      have hne : ∀ s, s ≠ "False" → ∀ nm ∈ declDeclaredNames (.induct canonFalseDecl),
          vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
        rw [hrt nm hnm] at h1; injection h1 with heq
        exact hs (String.toUTF8_toList_inj heq).symm
      exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
        fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
        fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
        fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
        fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
        fun _ => rfl⟩))
  have hTrueB : WFStd3B (fun k => k ≤ 8) budTrue8 envTrue :=
    .decl hFalseB (.induct hTrueWFB (respectsStdHooks_of_root (root := "True")
      (ind_decl_roots fun it hit => by
        simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hIdFresh : envTrue.constants vNameId = none := by
    cases nv_id_addDecl with | defn hfr _ _ _ _ => exact hfr
  have hIdB : WFStd3B (fun k => k ≤ 8) budId8 envId :=
    .decl hTrueB (.defn hIdFresh
      (respectsStdHooks_of_root (root := "id")
        (fun nm hnm => by simp only [declDeclaredNames, List.mem_singleton] at hnm; subst hnm; rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide)) rfl rfl
      (fun c us hne hok => by simp [budId8, hne] at hok; exact hok)
      (fun df us hne hok => by simp [budId8, hne] at hok; exact hok)
      (fun us hlen hok => by
        match us, hlen with
        | [u], _ =>
          have hu : u ≤ 6 := by
            rcases hok with h | h <;> simp [budId8] at h <;> exact h u List.mem_cons_self
          exact .lamDF (by simp [VLevel.eval]; omega)
            (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]; omega))
            (.lamDF (by simp [VLevel.eval]; omega) (.bvar .zero) (.bvar .zero))))
  have hIdRflFresh : envId.constants vNameIdRfl = none := by
    cases nv_id_rfl_addDecl with | thm hfr _ _ _ _ => exact hfr
  have hEqInId : envId.constants vNameEq = some ⟨1, vEqType⟩ := by
    have hle : envEq.LE envId :=
      VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
        (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
                (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
                  (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf) nv_id_addDecl.le))))))
    exact hle.1 _ _ nv_quot_precond.1
  have hEqReflInId : envId.constants vNameEqRefl = some ⟨1, vEqReflType⟩ := by
    have hle : envEq.LE envId :=
      VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
        (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
                (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
                  (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf) nv_id_addDecl.le))))))
    exact hle.1 _ _ nv_quot_precond.2.1
  have hIdInId : envId.constants vNameId = some ⟨1, vIdType⟩ := by
    simp [envId, VEnv.addDefEq, VEnv.addConstRaw]
  have hIdRflTyUses : vIdRflType.hasConst (fun n => (envId.constants n).isNone) = false := by
    simp [vIdRflType, VExpr.apps, VExpr.hasConst, hEqInId, hIdInId]
  have hIdRflValUses : vIdRflVal.hasConst (fun n => (envId.constants n).isNone) = false := by
    simp [vIdRflVal, VExpr.apps, VExpr.hasConst, hEqReflInId]
  refine .decl hIdB (.thm hIdRflFresh
    (respectsStdHooks_of_root (root := "id_rfl")
      (fun nm hnm => by simp only [declDeclaredNames, List.mem_singleton] at hnm; subst hnm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    hIdRflTyUses hIdRflValUses
    (fun c us hne hok => by simp [budPrelude8, hne] at hok; exact hok)
    (fun _ _ hok => hok)
    (fun us hlen hok => ?_))
  match us, hlen with
  | [u], _ =>
    have hu : u ≤ 6 := by simp [budPrelude8] at hok; exact hok u List.mem_cons_self
    let v := fun i => [u].getD i 0
    let Γ2 : List VExpr := [.bvar 0, .sort (.param 0)]
    have hIdDfOk : budId8.okDefEq ⟨1, .const vNameId (VLevel.params 1), vIdVal, vIdType⟩ [u] := by
      simp [budId8, okLe6, hu]
    have hNatR : ∀ nm ∈ declDeclaredNames (.induct vNatDecl),
      vNameRoot nm = some "Nat".toUTF8.toList :=
      ind_decl_roots fun it hit => by
        simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>

            by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
              rcases hc with rfl | rfl <;> rfl⟩
    have hBoolR : ∀ nm ∈ declDeclaredNames (.induct vBoolDecl),
      vNameRoot nm = some "Bool".toUTF8.toList :=
      ind_decl_roots fun it hit => by
        simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>

            by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
              rcases hc with rfl | rfl <;> rfl⟩
    have hProdR : ∀ nm ∈ declDeclaredNames (.induct vProdDecl),
      vNameRoot nm = some "Prod".toUTF8.toList :=
      ind_decl_roots fun it hit => by
        simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
    have hPUnitR : ∀ nm ∈ declDeclaredNames (.induct vPUnitDecl),
      vNameRoot nm = some "PUnit".toUTF8.toList :=
      ind_decl_roots fun it hit => by
        simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
    have hFalseR : ∀ nm ∈ declDeclaredNames (.induct vFalseDecl),
      vNameRoot nm = some "False".toUTF8.toList :=
      ind_decl_roots fun it hit => by
        simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc => by cases hc⟩
    have hTrueR : ∀ nm ∈ declDeclaredNames (.induct vTrueDecl),
      vNameRoot nm = some "True".toUTF8.toList :=
      ind_decl_roots fun it hit => by
        simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        exact ⟨rfl, fun c hc =>
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
    have hLiftEq : ∀ c, vNameRoot c = some "Eq".toUTF8.toList → budEq8.okConst c [u] →
        budId8.okConst c [u] := by
      intro c hc h0
      have h1 : budQuot8.okConst c [u] := by
        have hne : ∀ nm, vNameRoot nm = some "Quot".toUTF8.toList → c ≠ nm := fun nm hnm heq => by
          subst heq; rw [hc] at hnm; injection hnm with h;
            exact (by decide : "Eq" ≠ "Quot") (String.toUTF8_toList_inj h)
        simp [budQuot8, hne vNameQuot rfl, hne vNameQuotMk rfl, hne vNameQuotInd rfl,
          hne vNameQuotLift rfl, h0]
      have h2 : budNat8.okConst c [u] := addInductBudget_okConst_of_ne_root hc hNatR (by decide) h1
      have h3 : budBool8.okConst c [u] :=
        addInductBudget_okConst_of_ne_root hc hBoolR (by decide) h2
      have h4 : budProd8.okConst c [u] :=
        addInductBudget_okConst_of_ne_root hc hProdR (by decide) h3
      have h5 : budPUnit8.okConst c [u] :=
        addInductBudget_okConst_of_ne_root hc hPUnitR (by decide) h4
      have h6 : budFalse8.okConst c [u] :=
        addInductBudget_okConst_of_ne_root hc hFalseR (by decide) h5
      have h7 : budTrue8.okConst c [u] :=
        addInductBudget_okConst_of_ne_root hc hTrueR (by decide) h6
      have hneId : c ≠ vNameId := fun heq => by
        subst heq
        have h : vNameRoot vNameId = some "id".toUTF8.toList := rfl
        rw [h] at hc; injection hc with heq'
        exact (by decide : "id" ≠ "Eq") (String.toUTF8_toList_inj heq')
      simp [budId8, hneId, h7]
    have hEqOk : budId8.okConst vNameEq [u] :=
      hLiftEq vNameEq rfl
        (by simp [budEq8, addInductBudget, VInductDecl.indNames, vEqDecl, okLe6, hu])
    have hEqReflOk : budId8.okConst vNameEqRefl [u] :=
      hLiftEq vNameEqRefl rfl
        (by simp [budEq8, addInductBudget, VInductDecl.indNames, vEqDecl, okLe6, hu])
    have hAlpha : IsDefEqB (fun k =>
      k ≤ 8) budId8 envId 1 v Γ2 (.bvar 1) (.bvar 1) (.sort (.param 0)) :=
      .bvar (.succ .zero)
    have hA : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2 (.bvar 0) (.bvar 0) (.bvar 1) :=
      .bvar .zero
    have hMapU : (VLevel.params 1).map (VLevel.eval v) = [u] := by
      simp [v, VLevel.params, VLevel.eval]
    have hIdUnfold : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2
        (.const vNameId [.param 0]) vIdVal vIdType := by
      have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := budId8) (env := envId)
        (U := 1) (v := v) (Γ := Γ2) (df := ⟨1, .const vNameId (VLevel.params 1), vIdVal, vIdType⟩)
        (ls := VLevel.params 1) (Or.inr rfl) rfl (VLevel.params_wf 1) (by rw [hMapU]; exact hIdDfOk)
      rw [VExpr.instL_id (VExpr.wf_of_wfBool
        (by decide : (VExpr.const vNameId (VLevel.params 1)).wfBool 1 0 = true)).1,
        VExpr.instL_id (VExpr.wf_of_wfBool (by decide : vIdVal.wfBool 1 0 = true)).1,
        VExpr.instL_id (VExpr.wf_of_wfBool (by decide : vIdType.wfBool 1 0 = true)).1] at h0
      exact h0
    have hIdAppBeta : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2
        (VExpr.apps (.const vNameId [.param 0]) [.bvar 1, .bvar 0]) (.bvar 0) (.bvar 1) := by
      have h1 : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2
          (.app (.const vNameId [.param 0]) (.bvar 1)) (.app vIdVal (.bvar 1)) (.forallE (.bvar 1)
            (.bvar 2)) :=
        .appDF hIdUnfold hAlpha
      have hbeta1 : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2
          (.app vIdVal (.bvar 1)) (.lam (.bvar 1) (.bvar 0)) (.forallE (.bvar 1) (.bvar 2)) :=
        .beta (by simp [v, VLevel.eval]; omega)
          (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_one Nat.zero_lt_one
            (fun _ => rfl) (by simp [v, VLevel.eval]; omega))
          (.lamDF (by simp [v, VLevel.eval]; omega) (.bvar .zero) (.bvar .zero)) hAlpha
      have h2 : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2
          (VExpr.apps (.const vNameId [.param 0]) [.bvar 1, .bvar 0])
          (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0)) (.bvar 1) :=
        .appDF (.trans h1 hbeta1) hA
      have hbeta2 : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2
          (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0)) (.bvar 0) (.bvar 1) :=
        .beta (by simp [v, VLevel.eval]; omega) hAlpha (.bvar .zero) hA
      exact .trans h2 hbeta2
    have hEqTy : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2 (.const vNameEq [.param 0])
        (.const vNameEq [.param 0]) vEqType := by
      have h := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budId8) (env := envId)
        (U := 1) (v := v) (Γ := Γ2) hEqInId rfl rfl (VLevel.params_wf 1) (VLevel.params_wf 1)
        (.cons (fun _ => rfl) .nil) (by rw [hMapU]; exact hEqOk)
      rwa [VExpr.instL_id vEqType_wf.1] at h
    have hEqReflTy : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2 (.const vNameEqRefl [.param 0])
        (.const vNameEqRefl [.param 0]) vEqReflType := by
      have h := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budId8) (env := envId)
        (U := 1) (v := v) (Γ := Γ2) hEqReflInId rfl rfl (VLevel.params_wf 1) (VLevel.params_wf 1)
        (.cons (fun _ => rfl) .nil) (by rw [hMapU]; exact hEqReflOk)
      rwa [VExpr.instL_id vEqReflType_wf.1] at h
    have hEqDefEq : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2
        (VExpr.apps (.const vNameEq [.param 0])
          [.bvar 1, VExpr.apps (.const vNameId [.param 0]) [.bvar 1, .bvar 0], .bvar 0])
        (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]) (.sort .zero) :=
      .appDF (.appDF (.appDF hEqTy hAlpha) hIdAppBeta) hA
    have hReflBody : IsDefEqB (fun k => k ≤ 8) budId8 envId 1 v Γ2
        (VExpr.apps (.const vNameEqRefl [.param 0]) [.bvar 1, .bvar 0])
        (VExpr.apps (.const vNameEqRefl [.param 0]) [.bvar 1, .bvar 0])
        (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]) :=
      .appDF (.appDF hEqReflTy hAlpha) hA
    exact .lamDF (by simp [VLevel.eval]; omega)
      (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_one Nat.zero_lt_one
        (fun _ => rfl) (by simp [VLevel.eval]; omega))
      (.lamDF (by simp [VLevel.eval]; omega) (.bvar .zero)
        (.defeq (by simp [VLevel.eval]) (.symm hEqDefEq) hReflBody))

/-- **Unconditional `<= std3` Consistency of `Spec/Cert.lean`'s Concrete `envPrelude` (`0`
hypotheses)**:
no closed bounded-universe derivation (`Sort 0 .. Sort 8`) can inhabit `False` in `envPrelude`! -/
theorem nv_prelude_consistent_bounded :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ =>
      0) [] t (.const vNameFalse []) :=
  venv_wfStd3_consistent_bounded nv_prelude_wfStd3B8 envPrelude_has_false

/-- Concrete bounded budget extending `budPrelude8` with `Quot.sound` at all `u ≤ 6`. -/
@[expose] def budPreludeQuotSound8 : VBudget :=
  { okConst := fun c us => if c = vNameQuotSound then okLe6 us else budPrelude8.okConst c us
  , okDefEq := budPrelude8.okDefEq }

private theorem addInduct_const_none_of_root {env : VEnv} {decl : VInductDecl} {k : VName}
    {rk rd : String} (hnone : env.constants k = none)
    (hk : vNameRoot k = some rk.toUTF8.toList)
    (hd : ∀ nm ∈ declDeclaredNames (.induct decl), vNameRoot nm = some rd.toUTF8.toList)
    (hne : rk ≠ rd) :
    (decl.addInduct env).constants k = none := by
  rw [addInduct_lookup_old (fun hmem => by
    have h0 := hd k hmem; rw [hk] at h0; injection h0 with heq
    exact hne (String.toUTF8_toList_inj heq))]
  exact hnone

private theorem envPrelude_quotSound_prereqs :
    envPrelude.constants vNameQuotSound = none ∧
    envPrelude.constants vNameEq ≠ none ∧
    envPrelude.constants vNameQuot ≠ none ∧
    envPrelude.constants vNameQuotMk ≠ none := by
  have hQuotLe : envQuot.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))))))
  have hEqLe : envEq.LE envPrelude := VEnv.le_trans (VEnv.le_addQuot nv_quot_precond) hQuotLe
  have hEqR : ∀ nm ∈ declDeclaredNames (.induct vEqDecl), vNameRoot nm = some "Eq".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>
        by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
  have hNatR : ∀ nm ∈ declDeclaredNames (.induct vNatDecl),
    vNameRoot nm = some "Nat".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>

          by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
            rcases hc with rfl | rfl <;> rfl⟩
  have hBoolR : ∀ nm ∈ declDeclaredNames (.induct vBoolDecl),
    vNameRoot nm = some "Bool".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>

          by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc;
            rcases hc with rfl | rfl <;> rfl⟩
  have hProdR : ∀ nm ∈ declDeclaredNames (.induct vProdDecl),
    vNameRoot nm = some "Prod".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>
        by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
  have hPUnitR : ∀ nm ∈ declDeclaredNames (.induct vPUnitDecl),
    vNameRoot nm = some "PUnit".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>
        by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
  have hFalseR : ∀ nm ∈ declDeclaredNames (.induct vFalseDecl),
    vNameRoot nm = some "False".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc => by cases hc⟩
  have hTrueR : ∀ nm ∈ declDeclaredNames (.induct vTrueDecl),
    vNameRoot nm = some "True".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>
        by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
  have hfresh : envPrelude.constants vNameQuotSound = none := by
    have hne1 : vNameQuotSound ≠ vNameIdRfl := VName.mkStr2_ne_mkStr1 "Quot" "sound" "id_rfl"
    have hne2 : vNameQuotSound ≠ vNameId := VName.mkStr2_ne_mkStr1 "Quot" "sound" "id"
    have hqNone : envQuot.constants vNameQuotSound = none := by
      have h1 : vNameQuotSound ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
      have h2 : vNameQuotSound ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
      have h3 : vNameQuotSound ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
      have h4 : vNameQuotSound ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "sound" "Quot"
      have hEqNone : envEq.constants vNameQuotSound = none :=
        addInduct_const_none_of_root rfl rfl hEqR (by decide)
      simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4, hEqNone]
    have htrue : envTrue.constants vNameQuotSound = none :=
      addInduct_const_none_of_root
        (addInduct_const_none_of_root
          (addInduct_const_none_of_root
            (addInduct_const_none_of_root
              (addInduct_const_none_of_root
                (addInduct_const_none_of_root hqNone rfl hNatR (by decide))
                rfl hBoolR (by decide))
              rfl hProdR (by decide))
            rfl hPUnitR (by decide))
          rfl hFalseR (by decide))
        rfl hTrueR (by decide)
    simp [envPrelude, envId, VEnv.addDefEq, VEnv.addConstRaw, hne1, hne2, htrue]
  refine ⟨hfresh, ?_, ?_, ?_⟩
  · rw [hEqLe.1 _ _ nv_quot_precond.1]; simp
  · rw [hQuotLe.1 _ _ (VEnv.quotInitialized_addQuot envEq).1]; simp
  · rw [hQuotLe.1 _ _ (VEnv.quotInitialized_addQuot envEq).2.1]; simp

/-- `False` remains declared with type `Prop` in `Cert.envPreludeQuotSound`. -/
theorem envPreludeQuotSound_has_false :
    envPreludeQuotSound.constants stdFalseName = some ⟨0, .sort .zero⟩ :=
  (VEnv.le_addConstRaw envPrelude_quotSound_prereqs.1).1 _ _ envPrelude_has_false

/-- Concrete proof that `Cert.envPreludeQuotSound` (extending `envPrelude` with the `std3` axiom
`Quot.sound`) satisfies `WFStd3B (fun k => k ≤ 8) budPreludeQuotSound8`! -/
theorem nv_prelude_quotSound_wfStd3B8 :
    WFStd3B (fun k => k ≤ 8) budPreludeQuotSound8 envPreludeQuotSound :=
  let ⟨hfr, hEq, hQ, hMk⟩ := envPrelude_quotSound_prereqs
  .decl nv_prelude_wfStd3B8 (.axQuotSound hfr hEq hQ hMk
    (fun _ _ hne hok => by simp [budPreludeQuotSound8, hne] at hok; exact hok)
    (fun _ _ hok => hok)
    (fun u hok => by simp [budPreludeQuotSound8, okLe6] at hok; omega))

/-- **Unconditional `<= std3` Consistency of `Cert.envPreludeQuotSound` (`Sort 0 .. Sort 8`)**:
even with the `Quot.sound` axiom added on top of `envPrelude`, no closed bounded-universe
derivation can inhabit `False`! -/
theorem nv_prelude_quotSound_consistent_bounded :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeQuotSound8 envPreludeQuotSound 0 (fun _ => 0) [] t
      (.const vNameFalse []) :=
  venv_wfStd3_consistent_bounded nv_prelude_quotSound_wfStd3B8 envPreludeQuotSound_has_false

/-- **Unbounded Consistency of `Cert.envPreludeQuotSound` (`<= std3`, parametric over
`OmegaInaccessible`)**: no closed term can inhabit `False` in `envPreludeQuotSound`! -/
theorem nv_prelude_quotSound_consistent_unbounded (H : OmegaInaccessible) :
    ¬ ∃ t, envPreludeQuotSound.HasType 0 [] t (.const vNameFalse []) := by
  let ⟨hfr, hEq, hQ, hMk⟩ := envPrelude_quotSound_prereqs
  have hB : WFStd3B (fun _ => True) VBudget.top envPreludeQuotSound :=
    .decl (wfStd3StdHooks_to_wfStd3B_top nv_prelude_wfStd3StdHooks).2
      (.axQuotSound hfr hEq hQ hMk (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ =>
        trivial))
  rintro ⟨t, ht⟩
  exact wfStd3B_consistent H hB envPreludeQuotSound_has_false ⟨t, isDefEq_to_isDefEqB_unbounded ht⟩

/-! ## 4. Full-`std3` Concrete Prelude Witness (`Iff` + `Nonempty` + `propext` + `Quot.sound` +
`Classical.choice`) -/

/-- Extends `Cert.envPreludeQuotSound` with canonical `Iff`. -/
@[expose] def envPreludeIff : VEnv :=
  canonIffDecl.addInduct envPreludeQuotSound

/-- Extends `envPreludeIff` with canonical `Nonempty`. -/
@[expose] def envPreludeNonempty : VEnv :=
  canonNonemptyDecl.addInduct envPreludeIff

/-- Extends `envPreludeNonempty` with `propext` (`∀ {a b : Prop}, Iff a b → Eq.{1} Prop a b`). -/
@[expose] def envPreludePropext : VEnv :=
  envPreludeNonempty.addConstRaw vNamePropext ⟨0, vPropextType⟩

/-- Full-`std3` concrete prelude environment extending `Cert.envPrelude` with `Iff`, `Nonempty`,
AND ALL THREE `std3` axioms (`propext`, `Quot.sound`, `Classical.choice`) simultaneously! -/
@[expose] def envPreludeFullStd3 : VEnv :=
  envPreludePropext.addConstRaw vNameClassicalChoice ⟨1, vClassicalChoiceType⟩

private theorem envPreludeQuotSound_const_none_of_root {k : VName} {rk : String}
    (hk : vNameRoot k = some rk.toUTF8.toList)
    (h1 : rk ≠ "Eq") (h2 : rk ≠ "Quot") (h3 : rk ≠ "Nat") (h4 : rk ≠ "Bool")
    (h5 : rk ≠ "Prod") (h6 : rk ≠ "PUnit") (h7 : rk ≠ "False") (h8 : rk ≠ "True")
    (h9 : rk ≠ "id") (h10 : rk ≠ "id_rfl") :
    envPreludeQuotSound.constants k = none := by
  have hneOf : ∀ (nm : VName) (s : String), vNameRoot nm = some s.toUTF8.toList → rk ≠ s → k ≠ nm :=
    fun nm s hnm hne heq => by
      subst heq; rw [hk] at hnm; injection hnm with h
      exact hne (String.toUTF8_toList_inj h)
  have hEqR : ∀ nm ∈ declDeclaredNames (.induct vEqDecl), vNameRoot nm = some "Eq".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>
        by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
  have hNatR : ∀ nm ∈ declDeclaredNames (.induct vNatDecl),
      vNameRoot nm = some "Nat".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> rfl⟩
  have hBoolR : ∀ nm ∈ declDeclaredNames (.induct vBoolDecl),
      vNameRoot nm = some "Bool".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> rfl⟩
  have hProdR : ∀ nm ∈ declDeclaredNames (.induct vProdDecl),
      vNameRoot nm = some "Prod".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>
        by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
  have hPUnitR : ∀ nm ∈ declDeclaredNames (.induct vPUnitDecl),
      vNameRoot nm = some "PUnit".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>
        by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
  have hFalseR : ∀ nm ∈ declDeclaredNames (.induct vFalseDecl),
      vNameRoot nm = some "False".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc => by cases hc⟩
  have hTrueR : ∀ nm ∈ declDeclaredNames (.induct vTrueDecl),
      vNameRoot nm = some "True".toUTF8.toList :=
    ind_decl_roots fun it hit => by
      simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun c hc =>
        by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩
  have hEqNone : envEq.constants k = none := addInduct_const_none_of_root rfl hk hEqR h1
  have hqNone : envQuot.constants k = none := by
    simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw,
      hneOf vNameQuotInd "Quot" rfl h2, hneOf vNameQuotLift "Quot" rfl h2,
      hneOf vNameQuotMk "Quot" rfl h2, hneOf vNameQuot "Quot" rfl h2, hEqNone]
  have htrue : envTrue.constants k = none :=
    addInduct_const_none_of_root
      (addInduct_const_none_of_root
        (addInduct_const_none_of_root
          (addInduct_const_none_of_root
            (addInduct_const_none_of_root
              (addInduct_const_none_of_root hqNone hk hNatR h3)
              hk hBoolR h4)
            hk hProdR h5)
          hk hPUnitR h6)
        hk hFalseR h7)
      hk hTrueR h8
  simp [envPreludeQuotSound, envPrelude, envId, VEnv.addDefEq, VEnv.addConstRaw,
    hneOf vNameQuotSound "Quot" rfl h2, hneOf vNameIdRfl "id_rfl" rfl h10,
    hneOf vNameId "id" rfl h9, htrue]

private theorem canonIffDecl_roots :
    ∀ nm ∈ declDeclaredNames (.induct canonIffDecl), vNameRoot nm = some "Iff".toUTF8.toList :=
  ind_decl_roots fun it hit => by
    simp only [canonIffDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun c hc =>
      by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩

private theorem canonNonemptyDecl_roots :
    ∀ nm ∈ declDeclaredNames (.induct canonNonemptyDecl),
      vNameRoot nm = some "Nonempty".toUTF8.toList :=
  ind_decl_roots fun it hit => by
    simp only [canonNonemptyDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun c hc =>
      by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩

/-- `canonIffDecl` is well-formed over `Cert.envPreludeQuotSound`. -/
theorem canonIffDecl_wf : canonIffDecl.WF envPreludeQuotSound := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := ?_
    , params_wf := .cons (VEnv.HasType.sort (l := .zero) trivial)
        (.cons (VEnv.HasType.sort (l := .zero) trivial) .nil)
    , indices_wf := fun it hit => by
        simp only [canonIffDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inr (fun i _ => Or.inl (fun _ => by
        cases i with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ _ => rfl)), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by
        have h2 := h.2; simp [canonIffDecl] at h2)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, canonIffDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "Iff" "Iff" "intro",
      VName.mkStr1_ne_mkStr2 "Iff" "Iff" "rec"⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro nm hnm
    exact envPreludeQuotSound_const_none_of_root (canonIffDecl_roots nm hnm)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro it hit c hc
    simp only [canonIffDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hf0 : (canonIffDecl.addIndTypes envPreludeQuotSound).HasType 0 [.sort .zero, .sort .zero]
        (.forallE (.bvar 1) (.bvar 1)) (.sort .zero) :=
      .defeq (.sortDF (l1 := .imax .zero .zero) (l2 := .zero) ⟨trivial, trivial⟩ trivial
          (fun _ => rfl))
        (.forallEDF (VEnv.HasType.bvar (.succ .zero)) (VEnv.HasType.bvar (.succ .zero)))
    have hf1 : (canonIffDecl.addIndTypes envPreludeQuotSound).HasType 0
        [.forallE (.bvar 1) (.bvar 1), .sort .zero, .sort .zero]
        (.forallE (.bvar 1) (.bvar 3)) (.sort .zero) :=
      .defeq (.sortDF (l1 := .imax .zero .zero) (l2 := .zero) ⟨trivial, trivial⟩ trivial
          (fun _ => rfl))
        (.forallEDF (VEnv.HasType.bvar (.succ .zero))
          (VEnv.HasType.bvar (.succ (.succ (.succ .zero)))))
    exact ⟨.cons trivial (Or.inr fun _ => rfl) hf0 (Or.inl rfl)
      (.cons trivial (Or.inr fun _ => rfl) hf1 (Or.inl rfl) .nil),
      (fun _ h => nomatch h), .nil⟩

/-- `canonNonemptyDecl` is well-formed over `envPreludeIff`. -/
theorem canonNonemptyDecl_wf : canonNonemptyDecl.WF envPreludeIff := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := ?_
    , params_wf := .cons (VEnv.HasType.sort (l := .param 0) Nat.zero_lt_one) .nil
    , indices_wf := fun it hit => by
        simp only [canonNonemptyDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil
    , ctors_wf := ?_
    , largeElim_iff := ⟨(fun h => by cases h), (fun h => by
        rcases h with hnz | hall
        · exact False.elim (Nat.lt_irrefl 0 (hnz (fun _ => 0)))
        · rcases hall 0 (by decide) with hz | hmem
          · have h1 := hz (fun _ => 1)
            simp [VLevel.eval] at h1
          · cases hmem)⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by
        have h2 := h.2; simp [canonNonemptyDecl] at h2)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, canonNonemptyDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "Nonempty" "Nonempty" "intro",
      VName.mkStr1_ne_mkStr2 "Nonempty" "Nonempty" "rec"⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro nm hnm
    have h0 := envPreludeQuotSound_const_none_of_root (canonNonemptyDecl_roots nm hnm)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact addInduct_const_none_of_root h0 (canonNonemptyDecl_roots nm hnm)
      canonIffDecl_roots (by decide)
  · intro it hit c hc
    simp only [canonNonemptyDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    exact ⟨.cons Nat.zero_lt_one (Or.inr fun _ => rfl) (VEnv.HasType.bvar .zero) (Or.inl rfl) .nil,
      (fun _ h => nomatch h), .nil⟩

private theorem envPreludeFullStd3_prereqs :
    envPreludeNonempty.constants vNamePropext = none ∧
    envPreludeNonempty.constants vNameEq = some ⟨1, vEqType⟩ ∧
    envPreludeNonempty.constants vNameIff = some ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero)
      (.sort .zero))⟩ ∧
    envPreludePropext.constants vNameClassicalChoice = none ∧
    envPreludePropext.constants vNameNonempty = some ⟨1, .forallE (.sort (.param 0))
      (.sort .zero)⟩ := by
  have hQLe : envEq.LE envPreludeQuotSound :=
    VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
      (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
                (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                  (VEnv.le_trans nv_id_addDecl.le
                    (VEnv.le_trans nv_id_rfl_addDecl.le
                      (VEnv.le_addConstRaw envPrelude_quotSound_prereqs.1)))))))))
  have hIffLe : envPreludeQuotSound.LE envPreludeIff := VInductDecl.le_addInduct canonIffDecl_wf
  have hNeLe : envPreludeIff.LE envPreludeNonempty := VInductDecl.le_addInduct canonNonemptyDecl_wf
  have hPropFr : envPreludeNonempty.constants vNamePropext = none :=
    addInduct_const_none_of_root
      (addInduct_const_none_of_root
        (envPreludeQuotSound_const_none_of_root (k := vNamePropext) (rk := "propext") rfl
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        rfl canonIffDecl_roots (by decide))
      rfl canonNonemptyDecl_roots (by decide)
  have hChFr0 : envPreludeNonempty.constants vNameClassicalChoice = none :=
    addInduct_const_none_of_root
      (addInduct_const_none_of_root
        (envPreludeQuotSound_const_none_of_root (k := vNameClassicalChoice) (rk := "Classical") rfl
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        rfl canonIffDecl_roots (by decide))
      rfl canonNonemptyDecl_roots (by decide)
  have hChFr : envPreludePropext.constants vNameClassicalChoice = none := by
    have hne : vNameClassicalChoice ≠ vNamePropext :=
      VName.mkStr2_ne_mkStr1 "Classical" "choice" "propext"
    simp [envPreludePropext, VEnv.addConstRaw, hne, hChFr0]
  have hIffC : envPreludeIff.constants vNameIff =
      some ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))⟩ := by
    have h0 := (addInduct_const_lookup canonIffDecl_wf).1 0 (by simp [canonIffDecl])
    simpa [envPreludeIff, canonIffDecl, VInductDecl.indTypeExpr, VExpr.foralls] using h0
  have hNeC : envPreludeNonempty.constants vNameNonempty =
      some ⟨1, .forallE (.sort (.param 0)) (.sort .zero)⟩ := by
    have h0 := (addInduct_const_lookup canonNonemptyDecl_wf).1 0 (by simp [canonNonemptyDecl])
    simpa [envPreludeNonempty, canonNonemptyDecl, VInductDecl.indTypeExpr, VExpr.foralls] using h0
  exact ⟨hPropFr, (VEnv.le_trans hQLe (VEnv.le_trans hIffLe hNeLe)).1 _ _ nv_quot_precond.1,
    hNeLe.1 _ _ hIffC, hChFr, (VEnv.le_addConstRaw hPropFr).1 _ _ hNeC⟩

/-- Genuine `VEnv.WFStd3` proof for `envPreludeFullStd3`, simultaneously inhabiting ALL THREE
`std3` axioms (`propext` at true Lean 4 `Eq.{1} Prop a b`, `Quot.sound`, and `Classical.choice`)! -/
theorem nv_prelude_fullStd3_wfStd3 : envPreludeFullStd3.WFStd3 := by
  obtain ⟨hPropFr, hEqC, hIffC, hChFr, hNeC⟩ := envPreludeFullStd3_prereqs
  have hIffWf : envPreludeIff.WFStd3 :=
    .decl (d := .induct canonIffDecl) nv_quot_sound_wfStd3 trivial (.induct canonIffDecl_wf)
  have hNeWf : envPreludeNonempty.WFStd3 :=
    .decl (d := .induct canonNonemptyDecl) hIffWf trivial (.induct canonNonemptyDecl_wf)
  -- Typecheck `vPropextType : Prop` (`∀ a b : Prop, Iff a b → Eq.{1} Prop a b`)!
  have hPropTy : envPreludeNonempty.HasType 0 [] vPropextType (.sort .zero) := by
    let Γ2 : List VExpr := [.sort .zero, .sort .zero]
    let Γ3 : List VExpr := [VExpr.apps (.const vNameIff []) [.bvar 1, .bvar 0],
      .sort .zero, .sort .zero]
    have hIffTy : envPreludeNonempty.HasType 0 Γ2 (VExpr.apps (.const vNameIff [])
        [.bvar 1, .bvar 0]) (.sort .zero) := by
      have h0 : envPreludeNonempty.HasType 0 Γ2 (.const vNameIff [])
          (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) :=
        VEnv.HasType.const hIffC rfl (fun _ h => nomatch h)
      exact .appDF (.appDF h0 (VEnv.HasType.bvar (.succ .zero))) (VEnv.HasType.bvar .zero)
    have hEqTy : envPreludeNonempty.HasType 0 Γ3
        (VExpr.apps (.const vNameEq [.succ .zero]) [.sort .zero, .bvar 2, .bvar 1])
        (.sort .zero) := by
      have h0 : envPreludeNonempty.HasType 0 Γ3 (.const vNameEq [.succ .zero])
          (vEqType.instL [.succ .zero]) :=
        VEnv.HasType.const hEqC rfl (fun l hl => by
          simp only [List.mem_singleton] at hl; subst hl; trivial)
      have h1 : envPreludeNonempty.HasType 0 Γ3
          (.app (.const vNameEq [.succ .zero]) (.sort .zero))
          (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) :=
        .appDF h0 (VEnv.HasType.sort (l := .zero) trivial)
      exact .appDF (.appDF h1 (VEnv.HasType.bvar (.succ (.succ .zero))))
        (VEnv.HasType.bvar (.succ .zero))
    have hAll := VEnv.IsDefEq.forallEDF (VEnv.HasType.sort (l := .zero) trivial)
      (.forallEDF (VEnv.HasType.sort (l := .zero) trivial) (.forallEDF hIffTy hEqTy))
    exact .defeq (.sortDF (l1 := .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero .zero)))
      (l2 := .zero) ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ trivial (fun _ => rfl)) hAll
  have hPropWf : envPreludePropext.WFStd3 :=
    .decl (d := .ax vNamePropext 0 vPropextType) hNeWf (Or.inl ⟨rfl, rfl, rfl⟩)
      (.ax hPropFr hPropTy vPropextType_wf)
  -- Typecheck `vClassicalChoiceType` (`∀ α : Sort u, Nonempty.{u} α → α`)!
  have hChTy : envPreludePropext.HasType 1 [] vClassicalChoiceType
      (.sort (.imax (.succ (.param 0)) (.imax .zero (.param 0)))) := by
    let Γ1 : List VExpr := [.sort (.param 0)]
    have hNeApp : envPreludePropext.HasType 1 Γ1
        (.app (.const vNameNonempty [.param 0]) (.bvar 0)) (.sort .zero) := by
      have h0 : envPreludePropext.HasType 1 Γ1 (.const vNameNonempty [.param 0])
          (.forallE (.sort (.param 0)) (.sort .zero)) :=
        VEnv.HasType.const hNeC rfl (fun l hl => by
          simp only [List.mem_singleton] at hl; subst hl; exact Nat.zero_lt_one)
      exact .appDF h0 (VEnv.HasType.bvar .zero)
    exact .forallEDF (VEnv.HasType.sort (l := .param 0) Nat.zero_lt_one)
      (.forallEDF hNeApp (VEnv.HasType.bvar (.succ .zero)))
  exact .decl (d := .ax vNameClassicalChoice 1 vClassicalChoiceType) hPropWf
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (.ax hChFr hChTy vClassicalChoiceType_wf)

/-- Concrete bounded budget for `envPreludeFullStd3` (`Sort 0 .. Sort 8`, polymorphic decls
accepted at all `u ≤ 6`). -/
@[expose] def budPreludeIff8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budPreludeQuotSound8 canonIffDecl (fun _ => True)

@[expose] def budPreludeNonempty8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budPreludeIff8 canonNonemptyDecl okLe6

@[expose] def budPreludePropext8 : VBudget :=
  { okConst := fun c us => if c = vNamePropext then True else budPreludeNonempty8.okConst c us
  , okDefEq := budPreludeNonempty8.okDefEq }

@[expose] def budPreludeFullStd3_8 : VBudget :=
  { okConst := fun c us =>
      if c = vNameClassicalChoice then okLe6 us else budPreludePropext8.okConst c us
  , okDefEq := budPreludePropext8.okDefEq }

private theorem respectsStdHooks_canonIff : RespectsStdHooks (.induct canonIffDecl) := by
  have hne : ∀ s, s ≠ "Iff" → ∀ nm ∈ declDeclaredNames (.induct canonIffDecl),
      vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
    rw [canonIffDecl_roots nm hnm] at h1; injection h1 with heq
    exact hs (String.toUTF8_toList_inj heq).symm
  exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
    fun _ => rfl,
    fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩

private theorem respectsStdHooks_canonNonempty : RespectsStdHooks (.induct canonNonemptyDecl) := by
  have hne : ∀ s, s ≠ "Nonempty" → ∀ nm ∈ declDeclaredNames (.induct canonNonemptyDecl),
      vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
    rw [canonNonemptyDecl_roots nm hnm] at h1; injection h1 with heq
    exact hs (String.toUTF8_toList_inj heq).symm
  exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
    fun _ => rfl,
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩

/-- `False` remains declared with type `Prop` in `envPreludeFullStd3`. -/
theorem envPreludeFullStd3_has_false :
    envPreludeFullStd3.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  obtain ⟨hPropFr, _, _, hChFr, _⟩ := envPreludeFullStd3_prereqs
  have hle : envPreludeQuotSound.LE envPreludeFullStd3 :=
    VEnv.le_trans (VInductDecl.le_addInduct canonIffDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct canonNonemptyDecl_wf)
        (VEnv.le_trans (VEnv.le_addConstRaw hPropFr) (VEnv.le_addConstRaw hChFr)))
  exact hle.1 _ _ envPreludeQuotSound_has_false

/-- Concrete proof that `envPreludeFullStd3` satisfies bounded
`WFStd3B (fun k => k ≤ 8) budPreludeFullStd3_8`! -/
theorem nv_prelude_fullStd3_wfStd3B8 :
    WFStd3B (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 := by
  obtain ⟨hPropFr, hEqC, hIffC, hChFr, hNeC⟩ := envPreludeFullStd3_prereqs
  have hIffWFB : InductWFB (fun k => k ≤ 8) budPreludeQuotSound8 envPreludeQuotSound
      canonIffDecl (fun _ => True) := by
    refine ⟨canonIffDecl_wf, fun us hlen _ => ?_⟩
    have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    refine ⟨by simp [canonIffDecl, VLevel.eval],
      .cons (by simp [VLevel.eval]) (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
        (.cons (by simp [VLevel.eval])
          (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])) .nil),
      fun it hit => by
        simp only [canonIffDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil,
      fun it hit c hc => ?_⟩
    simp only [canonIffDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hf0 : HasTypeB (fun k => k ≤ 8)
        (addIndTypesBudget budPreludeQuotSound8 canonIffDecl (fun _ => True))
        (canonIffDecl.addIndTypes envPreludeQuotSound) 0 (fun _ => 0) [.sort .zero, .sort .zero]
        (.forallE (.bvar 1) (.bvar 1)) (.sort .zero) :=
      .defeq (by simp [VLevel.eval])
        (.sortDF (l1 := .imax .zero .zero) (l2 := .zero) ⟨trivial, trivial⟩ trivial (fun _ => rfl)
          (by simp [VLevel.eval]))
        (.forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval])
          (.bvar (.succ .zero)) (.bvar (.succ .zero)))
    have hf1 : HasTypeB (fun k => k ≤ 8)
        (addIndTypesBudget budPreludeQuotSound8 canonIffDecl (fun _ => True))
        (canonIffDecl.addIndTypes envPreludeQuotSound) 0 (fun _ => 0)
        [.forallE (.bvar 1) (.bvar 1), .sort .zero, .sort .zero]
        (.forallE (.bvar 1) (.bvar 3)) (.sort .zero) :=
      .defeq (by simp [VLevel.eval])
        (.sortDF (l1 := .imax .zero .zero) (l2 := .zero) ⟨trivial, trivial⟩ trivial (fun _ => rfl)
          (by simp [VLevel.eval]))
        (.forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval])
          (.bvar (.succ .zero)) (.bvar (.succ (.succ (.succ .zero)))))
    exact ⟨.cons trivial (Or.inr fun _ => rfl) (by simp [VLevel.eval]) hf0 (Or.inl rfl)
      (.cons trivial (Or.inr fun _ => rfl) (by simp [VLevel.eval]) hf1 (Or.inl rfl) .nil), .nil⟩
  have hNeWFB : InductWFB (fun k => k ≤ 8) budPreludeIff8 envPreludeIff
      canonNonemptyDecl okLe6 := by
    refine ⟨canonNonemptyDecl_wf, fun us hlen hok => ?_⟩
    match us, hlen with
    | [u], _ =>
      have hu : u ≤ 6 := hok u List.mem_cons_self
      refine ⟨by simp [canonNonemptyDecl, VLevel.eval],
        .cons (by simp [VLevel.eval]; omega)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]; omega))
          .nil,
        fun it hit => by
          simp only [canonNonemptyDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
          subst hit; exact .nil,
        fun it hit c hc => ?_⟩
      simp only [canonNonemptyDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ⟨.cons Nat.zero_lt_one (Or.inr fun _ => rfl) (by simp [VLevel.eval]; omega)
        (.bvar .zero) (Or.inl rfl) .nil, .nil⟩
  have hIffB : WFStd3B (fun k => k ≤ 8) budPreludeIff8 envPreludeIff :=
    .decl nv_prelude_quotSound_wfStd3B8 (.induct hIffWFB respectsStdHooks_canonIff)
  have hNeB : WFStd3B (fun k => k ≤ 8) budPreludeNonempty8 envPreludeNonempty :=
    .decl hIffB (.induct hNeWFB respectsStdHooks_canonNonempty)
  have hPropB : WFStd3B (fun k => k ≤ 8) budPreludePropext8 envPreludePropext :=
    .decl hNeB (.axPropext hPropFr (by rw [hEqC]; simp) (by rw [hIffC]; simp)
      (fun _ _ hne hok => by simp [budPreludePropext8, hne] at hok; exact hok)
      (fun _ _ hok => hok))
  exact .decl hPropB (.axClassicalChoice hChFr (by rw [hNeC]; simp)
    (fun _ _ hne hok => by simp [budPreludeFullStd3_8, hne] at hok; exact hok)
    (fun _ _ hok => hok)
    (fun u hok => by simp [budPreludeFullStd3_8, okLe6] at hok; omega))

/-- **Unconditional `<= std3` Full-`std3` Prelude Consistency (`Sort 0 .. Sort 8`, `0`
hypotheses)**: even with `Iff`, `Nonempty`, AND ALL THREE `std3` axioms (`propext` at
`Eq.{1} Prop`, `Quot.sound`, and `Classical.choice`) simultaneously present, no closed
bounded-universe derivation can inhabit `False`! -/
theorem nv_prelude_fullStd3_consistent_bounded :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0 (fun _ => 0) [] t
      (.const vNameFalse []) :=
  venv_wfStd3_consistent_bounded nv_prelude_fullStd3_wfStd3B8 envPreludeFullStd3_has_false

/-- **Unbounded Full-`std3` Prelude Consistency (`<= std3`, parametric over `OmegaInaccessible`)**:
with `Iff`, `Nonempty`, AND ALL THREE `std3` axioms (`propext`, `Quot.sound`, `Classical.choice`),
no closed term can inhabit `False` in `envPreludeFullStd3`! -/
theorem nv_prelude_fullStd3_consistent_unbounded (H : OmegaInaccessible) :
    ¬ ∃ t, envPreludeFullStd3.HasType 0 [] t (.const vNameFalse []) := by
  let ⟨hfrQ, hEqQ, hQQ, hMkQ⟩ := envPrelude_quotSound_prereqs
  obtain ⟨hPropFr, hEqC, hIffC, hChFr, hNeC⟩ := envPreludeFullStd3_prereqs
  have hQTop : WFStd3B (fun _ => True) VBudget.top envPreludeQuotSound :=
    .decl (wfStd3StdHooks_to_wfStd3B_top nv_prelude_wfStd3StdHooks).2
      (.axQuotSound hfrQ hEqQ hQQ hMkQ (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ => trivial))
  have hIffTop : WFStd3B (fun _ => True) VBudget.top envPreludeIff := by
    rw [← addInductBudget_top canonIffDecl]
    exact .decl hQTop (.induct (vInductDecl_wf_to_wfb_top canonIffDecl_wf)
      respectsStdHooks_canonIff)
  have hNeTop : WFStd3B (fun _ => True) VBudget.top envPreludeNonempty := by
    rw [← addInductBudget_top canonNonemptyDecl]
    exact .decl hIffTop (.induct (vInductDecl_wf_to_wfb_top canonNonemptyDecl_wf)
      respectsStdHooks_canonNonempty)
  have hPropTop : WFStd3B (fun _ => True) VBudget.top envPreludePropext :=
    .decl hNeTop (.axPropext hPropFr (by rw [hEqC]; simp) (by rw [hIffC]; simp)
      (fun _ _ _ _ => trivial) (fun _ _ _ => trivial))
  have hFullTop : WFStd3B (fun _ => True) VBudget.top envPreludeFullStd3 :=
    .decl hPropTop (.axClassicalChoice hChFr (by rw [hNeC]; simp)
      (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial))
  rintro ⟨t, ht⟩
  exact wfStd3B_consistent H hFullTop envPreludeFullStd3_has_false
    ⟨t, isDefEq_to_isDefEqB_unbounded ht⟩

#assert_std3 boundedHierarchy8
#assert_std3 venv_wfStd3_consistent_bounded
#assert_std3 venv_wfStd3_consistent_bounded6
#assert_std3 trExpr_wfStd3_consistent_bounded
#assert_std3 venv_wfStd3_consistent_unbounded
#assert_std3 trExpr_wfStd3_consistent_unbounded
#assert_std3 nv_prelude_consistent_bounded
#assert_std3 nv_prelude_consistent_unbounded
#assert_std3 nv_prelude_quotSound_consistent_bounded
#assert_std3 nv_prelude_quotSound_consistent_unbounded
#assert_std3 nv_prelude_fullStd3_wfStd3
#assert_std3 nv_prelude_fullStd3_consistent_bounded
#assert_std3 nv_prelude_fullStd3_consistent_unbounded

end

end LeanQbe.T.Examples.LeanKernel.Spec.Consistency
