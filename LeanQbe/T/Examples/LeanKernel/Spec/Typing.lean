/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl

/-!
# Structural Metatheory for Declarative CIC (`LeanKernel/Spec/Typing`)

Layer 1A structural metatheory proved completely from the 13-rule `VEnv.IsDefEq` judgment
(`0` `sorry`, `0` C0/ISA/`Lean`/`batteries` imports):
- Reflexivity projections (`IsDefEq.refl_l`, `IsDefEq.refl_r`) and ergonomic `HasType` builders,
- Environment extension monotonicity (`IsDefEq.mono_env`, `HasType.mono_env`,
  `VTelescopeWF.mono_env`),
- Universe scope weakening (`IsDefEq.mono_u`) and universe-level instantiation (`IsDefEq.instL`),
- Context weakening (`CtxLift`, `IsDefEq.liftN`, `IsDefEq.weaken`, `IsDefEq.weakenN`),
- Context conversion (`CtxConv`, `IsDefEq.ctxConv`),
- Substitution lemma (`CtxSubst`, `IsDefEq.subst`, `IsDefEq.subst0`),
- General unit-like type equality (`VEnv.IsUnitLike`, `VEnv.IsUnitLike.isDefEq`) covering
  propositions, unit-like structures, and arbitrary dependent arrows into unit-like types.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Reflexivity Projections & Derived `HasType` Rules -/

theorem VEnv.IsDefEq.refl_l {env : VEnv} {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : env.IsDefEq U Γ e1 e2 A) : env.HasType U Γ e1 A :=
  .trans h (.symm h)

theorem VEnv.IsDefEq.refl_r {env : VEnv} {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : env.IsDefEq U Γ e1 e2 A) : env.HasType U Γ e2 A :=
  .trans (.symm h) h

theorem VEnv.HasType.bvar {env : VEnv} {U : Nat} {Γ : List VExpr} {i : Nat} {A : VExpr}
    (hl : VLookup Γ i A) : env.HasType U Γ (.bvar i) A :=
  VEnv.IsDefEq.bvar hl

theorem VEnv.HasType.sort {env : VEnv} {U : Nat} {Γ : List VExpr} {l : VLevel}
    (hw : l.WF U) : env.HasType U Γ (.sort l) (.sort (.succ l)) :=
  .sortDF hw hw (VLevel.equiv_refl l)

theorem VEnv.HasType.const {env : VEnv} {U : Nat} {Γ : List VExpr}
    {c : VName} {ci : VConstant} {ls : List VLevel}
    (hc : env.constants c = some ci) (hlen : ls.length = ci.uvars)
    (hwf : ∀ l ∈ ls, l.WF U) :
    env.HasType U Γ (.const c ls) (ci.type.instL ls) :=
  .constDF hc hlen hlen hwf hwf (VLevel.listEquiv_refl ls)

theorem VEnv.HasType.app {env : VEnv} {U : Nat} {Γ : List VExpr} {f a A B : VExpr}
    (hf : env.HasType U Γ f (.forallE A B)) (ha : env.HasType U Γ a A) :
    env.HasType U Γ (.app f a) (B.inst a 0) :=
  .appDF hf ha

theorem VEnv.HasType.lam {env : VEnv} {U : Nat} {Γ : List VExpr} {A b B : VExpr} {u : VLevel}
    (hA : env.HasType U Γ A (.sort u)) (hb : env.HasType U (A :: Γ) b B) :
    env.HasType U Γ (.lam A b) (.forallE A B) :=
  .lamDF hA hb

theorem VEnv.HasType.forallE {env : VEnv} {U : Nat} {Γ : List VExpr} {A B : VExpr}
    {u v : VLevel}
    (hA : env.HasType U Γ A (.sort u)) (hB : env.HasType U (A :: Γ) B (.sort v)) :
    env.HasType U Γ (.forallE A B) (.sort (.imax u v)) :=
  .forallEDF hA hB

theorem VEnv.HasType.defeq {env : VEnv} {U : Nat} {Γ : List VExpr} {e A B : VExpr} {u : VLevel}
    (hAB : env.IsDefEq U Γ A B (.sort u)) (he : env.HasType U Γ e A) :
    env.HasType U Γ e B :=
  VEnv.IsDefEq.defeq hAB he

theorem VEnv.HasType.sort_equiv {env : VEnv} {U : Nat} {Γ : List VExpr} {e : VExpr}
    {l1 l2 : VLevel}
    (he : env.HasType U Γ e (.sort l1)) (h1 : l1.WF U) (h2 : l2.WF U) (heq : l1.Equiv l2) :
    env.HasType U Γ e (.sort l2) :=
  .defeq (.sortDF h1 h2 heq) he

/-! ## 2. Environment Extension & Universe Scope Monotonicity -/

theorem VEnv.IsDefEq.mono_env {env env' : VEnv} {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hle : env.LE env') (h : env.IsDefEq U Γ e1 e2 A) : env'.IsDefEq U Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq => exact .sortDF h1 h2 heq
  | constDF hc hl1 hl2 hw1 hw2 heq => exact .constDF (hle.1 _ _ hc) hl1 hl2 hw1 hw2 heq
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeq _ _ ihAB ihe => exact .defeq ihAB ihe
  | beta _ _ _ ihA ihb iha => exact .beta ihA ihb iha
  | eta _ _ ihf ihA => exact .eta ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf => exact .extra (hle.2 _ hdf) hlen hwf

theorem VEnv.HasType.mono_env {env env' : VEnv} {U : Nat} {Γ : List VExpr} {e A : VExpr}
    (hle : env.LE env') (h : env.HasType U Γ e A) : env'.HasType U Γ e A :=
  VEnv.IsDefEq.mono_env hle h

theorem VTelescopeWF.mono_env {env env' : VEnv} {U : Nat} {Γ tele : List VExpr}
    (hle : env.LE env') (h : VTelescopeWF env U Γ tele) : VTelescopeWF env' U Γ tele := by
  induction h with
  | nil => exact .nil
  | cons hA _ ih => exact .cons (hA.mono_env hle) ih

theorem VEnv.IsDefEq.mono_u {env : VEnv} {U U' : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hU : U ≤ U') (h : env.IsDefEq U Γ e1 e2 A) : env.IsDefEq U' Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq => exact .sortDF (VLevel.wf_mono hU h1) (VLevel.wf_mono hU h2) heq
  | constDF hc hl1 hl2 hw1 hw2 heq =>
    exact .constDF hc hl1 hl2
      (fun l hl => VLevel.wf_mono hU (hw1 l hl))
      (fun l hl => VLevel.wf_mono hU (hw2 l hl)) heq
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeq _ _ ihAB ihe => exact .defeq ihAB ihe
  | beta _ _ _ ihA ihb iha => exact .beta ihA ihb iha
  | eta _ _ ihf ihA => exact .eta ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf =>
    exact .extra hdf hlen (fun l hl => VLevel.wf_mono hU (hwf l hl))

/-! ## 3. Universe-Level Instantiation (`instL`) -/

theorem VLookup.instL {Γ : List VExpr} {i : Nat} {A : VExpr} (ls : List VLevel)
    (hl : VLookup Γ i A) : VLookup (Γ.map (VExpr.instL ls)) i (A.instL ls) := by
  induction hl with
  | zero =>
    simp only [List.map_cons, VExpr.instL_liftN]
    exact .zero
  | succ _ ih =>
    simp only [List.map_cons, VExpr.instL_liftN]
    exact .succ ih

theorem VEnv.IsDefEq.instL {env : VEnv} {U U' : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    {ls : List VLevel} (hU : ∀ l ∈ ls, l.WF U')
    (h : env.IsDefEq U Γ e1 e2 A) :
    env.IsDefEq U' (Γ.map (VExpr.instL ls)) (e1.instL ls) (e2.instL ls) (A.instL ls) := by
  induction h with
  | bvar hl => exact .bvar (hl.instL ls)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF _ _ heq =>
    exact .sortDF (VLevel.inst_wf _ hU) (VLevel.inst_wf _ hU) (VLevel.equiv_inst heq ls)
  | constDF hc hl1 hl2 _ _ heq =>
    simp only [VExpr.instL, VExpr.instL_instL]
    apply VEnv.IsDefEq.constDF hc
    · simp [hl1]
    · simp [hl2]
    · intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨u, _, rfl⟩ := hl
      exact VLevel.inst_wf u hU
    · intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨u, _, rfl⟩ := hl
      exact VLevel.inst_wf u hU
    · exact VLevel.listEquiv_map_inst ls heq
  | appDF _ _ ihf iha =>
    simp only [VExpr.instL, VExpr.instL_inst]
    exact .appDF ihf iha
  | lamDF _ _ ihA ihb =>
    simp only [VExpr.instL] at ihA ihb ⊢
    exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB =>
    simp only [VExpr.instL, VLevel.inst] at ihA ihB ⊢
    exact .forallEDF ihA ihB
  | defeq _ _ ihAB ihe => exact .defeq ihAB ihe
  | beta _ _ _ ihA ihb iha =>
    simp only [VExpr.instL, VExpr.instL_inst] at ihA ihb iha ⊢
    exact .beta ihA ihb iha
  | eta _ _ ihf ihA =>
    simp only [VExpr.instL, VExpr.instL_liftN] at ihf ihA ⊢
    exact .eta ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    simp only [VExpr.instL, VLevel.inst] at ihp
    exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen _ =>
    simp only [VExpr.instL_instL]
    apply VEnv.IsDefEq.extra hdf
    · simp [hlen]
    · intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨u, _, rfl⟩ := hl
      exact VLevel.inst_wf u hU

/-! ## 4. Weakening (`CtxLift`, `liftN`, `weaken`, `weakenN`) -/

/-- Context weakening relation: `Γ'` inserts `n` entries at de Bruijn cutoff `k` in `Γ`. -/
inductive CtxLift : Nat → Nat → List VExpr → List VExpr → Prop where
  | zero {n : Nat} {Γ Δ : List VExpr} :
      Δ.length = n → CtxLift 0 n Γ (Δ ++ Γ)
  | succ {k n : Nat} {Γ Γ' : List VExpr} {A : VExpr} :
      CtxLift k n Γ Γ' → CtxLift (k + 1) n (A :: Γ) (A.liftN n k :: Γ')

theorem CtxLift.lookup {k n i : Nat} {Γ Γ' : List VExpr} {T : VExpr}
    (hl : CtxLift k n Γ Γ') (hv : VLookup Γ i T) :
    VLookup Γ' (if k ≤ i then i + n else i) (T.liftN n k) := by
  induction hl generalizing i T with
  | zero hlen =>
    subst hlen
    simp only [Nat.zero_le, ↓reduceIte]
    rename_i Γ Δ
    induction Δ generalizing i T with
    | nil =>
      simp only [List.length_nil, List.nil_append, Nat.add_zero, VExpr.liftN_zero]
      exact hv
    | cons D Ds ih =>
      simp only [List.length_cons, List.cons_append]
      have hrec := ih hv
      have hlift : T.liftN (Ds.length + 1) 0 = (T.liftN Ds.length 0).liftN 1 0 :=
        (VExpr.liftN_liftN_same T Ds.length 1 0).symm
      rw [← Nat.add_assoc, hlift]
      exact .succ hrec
  | @succ k' n' _ _ A _ ih =>
    cases hv with
    | zero =>
      have h0 : ¬ (k' + 1 ≤ 0) := Nat.not_succ_le_zero k'
      simp only [h0, ↓reduceIte]
      have hcomm := VExpr.liftN_liftN_comm A 1 n' 0 k' (Nat.zero_le k')
      rw [hcomm]
      exact .zero
    | @succ _ _ B j hv' =>
      have hrec := ih hv'
      have hcomm := VExpr.liftN_liftN_comm B 1 n' 0 k' (Nat.zero_le k')
      rw [hcomm]
      by_cases hkj : k' ≤ j
      · have hs : k' + 1 ≤ j + 1 := Nat.succ_le_succ hkj
        simp only [hkj, ↓reduceIte] at hrec
        simp only [hs, ↓reduceIte]
        have hadd : j + 1 + n' = (j + n') + 1 := by omega
        rw [hadd]
        exact .succ hrec
      · have hs : ¬ (k' + 1 ≤ j + 1) := by omega
        simp only [hkj, ↓reduceIte] at hrec
        simp only [hs, ↓reduceIte]
        exact .succ hrec

theorem VEnv.IsDefEq.liftN {env : VEnv} {U k n : Nat} {Γ Γ' : List VExpr} {e1 e2 A : VExpr}
    (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : env.IsDefEq U Γ e1 e2 A) :
    env.IsDefEq U Γ' (e1.liftN n k) (e2.liftN n k) (A.liftN n k) := by
  induction h generalizing k Γ' with
  | bvar hv =>
    simp only [VExpr.liftN]
    have hlu := hl.lookup hv
    split
    · next hki =>
      simp only [hki, ↓reduceIte] at hlu
      exact .bvar hlu
    · next hki =>
      simp only [hki, ↓reduceIte] at hlu
      exact .bvar hlu
  | symm _ ih => exact .symm (ih hl)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hl) (ih2 hl)
  | sortDF h1 h2 heq => exact .sortDF h1 h2 heq
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq =>
    have hcl0 : (ci.type.instL ls1).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 c ci hc).2)
    simp only [VExpr.liftN, VExpr.liftN_closed hcl0]
    exact .constDF hc hl1 hl2 hw1 hw2 heq
  | appDF _ _ ihf iha =>
    simp only [VExpr.liftN]
    rw [VExpr.liftN_inst_le _ _ n 0 k (Nat.zero_le k), Nat.sub_zero]
    exact .appDF (ihf hl) (iha hl)
  | lamDF _ _ ihA ihb =>
    simp only [VExpr.liftN]
    exact .lamDF (ihA hl) (ihb (.succ hl))
  | forallEDF _ _ ihA ihB =>
    simp only [VExpr.liftN]
    exact .forallEDF (ihA hl) (ihB (.succ hl))
  | defeq _ _ ihAB ihe => exact .defeq (ihAB hl) (ihe hl)
  | beta _ _ _ ihA ihb iha =>
    simp only [VExpr.liftN]
    rw [VExpr.liftN_inst_le _ _ n 0 k (Nat.zero_le k),
      VExpr.liftN_inst_le _ _ n 0 k (Nat.zero_le k), Nat.sub_zero]
    exact .beta (ihA hl) (ihb (.succ hl)) (iha hl)
  | @eta Γ0 f A0 B0 u _ _ ihf ihA =>
    simp only [VExpr.liftN]
    have h0 : ¬ (k + 1 ≤ 0) := Nat.not_succ_le_zero k
    simp only [h0, ↓reduceIte]
    have hcomm := VExpr.liftN_liftN_comm f 1 n 0 k (Nat.zero_le k)
    rw [hcomm]
    exact .eta (ihf hl) (ihA hl)
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel (ihp hl) (ih1 hl) (ih2 hl)
  | @extra _ df ls hdf hlen hwf =>
    have hclD := hcl.2 df hdf
    have hlC : (df.lhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.1.2)
    have hrC : (df.rhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.1.2)
    have htC : (df.type.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.2.2)
    rw [VExpr.liftN_closed hlC, VExpr.liftN_closed hrC, VExpr.liftN_closed htC]
    exact .extra hdf hlen hwf

theorem VEnv.IsDefEq.weaken {env : VEnv} {U : Nat} {Γ : List VExpr} {B e1 e2 A : VExpr}
    (hcl : env.Closed) (h : env.IsDefEq U Γ e1 e2 A) :
    env.IsDefEq U (B :: Γ) (e1.liftN 1 0) (e2.liftN 1 0) (A.liftN 1 0) :=
  h.liftN hcl (CtxLift.zero (Δ := [B]) rfl)

theorem VEnv.IsDefEq.weakenN {env : VEnv} {U : Nat} {Γ Δ : List VExpr} {e1 e2 A : VExpr}
    (hcl : env.Closed) (h : env.IsDefEq U Γ e1 e2 A) :
    env.IsDefEq U (Δ ++ Γ) (e1.liftN Δ.length 0) (e2.liftN Δ.length 0) (A.liftN Δ.length 0) :=
  h.liftN hcl (CtxLift.zero rfl)

/-! ## 5. Context Conversion (`CtxConv`, `ctxConv`) -/

/-- Pointwise definitional equality of local contexts (with each conversion typed in `Γ'`). -/
inductive CtxConv (env : VEnv) (U : Nat) : List VExpr → List VExpr → Prop where
  | nil : CtxConv env U [] []
  | cons {Γ Γ' : List VExpr} {A A' : VExpr} {u : VLevel} :
      CtxConv env U Γ Γ' →
      env.IsDefEq U Γ' A A' (.sort u) →
      CtxConv env U (A :: Γ) (A' :: Γ')

theorem VEnv.IsDefEq.ctxConv {env : VEnv} {U : Nat} {Γ Γ' : List VExpr} {e1 e2 A : VExpr}
    (hcl : env.Closed) (hc : CtxConv env U Γ Γ')
    (h : env.IsDefEq U Γ e1 e2 A) : env.IsDefEq U Γ' e1 e2 A := by
  induction h generalizing Γ' with
  | bvar hv =>
    induction hv generalizing Γ' with
    | zero =>
      cases hc with
      | @cons _ _ _ A' _ _ hAA' =>
        have hw := VEnv.IsDefEq.weaken (B := A') hcl hAA'
        exact .defeq (.symm hw) (.bvar .zero)
    | succ hv' ih =>
      cases hc with
      | @cons _ _ _ A' _ hcRest _ =>
        have hrec := ih hcRest
        have hw := VEnv.IsDefEq.weaken (B := A') hcl hrec
        simpa [VExpr.liftN] using hw
  | symm _ ih => exact .symm (ih hc)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hc) (ih2 hc)
  | sortDF h1 h2 heq => exact .sortDF h1 h2 heq
  | constDF hcs hl1 hl2 hw1 hw2 heq => exact .constDF hcs hl1 hl2 hw1 hw2 heq
  | appDF _ _ ihf iha => exact .appDF (ihf hc) (iha hc)
  | lamDF _ _ ihA ihb =>
    have hA' := ihA hc
    exact .lamDF hA' (ihb (.cons hc hA'.refl_l))
  | forallEDF _ _ ihA ihB =>
    have hA' := ihA hc
    exact .forallEDF hA' (ihB (.cons hc hA'.refl_l))
  | defeq _ _ ihAB ihe => exact .defeq (ihAB hc) (ihe hc)
  | beta _ _ _ ihA ihb iha =>
    have hA' := ihA hc
    exact .beta hA' (ihb (.cons hc hA')) (iha hc)
  | eta _ _ ihf ihA => exact .eta (ihf hc) (ihA hc)
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel (ihp hc) (ih1 hc) (ih2 hc)
  | extra hdf hlen hwf => exact .extra hdf hlen hwf

/-- Build `CtxConv` from a conversion typed in the source context `Γ`. -/
theorem CtxConv.cons_left {env : VEnv} {U : Nat} {Γ Γ' : List VExpr} {A A' : VExpr} {u : VLevel}
    (hcl : env.Closed) (hc : CtxConv env U Γ Γ') (hAA' : env.IsDefEq U Γ A A' (.sort u)) :
    CtxConv env U (A :: Γ) (A' :: Γ') :=
  .cons hc (hAA'.ctxConv hcl hc)

/-! ## 6. Substitution Lemma (`CtxSubst`, `subst`, `subst0`) -/

/-- Context substitution relation: `Γ'` substitutes `e0 : A0` at de Bruijn index `k` in `Γ`. -/
inductive CtxSubst (env : VEnv) (U : Nat) (e0 A0 : VExpr) :
    Nat → List VExpr → List VExpr → Prop where
  | zero {Γ : List VExpr} :
      env.HasType U Γ e0 A0 →
      CtxSubst env U e0 A0 0 (A0 :: Γ) Γ
  | succ {k : Nat} {Γ Γ' : List VExpr} {A : VExpr} :
      CtxSubst env U e0 A0 k Γ Γ' →
      CtxSubst env U e0 A0 (k + 1) (A :: Γ) (A.inst e0 k :: Γ')

private theorem subst_bvar {env : VEnv} {U k i : Nat} {e0 A0 T : VExpr} {Γ Γ' : List VExpr}
    (hcl : env.Closed) (hs : CtxSubst env U e0 A0 k Γ Γ') (hv : VLookup Γ i T) :
    env.HasType U Γ' ((VExpr.bvar i).inst e0 k) (T.inst e0 k) := by
  induction hs generalizing i T with
  | zero he0 =>
    cases hv with
    | zero =>
      simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero, VExpr.inst_liftN]
      exact he0
    | @succ _ _ _ i hv' =>
      have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
      simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, hne, Nat.add_sub_cancel, VExpr.inst_liftN]
      exact VEnv.IsDefEq.bvar hv'
  | @succ k' _ _ A _ ih =>
    cases hv with
    | zero =>
      simp only [VExpr.inst, Nat.zero_lt_succ, ↓reduceIte]
      have hcomm := VExpr.liftN_inst_ge A e0 1 0 k' (Nat.zero_le k')
      rw [← hcomm]
      exact VEnv.IsDefEq.bvar .zero
    | @succ _ _ B j hv' =>
      have hrec := ih hv'
      have hw := VEnv.IsDefEq.weaken (B := A.inst e0 k') hcl hrec
      have h1 := VExpr.liftN_inst_ge (.bvar j) e0 1 0 k' (Nat.zero_le k')
      have h2 := VExpr.liftN_inst_ge B e0 1 0 k' (Nat.zero_le k')
      rw [h1, h2] at hw
      simp only [VExpr.liftN, Nat.zero_le, ↓reduceIte] at hw
      exact hw

theorem VEnv.IsDefEq.subst {env : VEnv} {U k : Nat} {e0 A0 e1 e2 A : VExpr} {Γ Γ' : List VExpr}
    (hcl : env.Closed) (hs : CtxSubst env U e0 A0 k Γ Γ')
    (h : env.IsDefEq U Γ e1 e2 A) :
    env.IsDefEq U Γ' (e1.inst e0 k) (e2.inst e0 k) (A.inst e0 k) := by
  induction h generalizing k Γ' with
  | bvar hv => exact subst_bvar hcl hs hv
  | symm _ ih => exact .symm (ih hs)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hs) (ih2 hs)
  | sortDF h1 h2 heq => exact .sortDF h1 h2 heq
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq =>
    have hcl0 : (ci.type.instL ls1).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 c ci hc).2)
    simp only [VExpr.inst, VExpr.inst_closed hcl0]
    exact .constDF hc hl1 hl2 hw1 hw2 heq
  | appDF _ _ ihf iha =>
    simp only [VExpr.inst]
    rw [VExpr.inst_inst _ _ e0 0 k (Nat.zero_le k), Nat.sub_zero]
    exact .appDF (ihf hs) (iha hs)
  | lamDF _ _ ihA ihb =>
    simp only [VExpr.inst]
    exact .lamDF (ihA hs) (ihb (.succ hs))
  | forallEDF _ _ ihA ihB =>
    simp only [VExpr.inst]
    exact .forallEDF (ihA hs) (ihB (.succ hs))
  | defeq _ _ ihAB ihe => exact .defeq (ihAB hs) (ihe hs)
  | beta _ _ _ ihA ihb iha =>
    simp only [VExpr.inst]
    rw [VExpr.inst_inst _ _ e0 0 k (Nat.zero_le k), VExpr.inst_inst _ _ e0 0 k (Nat.zero_le k),
      Nat.sub_zero]
    exact .beta (ihA hs) (ihb (.succ hs)) (iha hs)
  | @eta Γ0 f A1 B1 u _ _ ihf ihA =>
    simp only [VExpr.inst, Nat.zero_lt_succ, ↓reduceIte]
    have hcomm := VExpr.liftN_inst_ge f e0 1 0 k (Nat.zero_le k)
    rw [← hcomm]
    exact .eta (ihf hs) (ihA hs)
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel (ihp hs) (ih1 hs) (ih2 hs)
  | @extra _ df ls hdf hlen hwf =>
    have hclD := hcl.2 df hdf
    have hlC : (df.lhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.1.2)
    have hrC : (df.rhs.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.1.2)
    have htC : (df.type.instL ls).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hclD.2.2.2)
    rw [VExpr.inst_closed hlC, VExpr.inst_closed hrC, VExpr.inst_closed htC]
    exact .extra hdf hlen hwf

theorem VEnv.IsDefEq.subst0 {env : VEnv} {U : Nat} {Γ : List VExpr} {e1 e2 a A B : VExpr}
    (hcl : env.Closed) (h : env.IsDefEq U (A :: Γ) e1 e2 B) (ha : env.HasType U Γ a A) :
    env.IsDefEq U Γ (e1.inst a 0) (e2.inst a 0) (B.inst a 0) :=
  h.subst hcl (.zero ha)

/-! ## 7. General Unit-Like Type Equality (`VEnv.IsUnitLike`) -/

/-- General declarative characterization of unit-like types matching
`src/kernel/type_checker.cpp:is_unit_like` & `is_def_eq_unit_like`:
- any proposition `T : Prop`,
- any dependent arrow `∀ (x : A), B` whose codomain `B` is unit-like,
- any type `T` where any two inhabitants `a, b : T` are definitionally equal via a declared
  unit-like structure `VDefEq` or structure-$\eta$ expansion whose fields are unit-like,
- closed under definitional equality of types. -/
inductive VEnv.IsUnitLike (env : VEnv) (U : Nat) : List VExpr → VExpr → Prop where
  | prop {Γ : List VExpr} {T : VExpr} :
      env.HasType U Γ T (.sort .zero) →
      VEnv.IsUnitLike env U Γ T
  | forallE {Γ : List VExpr} {A B : VExpr} {u : VLevel} :
      env.HasType U Γ A (.sort u) →
      VEnv.IsUnitLike env U (A :: Γ) B →
      VEnv.IsUnitLike env U Γ (.forallE A B)
  | etaZero {Γ : List VExpr} {T c : VExpr} :
      (∀ a, env.HasType U Γ a T → env.IsDefEq U Γ a c T) →
      VEnv.IsUnitLike env U Γ T
  | conv {Γ : List VExpr} {T1 T2 : VExpr} {u : VLevel} :
      env.IsDefEq U Γ T1 T2 (.sort u) →
      VEnv.IsUnitLike env U Γ T1 →
      VEnv.IsUnitLike env U Γ T2

private theorem inst_bvar0_liftN1 (e : VExpr) (k : Nat) :
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    by_cases h1 : i < k
    · have h2 : ¬ (k + 1 ≤ i) := by omega
      simp [VExpr.liftN, VExpr.inst, h1, h2]
    · by_cases h2 : i = k
      · subst h2
        have h3 : ¬ (i + 1 ≤ i) := by omega
        simp [VExpr.liftN, VExpr.inst, h3]
      · have h3 : k + 1 ≤ i := by omega
        have h4 : ¬ (i + 1 < k) := by omega
        have h5 : i + 1 ≠ k := by omega
        simp [VExpr.liftN, VExpr.inst, h3, h4, h5]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.liftN, VExpr.inst, ihf, iha]
  | lam ty b iht ihb => simp [VExpr.liftN, VExpr.inst, iht, ihb]
  | forallE ty b iht ihb => simp [VExpr.liftN, VExpr.inst, iht, ihb]

/-- Soundness of unit-like definitional equality: any two inhabitants of a unit-like type
(including propositions, unit-like structures, and arbitrary arrows into unit-like types) are
definitionally equal in `VEnv.IsDefEq` (`0` extra rules, derived from `proofIrrel`, `eta`, and
structure-$\eta$). -/
theorem VEnv.IsUnitLike.isDefEq {env : VEnv} {U : Nat} {Γ : List VExpr} {T a b : VExpr}
    (hcl : env.Closed) (hu : env.IsUnitLike U Γ T)
    (ha : env.HasType U Γ a T) (hb : env.HasType U Γ b T) :
    env.IsDefEq U Γ a b T := by
  induction hu generalizing a b with
  | prop hT => exact .proofIrrel hT ha hb
  | @forallE Γ0 A B u hA _ ih =>
    have ha' : env.HasType U (A :: Γ0) (.app (a.liftN 1 0) (.bvar 0)) B := by
      have haw := VEnv.IsDefEq.weaken (B := A) hcl ha
      have happ := VEnv.IsDefEq.appDF haw (.bvar .zero)
      rw [inst_bvar0_liftN1] at happ
      exact happ
    have hb' : env.HasType U (A :: Γ0) (.app (b.liftN 1 0) (.bvar 0)) B := by
      have hbw := VEnv.IsDefEq.weaken (B := A) hcl hb
      have happ := VEnv.IsDefEq.appDF hbw (.bvar .zero)
      rw [inst_bvar0_liftN1] at happ
      exact happ
    have hbody := ih ha' hb'
    have hlam : env.IsDefEq U Γ0
        (.lam A (.app (a.liftN 1 0) (.bvar 0)))
        (.lam A (.app (b.liftN 1 0) (.bvar 0)))
        (.forallE A B) :=
      .lamDF hA hbody
    exact .trans (.symm (.eta ha hA)) (.trans hlam (.eta hb hA))
  | etaZero heta => exact .trans (heta a ha) (.symm (heta b hb))
  | conv hT _ ih =>
    have ha1 : env.HasType U _ a _ := .defeq (.symm hT) ha
    have hb1 : env.HasType U _ b _ := .defeq (.symm hT) hb
    exact .defeq hT (ih ha1 hb1)

end

end LeanQbe.T.Examples.LeanKernel.Spec
