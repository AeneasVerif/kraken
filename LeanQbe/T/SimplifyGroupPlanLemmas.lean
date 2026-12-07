module

public import LeanQbe.T.SimplifyGroupPlan
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.PassFlatKit

/-!
# Correctness Proofs for `SimplifyGroupPlan`

Proves `wfCheck` preservation, `callsOkTF` preservation, and weakest-precondition (`denote`)
refinement directly on canonical first-order `TFlat` (`SgpImpl.simplifyGroupWithPlanFlat`,
`SgpImpl.simplifyGroupPlanFlat`), lifting to closed PHOAS `Func.simplifyGroupWithPlan`,
`Func.simplifyGroupPlan`, `Func.simplifyGroupWithPlan_{wf,spec}`, and
`Func.simplifyGroupPlan_{wf,spec}` via `denoteFunc` / `reifyFunc` within `std3`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace SgpImpl

private theorem listGet?_lt_len {α : Type} :
    (l : List α) → {i : Nat} → {x : α} → listGet? l i = some x → i < l.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (listGet?_lt_len xs h)

private theorem ctxTypes_len_eq {α : Type} {f : α → Type} :
    {Γ : List α} → {vs : List ((a : α) × f a)} → CtxTypes Γ vs → Γ.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons h => by simp [ctxTypes_len_eq h]

/-! ## Prefix / Context-Extension Predicates (`VExtends`, `LExtends`) -/

private def VExtends (Γ₀ Γ₁ : List Ty) : Prop :=
  Γ₀.length ≤ Γ₁.length ∧
  ∀ l < Γ₀.length, listGet? Γ₁ (Γ₁.length - 1 - l) = listGet? Γ₀ (Γ₀.length - 1 - l)

private theorem VExtends.refl (Γ : List Ty) : VExtends Γ Γ :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem VExtends.trans {Γ₀ Γ₁ Γ₂ : List Ty}
    (h1 : VExtends Γ₀ Γ₁) (h2 : VExtends Γ₁ Γ₂) : VExtends Γ₀ Γ₂ :=
  ⟨Nat.le_trans h1.1 h2.1, fun l hl =>
    (h2.2 l (Nat.lt_of_lt_of_le hl h1.1)).trans (h1.2 l hl)⟩

private theorem VExtends.cons_right (t : Ty) (Γ : List Ty) : VExtends Γ (t :: Γ) :=
  ⟨Nat.le_succ _, fun l hl => by
    rw [List.length_cons, show Γ.length + 1 - 1 - l = (Γ.length - 1 - l) + 1 by omega]
    rfl⟩

private theorem VExtends.pushTypes_right : (ts suf : List Ty) → VExtends suf (pushTypes ts suf)
  | [], _ => VExtends.refl _
  | t :: ts, suf => (VExtends.cons_right t suf).trans (VExtends.pushTypes_right ts (t :: suf))

private def VExtendsVal {V : Ty → Type} (vs₀ vs₁ : List ((t : Ty) × V t)) : Prop :=
  vs₀.length ≤ vs₁.length ∧
  ∀ l < vs₀.length, listGet? vs₁ (vs₁.length - 1 - l) = listGet? vs₀ (vs₀.length - 1 - l)

private theorem VExtendsVal.refl {V : Ty → Type} (vs : List ((t : Ty) × V t)) :
    VExtendsVal vs vs :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem VExtendsVal.trans {V : Ty → Type} {vs₀ vs₁ vs₂ : List ((t : Ty) × V t)}
    (h1 : VExtendsVal vs₀ vs₁) (h2 : VExtendsVal vs₁ vs₂) : VExtendsVal vs₀ vs₂ :=
  ⟨Nat.le_trans h1.1 h2.1, fun l hl =>
    (h2.2 l (Nat.lt_of_lt_of_le hl h1.1)).trans (h1.2 l hl)⟩

private theorem VExtendsVal.cons_right {V : Ty → Type} {t : Ty} (x : V t)
    (vs : List ((u : Ty) × V u)) : VExtendsVal vs (⟨t, x⟩ :: vs) :=
  ⟨Nat.le_succ _, fun l hl => by
    rw [List.length_cons, show vs.length + 1 - 1 - l = (vs.length - 1 - l) + 1 by omega]
    rfl⟩

private theorem VExtendsVal.pushTup_right {V : Ty → Type} :
    {ts : List Ty} → (xs : Tup V ts) → (vs : List ((t : Ty) × V t)) →
    VExtendsVal vs (pushTup xs vs)
  | [], (), vs => VExtendsVal.refl vs
  | _ :: _, (x, xs), vs =>
    (VExtendsVal.cons_right x vs).trans (VExtendsVal.pushTup_right xs (⟨_, x⟩ :: vs))

private def LExtends (Δ₀ Δ₁ : List (List Ty)) : Prop :=
  Δ₀.length ≤ Δ₁.length ∧
  ∀ l < Δ₀.length, listGet? Δ₁ (Δ₁.length - 1 - l) = listGet? Δ₀ (Δ₀.length - 1 - l)

private theorem LExtends.refl (Δ : List (List Ty)) : LExtends Δ Δ :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem LExtends.trans {Δ₀ Δ₁ Δ₂ : List (List Ty)}
    (h1 : LExtends Δ₀ Δ₁) (h2 : LExtends Δ₁ Δ₂) : LExtends Δ₀ Δ₂ :=
  ⟨Nat.le_trans h1.1 h2.1, fun l hl =>
    (h2.2 l (Nat.lt_of_lt_of_le hl h1.1)).trans (h1.2 l hl)⟩

private theorem LExtends.cons_right (us : List Ty) (Δ : List (List Ty)) : LExtends Δ (us :: Δ) :=
  ⟨Nat.le_succ _, fun l hl => by
    rw [List.length_cons, show Δ.length + 1 - 1 - l = (Δ.length - 1 - l) + 1 by omega]
    rfl⟩

private def LExtendsCont {L : List Ty → Type} (ls₀ ls₁ : List ((ts : List Ty) × L ts)) : Prop :=
  ls₀.length ≤ ls₁.length ∧
  ∀ l < ls₀.length, listGet? ls₁ (ls₁.length - 1 - l) = listGet? ls₀ (ls₀.length - 1 - l)

private theorem LExtendsCont.refl {L : List Ty → Type} (ls : List ((ts : List Ty) × L ts)) :
    LExtendsCont ls ls :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem LExtendsCont.trans {L : List Ty → Type} {ls₀ ls₁ ls₂ : List ((ts : List Ty) × L ts)}
    (h1 : LExtendsCont ls₀ ls₁) (h2 : LExtendsCont ls₁ ls₂) : LExtendsCont ls₀ ls₂ :=
  ⟨Nat.le_trans h1.1 h2.1, fun l hl =>
    (h2.2 l (Nat.lt_of_lt_of_le hl h1.1)).trans (h1.2 l hl)⟩

private theorem LExtendsCont.cons_right {L : List Ty → Type} {us : List Ty} (J : L us)
    (ls : List ((ts : List Ty) × L ts)) : LExtendsCont ls (⟨us, J⟩ :: ls) :=
  ⟨Nat.le_succ _, fun l hl => by
    rw [List.length_cons, show ls.length + 1 - 1 - l = (ls.length - 1 - l) + 1 by omega]
    rfl⟩

/-! ## Value Environment Invariants (`VEnvWf`, `VEnvOk`) -/

private def VEnvWf (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × Arg K t)) : Prop :=
  Γ.length = inVD ∧ Γ'.length = outVD ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ w : Arg K t, inVE.find? (inVD - 1 - idx) = some ⟨t, w⟩ ∧
      checkArg Γ' t (idxArg outVD w) = true

private theorem listGet?_self_none {α : Type} : (l : List α) → listGet? l l.length = none
  | [] => rfl
  | _ :: xs => listGet?_self_none xs

private theorem ctxTypes_pushTup {α : Type} {f : α → Type} :
    {ts : List α} → {Γ : List α} → {vs : List ((a : α) × f a)} →
    CtxTypes Γ vs → (xs : Tup f ts) → CtxTypes (pushTypes ts Γ) (pushTup xs vs)
  | [], _, _, h, () => h
  | _ :: _, _, _, h, (_, xs) => ctxTypes_pushTup (.cons h) xs

private theorem VEnvWf.cons {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    {t : Ty} {w : Arg K t} (hw : checkArg Γ' t (idxArg outVD w) = true) :
    VEnvWf (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, w⟩) := by
  refine ⟨by rw [List.length_cons, hV.1], hV.2.1, fun t' idx hi hget => ?_⟩
  cases idx with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨w, ?_, hw⟩
    rw [show inVD + 1 - 1 - 0 = inVD by omega, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hget
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    obtain ⟨w', hf', hwc'⟩ := hV.2.2 t' i hi hget
    refine ⟨w', ?_, hwc'⟩
    have hne : inVD - 1 - i ≠ inVD := by have := hV.1; omega
    rw [show inVD + 1 - 1 - (i + 1) = inVD - 1 - i by omega]
    rw [Trie.find?_insert_ne _ _ hne]
    exact hf'

private theorem checkArg_idxArg_ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc)
    {t : Ty} {w : Arg K t} :
    checkArg Γ' t (idxArg Γ'.length w) = true →
    checkArg Γc t (idxArg Γc.length w) = true := by
  intro hw
  cases w with
  | imm _ => exact hw
  | var k =>
    dsimp only [idxArg] at hw ⊢
    by_cases hk : k < Γ'.length
    · simp only [hk, ↓reduceIte, checkArg] at hw
      have hk' : k < Γc.length := Nat.lt_of_lt_of_le hk hExt.1
      simp only [hk', ↓reduceIte, checkArg, hExt.2 k hk]
      exact hw
    · simp only [hk, ↓reduceIte, checkArg, listGet?_self_none] at hw
      cases hw

private theorem VEnvWf.extend_out {Γ Γ' Γc : List Ty} {inVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD Γ'.length inVE)
    (hExt : VExtends Γ' Γc) :
    VEnvWf Γ Γc inVD Γc.length inVE := by
  refine ⟨hV.1, rfl, fun t idx hi hget => ?_⟩
  obtain ⟨w, hf, hw⟩ := hV.2.2 t idx hi hget
  exact ⟨w, hf, checkArg_idxArg_ext hExt (hV.2.1 ▸ hw)⟩

private theorem VEnvWf.pushTup_args {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    VEnvWf Γ Γ' inVD outVD inVE →
    checkArgs Γ' (idxArgs outVD args) = true →
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD (sgpInsertTup inVD inVE args)
  | [], (), hV, _ => hV
  | t :: ts, (a, args), hV, hc => by
    dsimp only [idxArgs, checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [pushTypes, sgpInsertTup]
    have hV' := hV.cons hc.1
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvWf.pushTup_args args hV' hc.2

private theorem VEnvWf.pushTup_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} :
    (ts : List Ty) →
    VEnvWf Γ Γ' inVD outVD inVE →
    VEnvWf (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
  | [], hV => hV
  | t :: ts, hV => by
    dsimp only [Tup.levels, toArgTup, pushTypes, sgpInsertTup]
    have hw : checkArg (t :: Γ') t (idxArg (outVD + 1) (.var outVD)) = true := by
      have hgt : outVD < outVD + 1 := Nat.lt_succ_self outVD
      simp only [idxArg, hgt, ↓reduceIte, checkArg, Nat.add_sub_cancel, Nat.sub_self, listGet?]
      cases h : tyDecEq t t with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne
    have hV1 : VEnvWf Γ (t :: Γ') inVD (outVD + 1) inVE := by
      have hV0 : VEnvWf Γ Γ' inVD Γ'.length inVE := hV.2.1 ▸ hV
      simpa [hV.2.1, Nat.add_comm 1 outVD] using hV0.extend_out (VExtends.cons_right t Γ')
    have hV2 := hV1.cons hw
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvWf.pushTup_fresh ts hV2

private theorem VEnvWf.init (as : List Ty) :
    VEnvWf (pushTypes as []) (pushTypes as []) as.length as.length
      (sgpInitEnv (fun x _ => .var x) as) := by
  have h0 : VEnvWf [] [] 0 0 .empty := ⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  have htf : ∀ (ts : List Ty) (n : Nat),
      tupFreshWith (fun {t} (x : K t) (_ : Nat) => (.var x : Arg K t)) ts (Tup.levels ts n) n =
      toArgTup (Tup.levels ts n) := by
    intro ts n; induction ts generalizing n with
    | nil => rfl
    | cons _ _ ih => dsimp only [Tup.levels, tupFreshWith, toArgTup]; rw [ih]
  dsimp only [sgpInitEnv]
  rw [htf as 0]
  simpa using VEnvWf.pushTup_fresh as h0

private theorem checkArg_sgpResolveArg {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    checkArg Γ' t (idxArg outVD (flattenArg (sgpResolveArg inVD inVE a))) = true := by
  cases a with
  | imm _ => rfl
  | var idx =>
    have hget := checkArg_eq_true_iff.mp hc
    obtain ⟨w, hf, hcw⟩ := hV.2.2 t idx (listGet?_lt_len Γ hget) hget
    dsimp only [sgpResolveArg]; rw [hf]; dsimp only
    rw [PassFlatKit.castTy_self]; exact hcw

private theorem checkArgs_sgpResolveArgs {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true →
    checkArgs Γ' (idxArgs outVD (flattenArgs (sgpResolveArgs inVD inVE args))) = true
  | [], (), _ => rfl
  | _ :: _, (a, as), hc => by
    dsimp only [checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [sgpResolveArgs, flattenArgs, tupMapArg, idxArgs, checkArgs]
    rw [checkArg_sgpResolveArg hV hc.1, checkArgs_sgpResolveArgs hV hc.2, Bool.true_and]

private def VEnvOk (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × Arg K t)) (vs vs' : List ((t : Ty) × Val t)) : Prop :=
  Γ.length = inVD ∧ CtxTypes Γ vs ∧ Γ'.length = outVD ∧ CtxTypes Γ' vs' ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ w : Arg K t, inVE.find? (inVD - 1 - idx) = some ⟨t, w⟩ ∧
      checkArg Γ' t (idxArg outVD w) = true ∧
      (denoteArg vs' (idxArg outVD w)).map Arg.val =
        (match listGet? vs idx with | some ⟨t', v⟩ => castTy t' t v | none => none)

private theorem VEnvOk.wf {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') : VEnvWf Γ Γ' inVD outVD inVE :=
  ⟨hV.1, hV.2.2.1, fun t idx hi hget =>
    let ⟨w, hf, hc, _⟩ := hV.2.2.2.2 t idx hi hget
    ⟨w, hf, hc⟩⟩

private theorem VEnvOk.cons {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    {t : Ty} {w : Arg K t} {x : Val t}
    (hc : checkArg Γ' t (idxArg outVD w) = true)
    (hd : (denoteArg vs' (idxArg outVD w)).map Arg.val = some x) :
    VEnvOk (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, w⟩) (⟨t, x⟩ :: vs) vs' := by
  refine ⟨by rw [List.length_cons, hV.1], .cons hV.2.1, hV.2.2.1, hV.2.2.2.1,
    fun t' idx hi hget => ?_⟩
  cases idx with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨w, ?_, hc, ?_⟩
    · rw [show inVD + 1 - 1 - 0 = inVD by omega, Trie.find?_insert_self]
    · dsimp only [listGet?]; rw [PassFlatKit.castTy_self]; exact hd
  | succ i =>
    dsimp only [listGet?] at hget
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    obtain ⟨w', hf', hwc', hwd'⟩ := hV.2.2.2.2 t' i hi hget
    have hne : inVD - 1 - i ≠ inVD := by have := hV.1; omega
    refine ⟨w', ?_, hwc', hwd'⟩
    rw [show inVD + 1 - 1 - (i + 1) = inVD - 1 - i by omega]
    rw [Trie.find?_insert_ne _ _ hne]
    exact hf'

private theorem denoteArg_idxArg_ext {vs' vsc : List ((t : Ty) × Val t)}
    (hExt : VExtendsVal vs' vsc) {t : Ty} {w : Arg K t} :
    (denoteArg vs' (idxArg vs'.length w)).isSome = true →
    denoteArg vsc (idxArg vsc.length w) = denoteArg vs' (idxArg vs'.length w) := by
  intro hs
  cases w with
  | imm _ => rfl
  | var k =>
    dsimp only [idxArg] at hs ⊢
    by_cases hk : k < vs'.length
    · simp only [hk, ↓reduceIte, denoteArg, lookupV] at hs ⊢
      have hk' : k < vsc.length := Nat.lt_of_lt_of_le hk hExt.1
      simp only [hk', ↓reduceIte, hExt.2 k hk]
    · simp only [hk, ↓reduceIte, denoteArg, lookupV, listGet?_self_none] at hs
      cases hs

private theorem VEnvOk.extend_out {Γ Γ' Γc : List Ty} {inVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' vsc : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD Γ'.length inVE vs vs')
    (hΓc : CtxTypes Γc vsc) (hExt : VExtends Γ' Γc) (hVExt : VExtendsVal vs' vsc) :
    VEnvOk Γ Γc inVD Γc.length inVE vs vsc := by
  have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hV.2.2.2.1
  have hlenc : Γc.length = vsc.length := ctxTypes_len_eq hΓc
  refine ⟨hV.1, hV.2.1, rfl, hΓc, fun t idx hi hget => ?_⟩
  obtain ⟨w, hf, hwc, hwd⟩ := hV.2.2.2.2 t idx hi hget
  have hwc' := checkArg_idxArg_ext hExt hwc
  have hsom := denoteArg_isSome_of_checkArg hV.2.2.2.1 hwc
  refine ⟨w, hf, hwc', ?_⟩
  rw [hlenc, denoteArg_idxArg_ext hVExt (hlen' ▸ hsom), ← hlen']
  exact hwd

private theorem VEnvOk.pushTup_args {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (args' : Tup (Arg Val) ts) →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    checkArgs Γ' (idxArgs outVD args) = true →
    denoteArgs vs' (idxArgs outVD args) = some args' →
    VEnvOk (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (sgpInsertTup inVD inVE args) (pushTup (vals args') vs) vs'
  | [], (), (), hV, _, _ => hV
  | t :: ts, (a, args), (a', args'), hV, hc, hd => by
    dsimp only [idxArgs, checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [idxArgs, denoteArgs] at hd
    cases hda : denoteArg vs' (idxArg outVD a) with
    | none => rw [hda] at hd; cases hd
    | some av =>
      simp only [hda] at hd
      cases hdr : denoteArgs vs' (idxArgs outVD args) with
      | none => simp only [hdr] at hd; cases hd
      | some ar =>
        simp only [hdr] at hd
        injection hd with hd; injection hd with h1 h2
        subst h1; subst h2
        dsimp only [vals, pushTup, pushTypes, sgpInsertTup]
        have hV' := hV.cons hc.1 (congrArg (Option.map Arg.val) hda)
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
          VEnvOk.pushTup_args args ar hV' hc.2 hdr

private theorem VEnvOk.pushTup_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → (xs : Tup Val ts) →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    VEnvOk (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
      (pushTup xs vs) (pushTup xs vs')
  | [], (), hV => hV
  | t :: ts, (x, xs), hV => by
    dsimp only [Tup.levels, toArgTup, pushTypes, pushTup, sgpInsertTup]
    have hw : checkArg (t :: Γ') t (idxArg (outVD + 1) (.var outVD)) = true := by
      have hgt : outVD < outVD + 1 := Nat.lt_succ_self outVD
      simp only [idxArg, hgt, ↓reduceIte, checkArg, Nat.add_sub_cancel, Nat.sub_self, listGet?]
      cases h : tyDecEq t t with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne
    have hlen' : outVD = vs'.length := by rw [← hV.2.2.1]; exact ctxTypes_len_eq hV.2.2.2.1
    have hlt : vs'.length < vs'.length + 1 := Nat.lt_succ_self vs'.length
    have hd : (denoteArg (⟨t, x⟩ :: vs') (idxArg (outVD + 1) (.var outVD))).map Arg.val =
        some x := by
      rw [hlen']
      have hif : (if vs'.length < vs'.length + 1 then vs'.length + 1 - 1 - vs'.length
          else vs'.length + 1) = 0 := by simp [hlt]
      dsimp only [idxArg]
      rw [hif]
      dsimp only [denoteArg, lookupV, listGet?]
      rw [PassFlatKit.castTy_self]
      rfl
    have hV0 : VEnvOk Γ Γ' inVD Γ'.length inVE vs vs' := hV.2.2.1 ▸ hV
    have hV1 : VEnvOk Γ (t :: Γ') inVD (outVD + 1) inVE vs (⟨t, x⟩ :: vs') := by
      simpa [hV.2.2.1, Nat.add_comm 1 outVD] using
        hV0.extend_out (.cons hV.2.2.2.1) (VExtends.cons_right t Γ') (VExtendsVal.cons_right x vs')
    have hV2 := hV1.cons hw hd
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvOk.pushTup_fresh xs hV2

private theorem VEnvOk.init {as : List Ty} (xs : Tup Val as) :
    VEnvOk (pushTypes as []) (pushTypes as []) as.length as.length
      (sgpInitEnv (fun x _ => .var x) as) (pushTup xs []) (pushTup xs []) := by
  have h0 : VEnvOk [] [] 0 0 .empty [] [] :=
    ⟨rfl, .nil, rfl, .nil, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  have htf : ∀ (ts : List Ty) (n : Nat),
      tupFreshWith (fun {t} (x : K t) (_ : Nat) => (.var x : Arg K t)) ts (Tup.levels ts n) n =
      toArgTup (Tup.levels ts n) := by
    intro ts n; induction ts generalizing n with
    | nil => rfl
    | cons _ _ ih => dsimp only [Tup.levels, tupFreshWith, toArgTup]; rw [ih]
  dsimp only [sgpInitEnv]
  rw [htf as 0]
  simpa using VEnvOk.pushTup_fresh xs h0

private theorem denoteArg_sgpResolveArg_val {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true)
    (a₁ : Arg Val t) (hda : denoteArg vs a = some a₁) :
    ∃ a₂ : Arg Val t,
      denoteArg vs' (idxArg outVD (flattenArg (sgpResolveArg inVD inVE a))) = some a₂ ∧
      a₂.val = a₁.val := by
  have hmap : (denoteArg vs' (idxArg outVD (flattenArg (sgpResolveArg inVD inVE a)))).map Arg.val =
      (denoteArg vs a).map Arg.val := by
    cases a with
    | imm _ => rfl
    | var idx =>
      have hget := checkArg_eq_true_iff.mp hc
      obtain ⟨w, hf, _, hwd⟩ := hV.2.2.2.2 t idx (listGet?_lt_len Γ hget) hget
      dsimp only [sgpResolveArg]; rw [hf]; dsimp only
      rw [PassFlatKit.castTy_self]; dsimp only [flattenArg]
      rw [hwd]
      dsimp only [denoteArg, lookupV]
      cases listGet? vs idx with
      | none => rfl
      | some p => dsimp only; cases castTy p.1 t p.2 <;> rfl
  rw [hda] at hmap
  cases hd' : denoteArg vs' (idxArg outVD (flattenArg (sgpResolveArg inVD inVE a))) with
  | none => rw [hd'] at hmap; cases hmap
  | some a₂ =>
    rw [hd'] at hmap
    injection hmap with hval
    exact ⟨a₂, rfl, hval⟩

private theorem denoteArgs_sgpResolveArgs_vals {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true →
    (args₁ : Tup (Arg Val) ts) → denoteArgs vs args = some args₁ →
    ∃ args₂ : Tup (Arg Val) ts,
      denoteArgs vs' (idxArgs outVD (flattenArgs (sgpResolveArgs inVD inVE args))) = some args₂ ∧
      vals args₂ = vals args₁
  | [], (), _, (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), hc, (a₁, as₁), hd => by
    dsimp only [checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [denoteArgs] at hd
    cases hda : denoteArg vs a with
    | none => rw [hda] at hd; cases hd
    | some av =>
      simp only [hda] at hd
      cases hdas : denoteArgs vs as with
      | none => simp only [hdas] at hd; cases hd
      | some ar =>
        simp only [hdas] at hd
        injection hd with hd; injection hd with h1 h2
        subst h1; subst h2
        obtain ⟨a₂, ha₂, hv₂⟩ := denoteArg_sgpResolveArg_val hV hc.1 av hda
        obtain ⟨as₂, has₂, hvs₂⟩ := denoteArgs_sgpResolveArgs_vals hV hc.2 ar hdas
        refine ⟨(a₂, as₂), ?_, ?_⟩
        · dsimp only [sgpResolveArgs, flattenArgs, tupMapArg, idxArgs, denoteArgs]
          rw [ha₂, has₂]
        · dsimp only [vals]; rw [hv₂, hvs₂]

/-! ## `wfCheck` Preservation (`rewriteExprFlat_wfCheck`) -/

private def LEnvWf {rs : List Ty} (Γ' : List Ty) (Δ Δ' : List (List Ty)) (inLD outLD : Nat)
    (inLE_B : Trie ((ts : List Ty) × BoolL ts))
    (inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)) : Prop :=
  Δ.length = inLD ∧ Δ'.length = outLD ∧
  ∀ (ts : List Ty) (j : Nat), j < Δ.length → listGet? Δ j = some ts →
    ∃ (b : Bool) (pl : PlanLFlat rs ts),
      inLE_B.find? (inLD - 1 - j) = some ⟨ts, b⟩ ∧
      inLE_P.find? (inLD - 1 - j) = some ⟨ts, pl⟩ ∧
      (b = true → match pl with
        | .dead => False
        | .keep outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts
        | .splice body => ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
            VExtends Γ' Γc → LExtends Δ' Δc →
            checkArgs Γc (idxArgs Γc.length args) = true →
            (body Γc.length Δc.length args).wfCheck Γc Δc = true)

private theorem LEnvWf.cons {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    {ts : List Ty} (b : Bool) (pl : PlanLFlat rs ts)
    (hbp : b = true → match pl with
      | .dead => False
      | .keep outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts
      | .splice body => ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
          VExtends Γ' Γc → LExtends Δ' Δc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          (body Γc.length Δc.length args).wfCheck Γc Δc = true) :
    LEnvWf Γ' (ts :: Δ) Δ' (inLD + 1) outLD
      (inLE_B.insert inLD ⟨ts, b⟩) (inLE_P.insert inLD ⟨ts, pl⟩) := by
  refine ⟨by rw [List.length_cons, hL.1], hL.2.1, fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨b, pl, ?_, ?_, hbp⟩ <;>
      rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hget
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    obtain ⟨b', pl', hfB, hfP, hbp'⟩ := hL.2.2 ts' i hj hget
    have hne : inLD - 1 - i ≠ inLD := by have := hL.1; omega
    refine ⟨b', pl', ?_, ?_, hbp'⟩
    · rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega]
      rw [Trie.find?_insert_ne _ _ hne]
      exact hfB
    · rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega]
      rw [Trie.find?_insert_ne _ _ hne]
      exact hfP

private theorem LEnvWf.ext {rs : List Ty} {Γ' Γc : List Ty} {Δ Δ' Δc : List (List Ty)}
    {inLD : Nat} {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE_B inLE_P)
    (hVext : VExtends Γ' Γc) (hLext : LExtends Δ' Δc) :
    LEnvWf Γc Δ Δc inLD Δc.length inLE_B inLE_P := by
  refine ⟨hL.1, rfl, fun ts j hj hget => ?_⟩
  obtain ⟨b, pl, hfB, hfP, hbp⟩ := hL.2.2 ts j hj hget
  refine ⟨b, pl, hfB, hfP, fun hb => ?_⟩
  have hbp1 := hbp hb
  cases pl with
  | dead => exact hbp1
  | keep outLbl =>
    have h1 := hbp1
    rw [hL.2.1] at h1
    exact ⟨Nat.lt_of_lt_of_le h1.1 hLext.1, (hLext.2 outLbl h1.1).trans h1.2⟩
  | splice body =>
    intro Γ2 Δ2 args hV2 hL2 hc2
    exact hbp1 Γ2 Δ2 args (hVext.trans hV2) (hLext.trans hL2) hc2

private theorem LEnvWf.push_Vout {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P) (ts : List Ty) :
    LEnvWf (pushTypes ts Γ') Δ Δ' inLD outLD inLE_B inLE_P := by
  have hL0 : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE_B inLE_P := hL.2.1 ▸ hL
  simpa [hL.2.1] using hL0.ext (VExtends.pushTypes_right ts Γ') (LExtends.refl Δ')

private theorem LEnvWf.push_dead {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    (sig : List (List Ty)) →
    LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P →
    LEnvWf Γ' (pushTypes sig Δ) Δ' (inLD + sig.length) outLD
      (sgpInsertTup inLD inLE_B (allFalse sig))
      (sgpInsertTup inLD inLE_P (deadTupFlat sig))
  | [], hL => hL
  | ts :: sig, hL => by
    dsimp only [pushTypes, allFalse, deadTupFlat, sgpInsertTup]
    have hL1 := hL.cons (ts := ts) false .dead (fun h => by cases h)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvWf.push_dead sig hL1

private theorem LEnvWf.push_filter {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    (ks : List Bool) → (sig : List (List Ty)) →
    LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P →
    LEnvWf Γ' (pushTypes sig Δ) (pushTypes (filterSig ks sig) Δ')
      (inLD + sig.length) (outLD + (filterSig ks sig).length)
      (sgpInsertTup inLD inLE_B (boolTup ks sig))
      (sgpInsertTup inLD inLE_P (expandKeepFlat ks sig (Tup.levels (filterSig ks sig) outLD)))
  | _, [], hL => hL
  | [], ts :: sig, hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, sgpInsertTup]
    have hL1 := hL.cons (ts := ts) false .dead (fun h => by cases h)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvWf.push_dead sig hL1
  | true :: ks, ts :: sig, hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, sgpInsertTup]
    have hL0 : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE_B inLE_P := hL.2.1 ▸ hL
    have hL1 : LEnvWf Γ' Δ (ts :: Δ') inLD (outLD + 1) inLE_B inLE_P := by
      simpa [hL.2.1, Nat.add_comm 1 outLD] using
        hL0.ext (VExtends.refl Γ') (LExtends.cons_right ts Δ')
    have hL2 := hL1.cons true (.keep outLD) (fun _ => by
      refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [Nat.add_sub_cancel, Nat.sub_self]; rfl)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length,
      Nat.add_comm 1 (filterSig ks sig).length] using LEnvWf.push_filter ks sig hL2
  | false :: ks, ts :: sig, hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, sgpInsertTup]
    have hL1 := hL.cons (ts := ts) false .dead (fun h => by cases h)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvWf.push_filter ks sig hL1

private theorem validateFilteredBlocksFlat_nil_ks {rs : List Ty} (pbs : SimpPlanB)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts))
    {ts : List Ty} {sig' : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig') :
    validateFilteredBlocksFlat [] pbs inLD inLE (.cons (ts := ts) b bs) = false := by
  unfold validateFilteredBlocksFlat; cases pbs <;> rfl

private theorem validateFilteredBlocksFlat_cons_nil {rs : List Ty} (k : Bool) (ks' : List Bool)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts))
    {ts : List Ty} {sig' : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig') :
    validateFilteredBlocksFlat (k :: ks') .nil inLD inLE (.cons (ts := ts) b bs) = false := by
  unfold validateFilteredBlocksFlat; cases k <;> rfl

private theorem validateFilteredBlocksFlat_cons_true {rs : List Ty}
    (ks' : List Bool) (pb : SimpPlan) (pbs' : SimpPlanB)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts))
    {ts : List Ty} {sig' : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig') :
    validateFilteredBlocksFlat (true :: ks') (.cons pb pbs') inLD inLE (.cons (ts := ts) b bs) =
      (validatePlanFlat pb inLD inLE b && validateFilteredBlocksFlat ks' pbs' inLD inLE bs) := by
  rw [validateFilteredBlocksFlat]

private theorem validateFilteredBlocksFlat_cons_false {rs : List Ty}
    (ks' : List Bool) (pb : SimpPlan) (pbs' : SimpPlanB)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts))
    {ts : List Ty} {sig' : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig') :
    validateFilteredBlocksFlat (false :: ks') (.cons pb pbs') inLD inLE (.cons (ts := ts) b bs) =
      validateFilteredBlocksFlat ks' pbs' inLD inLE bs := by
  rw [validateFilteredBlocksFlat]

private theorem rewriteSpliceLabelsFlat_nil {rs : List Ty} (idx : Nat)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    {ts : List Ty} {sig' : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig') :
    rewriteSpliceLabelsFlat idx .nil inVD inVE inLD inLE (.cons (ts := ts) b bs) =
      ((.dead : PlanLFlat rs ts), deadTupFlat sig') := by
  unfold rewriteSpliceLabelsFlat; cases idx <;> rfl

private theorem rewriteSpliceLabelsFlat_zero {rs : List Ty} (pb : SimpPlan) (pbs' : SimpPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    {ts : List Ty} {sig' : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig') :
    rewriteSpliceLabelsFlat 0 (.cons pb pbs') inVD inVE inLD inLE (.cons (ts := ts) b bs) =
      (.splice fun ovd old args =>
        rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args) inLD inLE ovd old b,
       deadTupFlat sig') := by
  rw [rewriteSpliceLabelsFlat]

private theorem rewriteSpliceLabelsFlat_succ {rs : List Ty} (idx' : Nat)
    (pb : SimpPlan) (pbs' : SimpPlanB) (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    {ts : List Ty} {sig' : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig') :
    rewriteSpliceLabelsFlat (idx' + 1) (.cons pb pbs') inVD inVE inLD inLE (.cons (ts := ts) b bs) =
      (.dead, rewriteSpliceLabelsFlat idx' pbs' inVD inVE inLD inLE bs) := by
  rw [rewriteSpliceLabelsFlat]

private theorem rewriteFilteredBlocksFlat_nil_true {rs : List Ty} (ks' : List Bool)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (outVD outLD : Nat) {ts : List Ty} {sig' : List (List Ty)}
    (b : TFlat rs) (bs : TBlocks rs sig') :
    rewriteFilteredBlocksFlat (true :: ks') .nil inVD inVE inLD inLE outVD outLD
      (.cons (ts := ts) b bs) = .cons .hlt (mkHltTBlocks (filterSig ks' sig')) :=
  rfl

private theorem rewriteFilteredBlocksFlat_nil_false {rs : List Ty} (ks' : List Bool)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (outVD outLD : Nat) {ts : List Ty} {sig' : List (List Ty)}
    (b : TFlat rs) (bs : TBlocks rs sig') :
    rewriteFilteredBlocksFlat (false :: ks') .nil inVD inVE inLD inLE outVD outLD
      (.cons (ts := ts) b bs) = mkHltTBlocks (filterSig ks' sig') :=
  rfl

private theorem rewriteFilteredBlocksFlat_cons_true {rs : List Ty} (ks' : List Bool)
    (pb : SimpPlan) (pbs' : SimpPlanB) (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (outVD outLD : Nat) {ts : List Ty} {sig' : List (List Ty)}
    (b : TFlat rs) (bs : TBlocks rs sig') :
    rewriteFilteredBlocksFlat (true :: ks') (.cons pb pbs') inVD inVE inLD inLE outVD outLD
      (.cons (ts := ts) b bs) =
      .cons
        (rewriteExprFlat pb (inVD + ts.length)
          (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
          inLD inLE (outVD + ts.length) outLD b)
        (rewriteFilteredBlocksFlat ks' pbs' inVD inVE inLD inLE outVD outLD bs) :=
  rfl

private theorem rewriteFilteredBlocksFlat_cons_false {rs : List Ty} (ks' : List Bool)
    (pb : SimpPlan) (pbs' : SimpPlanB) (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (outVD outLD : Nat) {ts : List Ty} {sig' : List (List Ty)}
    (b : TFlat rs) (bs : TBlocks rs sig') :
    rewriteFilteredBlocksFlat (false :: ks') (.cons pb pbs') inVD inVE inLD inLE outVD outLD
      (.cons (ts := ts) b bs) =
      rewriteFilteredBlocksFlat ks' pbs' inVD inVE inLD inLE outVD outLD bs :=
  rfl

private theorem wfCheck_mkHltTBlocks {rs : List Ty} {Γ : List Ty} {Δ : List (List Ty)} :
    (sig : List (List Ty)) → (mkHltTBlocks (rs := rs) sig).wfCheck Γ Δ = true
  | [] => rfl
  | _ :: sig => by
    dsimp only [mkHltTBlocks, TBlocks.wfCheck, TFlat.wfCheck]
    simp [wfCheck_mkHltTBlocks sig]

mutual
private theorem rewriteExprFlat_wfCheck {rs : List Ty} :
    (plan : SimpPlan) → (tf : TFlat rs) →
    {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} →
    {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × Arg K t)} →
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)} →
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)} →
    VEnvWf Γ Γ' inVD outVD inVE →
    LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P →
    validatePlanFlat plan inLD inLE_B tf = true →
    tf.wfCheck Γ Δ = true →
    (rewriteExprFlat plan inVD inVE inLD inLE_P outVD outLD tf).wfCheck Γ' Δ' = true
  | .node1 pk, .let_ (ts := ts) op k, _, Γ', _, Δ', inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      hV, hL, hval, hwf => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    dsimp only [rewriteExprFlat, TFlat.wfCheck]
    rw [checkArgs_sgpResolveArgs hV hwf.1, Bool.true_and]
    exact rewriteExprFlat_wfCheck pk k (hV.pushTup_fresh ts) (hL.push_Vout ts) hval hwf.2
  | .node1 pk, .load t a k, _, Γ', _, Δ', inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      hV, hL, hval, hwf => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    dsimp only [rewriteExprFlat, TFlat.wfCheck]
    rw [checkArg_sgpResolveArg hV hwf.1, Bool.true_and]
    simpa only [pushTypes, Tup.levels, toArgTup, List.length_singleton, Nat.zero_add] using
      rewriteExprFlat_wfCheck pk k (hV.pushTup_fresh [t]) (hL.push_Vout [t]) hval hwf.2
  | .node1 pk, .store v a k, _, Γ', _, Δ', inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      hV, hL, hval, hwf => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    dsimp only [rewriteExprFlat, TFlat.wfCheck]
    rw [checkArg_sgpResolveArg hV hwf.1.1, checkArg_sgpResolveArg hV hwf.1.2,
      Bool.and_self, Bool.true_and]
    exact rewriteExprFlat_wfCheck pk k hV hL hval hwf.2
  | .node1 pk, .call f bs args k, _, Γ', _, Δ', inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      hV, hL, hval, hwf => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    dsimp only [rewriteExprFlat, TFlat.wfCheck]
    rw [checkArgs_sgpResolveArgs hV hwf.1, Bool.true_and]
    exact rewriteExprFlat_wfCheck pk k (hV.pushTup_fresh bs) (hL.push_Vout bs) hval hwf.2
  | .node2 pt pe, .jnz c t e, _, Γ', _, Δ', inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      hV, hL, hval, hwf => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hval hwf
    dsimp only [rewriteExprFlat, TFlat.wfCheck]
    rw [checkArg_sgpResolveArg hV hwf.1.1,
      rewriteExprFlat_wfCheck pt t hV hL hval.1 hwf.1.2,
      rewriteExprFlat_wfCheck pe e hV hL hval.2 hwf.2]
    rfl
  | .leaf, .jump (ts := ts) j args, Γ, Γ', Δ, Δ', inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      hV, hL, hval, hwf => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    have hget := checkJump_eq_true_iff.mp hwf.1
    obtain ⟨b, pl, hfB, hfP, hbp⟩ := hL.2.2 ts j (listGet?_lt_len Δ hget) hget
    have hbTrue : b = true := by
      dsimp only [sgpResolveBoolL] at hval; rw [hfB] at hval
      dsimp only at hval
      cases hd : listTyDecEq ts ts with
      | isTrue _ => rw [hd] at hval; exact hval
      | isFalse hne => exact absurd rfl hne
    have hbp' := hbp hbTrue
    have hpl : sgpResolvePlanL inLD inLE_P ts j = pl := by
      dsimp only [sgpResolvePlanL]; rw [hfP]; dsimp only
      cases hd : listTyDecEq ts ts with
      | isTrue eq => cases eq; rfl
      | isFalse hne => exact absurd rfl hne
    dsimp only [rewriteExprFlat]
    rw [hpl]
    have hargs := checkArgs_sgpResolveArgs hV hwf.2
    cases pl with
    | dead => exact False.elim hbp'
    | keep outLbl =>
      dsimp only [TFlat.wfCheck]
      rw [hbp'.2]
      dsimp only
      cases hd : listTyDecEq ts ts with
      | isTrue _ => simp [hargs]
      | isFalse hne => exact absurd rfl hne
    | splice body =>
      rw [← hV.2.1, ← hL.2.1]
      rw [← hV.2.1] at hargs
      exact hbp' Γ' Δ' (flattenArgs (sgpResolveArgs inVD inVE args)) (VExtends.refl _)
        (LExtends.refl _) hargs
  | .leaf, .ret vs, _, Γ', _, _, _, _, _, _, _, _, _, hV, _, _, hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [rewriteExprFlat, TFlat.wfCheck]
    exact checkArgs_sgpResolveArgs hV hwf
  | .leaf, .exit f args, _, Γ', _, _, _, _, _, _, _, _, _, hV, _, _, hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [rewriteExprFlat, TFlat.wfCheck]
    exact checkArgs_sgpResolveArgs hV hwf
  | .leaf, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .group .unwrap _ pk, .group (sig := sig) _ k, _, _, _, _, _, _, _, _, _, _, _,
      hV, hL, hval, hwf => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    exact rewriteExprFlat_wfCheck pk k hV (hL.push_dead sig) hval hwf.2
  | .group (.splice idx) pbs pk, .group (sig := sig) bodies k, Γ, Γ', Δ, Δ', inVD, outVD,
      inLD, outLD, inVE, inLE_B, inLE_P, hV, hL, hval, hwf => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hval hwf
    have hLdead := hL.push_dead sig
    have hLspl := LEnvWf_push_splice hV hL (inLD + sig.length)
      (sgpInsertTup inLD inLE_B (allFalse sig)) (sgpInsertTup inLD inLE_P (deadTupFlat sig))
      (pushTypes sig Δ) hLdead idx pbs bodies hval.1 hwf.1
    exact rewriteExprFlat_wfCheck pk k hV hLspl hval.2 hwf.2
  | .group (.filter keep) pbs pk, .group (sig := sig) bodies k, _, _, _, _, _, _, _, _, _, _, _,
      hV, hL, hval, hwf => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hval hwf
    dsimp only [rewriteExprFlat, TFlat.wfCheck]
    simp only [Bool.and_eq_true]
    have hLf := LEnvWf.push_filter keep sig hL
    exact ⟨wfCheck_rewriteFilteredBlocks keep pbs bodies hV hLf hval.1 hwf.1,
      rewriteExprFlat_wfCheck pk k hV hLf hval.2 hwf.2⟩
  | .leaf, .let_ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node2 _ _, .let_ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .group _ _ _, .let_ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .leaf, .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node2 _ _, .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .group _ _ _, .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .leaf, .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node2 _ _, .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .group _ _ _, .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .leaf, .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node2 _ _, .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .group _ _ _, .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .leaf, .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node1 _, .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .group _ _ _, .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node1 _, .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node2 _ _, .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .group _ _ _, .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node1 _, .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node2 _ _, .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .group _ _ _, .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node1 _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node2 _ _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .group _ _ _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node1 _, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node2 _ _, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .group _ _ _, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .leaf, .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node1 _, .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
  | .node2 _ _, .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _ => by cases hval
termination_by p => sizeOf p

private theorem LEnvWf_push_splice {rs : List Ty}
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hV : VEnvWf Γ Γ' inVD outVD inVE)
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    (inLD_d : Nat)
    (inLE_Bd : Trie ((ts : List Ty) × BoolL ts))
    (inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (Δ_d : List (List Ty))
    (hLd : LEnvWf Γ' Δ_d Δ' inLD_d outLD inLE_Bd inLE_Pd)
    (idx : Nat) (pbs : SimpPlanB) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    validateSpliceBlockFlat idx pbs inLD_d inLE_Bd bodies = true →
    bodies.wfCheck Γ Δ_d = true →
    LEnvWf Γ' (pushTypes sig Δ) Δ' (inLD + sig.length) outLD
      (sgpInsertTup inLD inLE_B (oneTrue idx sig))
      (sgpInsertTup inLD inLE_P
        (rewriteSpliceLabelsFlat idx pbs inVD inVE inLD_d inLE_Pd bodies))
  | _, .nil, hval, _ => by cases pbs <;> cases hval
  | ts :: sig', .cons b bs, hval, hwf => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases pbs with
    | nil => cases idx <;> cases hval
    | cons pb pbs' =>
      dsimp only [pushTypes, oneTrue, rewriteSpliceLabelsFlat, sgpInsertTup]
      cases idx with
      | zero =>
        have hbp : (true = true →
            ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
              VExtends Γ' Γc → LExtends Δ' Δc →
              checkArgs Γc (idxArgs Γc.length args) = true →
              (rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
                inLD_d inLE_Pd Γc.length Δc.length b).wfCheck Γc Δc = true) := by
          intro _ Γc Δc args hVext hLext hc
          have hV0 : VEnvWf Γ Γ' inVD Γ'.length inVE := hV.2.1 ▸ hV
          have hVc := (hV0.extend_out hVext).pushTup_args args hc
          have hLd0 : LEnvWf Γ' Δ_d Δ' inLD_d Δ'.length inLE_Bd inLE_Pd := hLd.2.1 ▸ hLd
          have hLdc := hLd0.ext hVext hLext
          exact rewriteExprFlat_wfCheck pb b hVc hLdc hval hwf.1
        have hL1 := hL.cons true (.splice fun ovd old args =>
          rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
            inLD_d inLE_Pd ovd old b) hbp
        rw [rewriteSpliceLabelsFlat_zero]
        dsimp only [pushTypes, oneTrue, sgpInsertTup]
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
          LEnvWf.push_dead sig' hL1
      | succ idx' =>
        have hL1 := hL.cons (ts := ts) false .dead (fun h => by cases h)
        rw [rewriteSpliceLabelsFlat_succ]
        dsimp only [pushTypes, oneTrue, sgpInsertTup]
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
          LEnvWf_push_splice hV hL1 inLD_d inLE_Bd inLE_Pd Δ_d hLd idx' pbs' bs hval hwf.2
termination_by sizeOf pbs

private theorem wfCheck_rewriteFilteredBlocks {rs : List Ty}
    (ks : List Bool) (pbs : SimpPlanB) {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    VEnvWf Γ Γ' inVD outVD inVE →
    LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P →
    validateFilteredBlocksFlat ks pbs inLD inLE_B tb = true →
    tb.wfCheck Γ Δ = true →
    (rewriteFilteredBlocksFlat ks pbs inVD inVE inLD inLE_P outVD outLD tb).wfCheck Γ' Δ' = true
  | _, .nil, _, _, _, _ => by
    cases ks <;> cases pbs <;> exact rfl
  | ts :: sig', .cons b bs, hV, hL, hval, hwf => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases ks with
    | nil =>
      rw [validateFilteredBlocksFlat_nil_ks] at hval; cases hval
    | cons k ks' =>
      cases pbs with
      | nil =>
        rw [validateFilteredBlocksFlat_cons_nil] at hval; cases hval
      | cons pb pbs' =>
        cases k with
        | true =>
          rw [validateFilteredBlocksFlat_cons_true] at hval
          simp only [Bool.and_eq_true] at hval
          rw [rewriteFilteredBlocksFlat_cons_true]
          dsimp only [TBlocks.wfCheck]; simp only [Bool.and_eq_true]
          exact ⟨rewriteExprFlat_wfCheck pb b (hV.pushTup_fresh ts) (hL.push_Vout ts) hval.1 hwf.1,
            wfCheck_rewriteFilteredBlocks ks' pbs' bs hV hL hval.2 hwf.2⟩
        | false =>
          rw [validateFilteredBlocksFlat_cons_false] at hval
          rw [rewriteFilteredBlocksFlat_cons_false]
          exact wfCheck_rewriteFilteredBlocks ks' pbs' bs hV hL hval hwf.2
termination_by sizeOf pbs
end

/-- `simplifyGroupWithPlanFlat` preserves `wfCheck`. -/
theorem simplifyGroupWithPlanFlat_wfCheck {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (simplifyGroupWithPlanFlat as plan tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [simplifyGroupWithPlanFlat]
  cases hval : validatePlanFlat plan 0 .empty tf
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwf
  · simp only [↓reduceIte]
    have hL0 : LEnvWf (rs := rs) (pushTypes as []) [] [] 0 0 .empty .empty :=
      ⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
    exact rewriteExprFlat_wfCheck plan tf (VEnvWf.init as) hL0 hval hwf

/-- `simplifyGroupPlanFlat` preserves `wfCheck`. -/
theorem simplifyGroupPlanFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (simplifyGroupPlanFlat as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [simplifyGroupPlanFlat]
  split
  · exact simplifyGroupWithPlanFlat_wfCheck _ tf hwf
  · exact hwf

/-! ## `callsOkTF` Preservation (`simplifyGroupPlanFlat_callsOk`) -/

private def LEnvCalls (a : List SigEntry) (e : List Sym) {rs : List Ty}
    (Δ : List (List Ty)) (inLD : Nat)
    (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)) : Prop :=
  Δ.length = inLD ∧
  ∀ (ts : List Ty) (j : Nat), j < Δ.length → listGet? Δ j = some ts →
    match sgpResolvePlanL inLD inLE ts j with
    | .splice body => ∀ ovd old args, PassFlatKit.callsOkTF a e (body ovd old args)
    | _ => True

private theorem LEnvCalls.cons (a : List SigEntry) (e : List Sym) {rs : List Ty}
    {Δ : List (List Ty)} {inLD : Nat} {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvCalls a e Δ inLD inLE) {ts : List Ty} (pl : PlanLFlat rs ts)
    (hpl : match pl with
      | .splice body => ∀ ovd old args, PassFlatKit.callsOkTF a e (body ovd old args)
      | _ => True) :
    LEnvCalls a e (ts :: Δ) (inLD + 1) (inLE.insert inLD ⟨ts, pl⟩) := by
  refine ⟨by rw [List.length_cons, hL.1], fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    dsimp only [sgpResolvePlanL]
    rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self]
    dsimp only
    cases hd : listTyDecEq ts ts with
    | isTrue eq => cases eq; exact hpl
    | isFalse hne => exact absurd rfl hne
  | succ i =>
    dsimp only [listGet?] at hget
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    have hprev := hL.2 ts' i hj hget
    have hne : inLD - 1 - i ≠ inLD := by have := hL.1; omega
    dsimp only [sgpResolvePlanL] at hprev ⊢
    rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega]
    rw [Trie.find?_insert_ne _ _ hne]
    exact hprev

private theorem LEnvCalls.push_dead (a : List SigEntry) (e : List Sym) {rs : List Ty}
    {Δ : List (List Ty)} {inLD : Nat} {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    (sig : List (List Ty)) →
    LEnvCalls a e Δ inLD inLE →
    LEnvCalls a e (pushTypes sig Δ) (inLD + sig.length)
      (sgpInsertTup inLD inLE (deadTupFlat sig))
  | [], hL => hL
  | _ :: sig, hL => by
    dsimp only [pushTypes, deadTupFlat, sgpInsertTup]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvCalls.push_dead a e sig (hL.cons a e .dead trivial)

private theorem LEnvCalls.push_filter (a : List SigEntry) (e : List Sym) {rs : List Ty}
    {Δ : List (List Ty)} {inLD : Nat} {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    (ks : List Bool) → (sig : List (List Ty)) → (Js : Tup KL (filterSig ks sig)) →
    LEnvCalls a e Δ inLD inLE →
    LEnvCalls a e (pushTypes sig Δ) (inLD + sig.length)
      (sgpInsertTup inLD inLE (expandKeepFlat ks sig Js))
  | _, [], _, hL => hL
  | [], _ :: sig, (), hL => by
    dsimp only [filterSig, pushTypes, expandKeepFlat, sgpInsertTup]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvCalls.push_dead a e sig (hL.cons a e .dead trivial)
  | true :: ks, _ :: sig, (j, js), hL => by
    dsimp only [filterSig, pushTypes, expandKeepFlat, sgpInsertTup]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvCalls.push_filter a e ks sig js (hL.cons a e (.keep j) trivial)
  | false :: ks, _ :: sig, js, hL => by
    dsimp only [filterSig, pushTypes, expandKeepFlat, sgpInsertTup]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvCalls.push_filter a e ks sig js (hL.cons a e .dead trivial)

private theorem callsOkBs_mkHltTBlocks {a : List SigEntry} {e : List Sym} {rs : List Ty} :
    (sig : List (List Ty)) → PassFlatKit.callsOkBs a e (mkHltTBlocks (rs := rs) sig)
  | [] => trivial
  | _ :: sig => ⟨trivial, callsOkBs_mkHltTBlocks sig⟩

mutual
private theorem callsOkTF_rewriteExprFlat {a : List SigEntry} {e : List Sym} {rs : List Ty} :
    (plan : SimpPlan) → (tf : TFlat rs) →
    {Γ : List Ty} → {Δ : List (List Ty)} →
    {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × Arg K t)} →
    {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)} →
    LEnvCalls a e Δ inLD inLE →
    tf.wfCheck Γ Δ = true →
    PassFlatKit.callsOkTF a e tf →
    PassFlatKit.callsOkTF a e (rewriteExprFlat plan inVD inVE inLD inLE outVD outLD tf)
  | .node1 pk, .let_ (ts := ts) _ k, Γ, _, _, _, _, _, _, _, hL, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact callsOkTF_rewriteExprFlat pk k hL hwf.2 hc
  | .node1 pk, .load _ _ k, Γ, _, _, _, _, _, _, _, hL, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact callsOkTF_rewriteExprFlat pk k hL hwf.2 hc
  | .node1 pk, .store _ _ k, Γ, _, _, _, _, _, _, _, hL, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact callsOkTF_rewriteExprFlat pk k hL hwf.2 hc
  | .node1 pk, .call _ _ _ k, Γ, _, _, _, _, _, _, _, hL, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact ⟨hc.1, callsOkTF_rewriteExprFlat pk k hL hwf.2 hc.2⟩
  | .node2 pt pe, .jnz _ t e', _, _, _, _, _, _, _, _, hL, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact ⟨callsOkTF_rewriteExprFlat pt t hL hwf.1.2 hc.1,
      callsOkTF_rewriteExprFlat pe e' hL hwf.2 hc.2⟩
  | .leaf, .jump (ts := ts) j _, _, Δ, _, _, inLD, _, _, inLE, hL, hwf, _ => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hget := checkJump_eq_true_iff.mp hwf.1
    have hpl := hL.2 ts j (listGet?_lt_len Δ hget) hget
    dsimp only [rewriteExprFlat]
    cases hres : sgpResolvePlanL inLD inLE ts j with
    | keep _ => exact trivial
    | dead => exact trivial
    | splice body => rw [hres] at hpl; exact hpl _ _ _
  | .leaf, .ret _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .leaf, .exit _ _, _, _, _, _, _, _, _, _, _, _, hc => hc
  | .leaf, .hlt, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group .unwrap _ pk, .group (sig := sig) _ k, _, _, _, _, _, _, _, _, hL, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact callsOkTF_rewriteExprFlat pk k (hL.push_dead a e sig) hwf.2 hc.2
  | .group (.splice idx) pbs pk, .group (sig := sig) bodies k, Γ, Δ, inVD, _, inLD, _, inVE, inLE,
      hL, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hLdead := hL.push_dead a e sig
    have hLspl := LEnvCalls_push_splice hL (inLD + sig.length)
      (sgpInsertTup inLD inLE (deadTupFlat sig)) (pushTypes sig Δ) hLdead
      inVD inVE idx pbs bodies hwf.1 hc.1
    exact callsOkTF_rewriteExprFlat pk k hLspl hwf.2 hc.2
  | .group (.filter keep) pbs pk, .group (sig := sig) bodies k, _, _, _, _, _, outLD, _, _,
      hL, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hLf := hL.push_filter a e keep sig (Tup.levels (filterSig keep sig) outLD)
    exact ⟨callsOkBs_rewriteFilteredBlocks keep pbs bodies hLf hwf.1 hc.1,
      callsOkTF_rewriteExprFlat pk k hLf hwf.2 hc.2⟩
  | .leaf, .let_ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node2 _ _, .let_ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group _ _ _, .let_ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .leaf, .load _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node2 _ _, .load _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group _ _ _, .load _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .leaf, .store _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node2 _ _, .store _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group _ _ _, .store _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .leaf, .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node2 _ _, .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group _ _ _, .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .leaf, .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node1 _, .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group _ _ _, .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node1 _, .jump _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node2 _ _, .jump _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group _ _ _, .jump _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node1 _, .ret _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node2 _ _, .ret _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group _ _ _, .ret _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node1 _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node2 _ _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group _ _ _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node1 _, .hlt, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node2 _ _, .hlt, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group _ _ _, .hlt, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .leaf, .group _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node1 _, .group _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .node2 _ _, .group _ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
termination_by p => sizeOf p

private theorem LEnvCalls_push_splice {a : List SigEntry} {e : List Sym} {rs : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)} {inLD : Nat}
    {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvCalls a e Δ inLD inLE)
    (inLD_d : Nat) (inLE_d : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (Δ_d : List (List Ty)) (hLd : LEnvCalls a e Δ_d inLD_d inLE_d)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (idx : Nat) (pbs : SimpPlanB) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    bodies.wfCheck Γ Δ_d = true → PassFlatKit.callsOkBs a e bodies →
    LEnvCalls a e (pushTypes sig Δ) (inLD + sig.length)
      (sgpInsertTup inLD inLE (rewriteSpliceLabelsFlat idx pbs inVD inVE inLD_d inLE_d bodies))
  | _, .nil, _, _ => hL
  | ts :: sig', .cons b bs, hwf, hc => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases pbs with
    | nil =>
      rw [rewriteSpliceLabelsFlat_nil]
      dsimp only [pushTypes, sgpInsertTup]
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
        LEnvCalls.push_dead a e sig' (hL.cons a e (ts := ts) .dead trivial)
    | cons pb pbs' =>
      cases idx with
      | zero =>
        have hpl : ∀ ovd old (args : Tup (Arg K) ts), PassFlatKit.callsOkTF a e
            (rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
              inLD_d inLE_d ovd old b) :=
          fun _ _ _ => callsOkTF_rewriteExprFlat pb b hLd hwf.1 hc.1
        have hL1 := hL.cons a e (.splice fun ovd old args =>
          rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
            inLD_d inLE_d ovd old b) hpl
        rw [rewriteSpliceLabelsFlat_zero]
        dsimp only [pushTypes, sgpInsertTup]
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
          LEnvCalls.push_dead a e sig' hL1
      | succ idx' =>
        have hL1 := hL.cons a e (ts := ts) .dead trivial
        rw [rewriteSpliceLabelsFlat_succ]
        dsimp only [pushTypes, sgpInsertTup]
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
          LEnvCalls_push_splice hL1 inLD_d inLE_d Δ_d hLd inVD inVE idx' pbs' bs hwf.2 hc.2
termination_by sizeOf pbs

private theorem callsOkBs_rewriteFilteredBlocks {a : List SigEntry} {e : List Sym} {rs : List Ty}
    (ks : List Bool) (pbs : SimpPlanB) {Γ : List Ty} {Δ : List (List Ty)}
    {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    LEnvCalls a e Δ inLD inLE →
    tb.wfCheck Γ Δ = true →
    PassFlatKit.callsOkBs a e tb →
    PassFlatKit.callsOkBs a e (rewriteFilteredBlocksFlat ks pbs inVD inVE inLD inLE outVD outLD tb)
  | _, .nil, _, _, _ => by
    cases ks <;> cases pbs <;> exact trivial
  | _ :: sig', .cons b bs, hL, hwf, hc => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases ks with
    | nil => cases pbs <;> exact trivial
    | cons k ks' =>
      cases pbs with
      | nil =>
        cases k
        · rw [rewriteFilteredBlocksFlat_nil_false]
          exact callsOkBs_mkHltTBlocks (filterSig ks' sig')
        · rw [rewriteFilteredBlocksFlat_nil_true]
          exact ⟨trivial, callsOkBs_mkHltTBlocks (filterSig ks' sig')⟩
      | cons pb pbs' =>
        cases k with
        | true =>
          rw [rewriteFilteredBlocksFlat_cons_true]
          exact ⟨callsOkTF_rewriteExprFlat pb b hL hwf.1 hc.1,
            callsOkBs_rewriteFilteredBlocks ks' pbs' bs hL hwf.2 hc.2⟩
        | false =>
          rw [rewriteFilteredBlocksFlat_cons_false]
          exact callsOkBs_rewriteFilteredBlocks ks' pbs' bs hL hwf.2 hc.2
termination_by sizeOf pbs
end

/-- `simplifyGroupWithPlanFlat` preserves `callsOkTF`. -/
theorem simplifyGroupWithPlanFlat_callsOkTF {a : List SigEntry} {e : List Sym}
    {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : PassFlatKit.callsOkTF a e tf) :
    PassFlatKit.callsOkTF a e (simplifyGroupWithPlanFlat as plan tf) := by
  dsimp only [simplifyGroupWithPlanFlat]
  split
  · have hL0 : LEnvCalls a e (rs := rs) [] 0 .empty :=
      ⟨rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
    exact callsOkTF_rewriteExprFlat plan tf hL0 hwf hc
  · exact hc

/-- `simplifyGroupPlanFlat` preserves `callsOkTF`. -/
theorem simplifyGroupPlanFlat_callsOkTF {a : List SigEntry} {e : List Sym}
    {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : PassFlatKit.callsOkTF a e tf) :
    PassFlatKit.callsOkTF a e (simplifyGroupPlanFlat as tf) := by
  dsimp only [simplifyGroupPlanFlat]
  split
  · exact simplifyGroupWithPlanFlat_callsOkTF _ tf hwf hc
  · exact hc

/-- `simplifyGroupPlanFlat` preserves `Expr.callsOk` on `denoteFunc`. -/
theorem simplifyGroupPlanFlat_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (tf : TFlat rs) (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : (denoteFunc (as := as) tf (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits) :
    (denoteFunc (as := as) (simplifyGroupPlanFlat as tf) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  rw [PassFlatKit.denoteFunc_callsOk_iff hwf] at hc
  rw [PassFlatKit.denoteFunc_callsOk_iff (simplifyGroupPlanFlat_wfCheck tf hwf)]
  exact simplifyGroupPlanFlat_callsOkTF tf hwf hc

/-! ## Weakest-Precondition Refinement (`rewriteExprFlat_wp`) -/

private def LEnvWp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (Γ' : List Ty) (vs' : List ((t : Ty) × Val t))
    (Δ Δ' : List (List Ty)) (inLD outLD : Nat)
    (inLE_B : Trie ((ts : List Ty) × BoolL ts))
    (inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (ls ls' : List ((ts : List Ty) × Cont ts)) : Prop :=
  Δ.length = inLD ∧ CtxTypes Δ ls ∧ Δ'.length = outLD ∧ CtxTypes Δ' ls' ∧
  ∀ (ts : List Ty) (j : Nat), j < Δ.length → listGet? Δ j = some ts →
    ∃ (b : Bool) (pl : PlanLFlat rs ts),
      inLE_B.find? (inLD - 1 - j) = some ⟨ts, b⟩ ∧
      inLE_P.find? (inLD - 1 - j) = some ⟨ts, pl⟩ ∧
      (b = true → match pl with
        | .dead => False
        | .keep outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts ∧
            lookupL ls' ts (outLD - 1 - outLbl) = lookupL ls ts j
        | .splice body =>
          ∀ (Γc : List Ty) (Δc : List (List Ty))
            (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
            (args : Tup (Arg K) ts) (args' : Tup (Arg Val) ts) (xs : Tup Val ts),
            CtxTypes Γc vsc → CtxTypes Δc lsc →
            VExtends Γ' Γc → VExtendsVal vs' vsc → LExtends Δ' Δc → LExtendsCont ls' lsc →
            checkArgs Γc (idxArgs Γc.length args) = true →
            denoteArgs vsc (idxArgs Γc.length args) = some args' →
            vals args' = xs →
            ∀ m, (match lookupL ls ts j with | some k => k xs m | none => False) →
              wp Γ₀ Q X (denote Val Cont (body Γc.length Δc.length args) vsc lsc) m)

private theorem LEnvWp.cons {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    {ts : List Ty} (b : Bool) (pl : PlanLFlat rs ts) (src : Cont ts)
    (hbp : b = true → match pl with
      | .dead => False
      | .keep outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts ∧
          lookupL ls' ts (outLD - 1 - outLbl) = some src
      | .splice body =>
        ∀ (Γc : List Ty) (Δc : List (List Ty))
          (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
          (args : Tup (Arg K) ts) (args' : Tup (Arg Val) ts) (xs : Tup Val ts),
          CtxTypes Γc vsc → CtxTypes Δc lsc →
          VExtends Γ' Γc → VExtendsVal vs' vsc → LExtends Δ' Δc → LExtendsCont ls' lsc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          denoteArgs vsc (idxArgs Γc.length args) = some args' →
          vals args' = xs →
          ∀ m, src xs m → wp Γ₀ Q X (denote Val Cont (body Γc.length Δc.length args) vsc lsc) m) :
    LEnvWp Γ₀ Q X Γ' vs' (ts :: Δ) Δ' (inLD + 1) outLD
      (inLE_B.insert inLD ⟨ts, b⟩) (inLE_P.insert inLD ⟨ts, pl⟩) (⟨ts, src⟩ :: ls) ls' := by
  refine ⟨by rw [List.length_cons, hL.1], .cons hL.2.1, hL.2.2.1, hL.2.2.2.1,
    fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨b, pl, ?_, ?_, fun hb => ?_⟩
    · rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self]
    · rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self]
    · have hlook0 : lookupL (⟨ts, src⟩ :: ls) ts 0 = some src := by
        dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self ts src
      have hbp' := hbp hb
      cases pl with
      | dead => exact hbp'
      | keep outLbl => refine ⟨hbp'.1, hbp'.2.1, hbp'.2.2.trans hlook0.symm⟩
      | splice body =>
        intro Γc Δc vsc lsc args args' xs hΓc hΔc hVe hVVe hLe hLLe hc hd hv m hm
        rw [hlook0] at hm
        exact hbp' Γc Δc vsc lsc args args' xs hΓc hΔc hVe hVVe hLe hLLe hc hd hv m hm
  | succ i =>
    dsimp only [listGet?] at hget
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    obtain ⟨b', pl', hfB, hfP, hbp'⟩ := hL.2.2.2.2 ts' i hj hget
    have hne : inLD - 1 - i ≠ inLD := by have := hL.1; omega
    refine ⟨b', pl', ?_, ?_, hbp'⟩
    · rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega]
      rw [Trie.find?_insert_ne _ _ hne]
      exact hfB
    · rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega]
      rw [Trie.find?_insert_ne _ _ hne]
      exact hfP

private theorem LEnvWp.ext {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' Γc : List Ty} {vs' vsc : List ((t : Ty) × Val t)}
    {Δ Δ' Δc : List (List Ty)} {inLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {ls ls' lsc : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLE_B inLE_P ls ls')
    (_hΓc : CtxTypes Γc vsc) (hΔc : CtxTypes Δc lsc)
    (hVe : VExtends Γ' Γc) (hVVe : VExtendsVal vs' vsc)
    (hLe : LExtends Δ' Δc) (hLLe : LExtendsCont ls' lsc) :
    LEnvWp Γ₀ Q X Γc vsc Δ Δc inLD Δc.length inLE_B inLE_P ls lsc := by
  have hlen' : Δ'.length = ls'.length := ctxTypes_len_eq hL.2.2.2.1
  have hlenc : Δc.length = lsc.length := ctxTypes_len_eq hΔc
  refine ⟨hL.1, hL.2.1, rfl, hΔc, fun ts j hj hget => ?_⟩
  obtain ⟨b, pl, hfB, hfP, hbp⟩ := hL.2.2.2.2 ts j hj hget
  refine ⟨b, pl, hfB, hfP, fun hb => ?_⟩
  have hbp1 := hbp hb
  cases pl with
  | dead => exact hbp1
  | keep outLbl =>
    have h1 := hbp1
    rw [hL.2.2.1] at h1
    refine ⟨Nat.lt_of_lt_of_le h1.1 hLe.1, (hLe.2 outLbl h1.1).trans h1.2.1, ?_⟩
    have hlookEq : lookupL lsc ts (Δc.length - 1 - outLbl) =
        lookupL ls' ts (Δ'.length - 1 - outLbl) := by
      dsimp only [lookupL]
      rw [hlenc, hlen', hLLe.2 outLbl (hlen' ▸ h1.1)]
    exact hlookEq.trans h1.2.2
  | splice body =>
    intro Γ2 Δ2 vs2 ls2 args args' xs hΓ2 hΔ2 hV2 hVV2 hL2 hLL2 hc hd hv m hm
    exact hbp1 Γ2 Δ2 vs2 ls2 args args' xs hΓ2 hΔ2
      (hVe.trans hV2) (hVVe.trans hVV2) (hLe.trans hL2) (hLLe.trans hLL2) hc hd hv m hm

private def tupTrue : (sig : List (List Ty)) → Tup Cont sig
  | [] => ()
  | _ :: sig => (fun _ _ => True, tupTrue sig)

private theorem pureTrue_closed (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    Closed Γ₀ Q X (denoteB Val Cont tb vs ls) (tupTrue sig)
  | _, .nil => trivial
  | _, .cons _ bs => ⟨fun _ _ _ => trivial, pureTrue_closed Γ₀ Q X vs ls bs⟩

private def filterSrcTup :
    (ks : List Bool) → (sig : List (List Ty)) → Tup Cont (filterSig ks sig) → Tup Cont sig
  | _, [], () => ()
  | [], _ :: sig, () => (fun _ _ => True, tupTrue sig)
  | true :: ks, _ :: sig, (j, js) => (j, filterSrcTup ks sig js)
  | false :: ks, _ :: sig, js => (fun _ _ => True, filterSrcTup ks sig js)

private theorem LEnvWp.push_Vout {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    (hΓ' : CtxTypes Γ' vs') {ts : List Ty} (xs : Tup Val ts) :
    LEnvWp Γ₀ Q X (pushTypes ts Γ') (pushTup xs vs') Δ Δ' inLD outLD inLE_B inLE_P ls ls' := by
  have hL0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLE_B inLE_P ls ls' := hL.2.2.1 ▸ hL
  simpa [hL.2.2.1] using
    hL0.ext (ctxTypes_pushTup hΓ' xs) hL.2.2.2.1
      (VExtends.pushTypes_right ts Γ') (VExtendsVal.pushTup_right xs vs')
      (LExtends.refl Δ') (LExtendsCont.refl ls')

private theorem LEnvWp.push_dead {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} :
    (sig : List (List Ty)) → (Js : Tup Cont sig) →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls' →
    LEnvWp Γ₀ Q X Γ' vs' (pushTypes sig Δ) Δ' (inLD + sig.length) outLD
      (sgpInsertTup inLD inLE_B (allFalse sig))
      (sgpInsertTup inLD inLE_P (deadTupFlat sig))
      (pushTup Js ls) ls'
  | [], (), hL => hL
  | ts :: sig, (j, js), hL => by
    dsimp only [pushTypes, allFalse, deadTupFlat, sgpInsertTup, pushTup]
    have hL1 := hL.cons (ts := ts) false .dead j (fun h => by cases h)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvWp.push_dead sig js hL1

private theorem LEnvWp.push_filter {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)} (hΓ' : CtxTypes Γ' vs')
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} :
    (ks : List Bool) → (sig : List (List Ty)) → (Js' : Tup Cont (filterSig ks sig)) →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls' →
    LEnvWp Γ₀ Q X Γ' vs' (pushTypes sig Δ) (pushTypes (filterSig ks sig) Δ')
      (inLD + sig.length) (outLD + (filterSig ks sig).length)
      (sgpInsertTup inLD inLE_B (boolTup ks sig))
      (sgpInsertTup inLD inLE_P (expandKeepFlat ks sig (Tup.levels (filterSig ks sig) outLD)))
      (pushTup (filterSrcTup ks sig Js') ls) (pushTup Js' ls')
  | _, [], (), hL => hL
  | [], ts :: sig, (), hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, filterSrcTup,
      sgpInsertTup, pushTup]
    have hL1 := hL.cons (ts := ts) false .dead (fun _ _ => True) (fun h => by cases h)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvWp.push_dead sig (tupTrue sig) hL1
  | true :: ks, ts :: sig, (j', js'), hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, filterSrcTup,
      sgpInsertTup, pushTup]
    have hL0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLE_B inLE_P ls ls' := hL.2.2.1 ▸ hL
    have hL1 : LEnvWp Γ₀ Q X Γ' vs' Δ (ts :: Δ') inLD (outLD + 1)
        inLE_B inLE_P ls (⟨ts, j'⟩ :: ls') := by
      simpa [hL.2.2.1, Nat.add_comm 1 outLD] using
        hL0.ext hΓ' (.cons hL.2.2.2.1) (VExtends.refl Γ') (VExtendsVal.refl vs')
          (LExtends.cons_right ts Δ') (LExtendsCont.cons_right j' ls')
    have hL2 := hL1.cons true (.keep outLD) j' (fun _ => by
      refine ⟨Nat.lt_succ_self _, ?_, ?_⟩
      · rw [Nat.add_sub_cancel, Nat.sub_self]; rfl
      · dsimp only [lookupL]
        rw [Nat.add_sub_cancel, Nat.sub_self, listGet?]
        exact PassFlatKit.castListTy_self ts j')
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length,
      Nat.add_comm 1 (filterSig ks sig).length] using LEnvWp.push_filter hΓ' ks sig js' hL2
  | false :: ks, ts :: sig, js', hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, filterSrcTup,
      sgpInsertTup, pushTup]
    have hL1 := hL.cons (ts := ts) false .dead (fun _ _ => True) (fun h => by cases h)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig.length] using
      LEnvWp.push_filter hΓ' ks sig js' hL1

private def spliceSrcTupFlat (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (Γ' : List Ty) (vs' : List ((t : Ty) × Val t))
    (Δ' : List (List Ty)) (ls' : List ((ts : List Ty) × Cont ts))
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD_d : Nat) (inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (idx : Nat) (pbs : SimpPlanB) :
    {sig : List (List Ty)} → TBlocks rs sig → Tup Cont sig
  | _, .nil => ()
  | ts :: sig', .cons b bs =>
    match idx, pbs with
    | 0, .cons pb _ =>
      (fun (xs : Tup Val ts) (m : Mem 64) =>
        ∀ (Γc : List Ty) (Δc : List (List Ty))
          (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
          (args : Tup (Arg K) ts) (args' : Tup (Arg Val) ts),
          CtxTypes Γc vsc → CtxTypes Δc lsc →
          VExtends Γ' Γc → VExtendsVal vs' vsc → LExtends Δ' Δc → LExtendsCont ls' lsc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          denoteArgs vsc (idxArgs Γc.length args) = some args' →
          vals args' = xs →
          wp Γ₀ Q X
            (denote Val Cont
              (rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
                inLD_d inLE_Pd Γc.length Δc.length b) vsc lsc) m,
       tupTrue sig')
    | idx' + 1, .cons _ pbs' =>
      (fun _ _ => True,
       spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE inLD_d inLE_Pd idx' pbs' bs)
    | _, .nil => (fun _ _ => True, tupTrue sig')

private theorem denoteArg_eq_of_checkArg_isSome {V : Ty → Type} {Γ : List Ty}
    {vs : List ((t : Ty) × V t)} (hΓ : CtxTypes Γ vs) {t : Ty} {a : Arg K t}
    (hc : checkArg Γ t a = true) :
    ∃ a' : Arg V t, denoteArg vs a = some a' :=
  Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hc)

private theorem denoteArgs_eq_of_checkArgs_isSome {V : Ty → Type} {Γ : List Ty}
    {vs : List ((t : Ty) × V t)} (hΓ : CtxTypes Γ vs) {ts : List Ty} {args : Tup (Arg K) ts}
    (hc : checkArgs Γ args = true) :
    ∃ args' : Tup (Arg V) ts, denoteArgs vs args = some args' :=
  Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hc)

private theorem LEnvWp_push_splice (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    (inLD_d : Nat) (inLE_Bd : Trie ((ts : List Ty) × BoolL ts))
    (inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (Δ_d : List (List Ty)) (ls_d : List ((ts : List Ty) × Cont ts))
    (hLd : LEnvWp Γ₀ Q X Γ' vs' Δ_d Δ' inLD_d outLD inLE_Bd inLE_Pd ls_d ls')
    (idx : Nat) (pbs : SimpPlanB) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    validateSpliceBlockFlat idx pbs inLD_d inLE_Bd bodies = true →
    bodies.wfCheck Γ Δ_d = true →
    LEnvWp Γ₀ Q X Γ' vs' (pushTypes sig Δ) Δ' (inLD + sig.length) outLD
      (sgpInsertTup inLD inLE_B (oneTrue idx sig))
      (sgpInsertTup inLD inLE_P (rewriteSpliceLabelsFlat idx pbs inVD inVE inLD_d inLE_Pd bodies))
      (pushTup (spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE inLD_d inLE_Pd idx pbs bodies)
        ls) ls'
  | _, .nil, hval, _ => by cases pbs <;> cases hval
  | ts :: sig', .cons b bs, hval, hwf => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases pbs with
    | nil => cases idx <;> cases hval
    | cons pb pbs' =>
      dsimp only [pushTypes, oneTrue, rewriteSpliceLabelsFlat, spliceSrcTupFlat, sgpInsertTup,
        pushTup]
      cases idx with
      | zero =>
        let src : Cont ts := fun xs m =>
          ∀ (Γc : List Ty) (Δc : List (List Ty))
            (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
            (args : Tup (Arg K) ts) (args' : Tup (Arg Val) ts),
            CtxTypes Γc vsc → CtxTypes Δc lsc →
            VExtends Γ' Γc → VExtendsVal vs' vsc → LExtends Δ' Δc → LExtendsCont ls' lsc →
            checkArgs Γc (idxArgs Γc.length args) = true →
            denoteArgs vsc (idxArgs Γc.length args) = some args' →
            vals args' = xs →
            wp Γ₀ Q X
              (denote Val Cont
                (rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
                  inLD_d inLE_Pd Γc.length Δc.length b) vsc lsc) m
        have hL1 := hL.cons true (.splice fun ovd old args =>
          rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
            inLD_d inLE_Pd ovd old b) src (fun _ Γc Δc vsc lsc args args' xs
              hΓc hΔc hVe hVVe hLe hLLe hc hd hv m hm => by
                exact hm Γc Δc vsc lsc args args' hΓc hΔc hVe hVVe hLe hLLe hc hd hv)
        rw [rewriteSpliceLabelsFlat_zero]
        dsimp only [pushTypes, oneTrue, spliceSrcTupFlat, sgpInsertTup, pushTup]
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
          LEnvWp.push_dead sig' (tupTrue sig') hL1
      | succ idx' =>
        have hL1 := hL.cons (ts := ts) false .dead (fun _ _ => True) (fun h => by cases h)
        rw [rewriteSpliceLabelsFlat_succ]
        dsimp only [pushTypes, oneTrue, spliceSrcTupFlat, sgpInsertTup, pushTup]
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
          LEnvWp_push_splice Γ₀ Q X hV hL1 inLD_d inLE_Bd inLE_Pd Δ_d ls_d hLd idx' pbs' bs
            hval hwf.2
termination_by sizeOf pbs

private theorem lt_sizeOf_node1 (pk : SimpPlan) : sizeOf pk < sizeOf (SimpPlan.node1 pk) := by
  decreasing_tactic

private theorem lt_sizeOf_node2_l (pt pe : SimpPlan) :
    sizeOf pt < sizeOf (SimpPlan.node2 pt pe) := by
  decreasing_tactic

private theorem lt_sizeOf_node2_r (pt pe : SimpPlan) :
    sizeOf pe < sizeOf (SimpPlan.node2 pt pe) := by
  decreasing_tactic

private theorem lt_sizeOf_group_k (act : GroupAct) (pbs : SimpPlanB) (pk : SimpPlan) :
    sizeOf pk < sizeOf (SimpPlan.group act pbs pk) := by
  decreasing_tactic

private theorem lt_sizeOf_group_bs (act : GroupAct) (pbs : SimpPlanB) (pk : SimpPlan) :
    sizeOf pbs < sizeOf (SimpPlan.group act pbs pk) := by
  decreasing_tactic

private theorem lt_sizeOf_cons_h (pb : SimpPlan) (pbs : SimpPlanB) :
    sizeOf pb < sizeOf (SimpPlanB.cons pb pbs) := by
  decreasing_tactic

private theorem lt_sizeOf_cons_t (pb : SimpPlan) (pbs : SimpPlanB) :
    sizeOf pbs < sizeOf (SimpPlanB.cons pb pbs) := by
  decreasing_tactic

mutual
private theorem rewriteExprFlat_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (plan : SimpPlan) → (tf : TFlat rs) →
    {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} →
    {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × Arg K t)} →
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)} →
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)} →
    {vs vs' : List ((t : Ty) × Val t)} →
    {ls ls' : List ((ts : List Ty) × Cont ts)} →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls' →
    validatePlanFlat plan inLD inLE_B tf = true →
    tf.wfCheck Γ Δ = true →
    ∀ m, wp Γ₀ Q X (denote Val Cont tf vs ls) m →
      wp Γ₀ Q X
        (denote Val Cont (rewriteExprFlat plan inVD inVE inLD inLE_P outVD outLD tf) vs' ls') m
  | .node1 pk, .let_ (ts := ts) (.mk code args) k, _, _, _, _, inVD, outVD, inLD, outLD,
      inVE, inLE_B, inLE_P, vs, vs', ls, ls', hV, hL, hval, hwf, m, h => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
    obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf.1 args' hda
    dsimp only [rewriteExprFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']
    dsimp only [wp, Op.wp] at h ⊢
    rw [hv]
    refine OpCode.wp_mono code _ (fun xs hxs => ?_) h
    exact rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh xs) (hL.push_Vout hV.2.2.2.1 xs)
      hval hwf.2 m hxs
  | .node1 pk, .load t a k, _, _, _, _, inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      vs, vs', ls, ls', hV, hL, hval, hwf, m, h => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    obtain ⟨a', hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1
    obtain ⟨a'', hda', hv⟩ := denoteArg_sgpResolveArg_val hV hwf.1 a' hda
    dsimp only [rewriteExprFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']
    dsimp only [wp] at h ⊢
    rw [hv]
    rcases h with ⟨v, hvload, hk⟩
    refine ⟨v, hvload, ?_⟩
    simpa only [pushTypes, pushTup, Tup.levels, toArgTup, List.length_singleton, Nat.zero_add] using
      rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh (ts := [t]) (v, ()))
        (hL.push_Vout hV.2.2.2.1 (ts := [t]) (v, ())) hval hwf.2 m hk
  | .node1 pk, .store v a k, _, _, _, _, inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      vs, vs', ls, ls', hV, hL, hval, hwf, m, h => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    obtain ⟨v', hdv⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
    obtain ⟨a', hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.2
    obtain ⟨v'', hdv', hvv⟩ := denoteArg_sgpResolveArg_val hV hwf.1.1 v' hdv
    obtain ⟨a'', hda', hva⟩ := denoteArg_sgpResolveArg_val hV hwf.1.2 a' hda
    dsimp only [rewriteExprFlat, denote] at h ⊢
    rw [hdv, hda] at h; rw [hdv', hda']
    dsimp only [wp] at h ⊢
    rw [hvv, hva]
    exact ⟨h.1, rewriteExprFlat_wp Γ₀ Q X pk k hV hL hval hwf.2 _ h.2⟩
  | .node1 pk, .call f bs args k, _, _, _, _, inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      vs, vs', ls, ls', hV, hL, hval, hwf, m, h => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
    obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf.1 args' hda
    dsimp only [rewriteExprFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']
    dsimp only [wp] at h ⊢
    rw [hv]
    rcases h with ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hG, fun r m' hr =>
      rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh r) (hL.push_Vout hV.2.2.2.1 r)
        hval hwf.2 m' (hP r m' hr), hE⟩
  | .node2 pt pe, .jnz c t e, _, _, _, _, inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      vs, vs', ls, ls', hV, hL, hval, hwf, m, h => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hval hwf
    obtain ⟨c', hdc⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
    obtain ⟨c'', hdc', hv⟩ := denoteArg_sgpResolveArg_val hV hwf.1.1 c' hdc
    dsimp only [rewriteExprFlat, denote] at h ⊢
    rw [hdc] at h; rw [hdc']
    dsimp only [wp] at h ⊢
    rw [hv]
    exact ⟨fun ht => rewriteExprFlat_wp Γ₀ Q X pt t hV hL hval.1 hwf.1.2 m (h.1 ht),
           fun he => rewriteExprFlat_wp Γ₀ Q X pe e hV hL hval.2 hwf.2 m (h.2 he)⟩
  | .leaf, .jump (ts := ts) j args, Γ, Γ', Δ, Δ', inVD, outVD, inLD, outLD, inVE, inLE_B, inLE_P,
      vs, vs', ls, ls', hV, hL, hval, hwf, m, h => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    have hget := checkJump_eq_true_iff.mp hwf.1
    obtain ⟨j', hj⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hL.2.1 hwf.1)
    obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.2
    obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf.2 args' hda
    dsimp only [denote] at h; rw [hj, hda] at h; dsimp only [wp] at h
    obtain ⟨b, pl, hfB, hfP, hbp⟩ := hL.2.2.2.2 ts j (listGet?_lt_len Δ hget) hget
    have hbTrue : b = true := by
      dsimp only [sgpResolveBoolL] at hval; rw [hfB] at hval
      dsimp only at hval
      cases hd : listTyDecEq ts ts with
      | isTrue _ => rw [hd] at hval; exact hval
      | isFalse hne => exact absurd rfl hne
    have hbp' := hbp hbTrue
    have hpl : sgpResolvePlanL inLD inLE_P ts j = pl := by
      dsimp only [sgpResolvePlanL]; rw [hfP]; dsimp only
      cases hd : listTyDecEq ts ts with
      | isTrue eq => cases eq; rfl
      | isFalse hne => exact absurd rfl hne
    dsimp only [rewriteExprFlat]; rw [hpl]
    cases pl with
    | dead => exact False.elim hbp'
    | keep outLbl =>
      have hj' : lookupL ls' ts (outLD - 1 - outLbl) = some j' := hbp'.2.2.trans hj
      dsimp only [denote]; rw [hj', hda']; dsimp only [wp]; rw [hv]; exact h
    | splice body =>
      have hcArgs := checkArgs_sgpResolveArgs hV.wf hwf.2
      rw [← hV.2.2.1, ← hL.2.2.1]
      rw [← hV.2.2.1] at hcArgs hda'
      have hm : match lookupL ls ts j with | some k => k (vals args') m | none => False := by
        rw [hj]; exact h
      exact hbp' Γ' Δ' vs' ls' (flattenArgs (sgpResolveArgs inVD inVE args)) args'' (vals args')
        hV.2.2.2.1 hL.2.2.2.1 (VExtends.refl Γ') (VExtendsVal.refl vs')
        (LExtends.refl Δ') (LExtendsCont.refl ls') hcArgs hda' hv m hm
  | .leaf, .ret vs0, _, _, _, _, inVD, outVD, _, _, inVE, _, _, vs, vs', _, _,
      hV, _, _, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf
    obtain ⟨vs1, hdv⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
    obtain ⟨vs2, hdv', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf vs1 hdv
    dsimp only [rewriteExprFlat, denote] at h ⊢
    rw [hdv] at h; rw [hdv']; dsimp only [wp] at h ⊢; rw [hv]; exact h
  | .leaf, .exit f args, _, _, _, _, inVD, outVD, _, _, inVE, _, _, vs, vs', _, _,
      hV, _, _, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf
    obtain ⟨args1, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
    obtain ⟨args2, hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf args1 hda
    dsimp only [rewriteExprFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]; exact h
  | .leaf, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | .group .unwrap _ pk, .group (sig := sig) bodies k, _, _, _, _, _, _, _, _, _, _, _,
      vs, _, ls, _, hV, hL, hval, hwf, m, h => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hwf
    dsimp only [rewriteExprFlat]
    dsimp only [denote, wp] at h
    have hClosed :
        Closed Γ₀ Q X (denoteB Val Cont bodies vs (pushTup (tupTrue sig) ls)) (tupTrue sig) :=
      pureTrue_closed Γ₀ Q X vs (pushTup (tupTrue sig) ls) bodies
    exact rewriteExprFlat_wp Γ₀ Q X pk k hV (hL.push_dead sig (tupTrue sig)) hval hwf.2 m
      (h (tupTrue sig) hClosed)
  | .group (.splice idx) pbs pk, .group (sig := sig) bodies k, Γ, Γ', Δ, Δ', inVD, outVD,
      inLD, outLD, inVE, inLE_B, inLE_P, vs, vs', ls, ls', hV, hL, hval, hwf, m, h => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hval hwf
    dsimp only [rewriteExprFlat]
    dsimp only [denote, wp] at h
    let inLE_Bd := sgpInsertTup inLD inLE_B (allFalse sig)
    let inLE_Pd := sgpInsertTup inLD inLE_P (deadTupFlat sig)
    let Js := spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE (inLD + sig.length) inLE_Pd
      idx pbs bodies
    have hLdead := hL.push_dead sig Js
    have hClosed := spliceSrcTupFlat_closed Γ₀ Q X hV hL (inLD + sig.length) inLE_Bd inLE_Pd
      (pushTypes sig Δ) (pushTup Js ls) hLdead idx pbs bodies hval.1 hwf.1
    have hLspl := LEnvWp_push_splice Γ₀ Q X hV hL (inLD + sig.length) inLE_Bd inLE_Pd
      (pushTypes sig Δ) (pushTup Js ls) hLdead idx pbs bodies hval.1 hwf.1
    exact rewriteExprFlat_wp Γ₀ Q X pk k hV hLspl hval.2 hwf.2 m (h Js hClosed)
  | .group (.filter keep) pbs pk, .group (sig := sig) bodies k, Γ, Γ', Δ, Δ', inVD, outVD,
      inLD, outLD, inVE, inLE_B, inLE_P, vs, vs', ls, ls', hV, hL, hval, hwf, m, h => by
    dsimp only [validatePlanFlat, TFlat.wfCheck] at hval hwf
    simp only [Bool.and_eq_true] at hval hwf
    dsimp only [rewriteExprFlat, denote, wp] at h ⊢
    intro Js' hClosed'
    let Js := filterSrcTup keep sig Js'
    have hLf := hL.push_filter hV.2.2.2.1 keep sig Js'
    have hClosed := filterSrcTup_closed Γ₀ Q X keep pbs bodies hV hLf Js' hval.1 hwf.1 hClosed'
    exact rewriteExprFlat_wp Γ₀ Q X pk k hV hLf hval.2 hwf.2 m (h Js hClosed)
  | .leaf, .let_ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node2 _ _, .let_ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .group _ _ _, .let_ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .leaf, .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node2 _ _, .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .group _ _ _, .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .leaf, .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node2 _ _, .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .group _ _ _, .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .leaf, .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node2 _ _, .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .group _ _ _, .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .leaf, .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node1 _, .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .group _ _ _, .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node1 _, .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node2 _ _, .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .group _ _ _, .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node1 _, .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node2 _ _, .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .group _ _ _, .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node1 _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node2 _ _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .group _ _ _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node1 _, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node2 _ _, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .group _ _ _, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .leaf, .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node1 _, .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | .node2 _ _, .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
termination_by p => sizeOf p
decreasing_by all_goals first
  | exact lt_sizeOf_node1 _
  | exact lt_sizeOf_node2_l _ _
  | exact lt_sizeOf_node2_r _ _
  | exact lt_sizeOf_group_k _ _ _
  | exact lt_sizeOf_group_bs _ _ _
  | exact lt_sizeOf_cons_h _ _
  | exact lt_sizeOf_cons_t _ _

private theorem spliceSrcTupFlat_closed (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    (inLD_d : Nat) (inLE_Bd : Trie ((ts : List Ty) × BoolL ts))
    (inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (Δ_d : List (List Ty)) (ls_d : List ((ts : List Ty) × Cont ts))
    (hLd : LEnvWp Γ₀ Q X Γ' vs' Δ_d Δ' inLD_d outLD inLE_Bd inLE_Pd ls_d ls')
    (idx : Nat) (pbs : SimpPlanB) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    validateSpliceBlockFlat idx pbs inLD_d inLE_Bd bodies = true →
    bodies.wfCheck Γ Δ_d = true →
    Closed Γ₀ Q X (denoteB Val Cont bodies vs ls_d)
      (spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE inLD_d inLE_Pd idx pbs bodies)
  | _, .nil, hval, _ => by cases pbs <;> cases hval
  | ts :: sig', .cons b bs, hval, hwf => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases hpbs : pbs with
    | nil => rw [hpbs] at hval; cases idx <;> cases hval
    | cons pb pbs' =>
      rw [hpbs] at hval
      dsimp only [denoteB, spliceSrcTupFlat]
      cases idx with
      | zero =>
        refine ⟨fun xs m hw Γc Δc vsc lsc args args' hΓc hΔc hVe hVVe hLe hLLe hc hd hv => ?_,
          pureTrue_closed Γ₀ Q X vs ls_d bs⟩
        subst hv
        have hV0 : VEnvOk Γ Γ' inVD Γ'.length inVE vs vs' := hV.2.2.1 ▸ hV
        have hVc := (hV0.extend_out hΓc hVe hVVe).pushTup_args args args' hc hd
        have hLd0 : LEnvWp Γ₀ Q X Γ' vs' Δ_d Δ' inLD_d Δ'.length inLE_Bd inLE_Pd ls_d ls' :=
          hLd.2.2.1 ▸ hLd
        have hLdc := hLd0.ext hΓc hΔc hVe hVVe hLe hLLe
        exact rewriteExprFlat_wp Γ₀ Q X pb b hVc hLdc hval hwf.1 m hw
      | succ idx' =>
        exact ⟨fun _ _ _ => trivial,
          spliceSrcTupFlat_closed Γ₀ Q X hV hL inLD_d inLE_Bd inLE_Pd Δ_d ls_d hLd
            idx' pbs' bs hval hwf.2⟩
termination_by sizeOf pbs
decreasing_by all_goals (try rw [hpbs]); first
  | exact lt_sizeOf_node1 _
  | exact lt_sizeOf_node2_l _ _
  | exact lt_sizeOf_node2_r _ _
  | exact lt_sizeOf_group_k _ _ _
  | exact lt_sizeOf_group_bs _ _ _
  | exact lt_sizeOf_cons_h _ _
  | exact lt_sizeOf_cons_t _ _

private theorem filterSrcTup_closed (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (ks : List Bool) (pbs : SimpPlanB) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls' →
    (Js' : Tup Cont (filterSig ks sig)) →
    validateFilteredBlocksFlat ks pbs inLD inLE_B tb = true →
    tb.wfCheck Γ Δ = true →
    Closed Γ₀ Q X
      (denoteB Val Cont (rewriteFilteredBlocksFlat ks pbs inVD inVE inLD inLE_P outVD outLD tb)
        vs' ls') Js' →
    Closed Γ₀ Q X (denoteB Val Cont tb vs ls) (filterSrcTup ks sig Js')
  | _, .nil, _, _, _, _, _, _ => trivial
  | ts :: sig', .cons b bs, hV, hL, Js', hval, hwf, hClosed' => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases ks with
    | nil => rw [validateFilteredBlocksFlat_nil_ks] at hval; cases hval
    | cons k ks' =>
      cases hpbs : pbs with
      | nil => rw [hpbs] at hval; rw [validateFilteredBlocksFlat_cons_nil] at hval; cases hval
      | cons pb pbs' =>
        rw [hpbs] at hval hClosed'
        cases k with
        | true =>
          rcases Js' with ⟨j', js'⟩
          rw [validateFilteredBlocksFlat_cons_true] at hval
          simp only [Bool.and_eq_true] at hval
          rw [rewriteFilteredBlocksFlat_cons_true] at hClosed'
          dsimp only [denoteB, filterSrcTup, Closed] at hClosed' ⊢
          refine ⟨fun xs m' hb => ?_,
            filterSrcTup_closed Γ₀ Q X ks' pbs' bs hV hL js' hval.2 hwf.2 hClosed'.2⟩
          exact hClosed'.1 xs m' (rewriteExprFlat_wp Γ₀ Q X pb b
            (hV.pushTup_fresh xs) (hL.push_Vout hV.2.2.2.1 xs) hval.1 hwf.1 m' hb)
        | false =>
          rw [validateFilteredBlocksFlat_cons_false] at hval
          rw [rewriteFilteredBlocksFlat_cons_false] at hClosed'
          dsimp only [denoteB, filterSrcTup, Closed] at hClosed' ⊢
          exact ⟨fun _ _ _ => trivial,
            filterSrcTup_closed Γ₀ Q X ks' pbs' bs hV hL Js' hval hwf.2 hClosed'⟩
termination_by sizeOf pbs
decreasing_by all_goals (try rw [hpbs]); first
  | exact lt_sizeOf_node1 _
  | exact lt_sizeOf_node2_l _ _
  | exact lt_sizeOf_node2_r _ _
  | exact lt_sizeOf_group_k _ _ _
  | exact lt_sizeOf_group_bs _ _ _
  | exact lt_sizeOf_cons_h _ _
  | exact lt_sizeOf_cons_t _ _
end

/-- `simplifyGroupWithPlanFlat` refines `Func.wp` on `denoteFunc`. -/
theorem simplifyGroupWithPlanFlat_spec {Γ : Env} {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (hwp : Func.wp Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.wp Γ (denoteFunc (as := as) (simplifyGroupWithPlanFlat as plan tf)) xs m Q X := by
  dsimp only [simplifyGroupWithPlanFlat]
  cases hval : validatePlanFlat plan 0 .empty tf
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwp
  · simp only [↓reduceIte]
    dsimp only [Func.wp, denoteFunc] at hwp ⊢
    have hL0 : LEnvWp Γ Q X (pushTypes as []) (pushTup xs []) [] [] 0 0 .empty .empty [] [] :=
      ⟨rfl, .nil, rfl, .nil, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
    exact rewriteExprFlat_wp Γ Q X plan tf (VEnvOk.init xs) hL0 hval hwf m hwp

/-- `simplifyGroupPlanFlat` refines `Func.wp` on `denoteFunc`. -/
theorem simplifyGroupPlanFlat_spec {Γ : Env} {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (hwp : Func.wp Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.wp Γ (denoteFunc (as := as) (simplifyGroupPlanFlat as tf)) xs m Q X := by
  dsimp only [simplifyGroupPlanFlat]
  split
  · exact simplifyGroupWithPlanFlat_spec _ tf hwf xs m Q X hwp
  · exact hwp

end SgpImpl

open SgpImpl

/-- `Func.simplifyGroupWithPlan` produces a well-formed PHOAS function when input is well-formed. -/
theorem Func.simplifyGroupWithPlan_wf {as rs : List Ty} (plan : SimpPlan) {f : Func as rs}
    (hf : f.Wf) : (Func.simplifyGroupWithPlan plan f).Wf := by
  dsimp only [Func.simplifyGroupWithPlan]
  split
  · exact Func.wf_of_denote _ rfl
  · exact hf

/-- `Func.simplifyGroupWithPlan` refines function contracts. -/
theorem Func.simplifyGroupWithPlan_spec {as rs : List Ty} (plan : SimpPlan) {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.simplifyGroupWithPlan plan f) xs m Q X := by
  dsimp only [Func.simplifyGroupWithPlan]
  cases hval : validatePlanFlat plan 0 .empty (reifyFunc f)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
  · simp only [↓reduceIte]
    have hwf := PassFlatKit.reifyFunc_wfCheck hf
    have hren : Func.spec Γ (denoteFunc (as := as) (reifyFunc f)) xs m Q X :=
      Func.renorm_spec hf h
    have hsw := simplifyGroupWithPlanFlat_spec plan (reifyFunc f) hwf xs m Q X hren
    dsimp only [simplifyGroupWithPlanFlat] at hsw
    rw [hval] at hsw
    exact hsw

/-- `Func.simplifyGroupPlan` always produces a well-formed PHOAS function. -/
theorem Func.simplifyGroupPlan_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.simplifyGroupPlan f).Wf :=
  Func.wf_of_denote _ rfl

/-- `Func.simplifyGroupPlan` refines function contracts. -/
theorem Func.simplifyGroupPlan_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.simplifyGroupPlan f) xs m Q X :=
  simplifyGroupPlanFlat_spec (reifyFunc f) (PassFlatKit.reifyFunc_wfCheck hf) xs m Q X
    (Func.renorm_spec hf h)

namespace SgpImpl

theorem denoteFunc_simplifyGroupWithPlanFlat {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (simplifyGroupWithPlanFlat as plan tf) =
      Func.simplifyGroupWithPlan plan (denoteFunc (as := as) tf) := by
  dsimp only [simplifyGroupWithPlanFlat, Func.simplifyGroupWithPlan]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  split <;> rfl

theorem simplifyGroupWithPlanFlat_eq {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    simplifyGroupWithPlanFlat as plan tf =
      reifyFunc (Func.simplifyGroupWithPlan plan (denoteFunc (as := as) tf)) := by
  rw [← denoteFunc_simplifyGroupWithPlanFlat plan tf hwf,
    reifyFunc_denoteFunc_eq _ (simplifyGroupWithPlanFlat_wfCheck plan tf hwf)]

theorem denoteFunc_simplifyGroupPlanFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (simplifyGroupPlanFlat as tf) =
      Func.simplifyGroupPlan (denoteFunc (as := as) tf) := by
  dsimp only [Func.simplifyGroupPlan]
  rw [reifyFunc_denoteFunc_eq tf hwf]

theorem simplifyGroupPlanFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    simplifyGroupPlanFlat as tf =
      reifyFunc (Func.simplifyGroupPlan (denoteFunc (as := as) tf)) := by
  rw [← denoteFunc_simplifyGroupPlanFlat tf hwf,
    reifyFunc_denoteFunc_eq _ (simplifyGroupPlanFlat_wfCheck tf hwf)]

theorem simplifyGroupPlanFlatFn_wfCheck (f : TFlatFn) (hwf : f.wfCheck = true) :
    (simplifyGroupPlanFlatFn f).wfCheck = true :=
  simplifyGroupPlanFlat_wfCheck f.body hwf

theorem simplifyGroupPlanFlatFn_toFn (f : TFlatFn) (hwf : f.wfCheck = true) :
    (simplifyGroupPlanFlatFn f).toFn = Fn.simplifyGroupPlan f.toFn := by
  dsimp only [simplifyGroupPlanFlatFn, TFlatFn.toFn, Fn.simplifyGroupPlan]
  exact congrArg (Fn.mk f.name f.as f.rs) (denoteFunc_simplifyGroupPlanFlat f.body hwf)

end SgpImpl

end LeanQbe.T
