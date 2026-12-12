module

public import LeanQbe.T.Peel
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.FlatDirectLemmas
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptUtilLemmas

/-!
# Correctness of Bounded 1-Iteration Loop Peeling (`LeanQbe.T.PeelLemmas`)

Direct `TFlat`-level proofs (`≤ std3`, `0` sorry) for `Peel.peelFlat` and `Func.peel`:

* `Peel.peelFlat_wfCheck`: `wfCheck` preservation directly on `TFlat rs → TFlat rs`.
* `Peel.peelFlat_callsOk`: `callsOkTF` preservation directly on `TFlat rs → TFlat rs`.
* `Peel.peelFlat_spec`: WP refinement on `denoteFunc`, proved via `denote_wp_mono` and direct loop
  unrolling without PHOAS `Peel` boilerplate or `Logic/Rules`.
* `Func.peel_wf`, `Func.peel_spec`, `Fn.peel_wf`, `Fn.peel_spec`: closed-function specifications.
* `Peel.denoteFunc_peelFlat`, `Peel.peelFlat_eq`, `Peel.peelFlatFn_{wfCheck,toFn}`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace Peel

open OptFlatPlanKit
open PassFlatKit (listGet?_self_none ctxTypes_len_eq ctxTypes_pushTup)

/-! ## Local Context-Extension and Environment Helpers -/

private theorem length_pushTypes {α : Type} (ts acc : List α) :
    (pushTypes ts acc).length = acc.length + ts.length := by
  rw [PassFlatKit.pushTypes_length, Nat.add_comm]

private theorem wf_cons {rs : List Ty} {ts : List Ty} {sig' : List (List Ty)}
    {b : TFlat rs} {bs : TBlocks rs sig'} {Γ : List Ty} {Δ : List (List Ty)}
    (h : (TBlocks.cons (ts := ts) b bs).wfCheck Γ Δ = true) :
    b.wfCheck (pushTypes ts Γ) Δ = true ∧ bs.wfCheck Γ Δ = true := by
  dsimp only [TBlocks.wfCheck] at h
  exact Bool.and_eq_true _ _ |>.mp h

private abbrev VExtends (Γ₀ Γ₁ : List Ty) : Prop := PassFlatKit.LvlExtends Γ₀ Γ₁
private theorem VExtends.refl (Γ : List Ty) : VExtends Γ Γ := PassFlatKit.LvlExtends.refl Γ
private theorem VExtends.trans {Γ₀ Γ₁ Γ₂ : List Ty}
    (h1 : VExtends Γ₀ Γ₁) (h2 : VExtends Γ₁ Γ₂) : VExtends Γ₀ Γ₂ :=
  PassFlatKit.LvlExtends.trans h1 h2
private theorem VExtends.cons_right (t : Ty) (Γ : List Ty) : VExtends Γ (t :: Γ) :=
  PassFlatKit.LvlExtends.cons_right t Γ
private theorem VExtends.pushTypes_right (ts suf : List Ty) : VExtends suf (pushTypes ts suf) :=
  PassFlatKit.LvlExtends.pushTypes_right ts suf

private abbrev VExtendsVal {V : Ty → Type} (vs₀ vs₁ : List ((t : Ty) × V t)) : Prop :=
  PassFlatKit.LvlExtends vs₀ vs₁
private theorem VExtendsVal.refl {V : Ty → Type} (vs : List ((t : Ty) × V t)) :
    VExtendsVal vs vs :=
  PassFlatKit.LvlExtends.refl vs
private theorem VExtendsVal.trans {V : Ty → Type} {vs₀ vs₁ vs₂ : List ((t : Ty) × V t)}
    (h1 : VExtendsVal vs₀ vs₁) (h2 : VExtendsVal vs₁ vs₂) : VExtendsVal vs₀ vs₂ :=
  PassFlatKit.LvlExtends.trans h1 h2
private theorem VExtendsVal.cons_right {V : Ty → Type} {t : Ty} (x : V t)
    (vs : List ((u : Ty) × V u)) : VExtendsVal vs (⟨t, x⟩ :: vs) :=
  PassFlatKit.LvlExtends.cons_right ⟨t, x⟩ vs
private theorem VExtendsVal.pushTup_right {V : Ty → Type}
    {ts : List Ty} (xs : Tup V ts) (vs : List ((t : Ty) × V t)) :
    VExtendsVal vs (pushTup xs vs) :=
  PassFlatKit.LvlExtends.pushTup_right xs vs

private abbrev LExtends (Δ₀ Δ₁ : List (List Ty)) : Prop := PassFlatKit.LvlExtends Δ₀ Δ₁
private theorem LExtends.refl (Δ : List (List Ty)) : LExtends Δ Δ := PassFlatKit.LvlExtends.refl Δ
private theorem LExtends.trans {Δ₀ Δ₁ Δ₂ : List (List Ty)}
    (h1 : LExtends Δ₀ Δ₁) (h2 : LExtends Δ₁ Δ₂) : LExtends Δ₀ Δ₂ :=
  PassFlatKit.LvlExtends.trans h1 h2
private theorem LExtends.cons_right (us : List Ty) (Δ : List (List Ty)) : LExtends Δ (us :: Δ) :=
  PassFlatKit.LvlExtends.cons_right us Δ

private abbrev LExtendsCont {L : List Ty → Type}
    (ls₀ ls₁ : List ((ts : List Ty) × L ts)) : Prop :=
  PassFlatKit.LvlExtends ls₀ ls₁
private theorem LExtendsCont.refl {L : List Ty → Type} (ls : List ((ts : List Ty) × L ts)) :
    LExtendsCont ls ls :=
  PassFlatKit.LvlExtends.refl ls
private theorem LExtendsCont.trans {L : List Ty → Type} {ls₀ ls₁ ls₂ : List ((ts : List Ty) × L ts)}
    (h1 : LExtendsCont ls₀ ls₁) (h2 : LExtendsCont ls₁ ls₂) : LExtendsCont ls₀ ls₂ :=
  PassFlatKit.LvlExtends.trans h1 h2
private theorem LExtendsCont.cons_right {L : List Ty → Type} {us : List Ty} (J : L us)
    (ls : List ((ts : List Ty) × L ts)) : LExtendsCont ls (⟨us, J⟩ :: ls) :=
  PassFlatKit.LvlExtends.cons_right ⟨us, J⟩ ls

private theorem insertFreshWith_var_eq :
    (ts : List Ty) → (inD outD : Nat) → (env : Trie ((t : Ty) × Arg K t)) →
    insertFreshWith (fun _ _ od => (.var od : Arg K _)) inD outD ts env =
      insertTupEnv inD env (toArgTup (Tup.levels ts outD))
  | [], _, _, _ => rfl
  | _ :: ts, inD, outD, _ => insertFreshWith_var_eq ts (inD + 1) (outD + 1) _

/-! ## Value Environment Invariants (`VEnvWf`, `VEnvOk`) -/

private def VEnvWf (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × Arg K t)) : Prop :=
  Γ.length = inVD ∧ Γ'.length = outVD ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ w : Arg K t, inVE.find? (inVD - 1 - idx) = some ⟨t, w⟩ ∧
      checkArg Γ' t (idxArg outVD w) = true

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
    have hne : inVD - 1 - i ≠ inVD := by have := hV.1; omega
    refine ⟨w', ?_, hwc'⟩
    rw [show inVD + 1 - 1 - (i + 1) = inVD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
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
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD (insertTupEnv inVD inVE args)
  | [], (), hV, _ => hV
  | t :: ts, (a, args), hV, hc => by
    dsimp only [idxArgs, checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [pushTypes, insertTupEnv]
    have hV' := hV.cons hc.1
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvWf.pushTup_args args hV' hc.2

private theorem VEnvWf.pushTup_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} :
    (ts : List Ty) →
    VEnvWf Γ Γ' inVD outVD inVE →
    VEnvWf (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (insertTupEnv inVD inVE (toArgTup (Tup.levels ts outVD)))
  | [], hV => hV
  | t :: ts, hV => by
    dsimp only [Tup.levels, toArgTup, pushTypes, insertTupEnv]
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
      (initEnv (fun x _ => .var x) as) := by
  have h0 : VEnvWf [] [] 0 0 .empty := ⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  have htf : ∀ (ts : List Ty) (n : Nat),
      tupFreshWith (fun {t} (x : K t) (_ : Nat) => (.var x : Arg K t)) ts (Tup.levels ts n) n =
      toArgTup (Tup.levels ts n) := by
    intro ts n; induction ts generalizing n with
    | nil => rfl
    | cons _ _ ih => dsimp only [Tup.levels, tupFreshWith, toArgTup]; rw [ih]
  dsimp only [initEnv]; rw [htf as 0]
  simpa using VEnvWf.pushTup_fresh as h0

private theorem checkArg_resolveEnvArg {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    checkArg Γ' t (idxArg outVD (flattenArg (resolveEnvArg inVD inVE a))) = true := by
  cases a with
  | imm _ => rfl
  | var idx =>
    have hget := checkArg_eq_true_iff.mp hc
    obtain ⟨w, hf, hcw⟩ := hV.2.2 t idx (PassFlatKit.listGet?_lt_length hget) hget
    dsimp only [resolveEnvArg, lookupEnv]; rw [hf]; dsimp only
    rw [PassFlatKit.castTy_self]; exact hcw

private theorem checkArgs_resolveEnvArgs {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true →
    checkArgs Γ' (idxArgs outVD (flattenArgs (resolveEnvArgs inVD inVE args))) = true
  | [], (), _ => rfl
  | _ :: _, (a, as), hc => by
    dsimp only [checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [resolveEnvArgs, flattenArgs, tupMapArg, idxArgs, checkArgs]
    rw [checkArg_resolveEnvArg hV hc.1, checkArgs_resolveEnvArgs hV hc.2, Bool.true_and]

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
    rw [show inVD + 1 - 1 - (i + 1) = inVD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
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
      (insertTupEnv inVD inVE args) (pushTup (vals args') vs) vs'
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
        dsimp only [vals, pushTup, pushTypes, insertTupEnv]
        have hV' := hV.cons hc.1 (congrArg (Option.map Arg.val) hda)
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
          VEnvOk.pushTup_args args ar hV' hc.2 hdr

private theorem VEnvOk.pushTup_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → (xs : Tup Val ts) →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    VEnvOk (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (insertTupEnv inVD inVE (toArgTup (Tup.levels ts outVD)))
      (pushTup xs vs) (pushTup xs vs')
  | [], (), hV => hV
  | t :: ts, (x, xs), hV => by
    dsimp only [Tup.levels, toArgTup, pushTypes, pushTup, insertTupEnv]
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
      dsimp only [idxArg]; rw [hif]
      dsimp only [denoteArg, lookupV, listGet?]; rw [PassFlatKit.castTy_self]; rfl
    have hV0 : VEnvOk Γ Γ' inVD Γ'.length inVE vs vs' := hV.2.2.1 ▸ hV
    have hV1 : VEnvOk Γ (t :: Γ') inVD (outVD + 1) inVE vs (⟨t, x⟩ :: vs') := by
      simpa [hV.2.2.1, Nat.add_comm 1 outVD] using
        hV0.extend_out (.cons hV.2.2.2.1) (VExtends.cons_right t Γ') (VExtendsVal.cons_right x vs')
    have hV2 := hV1.cons hw hd
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvOk.pushTup_fresh xs hV2

private theorem VEnvOk.init {as : List Ty} (xs : Tup Val as) :
    VEnvOk (pushTypes as []) (pushTypes as []) as.length as.length
      (initEnv (fun x _ => .var x) as) (pushTup xs []) (pushTup xs []) := by
  have h0 : VEnvOk [] [] 0 0 .empty [] [] :=
    ⟨rfl, .nil, rfl, .nil, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  have htf : ∀ (ts : List Ty) (n : Nat),
      tupFreshWith (fun {t} (x : K t) (_ : Nat) => (.var x : Arg K t)) ts (Tup.levels ts n) n =
      toArgTup (Tup.levels ts n) := by
    intro ts n; induction ts generalizing n with
    | nil => rfl
    | cons _ _ ih => dsimp only [Tup.levels, tupFreshWith, toArgTup]; rw [ih]
  dsimp only [initEnv]; rw [htf as 0]
  simpa using VEnvOk.pushTup_fresh xs h0

private theorem denoteArg_eq_of_checkArg_isSome {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hΓ : CtxTypes Γ vs) {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    ∃ a' : Arg Val t, denoteArg vs a = some a' :=
  Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hc)

private theorem denoteArgs_eq_of_checkArgs_isSome {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hΓ : CtxTypes Γ vs) {ts : List Ty} {args : Tup (Arg K) ts} (hc : checkArgs Γ args = true) :
    ∃ args' : Tup (Arg Val) ts, denoteArgs vs args = some args' :=
  Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hc)

private theorem denoteArg_resolveEnvArg_val {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true)
    (a₁ : Arg Val t) (hda : denoteArg vs a = some a₁) :
    ∃ a₂ : Arg Val t,
      denoteArg vs' (idxArg outVD (flattenArg (resolveEnvArg inVD inVE a))) = some a₂ ∧
      a₂.val = a₁.val := by
  have hmap : (denoteArg vs' (idxArg outVD (flattenArg (resolveEnvArg inVD inVE a)))).map Arg.val =
      (denoteArg vs a).map Arg.val := by
    cases a with
    | imm _ => rfl
    | var idx =>
      have hget := checkArg_eq_true_iff.mp hc
      obtain ⟨w, hf, _, hwd⟩ := hV.2.2.2.2 t idx (PassFlatKit.listGet?_lt_length hget) hget
      dsimp only [resolveEnvArg, lookupEnv]; rw [hf]; dsimp only
      rw [PassFlatKit.castTy_self]; dsimp only [flattenArg]
      rw [hwd]
      dsimp only [denoteArg, lookupV]
      cases listGet? vs idx with
      | none => rfl
      | some p => dsimp only; cases castTy p.1 t p.2 <;> rfl
  rw [hda] at hmap
  cases hd' : denoteArg vs' (idxArg outVD (flattenArg (resolveEnvArg inVD inVE a))) with
  | none => rw [hd'] at hmap; cases hmap
  | some a₂ =>
    rw [hd'] at hmap; injection hmap with hval
    exact ⟨a₂, rfl, hval⟩

private theorem denoteArgs_resolveEnvArgs_vals {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true →
    (args₁ : Tup (Arg Val) ts) → denoteArgs vs args = some args₁ →
    ∃ args₂ : Tup (Arg Val) ts,
      denoteArgs vs' (idxArgs outVD (flattenArgs (resolveEnvArgs inVD inVE args))) = some args₂ ∧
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
        injection hd with hd; injection hd with h1 h2; subst h1; subst h2
        obtain ⟨a₂, ha₂, hv₂⟩ := denoteArg_resolveEnvArg_val hV hc.1 av hda
        obtain ⟨as₂, has₂, hvs₂⟩ := denoteArgs_resolveEnvArgs_vals hV hc.2 ar hdas
        refine ⟨(a₂, as₂), ?_, ?_⟩
        · dsimp only [resolveEnvArgs, flattenArgs, tupMapArg, idxArgs, denoteArgs]
          rw [ha₂, has₂]
        · dsimp only [vals]; rw [hv₂, hvs₂]

/-! ## Structural `sizeOf` Decreases for Mutual Induction on `TFlat`/`TBlocks` -/

private theorem lt_sizeOf_group_bodies {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (entry : TFlat rs) :
    sizeOf bodies < sizeOf (TFlat.group bodies entry) := by
  decreasing_tactic

private theorem lt_sizeOf_group_entry {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (entry : TFlat rs) :
    sizeOf entry < sizeOf (TFlat.group bodies entry) := by
  decreasing_tactic

private theorem lt_sizeOf_cons_body {rs : List Ty} {ts : List Ty} {sig' : List (List Ty)}
    (b : TFlat rs) (bs : TBlocks rs sig') :
    sizeOf b < sizeOf (TBlocks.cons (ts := ts) b bs) := by
  decreasing_tactic

private theorem lt_sizeOf_cons_tail {rs : List Ty} {ts : List Ty} {sig' : List (List Ty)}
    (b : TFlat rs) (bs : TBlocks rs sig') :
    sizeOf bs < sizeOf (TBlocks.cons (ts := ts) b bs) := by
  decreasing_tactic

private theorem lt_sizeOf_group_single_b {rs : List Ty} {ts : List Ty}
    (b : TFlat rs) (entry : TFlat rs) :
    sizeOf b < sizeOf (TFlat.group (sig := [ts]) (.cons b .nil) entry) := by
  exact Nat.lt_trans (lt_sizeOf_cons_body b (.nil)) (lt_sizeOf_group_bodies (.cons b .nil) entry)

/-! ## `callsOkTF` Preservation (`peelFlat_callsOk`) -/

private def PeelLblCalls (a : List SigEntry) (x : List Sym) {rs : List Ty}
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) : Prop :=
  ∀ (j : Nat), j < inLD →
    ∀ (ts : List Ty) (k : Nat → Nat → Tup (Arg K) ts → TFlat rs) (id : Nat),
      resolveLabel inLD inLE ts j = some (.subst id k) →
      ∀ ovd old args, PassFlatKit.callsOkTF a x (k ovd old args)

private theorem peelLblCalls_insert {a : List SigEntry} {x : List Sym} {rs : List Ty}
    {inLD : Nat} {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    (hL : PeelLblCalls a x inLD inLE) {ts : List Ty} (p : PeelLFlat rs ts)
    (hp : match p with
      | .subst _ k => ∀ ovd old args, PassFlatKit.callsOkTF a x (k ovd old args)
      | .outer _ | .probe _ => True) :
    PeelLblCalls a x (inLD + 1) (inLE.insert inLD ⟨ts, p⟩) := by
  intro j hjlt ts' k id hres ovd old args
  dsimp only [resolveLabel] at hres
  cases j with
  | zero =>
    rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self] at hres
    dsimp only at hres
    cases hcast : castListTy ts ts' p with
    | none => rw [hcast] at hres; cases hres
    | some p' =>
      rw [hcast] at hres
      have hteq : ts = ts' := by
        unfold castListTy at hcast; split at hcast
        · assumption
        · cases hcast
      subst hteq
      rw [PassFlatKit.castListTy_self] at hcast
      injection hcast with hpeq; subst hpeq
      injection hres with heq; subst heq
      exact hp ovd old args
  | succ j' =>
    have hj'lt : j' < inLD := Nat.lt_of_succ_lt_succ hjlt
    have hne : inLD + 1 - 1 - (j' + 1) ≠ inLD := by omega
    rw [Trie.find?_insert_ne _ _ hne] at hres
    have heq : inLD + 1 - 1 - (j' + 1) = inLD - 1 - j' := by omega
    have hres' : resolveLabel inLD inLE ts' j' = some (.subst id k) := by
      dsimp only [resolveLabel]; rw [← heq]; exact hres
    exact hL j' hj'lt ts' k id hres' ovd old args

private theorem peelLblCalls_push_outer {a : List SigEntry} {x : List Sym} {rs : List Ty}
    {inLD : Nat} {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)} :
    {sig : List (List Ty)} → (ls : Tup KL sig) → PeelLblCalls a x inLD inLE →
    PeelLblCalls a x (inLD + sig.length) (insertTupEnv inLD inLE (toOuterTupFlat (rs := rs) ls))
  | [], (), hL => hL
  | ts :: sig', (j, ls), hL => by
    dsimp only [toOuterTupFlat, insertTupEnv, List.length_cons]
    have hL1 := peelLblCalls_insert hL (ts := ts) (.outer j) trivial
    simpa [Nat.add_assoc, Nat.add_comm 1 sig'.length] using peelLblCalls_push_outer ls hL1

private theorem peelAuxFlat_group_nil {rs : List Ty} (budget depth : Nat)
    (bodies : TBlocks rs []) (entry : TFlat rs) (inVD : Nat)
    (inVE : Trie ((t : Ty) × Arg K t)) (inLD : Nat)
    (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) (outVD outLD : Nat) :
    peelAuxFlat budget depth (.group (sig := []) bodies entry) inVD inVE inLD inLE outVD outLD =
      let inLE' := insertTupEnv inLD inLE (toOuterTupFlat (Tup.levels [] outLD))
      .group (peelBAuxFlat budget depth bodies inVD inVE (inLD + ([] : List (List Ty)).length)
          inLE' outVD (outLD + ([] : List (List Ty)).length))
        (peelAuxFlat budget depth entry inVD inVE (inLD + ([] : List (List Ty)).length)
          inLE' outVD (outLD + ([] : List (List Ty)).length)) := by
  rfl

private theorem peelAuxFlat_group_one {rs : List Ty} {ts : List Ty} (budget depth : Nat)
    (b : TFlat rs) (entry : TFlat rs) (inVD : Nat)
    (inVE : Trie ((t : Ty) × Arg K t)) (inLD : Nat)
    (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) (outVD outLD : Nat) :
    peelAuxFlat budget depth (.group (sig := [ts]) (.cons b .nil) entry)
        inVD inVE inLD inLE outVD outLD =
      let inLD' := inLD + 1
      let inLEProbe := inLE.insert inLD ⟨ts, .probe 0⟩
      let mb := peelMetricsFlat 0 1 inLD' inLEProbe b
      let me := peelMetricsFlat 0 1 inLD' inLEProbe entry
      if canPeel budget mb me then
        let remB := (budget - mb.size) / 2
        let remIter2 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd2 old2 backArgs =>
          let remBodies := peelBAuxFlat remB (depth + 1) (TBlocks.cons (ts := ts) b .nil)
            inVD inVE inLD' (inLE.insert inLD ⟨ts, .outer old2⟩) ovd2 (old2 + 1)
          .group (sig := [ts]) remBodies (.jump 0 (idxArgs ovd2 backArgs))
        let iter1 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd1 old1 args1 =>
          peelAuxFlat remB (depth + 1) b (inVD + ts.length) (insertTupEnv inVD inVE args1)
            inLD' (inLE.insert inLD ⟨ts, .subst (2 * depth) remIter2⟩) ovd1 old1
        peelAuxFlat budget (depth + 1) entry inVD inVE inLD'
          (inLE.insert inLD ⟨ts, .subst (2 * depth + 1) iter1⟩) outVD outLD
      else
        let inLE' := insertTupEnv inLD inLE (toOuterTupFlat (Tup.levels [ts] outLD))
        .group (peelBAuxFlat budget depth (.cons (ts := ts) b .nil)
            inVD inVE inLD' inLE' outVD (outLD + 1))
          (peelAuxFlat budget depth entry inVD inVE inLD' inLE' outVD (outLD + 1)) := by
  rfl

private theorem peelAuxFlat_group_two {rs : List Ty} {ts ts' : List Ty} {sig' : List (List Ty)}
    (budget depth : Nat) (bodies : TBlocks rs (ts :: ts' :: sig')) (entry : TFlat rs) (inVD : Nat)
    (inVE : Trie ((t : Ty) × Arg K t)) (inLD : Nat)
    (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) (outVD outLD : Nat) :
    peelAuxFlat budget depth (.group (sig := ts :: ts' :: sig') bodies entry)
        inVD inVE inLD inLE outVD outLD =
      let sig := ts :: ts' :: sig'
      let inLE' := insertTupEnv inLD inLE (toOuterTupFlat (Tup.levels sig outLD))
      .group (peelBAuxFlat budget depth bodies inVD inVE (inLD + sig.length)
          inLE' outVD (outLD + sig.length))
        (peelAuxFlat budget depth entry inVD inVE (inLD + sig.length)
          inLE' outVD (outLD + sig.length)) := by
  rfl

mutual
private theorem peelAuxFlat_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    (tf : TFlat rs) → (budget depth inVD outVD inLD outLD : Nat) →
    (inVE : Trie ((t : Ty) × Arg K t)) → (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) →
    {Γ : List Ty} → {Δ : List (List Ty)} → Δ.length = inLD → tf.wfCheck Γ Δ = true →
    PeelLblCalls a x inLD inLE → PassFlatKit.callsOkTF a x tf →
    PassFlatKit.callsOkTF a x (peelAuxFlat budget depth tf inVD inVE inLD inLE outVD outLD)
  | .let_ _ k, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, PassFlatKit.callsOkTF]
    exact peelAuxFlat_callsOk k budget depth _ _ _ _ _ _ hΔ hwf.2 hL hc
  | .roAddr _ k, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf, hL, hc
  | .fnAddr _ k, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf, hL, hc =>
    peelAuxFlat_callsOk k budget depth _ _ _ _ _ _ hΔ hwf hL hc
  | .load _ _ k, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, PassFlatKit.callsOkTF]
    exact peelAuxFlat_callsOk k budget depth _ _ _ _ _ _ hΔ hwf.2 hL hc
  | .store _ _ k, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, PassFlatKit.callsOkTF]
    exact peelAuxFlat_callsOk k budget depth _ _ _ _ _ _ hΔ hwf.2 hL hc
  | .call _ _ _ k _, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf,
      hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact ⟨hc.1, peelAuxFlat_callsOk k budget depth _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
  | .callTable _ _ _ _ k, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf,
      hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact ⟨hc.1, peelAuxFlat_callsOk k budget depth _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
  | .callInd _ _ _ k, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf,
      hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact peelAuxFlat_callsOk k budget depth _ _ _ _ _ _ hΔ hwf.2 hL hc
  | .stackalloc _ _ ts body k, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf,
      hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, PassFlatKit.callsOkTF] at hc ⊢
    have hLb : PeelLblCalls (rs := rs) a x 1
        (Trie.empty.insert 0 ⟨ts, (.outer 0 : PeelLFlat rs ts)⟩) :=
      peelLblCalls_insert (rs := rs) (inLD := 0) (inLE := .empty)
        (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) (ts := ts) (.outer 0) trivial
    exact ⟨peelAuxFlat_callsOk body budget depth _ _ _ _ _ _ rfl hwf.1 hLb hc.1,
      peelAuxFlat_callsOk k budget depth _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
  | .jnz _ t e, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact ⟨peelAuxFlat_callsOk t budget depth _ _ _ _ _ _ hΔ hwf.1.2 hL hc.1,
      peelAuxFlat_callsOk e budget depth _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
  | .jump j _, _, _, _, outVD, inLD, outLD, _, inLE, _, Δ, hΔ, hwf, hL, _ => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hjlt : j < inLD := by
      cases hget : listGet? Δ j with
      | none => rw [hget] at hwf; cases hwf.1
      | some _ => exact hΔ ▸ PassFlatKit.listGet?_lt_length hget
    dsimp only [peelAuxFlat]
    cases hres : resolveLabel inLD inLE _ j with
    | none => exact trivial
    | some p =>
      cases p with
      | outer _ | probe _ => exact trivial
      | subst id k => exact hL j hjlt _ k id hres outVD outLD _
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc => hc
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .group (sig := []) bodies entry, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE,
      _, Δ, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    rcases hc with ⟨hb, hk⟩
    have hLouter := peelLblCalls_push_outer (rs := rs) (Tup.levels [] outLD) hL
    have hΔ' : (pushTypes [] Δ).length = inLD + ([] : List (List Ty)).length := by
      rw [length_pushTypes, hΔ]
    rw [peelAuxFlat_group_nil]; dsimp only [PassFlatKit.callsOkTF]
    exact ⟨peelBAuxFlat_callsOk bodies budget depth _ _ _ _ _ _ hΔ' hwf.1 hLouter hb,
      peelAuxFlat_callsOk entry budget depth _ _ _ _ _ _ hΔ' hwf.2 hLouter hk⟩
  | .group (sig := [ts]) (.cons b .nil) entry, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE,
      _, Δ, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    rcases hc with ⟨hb, hk⟩
    have hLouter := peelLblCalls_push_outer (rs := rs) (Tup.levels [ts] outLD) hL
    have hΔ1 : (pushTypes [ts] Δ).length = inLD + 1 := by
      rw [length_pushTypes, hΔ]; rfl
    rw [peelAuxFlat_group_one]; dsimp only
    by_cases hcan : canPeel budget
        (peelMetricsFlat 0 1 (inLD + 1) (inLE.insert inLD ⟨ts, .probe 0⟩) b)
        (peelMetricsFlat 0 1 (inLD + 1) (inLE.insert inLD ⟨ts, .probe 0⟩) entry) = true
    · simp only [hcan, ↓reduceIte]
      let mb := peelMetricsFlat 0 1 (inLD + 1) (inLE.insert inLD ⟨ts, .probe 0⟩) b
      let remB := (budget - mb.size) / 2
      let remIter2 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd2 old2 backArgs =>
        let remBodies := peelBAuxFlat remB (depth + 1) (TBlocks.cons (ts := ts) b .nil)
          inVD inVE (inLD + 1) (inLE.insert inLD ⟨ts, .outer old2⟩) ovd2 (old2 + 1)
        .group (sig := [ts]) remBodies (.jump 0 (idxArgs ovd2 backArgs))
      let iter1 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd1 old1 args1 =>
        peelAuxFlat remB (depth + 1) b (inVD + ts.length) (insertTupEnv inVD inVE args1)
          (inLD + 1) (inLE.insert inLD ⟨ts, .subst (2 * depth) remIter2⟩) ovd1 old1
      have hRem : ∀ ovd2 old2 backArgs,
          PassFlatKit.callsOkTF a x (remIter2 ovd2 old2 backArgs) := fun ovd2 old2 _ =>
        ⟨peelBAuxFlat_callsOk (.cons b .nil) remB (depth + 1) _ _ _ _ _ _ hΔ1 hwf.1
          (peelLblCalls_insert hL (.outer old2) trivial) hb, trivial⟩
      have hIter1 : ∀ ovd1 old1 args1,
          PassFlatKit.callsOkTF a x (iter1 ovd1 old1 args1) := fun ovd1 old1 args1 =>
        peelAuxFlat_callsOk b remB (depth + 1) _ _ _ _ _ _ hΔ1 (wf_cons hwf.1).1
          (peelLblCalls_insert hL (.subst (2 * depth) remIter2) hRem) hb.1
      exact peelAuxFlat_callsOk entry budget (depth + 1) _ _ _ _ _ _ hΔ1 hwf.2
        (peelLblCalls_insert hL (.subst (2 * depth + 1) iter1) hIter1) hk
    · simp only [hcan, Bool.false_eq_true, ↓reduceIte]; dsimp only [PassFlatKit.callsOkTF]
      exact ⟨peelBAuxFlat_callsOk (.cons b .nil) budget depth _ _ _ _ _ _ hΔ1 hwf.1 hLouter hb,
        peelAuxFlat_callsOk entry budget depth _ _ _ _ _ _ hΔ1 hwf.2 hLouter hk⟩
  | .group (sig := ts :: ts' :: sig') bodies entry, budget, depth, inVD, outVD, inLD, outLD,
      inVE, inLE, _, Δ, hΔ, hwf, hL, hc => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    rcases hc with ⟨hb, hk⟩
    have hLouter := peelLblCalls_push_outer (rs := rs) (Tup.levels (ts :: ts' :: sig') outLD) hL
    have hΔ' : (pushTypes (ts :: ts' :: sig') Δ).length =
        inLD + (ts :: ts' :: sig').length := by
      rw [length_pushTypes, hΔ]
    rw [peelAuxFlat_group_two]; dsimp only [PassFlatKit.callsOkTF]
    exact ⟨peelBAuxFlat_callsOk bodies budget depth _ _ _ _ _ _ hΔ' hwf.1 hLouter hb,
      peelAuxFlat_callsOk entry budget depth _ _ _ _ _ _ hΔ' hwf.2 hLouter hk⟩
termination_by tf => sizeOf tf
decreasing_by all_goals first
  | exact lt_sizeOf_group_bodies _ _
  | exact lt_sizeOf_group_single_b _ _
  | exact lt_sizeOf_cons_body _ _
  | exact lt_sizeOf_cons_tail _ _
  | decreasing_tactic

private theorem peelBAuxFlat_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    (budget depth inVD outVD inLD outLD : Nat) →
    (inVE : Trie ((t : Ty) × Arg K t)) → (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) →
    {Γ : List Ty} → {Δ : List (List Ty)} → Δ.length = inLD → tb.wfCheck Γ Δ = true →
    PeelLblCalls a x inLD inLE → PassFlatKit.callsOkBs a x tb →
    PassFlatKit.callsOkBs a x (peelBAuxFlat budget depth tb inVD inVE inLD inLE outVD outLD)
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, .cons b bs, budget, depth, inVD, outVD, inLD, outLD, inVE, inLE, _, _, hΔ, hwf, hL, hc => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelBAuxFlat, PassFlatKit.callsOkBs]
    exact ⟨peelAuxFlat_callsOk b budget depth _ _ _ _ _ _ hΔ hwf.1 hL hc.1,
      peelBAuxFlat_callsOk bs budget depth _ _ _ _ _ _ hΔ hwf.2 hL hc.2⟩
termination_by _ tb => sizeOf tb
decreasing_by all_goals first
  | exact lt_sizeOf_cons_body _ _
  | exact lt_sizeOf_cons_tail _ _
  | decreasing_tactic
end

/-- `Peel.peelFlat` preserves `callsOkTF` under `wfCheck = true`. -/
theorem peelFlat_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    (tf : TFlat rs) (budget : Nat := 40)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : PassFlatKit.callsOkTF allowed exits tf) :
    PassFlatKit.callsOkTF allowed exits (peelFlat as tf budget) := by
  dsimp only [peelFlat]
  split
  · refine peelAuxFlat_callsOk tf budget 0 as.length as.length 0 0 _ .empty rfl hwf ?_ hc
    intro j hj; cases (Nat.not_lt_zero _ hj)
  · exact hc

/-! ## `wfCheck` Preservation (`peelFlat_wfCheck`) -/

private def LEnvWf {rs : List Ty} (Γ' : List Ty) (Δ Δ' : List (List Ty))
    (inLD outLD : Nat) (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) : Prop :=
  Δ.length = inLD ∧ Δ'.length = outLD ∧
  ∀ (ts : List Ty) (j : Nat), j < Δ.length → listGet? Δ j = some ts →
    ∃ p : PeelLFlat rs ts,
      inLE.find? (inLD - 1 - j) = some ⟨ts, p⟩ ∧
      match p with
      | .outer outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts
      | .subst _ k =>
        ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
          VExtends Γ' Γc → LExtends Δ' Δc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          (k Γc.length Δc.length args).wfCheck Γc Δc = true
      | .probe _ => False

private theorem LEnvWf.cons {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE) {ts : List Ty} (p : PeelLFlat rs ts)
    (hp : match p with
      | .outer outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts
      | .subst _ k =>
        ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
          VExtends Γ' Γc → LExtends Δ' Δc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          (k Γc.length Δc.length args).wfCheck Γc Δc = true
      | .probe _ => False) :
    LEnvWf Γ' (ts :: Δ) Δ' (inLD + 1) outLD (inLE.insert inLD ⟨ts, p⟩) := by
  refine ⟨by rw [List.length_cons, hL.1], hL.2.1, fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨p, ?_, hp⟩
    rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hget
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    obtain ⟨p', hfP, hbp'⟩ := hL.2.2 ts' i hj hget
    have hne : inLD - 1 - i ≠ inLD := by have := hL.1; omega
    refine ⟨p', ?_, hbp'⟩
    rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
    exact hfP

private theorem LEnvWf.ext {rs : List Ty} {Γ' Γc : List Ty} {Δ Δ' Δc : List (List Ty)}
    {inLD : Nat} {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE)
    (hVext : VExtends Γ' Γc) (hLext : LExtends Δ' Δc) :
    LEnvWf Γc Δ Δc inLD Δc.length inLE := by
  refine ⟨hL.1, rfl, fun ts j hj hget => ?_⟩
  obtain ⟨p, hfP, hp⟩ := hL.2.2 ts j hj hget
  refine ⟨p, hfP, ?_⟩
  cases p with
  | outer outLbl =>
    rw [hL.2.1] at hp
    exact ⟨Nat.lt_of_lt_of_le hp.1 hLext.1, (hLext.2 outLbl hp.1).trans hp.2⟩
  | subst _ k =>
    intro Γ2 Δ2 args hV2 hL2 hc2
    exact hp Γ2 Δ2 args (hVext.trans hV2) (hLext.trans hL2) hc2
  | probe _ => exact hp

private theorem LEnvWf.push_Vout {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE) (ts : List Ty) :
    LEnvWf (pushTypes ts Γ') Δ Δ' inLD outLD inLE := by
  have hL0 : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE := hL.2.1 ▸ hL
  simpa [hL.2.1] using hL0.ext (VExtends.pushTypes_right ts Γ') (LExtends.refl Δ')

private theorem LEnvWf.push_outer {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)} :
    (sig : List (List Ty)) →
    LEnvWf Γ' Δ Δ' inLD outLD inLE →
    LEnvWf Γ' (pushTypes sig Δ) (pushTypes sig Δ') (inLD + sig.length) (outLD + sig.length)
      (insertTupEnv inLD inLE (toOuterTupFlat (Tup.levels sig outLD)))
  | [], hL => hL
  | ts :: sig', hL => by
    dsimp only [Tup.levels, toOuterTupFlat, pushTypes, insertTupEnv]
    have hL0 : LEnvWf Γ' Δ Δ' inLD Δ'.length inLE := hL.2.1 ▸ hL
    have hL1 : LEnvWf Γ' Δ (ts :: Δ') inLD (outLD + 1) inLE := by
      simpa [hL.2.1, Nat.add_comm 1 outLD] using
        hL0.ext (VExtends.refl Γ') (LExtends.cons_right ts Δ')
    have hL2 := hL1.cons (.outer outLD) ⟨Nat.lt_succ_self _, by
      rw [Nat.add_sub_cancel, Nat.sub_self]; rfl⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
      LEnvWf.push_outer sig' hL2

mutual
private theorem peelAuxFlat_wfCheck {rs : List Ty} :
    (tf : TFlat rs) → (budget depth : Nat) →
    {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × Arg K t)} → {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)} →
    VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE →
    tf.wfCheck Γ Δ = true →
    (peelAuxFlat budget depth tf inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true
  | .let_ (ts := ts) _ k, budget, depth, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    refine ⟨checkArgs_resolveEnvArgs hV hwf.1, ?_⟩
    rw [insertFreshWith_var_eq]
    exact peelAuxFlat_wfCheck k budget depth (hV.pushTup_fresh ts) (hL.push_Vout ts) hwf.2
  | .roAddr _ k, budget, depth, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf
  | .fnAddr _ k, budget, depth, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf =>
    peelAuxFlat_wfCheck k budget depth
      (by simpa [Tup.levels, toArgTup, pushTypes, insertTupEnv] using hV.pushTup_fresh [i64])
      (by simpa [pushTypes] using hL.push_Vout [i64]) hwf
  | .load t _ k, budget, depth, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    refine ⟨checkArg_resolveEnvArg hV hwf.1, ?_⟩
    exact peelAuxFlat_wfCheck k budget depth
      (by simpa [Tup.levels, toArgTup, pushTypes, insertTupEnv] using hV.pushTup_fresh [t])
      (by simpa [pushTypes] using hL.push_Vout [t]) hwf.2
  | .store _ _ k, budget, depth, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨⟨checkArg_resolveEnvArg hV hwf.1.1, checkArg_resolveEnvArg hV hwf.1.2⟩,
      peelAuxFlat_wfCheck k budget depth hV hL hwf.2⟩
  | .call _ bs _ k _, budget, depth, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    refine ⟨checkArgs_resolveEnvArgs hV hwf.1, ?_⟩
    rw [insertFreshWith_var_eq]
    exact peelAuxFlat_wfCheck k budget depth (hV.pushTup_fresh bs) (hL.push_Vout bs) hwf.2
  | .callTable _ bs _ _ k, budget, depth, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf
  | .callInd _ bs _ k, budget, depth, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    refine ⟨⟨checkArg_resolveEnvArg hV hwf.1.1, checkArgs_resolveEnvArgs hV hwf.1.2⟩, ?_⟩
    rw [insertFreshWith_var_eq]
    exact peelAuxFlat_wfCheck k budget depth (hV.pushTup_fresh bs) (hL.push_Vout bs) hwf.2
  | .stackalloc _ _ ts body k, budget, depth, Γ, Γ', _, _, inVD, outVD, _, _, inVE, _,
      hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    have hVb : VEnvWf (i64 :: Γ) (i64 :: Γ') (inVD + 1) (outVD + 1)
        (inVE.insert inVD ⟨i64, .var outVD⟩) := by
      simpa [Tup.levels, toArgTup, pushTypes, insertTupEnv] using hV.pushTup_fresh [i64]
    have hL0 : LEnvWf (rs := rs) (i64 :: Γ') [] [ts] 0 1 .empty :=
      ⟨rfl, rfl, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
    have hLb := hL0.cons (.outer 0) ⟨Nat.zero_lt_one, rfl⟩
    refine ⟨peelAuxFlat_wfCheck body budget depth hVb hLb hwf.1, ?_⟩
    rw [insertFreshWith_var_eq]
    exact peelAuxFlat_wfCheck k budget depth (hV.pushTup_fresh ts) (hL.push_Vout ts) hwf.2
  | .jnz _ t e, budget, depth, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨⟨checkArg_resolveEnvArg hV hwf.1.1, peelAuxFlat_wfCheck t budget depth hV hL hwf.1.2⟩,
      peelAuxFlat_wfCheck e budget depth hV hL hwf.2⟩
  | .jump (ts := ts) j _, _, _, _, Γ', Δ, Δ', _, _, inLD, outLD, _, _, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hargs := checkArgs_resolveEnvArgs hV hwf.2
    cases hget : listGet? Δ j with
    | none => simp [hget] at hwf
    | some ts' =>
      have hjlt : j < Δ.length := PassFlatKit.listGet?_lt_length hget
      rw [hget] at hwf
      have hts : ts' = ts := by
        have h1 := hwf.1
        dsimp only at h1
        cases hdec : listTyDecEq ts' ts with
        | isTrue heq => exact heq
        | isFalse _ => rw [hdec] at h1; cases h1
      subst hts
      obtain ⟨p, hfP, hp⟩ := hL.2.2 ts' j hjlt hget
      dsimp only [peelAuxFlat, resolveLabel]; rw [hfP]; dsimp only
      rw [PassFlatKit.castListTy_self]
      cases p with
      | outer outLbl =>
        obtain ⟨hout, hget'⟩ := hp
        dsimp only [TFlat.wfCheck, idxLabel]
        simp only [hout, ↓reduceIte, hget', Bool.and_eq_true]
        exact ⟨by cases h : listTyDecEq ts' ts' with
          | isTrue _ => rfl | isFalse hne => exact absurd rfl hne, hargs⟩
      | subst _ _ =>
        have hVeq : Γ'.length = _ := hV.2.1
        have hLeq : Δ'.length = outLD := hL.2.1
        rw [← hVeq] at hargs
        rw [← hVeq, ← hLeq]
        exact hp Γ' Δ' _ (VExtends.refl Γ') (LExtends.refl Δ') hargs
      | probe _ => exact False.elim hp
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _, hV, _, hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [peelAuxFlat, TFlat.wfCheck]
    exact checkArgs_resolveEnvArgs hV hwf
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, hV, _, hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [peelAuxFlat, TFlat.wfCheck]
    exact checkArgs_resolveEnvArgs hV hwf
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .group (sig := []) bodies entry, budget, depth, _, _, _, _, _, _, _, _, _, _,
      hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hLouter := LEnvWf.push_outer (rs := rs) [] hL
    rw [peelAuxFlat_group_nil]; dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨peelBAuxFlat_wfCheck bodies budget depth hV hLouter hwf.1,
      peelAuxFlat_wfCheck entry budget depth hV hLouter hwf.2⟩
  | .group (sig := [ts]) (.cons b .nil) entry, budget, depth, Γ, Γ', Δ, Δ', inVD, outVD,
      inLD, outLD, inVE, inLE, hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hLouter := LEnvWf.push_outer (rs := rs) [ts] hL
    rw [peelAuxFlat_group_one]; dsimp only
    by_cases hcan : canPeel budget
        (peelMetricsFlat 0 1 (inLD + 1) (inLE.insert inLD ⟨ts, .probe 0⟩) b)
        (peelMetricsFlat 0 1 (inLD + 1) (inLE.insert inLD ⟨ts, .probe 0⟩) entry) = true
    · simp only [hcan, ↓reduceIte]
      let mb := peelMetricsFlat 0 1 (inLD + 1) (inLE.insert inLD ⟨ts, .probe 0⟩) b
      let remB := (budget - mb.size) / 2
      let remIter2 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd2 old2 backArgs =>
        let remBodies := peelBAuxFlat remB (depth + 1) (TBlocks.cons (ts := ts) b .nil)
          inVD inVE (inLD + 1) (inLE.insert inLD ⟨ts, .outer old2⟩) ovd2 (old2 + 1)
        .group (sig := [ts]) remBodies (.jump 0 (idxArgs ovd2 backArgs))
      let iter1 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd1 old1 args1 =>
        peelAuxFlat remB (depth + 1) b (inVD + ts.length) (insertTupEnv inVD inVE args1)
          (inLD + 1) (inLE.insert inLD ⟨ts, .subst (2 * depth) remIter2⟩) ovd1 old1
      have hIter1 : LEnvWf Γ' (ts :: Δ) Δ' (inLD + 1) outLD
          (inLE.insert inLD ⟨ts, .subst (2 * depth + 1) iter1⟩) := by
        refine hL.cons _ fun Γc Δc args1 hVext1 hLext1 hargs1 => ?_
        have hV1 : VEnvWf Γ Γc inVD Γc.length inVE := (hV.2.1 ▸ hV).extend_out hVext1
        have hV1a := hV1.pushTup_args args1 hargs1
        have hL1 : LEnvWf Γc Δ Δc inLD Δc.length inLE := (hL.2.1 ▸ hL).ext hVext1 hLext1
        have hRem : LEnvWf Γc (pushTypes [ts] Δ) Δc (inLD + 1) Δc.length
            (inLE.insert inLD ⟨ts, .subst (2 * depth) remIter2⟩) := by
          refine hL1.cons _ fun Γ2 Δ2 backArgs hVext2 hLext2 hback => ?_
          dsimp only [remIter2, TFlat.wfCheck]; simp only [Bool.and_eq_true]
          refine ⟨?_, ?_, hback⟩
          · have hV2 : VEnvWf Γ Γ2 inVD Γ2.length inVE := (hV1.2.1 ▸ hV1).extend_out hVext2
            have hL2 : LEnvWf Γ2 Δ (ts :: Δ2) inLD (Δ2.length + 1) inLE := by
              simpa [Nat.add_comm 1 Δ2.length] using
                (hL1.2.1 ▸ hL1).ext hVext2 (hLext2.trans (LExtends.cons_right ts Δ2))
            have hL2' := hL2.cons (.outer Δ2.length) ⟨Nat.lt_succ_self _, by
              rw [Nat.add_sub_cancel, Nat.sub_self]; rfl⟩
            exact peelBAuxFlat_wfCheck (.cons (ts := ts) b .nil) remB (depth + 1)
              hV2 hL2' hwf.1
          · dsimp only [pushTypes, listGet?]
            cases hdec : listTyDecEq ts ts with
            | isTrue _ => rfl | isFalse hne => exact absurd rfl hne
        exact peelAuxFlat_wfCheck b remB (depth + 1) hV1a hRem (wf_cons hwf.1).1
      exact peelAuxFlat_wfCheck entry budget (depth + 1) hV hIter1 hwf.2
    · simp only [hcan, Bool.false_eq_true, ↓reduceIte, TFlat.wfCheck, Bool.and_eq_true]
      exact ⟨peelBAuxFlat_wfCheck (.cons (ts := ts) b .nil) budget depth hV hLouter hwf.1,
        peelAuxFlat_wfCheck entry budget depth hV hLouter hwf.2⟩
  | .group (sig := ts :: ts' :: sig') bodies entry, budget, depth, _, _, _, _, _, _, _, _, _, _,
      hV, hL, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hLouter := LEnvWf.push_outer (rs := rs) (ts :: ts' :: sig') hL
    rw [peelAuxFlat_group_two]; dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true]
    exact ⟨peelBAuxFlat_wfCheck bodies budget depth hV hLouter hwf.1,
      peelAuxFlat_wfCheck entry budget depth hV hLouter hwf.2⟩
termination_by tf => sizeOf tf
decreasing_by all_goals first
  | exact lt_sizeOf_group_bodies _ _
  | exact lt_sizeOf_group_single_b _ _
  | exact lt_sizeOf_cons_body _ _
  | exact lt_sizeOf_cons_tail _ _
  | decreasing_tactic

private theorem peelBAuxFlat_wfCheck {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → (budget depth : Nat) →
    ∀ {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)},
    VEnvWf Γ Γ' inVD outVD inVE → LEnvWf Γ' Δ Δ' inLD outLD inLE →
    tb.wfCheck Γ Δ = true →
    (peelBAuxFlat budget depth tb inVD inVE inLD inLE outVD outLD).wfCheck Γ' Δ' = true
  | _, .nil, _, _ => fun _ _ _ => rfl
  | _, .cons (ts := ts) b bs, budget, depth => fun hV hL hwf => by
    have ⟨hb, hbs⟩ := wf_cons hwf
    dsimp only [peelBAuxFlat, TBlocks.wfCheck]; simp only [Bool.and_eq_true]
    rw [insertFreshWith_var_eq]
    exact ⟨peelAuxFlat_wfCheck b budget depth (hV.pushTup_fresh ts) (hL.push_Vout ts) hb,
      peelBAuxFlat_wfCheck bs budget depth hV hL hbs⟩
termination_by _ tb => sizeOf tb
decreasing_by all_goals first
  | exact lt_sizeOf_cons_body _ _
  | exact lt_sizeOf_cons_tail _ _
  | decreasing_tactic
end

/-- `Peel.peelFlat` preserves `wfCheck`. -/
theorem peelFlat_wfCheck {as rs : List Ty} (tf : TFlat rs) (budget : Nat := 40)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (peelFlat as tf budget).wfCheck (pushTypes as []) [] = true := by
  dsimp only [peelFlat]
  split
  · refine peelAuxFlat_wfCheck tf budget 0 (VEnvWf.init as)
      ⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩ hwf
  · exact hwf

/-! ## Covariant Monotonicity of `denote` (`denote_wp_mono`) and `LEnvWp` -/

private def LblMono (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ {ts : List Ty} (j : Nat) (j₁ : Cont ts),
    lookupL ls₁ ts j = some j₁ →
    ∃ j₂ : Cont ts, lookupL ls₂ ts j = some j₂ ∧ ∀ xs m, j₁ xs m → j₂ xs m

private theorem LblMono.cons_same {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}
    (h : LblMono ls₁ ls₂) {us : List Ty} (J : Cont us) :
    LblMono (⟨us, J⟩ :: ls₁) (⟨us, J⟩ :: ls₂) := by
  intro ts j j₁ hj₁
  cases j with
  | zero => exact ⟨j₁, hj₁, fun _ _ hx => hx⟩
  | succ j' => exact h j' j₁ hj₁

private theorem LblMono.pushTup {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} :
    {sig : List (List Ty)} → (Js : Tup Cont sig) → LblMono ls₁ ls₂ →
    LblMono (pushTup Js ls₁) (pushTup Js ls₂)
  | [], (), h => h
  | _ :: _, (J, Js), h => LblMono.pushTup Js (h.cons_same J)

mutual
private theorem denote_wp_mono (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (tf : TFlat rs) → {vs : List ((t : Ty) × Val t)} →
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} →
    LblMono ls₁ ls₂ →
    ∀ m, wp Γ₀ Q X (denote Val Cont tf vs ls₁) m → wp Γ₀ Q X (denote Val Cont tf vs ls₂) m
  | .let_ _ k, vs, _, _, hmono, m, h => by
    dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs _
    · rw [hda] at h; exact h
    · rw [hda] at h; exact OpCode.wp_mono _ _ (fun xs hxs => denote_wp_mono Γ₀ Q X k hmono m hxs) h
  | .roAddr _ _, _, _, _, _, _, h | .fnAddr _ _, _, _, _, _, _, h => False.elim h
  | .load _ a k, vs, _, _, hmono, m, h => by
    dsimp only [denote] at h ⊢
    cases hda : denoteArg vs a
    · rw [hda] at h; exact h
    · rw [hda] at h; obtain ⟨v, hv, hk⟩ := h
      exact ⟨v, hv, denote_wp_mono Γ₀ Q X k hmono m hk⟩
  | .store v a k, vs, _, _, hmono, m, h => by
    dsimp only [denote] at h ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at h; exact h
    | some v' =>
      cases hda : denoteArg vs a with
      | none => rw [hdv, hda] at h; exact h
      | some a' =>
        rw [hdv, hda] at h
        exact ⟨h.1, denote_wp_mono Γ₀ Q X k hmono _ h.2⟩
  | .call _ _ args k _, vs, _, _, hmono, m, h => by
    dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs args
    · rw [hda] at h; exact h
    · rw [hda] at h; obtain ⟨P, E, hG, hP, hE⟩ := h
      exact ⟨P, E, hG, fun r m' hr => denote_wp_mono Γ₀ Q X k hmono m' (hP r m' hr), hE⟩
  | .callTable _ _ idx args k, vs, _, _, hmono, m, h => by
    dsimp only [denote] at h ⊢
    cases hdi : denoteArg vs idx with
    | none => rw [hdi] at h; exact h
    | some _ =>
      cases hda : denoteArgs vs args with
      | none => rw [hdi, hda] at h; exact h
      | some _ =>
        rw [hdi, hda] at h; obtain ⟨f, hf, P, E, hG, hP, hE⟩ := h
        exact ⟨f, hf, P, E, hG, fun r m' hr => denote_wp_mono Γ₀ Q X k hmono m' (hP r m' hr), hE⟩
  | .callInd fn _ args _, vs, _, _, _, _, h => by
    dsimp only [denote] at h
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at h <;> exact False.elim h
  | .stackalloc size align ts body k, vs, _, _, hmono, m, ⟨hok, h⟩ =>
    ⟨hok, fun p bs hal hlen m_all hsep done hd₂ =>
      h p bs hal hlen m_all hsep done fun res m_out ⟨m', hm', hk⟩ =>
        hd₂ res m_out ⟨m', hm', denote_wp_mono Γ₀ Q X k hmono m' hk⟩⟩
  | .jnz c t e, vs, _, _, hmono, m, h => by
    dsimp only [denote] at h ⊢
    cases hdc : denoteArg vs c
    · rw [hdc] at h; exact h
    · rw [hdc] at h
      exact ⟨fun hc => denote_wp_mono Γ₀ Q X t hmono m (h.1 hc),
        fun hc => denote_wp_mono Γ₀ Q X e hmono m (h.2 hc)⟩
  | .jump (ts := ts) j args, vs, ls₁, ls₂, hmono, m, h => by
    dsimp only [denote] at h ⊢
    cases hlk1 : lookupL ls₁ ts j <;> cases hargs : denoteArgs vs args
    · rw [hlk1, hargs] at h; exact False.elim h
    · rw [hlk1, hargs] at h; exact False.elim h
    · rw [hlk1, hargs] at h; exact False.elim h
    · rw [hlk1, hargs] at h
      obtain ⟨j₂, hlk2, hjm⟩ := hmono j _ hlk1
      rw [hlk2]
      exact hjm _ m h
  | .ret _, _, _, _, _, _, h => h
  | .exit _ _, _, _, _, _, _, h => h
  | .hlt, _, _, _, _, _, h => h
  | .group bodies k, vs, _, _, hmono, m, h => by
    dsimp only [denote, wp] at h ⊢
    intro Js hc
    refine denote_wp_mono Γ₀ Q X k (hmono.pushTup Js) m (h Js ?_)
    exact closed_denote_mono Γ₀ Q X bodies (hmono.pushTup Js) hc

private theorem closed_denote_mono (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    {vs : List ((t : Ty) × Val t)} →
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} →
    {Js : Tup Cont sig} → LblMono ls₁ ls₂ →
    Closed Γ₀ Q X (denoteB Val Cont tb vs ls₂) Js →
    Closed Γ₀ Q X (denoteB Val Cont tb vs ls₁) Js
  | [], .nil, _, _, _, (), _, _ => trivial
  | _ :: _, .cons b bs, _, _, _, (J, Js), hmono, hc => by
    dsimp only [denoteB, Closed] at hc ⊢
    refine ⟨fun xs m hb => hc.1 xs m (denote_wp_mono Γ₀ Q X b hmono m hb), ?_⟩
    exact closed_denote_mono Γ₀ Q X bs hmono hc.2
end

private def LEnvWp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (Γ' : List Ty) (vs' : List ((t : Ty) × Val t))
    (Δ Δ' : List (List Ty)) (inLD outLD : Nat)
    (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts))
    (ls ls' : List ((ts : List Ty) × Cont ts)) : Prop :=
  Δ.length = inLD ∧ CtxTypes Δ ls ∧ Δ'.length = outLD ∧ CtxTypes Δ' ls' ∧
  ∀ (ts : List Ty) (j : Nat), j < Δ.length → listGet? Δ j = some ts →
    ∃ (p : PeelLFlat rs ts) (Jsrc : Cont ts),
      inLE.find? (inLD - 1 - j) = some ⟨ts, p⟩ ∧
      lookupL ls ts j = some Jsrc ∧
      match p with
      | .outer outLbl =>
        outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts ∧
        ∃ J' : Cont ts, lookupL ls' ts (outLD - 1 - outLbl) = some J' ∧
          ∀ xs m, Jsrc xs m → J' xs m
      | .subst _ k =>
        ∀ (Γc : List Ty) (Δc : List (List Ty))
          (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
          (args : Tup (Arg K) ts),
          CtxTypes Γc vsc → CtxTypes Δc lsc →
          VExtends Γ' Γc → VExtendsVal vs' vsc →
          LExtends Δ' Δc → LExtendsCont ls' lsc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          ∀ (args' : Tup (Arg Val) ts),
            denoteArgs vsc (idxArgs Γc.length args) = some args' →
            ∀ m, Jsrc (vals args') m →
              wp Γ₀ Q X (denote Val Cont (k Γc.length Δc.length args) vsc lsc) m
      | .probe _ => False

private theorem LEnvWp.cons {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE ls ls')
    {ts : List Ty} (p : PeelLFlat rs ts) (Jsrc : Cont ts)
    (hp : match p with
      | .outer outLbl =>
        outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts ∧
        ∃ J' : Cont ts, lookupL ls' ts (outLD - 1 - outLbl) = some J' ∧
          ∀ xs m, Jsrc xs m → J' xs m
      | .subst _ k =>
        ∀ (Γc : List Ty) (Δc : List (List Ty))
          (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
          (args : Tup (Arg K) ts),
          CtxTypes Γc vsc → CtxTypes Δc lsc →
          VExtends Γ' Γc → VExtendsVal vs' vsc →
          LExtends Δ' Δc → LExtendsCont ls' lsc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          ∀ (args' : Tup (Arg Val) ts),
            denoteArgs vsc (idxArgs Γc.length args) = some args' →
            ∀ m, Jsrc (vals args') m →
              wp Γ₀ Q X (denote Val Cont (k Γc.length Δc.length args) vsc lsc) m
      | .probe _ => False) :
    LEnvWp Γ₀ Q X Γ' vs' (ts :: Δ) Δ' (inLD + 1) outLD
      (inLE.insert inLD ⟨ts, p⟩) (⟨ts, Jsrc⟩ :: ls) ls' := by
  refine ⟨by rw [List.length_cons, hL.1], .cons hL.2.1, hL.2.2.1, hL.2.2.2.1,
    fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨p, Jsrc, ?_, ?_, hp⟩
    · rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self]
    · dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self ts Jsrc
  | succ i =>
    dsimp only [listGet?] at hget
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    obtain ⟨p', Jsrc', hfP, hls, hbp'⟩ := hL.2.2.2.2 ts' i hj hget
    have hne : inLD - 1 - i ≠ inLD := by have := hL.1; omega
    refine ⟨p', Jsrc', ?_, hls, hbp'⟩
    rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
    exact hfP

private theorem LEnvWp.ext {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' Γc : List Ty} {vsc vs' : List ((t : Ty) × Val t)}
    {Δ Δ' Δc : List (List Ty)} {inLD : Nat}
    {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    {ls ls' lsc : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLE ls ls')
    (hΔc : CtxTypes Δc lsc)
    (hVext : VExtends Γ' Γc) (hVval : VExtendsVal vs' vsc)
    (hLext : LExtends Δ' Δc) (hLcont : LExtendsCont ls' lsc) :
    LEnvWp Γ₀ Q X Γc vsc Δ Δc inLD Δc.length inLE ls lsc := by
  have hlen' : Δ'.length = ls'.length := ctxTypes_len_eq hL.2.2.2.1
  have hlenc : Δc.length = lsc.length := ctxTypes_len_eq hΔc
  refine ⟨hL.1, hL.2.1, rfl, hΔc, fun ts j hj hget => ?_⟩
  obtain ⟨p, Jsrc, hfP, hls, hp⟩ := hL.2.2.2.2 ts j hj hget
  refine ⟨p, Jsrc, hfP, hls, ?_⟩
  cases p with
  | outer outLbl =>
    rw [hL.2.2.1] at hp
    obtain ⟨hout, hget', J', hls', hjm⟩ := hp
    refine ⟨Nat.lt_of_lt_of_le hout hLext.1, (hLext.2 outLbl hout).trans hget', J', ?_, hjm⟩
    dsimp only [lookupL] at hls' ⊢
    rw [hlenc, hLcont.2 outLbl (hlen' ▸ hout), ← hlen']
    exact hls'
  | subst _ k =>
    intro Γ2 Δ2 vs2 ls2 args hΓ2 hΔ2 hV2 hVv2 hL2 hLc2 hc2 args' hda m hj0
    exact hp Γ2 Δ2 vs2 ls2 args hΓ2 hΔ2 (hVext.trans hV2) (hVval.trans hVv2)
      (hLext.trans hL2) (hLcont.trans hLc2) hc2 args' hda m hj0
  | probe _ => exact hp

private theorem LEnvWp.push_Vout {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE ls ls')
    {ts : List Ty} (xs : Tup Val ts) :
    LEnvWp Γ₀ Q X (pushTypes ts Γ') (pushTup xs vs') Δ Δ' inLD outLD inLE ls ls' := by
  have hL0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLE ls ls' := hL.2.2.1 ▸ hL
  simpa [hL.2.2.1] using
    hL0.ext hL.2.2.2.1 (VExtends.pushTypes_right ts Γ') (VExtendsVal.pushTup_right xs vs')
      (LExtends.refl Δ') (LExtendsCont.refl ls')

private theorem LEnvWp.push_outer {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE ls ls' →
    LEnvWp Γ₀ Q X Γ' vs' (pushTypes sig Δ) (pushTypes sig Δ') (inLD + sig.length)
      (outLD + sig.length)
      (insertTupEnv inLD inLE (toOuterTupFlat (Tup.levels sig outLD)))
      (pushTup Js ls) (pushTup Js ls')
  | [], (), hL => hL
  | ts :: sig', (J, Js), hL => by
    dsimp only [Tup.levels, toOuterTupFlat, pushTypes, pushTup, insertTupEnv]
    have hL0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLE ls ls' := hL.2.2.1 ▸ hL
    have hL1 : LEnvWp Γ₀ Q X Γ' vs' Δ (ts :: Δ') inLD (outLD + 1) inLE ls (⟨ts, J⟩ :: ls') := by
      simpa [hL.2.2.1, Nat.add_comm 1 outLD] using
        hL0.ext (.cons hL.2.2.2.1) (VExtends.refl Γ') (VExtendsVal.refl vs')
          (LExtends.cons_right ts Δ') (LExtendsCont.cons_right J ls')
    have hL2 := hL1.cons (.outer outLD) J ⟨Nat.lt_succ_self _, by
      rw [Nat.add_sub_cancel, Nat.sub_self]; rfl, J, by
      dsimp only [lookupL, listGet?]; rw [Nat.add_sub_cancel, Nat.sub_self]
      exact PassFlatKit.castListTy_self ts J, fun _ _ hx => hx⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 sig'.length] using
      LEnvWp.push_outer Js hL2

private theorem LEnvWp.wf {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE ls ls')
    (hwfSubst : ∀ (j : Nat) (ts : List Ty) (id : Nat) (k : Nat → Nat → Tup (Arg K) ts → TFlat rs),
      j < Δ.length → listGet? Δ j = some ts →
      inLE.find? (inLD - 1 - j) = some ⟨ts, .subst id k⟩ →
      ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
        VExtends Γ' Γc → LExtends Δ' Δc →
        checkArgs Γc (idxArgs Γc.length args) = true →
        (k Γc.length Δc.length args).wfCheck Γc Δc = true) :
    LEnvWf Γ' Δ Δ' inLD outLD inLE := by
  refine ⟨hL.1, hL.2.2.1, fun ts j hj hget => ?_⟩
  obtain ⟨p, _, hfP, _, hp⟩ := hL.2.2.2.2 ts j hj hget
  refine ⟨p, hfP, ?_⟩
  cases p with
  | outer _ => exact ⟨hp.1, hp.2.1⟩
  | subst id k => exact hwfSubst j ts id k hj hget hfP
  | probe _ => exact hp

/-! ## Soundness (`peelFlat_spec`) -/

mutual
private theorem peelAuxFlat_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (tf : TFlat rs) → (budget depth : Nat) →
    {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × Arg K t)} → {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)} →
    {vs vs' : List ((t : Ty) × Val t)} → {ls ls' : List ((ts : List Ty) × Cont ts)} →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE ls ls' →
    tf.wfCheck Γ Δ = true → (m : Mem 64) →
    wp Γ₀ Q X (denote Val Cont tf vs ls) m →
    wp Γ₀ Q X (denote Val Cont
      (peelAuxFlat budget depth tf inVD inVE inLD inLE outVD outLD) vs' ls') m
  | .let_ (ts := ts) (.mk code args) k, budget, depth, _, _, _, _, _, _, _, _, _, _, vs, _, ls, _,
      hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
    obtain ⟨args'', hda', hv⟩ := denoteArgs_resolveEnvArgs_vals hV hwf.1 args' hda
    dsimp only [peelAuxFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']
    dsimp only [wp, Op.wp] at h ⊢
    rw [hv]
    refine OpCode.wp_mono code _ (fun xs hxs => ?_) h
    rw [insertFreshWith_var_eq]
    exact peelAuxFlat_wp Γ₀ Q X k budget depth (hV.pushTup_fresh xs) (hL.push_Vout xs) hwf.2 m hxs
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .load t a k, budget, depth, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨a', hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1
    obtain ⟨a'', hda', hv⟩ := denoteArg_resolveEnvArg_val hV hwf.1 a' hda
    dsimp only [peelAuxFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']
    dsimp only [wp] at h ⊢
    rw [hv]
    rcases h with ⟨v, hvload, hk⟩
    refine ⟨v, hvload, ?_⟩
    simpa only [pushTypes, pushTup, Tup.levels, toArgTup, insertTupEnv, List.length_singleton,
      Nat.zero_add] using
      peelAuxFlat_wp Γ₀ Q X k budget depth (hV.pushTup_fresh (ts := [t]) (v, ()))
        (hL.push_Vout (ts := [t]) (v, ())) hwf.2 m hk
  | .store v a k, budget, depth, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨v', hdv⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
    obtain ⟨a', hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.2
    obtain ⟨v'', hdv', hvv⟩ := denoteArg_resolveEnvArg_val hV hwf.1.1 v' hdv
    obtain ⟨a'', hda', hva⟩ := denoteArg_resolveEnvArg_val hV hwf.1.2 a' hda
    dsimp only [peelAuxFlat, denote] at h ⊢
    rw [hdv, hda] at h; rw [hdv', hda']
    dsimp only [wp] at h ⊢
    rw [hvv, hva]
    exact ⟨h.1, peelAuxFlat_wp Γ₀ Q X k budget depth hV hL hwf.2 _ h.2⟩
  | .call _ _ args k _, budget, depth, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hV, hL, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
    obtain ⟨args'', hda', hv⟩ := denoteArgs_resolveEnvArgs_vals hV hwf.1 args' hda
    dsimp only [peelAuxFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']
    dsimp only [wp] at h ⊢
    rw [hv]
    rcases h with ⟨P, E, hG, hP, hE⟩
    refine ⟨P, E, hG, fun r m' hr => ?_, hE⟩
    rw [insertFreshWith_var_eq]
    exact peelAuxFlat_wp Γ₀ Q X k budget depth (hV.pushTup_fresh r) (hL.push_Vout r)
      hwf.2 m' (hP r m' hr)
  | .callTable _ _ idx args k, budget, depth, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hV, hL, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨idx', hdi⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
    obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1.2
    obtain ⟨idx'', hdi', hvi⟩ := denoteArg_resolveEnvArg_val hV hwf.1.1 idx' hdi
    obtain ⟨args'', hda', hv⟩ := denoteArgs_resolveEnvArgs_vals hV hwf.1.2 args' hda
    dsimp only [peelAuxFlat, denote] at h ⊢
    rw [hdi, hda] at h; rw [hdi', hda']
    dsimp only [wp] at h ⊢
    rw [hvi, hv]
    rcases h with ⟨f, hf, P, E, hG, hP, hE⟩
    refine ⟨f, hf, P, E, hG, fun r m' hr => ?_, hE⟩
    rw [insertFreshWith_var_eq]
    exact peelAuxFlat_wp Γ₀ Q X k budget depth (hV.pushTup_fresh r) (hL.push_Vout r)
      hwf.2 m' (hP r m' hr)
  | .callInd fn _ args _, _, _, _, _, _, _, _, _, _, _, _, _, vs, _, _, _, _, _, _, _, h => by
    dsimp only [denote] at h
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at h <;> exact False.elim h
  | .stackalloc size align ts body k, budget, depth, Γ, Γ', _, _, inVD, outVD, _, _, inVE, _,
      vs, vs', ls, _, hV, hL, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [peelAuxFlat, denote, wp] at h ⊢
    refine ⟨h.1, fun p bs hal hlen m_all hsep done hd₂ => ?_⟩
    have hd₁ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wp Γ₀ Q X (denote Val Cont k (pushTup res vs) ls) m') → done res m_out := by
      intro res m_out ⟨m', hm', hk⟩
      refine hd₂ res m_out ⟨m', hm', ?_⟩
      rw [insertFreshWith_var_eq]
      exact peelAuxFlat_wp Γ₀ Q X k budget depth (hV.pushTup_fresh res) (hL.push_Vout res)
        hwf.2 m' hk
    have hVb : VEnvOk (i64 :: Γ) (i64 :: Γ') (inVD + 1) (outVD + 1)
        (inVE.insert inVD ⟨i64, .var outVD⟩) (⟨i64, p⟩ :: vs) (⟨i64, p⟩ :: vs') := by
      simpa only [pushTypes, pushTup, Tup.levels, toArgTup, insertTupEnv, List.length_singleton,
        Nat.zero_add] using hV.pushTup_fresh (ts := [i64]) (p, ())
    let Q' : Post rs := fun r m_out =>
      ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m'
    let X' : XPost := fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out
    have hL0 : LEnvWp Γ₀ Q' X' (i64 :: Γ') (⟨i64, p⟩ :: vs') [] [ts] 0 1 .empty [] [⟨ts, done⟩] :=
      ⟨rfl, .nil, rfl, .cons .nil, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
    have hLb := hL0.cons (.outer 0) done ⟨Nat.zero_lt_one, rfl, done, by
      dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self ts done,
      fun _ _ hx => hx⟩
    exact peelAuxFlat_wp Γ₀ Q' X' body budget depth hVb hLb hwf.1 m_all
      (h.2 p bs hal hlen m_all hsep done hd₁)
  | .jnz c t e, budget, depth, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨c', hdc⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
    obtain ⟨c'', hdc', hv⟩ := denoteArg_resolveEnvArg_val hV hwf.1.1 c' hdc
    dsimp only [peelAuxFlat, denote] at h ⊢
    rw [hdc] at h; rw [hdc']
    dsimp only [wp] at h ⊢
    rw [hv]
    exact ⟨fun ht => peelAuxFlat_wp Γ₀ Q X t budget depth hV hL hwf.1.2 m (h.1 ht),
      fun he => peelAuxFlat_wp Γ₀ Q X e budget depth hV hL hwf.2 m (h.2 he)⟩
  | .jump (ts := ts) j args, _, _, _, Γ', Δ, Δ', _, _, _, outLD, _, _, vs, vs', ls, ls',
      hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.2
    obtain ⟨args'', hda', hv⟩ := denoteArgs_resolveEnvArgs_vals hV hwf.2 args' hda
    cases hget : listGet? Δ j with
    | none => simp [hget] at hwf
    | some ts' =>
      have hjlt : j < Δ.length := PassFlatKit.listGet?_lt_length hget
      rw [hget] at hwf
      have hts : ts' = ts := by
        have h1 := hwf.1
        dsimp only at h1
        cases hdec : listTyDecEq ts' ts with
        | isTrue heq => exact heq
        | isFalse _ => rw [hdec] at h1; cases h1
      subst hts
      obtain ⟨p, Jsrc, hfP, hls, hp⟩ := hL.2.2.2.2 ts' j hjlt hget
      dsimp only [denote] at h; rw [hls, hda] at h; dsimp only [wp] at h
      dsimp only [peelAuxFlat, resolveLabel]; rw [hfP]; dsimp only
      rw [PassFlatKit.castListTy_self]
      cases p with
      | outer outLbl =>
        obtain ⟨hout, _, J', hls', hjm⟩ := hp
        have hlk' : lookupL ls' ts' (idxLabel outLD outLbl) = some J' := by
          dsimp only [idxLabel]; simp only [hout, ↓reduceIte]; exact hls'
        dsimp only [denote]; rw [hlk', hda']; dsimp only [wp]
        rw [hv]; exact hjm _ m h
      | subst _ k =>
        rw [← hv] at h
        have hVd : Γ'.length = _ := hV.2.2.1
        have hLd : Δ'.length = outLD := hL.2.2.1
        have hcargs := checkArgs_resolveEnvArgs hV.wf hwf.2
        rw [← hVd] at hcargs hda'
        rw [← hVd, ← hLd]
        exact hp Γ' Δ' vs' ls' _ hV.2.2.2.1 hL.2.2.2.1
          (VExtends.refl Γ') (VExtendsVal.refl vs') (LExtends.refl Δ') (LExtendsCont.refl ls')
          hcargs args'' hda' m h
      | probe _ => exact False.elim hp
  | .ret vs0, _, _, _, _, _, _, _, _, _, _, _, _, vs, _, _, _, hV, _, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf
    obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
    obtain ⟨args'', hda', hv⟩ := denoteArgs_resolveEnvArgs_vals hV hwf args' hda
    dsimp only [peelAuxFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']
    dsimp only [wp] at h ⊢; rw [hv]; exact h
  | .exit _ args, _, _, _, _, _, _, _, _, _, _, _, _, vs, _, _, _, hV, _, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf
    obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
    obtain ⟨args'', hda', hv⟩ := denoteArgs_resolveEnvArgs_vals hV hwf args' hda
    dsimp only [peelAuxFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']
    dsimp only [wp] at h ⊢; rw [hv]; exact h
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .group (sig := []) bodies entry, budget, depth, _, _, _, _, _, _, _, _, _, _,
      vs, vs', ls, ls', hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    rw [peelAuxFlat_group_nil]
    dsimp only [denote, wp] at h ⊢
    intro Js hc'
    exact peelAuxFlat_wp Γ₀ Q X entry budget depth hV (LEnvWp.push_outer Js hL) hwf.2 m
      (h Js (peelBAuxFlat_closed_aux Γ₀ Q X bodies budget depth hV
        (LEnvWp.push_outer Js hL) Js hwf.1 hc'))
  | .group (sig := [ts]) (.cons b .nil) entry, budget, depth, Γ, Γ', Δ, Δ', inVD, outVD,
      inLD, outLD, inVE, inLE, vs, vs', ls, ls', hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    rw [peelAuxFlat_group_one]; dsimp only
    by_cases hcan : canPeel budget
        (peelMetricsFlat 0 1 (inLD + 1) (inLE.insert inLD ⟨ts, .probe 0⟩) b)
        (peelMetricsFlat 0 1 (inLD + 1) (inLE.insert inLD ⟨ts, .probe 0⟩) entry) = true
    · simp only [hcan, ↓reduceIte]
      let mb := peelMetricsFlat 0 1 (inLD + 1) (inLE.insert inLD ⟨ts, .probe 0⟩) b
      let remB := (budget - mb.size) / 2
      let remIter2 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd2 old2 backArgs =>
        let remBodies := peelBAuxFlat remB (depth + 1) (TBlocks.cons (ts := ts) b .nil)
          inVD inVE (inLD + 1) (inLE.insert inLD ⟨ts, .outer old2⟩) ovd2 (old2 + 1)
        .group (sig := [ts]) remBodies (.jump 0 (idxArgs ovd2 backArgs))
      let iter1 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd1 old1 args1 =>
        peelAuxFlat remB (depth + 1) b (inVD + ts.length) (insertTupEnv inVD inVE args1)
          (inLD + 1) (inLE.insert inLD ⟨ts, .subst (2 * depth) remIter2⟩) ovd1 old1
      let J_src : Cont ts := fun xs m' =>
        ∀ Js : Tup Cont [ts],
          Closed Γ₀ Q X (denoteB Val Cont (.cons (ts := ts) b .nil) vs (pushTup Js ls)) Js →
          Js.1 xs m'
      have hclosed_src : Closed Γ₀ Q X
          (denoteB Val Cont (.cons (ts := ts) b .nil) vs (⟨ts, J_src⟩ :: ls))
          (J_src, ()) := by
        dsimp only [denoteB, Closed]
        refine ⟨fun xs m' hbi Js hcJs => ?_, trivial⟩
        have hmono : LblMono (⟨ts, J_src⟩ :: ls) (⟨ts, Js.1⟩ :: ls) := by
          intro ts0 j j₁ hj₁
          cases j with
          | zero =>
            dsimp only [lookupL, listGet?] at hj₁ ⊢
            cases hcast : castListTy ts ts0 J_src with
            | none => rw [hcast] at hj₁; cases hj₁
            | some J0 =>
              have hteq : ts = ts0 := by
                unfold castListTy at hcast; split at hcast
                · assumption
                · cases hcast
              subst hteq
              rw [PassFlatKit.castListTy_self] at hcast hj₁
              injection hcast with hjeq; subst hjeq
              injection hj₁ with hj1eq; subst hj1eq
              rw [PassFlatKit.castListTy_self]
              exact ⟨Js.1, rfl, fun ys m'' hy => hy Js hcJs⟩
          | succ _ => exact ⟨j₁, hj₁, fun _ _ hx => hx⟩
        have hm := denote_wp_mono Γ₀ Q X b hmono m' hbi
        exact hcJs.1 xs m' hm
      dsimp only [denote, wp] at h
      have hk_src := h (J_src, ()) hclosed_src
      have hIter1Wp : LEnvWp Γ₀ Q X Γ' vs' (ts :: Δ) Δ' (inLD + 1) outLD
          (inLE.insert inLD ⟨ts, .subst (2 * depth + 1) iter1⟩) (⟨ts, J_src⟩ :: ls) ls' := by
        refine hL.cons _ J_src fun Γ1 Δ1 vs1 ls1 initArgs hΓ1 hΔ1 hVext1 hVval1 hLext1 hLcont1
            hinitc initArgs' hdinit m1 hjsrc => ?_
        let J_step : Cont ts := fun xs m' =>
          wp Γ₀ Q X (denote Val Cont b (pushTup xs vs) (⟨ts, J_src⟩ :: ls)) m'
        have hclosed_step : Closed Γ₀ Q X
            (denoteB Val Cont (.cons (ts := ts) b .nil) vs (⟨ts, J_step⟩ :: ls))
            (J_step, ()) := by
          dsimp only [denoteB, Closed]
          refine ⟨fun xs m' hbi => ?_, trivial⟩
          have hmono : LblMono (⟨ts, J_step⟩ :: ls) (⟨ts, J_src⟩ :: ls) := by
            intro ts0 j j₁ hj₁
            cases j with
            | zero =>
              dsimp only [lookupL, listGet?] at hj₁ ⊢
              cases hcast : castListTy ts ts0 J_step with
              | none => rw [hcast] at hj₁; cases hj₁
              | some J0 =>
                have hteq : ts = ts0 := by
                  unfold castListTy at hcast; split at hcast
                  · assumption
                  · cases hcast
                subst hteq
                rw [PassFlatKit.castListTy_self] at hcast hj₁
                injection hcast with hjeq; subst hjeq
                injection hj₁ with hj1eq; subst hj1eq
                rw [PassFlatKit.castListTy_self]
                exact ⟨J_src, rfl, fun ys m'' hy => hclosed_src.1 ys m'' hy⟩
            | succ _ => exact ⟨j₁, hj₁, fun _ _ hx => hx⟩
          exact denote_wp_mono Γ₀ Q X b hmono m' hbi
        have hstep := hjsrc (J_step, ()) hclosed_step
        have hV1 : VEnvOk Γ Γ1 inVD Γ1.length inVE vs vs1 :=
          (hV.2.2.1 ▸ hV).extend_out hΓ1 hVext1 hVval1
        have hV1a := hV1.pushTup_args initArgs initArgs' hinitc hdinit
        have hL1 : LEnvWp Γ₀ Q X Γ1 vs1 Δ Δ1 inLD Δ1.length inLE ls ls1 :=
          (hL.2.2.1 ▸ hL).ext hΔ1 hVext1 hVval1 hLext1 hLcont1
        have hRemWp : LEnvWp Γ₀ Q X Γ1 vs1 (ts :: Δ) Δ1 (inLD + 1) Δ1.length
            (inLE.insert inLD ⟨ts, .subst (2 * depth) remIter2⟩) (⟨ts, J_src⟩ :: ls) ls1 := by
          refine hL1.cons _ J_src fun Γ2 Δ2 vs2 ls2 backArgs hΓ2 hΔ2 hVext2 hVval2 hLext2 hLcont2
              hbackc backArgs' hdback m2 hbsrc => ?_
          dsimp only [remIter2, denote, wp]
          intro Js hc_rem
          have hL2 : LEnvWp Γ₀ Q X Γ2 vs2 Δ Δ2 inLD Δ2.length inLE ls ls2 :=
            hL1.ext hΔ2 hVext2 hVval2 hLext2 hLcont2
          have hc_src_rem : Closed Γ₀ Q X
              (denoteB Val Cont (.cons (ts := ts) b .nil) vs (pushTup Js ls)) Js := by
            have hV2 : VEnvOk Γ Γ2 inVD Γ2.length inVE vs vs2 :=
              (hV1.2.2.1 ▸ hV1).extend_out hΓ2 hVext2 hVval2
            have hL2' : LEnvWp Γ₀ Q X Γ2 vs2 Δ (ts :: Δ2) inLD (Δ2.length + 1) inLE ls
                (⟨ts, Js.1⟩ :: ls2) := by
              simpa [Nat.add_comm 1 Δ2.length] using
                hL2.ext (.cons hΔ2) (VExtends.refl Γ2) (VExtendsVal.refl vs2)
                  (LExtends.cons_right ts Δ2) (LExtendsCont.cons_right Js.1 ls2)
            have hL2'' := hL2'.cons (.outer Δ2.length) Js.1 ⟨Nat.lt_succ_self _, by
              rw [Nat.add_sub_cancel, Nat.sub_self]; rfl, Js.1, by
              dsimp only [lookupL, listGet?]; rw [Nat.add_sub_cancel, Nat.sub_self]
              exact PassFlatKit.castListTy_self ts Js.1, fun _ _ hx => hx⟩
            dsimp only [peelBAuxFlat, denoteB, Closed] at hc_rem ⊢
            rw [insertFreshWith_var_eq] at hc_rem
            refine ⟨fun xs m'' hbi => hc_rem.1 xs m'' ?_, trivial⟩
            exact peelAuxFlat_wp Γ₀ Q X b remB (depth + 1) (hV2.pushTup_fresh xs)
              (hL2''.push_Vout xs) (wf_cons hwf.1).1 m'' hbi
          have hjump_goal := hbsrc Js hc_src_rem
          have hlk0 : lookupL (pushTup Js ls2) ts 0 = some Js.1 := by
            rcases Js with ⟨J0, Js_nil⟩; cases Js_nil
            dsimp only [pushTup, lookupL, listGet?]; exact PassFlatKit.castListTy_self ts J0
          rw [hlk0, hdback]
          exact hjump_goal
        exact peelAuxFlat_wp Γ₀ Q X b remB (depth + 1) hV1a hRemWp (wf_cons hwf.1).1 m1 hstep
      exact peelAuxFlat_wp Γ₀ Q X entry budget (depth + 1) hV hIter1Wp hwf.2 m hk_src
    · simp only [hcan, Bool.false_eq_true, ↓reduceIte]
      dsimp only [denote, wp] at h ⊢
      intro Js hc'
      exact peelAuxFlat_wp Γ₀ Q X entry budget depth hV (LEnvWp.push_outer Js hL) hwf.2 m
        (h Js (peelBAuxFlat_closed_aux Γ₀ Q X (.cons (ts := ts) b .nil) budget depth hV
          (LEnvWp.push_outer Js hL) Js hwf.1 hc'))
  | .group (sig := _ :: _ :: _) bodies entry, budget, depth, _, _, _, _, _, _, _, _, _, _,
      vs, vs', ls, ls', hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    rw [peelAuxFlat_group_two]
    dsimp only [denote, wp] at h ⊢
    intro Js hc'
    exact peelAuxFlat_wp Γ₀ Q X entry budget depth hV (LEnvWp.push_outer Js hL) hwf.2 m
      (h Js (peelBAuxFlat_closed_aux Γ₀ Q X bodies budget depth hV
        (LEnvWp.push_outer Js hL) Js hwf.1 hc'))
termination_by tf => sizeOf tf
decreasing_by all_goals first
  | exact lt_sizeOf_group_bodies _ _
  | exact lt_sizeOf_group_single_b _ _
  | exact lt_sizeOf_cons_body _ _
  | exact lt_sizeOf_cons_tail _ _
  | decreasing_tactic

private theorem peelBAuxFlat_closed_aux (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → (budget depth : Nat) →
    ∀ {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls ls' : List ((ts : List Ty) × Cont ts)},
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE ls ls' →
    (Js : Tup Cont sig) → tb.wfCheck Γ Δ = true →
    Closed Γ₀ Q X (denoteB Val Cont
      (peelBAuxFlat budget depth tb inVD inVE inLD inLE outVD outLD) vs' ls') Js →
    Closed Γ₀ Q X (denoteB Val Cont tb vs ls) Js
  | _, .nil, _, _ => fun _ _ _ _ _ => trivial
  | _, .cons b bs, budget, depth => fun hV hL (J, Js') hwf hc' => by
    have ⟨hb, hbs⟩ := wf_cons hwf
    dsimp only [peelBAuxFlat, denoteB, Closed] at hc' ⊢
    refine ⟨fun xs m hb' => ?_,
      peelBAuxFlat_closed_aux Γ₀ Q X bs budget depth hV hL Js' hbs hc'.2⟩
    refine hc'.1 xs m ?_
    rw [insertFreshWith_var_eq]
    exact peelAuxFlat_wp Γ₀ Q X b budget depth (hV.pushTup_fresh xs) (hL.push_Vout xs) hb m hb'
termination_by _ tb => sizeOf tb
decreasing_by all_goals first
  | exact lt_sizeOf_cons_body _ _
  | exact lt_sizeOf_cons_tail _ _
  | decreasing_tactic
end

/-- `Peel.peelFlat` refines `Func.spec` on `denoteFunc`. -/
theorem peelFlat_spec {as rs : List Ty} (tf : TFlat rs) (budget : Nat := 40)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.spec Γ (denoteFunc (as := as) (peelFlat as tf budget)) xs m Q X := by
  dsimp only [peelFlat]
  split
  · dsimp only [Func.spec, Func.wp, denoteFunc] at h ⊢
    have hL0 : LEnvWp Γ Q X (pushTypes as []) (pushTup xs []) [] [] 0 0 .empty [] [] :=
      ⟨rfl, .nil, rfl, .nil, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
    exact peelAuxFlat_wp Γ Q X tf budget 0 (VEnvOk.init xs) hL0 hwf m h
  · exact h

/-- `Peel.peelFlat` preserves `Func.Wf` on `denoteFunc`. -/
theorem peelFlat_wf {as rs : List Ty} (tf : TFlat rs) (budget : Nat := 40) :
    (denoteFunc (as := as) (peelFlat as tf budget)).Wf :=
  Func.wf_of_denote _ rfl

/-- `Peel.peelFlat as tf budget = reifyFunc (Func.peel (denoteFunc tf) budget)` under `wfCheck`. -/
theorem denoteFunc_peelFlat {as rs : List Ty} (tf : TFlat rs) (budget : Nat := 40)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (peelFlat as tf budget) =
      Func.peel (denoteFunc (as := as) tf) budget := by
  dsimp only [peelFlat, Func.peel]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  split <;> rfl

theorem peelFlat_eq {as rs : List Ty} (tf : TFlat rs) (budget : Nat := 40)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    peelFlat as tf budget = reifyFunc (Func.peel (denoteFunc (as := as) tf) budget) := by
  rw [← denoteFunc_peelFlat tf budget hwf,
    reifyFunc_denoteFunc_eq _ (peelFlat_wfCheck tf budget hwf)]

theorem peelFlatFn_wfCheck (f : TFlatFn) (budget : Nat := 40) (hwf : f.wfCheck = true) :
    (peelFlatFn f budget).wfCheck = true :=
  peelFlat_wfCheck f.body budget hwf

theorem peelFlatFn_toFn (f : TFlatFn) (budget : Nat := 40) (hwf : f.wfCheck = true) :
    (peelFlatFn f budget).toFn = Fn.peel f.toFn budget := by
  dsimp only [peelFlatFn, TFlatFn.toFn, Fn.peel]
  exact congrArg (Fn.mk f.name f.as f.rs) (denoteFunc_peelFlat f.body budget hwf)

end Peel

/-- Closed-function well-formedness preservation for `Func.peel`. -/
theorem Func.peel_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (maxLoopSize : Nat := 40) : (Func.peel f maxLoopSize).Wf := by
  dsimp only [Func.peel]
  split
  · exact Func.wf_of_denote _ rfl
  · exact hf

/-- Closed-function WP refinement for `Func.peel`. -/
theorem Func.peel_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (maxLoopSize : Nat := 40) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.peel f maxLoopSize) xs m Q X := by
  dsimp only [Func.peel]
  cases hhas : Peel.hasPeelSite maxLoopSize (reifyFunc f) 0 .empty with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact h
  | true =>
    simp only [↓reduceIte]
    have hwf := PassFlatKit.reifyFunc_wfCheck hf
    have hren : Func.spec Γ (denoteFunc (as := as) (reifyFunc f)) xs m Q X :=
      Func.renorm_spec hf h
    have hsp := Peel.peelFlat_spec (reifyFunc f) maxLoopSize hwf hren
    dsimp only [Peel.peelFlat] at hsp
    rw [hhas] at hsp
    exact hsp

/-- Named-function well-formedness preservation for `Fn.peel`. -/
theorem Fn.peel_wf {fn : Fn} (hfn : fn.Wf) (maxLoopSize : Nat := 40) :
    (fn.peel maxLoopSize).Wf :=
  Func.peel_wf hfn maxLoopSize

/-- Named-function WP refinement for `Fn.peel`. -/
theorem Fn.peel_spec (fn : Fn) (hfn : fn.Wf) (maxLoopSize : Nat := 40)
    {Γ : Env} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) :
    Func.spec Γ (fn.peel maxLoopSize).body xs m Q X :=
  Func.peel_spec hfn maxLoopSize h

end LeanQbe.T
