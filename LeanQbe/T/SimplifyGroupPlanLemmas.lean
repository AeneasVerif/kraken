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

private theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  (Bool.and_eq_true a b).mp h

private theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true :=
  (Bool.and_eq_true a b).mpr ⟨ha, hb⟩

private theorem sub_one_sub_zero (n : Nat) : n + 1 - 1 - 0 = n :=
  Nat.add_sub_cancel n 1

private theorem sub_one_sub_succ (n i : Nat) : n + 1 - 1 - (i + 1) = n - 1 - i := by
  rw [Nat.add_sub_cancel, Nat.sub_add_eq, Nat.sub_right_comm]

private theorem sub_one_sub_ne_self : {n i : Nat} → i < n → n - 1 - i ≠ n
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | m + 1, i, _ => Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.sub_le m i))

private theorem sub_one_sub_add_one : {n l : Nat} → l < n → n + 1 - 1 - l = (n - 1 - l) + 1
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, _, h => Nat.succ_sub (Nat.le_of_lt_succ h)

private theorem add_succ_right_comm (a b : Nat) : a + (b + 1) = a + 1 + b :=
  (Nat.add_right_comm a 1 b).symm

private theorem listGet?_lt_len {α : Type} :
    (l : List α) → {i : Nat} → {x : α} → listGet? l i = some x → i < l.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (listGet?_lt_len xs h)

private theorem listGet?_self_none {α : Type} : (l : List α) → listGet? l l.length = none
  | [] => rfl
  | _ :: xs => listGet?_self_none xs

private theorem ctxTypes_len_eq {α : Type} {f : α → Type}
    {Γ : List α} {vs : List ((a : α) × f a)} (h : CtxTypes Γ vs) : Γ.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ ih => exact congrArg Nat.succ ih

private theorem ctxTypes_pushTup {α : Type} {f : α → Type} :
    {ts : List α} → {Γ : List α} → {vs : List ((a : α) × f a)} →
    CtxTypes Γ vs → (xs : Tup f ts) → CtxTypes (pushTypes ts Γ) (pushTup xs vs)
  | [], _, _, h, () => h
  | _ :: _, _, _, h, (_, xs) => ctxTypes_pushTup (.cons h) xs

/-! ## Prefix / Context-Extension Predicates (`SuffixExt`) -/

private def SuffixExt {α : Type} (xs ys : List α) : Prop :=
  xs.length ≤ ys.length ∧
  ∀ l < xs.length, listGet? ys (ys.length - 1 - l) = listGet? xs (xs.length - 1 - l)

private theorem SuffixExt.refl {α : Type} (xs : List α) : SuffixExt xs xs :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem SuffixExt.trans {α : Type} {xs ys zs : List α}
    (h1 : SuffixExt xs ys) (h2 : SuffixExt ys zs) : SuffixExt xs zs :=
  ⟨Nat.le_trans h1.1 h2.1, fun l hl =>
    (h2.2 l (Nat.lt_of_lt_of_le hl h1.1)).trans (h1.2 l hl)⟩

private theorem SuffixExt.cons_right {α : Type} (x : α) (xs : List α) :
    SuffixExt xs (x :: xs) :=
  ⟨Nat.le_succ _, fun _ hl => by
    dsimp only [List.length_cons]
    rw [sub_one_sub_add_one hl]
    rfl⟩

private theorem SuffixExt.pushTypes_right {α : Type} :
    (ts suf : List α) → SuffixExt suf (pushTypes ts suf)
  | [], _ => SuffixExt.refl _
  | t :: ts, suf => (SuffixExt.cons_right t suf).trans (SuffixExt.pushTypes_right ts (t :: suf))

private theorem SuffixExt.pushTup_right {α : Type} {V : α → Type} :
    {ts : List α} → (xs : Tup V ts) → (vs : List ((a : α) × V a)) →
    SuffixExt vs (pushTup xs vs)
  | [], (), vs => SuffixExt.refl vs
  | _ :: _, (x, xs), vs =>
    (SuffixExt.cons_right ⟨_, x⟩ vs).trans (SuffixExt.pushTup_right xs (⟨_, x⟩ :: vs))

/-! ## Value Environment Invariants (`VEnvWf`, `VEnvOk`) -/

private def VEnvWf (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × Arg K t)) : Prop :=
  Γ.length = inVD ∧ Γ'.length = outVD ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ w : Arg K t, inVE.find? (inVD - 1 - idx) = some ⟨t, w⟩ ∧
      checkArg Γ' t (idxArg outVD w) = true

private theorem checkArg_var_top (t : Ty) (Γ' : List Ty) (outVD : Nat) :
    checkArg (t :: Γ') t (idxArg (outVD + 1) (.var outVD)) = true := by
  dsimp only [idxArg]
  rw [ite_eq_left (Nat.lt_succ_self outVD), Nat.add_sub_cancel, Nat.sub_self]
  dsimp only [checkArg, listGet?]
  cases h : tyDecEq t t with
  | isTrue _ => rfl
  | isFalse hne => exact absurd rfl hne

private theorem tupFreshWith_var :
    (ts : List Ty) → (n : Nat) →
    tupFreshWith (fun {t} (x : K t) (_ : Nat) => (.var x : Arg K t)) ts (Tup.levels ts n) n =
      toArgTup (Tup.levels ts n)
  | [], _ => rfl
  | _ :: ts, n => by
    dsimp only [Tup.levels, tupFreshWith, toArgTup]
    rw [tupFreshWith_var ts (n + 1)]

private theorem VEnvWf.cons {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    {t : Ty} {w : Arg K t} (hw : checkArg Γ' t (idxArg outVD w) = true) :
    VEnvWf (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, w⟩) := by
  refine ⟨congrArg Nat.succ hV.1, hV.2.1, fun t' idx hi hget => ?_⟩
  cases idx with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨w, ?_, hw⟩
    rw [sub_one_sub_zero, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hget
    have hi' : i < Γ.length := Nat.lt_of_succ_lt_succ hi
    obtain ⟨w', hf', hwc'⟩ := hV.2.2 t' i hi' hget
    refine ⟨w', ?_, hwc'⟩
    rw [sub_one_sub_succ, Trie.find?_insert_ne _ _ (sub_one_sub_ne_self (hV.1 ▸ hi'))]
    exact hf'

private theorem checkArg_idxArg_ext {Γ' Γc : List Ty} (hExt : SuffixExt Γ' Γc)
    {t : Ty} {w : Arg K t} (hw : checkArg Γ' t (idxArg Γ'.length w) = true) :
    checkArg Γc t (idxArg Γc.length w) = true := by
  cases w with
  | imm _ => exact hw
  | var k =>
    dsimp only [idxArg] at hw ⊢
    by_cases hk : k < Γ'.length
    · rw [ite_eq_left hk] at hw
      rw [ite_eq_left (Nat.lt_of_lt_of_le hk hExt.1)]
      dsimp only [checkArg] at hw ⊢
      rw [hExt.2 k hk]
      exact hw
    · rw [ite_eq_right hk] at hw
      dsimp only [checkArg] at hw
      rw [listGet?_self_none] at hw
      cases hw

private theorem VEnvWf.extend_out {Γ Γ' Γc : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    (hExt : SuffixExt Γ' Γc) :
    VEnvWf Γ Γc inVD Γc.length inVE := by
  refine ⟨hV.1, rfl, fun t idx hi hget => ?_⟩
  obtain ⟨w, hf, hw⟩ := hV.2.2 t idx hi hget
  exact ⟨w, hf, checkArg_idxArg_ext hExt (hV.2.1.symm ▸ hw)⟩

private theorem VEnvWf.pushTup_args {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    VEnvWf Γ Γ' inVD outVD inVE →
    checkArgs Γ' (idxArgs outVD args) = true →
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD (sgpInsertTup inVD inVE args)
  | [], (), hV, _ => hV
  | _ :: ts, (_, args), hV, hc => by
    have ⟨hc1, hc2⟩ := band_true hc
    dsimp only [pushTypes, sgpInsertTup, List.length_cons]
    rw [add_succ_right_comm]
    exact VEnvWf.pushTup_args args (hV.cons hc1) hc2

private theorem VEnvWf.pushTup_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} :
    (ts : List Ty) →
    VEnvWf Γ Γ' inVD outVD inVE →
    VEnvWf (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
  | [], hV => hV
  | t :: ts, hV => by
    dsimp only [Tup.levels, toArgTup, pushTypes, sgpInsertTup, List.length_cons]
    have hV1 : VEnvWf Γ (t :: Γ') inVD (outVD + 1) inVE := by
      rw [← hV.2.1]
      exact hV.extend_out (SuffixExt.cons_right t Γ')
    rw [add_succ_right_comm inVD, add_succ_right_comm outVD]
    exact VEnvWf.pushTup_fresh ts (hV1.cons (checkArg_var_top t Γ' outVD))

private theorem VEnvWf.init (as : List Ty) :
    VEnvWf (pushTypes as []) (pushTypes as []) as.length as.length
      (sgpInitEnv (fun x _ => .var x) as) := by
  have h0 : VEnvWf [] [] 0 0 .empty := ⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  dsimp only [sgpInitEnv]
  rw [tupFreshWith_var as 0, ← Nat.zero_add as.length]
  exact VEnvWf.pushTup_fresh as h0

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
  | _ :: _, (_, _), hc => by
    have ⟨hc1, hc2⟩ := band_true hc
    exact band_intro (checkArg_sgpResolveArg hV hc1) (checkArgs_sgpResolveArgs hV hc2)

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
  refine ⟨congrArg Nat.succ hV.1, .cons hV.2.1, hV.2.2.1, hV.2.2.2.1,
    fun t' idx hi hget => ?_⟩
  cases idx with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨w, ?_, hc, ?_⟩
    · rw [sub_one_sub_zero, Trie.find?_insert_self]
    · dsimp only [listGet?]; rw [PassFlatKit.castTy_self]; exact hd
  | succ i =>
    dsimp only [listGet?] at hget
    have hi' : i < Γ.length := Nat.lt_of_succ_lt_succ hi
    obtain ⟨w', hf', hwc', hwd'⟩ := hV.2.2.2.2 t' i hi' hget
    refine ⟨w', ?_, hwc', hwd'⟩
    rw [sub_one_sub_succ, Trie.find?_insert_ne _ _ (sub_one_sub_ne_self (hV.1 ▸ hi'))]
    exact hf'

private theorem denoteArg_idxArg_ext {vs' vsc : List ((t : Ty) × Val t)}
    (hExt : SuffixExt vs' vsc) {t : Ty} {w : Arg K t}
    (hs : (denoteArg vs' (idxArg vs'.length w)).isSome = true) :
    denoteArg vsc (idxArg vsc.length w) = denoteArg vs' (idxArg vs'.length w) := by
  cases w with
  | imm _ => rfl
  | var k =>
    dsimp only [idxArg] at hs ⊢
    by_cases hk : k < vs'.length
    · rw [ite_eq_left hk]
      rw [ite_eq_left (Nat.lt_of_lt_of_le hk hExt.1)]
      dsimp only [denoteArg, lookupV]
      rw [hExt.2 k hk]
    · rw [ite_eq_right hk] at hs
      dsimp only [denoteArg, lookupV] at hs
      rw [listGet?_self_none] at hs
      cases hs

private theorem VEnvOk.extend_out {Γ Γ' Γc : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' vsc : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hΓc : CtxTypes Γc vsc) (hExt : SuffixExt Γ' Γc) (hVExt : SuffixExt vs' vsc) :
    VEnvOk Γ Γc inVD Γc.length inVE vs vsc := by
  have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hV.2.2.2.1
  have hlenc : Γc.length = vsc.length := ctxTypes_len_eq hΓc
  refine ⟨hV.1, hV.2.1, rfl, hΓc, fun t idx hi hget => ?_⟩
  obtain ⟨w, hf, hwc, hwd⟩ := hV.2.2.2.2 t idx hi hget
  have hwc0 : checkArg Γ' t (idxArg Γ'.length w) = true := hV.2.2.1.symm ▸ hwc
  have hsom := denoteArg_isSome_of_checkArg hV.2.2.2.1 hwc0
  refine ⟨w, hf, checkArg_idxArg_ext hExt hwc0, ?_⟩
  rw [hlenc, denoteArg_idxArg_ext hVExt (hlen' ▸ hsom), ← hlen', hV.2.2.1]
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
  | _ :: ts, (a, args), (_, _), hV, hc, hd => by
    have ⟨hc1, hc2⟩ := band_true hc
    dsimp only [idxArgs, denoteArgs] at hd
    cases hda : denoteArg vs' (idxArg outVD a) with
    | none => rw [hda] at hd; cases hd
    | some av =>
      rw [hda] at hd
      cases hdr : denoteArgs vs' (idxArgs outVD args) with
      | none => rw [hdr] at hd; cases hd
      | some ar =>
        rw [hdr] at hd
        injection hd with hd; injection hd with h1 h2
        subst h1; subst h2
        dsimp only [vals, pushTup, pushTypes, sgpInsertTup, List.length_cons]
        rw [add_succ_right_comm]
        exact VEnvOk.pushTup_args args ar (hV.cons hc1 (congrArg (Option.map Arg.val) hda)) hc2 hdr

private theorem VEnvOk.pushTup_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → (xs : Tup Val ts) →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    VEnvOk (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
      (pushTup xs vs) (pushTup xs vs')
  | [], (), hV => hV
  | t :: ts, (x, xs), hV => by
    dsimp only [Tup.levels, toArgTup, pushTypes, pushTup, sgpInsertTup, List.length_cons]
    have hlen' : outVD = vs'.length := hV.2.2.1.symm.trans (ctxTypes_len_eq hV.2.2.2.1)
    have hd : (denoteArg (⟨t, x⟩ :: vs') (idxArg (outVD + 1) (.var outVD))).map Arg.val =
        some x := by
      rw [hlen']
      dsimp only [idxArg]
      rw [ite_eq_left (Nat.lt_succ_self vs'.length), Nat.add_sub_cancel, Nat.sub_self]
      dsimp only [denoteArg, lookupV, listGet?]
      rw [PassFlatKit.castTy_self]
      rfl
    have hV1 : VEnvOk Γ (t :: Γ') inVD (outVD + 1) inVE vs (⟨t, x⟩ :: vs') := by
      rw [← hV.2.2.1]
      exact hV.extend_out (.cons hV.2.2.2.1)
        (SuffixExt.cons_right t Γ') (SuffixExt.cons_right ⟨t, x⟩ vs')
    rw [add_succ_right_comm inVD, add_succ_right_comm outVD]
    exact VEnvOk.pushTup_fresh xs (hV1.cons (checkArg_var_top t Γ' outVD) hd)

private theorem VEnvOk.init {as : List Ty} (xs : Tup Val as) :
    VEnvOk (pushTypes as []) (pushTypes as []) as.length as.length
      (sgpInitEnv (fun x _ => .var x) as) (pushTup xs []) (pushTup xs []) := by
  have h0 : VEnvOk [] [] 0 0 .empty [] [] :=
    ⟨rfl, .nil, rfl, .nil, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  dsimp only [sgpInitEnv]
  rw [tupFreshWith_var as 0, ← Nat.zero_add as.length]
  exact VEnvOk.pushTup_fresh xs h0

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
  | _ :: _, (a, as), hc, (_, _), hd => by
    have ⟨hc1, hc2⟩ := band_true hc
    dsimp only [denoteArgs] at hd
    cases hda : denoteArg vs a with
    | none => rw [hda] at hd; cases hd
    | some av =>
      rw [hda] at hd
      cases hdas : denoteArgs vs as with
      | none => rw [hdas] at hd; cases hd
      | some ar =>
        rw [hdas] at hd
        injection hd with hd; injection hd with h1 h2
        subst h1; subst h2
        obtain ⟨a₂, ha₂, hv₂⟩ := denoteArg_sgpResolveArg_val hV hc1 av hda
        obtain ⟨as₂, has₂, hvs₂⟩ := denoteArgs_sgpResolveArgs_vals hV hc2 ar hdas
        refine ⟨(a₂, as₂), ?_, ?_⟩
        · dsimp only [sgpResolveArgs, flattenArgs, tupMapArg, idxArgs, denoteArgs]
          rw [ha₂, has₂]
        · dsimp only [vals]; rw [hv₂, hvs₂]

private theorem sgpResolveBoolL_eq_of_find {inLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)} {ts : List Ty} {j : Nat} {b : Bool}
    (hf : inLE_B.find? (inLD - 1 - j) = some ⟨ts, b⟩) :
    sgpResolveBoolL inLD inLE_B ts j = b := by
  dsimp only [sgpResolveBoolL]
  rw [hf]
  dsimp only
  cases listTyDecEq ts ts with
  | isTrue _ => rfl
  | isFalse hne => exact absurd rfl hne

private theorem sgpResolvePlanL_eq_of_find {rs : List Ty} {inLD : Nat}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)} {ts : List Ty} {j : Nat}
    {pl : PlanLFlat rs ts}
    (hf : inLE_P.find? (inLD - 1 - j) = some ⟨ts, pl⟩) :
    sgpResolvePlanL inLD inLE_P ts j = pl := by
  dsimp only [sgpResolvePlanL]
  rw [hf]
  dsimp only
  cases listTyDecEq ts ts with
  | isTrue eq => cases eq; rfl
  | isFalse hne => exact absurd rfl hne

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
            SuffixExt Γ' Γc → SuffixExt Δ' Δc →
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
          SuffixExt Γ' Γc → SuffixExt Δ' Δc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          (body Γc.length Δc.length args).wfCheck Γc Δc = true) :
    LEnvWf Γ' (ts :: Δ) Δ' (inLD + 1) outLD
      (inLE_B.insert inLD ⟨ts, b⟩) (inLE_P.insert inLD ⟨ts, pl⟩) := by
  refine ⟨congrArg Nat.succ hL.1, hL.2.1, fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨b, pl, ?_, ?_, hbp⟩ <;>
      rw [sub_one_sub_zero, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hget
    have hj' : i < Δ.length := Nat.lt_of_succ_lt_succ hj
    obtain ⟨b', pl', hfB, hfP, hbp'⟩ := hL.2.2 ts' i hj' hget
    have hne : inLD - 1 - i ≠ inLD := sub_one_sub_ne_self (hL.1 ▸ hj')
    refine ⟨b', pl', ?_, ?_, hbp'⟩
    · rw [sub_one_sub_succ, Trie.find?_insert_ne _ _ hne]; exact hfB
    · rw [sub_one_sub_succ, Trie.find?_insert_ne _ _ hne]; exact hfP

private theorem LEnvWf.ext {rs : List Ty} {Γ' Γc : List Ty} {Δ Δ' Δc : List (List Ty)}
    {inLD outLD : Nat} {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    (hVext : SuffixExt Γ' Γc) (hLext : SuffixExt Δ' Δc) :
    LEnvWf Γc Δ Δc inLD Δc.length inLE_B inLE_P := by
  refine ⟨hL.1, rfl, fun ts j hj hget => ?_⟩
  obtain ⟨b, pl, hfB, hfP, hbp⟩ := hL.2.2 ts j hj hget
  refine ⟨b, pl, hfB, hfP, fun hb => ?_⟩
  have hbp1 := hbp hb
  cases pl with
  | dead => exact hbp1
  | keep outLbl =>
    rw [← hL.2.1] at hbp1
    exact ⟨Nat.lt_of_lt_of_le hbp1.1 hLext.1, (hLext.2 outLbl hbp1.1).trans hbp1.2⟩
  | splice body =>
    intro Γ2 Δ2 args hV2 hL2 hc2
    exact hbp1 Γ2 Δ2 args (hVext.trans hV2) (hLext.trans hL2) hc2

private theorem LEnvWf.push_Vout {rs : List Ty} {Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inLD outLD : Nat} {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P) (ts : List Ty) :
    LEnvWf (pushTypes ts Γ') Δ Δ' inLD outLD inLE_B inLE_P := by
  rw [← hL.2.1]
  exact hL.ext (SuffixExt.pushTypes_right ts Γ') (SuffixExt.refl Δ')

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
    dsimp only [pushTypes, allFalse, deadTupFlat, sgpInsertTup, List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvWf.push_dead sig (hL.cons (ts := ts) false .dead (fun h => by cases h))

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
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, sgpInsertTup,
      List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvWf.push_dead sig (hL.cons (ts := ts) false .dead (fun h => by cases h))
  | true :: ks, ts :: sig, hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, sgpInsertTup,
      List.length_cons]
    have hL1 : LEnvWf Γ' Δ (ts :: Δ') inLD (outLD + 1) inLE_B inLE_P := by
      rw [← hL.2.1]
      exact hL.ext (SuffixExt.refl Γ') (SuffixExt.cons_right ts Δ')
    have hL2 := hL1.cons true (.keep outLD) (fun _ => by
      refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [Nat.add_sub_cancel, Nat.sub_self]; rfl)
    rw [add_succ_right_comm inLD, add_succ_right_comm outLD]
    exact LEnvWf.push_filter ks sig hL2
  | false :: ks, ts :: sig, hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, sgpInsertTup,
      List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvWf.push_filter ks sig (hL.cons (ts := ts) false .dead (fun h => by cases h))

mutual
private theorem rewriteExprFlat_wfCheck {rs : List Ty}
    (plan : SimpPlan) (tf : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hV : VEnvWf Γ Γ' inVD outVD inVE)
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    (hval : validatePlanFlat plan inLD inLE_B tf = true)
    (hwf : tf.wfCheck Γ Δ = true) :
    (rewriteExprFlat plan inVD inVE inLD inLE_P outVD outLD tf).wfCheck Γ' Δ' = true := by
  cases plan with
  | leaf =>
    cases tf with
    | @jump ts j args =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      have hget := checkJump_eq_true_iff.mp hwf1
      obtain ⟨b, pl, hfB, hfP, hbp⟩ := hL.2.2 ts j (listGet?_lt_len Δ hget) hget
      have hbTrue : b = true := (sgpResolveBoolL_eq_of_find hfB).symm.trans hval
      have hbp' := hbp hbTrue
      dsimp only [rewriteExprFlat]
      rw [sgpResolvePlanL_eq_of_find hfP]
      have hargs := checkArgs_sgpResolveArgs hV hwf2
      cases pl with
      | dead => exact False.elim hbp'
      | keep outLbl =>
        dsimp only [TFlat.wfCheck]
        exact band_intro (checkJump_eq_true_iff.mpr hbp'.2) hargs
      | splice body =>
        rw [← hV.2.1, ← hL.2.1]
        rw [← hV.2.1] at hargs
        exact hbp' Γ' Δ' (flattenArgs (sgpResolveArgs inVD inVE args))
          (SuffixExt.refl _) (SuffixExt.refl _) hargs
    | ret _ => exact checkArgs_sgpResolveArgs hV hwf
    | exit _ _ => exact checkArgs_sgpResolveArgs hV hwf
    | hlt => rfl
    | _ => exact False.elim (Bool.false_ne_true hval)
  | node1 pk =>
    cases tf with
    | @let_ ts _ k =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      exact band_intro (checkArgs_sgpResolveArgs hV hwf1)
        (rewriteExprFlat_wfCheck pk k (hV.pushTup_fresh ts) (hL.push_Vout ts) hval hwf2)
    | roAddr _ k =>
      exact rewriteExprFlat_wfCheck pk k (hV.pushTup_fresh [i64]) (hL.push_Vout [i64]) hval hwf
    | load t _ k =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      exact band_intro (checkArg_sgpResolveArg hV hwf1)
        (rewriteExprFlat_wfCheck pk k (hV.pushTup_fresh [t]) (hL.push_Vout [t]) hval hwf2)
    | store _ _ k =>
      have ⟨hwf12, hwf3⟩ := band_true hwf
      have ⟨hwf1, hwf2⟩ := band_true hwf12
      exact band_intro
        (band_intro (checkArg_sgpResolveArg hV hwf1) (checkArg_sgpResolveArg hV hwf2))
        (rewriteExprFlat_wfCheck pk k hV hL hval hwf3)
    | call _ bs _ k =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      exact band_intro (checkArgs_sgpResolveArgs hV hwf1)
        (rewriteExprFlat_wfCheck pk k (hV.pushTup_fresh bs) (hL.push_Vout bs) hval hwf2)
    | callTable _ bs _ _ k =>
      have ⟨hwf12, hwf3⟩ := band_true hwf
      have ⟨hwf1, hwf2⟩ := band_true hwf12
      exact band_intro
        (band_intro (checkArg_sgpResolveArg hV hwf1) (checkArgs_sgpResolveArgs hV hwf2))
        (rewriteExprFlat_wfCheck pk k (hV.pushTup_fresh bs) (hL.push_Vout bs) hval hwf3)
    | _ => exact False.elim (Bool.false_ne_true hval)
  | node2 pt pe =>
    cases tf with
    | stackalloc _ _ ts body k =>
      have ⟨hval1, hval2⟩ := band_true hval
      have ⟨hwf1, hwf2⟩ := band_true hwf
      have hL0 : LEnvWf (rs := rs) (i64 :: Γ') [] [ts] 0 1 .empty .empty :=
        ⟨rfl, rfl, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
      have hLb := hL0.cons true (.keep 0) (fun _ => ⟨Nat.zero_lt_one, rfl⟩)
      exact band_intro
        (rewriteExprFlat_wfCheck pt body (hV.pushTup_fresh [i64]) hLb hval1 hwf1)
        (rewriteExprFlat_wfCheck pe k (hV.pushTup_fresh ts) (hL.push_Vout ts) hval2 hwf2)
    | jnz _ t e =>
      have ⟨hval1, hval2⟩ := band_true hval
      have ⟨hwf12, hwf3⟩ := band_true hwf
      have ⟨hwf1, hwf2⟩ := band_true hwf12
      exact band_intro
        (band_intro (checkArg_sgpResolveArg hV hwf1)
          (rewriteExprFlat_wfCheck pt t hV hL hval1 hwf2))
        (rewriteExprFlat_wfCheck pe e hV hL hval2 hwf3)
    | _ => exact False.elim (Bool.false_ne_true hval)
  | group act pbs pk =>
    cases tf with
    | @group sig bodies k =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      cases act with
      | unwrap =>
        exact rewriteExprFlat_wfCheck pk k hV (hL.push_dead sig) hval hwf2
      | splice idx =>
        have ⟨hval1, hval2⟩ := band_true hval
        have hLspl := LEnvWf_push_splice pbs hV hL (hL.push_dead sig) idx bodies hval1 hwf1
        exact rewriteExprFlat_wfCheck pk k hV hLspl hval2 hwf2
      | filter keep =>
        have ⟨hval1, hval2⟩ := band_true hval
        have hLf := LEnvWf.push_filter keep sig hL
        exact band_intro
          (wfCheck_rewriteFilteredBlocks pbs keep bodies hV hLf hval1 hwf1)
          (rewriteExprFlat_wfCheck pk k hV hLf hval2 hwf2)
    | _ => exact False.elim (Bool.false_ne_true hval)
termination_by structural plan

private theorem LEnvWf_push_splice {rs : List Ty}
    (pbs : SimpPlanB)
    {Γ Γ' : List Ty} {Δ Δ' Δ_d : List (List Ty)}
    {inVD outVD inLD outLD inLD_d : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B inLE_Bd : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hV : VEnvWf Γ Γ' inVD outVD inVE)
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    (hLd : LEnvWf Γ' Δ_d Δ' inLD_d outLD inLE_Bd inLE_Pd)
    (idx : Nat) {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (hval : validateSpliceBlockFlat idx pbs inLD_d inLE_Bd bodies = true)
    (hwf : bodies.wfCheck Γ Δ_d = true) :
    LEnvWf Γ' (pushTypes sig Δ) Δ' (inLD + sig.length) outLD
      (sgpInsertTup inLD inLE_B (oneTrue idx sig))
      (sgpInsertTup inLD inLE_P
        (rewriteSpliceLabelsFlat idx pbs inVD inVE inLD_d inLE_Pd bodies)) := by
  cases pbs with
  | nil =>
    cases bodies with
    | nil => exact False.elim (Bool.false_ne_true hval)
    | cons _ _ => cases idx <;> exact False.elim (Bool.false_ne_true hval)
  | cons pb pbs' =>
    cases bodies with
    | nil => exact False.elim (Bool.false_ne_true hval)
    | @cons ts sig' b bs =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      dsimp only [pushTypes, List.length_cons]
      rw [add_succ_right_comm]
      cases idx with
      | zero =>
        dsimp only [oneTrue, rewriteSpliceLabelsFlat, sgpInsertTup]
        have hL1 := hL.cons true (.splice fun ovd old args =>
          rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
            inLD_d inLE_Pd ovd old b) (fun _ Γc Δc args hVext hLext hc =>
          rewriteExprFlat_wfCheck pb b ((hV.extend_out hVext).pushTup_args args hc)
            (hLd.ext hVext hLext) hval hwf1)
        exact LEnvWf.push_dead sig' hL1
      | succ idx' =>
        dsimp only [oneTrue, rewriteSpliceLabelsFlat, sgpInsertTup]
        have hL1 := hL.cons (ts := ts) false .dead (fun h => by cases h)
        exact LEnvWf_push_splice pbs' hV hL1 hLd idx' bs hval hwf2
termination_by structural pbs

private theorem wfCheck_rewriteFilteredBlocks {rs : List Ty}
    (pbs : SimpPlanB) (ks : List Bool)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {sig : List (List Ty)} (tb : TBlocks rs sig)
    (hV : VEnvWf Γ Γ' inVD outVD inVE)
    (hL : LEnvWf Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    (hval : validateFilteredBlocksFlat ks pbs inLD inLE_B tb = true)
    (hwf : tb.wfCheck Γ Δ = true) :
    (rewriteFilteredBlocksFlat ks pbs inVD inVE inLD inLE_P outVD outLD tb).wfCheck
      Γ' Δ' = true := by
  cases pbs with
  | nil =>
    cases tb with
    | nil => rfl
    | cons _ _ =>
      cases ks with
      | nil => exact False.elim (Bool.false_ne_true hval)
      | cons k _ => cases k <;> exact False.elim (Bool.false_ne_true hval)
  | cons pb pbs' =>
    cases tb with
    | nil => rfl
    | @cons ts _ b bs =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      cases ks with
      | nil => exact False.elim (Bool.false_ne_true hval)
      | cons k ks' =>
        cases k with
        | true =>
          have ⟨hval1, hval2⟩ := band_true hval
          exact band_intro
            (rewriteExprFlat_wfCheck pb b (hV.pushTup_fresh ts) (hL.push_Vout ts) hval1 hwf1)
            (wfCheck_rewriteFilteredBlocks pbs' ks' bs hV hL hval2 hwf2)
        | false =>
          exact wfCheck_rewriteFilteredBlocks pbs' ks' bs hV hL hval hwf2
termination_by structural pbs
end

/-- `simplifyGroupWithPlanFlat` preserves `wfCheck`. -/
theorem simplifyGroupWithPlanFlat_wfCheck {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (simplifyGroupWithPlanFlat as plan tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [simplifyGroupWithPlanFlat]
  cases hval : validatePlanFlat plan 0 .empty tf
  · exact hwf
  · have hL0 : LEnvWf (rs := rs) (pushTypes as []) [] [] 0 0 .empty .empty :=
      ⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
    exact rewriteExprFlat_wfCheck plan tf (VEnvWf.init as) hL0 hval hwf

/-- `simplifyGroupPlanFlat` preserves `wfCheck`. -/
theorem simplifyGroupPlanFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (simplifyGroupPlanFlat as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [simplifyGroupPlanFlat]
  cases (buildPlan 0 tf).2.changed
  · exact hwf
  · exact simplifyGroupWithPlanFlat_wfCheck _ tf hwf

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
  refine ⟨congrArg Nat.succ hL.1, fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    have hf : (inLE.insert inLD ⟨ts, pl⟩).find? ((inLD + 1) - 1 - 0) = some ⟨ts, pl⟩ := by
      rw [sub_one_sub_zero, Trie.find?_insert_self]
    rw [sgpResolvePlanL_eq_of_find hf]
    exact hpl
  | succ i =>
    dsimp only [listGet?] at hget
    have hj' : i < Δ.length := Nat.lt_of_succ_lt_succ hj
    have hprev := hL.2 ts' i hj' hget
    dsimp only [sgpResolvePlanL] at hprev ⊢
    rw [sub_one_sub_succ, Trie.find?_insert_ne _ _ (sub_one_sub_ne_self (hL.1 ▸ hj'))]
    exact hprev

private theorem LEnvCalls.push_dead (a : List SigEntry) (e : List Sym) {rs : List Ty}
    {Δ : List (List Ty)} {inLD : Nat} {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    (sig : List (List Ty)) →
    LEnvCalls a e Δ inLD inLE →
    LEnvCalls a e (pushTypes sig Δ) (inLD + sig.length)
      (sgpInsertTup inLD inLE (deadTupFlat sig))
  | [], hL => hL
  | _ :: sig, hL => by
    dsimp only [pushTypes, deadTupFlat, sgpInsertTup, List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvCalls.push_dead a e sig (hL.cons a e .dead trivial)

private theorem LEnvCalls.push_filter (a : List SigEntry) (e : List Sym) {rs : List Ty}
    {Δ : List (List Ty)} {inLD : Nat} {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    (ks : List Bool) → (sig : List (List Ty)) → (Js : Tup KL (filterSig ks sig)) →
    LEnvCalls a e Δ inLD inLE →
    LEnvCalls a e (pushTypes sig Δ) (inLD + sig.length)
      (sgpInsertTup inLD inLE (expandKeepFlat ks sig Js))
  | _, [], _, hL => hL
  | [], _ :: sig, (), hL => by
    dsimp only [filterSig, pushTypes, expandKeepFlat, sgpInsertTup, List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvCalls.push_dead a e sig (hL.cons a e .dead trivial)
  | true :: ks, _ :: sig, (j, js), hL => by
    dsimp only [filterSig, pushTypes, expandKeepFlat, sgpInsertTup, List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvCalls.push_filter a e ks sig js (hL.cons a e (.keep j) trivial)
  | false :: ks, _ :: sig, js, hL => by
    dsimp only [filterSig, pushTypes, expandKeepFlat, sgpInsertTup, List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvCalls.push_filter a e ks sig js (hL.cons a e .dead trivial)

private theorem callsOkBs_mkHltTBlocks {a : List SigEntry} {e : List Sym} {rs : List Ty} :
    (sig : List (List Ty)) → PassFlatKit.callsOkBs a e (mkHltTBlocks (rs := rs) sig)
  | [] => trivial
  | _ :: sig => ⟨trivial, callsOkBs_mkHltTBlocks sig⟩

mutual
private theorem callsOkTF_rewriteExprFlat {a : List SigEntry} {e : List Sym} {rs : List Ty}
    (plan : SimpPlan) (tf : TFlat rs)
    {Γ : List Ty} {Δ : List (List Ty)}
    {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvCalls a e Δ inLD inLE)
    (hwf : tf.wfCheck Γ Δ = true)
    (hc : PassFlatKit.callsOkTF a e tf) :
    PassFlatKit.callsOkTF a e (rewriteExprFlat plan inVD inVE inLD inLE outVD outLD tf) := by
  cases plan with
  | leaf =>
    cases tf with
    | @jump ts j _ =>
      have hget := checkJump_eq_true_iff.mp (band_true hwf).1
      have hpl := hL.2 ts j (listGet?_lt_len Δ hget) hget
      dsimp only [rewriteExprFlat]
      cases hres : sgpResolvePlanL inLD inLE ts j with
      | keep _ => exact trivial
      | dead => exact trivial
      | splice body => rw [hres] at hpl; exact hpl _ _ _
    | exit _ _ => exact hc
    | _ => exact trivial
  | node1 pk =>
    cases tf with
    | let_ _ k => exact callsOkTF_rewriteExprFlat pk k hL (band_true hwf).2 hc
    | roAddr _ k => exact callsOkTF_rewriteExprFlat pk k hL hwf hc
    | load _ _ k => exact callsOkTF_rewriteExprFlat pk k hL (band_true hwf).2 hc
    | store _ _ k => exact callsOkTF_rewriteExprFlat pk k hL (band_true hwf).2 hc
    | call _ _ _ k => exact ⟨hc.1, callsOkTF_rewriteExprFlat pk k hL (band_true hwf).2 hc.2⟩
    | callTable _ _ _ _ k => exact ⟨hc.1, callsOkTF_rewriteExprFlat pk k hL (band_true hwf).2 hc.2⟩
    | _ => exact trivial
  | node2 pt pe =>
    cases tf with
    | stackalloc _ _ ts body k =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      have hL0 : LEnvCalls a e (rs := rs) [] 0 .empty :=
        ⟨rfl, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
      have hLb := LEnvCalls.cons a e hL0 (ts := ts) (.keep 0) trivial
      exact ⟨callsOkTF_rewriteExprFlat pt body hLb hwf1 hc.1,
        callsOkTF_rewriteExprFlat pe k hL hwf2 hc.2⟩
    | jnz _ t e' =>
      have ⟨hwf12, hwf3⟩ := band_true hwf
      exact ⟨callsOkTF_rewriteExprFlat pt t hL (band_true hwf12).2 hc.1,
        callsOkTF_rewriteExprFlat pe e' hL hwf3 hc.2⟩
    | _ => exact trivial
  | group act pbs pk =>
    cases tf with
    | @group sig bodies k =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      cases act with
      | unwrap =>
        exact callsOkTF_rewriteExprFlat pk k (hL.push_dead a e sig) hwf2 hc.2
      | splice idx =>
        have hLspl := LEnvCalls_push_splice pbs hL (hL.push_dead a e sig)
          inVD inVE idx bodies hwf1 hc.1
        exact callsOkTF_rewriteExprFlat pk k hLspl hwf2 hc.2
      | filter keep =>
        have hLf := hL.push_filter a e keep sig (Tup.levels (filterSig keep sig) outLD)
        exact ⟨callsOkBs_rewriteFilteredBlocks pbs keep bodies hLf hwf1 hc.1,
          callsOkTF_rewriteExprFlat pk k hLf hwf2 hc.2⟩
    | _ => exact trivial
termination_by structural plan

private theorem LEnvCalls_push_splice {a : List SigEntry} {e : List Sym} {rs : List Ty}
    (pbs : SimpPlanB)
    {Γ : List Ty} {Δ Δ_d : List (List Ty)} {inLD inLD_d : Nat}
    {inLE inLE_d : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvCalls a e Δ inLD inLE)
    (hLd : LEnvCalls a e Δ_d inLD_d inLE_d)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (idx : Nat) {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (hwf : bodies.wfCheck Γ Δ_d = true) (hc : PassFlatKit.callsOkBs a e bodies) :
    LEnvCalls a e (pushTypes sig Δ) (inLD + sig.length)
      (sgpInsertTup inLD inLE
        (rewriteSpliceLabelsFlat idx pbs inVD inVE inLD_d inLE_d bodies)) := by
  cases pbs with
  | nil =>
    cases bodies with
    | nil => exact hL
    | @cons ts sig' _ _ =>
      dsimp only [pushTypes, List.length_cons]
      rw [add_succ_right_comm]
      cases idx <;>
        exact LEnvCalls.push_dead a e sig' (hL.cons a e (ts := ts) .dead trivial)
  | cons pb pbs' =>
    cases bodies with
    | nil => exact hL
    | @cons ts sig' b bs =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      dsimp only [pushTypes, List.length_cons]
      rw [add_succ_right_comm]
      cases idx with
      | zero =>
        dsimp only [rewriteSpliceLabelsFlat, sgpInsertTup]
        have hL1 := hL.cons a e (ts := ts) (.splice fun ovd old args =>
          rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
            inLD_d inLE_d ovd old b)
          (fun _ _ _ => callsOkTF_rewriteExprFlat pb b hLd hwf1 hc.1)
        exact LEnvCalls.push_dead a e sig' hL1
      | succ idx' =>
        dsimp only [rewriteSpliceLabelsFlat, sgpInsertTup]
        exact LEnvCalls_push_splice pbs' (hL.cons a e (ts := ts) .dead trivial)
          hLd inVD inVE idx' bs hwf2 hc.2
termination_by structural pbs

private theorem callsOkBs_rewriteFilteredBlocks {a : List SigEntry} {e : List Sym} {rs : List Ty}
    (pbs : SimpPlanB) (ks : List Bool)
    {Γ : List Ty} {Δ : List (List Ty)}
    {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {sig : List (List Ty)} (tb : TBlocks rs sig)
    (hL : LEnvCalls a e Δ inLD inLE)
    (hwf : tb.wfCheck Γ Δ = true)
    (hc : PassFlatKit.callsOkBs a e tb) :
    PassFlatKit.callsOkBs a e
      (rewriteFilteredBlocksFlat ks pbs inVD inVE inLD inLE outVD outLD tb) := by
  cases pbs with
  | nil =>
    cases tb with
    | nil => exact trivial
    | @cons _ sig' _ _ =>
      cases ks with
      | nil => exact trivial
      | cons k ks' =>
        cases k
        · exact callsOkBs_mkHltTBlocks (filterSig ks' sig')
        · exact ⟨trivial, callsOkBs_mkHltTBlocks (filterSig ks' sig')⟩
  | cons pb pbs' =>
    cases tb with
    | nil => exact trivial
    | cons b bs =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      cases ks with
      | nil => exact trivial
      | cons k ks' =>
        cases k
        · exact callsOkBs_rewriteFilteredBlocks pbs' ks' bs hL hwf2 hc.2
        · exact ⟨callsOkTF_rewriteExprFlat pb b hL hwf1 hc.1,
            callsOkBs_rewriteFilteredBlocks pbs' ks' bs hL hwf2 hc.2⟩
termination_by structural pbs
end

/-- `simplifyGroupWithPlanFlat` preserves `callsOkTF`. -/
theorem simplifyGroupWithPlanFlat_callsOkTF {a : List SigEntry} {e : List Sym}
    {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : PassFlatKit.callsOkTF a e tf) :
    PassFlatKit.callsOkTF a e (simplifyGroupWithPlanFlat as plan tf) := by
  dsimp only [simplifyGroupWithPlanFlat]
  cases validatePlanFlat plan 0 .empty tf
  · exact hc
  · have hL0 : LEnvCalls a e (rs := rs) [] 0 .empty :=
      ⟨rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
    exact callsOkTF_rewriteExprFlat plan tf hL0 hwf hc

/-- `simplifyGroupPlanFlat` preserves `callsOkTF`. -/
theorem simplifyGroupPlanFlat_callsOkTF {a : List SigEntry} {e : List Sym}
    {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : PassFlatKit.callsOkTF a e tf) :
    PassFlatKit.callsOkTF a e (simplifyGroupPlanFlat as tf) := by
  dsimp only [simplifyGroupPlanFlat]
  cases (buildPlan 0 tf).2.changed
  · exact hc
  · exact simplifyGroupWithPlanFlat_callsOkTF _ tf hwf hc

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
            SuffixExt Γ' Γc → SuffixExt vs' vsc → SuffixExt Δ' Δc → SuffixExt ls' lsc →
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
          SuffixExt Γ' Γc → SuffixExt vs' vsc → SuffixExt Δ' Δc → SuffixExt ls' lsc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          denoteArgs vsc (idxArgs Γc.length args) = some args' →
          vals args' = xs →
          ∀ m, src xs m → wp Γ₀ Q X (denote Val Cont (body Γc.length Δc.length args) vsc lsc) m) :
    LEnvWp Γ₀ Q X Γ' vs' (ts :: Δ) Δ' (inLD + 1) outLD
      (inLE_B.insert inLD ⟨ts, b⟩) (inLE_P.insert inLD ⟨ts, pl⟩) (⟨ts, src⟩ :: ls) ls' := by
  refine ⟨congrArg Nat.succ hL.1, .cons hL.2.1, hL.2.2.1, hL.2.2.2.1,
    fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨b, pl, ?_, ?_, fun hb => ?_⟩
    · rw [sub_one_sub_zero, Trie.find?_insert_self]
    · rw [sub_one_sub_zero, Trie.find?_insert_self]
    · have hlook0 : lookupL (⟨ts, src⟩ :: ls) ts 0 = some src := by
        dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self ts src
      have hbp' := hbp hb
      cases pl with
      | dead => exact hbp'
      | keep outLbl => exact ⟨hbp'.1, hbp'.2.1, hbp'.2.2.trans hlook0.symm⟩
      | splice body =>
        intro Γc Δc vsc lsc args args' xs hΓc hΔc hVe hVVe hLe hLLe hc hd hv m hm
        rw [hlook0] at hm
        exact hbp' Γc Δc vsc lsc args args' xs hΓc hΔc hVe hVVe hLe hLLe hc hd hv m hm
  | succ i =>
    dsimp only [listGet?] at hget
    have hj' : i < Δ.length := Nat.lt_of_succ_lt_succ hj
    obtain ⟨b', pl', hfB, hfP, hbp'⟩ := hL.2.2.2.2 ts' i hj' hget
    have hne : inLD - 1 - i ≠ inLD := sub_one_sub_ne_self (hL.1 ▸ hj')
    refine ⟨b', pl', ?_, ?_, hbp'⟩
    · rw [sub_one_sub_succ, Trie.find?_insert_ne _ _ hne]; exact hfB
    · rw [sub_one_sub_succ, Trie.find?_insert_ne _ _ hne]; exact hfP

private theorem LEnvWp.ext {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' Γc : List Ty} {vs' vsc : List ((t : Ty) × Val t)}
    {Δ Δ' Δc : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {ls ls' lsc : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    (_hΓc : CtxTypes Γc vsc) (hΔc : CtxTypes Δc lsc)
    (hVe : SuffixExt Γ' Γc) (hVVe : SuffixExt vs' vsc)
    (hLe : SuffixExt Δ' Δc) (hLLe : SuffixExt ls' lsc) :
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
    rw [← hL.2.2.1] at hbp1
    refine ⟨Nat.lt_of_lt_of_le hbp1.1 hLe.1, (hLe.2 outLbl hbp1.1).trans hbp1.2.1, ?_⟩
    have hlookEq : lookupL lsc ts (Δc.length - 1 - outLbl) =
        lookupL ls' ts (Δ'.length - 1 - outLbl) := by
      dsimp only [lookupL]
      rw [hlenc, hlen', hLLe.2 outLbl (hlen' ▸ hbp1.1)]
    exact hlookEq.trans hbp1.2.2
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
  rw [← hL.2.2.1]
  exact hL.ext (ctxTypes_pushTup hΓ' xs) hL.2.2.2.1
    (SuffixExt.pushTypes_right ts Γ') (SuffixExt.pushTup_right xs vs')
    (SuffixExt.refl Δ') (SuffixExt.refl ls')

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
    dsimp only [pushTypes, allFalse, deadTupFlat, sgpInsertTup, pushTup, List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvWp.push_dead sig js (hL.cons (ts := ts) false .dead j (fun h => by cases h))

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
      sgpInsertTup, pushTup, List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvWp.push_dead sig (tupTrue sig)
      (hL.cons (ts := ts) false .dead (fun _ _ => True) (fun h => by cases h))
  | true :: ks, ts :: sig, (j', js'), hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, filterSrcTup,
      sgpInsertTup, pushTup, List.length_cons]
    have hL1 : LEnvWp Γ₀ Q X Γ' vs' Δ (ts :: Δ') inLD (outLD + 1)
        inLE_B inLE_P ls (⟨ts, j'⟩ :: ls') := by
      rw [← hL.2.2.1]
      exact hL.ext hΓ' (.cons hL.2.2.2.1) (SuffixExt.refl Γ') (SuffixExt.refl vs')
        (SuffixExt.cons_right ts Δ') (SuffixExt.cons_right ⟨ts, j'⟩ ls')
    have hL2 := hL1.cons true (.keep outLD) j' (fun _ => by
      refine ⟨Nat.lt_succ_self _, ?_, ?_⟩
      · rw [Nat.add_sub_cancel, Nat.sub_self]; rfl
      · dsimp only [lookupL]
        rw [Nat.add_sub_cancel, Nat.sub_self]
        dsimp only [listGet?]
        exact PassFlatKit.castListTy_self ts j')
    rw [add_succ_right_comm inLD, add_succ_right_comm outLD]
    exact LEnvWp.push_filter hΓ' ks sig js' hL2
  | false :: ks, ts :: sig, js', hL => by
    dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, filterSrcTup,
      sgpInsertTup, pushTup, List.length_cons]
    rw [add_succ_right_comm]
    exact LEnvWp.push_filter hΓ' ks sig js'
      (hL.cons (ts := ts) false .dead (fun _ _ => True) (fun h => by cases h))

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
          SuffixExt Γ' Γc → SuffixExt vs' vsc → SuffixExt Δ' Δc → SuffixExt ls' lsc →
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
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ' : List (List Ty)} {ls' : List ((ts : List Ty) × Cont ts)}
    (inVD outLD inLD_d : Nat)
    (inVE : Trie ((t : Ty) × Arg K t))
    (inLE_Bd : Trie ((ts : List Ty) × BoolL ts))
    (inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (pbs : SimpPlanB)
    {Δ : List (List Ty)} {inLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {ls : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    (idx : Nat) {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (hval : validateSpliceBlockFlat idx pbs inLD_d inLE_Bd bodies = true) :
    LEnvWp Γ₀ Q X Γ' vs' (pushTypes sig Δ) Δ' (inLD + sig.length) outLD
      (sgpInsertTup inLD inLE_B (oneTrue idx sig))
      (sgpInsertTup inLD inLE_P (rewriteSpliceLabelsFlat idx pbs inVD inVE inLD_d inLE_Pd bodies))
      (pushTup (spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE inLD_d inLE_Pd idx pbs bodies)
        ls) ls' := by
  cases pbs with
  | nil =>
    cases bodies with
    | nil => exact False.elim (Bool.false_ne_true hval)
    | cons _ _ => cases idx <;> exact False.elim (Bool.false_ne_true hval)
  | cons pb pbs' =>
    cases bodies with
    | nil => exact False.elim (Bool.false_ne_true hval)
    | @cons ts sig' b bs =>
      dsimp only [pushTypes, List.length_cons]
      rw [add_succ_right_comm]
      cases idx with
      | zero =>
        dsimp only [oneTrue, rewriteSpliceLabelsFlat, spliceSrcTupFlat, sgpInsertTup, pushTup]
        refine LEnvWp.push_dead sig' (tupTrue sig') (hL.cons true _ _ ?_)
        exact fun _ Γc Δc vsc lsc args args' _ hΓc hΔc hVe hVVe hLe hLLe hc hd hv _ hm =>
          hm Γc Δc vsc lsc args args' hΓc hΔc hVe hVVe hLe hLLe hc hd hv
      | succ idx' =>
        dsimp only [oneTrue, rewriteSpliceLabelsFlat, spliceSrcTupFlat, sgpInsertTup, pushTup]
        exact LEnvWp_push_splice Γ₀ Q X inVD outLD inLD_d inVE inLE_Bd inLE_Pd pbs'
          (hL.cons (ts := ts) false .dead (fun _ _ => True) (fun h => by cases h))
          idx' bs hval
termination_by structural pbs

mutual
private theorem rewriteExprFlat_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (plan : SimpPlan) (tf : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)}
    {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    (hval : validatePlanFlat plan inLD inLE_B tf = true)
    (hwf : tf.wfCheck Γ Δ = true)
    (m : Mem 64) (h : wp Γ₀ Q X (denote Val Cont tf vs ls) m) :
    wp Γ₀ Q X
      (denote Val Cont (rewriteExprFlat plan inVD inVE inLD inLE_P outVD outLD tf) vs' ls') m := by
  cases plan with
  | leaf =>
    cases tf with
    | @jump ts j args =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      have hget := checkJump_eq_true_iff.mp hwf1
      obtain ⟨j', hj⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hL.2.1 hwf1)
      obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf2
      obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf2 args' hda
      dsimp only [denote] at h; rw [hj, hda] at h; dsimp only [wp] at h
      obtain ⟨b, pl, hfB, hfP, hbp⟩ := hL.2.2.2.2 ts j (listGet?_lt_len Δ hget) hget
      have hbTrue : b = true := (sgpResolveBoolL_eq_of_find hfB).symm.trans hval
      have hbp' := hbp hbTrue
      dsimp only [rewriteExprFlat]; rw [sgpResolvePlanL_eq_of_find hfP]
      cases pl with
      | dead => exact False.elim hbp'
      | keep outLbl =>
        have hj' : lookupL ls' ts (outLD - 1 - outLbl) = some j' := hbp'.2.2.trans hj
        dsimp only [denote]; rw [hj', hda']; dsimp only [wp]; rw [hv]; exact h
      | splice body =>
        have hcArgs := checkArgs_sgpResolveArgs hV.wf hwf2
        rw [← hV.2.2.1, ← hL.2.2.1]
        rw [← hV.2.2.1] at hcArgs hda'
        have hm : match lookupL ls ts j with | some k => k (vals args') m | none => False := by
          rw [hj]; exact h
        exact hbp' Γ' Δ' vs' ls' (flattenArgs (sgpResolveArgs inVD inVE args)) args'' (vals args')
          hV.2.2.2.1 hL.2.2.2.1 (SuffixExt.refl _) (SuffixExt.refl _)
          (SuffixExt.refl _) (SuffixExt.refl _) hcArgs hda' hv m hm
    | ret _ =>
      obtain ⟨vs1, hdv⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
      obtain ⟨vs2, hdv', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf vs1 hdv
      dsimp only [rewriteExprFlat, denote] at h ⊢
      rw [hdv] at h; rw [hdv']; dsimp only [wp] at h ⊢; rw [hv]; exact h
    | exit _ _ =>
      obtain ⟨args1, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
      obtain ⟨args2, hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf args1 hda
      dsimp only [rewriteExprFlat, denote] at h ⊢
      rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]; exact h
    | hlt => exact h
    | _ => exact False.elim (Bool.false_ne_true hval)
  | node1 pk =>
    cases tf with
    | let_ op k =>
      rcases op with ⟨code, args⟩
      have ⟨hwf1, hwf2⟩ := band_true hwf
      obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf1
      obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf1 args' hda
      dsimp only [rewriteExprFlat, denote] at h ⊢
      rw [hda] at h; rw [hda']
      dsimp only [wp, Op.wp] at h ⊢
      rw [hv]
      exact OpCode.wp_mono code _ (fun xs hxs =>
        rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh xs) (hL.push_Vout hV.2.2.2.1 xs)
          hval hwf2 m hxs) h
    | roAddr _ _ => exact False.elim h
    | load t _ k =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      obtain ⟨a', hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf1
      obtain ⟨a'', hda', hv⟩ := denoteArg_sgpResolveArg_val hV hwf1 a' hda
      dsimp only [rewriteExprFlat, denote] at h ⊢
      rw [hda] at h; rw [hda']
      dsimp only [wp] at h ⊢
      rw [hv]
      rcases h with ⟨v, hvload, hk⟩
      exact ⟨v, hvload,
        rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh (ts := [t]) (v, ()))
          (hL.push_Vout hV.2.2.2.1 (ts := [t]) (v, ())) hval hwf2 m hk⟩
    | store _ _ k =>
      have ⟨hwf12, hwf3⟩ := band_true hwf
      have ⟨hwf1, hwf2⟩ := band_true hwf12
      obtain ⟨v', hdv⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf1
      obtain ⟨a', hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf2
      obtain ⟨v'', hdv', hvv⟩ := denoteArg_sgpResolveArg_val hV hwf1 v' hdv
      obtain ⟨a'', hda', hva⟩ := denoteArg_sgpResolveArg_val hV hwf2 a' hda
      dsimp only [rewriteExprFlat, denote] at h ⊢
      rw [hdv, hda] at h; rw [hdv', hda']
      dsimp only [wp] at h ⊢
      rw [hvv, hva]
      exact ⟨h.1, rewriteExprFlat_wp Γ₀ Q X pk k hV hL hval hwf3 _ h.2⟩
    | call _ _ _ k =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf1
      obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf1 args' hda
      dsimp only [rewriteExprFlat, denote] at h ⊢
      rw [hda] at h; rw [hda']
      dsimp only [wp] at h ⊢
      rw [hv]
      rcases h with ⟨P, E, hG, hP, hE⟩
      exact ⟨P, E, hG, fun r m' hr =>
        rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh r) (hL.push_Vout hV.2.2.2.1 r)
          hval hwf2 m' (hP r m' hr), hE⟩
    | callTable _ _ _ _ k =>
      have ⟨hwf12, hwf3⟩ := band_true hwf
      have ⟨hwf1, hwf2⟩ := band_true hwf12
      obtain ⟨idx', hdi⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf1
      obtain ⟨args', hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf2
      obtain ⟨idx'', hdi', hvi⟩ := denoteArg_sgpResolveArg_val hV hwf1 idx' hdi
      obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf2 args' hda
      dsimp only [rewriteExprFlat, denote] at h ⊢
      rw [hdi, hda] at h; rw [hdi', hda']
      dsimp only [wp] at h ⊢
      rw [hvi, hv]
      rcases h with ⟨f, hf, P, E, hG, hP, hE⟩
      exact ⟨f, hf, P, E, hG, fun r m' hr =>
        rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh r) (hL.push_Vout hV.2.2.2.1 r)
          hval hwf3 m' (hP r m' hr), hE⟩
    | _ => exact False.elim (Bool.false_ne_true hval)
  | node2 pt pe =>
    cases tf with
    | stackalloc size _ ts body k =>
      have ⟨hval1, hval2⟩ := band_true hval
      have ⟨hwf1, hwf2⟩ := band_true hwf
      dsimp only [rewriteExprFlat, denote, wp] at h ⊢
      refine ⟨h.1, fun p bs hal hlen m_all hm done hd₂ => ?_⟩
      have hd₁ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
            wp Γ₀ Q X (denote Val Cont k (pushTup res vs) ls) m') → done res m_out :=
        fun res m_out ⟨m', hm', hk⟩ =>
          hd₂ res m_out ⟨m', hm',
            rewriteExprFlat_wp Γ₀ Q X pe k (hV.pushTup_fresh res) (hL.push_Vout hV.2.2.2.1 res)
              hval2 hwf2 m' hk⟩
      let Q' : Post rs := fun r m_out =>
        ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m'
      let X' : XPost := fun g cs xs m_out =>
        (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out
      have hL0 : LEnvWp Γ₀ Q' X' (i64 :: Γ') (⟨i64, p⟩ :: vs') [] [ts] 0 1 .empty .empty []
          [⟨ts, done⟩] :=
        ⟨rfl, .nil, rfl, .cons .nil, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
      have hLb := hL0.cons true (.keep 0) done (fun _ =>
        ⟨Nat.zero_lt_one, rfl, by
          dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self ts done⟩)
      exact rewriteExprFlat_wp Γ₀ Q' X' pt body (hV.pushTup_fresh (ts := [i64]) (p, ())) hLb
        hval1 hwf1 m_all (h.2 p bs hal hlen m_all hm done hd₁)
    | jnz _ t e =>
      have ⟨hval1, hval2⟩ := band_true hval
      have ⟨hwf12, hwf3⟩ := band_true hwf
      have ⟨hwf1, hwf2⟩ := band_true hwf12
      obtain ⟨c', hdc⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf1
      obtain ⟨c'', hdc', hv⟩ := denoteArg_sgpResolveArg_val hV hwf1 c' hdc
      dsimp only [rewriteExprFlat, denote] at h ⊢
      rw [hdc] at h; rw [hdc']
      dsimp only [wp] at h ⊢
      rw [hv]
      exact ⟨fun ht => rewriteExprFlat_wp Γ₀ Q X pt t hV hL hval1 hwf2 m (h.1 ht),
             fun he => rewriteExprFlat_wp Γ₀ Q X pe e hV hL hval2 hwf3 m (h.2 he)⟩
    | _ => exact False.elim (Bool.false_ne_true hval)
  | group act pbs pk =>
    cases tf with
    | @group sig bodies k =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      cases act with
      | unwrap =>
        dsimp only [rewriteExprFlat]
        dsimp only [denote, wp] at h
        exact rewriteExprFlat_wp Γ₀ Q X pk k hV (hL.push_dead sig (tupTrue sig)) hval hwf2 m
          (h (tupTrue sig) (pureTrue_closed Γ₀ Q X vs (pushTup (tupTrue sig) ls) bodies))
      | splice idx =>
        have ⟨hval1, hval2⟩ := band_true hval
        dsimp only [rewriteExprFlat]
        dsimp only [denote, wp] at h
        let inLE_Bd := sgpInsertTup inLD inLE_B (allFalse sig)
        let inLE_Pd := sgpInsertTup inLD inLE_P (deadTupFlat sig)
        let Js := spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE (inLD + sig.length) inLE_Pd
          idx pbs bodies
        have hLdead := hL.push_dead sig Js
        have hClosed := spliceSrcTupFlat_closed Γ₀ Q X pbs hV hLdead idx bodies hval1 hwf1
        have hLspl := LEnvWp_push_splice Γ₀ Q X inVD outLD (inLD + sig.length)
          inVE inLE_Bd inLE_Pd pbs hL idx bodies hval1
        exact rewriteExprFlat_wp Γ₀ Q X pk k hV hLspl hval2 hwf2 m (h Js hClosed)
      | filter keep =>
        have ⟨hval1, hval2⟩ := band_true hval
        dsimp only [rewriteExprFlat, denote, wp] at h ⊢
        intro Js' hClosed'
        have hLf := hL.push_filter hV.2.2.2.1 keep sig Js'
        have hClosed := filterSrcTup_closed Γ₀ Q X pbs keep bodies hV hLf Js' hval1 hwf1 hClosed'
        exact rewriteExprFlat_wp Γ₀ Q X pk k hV hLf hval2 hwf2 m
          (h (filterSrcTup keep sig Js') hClosed)
    | _ => exact False.elim (Bool.false_ne_true hval)
termination_by structural plan

private theorem spliceSrcTupFlat_closed (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (pbs : SimpPlanB)
    {Γ Γ' : List Ty} {Δ_d Δ' : List (List Ty)} {inVD outVD inLD_d outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_Bd : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)}
    {ls_d ls' : List ((ts : List Ty) × Cont ts)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hLd : LEnvWp Γ₀ Q X Γ' vs' Δ_d Δ' inLD_d outLD inLE_Bd inLE_Pd ls_d ls')
    (idx : Nat) {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (hval : validateSpliceBlockFlat idx pbs inLD_d inLE_Bd bodies = true)
    (hwf : bodies.wfCheck Γ Δ_d = true) :
    Closed Γ₀ Q X (denoteB Val Cont bodies vs ls_d)
      (spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE inLD_d inLE_Pd idx pbs bodies) := by
  cases pbs with
  | nil =>
    cases bodies with
    | nil => exact False.elim (Bool.false_ne_true hval)
    | cons _ _ => cases idx <;> exact False.elim (Bool.false_ne_true hval)
  | cons pb pbs' =>
    cases bodies with
    | nil => exact False.elim (Bool.false_ne_true hval)
    | cons b bs =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      cases idx with
      | zero =>
        refine ⟨fun xs m hw Γc Δc vsc lsc args args' hΓc hΔc hVe hVVe hLe hLLe hc hd hv => ?_,
          pureTrue_closed Γ₀ Q X vs ls_d bs⟩
        subst hv
        exact rewriteExprFlat_wp Γ₀ Q X pb b
          ((hV.extend_out hΓc hVe hVVe).pushTup_args args args' hc hd)
          (hLd.ext hΓc hΔc hVe hVVe hLe hLLe) hval hwf1 m hw
      | succ idx' =>
        exact ⟨fun _ _ _ => trivial,
          spliceSrcTupFlat_closed Γ₀ Q X pbs' hV hLd idx' bs hval hwf2⟩
termination_by structural pbs

private theorem filterSrcTup_closed (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (pbs : SimpPlanB) (ks : List Bool)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    {sig : List (List Ty)} (tb : TBlocks rs sig)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    (Js' : Tup Cont (filterSig ks sig))
    (hval : validateFilteredBlocksFlat ks pbs inLD inLE_B tb = true)
    (hwf : tb.wfCheck Γ Δ = true)
    (hClosed' : Closed Γ₀ Q X
      (denoteB Val Cont (rewriteFilteredBlocksFlat ks pbs inVD inVE inLD inLE_P outVD outLD tb)
        vs' ls') Js') :
    Closed Γ₀ Q X (denoteB Val Cont tb vs ls) (filterSrcTup ks sig Js') := by
  cases pbs with
  | nil =>
    cases tb with
    | nil => exact trivial
    | cons _ _ =>
      cases ks with
      | nil => exact False.elim (Bool.false_ne_true hval)
      | cons k _ => cases k <;> exact False.elim (Bool.false_ne_true hval)
  | cons pb pbs' =>
    cases tb with
    | nil => exact trivial
    | cons b bs =>
      have ⟨hwf1, hwf2⟩ := band_true hwf
      cases ks with
      | nil => exact False.elim (Bool.false_ne_true hval)
      | cons k ks' =>
        cases k with
        | true =>
          rcases Js' with ⟨j', js'⟩
          have ⟨hval1, hval2⟩ := band_true hval
          exact ⟨fun xs m' hb =>
            hClosed'.1 xs m' (rewriteExprFlat_wp Γ₀ Q X pb b
              (hV.pushTup_fresh xs) (hL.push_Vout hV.2.2.2.1 xs) hval1 hwf1 m' hb),
            filterSrcTup_closed Γ₀ Q X pbs' ks' bs hV hL js' hval2 hwf2 hClosed'.2⟩
        | false =>
          exact ⟨fun _ _ _ => trivial,
            filterSrcTup_closed Γ₀ Q X pbs' ks' bs hV hL Js' hval hwf2 hClosed'⟩
termination_by structural pbs
end

/-- `simplifyGroupWithPlanFlat` refines `Func.wp` on `denoteFunc`. -/
theorem simplifyGroupWithPlanFlat_spec {Γ : Env} {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (hwp : Func.wp Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.wp Γ (denoteFunc (as := as) (simplifyGroupWithPlanFlat as plan tf)) xs m Q X := by
  dsimp only [simplifyGroupWithPlanFlat]
  cases hval : validatePlanFlat plan 0 .empty tf
  · exact hwp
  · dsimp only [Func.wp, denoteFunc] at hwp ⊢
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
  cases (buildPlan 0 tf).2.changed
  · exact hwp
  · exact simplifyGroupWithPlanFlat_spec _ tf hwf xs m Q X hwp

end SgpImpl

open SgpImpl

/-- `Func.simplifyGroupWithPlan` produces a well-formed PHOAS function when input is well-formed. -/
theorem Func.simplifyGroupWithPlan_wf {as rs : List Ty} (plan : SimpPlan) {f : Func as rs}
    (hf : f.Wf) : (Func.simplifyGroupWithPlan plan f).Wf := by
  dsimp only [Func.simplifyGroupWithPlan]
  cases validatePlanFlat plan 0 .empty (reifyFunc f)
  · exact hf
  · exact Func.wf_of_denote _ rfl

/-- `Func.simplifyGroupWithPlan` refines function contracts. -/
theorem Func.simplifyGroupWithPlan_spec {as rs : List Ty} (plan : SimpPlan) {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.simplifyGroupWithPlan plan f) xs m Q X := by
  dsimp only [Func.simplifyGroupWithPlan]
  cases hval : validatePlanFlat plan 0 .empty (reifyFunc f)
  · exact h
  · have hwf := PassFlatKit.reifyFunc_wfCheck hf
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
  cases validatePlanFlat plan 0 .empty tf <;> rfl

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
