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
`Func.simplifyGroupPlan_{wf,spec}` via `denoteFunc` / `reifyFunc` within `std3`, reusing
`PassFlatKit` (`LvlExtends`, `OutArgOk`, `OutLvlOk`, `InETypeOk`, `InEValOk`, and `FlatWf`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace SgpImpl

open PassFlatKit

private theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  (Bool.and_eq_true a b).mp h

private theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true :=
  (Bool.and_eq_true a b).mpr ⟨ha, hb⟩

private theorem add_succ_right_comm (a b : Nat) : a + (b + 1) = a + 1 + b :=
  (Nat.add_right_comm a 1 b).symm

private theorem false_elim {P : Prop} (h : false = true) : P := Bool.noConfusion h
private theorem none_elim {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) : P := by
  cases h

private theorem sgpInsertTup_eq {α : Type} {W : α → Type} :
    ∀ (d : Nat) (e : Trie ((a : α) × W a)) {ts : List α} (ws : Tup W ts),
      sgpInsertTup d e ws = OptFlatPlanKit.insertTupEnv d e ws := by
  intro d e ts; induction ts generalizing d e with
  | nil => intro _; rfl
  | cons _ _ ih => intro ws; exact ih (d + 1) _ ws.2

private theorem sgpResolveArg_eq (d : Nat) (e : Trie ((t : Ty) × Arg K t)) {t : Ty}
    (a : Arg K t) : sgpResolveArg d e a = OptFlatPlanKit.resolveEnvArg d e a := by
  cases a with
  | imm _ => rfl
  | var idx =>
    dsimp only [sgpResolveArg, OptFlatPlanKit.resolveEnvArg, OptFlatPlanKit.lookupEnv]
    cases e.find? (d - 1 - idx) with
    | none => rfl
    | some p => dsimp only; cases castTy p.1 t p.2 <;> rfl

private theorem tupFreshWith_var :
    (ts : List Ty) → (n : Nat) →
    tupFreshWith (fun {t} (x : K t) (_ : Nat) => (.var x : Arg K t)) ts (Tup.levels ts n) n =
      toArgTup (Tup.levels ts n)
  | [], _ => rfl
  | _ :: ts, n => by
    dsimp only [Tup.levels, tupFreshWith, toArgTup]
    rw [tupFreshWith_var ts (n + 1)]

private theorem sgpResolveBoolL_eq_of_find {inLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)} {ts : List Ty} {j : Nat} {b : Bool}
    (hf : inLE_B.find? (inLD - 1 - j) = some ⟨ts, b⟩) :
    sgpResolveBoolL inLD inLE_B ts j = b := by
  dsimp only [sgpResolveBoolL]; rw [hf]; dsimp only
  rw [listTyDecEq_self]

private theorem sgpResolvePlanL_eq_of_find {rs : List Ty} {inLD : Nat}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)} {ts : List Ty} {j : Nat}
    {pl : PlanLFlat rs ts} (hf : inLE_P.find? (inLD - 1 - j) = some ⟨ts, pl⟩) :
    sgpResolvePlanL inLD inLE_P ts j = pl := by
  dsimp only [sgpResolvePlanL]; rw [hf]; dsimp only
  rw [listTyDecEq_self]

/-! ## Value Environment Invariants (`VEnvWf`, `VEnvOk`) via `PassFlatKit` -/

private def VEnvWf (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × Arg K t)) : Prop :=
  Γ'.length = outVD ∧ InETypeOk (fun _ w => OutArgOk Γ' outVD w = true) Γ inVD inVE

private theorem checkArgs_member {Γ' : List Ty} {outVD : Nat} :
    {ts : List Ty} → {ws : Tup (Arg K) ts} → checkArgs Γ' (idxArgs outVD ws) = true →
    ∀ {t} (i : Member t ts), OutArgOk Γ' outVD (ws.get i) = true := by
  intro ts ws hc t i
  induction i with
  | here => exact (band_true hc).1
  | there _ ih => exact ih (band_true hc).2

private theorem VEnvWf.extend_out {Γ Γ' Γc : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    (hExt : LvlExtends Γ' Γc) : VEnvWf Γ Γc inVD Γc.length inVE :=
  ⟨rfl, hV.2.mono fun hw => hExt.checkArg_idxArg (hV.1 ▸ hw)⟩

private theorem VEnvWf.pushTup_args {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {ts : List Ty} (args : Tup (Arg K) ts)
    (hV : VEnvWf Γ Γ' inVD outVD inVE) (hc : checkArgs Γ' (idxArgs outVD args) = true) :
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD (sgpInsertTup inVD inVE args) := by
  rw [sgpInsertTup_eq]
  exact ⟨hV.1, hV.2.insertTupEnv args (checkArgs_member hc)⟩

private theorem VEnvWf.pushTup_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (ts : List Ty) (hV : VEnvWf Γ Γ' inVD outVD inVE) :
    VEnvWf (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD))) := by
  have hlen : (pushTypes ts Γ').length = outVD + ts.length := by
    rw [pushTypes_length, hV.1, Nat.add_comm]
  have hExt := hV.extend_out (LvlExtends.pushTypes_right ts Γ')
  have hc : checkArgs (pushTypes ts Γ')
      (idxArgs (pushTypes ts Γ').length (toArgTup (Tup.levels ts outVD))) = true := by
    rw [← hV.1]; exact (OutLvlOk.of_pushTypes ts Γ').toArgTup_checkArgs
  rw [← hlen]; exact hExt.pushTup_args _ hc

private theorem VEnvWf.init (as : List Ty) :
    VEnvWf (pushTypes as []) (pushTypes as []) as.length as.length
      (sgpInitEnv (fun x _ => .var x) as) := by
  have h0 : VEnvWf [] [] 0 0 .empty := ⟨rfl, InETypeOk.empty _⟩
  dsimp only [sgpInitEnv]
  rw [tupFreshWith_var as 0, ← Nat.zero_add as.length]
  exact h0.pushTup_fresh as

private theorem checkArg_sgpResolveArg {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    checkArg Γ' t (idxArg outVD (flattenArg (sgpResolveArg inVD inVE a))) = true := by
  cases a with
  | imm _ => rfl
  | var _ =>
    obtain ⟨w, hlk, hcw⟩ := hV.2.lookupEnv_some hc
    rw [sgpResolveArg_eq]; dsimp only [OptFlatPlanKit.resolveEnvArg]
    rw [hlk]; exact hcw

private theorem checkArgs_sgpResolveArgs {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true →
    checkArgs Γ' (idxArgs outVD (flattenArgs (sgpResolveArgs inVD inVE args))) = true := by
  intro ts; induction ts with
  | nil => intro _ _; rfl
  | cons _ _ ih =>
    intro args hc
    exact band_intro (checkArg_sgpResolveArg hV (band_true hc).1) (ih (band_true hc).2)

private def ArgValOk (Γ' : List Ty) (outVD : Nat) (vs' : List ((t : Ty) × Val t))
    (t : Ty) (w : Arg K t) (v : Val t) : Prop :=
  OutArgOk Γ' outVD w = true ∧
    ∃ a₂ : Arg Val t, denoteArg vs' (idxArg outVD w) = some a₂ ∧ a₂.val = v

private def VEnvOk (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × Arg K t)) (vs vs' : List ((t : Ty) × Val t)) : Prop :=
  Γ'.length = outVD ∧ CtxTypes Γ' vs' ∧ InEValOk (ArgValOk Γ' outVD vs') Γ inVD inVE vs

private theorem VEnvOk.wf {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') : VEnvWf Γ Γ' inVD outVD inVE :=
  ⟨hV.1, hV.2.2.toTypeOk fun h => h.1⟩

private theorem VEnvOk.cons {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') {t : Ty} {w : Arg K t} {x : Val t}
    (hw : ArgValOk Γ' outVD vs' t w x) :
    VEnvOk (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, w⟩) (⟨t, x⟩ :: vs) vs' :=
  ⟨hV.1, hV.2.1, hV.2.2.cons w x hw⟩

private theorem VEnvOk.extend_out {Γ Γ' Γc : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' vsc : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hΓc : CtxTypes Γc vsc) (hExt : LvlExtends Γ' Γc) (hVExt : LvlExtends vs' vsc) :
    VEnvOk Γ Γc inVD Γc.length inVE vs vsc := by
  have hlen' : outVD = vs'.length := hV.1.symm.trans (ctxTypes_len_eq hV.2.1)
  have hlenc : Γc.length = vsc.length := ctxTypes_len_eq hΓc
  refine ⟨rfl, hΓc, hV.2.2.mono fun h => ?_⟩
  obtain ⟨hc, a₂, hd, hv⟩ := h
  exact ⟨hExt.checkArg_idxArg (hV.1 ▸ hc), a₂,
    hlenc.symm ▸ hVExt.denoteArg_idxArg (hlen' ▸ hd), hv⟩

private theorem denoteArgs_cons_some {vs : List ((t : Ty) × Val t)} {t : Ty} {ts : List Ty}
    {a : Arg K t} {as : Tup (Arg K) ts} {av : Arg Val t} {ar : Tup (Arg Val) ts}
    (hd : denoteArgs (ts := t :: ts) vs (a, as) = some (av, ar)) :
    denoteArg vs a = some av ∧ denoteArgs vs as = some ar := by
  dsimp only [denoteArgs] at hd
  cases hda : denoteArg vs a with
  | none => rw [hda] at hd; exact none_elim hd
  | some av' =>
    rw [hda] at hd
    cases hdas : denoteArgs vs as with
    | none => rw [hdas] at hd; exact none_elim hd
    | some ar' => rw [hdas] at hd; cases hd; exact ⟨rfl, rfl⟩

private theorem trel_argValOk_args {Γ' : List Ty} {outVD : Nat} {vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (args' : Tup (Arg Val) ts) →
    checkArgs Γ' (idxArgs outVD args) = true →
    denoteArgs vs' (idxArgs outVD args) = some args' →
    TRel (ArgValOk Γ' outVD vs') args (vals args') := by
  intro ts; induction ts with
  | nil => intro _ _ _ _; exact .nil
  | cons _ _ ih =>
    intro args args' hc hd
    have h1 := band_true hc; have h2 := denoteArgs_cons_some hd
    exact .cons ⟨h1.1, args'.1, h2.1, rfl⟩ (ih args.2 args'.2 h1.2 h2.2)

private theorem VEnvOk.pushTup_args {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ts : List Ty} (args : Tup (Arg K) ts) (args' : Tup (Arg Val) ts)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hc : checkArgs Γ' (idxArgs outVD args) = true)
    (hd : denoteArgs vs' (idxArgs outVD args) = some args') :
    VEnvOk (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (sgpInsertTup inVD inVE args) (pushTup (vals args') vs) vs' := by
  rw [sgpInsertTup_eq]
  exact ⟨hV.1, hV.2.1, hV.2.2.insertTupEnv args (vals args') (trel_argValOk_args args args' hc hd)⟩

private theorem VEnvOk.pushTup_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → (xs : Tup Val ts) →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    VEnvOk (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
      (pushTup xs vs) (pushTup xs vs') := by
  intro ts
  induction ts generalizing Γ Γ' inVD outVD inVE vs vs' with
  | nil => intro _ hV; exact hV
  | cons t ts ih =>
    intro xs hV
    dsimp only [Tup.levels, toArgTup, pushTypes, pushTup, sgpInsertTup, List.length_cons]
    have hlen' : outVD = vs'.length := hV.1.symm.trans (ctxTypes_len_eq hV.2.1)
    have hV1 : VEnvOk Γ (t :: Γ') inVD (outVD + 1) inVE vs (⟨t, xs.1⟩ :: vs') := by
      rw [← hV.1]
      exact hV.extend_out (.cons hV.2.1)
        (LvlExtends.cons_right t Γ') (LvlExtends.cons_right ⟨t, xs.1⟩ vs')
    have hok : ArgValOk (t :: Γ') (outVD + 1) (⟨t, xs.1⟩ :: vs') t (.var outVD) xs.1 := by
      refine ⟨by rw [← hV.1]; exact OutArgOk.fresh_self Γ' t, .var xs.1, ?_, rfl⟩
      rw [hlen']; dsimp only [idxArg]
      rw [ite_eq_left (Nat.lt_succ_self vs'.length), Nat.add_sub_cancel, Nat.sub_self]
      exact denoteArg_var_of_listGet? rfl
    rw [add_succ_right_comm inVD, add_succ_right_comm outVD]
    exact ih xs.2 (hV1.cons hok)

private theorem VEnvOk.init {as : List Ty} (xs : Tup Val as) :
    VEnvOk (pushTypes as []) (pushTypes as []) as.length as.length
      (sgpInitEnv (fun x _ => .var x) as) (pushTup xs []) (pushTup xs []) := by
  have h0 : VEnvOk [] [] 0 0 .empty [] [] := ⟨rfl, .nil, InEValOk.empty _⟩
  dsimp only [sgpInitEnv]
  rw [tupFreshWith_var as 0, ← Nat.zero_add as.length]
  exact h0.pushTup_fresh xs

private theorem denoteArg_sgpResolveArg_val {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true)
    {a₁ : Arg Val t} (hda : denoteArg vs a = some a₁) :
    ∃ a₂ : Arg Val t,
      denoteArg vs' (idxArg outVD (flattenArg (sgpResolveArg inVD inVE a))) = some a₂ ∧
      a₂.val = a₁.val := by
  cases a with
  | imm c => cases hda; exact ⟨.imm c, rfl, rfl⟩
  | var _ =>
    obtain ⟨v, rfl, hl⟩ := denoteArg_var_some_inv hda
    obtain ⟨w, hres, _, a₂, hda₂, hval⟩ := hV.2.2.resolveEnvArg_some hc hl
    rw [sgpResolveArg_eq, hres]; exact ⟨a₂, hda₂, hval⟩

private theorem denoteArgs_sgpResolveArgs_vals {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true →
    {args₁ : Tup (Arg Val) ts} → denoteArgs vs args = some args₁ →
    ∃ args₂ : Tup (Arg Val) ts,
      denoteArgs vs' (idxArgs outVD (flattenArgs (sgpResolveArgs inVD inVE args))) = some args₂ ∧
      vals args₂ = vals args₁ := by
  intro ts; induction ts with
  | nil => intro _ _ _ _; exact ⟨(), rfl, rfl⟩
  | cons _ _ ih =>
    intro args hc args₁ hd
    obtain ⟨hc1, hc2⟩ := band_true hc
    obtain ⟨hda, hdas⟩ := denoteArgs_cons_some hd
    obtain ⟨a₂, ha₂, hv₂⟩ := denoteArg_sgpResolveArg_val hV hc1 hda
    obtain ⟨as₂, has₂, hvs₂⟩ := ih hc2 hdas
    refine ⟨(a₂, as₂), ?_, ?_⟩
    · dsimp only [sgpResolveArgs, flattenArgs, tupMapArg, idxArgs, denoteArgs]; rw [ha₂, has₂]
    · dsimp only [vals]; rw [hv₂, hvs₂]

/-! ## Shared Label-`Trie` Environment Kernel (`LabelTrieOk`) -/

private def LabelTrieOk {rs : List Ty}
    (Q : ∀ (ts : List Ty), Nat → Bool → PlanLFlat rs ts → Prop)
    (Δ : List (List Ty)) (inLD : Nat)
    (inLE_B : Trie ((ts : List Ty) × BoolL ts))
    (inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)) : Prop :=
  Δ.length = inLD ∧
  ∀ (ts : List Ty) (j : Nat), j < Δ.length → listGet? Δ j = some ts →
    ∃ (b : Bool) (pl : PlanLFlat rs ts),
      inLE_B.find? (inLD - 1 - j) = some ⟨ts, b⟩ ∧
      inLE_P.find? (inLD - 1 - j) = some ⟨ts, pl⟩ ∧ Q ts j b pl

private theorem LabelTrieOk.empty {rs : List Ty}
    (Q : ∀ (ts : List Ty), Nat → Bool → PlanLFlat rs ts → Prop) :
    LabelTrieOk Q [] 0 .empty .empty :=
  ⟨rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩

private theorem LabelTrieOk.mono {rs : List Ty}
    {Q₁ Q₂ : ∀ (ts : List Ty), Nat → Bool → PlanLFlat rs ts → Prop}
    (himp : ∀ {ts j b pl}, Q₁ ts j b pl → Q₂ ts j b pl)
    {Δ : List (List Ty)} {inLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (h : LabelTrieOk Q₁ Δ inLD inLE_B inLE_P) : LabelTrieOk Q₂ Δ inLD inLE_B inLE_P :=
  ⟨h.1, fun ts j hj hg => by
    obtain ⟨b, pl, hfB, hfP, hq⟩ := h.2 ts j hj hg
    exact ⟨b, pl, hfB, hfP, himp hq⟩⟩

private theorem LabelTrieOk.cons {rs : List Ty}
    {Q : ∀ (ts : List Ty), Nat → Bool → PlanLFlat rs ts → Prop}
    {Q' : ∀ (ts : List Ty), Nat → Bool → PlanLFlat rs ts → Prop}
    {Δ : List (List Ty)} {inLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (h : LabelTrieOk Q Δ inLD inLE_B inLE_P)
    {ts : List Ty} (b : Bool) (pl : PlanLFlat rs ts)
    (h0 : Q' ts 0 b pl) (hS : ∀ {ts' i b' pl'}, Q ts' i b' pl' → Q' ts' (i + 1) b' pl') :
    LabelTrieOk Q' (ts :: Δ) (inLD + 1)
      (inLE_B.insert inLD ⟨ts, b⟩) (inLE_P.insert inLD ⟨ts, pl⟩) := by
  refine ⟨by rw [List.length_cons, h.1], fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    have heq : inLD + 1 - 1 - 0 = inLD := Nat.add_sub_cancel inLD 1
    exact ⟨b, pl, by rw [heq, Trie.find?_insert_self], by rw [heq, Trie.find?_insert_self], h0⟩
  | succ i =>
    dsimp only [listGet?] at hget
    have hj' : i < Δ.length := Nat.lt_of_succ_lt_succ hj
    obtain ⟨b', pl', hfB, hfP, hq⟩ := h.2 ts' i hj' hget
    have hpos : 0 < inLD := Nat.lt_of_le_of_lt (Nat.zero_le i) (h.1 ▸ hj')
    have hne : inLD - 1 - i ≠ inLD :=
      Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos Nat.zero_lt_one))
    have hsub : inLD + 1 - 1 - (i + 1) = inLD - 1 - i := by
      rw [Nat.add_sub_cancel, Nat.add_comm i 1, Nat.sub_add_eq]
    exact ⟨b', pl', by rwa [hsub, Trie.find?_insert_ne _ _ hne],
      by rwa [hsub, Trie.find?_insert_ne _ _ hne], hS hq⟩

/-! ## Unified `wfCheck` & `callsOkTF` Preservation (`rewriteExprFlat_wf_calls`) -/

private def optCallsTF (chk : Option (List SigEntry × List Sym)) {rs : List Ty}
    (tf : TFlat rs) : Prop :=
  ∀ p, chk = some p → callsOkTF p.1 p.2 tf

private def optCallsBs (chk : Option (List SigEntry × List Sym)) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Prop :=
  ∀ p, chk = some p → callsOkBs p.1 p.2 tb

private def WfEntry (chk : Option (List SigEntry × List Sym)) {rs : List Ty}
    (Γ' : List Ty) (Δ' : List (List Ty)) (outLD : Nat)
    (ts : List Ty) (b : Bool) (pl : PlanLFlat rs ts) : Prop :=
  b = true → match pl with
  | .dead => False
  | .keep outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts
  | .splice body => ∀ (Γc : List Ty) (Δc : List (List Ty)) (args : Tup (Arg K) ts),
      LvlExtends Γ' Γc → LvlExtends Δ' Δc →
      checkArgs Γc (idxArgs Γc.length args) = true →
      (body Γc.length Δc.length args).wfCheck Γc Δc = true ∧
      optCallsTF chk (body Γc.length Δc.length args)

private def LEnvWf (chk : Option (List SigEntry × List Sym)) {rs : List Ty}
    (Γ' : List Ty) (Δ Δ' : List (List Ty)) (inLD outLD : Nat)
    (inLE_B : Trie ((ts : List Ty) × BoolL ts))
    (inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)) : Prop :=
  Δ'.length = outLD ∧
  LabelTrieOk (fun ts _ b pl => WfEntry chk Γ' Δ' outLD ts b pl) Δ inLD inLE_B inLE_P

private theorem LEnvWf.cons {chk : Option (List SigEntry × List Sym)} {rs : List Ty}
    {Γ' : List Ty} {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvWf chk Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    {ts : List Ty} (b : Bool) (pl : PlanLFlat rs ts)
    (hbp : WfEntry chk Γ' Δ' outLD ts b pl) :
    LEnvWf chk Γ' (ts :: Δ) Δ' (inLD + 1) outLD
      (inLE_B.insert inLD ⟨ts, b⟩) (inLE_P.insert inLD ⟨ts, pl⟩) :=
  ⟨hL.1, hL.2.cons b pl hbp fun h => h⟩

private theorem LEnvWf.ext {chk : Option (List SigEntry × List Sym)} {rs : List Ty}
    {Γ' Γc : List Ty} {Δ Δ' Δc : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvWf chk Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    (hVext : LvlExtends Γ' Γc) (hLext : LvlExtends Δ' Δc) :
    LEnvWf chk Γc Δ Δc inLD Δc.length inLE_B inLE_P := by
  refine ⟨rfl, hL.2.mono fun {_ _ _ pl} hbp hb => ?_⟩
  have hbp1 := hbp hb
  cases pl with
  | dead => exact hbp1
  | keep outLbl =>
    rw [← hL.1] at hbp1
    exact ⟨Nat.lt_of_lt_of_le hbp1.1 hLext.1, (hLext.2 outLbl hbp1.1).trans hbp1.2⟩
  | splice _ =>
    exact fun Γ2 Δ2 args hV2 hL2 hc2 => hbp1 Γ2 Δ2 args (hVext.trans hV2) (hLext.trans hL2) hc2

private theorem LEnvWf.push_Vout {chk : Option (List SigEntry × List Sym)} {rs : List Ty}
    {Γ' : List Ty} {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hL : LEnvWf chk Γ' Δ Δ' inLD outLD inLE_B inLE_P) (ts : List Ty) :
    LEnvWf chk (pushTypes ts Γ') Δ Δ' inLD outLD inLE_B inLE_P := by
  rw [← hL.1]; exact hL.ext (LvlExtends.pushTypes_right ts Γ') (LvlExtends.refl Δ')

private theorem LEnvWf.push_dead {chk : Option (List SigEntry × List Sym)} {rs : List Ty}
    {Γ' : List Ty} {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    (sig : List (List Ty)) → LEnvWf chk Γ' Δ Δ' inLD outLD inLE_B inLE_P →
    LEnvWf chk Γ' (pushTypes sig Δ) Δ' (inLD + sig.length) outLD
      (sgpInsertTup inLD inLE_B (allFalse sig))
      (sgpInsertTup inLD inLE_P (deadTupFlat sig)) := by
  intro sig; induction sig generalizing Δ inLD inLE_B inLE_P with
  | nil => intro hL; exact hL
  | cons ts sig ih =>
    intro hL
    dsimp only [pushTypes, allFalse, deadTupFlat, sgpInsertTup, List.length_cons]
    rw [add_succ_right_comm]
    exact ih (hL.cons (ts := ts) false .dead false_elim)

private theorem LEnvWf.push_filter {chk : Option (List SigEntry × List Sym)} {rs : List Ty}
    {Γ' : List Ty} {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)} :
    (ks : List Bool) → (sig : List (List Ty)) →
    LEnvWf chk Γ' Δ Δ' inLD outLD inLE_B inLE_P →
    LEnvWf chk Γ' (pushTypes sig Δ) (pushTypes (filterSig ks sig) Δ')
      (inLD + sig.length) (outLD + (filterSig ks sig).length)
      (sgpInsertTup inLD inLE_B (boolTup ks sig))
      (sgpInsertTup inLD inLE_P (expandKeepFlat ks sig (Tup.levels (filterSig ks sig) outLD))) := by
  intro ks sig; induction sig generalizing ks Δ Δ' inLD outLD inLE_B inLE_P with
  | nil => exact id
  | cons ts sig ih =>
    intro hL; cases ks with
    | nil =>
      dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, sgpInsertTup,
        List.length_cons]
      rw [add_succ_right_comm]
      exact LEnvWf.push_dead sig (hL.cons (ts := ts) false .dead false_elim)
    | cons k ks =>
      cases k <;> dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels,
        sgpInsertTup, List.length_cons]
      · rw [add_succ_right_comm]; exact ih ks (hL.cons (ts := ts) false .dead false_elim)
      · have hL1 : LEnvWf chk Γ' Δ (ts :: Δ') inLD (outLD + 1) inLE_B inLE_P := by
          rw [← hL.1]; exact hL.ext (LvlExtends.refl Γ') (LvlExtends.cons_right ts Δ')
        have hL2 := hL1.cons true (.keep outLD) fun _ =>
          ⟨Nat.lt_succ_self _, by rw [Nat.add_sub_cancel, Nat.sub_self]; rfl⟩
        rw [add_succ_right_comm inLD, add_succ_right_comm outLD]; exact ih ks hL2

mutual
private theorem rewriteExprFlat_wf_calls {chk : Option (List SigEntry × List Sym)} {rs : List Ty}
    (plan : SimpPlan) (tf : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hV : VEnvWf Γ Γ' inVD outVD inVE)
    (hL : LEnvWf chk Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    (hval : validatePlanFlat plan inLD inLE_B tf = true)
    (hwf : tf.wfCheck Γ Δ = true) (hc : optCallsTF chk tf) :
    (rewriteExprFlat plan inVD inVE inLD inLE_P outVD outLD tf).wfCheck Γ' Δ' = true ∧
      optCallsTF chk (rewriteExprFlat plan inVD inVE inLD inLE_P outVD outLD tf) := by
  cases plan with
  | leaf =>
    cases tf with
    | @jump ts j args =>
      obtain ⟨hget, hwf2⟩ := FlatWf.jump hwf
      obtain ⟨b, pl, hfB, hfP, hbp⟩ := hL.2.2 ts j (listGet?_lt_length hget) hget
      have hbp' := hbp ((sgpResolveBoolL_eq_of_find hfB).symm.trans hval)
      dsimp only [rewriteExprFlat]; rw [sgpResolvePlanL_eq_of_find hfP]
      have hargs := checkArgs_sgpResolveArgs hV hwf2
      cases pl with
      | dead => exact False.elim hbp'
      | keep outLbl =>
        exact ⟨band_intro (checkJump_eq_true_iff.mpr hbp'.2) hargs, fun _ _ => trivial⟩
      | splice body =>
        rw [← hV.1, ← hL.1]; rw [← hV.1] at hargs
        exact hbp' Γ' Δ' (flattenArgs (sgpResolveArgs inVD inVE args))
          (LvlExtends.refl _) (LvlExtends.refl _) hargs
    | ret _ => exact ⟨checkArgs_sgpResolveArgs hV hwf, fun _ _ => trivial⟩
    | exit _ _ => exact ⟨checkArgs_sgpResolveArgs hV hwf, hc⟩
    | hlt => exact ⟨rfl, fun _ _ => trivial⟩
    | _ => exact false_elim hval
  | node1 pk =>
    cases tf with
    | @let_ ts _ k =>
      obtain ⟨hwf1, hwf2⟩ := FlatWf.let_ hwf
      have ih := rewriteExprFlat_wf_calls pk k (hV.pushTup_fresh ts) (hL.push_Vout ts) hval hwf2 hc
      exact ⟨band_intro (checkArgs_sgpResolveArgs hV hwf1) ih.1, ih.2⟩
    | roAddr _ k | fnAddr _ k =>
      exact rewriteExprFlat_wf_calls pk k (hV.pushTup_fresh [i64]) (hL.push_Vout [i64]) hval hwf hc
    | load t _ k =>
      obtain ⟨hwf1, hwf2⟩ := FlatWf.load hwf
      have ih := rewriteExprFlat_wf_calls pk k (hV.pushTup_fresh [t]) (hL.push_Vout [t])
        hval hwf2 hc
      exact ⟨band_intro (checkArg_sgpResolveArg hV hwf1) ih.1, ih.2⟩
    | store _ _ k =>
      obtain ⟨hwf1, hwf2, hwf3⟩ := FlatWf.store hwf
      have ih := rewriteExprFlat_wf_calls pk k hV hL hval hwf3 hc
      exact ⟨band_intro (band_intro (checkArg_sgpResolveArg hV hwf1)
        (checkArg_sgpResolveArg hV hwf2)) ih.1, ih.2⟩
    | call _ bs _ k =>
      obtain ⟨hwf1, hwf2⟩ := FlatWf.call hwf
      have ih := rewriteExprFlat_wf_calls pk k (hV.pushTup_fresh bs) (hL.push_Vout bs) hval hwf2
        (fun p hp => (hc p hp).2)
      exact ⟨band_intro (checkArgs_sgpResolveArgs hV hwf1) ih.1,
        fun p hp => ⟨(hc p hp).1, ih.2 p hp⟩⟩
    | callTable _ bs _ _ k =>
      obtain ⟨hwf1, hwf2, hwf3⟩ := FlatWf.callTable hwf
      have ih := rewriteExprFlat_wf_calls pk k (hV.pushTup_fresh bs) (hL.push_Vout bs) hval hwf3
        (fun p hp => (hc p hp).2)
      exact ⟨band_intro (band_intro (checkArg_sgpResolveArg hV hwf1)
        (checkArgs_sgpResolveArgs hV hwf2)) ih.1, fun p hp => ⟨(hc p hp).1, ih.2 p hp⟩⟩
    | callInd _ bs _ k =>
      obtain ⟨hwf1, hwf2, hwf3⟩ := FlatWf.callInd hwf
      have ih := rewriteExprFlat_wf_calls pk k (hV.pushTup_fresh bs) (hL.push_Vout bs) hval hwf3 hc
      exact ⟨band_intro (band_intro (checkArg_sgpResolveArg hV hwf1)
        (checkArgs_sgpResolveArgs hV hwf2)) ih.1, ih.2⟩
    | _ => exact false_elim hval
  | node2 pt pe =>
    cases tf with
    | stackalloc _ _ ts body k =>
      obtain ⟨hval1, hval2⟩ := band_true hval
      obtain ⟨hwf1, hwf2⟩ := FlatWf.stackalloc hwf
      have hL0 : LEnvWf chk (rs := rs) (i64 :: Γ') [] [ts] 0 1 .empty .empty :=
        ⟨rfl, LabelTrieOk.empty _⟩
      have hLb := hL0.cons true (.keep 0) fun _ => ⟨Nat.zero_lt_one, rfl⟩
      have ih1 := rewriteExprFlat_wf_calls pt body (hV.pushTup_fresh [i64]) hLb hval1 hwf1
        (fun p hp => (hc p hp).1)
      have ih2 := rewriteExprFlat_wf_calls pe k (hV.pushTup_fresh ts) (hL.push_Vout ts) hval2 hwf2
        (fun p hp => (hc p hp).2)
      exact ⟨band_intro ih1.1 ih2.1, fun p hp => ⟨ih1.2 p hp, ih2.2 p hp⟩⟩
    | jnz _ t e =>
      obtain ⟨hval1, hval2⟩ := band_true hval
      obtain ⟨hwf1, hwf2, hwf3⟩ := FlatWf.jnz hwf
      have ih1 := rewriteExprFlat_wf_calls pt t hV hL hval1 hwf2 (fun p hp => (hc p hp).1)
      have ih2 := rewriteExprFlat_wf_calls pe e hV hL hval2 hwf3 (fun p hp => (hc p hp).2)
      exact ⟨band_intro (band_intro (checkArg_sgpResolveArg hV hwf1) ih1.1) ih2.1,
        fun p hp => ⟨ih1.2 p hp, ih2.2 p hp⟩⟩
    | _ => exact false_elim hval
  | group act pbs pk =>
    cases tf with
    | @group sig bodies k =>
      obtain ⟨hwf1, hwf2⟩ := FlatWf.group hwf
      have hcB : optCallsBs chk bodies := fun p hp => (hc p hp).1
      have hcK : optCallsTF chk k := fun p hp => (hc p hp).2
      cases act with
      | unwrap => exact rewriteExprFlat_wf_calls pk k hV (hL.push_dead sig) hval hwf2 hcK
      | splice idx =>
        obtain ⟨hval1, hval2⟩ := band_true hval
        have hLspl := LEnvWf_push_splice pbs hV hL (hL.push_dead sig) idx bodies hval1 hwf1 hcB
        exact rewriteExprFlat_wf_calls pk k hV hLspl hval2 hwf2 hcK
      | filter keep =>
        obtain ⟨hval1, hval2⟩ := band_true hval
        have hLf := LEnvWf.push_filter keep sig hL
        have ihB := wf_calls_rewriteFilteredBlocks pbs keep bodies hV hLf hval1 hwf1 hcB
        have ihK := rewriteExprFlat_wf_calls pk k hV hLf hval2 hwf2 hcK
        exact ⟨band_intro ihB.1 ihK.1, fun p hp => ⟨ihB.2 p hp, ihK.2 p hp⟩⟩
    | _ => exact false_elim hval
termination_by structural plan

private theorem LEnvWf_push_splice {chk : Option (List SigEntry × List Sym)} {rs : List Ty}
    (pbs : SimpPlanB)
    {Γ Γ' : List Ty} {Δ Δ' Δ_d : List (List Ty)} {inVD outVD inLD outLD inLD_d : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B inLE_Bd : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    (hV : VEnvWf Γ Γ' inVD outVD inVE)
    (hL : LEnvWf chk Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    (hLd : LEnvWf chk Γ' Δ_d Δ' inLD_d outLD inLE_Bd inLE_Pd)
    (idx : Nat) {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (hval : validateSpliceBlockFlat idx pbs inLD_d inLE_Bd bodies = true)
    (hwf : bodies.wfCheck Γ Δ_d = true) (hc : optCallsBs chk bodies) :
    LEnvWf chk Γ' (pushTypes sig Δ) Δ' (inLD + sig.length) outLD
      (sgpInsertTup inLD inLE_B (oneTrue idx sig))
      (sgpInsertTup inLD inLE_P
        (rewriteSpliceLabelsFlat idx pbs inVD inVE inLD_d inLE_Pd bodies)) := by
  cases bodies with
  | nil => cases pbs <;> exact false_elim hval
  | @cons ts sig' b bs =>
    cases pbs with
    | nil => cases idx <;> exact false_elim hval
    | cons pb pbs' =>
      obtain ⟨hwf1, hwf2⟩ := FlatWf.cons hwf
      dsimp only [pushTypes, List.length_cons]; rw [add_succ_right_comm]
      cases idx with
      | zero =>
        dsimp only [oneTrue, rewriteSpliceLabelsFlat, sgpInsertTup]
        exact LEnvWf.push_dead sig' <| hL.cons true
          (.splice fun ovd old args =>
            rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
              inLD_d inLE_Pd ovd old b)
          fun _ Γc Δc args hVext hLext hcA =>
            rewriteExprFlat_wf_calls pb b ((hV.extend_out hVext).pushTup_args args hcA)
              (hLd.ext hVext hLext) hval hwf1 (fun p hp => (hc p hp).1)
      | succ idx' =>
        dsimp only [oneTrue, rewriteSpliceLabelsFlat, sgpInsertTup]
        exact LEnvWf_push_splice pbs' hV (hL.cons (ts := ts) false .dead false_elim)
          hLd idx' bs hval hwf2 (fun p hp => (hc p hp).2)
termination_by structural pbs

private theorem wf_calls_rewriteFilteredBlocks
    {chk : Option (List SigEntry × List Sym)} {rs : List Ty}
    (pbs : SimpPlanB) (ks : List Bool)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {sig : List (List Ty)} (tb : TBlocks rs sig)
    (hV : VEnvWf Γ Γ' inVD outVD inVE)
    (hL : LEnvWf chk Γ' Δ Δ' inLD outLD inLE_B inLE_P)
    (hval : validateFilteredBlocksFlat ks pbs inLD inLE_B tb = true)
    (hwf : tb.wfCheck Γ Δ = true) (hc : optCallsBs chk tb) :
    (rewriteFilteredBlocksFlat ks pbs inVD inVE inLD inLE_P outVD outLD tb).wfCheck Γ' Δ' = true ∧
      optCallsBs chk (rewriteFilteredBlocksFlat ks pbs inVD inVE inLD inLE_P outVD outLD tb) := by
  cases tb with
  | nil => cases pbs <;> exact ⟨rfl, fun _ _ => trivial⟩
  | @cons ts _ b bs =>
    cases ks with
    | nil => cases pbs <;> exact false_elim hval
    | cons k ks' =>
      cases pbs with
      | nil => cases k <;> exact false_elim hval
      | cons pb pbs' =>
        obtain ⟨hwf1, hwf2⟩ := FlatWf.cons hwf
        have hc1 : optCallsTF chk b := fun p hp => (hc p hp).1
        have hc2 : optCallsBs chk bs := fun p hp => (hc p hp).2
        cases k with
        | true =>
          obtain ⟨hval1, hval2⟩ := band_true hval
          have ih1 := rewriteExprFlat_wf_calls pb b (hV.pushTup_fresh ts) (hL.push_Vout ts)
            hval1 hwf1 hc1
          have ih2 := wf_calls_rewriteFilteredBlocks pbs' ks' bs hV hL hval2 hwf2 hc2
          exact ⟨band_intro ih1.1 ih2.1, fun p hp => ⟨ih1.2 p hp, ih2.2 p hp⟩⟩
        | false =>
          exact wf_calls_rewriteFilteredBlocks pbs' ks' bs hV hL hval hwf2 hc2
termination_by structural pbs
end

/-- `simplifyGroupWithPlanFlat` preserves `wfCheck`. -/
theorem simplifyGroupWithPlanFlat_wfCheck {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (simplifyGroupWithPlanFlat as plan tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [simplifyGroupWithPlanFlat]
  cases hval : validatePlanFlat plan 0 .empty tf
  · exact hwf
  · have hL0 : LEnvWf none (rs := rs) (pushTypes as []) [] [] 0 0 .empty .empty :=
      ⟨rfl, LabelTrieOk.empty _⟩
    exact (rewriteExprFlat_wf_calls plan tf (VEnvWf.init as) hL0 hval hwf
      (fun _ h => none_elim h)).1

/-- `simplifyGroupPlanFlat` preserves `wfCheck`. -/
theorem simplifyGroupPlanFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (simplifyGroupPlanFlat as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [simplifyGroupPlanFlat]
  cases (buildPlan 0 tf).2.changed
  · exact hwf
  · exact simplifyGroupWithPlanFlat_wfCheck _ tf hwf

/-- `simplifyGroupWithPlanFlat` preserves `callsOkTF`. -/
theorem simplifyGroupWithPlanFlat_callsOkTF {a : List SigEntry} {e : List Sym}
    {as rs : List Ty} (plan : SimpPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : PassFlatKit.callsOkTF a e tf) :
    PassFlatKit.callsOkTF a e (simplifyGroupWithPlanFlat as plan tf) := by
  dsimp only [simplifyGroupWithPlanFlat]
  cases hval : validatePlanFlat plan 0 .empty tf
  · exact hc
  · have hL0 : LEnvWf (some (a, e)) (rs := rs) (pushTypes as []) [] [] 0 0 .empty .empty :=
      ⟨rfl, LabelTrieOk.empty _⟩
    exact (rewriteExprFlat_wf_calls plan tf (VEnvWf.init as) hL0 hval hwf
      (fun _ hp => by cases hp; exact hc)).2 (a, e) rfl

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
  rw [denoteFunc_callsOk_iff hwf] at hc
  rw [denoteFunc_callsOk_iff (simplifyGroupPlanFlat_wfCheck tf hwf)]
  exact simplifyGroupPlanFlat_callsOkTF tf hwf hc

/-! ## Weakest-Precondition Refinement (`rewriteExprFlat_wp`) -/

private def WpSplice (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (Γ' : List Ty) (vs' : List ((t : Ty) × Val t))
    (Δ' : List (List Ty)) (ls' : List ((ts : List Ty) × Cont ts))
    {ts : List Ty} (body : Nat → Nat → Tup (Arg K) ts → TFlat rs)
    (xs : Tup Val ts) (m : Mem 64) : Prop :=
  ∀ (Γc : List Ty) (Δc : List (List Ty))
    (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
    (args : Tup (Arg K) ts) (args' : Tup (Arg Val) ts),
    CtxTypes Γc vsc → CtxTypes Δc lsc →
    LvlExtends Γ' Γc → LvlExtends vs' vsc → LvlExtends Δ' Δc → LvlExtends ls' lsc →
    checkArgs Γc (idxArgs Γc.length args) = true →
    denoteArgs vsc (idxArgs Γc.length args) = some args' → vals args' = xs →
    wp Γ₀ Q X (denote Val Cont (body Γc.length Δc.length args) vsc lsc) m

private def WpEntry (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (Γ' : List Ty) (vs' : List ((t : Ty) × Val t))
    (Δ' : List (List Ty)) (outLD : Nat)
    (ls' : List ((ts : List Ty) × Cont ts))
    {ts : List Ty} (src : Option (Cont ts)) (b : Bool) (pl : PlanLFlat rs ts) : Prop :=
  b = true → match pl with
  | .dead => False
  | .keep outLbl => outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts ∧
      lookupL ls' ts (outLD - 1 - outLbl) = src
  | .splice body => ∀ xs m, (match src with | some k => k xs m | none => False) →
      WpSplice Γ₀ Q X Γ' vs' Δ' ls' body xs m

private def LEnvWp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (Γ' : List Ty) (vs' : List ((t : Ty) × Val t))
    (Δ Δ' : List (List Ty)) (inLD outLD : Nat)
    (inLE_B : Trie ((ts : List Ty) × BoolL ts))
    (inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (ls ls' : List ((ts : List Ty) × Cont ts)) : Prop :=
  CtxTypes Δ ls ∧ Δ'.length = outLD ∧ CtxTypes Δ' ls' ∧
  LabelTrieOk (fun ts j b pl => WpEntry Γ₀ Q X Γ' vs' Δ' outLD ls' (lookupL ls ts j) b pl)
    Δ inLD inLE_B inLE_P

private theorem LEnvWp.cons {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    {ts : List Ty} (b : Bool) (pl : PlanLFlat rs ts) (src : Cont ts)
    (hbp : WpEntry Γ₀ Q X Γ' vs' Δ' outLD ls' (some src) b pl) :
    LEnvWp Γ₀ Q X Γ' vs' (ts :: Δ) Δ' (inLD + 1) outLD
      (inLE_B.insert inLD ⟨ts, b⟩) (inLE_P.insert inLD ⟨ts, pl⟩) (⟨ts, src⟩ :: ls) ls' := by
  refine ⟨.cons hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.cons b pl ?_ fun h => h⟩
  rw [lookupL_of_listGet? (j := 0) rfl]; exact hbp

private theorem LEnvWp.ext {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' Γc : List Ty} {vs' vsc : List ((t : Ty) × Val t)}
    {Δ Δ' Δc : List (List Ty)} {inLD outLD : Nat}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {ls ls' lsc : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    (_hΓc : CtxTypes Γc vsc) (hΔc : CtxTypes Δc lsc)
    (hVe : LvlExtends Γ' Γc) (hVVe : LvlExtends vs' vsc)
    (hLe : LvlExtends Δ' Δc) (hLLe : LvlExtends ls' lsc) :
    LEnvWp Γ₀ Q X Γc vsc Δ Δc inLD Δc.length inLE_B inLE_P ls lsc := by
  have hlen' : Δ'.length = ls'.length := ctxTypes_len_eq hL.2.2.1
  have hlenc : Δc.length = lsc.length := ctxTypes_len_eq hΔc
  refine ⟨hL.1, rfl, hΔc, hL.2.2.2.mono fun {ts j _ pl} hbp hb => ?_⟩
  have hbp1 := hbp hb
  cases pl with
  | dead => exact hbp1
  | keep outLbl =>
    rw [← hL.2.1] at hbp1
    refine ⟨Nat.lt_of_lt_of_le hbp1.1 hLe.1, (hLe.2 outLbl hbp1.1).trans hbp1.2.1, ?_⟩
    dsimp only [lookupL]
    rw [hlenc, hLLe.2 outLbl (hlen' ▸ hbp1.1), ← hlen']
    exact hbp1.2.2
  | splice _ =>
    intro xs m hm Γ2 Δ2 vs2 ls2 args args' hΓ2 hΔ2 hV2 hVV2 hL2 hLL2 hc hd hv
    exact hbp1 xs m hm Γ2 Δ2 vs2 ls2 args args' hΓ2 hΔ2
      (hVe.trans hV2) (hVVe.trans hVV2) (hLe.trans hL2) (hLLe.trans hLL2) hc hd hv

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
  rw [← hL.2.1]
  exact hL.ext (ctxTypes_pushTup hΓ' xs) hL.2.2.1
    (LvlExtends.pushTypes_right ts Γ') (LvlExtends.pushTup_right xs vs')
    (LvlExtends.refl Δ') (LvlExtends.refl ls')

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
      (sgpInsertTup inLD inLE_P (deadTupFlat sig)) (pushTup Js ls) ls' := by
  intro sig; induction sig generalizing Δ inLD inLE_B inLE_P ls with
  | nil => intro _ hL; exact hL
  | cons ts sig ih =>
    intro Js hL
    dsimp only [pushTypes, allFalse, deadTupFlat, sgpInsertTup, pushTup, List.length_cons]
    rw [add_succ_right_comm]
    exact ih Js.2 (hL.cons (ts := ts) false .dead Js.1 false_elim)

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
      (pushTup (filterSrcTup ks sig Js') ls) (pushTup Js' ls') := by
  intro ks sig; induction sig generalizing ks Δ Δ' inLD outLD inLE_B inLE_P ls ls' with
  | nil => intro _ hL; exact hL
  | cons ts sig ih =>
    intro Js' hL; cases ks with
    | nil =>
      dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels, filterSrcTup,
        sgpInsertTup, pushTup, List.length_cons]
      rw [add_succ_right_comm]
      exact LEnvWp.push_dead sig (tupTrue sig)
        (hL.cons (ts := ts) false .dead (fun _ _ => True) false_elim)
    | cons k ks =>
      cases k <;> dsimp only [filterSig, pushTypes, boolTup, expandKeepFlat, Tup.levels,
        filterSrcTup, sgpInsertTup, pushTup, List.length_cons]
      · rw [add_succ_right_comm]
        exact ih ks Js' (hL.cons (ts := ts) false .dead (fun _ _ => True) false_elim)
      · have hL1 : LEnvWp Γ₀ Q X Γ' vs' Δ (ts :: Δ') inLD (outLD + 1)
            inLE_B inLE_P ls (⟨ts, Js'.1⟩ :: ls') := by
          rw [← hL.2.1]
          exact hL.ext hΓ' (.cons hL.2.2.1) (LvlExtends.refl Γ') (LvlExtends.refl vs')
            (LvlExtends.cons_right ts Δ') (LvlExtends.cons_right ⟨ts, Js'.1⟩ ls')
        have hL2 := hL1.cons true (.keep outLD) Js'.1 fun _ => by
          dsimp only; rw [Nat.add_sub_cancel, Nat.sub_self]
          exact ⟨Nat.lt_succ_self _, rfl, lookupL_of_listGet? rfl⟩
        rw [add_succ_right_comm inLD, add_succ_right_comm outLD]; exact ih ks Js'.2 hL2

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
      (WpSplice Γ₀ Q X Γ' vs' Δ' ls' (fun ovd old args =>
        rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args)
          inLD_d inLE_Pd ovd old b),
       tupTrue sig')
    | idx' + 1, .cons _ pbs' =>
      (fun _ _ => True,
       spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE inLD_d inLE_Pd idx' pbs' bs)
    | _, .nil => (fun _ _ => True, tupTrue sig')

private theorem LEnvWp_push_splice (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ' : List (List Ty)} {ls' : List ((ts : List Ty) × Cont ts)}
    (inVD outLD inLD_d : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLE_Bd : Trie ((ts : List Ty) × BoolL ts))
    (inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (pbs : SimpPlanB) {Δ : List (List Ty)} {inLD : Nat}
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
  cases bodies with
  | nil => cases pbs <;> exact false_elim hval
  | @cons ts sig' b bs =>
    cases pbs with
    | nil => cases idx <;> exact false_elim hval
    | cons pb pbs' =>
      dsimp only [pushTypes, List.length_cons]; rw [add_succ_right_comm]
      cases idx with
      | zero =>
        dsimp only [oneTrue, rewriteSpliceLabelsFlat, spliceSrcTupFlat, sgpInsertTup, pushTup]
        exact LEnvWp.push_dead sig' (tupTrue sig') (hL.cons true _ _ fun _ _ _ hm => hm)
      | succ idx' =>
        dsimp only [oneTrue, rewriteSpliceLabelsFlat, spliceSrcTupFlat, sgpInsertTup, pushTup]
        exact LEnvWp_push_splice Γ₀ Q X inVD outLD inLD_d inVE inLE_Bd inLE_Pd pbs'
          (hL.cons (ts := ts) false .dead (fun _ _ => True) false_elim) idx' bs hval
termination_by structural pbs

mutual
private theorem rewriteExprFlat_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (plan : SimpPlan) (tf : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_B : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_P : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLE_B inLE_P ls ls')
    (hval : validatePlanFlat plan inLD inLE_B tf = true)
    (hwf : tf.wfCheck Γ Δ = true)
    (m : Mem 64) (h : wp Γ₀ Q X (denote Val Cont tf vs ls) m) :
    wp Γ₀ Q X
      (denote Val Cont (rewriteExprFlat plan inVD inVE inLD inLE_P outVD outLD tf) vs' ls') m := by
  have hΓ : CtxTypes Γ vs := hV.2.2.2.1
  cases plan with
  | leaf =>
    cases tf with
    | @jump ts j args =>
      obtain ⟨j', args', hj, hda, hget, hwf2, hden⟩ := FlatWf.denote_jump hΓ hL.1 hwf
      obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV hwf2 hda
      rw [hden] at h; dsimp only [wp] at h
      obtain ⟨b, pl, hfB, hfP, hbp⟩ := hL.2.2.2.2 ts j (listGet?_lt_length hget) hget
      have hbp' := hbp ((sgpResolveBoolL_eq_of_find hfB).symm.trans hval)
      dsimp only [rewriteExprFlat]; rw [sgpResolvePlanL_eq_of_find hfP]
      cases pl with
      | dead => exact False.elim hbp'
      | keep outLbl =>
        dsimp only [denote]; rw [hbp'.2.2.trans hj, hda']; dsimp only [wp]; rwa [hv]
      | splice body =>
        have hcArgs := checkArgs_sgpResolveArgs hV.wf hwf2
        rw [← hV.1, ← hL.2.1]; rw [← hV.1] at hcArgs hda'
        exact hbp' (vals args') m (by rw [hj]; exact h)
          Γ' Δ' vs' ls' (flattenArgs (sgpResolveArgs inVD inVE args)) args''
          hV.2.1 hL.2.2.1 (LvlExtends.refl _) (LvlExtends.refl _)
          (LvlExtends.refl _) (LvlExtends.refl _) hcArgs hda' hv
    | ret _ =>
      obtain ⟨vs1, hdv, ha, hden⟩ := FlatWf.denote_ret hΓ hwf
      obtain ⟨vs2, hdv', hv⟩ := denoteArgs_sgpResolveArgs_vals hV ha hdv
      rw [hden] at h; dsimp only [rewriteExprFlat, denote]; rw [hdv']
      dsimp only [wp] at h ⊢; rwa [hv]
    | exit _ _ =>
      obtain ⟨args1, hda, ha, hden⟩ := FlatWf.denote_exit hΓ hwf
      obtain ⟨args2, hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV ha hda
      rw [hden] at h; dsimp only [rewriteExprFlat, denote]; rw [hda']
      dsimp only [wp] at h ⊢; rwa [hv]
    | hlt => exact h
    | _ => exact false_elim hval
  | node1 pk =>
    cases tf with
    | let_ op k =>
      obtain ⟨args', hda, ha, hwf2, hden⟩ := FlatWf.denote_let hΓ hwf
      obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV ha hda
      rw [hden] at h; dsimp only [rewriteExprFlat, denote]; rw [hda']
      dsimp only [wp, Op.wp] at h ⊢; rw [hv]
      exact OpCode.wp_mono op.code _ (fun xs hxs =>
        rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh xs) (hL.push_Vout hV.2.1 xs)
          hval hwf2 m hxs) h
    | roAddr _ _ | fnAddr _ _ => exact False.elim h
    | load t _ k =>
      obtain ⟨a', hda, ha, hwf2, hden⟩ := FlatWf.denote_load hΓ hwf
      obtain ⟨a'', hda', hv⟩ := denoteArg_sgpResolveArg_val hV ha hda
      rw [hden] at h; dsimp only [rewriteExprFlat, denote]; rw [hda']
      dsimp only [wp] at h ⊢; rw [hv]
      rcases h with ⟨v, hvload, hk⟩
      exact ⟨v, hvload, rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh (ts := [t]) (v, ()))
        (hL.push_Vout hV.2.1 (ts := [t]) (v, ())) hval hwf2 m hk⟩
    | store _ _ k =>
      obtain ⟨v', a', hdv, hda, hv1, ha1, hwf3, hden⟩ := FlatWf.denote_store hΓ hwf
      obtain ⟨v'', hdv', hvv⟩ := denoteArg_sgpResolveArg_val hV hv1 hdv
      obtain ⟨a'', hda', hva⟩ := denoteArg_sgpResolveArg_val hV ha1 hda
      rw [hden] at h; dsimp only [rewriteExprFlat, denote]; rw [hdv', hda']
      dsimp only [wp] at h ⊢; rw [hvv, hva]
      exact ⟨h.1, rewriteExprFlat_wp Γ₀ Q X pk k hV hL hval hwf3 _ h.2⟩
    | call _ _ _ k =>
      obtain ⟨args', hda, ha, hwf2, hden⟩ := FlatWf.denote_call hΓ hwf
      obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV ha hda
      rw [hden] at h; dsimp only [rewriteExprFlat, denote]; rw [hda']
      dsimp only [wp] at h ⊢; rw [hv]
      rcases h with ⟨P, E, hG, hP, hE⟩
      exact ⟨P, E, hG, fun r m' hr =>
        rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh r) (hL.push_Vout hV.2.1 r)
          hval hwf2 m' (hP r m' hr), hE⟩
    | callTable _ _ _ _ k =>
      obtain ⟨idx', args', hdi, hda, hi, ha, hwf3, hden⟩ := FlatWf.denote_callTable hΓ hwf
      obtain ⟨idx'', hdi', hvi⟩ := denoteArg_sgpResolveArg_val hV hi hdi
      obtain ⟨args'', hda', hv⟩ := denoteArgs_sgpResolveArgs_vals hV ha hda
      rw [hden] at h; dsimp only [rewriteExprFlat, denote]; rw [hdi', hda']
      dsimp only [wp] at h ⊢; rw [hvi, hv]
      rcases h with ⟨f, hf, P, E, hG, hP, hE⟩
      exact ⟨f, hf, P, E, hG, fun r m' hr =>
        rewriteExprFlat_wp Γ₀ Q X pk k (hV.pushTup_fresh r) (hL.push_Vout hV.2.1 r)
          hval hwf3 m' (hP r m' hr), hE⟩
    | callInd _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, hden⟩ := FlatWf.denote_callInd hΓ hwf
      rw [hden] at h; exact False.elim h
    | _ => exact false_elim hval
  | node2 pt pe =>
    cases tf with
    | stackalloc size _ ts body k =>
      obtain ⟨hval1, hval2⟩ := band_true hval
      obtain ⟨hwf1, hwf2⟩ := FlatWf.stackalloc hwf
      dsimp only [rewriteExprFlat, denote, wp] at h ⊢
      refine ⟨h.1, fun p bs hal hlen m_all hm done hd₂ => ?_⟩
      let Q' : Post rs := fun r m_out =>
        ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m'
      let X' : XPost := fun g cs xs m_out =>
        (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out
      have hL0 : LEnvWp Γ₀ Q' X' (i64 :: Γ') (⟨i64, p⟩ :: vs') [] [ts] 0 1 .empty .empty []
          [⟨ts, done⟩] := ⟨.nil, rfl, .cons .nil, LabelTrieOk.empty _⟩
      have hLb := hL0.cons true (.keep 0) done fun _ =>
        ⟨Nat.zero_lt_one, rfl, lookupL_of_listGet? rfl⟩
      exact rewriteExprFlat_wp Γ₀ Q' X' pt body (hV.pushTup_fresh (ts := [i64]) (p, ())) hLb
        hval1 hwf1 m_all (h.2 p bs hal hlen m_all hm done fun res m_out ⟨m', hm', hk⟩ =>
          hd₂ res m_out ⟨m', hm', rewriteExprFlat_wp Γ₀ Q X pe k (hV.pushTup_fresh res)
            (hL.push_Vout hV.2.1 res) hval2 hwf2 m' hk⟩)
    | jnz _ t e =>
      obtain ⟨hval1, hval2⟩ := band_true hval
      obtain ⟨c', hdc, hc1, hwf2, hwf3, hden⟩ := FlatWf.denote_jnz hΓ hwf
      obtain ⟨c'', hdc', hv⟩ := denoteArg_sgpResolveArg_val hV hc1 hdc
      rw [hden] at h; dsimp only [rewriteExprFlat, denote]; rw [hdc']
      dsimp only [wp] at h ⊢; rw [hv]
      exact ⟨fun ht => rewriteExprFlat_wp Γ₀ Q X pt t hV hL hval1 hwf2 m (h.1 ht),
             fun he => rewriteExprFlat_wp Γ₀ Q X pe e hV hL hval2 hwf3 m (h.2 he)⟩
    | _ => exact false_elim hval
  | group act pbs pk =>
    cases tf with
    | @group sig bodies k =>
      obtain ⟨hwf1, hwf2⟩ := FlatWf.group hwf
      cases act with
      | unwrap =>
        dsimp only [rewriteExprFlat]; dsimp only [denote, wp] at h
        exact rewriteExprFlat_wp Γ₀ Q X pk k hV (hL.push_dead sig (tupTrue sig)) hval hwf2 m
          (h (tupTrue sig) (pureTrue_closed Γ₀ Q X vs (pushTup (tupTrue sig) ls) bodies))
      | splice idx =>
        obtain ⟨hval1, hval2⟩ := band_true hval
        dsimp only [rewriteExprFlat]; dsimp only [denote, wp] at h
        let inLE_Bd := sgpInsertTup inLD inLE_B (allFalse sig)
        let inLE_Pd := sgpInsertTup inLD inLE_P (deadTupFlat sig)
        let Js := spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE (inLD + sig.length) inLE_Pd
          idx pbs bodies
        exact rewriteExprFlat_wp Γ₀ Q X pk k hV
          (LEnvWp_push_splice Γ₀ Q X inVD outLD (inLD + sig.length)
            inVE inLE_Bd inLE_Pd pbs hL idx bodies hval1)
          hval2 hwf2 m (h Js (spliceSrcTupFlat_closed Γ₀ Q X pbs hV (hL.push_dead sig Js)
            idx bodies hval1 hwf1))
      | filter keep =>
        obtain ⟨hval1, hval2⟩ := band_true hval
        dsimp only [rewriteExprFlat, denote, wp] at h ⊢
        intro Js' hClosed'
        have hLf := hL.push_filter hV.2.1 keep sig Js'
        exact rewriteExprFlat_wp Γ₀ Q X pk k hV hLf hval2 hwf2 m
          (h (filterSrcTup keep sig Js')
            (filterSrcTup_closed Γ₀ Q X pbs keep bodies hV hLf Js' hval1 hwf1 hClosed'))
    | _ => exact false_elim hval
termination_by structural plan

private theorem spliceSrcTupFlat_closed (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (pbs : SimpPlanB)
    {Γ Γ' : List Ty} {Δ_d Δ' : List (List Ty)} {inVD outVD inLD_d outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg K t)}
    {inLE_Bd : Trie ((ts : List Ty) × BoolL ts)}
    {inLE_Pd : Trie ((ts : List Ty) × PlanLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls_d ls' : List ((ts : List Ty) × Cont ts)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hLd : LEnvWp Γ₀ Q X Γ' vs' Δ_d Δ' inLD_d outLD inLE_Bd inLE_Pd ls_d ls')
    (idx : Nat) {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (hval : validateSpliceBlockFlat idx pbs inLD_d inLE_Bd bodies = true)
    (hwf : bodies.wfCheck Γ Δ_d = true) :
    Closed Γ₀ Q X (denoteB Val Cont bodies vs ls_d)
      (spliceSrcTupFlat Γ₀ Q X Γ' vs' Δ' ls' inVD inVE inLD_d inLE_Pd idx pbs bodies) := by
  cases bodies with
  | nil => cases pbs <;> exact false_elim hval
  | cons b bs =>
    cases pbs with
    | nil => cases idx <;> exact false_elim hval
    | cons pb pbs' =>
      obtain ⟨hwf1, hwf2⟩ := FlatWf.cons hwf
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
    {vs vs' : List ((t : Ty) × Val t)} {ls ls' : List ((ts : List Ty) × Cont ts)}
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
  cases tb with
  | nil => exact trivial
  | cons b bs =>
    cases ks with
    | nil => cases pbs <;> exact false_elim hval
    | cons k ks' =>
      cases pbs with
      | nil => cases k <;> exact false_elim hval
      | cons pb pbs' =>
        obtain ⟨hwf1, hwf2⟩ := FlatWf.cons hwf
        cases k with
        | true =>
          rcases Js' with ⟨_, js'⟩
          obtain ⟨hval1, hval2⟩ := band_true hval
          exact ⟨fun xs m' hb =>
            hClosed'.1 xs m' (rewriteExprFlat_wp Γ₀ Q X pb b
              (hV.pushTup_fresh xs) (hL.push_Vout hV.2.1 xs) hval1 hwf1 m' hb),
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
      ⟨.nil, rfl, .nil, LabelTrieOk.empty _⟩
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
  · have hsw := simplifyGroupWithPlanFlat_spec plan (reifyFunc f)
      (PassFlatKit.reifyFunc_wfCheck hf) xs m Q X (Func.renorm_spec hf h)
    dsimp only [simplifyGroupWithPlanFlat] at hsw; rwa [hval] at hsw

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
  dsimp only [Func.simplifyGroupPlan]; rw [reifyFunc_denoteFunc_eq tf hwf]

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

public section

namespace LeanQbe.T.OptFlatSimplifyGroup

export LeanQbe.T.SgpImpl
  (simplifyGroupWithPlanFlat_wfCheck simplifyGroupPlanFlat_wfCheck
   simplifyGroupWithPlanFlat_callsOkTF simplifyGroupPlanFlat_callsOkTF simplifyGroupPlanFlat_callsOk
   simplifyGroupWithPlanFlat_spec simplifyGroupPlanFlat_spec
   denoteFunc_simplifyGroupWithPlanFlat simplifyGroupWithPlanFlat_eq
   denoteFunc_simplifyGroupPlanFlat simplifyGroupPlanFlat_eq
   simplifyGroupPlanFlatFn_wfCheck simplifyGroupPlanFlatFn_toFn)

end LeanQbe.T.OptFlatSimplifyGroup

end
