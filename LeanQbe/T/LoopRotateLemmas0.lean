module

public import LeanQbe.T.LoopRotate
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.OptUtilLemmas

/-!
# Core `TFlat` Value, Mask, and Liveness Invariants for `LoopRotate`

Provides shared `TFlat` value/liveness invariants (`LevelsWf`, `LevelsAt`, `VEnvWf`, `VEnvOk`,
`NoneDeadFlat`, `ArgInTrie`, `ArgsInTrie`, `HdrVals`, `hdrSelect`, `hdrPushTys`, `hdrPushVals`,
and `denoteArg_flatOpt_resolve` / `denoteArgs_flatOpt_resolve`) shared across
`LoopRotateLemmas1` (`callsOkTF` / `wfCheck`) and `LoopRotateLemmas` (WP refinement).
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace RotImpl

open LoopRotate
open OptFlatPlanKit
open PassFlatKit (listGet?_self_none ctxTypes_len_eq ctxTypes_pushTup)

/-! ## 1. Context, Tuple, Mask, and `asSingleJoinGroup` Helpers -/

public theorem tysDecEq_self_isTrue (dts : List Ty) : tysDecEq dts dts = isTrue rfl := by
  cases h : tysDecEq dts dts with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne

public theorem tyDecEq_self_isTrue (t : Ty) : tyDecEq t t = isTrue rfl := by
  cases h : tyDecEq t t with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne

public theorem listTyDecEq_self_isTrue (ts : List Ty) : listTyDecEq ts ts = isTrue rfl := by
  cases h : listTyDecEq ts ts with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne

public theorem length_pushTypes {α : Type} (ts acc : List α) :
    (pushTypes ts acc).length = acc.length + ts.length := by
  rw [PassFlatKit.pushTypes_length, Nat.add_comm]

public theorem wf_cons {rs : List Ty} {ts : List Ty} {sig' : List (List Ty)}
    {b : TFlat rs} {bs : TBlocks rs sig'} {Γ : List Ty} {Δ : List (List Ty)}
    (h : (TBlocks.cons (ts := ts) b bs).wfCheck Γ Δ = true) :
    b.wfCheck (pushTypes ts Γ) Δ = true ∧ bs.wfCheck Γ Δ = true :=
  (Bool.and_eq_true _ _).mp h

private theorem none_ne_some {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) : P :=
  nomatch h

public theorem asSingleJoinGroup_some {rs : List Ty} {b joinBody hdrBody : TFlat rs}
    {tsJoin : List Ty} (h : asSingleJoinGroup b = some (tsJoin, joinBody, hdrBody)) :
    b = .group (sig := [tsJoin]) (.cons joinBody .nil) hdrBody := by
  revert h
  cases b with
  | group bs k =>
    rename_i sig
    rcases sig with _ | ⟨tj, _ | _⟩
    · exact none_ne_some
    · cases bs with
      | cons jb bs' =>
        cases bs'; intro h; rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩; rfl
    · exact none_ne_some
  | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ _ _
  | callTable _ _ _ _ _ | callInd _ _ _ _ | jnz _ _ _ | jump _ _ | ret _ | exit _ _
  | hlt | stackalloc _ _ _ _ _ => exact none_ne_some

public abbrev VExtends (Γ₀ Γ₁ : List Ty) : Prop := PassFlatKit.LvlExtends Γ₀ Γ₁
public abbrev VExtendsVal {V : Ty → Type} (vs₀ vs₁ : List ((t : Ty) × V t)) : Prop :=
  PassFlatKit.LvlExtends vs₀ vs₁
public abbrev LExtends (Δ₀ Δ₁ : List (List Ty)) : Prop := PassFlatKit.LvlExtends Δ₀ Δ₁
public abbrev LExtendsCont {L : List Ty → Type} (ls₀ ls₁ : List ((ts : List Ty) × L ts)) : Prop :=
  PassFlatKit.LvlExtends ls₀ ls₁

private theorem eq_mpr_of_heq {α β : Sort _} (h : α = β) (x : β) (y : α) (hx : HEq x y) :
    Eq.mpr h x = y := by cases h; exact eq_of_heq hx

private theorem nat_add_succ_comm (a b : Nat) : a + (b + 1) = (a + 1) + b := by
  rw [Nat.add_assoc, Nat.add_comm 1 b]

public theorem vals_tupAppend {as bs : List Ty} (x : Tup (Arg Val) as) (y : Tup (Arg Val) bs) :
    vals (LoopRotate.tupAppend x y) = LoopRotate.tupAppend (vals x) (vals y) := by
  induction as with
  | nil => rfl
  | cons _ _ ih => rcases x with ⟨a, x⟩; exact Prod.ext rfl (ih x)

private theorem tupSplit_tupAppend {f : Ty → Type} {as bs : List Ty} (xs : Tup f as)
    (ys : Tup f bs) : LoopRotate.tupSplit as (LoopRotate.tupAppend xs ys) = (xs, ys) := by
  induction as with
  | nil => rfl
  | cons _ _ ih =>
    rcases xs with ⟨x, xs⟩
    dsimp only [LoopRotate.tupAppend, LoopRotate.tupSplit]; rw [ih xs]

public theorem idxArgs_tupAppend (n : Nat) {as bs : List Ty} (x : Tup (Arg K) as)
    (y : Tup (Arg K) bs) :
    idxArgs n (LoopRotate.tupAppend x y) = LoopRotate.tupAppend (idxArgs n x) (idxArgs n y) := by
  induction as with
  | nil => rfl
  | cons _ _ ih => rcases x with ⟨a, x⟩; exact Prod.ext rfl (ih x)

public theorem checkArgs_tupAppend (Γ : List Ty) {as bs : List Ty} (x : Tup (Arg K) as)
    (y : Tup (Arg K) bs) :
    checkArgs Γ (LoopRotate.tupAppend x y) = (checkArgs Γ x && checkArgs Γ y) := by
  induction as with
  | nil => exact (Bool.true_and _).symm
  | cons _ _ ih =>
    rcases x with ⟨a, x⟩
    change (checkArg Γ _ a && checkArgs Γ (LoopRotate.tupAppend x y)) =
      ((checkArg Γ _ a && checkArgs Γ x) && checkArgs Γ y)
    rw [ih x, Bool.and_assoc]

private theorem denoteArgs_cons {V : Ty → Type} (vs : List ((t : Ty) × V t)) {t : Ty}
    {ts : List Ty} {a : Arg K t} {as : Tup (Arg K) ts} {a' : Arg V t} {as' : Tup (Arg V) ts}
    (ha : denoteArg vs a = some a') (has : denoteArgs vs as = some as') :
    denoteArgs (ts := t :: ts) vs (a, as) = some (a', as') := by
  dsimp only [denoteArgs]; rw [ha, has]

private theorem denoteArgs_cons_inv {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t : Ty}
    {ts : List Ty} {a : Arg K t} {as : Tup (Arg K) ts} {a' : Arg V t} {as' : Tup (Arg V) ts}
    (h : denoteArgs (ts := t :: ts) vs (a, as) = some (a', as')) :
    denoteArg vs a = some a' ∧ denoteArgs vs as = some as' := by
  dsimp only [denoteArgs] at h; revert h
  cases denoteArg vs a with
  | none => exact none_ne_some
  | some x =>
    cases denoteArgs vs as with
    | none => exact none_ne_some
    | some xs => intro h; cases h; exact ⟨rfl, rfl⟩

public theorem denoteArgs_tupAppend {V : Ty → Type} (vs : List ((t : Ty) × V t))
    {as bs : List Ty} {x : Tup (Arg K) as} {y : Tup (Arg K) bs}
    {x' : Tup (Arg V) as} {y' : Tup (Arg V) bs}
    (hx : denoteArgs vs x = some x') (hy : denoteArgs vs y = some y') :
    denoteArgs vs (LoopRotate.tupAppend x y) = some (LoopRotate.tupAppend x' y') := by
  induction as with
  | nil => exact hy
  | cons _ _ ih =>
    rcases x with ⟨a, x⟩; rcases x' with ⟨a', x'⟩
    obtain ⟨hda, hdx⟩ := denoteArgs_cons_inv hx
    exact denoteArgs_cons vs hda (ih hdx)

private theorem tupSelectArgs_nil_mask {V : Ty → Type} {t : Ty} {ts : List Ty}
    (a : Arg V t) (as : Tup (Arg V) ts) :
    tupSelectArgs (t :: ts) [] (a, as) = (a, tupSelectArgs ts [] as) :=
  (dite_eq_left (c := [].headD true = true) rfl).trans (eq_mpr_of_heq _ _ _ .rfl)

private theorem tupSelectArgs_true {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    (a : Arg V t) (as : Tup (Arg V) ts) :
    tupSelectArgs (t :: ts) (true :: bs) (a, as) = (a, tupSelectArgs ts bs as) :=
  (dite_eq_left (c := (true :: bs).headD true = true) rfl).trans (eq_mpr_of_heq _ _ _ .rfl)

private theorem tupSelectArgs_false {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    (a : Arg V t) (as : Tup (Arg V) ts) :
    tupSelectArgs (t :: ts) (false :: bs) (a, as) = tupSelectArgs ts bs as :=
  (dite_eq_right (c := (false :: bs).headD true = true) Bool.false_ne_true).trans
    (eq_mpr_of_heq _ _ _ .rfl)

/-- Semantic counterpart of `tupSelectArgs` on `Val` tuples. -/
public noncomputable def tupSelectVals : (ts : List Ty) → (bs : List Bool) →
    Tup Val ts → Tup Val (filterTys ts bs) :=
  List.rec (fun _ _ => ()) fun t ts ih bs xs =>
    List.casesOn (motive := fun l => Tup Val (filterTys (t :: ts) l)) bs
      (xs.1, ih [] xs.2)
      fun b bs => Bool.casesOn (motive := fun c => Tup Val (filterTys (t :: ts) (c :: bs))) b
        (ih bs xs.2) (xs.1, ih bs xs.2)

private theorem tupSelectVals_nil_mask {t : Ty} {ts : List Ty} (v : Val t) (vs : Tup Val ts) :
    tupSelectVals (t :: ts) [] (v, vs) = (v, tupSelectVals ts [] vs) := rfl

private theorem tupSelectVals_true {t : Ty} {ts : List Ty} {bs : List Bool}
    (v : Val t) (vs : Tup Val ts) :
    tupSelectVals (t :: ts) (true :: bs) (v, vs) = (v, tupSelectVals ts bs vs) := rfl

private theorem tupSelectVals_false {t : Ty} {ts : List Ty} {bs : List Bool}
    (v : Val t) (vs : Tup Val ts) :
    tupSelectVals (t :: ts) (false :: bs) (v, vs) = tupSelectVals ts bs vs := rfl

private theorem tupWiden_pair_cast {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    {α : Type} (h : α = (V t × Tup V (filterTys ts bs)))
    (x : α) (y : V t) (ys : Tup V (filterTys ts bs)) (hx : HEq x (y, ys)) :
    (some (Arg.var (Eq.mp h x).1), tupWiden ts bs (Eq.mp h x).2) =
      (some (Arg.var y), tupWiden ts bs ys) := by
  have hxy : Eq.mp h x = (y, ys) := eq_of_heq ((cast_heq h x).trans hx); rw [hxy]

private theorem tupWiden_tail_cast {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    {α : Type} (h : α = Tup V (filterTys ts bs))
    (x : α) (ys : Tup V (filterTys ts bs)) (hx : HEq x ys) :
    ((none : OptArg V t), tupWiden ts bs (Eq.mp h x)) = (none, tupWiden ts bs ys) := by
  have hxy : Eq.mp h x = ys := eq_of_heq ((cast_heq h x).trans hx); rw [hxy]

private theorem tupWiden_nil_eq {V : Ty → Type} {t : Ty} {ts : List Ty}
    (xs : Tup V (filterTys (t :: ts) [])) (y : V t) (ys : Tup V (filterTys ts []))
    (h : xs = (y, ys)) : tupWiden (t :: ts) [] xs = (some (.var y), tupWiden ts [] ys) := by
  subst h
  exact (dite_eq_left (c := [].headD true = true) rfl).trans (tupWiden_pair_cast _ _ y ys .rfl)

private theorem tupWiden_true_eq {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    (xs : Tup V (filterTys (t :: ts) (true :: bs))) (y : V t) (ys : Tup V (filterTys ts bs))
    (h : xs = (y, ys)) :
    tupWiden (t :: ts) (true :: bs) xs = (some (.var y), tupWiden ts bs ys) := by
  subst h
  exact (dite_eq_left (c := (true :: bs).headD true = true) rfl).trans
    (tupWiden_pair_cast _ _ y ys .rfl)

private theorem tupWiden_false_eq {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    (xs : Tup V (filterTys (t :: ts) (false :: bs))) (ys : Tup V (filterTys ts bs))
    (h : xs = ys) :
    tupWiden (t :: ts) (false :: bs) xs = (none, tupWiden ts bs ys) := by
  subst h
  exact (dite_eq_right (c := (false :: bs).headD true = true) Bool.false_ne_true).trans
    (tupWiden_tail_cast _ _ _ .rfl)

public theorem vals_tupSelectArgs {ts : List Ty} (bs : List Bool) (args : Tup (Arg Val) ts) :
    vals (tupSelectArgs ts bs args) = tupSelectVals ts bs (vals args) := by
  induction ts generalizing bs with
  | nil => rfl
  | cons _ _ ih =>
    rcases args with ⟨a, args⟩
    rcases bs with _ | ⟨_ | _, bs⟩
    · rw [tupSelectArgs_nil_mask, tupSelectVals_nil_mask]; exact Prod.ext rfl (ih [] args)
    · rw [tupSelectArgs_false, tupSelectVals_false]; exact ih bs args
    · rw [tupSelectArgs_true, tupSelectVals_true]; exact Prod.ext rfl (ih bs args)

public theorem checkArgs_tupSelectArgs {Γ : List Ty} {n : Nat}
    (ts : List Ty) (bs : List Bool) {args : Tup (Arg K) ts}
    (hc : checkArgs Γ (idxArgs n args) = true) :
    checkArgs Γ (idxArgs n (tupSelectArgs ts bs args)) = true := by
  induction ts generalizing bs with
  | nil => rfl
  | cons _ _ ih =>
    rcases args with ⟨a, as⟩
    obtain ⟨hca, hcas⟩ := (Bool.and_eq_true _ _).mp hc
    rcases bs with _ | ⟨_ | _, bs⟩
    · rw [tupSelectArgs_nil_mask]
      exact (Bool.and_eq_true _ _).mpr ⟨hca, ih [] hcas⟩
    · rw [tupSelectArgs_false]; exact ih bs hcas
    · rw [tupSelectArgs_true]
      exact (Bool.and_eq_true _ _).mpr ⟨hca, ih bs hcas⟩

public theorem denoteArgs_tupSelectArgs {vs : List ((t : Ty) × Val t)} {n : Nat}
    (ts : List Ty) (bs : List Bool) {args : Tup (Arg K) ts} {args' : Tup (Arg Val) ts}
    (hd : denoteArgs vs (idxArgs n args) = some args') :
    denoteArgs vs (idxArgs n (tupSelectArgs ts bs args)) = some (tupSelectArgs ts bs args') := by
  induction ts generalizing bs with
  | nil => rfl
  | cons _ _ ih =>
    rcases args with ⟨a, as⟩; rcases args' with ⟨a', as'⟩
    obtain ⟨hda, hdas⟩ := denoteArgs_cons_inv hd
    rcases bs with _ | ⟨_ | _, bs⟩
    · rw [tupSelectArgs_nil_mask, tupSelectArgs_nil_mask]
      exact denoteArgs_cons vs hda (ih [] hdas)
    · rw [tupSelectArgs_false, tupSelectArgs_false]; exact ih bs hdas
    · rw [tupSelectArgs_true, tupSelectArgs_true]
      exact denoteArgs_cons vs hda (ih bs hdas)

/-- Values bound by each step of a loop header `hdr`. -/
@[expose] public noncomputable def HdrVals : HdrPlan → Type :=
  List.rec PUnit fun st _ ih => Tup Val st.tys × ih

/-- Masked tuple of values collected across `hdr` plus trailing `tl`. -/
@[expose] public noncomputable def hdrSelect {tail : List Ty} :
    (hdr : HdrPlan) → (ms : List (List Bool)) → HdrVals hdr → Tup Val tail →
    Tup Val (stepMasksSig hdr ms tail) :=
  List.rec (fun _ _ tl => tl) fun st _ ih ms hv tl =>
    LoopRotate.tupAppend (tupSelectVals st.tys (ms.headD []) hv.1) (ih ms.tail hv.2 tl)

public theorem splitTail_hdrSelect {tail : List Ty}
    (hdr : HdrPlan) (ms : List (List Bool)) (hv : HdrVals hdr) (tl : Tup Val tail) :
    splitTail hdr ms (hdrSelect hdr ms hv tl) = tl := by
  induction hdr generalizing ms with
  | nil => rfl
  | cons _ _ ih =>
    rcases hv with ⟨v, rest⟩
    dsimp only [hdrSelect, splitTail]; rw [tupSplit_tupAppend]; exact ih ms.tail rest

/-- Source typing context extended by executing header steps `hdr`. -/
@[expose] public noncomputable def hdrPushTys : HdrPlan → List Ty → List Ty :=
  List.rec (fun Γ => Γ) fun st _ ih Γ =>
    HdrStep.casesOn st (fun dts => ih (pushTypes dts Γ)) (fun t => ih (t :: Γ)) (fun _ => ih Γ)

/-- Source value list extended by header step results `hv : HdrVals hdr`. -/
@[expose] public noncomputable def hdrPushVals : (hdr : HdrPlan) → HdrVals hdr →
    List ((t : Ty) × Val t) → List ((t : Ty) × Val t) :=
  List.rec (fun _ vs => vs) fun st _ ih =>
    HdrStep.casesOn (motive := fun s => Tup Val s.tys × _ → _ → _) st
      (fun _ hv vs => ih hv.2 (pushTup hv.1 vs))
      (fun t hv vs => ih hv.2 (⟨t, hv.1.1⟩ :: vs))
      (fun _ hv vs => ih hv.2 vs)

/-! ## 2. Extension, `LevelsWf`/`LevelsAt`, `VEnvWf`, `VEnvOk`, and `NoneDeadFlat` -/

private theorem checkArg_idxArg_ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc)
    {t : Ty} {w : Arg K t} :
    checkArg Γ' t (idxArg Γ'.length w) = true →
    checkArg Γc t (idxArg Γc.length w) = true :=
  hExt.checkArg_idxArg

public theorem checkArgs_idxArgs_ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc) :
    {ts : List Ty} → {ws : Tup (Arg K) ts} →
    checkArgs Γ' (idxArgs Γ'.length ws) = true →
    checkArgs Γc (idxArgs Γc.length ws) = true :=
  hExt.checkArgs_idxArgs

private theorem denoteArg_idxArg_ext {vs' vsc : List ((t : Ty) × Val t)}
    (hExt : VExtendsVal vs' vsc) {t : Ty} {w : Arg K t} :
    (denoteArg vs' (idxArg vs'.length w)).isSome = true →
    denoteArg vsc (idxArg vsc.length w) = denoteArg vs' (idxArg vs'.length w) :=
  hExt.denoteArg_idxArg_isSome

public theorem denoteArgs_idxArgs_ext {vs' vsc : List ((t : Ty) × Val t)}
    (hExt : VExtendsVal vs' vsc) :
    {ts : List Ty} → {ws : Tup (Arg K) ts} → {ws' : Tup (Arg Val) ts} →
    denoteArgs vs' (idxArgs vs'.length ws) = some ws' →
    denoteArgs vsc (idxArgs vsc.length ws) = some ws' :=
  hExt.denoteArgs_idxArgs

/-- Well-scopedness of a tuple of output variable levels in `Γ'`. -/
public abbrev LevelsWf (Γ' : List Ty) {ts : List Ty} (ks : Tup K ts) : Prop :=
  PassFlatKit.OutLvlOk Γ' ks

public theorem LevelsWf.ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc) :
    {ts : List Ty} → {ks : Tup K ts} → LevelsWf Γ' ks → LevelsWf Γc ks :=
  PassFlatKit.OutLvlOk.ext hExt

public theorem LevelsWf.of_pushTypes (ts Γ : List Ty) :
    LevelsWf (pushTypes ts Γ) (Tup.levels ts Γ.length) :=
  PassFlatKit.OutLvlOk.of_pushTypes ts Γ

public theorem LevelsWf.split {Γ' : List Ty} (as : List Ty) {bs : List Ty}
    {ks : Tup K (as ++ bs)} (h : LevelsWf Γ' ks) :
    LevelsWf Γ' (LoopRotate.tupSplit as ks).1 ∧ LevelsWf Γ' (LoopRotate.tupSplit as ks).2 := by
  induction as with
  | nil => exact ⟨trivial, h⟩
  | cons _ _ ih =>
    rcases ks with ⟨_, ks⟩; rcases h with ⟨h1, h2⟩
    obtain ⟨hl, hr⟩ := ih h2; exact ⟨⟨h1, hl⟩, hr⟩

public theorem LevelsWf.splitTail {Γ' : List Ty} {tail : List Ty}
    (hdr : HdrPlan) (ms : List (List Bool)) {ks : Tup K (stepMasksSig hdr ms tail)}
    (h : LevelsWf Γ' ks) : LevelsWf Γ' (LoopRotate.splitTail hdr ms ks) := by
  induction hdr generalizing ms with
  | nil => exact h
  | cons _ _ ih => exact ih ms.tail (LevelsWf.split _ h).2

public theorem LevelsWf.toArgTup_checkArgs {Γ' : List Ty} : {ts : List Ty} → {ks : Tup K ts} →
    LevelsWf Γ' ks → checkArgs Γ' (idxArgs Γ'.length (toArgTup ks)) = true :=
  PassFlatKit.OutLvlOk.toArgTup_checkArgs

/-- Runtime value agreement of output variable levels `ks` in `(Γ', vs')` with `xs`. -/
public def LevelsAt (Γ' : List Ty) (vs' : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup K ts → Tup Val ts → Prop :=
  fun {ts} => List.rec (fun _ _ => True)
    (fun t _ ih ks xs =>
      checkArg Γ' t (idxArg Γ'.length (.var ks.1)) = true ∧
      (denoteArg vs' (idxArg Γ'.length (.var ks.1))).map Arg.val = some xs.1 ∧
      ih ks.2 xs.2) ts

public theorem LevelsAt.wf {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {ts : List Ty} {ks : Tup K ts} {xs : Tup Val ts} (h : LevelsAt Γ' vs' ks xs) :
    LevelsWf Γ' ks := by
  induction ts with
  | nil => trivial
  | cons _ _ ih =>
    rcases ks with ⟨_, ks⟩; rcases xs with ⟨_, xs⟩; rcases h with ⟨h1, _, h3⟩
    exact ⟨h1, ih h3⟩

public theorem LevelsAt.ext {Γ' Γc : List Ty} {vs' vsc : List ((t : Ty) × Val t)}
    (hΓ' : CtxTypes Γ' vs') (hΓc : CtxTypes Γc vsc)
    (hExt : VExtends Γ' Γc) (hVExt : VExtendsVal vs' vsc)
    {ts : List Ty} {ks : Tup K ts} {xs : Tup Val ts} (h : LevelsAt Γ' vs' ks xs) :
    LevelsAt Γc vsc ks xs := by
  have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hΓ'
  have hlenc : Γc.length = vsc.length := ctxTypes_len_eq hΓc
  induction ts with
  | nil => trivial
  | cons _ _ ih =>
    rcases ks with ⟨_, ks⟩; rcases xs with ⟨_, xs⟩; rcases h with ⟨hc, hd, hr⟩
    have hs := denoteArg_isSome_of_checkArg hΓ' hc
    refine ⟨checkArg_idxArg_ext hExt hc, ?_, ih hr⟩
    rw [hlenc, denoteArg_idxArg_ext hVExt (hlen' ▸ hs), ← hlen']; exact hd

public theorem LevelsAt.of_pushTup {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hΓ : CtxTypes Γ vs) {ts : List Ty} (xs : Tup Val ts) :
    LevelsAt (pushTypes ts Γ) (pushTup xs vs) (Tup.levels ts Γ.length) xs := by
  induction ts generalizing Γ vs with
  | nil => trivial
  | cons t ts ih =>
    rcases xs with ⟨x, xs⟩
    dsimp only [Tup.levels, pushTypes, pushTup, LevelsAt]
    have hgt : Γ.length < Γ.length + 1 := Nat.lt_succ_self _
    have hc1 : checkArg (t :: Γ) t (idxArg (t :: Γ).length (.var Γ.length)) = true :=
      PassFlatKit.OutArgOk.fresh_self Γ t
    have hd1 : (denoteArg (⟨t, x⟩ :: vs) (idxArg (t :: Γ).length (.var Γ.length))).map Arg.val =
        some x := by
      dsimp only [List.length_cons, idxArg]
      rw [ite_eq_left hgt, Nat.add_sub_cancel, Nat.sub_self]
      dsimp only [denoteArg, lookupV, listGet?]; rw [PassFlatKit.castTy_self]; rfl
    have hΓ1 : CtxTypes (t :: Γ) (⟨t, x⟩ :: vs) := .cons hΓ
    have hΓ2 : CtxTypes (pushTypes ts (t :: Γ)) (pushTup xs (⟨t, x⟩ :: vs)) :=
      ctxTypes_pushTup hΓ1 xs
    have hlen1 : (t :: Γ).length = (⟨t, x⟩ :: vs).length := ctxTypes_len_eq hΓ1
    have hlen2 : (pushTypes ts (t :: Γ)).length = (pushTup xs (⟨t, x⟩ :: vs)).length :=
      ctxTypes_len_eq hΓ2
    have hs1 := denoteArg_isSome_of_checkArg hΓ1 hc1
    refine ⟨checkArg_idxArg_ext (PassFlatKit.LvlExtends.pushTypes_right ts (t :: Γ)) hc1, ?_,
      ih hΓ1 xs⟩
    rw [hlen2, denoteArg_idxArg_ext (PassFlatKit.LvlExtends.pushTup_right xs (⟨t, x⟩ :: vs))
      (hlen1 ▸ hs1), ← hlen1]
    exact hd1

public theorem LevelsAt.split {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    (as : List Ty) {bs : List Ty}
    {ks : Tup K (as ++ bs)} {xs : Tup Val as} {ys : Tup Val bs}
    (h : LevelsAt Γ' vs' ks (LoopRotate.tupAppend xs ys)) :
    LevelsAt Γ' vs' (LoopRotate.tupSplit as ks).1 xs ∧
      LevelsAt Γ' vs' (LoopRotate.tupSplit as ks).2 ys := by
  induction as with
  | nil => exact ⟨trivial, h⟩
  | cons _ _ ih =>
    rcases ks with ⟨_, ks⟩; rcases xs with ⟨_, xs⟩; rcases h with ⟨h1, h2, h3⟩
    obtain ⟨hl, hr⟩ := ih h3; exact ⟨⟨h1, h2, hl⟩, hr⟩

public theorem LevelsAt.splitTail {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)} {tail : List Ty}
    (hdr : HdrPlan) (ms : List (List Bool))
    {ks : Tup K (stepMasksSig hdr ms tail)} {hv : HdrVals hdr} {tl : Tup Val tail}
    (h : LevelsAt Γ' vs' ks (hdrSelect hdr ms hv tl)) :
    LevelsAt Γ' vs' (LoopRotate.splitTail hdr ms ks) tl := by
  induction hdr generalizing ms with
  | nil => exact h
  | cons _ _ ih => rcases hv with ⟨_, _⟩; exact ih ms.tail (LevelsAt.split _ h).2

public theorem LevelsAt.toArgTup_denoteArgs {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {ts : List Ty} {ks : Tup K ts} {xs : Tup Val ts} (h : LevelsAt Γ' vs' ks xs) :
    ∃ a' : Tup (Arg Val) ts, denoteArgs vs' (idxArgs Γ'.length (toArgTup ks)) = some a' ∧
      vals a' = xs := by
  induction ts with
  | nil => exact ⟨(), rfl, rfl⟩
  | cons _ _ ih =>
    rcases ks with ⟨k, ks⟩; rcases xs with ⟨v, vs⟩; rcases h with ⟨_, hd, hr⟩
    obtain ⟨ar, hdar, hvr⟩ := ih hr
    rcases Option.map_eq_some_iff.mp hd with ⟨av, hda, hv⟩
    exact ⟨(av, ar), denoteArgs_cons vs' hda hdar, Prod.ext hv hvr⟩

/-- `VEnvWf` for `OptArg K` environments (`none` becomes `.imm default`, always `checkArg`). -/
@[expose] public def VEnvWf (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × OptArg K t)) : Prop :=
  Γ.length = inVD ∧ Γ'.length = outVD ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ ow : OptArg K t, inVE.find? (inVD - 1 - idx) = some ⟨t, ow⟩ ∧
      ∀ w : Arg K t, ow = some w → checkArg Γ' t (idxArg outVD w) = true

private theorem VEnvWf.cons {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    {t : Ty} (ow : OptArg K t)
    (how : ∀ w : Arg K t, ow = some w → checkArg Γ' t (idxArg outVD w) = true) :
    VEnvWf (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, ow⟩) :=
  let hc := PassFlatKit.InETypeOk.cons
    (P := fun t (ow : OptArg K t) => ∀ w, ow = some w → checkArg Γ' t (idxArg outVD w) = true)
    ⟨hV.1, hV.2.2⟩ ow how
  ⟨hc.1, hV.2.1, hc.2⟩

public theorem VEnvWf.extend_out {Γ Γ' Γc : List Ty} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hV : VEnvWf Γ Γ' inVD Γ'.length inVE)
    (hExt : VExtends Γ' Γc) : VEnvWf Γ Γc inVD Γc.length inVE :=
  let hm := PassFlatKit.InETypeOk.mono
    (P₁ := fun t (ow : OptArg K t) =>
      ∀ w, ow = some w → checkArg Γ' t (idxArg Γ'.length w) = true)
    (P₂ := fun t (ow : OptArg K t) =>
      ∀ w, ow = some w → checkArg Γc t (idxArg Γc.length w) = true)
    (fun how w hw => hExt.checkArg_idxArg (how w hw)) ⟨hV.1, hV.2.2⟩
  ⟨hm.1, rfl, hm.2⟩

public theorem VEnvWf.push_someArgs {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {ts : List Ty} (args : Tup (Arg K) ts)
    (hV : VEnvWf Γ Γ' inVD outVD inVE) (hc : checkArgs Γ' (idxArgs outVD args) = true) :
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (someArgsToOpt args)) := by
  induction ts generalizing Γ inVD inVE with
  | nil => exact hV
  | cons _ ts ih =>
    rcases args with ⟨a, args⟩
    obtain ⟨hca, hcas⟩ := (Bool.and_eq_true _ _).mp hc
    rw [List.length_cons, nat_add_succ_comm]
    exact ih args (hV.cons (some a) (fun _ h => Option.some.inj h ▸ hca)) hcas

public theorem VEnvWf.push_someVars {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {ts : List Ty} (ks : Tup K ts) (hV : VEnvWf Γ Γ' inVD outVD inVE) (hl : LevelsWf Γ' ks) :
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (someVarsToOpt ks)) := by
  induction ts generalizing Γ inVD inVE with
  | nil => exact hV
  | cons _ ts ih =>
    rcases ks with ⟨k, ks⟩; rcases hl with ⟨hk, hks⟩
    rw [List.length_cons, nat_add_succ_comm]
    exact ih ks (hV.cons (some (.var k)) (fun _ h => Option.some.inj h ▸ hV.2.1 ▸ hk)) hks

public theorem VEnvWf.push_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (ts : List Ty) (hV : VEnvWf Γ Γ' inVD outVD inVE) :
    VEnvWf (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels ts outVD))) := by
  have hV0 : VEnvWf Γ Γ' inVD Γ'.length inVE := hV.2.1 ▸ hV
  have hV1 : VEnvWf Γ (pushTypes ts Γ') inVD (outVD + ts.length) inVE := by
    have h := hV0.extend_out (PassFlatKit.LvlExtends.pushTypes_right ts Γ')
    rwa [length_pushTypes, hV.2.1] at h
  exact hV1.push_someVars (Tup.levels ts outVD) (hV.2.1 ▸ LevelsWf.of_pushTypes ts Γ')

public theorem VEnvWf.push_widen {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    (ts : List Ty) (bs : List Bool) (ks : Tup K (filterTys ts bs))
    (hV : VEnvWf Γ Γ' inVD outVD inVE) (hl : LevelsWf Γ' ks) :
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (tupWiden ts bs ks)) := by
  induction ts generalizing Γ inVD inVE bs with
  | nil => exact hV
  | cons t ts ih =>
    rw [List.length_cons, nat_add_succ_comm]
    rcases bs with _ | ⟨_ | _, bs⟩
    · rcases ks with ⟨k, ks⟩; rcases hl with ⟨hk, hks⟩
      rw [tupWiden_nil_eq (k, ks) k ks rfl]
      exact ih [] ks (hV.cons (some (.var k)) (fun _ h => Option.some.inj h ▸ hV.2.1 ▸ hk)) hks
    · rw [tupWiden_false_eq ks ks rfl]
      exact ih bs ks (hV.cons (t := t) none (fun _ h => by cases h)) hl
    · rcases ks with ⟨k, ks⟩; rcases hl with ⟨hk, hks⟩
      rw [tupWiden_true_eq (k, ks) k ks rfl]
      exact ih bs ks (hV.cons (some (.var k)) (fun _ h => Option.some.inj h ▸ hV.2.1 ▸ hk)) hks

public theorem VEnvWf.init (as : List Ty) :
    VEnvWf (pushTypes as []) (pushTypes as []) as.length as.length
      (insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))) := by
  have h0 : VEnvWf [] [] 0 0 .empty := ⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  have h1 := h0.push_fresh as
  rwa [Nat.zero_add] at h1

public theorem checkArg_flatOpt_resolve {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    checkArg Γ' t (idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))) = true := by
  cases a with
  | imm _ => rfl
  | var idx =>
    have hget := checkArg_eq_true_iff.mp hc
    obtain ⟨ow, hf, how⟩ := hV.2.2 t idx (PassFlatKit.listGet?_lt_length hget) hget
    dsimp only [resolveEnvArg, lookupEnv]; rw [hf]; dsimp only
    rw [PassFlatKit.castTy_self]
    cases ow with
    | none => rfl
    | some w => exact how w rfl

public theorem checkArgs_flatOpt_resolve {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    {ts : List Ty} {args : Tup (Arg K) ts} (hc : checkArgs Γ args = true) :
    checkArgs Γ' (idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))) = true := by
  induction ts with
  | nil => rfl
  | cons _ _ ih =>
    rcases args with ⟨a, as⟩
    obtain ⟨hca, hcas⟩ := (Bool.and_eq_true _ _).mp hc
    exact (Bool.and_eq_true _ _).mpr ⟨checkArg_flatOpt_resolve hV hca, ih hcas⟩

public theorem checkArgs_optVarsToArgs_tupWiden {Γ' : List Ty}
    (ts : List Ty) (bs : List Bool) (ks : Tup K (filterTys ts bs)) (hl : LevelsWf Γ' ks) :
    checkArgs Γ' (idxArgs Γ'.length (optVarsToArgs (tupWiden ts bs ks))) = true := by
  induction ts generalizing bs with
  | nil => rfl
  | cons _ _ ih =>
    rcases bs with _ | ⟨_ | _, bs⟩
    · rcases ks with ⟨k, ks⟩; rcases hl with ⟨hk, hks⟩
      rw [tupWiden_nil_eq (k, ks) k ks rfl]; exact (Bool.and_eq_true _ _).mpr ⟨hk, ih [] ks hks⟩
    · rw [tupWiden_false_eq ks ks rfl]; exact ih bs ks hl
    · rcases ks with ⟨k, ks⟩; rcases hl with ⟨hk, hks⟩
      rw [tupWiden_true_eq (k, ks) k ks rfl]; exact (Bool.and_eq_true _ _).mpr ⟨hk, ih bs ks hks⟩

/-- Semantic value agreement for `OptArg K` environments (`none` slots carry no claim). -/
@[expose] public def VEnvOk (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × OptArg K t)) (vs vs' : List ((t : Ty) × Val t)) : Prop :=
  Γ.length = inVD ∧ CtxTypes Γ vs ∧ Γ'.length = outVD ∧ CtxTypes Γ' vs' ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ ow : OptArg K t, inVE.find? (inVD - 1 - idx) = some ⟨t, ow⟩ ∧
      ∀ w : Arg K t, ow = some w →
        checkArg Γ' t (idxArg outVD w) = true ∧
        (denoteArg vs' (idxArg outVD w)).map Arg.val = lookupV vs t idx

public theorem VEnvOk.wf {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') : VEnvWf Γ Γ' inVD outVD inVE :=
  ⟨hV.1, hV.2.2.1, fun t idx hi hget =>
    (hV.2.2.2.2 t idx hi hget).elim fun ow h => ⟨ow, h.1, fun w hw => (h.2 w hw).1⟩⟩

private theorem sub_one_sub_lt {n i : Nat} (h : i < n) : n - 1 - i < n :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h) Nat.zero_lt_one)

private theorem VEnvOk.cons {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') {t : Ty} (ow : OptArg K t) (x : Val t)
    (how : ∀ w : Arg K t, ow = some w →
      checkArg Γ' t (idxArg outVD w) = true ∧
      (denoteArg vs' (idxArg outVD w)).map Arg.val = some x) :
    VEnvOk (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, ow⟩) (⟨t, x⟩ :: vs) vs' := by
  refine ⟨by rw [List.length_cons, hV.1], .cons hV.2.1, hV.2.2.1, hV.2.2.2.1,
    fun t' idx hi hget => ?_⟩
  cases idx with
  | zero =>
    cases Option.some.inj hget
    refine ⟨ow, ?_, fun w hw => ?_⟩
    · rw [Nat.add_sub_cancel, Nat.sub_zero, Trie.find?_insert_self]
    · obtain ⟨hc, hd⟩ := how w hw
      refine ⟨hc, ?_⟩
      dsimp only [lookupV, listGet?]; rw [PassFlatKit.castTy_self]; exact hd
  | succ i =>
    have hi' : i < Γ.length := Nat.lt_of_succ_lt_succ hi
    obtain ⟨ow', hf', how'⟩ := hV.2.2.2.2 t' i hi' hget
    have hne : inVD - 1 - i ≠ inVD := Nat.ne_of_lt (sub_one_sub_lt (hV.1 ▸ hi'))
    refine ⟨ow', ?_, how'⟩
    rw [Nat.add_sub_cancel, Nat.add_comm i 1, ← Nat.sub_sub, Trie.find?_insert_ne _ _ hne]
    exact hf'

public theorem VEnvOk.extend_out {Γ Γ' Γc : List Ty} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' vsc : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD Γ'.length inVE vs vs')
    (hΓc : CtxTypes Γc vsc) (hExt : VExtends Γ' Γc) (hVExt : VExtendsVal vs' vsc) :
    VEnvOk Γ Γc inVD Γc.length inVE vs vsc := by
  have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hV.2.2.2.1
  have hlenc : Γc.length = vsc.length := ctxTypes_len_eq hΓc
  refine ⟨hV.1, hV.2.1, rfl, hΓc, fun t idx hi hget => ?_⟩
  obtain ⟨ow, hf, how⟩ := hV.2.2.2.2 t idx hi hget
  refine ⟨ow, hf, fun w hw => ?_⟩
  obtain ⟨hc, hd⟩ := how w hw
  have hs := denoteArg_isSome_of_checkArg hV.2.2.2.1 hc
  refine ⟨checkArg_idxArg_ext hExt hc, ?_⟩
  rw [hlenc, denoteArg_idxArg_ext hVExt (hlen' ▸ hs), ← hlen']; exact hd

public theorem VEnvOk.push_someArgs {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ts : List Ty} (args : Tup (Arg K) ts) (args' : Tup (Arg Val) ts)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hc : checkArgs Γ' (idxArgs outVD args) = true)
    (hd : denoteArgs vs' (idxArgs outVD args) = some args') :
    VEnvOk (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (someArgsToOpt args)) (pushTup (vals args') vs) vs' := by
  induction ts generalizing Γ inVD inVE vs with
  | nil => exact hV
  | cons _ ts ih =>
    rcases args with ⟨a, args⟩; rcases args' with ⟨a', args'⟩
    obtain ⟨hca, hcas⟩ := (Bool.and_eq_true _ _).mp hc
    obtain ⟨hda, hdr⟩ := denoteArgs_cons_inv hd
    rw [List.length_cons, nat_add_succ_comm]
    have hV' := hV.cons (some a) a'.val fun _ h =>
      Option.some.inj h ▸ ⟨hca, congrArg (Option.map Arg.val) hda⟩
    exact ih args args' hV' hcas hdr

public theorem VEnvOk.push_someVars {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ts : List Ty} (ks : Tup K ts) (xs : Tup Val ts)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') (hl : LevelsAt Γ' vs' ks xs) :
    VEnvOk (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (someVarsToOpt ks)) (pushTup xs vs) vs' := by
  induction ts generalizing Γ inVD inVE vs with
  | nil => exact hV
  | cons _ ts ih =>
    rcases ks with ⟨k, ks⟩; rcases xs with ⟨x, xs⟩; rcases hl with ⟨hc, hd, hks⟩
    rw [List.length_cons, nat_add_succ_comm]
    have hV' := hV.cons (some (.var k)) x fun _ h =>
      Option.some.inj h ▸ ⟨hV.2.2.1 ▸ hc, hV.2.2.1 ▸ hd⟩
    exact ih ks xs hV' hks

public theorem VEnvOk.push_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ts : List Ty} (xs : Tup Val ts) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') :
    VEnvOk (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels ts outVD)))
      (pushTup xs vs) (pushTup xs vs') := by
  have hV0 : VEnvOk Γ Γ' inVD Γ'.length inVE vs vs' := hV.2.2.1 ▸ hV
  have hV1 : VEnvOk Γ (pushTypes ts Γ') inVD (outVD + ts.length) inVE vs (pushTup xs vs') := by
    have h := hV0.extend_out (ctxTypes_pushTup hV.2.2.2.1 xs)
      (PassFlatKit.LvlExtends.pushTypes_right ts Γ')
      (PassFlatKit.LvlExtends.pushTup_right xs vs')
    rwa [length_pushTypes, hV.2.2.1] at h
  exact hV1.push_someVars (Tup.levels ts outVD) xs (hV.2.2.1 ▸ LevelsAt.of_pushTup hV.2.2.2.1 xs)

public theorem VEnvOk.push_widen {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (ts : List Ty) (bs : List Bool) (ks : Tup K (filterTys ts bs)) (xs : Tup Val ts)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hlat : LevelsAt Γ' vs' ks (tupSelectVals ts bs xs)) :
    VEnvOk (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (tupWiden ts bs ks)) (pushTup xs vs) vs' := by
  induction ts generalizing Γ inVD inVE vs bs with
  | nil => exact hV
  | cons t ts ih =>
    rcases xs with ⟨x, xs⟩
    rw [List.length_cons, nat_add_succ_comm]
    rcases bs with _ | ⟨_ | _, bs⟩
    · rcases ks with ⟨k, ks⟩
      rw [tupSelectVals_nil_mask] at hlat; rcases hlat with ⟨hc, hd, hks⟩
      rw [tupWiden_nil_eq (k, ks) k ks rfl]
      exact ih [] ks xs
        (hV.cons (some (.var k)) x fun _ h => Option.some.inj h ▸ ⟨hV.2.2.1 ▸ hc, hV.2.2.1 ▸ hd⟩)
        hks
    · rw [tupSelectVals_false] at hlat; rw [tupWiden_false_eq ks ks rfl]
      exact ih bs ks xs (hV.cons (t := t) none x fun _ h => by cases h) hlat
    · rcases ks with ⟨k, ks⟩
      rw [tupSelectVals_true] at hlat; rcases hlat with ⟨hc, hd, hks⟩
      rw [tupWiden_true_eq (k, ks) k ks rfl]
      exact ih bs ks xs
        (hV.cons (some (.var k)) x fun _ h => Option.some.inj h ▸ ⟨hV.2.2.1 ▸ hc, hV.2.2.1 ▸ hd⟩)
        hks

public theorem VEnvOk.init {as : List Ty} (xs : Tup Val as) :
    VEnvOk (pushTypes as []) (pushTypes as []) as.length as.length
      (insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0)))
      (pushTup xs []) (pushTup xs []) := by
  have h0 : VEnvOk [] [] 0 0 .empty [] [] :=
    ⟨rfl, .nil, rfl, .nil, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  have h1 := h0.push_fresh xs
  rwa [Nat.zero_add] at h1

private theorem tupSelect_sub_head_step {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {t : Ty} {ts : List Ty} (sub : List Bool) {k : K t} {x : Val t} {xs : Tup Val ts}
    {restArgs : Tup (Arg K) ts} {ar : Tup (Arg Val) (filterTys ts sub.tail)}
    (hd : (denoteArg vs' (idxArg Γ'.length (.var k))).map Arg.val = some x)
    (hdar : denoteArgs vs' (idxArgs Γ'.length (tupSelectArgs ts sub.tail restArgs)) = some ar)
    (hvr : vals ar = tupSelectVals ts sub.tail xs) :
    ∃ a' : Tup (Arg Val) (filterTys (t :: ts) sub),
      denoteArgs vs' (idxArgs Γ'.length
        (tupSelectArgs (t :: ts) sub ((.var k : Arg K t), restArgs))) = some a' ∧
      vals a' = tupSelectVals (t :: ts) sub (x, xs) := by
  rcases Option.map_eq_some_iff.mp hd with ⟨av, hda, hv⟩
  rcases sub with _ | ⟨_ | _, bs⟩
  · rw [tupSelectArgs_nil_mask, tupSelectVals_nil_mask]
    exact ⟨(av, ar), denoteArgs_cons vs' hda hdar, Prod.ext hv hvr⟩
  · rw [tupSelectArgs_false, tupSelectVals_false]; exact ⟨ar, hdar, hvr⟩
  · rw [tupSelectArgs_true, tupSelectVals_true]
    exact ⟨(av, ar), denoteArgs_cons vs' hda hdar, Prod.ext hv hvr⟩

private theorem maskSubset_tail_of_supT {t : Ty} {ts : List Ty} {sub sup : List Bool}
    (hsup : sup.headD true = true) (hsub : maskSubset (t :: ts) sub sup = true) :
    maskSubset ts sub.tail sup.tail = true := by
  dsimp only [maskSubset] at hsub; rw [hsup, Bool.or_true, Bool.true_and] at hsub; exact hsub

public theorem denoteArgs_tupSelectArgs_optVarsToArgs_tupWiden {Γ' : List Ty}
    {vs' : List ((t : Ty) × Val t)}
    (ts : List Ty) (sub sup : List Bool) (hsub : maskSubset ts sub sup = true)
    (ks : Tup K (filterTys ts sup)) (xs : Tup Val ts)
    (hlat : LevelsAt Γ' vs' ks (tupSelectVals ts sup xs)) :
    ∃ a' : Tup (Arg Val) (filterTys ts sub),
      denoteArgs vs'
        (idxArgs Γ'.length (tupSelectArgs ts sub (optVarsToArgs (tupWiden ts sup ks)))) =
          some a' ∧
      vals a' = tupSelectVals ts sub xs := by
  induction ts generalizing sub sup with
  | nil => exact ⟨(), rfl, rfl⟩
  | cons t ts ih =>
    rcases xs with ⟨x, xs⟩
    rcases sup with _ | ⟨_ | _, sup⟩
    · rcases ks with ⟨k, ks⟩
      rw [tupSelectVals_nil_mask] at hlat; rcases hlat with ⟨_, hd, hks⟩
      rw [tupWiden_nil_eq (k, ks) k ks rfl]
      obtain ⟨ar, hdar, hvr⟩ := ih sub.tail [] (maskSubset_tail_of_supT rfl hsub) ks xs hks
      exact tupSelect_sub_head_step sub hd hdar hvr
    · rw [tupSelectVals_false] at hlat; rw [tupWiden_false_eq ks ks rfl]
      rcases sub with _ | ⟨_ | _, bs⟩
      · cases hsub
      · rw [tupSelectArgs_false, tupSelectVals_false]; exact ih bs sup hsub ks xs hlat
      · cases hsub
    · rcases ks with ⟨k, ks⟩
      rw [tupSelectVals_true] at hlat; rcases hlat with ⟨_, hd, hks⟩
      rw [tupWiden_true_eq (k, ks) k ks rfl]
      obtain ⟨ar, hdar, hvr⟩ := ih sub.tail sup (maskSubset_tail_of_supT rfl hsub) ks xs hks
      exact tupSelect_sub_head_step sub hd hdar hvr

/-- Every `none` variable slot below `inVD` in `inVE` is absent from liveness set `s`. -/
@[expose] public def NoneDeadFlat (s : Trie Unit) (inVD : Nat)
    (inVE : Trie ((t : Ty) × OptArg K t)) : Prop :=
  ∀ (lvl : Nat) (t : Ty), lvl < inVD →
    inVE.find? lvl = some ⟨t, none⟩ → (s.find? lvl).isSome = false

public theorem NoneDeadFlat.sub {s₁ s₂ : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    (hsub : TrieSub s₁ s₂) (hnd : NoneDeadFlat s₂ inVD inVE) :
    NoneDeadFlat s₁ inVD inVE := by
  intro lvl t hlt hf
  cases h : (s₁.find? lvl).isSome with
  | false => rfl
  | true => have h2 := hsub lvl h; rw [hnd lvl t hlt hf] at h2; cases h2

public theorem NoneDeadFlat.cons_some {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hnd : NoneDeadFlat s inVD inVE)
    {t : Ty} (w : Arg K t) :
    NoneDeadFlat s (inVD + 1) (inVE.insert inVD ⟨t, some w⟩) := by
  intro lvl t' hlt hf
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
  · rw [Trie.find?_insert_ne _ _ (Nat.ne_of_lt hlt')] at hf; exact hnd lvl t' hlt' hf
  · rw [Trie.find?_insert_self] at hf; cases hf

private theorem NoneDeadFlat.cons_none {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hnd : NoneDeadFlat s inVD inVE)
    {t : Ty} (hdead : (s.find? inVD).isSome = false) :
    NoneDeadFlat s (inVD + 1) (inVE.insert inVD ⟨t, none⟩) := by
  intro lvl t' hlt hf
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
  · rw [Trie.find?_insert_ne _ _ (Nat.ne_of_lt hlt')] at hf; exact hnd lvl t' hlt' hf
  · exact hdead

public theorem NoneDeadFlat.push_someArgs {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {ts : List Ty} (args : Tup (Arg K) ts) (hnd : NoneDeadFlat s inVD inVE) :
    NoneDeadFlat s (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args)) := by
  induction ts generalizing inVD inVE with
  | nil => exact hnd
  | cons _ ts ih =>
    rcases args with ⟨a, args⟩; rw [List.length_cons, nat_add_succ_comm]
    exact ih args (hnd.cons_some a)

public theorem NoneDeadFlat.push_someVars {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {ts : List Ty} (ks : Tup K ts) (hnd : NoneDeadFlat s inVD inVE) :
    NoneDeadFlat s (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt ks)) := by
  induction ts generalizing inVD inVE with
  | nil => exact hnd
  | cons _ ts ih =>
    rcases ks with ⟨k, ks⟩; rw [List.length_cons, nat_add_succ_comm]
    exact ih ks (hnd.cons_some (.var k))

public theorem NoneDeadFlat.push_widen {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    (ts : List Ty) (bs : List Bool) (ks : Tup K (filterTys ts bs))
    (hchk : checkDeadMask inVD s ts bs = true) (hnd : NoneDeadFlat s inVD inVE) :
    NoneDeadFlat s (inVD + ts.length) (insertTupEnv inVD inVE (tupWiden ts bs ks)) := by
  induction ts generalizing inVD inVE bs with
  | nil => exact hnd
  | cons _ ts ih =>
    rw [List.length_cons, nat_add_succ_comm]
    rcases bs with _ | ⟨_ | _, bs⟩
    · rcases ks with ⟨k, ks⟩; rw [tupWiden_nil_eq (k, ks) k ks rfl]
      exact ih [] ks ((Bool.and_eq_true _ _).mp hchk).2 (hnd.cons_some (.var k))
    · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hchk
      rw [tupWiden_false_eq ks ks rfl]
      exact ih bs ks h2 (hnd.cons_none (Bool.not_eq_true' _ ▸ h1))
    · rcases ks with ⟨k, ks⟩; rw [tupWiden_true_eq (k, ks) k ks rfl]
      exact ih bs ks ((Bool.and_eq_true _ _).mp hchk).2 (hnd.cons_some (.var k))

/-- `Arg` de Bruijn index membership in a de-Bruijn-level `Trie Unit` set. -/
public def ArgInTrie (nv : Nat) (s : Trie Unit) {t : Ty} : Arg K t → Prop
  | .imm _ => True
  | .var idx => idx < nv → (s.find? (nv - 1 - idx)).isSome = true

/-- Tuple lift of `ArgInTrie`. -/
public def ArgsInTrie (nv : Nat) (s : Trie Unit) : {ts : List Ty} → Tup (Arg K) ts → Prop :=
  fun {ts} => List.rec (fun _ => True) (fun _ _ ih as => ArgInTrie nv s as.1 ∧ ih as.2) ts

public theorem ArgInTrie.mono {nv : Nat} {s₁ s₂ : Trie Unit} (hsub : TrieSub s₁ s₂)
    {t : Ty} {a : Arg K t} : ArgInTrie nv s₁ a → ArgInTrie nv s₂ a := by
  cases a with | imm _ => intro _; trivial | var _ => exact fun h hlt => hsub _ (h hlt)

public theorem ArgsInTrie.mono {nv : Nat} {s₁ s₂ : Trie Unit} (hsub : TrieSub s₁ s₂)
    {ts : List Ty} {as : Tup (Arg K) ts} (h : ArgsInTrie nv s₁ as) : ArgsInTrie nv s₂ as := by
  induction ts with
  | nil => trivial
  | cons _ _ ih => rcases as with ⟨_, _⟩; exact ⟨h.1.mono hsub, ih h.2⟩

public theorem argInTrie_addArgKey (nv : Nat) (s : Trie Unit) {t : Ty} (a : Arg K t) :
    ArgInTrie nv (addArgKey (levelArg nv a) s) a := by
  cases a with
  | imm _ => trivial
  | var idx => intro _; dsimp only [levelArg, addArgKey]; rw [Trie.find?_insert_self]; rfl

public theorem argsInTrie_addArgKeys (nv : Nat) (s : Trie Unit)
    {ts : List Ty} (as : Tup (Arg K) ts) : ArgsInTrie nv (addArgKeys (levelArgs nv as) s) as := by
  induction ts with
  | nil => trivial
  | cons _ _ ih =>
    rcases as with ⟨a, as⟩
    exact ⟨argInTrie_addArgKey nv _ a, (ih as).mono (TrieSub.addArgKey _ _)⟩

public theorem denoteArg_eq_of_checkArg_isSome {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hΓ : CtxTypes Γ vs) {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    ∃ a' : Arg Val t, denoteArg vs a = some a' :=
  PassFlatKit.denoteArg_exists_of_checkArg hΓ hc

public theorem denoteArgs_eq_of_checkArgs_isSome {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hΓ : CtxTypes Γ vs) {ts : List Ty} {args : Tup (Arg K) ts} (hc : checkArgs Γ args = true) :
    ∃ args' : Tup (Arg Val) ts, denoteArgs vs args = some args' :=
  PassFlatKit.denoteArgs_exists_of_checkArgs hΓ hc

public theorem denoteArg_flatOpt_resolve {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {s : Trie Unit} (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hnd : NoneDeadFlat s inVD inVE) {t : Ty} {a : Arg K t}
    (hc : checkArg Γ t a = true) (hin : ArgInTrie inVD s a)
    (a₁ : Arg Val t) (hda : denoteArg vs a = some a₁) :
    ∃ a₂ : Arg Val t,
      denoteArg vs' (idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))) = some a₂ ∧
      a₂.val = a₁.val := by
  have hmap :
      (denoteArg vs' (idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a)))).map Arg.val =
      (denoteArg vs a).map Arg.val := by
    cases a with
    | imm _ => rfl
    | var idx =>
      have hget := checkArg_eq_true_iff.mp hc
      have hlt : idx < Γ.length := PassFlatKit.listGet?_lt_length hget
      obtain ⟨ow, hf, how⟩ := hV.2.2.2.2 t idx hlt hget
      have hlive : (s.find? (inVD - 1 - idx)).isSome = true := hin (hV.1 ▸ hlt)
      dsimp only [resolveEnvArg, lookupEnv]; rw [hf]; dsimp only; rw [PassFlatKit.castTy_self]
      cases ow with
      | none =>
        have hdead := hnd (inVD - 1 - idx) t (sub_one_sub_lt (hV.1 ▸ hlt)) hf
        rw [hdead] at hlive; cases hlive
      | some w =>
        dsimp only [flatOptArg]; rw [(how w rfl).2]
        dsimp only [denoteArg]; cases lookupV vs t idx <;> rfl
  rw [hda] at hmap
  rcases Option.map_eq_some_iff.mp hmap with ⟨a₂, hd', hv⟩
  exact ⟨a₂, hd', hv⟩

public theorem denoteArgs_flatOpt_resolve {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {s : Trie Unit} (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hnd : NoneDeadFlat s inVD inVE)
    {ts : List Ty} {args : Tup (Arg K) ts} (hc : checkArgs Γ args = true)
    (hin : ArgsInTrie inVD s args) (args₁ : Tup (Arg Val) ts)
    (hd : denoteArgs vs args = some args₁) :
    ∃ args₂ : Tup (Arg Val) ts,
      denoteArgs vs' (idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))) = some args₂ ∧
      vals args₂ = vals args₁ := by
  induction ts with
  | nil => exact ⟨(), rfl, rfl⟩
  | cons _ _ ih =>
    rcases args with ⟨a, as⟩; rcases args₁ with ⟨a₁, as₁⟩
    obtain ⟨hca, hcas⟩ := (Bool.and_eq_true _ _).mp hc
    obtain ⟨hda, hdas⟩ := denoteArgs_cons_inv hd
    obtain ⟨a₂, ha₂, hv₂⟩ := denoteArg_flatOpt_resolve hV hnd hca hin.1 a₁ hda
    obtain ⟨as₂, has₂, hvs₂⟩ := ih hcas hin.2 as₁ hdas
    exact ⟨(a₂, as₂), denoteArgs_cons vs' ha₂ has₂, Prod.ext hv₂ hvs₂⟩

end RotImpl
end LeanQbe.T
