module

public import LeanQbe.T.LoopRotate
public import LeanQbe.T.FlatDirectLemmas
public import LeanQbe.T.PassFlatKit
public import LeanQbe.T.OptUtilLemmas
public import LeanQbe.T.Module

/-!
# Core `TFlat` Value, Mask, and Liveness Invariants for `LoopRotate`

Provides shared `TFlat` value/liveness invariants (`LevelsWf`, `LevelsAt`, `VEnvWf`, `VEnvOk`,
`NoneDeadFlat`, `ArgInTrie`, `ArgsInTrie`, `HdrVals`, `hdrSelect`, `hdrPushTys`, `hdrPushVals`,
and `denoteArg_flatOpt_resolve` / `denoteArgs_flatOpt_resolve`) shared across
`LoopRotateLemmas1` (`callsOkTF` / `wfCheck`) and `LoopRotateLemmas` (WP refinement).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace RotImpl

open LoopRotate
open OptFlatPlanKit
open PassFlatKit (listGet?_self_none ctxTypes_len_eq ctxTypes_pushTup)

/-! ## 1. Context, Tuple, Mask, and `asSingleJoinGroup` Helpers -/

theorem tysDecEq_self_isTrue (dts : List Ty) : tysDecEq dts dts = isTrue rfl := by
  cases h : tysDecEq dts dts with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne

theorem tyDecEq_self_isTrue (t : Ty) : tyDecEq t t = isTrue rfl := by
  cases h : tyDecEq t t with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne

theorem listTyDecEq_self_isTrue (ts : List Ty) : listTyDecEq ts ts = isTrue rfl := by
  cases h : listTyDecEq ts ts with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne

theorem length_pushTypes {α : Type} (ts acc : List α) :
    (pushTypes ts acc).length = acc.length + ts.length := by
  rw [PassFlatKit.pushTypes_length, Nat.add_comm]

theorem pushTypes_append {α : Type} : (as bs acc : List α) →
    pushTypes (as ++ bs) acc = pushTypes bs (pushTypes as acc)
  | [], _, _ => rfl
  | _ :: as, bs, acc => pushTypes_append as bs (_ :: acc)

theorem pushTup_tupAppend {f : Ty → Type} : {as bs : List Ty} →
    (xs : Tup f as) → (ys : Tup f bs) → (acc : List ((t : Ty) × f t)) →
    pushTup (LoopRotate.tupAppend xs ys) acc = pushTup ys (pushTup xs acc)
  | [], _, (), _, _ => rfl
  | _ :: _, _, (_, xs), ys, _ => pushTup_tupAppend xs ys _

theorem wf_cons {rs : List Ty} {ts : List Ty} {sig' : List (List Ty)}
    {b : TFlat rs} {bs : TBlocks rs sig'} {Γ : List Ty} {Δ : List (List Ty)}
    (h : (TBlocks.cons (ts := ts) b bs).wfCheck Γ Δ = true) :
    b.wfCheck (pushTypes ts Γ) Δ = true ∧ bs.wfCheck Γ Δ = true := by
  dsimp only [TBlocks.wfCheck] at h; exact Bool.and_eq_true _ _ |>.mp h

theorem asSingleJoinGroup_some {rs : List Ty} {b joinBody hdrBody : TFlat rs}
    {tsJoin : List Ty} (h : asSingleJoinGroup b = some (tsJoin, joinBody, hdrBody)) :
    b = .group (sig := [tsJoin]) (.cons joinBody .nil) hdrBody := by
  cases b with
  | group bs k =>
    rename_i sig
    cases sig with
    | nil => cases h
    | cons tj sig' =>
      cases sig' with
      | cons _ _ => cases h
      | nil =>
        cases bs with
        | cons jb bs' =>
          cases bs'
          dsimp only [asSingleJoinGroup] at h
          injection h with h; injection h with h1 h2; injection h2 with h2 h3
          subst h1; subst h2; subst h3; rfl
  | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ _ _
  | callTable _ _ _ _ _ | callInd _ _ _ _ | jnz _ _ _ | jump _ _ | ret _ | exit _ _
  | hlt | stackalloc _ _ _ _ _ => cases h

abbrev VExtends (Γ₀ Γ₁ : List Ty) : Prop := PassFlatKit.LvlExtends Γ₀ Γ₁
abbrev VExtendsVal {V : Ty → Type} (vs₀ vs₁ : List ((t : Ty) × V t)) : Prop :=
  PassFlatKit.LvlExtends vs₀ vs₁
abbrev LExtends (Δ₀ Δ₁ : List (List Ty)) : Prop := PassFlatKit.LvlExtends Δ₀ Δ₁
abbrev LExtendsCont {L : List Ty → Type} (ls₀ ls₁ : List ((ts : List Ty) × L ts)) : Prop :=
  PassFlatKit.LvlExtends ls₀ ls₁

theorem eq_mpr_of_heq {α β : Sort _} (h : α = β) (x : β) (y : α) (hx : HEq x y) :
    Eq.mpr h x = y := by cases h; exact eq_of_heq hx

theorem vals_tupAppend : {as bs : List Ty} → (x : Tup (Arg Val) as) →
    (y : Tup (Arg Val) bs) →
    vals (LoopRotate.tupAppend x y) = LoopRotate.tupAppend (vals x) (vals y)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, x), y => Prod.ext rfl (vals_tupAppend x y)

theorem tupSplit_tupAppend {f : Ty → Type} : {as bs : List Ty} → (xs : Tup f as) →
    (ys : Tup f bs) → LoopRotate.tupSplit as (LoopRotate.tupAppend xs ys) = (xs, ys)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, x), ys => by
    dsimp only [LoopRotate.tupAppend, LoopRotate.tupSplit]; rw [tupSplit_tupAppend x ys]

theorem idxArgs_tupAppend (n : Nat) : {as bs : List Ty} →
    (x : Tup (Arg K) as) → (y : Tup (Arg K) bs) →
    idxArgs n (LoopRotate.tupAppend x y) = LoopRotate.tupAppend (idxArgs n x) (idxArgs n y)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, x), y => Prod.ext rfl (idxArgs_tupAppend n x y)

theorem checkArgs_tupAppend (Γ : List Ty) : {as bs : List Ty} →
    (x : Tup (Arg K) as) → (y : Tup (Arg K) bs) →
    checkArgs Γ (LoopRotate.tupAppend x y) = (checkArgs Γ x && checkArgs Γ y)
  | [], _, (), y => by simp only [LoopRotate.tupAppend, checkArgs, Bool.true_and]
  | _ :: _, _, (a, x), y => by
    change (checkArg Γ _ a && checkArgs Γ (LoopRotate.tupAppend x y)) =
      ((checkArg Γ _ a && checkArgs Γ x) && checkArgs Γ y)
    rw [checkArgs_tupAppend Γ x y, Bool.and_assoc]

theorem denoteArgs_cons {V : Ty → Type} (vs : List ((t : Ty) × V t)) {t : Ty} {ts : List Ty}
    {a : Arg K t} {as : Tup (Arg K) ts} {a' : Arg V t} {as' : Tup (Arg V) ts}
    (ha : denoteArg vs a = some a') (has : denoteArgs vs as = some as') :
    denoteArgs (ts := t :: ts) vs (a, as) = some (a', as') := by
  dsimp only [denoteArgs]; rw [ha, has]

theorem denoteArgs_tupAppend {V : Ty → Type} (vs : List ((t : Ty) × V t)) : {as bs : List Ty} →
    {x : Tup (Arg K) as} → {y : Tup (Arg K) bs} →
    {x' : Tup (Arg V) as} → {y' : Tup (Arg V) bs} →
    denoteArgs vs x = some x' → denoteArgs vs y = some y' →
    denoteArgs vs (LoopRotate.tupAppend x y) = some (LoopRotate.tupAppend x' y')
  | [], _, (), _, (), _, _, hy => hy
  | _ :: _, _, (a, x), y, (a', x'), y', hx, hy => by
    dsimp only [denoteArgs] at hx
    cases hda : denoteArg vs a with
    | none => rw [hda] at hx; cases hx
    | some av =>
      simp only [hda] at hx
      cases hdx : denoteArgs vs x with
      | none => simp only [hdx] at hx; cases hx
      | some xv =>
        simp only [hdx] at hx; injection hx with hx; injection hx with h1 h2
        subst h1; subst h2
        exact denoteArgs_cons vs hda (denoteArgs_tupAppend vs hdx hy)

theorem tupSelectArgs_nil_mask {V : Ty → Type} {t : Ty} {ts : List Ty}
    (a : Arg V t) (as : Tup (Arg V) ts) :
    tupSelectArgs (t :: ts) [] (a, as) = (a, tupSelectArgs ts [] as) := by
  dsimp only [tupSelectArgs]; split; exact eq_mpr_of_heq _ _ _ .rfl; contradiction

theorem tupSelectArgs_true {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    (a : Arg V t) (as : Tup (Arg V) ts) :
    tupSelectArgs (t :: ts) (true :: bs) (a, as) = (a, tupSelectArgs ts bs as) := by
  dsimp only [tupSelectArgs]; split; exact eq_mpr_of_heq _ _ _ .rfl; contradiction

theorem tupSelectArgs_false {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    (a : Arg V t) (as : Tup (Arg V) ts) :
    tupSelectArgs (t :: ts) (false :: bs) (a, as) = tupSelectArgs ts bs as := by
  dsimp only [tupSelectArgs]; split; contradiction; exact eq_mpr_of_heq _ _ _ .rfl

/-- Semantic counterpart of `tupSelectArgs` on `Val` tuples. -/
@[expose] def tupSelectVals : (ts : List Ty) → (bs : List Bool) →
    Tup Val ts → Tup Val (filterTys ts bs)
  | [], _, () => ()
  | _ :: ts, bs, (v, vs) =>
    if h : bs.headD true = true then by
      dsimp only [filterTys]; simpa only [h, ↓reduceIte] using (v, tupSelectVals ts bs.tail vs)
    else by
      dsimp only [filterTys]
      simpa only [h, Bool.false_eq_true, ↓reduceIte] using tupSelectVals ts bs.tail vs

theorem tupSelectVals_nil_mask {t : Ty} {ts : List Ty} (v : Val t) (vs : Tup Val ts) :
    tupSelectVals (t :: ts) [] (v, vs) = (v, tupSelectVals ts [] vs) := by
  dsimp only [tupSelectVals]; split; exact eq_mpr_of_heq _ _ _ .rfl; contradiction

theorem tupSelectVals_true {t : Ty} {ts : List Ty} {bs : List Bool}
    (v : Val t) (vs : Tup Val ts) :
    tupSelectVals (t :: ts) (true :: bs) (v, vs) = (v, tupSelectVals ts bs vs) := by
  dsimp only [tupSelectVals]; split; exact eq_mpr_of_heq _ _ _ .rfl; contradiction

theorem tupSelectVals_false {t : Ty} {ts : List Ty} {bs : List Bool}
    (v : Val t) (vs : Tup Val ts) :
    tupSelectVals (t :: ts) (false :: bs) (v, vs) = tupSelectVals ts bs vs := by
  dsimp only [tupSelectVals]; split; contradiction; exact eq_mpr_of_heq _ _ _ .rfl

private theorem tupWiden_pair_cast {V : Ty → Type} {t : Ty} {ts : List Ty} {bs₁ bs₂ : List Bool}
    (hb : bs₁ = bs₂) {α : Type} (h : α = (V t × Tup V (filterTys ts bs₁)))
    (x : α) (y : V t) (ys : Tup V (filterTys ts bs₂)) (hx : HEq x (y, ys)) :
    (some (Arg.var (Eq.mp h x).1), tupWiden ts bs₁ (Eq.mp h x).2) =
      (some (Arg.var y), tupWiden ts bs₂ ys) := by
  subst hb; have hxy : Eq.mp h x = (y, ys) := eq_of_heq ((cast_heq h x).trans hx); rw [hxy]

private theorem tupWiden_tail_cast {V : Ty → Type} {t : Ty} {ts : List Ty} {bs₁ bs₂ : List Bool}
    (hb : bs₁ = bs₂) {α : Type} (h : α = Tup V (filterTys ts bs₁))
    (x : α) (ys : Tup V (filterTys ts bs₂)) (hx : HEq x ys) :
    ((none : OptArg V t), tupWiden ts bs₁ (Eq.mp h x)) = (none, tupWiden ts bs₂ ys) := by
  subst hb; have hxy : Eq.mp h x = ys := eq_of_heq ((cast_heq h x).trans hx); rw [hxy]

theorem tupWiden_nil_eq {V : Ty → Type} {t : Ty} {ts : List Ty}
    (xs : Tup V (filterTys (t :: ts) [])) (y : V t) (ys : Tup V (filterTys ts []))
    (h : xs = (y, ys)) : tupWiden (t :: ts) [] xs = (some (.var y), tupWiden ts [] ys) := by
  subst h; dsimp only [tupWiden]; split; exact tupWiden_pair_cast rfl _ _ y ys .rfl; contradiction

theorem tupWiden_true_eq {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    (xs : Tup V (filterTys (t :: ts) (true :: bs))) (y : V t) (ys : Tup V (filterTys ts bs))
    (h : xs = (y, ys)) :
    tupWiden (t :: ts) (true :: bs) xs = (some (.var y), tupWiden ts bs ys) := by
  subst h; dsimp only [tupWiden]; split; exact tupWiden_pair_cast rfl _ _ y ys .rfl; contradiction

theorem tupWiden_false_eq {V : Ty → Type} {t : Ty} {ts : List Ty} {bs : List Bool}
    (xs : Tup V (filterTys (t :: ts) (false :: bs))) (ys : Tup V (filterTys ts bs))
    (h : xs = ys) :
    tupWiden (t :: ts) (false :: bs) xs = (none, tupWiden ts bs ys) := by
  subst h; dsimp only [tupWiden]; split; contradiction; exact tupWiden_tail_cast rfl _ _ _ .rfl

theorem vals_tupSelectArgs :
    {ts : List Ty} → (bs : List Bool) → (args : Tup (Arg Val) ts) →
    vals (tupSelectArgs ts bs args) = tupSelectVals ts bs (vals args)
  | [], _, () => rfl
  | _ :: _, [], (_, args) => by
    rw [tupSelectArgs_nil_mask, tupSelectVals_nil_mask]
    exact Prod.ext rfl (vals_tupSelectArgs [] args)
  | _ :: _, true :: bs, (_, args) => by
    rw [tupSelectArgs_true, tupSelectVals_true]; exact Prod.ext rfl (vals_tupSelectArgs bs args)
  | _ :: _, false :: bs, (_, args) => by
    rw [tupSelectArgs_false, tupSelectVals_false]; exact vals_tupSelectArgs bs args

theorem checkArgs_tupSelectArgs {Γ : List Ty} {n : Nat} :
    (ts : List Ty) → (bs : List Bool) → {args : Tup (Arg K) ts} →
    checkArgs Γ (idxArgs n args) = true →
    checkArgs Γ (idxArgs n (tupSelectArgs ts bs args)) = true
  | [], _, (), _ => rfl
  | _ :: ts, [], (a, as), hc => by
    dsimp only [idxArgs, checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    rw [tupSelectArgs_nil_mask]
    change (checkArg Γ _ (idxArg n a) && checkArgs Γ (idxArgs n (tupSelectArgs ts [] as))) = true
    rw [hc.1, checkArgs_tupSelectArgs ts [] hc.2]; rfl
  | _ :: ts, true :: bs, (a, as), hc => by
    dsimp only [idxArgs, checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    rw [tupSelectArgs_true]
    change (checkArg Γ _ (idxArg n a) && checkArgs Γ (idxArgs n (tupSelectArgs ts bs as))) = true
    rw [hc.1, checkArgs_tupSelectArgs ts bs hc.2]; rfl
  | _ :: ts, false :: bs, (_, as), hc => by
    dsimp only [idxArgs, checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    rw [tupSelectArgs_false]; exact checkArgs_tupSelectArgs ts bs hc.2

theorem denoteArgs_tupSelectArgs {vs : List ((t : Ty) × Val t)} {n : Nat} :
    (ts : List Ty) → (bs : List Bool) → {args : Tup (Arg K) ts} → {args' : Tup (Arg Val) ts} →
    denoteArgs vs (idxArgs n args) = some args' →
    denoteArgs vs (idxArgs n (tupSelectArgs ts bs args)) = some (tupSelectArgs ts bs args')
  | [], _, (), (), _ => rfl
  | _ :: ts, [], (a, as), (a', as'), hd => by
    dsimp only [idxArgs, denoteArgs] at hd
    cases hda : denoteArg vs (idxArg n a) with
    | none => rw [hda] at hd; cases hd
    | some av =>
      simp only [hda] at hd
      cases hdas : denoteArgs vs (idxArgs n as) with
      | none => simp only [hdas] at hd; cases hd
      | some ar =>
        simp only [hdas] at hd; injection hd with hd; injection hd with h1 h2; subst h1; subst h2
        rw [tupSelectArgs_nil_mask, tupSelectArgs_nil_mask]
        exact denoteArgs_cons vs hda (denoteArgs_tupSelectArgs ts [] hdas)
  | _ :: ts, true :: bs, (a, as), (a', as'), hd => by
    dsimp only [idxArgs, denoteArgs] at hd
    cases hda : denoteArg vs (idxArg n a) with
    | none => rw [hda] at hd; cases hd
    | some av =>
      simp only [hda] at hd
      cases hdas : denoteArgs vs (idxArgs n as) with
      | none => simp only [hdas] at hd; cases hd
      | some ar =>
        simp only [hdas] at hd; injection hd with hd; injection hd with h1 h2; subst h1; subst h2
        rw [tupSelectArgs_true, tupSelectArgs_true]
        exact denoteArgs_cons vs hda (denoteArgs_tupSelectArgs ts bs hdas)
  | _ :: ts, false :: bs, (a, as), (_, as'), hd => by
    dsimp only [idxArgs, denoteArgs] at hd
    cases hda : denoteArg vs (idxArg n a) with
    | none => rw [hda] at hd; cases hd
    | some av =>
      simp only [hda] at hd
      cases hdas : denoteArgs vs (idxArgs n as) with
      | none => simp only [hdas] at hd; cases hd
      | some ar =>
        simp only [hdas] at hd; injection hd with hd; injection hd with h1 h2; subst h1; subst h2
        rw [tupSelectArgs_false, tupSelectArgs_false]
        exact denoteArgs_tupSelectArgs ts bs hdas

/-- Values bound by each step of a loop header `hdr`. -/
@[expose] def HdrVals : HdrPlan → Type
  | [] => PUnit
  | st :: ss => Tup Val st.tys × HdrVals ss

/-- Masked tuple of values collected across `hdr` plus trailing `tl`. -/
@[expose] def hdrSelect {tail : List Ty} :
    (hdr : HdrPlan) → (ms : List (List Bool)) → HdrVals hdr → Tup Val tail →
    Tup Val (stepMasksSig hdr ms tail)
  | [], _, (), tl => tl
  | st :: ss, ms, (v, rest), tl =>
    LoopRotate.tupAppend (tupSelectVals st.tys (ms.headD []) v) (hdrSelect ss ms.tail rest tl)

theorem splitTail_hdrSelect {tail : List Ty} :
    (hdr : HdrPlan) → (ms : List (List Bool)) → (hv : HdrVals hdr) → (tl : Tup Val tail) →
    splitTail hdr ms (hdrSelect hdr ms hv tl) = tl
  | [], _, (), _ => rfl
  | st :: ss, ms, (v, rest), tl => by
    dsimp only [hdrSelect, splitTail]
    rw [tupSplit_tupAppend]
    exact splitTail_hdrSelect ss ms.tail rest tl

/-- Source typing context extended by executing header steps `hdr`. -/
@[expose] def hdrPushTys : HdrPlan → List Ty → List Ty
  | [], Γ => Γ
  | .let_ dts :: ss, Γ => hdrPushTys ss (pushTypes dts Γ)
  | .load t :: ss, Γ => hdrPushTys ss (t :: Γ)
  | .test _ :: ss, Γ => hdrPushTys ss Γ

theorem hdrPushTys_length : (hdr : HdrPlan) → (Γ : List Ty) →
    (hdrPushTys hdr Γ).length = Γ.length + hdrStepCount hdr
  | [], _ => rfl
  | .let_ dts :: ss, Γ => by
    dsimp only [hdrPushTys, hdrStepCount, HdrStep.tys]
    rw [hdrPushTys_length ss, length_pushTypes, Nat.add_assoc]
  | .load t :: ss, Γ => by
    dsimp only [hdrPushTys, hdrStepCount, HdrStep.tys, List.length_singleton]
    rw [hdrPushTys_length ss, List.length_cons, Nat.add_assoc]
  | .test _ :: ss, Γ => by
    dsimp only [hdrPushTys, hdrStepCount, HdrStep.tys, List.length_nil]
    rw [Nat.zero_add]; exact hdrPushTys_length ss Γ

/-- Source value list extended by header step results `hv : HdrVals hdr`. -/
@[expose] def hdrPushVals : (hdr : HdrPlan) → HdrVals hdr →
    List ((t : Ty) × Val t) → List ((t : Ty) × Val t)
  | [], (), vs => vs
  | .let_ _ :: ss, (ys, rest), vs => hdrPushVals ss rest (pushTup ys vs)
  | .load t :: ss, ((v, ()), rest), vs => hdrPushVals ss rest (⟨t, v⟩ :: vs)
  | .test _ :: ss, ((), rest), vs => hdrPushVals ss rest vs

/-! ## 2. Extension, `LevelsWf`/`LevelsAt`, `VEnvWf`, `VEnvOk`, and `NoneDeadFlat` -/

theorem checkArg_idxArg_ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc)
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
      simp only [hk', ↓reduceIte, checkArg, hExt.2 k hk]; exact hw
    · simp only [hk, ↓reduceIte, checkArg, listGet?_self_none] at hw; cases hw

theorem checkArgs_idxArgs_ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc) :
    {ts : List Ty} → {ws : Tup (Arg K) ts} →
    checkArgs Γ' (idxArgs Γ'.length ws) = true →
    checkArgs Γc (idxArgs Γc.length ws) = true
  | [], (), _ => rfl
  | _ :: _, (_, _), hc => by
    dsimp only [idxArgs, checkArgs] at hc ⊢; simp only [Bool.and_eq_true] at hc ⊢
    exact ⟨checkArg_idxArg_ext hExt hc.1, checkArgs_idxArgs_ext hExt hc.2⟩

theorem denoteArg_idxArg_ext {vs' vsc : List ((t : Ty) × Val t)}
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
    · simp only [hk, ↓reduceIte, denoteArg, lookupV, listGet?_self_none] at hs; cases hs

theorem denoteArgs_idxArgs_ext {vs' vsc : List ((t : Ty) × Val t)}
    (hExt : VExtendsVal vs' vsc) :
    {ts : List Ty} → {ws : Tup (Arg K) ts} → {ws' : Tup (Arg Val) ts} →
    denoteArgs vs' (idxArgs vs'.length ws) = some ws' →
    denoteArgs vsc (idxArgs vsc.length ws) = some ws'
  | [], (), (), _ => rfl
  | _ :: _, (a, as), (_, _), hd => by
    dsimp only [idxArgs, denoteArgs] at hd ⊢
    cases hda : denoteArg vs' (idxArg vs'.length a) with
    | none => rw [hda] at hd; cases hd
    | some av =>
      simp only [hda] at hd
      cases hdas : denoteArgs vs' (idxArgs vs'.length as) with
      | none => simp only [hdas] at hd; cases hd
      | some ar =>
        simp only [hdas] at hd
        have hs : (denoteArg vs' (idxArg vs'.length a)).isSome = true := by rw [hda]; rfl
        rw [denoteArg_idxArg_ext hExt hs, hda, denoteArgs_idxArgs_ext hExt hdas]
        exact hd

/-- Well-scopedness of a tuple of output variable levels in `Γ'`. -/
@[expose] def LevelsWf (Γ' : List Ty) : {ts : List Ty} → Tup K ts → Prop
  | [], () => True
  | t :: _, (k, ks) => checkArg Γ' t (idxArg Γ'.length (.var k)) = true ∧ LevelsWf Γ' ks

theorem LevelsWf.ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc) :
    {ts : List Ty} → {ks : Tup K ts} → LevelsWf Γ' ks → LevelsWf Γc ks
  | [], (), _ => trivial
  | _ :: _, (_, _), ⟨h1, h2⟩ => ⟨checkArg_idxArg_ext hExt h1, LevelsWf.ext hExt h2⟩

theorem LevelsWf.of_pushTypes : (ts : List Ty) → (Γ : List Ty) →
    LevelsWf (pushTypes ts Γ) (Tup.levels ts Γ.length)
  | [], _ => trivial
  | t :: ts, Γ => by
    dsimp only [Tup.levels, pushTypes, LevelsWf]
    have h1 : checkArg (t :: Γ) t (idxArg (t :: Γ).length (.var Γ.length)) = true := by
      have hgt : Γ.length < Γ.length + 1 := Nat.lt_succ_self _
      simp only [List.length_cons, idxArg, hgt, ↓reduceIte, checkArg, Nat.add_sub_cancel,
        Nat.sub_self, listGet?, tyDecEq_self_isTrue]
    exact ⟨checkArg_idxArg_ext (PassFlatKit.LvlExtends.pushTypes_right ts (t :: Γ)) h1,
      LevelsWf.of_pushTypes ts (t :: Γ)⟩

theorem LevelsWf.split {Γ' : List Ty} : (as : List Ty) → {bs : List Ty} →
    {ks : Tup K (as ++ bs)} → LevelsWf Γ' ks →
    LevelsWf Γ' (LoopRotate.tupSplit as ks).1 ∧ LevelsWf Γ' (LoopRotate.tupSplit as ks).2
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: as, _, (_, _), ⟨h1, h2⟩ =>
    let ⟨hl, hr⟩ := LevelsWf.split as h2
    ⟨⟨h1, hl⟩, hr⟩

theorem LevelsWf.splitTail {Γ' : List Ty} {tail : List Ty} :
    (hdr : HdrPlan) → (ms : List (List Bool)) → {ks : Tup K (stepMasksSig hdr ms tail)} →
    LevelsWf Γ' ks → LevelsWf Γ' (LoopRotate.splitTail hdr ms ks)
  | [], _, _, h => h
  | _ :: ss, ms, _, h => LevelsWf.splitTail ss ms.tail (LevelsWf.split _ h).2

theorem LevelsWf.toArgTup_checkArgs {Γ' : List Ty} : {ts : List Ty} → {ks : Tup K ts} →
    LevelsWf Γ' ks → checkArgs Γ' (idxArgs Γ'.length (toArgTup ks)) = true
  | [], (), _ => rfl
  | _ :: _, (_, _), ⟨h1, h2⟩ => by
    dsimp only [toArgTup, idxArgs, checkArgs]; rw [h1, LevelsWf.toArgTup_checkArgs h2]; rfl

/-- Runtime value agreement of output variable levels `ks` in `(Γ', vs')` with `xs`. -/
@[expose] def LevelsAt (Γ' : List Ty) (vs' : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup K ts → Tup Val ts → Prop
  | [], (), () => True
  | t :: _, (k, ks), (v, vs) =>
    checkArg Γ' t (idxArg Γ'.length (.var k)) = true ∧
    (denoteArg vs' (idxArg Γ'.length (.var k))).map Arg.val = some v ∧
    LevelsAt Γ' vs' ks vs

theorem LevelsAt.wf {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {ks : Tup K ts} → {xs : Tup Val ts} →
    LevelsAt Γ' vs' ks xs → LevelsWf Γ' ks
  | [], (), (), _ => trivial
  | _ :: _, (_, _), (_, _), ⟨h1, _, h3⟩ => ⟨h1, LevelsAt.wf h3⟩

theorem LevelsAt.ext {Γ' Γc : List Ty} {vs' vsc : List ((t : Ty) × Val t)}
    (hΓ' : CtxTypes Γ' vs') (hΓc : CtxTypes Γc vsc)
    (hExt : VExtends Γ' Γc) (hVExt : VExtendsVal vs' vsc) :
    {ts : List Ty} → {ks : Tup K ts} → {xs : Tup Val ts} →
    LevelsAt Γ' vs' ks xs → LevelsAt Γc vsc ks xs
  | [], (), (), _ => trivial
  | _ :: _, (_, _), (_, _), ⟨hc, hd, hr⟩ => by
    have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hΓ'
    have hlenc : Γc.length = vsc.length := ctxTypes_len_eq hΓc
    have hs := denoteArg_isSome_of_checkArg hΓ' hc
    refine ⟨checkArg_idxArg_ext hExt hc, ?_, LevelsAt.ext hΓ' hΓc hExt hVExt hr⟩
    rw [hlenc, denoteArg_idxArg_ext hVExt (hlen' ▸ hs), ← hlen']
    exact hd

theorem LevelsAt.of_pushTup {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hΓ : CtxTypes Γ vs) : {ts : List Ty} → (xs : Tup Val ts) →
    LevelsAt (pushTypes ts Γ) (pushTup xs vs) (Tup.levels ts Γ.length) xs
  | [], () => trivial
  | t :: ts, (x, xs) => by
    dsimp only [Tup.levels, pushTypes, pushTup, LevelsAt]
    have hgt : Γ.length < Γ.length + 1 := Nat.lt_succ_self _
    have hlen : Γ.length = vs.length := ctxTypes_len_eq hΓ
    have hc1 : checkArg (t :: Γ) t (idxArg (t :: Γ).length (.var Γ.length)) = true := by
      simp only [List.length_cons, idxArg, hgt, ↓reduceIte, checkArg, Nat.add_sub_cancel,
        Nat.sub_self, listGet?, tyDecEq_self_isTrue]
    have hd1 : (denoteArg (⟨t, x⟩ :: vs) (idxArg (t :: Γ).length (.var Γ.length))).map Arg.val =
        some x := by
      have hif : (if Γ.length < Γ.length + 1 then Γ.length + 1 - 1 - Γ.length
          else Γ.length + 1) = 0 := by simp [hgt]
      dsimp only [List.length_cons, idxArg]; rw [hif]
      dsimp only [denoteArg, lookupV, listGet?]; rw [PassFlatKit.castTy_self]; rfl
    have hΓ1 : CtxTypes (t :: Γ) (⟨t, x⟩ :: vs) := .cons hΓ
    have hΓ2 : CtxTypes (pushTypes ts (t :: Γ)) (pushTup xs (⟨t, x⟩ :: vs)) :=
      ctxTypes_pushTup hΓ1 xs
    have hlen1 : (t :: Γ).length = (⟨t, x⟩ :: vs).length := ctxTypes_len_eq hΓ1
    have hlen2 : (pushTypes ts (t :: Γ)).length = (pushTup xs (⟨t, x⟩ :: vs)).length :=
      ctxTypes_len_eq hΓ2
    have hs1 := denoteArg_isSome_of_checkArg hΓ1 hc1
    refine ⟨checkArg_idxArg_ext (PassFlatKit.LvlExtends.pushTypes_right ts (t :: Γ)) hc1, ?_,
      LevelsAt.of_pushTup hΓ1 xs⟩
    rw [hlen2, denoteArg_idxArg_ext (PassFlatKit.LvlExtends.pushTup_right xs (⟨t, x⟩ :: vs))
      (hlen1 ▸ hs1), ← hlen1]
    exact hd1

theorem LevelsAt.split {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)} :
    (as : List Ty) → {bs : List Ty} →
    {ks : Tup K (as ++ bs)} → {xs : Tup Val as} → {ys : Tup Val bs} →
    LevelsAt Γ' vs' ks (LoopRotate.tupAppend xs ys) →
    LevelsAt Γ' vs' (LoopRotate.tupSplit as ks).1 xs ∧
      LevelsAt Γ' vs' (LoopRotate.tupSplit as ks).2 ys
  | [], _, _, (), _, h => ⟨trivial, h⟩
  | _ :: as, _, (_, _), (_, _), _, ⟨h1, h2, h3⟩ =>
    let ⟨hl, hr⟩ := LevelsAt.split as h3
    ⟨⟨h1, h2, hl⟩, hr⟩

theorem LevelsAt.splitTail {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)} {tail : List Ty} :
    (hdr : HdrPlan) → (ms : List (List Bool)) →
    {ks : Tup K (stepMasksSig hdr ms tail)} → {hv : HdrVals hdr} → {tl : Tup Val tail} →
    LevelsAt Γ' vs' ks (hdrSelect hdr ms hv tl) →
    LevelsAt Γ' vs' (LoopRotate.splitTail hdr ms ks) tl
  | [], _, _, (), _, h => h
  | _ :: ss, ms, _, (_, _), _, h => LevelsAt.splitTail ss ms.tail (LevelsAt.split _ h).2

theorem LevelsAt.toArgTup_denoteArgs {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {ks : Tup K ts} → {xs : Tup Val ts} →
    LevelsAt Γ' vs' ks xs →
    ∃ a' : Tup (Arg Val) ts, denoteArgs vs' (idxArgs Γ'.length (toArgTup ks)) = some a' ∧
      vals a' = xs
  | [], (), (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (k, ks), (v, vs), ⟨_, hd, hr⟩ => by
    obtain ⟨ar, hdar, hvr⟩ := LevelsAt.toArgTup_denoteArgs hr
    cases hda : denoteArg vs' (idxArg Γ'.length (.var k)) with
    | none => rw [hda] at hd; cases hd
    | some av =>
      rw [hda] at hd; injection hd with hvv
      refine ⟨(av, ar), ?_, ?_⟩
      · dsimp only [toArgTup, idxArgs, denoteArgs]; rw [hda, hdar]
      · dsimp only [vals]; rw [hvv, hvr]

/-- `VEnvWf` for `OptArg K` environments (`none` becomes `.imm default`, always `checkArg`). -/
@[expose] def VEnvWf (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × OptArg K t)) : Prop :=
  Γ.length = inVD ∧ Γ'.length = outVD ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ ow : OptArg K t, inVE.find? (inVD - 1 - idx) = some ⟨t, ow⟩ ∧
      ∀ w : Arg K t, ow = some w → checkArg Γ' t (idxArg outVD w) = true

theorem VEnvWf.cons {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE)
    {t : Ty} (ow : OptArg K t)
    (how : ∀ w : Arg K t, ow = some w → checkArg Γ' t (idxArg outVD w) = true) :
    VEnvWf (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, ow⟩) := by
  refine ⟨by rw [List.length_cons, hV.1], hV.2.1, fun t' idx hi hget => ?_⟩
  cases idx with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨ow, ?_, how⟩
    rw [show inVD + 1 - 1 - 0 = inVD by omega, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hget; simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    obtain ⟨ow', hf', hwc'⟩ := hV.2.2 t' i hi hget
    have hne : inVD - 1 - i ≠ inVD := by have := hV.1; omega
    refine ⟨ow', ?_, hwc'⟩
    rw [show inVD + 1 - 1 - (i + 1) = inVD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
    exact hf'

theorem VEnvWf.extend_out {Γ Γ' Γc : List Ty} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hV : VEnvWf Γ Γ' inVD Γ'.length inVE)
    (hExt : VExtends Γ' Γc) : VEnvWf Γ Γc inVD Γc.length inVE := by
  refine ⟨hV.1, rfl, fun t idx hi hget => ?_⟩
  obtain ⟨ow, hf, how⟩ := hV.2.2 t idx hi hget
  exact ⟨ow, hf, fun w hw => checkArg_idxArg_ext hExt (how w hw)⟩

theorem VEnvWf.push_someArgs {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    VEnvWf Γ Γ' inVD outVD inVE →
    checkArgs Γ' (idxArgs outVD args) = true →
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (someArgsToOpt args))
  | [], (), hV, _ => hV
  | _ :: ts, (a, args), hV, hc => by
    dsimp only [idxArgs, checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [pushTypes, someArgsToOpt, insertTupEnv]
    have hV' := hV.cons (some a) (fun _ h => by injection h with h; subst h; exact hc.1)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvWf.push_someArgs args hV' hc.2

theorem VEnvWf.push_someVars {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} :
    {ts : List Ty} → (ks : Tup K ts) →
    VEnvWf Γ Γ' inVD outVD inVE → LevelsWf Γ' ks →
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD (insertTupEnv inVD inVE (someVarsToOpt ks))
  | [], (), hV, _ => hV
  | _ :: ts, (k, ks), hV, ⟨hk, hks⟩ => by
    dsimp only [pushTypes, someVarsToOpt, insertTupEnv]
    have hV' := hV.cons (some (.var k))
      (fun _ h => by injection h with h; subst h; exact hV.2.1 ▸ hk)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvWf.push_someVars ks hV' hks

theorem VEnvWf.push_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (ts : List Ty) (hV : VEnvWf Γ Γ' inVD outVD inVE) :
    VEnvWf (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels ts outVD))) := by
  have hV0 : VEnvWf Γ Γ' inVD Γ'.length inVE := hV.2.1 ▸ hV
  have hV1 : VEnvWf Γ (pushTypes ts Γ') inVD (outVD + ts.length) inVE := by
    simpa [length_pushTypes, hV.2.1] using
      hV0.extend_out (PassFlatKit.LvlExtends.pushTypes_right ts Γ')
  exact hV1.push_someVars (Tup.levels ts outVD) (hV.2.1 ▸ LevelsWf.of_pushTypes ts Γ')

theorem VEnvWf.push_widen {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} :
    (ts : List Ty) → (bs : List Bool) → (ks : Tup K (filterTys ts bs)) →
    VEnvWf Γ Γ' inVD outVD inVE → LevelsWf Γ' ks →
    VEnvWf (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (tupWiden ts bs ks))
  | [], _, (), hV, _ => hV
  | t :: ts, [], (k, ks), hV, ⟨hk, hks⟩ => by
    rw [tupWiden_nil_eq (k, ks) k ks rfl]; dsimp only [pushTypes, insertTupEnv]
    have hV' := hV.cons (some (.var k))
      (fun _ h => by injection h with h; subst h; exact hV.2.1 ▸ hk)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvWf.push_widen ts [] ks hV' hks
  | t :: ts, true :: bs, (k, ks), hV, ⟨hk, hks⟩ => by
    rw [tupWiden_true_eq (k, ks) k ks rfl]; dsimp only [pushTypes, insertTupEnv]
    have hV' := hV.cons (some (.var k))
      (fun _ h => by injection h with h; subst h; exact hV.2.1 ▸ hk)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvWf.push_widen ts bs ks hV' hks
  | t :: ts, false :: bs, ks, hV, hks => by
    rw [tupWiden_false_eq ks ks rfl]; dsimp only [pushTypes, insertTupEnv]
    have hV' := hV.cons (t := t) none (fun _ h => by cases h)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvWf.push_widen ts bs ks hV' hks

theorem VEnvWf.init (as : List Ty) :
    VEnvWf (pushTypes as []) (pushTypes as []) as.length as.length
      (insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))) := by
  have h0 : VEnvWf [] [] 0 0 .empty := ⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  simpa using h0.push_fresh as

theorem checkArg_flatOpt_resolve {Γ Γ' : List Ty} {inVD outVD : Nat}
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

theorem checkArgs_flatOpt_resolve {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hV : VEnvWf Γ Γ' inVD outVD inVE) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true →
    checkArgs Γ' (idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))) = true
  | [], (), _ => rfl
  | _ :: _, (a, as), hc => by
    dsimp only [checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [resolveEnvArgs, flatOptArgs, tupMapArg, idxArgs, checkArgs]
    rw [checkArg_flatOpt_resolve hV hc.1, checkArgs_flatOpt_resolve hV hc.2, Bool.true_and]

theorem checkArgs_optVarsToArgs_tupWiden {Γ' : List Ty} :
    (ts : List Ty) → (bs : List Bool) → (ks : Tup K (filterTys ts bs)) →
    LevelsWf Γ' ks → checkArgs Γ' (idxArgs Γ'.length (optVarsToArgs (tupWiden ts bs ks))) = true
  | [], _, (), _ => rfl
  | t :: ts, [], (k, ks), ⟨hk, hks⟩ => by
    rw [tupWiden_nil_eq (k, ks) k ks rfl]
    dsimp only [optVarsToArgs, flatOptArg, idxArgs, checkArgs]
    rw [hk, checkArgs_optVarsToArgs_tupWiden ts [] ks hks]; rfl
  | t :: ts, true :: bs, (k, ks), ⟨hk, hks⟩ => by
    rw [tupWiden_true_eq (k, ks) k ks rfl]
    dsimp only [optVarsToArgs, flatOptArg, idxArgs, checkArgs]
    rw [hk, checkArgs_optVarsToArgs_tupWiden ts bs ks hks]; rfl
  | t :: ts, false :: bs, ks, hks => by
    rw [tupWiden_false_eq ks ks rfl]
    dsimp only [optVarsToArgs, flatOptArg, idxArgs, checkArgs]
    exact checkArgs_optVarsToArgs_tupWiden ts bs ks hks

/-- Semantic value agreement for `OptArg K` environments (`none` slots carry no claim). -/
@[expose] def VEnvOk (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × OptArg K t)) (vs vs' : List ((t : Ty) × Val t)) : Prop :=
  Γ.length = inVD ∧ CtxTypes Γ vs ∧ Γ'.length = outVD ∧ CtxTypes Γ' vs' ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ ow : OptArg K t, inVE.find? (inVD - 1 - idx) = some ⟨t, ow⟩ ∧
      ∀ w : Arg K t, ow = some w →
        checkArg Γ' t (idxArg outVD w) = true ∧
        (denoteArg vs' (idxArg outVD w)).map Arg.val = lookupV vs t idx

theorem VEnvOk.wf {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') : VEnvWf Γ Γ' inVD outVD inVE :=
  ⟨hV.1, hV.2.2.1, fun t idx hi hget =>
    let ⟨ow, hf, how⟩ := hV.2.2.2.2 t idx hi hget
    ⟨ow, hf, fun w hw => (how w hw).1⟩⟩

theorem VEnvOk.cons {Γ Γ' : List Ty} {inVD outVD : Nat}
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
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨ow, ?_, fun w hw => ?_⟩
    · rw [show inVD + 1 - 1 - 0 = inVD by omega, Trie.find?_insert_self]
    · obtain ⟨hc, hd⟩ := how w hw
      refine ⟨hc, ?_⟩
      dsimp only [lookupV, listGet?]; rw [PassFlatKit.castTy_self]; exact hd
  | succ i =>
    dsimp only [listGet?] at hget; simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    obtain ⟨ow', hf', how'⟩ := hV.2.2.2.2 t' i hi hget
    have hne : inVD - 1 - i ≠ inVD := by have := hV.1; omega
    refine ⟨ow', ?_, how'⟩
    rw [show inVD + 1 - 1 - (i + 1) = inVD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
    exact hf'

theorem VEnvOk.extend_out {Γ Γ' Γc : List Ty} {inVD : Nat}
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

theorem VEnvOk.push_someArgs {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (args' : Tup (Arg Val) ts) →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    checkArgs Γ' (idxArgs outVD args) = true →
    denoteArgs vs' (idxArgs outVD args) = some args' →
    VEnvOk (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (someArgsToOpt args)) (pushTup (vals args') vs) vs'
  | [], (), (), hV, _, _ => hV
  | _ :: ts, (a, args), (a', args'), hV, hc, hd => by
    dsimp only [idxArgs, checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [idxArgs, denoteArgs] at hd
    cases hda : denoteArg vs' (idxArg outVD a) with
    | none => rw [hda] at hd; cases hd
    | some av =>
      simp only [hda] at hd
      cases hdr : denoteArgs vs' (idxArgs outVD args) with
      | none => simp only [hdr] at hd; cases hd
      | some ar =>
        simp only [hdr] at hd; injection hd with hd; injection hd with h1 h2; subst h1; subst h2
        dsimp only [vals, pushTup, pushTypes, someArgsToOpt, insertTupEnv]
        have hV' := hV.cons (some a) av.val fun _ h => by
          injection h with h; subst h; exact ⟨hc.1, congrArg (Option.map Arg.val) hda⟩
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
          VEnvOk.push_someArgs args ar hV' hc.2 hdr

theorem VEnvOk.push_someVars {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)} :
    {ts : List Ty} → (ks : Tup K ts) → (xs : Tup Val ts) →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' → LevelsAt Γ' vs' ks xs →
    VEnvOk (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (someVarsToOpt ks)) (pushTup xs vs) vs'
  | [], (), (), hV, _ => hV
  | _ :: ts, (k, ks), (x, xs), hV, ⟨hc, hd, hks⟩ => by
    dsimp only [pushTypes, pushTup, someVarsToOpt, insertTupEnv]
    have hV' := hV.cons (some (.var k)) x fun _ h => by
      injection h with h; subst h; exact ⟨hV.2.2.1 ▸ hc, hV.2.2.1 ▸ hd⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvOk.push_someVars ks xs hV' hks

theorem VEnvOk.push_fresh {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ts : List Ty} (xs : Tup Val ts) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs') :
    VEnvOk (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels ts outVD)))
      (pushTup xs vs) (pushTup xs vs') := by
  have hV0 : VEnvOk Γ Γ' inVD Γ'.length inVE vs vs' := hV.2.2.1 ▸ hV
  have hV1 : VEnvOk Γ (pushTypes ts Γ') inVD (outVD + ts.length) inVE vs (pushTup xs vs') := by
    simpa [length_pushTypes, hV.2.2.1] using
      hV0.extend_out (ctxTypes_pushTup hV.2.2.2.1 xs)
        (PassFlatKit.LvlExtends.pushTypes_right ts Γ')
        (PassFlatKit.LvlExtends.pushTup_right xs vs')
  exact hV1.push_someVars (Tup.levels ts outVD) xs (hV.2.2.1 ▸ LevelsAt.of_pushTup hV.2.2.2.1 xs)

theorem VEnvOk.push_widen {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)} :
    (ts : List Ty) → (bs : List Bool) → (ks : Tup K (filterTys ts bs)) → (xs : Tup Val ts) →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' → LevelsAt Γ' vs' ks (tupSelectVals ts bs xs) →
    VEnvOk (pushTypes ts Γ) Γ' (inVD + ts.length) outVD
      (insertTupEnv inVD inVE (tupWiden ts bs ks)) (pushTup xs vs) vs'
  | [], _, (), (), hV, _ => hV
  | t :: ts, [], (k, ks), (x, xs), hV, hlat => by
    rw [tupSelectVals_nil_mask] at hlat; rcases hlat with ⟨hc, hd, hks⟩
    rw [tupWiden_nil_eq (k, ks) k ks rfl]; dsimp only [pushTypes, pushTup, insertTupEnv]
    have hV' := hV.cons (some (.var k)) x fun _ h => by
      injection h with h; subst h; exact ⟨hV.2.2.1 ▸ hc, hV.2.2.1 ▸ hd⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvOk.push_widen ts [] ks xs hV' hks
  | t :: ts, true :: bs, (k, ks), (x, xs), hV, hlat => by
    rw [tupSelectVals_true] at hlat; rcases hlat with ⟨hc, hd, hks⟩
    rw [tupWiden_true_eq (k, ks) k ks rfl]; dsimp only [pushTypes, pushTup, insertTupEnv]
    have hV' := hV.cons (some (.var k)) x fun _ h => by
      injection h with h; subst h; exact ⟨hV.2.2.1 ▸ hc, hV.2.2.1 ▸ hd⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvOk.push_widen ts bs ks xs hV' hks
  | t :: ts, false :: bs, ks, (x, xs), hV, hlat => by
    rw [tupSelectVals_false] at hlat
    rw [tupWiden_false_eq ks ks rfl]; dsimp only [pushTypes, pushTup, insertTupEnv]
    have hV' := hV.cons (t := t) none x (fun _ h => by cases h)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      VEnvOk.push_widen ts bs ks xs hV' hlat

theorem VEnvOk.init {as : List Ty} (xs : Tup Val as) :
    VEnvOk (pushTypes as []) (pushTypes as []) as.length as.length
      (insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0)))
      (pushTup xs []) (pushTup xs []) := by
  have h0 : VEnvOk [] [] 0 0 .empty [] [] :=
    ⟨rfl, .nil, rfl, .nil, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  simpa using h0.push_fresh xs

theorem denoteArgs_tupSelectArgs_optVarsToArgs_tupWiden {Γ' : List Ty}
    {vs' : List ((t : Ty) × Val t)} :
    (ts : List Ty) → (sub sup : List Bool) → maskSubset ts sub sup = true →
    (ks : Tup K (filterTys ts sup)) → (xs : Tup Val ts) →
    LevelsAt Γ' vs' ks (tupSelectVals ts sup xs) →
    ∃ a' : Tup (Arg Val) (filterTys ts sub),
      denoteArgs vs'
        (idxArgs Γ'.length (tupSelectArgs ts sub (optVarsToArgs (tupWiden ts sup ks)))) =
          some a' ∧
      vals a' = tupSelectVals ts sub xs
  | [], _, _, _, (), (), _ => ⟨(), rfl, rfl⟩
  | t :: ts, sub, [], hsub, (k, ks), (x, xs), hlat => by
    rw [tupSelectVals_nil_mask] at hlat; rcases hlat with ⟨_, hd, hks⟩
    rw [tupWiden_nil_eq (k, ks) k ks rfl]; dsimp only [optVarsToArgs, flatOptArg]
    have hsub' : maskSubset ts sub.tail [] = true := by
      cases sub with | nil => exact hsub | cons b bs => simpa [maskSubset] using hsub
    obtain ⟨ar, hdar, hvr⟩ :=
      denoteArgs_tupSelectArgs_optVarsToArgs_tupWiden ts sub.tail [] hsub' ks xs hks
    cases sub with
    | nil =>
      cases hda : denoteArg vs' (idxArg Γ'.length (.var k)) with
      | none => rw [hda] at hd; cases hd
      | some av =>
        rw [hda] at hd; injection hd with hv
        rw [tupSelectArgs_nil_mask, tupSelectVals_nil_mask]
        exact ⟨(av, ar), denoteArgs_cons vs' hda hdar, Prod.ext hv hvr⟩
    | cons b bs =>
      cases b with
      | true =>
        cases hda : denoteArg vs' (idxArg Γ'.length (.var k)) with
        | none => rw [hda] at hd; cases hd
        | some av =>
          rw [hda] at hd; injection hd with hv
          rw [tupSelectArgs_true, tupSelectVals_true]
          exact ⟨(av, ar), denoteArgs_cons vs' hda hdar, Prod.ext hv hvr⟩
      | false =>
        rw [tupSelectArgs_false, tupSelectVals_false]; exact ⟨ar, hdar, hvr⟩
  | t :: ts, sub, true :: sup, hsub, (k, ks), (x, xs), hlat => by
    rw [tupSelectVals_true] at hlat; rcases hlat with ⟨_, hd, hks⟩
    rw [tupWiden_true_eq (k, ks) k ks rfl]; dsimp only [optVarsToArgs, flatOptArg]
    have hsub' : maskSubset ts sub.tail sup = true := by
      cases sub with | nil => exact hsub | cons b bs => simpa [maskSubset] using hsub
    obtain ⟨ar, hdar, hvr⟩ :=
      denoteArgs_tupSelectArgs_optVarsToArgs_tupWiden ts sub.tail sup hsub' ks xs hks
    cases sub with
    | nil =>
      cases hda : denoteArg vs' (idxArg Γ'.length (.var k)) with
      | none => rw [hda] at hd; cases hd
      | some av =>
        rw [hda] at hd; injection hd with hv
        rw [tupSelectArgs_nil_mask, tupSelectVals_nil_mask]
        exact ⟨(av, ar), denoteArgs_cons vs' hda hdar, Prod.ext hv hvr⟩
    | cons b bs =>
      cases b with
      | true =>
        cases hda : denoteArg vs' (idxArg Γ'.length (.var k)) with
        | none => rw [hda] at hd; cases hd
        | some av =>
          rw [hda] at hd; injection hd with hv
          rw [tupSelectArgs_true, tupSelectVals_true]
          exact ⟨(av, ar), denoteArgs_cons vs' hda hdar, Prod.ext hv hvr⟩
      | false =>
        rw [tupSelectArgs_false, tupSelectVals_false]; exact ⟨ar, hdar, hvr⟩
  | t :: ts, sub, false :: sup, hsub, ks, (x, xs), hlat => by
    rw [tupSelectVals_false] at hlat
    rw [tupWiden_false_eq ks ks rfl]; dsimp only [optVarsToArgs, flatOptArg]
    cases sub with
    | nil => simp [maskSubset] at hsub
    | cons b bs =>
      cases b with
      | true => simp [maskSubset] at hsub
      | false =>
        rw [tupSelectArgs_false, tupSelectVals_false]
        exact denoteArgs_tupSelectArgs_optVarsToArgs_tupWiden ts bs sup
          (by simpa [maskSubset] using hsub) ks xs hlat

/-- Every `none` variable slot below `inVD` in `inVE` is absent from liveness set `s`. -/
@[expose] def NoneDeadFlat (s : Trie Unit) (inVD : Nat)
    (inVE : Trie ((t : Ty) × OptArg K t)) : Prop :=
  ∀ (lvl : Nat) (t : Ty), lvl < inVD →
    inVE.find? lvl = some ⟨t, none⟩ → (s.find? lvl).isSome = false

theorem NoneDeadFlat.sub {s₁ s₂ : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    (hsub : TrieSub s₁ s₂) (hnd : NoneDeadFlat s₂ inVD inVE) :
    NoneDeadFlat s₁ inVD inVE := by
  intro lvl t hlt hf
  cases h : (s₁.find? lvl).isSome with
  | false => rfl
  | true => have h2 := hsub lvl h; rw [hnd lvl t hlt hf] at h2; cases h2

theorem NoneDeadFlat.cons_some {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hnd : NoneDeadFlat s inVD inVE)
    {t : Ty} (w : Arg K t) :
    NoneDeadFlat s (inVD + 1) (inVE.insert inVD ⟨t, some w⟩) := by
  intro lvl t' hlt hf
  by_cases heq : lvl = inVD
  · subst heq; rw [Trie.find?_insert_self] at hf; cases hf
  · rw [Trie.find?_insert_ne _ _ heq] at hf; exact hnd lvl t' (by omega) hf

theorem NoneDeadFlat.cons_none {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} (hnd : NoneDeadFlat s inVD inVE)
    {t : Ty} (hdead : (s.find? inVD).isSome = false) :
    NoneDeadFlat s (inVD + 1) (inVE.insert inVD ⟨t, none⟩) := by
  intro lvl t' hlt hf
  by_cases heq : lvl = inVD
  · subst heq; exact hdead
  · rw [Trie.find?_insert_ne _ _ heq] at hf; exact hnd lvl t' (by omega) hf

theorem NoneDeadFlat.push_someArgs {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} :
    {ts : List Ty} → (args : Tup (Arg K) ts) → NoneDeadFlat s inVD inVE →
    NoneDeadFlat s (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
  | [], (), hnd => hnd
  | _ :: ts, (a, args), hnd => by
    dsimp only [someArgsToOpt, insertTupEnv]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      NoneDeadFlat.push_someArgs args (hnd.cons_some a)

theorem NoneDeadFlat.push_someVars {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} :
    {ts : List Ty} → (ks : Tup K ts) → NoneDeadFlat s inVD inVE →
    NoneDeadFlat s (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt ks))
  | [], (), hnd => hnd
  | _ :: ts, (k, ks), hnd => by
    dsimp only [someVarsToOpt, insertTupEnv]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      NoneDeadFlat.push_someVars ks (hnd.cons_some (.var k))

theorem NoneDeadFlat.push_widen {s : Trie Unit} {inVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} :
    (ts : List Ty) → (bs : List Bool) → (ks : Tup K (filterTys ts bs)) →
    checkDeadMask inVD s ts bs = true → NoneDeadFlat s inVD inVE →
    NoneDeadFlat s (inVD + ts.length) (insertTupEnv inVD inVE (tupWiden ts bs ks))
  | [], _, (), _, hnd => hnd
  | t :: ts, [], (k, ks), hchk, hnd => by
    dsimp only [checkDeadMask] at hchk; simp only [Bool.and_eq_true] at hchk
    rw [tupWiden_nil_eq (k, ks) k ks rfl]; dsimp only [insertTupEnv]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      NoneDeadFlat.push_widen ts [] ks hchk.2 (hnd.cons_some (.var k))
  | t :: ts, true :: bs, (k, ks), hchk, hnd => by
    dsimp only [checkDeadMask] at hchk; simp only [Bool.and_eq_true] at hchk
    rw [tupWiden_true_eq (k, ks) k ks rfl]; dsimp only [insertTupEnv]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      NoneDeadFlat.push_widen ts bs ks hchk.2 (hnd.cons_some (.var k))
  | t :: ts, false :: bs, ks, hchk, hnd => by
    dsimp only [checkDeadMask] at hchk; simp only [Bool.and_eq_true, List.headD, Bool.false_or,
      Bool.not_eq_true'] at hchk
    rw [tupWiden_false_eq ks ks rfl]; dsimp only [insertTupEnv]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
      NoneDeadFlat.push_widen ts bs ks hchk.2 (hnd.cons_none hchk.1)

/-- `Arg` de Bruijn index membership in a de-Bruijn-level `Trie Unit` set. -/
@[expose] def ArgInTrie (nv : Nat) (s : Trie Unit) {t : Ty} : Arg K t → Prop
  | .imm _ => True
  | .var idx => idx < nv → (s.find? (nv - 1 - idx)).isSome = true

/-- Tuple lift of `ArgInTrie`. -/
@[expose] def ArgsInTrie (nv : Nat) (s : Trie Unit) : {ts : List Ty} → Tup (Arg K) ts → Prop
  | [], () => True
  | _ :: _, (a, as) => ArgInTrie nv s a ∧ ArgsInTrie nv s as

theorem ArgInTrie.mono {nv : Nat} {s₁ s₂ : Trie Unit} (hsub : TrieSub s₁ s₂)
    {t : Ty} {a : Arg K t} : ArgInTrie nv s₁ a → ArgInTrie nv s₂ a := by
  cases a with | imm _ => intro _; trivial | var _ => exact fun h hlt => hsub _ (h hlt)

theorem ArgsInTrie.mono {nv : Nat} {s₁ s₂ : Trie Unit} (hsub : TrieSub s₁ s₂) :
    {ts : List Ty} → {as : Tup (Arg K) ts} → ArgsInTrie nv s₁ as → ArgsInTrie nv s₂ as
  | [], (), _ => trivial
  | _ :: _, (_, _), ⟨h1, h2⟩ => ⟨h1.mono hsub, h2.mono hsub⟩

theorem argInTrie_addArgKey (nv : Nat) (s : Trie Unit) {t : Ty} (a : Arg K t) :
    ArgInTrie nv (addArgKey (levelArg nv a) s) a := by
  cases a with
  | imm _ => trivial
  | var idx => intro _; dsimp only [levelArg, addArgKey]; rw [Trie.find?_insert_self]; rfl

theorem argsInTrie_addArgKeys (nv : Nat) (s : Trie Unit) :
    {ts : List Ty} → (as : Tup (Arg K) ts) → ArgsInTrie nv (addArgKeys (levelArgs nv as) s) as
  | [], () => trivial
  | _ :: _, (a, as) =>
    ⟨argInTrie_addArgKey nv _ a,
     (argsInTrie_addArgKeys nv s as).mono (TrieSub.addArgKey _ _)⟩

theorem denoteArg_eq_of_checkArg_isSome {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hΓ : CtxTypes Γ vs) {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    ∃ a' : Arg Val t, denoteArg vs a = some a' :=
  Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hc)

theorem denoteArgs_eq_of_checkArgs_isSome {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hΓ : CtxTypes Γ vs) {ts : List Ty} {args : Tup (Arg K) ts} (hc : checkArgs Γ args = true) :
    ∃ args' : Tup (Arg Val) ts, denoteArgs vs args = some args' :=
  Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hc)

theorem denoteArg_flatOpt_resolve {Γ Γ' : List Ty} {inVD outVD : Nat}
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
        have hlt' : (idx : Nat) < inVD := hV.1 ▸ hlt
        have hlt2 : inVD - 1 - (idx : Nat) < inVD := by
          rw [Nat.sub_sub, Nat.add_comm]
          exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt') (Nat.zero_lt_succ _)
        have hdead := hnd (inVD - 1 - idx) t hlt2 hf
        rw [hdead] at hlive; cases hlive
      | some w =>
        dsimp only [flatOptArg]; rw [(how w rfl).2]
        dsimp only [denoteArg]
        cases lookupV vs t idx <;> rfl
  rw [hda] at hmap
  cases hd' : denoteArg vs' (idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))) with
  | none => rw [hd'] at hmap; cases hmap
  | some a₂ => rw [hd'] at hmap; injection hmap with hv; exact ⟨a₂, rfl, hv⟩

theorem denoteArgs_flatOpt_resolve {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {s : Trie Unit} (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hnd : NoneDeadFlat s inVD inVE) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true →
    ArgsInTrie inVD s args → (args₁ : Tup (Arg Val) ts) → denoteArgs vs args = some args₁ →
    ∃ args₂ : Tup (Arg Val) ts,
      denoteArgs vs' (idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))) = some args₂ ∧
      vals args₂ = vals args₁
  | [], (), _, _, (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), hc, ⟨ha, has⟩, (a₁, as₁), hd => by
    dsimp only [checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [denoteArgs] at hd
    cases hda : denoteArg vs a with
    | none => rw [hda] at hd; cases hd
    | some av =>
      simp only [hda] at hd
      cases hdas : denoteArgs vs as with
      | none => simp only [hdas] at hd; cases hd
      | some ar =>
        simp only [hdas] at hd; injection hd with hd; injection hd with h1 h2; subst h1; subst h2
        obtain ⟨a₂, ha₂, hv₂⟩ := denoteArg_flatOpt_resolve hV hnd hc.1 ha av hda
        obtain ⟨as₂, has₂, hvs₂⟩ := denoteArgs_flatOpt_resolve hV hnd hc.2 has ar hdas
        refine ⟨(a₂, as₂), ?_, ?_⟩
        · dsimp only [resolveEnvArgs, flatOptArgs, tupMapArg, idxArgs, denoteArgs]
          rw [ha₂, has₂]
        · dsimp only [vals]; rw [hv₂, hvs₂]


end RotImpl
end LeanQbe.T
