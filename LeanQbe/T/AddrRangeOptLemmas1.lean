module

public import LeanQbe.T.AddrRangeOpt
public import LeanQbe.T.PassFlatKit
public import LeanQbe.T.OptFlatPlanKit
import LeanQbe.T.AddrRangeOptLemmas0
import LeanQbe.T.OptFlatPlanKitLemmas
import LeanQbe.T.FlatDirectLemmas

/-!
# `TFlat` `callsOkTF` & `wfCheck` Preservation for `AddrRangeOpt` (`AddrRangeOptLemmas1`)

Proves context-extension invariants (`VExtends`, `VExtendsVal`), `callsOkTF` preservation
(`addrRangeOptFlatWith_callsOk`), syntactic output well-formedness (`ARVEnvWf`, `ARStepWf`,
`arStep_wf`, `applyARStep_wfCheck`), and `addrRangeOptFlatWith_wfCheck` /
`addrRangeOptFlat_wfCheck`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace AddrRangeOpt

open OptFlatPlanKit

theorem listGet?_lt_len {α : Type} (l : List α) {i : Nat} {x : α}
    (h : listGet? l i = some x) : i < l.length :=
  PassFlatKit.listGet?_lt_length h

theorem listGet?_self_none {α : Type} (l : List α) : listGet? l l.length = none :=
  PassFlatKit.listGet?_self_none l

theorem listGet?_some_of_lt {α : Type} (l : List α) {i : Nat}
    (hi : i < l.length) : ∃ x : α, listGet? l i = some x :=
  PassFlatKit.listGet?_some_of_lt hi

theorem tyDecEq_self (t : Ty) : (tyDecEq t t).decide = true := by
  rw [PassFlatKit.tyDecEq_self]; rfl

theorem ctxTypes_len_eq {α : Type} {f : α → Type}
    {Γ : List α} {vs : List ((a : α) × f a)} (h : CtxTypes Γ vs) : Γ.length = vs.length :=
  PassFlatKit.ctxTypes_len_eq h

theorem ctxTypes_pushTup {α : Type} {f : α → Type}
    {ts : List α} {Γ : List α} {vs : List ((a : α) × f a)}
    (h : CtxTypes Γ vs) (xs : Tup f ts) : CtxTypes (pushTypes ts Γ) (pushTup xs vs) :=
  PassFlatKit.ctxTypes_pushTup h xs

theorem ctxTypes_listGet?_some {α : Type} {f : α → Type}
    {Γ : List α} {vs : List ((a : α) × f a)} (hΓ : CtxTypes Γ vs)
    {idx : Nat} {a : α} (h : listGet? Γ idx = some a) :
    ∃ x : f a, listGet? vs idx = some ⟨a, x⟩ :=
  PassFlatKit.ctxTypes_listGet?_some hΓ h

theorem wf_cons {rs : List Ty} {ts : List Ty} {sig' : List (List Ty)}
    {b : TFlat rs} {bs : TBlocks rs sig'} {Γ : List Ty} {Δ : List (List Ty)}
    (h : (TBlocks.cons (ts := ts) b bs).wfCheck Γ Δ = true) :
    b.wfCheck (pushTypes ts Γ) Δ = true ∧ bs.wfCheck Γ Δ = true :=
  (Bool.and_eq_true _ _).mp h

abbrev VExtends (Γ₀ Γ₁ : List Ty) : Prop := PassFlatKit.LvlExtends Γ₀ Γ₁

theorem VExtends.refl (Γ : List Ty) : VExtends Γ Γ := PassFlatKit.LvlExtends.refl Γ

theorem VExtends.trans {Γ₀ Γ₁ Γ₂ : List Ty} (h1 : VExtends Γ₀ Γ₁) (h2 : VExtends Γ₁ Γ₂) :
    VExtends Γ₀ Γ₂ :=
  PassFlatKit.LvlExtends.trans h1 h2

theorem VExtends.cons_right (t : Ty) (Γ : List Ty) : VExtends Γ (t :: Γ) :=
  PassFlatKit.LvlExtends.cons_right t Γ

theorem VExtends.pushTypes_right (ts suf : List Ty) : VExtends suf (pushTypes ts suf) :=
  PassFlatKit.LvlExtends.pushTypes_right ts suf

theorem VExtends.append_left (suf Γ : List Ty) : VExtends Γ (suf ++ Γ) :=
  PassFlatKit.LvlExtends.append_right suf Γ

abbrev VExtendsVal {V : Ty → Type} (vs₀ vs₁ : List ((t : Ty) × V t)) : Prop :=
  PassFlatKit.LvlExtends vs₀ vs₁

theorem VExtendsVal.refl {V : Ty → Type} (vs : List ((t : Ty) × V t)) : VExtendsVal vs vs :=
  PassFlatKit.LvlExtends.refl vs

theorem VExtendsVal.trans {V : Ty → Type} {vs₀ vs₁ vs₂ : List ((t : Ty) × V t)}
    (h1 : VExtendsVal vs₀ vs₁) (h2 : VExtendsVal vs₁ vs₂) : VExtendsVal vs₀ vs₂ :=
  PassFlatKit.LvlExtends.trans h1 h2

theorem VExtendsVal.cons_right {V : Ty → Type} {t : Ty} (v : V t)
    (vs : List ((u : Ty) × V u)) : VExtendsVal vs (⟨t, v⟩ :: vs) :=
  PassFlatKit.LvlExtends.cons_right ⟨t, v⟩ vs

theorem VExtendsVal.pushTup_right {V : Ty → Type}
    {ts : List Ty} (xs : Tup V ts) (vs : List ((t : Ty) × V t)) :
    VExtendsVal vs (pushTup xs vs) :=
  PassFlatKit.LvlExtends.pushTup_right xs vs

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
      simp only [hk', ↓reduceIte, checkArg, hExt.2 k hk]
      exact hw
    · simp only [hk, ↓reduceIte, checkArg, listGet?_self_none] at hw
      cases hw

theorem checkArg_idxArg_cons {Γ' : List Ty} {u t : Ty} {w : Arg K t}
    (hw : checkArg Γ' t (idxArg Γ'.length w) = true) :
    checkArg (u :: Γ') t (idxArg (Γ'.length + 1) w) = true := by
  simpa [List.length_cons] using checkArg_idxArg_ext (VExtends.cons_right u Γ') hw

/-! ## 1. `callsOkTF` Preservation (`addrRangeOptFlatWith_callsOk`) -/

private theorem callsOkTF_applyARStep {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (next : Nat) (foldD : Bool) {ts : List Ty} (step : ARStep K ts)
    (inD : Nat) (inE : Trie ((t : Ty) × ARVal K t)) (outD : Nat)
    {k : TFlat rs} (hk : PassFlatKit.callsOkTF a x k) :
    PassFlatKit.callsOkTF a x ((applyARStep next foldD step inD inE outD).mk k) := by
  cases step with
  | elim _ | emit1 _ _ | rangeSubCmp _ _ _ _ _ _ | addrAddDisp _ _ _ _ _
  | addrShlDisp _ _ _ _ _ _ _ => exact hk
  | addrShl _ _ _ _ _ _ _ _ _ =>
    dsimp only [applyARStep]; split; exact hk; split <;> exact hk
  | addrPlain _ _ _ _ _ _ _ _ =>
    dsimp only [applyARStep]; split; exact hk; split <;> exact hk

mutual
private theorem addrRangeSweepFlat_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    (tf : TFlat rs) → (curD next : Nat) → (plan : LoopTree) →
    (inD : Nat) → (inE : Trie ((t : Ty) × ARVal K t)) → (outD : Nat) → (sameDepth : Bool) →
    PassFlatKit.callsOkTF a x tf →
    PassFlatKit.callsOkTF a x (addrRangeSweepFlat curD next plan tf inD inE outD sameDepth)
  | .let_ _ k, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat]
    exact callsOkTF_applyARStep next plan.foldDisp _ inD inE outD
      (addrRangeSweepFlat_callsOk k curD _ plan.step1 _ _ _ sd hc)
  | .roAddr _ k, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact addrRangeSweepFlat_callsOk k curD _ plan.step1 _ _ _ sd hc
  | .fnAddr _ k, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact addrRangeSweepFlat_callsOk k curD _ plan.step1 _ _ _ sd hc
  | .load _ _ k, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact addrRangeSweepFlat_callsOk k curD _ plan.step1 _ _ _ sd hc
  | .store _ _ k, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact addrRangeSweepFlat_callsOk k curD next plan.step1 inD inE outD sd hc
  | .call _ _ _ k _, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact ⟨hc.1, addrRangeSweepFlat_callsOk k curD _ plan.step1 _ _ _ sd hc.2⟩
  | .callTable _ _ _ _ k, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact ⟨hc.1, addrRangeSweepFlat_callsOk k curD _ plan.step1 _ _ _ sd hc.2⟩
  | .callInd _ _ _ k, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact addrRangeSweepFlat_callsOk k curD _ plan.step1 _ _ _ sd hc
  | .stackalloc _ _ _ body k, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact ⟨addrRangeSweepFlat_callsOk body curD _ plan.step2.1 _ _ _ sd hc.1,
      addrRangeSweepFlat_callsOk k curD _ plan.step2.2 _ _ _ sd hc.2⟩
  | .jnz c t e, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [PassFlatKit.callsOkTF] at hc
    dsimp only [addrRangeSweepFlat]
    cases (resolveEnvArg inD inE c).arOut with
    | imm b =>
      cases b with
      | true => exact addrRangeSweepFlat_callsOk t curD next plan.step2.1 inD inE outD sd hc.1
      | false => exact addrRangeSweepFlat_callsOk e curD next plan.step2.2 inD inE outD sd hc.2
    | var _ =>
      exact ⟨addrRangeSweepFlat_callsOk t curD next plan.step2.1 inD inE outD sd hc.1,
        addrRangeSweepFlat_callsOk e curD next plan.step2.2 inD inE outD sd hc.2⟩
  | .jump _ _, _, _, _, _, _, _, _, _ => trivial
  | .ret _, _, _, _, _, _, _, _, _ => trivial
  | .exit _ _, _, _, _, _, _, _, _, hc => hc
  | .hlt, _, _, _, _, _, _, _, _ => trivial
  | .group bodies k, curD, next, plan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepFlat, PassFlatKit.callsOkTF] at hc ⊢
    exact ⟨addrRangeSweepBFlat_callsOk bodies curD next plan.stepGroup.1 inD inE outD sd hc.1,
      addrRangeSweepFlat_callsOk k curD next plan.stepGroup.2 inD inE outD sd hc.2⟩
termination_by tf => sizeOf tf

private theorem addrRangeSweepBFlat_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    (curD next : Nat) → (bsPlan : LoopBlocks) →
    (inD : Nat) → (inE : Trie ((t : Ty) × ARVal K t)) → (outD : Nat) → (sameDepth : Bool) →
    PassFlatKit.callsOkBs a x tb →
    PassFlatKit.callsOkBs a x (addrRangeSweepBFlat curD next bsPlan tb inD inE outD sameDepth)
  | _, .nil, _, _, _, _, _, _, _, _ => trivial
  | _, .cons b bs, curD, next, bsPlan, inD, inE, outD, sd, hc => by
    dsimp only [addrRangeSweepBFlat, PassFlatKit.callsOkBs] at hc ⊢
    exact ⟨addrRangeSweepFlat_callsOk b _ _ bsPlan.stepCons.2.1 _ _ _ sd hc.1,
      addrRangeSweepBFlat_callsOk bs curD next bsPlan.stepCons.2.2 inD inE outD sd hc.2⟩
termination_by _ tb => sizeOf tb
end

/-- `AddrRangeOpt.addrRangeOptFlatWith` preserves `callsOkTF`. -/
theorem addrRangeOptFlatWith_callsOk (foldDisp : Bool) {allowed : List SigEntry}
    {exits : List Sym} {as rs : List Ty} (tf : TFlat rs)
    (hc : PassFlatKit.callsOkTF allowed exits tf) :
    PassFlatKit.callsOkTF allowed exits (addrRangeOptFlatWith foldDisp as tf) := by
  dsimp only [addrRangeOptFlatWith]
  split
  · exact addrRangeSweepFlat_callsOk tf 0 as.length _ as.length _ as.length foldDisp hc
  · exact hc

/-- `AddrRangeOpt.addrRangeOptFlat` preserves `callsOkTF`. -/
theorem addrRangeOptFlat_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (tf : TFlat rs) (hc : PassFlatKit.callsOkTF allowed exits tf) :
    PassFlatKit.callsOkTF allowed exits (addrRangeOptFlat as tf) :=
  addrRangeOptFlatWith_callsOk false tf hc

/-! ## 2. `wfCheck` Preservation (`addrRangeOptFlatWith_wfCheck`) -/

@[expose] def checkArgOut (Γ' : List Ty) (outD : Nat) {t : Ty} (a : Arg K t) : Bool :=
  checkArg Γ' t (idxArg outD a)

@[expose] def addrDefWf (Γ' : List Ty) (outD : Nat) {n : Nat} : AddrDef K n → Bool
  | .addVC x _ _ | .shlVC x _ _ _ _ => checkArgOut Γ' outD x
  | .addVV x _ y _ _ | .subVV x _ y _ _ | .shlAddVV x _ y _ _ _ _ | .shlSubVV x _ y _ _ _ _ =>
    checkArgOut Γ' outD x && checkArgOut Γ' outD y

@[expose] def arProvWf (Γ' : List Ty) (outD : Nat) : {t : Ty} → ARProv K t → Bool
  | .bool, none | .float _, _ | .pair _ _, _ => true
  | .bool, some cm => checkArgOut Γ' outD cm.lhs
  | .bits _, bp =>
    (match bp.addr? with | some ad => addrDefWf Γ' outD ad | none => true) &&
    (match bp.zext? with | some zd => checkArgOut Γ' outD zd.src | none => true)

@[expose] def arValWf (Γ' : List Ty) (outD : Nat) {t : Ty} (ar : ARVal K t) : Bool :=
  checkArgOut Γ' outD ar.out && arProvWf Γ' outD ar.prov

@[expose] def tupARWf (Γ' : List Ty) (outD : Nat) : {ts : List Ty} → Tup (ARVal K) ts → Bool
  | [], () => true | _ :: _, (a, as) => arValWf Γ' outD a && tupARWf Γ' outD as

@[expose] def argARWf (Γ' : List Ty) (outD : Nat) {t : Ty} : Arg (ARVal K) t → Bool
  | .imm _ => true | .var ar => arValWf Γ' outD ar

@[expose] def argsARWf (Γ' : List Ty) (outD : Nat) :
    {ts : List Ty} → Tup (Arg (ARVal K)) ts → Bool
  | [], () => true | _ :: _, (a, as) => argARWf Γ' outD a && argsARWf Γ' outD as

@[expose] def ARVEnvWf (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × ARVal K t)) : Prop :=
  Γ.length = inVD ∧ Γ'.length = outVD ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ ar : ARVal K t, inVE.find? (inVD - 1 - idx) = some ⟨t, ar⟩ ∧ arValWf Γ' outVD ar = true

theorem addrDefWf_ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc) {n : Nat}
    {ad : AddrDef K n} (h : addrDefWf Γ' Γ'.length ad = true) :
    addrDefWf Γc Γc.length ad = true := by
  cases ad with
  | addVC x _ _ | shlVC x _ _ _ _ => exact checkArg_idxArg_ext hExt h
  | addVV x _ y _ _ | subVV x _ y _ _ | shlAddVV x _ y _ _ _ _ | shlSubVV x _ y _ _ _ _ =>
    have h' := (Bool.and_eq_true _ _).mp h
    exact (Bool.and_eq_true _ _).mpr ⟨checkArg_idxArg_ext hExt h'.1, checkArg_idxArg_ext hExt h'.2⟩

theorem arProvWf_ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc) :
    {t : Ty} → {p : ARProv K t} → arProvWf Γ' Γ'.length p = true →
    arProvWf Γc Γc.length p = true
  | .bool, none, _ | .float _, _, _ | .pair _ _, _, _ => rfl
  | .bool, some _, h => checkArg_idxArg_ext hExt h
  | .bits _, bp, h => by
    dsimp only [arProvWf] at h ⊢; have ⟨ha, hz⟩ := (Bool.and_eq_true _ _).mp h
    refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
    · cases had : bp.addr? with
      | none => rfl | some ad => rw [had] at ha; exact addrDefWf_ext hExt ha
    · cases hzd : bp.zext? with
      | none => rfl | some _ => rw [hzd] at hz; exact checkArg_idxArg_ext hExt hz

theorem arValWf_ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc) {t : Ty} {ar : ARVal K t}
    (h : arValWf Γ' Γ'.length ar = true) : arValWf Γc Γc.length ar = true := by
  have ⟨ho, hp⟩ := (Bool.and_eq_true _ _).mp h
  exact (Bool.and_eq_true _ _).mpr ⟨checkArg_idxArg_ext hExt ho, arProvWf_ext hExt hp⟩

theorem tupARWf_ext {Γ' Γc : List Ty} (hExt : VExtends Γ' Γc) :
    {ts : List Ty} → {xs : Tup (ARVal K) ts} →
    tupARWf Γ' Γ'.length xs = true → tupARWf Γc Γc.length xs = true
  | [], (), _ => rfl
  | _ :: _, (_, _), h => by
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact (Bool.and_eq_true _ _).mpr ⟨arValWf_ext hExt h1, tupARWf_ext hExt h2⟩

theorem checkArgOut_fresh_self (Γ' : List Ty) (t : Ty) :
    checkArgOut (t :: Γ') (Γ'.length + 1) (t := t) (.var Γ'.length) = true := by
  have hlt : Γ'.length < Γ'.length + 1 := Nat.lt_succ_self _
  simp only [checkArgOut, idxArg, hlt, ↓reduceIte, checkArg, Nat.add_sub_cancel, Nat.sub_self,
    listGet?]
  cases h : tyDecEq t t with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne

theorem arValWf_fresh (Γ' : List Ty) (t : Ty) (next d : Nat) :
    arValWf (t :: Γ') (Γ'.length + 1) (t := t) (ARVal.fresh Γ'.length next d) = true := by
  have hc := checkArgOut_fresh_self Γ' t; cases t <;> exact (Bool.and_eq_true _ _).mpr ⟨hc, rfl⟩

theorem arValWf_ofImm (Γ' : List Ty) (outD : Nat) (t : Ty) (c : Val t) :
    arValWf Γ' outD (ARVal.ofImm c) = true := by cases t <;> rfl

theorem checkArgOut_arOut {Γ' : List Ty} {outD : Nat} {t : Ty} {a : Arg (ARVal K) t}
    (ha : argARWf Γ' outD a = true) : checkArgOut Γ' outD a.arOut = true := by
  cases a with | imm _ => rfl | var _ => exact ((Bool.and_eq_true _ _).mp ha).1

theorem arProvWf_arArg {Γ' : List Ty} {outD : Nat} {t : Ty} {a : Arg (ARVal K) t}
    (ha : argARWf Γ' outD a = true) : arProvWf Γ' outD a.arProv = true := by
  cases a with | imm _ => cases t <;> rfl | var _ => exact ((Bool.and_eq_true _ _).mp ha).2

theorem arValWf_toARVal {Γ' : List Ty} {outD : Nat} {t : Ty} {a : Arg (ARVal K) t}
    (ha : argARWf Γ' outD a = true) : arValWf Γ' outD a.toARVal = true := by
  cases a with | imm c => exact arValWf_ofImm Γ' outD t c | var _ => exact ha

theorem checkArgs_tupArOut {Γ' : List Ty} {outD : Nat} :
    {ts : List Ty} → {args : Tup (Arg (ARVal K)) ts} →
    argsARWf Γ' outD args = true → checkArgs Γ' (idxArgs outD (tupArOut args)) = true
  | [], (), _ => rfl
  | _ :: _, (_, _), ha => by
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ha
    exact (Bool.and_eq_true _ _).mpr ⟨checkArgOut_arOut h1, checkArgs_tupArOut h2⟩

private theorem addrDefWf_shiftDisp {Γ' : List Ty} {outD n : Nat} (c : BitVec n)
    {ad : AddrDef K n} (had : addrDefWf Γ' outD ad = true) :
    addrDefWf Γ' outD (ad.shiftDisp c) = true := by
  cases ad <;> exact had

theorem recordAddProv_wf {Γ' : List Ty} {outD n : Nat}
    {a b : Arg (ARVal K) (.bits n)}
    (ha : argARWf Γ' outD a = true) (hb : argARWf Γ' outD b = true) :
    ∀ ad, recordAddProv a b = some ad → addrDefWf Γ' outD ad = true := by
  have hao := checkArgOut_arOut ha; have hbo := checkArgOut_arOut hb
  have hap := ((Bool.and_eq_true _ _).mp (arProvWf_arArg ha)).1
  have hbp := ((Bool.and_eq_true _ _).mp (arProvWf_arArg hb)).1
  dsimp only [recordAddProv]
  intro ad had
  split at had; · cases had
  cases ha_im : a.arOut.imm? <;> cases hb_im : b.arOut.imm? <;> rw [ha_im, hb_im] at had
  · cases ha_ad : a.arProv.addr? with
    | none =>
      cases hb_ad : b.arProv.addr? with
      | none => rw [ha_ad, hb_ad] at had; injection had with heq; subst heq
                exact (Bool.and_eq_true _ _).mpr ⟨hao, hbo⟩
      | some ad2 =>
        rw [ha_ad, hb_ad] at had; rw [hb_ad] at hbp
        cases ad2 <;> dsimp only at had <;> injection had with heq <;> subst heq
        · exact (Bool.and_eq_true _ _).mpr ⟨hao, hbp⟩
        all_goals exact (Bool.and_eq_true _ _).mpr ⟨hao, hbo⟩
    | some ad1 =>
      rw [ha_ad] at hap
      cases hb_ad : b.arProv.addr? with
      | none =>
        rw [ha_ad, hb_ad] at had
        cases ad1 <;> dsimp only at had <;> injection had with heq <;> subst heq
        · exact (Bool.and_eq_true _ _).mpr ⟨hap, hbo⟩
        all_goals exact (Bool.and_eq_true _ _).mpr ⟨hao, hbo⟩
      | some ad2 =>
        rw [ha_ad, hb_ad] at had; rw [hb_ad] at hbp
        cases ad1 <;> cases ad2 <;> dsimp only at had
        all_goals (try (split at had)) <;> (injection had with heq; subst heq; first
          | exact (Bool.and_eq_true _ _).mpr ⟨hap, hbp⟩
          | exact (Bool.and_eq_true _ _).mpr ⟨hao, hbo⟩
          | exact (Bool.and_eq_true _ _).mpr ⟨hap, hbo⟩
          | exact (Bool.and_eq_true _ _).mpr ⟨hao, hbp⟩)
  · cases ha_ad : a.arProv.addr? with
    | none => rw [ha_ad] at had; injection had with heq; subst heq; exact hao
    | some _ =>
      rw [ha_ad] at had hap; injection had with heq; subst heq; exact addrDefWf_shiftDisp _ hap
  · cases hb_ad : b.arProv.addr? with
    | none => rw [hb_ad] at had; injection had with heq; subst heq; exact hbo
    | some _ =>
      rw [hb_ad] at had hbp; injection had with heq; subst heq; exact addrDefWf_shiftDisp _ hbp
  · cases had

theorem recordSubProv_wf {Γ' : List Ty} {outD n : Nat}
    {a b : Arg (ARVal K) (.bits n)}
    (ha : argARWf Γ' outD a = true) (hb : argARWf Γ' outD b = true) :
    ∀ ad, recordSubProv a b = some ad → addrDefWf Γ' outD ad = true := by
  have hao := checkArgOut_arOut ha; have hbo := checkArgOut_arOut hb
  have hap := ((Bool.and_eq_true _ _).mp (arProvWf_arArg ha)).1
  have hbp := ((Bool.and_eq_true _ _).mp (arProvWf_arArg hb)).1
  dsimp only [recordSubProv]
  intro ad had
  split at had; · cases had
  cases ha_im : a.arOut.imm? <;> cases hb_im : b.arOut.imm? <;> rw [ha_im, hb_im] at had
  · cases ha_ad : a.arProv.addr? with
    | none =>
      cases hb_ad : b.arProv.addr? with
      | none => rw [ha_ad, hb_ad] at had; injection had with heq; subst heq
                exact (Bool.and_eq_true _ _).mpr ⟨hao, hbo⟩
      | some ad2 =>
        rw [ha_ad, hb_ad] at had; rw [hb_ad] at hbp
        cases ad2 <;> dsimp only at had <;> injection had with heq <;> subst heq
        · exact (Bool.and_eq_true _ _).mpr ⟨hao, hbp⟩
        all_goals exact (Bool.and_eq_true _ _).mpr ⟨hao, hbo⟩
    | some ad1 =>
      rw [ha_ad] at hap
      cases hb_ad : b.arProv.addr? with
      | none =>
        rw [ha_ad, hb_ad] at had
        cases ad1 <;> dsimp only at had <;> injection had with heq <;> subst heq
        · exact (Bool.and_eq_true _ _).mpr ⟨hap, hbo⟩
        all_goals exact (Bool.and_eq_true _ _).mpr ⟨hao, hbo⟩
      | some ad2 =>
        rw [ha_ad, hb_ad] at had; rw [hb_ad] at hbp
        cases ad1 <;> cases ad2 <;> dsimp only at had
        all_goals (try (split at had)) <;> (injection had with heq; subst heq; first
          | exact (Bool.and_eq_true _ _).mpr ⟨hap, hbp⟩
          | exact (Bool.and_eq_true _ _).mpr ⟨hao, hbo⟩
          | exact (Bool.and_eq_true _ _).mpr ⟨hap, hbo⟩
          | exact (Bool.and_eq_true _ _).mpr ⟨hao, hbp⟩)
  · cases ha_ad : a.arProv.addr? with
    | none => rw [ha_ad] at had; injection had with heq; subst heq; exact hao
    | some _ =>
      rw [ha_ad] at had hap; injection had with heq; subst heq; exact addrDefWf_shiftDisp _ hap
  · cases had
  · cases had

theorem recordShlProv_wf {Γ' : List Ty} {outD n : Nat}
    {a b : Arg (ARVal K) (.bits n)} (ha : argARWf Γ' outD a = true) :
    ∀ ad, recordShlProv a b = some ad → addrDefWf Γ' outD ad = true := by
  have hao := checkArgOut_arOut ha
  have hap := ((Bool.and_eq_true _ _).mp (arProvWf_arArg ha)).1
  dsimp only [recordShlProv]
  intro ad had
  split at had; · cases had
  cases hb_im : b.arOut.imm? with
  | none => rw [hb_im] at had; cases had
  | some _ =>
    rw [hb_im] at had; dsimp only at had
    split at had
    · cases ha_ad : a.arProv.addr? with
      | none => rw [ha_ad] at had; injection had with heq; subst heq; exact hao
      | some ad1 =>
        rw [ha_ad] at had hap
        cases ad1 <;> dsimp only at had
        all_goals
          first
          | (injection had with heq; subst heq; exact hap)
          | (split at had
             · injection had with heq; subst heq; exact hap
             · cases had)
    · cases had

theorem recordZextProv_wf {Γ' : List Ty} {outD m n : Nat}
    {a : Arg (ARVal K) (.bits m)} (ha : argARWf Γ' outD a = true) :
    arProvWf Γ' outD (t := .bits n) (recordZextProv m n a) = true := by
  have hao := checkArgOut_arOut ha
  have haz := ((Bool.and_eq_true _ _).mp (arProvWf_arArg ha)).2
  dsimp only [recordZextProv]
  split
  · cases ha_z : a.arProv.zext? with
    | none => exact (Bool.and_eq_true _ _).mpr ⟨rfl, hao⟩
    | some _ => rw [ha_z] at haz; exact (Bool.and_eq_true _ _).mpr ⟨rfl, haz⟩
  · rfl

private theorem mkCmpImmFromArg_wf {Γ' : List Ty} {outD n : Nat} (o : CmpOp)
    {a : Arg (ARVal K) (.bits n)} (c : BitVec n) (ha : argARWf Γ' outD a = true) :
    checkArgOut Γ' outD (mkCmpImmFromArg o a c).lhs = true := by
  have hao := checkArgOut_arOut ha
  have haz := ((Bool.and_eq_true _ _).mp (arProvWf_arArg ha)).2
  dsimp only [mkCmpImmFromArg]
  cases ha_z : a.arProv.zext? with
  | none => exact hao
  | some zd =>
    rw [ha_z] at haz; dsimp only at haz ⊢
    cases hbw : (BitVec.setWidth n (BitVec.setWidth zd.m c) == c)
    · simp [hao]
    · simp [haz]

theorem recordCmpImmProv_wf {Γ' : List Ty} {outD w : Nat} (o : CmpOp)
    {a b : Arg (ARVal K) (.bits w)}
    (ha : argARWf Γ' outD a = true) (hb : argARWf Γ' outD b = true) :
    arProvWf Γ' outD (t := .bool) (recordCmpImmProv o a b) = true := by
  dsimp only [recordCmpImmProv]
  cases a.arOut.imm? <;> cases b.arOut.imm?
  · rfl
  · exact mkCmpImmFromArg_wf o _ ha
  · exact mkCmpImmFromArg_wf o.swap _ hb
  · exact mkCmpImmFromArg_wf o _ ha

theorem ARVEnvWf_cons {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} (hV : ARVEnvWf Γ Γ' inVD outVD inVE)
    {t : Ty} {ar : ARVal K t} (har : arValWf Γ' outVD ar = true) :
    ARVEnvWf (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, ar⟩) := by
  refine ⟨by rw [List.length_cons, hV.1], hV.2.1, fun t' idx hi hget => ?_⟩
  cases idx with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨ar, ?_, har⟩
    rw [show inVD + 1 - 1 - 0 = inVD by omega, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hget
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    obtain ⟨ar', hf', har'⟩ := hV.2.2 t' i hi hget
    have hne : inVD - 1 - i ≠ inVD := by have := hV.1; omega
    refine ⟨ar', ?_, har'⟩
    rw [show inVD + 1 - 1 - (i + 1) = inVD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
    exact hf'

theorem ARVEnvWf_extend_out {Γ Γ' Γc : List Ty} {inVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} (hV : ARVEnvWf Γ Γ' inVD Γ'.length inVE)
    (hExt : VExtends Γ' Γc) : ARVEnvWf Γ Γc inVD Γc.length inVE := by
  refine ⟨hV.1, rfl, fun t idx hi hget => ?_⟩
  obtain ⟨ar, hf, har⟩ := hV.2.2 t idx hi hget
  exact ⟨ar, hf, arValWf_ext hExt (hV.2.1 ▸ har)⟩

theorem ARVEnvWf_insertTupEnv {Γ Γ'' : List Ty} {inVD outD' : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} (hV : ARVEnvWf Γ Γ'' inVD outD' inVE) :
    {ts : List Ty} → {res : Tup (ARVal K) ts} → tupARWf Γ'' outD' res = true →
    ARVEnvWf (pushTypes ts Γ) Γ'' (inVD + ts.length) outD' (insertTupEnv inVD inVE res)
  | [], (), _ => hV
  | _ :: ts, (_, _), h => by
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    dsimp only [pushTypes, insertTupEnv]
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm inVD ts.length 1]
    exact ARVEnvWf_insertTupEnv (ARVEnvWf_cons hV h1) h2

theorem tupARWf_freshARVals (d : Nat) :
    (ts : List Ty) → (Γ' : List Ty) → (next : Nat) →
    tupARWf (pushTypes ts Γ') (Γ'.length + ts.length)
      (freshARVals d ts (Tup.levels ts Γ'.length) next) = true
  | [], _, _ => rfl
  | t :: ts, Γ', next => by
    dsimp only [pushTypes, Tup.levels, freshARVals, tupFreshWith, tupARWf]
    have hlen : (pushTypes ts (t :: Γ')).length = Γ'.length + (t :: ts).length := by
      rw [PassFlatKit.pushTypes_length, List.length_cons, List.length_cons]; omega
    have hhead : arValWf (pushTypes ts (t :: Γ')) (Γ'.length + (t :: ts).length)
        (ARVal.fresh (t := t) Γ'.length next d) = true := by
      rw [← hlen]
      exact arValWf_ext (VExtends.pushTypes_right ts (t :: Γ')) (arValWf_fresh Γ' t next d)
    have htail : tupARWf (pushTypes ts (t :: Γ')) (Γ'.length + (t :: ts).length)
        (freshARVals d ts (Tup.levels ts (Γ'.length + 1)) (next + 1)) = true := by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using
        tupARWf_freshARVals d ts (t :: Γ') (next + 1)
    exact (Bool.and_eq_true _ _).mpr ⟨hhead, htail⟩

theorem ARVEnvWf_pushTup_fresh {Γ Γ' : List Ty} {inVD outVD next d : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)}
    (ts : List Ty) (hV : ARVEnvWf Γ Γ' inVD outVD inVE) :
    ARVEnvWf (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
      (insertTupEnv inVD inVE (freshARVals d ts (Tup.levels ts outVD) next)) := by
  obtain rfl : outVD = Γ'.length := hV.2.1.symm
  have hLen'' : (pushTypes ts Γ').length = Γ'.length + ts.length := by
    rw [PassFlatKit.pushTypes_length, Nat.add_comm]
  have hV0 : ARVEnvWf Γ (pushTypes ts Γ') inVD (Γ'.length + ts.length) inVE :=
    hLen'' ▸ ARVEnvWf_extend_out hV (VExtends.pushTypes_right ts Γ')
  exact ARVEnvWf_insertTupEnv hV0 (tupARWf_freshARVals d ts Γ' next)

private theorem ARVEnvWf_init (as : List Ty) :
    ARVEnvWf (pushTypes as []) (pushTypes as []) as.length as.length
      (initEnv (fun x next => ARVal.fresh x next 0) as) := by
  have h0 : ARVEnvWf [] [] 0 0 .empty := ⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  simpa [initEnv] using ARVEnvWf_pushTup_fresh (d := 0) (next := 0) as h0

theorem argsARWf_resolveEnvArgs {Γ Γ' : List Ty} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} (hV : ARVEnvWf Γ Γ' inVD outVD inVE) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true →
    argsARWf Γ' outVD (resolveEnvArgs inVD inVE args) = true
  | [], (), _ => rfl
  | t :: _, (a, _), hc => by
    dsimp only [checkArgs] at hc; have ⟨ha, has⟩ := (Bool.and_eq_true _ _).mp hc
    dsimp only [resolveEnvArgs, argsARWf]
    refine (Bool.and_eq_true _ _).mpr ⟨?_, argsARWf_resolveEnvArgs hV has⟩
    cases a with
    | imm _ => rfl
    | var idx =>
      dsimp only [checkArg] at ha; dsimp only [resolveEnvArg, lookupEnv]
      cases hget : listGet? Γ idx with
      | none => rw [hget] at ha; cases ha
      | some t' =>
        rw [hget] at ha
        have heq : t' = t := by
          cases hdec : tyDecEq t' t with
          | isTrue h => exact h
          | isFalse _ =>
            exfalso
            have h' : (match tyDecEq t' t with | isTrue _ => true | isFalse _ => false) = true :=
              ha
            rw [hdec] at h'; exact Bool.false_ne_true h'
        subst heq
        obtain ⟨ar, hfind, har⟩ := hV.2.2 t' idx (listGet?_lt_len Γ hget) hget
        rw [hfind]; dsimp only; rw [PassFlatKit.castTy_self]; exact har

private theorem tupARWf_wrapKept (d next : Nat) {Γ' : List Ty}
    {sig ts : List Ty} (code : OpCode sig ts) {args : Tup (Arg (ARVal K)) sig}
    (ha : argsARWf Γ' Γ'.length args = true) :
    tupARWf (pushTypes ts Γ') (Γ'.length + ts.length)
      (wrapKept d next code args (Tup.levels ts Γ'.length)) = true := by
  have hsingle : ∀ (t : Ty) (p : ARProv K t) (hp : arProvWf (t :: Γ') (Γ'.length + 1) p = true),
      tupARWf (t :: Γ') (Γ'.length + 1)
        (ts := [t]) (⟨.var Γ'.length, .var next, d, p⟩, ()) = true := fun t p hp =>
    (Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨checkArgOut_fresh_self Γ' t, hp⟩, rfl⟩
  have hadd : ∀ {n : Nat} (p : Option (AddrDef K n)),
      (∀ ad, p = some ad → addrDefWf Γ' Γ'.length ad = true) →
      tupARWf (.bits n :: Γ') (Γ'.length + 1)
        (ts := [.bits n]) (⟨.var Γ'.length, .var next, d, { addr? := p }⟩, ()) = true := by
    intro n p hp
    refine hsingle (.bits n) { addr? := p } ((Bool.and_eq_true _ _).mpr ⟨?_, rfl⟩)
    cases h : p with
    | none => rfl
    | some ad => exact addrDefWf_ext (VExtends.cons_right _ Γ') (hp ad h)
  have hprov : ∀ (t : Ty) (p : ARProv K t), arProvWf Γ' Γ'.length p = true →
      tupARWf (t :: Γ') (Γ'.length + 1)
        (ts := [t]) (⟨.var Γ'.length, .var next, d, p⟩, ()) = true := fun t p hp =>
    hsingle t p (arProvWf_ext (VExtends.cons_right _ Γ') hp)
  cases code with
  | add t =>
    cases t with
    | bits _ =>
      rcases args with ⟨a, b, ⟨⟩⟩
      exact hadd _ (recordAddProv_wf ((Bool.and_eq_true _ _).mp ha).1
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1)
    | bool | float _ | pair _ _ => exact tupARWf_freshARVals d _ Γ' next
  | sub t =>
    cases t with
    | bits _ =>
      rcases args with ⟨a, b, ⟨⟩⟩
      exact hadd _ (recordSubProv_wf ((Bool.and_eq_true _ _).mp ha).1
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1)
    | bool | float _ | pair _ _ => exact tupARWf_freshARVals d _ Γ' next
  | shl t =>
    cases t with
    | bits _ =>
      rcases args with ⟨a, b, ⟨⟩⟩
      exact hadd _ (recordShlProv_wf ((Bool.and_eq_true _ _).mp ha).1)
    | bool | float _ | pair _ _ => exact tupARWf_freshARVals d _ Γ' next
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    exact hprov _ _ (recordZextProv_wf (m := m) (n := n) ((Bool.and_eq_true _ _).mp ha).1)
  | copy t =>
    cases t with
    | bits _ | bool =>
      rcases args with ⟨a, ⟨⟩⟩
      exact hprov _ _ (arProvWf_arArg ((Bool.and_eq_true _ _).mp ha).1)
    | float _ | pair _ _ => exact tupARWf_freshARVals d _ Γ' next
  | cmp o t₁ _ hm =>
    subst hm
    cases t₁ with
    | bits _ =>
      rcases args with ⟨a, b, ⟨⟩⟩
      exact hprov _ _ (recordCmpImmProv_wf o ((Bool.and_eq_true _ _).mp ha).1
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1)
    | bool | float _ | pair _ _ => exact tupARWf_freshARVals d _ Γ' next
  | not t =>
    cases t with
    | bool =>
      rcases args with ⟨a, ⟨⟩⟩
      have hwf := arProvWf_arArg ((Bool.and_eq_true _ _).mp ha).1
      refine hsingle _ _ ?_
      cases hp : a.arProv with
      | none => rfl
      | some _ => rw [hp] at hwf; exact checkArg_idxArg_ext (VExtends.cons_right _ Γ') hwf
    | bits _ | float _ | pair _ _ => exact tupARWf_freshARVals d _ Γ' next
  | _ => all_goals exact tupARWf_freshARVals d _ Γ' next

theorem tryAddrReassocOne_wf {Γ' : List Ty} {outD n : Nat}
    {a b : Arg (ARVal K) (.bits n)} (ha : argARWf Γ' outD a = true)
    (hb : argARWf Γ' outD b = true) {st : ARStep K [.bits n]}
    (hst : tryAddrReassocOne a b = some st) :
    match st with
    | .addrShl _ _ base inv iv _ _ _ _ =>
      checkArgOut Γ' outD base = true ∧ checkArgOut Γ' outD inv = true ∧
        checkArgOut Γ' outD iv = true
    | .addrPlain _ _ base inv iv _ _ _ =>
      checkArgOut Γ' outD base = true ∧ checkArgOut Γ' outD inv = true ∧
        checkArgOut Γ' outD iv = true
    | _ => False := by
  have hao := checkArgOut_arOut ha
  have hbp := ((Bool.and_eq_true _ _).mp (arProvWf_arArg hb)).1
  dsimp only [tryAddrReassocOne] at hst
  split at hst; · cases hst
  cases had : b.arProv.addr? with
  | none => rw [had] at hst; cases hst
  | some ad =>
    rw [had] at hst hbp
    cases ad with
    | addVC _ _ _ | shlVC _ _ _ _ _ => cases hst
    | addVV x _ y _ _ | shlAddVV x _ y _ _ _ _ =>
      have ⟨hx, hy⟩ := (Bool.and_eq_true _ _).mp hbp
      dsimp only at hst
      split at hst
      · injection hst with heq; subst heq; exact ⟨hao, hx, hy⟩
      · split at hst
        · injection hst with heq; subst heq; exact ⟨hao, hy, hx⟩
        · cases hst
    | subVV x _ y _ _ | shlSubVV x _ y _ _ _ _ =>
      have ⟨hx, hy⟩ := (Bool.and_eq_true _ _).mp hbp
      dsimp only at hst
      split at hst
      · injection hst with heq; subst heq; exact ⟨hao, hy, hx⟩
      · cases hst

theorem tryAddrSameDispOne_wf {Γ' : List Ty} {outD n : Nat}
    {a b : Arg (ARVal K) (.bits n)} (ha : argARWf Γ' outD a = true)
    (hb : argARWf Γ' outD b = true) {st : ARStep K [.bits n]}
    (hst : tryAddrSameDispOne a b = some st) :
    match st with
    | .addrAddDisp _ base scaled _ _ =>
      checkArgOut Γ' outD base = true ∧ checkArgOut Γ' outD scaled = true
    | .addrShlDisp _ base idx _ _ _ _ =>
      checkArgOut Γ' outD base = true ∧ checkArgOut Γ' outD idx = true
    | _ => False := by
  have hao := checkArgOut_arOut ha; have hbo := checkArgOut_arOut hb
  have hap := ((Bool.and_eq_true _ _).mp (arProvWf_arArg ha)).1
  have hbp := ((Bool.and_eq_true _ _).mp (arProvWf_arArg hb)).1
  dsimp only [tryAddrSameDispOne] at hst
  split at hst; · cases hst
  cases hbd : b.arProv.addr? with
  | none => rw [hbd] at hst; cases hst
  | some ad =>
    rw [hbd] at hst hbp
    cases ad with
    | shlVC _ _ _ _ _ =>
      dsimp only at hst
      split at hst
      · cases had : a.arProv.addr? with
        | none =>
          rw [had] at hst; dsimp only at hst
          split at hst
          · split at hst
            · split at hst
              · cases hst
              · injection hst with heq; subst heq; exact ⟨hao, hbo⟩
            · injection hst with heq; subst heq; exact ⟨hao, hbp⟩
          · cases hst
        | some ad1 =>
          rw [had] at hst hap
          cases ad1 <;> dsimp only at hst hap
          all_goals
            split at hst
            · split at hst
              · split at hst
                · cases hst
                · injection hst with heq; subst heq
                  first | exact ⟨hap, hbo⟩ | exact ⟨hao, hbo⟩
              · injection hst with heq; subst heq
                first | exact ⟨hap, hbp⟩ | exact ⟨hao, hbp⟩
            · cases hst
      · cases hst
    | addVC _ _ _ | addVV _ _ _ _ _ | subVV _ _ _ _ _ | shlAddVV _ _ _ _ _ _ _
    | shlSubVV _ _ _ _ _ _ _ => cases hst

theorem tryRangeStep_wf {Γ' : List Ty} {outVD d next : Nat} (isOr : Bool)
    {a b : Arg (ARVal K) .bool} (ha : argARWf Γ' outVD a = true)
    (_hb : argARWf Γ' outVD b = true) {st : ARStep K [.bool]}
    (hst : tryRangeStep isOr d next a b = some st) :
    match st with
    | .elim res => arValWf Γ' outVD res.1 = true
    | .emit1 op' wrap =>
      checkArgs Γ' (idxArgs outVD op'.args) = true ∧
      wrap (outVD, ()) = (ARVal.fresh outVD next d, ())
    | .rangeSubCmp _ _ x _ _ _ => checkArgOut Γ' outVD x = true
    | _ => False := by
  have hap := arProvWf_arArg ha
  dsimp only [tryRangeStep] at hst
  cases hp1 : a.arProv with
  | none => rw [hp1] at hst; cases hst
  | some c1 =>
    rw [hp1] at hap; dsimp only [arProvWf] at hap
    rcases c1 with ⟨w1, o1, lhs1, key1, imm1⟩
    cases hp2 : b.arProv with
    | none => rw [hp1, hp2] at hst; cases hst
    | some c2 =>
      rcases c2 with ⟨w2, o2, lhs2, key2, imm2⟩
      rw [hp1, hp2] at hst; dsimp only at hst
      split at hst
      · rename_i hweq; subst hweq; dsimp only at hst
        split at hst
        · cases hr1 : toRangeBound o1 imm1 with
          | none => rw [hr1] at hst; dsimp only at hst; cases hst
          | some _ =>
            cases hr2 : toRangeBound o2 imm2 with
            | none => rw [hr1, hr2] at hst; dsimp only at hst; cases hst
            | some _ =>
              rw [hr1, hr2] at hst; dsimp only at hst
              split at hst
              · split at hst
                all_goals
                  split at hst
                  · injection hst with heq; subst heq; exact arValWf_ofImm Γ' outVD .bool isOr
                  · split at hst
                    · injection hst with heq; subst heq
                      exact ⟨(Bool.and_eq_true _ _).mpr ⟨hap, rfl⟩, rfl⟩
                    · injection hst with heq; subst heq; exact hap
              · cases hst
        · cases hst
      · cases hst

private theorem checkArg_ext_outD {Γ' : List Ty} (suf : List Ty) {t : Ty} {a : Arg K t}
    (ha : checkArgOut Γ' Γ'.length a = true) :
    checkArg (suf ++ Γ') t (idxArg (Γ'.length + suf.length) a) = true := by
  simpa [List.length_append, Nat.add_comm suf.length] using
    checkArg_idxArg_ext (VExtends.append_left suf Γ') ha

private theorem checkArg_imm (Γ : List Ty) (t : Ty) (c : Val t) :
    checkArg Γ t (.imm c) = true := rfl

private theorem checkArg_var_top {t : Ty} (Γ : List Ty) :
    checkArg (t :: Γ) t (.var 0) = true := by
  dsimp only [checkArg, listGet?]
  cases h : tyDecEq t t with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne

private theorem checkArg_var_second {t0 t1 : Ty} (Γ : List Ty) :
    checkArg (t0 :: t1 :: Γ) t1 (.var 1) = true := by
  dsimp only [checkArg, listGet?]
  cases h : tyDecEq t1 t1 with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne

private theorem ARVEnvWf_push_suf_custom {Γ Γ' : List Ty} {inVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} (hV : ARVEnvWf Γ Γ' inVD Γ'.length inVE)
    (u : Ty) (suf : List Ty) {ar : ARVal K u}
    (har : arValWf (u :: (suf ++ Γ')) (Γ'.length + (suf.length + 1)) ar = true) :
    ARVEnvWf (u :: Γ) (u :: (suf ++ Γ')) (inVD + 1) (Γ'.length + (suf.length + 1))
      (inVE.insert inVD ⟨u, ar⟩) ∧
    VExtends Γ' (u :: (suf ++ Γ')) ∧
    (u :: (suf ++ Γ')).length = Γ'.length + (suf.length + 1) := by
  have hExt : VExtends Γ' (u :: (suf ++ Γ')) :=
    (VExtends.append_left suf Γ').trans (VExtends.cons_right u (suf ++ Γ'))
  have hLen : (u :: (suf ++ Γ')).length = Γ'.length + (suf.length + 1) := by
    simp [List.length_cons, List.length_append]; omega
  have hV0 : ARVEnvWf Γ (u :: (suf ++ Γ')) inVD (Γ'.length + (suf.length + 1)) inVE :=
    hLen ▸ ARVEnvWf_extend_out hV hExt
  exact ⟨ARVEnvWf_cons hV0 har, hExt, hLen⟩

private theorem ARVEnvWf_push_suf_fresh {Γ Γ' : List Ty} {inVD next d : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} (hV : ARVEnvWf Γ Γ' inVD Γ'.length inVE)
    (u : Ty) (suf : List Ty) :
    ARVEnvWf (u :: Γ) (u :: (suf ++ Γ')) (inVD + 1) (Γ'.length + (suf.length + 1))
      (inVE.insert inVD ⟨u, ARVal.fresh (t := u) (Γ'.length + suf.length) next d⟩) ∧
    VExtends Γ' (u :: (suf ++ Γ')) ∧
    (u :: (suf ++ Γ')).length = Γ'.length + (suf.length + 1) := by
  have har : arValWf (u :: (suf ++ Γ')) (Γ'.length + (suf.length + 1))
      (ARVal.fresh (t := u) (Γ'.length + suf.length) next d) = true := by
    simpa [List.length_append, Nat.add_assoc, Nat.add_comm suf.length] using
      arValWf_fresh (suf ++ Γ') u next d
  exact ARVEnvWf_push_suf_custom hV u suf har

/-- Step-level well-formedness contract decoupling `Op.arStep` from `applyARStep`. -/
private def ARStepWf (Γ' : List Ty) (outVD _next : Nat) : {ts : List Ty} → ARStep K ts → Prop
  | _, .elim res => tupARWf Γ' outVD res = true
  | ts, .emit1 op' wrap =>
    checkArgs Γ' (idxArgs outVD op'.args) = true ∧
    (outVD = Γ'.length →
      tupARWf (pushTypes ts Γ') (outVD + ts.length) (wrap (Tup.levels ts outVD)) = true)
  | _, .rangeSubCmp _ _ x _ _ _ => checkArgOut Γ' outVD x = true
  | _, .addrShl _ _ base inv iv _ _ _ _ | _, .addrPlain _ _ base inv iv _ _ _ =>
    checkArgOut Γ' outVD base = true ∧ checkArgOut Γ' outVD inv = true ∧
      checkArgOut Γ' outVD iv = true
  | _, .addrAddDisp _ base y _ _ | _, .addrShlDisp _ base y _ _ _ _ =>
    checkArgOut Γ' outVD base = true ∧ checkArgOut Γ' outVD y = true

private theorem tryRangeStep_arStepWf {Γ' : List Ty} {outVD outD next : Nat} (isOr : Bool)
    {a b : Arg (ARVal K) .bool} (ha : argARWf Γ' outVD a = true) (hb : argARWf Γ' outVD b = true)
    {st : ARStep K [.bool]} (hr : tryRangeStep isOr outD next a b = some st) :
    ARStepWf Γ' outVD next st := by
  have h := tryRangeStep_wf isOr ha hb hr
  cases st with
  | elim _ => exact (Bool.and_eq_true _ _).mpr ⟨h, rfl⟩
  | emit1 _ _ =>
    exact ⟨h.1, fun hLen => by
      subst hLen; dsimp only [Tup.levels]; rw [h.2]; exact tupARWf_freshARVals outD [.bool] Γ' next⟩
  | rangeSubCmp _ _ _ _ _ _ => exact h
  | _ => exact False.elim h

/-- `Op.arStep` produces a well-formed `ARStep` (decoupled from `applyARStep`). -/
private theorem arStep_wf {Γ' : List Ty} {outVD : Nat} (curD next : Nat) {ts : List Ty}
    (op : Op (ARVal K) ts) (sameDepth : Bool) (hArgs : argsARWf Γ' outVD op.args = true) :
    ARStepWf Γ' outVD next (op.arStep curD next sameDepth) := by
  rcases op with ⟨code, args⟩
  let outD := if code.isLicmPure then tupMaxDepth args else curD
  have hKept : ARStepWf Γ' outVD next
      (.emit1 ⟨code, tupArOut args⟩ (wrapKept outD next code args)) :=
    ⟨checkArgs_tupArOut hArgs, fun hLen => by
      subst hLen; exact tupARWf_wrapKept outD next code hArgs⟩
  cases code with
  | add t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      have ha := ((Bool.and_eq_true _ _).mp hArgs).1
      have hb := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hArgs).2).1
      dsimp only [Op.arStep]
      have hRe : ∀ {a₁ b₁} {st : ARStep K [.bits n]}, argARWf Γ' outVD a₁ = true →
          argARWf Γ' outVD b₁ = true → tryAddrReassocOne a₁ b₁ = some st →
          ARStepWf Γ' outVD next st := by
        intro a₁ b₁ st ha₁ hb₁ hst; have h := tryAddrReassocOne_wf ha₁ hb₁ hst
        cases st with
        | addrShl _ _ _ _ _ _ _ _ _ | addrPlain _ _ _ _ _ _ _ _ => exact h
        | _ => exact False.elim h
      have hSd : ∀ {a₁ b₁} {st : ARStep K [.bits n]}, argARWf Γ' outVD a₁ = true →
          argARWf Γ' outVD b₁ = true → tryAddrSameDispOne a₁ b₁ = some st →
          ARStepWf Γ' outVD next st := by
        intro a₁ b₁ st ha₁ hb₁ hst; have h := tryAddrSameDispOne_wf ha₁ hb₁ hst
        cases st with
        | addrAddDisp _ _ _ _ _ | addrShlDisp _ _ _ _ _ _ _ => exact h
        | _ => exact False.elim h
      split
      · rename_i st hloop
        split at hloop
        · cases hr1 : tryAddrReassocOne a b <;> rw [hr1] at hloop
          · exact hRe hb ha hloop
          · injection hloop with heq; subst heq; exact hRe ha hb hr1
        · cases hloop
      · split
        · rename_i st hsd
          split at hsd
          · cases hs1 : tryAddrSameDispOne a b <;> rw [hs1] at hsd
            · exact hSd hb ha hsd
            · injection hsd with heq; subst heq; exact hSd ha hb hs1
          · cases hsd
        · exact hKept
    | bool | float _ | pair _ _ => exact hKept
  | and t =>
    cases t with
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩
      have ha := ((Bool.and_eq_true _ _).mp hArgs).1
      have hb := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hArgs).2).1
      dsimp only [Op.arStep]
      split; · exact (Bool.and_eq_true _ _).mpr ⟨arValWf_ofImm Γ' outVD .bool false, rfl⟩
      split; · exact (Bool.and_eq_true _ _).mpr ⟨arValWf_toARVal hb, rfl⟩
      split; · exact (Bool.and_eq_true _ _).mpr ⟨arValWf_toARVal ha, rfl⟩
      cases hr : tryRangeStep false outD next a b with
      | none => exact ⟨checkArgs_tupArOut hArgs, fun hL => by
          subst hL; exact tupARWf_freshARVals outD [.bool] Γ' next⟩
      | some _ => exact tryRangeStep_arStepWf false ha hb hr
    | bits _ | float _ | pair _ _ => exact hKept
  | or t =>
    cases t with
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩
      have ha := ((Bool.and_eq_true _ _).mp hArgs).1
      have hb := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hArgs).2).1
      dsimp only [Op.arStep]
      split; · exact (Bool.and_eq_true _ _).mpr ⟨arValWf_ofImm Γ' outVD .bool true, rfl⟩
      split; · exact (Bool.and_eq_true _ _).mpr ⟨arValWf_toARVal hb, rfl⟩
      split; · exact (Bool.and_eq_true _ _).mpr ⟨arValWf_toARVal ha, rfl⟩
      cases hr : tryRangeStep true outD next a b with
      | none => exact ⟨checkArgs_tupArOut hArgs, fun hL => by
          subst hL; exact tupARWf_freshARVals outD [.bool] Γ' next⟩
      | some _ => exact tryRangeStep_arStepWf true ha hb hr
    | bits _ | float _ | pair _ _ => exact hKept
  | _ => all_goals exact hKept

/-- Single master `applyARStep` `wfCheck` lemma (`obtain rfl : outVD = Γ'.length`). -/
private theorem applyARStep_wfCheck {Γ Γ' : List Ty} {Δ : List (List Ty)}
    {inVD outVD next : Nat} {inVE : Trie ((t : Ty) × ARVal K t)}
    (hV : ARVEnvWf Γ Γ' inVD outVD inVE) {rs ts : List Ty}
    (foldD : Bool) (step : ARStep K ts) (hStep : ARStepWf Γ' outVD next step)
    {k : TFlat rs}
    (hk : ∀ {Γ'' : List Ty}, VExtends Γ' Γ'' →
      let res := applyARStep (rs := rs) next foldD step inVD inVE outVD
      Γ''.length = res.outDepth →
      ARVEnvWf (pushTypes ts Γ) Γ'' res.inDepth res.outDepth res.inEnv →
      k.wfCheck Γ'' Δ = true) :
    ((applyARStep (rs := rs) next foldD step inVD inVE outVD).mk k).wfCheck Γ' Δ = true := by
  obtain rfl : outVD = Γ'.length := hV.2.1.symm
  cases step with
  | elim res =>
    dsimp only [applyARStep]
    exact hk (VExtends.refl Γ') rfl (ARVEnvWf_insertTupEnv hV hStep)
  | emit1 op' wrap =>
    dsimp only [applyARStep, TFlat.wfCheck]
    have hExt := VExtends.pushTypes_right ts Γ'
    have hLen'' : (pushTypes ts Γ').length = Γ'.length + ts.length := by
      rw [PassFlatKit.pushTypes_length, Nat.add_comm]
    have hV0 : ARVEnvWf Γ (pushTypes ts Γ') inVD (Γ'.length + ts.length) inVE :=
      hLen'' ▸ ARVEnvWf_extend_out hV hExt
    exact (Bool.and_eq_true _ _).mpr
      ⟨hStep.1, hk hExt hLen'' (ARVEnvWf_insertTupEnv hV0 (hStep.2 rfl))⟩
  | rangeSubCmp w o x lo width outD =>
    have ⟨hV', hExt, hLen⟩ := ARVEnvWf_push_suf_fresh (next := next) (d := outD) hV .bool
      [Ty.bits w]
    dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      at hV' hExt hLen
    simp only [applyARStep, TFlat.wfCheck, pushTypes, Ty.mask, checkArgs, Bool.and_eq_true,
      Bool.and_true, op2, checkArg_var_top, checkArg_imm, true_and]
    exact ⟨hStep, hk hExt hLen hV'⟩
  | addrShl n isSub base inv iv ivD sh _ disp =>
    have ⟨hbase, hinv, hiv⟩ := hStep
    have hbase1 : checkArg (.bits n :: Γ') (.bits n) (idxArg (Γ'.length + 1) base) = true :=
      checkArg_ext_outD [.bits n] hbase
    cases hd0 : (disp == 0#n) with
    | true =>
      have ⟨hV', hExt, hLen⟩ := ARVEnvWf_push_suf_fresh (next := next) (d := ivD) hV (.bits n)
        [Ty.bits n, .bits n, .bits n]
      dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        at hV' hExt hLen
      dsimp only [applyARStep] at hk ⊢; simp only [hd0, ↓reduceIte] at hk ⊢
      simp only [TFlat.wfCheck, pushTypes, checkArgs, Bool.and_eq_true, Bool.and_true, op2,
        checkArg_var_top, checkArg_var_second, checkArg_imm, true_and]
      exact ⟨hinv, hbase1, checkArg_ext_outD [.bits n, .bits n] hiv, hk hExt hLen hV'⟩
    | false =>
      have ⟨hV', hExt, hLen⟩ := ARVEnvWf_push_suf_fresh (next := next) (d := ivD) hV (.bits n)
        [Ty.bits n, .bits n, .bits n, .bits n]
      dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        at hV' hExt hLen
      cases foldD <;> (
        dsimp only [applyARStep] at hk ⊢
        simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        simp only [TFlat.wfCheck, pushTypes, checkArgs, Bool.and_eq_true, Bool.and_true, op2,
          checkArg_var_top, checkArg_var_second, checkArg_imm, true_and]
        refine ⟨hinv, hbase1, ?_, hk hExt (by simp) hV'⟩
        first
        | exact checkArg_ext_outD [.bits n, .bits n, .bits n] hiv
        | exact checkArg_ext_outD [.bits n, .bits n] hiv)
  | addrPlain n isSub base inv iv invD ivD disp =>
    have ⟨hbase, hinv, hiv⟩ := hStep
    cases hd0 : (disp == 0#n) with
    | true =>
      have hc0 : checkArgOut (.bits n :: .bits n :: Γ') (Γ'.length + 2)
          (t := .bits n) (.var Γ'.length) = true := by
        simpa [checkArgOut, List.length_cons, Nat.add_assoc] using checkArg_idxArg_ext
          (VExtends.cons_right (.bits n) (.bits n :: Γ')) (checkArgOut_fresh_self Γ' (.bits n))
      have hiv' : checkArgOut (.bits n :: .bits n :: Γ') (Γ'.length + 2) iv = true :=
        checkArg_ext_outD [.bits n, .bits n] hiv
      have har : arValWf (.bits n :: ([Ty.bits n] ++ Γ')) (Γ'.length + ([Ty.bits n].length + 1))
          (t := .bits n) ⟨.var (Γ'.length + 1), .var next, ivD,
            { addr? := some (.addVV (.var Γ'.length) invD iv ivD 0#n) }⟩ = true := by
        simp only [arValWf, arProvWf, addrDefWf, Bool.and_eq_true, List.singleton_append,
          List.length_singleton]
        exact ⟨checkArgOut_fresh_self (.bits n :: Γ') (.bits n), ⟨hc0, hiv'⟩, trivial⟩
      have ⟨hV', hExt, hLen⟩ := ARVEnvWf_push_suf_custom hV (.bits n) [Ty.bits n] har
      dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        at hV' hExt hLen
      dsimp only [applyARStep] at hk ⊢; simp only [hd0, ↓reduceIte] at hk ⊢
      simp only [TFlat.wfCheck, pushTypes, checkArgs, Bool.and_eq_true, Bool.and_true, op2,
        checkArg_var_top, true_and]
      exact ⟨⟨hbase, hinv⟩, checkArg_ext_outD [.bits n] hiv, hk hExt hLen hV'⟩
    | false =>
      have hc2 := checkArgOut_fresh_self (.bits n :: .bits n :: Γ') (.bits n)
      have hiv' : checkArgOut (.bits n :: .bits n :: .bits n :: Γ') (Γ'.length + 3) iv = true :=
        checkArg_ext_outD [.bits n, .bits n, .bits n] hiv
      cases foldD with
      | true =>
        have hc1 : checkArgOut (.bits n :: .bits n :: .bits n :: Γ') (Γ'.length + 3)
            (t := .bits n) (.var (Γ'.length + 1)) = true := by
          simpa [checkArgOut, List.length_cons, Nat.add_assoc] using checkArg_idxArg_ext
            (VExtends.cons_right (.bits n) (.bits n :: .bits n :: Γ'))
            (checkArgOut_fresh_self (.bits n :: Γ') (.bits n))
        have har : arValWf (.bits n :: ([Ty.bits n, .bits n] ++ Γ'))
            (Γ'.length + ([Ty.bits n, .bits n].length + 1)) (t := .bits n)
            ⟨.var (Γ'.length + 2), .var next, ivD,
              { addr? := some (.addVV (.var (Γ'.length + 1)) invD iv ivD 0#n) }⟩ = true := by
          simp only [arValWf, arProvWf, addrDefWf, Bool.and_eq_true, List.cons_append,
            List.nil_append, List.length_cons, List.length_nil]
          exact ⟨hc2, ⟨hc1, hiv'⟩, trivial⟩
        have ⟨hV', hExt, hLen⟩ := ARVEnvWf_push_suf_custom hV (.bits n) [Ty.bits n, .bits n] har
        dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
          at hV' hExt hLen
        dsimp only [applyARStep] at hk ⊢; simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        simp only [TFlat.wfCheck, pushTypes, checkArgs, Bool.and_eq_true, Bool.and_true, op2,
          checkArg_var_top, checkArg_imm, true_and]
        exact ⟨⟨hbase, hinv⟩, checkArg_ext_outD [.bits n, .bits n] hiv, hk hExt hLen hV'⟩
      | false =>
        have hc0 : checkArgOut (.bits n :: .bits n :: .bits n :: Γ') (Γ'.length + 3)
            (t := .bits n) (.var Γ'.length) = true := by
          simpa [checkArgOut, pushTypes, List.length_cons, Nat.add_assoc] using
            checkArg_idxArg_ext (VExtends.pushTypes_right [.bits n, .bits n] (.bits n :: Γ'))
              (checkArgOut_fresh_self Γ' (.bits n))
        have har : arValWf (.bits n :: ([Ty.bits n, .bits n] ++ Γ'))
            (Γ'.length + ([Ty.bits n, .bits n].length + 1)) (t := .bits n)
            ⟨.var (Γ'.length + 2), .var next, ivD,
              { addr? := some (.addVV (.var Γ'.length) invD iv ivD disp) }⟩ = true := by
          simp only [arValWf, arProvWf, addrDefWf, Bool.and_eq_true, List.cons_append,
            List.nil_append, List.length_cons, List.length_nil]
          exact ⟨hc2, ⟨hc0, hiv'⟩, trivial⟩
        have ⟨hV', hExt, hLen⟩ := ARVEnvWf_push_suf_custom hV (.bits n) [Ty.bits n, .bits n] har
        dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
          at hV' hExt hLen
        dsimp only [applyARStep] at hk ⊢; simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        simp only [TFlat.wfCheck, pushTypes, checkArgs, Bool.and_eq_true, Bool.and_true, op2,
          checkArg_var_top, checkArg_imm, true_and]
        exact ⟨⟨hbase, hinv⟩, checkArg_ext_outD [.bits n] hiv, hk hExt hLen hV'⟩
  | addrAddDisp n base scaled outD disp =>
    have ⟨hV', hExt, hLen⟩ := ARVEnvWf_push_suf_fresh (next := next) (d := outD) hV (.bits n)
      [Ty.bits n]
    dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      at hV' hExt hLen
    simp only [applyARStep, TFlat.wfCheck, pushTypes, checkArgs, Bool.and_eq_true, Bool.and_true,
      op2, checkArg_var_top, checkArg_imm, true_and]
    exact ⟨hStep, hk hExt hLen hV'⟩
  | addrShlDisp n base idx outD sh _ disp =>
    have ⟨hV', hExt, hLen⟩ := ARVEnvWf_push_suf_fresh (next := next) (d := outD) hV (.bits n)
      [Ty.bits n, .bits n]
    dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      at hV' hExt hLen
    simp only [applyARStep, TFlat.wfCheck, pushTypes, checkArgs, Bool.and_eq_true, Bool.and_true,
      op2, checkArg_var_top, checkArg_imm, true_and]
    exact ⟨hStep.2, checkArg_ext_outD [.bits n] hStep.1, hk hExt hLen hV'⟩

mutual
private theorem addrRangeSweepFlat_wfCheck {rs : List Ty} :
    (tf : TFlat rs) → (curD next : Nat) → (plan : LoopTree) →
    ∀ {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {sameDepth : Bool},
    ARVEnvWf Γ Γ' inVD outVD inVE → tf.wfCheck Γ Δ = true →
    (addrRangeSweepFlat curD next plan tf inVD inVE outVD sameDepth).wfCheck Γ' Δ = true
  | .let_ op k, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨hop, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepFlat]
    exact applyARStep_wfCheck hV plan.foldDisp _
      (arStep_wf curD next _ _ (argsARWf_resolveEnvArgs hV hop)) fun _ _ hV' =>
      addrRangeSweepFlat_wfCheck k curD _ plan.step1 hV' hk
  | .roAddr _ k, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [addrRangeSweepFlat, TFlat.wfCheck]
    exact addrRangeSweepFlat_wfCheck k curD _ plan.step1 (ARVEnvWf_pushTup_fresh [i64] hV) hwf
  | .fnAddr _ k, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [addrRangeSweepFlat, TFlat.wfCheck]
    exact addrRangeSweepFlat_wfCheck k curD _ plan.step1 (ARVEnvWf_pushTup_fresh [i64] hV) hwf
  | .load t a k, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨ha, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    have har := argsARWf_resolveEnvArgs hV (ts := [.bits 64]) (args := (a, ()))
      ((Bool.and_eq_true _ _).mpr ⟨ha, rfl⟩)
    dsimp only [addrRangeSweepFlat, TFlat.wfCheck]
    exact (Bool.and_eq_true _ _).mpr ⟨checkArgOut_arOut ((Bool.and_eq_true _ _).mp har).1,
      addrRangeSweepFlat_wfCheck k curD _ plan.step1 (ARVEnvWf_pushTup_fresh [t] hV) hk⟩
  | .store v a k, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hva, hk⟩ := (Bool.and_eq_true _ _).mp hwf; have ⟨hv, ha⟩ := (Bool.and_eq_true _ _).mp hva
    have har := argsARWf_resolveEnvArgs hV (ts := [_, .bits 64]) (args := (v, a, ()))
      ((Bool.and_eq_true _ _).mpr ⟨hv, (Bool.and_eq_true _ _).mpr ⟨ha, rfl⟩⟩)
    have ⟨h1, h2r⟩ := (Bool.and_eq_true _ _).mp har; have h2 := ((Bool.and_eq_true _ _).mp h2r).1
    dsimp only [addrRangeSweepFlat, TFlat.wfCheck]
    exact (Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨checkArgOut_arOut h1, checkArgOut_arOut h2⟩,
       addrRangeSweepFlat_wfCheck k curD next plan.step1 hV hk⟩
  | .call _ bs _ k _, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨ha, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepFlat, TFlat.wfCheck]
    exact (Bool.and_eq_true _ _).mpr ⟨checkArgs_tupArOut (argsARWf_resolveEnvArgs hV ha),
      addrRangeSweepFlat_wfCheck k curD _ plan.step1 (ARVEnvWf_pushTup_fresh bs hV) hk⟩
  | .callTable _ bs idx _ k, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hia, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    have ⟨hi, ha⟩ := (Bool.and_eq_true _ _).mp hia
    have hir := argsARWf_resolveEnvArgs hV (ts := [i32]) (args := (idx, ()))
      ((Bool.and_eq_true _ _).mpr ⟨hi, rfl⟩)
    dsimp only [addrRangeSweepFlat, TFlat.wfCheck]
    exact (Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr
        ⟨checkArgOut_arOut ((Bool.and_eq_true _ _).mp hir).1,
         checkArgs_tupArOut (argsARWf_resolveEnvArgs hV ha)⟩,
       addrRangeSweepFlat_wfCheck k curD _ plan.step1 (ARVEnvWf_pushTup_fresh bs hV) hk⟩
  | .callInd fn bs _ k, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hfa, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    have ⟨hf, ha⟩ := (Bool.and_eq_true _ _).mp hfa
    have hfr := argsARWf_resolveEnvArgs hV (ts := [i64]) (args := (fn, ()))
      ((Bool.and_eq_true _ _).mpr ⟨hf, rfl⟩)
    dsimp only [addrRangeSweepFlat, TFlat.wfCheck]
    exact (Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr
        ⟨checkArgOut_arOut ((Bool.and_eq_true _ _).mp hfr).1,
         checkArgs_tupArOut (argsARWf_resolveEnvArgs hV ha)⟩,
       addrRangeSweepFlat_wfCheck k curD _ plan.step1 (ARVEnvWf_pushTup_fresh bs hV) hk⟩
  | .stackalloc _ _ ts body k, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨hb, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepFlat, TFlat.wfCheck]
    exact (Bool.and_eq_true _ _).mpr
      ⟨addrRangeSweepFlat_wfCheck body curD _ plan.step2.1 (ARVEnvWf_pushTup_fresh [i64] hV) hb,
       addrRangeSweepFlat_wfCheck k curD _ plan.step2.2 (ARVEnvWf_pushTup_fresh ts hV) hk⟩
  | .jnz c t e, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hct, he⟩ := (Bool.and_eq_true _ _).mp hwf; have ⟨hc, ht⟩ := (Bool.and_eq_true _ _).mp hct
    dsimp only [addrRangeSweepFlat]
    cases hc_out : (resolveEnvArg _ _ c).arOut with
    | imm b => cases b with
      | true => exact addrRangeSweepFlat_wfCheck t curD next plan.step2.1 hV ht
      | false => exact addrRangeSweepFlat_wfCheck e curD next plan.step2.2 hV he
    | var _ =>
      dsimp only [TFlat.wfCheck]
      have ho := checkArgOut_arOut ((Bool.and_eq_true _ _).mp (argsARWf_resolveEnvArgs hV
        (ts := [.bool]) (args := (c, ())) ((Bool.and_eq_true _ _).mpr ⟨hc, rfl⟩))).1
      rw [hc_out] at ho
      exact (Bool.and_eq_true _ _).mpr
        ⟨(Bool.and_eq_true _ _).mpr ⟨ho, addrRangeSweepFlat_wfCheck t curD next plan.step2.1 hV ht⟩,
         addrRangeSweepFlat_wfCheck e curD next plan.step2.2 hV he⟩
  | .jump _ _, _, _, _ => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf ⊢
    have ⟨hj, ha⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepFlat]
    exact (Bool.and_eq_true _ _).mpr ⟨hj, checkArgs_tupArOut (argsARWf_resolveEnvArgs hV ha)⟩
  | .ret _, _, _, _ => fun hV hwf => checkArgs_tupArOut (argsARWf_resolveEnvArgs hV hwf)
  | .exit _ _, _, _, _ => fun hV hwf => checkArgs_tupArOut (argsARWf_resolveEnvArgs hV hwf)
  | .hlt, _, _, _ => fun _ _ => rfl
  | .group bodies k, curD, next, plan => fun hV hwf => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨hb, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepFlat, TFlat.wfCheck]
    exact (Bool.and_eq_true _ _).mpr
      ⟨addrRangeSweepBFlat_wfCheck bodies curD next plan.stepGroup.1 hV hb,
       addrRangeSweepFlat_wfCheck k curD next plan.stepGroup.2 hV hk⟩
termination_by tf => sizeOf tf

private theorem addrRangeSweepBFlat_wfCheck {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    (curD next : Nat) → (bsPlan : LoopBlocks) →
    ∀ {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {sameDepth : Bool},
    ARVEnvWf Γ Γ' inVD outVD inVE → tb.wfCheck Γ Δ = true →
    (addrRangeSweepBFlat curD next bsPlan tb inVD inVE outVD sameDepth).wfCheck Γ' Δ = true
  | _, .nil, _, _, _ => fun _ _ => rfl
  | _, .cons (ts := ts) b bs, curD, next, bsPlan => fun hV hwf => by
    have ⟨hb, hbs⟩ := wf_cons hwf
    dsimp only [addrRangeSweepBFlat, TBlocks.wfCheck]
    exact (Bool.and_eq_true _ _).mpr
      ⟨addrRangeSweepFlat_wfCheck b _ _ bsPlan.stepCons.2.1 (ARVEnvWf_pushTup_fresh ts hV) hb,
       addrRangeSweepBFlat_wfCheck bs curD next bsPlan.stepCons.2.2 hV hbs⟩
termination_by _ tb => sizeOf tb
end

/-- `AddrRangeOpt.addrRangeOptFlatWith` preserves `wfCheck`. -/
theorem addrRangeOptFlatWith_wfCheck (foldDisp : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (addrRangeOptFlatWith foldDisp as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [addrRangeOptFlatWith]
  split
  · exact addrRangeSweepFlat_wfCheck tf 0 as.length _ (ARVEnvWf_init as) hwf
  · exact hwf

/-- `AddrRangeOpt.addrRangeOptFlat` preserves `wfCheck`. -/
theorem addrRangeOptFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (addrRangeOptFlat as tf).wfCheck (pushTypes as []) [] = true :=
  addrRangeOptFlatWith_wfCheck false tf hwf

end AddrRangeOpt

end LeanQbe.T
