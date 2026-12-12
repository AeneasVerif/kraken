module

public import LeanQbe.T.AddrRangeOptLemmas0
public import LeanQbe.T.AddrRangeOptLemmas1
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.OpsLemmas

/-!
# Correctness of `Func.addrRangeOpt` and `AddrRangeOpt.addrRangeOptFlat` (`AddrRangeOptLemmas`)

Direct `TFlat`-level WP refinement (`≤ std3`, `0` sorry) via `AddrRangeOptLemmas0` (`ARGood`,
`tryAddrReassocOne_sound`, `tryAddrSameDispOne_sound`, `tryRangeStep_sound`, `wrapKept_good`),
along with `AddrRangeOpt.denoteFunc_addrRangeOptFlatWith`, `AddrRangeOpt.addrRangeOptFlatWith_eq`,
`Func.addrRangeOptWith_{wf,spec}`, `Func.addrRangeOpt_{wf,spec}`, and `addrRangeOptFlat*`
corollaries.
-/

set_option autoImplicit false

namespace LeanQbe.T

namespace AddrRangeOpt

open OptFlatPlanKit

/-! ## WP Environment Bridge (`evalKArg`, `mapARVal`, `toARCtx`, `VEnvAR`) -/

private def evalKArg (vs' : List ((t : Ty) × Val t)) : {t : Ty} → Arg K t → Arg Val t
  | _, .imm c => .imm c
  | t, .var lvl =>
    match listGet? vs' (vs'.length - 1 - lvl) with
    | some ⟨t', v⟩ => if h : t' = t then .var (h ▸ v) else .var default
    | none => .var default

private def mapAddrDef (vs' : List ((t : Ty) × Val t)) {n : Nat} : AddrDef K n → AddrDef Val n
  | .addVC x dx d => .addVC (evalKArg vs' x) dx d
  | .shlVC x dx sh hsh d => .shlVC (evalKArg vs' x) dx sh hsh d
  | .addVV x dx y dy d => .addVV (evalKArg vs' x) dx (evalKArg vs' y) dy d
  | .subVV x dx y dy d => .subVV (evalKArg vs' x) dx (evalKArg vs' y) dy d
  | .shlAddVV x dx y dy sh hsh d => .shlAddVV (evalKArg vs' x) dx (evalKArg vs' y) dy sh hsh d
  | .shlSubVV x dx y dy sh hsh d => .shlSubVV (evalKArg vs' x) dx (evalKArg vs' y) dy sh hsh d

private def mapARProv (vs' : List ((t : Ty) × Val t)) : {t : Ty} → ARProv K t → ARProv Val t
  | .bool, none => none
  | .bool, some cm => some ⟨cm.w, cm.op, evalKArg vs' cm.lhs, cm.lhsKey, cm.imm⟩
  | .bits _, bp =>
    { addr? := bp.addr?.map (mapAddrDef vs')
      zext? := bp.zext?.map fun zd => ⟨zd.m, zd.hm0, zd.hmn, evalKArg vs' zd.src, zd.srcKey⟩ }
  | .float _, () => ()
  | .pair _ _, () => ()

private def mapARVal (vs' : List ((t : Ty) × Val t)) {t : Ty} (ar : ARVal K t) : ARVal Val t :=
  ⟨evalKArg vs' ar.out, ar.key, ar.depth, mapARProv vs' ar.prov⟩

private def mapARArg (vs' : List ((t : Ty) × Val t)) {t : Ty} :
    Arg (ARVal K) t → Arg (ARVal Val) t
  | .var ar => .var (mapARVal vs' ar)
  | .imm c => .imm c

private def mapARArgs (vs' : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg (ARVal K)) ts → Tup (Arg (ARVal Val)) ts
  | [], () => ()
  | _ :: _, (a, as) => (mapARArg vs' a, mapARArgs vs' as)

private theorem evalKArg_imm? (vs' : List ((t : Ty) × Val t)) {t : Ty} (x : Arg K t) :
    (evalKArg vs' x).imm? = x.imm? := by
  cases x with
  | imm _ => rfl
  | var lvl =>
    dsimp only [evalKArg]
    cases listGet? vs' (vs'.length - 1 - lvl) with
    | none => rfl
    | some p => rcases p with ⟨_, _⟩; dsimp only; split <;> rfl

private theorem evalKArg_var_eq (vs' : List ((t : Ty) × Val t)) {t : Ty} (lvl : K t) :
    ∃ v : Val t, evalKArg vs' (.var lvl) = .var v := by
  dsimp only [evalKArg]
  cases listGet? vs' (vs'.length - 1 - lvl) with
  | none => exact ⟨_, rfl⟩
  | some p => rcases p with ⟨_, _⟩; dsimp only; split <;> exact ⟨_, rfl⟩

private theorem mapARArg_arOut_imm? (vs' : List ((t : Ty) × Val t)) {t : Ty}
    (x : Arg (ARVal K) t) : (mapARArg vs' x).arOut.imm? = x.arOut.imm? := by
  cases x with | imm _ => rfl | var ar => exact evalKArg_imm? vs' ar.out

private theorem evalKArg_ext {vs' vs'' : List ((t : Ty) × Val t)} {Γ' : List Ty}
    (hvs' : CtxTypes Γ' vs') (hExt : VExtendsVal vs' vs'') {t : Ty} {a : Arg K t}
    (hc : checkArgOut Γ' Γ'.length a = true) : evalKArg vs'' a = evalKArg vs' a := by
  cases a with
  | imm _ => rfl
  | var lvl =>
    have hlen := ctxTypes_len_eq hvs'
    dsimp only [checkArgOut, idxArg] at hc
    by_cases hk : lvl < Γ'.length
    · simp only [hk, ↓reduceIte, checkArg] at hc
      have hlt : lvl < vs'.length := hlen ▸ hk
      dsimp only [evalKArg]
      rw [hExt.2 lvl hlt]
    · simp only [hk, ↓reduceIte, checkArg, listGet?_self_none] at hc; cases hc

private theorem mapAddrDef_ext {vs' vs'' : List ((t : Ty) × Val t)} {Γ' : List Ty}
    (hvs' : CtxTypes Γ' vs') (hExt : VExtendsVal vs' vs'') {n : Nat}
    {ad : AddrDef K n} (hwf : addrDefWf Γ' Γ'.length ad = true) :
    mapAddrDef vs'' ad = mapAddrDef vs' ad := by
  cases ad <;> simp only [addrDefWf, Bool.and_eq_true] at hwf <;> dsimp only [mapAddrDef]
  · rw [evalKArg_ext hvs' hExt hwf]
  · rw [evalKArg_ext hvs' hExt hwf]
  all_goals rw [evalKArg_ext hvs' hExt hwf.1, evalKArg_ext hvs' hExt hwf.2]

private theorem mapARVal_ext {vs' vs'' : List ((t : Ty) × Val t)} {Γ' : List Ty}
    (hvs' : CtxTypes Γ' vs') (hExt : VExtendsVal vs' vs'') {t : Ty} {ar : ARVal K t}
    (hwf : arValWf Γ' Γ'.length ar = true) : mapARVal vs'' ar = mapARVal vs' ar := by
  have ⟨ho, hp⟩ := (Bool.and_eq_true _ _).mp hwf
  dsimp only [mapARVal]
  congr 1
  · exact evalKArg_ext hvs' hExt ho
  · cases t with
    | float _ | pair _ _ => rfl
    | bool =>
      cases hcm : ar.prov with
      | none => rfl
      | some _ =>
        rw [hcm] at hp; dsimp only [arProvWf] at hp
        dsimp only [mapARProv]; rw [evalKArg_ext hvs' hExt hp]
    | bits _ =>
      have ⟨hpa, hpz⟩ := (Bool.and_eq_true _ _).mp hp
      dsimp only [mapARProv]
      congr 1
      · cases had : ar.prov.addr? with
        | none => rfl
        | some _ => rw [had] at hpa; exact congrArg some (mapAddrDef_ext hvs' hExt hpa)
      · cases hzd : ar.prov.zext? with
        | none => rfl
        | some zd =>
          rw [hzd] at hpz; dsimp only at hpz
          dsimp only [Option.map]; rw [evalKArg_ext hvs' hExt hpz]

private theorem evalKArg_fresh (vs' : List ((t : Ty) × Val t)) {t : Ty} (v : Val t) :
    evalKArg (⟨t, v⟩ :: vs') (.var vs'.length) = .var v := by
  dsimp only [evalKArg]
  rw [List.length_cons, show vs'.length + 1 - 1 - vs'.length = 0 by omega]
  dsimp only [listGet?, dite_eq_ite]; simp

private theorem denoteArg_idxArg_evalKArg {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    (hvs' : CtxTypes Γ' vs') {t : Ty} {a : Arg K t}
    (hc : checkArgOut Γ' Γ'.length a = true) :
    denoteArg vs' (idxArg vs'.length a) = some (evalKArg vs' a) := by
  cases a with
  | imm _ => rfl
  | var lvl =>
    have hlen := ctxTypes_len_eq hvs'
    dsimp only [checkArgOut, idxArg] at hc ⊢
    rw [hlen] at hc
    by_cases hk : lvl < vs'.length
    · simp only [hk, ↓reduceIte] at hc ⊢
      dsimp only [checkArg] at hc
      have hgetΓ : ∃ t', listGet? Γ' (vs'.length - 1 - lvl) = some t' := by
        cases h : listGet? Γ' (vs'.length - 1 - lvl) with
        | none => rw [h] at hc; cases hc
        | some t' => exact ⟨t', rfl⟩
      obtain ⟨t', hget⟩ := hgetΓ
      rw [hget] at hc; dsimp only at hc
      have heq : t' = t := by
        cases hdec : tyDecEq t' t with
        | isTrue h => exact h | isFalse _ => rw [hdec] at hc; cases hc
      subst heq
      obtain ⟨v, hv⟩ := ctxTypes_listGet?_some hvs' hget
      dsimp only [denoteArg, lookupV, evalKArg]
      rw [hv]; dsimp only [dite_eq_ite]; simp [PassFlatKit.castTy_self]
    · simp only [hk, ↓reduceIte] at hc; dsimp only [checkArg] at hc
      rw [← hlen, listGet?_self_none] at hc; cases hc

private def evalKArgs (vs' : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg K) ts → Tup (Arg Val) ts
  | [], () => ()
  | _ :: _, (a, as) => (evalKArg vs' a, evalKArgs vs' as)

private theorem evalKArgs_tupArOut (vs' : List ((t : Ty) × Val t)) :
    {ts : List Ty} → (args : Tup (Arg (ARVal K)) ts) →
    evalKArgs vs' (tupArOut args) = tupArOut (mapARArgs vs' args)
  | [], () => rfl
  | _ :: _, (a, as) => by
    dsimp only [tupArOut, tupMapArg, mapARArgs, evalKArgs]
    have h1 : evalKArg vs' a.arOut = (mapARArg vs' a).arOut := by cases a <;> rfl
    rw [h1, evalKArgs_tupArOut vs' as]

private theorem denoteArgs_idxArgs_evalKArgs {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    (hvs' : CtxTypes Γ' vs') :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    checkArgs Γ' (idxArgs Γ'.length args) = true →
    denoteArgs vs' (idxArgs vs'.length args) = some (evalKArgs vs' args)
  | [], (), _ => rfl
  | _ :: _, (a, as), hc => by
    dsimp only [idxArgs, checkArgs] at hc
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    dsimp only [idxArgs, denoteArgs, evalKArgs]
    rw [denoteArg_idxArg_evalKArg hvs' h1, denoteArgs_idxArgs_evalKArgs hvs' as h2]

private theorem denoteArg_eq_of_checkArg_isSome {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hvs : CtxTypes Γ vs) {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    ∃ v : Arg Val t, denoteArg vs a = some v := by
  cases a with
  | imm c => exact ⟨.imm c, rfl⟩
  | var idx =>
    dsimp only [checkArg] at hc
    cases hget : listGet? Γ idx with
    | none => rw [hget] at hc; cases hc
    | some t' =>
      rw [hget] at hc; dsimp only at hc
      have heq : t' = t := by
        cases hdec : tyDecEq t' t with
        | isTrue h => exact h | isFalse _ => rw [hdec] at hc; cases hc
      subst heq
      obtain ⟨v, hv⟩ := ctxTypes_listGet?_some hvs hget
      refine ⟨.var v, ?_⟩
      dsimp only [denoteArg, lookupV]; rw [hv]; dsimp only
      rw [PassFlatKit.castTy_self]

private theorem denoteArgs_eq_of_checkArgs_isSome {Γ : List Ty} {vs : List ((t : Ty) × Val t)}
    (hvs : CtxTypes Γ vs) : {ts : List Ty} → {args : Tup (Arg K) ts} →
    checkArgs Γ args = true → ∃ argsV : Tup (Arg Val) ts, denoteArgs vs args = some argsV
  | [], (), _ => ⟨(), rfl⟩
  | _ :: _, (_, _), hc => by
    dsimp only [checkArgs] at hc; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    obtain ⟨v1, hv1⟩ := denoteArg_eq_of_checkArg_isSome hvs h1
    obtain ⟨v2, hv2⟩ := denoteArgs_eq_of_checkArgs_isSome hvs h2
    exact ⟨(v1, v2), by dsimp only [denoteArgs]; rw [hv1, hv2]⟩

private def toARCtx (vs vs' : List ((t : Ty) × Val t))
    (inVE : Trie ((t : Ty) × ARVal K t)) : Ctx (ARVal Val) Val :=
  match vs with
  | [] => []
  | ⟨t, v⟩ :: rest =>
    let ar := match inVE.find? rest.length with
      | some ⟨t', a⟩ => if h : t' = t then h ▸ mapARVal vs' a else ARVal.ofImm v
      | none => ARVal.ofImm v
    ⟨t, ar, v⟩ :: toARCtx rest vs' inVE

private theorem toARCtx_insert_above :
    (rest : List ((t : Ty) × Val t)) → (vs' : List ((t : Ty) × Val t)) →
    (inVE : Trie ((t : Ty) × ARVal K t)) → {n : Nat} → rest.length ≤ n →
    {t : Ty} → (ar : ARVal K t) →
    toARCtx rest vs' (inVE.insert n ⟨t, ar⟩) = toARCtx rest vs' inVE
  | [], _, _, _, _, _, _ => rfl
  | ⟨_, _⟩ :: rest', vs', inVE, n, hn, _, ar => by
    have hne : rest'.length ≠ n := by simp [List.length_cons] at hn; omega
    have ih := toARCtx_insert_above rest' vs' inVE (n := n)
      (by simp [List.length_cons] at hn; omega) ar
    dsimp only [toARCtx]
    rw [Trie.find?_insert_ne _ _ hne, ih]

private theorem toARCtx_ext_aux :
    (vs : List ((t : Ty) × Val t)) → {vs' vs'' : List ((t : Ty) × Val t)} →
    {Γ' : List Ty} → CtxTypes Γ' vs' → VExtendsVal vs' vs'' →
    (inVE : Trie ((t : Ty) × ARVal K t)) →
    (∀ (l : Nat) (t : Ty) (ar : ARVal K t),
      l < vs.length → inVE.find? l = some ⟨t, ar⟩ → arValWf Γ' Γ'.length ar = true) →
    toARCtx vs vs'' inVE = toARCtx vs vs' inVE
  | [], _, _, _, _, _, _, _ => rfl
  | ⟨t, _⟩ :: rest, _, _, _, hvs', hExt, inVE, hall => by
    have ih := toARCtx_ext_aux rest hvs' hExt inVE fun l t' ar hl hf =>
      hall l t' ar (by simp [List.length_cons]; omega) hf
    dsimp only [toARCtx]
    rw [ih]
    cases hf : inVE.find? rest.length with
    | none => rfl
    | some p =>
      rcases p with ⟨t', a⟩
      dsimp only
      by_cases hteq : t' = t
      · subst hteq
        have hwf := hall rest.length t' a (by simp [List.length_cons]) hf
        simp only [↓reduceDIte, mapARVal_ext hvs' hExt hwf]
      · simp only [hteq, ↓reduceDIte]

private def VEnvAR (ρ : FEnv) (next : Nat) (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × ARVal K t)) (vs vs' : List ((t : Ty) × Val t)) : Prop :=
  ARVEnvWf Γ Γ' inVD outVD inVE ∧ CtxTypes Γ vs ∧ CtxTypes Γ' vs' ∧
    ARGood ρ next (toARCtx vs vs' inVE)

private theorem VEnvAR_find_wf {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs') :
    ∀ (l : Nat) (t : Ty) (ar : ARVal K t),
      l < vs.length → inVE.find? l = some ⟨t, ar⟩ → arValWf Γ' Γ'.length ar = true := by
  intro l t ar hl hf
  have hlenΓ := ctxTypes_len_eq hV.2.1
  have hlt : vs.length - 1 - l < Γ.length := by rw [hlenΓ]; omega
  obtain ⟨t', hget⟩ := listGet?_some_of_lt Γ hlt
  obtain ⟨ar', hf', har'⟩ := hV.1.2.2 t' (vs.length - 1 - l) hlt hget
  rw [← hV.1.1, hlenΓ, show vs.length - 1 - (vs.length - 1 - l) = l by omega, hf] at hf'
  cases hf'
  exact hV.1.2.1 ▸ har'

private theorem toARCtx_ext {ρ next Γ Γ' inVD inVE vs vs' vs''}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs') (hExt : VExtendsVal vs' vs'') :
    toARCtx vs vs'' inVE = toARCtx vs vs' inVE :=
  toARCtx_ext_aux vs hV.2.2.1 hExt inVE (VEnvAR_find_wf hV)

private theorem mapARProv_none (vs' : List ((t : Ty) × Val t)) (t : Ty) :
    mapARProv vs' (t := t) .none = .none := by
  cases t <;> rfl

private theorem VEnvAR_cons {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs')
    {t : Ty} (ar : ARVal K t) (har : arValWf Γ' outVD ar = true) (v : Val t)
    (hgood : ARValGood ρ next (mapARVal vs' ar) v) :
    VEnvAR ρ next (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, ar⟩) (⟨t, v⟩ :: vs) vs' := by
  have hlen : vs.length = inVD := (ctxTypes_len_eq hV.2.1).symm.trans hV.1.1
  refine ⟨ARVEnvWf_cons hV.1 har, .cons hV.2.1, hV.2.2.1, ?_⟩
  dsimp only [toARCtx]
  rw [hlen, Trie.find?_insert_self, toARCtx_insert_above vs vs' inVE (n := inVD) (by omega) ar]
  simp only [↓reduceDIte]
  exact hV.2.2.2.cons hgood

private theorem VEnvAR_extend_out_pure {ρ next Γ Γ' Γ'' inVD inVE vs vs' vs''}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    (hExtΓ : VExtends Γ' Γ'') (hExtV : VExtendsVal vs' vs'') (hctx'' : CtxTypes Γ'' vs'') :
    VEnvAR ρ next Γ Γ'' inVD Γ''.length inVE vs vs'' := by
  refine ⟨ARVEnvWf_extend_out hV.1 hExtΓ, hV.2.1, hctx'', ?_⟩
  rw [toARCtx_ext hV hExtV]
  exact hV.2.2.2

private theorem VEnvAR_pushTup_fresh (d : Nat) {ρ next Γ Γ' inVD outVD inVE vs vs'} :
    {ts : List Ty} → (xs : Tup Val ts) →
    VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs' →
    VEnvAR (fupdTup ρ next xs) (next + ts.length) (pushTypes ts Γ) (pushTypes ts Γ')
      (inVD + ts.length) (outVD + ts.length)
      (insertTupEnv inVD inVE (freshARVals d ts (Tup.levels ts outVD) next))
      (pushTup xs vs) (pushTup xs vs')
  | [], (), hV => hV
  | t :: ts, (x, xs), hV => by
    obtain rfl : outVD = Γ'.length := hV.1.2.1.symm
    dsimp only [Tup.levels, freshARVals, tupFreshWith, pushTypes, pushTup, insertTupEnv, fupdTup]
    have hV1 := VEnvAR_extend_out_pure hV (VExtends.cons_right t Γ')
      (VExtendsVal.cons_right x vs') (.cons hV.2.2.1)
    have hupd : ARGood (fupd ρ next x) (next + 1) (toARCtx vs (⟨t, x⟩ :: vs') inVE) :=
      fun p hp => (hV1.2.2.2 p hp).upd x
    have hV1' : VEnvAR (fupd ρ next x) (next + 1) Γ (t :: Γ') inVD (Γ'.length + 1) inVE vs
        (⟨t, x⟩ :: vs') := ⟨hV1.1, hV1.2.1, hV1.2.2.1, hupd⟩
    have har : arValWf (t :: Γ') (Γ'.length + 1) (ARVal.fresh (t := t) Γ'.length next d) = true :=
      arValWf_fresh Γ' t next d
    have hgood : ARValGood (fupd ρ next x) (next + 1)
        (mapARVal (⟨t, x⟩ :: vs') (ARVal.fresh (t := t) Γ'.length next d)) x := by
      have hlen' : vs'.length = Γ'.length := (ctxTypes_len_eq hV.2.2.1).symm
      dsimp only [mapARVal, ARVal.fresh]; rw [← hlen', evalKArg_fresh, mapARProv_none]
      exact ⟨rfl, fupd_eq ρ next x, Nat.lt_succ_self next, ARProvGood.none⟩
    have hV2 := VEnvAR_cons hV1' (ARVal.fresh Γ'.length next d) har x hgood
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm next ts.length 1,
      ← Nat.add_assoc, Nat.add_right_comm inVD ts.length 1,
      ← Nat.add_assoc, Nat.add_right_comm Γ'.length ts.length 1]
    exact VEnvAR_pushTup_fresh d xs hV2

private theorem VEnvAR_init {as : List Ty} (xs : Tup Val as) :
    VEnvAR (fupdTup (fun _ _ => default) 0 xs) as.length (pushTypes as []) (pushTypes as [])
      as.length as.length (initEnv (fun x next => ARVal.fresh x next 0) as)
      (pushTup xs []) (pushTup xs []) := by
  have h0 : VEnvAR (fun _ _ => default) 0 [] [] 0 0 .empty [] [] :=
    ⟨⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩, .nil, .nil, fun _ hp => nomatch hp⟩
  simpa [initEnv] using VEnvAR_pushTup_fresh 0 xs h0

private theorem VEnvAR_push_suf_custom {ρ next Γ Γ' inVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {u : Ty} {suf : List Ty} {v : Val u} {rest_vs : List ((t : Ty) × Val t)}
    (hrest : CtxTypes suf rest_vs) (ar : ARVal K u)
    (har : arValWf ((u :: suf) ++ Γ') ((u :: suf ++ Γ').length) ar = true)
    (hgood : ARValGood (fupd ρ next v) (next + 1)
      (mapARVal (⟨u, v⟩ :: rest_vs ++ vs') ar) v) :
    VEnvAR (fupd ρ next v) (next + 1) (u :: Γ) ((u :: suf) ++ Γ') (inVD + 1)
      ((u :: suf ++ Γ').length) (inVE.insert inVD ⟨u, ar⟩)
      (⟨u, v⟩ :: vs) (⟨u, v⟩ :: rest_vs ++ vs') := by
  have hExtΓ : VExtends Γ' ((u :: suf) ++ Γ') :=
    VExtends.trans ⟨by simp, fun l hl => by
      rw [List.length_append, show suf.length + Γ'.length - 1 - l =
        suf.length + (Γ'.length - 1 - l) by omega]
      exact PassFlatKit.listGet?_append_right suf _⟩ (VExtends.cons_right u (suf ++ Γ'))
  have hExtV : VExtendsVal vs' (⟨u, v⟩ :: rest_vs ++ vs') :=
    VExtendsVal.trans ⟨by simp, fun l hl => by
      rw [List.length_append, show rest_vs.length + vs'.length - 1 - l =
        rest_vs.length + (vs'.length - 1 - l) by omega]
      exact PassFlatKit.listGet?_append_right rest_vs _⟩ (VExtendsVal.cons_right v (rest_vs ++ vs'))
  have hctx_suf : CtxTypes (suf ++ Γ') (rest_vs ++ vs') := by
    clear hExtΓ hExtV har hgood; induction hrest with
    | nil => exact hV.2.2.1 | cons _ ih => exact .cons ih
  have hV1 := VEnvAR_extend_out_pure hV hExtΓ hExtV (.cons hctx_suf)
  have hupd : ARGood (fupd ρ next v) (next + 1) (toARCtx vs (⟨u, v⟩ :: rest_vs ++ vs') inVE) :=
    fun p hp => (hV1.2.2.2 p hp).upd v
  exact VEnvAR_cons ⟨hV1.1, hV1.2.1, hV1.2.2.1, hupd⟩ ar har v hgood

private theorem VEnvAR_push_suf_fresh {ρ next Γ Γ' inVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {u : Ty} {suf : List Ty} {v : Val u} {rest_vs : List ((t : Ty) × Val t)}
    (hrest : CtxTypes suf rest_vs) (d : Nat) :
    VEnvAR (fupd ρ next v) (next + 1) (u :: Γ) ((u :: suf) ++ Γ') (inVD + 1)
      ((u :: suf ++ Γ').length)
      (inVE.insert inVD ⟨u, ARVal.fresh (vs'.length + rest_vs.length) next d⟩)
      (⟨u, v⟩ :: vs) (⟨u, v⟩ :: rest_vs ++ vs') := by
  have hlenΓ := ctxTypes_len_eq hV.2.2.1
  have hlenSuf := ctxTypes_len_eq hrest
  have har : arValWf ((u :: suf) ++ Γ') ((u :: suf ++ Γ').length)
      (ARVal.fresh (t := u) (vs'.length + rest_vs.length) next d) = true := by
    simpa [List.length_append, List.length_cons, hlenΓ, hlenSuf, Nat.add_comm rest_vs.length] using
      arValWf_fresh (suf ++ Γ') u next d
  have hgood : ARValGood (fupd ρ next v) (next + 1)
      (mapARVal (⟨u, v⟩ :: rest_vs ++ vs')
        (ARVal.fresh (t := u) (vs'.length + rest_vs.length) next d)) v := by
    have hfr := evalKArg_fresh (rest_vs ++ vs') v
    rw [List.length_append, Nat.add_comm rest_vs.length] at hfr
    dsimp only [mapARVal, ARVal.fresh, List.cons_append]; rw [hfr, mapARProv_none]
    exact ⟨rfl, fupd_eq ρ next v, Nat.lt_succ_self next, ARProvGood.none⟩
  exact VEnvAR_push_suf_custom hV hrest _ har hgood

private theorem member_toARCtx :
    {Γ : List Ty} → {vs vs' : List ((t : Ty) × Val t)} → CtxTypes Γ vs →
    {inVE : Trie ((t : Ty) × ARVal K t)} →
    ∀ {t : Ty} {idx : Nat} {v : Val t} {ar : ARVal K t},
    listGet? vs idx = some ⟨t, v⟩ →
    inVE.find? (vs.length - 1 - idx) = some ⟨t, ar⟩ →
    ⟨t, mapARVal vs' ar, v⟩ ∈ toARCtx vs vs' inVE
  | [], [], _, .nil, _, _, _, _, _, hv, _ => nomatch hv
  | _ :: _, ⟨t₀, v₀⟩ :: rest, vs', .cons hctx, inVE, t, idx, v, ar, hv, hf => by
    cases idx with
    | zero =>
      dsimp only [listGet?] at hv; cases hv
      dsimp only [toARCtx]
      rw [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] at hf
      rw [hf]; simp only [↓reduceDIte]
      exact List.Mem.head _
    | succ i =>
      dsimp only [listGet?] at hv
      rw [List.length_cons, show rest.length + 1 - 1 - (i + 1) = rest.length - 1 - i by omega] at hf
      exact List.Mem.tail _ (member_toARCtx hctx hv hf)

private theorem resolveEnvArg_rel {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs')
    {t : Ty} {a : Arg K t} {aVal : Arg Val t}
    (hc : checkArg Γ t a = true) (hda : denoteArg vs a = some aVal) :
    ArgRel (toARCtx vs vs' inVE) t (mapARArg vs' (resolveEnvArg inVD inVE a)) aVal := by
  cases a with
  | imm c =>
    dsimp only [denoteArg] at hda; injection hda with heq; subst heq; exact .imm c
  | var idx =>
    dsimp only [checkArg] at hc
    cases hget : listGet? Γ idx with
    | none => rw [hget] at hc; cases hc
    | some t' =>
      rw [hget] at hc
      have heq : t' = t := by
        cases hdec : tyDecEq t' t with
        | isTrue h => exact h
        | isFalse _ =>
          exfalso
          have h' : (match tyDecEq t' t with | isTrue _ => true | isFalse _ => false) = true := hc
          rw [hdec] at h'; exact Bool.false_ne_true h'
      subst heq
      have hlt : idx < Γ.length := listGet?_lt_len Γ hget
      obtain ⟨ar, hf, _⟩ := hV.1.2.2 t' idx hlt hget
      obtain ⟨v, hv⟩ := ctxTypes_listGet?_some hV.2.1 hget
      dsimp only [denoteArg, lookupV] at hda
      rw [hv] at hda; dsimp only at hda; rw [PassFlatKit.castTy_self] at hda
      injection hda with hveq; subst hveq
      have hlen : vs.length = inVD := (ctxTypes_len_eq hV.2.1).symm.trans hV.1.1
      dsimp only [resolveEnvArg, lookupEnv]
      rw [hf]; dsimp only; rw [PassFlatKit.castTy_self]
      exact .var (member_toARCtx hV.2.1 hv (hlen ▸ hf))

private theorem resolveEnvArgs_rel {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs') :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {argsVal : Tup (Arg Val) ts} →
    checkArgs Γ args = true → denoteArgs vs args = some argsVal →
    TRel (ArgRel (toARCtx vs vs' inVE)) (mapARArgs vs' (resolveEnvArgs inVD inVE args)) argsVal
  | [], (), (), _, _ => .nil
  | _ :: _, (a, as), (av, avs), hc, hda => by
    dsimp only [checkArgs] at hc; have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
    dsimp only [denoteArgs] at hda
    cases hd1 : denoteArg vs a <;> rw [hd1] at hda
    · cases hda
    · cases hd2 : denoteArgs vs as <;> rw [hd2] at hda
      · cases hda
      · dsimp only at hda; injection hda with heq
        have h1 : av = _ := congrArg Prod.fst heq.symm
        have h2 : avs = _ := congrArg Prod.snd heq.symm
        subst h1; subst h2
        exact .cons (resolveEnvArg_rel hV hc1 hd1) (resolveEnvArgs_rel hV hc2 hd2)

private theorem mapARVal_recordAddProv (vs' : List ((t : Ty) × Val t)) {n : Nat}
    (a b : Arg (ARVal K) (.bits n)) :
    (recordAddProv a b).map (mapAddrDef vs') = recordAddProv (mapARArg vs' a) (mapARArg vs' b) := by
  have hi := mapARArg_arOut_imm? vs' (t := .bits n)
  have hd : ∀ x : Arg (ARVal K) (.bits n), (mapARArg vs' x).arDepth = x.arDepth := by
    intro x; cases x <;> rfl
  have ho : ∀ x : Arg (ARVal K) (.bits n), (mapARArg vs' x).arOut = evalKArg vs' x.arOut := by
    intro x; cases x <;> rfl
  have ha : ∀ x : Arg (ARVal K) (.bits n),
      (mapARArg vs' x).arProv.addr? = x.arProv.addr?.map (mapAddrDef vs') := by
    intro x; cases x <;> rfl
  dsimp only [recordAddProv]
  split; · rfl
  rw [hi a, hi b, ha a, ha b]
  cases a.arOut.imm? <;> cases b.arOut.imm?
  · cases a.arProv.addr? <;> cases b.arProv.addr? <;> simp only [Option.map]
    · simp [ho, hd, mapAddrDef]
    · rename_i ad2; cases ad2 <;> simp [ho, hd, mapAddrDef]
    · rename_i ad1; cases ad1 <;> simp [ho, hd, mapAddrDef]
    · rename_i ad1 ad2
      rcases ad1 with ⟨_, _, _⟩ | ⟨_, _, sh1, _, _⟩ | _ | _ | _ | _ <;>
        rcases ad2 with ⟨_, _, _⟩ | ⟨_, _, sh2, _, _⟩ | _ | _ | _ | _ <;>
        dsimp only [mapAddrDef]
      all_goals try cases (sh1 == sh2)
      all_goals
        try dsimp only [Option.map, mapAddrDef]
        try rw [ho a]
        try rw [ho b]
        try rw [hd a]
        try rw [hd b]
        try rfl
  · cases a.arProv.addr? with
    | none => simp [ho, hd, mapAddrDef]
    | some ad1 => cases ad1 <;> rfl
  · cases b.arProv.addr? with
    | none => simp [ho, hd, mapAddrDef]
    | some ad2 => cases ad2 <;> rfl
  · rfl

private theorem mapARVal_recordSubProv (vs' : List ((t : Ty) × Val t)) {n : Nat}
    (a b : Arg (ARVal K) (.bits n)) :
    (recordSubProv a b).map (mapAddrDef vs') = recordSubProv (mapARArg vs' a) (mapARArg vs' b) := by
  have hi := mapARArg_arOut_imm? vs' (t := .bits n)
  have hd : ∀ x : Arg (ARVal K) (.bits n), (mapARArg vs' x).arDepth = x.arDepth := by
    intro x; cases x <;> rfl
  have ho : ∀ x : Arg (ARVal K) (.bits n), (mapARArg vs' x).arOut = evalKArg vs' x.arOut := by
    intro x; cases x <;> rfl
  have ha : ∀ x : Arg (ARVal K) (.bits n),
      (mapARArg vs' x).arProv.addr? = x.arProv.addr?.map (mapAddrDef vs') := by
    intro x; cases x <;> rfl
  dsimp only [recordSubProv]
  split; · rfl
  rw [hi a, hi b, ha a, ha b]
  cases a.arOut.imm? <;> cases b.arOut.imm?
  · cases a.arProv.addr? <;> cases b.arProv.addr? <;> simp only [Option.map]
    · simp [ho, hd, mapAddrDef]
    · rename_i ad2; cases ad2 <;> simp [ho, hd, mapAddrDef]
    · rename_i ad1; cases ad1 <;> simp [ho, hd, mapAddrDef]
    · rename_i ad1 ad2
      rcases ad1 with ⟨_, _, _⟩ | ⟨_, _, sh1, _, _⟩ | _ | _ | _ | _ <;>
        rcases ad2 with ⟨_, _, _⟩ | ⟨_, _, sh2, _, _⟩ | _ | _ | _ | _ <;>
        dsimp only [mapAddrDef]
      all_goals try cases (sh1 == sh2)
      all_goals
        try dsimp only [Option.map, mapAddrDef]
        try rw [ho a]
        try rw [ho b]
        try rw [hd a]
        try rw [hd b]
        try rfl
  · cases a.arProv.addr? with
    | none => simp [ho, hd, mapAddrDef]
    | some ad1 => cases ad1 <;> rfl
  · rfl
  · rfl

private theorem mapARVal_recordShlProv (vs' : List ((t : Ty) × Val t)) {n : Nat}
    (a b : Arg (ARVal K) (.bits n)) :
    (recordShlProv a b).map (mapAddrDef vs') = recordShlProv (mapARArg vs' a) (mapARArg vs' b) := by
  have hi := mapARArg_arOut_imm? vs' (t := .bits n)
  have hd : ∀ x : Arg (ARVal K) (.bits n), (mapARArg vs' x).arDepth = x.arDepth := by
    intro x; cases x <;> rfl
  have ho : ∀ x : Arg (ARVal K) (.bits n), (mapARArg vs' x).arOut = evalKArg vs' x.arOut := by
    intro x; cases x <;> rfl
  have ha : ∀ x : Arg (ARVal K) (.bits n),
      (mapARArg vs' x).arProv.addr? = x.arProv.addr?.map (mapAddrDef vs') := by
    intro x; cases x <;> rfl
  dsimp only [recordShlProv]
  split; · rfl
  rw [hi b, ha a]
  cases b.arOut.imm? with
  | none => rfl
  | some _ =>
    split
    · cases a.arProv.addr? with
      | none => simp [ho, hd, mapAddrDef]
      | some ad1 =>
        cases ad1
        all_goals try simp [mapAddrDef]
        all_goals try (split <;> simp [mapAddrDef])
    · rfl

private theorem mapARProv_recordZextProv (vs' : List ((t : Ty) × Val t)) (m n : Nat)
    (a : Arg (ARVal K) (.bits m)) :
    mapARProv vs' (t := .bits n) (recordZextProv m n a) =
      recordZextProv m n (mapARArg vs' a) := by
  dsimp only [recordZextProv]
  split
  · cases a with
    | imm _ => rfl
    | var ar =>
      rcases ar with ⟨_, _, _, prov⟩
      dsimp only [mapARArg, mapARVal, mapARProv, Arg.arProv, Arg.arOut, Arg.arKey]
      cases prov.zext? <;> rfl
  · rfl

private theorem mapARProv_recordCmpImmProv (vs' : List ((t : Ty) × Val t)) {w : Nat} (o : CmpOp)
    (a b : Arg (ARVal K) (.bits w)) :
    mapARProv vs' (t := .bool) (recordCmpImmProv o a b) =
      recordCmpImmProv o (mapARArg vs' a) (mapARArg vs' b) := by
  have hi := mapARArg_arOut_imm? vs' (t := .bits w)
  have mkEq : ∀ o' (x : Arg (ARVal K) (.bits w)) c,
      (⟨(mkCmpImmFromArg o' x c).w, (mkCmpImmFromArg o' x c).op,
        evalKArg vs' (mkCmpImmFromArg o' x c).lhs, (mkCmpImmFromArg o' x c).lhsKey,
        (mkCmpImmFromArg o' x c).imm⟩ : CmpImmDef Val) =
        mkCmpImmFromArg o' (mapARArg vs' x) c := by
    intro o' x c; dsimp only [mkCmpImmFromArg]
    cases x with
    | imm _ => rfl
    | var ar =>
      rcases ar with ⟨_, _, _, prov⟩
      dsimp only [mapARArg, mapARVal, mapARProv, Arg.arProv, Arg.arOut, Arg.arKey]
      cases prov.zext? with
      | none => rfl
      | some zd =>
        dsimp only [Option.map]
        cases (BitVec.setWidth w (BitVec.setWidth zd.m c) == c) <;> rfl
  dsimp only [recordCmpImmProv]
  rw [hi a, hi b]
  cases a.arOut.imm? <;> cases b.arOut.imm?
  · rfl
  · exact congrArg some (mkEq o a _)
  · exact congrArg some (mkEq o.swap b _)
  · exact congrArg some (mkEq o a _)

private theorem mapARVal_fresh (vs' : List ((t : Ty) × Val t)) {u : Ty} (v : Val u)
    (next d : Nat) :
    mapARVal (⟨u, v⟩ :: vs') (ARVal.fresh (t := u) vs'.length next d) =
      ARVal.fresh v next d := by
  dsimp only [mapARVal, ARVal.fresh]; rw [evalKArg_fresh, mapARProv_none]

private theorem mapARVal_wrapKept_single (d : Nat) {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    (hvs' : CtxTypes Γ' vs') (next : Nat)
    {sig : List Ty} {u : Ty} (code : OpCode sig [u]) {args : Tup (Arg (ARVal K)) sig}
    (ha : argsARWf Γ' Γ'.length args = true) (v : Val u) :
    mapARVal (⟨u, v⟩ :: vs')
      (wrapKept d next code args ((vs'.length, ()) : Tup K [u])).1 =
      (wrapKept d next code (mapARArgs vs' args) (v, ())).1 := by
  have hExt : VExtendsVal vs' (⟨u, v⟩ :: vs') := VExtendsVal.cons_right v vs'
  have hArExt : ∀ {w} {x : Arg (ARVal K) w}, argARWf Γ' Γ'.length x = true →
      mapARArg (⟨u, v⟩ :: vs') x = mapARArg vs' x := by
    intro w x hx; cases x with
    | imm _ => rfl | var ar => exact congrArg Arg.var (mapARVal_ext hvs' hExt hx)
  have hfr : mapARVal (⟨u, v⟩ :: vs') (ARVal.fresh (t := u) vs'.length next d) =
      ARVal.fresh v next d := mapARVal_fresh vs' v next d
  cases code with
  | add _ =>
    cases u with
    | bits _ =>
      rcases args with ⟨a, b, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
      dsimp only [wrapKept, mapARVal, mapARProv, mapARArgs]
      rw [evalKArg_fresh, mapARVal_recordAddProv, hArExt ha1, hArExt hb1]; rfl
    | bool | float _ | pair _ _ => exact hfr
  | sub _ =>
    cases u with
    | bits _ =>
      rcases args with ⟨a, b, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
      dsimp only [wrapKept, mapARVal, mapARProv, mapARArgs]
      rw [evalKArg_fresh, mapARVal_recordSubProv, hArExt ha1, hArExt hb1]; rfl
    | bool | float _ | pair _ _ => exact hfr
  | shl _ =>
    cases u with
    | bits _ =>
      rcases args with ⟨a, b, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
      dsimp only [wrapKept, mapARVal, mapARProv, mapARArgs]
      rw [evalKArg_fresh, mapARVal_recordShlProv, hArExt ha1, hArExt hb1]; rfl
    | bool | float _ | pair _ _ => exact hfr
  | zext m _ =>
    rcases args with ⟨a, ⟨⟩⟩
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    dsimp only [wrapKept, mapARVal, mapARArgs]
    rw [evalKArg_fresh, mapARProv_recordZextProv, hArExt ha1]
  | copy _ =>
    cases u with
    | bits _ | bool =>
      rcases args with ⟨a, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      dsimp only [wrapKept, mapARVal, mapARArgs]; rw [evalKArg_fresh]
      cases a with
      | imm _ => rfl
      | var ar =>
        dsimp only [argARWf] at ha1
        exact congrArg (ARVal.mk (.var v) (.var next) d)
          (congrArg ARVal.prov (mapARVal_ext hvs' hExt ha1))
    | float _ | pair _ _ => exact hfr
  | cmp o t₁ _ hm =>
    subst hm
    cases t₁ with
    | bits _ =>
      rcases args with ⟨a, b, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
      dsimp only [wrapKept, mapARVal, mapARArgs]
      rw [evalKArg_fresh, mapARProv_recordCmpImmProv, hArExt ha1, hArExt hb1]
    | bool | float _ | pair _ _ => exact hfr
  | not _ =>
    cases u with
    | bool =>
      rcases args with ⟨a, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      dsimp only [wrapKept, mapARVal, mapARArgs]; rw [evalKArg_fresh]
      cases a with
      | imm _ => rfl
      | var ar =>
        rcases ar with ⟨out, key, depth, prov⟩
        have hp := ((Bool.and_eq_true _ _).mp ha1).2
        cases hcm : prov with
        | none => rfl
        | some cm =>
          rw [hcm] at hp; dsimp only [arProvWf] at hp
          dsimp only [Option.map, mapARProv, mapARArg, mapARVal, Arg.arProv]
          rw [evalKArg_ext hvs' hExt hp]
    | bits _ | float _ | pair _ _ => exact hfr
  | _ => all_goals exact hfr

private theorem VEnvAR_push_wrapKept {ρ next Γ Γ' inVD inVE vs vs'} (d : Nat)
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {sig ts : List Ty} (code : OpCode sig ts) {args : Tup (Arg (ARVal K)) sig}
    (ha : argsARWf Γ' Γ'.length args = true) (xs : Tup Val ts)
    (hgood : ARGood (fupdTup ρ next xs) (next + ts.length)
      (Tup.zip (wrapKept d next code (mapARArgs vs' args) xs) xs ++
        toARCtx vs vs' inVE)) :
    VEnvAR (fupdTup ρ next xs) (next + ts.length) (pushTypes ts Γ) (pushTypes ts Γ')
      (inVD + ts.length) (Γ'.length + ts.length)
      (insertTupEnv inVD inVE (wrapKept d next code args (Tup.levels ts vs'.length)))
      (pushTup xs vs) (pushTup xs vs') := by
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  have h1 : ∀ (u : Ty) (ar : ARVal K u) (x : Val u)
      (har : arValWf (u :: Γ') (Γ'.length + 1) ar = true)
      (hg1 : ARGood (fupd ρ next x) (next + 1) (⟨u, mapARVal (⟨u, x⟩ :: vs') ar, x⟩ ::
          toARCtx vs vs' inVE)),
      VEnvAR (fupd ρ next x) (next + 1) (u :: Γ) (u :: Γ') (inVD + 1) (Γ'.length + 1)
        (inVE.insert inVD ⟨u, ar⟩) (⟨u, x⟩ :: vs) (⟨u, x⟩ :: vs') := by
    intro u ar x har hg1
    have hV1 := VEnvAR_extend_out_pure hV (VExtends.cons_right u Γ')
      (VExtendsVal.cons_right x vs') (.cons hV.2.2.1)
    have hg' : ARGood (fupd ρ next x) (next + 1) (toARCtx vs (⟨u, x⟩ :: vs') inVE) := by
      rw [toARCtx_ext hV (VExtendsVal.cons_right x vs')]
      intro p hmem; exact hg1 p (.tail _ hmem)
    exact VEnvAR_cons ⟨hV1.1, hV1.2.1, hV1.2.2.1, hg'⟩ ar har x (hg1 _ (.head _))
  have hc_fr : ∀ (u : Ty),
      checkArgOut (u :: Γ') (Γ'.length + 1) (t := u) (.var vs'.length) = true := by
    intro u; rw [hlen]; exact checkArgOut_fresh_self Γ' u
  have hgen : wrapKept d next code args (Tup.levels ts vs'.length) =
      freshARVals d ts (Tup.levels ts vs'.length) next →
      VEnvAR (fupdTup ρ next xs) (next + ts.length) (pushTypes ts Γ) (pushTypes ts Γ')
        (inVD + ts.length) (Γ'.length + ts.length)
        (insertTupEnv inVD inVE (wrapKept d next code args (Tup.levels ts vs'.length)))
        (pushTup xs vs) (pushTup xs vs') := fun hf => by
    rw [hf, hlen]; exact VEnvAR_pushTup_fresh d xs hV
  have h1s : ∀ {sig' : List Ty} {u : Ty} (c : OpCode sig' [u]) {as' : Tup (Arg (ARVal K)) sig'}
      (ha' : argsARWf Γ' Γ'.length as' = true) (x : Val u)
      (har : arValWf (u :: Γ') (Γ'.length + 1)
        (wrapKept d next c as' ((vs'.length, ()) : Tup K [u])).1 = true)
      (hg0 : ARGood (fupd ρ next x) (next + 1)
        (Tup.zip (wrapKept d next c (mapARArgs vs' as') (x, ())) (x, ()) ++
          toARCtx vs vs' inVE)),
      VEnvAR (fupd ρ next x) (next + 1) (u :: Γ) (u :: Γ') (inVD + 1) (Γ'.length + 1)
        (inVE.insert inVD ⟨u, (wrapKept d next c as' ((vs'.length, ()) : Tup K [u])).1⟩)
        (⟨u, x⟩ :: vs) (⟨u, x⟩ :: vs') := by
    intro sig' u c as' ha' x har hg0
    refine h1 u _ x har ?_
    rw [mapARVal_wrapKept_single d hV.2.2.1 next c ha' x]
    exact hg0
  cases code with
  | add t =>
    cases t with
    | bits n =>
      rcases xs with ⟨x, ⟨⟩⟩; rcases args with ⟨a, b, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
      refine h1s (.add _) ha x
        ((Bool.and_eq_true _ _).mpr ⟨hc_fr _, (Bool.and_eq_true _ _).mpr ⟨?_, rfl⟩⟩) hgood
      dsimp only [wrapKept]
      cases had : recordAddProv a b with
      | none => rfl
      | some ad =>
        exact addrDefWf_ext (VExtends.cons_right (.bits n) Γ') (recordAddProv_wf ha1 hb1 ad had)
    | bool | float _ | pair _ _ => exact hgen rfl
  | sub t =>
    cases t with
    | bits n =>
      rcases xs with ⟨x, ⟨⟩⟩; rcases args with ⟨a, b, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
      refine h1s (.sub _) ha x
        ((Bool.and_eq_true _ _).mpr ⟨hc_fr _, (Bool.and_eq_true _ _).mpr ⟨?_, rfl⟩⟩) hgood
      dsimp only [wrapKept]
      cases had : recordSubProv a b with
      | none => rfl
      | some ad =>
        exact addrDefWf_ext (VExtends.cons_right (.bits n) Γ') (recordSubProv_wf ha1 hb1 ad had)
    | bool | float _ | pair _ _ => exact hgen rfl
  | shl t =>
    cases t with
    | bits n =>
      rcases xs with ⟨x, ⟨⟩⟩; rcases args with ⟨a, b, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      refine h1s (.shl _) ha x
        ((Bool.and_eq_true _ _).mpr ⟨hc_fr _, (Bool.and_eq_true _ _).mpr ⟨?_, rfl⟩⟩) hgood
      dsimp only [wrapKept]
      cases had : recordShlProv a b with
      | none => rfl
      | some ad =>
        exact addrDefWf_ext (VExtends.cons_right (.bits n) Γ') (recordShlProv_wf ha1 ad had)
    | bool | float _ | pair _ _ => exact hgen rfl
  | zext m n =>
    rcases xs with ⟨x, ⟨⟩⟩; rcases args with ⟨a, ⟨⟩⟩
    exact h1s (.zext m n) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
      arProvWf_ext (VExtends.cons_right (.bits n) Γ')
        (recordZextProv_wf (m := m) (n := n) ((Bool.and_eq_true _ _).mp ha).1)⟩) hgood
  | copy t =>
    cases t with
    | bits _ | bool =>
      rcases xs with ⟨x, ⟨⟩⟩; rcases args with ⟨a, ⟨⟩⟩
      exact h1s (.copy _) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
        arProvWf_ext (VExtends.cons_right _ Γ')
          (arProvWf_arArg ((Bool.and_eq_true _ _).mp ha).1)⟩) hgood
    | float _ | pair _ _ => exact hgen rfl
  | cmp o t₁ _ hm =>
    subst hm
    cases t₁ with
    | bits _ =>
      rcases xs with ⟨x, ⟨⟩⟩; rcases args with ⟨a, b, ⟨⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp ha).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
      exact h1s (.cmp o (.bits _) .bool rfl) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
        arProvWf_ext (VExtends.cons_right .bool Γ') (recordCmpImmProv_wf o ha1 hb1)⟩) hgood
    | _ => all_goals exact hgen rfl
  | not t =>
    cases t with
    | bool =>
      rcases xs with ⟨x, ⟨⟩⟩; rcases args with ⟨a, ⟨⟩⟩
      have hp := arProvWf_arArg ((Bool.and_eq_true _ _).mp ha).1
      refine h1s (.not .bool) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _, ?_⟩) hgood
      dsimp only [wrapKept]
      cases hcm : a.arProv with
      | none => rfl
      | some _ =>
        rw [hcm] at hp; dsimp only [Option.map, arProvWf] at hp ⊢
        exact checkArg_idxArg_ext (VExtends.cons_right .bool Γ') hp
    | _ => all_goals exact hgen rfl
  | _ => all_goals exact hgen rfl

private theorem tryAddrReassocOne_mapARArg (vs' : List ((t : Ty) × Val t)) {n : Nat}
    {a b : Arg (ARVal K) (.bits n)} {st : ARStep K [.bits n]} :
    tryAddrReassocOne a b = some st →
    match st with
    | .addrShl _ isSub base inv iv ivD sh hsh disp =>
      tryAddrReassocOne (mapARArg vs' a) (mapARArg vs' b) =
        some (.addrShl n isSub (evalKArg vs' base) (evalKArg vs' inv) (evalKArg vs' iv)
          ivD sh hsh disp)
    | .addrPlain _ isSub base inv iv invD ivD disp =>
      tryAddrReassocOne (mapARArg vs' a) (mapARArg vs' b) =
        some (.addrPlain n isSub (evalKArg vs' base) (evalKArg vs' inv) (evalKArg vs' iv)
          invD ivD disp)
    | _ => False := by
  intro hst
  cases a with
  | imm _ => dsimp only [tryAddrReassocOne, Arg.arOut, Arg.imm?, Option.isSome] at hst; cases hst
  | var ara =>
    cases b with
    | imm _ =>
      dsimp only [tryAddrReassocOne, Arg.arProv, ARProv.none] at hst
      split at hst <;> cases hst
    | var arb =>
      rcases ara with ⟨aout, akey, adepth, aprov⟩
      cases aout with
      | imm _ =>
        dsimp only [tryAddrReassocOne, Arg.arOut, Arg.imm?, Option.isSome] at hst; cases hst
      | var alvl =>
        rcases arb with ⟨bout, bkey, bdepth, ⟨baddr?, bzext?⟩⟩
        obtain ⟨aval, haval⟩ := evalKArg_var_eq vs' alvl
        dsimp only [tryAddrReassocOne, Arg.arOut, Arg.arDepth, Arg.arProv, Arg.imm?,
          Option.isSome] at hst
        simp only [Bool.false_eq_true, ↓reduceIte] at hst
        cases baddr? with
        | none => cases hst
        | some ad =>
          cases ad with
          | addVC _ _ _ | shlVC _ _ _ _ _ => cases hst
          | addVV x xd y yd disp | shlAddVV x xd y yd _ _ disp =>
            dsimp only at hst
            cases h1 : Nat.blt (Nat.max adepth xd) yd with
            | true =>
              rw [h1] at hst; simp only [↓reduceIte] at hst
              injection hst with heq; subst heq
              dsimp only [mapARArg, mapARVal]; rw [haval]
              dsimp only [tryAddrReassocOne, mapARProv, Arg.arOut, Arg.arDepth, Arg.arProv,
                Arg.imm?, Option.isSome, Option.map, mapAddrDef]
              simp only [h1, haval, Bool.false_eq_true, ↓reduceIte]
            | false =>
              rw [h1] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst
              cases h2 : Nat.blt (Nat.max adepth yd) xd with
              | true =>
                rw [h2] at hst; simp only [↓reduceIte] at hst
                injection hst with heq; subst heq
                dsimp only [mapARArg, mapARVal]; rw [haval]
                dsimp only [tryAddrReassocOne, mapARProv, Arg.arOut, Arg.arDepth, Arg.arProv,
                  Arg.imm?, Option.isSome, Option.map, mapAddrDef]
                simp only [h1, h2, haval, Bool.false_eq_true, ↓reduceIte]
              | false =>
                rw [h2] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst; cases hst
          | subVV x xd y yd disp | shlSubVV x xd y yd _ _ disp =>
            dsimp only at hst
            cases h1 : Nat.blt (Nat.max adepth yd) xd with
            | true =>
              rw [h1] at hst; simp only [↓reduceIte] at hst
              injection hst with heq; subst heq
              dsimp only [mapARArg, mapARVal]; rw [haval]
              dsimp only [tryAddrReassocOne, mapARProv, Arg.arOut, Arg.arDepth, Arg.arProv,
                Arg.imm?, Option.isSome, Option.map, mapAddrDef]
              simp only [h1, haval, Bool.false_eq_true, ↓reduceIte]
            | false =>
              rw [h1] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst; cases hst

private theorem tryAddrSameDispOne_mapARArg (vs' : List ((t : Ty) × Val t)) {n : Nat}
    {a b : Arg (ARVal K) (.bits n)} {st : ARStep K [.bits n]} :
    tryAddrSameDispOne a b = some st →
    match st with
    | .addrAddDisp _ base scaled outD disp =>
      tryAddrSameDispOne (mapARArg vs' a) (mapARArg vs' b) =
        some (.addrAddDisp n (evalKArg vs' base) (evalKArg vs' scaled) outD disp)
    | .addrShlDisp _ base idx outD sh hsh disp =>
      tryAddrSameDispOne (mapARArg vs' a) (mapARArg vs' b) =
        some (.addrShlDisp n (evalKArg vs' base) (evalKArg vs' idx) outD sh hsh disp)
    | _ => False := by
  intro hst
  cases a with
  | imm _ => dsimp only [tryAddrSameDispOne, Arg.arOut, Arg.imm?, Option.isSome] at hst; cases hst
  | var ara =>
    cases b with
    | imm c =>
      have hnone : tryAddrSameDispOne (.var ara) (.imm c) = none := by
        dsimp only [tryAddrSameDispOne, Arg.arOut, Arg.imm?, Option.isSome]; simp
      rw [hnone] at hst; cases hst
    | var arb =>
      rcases ara with ⟨aout, akey, adepth, ⟨aaddr?, azext?⟩⟩
      rcases arb with ⟨bout, bkey, bdepth, ⟨baddr?, bzext?⟩⟩
      cases aout with
      | imm _ =>
        dsimp only [tryAddrSameDispOne, Arg.arOut, Arg.imm?, Option.isSome] at hst; cases hst
      | var alvl =>
        cases bout with
        | imm _ =>
          dsimp only [tryAddrSameDispOne, Arg.arOut, Arg.imm?, Option.isSome] at hst; cases hst
        | var blvl =>
          obtain ⟨aval, haval⟩ := evalKArg_var_eq vs' alvl
          obtain ⟨bval, hbval⟩ := evalKArg_var_eq vs' blvl
          dsimp only [tryAddrSameDispOne, Arg.arOut, Arg.arDepth, Arg.arProv, Arg.imm?,
            Option.isSome] at hst
          simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hst
          cases baddr? with
          | none => cases hst
          | some ad =>
            cases ad with
            | shlVC idx id sh hsh d2 =>
              dsimp only at hst
              cases hsh_ok : (Nat.blt 0 sh && Nat.ble sh 3) with
              | false =>
                rw [hsh_ok] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst; cases hst
              | true =>
                rw [hsh_ok] at hst; simp only [↓reduceIte] at hst
                let lhs := tryAddrSameDispOne
                  (mapARArg vs' (.var ⟨.var alvl, akey, adepth, ⟨aaddr?, azext?⟩⟩))
                  (mapARArg vs' (.var ⟨.var blvl, bkey, bdepth,
                    ⟨some (.shlVC idx id sh hsh d2), bzext?⟩⟩))
                have hfinish : ∀ {st' : ARStep K [.bits n]}
                    (base : Arg K (.bits n)) (bd : Nat) (d1 : BitVec n),
                    (if armDispFits sh (d1 + d2) then
                      if d2 == 0#n then
                        if Nat.blt bd id then none
                        else some (.addrAddDisp n base (.var blvl) (Nat.max bd id) (d1 + d2))
                      else
                        some (.addrShlDisp n base idx (Nat.max bd id) sh hsh (d1 + d2))
                    else none) = some st' →
                    (lhs =
                      if armDispFits sh (d1 + d2) then
                        if d2 == 0#n then
                          if Nat.blt bd id then none
                          else some (.addrAddDisp n (evalKArg vs' base) (evalKArg vs' (.var blvl))
                            (Nat.max bd id) (d1 + d2))
                        else
                          some (.addrShlDisp n (evalKArg vs' base) (evalKArg vs' idx)
                            (Nat.max bd id) sh hsh (d1 + d2))
                      else none) →
                    match st' with
                    | .addrAddDisp _ base scaled outD disp =>
                      lhs = some (.addrAddDisp n (evalKArg vs' base) (evalKArg vs' scaled)
                        outD disp)
                    | .addrShlDisp _ base idx outD sh hsh disp =>
                      lhs = some (.addrShlDisp n (evalKArg vs' base) (evalKArg vs' idx)
                        outD sh hsh disp)
                    | _ => False := by
                  intro st' base bd d1 hst' hgoal
                  cases hcond : armDispFits sh (d1 + d2) with
                  | false =>
                    rw [hcond] at hst'; simp only [Bool.false_eq_true, ↓reduceIte] at hst'
                    cases hst'
                  | true =>
                    rw [hcond] at hst'; simp only [↓reduceIte] at hst'
                    cases hd20 : (d2 == 0#n) with
                    | true =>
                      rw [hd20] at hst'; simp only [↓reduceIte] at hst'
                      cases hlt : Nat.blt bd id with
                      | true =>
                        rw [hlt] at hst'; simp only [↓reduceIte] at hst'; cases hst'
                      | false =>
                        rw [hlt] at hst'; simp only [Bool.false_eq_true, ↓reduceIte] at hst'
                        injection hst' with heq; subst heq
                        simp only [hgoal, hcond, hd20, hlt, Bool.false_eq_true, ↓reduceIte]
                    | false =>
                      rw [hd20] at hst'; simp only [Bool.false_eq_true, ↓reduceIte] at hst'
                      injection hst' with heq; subst heq
                      simp only [hgoal, hcond, hd20, Bool.false_eq_true, ↓reduceIte]
                cases aaddr? with
                | none =>
                  dsimp only at hst
                  refine hfinish _ _ _ hst ?_
                  dsimp only [lhs, mapARArg, mapARVal]; rw [haval, hbval]
                  dsimp only [tryAddrSameDispOne, mapARProv, Arg.arProv, Arg.arOut, Arg.arDepth,
                    Arg.imm?, Option.isSome, Option.map, mapAddrDef]
                  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsh_ok]
                | some ad1 =>
                  cases ad1 <;>
                  · dsimp only at hst
                    refine hfinish _ _ _ hst ?_
                    dsimp only [lhs, mapARArg, mapARVal]; rw [haval, hbval]
                    dsimp only [tryAddrSameDispOne, mapARProv, Arg.arProv, Arg.arOut, Arg.arDepth,
                      Arg.imm?, Option.isSome, Option.map, mapAddrDef]
                    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsh_ok]
            | _ => cases hst

private theorem tryRangeStep_mapARArg (vs' : List ((t : Ty) × Val t)) (isOr : Bool)
    (outD next : Nat) {a b : Arg (ARVal K) .bool} {st : ARStep K [.bool]}
    (hst : tryRangeStep isOr outD next a b = some st) :
    match st with
    | .elim res =>
      tryRangeStep isOr outD next (mapARArg vs' a) (mapARArg vs' b) =
        some (.elim (mapARVal vs' res.1, ()))
    | .emit1 op' _ =>
      ∃ w cmpOp lhs hi, op' = op2 (.cmp cmpOp (.bits w)) lhs (.imm hi) ∧
        tryRangeStep isOr outD next (mapARArg vs' a) (mapARArg vs' b) =
          some (.emit1 (op2 (.cmp cmpOp (.bits w)) (evalKArg vs' lhs) (.imm hi))
            fun (r, ()) => (ARVal.fresh r next outD, ()))
    | .rangeSubCmp w cmpOp lhs lo width od =>
      tryRangeStep isOr outD next (mapARArg vs' a) (mapARArg vs' b) =
        some (.rangeSubCmp w cmpOp (evalKArg vs' lhs) lo width od)
    | _ => False := by
  cases a with
  | imm _ => dsimp only [tryRangeStep, Arg.arProv, ARProv.none] at hst; cases hst
  | var ara =>
    cases b with
    | imm c =>
      have hnone : tryRangeStep isOr outD next (.var ara) (.imm c) = none := by
        dsimp only [tryRangeStep, Arg.arProv, ARProv.none]; cases ara.prov <;> rfl
      rw [hnone] at hst; cases hst
    | var arb =>
      dsimp only [tryRangeStep, Arg.arProv] at hst
      cases ha' : ara.prov with
      | none => rw [ha'] at hst; cases hst
      | some c1 =>
        rw [ha'] at hst
        cases hb' : arb.prov with
        | none => rw [hb'] at hst; cases hst
        | some c2 =>
          rw [hb'] at hst
          rcases c1 with ⟨w1, o1, lhs1, key1, imm1⟩
          rcases c2 with ⟨w2, o2, lhs2, key2, imm2⟩
          dsimp only at hst
          have hgoal : tryRangeStep isOr outD next (mapARArg vs' (.var ara))
              (mapARArg vs' (.var arb)) =
              tryRangeStep isOr outD next
                (.var ⟨evalKArg vs' ara.out, ara.key, ara.depth,
                  some ⟨w1, o1, evalKArg vs' lhs1, key1, imm1⟩⟩)
                (.var ⟨evalKArg vs' arb.out, arb.key, arb.depth,
                  some ⟨w2, o2, evalKArg vs' lhs2, key2, imm2⟩⟩) := by
            dsimp only [mapARArg, mapARVal]; rw [ha', hb']; rfl
          by_cases hweq : w1 = w2
          · subst hweq; simp only [↓reduceDIte] at hst
            cases hkey : fKeyBeq key1 key2 with
            | false =>
              rw [hkey] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst; cases hst
            | true =>
              rw [hkey] at hst; simp only [↓reduceIte] at hst
              cases hr1 : toRangeBound o1 imm1 with
              | none => rw [hr1] at hst; dsimp only at hst; cases hst
              | some b1 =>
                cases hr2 : toRangeBound o2 imm2 with
                | none => rw [hr1, hr2] at hst; dsimp only at hst; cases hst
                | some b2 =>
                  rw [hr1, hr2] at hst; dsimp only at hst
                  cases hmatch : (if isOr then matchOrBounds b1 b2 else matchAndBounds b1 b2) with
                  | none => rw [hmatch] at hst; cases hst
                  | some p =>
                    rcases p with ⟨sgn, lo, hi⟩
                    rw [hmatch] at hst; dsimp only at hst
                    cases hemp : !(if sgn then lo.slt hi else lo.ult hi) with
                    | true =>
                      rw [hemp] at hst; simp only [↓reduceIte] at hst
                      injection hst with heq; subst heq
                      rw [hgoal]; dsimp only [tryRangeStep, Arg.arProv]
                      simp only [↓reduceDIte, hkey, ↓reduceIte, hr1, hr2, hmatch, hemp]; rfl
                    | false =>
                      rw [hemp] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst
                      cases hlo0 : (lo == 0#w1) with
                      | true =>
                        rw [hlo0] at hst; simp only [↓reduceIte] at hst
                        injection hst with heq; subst heq
                        refine ⟨w1, _, lhs1, hi, rfl, ?_⟩
                        rw [hgoal]; dsimp only [tryRangeStep, Arg.arProv]
                        simp only [↓reduceDIte, hkey, ↓reduceIte, hr1, hr2, hmatch, hemp, hlo0,
                          Bool.false_eq_true]
                      | false =>
                        rw [hlo0] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst
                        injection hst with heq; subst heq
                        rw [hgoal]; dsimp only [tryRangeStep, Arg.arProv]
                        simp only [↓reduceDIte, hkey, ↓reduceIte, hr1, hr2, hmatch, hemp, hlo0,
                          Bool.false_eq_true]
          · simp only [hweq, ↓reduceDIte] at hst; cases hst

private theorem denoteArg_idxArg_suf {suf : List Ty} {vs_suf vs' : List ((t : Ty) × Val t)}
    {Γ' : List Ty} (hvs' : CtxTypes Γ' vs') (hsuf : CtxTypes suf vs_suf)
    {t : Ty} {a : Arg K t} (hc : checkArgOut Γ' Γ'.length a = true) :
    denoteArg (vs_suf ++ vs') (idxArg (vs'.length + suf.length) a) = some (evalKArg vs' a) := by
  have hExtΓ : VExtends Γ' (suf ++ Γ') := VExtends.append_left suf Γ'
  have hExtV : VExtendsVal vs' (vs_suf ++ vs') := ⟨by simp, fun l _ => by
    rw [List.length_append, show vs_suf.length + vs'.length - 1 - l =
      vs_suf.length + (vs'.length - 1 - l) by omega]
    exact PassFlatKit.listGet?_append_right vs_suf _⟩
  have hvs'' : CtxTypes (suf ++ Γ') (vs_suf ++ vs') := by
    clear hExtΓ hExtV hc; induction hsuf with
    | nil => exact hvs' | cons _ ih => exact .cons ih
  have hc'' : checkArgOut (suf ++ Γ') (suf ++ Γ').length a = true :=
    checkArg_idxArg_ext hExtΓ hc
  have heq := denoteArg_idxArg_evalKArg hvs'' hc''
  rw [List.length_append, ← ctxTypes_len_eq hsuf, Nat.add_comm suf.length] at heq
  rw [heq, evalKArg_ext hvs' hExtV hc]

private def toLblMono (ls ls' : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ (ts : List Ty) (j : Nat) (J : Cont ts), lookupL ls ts j = some J →
    ∃ J' : Cont ts, lookupL ls' ts j = some J' ∧ ∀ xs m, J xs m → J' xs m

private theorem toLblMono_cons {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : toLblMono ls ls') {ts : List Ty} (J : Cont ts) :
    toLblMono (⟨ts, J⟩ :: ls) (⟨ts, J⟩ :: ls') := fun ts0 j J0 hlk => by
  cases j with
  | zero => dsimp only [lookupL, listGet?] at hlk ⊢; rw [hlk]; exact ⟨J0, rfl, fun _ _ hx => hx⟩
  | succ k => exact hL ts0 k J0 hlk

private theorem toLblMono_pushTup {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : toLblMono ls ls') : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    toLblMono (pushTup Js ls) (pushTup Js ls')
  | [], () => hL
  | _ :: _, (J, Js) => toLblMono_pushTup (toLblMono_cons hL J) Js

private theorem step_evalKArg_imm_eq {vs' : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg (ARVal K) t} {c : Val t} (h : a.arOut.imm? = some c) :
    (mapARArg vs' a).arOut.imm? = some c := by
  rw [mapARArg_arOut_imm?]; exact h

private theorem denoteArg_var0 (vs0 : List ((t : Ty) × Val t)) {t : Ty} (v : Val t) :
    denoteArg (⟨t, v⟩ :: vs0) (.var 0) = some (.var v) := by
  dsimp only [denoteArg, lookupV, listGet?]; rw [PassFlatKit.castTy_self]

private theorem denoteArg_var1 (vs0 : List ((t : Ty) × Val t)) {t0 t1 : Ty}
    (v0 : Val t0) (v1 : Val t1) :
    denoteArg (⟨t0, v0⟩ :: ⟨t1, v1⟩ :: vs0) (.var 1) = some (.var v1) := by
  dsimp only [denoteArg, lookupV, listGet?]; rw [PassFlatKit.castTy_self]

private theorem denoteArg_imm (vs0 : List ((t : Ty) × Val t)) {t : Ty} (c : Val t) :
    denoteArg vs0 (Arg.imm (V := K) c) = some (.imm c) := rfl

private theorem let_add_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) (m : Mem 64)
    {n : Nat} {a b : Arg K (.bits n)} {av bv : Arg Val (.bits n)} {k : TFlat rs}
    {vs0 : List ((t : Ty) × Val t)} {ls' : List ((ts : List Ty) × Cont ts)}
    (ha : denoteArg vs0 a = some av) (hb : denoteArg vs0 b = some bv)
    (hk : wp Γ₀ Q X (denote Val Cont k (⟨.bits n, av.val + bv.val⟩ :: vs0) ls') m) :
    wp Γ₀ Q X (denote Val Cont (.let_ (op2 (.add (.bits n)) a b) k) vs0 ls') m := by
  dsimp only [denote, denoteArgs, op2]
  rw [ha, hb]
  dsimp only [denote, pushTup, wp, Op.wp, OpCode.wp, vals, lift2, Ty.hasFloat]
  simpa only [Bool.false_eq_true, ↓reduceIte] using hk

private theorem add_disp_comm {n : Nat} (x disp c : BitVec n) :
    (x + disp) + c = x + c + disp := by
  rw [BitVec.add_assoc, BitVec.add_comm disp c, ← BitVec.add_assoc]

private theorem let_addSub_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) (m : Mem 64)
    {n : Nat} (isSub : Bool) {a b : Arg K (.bits n)} {av bv : Arg Val (.bits n)} {k : TFlat rs}
    {vs0 : List ((t : Ty) × Val t)} {ls' : List ((ts : List Ty) × Cont ts)}
    (ha : denoteArg vs0 a = some av) (hb : denoteArg vs0 b = some bv)
    (hk : wp Γ₀ Q X (denote Val Cont k
      (⟨.bits n, if isSub then av.val - bv.val else av.val + bv.val⟩ :: vs0) ls') m) :
    wp Γ₀ Q X (denote Val Cont
      (.let_ (op2 (if isSub then .sub (.bits n) else .add (.bits n)) a b) k) vs0 ls') m := by
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
    exact let_add_wp Γ₀ Q X m ha hb hk
  · simp only [↓reduceIte] at hk ⊢
    dsimp only [denote, denoteArgs, op2]; rw [ha, hb]
    dsimp only [denote, pushTup, wp, Op.wp, OpCode.wp, vals, lift2, Ty.hasFloat]
    simpa only [Bool.false_eq_true, ↓reduceIte] using hk

private theorem let_shl_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) (m : Mem 64)
    {n : Nat} {a : Arg K (.bits n)} {av : Arg Val (.bits n)} {sh : Nat} (hsh : sh < n)
    {k : TFlat rs} {vs0 : List ((t : Ty) × Val t)} {ls' : List ((ts : List Ty) × Cont ts)}
    (ha : denoteArg vs0 a = some av)
    (hk : wp Γ₀ Q X (denote Val Cont k (⟨.bits n, av.val <<< sh⟩ :: vs0) ls') m) :
    wp Γ₀ Q X (denote Val Cont
      (.let_ (op2 (.shl (.bits n)) a (.imm (BitVec.ofNat n sh))) k) vs0 ls') m := by
  have hsh_mod : (BitVec.ofNat n sh).toNat % n = sh := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hsh Nat.lt_two_pow_self),
      Nat.mod_eq_of_lt hsh]
  dsimp only [denote, denoteArgs, op2]
  rw [ha, denoteArg_imm]
  dsimp only [denote, pushTup, wp, Op.wp, OpCode.wp, vals, lift2, Ty.hasFloat]
  simpa only [Bool.false_eq_true, ↓reduceIte, Arg.val_imm, hsh_mod] using hk

private theorem applyARStep_addrShl_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (m : Mem 64) {Γ Γ' : List Ty} {inVD next : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)} {ρ : FEnv}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {n : Nat} (isSub : Bool) {base inv iv : Arg K (.bits n)} {ivD sh : Nat} (hsh : sh < n)
    (disp : BitVec n) (foldD : Bool)
    (hbase : checkArgOut Γ' Γ'.length base = true)
    (hinv : checkArgOut Γ' Γ'.length inv = true)
    (hiv : checkArgOut Γ' Γ'.length iv = true)
    {k : TFlat rs} {ls' : List ((ts : List Ty) × Cont ts)}
    (ih : ∀ (Γ'' : List Ty) (vs'' : List ((t : Ty) × Val t)) (vRes : BitVec n)
        (_ : vRes =
          if isSub then ((evalKArg vs' base).val - ((evalKArg vs' inv).val <<< sh)) +
            ((evalKArg vs' iv).val <<< sh) + disp
          else ((evalKArg vs' base).val + ((evalKArg vs' inv).val <<< sh)) +
            ((evalKArg vs' iv).val <<< sh) + disp),
        let r := applyARStep (rs := rs) next foldD
          (.addrShl n isSub base inv iv ivD sh hsh disp) inVD inVE vs'.length
        r.next = next + 1 → r.inDepth = inVD + 1 → r.outDepth = Γ''.length →
        VEnvAR (fupd (t := .bits n) ρ next vRes) (next + 1) (.bits n :: Γ) Γ'' (inVD + 1)
          Γ''.length r.inEnv (⟨.bits n, vRes⟩ :: vs) vs'' →
        wp Γ₀ Q X (denote Val Cont k vs'' ls') m) :
    wp Γ₀ Q X (denote Val Cont
      ((applyARStep next foldD (.addrShl n isSub base inv iv ivD sh hsh disp)
        inVD inVE vs'.length).mk k) vs' ls') m := by
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  have h0 := denoteArg_idxArg_evalKArg hV.2.2.1 hinv
  have h1 : ∀ (v0 : BitVec n),
      denoteArg (⟨.bits n, v0⟩ :: vs') (idxArg (vs'.length + 1) base) =
        some (evalKArg vs' base) := fun v0 =>
    denoteArg_idxArg_suf (suf := [.bits n]) (vs_suf := [⟨.bits n, v0⟩]) hV.2.2.1 (.cons .nil) hbase
  have h2 : ∀ (v1 v0 : BitVec n),
      denoteArg (⟨.bits n, v1⟩ :: ⟨.bits n, v0⟩ :: vs') (idxArg (vs'.length + 2) iv) =
        some (evalKArg vs' iv) := fun v1 v0 =>
    denoteArg_idxArg_suf (suf := [.bits n, .bits n]) (vs_suf := [⟨.bits n, v1⟩, ⟨.bits n, v0⟩])
      hV.2.2.1 (.cons (.cons .nil)) hiv
  have h3 : ∀ (v2 v1 v0 : BitVec n),
      denoteArg (⟨.bits n, v2⟩ :: ⟨.bits n, v1⟩ :: ⟨.bits n, v0⟩ :: vs')
        (idxArg (vs'.length + 3) iv) = some (evalKArg vs' iv) := fun v2 v1 v0 =>
    denoteArg_idxArg_suf (suf := [.bits n, .bits n, .bits n])
      (vs_suf := [⟨.bits n, v2⟩, ⟨.bits n, v1⟩, ⟨.bits n, v0⟩])
      hV.2.2.1 (.cons (.cons (.cons .nil))) hiv
  cases hd0 : (disp == 0#n) with
  | true =>
    have hd0' : disp = 0#n := eq_of_beq hd0
    dsimp only [applyARStep]; simp only [hd0, ↓reduceIte]
    refine let_shl_wp Γ₀ Q X m hsh h0 ?_
    refine let_addSub_wp Γ₀ Q X m isSub (h1 _) (denoteArg_var0 _ _) ?_
    refine let_shl_wp Γ₀ Q X m hsh (h2 _ _) ?_
    refine let_add_wp Γ₀ Q X m (denoteArg_var1 _ _ _) (denoteArg_var0 _ _) ?_
    refine ih (.bits n :: .bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
      (by simp [applyARStep, hd0]) (by simp [applyARStep, hd0])
      (by simp [applyARStep, hd0, hlen]) ?hvenv
    case hvenv =>
      simpa [applyARStep, hd0, insertTupEnv, List.length_cons, Nat.add_assoc,
        List.cons_append] using VEnvAR_push_suf_fresh hV (suf := [.bits n, .bits n, .bits n])
          (.cons (.cons (.cons .nil))) ivD
    case heq => rw [hd0']; cases isSub <;> exact (BitVec.add_zero _).symm
  | false =>
    cases foldD with
    | true =>
      dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      refine let_shl_wp Γ₀ Q X m hsh h0 ?_
      refine let_addSub_wp Γ₀ Q X m isSub (h1 _) (denoteArg_var0 _ _) ?_
      refine let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_
      refine let_shl_wp Γ₀ Q X m hsh (h3 _ _ _) ?_
      refine let_add_wp Γ₀ Q X m (denoteArg_var1 _ _ _) (denoteArg_var0 _ _) ?_
      refine ih (.bits n :: .bits n :: .bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
        (by simp [applyARStep, hd0]) (by simp [applyARStep, hd0])
        (by simp [applyARStep, hd0, hlen]) ?hvenv
      case hvenv =>
        simpa [applyARStep, hd0, insertTupEnv, List.length_cons, Nat.add_assoc,
          List.cons_append] using
          VEnvAR_push_suf_fresh hV (suf := [.bits n, .bits n, .bits n, .bits n])
            (.cons (.cons (.cons (.cons .nil)))) ivD
      case heq => cases isSub <;> exact add_disp_comm _ disp _
    | false =>
      dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      refine let_shl_wp Γ₀ Q X m hsh h0 ?_
      refine let_addSub_wp Γ₀ Q X m isSub (h1 _) (denoteArg_var0 _ _) ?_
      refine let_shl_wp Γ₀ Q X m hsh (h2 _ _) ?_
      refine let_add_wp Γ₀ Q X m (denoteArg_var1 _ _ _) (denoteArg_var0 _ _) ?_
      refine let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_
      refine ih (.bits n :: .bits n :: .bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
        (by simp [applyARStep, hd0]) (by simp [applyARStep, hd0])
        (by simp [applyARStep, hd0, hlen]) ?hvenv
      case hvenv =>
        simpa [applyARStep, hd0, insertTupEnv, List.length_cons, Nat.add_assoc,
          List.cons_append] using
          VEnvAR_push_suf_fresh hV (suf := [.bits n, .bits n, .bits n, .bits n])
            (.cons (.cons (.cons (.cons .nil)))) ivD
      case heq => cases isSub <;> rfl

private theorem applyARStep_addrPlain_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (m : Mem 64) {Γ Γ' : List Ty} {inVD next : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)} {ρ : FEnv}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {n : Nat} (isSub : Bool) {base inv iv : Arg K (.bits n)} {invD ivD : Nat}
    (disp : BitVec n) (foldD : Bool)
    (hbase : checkArgOut Γ' Γ'.length base = true)
    (hinv : checkArgOut Γ' Γ'.length inv = true)
    (hiv : checkArgOut Γ' Γ'.length iv = true)
    {k : TFlat rs} {ls' : List ((ts : List Ty) × Cont ts)}
    (ih : ∀ (Γ'' : List Ty) (vs'' : List ((t : Ty) × Val t)) (vRes : BitVec n),
        vRes = (if isSub then ((evalKArg vs' base).val - (evalKArg vs' inv).val) +
            (evalKArg vs' iv).val + disp
          else ((evalKArg vs' base).val + (evalKArg vs' inv).val) +
            (evalKArg vs' iv).val + disp) →
        let r := applyARStep (rs := rs) next foldD
          (.addrPlain n isSub base inv iv invD ivD disp) inVD inVE vs'.length
        r.next = next + 1 → r.inDepth = inVD + 1 → r.outDepth = Γ''.length →
        VEnvAR (fupd (t := .bits n) ρ next vRes) (next + 1) (.bits n :: Γ) Γ'' (inVD + 1)
          Γ''.length r.inEnv (⟨.bits n, vRes⟩ :: vs) vs'' →
        wp Γ₀ Q X (denote Val Cont k vs'' ls') m) :
    wp Γ₀ Q X (denote Val Cont
      ((applyARStep next foldD (.addrPlain n isSub base inv iv invD ivD disp)
        inVD inVE vs'.length).mk k) vs' ls') m := by
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  have h0b := denoteArg_idxArg_evalKArg hV.2.2.1 hbase
  have h0i := denoteArg_idxArg_evalKArg hV.2.2.1 hinv
  have h1 : ∀ (v0 : BitVec n),
      denoteArg (⟨.bits n, v0⟩ :: vs') (idxArg (vs'.length + 1) iv) =
        some (evalKArg vs' iv) := fun v0 =>
    denoteArg_idxArg_suf (suf := [.bits n]) (vs_suf := [⟨.bits n, v0⟩]) hV.2.2.1 (.cons .nil) hiv
  have h2 : ∀ (v1 v0 : BitVec n),
      denoteArg (⟨.bits n, v1⟩ :: ⟨.bits n, v0⟩ :: vs') (idxArg (vs'.length + 2) iv) =
        some (evalKArg vs' iv) := fun v1 v0 =>
    denoteArg_idxArg_suf (suf := [.bits n, .bits n]) (vs_suf := [⟨.bits n, v1⟩, ⟨.bits n, v0⟩])
      hV.2.2.1 (.cons (.cons .nil)) hiv
  have hfr0 : ∀ (suf : List Ty),
      checkArgOut ((.bits n :: suf) ++ Γ') ((.bits n :: suf ++ Γ').length)
        (t := .bits n) (.var (vs'.length + suf.length)) = true := by
    intro suf
    simpa [List.length_append, List.length_cons, hlen,
      Nat.add_comm suf.length] using checkArgOut_fresh_self (suf ++ Γ') (.bits n)
  cases hd0 : (disp == 0#n) with
  | true =>
    have hd0' : disp = 0#n := eq_of_beq hd0
    dsimp only [applyARStep]; simp only [hd0, ↓reduceIte]
    refine let_addSub_wp Γ₀ Q X m isSub h0b h0i ?_
    refine let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (h1 _) ?_
    refine ih (.bits n :: .bits n :: Γ') _ ?_ ?heq
      (by simp [applyARStep, hd0]) (by simp [applyARStep, hd0])
      (by simp [applyARStep, hd0, hlen]) ?hvenv
    case hvenv =>
      dsimp only [applyARStep, insertTupEnv]; simp only [hd0, ↓reduceIte]
      refine VEnvAR_push_suf_custom hV (suf := [.bits n]) (.cons .nil) _ ?_ ?_
      · have ht := checkArg_idxArg_ext
          (VExtends.cons_right (Ty.bits n) (Ty.bits n :: Γ')) (hfr0 [])
        have hi := hfr0 [.bits n]
        have hiv' := checkArg_idxArg_ext (VExtends.pushTypes_right [.bits n, .bits n] Γ') hiv
        dsimp only [pushTypes, checkArgOut, List.cons_append, List.nil_append] at ht hi hiv' ⊢
        simp only [arValWf, arProvWf, addrDefWf, Bool.and_eq_true, List.length_cons,
          List.length_nil, Nat.zero_add, Nat.add_zero] at ht hi hiv' ⊢
        exact ⟨hi, ⟨ht, hiv'⟩, trivial⟩
      · have he1 : ∀ (v1 v0 : Val (.bits n)),
            evalKArg (t := .bits n) (⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs')
              (.var (vs'.length + 1)) = .var v1 := by
          intro v1 v0
          simpa [List.length_cons] using evalKArg_fresh (⟨Ty.bits n, v0⟩ :: vs') (t := .bits n) v1
        have he0 : ∀ (v1 v0 : Val (.bits n)),
            evalKArg (t := .bits n) (⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs')
              (.var vs'.length) = .var v0 := by
          intro v1 v0; dsimp only [evalKArg]
          rw [List.length_cons, List.length_cons,
            show vs'.length + 1 + 1 - 1 - vs'.length = 1 by omega]
          simp [listGet?]
        have heiv : ∀ (v1 v0 : Val (.bits n)),
            evalKArg (⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs') iv = evalKArg vs' iv :=
          fun v1 v0 => evalKArg_ext hV.2.2.1
            (VExtendsVal.pushTup_right (ts := [.bits n, .bits n]) (v0, v1, ()) vs') hiv
        dsimp only [List.cons_append, List.nil_append, mapARVal, mapARProv, mapAddrDef, Option.map]
        rw [he1]
        refine ⟨rfl, fupd_eq ρ next _, Nat.lt_succ_self next,
          addrOptGood_of (fun _ h => by
            injection h with h; subst h; rw [he0, heiv]; simp [AddrDefGood])⟩
    case heq => rw [hd0']; cases isSub <;> exact (BitVec.add_zero _).symm
  | false =>
    cases foldD with
    | true =>
      dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      refine let_addSub_wp Γ₀ Q X m isSub h0b h0i ?_
      refine let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_
      refine let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (h2 _ _) ?_
      refine ih (.bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
        (by simp [applyARStep, hd0]) (by simp [applyARStep, hd0])
        (by simp [applyARStep, hd0, hlen]) ?hvenv
      case hvenv =>
        dsimp only [applyARStep, insertTupEnv]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
        refine VEnvAR_push_suf_custom hV (suf := [.bits n, .bits n]) (.cons (.cons .nil)) _ ?_ ?_
        · have ht := checkArg_idxArg_ext
            (VExtends.cons_right (Ty.bits n) (Ty.bits n :: Ty.bits n :: Γ')) (hfr0 [.bits n])
          have hi := hfr0 [.bits n, .bits n]
          have hiv' := checkArg_idxArg_ext
            (VExtends.pushTypes_right [.bits n, .bits n, .bits n] Γ') hiv
          dsimp only [pushTypes, checkArgOut, List.cons_append, List.nil_append] at ht hi hiv' ⊢
          simp only [arValWf, arProvWf, addrDefWf, Bool.and_eq_true, List.length_cons,
            List.length_nil, Nat.zero_add] at ht hi hiv' ⊢
          exact ⟨hi, ⟨ht, hiv'⟩, trivial⟩
        · have he2 : ∀ (v2 v1 v0 : Val (.bits n)),
              evalKArg (t := .bits n)
                (⟨Ty.bits n, v2⟩ :: ⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs')
                (.var (vs'.length + 2)) = .var v2 := by
            intro v2 v1 v0
            simpa [List.length_cons] using
              evalKArg_fresh (⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs') (t := .bits n) v2
          have he1 : ∀ (v2 v1 v0 : Val (.bits n)),
              evalKArg (t := .bits n)
                (⟨Ty.bits n, v2⟩ :: ⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs')
                (.var (vs'.length + 1)) = .var v1 := by
            intro v2 v1 v0; dsimp only [evalKArg]
            rw [List.length_cons, List.length_cons, List.length_cons,
              show vs'.length + 1 + 1 + 1 - 1 - (vs'.length + 1) = 1 by omega]
            simp [listGet?]
          have heiv : ∀ (v2 v1 v0 : Val (.bits n)),
              evalKArg (⟨Ty.bits n, v2⟩ :: ⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs') iv =
                evalKArg vs' iv :=
            fun v2 v1 v0 => evalKArg_ext hV.2.2.1
              (VExtendsVal.pushTup_right (ts := [.bits n, .bits n, .bits n])
                (v0, v1, v2, ()) vs') hiv
          dsimp only [List.cons_append, List.nil_append, mapARVal, mapARProv, mapAddrDef,
            Option.map]
          rw [he2]
          refine ⟨rfl, fupd_eq ρ next _, Nat.lt_succ_self next,
            addrOptGood_of (fun _ h => by
              injection h with h; subst h; rw [he1, heiv]; simp [AddrDefGood])⟩
      case heq => cases isSub <;> exact add_disp_comm _ disp _
    | false =>
      dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      refine let_addSub_wp Γ₀ Q X m isSub h0b h0i ?_
      refine let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (h1 _) ?_
      refine let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_
      refine ih (.bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
        (by simp [applyARStep, hd0]) (by simp [applyARStep, hd0])
        (by simp [applyARStep, hd0, hlen]) ?hvenv
      case hvenv =>
        dsimp only [applyARStep, insertTupEnv]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
        refine VEnvAR_push_suf_custom hV (suf := [.bits n, .bits n]) (.cons (.cons .nil)) _ ?_ ?_
        · have ht := checkArg_idxArg_ext
            (VExtends.pushTypes_right [Ty.bits n, Ty.bits n] (Ty.bits n :: Γ')) (hfr0 [])
          have hi := hfr0 [.bits n, .bits n]
          have hiv' := checkArg_idxArg_ext
            (VExtends.pushTypes_right [.bits n, .bits n, .bits n] Γ') hiv
          dsimp only [pushTypes, checkArgOut, List.cons_append, List.nil_append] at ht hi hiv' ⊢
          simp only [arValWf, arProvWf, addrDefWf, Bool.and_eq_true, List.length_cons,
            List.length_nil, Nat.zero_add, Nat.add_zero] at ht hi hiv' ⊢
          exact ⟨hi, ⟨ht, hiv'⟩, trivial⟩
        · have he2 : ∀ (v2 v1 v0 : Val (.bits n)),
              evalKArg (t := .bits n)
                (⟨Ty.bits n, v2⟩ :: ⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs')
                (.var (vs'.length + 2)) = .var v2 := by
            intro v2 v1 v0
            simpa [List.length_cons] using
              evalKArg_fresh (⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs') (t := .bits n) v2
          have he0 : ∀ (v2 v1 v0 : Val (.bits n)),
              evalKArg (t := .bits n)
                (⟨Ty.bits n, v2⟩ :: ⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs')
                (.var vs'.length) = .var v0 := by
            intro v2 v1 v0; dsimp only [evalKArg]
            rw [List.length_cons, List.length_cons, List.length_cons,
              show vs'.length + 1 + 1 + 1 - 1 - vs'.length = 2 by omega]
            simp [listGet?]
          have heiv : ∀ (v2 v1 v0 : Val (.bits n)),
              evalKArg (⟨Ty.bits n, v2⟩ :: ⟨Ty.bits n, v1⟩ :: ⟨Ty.bits n, v0⟩ :: vs') iv =
                evalKArg vs' iv :=
            fun v2 v1 v0 => evalKArg_ext hV.2.2.1
              (VExtendsVal.pushTup_right (ts := [.bits n, .bits n, .bits n])
                (v0, v1, v2, ()) vs') hiv
          dsimp only [List.cons_append, List.nil_append, mapARVal, mapARProv, mapAddrDef,
            Option.map]
          rw [he2]
          refine ⟨rfl, fupd_eq ρ next _, Nat.lt_succ_self next,
            addrOptGood_of (fun _ h => by
              injection h with h; subst h; rw [he0, heiv]; rfl)⟩
      case heq => cases isSub <;> rfl

private theorem applyARStep_sameDisp_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (m : Mem 64) {Γ Γ' : List Ty} {inVD next : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)} {ρ : FEnv}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {n : Nat} {st : ARStep K [.bits n]}
    (hAdd : ∀ (base scaled : Arg K (.bits n)) (outD : Nat) (disp : BitVec n),
      st = .addrAddDisp n base scaled outD disp →
      checkArgOut Γ' Γ'.length base = true ∧ checkArgOut Γ' Γ'.length scaled = true)
    (hShl : ∀ (base idx : Arg K (.bits n)) (outD sh : Nat) (hsh : sh < n) (disp : BitVec n),
      st = .addrShlDisp n base idx outD sh hsh disp →
      checkArgOut Γ' Γ'.length base = true ∧ checkArgOut Γ' Γ'.length idx = true)
    (hst : match st with | .addrAddDisp _ _ _ _ _ | .addrShlDisp _ _ _ _ _ _ _ => True | _ => False)
    (foldD : Bool) {k : TFlat rs} {ls' : List ((ts : List Ty) × Cont ts)} (aVal bVal : BitVec n)
    (hsound : match st with
      | .addrAddDisp _ base scaled _ disp =>
        ((evalKArg vs' base).val + (evalKArg vs' scaled).val) + disp = aVal + bVal
      | .addrShlDisp _ base idx _ sh _ disp =>
        ((evalKArg vs' base).val + ((evalKArg vs' idx).val <<< sh)) + disp = aVal + bVal
      | _ => False)
    (ih : ∀ (Γ'' : List Ty) (vs'' : List ((t : Ty) × Val t)),
        let r := applyARStep (rs := rs) next foldD st inVD inVE vs'.length
        r.next = next + 1 → r.inDepth = inVD + 1 → r.outDepth = Γ''.length →
        VEnvAR (fupd (t := .bits n) ρ next (aVal + bVal)) (next + 1) (.bits n :: Γ) Γ'' (inVD + 1)
          Γ''.length r.inEnv (⟨.bits n, aVal + bVal⟩ :: vs) vs'' →
        wp Γ₀ Q X (denote Val Cont k vs'' ls') m) :
    wp Γ₀ Q X (denote Val Cont
      ((applyARStep next foldD st inVD inVE vs'.length).mk k) vs' ls') m := by
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  cases st with
  | addrAddDisp _ base scaled outD disp =>
    have ⟨hb, hs⟩ := hAdd base scaled outD disp rfl
    have h0b := denoteArg_idxArg_evalKArg hV.2.2.1 hb
    have h0s := denoteArg_idxArg_evalKArg hV.2.2.1 hs
    dsimp only [applyARStep]
    refine let_add_wp Γ₀ Q X m h0b h0s ?_
    refine let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_
    simp only [Arg.val_var, Arg.val_imm]; rw [hsound]
    refine ih (.bits n :: .bits n :: Γ') _ rfl rfl (by simp [applyARStep, hlen]) ?_
    simpa [applyARStep, insertTupEnv, List.length_cons, Nat.add_assoc, List.cons_append] using
      VEnvAR_push_suf_fresh hV (suf := [.bits n]) (.cons .nil) outD
  | addrShlDisp _ base idx outD sh hsh disp =>
    have ⟨hb, hi⟩ := hShl base idx outD sh hsh disp rfl
    have h0i := denoteArg_idxArg_evalKArg hV.2.2.1 hi
    have h1b : ∀ (v0 : BitVec n),
        denoteArg (⟨.bits n, v0⟩ :: vs') (idxArg (vs'.length + 1) base) =
          some (evalKArg vs' base) := fun v0 =>
      denoteArg_idxArg_suf (suf := [.bits n]) (vs_suf := [⟨.bits n, v0⟩]) hV.2.2.1 (.cons .nil) hb
    dsimp only [applyARStep]
    refine let_shl_wp Γ₀ Q X m hsh h0i ?_
    refine let_add_wp Γ₀ Q X m (h1b _) (denoteArg_var0 _ _) ?_
    refine let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_
    simp only [Arg.val_var, Arg.val_imm]; rw [hsound]
    refine ih (.bits n :: .bits n :: .bits n :: Γ') _ rfl rfl
      (by simp [applyARStep, hlen]) ?_
    simpa [applyARStep, insertTupEnv, List.length_cons, Nat.add_assoc, List.cons_append] using
      VEnvAR_push_suf_fresh hV (suf := [.bits n, .bits n]) (.cons (.cons .nil)) outD
  | elim _ | emit1 _ _ | addrShl _ _ _ _ _ _ _ _ _
  | addrPlain _ _ _ _ _ _ _ _ => exact False.elim hst

private theorem arStepFlat_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (m : Mem 64) {Γ Γ' : List Ty} {inVD next curD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)} {ρ : FEnv}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {sig ts : List Ty} (code : OpCode sig ts) {args : Tup (Arg K) sig}
    {argsVal : Tup (Arg Val) sig}
    (hchk : checkArgs Γ args = true) (hda : denoteArgs vs args = some argsVal)
    (plan : LoopTree) (sameDepth : Bool)
    {k : TFlat rs} {ls ls' : List ((ts : List Ty) × Cont ts)}
    (ih : ∀ {ρ' next' Γ'' inVD'' inVE'' vs''} (xs : Tup Val ts),
      VEnvAR ρ' next' (pushTypes ts Γ) Γ'' inVD'' Γ''.length inVE'' (pushTup xs vs) vs'' →
      wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m →
      wp Γ₀ Q X (denote Val Cont
        (addrRangeSweepFlat curD next' plan.step1 k inVD'' inVE'' Γ''.length sameDepth) vs'' ls') m)
    (hw : OpCode.wp code (vals argsVal) fun xs =>
      wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) :
    let res := applyARStep (rs := rs) next plan.foldDisp
      ((⟨code, resolveEnvArgs inVD inVE args⟩ : Op (ARVal K) ts).arStep curD next sameDepth)
      inVD inVE vs'.length
    wp Γ₀ Q X (denote Val Cont
      (res.mk (addrRangeSweepFlat curD res.next plan.step1 k res.inDepth res.inEnv res.outDepth
        sameDepth)) vs' ls') m := by
  dsimp only
  have harArgs := argsARWf_resolveEnvArgs hV.1 hchk
  have hrel := resolveEnvArgs_rel hV hchk hda
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  let outD := if code.isLicmPure then tupMaxDepth (resolveEnvArgs inVD inVE args) else curD
  have hkeep :
      wp Γ₀ Q X (denote Val Cont
        ((applyARStep next plan.foldDisp
          (.emit1 ⟨code, tupArOut (resolveEnvArgs inVD inVE args)⟩
            (wrapKept outD next code (resolveEnvArgs inVD inVE args)))
          inVD inVE vs'.length).mk
          (addrRangeSweepFlat curD (next + ts.length) plan.step1 k
            (inVD + ts.length)
            (insertTupEnv inVD inVE
              (wrapKept outD next code (resolveEnvArgs inVD inVE args)
                (Tup.levels ts vs'.length)))
            (vs'.length + ts.length) sameDepth)) vs' ls') m := by
    dsimp only [applyARStep, denote]
    rw [denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ (checkArgs_tupArOut harArgs)]
    rw [evalKArgs_tupArOut]
    dsimp only [wp, Op.wp]
    rw [hrel.arOut_vals hV.2.2.2]
    have hg := wrapKept_good (outD := outD) hV.2.2.2 hrel hw
    refine OpCode.wp_mono code (vals argsVal) (fun xs ⟨hk2, hG'⟩ => ?_) hg
    have hpt : Γ'.length + ts.length = (pushTypes ts Γ').length := by
      rw [PassFlatKit.pushTypes_length, Nat.add_comm]
    have hOutEq : vs'.length + ts.length = (pushTypes ts Γ').length := by rw [hlen, hpt]
    have hV' := VEnvAR_push_wrapKept outD hV code harArgs xs hG'
    rw [hOutEq]
    exact ih xs (hpt ▸ hV') hk2
  cases code with
  | add t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩; rcases argsVal with ⟨av, bv, ⟨⟩⟩
      rcases hrel with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp harArgs).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp harArgs).2).1
      dsimp only [Op.arStep, resolveEnvArgs]
      have handleReassoc : ∀ {a₁ b₁ a₁' b₁'} {st : ARStep K [.bits n]},
          argARWf Γ' Γ'.length a₁ = true → argARWf Γ' Γ'.length b₁ = true →
          ArgRel (toARCtx vs vs' inVE) (.bits n) (mapARArg vs' a₁) a₁' →
          ArgRel (toARCtx vs vs' inVE) (.bits n) (mapARArg vs' b₁) b₁' →
          tryAddrReassocOne a₁ b₁ = some st →
          a₁'.val + b₁'.val = av.val + bv.val →
          let r := applyARStep (rs := rs) next plan.foldDisp st inVD inVE vs'.length
          wp Γ₀ Q X (denote Val Cont
            (r.mk (addrRangeSweepFlat curD r.next plan.step1 k r.inDepth r.inEnv r.outDepth
              sameDepth)) vs' ls') m := by
        intro a₁ b₁ a₁' b₁' st ha₁ hb₁ hra hrb hst hcomm
        have hst_wf := tryAddrReassocOne_wf ha₁ hb₁ hst
        have hst_m := tryAddrReassocOne_mapARArg vs' hst
        cases st with
        | addrShl _ isSub base inv iv ivD sh hsh disp =>
          have hs := tryAddrReassocOne_sound hV.2.2.2 hra hrb hst_m
          dsimp only [OpCode.wp, Ty.hasFloat, vals, lift2] at hw
          rw [← hcomm, ← hs.2] at hw
          exact applyARStep_addrShl_wp Γ₀ Q X m hV isSub hsh disp plan.foldDisp
            hst_wf.1 hst_wf.2.1 hst_wf.2.2 fun _ _ vRes hv hN hI hO hV' => by
              rw [hN, hI, hO]; exact ih (vRes, ()) hV' (hv ▸ hw)
        | addrPlain _ isSub base inv iv invD ivD disp =>
          have hs := tryAddrReassocOne_sound hV.2.2.2 hra hrb hst_m
          dsimp only [OpCode.wp, Ty.hasFloat, vals, lift2] at hw
          rw [← hcomm, ← hs.2] at hw
          exact applyARStep_addrPlain_wp Γ₀ Q X m hV isSub disp plan.foldDisp
            hst_wf.1 hst_wf.2.1 hst_wf.2.2 fun _ _ vRes hv hN hI hO hV' => by
              rw [hN, hI, hO]; exact ih (vRes, ()) hV' (hv ▸ hw)
        | _ => exact False.elim hst_wf
      have handleSame : ∀ {a₁ b₁ a₁' b₁'} {st : ARStep K [.bits n]},
          argARWf Γ' Γ'.length a₁ = true → argARWf Γ' Γ'.length b₁ = true →
          ArgRel (toARCtx vs vs' inVE) (.bits n) (mapARArg vs' a₁) a₁' →
          ArgRel (toARCtx vs vs' inVE) (.bits n) (mapARArg vs' b₁) b₁' →
          tryAddrSameDispOne a₁ b₁ = some st →
          a₁'.val + b₁'.val = av.val + bv.val →
          let r := applyARStep (rs := rs) next plan.foldDisp st inVD inVE vs'.length
          wp Γ₀ Q X (denote Val Cont
            (r.mk (addrRangeSweepFlat curD r.next plan.step1 k r.inDepth r.inEnv r.outDepth
              sameDepth)) vs' ls') m := by
        intro a₁ b₁ a₁' b₁' st ha₁ hb₁ hra hrb hst hcomm
        have hst_wf := tryAddrSameDispOne_wf ha₁ hb₁ hst
        have hst_m := tryAddrSameDispOne_mapARArg vs' hst
        dsimp only [OpCode.wp, Ty.hasFloat, vals, lift2] at hw
        cases st with
        | addrAddDisp _ base scaled outD disp =>
          have hs := tryAddrSameDispOne_sound hV.2.2.2 hra hrb hst_m
          exact applyARStep_sameDisp_wp Γ₀ Q X m hV
            (fun _ _ _ _ he => by cases he; exact hst_wf)
            (fun _ _ _ _ _ _ he => by cases he)
            trivial plan.foldDisp a₁'.val b₁'.val hs fun _ _ hN hI hO hV' => by
              rw [hN, hI, hO]; exact ih (a₁'.val + b₁'.val, ()) hV' (hcomm ▸ hw)
        | addrShlDisp _ base idx outD sh hsh disp =>
          have hs := tryAddrSameDispOne_sound hV.2.2.2 hra hrb hst_m
          exact applyARStep_sameDisp_wp Γ₀ Q X m hV
            (fun _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ _ he => by cases he; exact hst_wf)
            trivial plan.foldDisp a₁'.val b₁'.val hs fun _ _ hN hI hO hV' => by
              rw [hN, hI, hO]; exact ih (a₁'.val + b₁'.val, ()) hV' (hcomm ▸ hw)
        | _ => exact False.elim hst_wf
      cases hcond1 : (n == 64 && decide (0 < curD)) with
      | true =>
        simp only [↓reduceIte]
        cases h1 : tryAddrReassocOne _ _ with
        | some _ => exact handleReassoc ha1 hb1 ha hb h1 rfl
        | none =>
          cases h2 : tryAddrReassocOne _ _ with
          | some _ => exact handleReassoc hb1 ha1 hb ha h2 (BitVec.add_comm bv.val av.val)
          | none =>
            cases hcond2 : (n == 64 && sameDepth) with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hkeep
            | true =>
              simp only [↓reduceIte]
              cases h3 : tryAddrSameDispOne _ _ with
              | some _ => exact handleSame ha1 hb1 ha hb h3 rfl
              | none =>
                cases h4 : tryAddrSameDispOne _ _ with
                | some _ => exact handleSame hb1 ha1 hb ha h4 (BitVec.add_comm bv.val av.val)
                | none => exact hkeep
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hcond2 : (n == 64 && sameDepth) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hkeep
        | true =>
          simp only [↓reduceIte]
          cases h3 : tryAddrSameDispOne _ _ with
          | some _ => exact handleSame ha1 hb1 ha hb h3 rfl
          | none =>
            cases h4 : tryAddrSameDispOne _ _ with
            | some _ => exact handleSame hb1 ha1 hb ha h4 (BitVec.add_comm bv.val av.val)
            | none => exact hkeep
    | bool | float _ | pair _ _ => exact hkeep
  | and t =>
    cases t with
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩; rcases argsVal with ⟨av, bv, ⟨⟩⟩
      rcases hrel with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp harArgs).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp harArgs).2).1
      dsimp only [OpCode.wp, vals, lift2] at hw
      dsimp only [Op.arStep, resolveEnvArgs]
      cases hfalse : ((resolveEnvArg inVD inVE a).arOut.imm? == some false ||
          (resolveEnvArg inVD inVE b).arOut.imm? == some false) with
      | true =>
        simp only [↓reduceIte, applyARStep]
        have hval : (av.val && bv.val) = false := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hfalse
          rcases hfalse with h1 | h2
          · rw [arOut_imm?_eq_val hV.2.2.2 ha (step_evalKArg_imm_eq h1)]; rfl
          · rw [arOut_imm?_eq_val hV.2.2.2 hb (step_evalKArg_imm_eq h2)]; exact Bool.and_false _
        simpa [hlen, insertTupEnv] using ih (false, ())
          (VEnvAR_cons hV (ARVal.ofImm false) (arValWf_ofImm _ _ _ _) false
            (by dsimp only [mapARVal, ARVal.ofImm]; exact ARValGood.ofImm (t := .bool) false))
          (hval ▸ hw)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ha1' : ((resolveEnvArg inVD inVE a).arOut.imm? == some true) with
        | true =>
          simp only [↓reduceIte, applyARStep]
          have ha_v : av.val = true := arOut_imm?_eq_val hV.2.2.2 ha
            (step_evalKArg_imm_eq (eq_of_beq ha1'))
          rw [ha_v, Bool.true_and] at hw
          have heq_tov : mapARVal vs' (resolveEnvArg inVD inVE b).toARVal =
              (mapARArg vs' (resolveEnvArg inVD inVE b)).toARVal := by
            cases resolveEnvArg inVD inVE b <;> rfl
          simpa [hlen, insertTupEnv] using ih (bv.val, ())
            (VEnvAR_cons hV _ (arValWf_toARVal hb1) bv.val
              (by rw [heq_tov]; exact hb.toARVal_good hV.2.2.2)) hw
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hb1' : ((resolveEnvArg inVD inVE b).arOut.imm? == some true) with
          | true =>
            simp only [↓reduceIte, applyARStep]
            have hb_v : bv.val = true := arOut_imm?_eq_val hV.2.2.2 hb
              (step_evalKArg_imm_eq (eq_of_beq hb1'))
            rw [hb_v, Bool.and_true] at hw
            have heq_tov : mapARVal vs' (resolveEnvArg inVD inVE a).toARVal =
                (mapARArg vs' (resolveEnvArg inVD inVE a)).toARVal := by
              cases resolveEnvArg inVD inVE a <;> rfl
            simpa [hlen, insertTupEnv] using ih (av.val, ())
              (VEnvAR_cons hV _ (arValWf_toARVal ha1) av.val
                (by rw [heq_tov]; exact ha.toARVal_good hV.2.2.2)) hw
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hr : tryRangeStep false _ next _ _ with
            | none =>
              have hchk_ab := checkArgs_tupArOut harArgs
              dsimp only [resolveEnvArgs, tupArOut, tupMapArg] at hchk_ab
              dsimp only [applyARStep, denote, op2]
              rw [denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ hchk_ab]
              change Op.wp ⟨.and .bool, evalKArgs vs'
                  (tupArOut (resolveEnvArgs inVD inVE (a, b, ())))⟩ _
              rw [evalKArgs_tupArOut]
              dsimp only [Op.wp, resolveEnvArgs, mapARArgs]
              rw [(TRel.cons ha (.cons hb .nil)).arOut_vals hV.2.2.2]
              dsimp only [OpCode.wp, vals, lift2]
              have hfr := VEnvAR_pushTup_fresh outD (ts := [.bool]) (av.val && bv.val, ()) hV
              dsimp only [pushTypes, List.length_cons, List.length_nil] at hfr ⊢
              rw [hlen]
              exact ih (av.val && bv.val, ()) hfr hw
            | some st =>
              have hwf_st := tryRangeStep_wf false ha1 hb1 hr
              have hmap := tryRangeStep_mapARArg vs' false _ next hr
              cases st with
              | elim res =>
                have hs := tryRangeStep_sound hV.2.2.2 false ha hb hmap
                  (P := fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) hw
                obtain ⟨⟨rv, ⟨⟩⟩, hpk, hG'⟩ := hs
                rcases res with ⟨r1, ⟨⟩⟩
                dsimp only [applyARStep]
                simpa [hlen, insertTupEnv] using
                  ih (rv, ()) (VEnvAR_cons hV r1 hwf_st rv (hG' _ (.head _))) hpk
              | emit1 op' wrap =>
                obtain ⟨w, cmpOp, lhs, hi, hop', hmap'⟩ := hmap
                subst hop'
                have hs := tryRangeStep_sound hV.2.2.2 false ha hb hmap'
                  (P := fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) hw
                dsimp only [applyARStep, denote]
                rw [denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ hwf_st.1]
                dsimp only [wp, Op.wp, vals, Tup.levels, List.length_cons, List.length_nil]
                exact OpCode.wp_mono _ _ (fun ⟨rv, ⟨⟩⟩ ⟨hpk, _⟩ => by
                  have hfr := VEnvAR_pushTup_fresh outD (ts := [.bool]) (rv, ()) hV
                  dsimp only [pushTypes, List.length_cons, List.length_nil, Tup.levels,
                    freshARVals, tupFreshWith] at hfr
                  rw [hlen, hwf_st.2]
                  exact ih (rv, ()) hfr hpk) hs
              | rangeSubCmp w cmpOp lhs lo width outD =>
                have hs := tryRangeStep_sound hV.2.2.2 false ha hb hmap
                  (P := fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) hw
                have h0x := denoteArg_idxArg_evalKArg hV.2.2.1 hwf_st
                dsimp only [applyARStep, denote, denoteArgs, op2, insertTupEnv]
                rw [h0x]
                dsimp only [denote, denoteArgs, denoteArg, pushTup, lookupV, listGet?, wp, Op.wp,
                  OpCode.wp, op2, vals, lift2, liftCmp]
                simp only [PassFlatKit.castTy_self, Arg.val_imm]
                have hV2 := VEnvAR_push_suf_fresh (u := .bool)
                  (v := cmpOp.evalBits ((evalKArg vs' lhs).val - lo) width)
                  (rest_vs := [⟨.bits w, (evalKArg vs' lhs).val - lo⟩])
                  hV (suf := [.bits w]) (.cons .nil) outD
                dsimp only [List.cons_append, List.nil_append, List.length_cons,
                  List.length_nil] at hV2
                rw [show vs'.length + 1 = Γ'.length + 1 by omega,
                  show vs'.length + 2 = (.bool :: .bits w :: Γ').length by simp [hlen]] at *
                exact ih (_, ()) hV2 hs
              | _ => exact False.elim hwf_st
    | bits _ | float _ | pair _ _ => exact hkeep
  | or t =>
    cases t with
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩; rcases argsVal with ⟨av, bv, ⟨⟩⟩
      rcases hrel with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      have ha1 := ((Bool.and_eq_true _ _).mp harArgs).1
      have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp harArgs).2).1
      dsimp only [OpCode.wp, vals, lift2] at hw
      dsimp only [Op.arStep, resolveEnvArgs]
      cases htrue : ((resolveEnvArg inVD inVE a).arOut.imm? == some true ||
          (resolveEnvArg inVD inVE b).arOut.imm? == some true) with
      | true =>
        simp only [↓reduceIte, applyARStep]
        have hval : (av.val || bv.val) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq] at htrue
          rcases htrue with h1 | h2
          · rw [arOut_imm?_eq_val hV.2.2.2 ha (step_evalKArg_imm_eq h1)]; rfl
          · rw [arOut_imm?_eq_val hV.2.2.2 hb (step_evalKArg_imm_eq h2)]; exact Bool.or_true _
        simpa [hlen, insertTupEnv] using ih (true, ())
          (VEnvAR_cons hV (ARVal.ofImm true) (arValWf_ofImm _ _ _ _) true
            (by dsimp only [mapARVal, ARVal.ofImm]; exact ARValGood.ofImm (t := .bool) true))
          (hval ▸ hw)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ha1' : ((resolveEnvArg inVD inVE a).arOut.imm? == some false) with
        | true =>
          simp only [↓reduceIte, applyARStep]
          have ha_v : av.val = false := arOut_imm?_eq_val hV.2.2.2 ha
            (step_evalKArg_imm_eq (eq_of_beq ha1'))
          rw [ha_v, Bool.false_or] at hw
          have heq_tov : mapARVal vs' (resolveEnvArg inVD inVE b).toARVal =
              (mapARArg vs' (resolveEnvArg inVD inVE b)).toARVal := by
            cases resolveEnvArg inVD inVE b <;> rfl
          simpa [hlen, insertTupEnv] using ih (bv.val, ())
            (VEnvAR_cons hV _ (arValWf_toARVal hb1) bv.val
              (by rw [heq_tov]; exact hb.toARVal_good hV.2.2.2)) hw
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hb1' : ((resolveEnvArg inVD inVE b).arOut.imm? == some false) with
          | true =>
            simp only [↓reduceIte, applyARStep]
            have hb_v : bv.val = false := arOut_imm?_eq_val hV.2.2.2 hb
              (step_evalKArg_imm_eq (eq_of_beq hb1'))
            rw [hb_v, Bool.or_false] at hw
            have heq_tov : mapARVal vs' (resolveEnvArg inVD inVE a).toARVal =
                (mapARArg vs' (resolveEnvArg inVD inVE a)).toARVal := by
              cases resolveEnvArg inVD inVE a <;> rfl
            simpa [hlen, insertTupEnv] using ih (av.val, ())
              (VEnvAR_cons hV _ (arValWf_toARVal ha1) av.val
                (by rw [heq_tov]; exact ha.toARVal_good hV.2.2.2)) hw
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hr : tryRangeStep true _ next _ _ with
            | none =>
              have hchk_ab := checkArgs_tupArOut harArgs
              dsimp only [resolveEnvArgs, tupArOut, tupMapArg] at hchk_ab
              dsimp only [applyARStep, denote, op2]
              rw [denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ hchk_ab]
              change Op.wp ⟨.or .bool, evalKArgs vs'
                  (tupArOut (resolveEnvArgs inVD inVE (a, b, ())))⟩ _
              rw [evalKArgs_tupArOut]
              dsimp only [Op.wp, resolveEnvArgs, mapARArgs]
              rw [(TRel.cons ha (.cons hb .nil)).arOut_vals hV.2.2.2]
              dsimp only [OpCode.wp, vals, lift2]
              have hfr := VEnvAR_pushTup_fresh outD (ts := [.bool]) (av.val || bv.val, ()) hV
              dsimp only [pushTypes, List.length_cons, List.length_nil] at hfr ⊢
              rw [hlen]
              exact ih (av.val || bv.val, ()) hfr hw
            | some st =>
              have hwf_st := tryRangeStep_wf true ha1 hb1 hr
              have hmap := tryRangeStep_mapARArg vs' true _ next hr
              cases st with
              | elim res =>
                have hs := tryRangeStep_sound hV.2.2.2 true ha hb hmap
                  (P := fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) hw
                obtain ⟨⟨rv, ⟨⟩⟩, hpk, hG'⟩ := hs
                rcases res with ⟨r1, ⟨⟩⟩
                dsimp only [applyARStep]
                simpa [hlen, insertTupEnv] using
                  ih (rv, ()) (VEnvAR_cons hV r1 hwf_st rv (hG' _ (.head _))) hpk
              | emit1 op' wrap =>
                obtain ⟨w, cmpOp, lhs, hi, hop', hmap'⟩ := hmap
                subst hop'
                have hs := tryRangeStep_sound hV.2.2.2 true ha hb hmap'
                  (P := fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) hw
                dsimp only [applyARStep, denote]
                rw [denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ hwf_st.1]
                dsimp only [wp, Op.wp, vals, Tup.levels, List.length_cons, List.length_nil]
                exact OpCode.wp_mono _ _ (fun ⟨rv, ⟨⟩⟩ ⟨hpk, _⟩ => by
                  have hfr := VEnvAR_pushTup_fresh outD (ts := [.bool]) (rv, ()) hV
                  dsimp only [pushTypes, List.length_cons, List.length_nil, Tup.levels,
                    freshARVals, tupFreshWith] at hfr
                  rw [hlen, hwf_st.2]
                  exact ih (rv, ()) hfr hpk) hs
              | rangeSubCmp w cmpOp lhs lo width outD =>
                have hs := tryRangeStep_sound hV.2.2.2 true ha hb hmap
                  (P := fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) hw
                have h0x := denoteArg_idxArg_evalKArg hV.2.2.1 hwf_st
                dsimp only [applyARStep, denote, denoteArgs, op2, insertTupEnv]
                rw [h0x]
                dsimp only [denote, denoteArgs, denoteArg, pushTup, lookupV, listGet?, wp, Op.wp,
                  OpCode.wp, op2, vals, lift2, liftCmp]
                simp only [PassFlatKit.castTy_self, Arg.val_imm]
                have hV2 := VEnvAR_push_suf_fresh (u := .bool)
                  (v := cmpOp.evalBits ((evalKArg vs' lhs).val - lo) width)
                  (rest_vs := [⟨.bits w, (evalKArg vs' lhs).val - lo⟩])
                  hV (suf := [.bits w]) (.cons .nil) outD
                dsimp only [List.cons_append, List.nil_append, List.length_cons,
                  List.length_nil] at hV2
                rw [show vs'.length + 1 = Γ'.length + 1 by omega,
                  show vs'.length + 2 = (.bool :: .bits w :: Γ').length by simp [hlen]] at *
                exact ih (_, ()) hV2 hs
              | _ => exact False.elim hwf_st
    | bits _ | float _ | pair _ _ => all_goals exact hkeep
  | _ => all_goals exact hkeep

mutual
private theorem addrRangeSweepFlat_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    {ρ : FEnv} {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} {sameDepth : Bool} :
    (tf : TFlat rs) → (curD next : Nat) → (plan : LoopTree) →
    VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs' → toLblMono ls ls' →
    tf.wfCheck Γ Δ = true → (m : Mem 64) →
    wp Γ₀ Q X (denote Val Cont tf vs ls) m →
    wp Γ₀ Q X (denote Val Cont
      (addrRangeSweepFlat curD next plan tf inVD inVE outVD sameDepth) vs' ls') m
  | .let_ op k, curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨hop, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    obtain ⟨argsVal, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hop
    dsimp only [denote] at hw; rw [hda] at hw; dsimp only [wp, Op.wp] at hw
    have hV0 : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs' := hV.1.2.1 ▸ hV
    have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
    rw [← hlen]
    dsimp only [addrRangeSweepFlat]
    exact arStepFlat_wp Γ₀ Q X m hV0 op.code hop hda plan sameDepth
      (fun xs hV' hwk =>
        addrRangeSweepFlat_wp Γ₀ Q X (sameDepth := sameDepth) k curD _ plan.step1 hV' hL hk m hwk)
      hw
  | .roAddr _ _, _, _, _, _, _, _, _, hw => False.elim hw
  | .fnAddr _ _, _, _, _, _, _, _, _, hw => False.elim hw
  | .load t a k, curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨ha, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    have hc : checkArgs (ts := [.bits 64]) Γ (a, ()) = true :=
      (Bool.and_eq_true _ _).mpr ⟨ha, rfl⟩
    obtain ⟨av, hv_eq⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 ha
    have ha1 := resolveEnvArg_rel hV ha hv_eq
    have har := argsARWf_resolveEnvArgs hV.1 hc
    have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
    dsimp only [denote] at hw; rw [hv_eq] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat, denote]
    have ho : checkArgOut Γ' Γ'.length (resolveEnvArg inVD inVE a).arOut = true :=
      hV.1.2.1 ▸ checkArgOut_arOut ((Bool.and_eq_true _ _).mp har).1
    have hda_out := hlen ▸ denoteArg_idxArg_evalKArg hV.2.2.1 ho
    rw [hda_out]; dsimp only [wp]
    have hev : (evalKArg vs' (resolveEnvArg inVD inVE a).arOut).val = av.val := by
      rw [show evalKArg vs' (resolveEnvArg inVD inVE a).arOut =
        (mapARArg vs' (resolveEnvArg inVD inVE a)).arOut by
        cases resolveEnvArg inVD inVE a <;> rfl]
      exact ha1.arOut_val hV.2.2.2
    rcases hw with ⟨v, hv, hwk⟩
    refine ⟨v, hev ▸ hv, ?_⟩
    simpa [Tup.levels, freshARVals, tupFreshWith, ARVal.fresh, pushTup, pushTypes,
      insertTupEnv] using
      addrRangeSweepFlat_wp Γ₀ Q X (sameDepth := sameDepth) k curD _ plan.step1
        (VEnvAR_pushTup_fresh curD (ts := [t]) (v, ()) hV) hL hk m hwk
  | .store (t := tv) v a k, curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hva, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    have ⟨hv, ha⟩ := (Bool.and_eq_true _ _).mp hva
    have hc : checkArgs (ts := [tv, .bits 64]) Γ (v, a, ()) = true :=
      (Bool.and_eq_true _ _).mpr ⟨hv, (Bool.and_eq_true _ _).mpr ⟨ha, rfl⟩⟩
    obtain ⟨vv, hdv⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hv
    obtain ⟨av, hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 ha
    have hv1 := resolveEnvArg_rel hV hv hdv
    have ha1 := resolveEnvArg_rel hV ha hda
    have har := argsARWf_resolveEnvArgs hV.1 hc
    have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
    dsimp only [denote] at hw; rw [hdv, hda] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat, denote]
    have hov : checkArgOut Γ' Γ'.length (resolveEnvArg inVD inVE v).arOut = true :=
      hV.1.2.1 ▸ checkArgOut_arOut ((Bool.and_eq_true _ _).mp har).1
    have hoa : checkArgOut Γ' Γ'.length (resolveEnvArg inVD inVE a).arOut = true :=
      hV.1.2.1 ▸ checkArgOut_arOut ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp har).2).1
    have hdv_out := hlen ▸ denoteArg_idxArg_evalKArg hV.2.2.1 hov
    have hda_out := hlen ▸ denoteArg_idxArg_evalKArg hV.2.2.1 hoa
    rw [hdv_out, hda_out]; dsimp only [wp]
    have hvev : (evalKArg vs' (resolveEnvArg inVD inVE v).arOut).val = vv.val := by
      rw [show evalKArg vs' (resolveEnvArg inVD inVE v).arOut =
        (mapARArg vs' (resolveEnvArg inVD inVE v)).arOut by
        cases resolveEnvArg inVD inVE v <;> rfl]
      exact hv1.arOut_val hV.2.2.2
    have haev : (evalKArg vs' (resolveEnvArg inVD inVE a).arOut).val = av.val := by
      rw [show evalKArg vs' (resolveEnvArg inVD inVE a).arOut =
        (mapARArg vs' (resolveEnvArg inVD inVE a)).arOut by
        cases resolveEnvArg inVD inVE a <;> rfl]
      exact ha1.arOut_val hV.2.2.2
    rw [hvev, haev]
    exact ⟨hw.1, addrRangeSweepFlat_wp Γ₀ Q X k curD next plan.step1 hV hL hk _ hw.2⟩
  | .call _ bs args k _, curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨ha, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    obtain ⟨argsVal, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 ha
    have hrel := resolveEnvArgs_rel hV ha hda
    have har := argsARWf_resolveEnvArgs hV.1 ha
    have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
    dsimp only [denote] at hw; rw [hda] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat, denote]
    have hda_out := hlen ▸
      denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ (hV.1.2.1 ▸ checkArgs_tupArOut har)
    rw [hda_out, evalKArgs_tupArOut]
    dsimp only [wp]; rw [hrel.arOut_vals hV.2.2.2]
    rcases hw with ⟨P, E, hG', hP, hE⟩
    exact ⟨P, E, hG', fun r m' hp =>
      addrRangeSweepFlat_wp Γ₀ Q X (sameDepth := sameDepth) k curD _ plan.step1
        (VEnvAR_pushTup_fresh curD r hV) hL hk m' (hP r m' hp), hE⟩
  | .callTable _ bs idx args k, curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hia, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    have ⟨hi, ha⟩ := (Bool.and_eq_true _ _).mp hia
    obtain ⟨idxVal, hdi⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hi
    obtain ⟨argsVal, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 ha
    have hirel := resolveEnvArg_rel hV hi hdi
    have hrel := resolveEnvArgs_rel hV ha hda
    have hir := argsARWf_resolveEnvArgs hV.1 (ts := [i32]) (args := (idx, ()))
      ((Bool.and_eq_true _ _).mpr ⟨hi, rfl⟩)
    have har := argsARWf_resolveEnvArgs hV.1 ha
    have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
    dsimp only [denote] at hw; rw [hdi, hda] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat, denote]
    have hoi : checkArgOut Γ' Γ'.length (resolveEnvArg inVD inVE idx).arOut = true :=
      hV.1.2.1 ▸ checkArgOut_arOut ((Bool.and_eq_true _ _).mp hir).1
    have hdi_out := hlen ▸ denoteArg_idxArg_evalKArg hV.2.2.1 hoi
    have hda_out := hlen ▸
      denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ (hV.1.2.1 ▸ checkArgs_tupArOut har)
    rw [hdi_out, hda_out, evalKArgs_tupArOut]
    have hiev : (evalKArg vs' (resolveEnvArg inVD inVE idx).arOut).val = idxVal.val := by
      rw [show evalKArg vs' (resolveEnvArg inVD inVE idx).arOut =
        (mapARArg vs' (resolveEnvArg inVD inVE idx)).arOut by
        cases resolveEnvArg inVD inVE idx <;> rfl]
      exact hirel.arOut_val hV.2.2.2
    dsimp only [wp]; rw [hiev, hrel.arOut_vals hV.2.2.2]
    rcases hw with ⟨f, hf, P, E, hG', hP, hE⟩
    exact ⟨f, hf, P, E, hG', fun r m' hp =>
      addrRangeSweepFlat_wp Γ₀ Q X (sameDepth := sameDepth) k curD _ plan.step1
        (VEnvAR_pushTup_fresh curD r hV) hL hk m' (hP r m' hp), hE⟩
  | .callInd fn _ args _, _, _, _, hV, _, hwf, _, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hfa, _⟩ := (Bool.and_eq_true _ _).mp hwf
    have ⟨hf, ha⟩ := (Bool.and_eq_true _ _).mp hfa
    obtain ⟨_, hdf⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hf
    obtain ⟨_, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 ha
    dsimp only [denote] at hw; rw [hdf, hda] at hw; exact False.elim hw
  | .stackalloc size align ts body k, curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨hb, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepFlat, denote, wp] at hw ⊢
    refine ⟨hw.1, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone₁ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wp Γ₀ Q X (denote Val Cont k (pushTup res vs) ls) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          addrRangeSweepFlat_wp Γ₀ Q X (sameDepth := sameDepth) k curD (next + ts.length)
            plan.step2.2 (VEnvAR_pushTup_fresh curD res hV) hL hk m' hkr⟩
    have hL_done : toLblMono [⟨ts, done⟩] [⟨ts, done⟩] :=
      fun _ _ J hlk => ⟨J, hlk, fun _ _ h => h⟩
    simpa [Tup.levels, freshARVals, tupFreshWith, ARVal.fresh, pushTup, pushTypes,
      insertTupEnv] using
      addrRangeSweepFlat_wp Γ₀
        (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
        (fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
        (sameDepth := sameDepth) body curD (next + 1) plan.step2.1
        (VEnvAR_pushTup_fresh curD (ts := [i64]) (p, ()) hV) hL_done hb m_all
        (hw.2 p bs hal hlen m_all hm done hdone₁)
  | .jnz c t e, curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hct, he⟩ := (Bool.and_eq_true _ _).mp hwf
    have ⟨hc, ht⟩ := (Bool.and_eq_true _ _).mp hct
    obtain ⟨cv, hdc⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hc
    have hcrel := resolveEnvArg_rel hV hc hdc
    have har := argsARWf_resolveEnvArgs hV.1 (ts := [.bool]) (args := (c, ()))
      ((Bool.and_eq_true _ _).mpr ⟨hc, rfl⟩)
    have ho : checkArgOut Γ' Γ'.length (resolveEnvArg inVD inVE c).arOut = true :=
      hV.1.2.1 ▸ checkArgOut_arOut ((Bool.and_eq_true _ _).mp har).1
    have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
    have hcv : (evalKArg vs' (resolveEnvArg inVD inVE c).arOut).val = cv.val := by
      rw [show evalKArg vs' (resolveEnvArg inVD inVE c).arOut =
        (mapARArg vs' (resolveEnvArg inVD inVE c)).arOut by
        cases resolveEnvArg inVD inVE c <;> rfl]
      exact hcrel.arOut_val hV.2.2.2
    dsimp only [denote] at hw; rw [hdc] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat]
    cases hcf : (resolveEnvArg inVD inVE c).arOut with
    | imm bv =>
      rw [hcf] at hcv
      cases bv
      · exact addrRangeSweepFlat_wp Γ₀ Q X e curD next plan.step2.2 hV hL he m (hw.2 hcv.symm)
      · exact addrRangeSweepFlat_wp Γ₀ Q X t curD next plan.step2.1 hV hL ht m (hw.1 hcv.symm)
    | var v =>
      dsimp only [denote]
      have ho' : checkArgOut Γ' Γ'.length (.var v) = true := hcf ▸ ho
      have hda_out := hlen ▸ denoteArg_idxArg_evalKArg hV.2.2.1 ho'
      rw [hda_out]; dsimp only [wp]
      rw [hcf] at hcv; rw [hcv]
      exact ⟨fun h => addrRangeSweepFlat_wp Γ₀ Q X (sameDepth := sameDepth) t curD next
          plan.step2.1 hV hL ht m (hw.1 h),
        fun h => addrRangeSweepFlat_wp Γ₀ Q X (sameDepth := sameDepth) e curD next
          plan.step2.2 hV hL he m (hw.2 h)⟩
  | .jump (ts := ts) j args, _, _, _, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨_, ha⟩ := (Bool.and_eq_true _ _).mp hwf
    obtain ⟨argsVal, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 ha
    have hrel := resolveEnvArgs_rel hV ha hda
    have har := argsARWf_resolveEnvArgs hV.1 ha
    have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
    dsimp only [addrRangeSweepFlat, denote] at hw ⊢
    rw [hda] at hw
    have hda_out := hlen ▸
      denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ (hV.1.2.1 ▸ checkArgs_tupArOut har)
    rw [hda_out, evalKArgs_tupArOut]
    cases hlk : lookupL ls ts j with
    | none => rw [hlk] at hw; exact False.elim hw
    | some J =>
      rw [hlk] at hw
      obtain ⟨J', hlk', hJ⟩ := hL ts j J hlk
      rw [hlk']; dsimp only [wp] at hw ⊢
      rw [hrel.arOut_vals hV.2.2.2]; exact hJ _ m hw
  | .ret _, _, _, _, hV, _, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    obtain ⟨argsVal, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
    have hrel := resolveEnvArgs_rel hV hwf hda
    have har := argsARWf_resolveEnvArgs hV.1 hwf
    have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
    dsimp only [addrRangeSweepFlat, denote] at hw ⊢
    rw [hda] at hw
    have hda_out := hlen ▸
      denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ (hV.1.2.1 ▸ checkArgs_tupArOut har)
    rw [hda_out, evalKArgs_tupArOut]
    dsimp only [wp] at hw ⊢; rw [hrel.arOut_vals hV.2.2.2]; exact hw
  | .exit _ _, _, _, _, hV, _, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    obtain ⟨argsVal, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
    have hrel := resolveEnvArgs_rel hV hwf hda
    have har := argsARWf_resolveEnvArgs hV.1 hwf
    have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
    dsimp only [addrRangeSweepFlat, denote] at hw ⊢
    rw [hda] at hw
    have hda_out := hlen ▸
      denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ (hV.1.2.1 ▸ checkArgs_tupArOut har)
    rw [hda_out, evalKArgs_tupArOut]
    dsimp only [wp] at hw ⊢; rw [hrel.arOut_vals hV.2.2.2]; exact hw
  | .hlt, _, _, _, _, _, _, _, hw => hw
  | .group bodies k, curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨hb, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepFlat, denote, wp] at hw ⊢
    intro Js hclosed'
    have hL' := toLblMono_pushTup hL Js
    have hclosed := addrRangeSweepBFlat_closed Γ₀ Q X bodies curD next plan.stepGroup.1 hV hL' Js
      hb hclosed'
    exact addrRangeSweepFlat_wp Γ₀ Q X k curD next plan.stepGroup.2 hV hL' hk m (hw Js hclosed)
termination_by tf => sizeOf tf

private theorem addrRangeSweepBFlat_closed (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    {ρ : FEnv} {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} {sameDepth : Bool} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → (curD next : Nat) → (bsPlan : LoopBlocks) →
    VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs' → toLblMono ls ls' →
    (Js : Tup Cont sig) → tb.wfCheck Γ Δ = true →
    Closed Γ₀ Q X (denoteB Val Cont
      (addrRangeSweepBFlat curD next bsPlan tb inVD inVE outVD sameDepth) vs' ls') Js →
    Closed Γ₀ Q X (denoteB Val Cont tb vs ls) Js
  | _, .nil, _, _, _, _, _, (), _, _ => trivial
  | _, .cons (ts := ts) b bs, curD, next, bsPlan, hV, hL, (J, Js), hwf, hc' => by
    have ⟨hb, hbs⟩ := wf_cons hwf
    dsimp only [addrRangeSweepBFlat, denoteB, Closed] at hc' ⊢
    refine ⟨fun xs m hb' => ?_,
      addrRangeSweepBFlat_closed Γ₀ Q X bs curD next bsPlan.stepCons.2.2 hV hL Js hbs hc'.2⟩
    let bd := if bsPlan.stepCons.1 then curD + 1 else curD
    exact hc'.1 xs m (addrRangeSweepFlat_wp Γ₀ Q X (sameDepth := sameDepth) b bd
      (next + ts.length) bsPlan.stepCons.2.1 (VEnvAR_pushTup_fresh bd xs hV) hL hb m hb')
termination_by _ tb => sizeOf tb
end

/-- `AddrRangeOpt.addrRangeOptFlatWith` refines `Func.spec` on `denoteFunc`. -/
public theorem addrRangeOptFlatWith_spec (foldDisp : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.spec Γ (denoteFunc (as := as) (addrRangeOptFlatWith foldDisp as tf)) xs m Q X := by
  dsimp only [addrRangeOptFlatWith]
  cases (buildAddrPlan foldDisp as.length tf).2
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
  · simp only [↓reduceIte]
    dsimp only [Func.spec, Func.wp, denoteFunc] at h ⊢
    exact addrRangeSweepFlat_wp Γ Q X tf 0 as.length _ (VEnvAR_init xs)
      (fun _ _ _ hlk => by cases hlk) hwf m h

/-- `AddrRangeOpt.addrRangeOptFlatWith` preserves `Func.Wf` on `denoteFunc`. -/
public theorem addrRangeOptFlatWith_wf (foldDisp : Bool) {as rs : List Ty} (tf : TFlat rs) :
    (denoteFunc (as := as) (addrRangeOptFlatWith foldDisp as tf)).Wf :=
  Func.wf_of_denote _ rfl

/-- `denoteFunc (addrRangeOptFlatWith foldDisp as tf) =
Func.addrRangeOptWith foldDisp (denoteFunc tf)` under `wfCheck = true`. -/
public theorem denoteFunc_addrRangeOptFlatWith (foldDisp : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (addrRangeOptFlatWith foldDisp as tf) =
      Func.addrRangeOptWith foldDisp (denoteFunc (as := as) tf) := by
  dsimp only [addrRangeOptFlatWith, Func.addrRangeOptWith]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  split <;> rfl

/-- `addrRangeOptFlatWith foldDisp as tf =
reifyFunc (Func.addrRangeOptWith foldDisp (denoteFunc tf))` under `wfCheck = true`. -/
public theorem addrRangeOptFlatWith_eq (foldDisp : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    addrRangeOptFlatWith foldDisp as tf =
      reifyFunc (Func.addrRangeOptWith foldDisp (denoteFunc (as := as) tf)) := by
  rw [← denoteFunc_addrRangeOptFlatWith foldDisp tf hwf,
    reifyFunc_denoteFunc_eq _ (addrRangeOptFlatWith_wfCheck foldDisp tf hwf)]

/-- `AddrRangeOpt.addrRangeOptFlat` refines `Func.spec` on `denoteFunc`. -/
public theorem addrRangeOptFlat_spec {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.spec Γ (denoteFunc (as := as) (addrRangeOptFlat as tf)) xs m Q X :=
  addrRangeOptFlatWith_spec false tf hwf h

/-- `AddrRangeOpt.addrRangeOptFlat` preserves `Func.Wf` on `denoteFunc`. -/
public theorem addrRangeOptFlat_wf {as rs : List Ty} (tf : TFlat rs) :
    (denoteFunc (as := as) (addrRangeOptFlat as tf)).Wf :=
  Func.wf_of_denote _ rfl

/-- `denoteFunc (addrRangeOptFlat as tf) = Func.addrRangeOpt (denoteFunc tf)`
under `wfCheck = true`. -/
public theorem denoteFunc_addrRangeOptFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (addrRangeOptFlat as tf) =
      Func.addrRangeOpt (denoteFunc (as := as) tf) :=
  denoteFunc_addrRangeOptFlatWith false tf hwf

/-- `addrRangeOptFlat as tf = reifyFunc (Func.addrRangeOpt (denoteFunc tf))`
under `wfCheck = true`. -/
public theorem addrRangeOptFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    addrRangeOptFlat as tf = reifyFunc (Func.addrRangeOpt (denoteFunc (as := as) tf)) :=
  addrRangeOptFlatWith_eq false tf hwf

/-- `addrRangeOptFlatFn` preserves `wfCheck`. -/
public theorem addrRangeOptFlatFn_wfCheck (f : TFlatFn) (hwf : f.wfCheck = true) :
    (addrRangeOptFlatFn f).wfCheck = true :=
  addrRangeOptFlat_wfCheck f.body hwf

/-- `(addrRangeOptFlatFn f).toFn = ⟨f.name, f.as, f.rs, Func.addrRangeOpt f.toFn.body⟩`. -/
public theorem addrRangeOptFlatFn_toFn (f : TFlatFn) (hwf : f.wfCheck = true) :
    (addrRangeOptFlatFn f).toFn = ⟨f.name, f.as, f.rs, Func.addrRangeOpt f.toFn.body⟩ := by
  dsimp only [addrRangeOptFlatFn, TFlatFn.toFn]
  exact congrArg (Fn.mk f.name f.as f.rs) (denoteFunc_addrRangeOptFlat f.body hwf)

end AddrRangeOpt

/-- `Func.addrRangeOptWith` preserves well-formedness. -/
public theorem Func.addrRangeOptWith_wf (foldDisp : Bool) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.addrRangeOptWith foldDisp f).Wf := by
  dsimp only [Func.addrRangeOptWith]
  split
  · exact Func.wf_of_denote _ rfl
  · exact hf

/-- `Func.addrRangeOptWith` refines function contracts. -/
public theorem Func.addrRangeOptWith_spec (foldDisp : Bool) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.addrRangeOptWith foldDisp f) xs m Q X := by
  dsimp only [Func.addrRangeOptWith]
  cases hw : (AddrRangeOpt.buildAddrPlan foldDisp as.length (reifyFunc f)).2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact h
  | true =>
    simp only [↓reduceIte]
    have hwf := PassFlatKit.reifyFunc_wfCheck hf
    have hren : Func.spec Γ (denoteFunc (as := as) (reifyFunc f)) xs m Q X :=
      Func.renorm_spec hf h
    have hsp := AddrRangeOpt.addrRangeOptFlatWith_spec foldDisp (reifyFunc f) hwf hren
    dsimp only [AddrRangeOpt.addrRangeOptFlatWith] at hsp
    rw [hw] at hsp
    exact hsp

/-- `Func.addrRangeOpt` preserves relational well-formedness. -/
public theorem Func.addrRangeOpt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.addrRangeOpt f).Wf :=
  Func.addrRangeOptWith_wf false hf

/-- `Func.addrRangeOpt` refines function contracts. -/
public theorem Func.addrRangeOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.addrRangeOpt f) xs m Q X :=
  Func.addrRangeOptWith_spec false hf h

end LeanQbe.T
