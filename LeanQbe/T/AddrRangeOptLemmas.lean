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
open PassFlatKit (listGet?_self_none ctxTypes_len_eq ctxTypes_pushTup ctxTypes_listGet?_some)

/-! ## Compact `OpCode` eliminators and `ARStep` mapping -/

private theorem opCode_wrapKept_cases {sig ts : List Ty} (code : OpCode sig ts)
    {P : {sig ts : List Ty} → OpCode sig ts → Prop}
    (hAdd : ∀ n, P (.add (.bits n))) (hSub : ∀ n, P (.sub (.bits n)))
    (hShl : ∀ n, P (.shl (.bits n))) (hZext : ∀ m n, P (.zext m n))
    (hCopyBits : ∀ n, P (.copy (.bits n))) (hCopyBool : P (.copy .bool))
    (hCmpBits : ∀ o n, P (.cmp o (.bits n) .bool rfl)) (hNotBool : P (.not .bool))
    (hOther : ∀ {sig ts} (c : OpCode sig ts),
      (∀ {V : Ty → Type} d next (args : Tup (Arg (ARVal V)) sig) (xs : Tup V ts),
        wrapKept d next c args xs = freshARVals d ts xs next) → P c) : P code := by
  cases code with
  | add t => cases t with | bits n => exact hAdd n | _ => exact hOther _ fun _ _ _ _ => rfl
  | sub t => cases t with | bits n => exact hSub n | _ => exact hOther _ fun _ _ _ _ => rfl
  | shl t => cases t with | bits n => exact hShl n | _ => exact hOther _ fun _ _ _ _ => rfl
  | zext m n => exact hZext m n
  | copy t => cases t with
    | bits n => exact hCopyBits n | bool => exact hCopyBool
    | float _ | pair _ _ => exact hOther _ fun _ _ _ _ => rfl
  | cmp o t m h => subst h; cases t with
    | bits n => exact hCmpBits o n | _ => exact hOther _ fun _ _ _ _ => rfl
  | not t => cases t with | bool => exact hNotBool | _ => exact hOther _ fun _ _ _ _ => rfl
  | _ => exact hOther _ fun _ _ _ _ => rfl

private theorem opCode_arStep_cases {sig ts : List Ty} (code : OpCode sig ts)
    {P : {sig ts : List Ty} → OpCode sig ts → Prop}
    (hAdd : ∀ n, P (.add (.bits n))) (hAnd : P (.and .bool)) (hOr : P (.or .bool))
    (hOther : ∀ {sig ts} (c : OpCode sig ts),
      (∀ (args : Tup (Arg (ARVal K)) sig) curD next sd,
        ({ code := c, args := args } : Op (ARVal K) ts).arStep curD next sd =
          .emit1 ⟨c, tupArOut args⟩
            (wrapKept (if c.isLicmPure then tupMaxDepth args else curD) next c args)) → P c) :
    P code := by
  cases code with
  | add t => cases t with | bits n => exact hAdd n | _ => exact hOther _ fun _ _ _ _ => rfl
  | and t => cases t with | bool => exact hAnd | _ => exact hOther _ fun _ _ _ _ => rfl
  | or t => cases t with | bool => exact hOr | _ => exact hOther _ fun _ _ _ _ => rfl
  | _ => exact hOther _ fun _ _ _ _ => rfl

/-! ## WP Environment Bridge (`evalKArg`, `mapARVal`, `toARCtx`, `VEnvAR`) -/

private noncomputable def evalKArg (vs' : List ((t : Ty) × Val t)) : {t : Ty} → Arg K t → Arg Val t
  | _, .imm c => .imm c
  | t, .var lvl =>
    match listGet? vs' (vs'.length - 1 - lvl) with
    | some ⟨t', v⟩ => if h : t' = t then .var (h ▸ v) else .var default
    | none => .var default

private noncomputable def evalKArgs (vs' : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg K) ts → Tup (Arg Val) ts
  | [], () => ()
  | _ :: _, (a, as) => (evalKArg vs' a, evalKArgs vs' as)

private noncomputable def mapAddrDef (vs' : List ((t : Ty) × Val t)) {n : Nat} :
    AddrDef K n → AddrDef Val n
  | .addVC x dx d => .addVC (evalKArg vs' x) dx d
  | .shlVC x dx sh hsh d => .shlVC (evalKArg vs' x) dx sh hsh d
  | .addVV x dx y dy d => .addVV (evalKArg vs' x) dx (evalKArg vs' y) dy d
  | .subVV x dx y dy d => .subVV (evalKArg vs' x) dx (evalKArg vs' y) dy d
  | .shlAddVV x dx y dy sh hsh d => .shlAddVV (evalKArg vs' x) dx (evalKArg vs' y) dy sh hsh d
  | .shlSubVV x dx y dy sh hsh d => .shlSubVV (evalKArg vs' x) dx (evalKArg vs' y) dy sh hsh d

private noncomputable def mapARProv (vs' : List ((t : Ty) × Val t)) :
    {t : Ty} → ARProv K t → ARProv Val t
  | .bool, none => none
  | .bool, some cm => some ⟨cm.w, cm.op, evalKArg vs' cm.lhs, cm.lhsKey, cm.imm⟩
  | .bits _, bp =>
    { addr? := bp.addr?.map (mapAddrDef vs')
      zext? := bp.zext?.map fun zd => ⟨zd.m, zd.hm0, zd.hmn, evalKArg vs' zd.src, zd.srcKey⟩ }
  | .float _, () => ()
  | .pair _ _, () => ()

private noncomputable def mapARVal (vs' : List ((t : Ty) × Val t)) {t : Ty} (ar : ARVal K t) :
    ARVal Val t :=
  ⟨evalKArg vs' ar.out, ar.key, ar.depth, mapARProv vs' ar.prov⟩

private noncomputable def mapARVals (vs' : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (ARVal K) ts → Tup (ARVal Val) ts
  | [], () => ()
  | _ :: _, (a, as) => (mapARVal vs' a, mapARVals vs' as)

private noncomputable def mapARArg (vs' : List ((t : Ty) × Val t)) {t : Ty} :
    Arg (ARVal K) t → Arg (ARVal Val) t
  | .var ar => .var (mapARVal vs' ar)
  | .imm c => .imm c

private noncomputable def mapARArgs (vs' : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg (ARVal K)) ts → Tup (Arg (ARVal Val)) ts
  | [], () => ()
  | _ :: _, (a, as) => (mapARArg vs' a, mapARArgs vs' as)

private noncomputable def mapARStep (outD next : Nat) (vs' : List ((t : Ty) × Val t)) :
    {ts : List Ty} → ARStep K ts → ARStep Val ts
  | _, .elim res => .elim (mapARVals vs' res)
  | ts, .emit1 op _ =>
    .emit1 ⟨op.code, evalKArgs vs' op.args⟩ (fun xs => freshARVals outD ts xs next)
  | _, .rangeSubCmp w o x lo width od => .rangeSubCmp w o (evalKArg vs' x) lo width od
  | _, .addrShl n isSub base inv iv ivD sh hsh disp =>
    .addrShl n isSub (evalKArg vs' base) (evalKArg vs' inv) (evalKArg vs' iv) ivD sh hsh disp
  | _, .addrPlain n isSub base inv iv invD ivD disp =>
    .addrPlain n isSub (evalKArg vs' base) (evalKArg vs' inv) (evalKArg vs' iv) invD ivD disp
  | _, .addrAddDisp n base scaled od disp =>
    .addrAddDisp n (evalKArg vs' base) (evalKArg vs' scaled) od disp
  | _, .addrShlDisp n base idx od sh hsh disp =>
    .addrShlDisp n (evalKArg vs' base) (evalKArg vs' idx) od sh hsh disp

private theorem evalKArg_imm? (vs' : List ((t : Ty) × Val t)) {t : Ty} (x : Arg K t) :
    (evalKArg vs' x).imm? = x.imm? := by
  cases x with
  | imm _ => rfl
  | var lvl =>
    dsimp only [evalKArg]
    cases listGet? vs' (vs'.length - 1 - lvl) with
    | none => rfl
    | some p =>
      rcases p with ⟨t', _⟩; dsimp only
      by_cases h : t' = t
      · subst h; rw [dite_eq_left rfl]; rfl
      · rw [dite_eq_right h]; rfl

private theorem mapARArg_arOut (vs' : List ((t : Ty) × Val t)) {t : Ty} (x : Arg (ARVal K) t) :
    (mapARArg vs' x).arOut = evalKArg vs' x.arOut := by cases x <;> rfl

private theorem mapARArg_arDepth (vs' : List ((t : Ty) × Val t)) {t : Ty} (x : Arg (ARVal K) t) :
    (mapARArg vs' x).arDepth = x.arDepth := by cases x <;> rfl

private theorem mapARArg_arOut_imm? (vs' : List ((t : Ty) × Val t)) {t : Ty}
    (x : Arg (ARVal K) t) : (mapARArg vs' x).arOut.imm? = x.arOut.imm? := by
  rw [mapARArg_arOut]; exact evalKArg_imm? vs' x.arOut

private theorem mapARArg_arProv_addr? (vs' : List ((t : Ty) × Val t)) {n : Nat}
    (x : Arg (ARVal K) (.bits n)) :
    (mapARArg vs' x).arProv.addr? = x.arProv.addr?.map (mapAddrDef vs') := by cases x <;> rfl

private theorem mapARArg_arProv_bool (vs' : List ((t : Ty) × Val t)) (x : Arg (ARVal K) .bool) :
    (mapARArg vs' x).arProv =
      x.arProv.map (fun cm => ⟨cm.w, cm.op, evalKArg vs' cm.lhs, cm.lhsKey, cm.imm⟩) := by
  cases x with
  | imm _ => rfl
  | var ar =>
    dsimp only [mapARArg, mapARVal, Arg.arProv]
    cases h : ar.prov <;> (dsimp only [mapARProv]; rfl)

private theorem evalKArg_ext {vs' vs'' : List ((t : Ty) × Val t)} {Γ' : List Ty}
    (hvs' : CtxTypes Γ' vs') (hExt : VExtendsVal vs' vs'') {t : Ty} {a : Arg K t}
    (hc : checkArgOut Γ' Γ'.length a = true) : evalKArg vs'' a = evalKArg vs' a := by
  cases a with
  | imm _ => rfl
  | var lvl =>
    have hlen := ctxTypes_len_eq hvs'
    dsimp only [checkArgOut, PassFlatKit.OutArgOk, idxArg] at hc
    by_cases hk : lvl < Γ'.length
    · dsimp only [evalKArg]; rw [hExt.2 lvl (hlen ▸ hk)]
    · rw [ite_eq_right hk, PassFlatKit.checkArg_var_iff, listGet?_self_none] at hc; nomatch hc

private theorem mapAddrDef_ext {vs' vs'' : List ((t : Ty) × Val t)} {Γ' : List Ty}
    (hvs' : CtxTypes Γ' vs') (hExt : VExtendsVal vs' vs'') {n : Nat}
    {ad : AddrDef K n} (hwf : addrDefWf Γ' Γ'.length ad = true) :
    mapAddrDef vs'' ad = mapAddrDef vs' ad := by
  cases ad <;> (dsimp only [addrDefWf] at hwf; dsimp only [mapAddrDef])
  · rw [evalKArg_ext hvs' hExt hwf]
  · rw [evalKArg_ext hvs' hExt hwf]
  all_goals
    have hw := (Bool.and_eq_true _ _).mp hwf
    rw [evalKArg_ext hvs' hExt hw.1, evalKArg_ext hvs' hExt hw.2]

private theorem mapARVal_ext {vs' vs'' : List ((t : Ty) × Val t)} {Γ' : List Ty}
    (hvs' : CtxTypes Γ' vs') (hExt : VExtendsVal vs' vs'') {t : Ty} {ar : ARVal K t}
    (hwf : arValWf Γ' Γ'.length ar = true) : mapARVal vs'' ar = mapARVal vs' ar := by
  have ⟨ho, hp⟩ := (Bool.and_eq_true _ _).mp hwf
  dsimp only [mapARVal]; congr 1
  · exact evalKArg_ext hvs' hExt ho
  · cases t with
    | float _ | pair _ _ => rfl
    | bool =>
      cases hcm : ar.prov with
      | none => rfl
      | some _ => rw [hcm] at hp; dsimp only [arProvWf] at hp; dsimp only [mapARProv]
                  rw [evalKArg_ext hvs' hExt hp]
    | bits _ =>
      have ⟨hpa, hpz⟩ := (Bool.and_eq_true _ _).mp hp
      dsimp only [mapARProv]; congr 1
      · cases had : ar.prov.addr? with
        | none => rfl
        | some _ => rw [had] at hpa; exact congrArg some (mapAddrDef_ext hvs' hExt hpa)
      · cases hzd : ar.prov.zext? with
        | none => rfl
        | some _ =>
          rw [hzd] at hpz; dsimp only [Option.map] at hpz ⊢; rw [evalKArg_ext hvs' hExt hpz]

private theorem evalKArg_fresh (vs' : List ((t : Ty) × Val t)) {t : Ty} (v : Val t) :
    evalKArg (⟨t, v⟩ :: vs') (.var vs'.length) = .var v := by
  dsimp only [evalKArg]
  rw [List.length_cons, Nat.add_sub_cancel, Nat.sub_self]
  dsimp only [listGet?]; rw [dite_eq_left rfl]

private theorem denoteArg_idxArg_evalKArg {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    (hvs' : CtxTypes Γ' vs') {t : Ty} {a : Arg K t}
    (hc : checkArgOut Γ' Γ'.length a = true) :
    denoteArg vs' (idxArg vs'.length a) = some (evalKArg vs' a) := by
  cases a with
  | imm _ => rfl
  | var lvl =>
    have hlen := ctxTypes_len_eq hvs'
    dsimp only [checkArgOut, PassFlatKit.OutArgOk, idxArg] at hc ⊢; rw [hlen] at hc
    by_cases hk : lvl < vs'.length
    · rw [ite_eq_left hk] at hc ⊢
      obtain ⟨v, hv⟩ := ctxTypes_listGet?_some hvs' (PassFlatKit.checkArg_var_iff.mp hc)
      dsimp only [evalKArg]
      rw [PassFlatKit.denoteArg_var_of_listGet? hv, hv]; dsimp only; rw [dite_eq_left rfl]
    · rw [ite_eq_right hk, PassFlatKit.checkArg_var_iff, ← hlen, listGet?_self_none] at hc; cases hc

private theorem evalKArgs_tupArOut (vs' : List ((t : Ty) × Val t)) {ts : List Ty}
    (args : Tup (Arg (ARVal K)) ts) :
    evalKArgs vs' (tupArOut args) = tupArOut (mapARArgs vs' args) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih =>
    rcases args with ⟨a, as⟩
    dsimp only [tupArOut, tupMapArg, mapARArgs, evalKArgs]
    rw [← mapARArg_arOut vs' a, ih as]

private theorem denoteArgs_idxArgs_evalKArgs {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    (hvs' : CtxTypes Γ' vs') {ts : List Ty} (args : Tup (Arg K) ts)
    (hc : checkArgs Γ' (idxArgs Γ'.length args) = true) :
    denoteArgs vs' (idxArgs vs'.length args) = some (evalKArgs vs' args) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih =>
    rcases args with ⟨a, as⟩
    dsimp only [idxArgs, checkArgs] at hc
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    dsimp only [idxArgs, denoteArgs, evalKArgs]
    rw [denoteArg_idxArg_evalKArg hvs' h1, ih as h2]

private noncomputable def toARCtx (vs vs' : List ((t : Ty) × Val t))
    (inVE : Trie ((t : Ty) × ARVal K t)) : Ctx (ARVal Val) Val :=
  match vs with
  | [] => []
  | ⟨t, v⟩ :: rest =>
    let ar := match inVE.find? rest.length with
      | some ⟨t', a⟩ => if h : t' = t then h ▸ mapARVal vs' a else ARVal.ofImm v
      | none => ARVal.ofImm v
    ⟨t, ar, v⟩ :: toARCtx rest vs' inVE

private theorem toARCtx_insert_above (rest vs' : List ((t : Ty) × Val t))
    (inVE : Trie ((t : Ty) × ARVal K t)) {n : Nat} (hn : rest.length ≤ n)
    {t : Ty} (ar : ARVal K t) :
    toARCtx rest vs' (inVE.insert n ⟨t, ar⟩) = toARCtx rest vs' inVE := by
  induction rest with
  | nil => rfl
  | cons hd rest' ih =>
    rcases hd with ⟨_, _⟩
    have hlt : rest'.length < n := Nat.lt_of_succ_le hn
    dsimp only [toARCtx]
    rw [Trie.find?_insert_ne _ _ (Nat.ne_of_lt hlt), ih (Nat.le_of_lt hlt)]

private theorem toARCtx_ext_aux (vs : List ((t : Ty) × Val t)) {vs' vs'' : List ((t : Ty) × Val t)}
    {Γ' : List Ty} (hvs' : CtxTypes Γ' vs') (hExt : VExtendsVal vs' vs'')
    (inVE : Trie ((t : Ty) × ARVal K t))
    (hall : ∀ (l : Nat) (t : Ty) (ar : ARVal K t),
      l < vs.length → inVE.find? l = some ⟨t, ar⟩ → arValWf Γ' Γ'.length ar = true) :
    toARCtx vs vs'' inVE = toARCtx vs vs' inVE := by
  induction vs with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨t, _⟩
    dsimp only [toARCtx]
    rw [ih fun l t' ar hl hf => hall l t' ar (Nat.lt_succ_of_lt hl) hf]
    cases hf : inVE.find? rest.length with
    | none => rfl
    | some p =>
      rcases p with ⟨t', a⟩; dsimp only
      by_cases hteq : t' = t
      · subst hteq
        rw [dite_eq_left rfl, dite_eq_left rfl,
          mapARVal_ext hvs' hExt (hall rest.length t' a (Nat.lt_succ_self _) hf)]
      · rw [dite_eq_right hteq, dite_eq_right hteq]

private def VEnvAR (ρ : FEnv) (next : Nat) (Γ Γ' : List Ty) (inVD outVD : Nat)
    (inVE : Trie ((t : Ty) × ARVal K t)) (vs vs' : List ((t : Ty) × Val t)) : Prop :=
  ARVEnvWf Γ Γ' inVD outVD inVE ∧ CtxTypes Γ vs ∧ CtxTypes Γ' vs' ∧
    ARGood ρ next (toARCtx vs vs' inVE)

private theorem VEnvAR_find_wf {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs') :
    ∀ (l : Nat) (t : Ty) (ar : ARVal K t),
      l < vs.length → inVE.find? l = some ⟨t, ar⟩ → arValWf Γ' Γ'.length ar = true := by
  intro l t ar hl hf
  have hInE : PassFlatKit.InETypeOk (fun _ a => arValWf Γ' outVD a = true) Γ inVD inVE :=
    ⟨hV.1.1, hV.1.2.2⟩
  exact hV.1.2.1 ▸ hInE.find_of_lt (by rw [← hV.1.1, ctxTypes_len_eq hV.2.1]; exact hl) hf

private theorem toARCtx_ext {ρ next Γ Γ' inVD inVE vs vs' vs''}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs') (hExt : VExtendsVal vs' vs'') :
    toARCtx vs vs'' inVE = toARCtx vs vs' inVE :=
  toARCtx_ext_aux vs hV.2.2.1 hExt inVE (VEnvAR_find_wf hV)

private theorem mapARProv_none (vs' : List ((t : Ty) × Val t)) (t : Ty) :
    mapARProv vs' (t := t) .none = .none := by cases t <;> rfl

private theorem VEnvAR_cons {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs')
    {t : Ty} (ar : ARVal K t) (har : arValWf Γ' outVD ar = true) (v : Val t)
    (hgood : ARValGood ρ next (mapARVal vs' ar) v) :
    VEnvAR ρ next (t :: Γ) Γ' (inVD + 1) outVD (inVE.insert inVD ⟨t, ar⟩) (⟨t, v⟩ :: vs) vs' := by
  have hlen : vs.length = inVD := (ctxTypes_len_eq hV.2.1).symm.trans hV.1.1
  refine ⟨ARVEnvWf_cons hV.1 har, .cons hV.2.1, hV.2.2.1, ?_⟩
  dsimp only [toARCtx]
  rw [hlen, Trie.find?_insert_self, toARCtx_insert_above vs vs' inVE (Nat.le_of_eq hlen) ar]
  dsimp only; rw [dite_eq_left rfl]
  exact hV.2.2.2.cons hgood

private theorem VEnvAR_extend_out_pure {ρ next Γ Γ' Γ'' inVD inVE vs vs' vs''}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    (hExtΓ : VExtends Γ' Γ'') (hExtV : VExtendsVal vs' vs'') (hctx'' : CtxTypes Γ'' vs'') :
    VEnvAR ρ next Γ Γ'' inVD Γ''.length inVE vs vs'' :=
  ⟨ARVEnvWf_extend_out hV.1 hExtΓ, hV.2.1, hctx'', by rw [toARCtx_ext hV hExtV]; exact hV.2.2.2⟩

private theorem VEnvAR_pushTup_fresh (d : Nat) {ts : List Ty} (xs : Tup Val ts)
    {ρ next Γ Γ' inVD outVD inVE vs vs'} (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs') :
    VEnvAR (fupdTup ρ next xs) (next + ts.length) (pushTypes ts Γ) (pushTypes ts Γ')
      (inVD + ts.length) (outVD + ts.length)
      (insertTupEnv inVD inVE (freshARVals d ts (Tup.levels ts outVD) next))
      (pushTup xs vs) (pushTup xs vs') := by
  induction ts generalizing ρ next Γ Γ' inVD outVD inVE vs vs' with
  | nil => exact hV
  | cons t ts ih =>
    rcases xs with ⟨x, xs⟩
    obtain rfl : outVD = Γ'.length := hV.1.2.1.symm
    dsimp only [Tup.levels, freshARVals, tupFreshWith, pushTypes, pushTup, insertTupEnv, fupdTup]
    have hV1 := VEnvAR_extend_out_pure hV (PassFlatKit.LvlExtends.cons_right t Γ')
      (PassFlatKit.LvlExtends.cons_right ⟨t, x⟩ vs') (.cons hV.2.2.1)
    have hV1' : VEnvAR (fupd ρ next x) (next + 1) Γ (t :: Γ') inVD (Γ'.length + 1) inVE vs
        (⟨t, x⟩ :: vs') := ⟨hV1.1, hV1.2.1, hV1.2.2.1, fun p hp => (hV1.2.2.2 p hp).upd x⟩
    have hgood : ARValGood (fupd ρ next x) (next + 1)
        (mapARVal (⟨t, x⟩ :: vs') (ARVal.fresh (t := t) Γ'.length next d)) x := by
      have hlen' : vs'.length = Γ'.length := (ctxTypes_len_eq hV.2.2.1).symm
      dsimp only [mapARVal, ARVal.fresh]; rw [← hlen', evalKArg_fresh, mapARProv_none]
      exact ⟨rfl, fupd_eq ρ next x, Nat.lt_succ_self next, ARProvGood.none⟩
    have hV2 := VEnvAR_cons hV1' (ARVal.fresh Γ'.length next d) (arValWf_fresh Γ' t next d) x hgood
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm next ts.length 1,
      ← Nat.add_assoc, Nat.add_right_comm inVD ts.length 1,
      ← Nat.add_assoc, Nat.add_right_comm Γ'.length ts.length 1]
    exact ih xs hV2

private theorem VEnvAR_init {as : List Ty} (xs : Tup Val as) :
    VEnvAR (fupdTup (fun _ _ => default) 0 xs) as.length (pushTypes as []) (pushTypes as [])
      as.length as.length (initEnv (fun x next => ARVal.fresh x next 0) as)
      (pushTup xs []) (pushTup xs []) := by
  have h0 : VEnvAR (fun _ _ => default) 0 [] [] 0 0 .empty [] [] :=
    ⟨⟨rfl, rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩, .nil, .nil, fun _ hp => nomatch hp⟩
  simpa [initEnv] using VEnvAR_pushTup_fresh 0 xs h0

private theorem ctxTypes_append {suf Γ' : List Ty} {vs_suf vs' : List ((t : Ty) × Val t)}
    (hsuf : CtxTypes suf vs_suf) (hvs' : CtxTypes Γ' vs') :
    CtxTypes (suf ++ Γ') (vs_suf ++ vs') := by
  induction hsuf with
  | nil => exact hvs'
  | cons _ ih => exact .cons ih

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
  have hV1 := VEnvAR_extend_out_pure hV (PassFlatKit.LvlExtends.append_right (u :: suf) Γ')
    ((PassFlatKit.LvlExtends.append_right rest_vs vs').trans
      (PassFlatKit.LvlExtends.cons_right (⟨u, v⟩ : (t : Ty) × Val t) (rest_vs ++ vs')))
    (.cons (ctxTypes_append hrest hV.2.2.1))
  exact VEnvAR_cons ⟨hV1.1, hV1.2.1, hV1.2.2.1, fun p hp => (hV1.2.2.2 p hp).upd v⟩ ar har v hgood

private theorem VEnvAR_push_suf_fresh {ρ next Γ Γ' inVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {u : Ty} {suf : List Ty} {v : Val u} {rest_vs : List ((t : Ty) × Val t)}
    (hrest : CtxTypes suf rest_vs) (d : Nat) :
    VEnvAR (fupd ρ next v) (next + 1) (u :: Γ) ((u :: suf) ++ Γ') (inVD + 1)
      ((u :: suf ++ Γ').length)
      (inVE.insert inVD ⟨u, ARVal.fresh (vs'.length + rest_vs.length) next d⟩)
      (⟨u, v⟩ :: vs) (⟨u, v⟩ :: rest_vs ++ vs') := by
  have har : arValWf ((u :: suf) ++ Γ') ((u :: suf ++ Γ').length)
      (ARVal.fresh (t := u) (vs'.length + rest_vs.length) next d) = true := by
    simpa [List.length_append, List.length_cons, ctxTypes_len_eq hV.2.2.1, ctxTypes_len_eq hrest,
      Nat.add_comm rest_vs.length] using arValWf_fresh (suf ++ Γ') u next d
  have hgood : ARValGood (fupd ρ next v) (next + 1)
      (mapARVal (⟨u, v⟩ :: rest_vs ++ vs')
        (ARVal.fresh (t := u) (vs'.length + rest_vs.length) next d)) v := by
    have hfr := evalKArg_fresh (rest_vs ++ vs') v
    rw [List.length_append, Nat.add_comm rest_vs.length] at hfr
    dsimp only [mapARVal, ARVal.fresh, List.cons_append]; rw [hfr, mapARProv_none]
    exact ⟨rfl, fupd_eq ρ next v, Nat.lt_succ_self next, ARProvGood.none⟩
  exact VEnvAR_push_suf_custom hV hrest _ har hgood

private theorem member_toARCtx {Γ : List Ty} {vs vs' : List ((t : Ty) × Val t)}
    (hctx : CtxTypes Γ vs) {inVE : Trie ((t : Ty) × ARVal K t)}
    {t : Ty} {idx : Nat} {v : Val t} {ar : ARVal K t}
    (hv : listGet? vs idx = some ⟨t, v⟩)
    (hf : inVE.find? (vs.length - 1 - idx) = some ⟨t, ar⟩) :
    ⟨t, mapARVal vs' ar, v⟩ ∈ toARCtx vs vs' inVE := by
  induction hctx generalizing idx with
  | nil => nomatch hv
  | @cons t₀ _ _ rest _ ih =>
    cases idx with
    | zero =>
      dsimp only [listGet?] at hv; cases hv; dsimp only [toARCtx]
      rw [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] at hf
      rw [hf]; dsimp only; rw [dite_eq_left rfl]; exact List.Mem.head _
    | succ i =>
      dsimp only [listGet?] at hv
      rw [List.length_cons, Nat.add_sub_cancel, Nat.sub_succ,
        ← Nat.sub_one, Nat.sub_right_comm] at hf
      exact List.Mem.tail _ (ih hv hf)

private theorem resolveEnvArg_rel {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs')
    {t : Ty} {a : Arg K t} {aVal : Arg Val t}
    (hc : checkArg Γ t a = true) (hda : denoteArg vs a = some aVal) :
    ArgRel (toARCtx vs vs' inVE) t (mapARArg vs' (resolveEnvArg inVD inVE a)) aVal := by
  cases a with
  | imm c => dsimp only [denoteArg] at hda; cases hda; exact .imm c
  | var idx =>
    have hget := PassFlatKit.checkArg_var_iff.mp hc
    obtain ⟨ar, hf, _⟩ := hV.1.2.2 t idx (PassFlatKit.listGet?_lt_length hget) hget
    obtain ⟨v, hv⟩ := ctxTypes_listGet?_some hV.2.1 hget
    rw [PassFlatKit.denoteArg_var_of_listGet? hv] at hda; cases hda
    have hlen : vs.length = inVD := (ctxTypes_len_eq hV.2.1).symm.trans hV.1.1
    dsimp only [resolveEnvArg, lookupEnv]; rw [hf]; dsimp only; rw [PassFlatKit.castTy_self]
    exact .var (member_toARCtx hV.2.1 hv (hlen ▸ hf))

private theorem resolveEnvArgs_rel {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs') {ts : List Ty}
    {args : Tup (Arg K) ts} {argsVal : Tup (Arg Val) ts}
    (hc : checkArgs Γ args = true) (hda : denoteArgs vs args = some argsVal) :
    TRel (ArgRel (toARCtx vs vs' inVE))
      (mapARArgs vs' (resolveEnvArgs inVD inVE args)) argsVal := by
  induction ts with
  | nil => exact .nil
  | cons _ _ ih =>
    rcases args with ⟨a, as⟩; rcases argsVal with ⟨av, avs⟩
    dsimp only [checkArgs] at hc; have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
    dsimp only [denoteArgs] at hda
    cases hd1 : denoteArg vs a with
    | none => rw [hd1] at hda; cases hda
    | some v1 =>
      rw [hd1] at hda
      cases hd2 : denoteArgs vs as with
      | none => rw [hd2] at hda; cases hda
      | some vs2 =>
        rw [hd2] at hda; dsimp only at hda
        rcases Prod.mk.inj (Option.some.inj hda) with ⟨rfl, rfl⟩
        exact .cons (resolveEnvArg_rel hV hc1 hd1) (ih hc2 hd2)

/-! ## `mapARVal` commutation with provenance and `ARStep` builders -/

private theorem mapAddrDef_shiftDisp (vs' : List ((t : Ty) × Val t)) {n : Nat}
    (c : BitVec n) (ad : AddrDef K n) :
    mapAddrDef vs' (ad.shiftDisp c) = (mapAddrDef vs' ad).shiftDisp c := by
  cases ad <;> rfl

private theorem mapARVal_recordAddProv (vs' : List ((t : Ty) × Val t)) {n : Nat}
    (a b : Arg (ARVal K) (.bits n)) :
    (recordAddProv a b).map (mapAddrDef vs') = recordAddProv (mapARArg vs' a) (mapARArg vs' b) := by
  have hho := mapARArg_arOut vs' (t := .bits n); have hhd := mapARArg_arDepth vs' (t := .bits n)
  dsimp only [recordAddProv]
  cases (n != 64)
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      mapARArg_arOut_imm?, mapARArg_arOut_imm?, mapARArg_arProv_addr?, mapARArg_arProv_addr?]
    cases a.arOut.imm? <;> cases b.arOut.imm?
    · cases a.arProv.addr? with
      | none =>
        cases b.arProv.addr? with
        | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
        | some ad2 =>
          cases ad2 <;> (dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]; try rw [hho, hhd])
      | some ad1 =>
        cases ad1 with
        | addVC _ _ _ =>
          cases b.arProv.addr? with
          | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]
          | some ad2 => cases ad2 <;> (dsimp only [Option.map, mapAddrDef]; try rw [hho, hhd])
        | shlVC _ _ sh1 _ _ =>
          cases b.arProv.addr? with
          | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
          | some ad2 =>
            cases ad2 with
            | addVC _ _ _ => dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]
            | shlVC _ _ sh2 _ _ =>
              dsimp only [Option.map, mapAddrDef]
              cases (sh1 == sh2)
              · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
                dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
              · rfl
            | _ => dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
        | _ =>
          cases b.arProv.addr? with
          | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
          | some ad2 =>
            cases ad2 <;> (dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]; try rw [hho, hhd])
    · cases a.arProv.addr? with
      | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]
      | some ad1 => exact congrArg some (mapAddrDef_shiftDisp vs' _ ad1)
    · cases b.arProv.addr? with
      | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]
      | some ad2 => exact congrArg some (mapAddrDef_shiftDisp vs' _ ad2)
    · rfl
  · rfl

private theorem mapARVal_recordSubProv (vs' : List ((t : Ty) × Val t)) {n : Nat}
    (a b : Arg (ARVal K) (.bits n)) :
    (recordSubProv a b).map (mapAddrDef vs') = recordSubProv (mapARArg vs' a) (mapARArg vs' b) := by
  have hho := mapARArg_arOut vs' (t := .bits n); have hhd := mapARArg_arDepth vs' (t := .bits n)
  dsimp only [recordSubProv]
  cases (n != 64)
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      mapARArg_arOut_imm?, mapARArg_arOut_imm?, mapARArg_arProv_addr?, mapARArg_arProv_addr?]
    cases a.arOut.imm? <;> cases b.arOut.imm?
    · cases a.arProv.addr? with
      | none =>
        cases b.arProv.addr? with
        | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
        | some ad2 =>
          cases ad2 <;> (dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]; try rw [hho, hhd])
      | some ad1 =>
        cases ad1 with
        | addVC _ _ _ =>
          cases b.arProv.addr? with
          | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]
          | some ad2 => cases ad2 <;> (dsimp only [Option.map, mapAddrDef]; try rw [hho, hhd])
        | shlVC _ _ sh1 _ _ =>
          cases b.arProv.addr? with
          | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
          | some ad2 =>
            cases ad2 with
            | addVC _ _ _ => dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]
            | shlVC _ _ sh2 _ _ =>
              dsimp only [Option.map, mapAddrDef]
              cases (sh1 == sh2)
              · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
                dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
              · rfl
            | _ => dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
        | _ =>
          cases b.arProv.addr? with
          | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hho, hhd, hhd]
          | some ad2 =>
            cases ad2 <;> (dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]; try rw [hho, hhd])
    · cases a.arProv.addr? with
      | none => dsimp only [Option.map, mapAddrDef]; rw [hho, hhd]
      | some ad1 => exact congrArg some (mapAddrDef_shiftDisp vs' _ ad1)
    · rfl
    · rfl
  · rfl

private theorem mapARVal_recordShlProv (vs' : List ((t : Ty) × Val t)) {n : Nat}
    (a b : Arg (ARVal K) (.bits n)) :
    (recordShlProv a b).map (mapAddrDef vs') = recordShlProv (mapARArg vs' a) (mapARArg vs' b) := by
  dsimp only [recordShlProv]
  cases (n != 64)
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      mapARArg_arOut_imm?, mapARArg_arProv_addr?]
    cases b.arOut.imm? with
    | none => rfl
    | some k =>
      dsimp only
      by_cases hkn : 0 < k.toNat ∧ k.toNat < n
      · rw [dite_eq_left hkn, dite_eq_left hkn]
        cases a.arProv.addr? with
        | none => dsimp only [Option.map, mapAddrDef]; rw [mapARArg_arOut, mapARArg_arDepth]
        | some ad1 =>
          cases ad1 with
          | addVC _ _ _ | addVV _ _ _ _ _ | subVV _ _ _ _ _ => rfl
          | shlVC _ _ sh _ _ | shlAddVV _ _ _ _ sh _ _ | shlSubVV _ _ _ _ sh _ _ =>
            dsimp only [Option.map, mapAddrDef]
            by_cases hsum : sh + k.toNat < n
            · rw [dite_eq_left hsum, dite_eq_left hsum]
            · rw [dite_eq_right hsum, dite_eq_right hsum]
      · rw [dite_eq_right hkn, dite_eq_right hkn]; rfl
  · rfl

private theorem mapARProv_recordZextProv (vs' : List ((t : Ty) × Val t)) (m n : Nat)
    (a : Arg (ARVal K) (.bits m)) :
    mapARProv vs' (t := .bits n) (recordZextProv m n a) =
      recordZextProv m n (mapARArg vs' a) := by
  dsimp only [recordZextProv]
  by_cases h : 0 < m ∧ m < n
  · rw [dite_eq_left h, dite_eq_left h]
    cases a with
    | imm _ => rfl
    | var ar =>
      rcases ar with ⟨_, _, _, prov⟩
      dsimp only [mapARArg, mapARVal, mapARProv, Arg.arProv, Arg.arOut, Arg.arKey]
      cases prov.zext? <;> rfl
  · rw [dite_eq_right h, dite_eq_right h]; rfl

private theorem mapARProv_recordCmpImmProv (vs' : List ((t : Ty) × Val t)) {w : Nat} (o : CmpOp)
    (a b : Arg (ARVal K) (.bits w)) :
    mapARProv vs' (t := .bool) (recordCmpImmProv o a b) =
      recordCmpImmProv o (mapARArg vs' a) (mapARArg vs' b) := by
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
        dsimp only [Option.map]; cases (BitVec.setWidth w (BitVec.setWidth zd.m c) == c) <;> rfl
  dsimp only [recordCmpImmProv]; rw [mapARArg_arOut_imm?, mapARArg_arOut_imm?]
  cases a.arOut.imm? <;> cases b.arOut.imm?
  · rfl
  · exact congrArg some (mkEq o a _)
  · exact congrArg some (mkEq o.swap b _)
  · exact congrArg some (mkEq o a _)

private theorem mapARVal_fresh (vs' : List ((t : Ty) × Val t)) {u : Ty} (v : Val u)
    (next d : Nat) :
    mapARVal (⟨u, v⟩ :: vs') (ARVal.fresh (t := u) vs'.length next d) = ARVal.fresh v next d := by
  dsimp only [mapARVal, ARVal.fresh]; rw [evalKArg_fresh, mapARProv_none]

private theorem mapARVal_wrapKept_single (d : Nat) {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    (hvs' : CtxTypes Γ' vs') (next : Nat) {sig : List Ty} {u : Ty} (code : OpCode sig [u])
    {args : Tup (Arg (ARVal K)) sig} (ha : argsARWf Γ' Γ'.length args = true) (v : Val u) :
    mapARVal (⟨u, v⟩ :: vs') (wrapKept d next code args ((vs'.length, ()) : Tup K [u])).1 =
      (wrapKept d next code (mapARArgs vs' args) (v, ())).1 := by
  have hArExt : ∀ {u' w : Ty} (v' : Val u') {x : Arg (ARVal K) w}, argARWf Γ' Γ'.length x = true →
      mapARArg (⟨u', v'⟩ :: vs') x = mapARArg vs' x := by
    intro u' w v' x hx
    cases x with
    | imm _ => rfl
    | var _ =>
      exact congrArg Arg.var (mapARVal_ext hvs' (PassFlatKit.LvlExtends.cons_right ⟨u', v'⟩ vs') hx)
  refine opCode_wrapKept_cases code
    (P := fun {sig ts} c => ∀ {u} (h : ts = [u]) {args} (_ : argsARWf Γ' Γ'.length args = true)
      (v : Val u), mapARVal (⟨u, v⟩ :: vs')
        ((h ▸ wrapKept d next c args (h ▸ ((vs'.length, ()) : Tup K [u])) : Tup (ARVal K) [u]).1) =
        ((h ▸ wrapKept d next c (mapARArgs vs' args) (h ▸ ((v, ()) : Tup Val [u])) :
          Tup (ARVal Val) [u]).1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ha v
  · intro n _ h ⟨a, b, ⟨⟩⟩ ha v; cases h
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
    dsimp only [wrapKept, mapARVal, mapARProv, mapARArgs]
    rw [evalKArg_fresh, mapARVal_recordAddProv, hArExt v ha1, hArExt v hb1]; rfl
  · intro n _ h ⟨a, b, ⟨⟩⟩ ha v; cases h
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
    dsimp only [wrapKept, mapARVal, mapARProv, mapARArgs]
    rw [evalKArg_fresh, mapARVal_recordSubProv, hArExt v ha1, hArExt v hb1]; rfl
  · intro n _ h ⟨a, b, ⟨⟩⟩ ha v; cases h
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
    dsimp only [wrapKept, mapARVal, mapARProv, mapARArgs]
    rw [evalKArg_fresh, mapARVal_recordShlProv, hArExt v ha1, hArExt v hb1]; rfl
  · intro m n _ h ⟨a, ⟨⟩⟩ ha v; cases h
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    dsimp only [wrapKept, mapARVal, mapARArgs]
    rw [evalKArg_fresh, mapARProv_recordZextProv, hArExt v ha1]
  · intro n _ h ⟨a, ⟨⟩⟩ ha v; cases h
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    dsimp only [wrapKept, mapARVal, mapARArgs]; rw [evalKArg_fresh]
    cases a with
    | imm _ => rfl
    | var _ =>
      dsimp only [argARWf] at ha1
      exact congrArg (ARVal.mk (.var v) (.var next) d)
        (congrArg ARVal.prov (mapARVal_ext hvs'
          (PassFlatKit.LvlExtends.cons_right (⟨.bits n, v⟩ : (t : Ty) × Val t) vs') ha1))
  · intro _ h ⟨a, ⟨⟩⟩ ha v; cases h
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    dsimp only [wrapKept, mapARVal, mapARArgs]; rw [evalKArg_fresh]
    cases a with
    | imm _ => rfl
    | var _ =>
      dsimp only [argARWf] at ha1
      exact congrArg (ARVal.mk (.var v) (.var next) d)
        (congrArg ARVal.prov (mapARVal_ext hvs'
          (PassFlatKit.LvlExtends.cons_right (⟨.bool, v⟩ : (t : Ty) × Val t) vs') ha1))
  · intro o n _ h ⟨a, b, ⟨⟩⟩ ha v; cases h
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
    dsimp only [wrapKept, mapARVal, mapARArgs]
    rw [evalKArg_fresh, mapARProv_recordCmpImmProv, hArExt v ha1, hArExt v hb1]
  · intro _ h ⟨a, ⟨⟩⟩ ha v; cases h
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    dsimp only [wrapKept, mapARVal, mapARArgs]; rw [evalKArg_fresh]
    cases a with
    | imm _ => rfl
    | var ar =>
      rcases ar with ⟨_, _, _, prov⟩; have hp := ((Bool.and_eq_true _ _).mp ha1).2
      cases hcm : prov with
      | none => rfl
      | some _ =>
        rw [hcm] at hp; dsimp only [arProvWf] at hp
        dsimp only [Option.map, mapARProv, mapARArg, mapARVal, Arg.arProv]
        rw [evalKArg_ext hvs' (PassFlatKit.LvlExtends.cons_right ⟨.bool, v⟩ vs') hp]
  · intro _ _ c hfr _ h _ _ v; subst h; rw [hfr, hfr]; exact mapARVal_fresh vs' v next d

private theorem VEnvAR_push_wrapKept {ρ next Γ Γ' inVD inVE vs vs'} (d : Nat)
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {sig ts : List Ty} (code : OpCode sig ts) {args : Tup (Arg (ARVal K)) sig}
    (ha : argsARWf Γ' Γ'.length args = true) (xs : Tup Val ts)
    (hgood : ARGood (fupdTup ρ next xs) (next + ts.length)
      (Tup.zip (wrapKept d next code (mapARArgs vs' args) xs) xs ++ toARCtx vs vs' inVE)) :
    VEnvAR (fupdTup ρ next xs) (next + ts.length) (pushTypes ts Γ) (pushTypes ts Γ')
      (inVD + ts.length) (Γ'.length + ts.length)
      (insertTupEnv inVD inVE (wrapKept d next code args (Tup.levels ts vs'.length)))
      (pushTup xs vs) (pushTup xs vs') := by
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  have hc_fr : ∀ (u : Ty),
      checkArgOut (u :: Γ') (Γ'.length + 1) (t := u) (.var vs'.length) = true := fun u => by
    rw [hlen]; exact checkArgOut_fresh_self Γ' u
  have h1s : ∀ {sig' : List Ty} {u : Ty} (c : OpCode sig' [u]) {as' : Tup (Arg (ARVal K)) sig'}
      (ha' : argsARWf Γ' Γ'.length as' = true) (x : Val u)
      (har : arValWf (u :: Γ') (Γ'.length + 1)
        (wrapKept d next c as' ((vs'.length, ()) : Tup K [u])).1 = true)
      (hg0 : ARGood (fupd ρ next x) (next + 1)
        (Tup.zip (wrapKept d next c (mapARArgs vs' as') (x, ())) (x, ()) ++ toARCtx vs vs' inVE)),
      VEnvAR (fupd ρ next x) (next + 1) (u :: Γ) (u :: Γ') (inVD + 1) (Γ'.length + 1)
        (inVE.insert inVD ⟨u, (wrapKept d next c as' ((vs'.length, ()) : Tup K [u])).1⟩)
        (⟨u, x⟩ :: vs) (⟨u, x⟩ :: vs') := by
    intro sig' u c as' ha' x har hg0
    dsimp only [Tup.zip, List.cons_append, List.nil_append] at hg0
    rw [← mapARVal_wrapKept_single d hV.2.2.1 next c ha' x] at hg0
    have hV1 := VEnvAR_extend_out_pure hV (PassFlatKit.LvlExtends.cons_right u Γ')
      (PassFlatKit.LvlExtends.cons_right ⟨u, x⟩ vs') (.cons hV.2.2.1)
    have hg' : ARGood (fupd ρ next x) (next + 1) (toARCtx vs (⟨u, x⟩ :: vs') inVE) := by
      rw [toARCtx_ext hV (PassFlatKit.LvlExtends.cons_right ⟨u, x⟩ vs')]
      intro p hmem; exact hg0 p (.tail _ hmem)
    exact VEnvAR_cons ⟨hV1.1, hV1.2.1, hV1.2.2.1, hg'⟩ _ har x (hg0 _ (.head _))
  refine opCode_wrapKept_cases code
    (P := fun {sig ts} c => ∀ {args} (_ : argsARWf Γ' Γ'.length args = true) (xs : Tup Val ts)
      (_ : ARGood (fupdTup ρ next xs) (next + ts.length)
        (Tup.zip (wrapKept d next c (mapARArgs vs' args) xs) xs ++ toARCtx vs vs' inVE)),
      VEnvAR (fupdTup ρ next xs) (next + ts.length) (pushTypes ts Γ) (pushTypes ts Γ')
        (inVD + ts.length) (Γ'.length + ts.length)
        (insertTupEnv inVD inVE (wrapKept d next c args (Tup.levels ts vs'.length)))
        (pushTup xs vs) (pushTup xs vs'))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha xs hgood
  · intro n ⟨a, b, ⟨⟩⟩ ha ⟨x, ⟨⟩⟩ hgood
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
    refine h1s (.add _) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
      (Bool.and_eq_true _ _).mpr ⟨?_, rfl⟩⟩) hgood
    dsimp only [wrapKept]
    cases had : recordAddProv a b with
    | none => rfl
    | some ad => exact addrDefWf_ext (PassFlatKit.LvlExtends.cons_right (.bits n) Γ')
                   (recordAddProv_wf ha1 hb1 ad had)
  · intro n ⟨a, b, ⟨⟩⟩ ha ⟨x, ⟨⟩⟩ hgood
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
    refine h1s (.sub _) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
      (Bool.and_eq_true _ _).mpr ⟨?_, rfl⟩⟩) hgood
    dsimp only [wrapKept]
    cases had : recordSubProv a b with
    | none => rfl
    | some ad => exact addrDefWf_ext (PassFlatKit.LvlExtends.cons_right (.bits n) Γ')
                   (recordSubProv_wf ha1 hb1 ad had)
  · intro n ⟨a, b, ⟨⟩⟩ ha ⟨x, ⟨⟩⟩ hgood
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    refine h1s (.shl _) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
      (Bool.and_eq_true _ _).mpr ⟨?_, rfl⟩⟩) hgood
    dsimp only [wrapKept]
    cases had : recordShlProv a b with
    | none => rfl
    | some ad => exact addrDefWf_ext (PassFlatKit.LvlExtends.cons_right (.bits n) Γ')
                   (recordShlProv_wf ha1 ad had)
  · intro m n ⟨a, ⟨⟩⟩ ha ⟨x, ⟨⟩⟩ hgood
    exact h1s (.zext m n) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
      arProvWf_ext (PassFlatKit.LvlExtends.cons_right (.bits n) Γ')
        (recordZextProv_wf (m := m) (n := n) ((Bool.and_eq_true _ _).mp ha).1)⟩) hgood
  · intro n ⟨a, ⟨⟩⟩ ha ⟨x, ⟨⟩⟩ hgood
    exact h1s (.copy _) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
      arProvWf_ext (PassFlatKit.LvlExtends.cons_right _ Γ')
        (arProvWf_arArg ((Bool.and_eq_true _ _).mp ha).1)⟩) hgood
  · intro ⟨a, ⟨⟩⟩ ha ⟨x, ⟨⟩⟩ hgood
    exact h1s (.copy _) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
      arProvWf_ext (PassFlatKit.LvlExtends.cons_right _ Γ')
        (arProvWf_arArg ((Bool.and_eq_true _ _).mp ha).1)⟩) hgood
  · intro o n ⟨a, b, ⟨⟩⟩ ha ⟨x, ⟨⟩⟩ hgood
    have ha1 := ((Bool.and_eq_true _ _).mp ha).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).2).1
    exact h1s (.cmp o (.bits n) .bool rfl) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _,
      arProvWf_ext (PassFlatKit.LvlExtends.cons_right .bool Γ')
        (recordCmpImmProv_wf o ha1 hb1)⟩) hgood
  · intro ⟨a, ⟨⟩⟩ ha ⟨x, ⟨⟩⟩ hgood
    have hp := arProvWf_arArg ((Bool.and_eq_true _ _).mp ha).1
    refine h1s (.not .bool) ha x ((Bool.and_eq_true _ _).mpr ⟨hc_fr _, ?_⟩) hgood
    dsimp only [wrapKept]
    cases hcm : a.arProv with
    | none => rfl
    | some _ =>
      rw [hcm] at hp; dsimp only [Option.map, arProvWf] at hp ⊢
      exact (PassFlatKit.LvlExtends.cons_right .bool Γ').checkArg_idxArg hp
  · intro _ _ c hfr _ _ xs _; rw [hfr, hlen]; exact VEnvAR_pushTup_fresh d xs hV

private theorem tryAddrReassocOne_mapARArg (outD next : Nat) (vs' : List ((t : Ty) × Val t))
    {n : Nat} (a b : Arg (ARVal K) (.bits n)) :
    tryAddrReassocOne (mapARArg vs' a) (mapARArg vs' b) =
      (tryAddrReassocOne a b).map (mapARStep outD next vs') := by
  dsimp only [tryAddrReassocOne]
  rw [mapARArg_arOut_imm?, mapARArg_arDepth, mapARArg_arOut, mapARArg_arProv_addr?]
  cases a.arOut.imm?.isSome
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    cases b.arProv.addr? with
    | none => rfl
    | some ad =>
      cases ad with
      | addVC _ _ _ | shlVC _ _ _ _ _ => rfl
      | addVV _ dx _ dy _ | shlAddVV _ dx _ dy _ _ _ =>
        dsimp only [Option.map, mapAddrDef]
        cases Nat.blt (Nat.max a.arDepth dx) dy
        · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
          cases Nat.blt (Nat.max a.arDepth dy) dx <;> rfl
        · rfl
      | subVV _ dx _ dy _ | shlSubVV _ dx _ dy _ _ _ =>
        dsimp only [Option.map, mapAddrDef]
        cases Nat.blt (Nat.max a.arDepth dy) dx <;> rfl
  · rfl

private theorem tryAddrSameDispOne_mapARArg (outD next : Nat) (vs' : List ((t : Ty) × Val t))
    {n : Nat} (a b : Arg (ARVal K) (.bits n)) :
    tryAddrSameDispOne (mapARArg vs' a) (mapARArg vs' b) =
      (tryAddrSameDispOne a b).map (mapARStep outD next vs') := by
  dsimp only [tryAddrSameDispOne]
  rw [mapARArg_arOut_imm?, mapARArg_arOut_imm?, mapARArg_arDepth, mapARArg_arOut,
    mapARArg_arOut, mapARArg_arProv_addr?, mapARArg_arProv_addr?]
  cases (a.arOut.imm?.isSome || b.arOut.imm?.isSome)
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    cases b.arProv.addr? with
    | none => rfl
    | some ad =>
      cases ad with
      | shlVC idx id sh hsh d2 =>
        dsimp only [Option.map, mapAddrDef]
        cases (Nat.blt 0 sh && Nat.ble sh 3)
        · rfl
        · rw [ite_eq_left rfl, ite_eq_left rfl]
          have hdisp : ∀ (base : Arg K (.bits n)) (bd : Nat) (d1 : BitVec n),
              (if armDispFits sh (d1 + d2) then
                if d2 == 0#n then
                  if Nat.blt bd id then none
                  else some (ARStep.addrAddDisp n (evalKArg vs' base) (evalKArg vs' b.arOut)
                    (Nat.max bd id) (d1 + d2))
                else some (.addrShlDisp n (evalKArg vs' base) (evalKArg vs' idx)
                  (Nat.max bd id) sh hsh (d1 + d2))
              else none) =
              Option.map (mapARStep outD next vs')
                (if armDispFits sh (d1 + d2) then
                  if d2 == 0#n then
                    if Nat.blt bd id then none
                    else some (.addrAddDisp n base b.arOut (Nat.max bd id) (d1 + d2))
                  else some (.addrShlDisp n base idx (Nat.max bd id) sh hsh (d1 + d2))
                else none) := fun base bd d1 => by
            cases armDispFits sh (d1 + d2)
            · rfl
            · rw [ite_eq_left rfl, ite_eq_left rfl]
              cases (d2 == 0#n)
              · rfl
              · rw [ite_eq_left rfl, ite_eq_left rfl]; cases Nat.blt bd id <;> rfl
          cases a.arProv.addr? with
          | none => exact hdisp a.arOut a.arDepth 0#n
          | some ad1 =>
            cases ad1 with
            | addVC x dx d => exact hdisp x dx d
            | _ => exact hdisp a.arOut a.arDepth 0#n
      | _ => rfl
  · rfl

private theorem tryRangeStep_mapARArg (vs' : List ((t : Ty) × Val t)) (isOr : Bool)
    (outD next : Nat) (a b : Arg (ARVal K) .bool) :
    tryRangeStep isOr outD next (mapARArg vs' a) (mapARArg vs' b) =
      (tryRangeStep isOr outD next a b).map (mapARStep outD next vs') := by
  dsimp only [tryRangeStep]; rw [mapARArg_arProv_bool, mapARArg_arProv_bool]
  cases a.arProv with
  | none => rfl
  | some c1 =>
    cases b.arProv with
    | none => rfl
    | some c2 =>
      rcases c1 with ⟨w1, o1, lhs1, key1, imm1⟩; rcases c2 with ⟨w2, o2, lhs2, key2, imm2⟩
      dsimp only [Option.map]
      by_cases hw : w1 = w2
      · subst hw; rw [dite_eq_left rfl, dite_eq_left rfl]
        cases fKeyBeq key1 key2
        · rfl
        · rw [ite_eq_left rfl, ite_eq_left rfl]
          cases toRangeBound o1 imm1 with
          | none => rfl
          | some b1 =>
            cases toRangeBound o2 imm2 with
            | none => rfl
            | some b2 =>
              dsimp only
              cases (if isOr then matchOrBounds b1 b2 else matchAndBounds b1 b2) with
              | none => rfl
              | some p =>
                rcases p with ⟨sgn, lo, hi⟩; dsimp only
                cases !(if sgn then lo.slt hi else lo.ult hi)
                · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
                  cases (lo == 0#w1)
                  · rfl
                  · rw [ite_eq_left rfl, ite_eq_left rfl]
                    dsimp only [Option.map, mapARStep, evalKArgs, evalKArg]; congr 2
                · rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      · rw [dite_eq_right hw, dite_eq_right hw]

/-! ## Step WP helpers and `addrRangeSweepFlat_wp` -/

private theorem denoteArg_idxArg_suf {suf : List Ty} {vs_suf vs' : List ((t : Ty) × Val t)}
    {Γ' : List Ty} (hvs' : CtxTypes Γ' vs') (hsuf : CtxTypes suf vs_suf)
    {t : Ty} {a : Arg K t} (hc : checkArgOut Γ' Γ'.length a = true) :
    denoteArg (vs_suf ++ vs') (idxArg (vs'.length + suf.length) a) = some (evalKArg vs' a) := by
  have heq := denoteArg_idxArg_evalKArg (ctxTypes_append hsuf hvs')
    ((PassFlatKit.LvlExtends.append_right suf Γ').checkArg_idxArg hc)
  rw [List.length_append, ← ctxTypes_len_eq hsuf, Nat.add_comm suf.length] at heq
  rw [heq, evalKArg_ext hvs' (PassFlatKit.LvlExtends.append_right vs_suf vs') hc]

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
    (hL : toLblMono ls ls') {sig : List (List Ty)} (Js : Tup Cont sig) :
    toLblMono (pushTup Js ls) (pushTup Js ls') := by
  induction sig generalizing ls ls' with
  | nil => exact hL
  | cons _ _ ih => rcases Js with ⟨J, Js⟩; exact ih (toLblMono_cons hL J) Js

private theorem step_evalKArg_imm_eq {vs' : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg (ARVal K) t} {c : Val t} (h : a.arOut.imm? = some c) :
    (mapARArg vs' a).arOut.imm? = some c := by rw [mapARArg_arOut_imm?]; exact h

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
  dsimp only [denote, denoteArgs, op2]; rw [ha, hb]
  dsimp only [denote, pushTup, wp, Op.wp, vals]
  rw [OpCode.wp_add]; exact hk

private theorem add_disp_comm {n : Nat} (x disp c : BitVec n) : (x + disp) + c = x + c + disp := by
  rw [BitVec.add_assoc, BitVec.add_comm disp c, ← BitVec.add_assoc]

private theorem let_addSub_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) (m : Mem 64)
    {n : Nat} (isSub : Bool) {a b : Arg K (.bits n)} {av bv : Arg Val (.bits n)} {k : TFlat rs}
    {vs0 : List ((t : Ty) × Val t)} {ls' : List ((ts : List Ty) × Cont ts)}
    (ha : denoteArg vs0 a = some av) (hb : denoteArg vs0 b = some bv)
    (hk : wp Γ₀ Q X (denote Val Cont k
      (⟨.bits n, if isSub then av.val - bv.val else av.val + bv.val⟩ :: vs0) ls') m) :
    wp Γ₀ Q X (denote Val Cont
      (.let_ (op2 (if isSub then .sub (.bits n) else .add (.bits n)) a b) k) vs0 ls') m := by
  cases isSub with
  | false => exact let_add_wp Γ₀ Q X m ha hb hk
  | true =>
    dsimp only [denote, denoteArgs, op2]; rw [ha, hb]
    dsimp only [denote, pushTup, wp, Op.wp, vals]; rw [ite_eq_left rfl, OpCode.wp_sub]; exact hk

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
  dsimp only [denote, denoteArgs, op2]; rw [ha, denoteArg_imm]
  dsimp only [denote, pushTup, wp, Op.wp, vals]; rw [OpCode.wp_shl]
  dsimp only [lift2, Arg.val_imm]; rwa [hsh_mod]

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
    (ih : ∀ (Γ'' : List Ty) (vs'' : List ((t : Ty) × Val t)) (vRes : BitVec n),
        vRes = (if isSub then ((evalKArg vs' base).val - ((evalKArg vs' inv).val <<< sh)) +
            ((evalKArg vs' iv).val <<< sh) + disp
          else ((evalKArg vs' base).val + ((evalKArg vs' inv).val <<< sh)) +
            ((evalKArg vs' iv).val <<< sh) + disp) →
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
  have h1 := fun v0 => denoteArg_idxArg_suf (suf := [.bits n]) (vs_suf := [⟨.bits n, v0⟩])
    hV.2.2.1 (.cons .nil) hbase
  have h2 := fun v1 v0 => denoteArg_idxArg_suf (suf := [.bits n, .bits n])
    (vs_suf := [⟨.bits n, v1⟩, ⟨.bits n, v0⟩]) hV.2.2.1 (.cons (.cons .nil)) hiv
  have h3 := fun v2 v1 v0 => denoteArg_idxArg_suf (suf := [.bits n, .bits n, .bits n])
    (vs_suf := [⟨.bits n, v2⟩, ⟨.bits n, v1⟩, ⟨.bits n, v0⟩])
    hV.2.2.1 (.cons (.cons (.cons .nil))) hiv
  cases hd0 : (disp == 0#n) with
  | true =>
    dsimp only [applyARStep]; simp only [hd0, ↓reduceIte]
    refine let_shl_wp Γ₀ Q X m hsh h0 (let_addSub_wp Γ₀ Q X m isSub (h1 _) (denoteArg_var0 _ _)
      (let_shl_wp Γ₀ Q X m hsh (h2 _ _) (let_add_wp Γ₀ Q X m (denoteArg_var1 _ _ _)
        (denoteArg_var0 _ _) ?_)))
    refine ih (.bits n :: .bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
      (by dsimp only [applyARStep]; rw [hd0]; rfl) (by dsimp only [applyARStep]; rw [hd0]; rfl)
      (by dsimp only [applyARStep]; simp only [hd0, ↓reduceIte, List.length_cons, hlen,
        Nat.add_assoc]) ?hvenv
    case hvenv =>
      dsimp only [applyARStep, insertTupEnv]; simp only [hd0, ↓reduceIte]
      simpa only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_zero,
        List.cons_append, List.nil_append] using
        VEnvAR_push_suf_fresh hV (suf := [.bits n, .bits n, .bits n])
          (.cons (.cons (.cons .nil))) ivD
    case heq => rw [eq_of_beq hd0]; cases isSub <;> exact (BitVec.add_zero _).symm
  | false =>
    cases foldD with
    | true =>
      dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      refine let_shl_wp Γ₀ Q X m hsh h0 (let_addSub_wp Γ₀ Q X m isSub (h1 _) (denoteArg_var0 _ _)
        (let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _)
          (let_shl_wp Γ₀ Q X m hsh (h3 _ _ _) (let_add_wp Γ₀ Q X m (denoteArg_var1 _ _ _)
            (denoteArg_var0 _ _) ?_))))
      refine ih (.bits n :: .bits n :: .bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
        (by dsimp only [applyARStep]; rw [hd0]; rfl) (by dsimp only [applyARStep]; rw [hd0]; rfl)
        (by dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, hlen, Nat.add_assoc]) ?hvenv
      case hvenv =>
        dsimp only [applyARStep, insertTupEnv]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
        simpa only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_zero,
          List.cons_append, List.nil_append] using
          VEnvAR_push_suf_fresh hV (suf := [.bits n, .bits n, .bits n, .bits n])
            (.cons (.cons (.cons (.cons .nil)))) ivD
      case heq => cases isSub <;> exact add_disp_comm _ disp _
    | false =>
      dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      refine let_shl_wp Γ₀ Q X m hsh h0 (let_addSub_wp Γ₀ Q X m isSub (h1 _) (denoteArg_var0 _ _)
        (let_shl_wp Γ₀ Q X m hsh (h2 _ _) (let_add_wp Γ₀ Q X m (denoteArg_var1 _ _ _)
          (denoteArg_var0 _ _) (let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_))))
      refine ih (.bits n :: .bits n :: .bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
        (by dsimp only [applyARStep]; rw [hd0]; rfl) (by dsimp only [applyARStep]; rw [hd0]; rfl)
        (by dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, hlen, Nat.add_assoc]) ?hvenv
      case hvenv =>
        dsimp only [applyARStep, insertTupEnv]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
        simpa only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_zero,
          List.cons_append, List.nil_append] using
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
  have h1 := fun v0 => denoteArg_idxArg_suf (suf := [.bits n]) (vs_suf := [⟨.bits n, v0⟩])
    hV.2.2.1 (.cons .nil) hiv
  have h2 := fun v1 v0 => denoteArg_idxArg_suf (suf := [.bits n, .bits n])
    (vs_suf := [⟨.bits n, v1⟩, ⟨.bits n, v0⟩]) hV.2.2.1 (.cons (.cons .nil)) hiv
  have hfr0 : ∀ (suf : List Ty),
      checkArgOut ((.bits n :: suf) ++ Γ') ((.bits n :: suf ++ Γ').length)
        (t := .bits n) (.var (vs'.length + suf.length)) = true := fun suf => by
    have h := checkArgOut_fresh_self (suf ++ Γ') (.bits n)
    dsimp only [checkArgOut, PassFlatKit.OutArgOk, List.cons_append] at h ⊢
    rw [List.length_append, Nat.add_comm suf.length] at h
    rw [List.length_cons, List.length_append, hlen, Nat.add_comm suf.length]; exact h
  cases hd0 : (disp == 0#n) with
  | true =>
    dsimp only [applyARStep]; simp only [hd0, ↓reduceIte]
    refine let_addSub_wp Γ₀ Q X m isSub h0b h0i (let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (h1 _) ?_)
    refine ih (.bits n :: .bits n :: Γ') _ ?_ ?heq
      (by dsimp only [applyARStep]; rw [hd0]; rfl) (by dsimp only [applyARStep]; rw [hd0]; rfl)
      (by dsimp only [applyARStep]; simp only [hd0, ↓reduceIte, List.length_cons, hlen,
        Nat.add_assoc]) ?hvenv
    case hvenv =>
      dsimp only [applyARStep, insertTupEnv]; simp only [hd0, ↓reduceIte]
      refine VEnvAR_push_suf_custom hV (suf := [.bits n]) (.cons .nil) _ ?_ ?_
      · have ht := (PassFlatKit.LvlExtends.cons_right (Ty.bits n)
          (Ty.bits n :: Γ')).checkArg_idxArg (hfr0 [])
        have hi := hfr0 [.bits n]
        have hiv' := (PassFlatKit.LvlExtends.pushTypes_right [.bits n, .bits n]
          Γ').checkArg_idxArg hiv
        dsimp only [pushTypes, checkArgOut, PassFlatKit.OutArgOk, List.cons_append,
          List.nil_append, arValWf, arProvWf, addrDefWf] at ht hi hiv' ⊢
        simp only [Bool.and_eq_true, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.add_zero] at ht hi hiv' ⊢
        exact ⟨hi, ⟨ht, hiv'⟩, trivial⟩
      · dsimp only [List.cons_append, List.nil_append, mapARVal, mapARProv, mapAddrDef, Option.map]
        rw [show evalKArg (t := .bits n) (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs')
          (.var (vs'.length + 1)) = .var _ by
          simpa only [List.length_cons] using
            evalKArg_fresh (⟨Ty.bits n, _⟩ :: vs') (t := .bits n) _]
        refine ⟨rfl, fupd_eq ρ next _, Nat.lt_succ_self next, addrOptGood_of (fun _ h => by
          injection h with h; subst h; dsimp only [AddrDefGood]
          rw [show evalKArg (t := .bits n) (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs')
              (.var vs'.length) = .var _ by
            dsimp only [evalKArg]; rw [List.length_cons, List.length_cons,
              show vs'.length + 1 + 1 - 1 - vs'.length = 1 by omega]; dsimp only [listGet?]
            rw [dite_eq_left rfl],
            show evalKArg (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs') iv = evalKArg vs' iv from
              evalKArg_ext hV.2.2.1 (PassFlatKit.LvlExtends.append_right
                ([⟨Ty.bits n, _⟩, ⟨Ty.bits n, _⟩] : List ((t : Ty) × Val t)) vs') hiv]
          exact (BitVec.add_zero _).symm)⟩
    case heq => rw [eq_of_beq hd0]; cases isSub <;> exact (BitVec.add_zero _).symm
  | false =>
    cases foldD with
    | true =>
      dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      refine let_addSub_wp Γ₀ Q X m isSub h0b h0i
        (let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _)
          (let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (h2 _ _) ?_))
      refine ih (.bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
        (by dsimp only [applyARStep]; rw [hd0]; rfl) (by dsimp only [applyARStep]; rw [hd0]; rfl)
        (by dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, hlen, Nat.add_assoc]) ?hvenv
      case hvenv =>
        dsimp only [applyARStep, insertTupEnv]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
        refine VEnvAR_push_suf_custom hV (suf := [.bits n, .bits n]) (.cons (.cons .nil)) _ ?_ ?_
        · have ht := (PassFlatKit.LvlExtends.cons_right (Ty.bits n)
            (Ty.bits n :: Ty.bits n :: Γ')).checkArg_idxArg (hfr0 [.bits n])
          have hi := hfr0 [.bits n, .bits n]
          have hiv' := (PassFlatKit.LvlExtends.pushTypes_right [.bits n, .bits n, .bits n]
            Γ').checkArg_idxArg hiv
          dsimp only [pushTypes, checkArgOut, PassFlatKit.OutArgOk, List.cons_append,
            List.nil_append, arValWf, arProvWf, addrDefWf] at ht hi hiv' ⊢
          simp only [Bool.and_eq_true, List.length_cons, List.length_nil,
            Nat.zero_add] at ht hi hiv' ⊢
          exact ⟨hi, ⟨ht, hiv'⟩, trivial⟩
        · dsimp only [List.cons_append, List.nil_append, mapARVal, mapARProv,
            mapAddrDef, Option.map]
          rw [show evalKArg (t := .bits n)
            (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs')
            (.var (vs'.length + 2)) = .var _ by
            simpa only [List.length_cons] using
              evalKArg_fresh (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs') (t := .bits n) _]
          refine ⟨rfl, fupd_eq ρ next _, Nat.lt_succ_self next, addrOptGood_of (fun _ h => by
            injection h with h; subst h; dsimp only [AddrDefGood]
            rw [show evalKArg (t := .bits n)
                (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs')
                (.var (vs'.length + 1)) = .var _ by
              dsimp only [evalKArg]; rw [List.length_cons, List.length_cons, List.length_cons,
                show vs'.length + 1 + 1 + 1 - 1 - (vs'.length + 1) = 1 by omega]
              dsimp only [listGet?]; rw [dite_eq_left rfl],
              show evalKArg (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs') iv =
                  evalKArg vs' iv from
                evalKArg_ext hV.2.2.1 (PassFlatKit.LvlExtends.append_right
                  ([⟨Ty.bits n, _⟩, ⟨Ty.bits n, _⟩, ⟨Ty.bits n, _⟩] :
                    List ((t : Ty) × Val t)) vs') hiv]
            exact (BitVec.add_zero _).symm)⟩
      case heq => cases isSub <;> exact add_disp_comm _ disp _
    | false =>
      dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      refine let_addSub_wp Γ₀ Q X m isSub h0b h0i
        (let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (h1 _)
          (let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_))
      refine ih (.bits n :: .bits n :: .bits n :: Γ') _ ?_ ?heq
        (by dsimp only [applyARStep]; rw [hd0]; rfl) (by dsimp only [applyARStep]; rw [hd0]; rfl)
        (by dsimp only [applyARStep]; simp only [hd0, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, hlen, Nat.add_assoc]) ?hvenv
      case hvenv =>
        dsimp only [applyARStep, insertTupEnv]; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
        refine VEnvAR_push_suf_custom hV (suf := [.bits n, .bits n]) (.cons (.cons .nil)) _ ?_ ?_
        · have ht := (PassFlatKit.LvlExtends.pushTypes_right [Ty.bits n, Ty.bits n]
            (Ty.bits n :: Γ')).checkArg_idxArg (hfr0 [])
          have hi := hfr0 [.bits n, .bits n]
          have hiv' := (PassFlatKit.LvlExtends.pushTypes_right [.bits n, .bits n, .bits n]
            Γ').checkArg_idxArg hiv
          dsimp only [pushTypes, checkArgOut, PassFlatKit.OutArgOk, List.cons_append,
            List.nil_append, arValWf, arProvWf, addrDefWf] at ht hi hiv' ⊢
          simp only [Bool.and_eq_true, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.add_zero] at ht hi hiv' ⊢
          exact ⟨hi, ⟨ht, hiv'⟩, trivial⟩
        · dsimp only [List.cons_append, List.nil_append, mapARVal, mapARProv,
            mapAddrDef, Option.map]
          rw [show evalKArg (t := .bits n)
            (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs')
            (.var (vs'.length + 2)) = .var _ by
            simpa only [List.length_cons] using
              evalKArg_fresh (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs') (t := .bits n) _]
          refine ⟨rfl, fupd_eq ρ next _, Nat.lt_succ_self next, addrOptGood_of (fun _ h => by
            injection h with h; subst h; dsimp only [AddrDefGood]
            rw [show evalKArg (t := .bits n)
                (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs')
                (.var vs'.length) = .var _ by
              dsimp only [evalKArg]; rw [List.length_cons, List.length_cons, List.length_cons,
                show vs'.length + 1 + 1 + 1 - 1 - vs'.length = 2 by omega]
              dsimp only [listGet?]; rw [dite_eq_left rfl],
              show evalKArg (⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: ⟨Ty.bits n, _⟩ :: vs') iv =
                  evalKArg vs' iv from
                evalKArg_ext hV.2.2.1 (PassFlatKit.LvlExtends.append_right
                  ([⟨Ty.bits n, _⟩, ⟨Ty.bits n, _⟩, ⟨Ty.bits n, _⟩] :
                    List ((t : Ty) × Val t)) vs') hiv]
            rfl)⟩
      case heq => cases isSub <;> rfl

private theorem applyARStep_addrAddDisp_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (m : Mem 64) {Γ Γ' : List Ty} {inVD next : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)} {ρ : FEnv}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {n : Nat} {base scaled : Arg K (.bits n)} {outD : Nat} {disp : BitVec n}
    (hb : checkArgOut Γ' Γ'.length base = true) (hs : checkArgOut Γ' Γ'.length scaled = true)
    (foldD : Bool) {k : TFlat rs} {ls' : List ((ts : List Ty) × Cont ts)} (vRes : BitVec n)
    (hsound : ((evalKArg vs' base).val + (evalKArg vs' scaled).val) + disp = vRes)
    (ih : ∀ (Γ'' : List Ty) (vs'' : List ((t : Ty) × Val t)),
        let r := applyARStep (rs := rs) next foldD (.addrAddDisp n base scaled outD disp)
          inVD inVE vs'.length
        r.next = next + 1 → r.inDepth = inVD + 1 → r.outDepth = Γ''.length →
        VEnvAR (fupd (t := .bits n) ρ next vRes) (next + 1) (.bits n :: Γ) Γ'' (inVD + 1)
          Γ''.length r.inEnv (⟨.bits n, vRes⟩ :: vs) vs'' →
        wp Γ₀ Q X (denote Val Cont k vs'' ls') m) :
    wp Γ₀ Q X (denote Val Cont
      ((applyARStep next foldD (.addrAddDisp n base scaled outD disp)
        inVD inVE vs'.length).mk k) vs' ls') m := by
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  dsimp only [applyARStep]
  refine let_add_wp Γ₀ Q X m (denoteArg_idxArg_evalKArg hV.2.2.1 hb)
    (denoteArg_idxArg_evalKArg hV.2.2.1 hs)
    (let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_)
  dsimp only [Arg.val_var, Arg.val_imm]; rw [hsound]
  refine ih (.bits n :: .bits n :: Γ') _ rfl rfl
    (by dsimp only [applyARStep]; simp only [List.length_cons, hlen, Nat.add_assoc]) ?_
  dsimp only [applyARStep, insertTupEnv]
  simpa only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_zero,
    List.cons_append, List.nil_append] using
    VEnvAR_push_suf_fresh hV (suf := [.bits n]) (.cons .nil) outD

private theorem applyARStep_addrShlDisp_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (m : Mem 64) {Γ Γ' : List Ty} {inVD next : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)} {ρ : FEnv}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {n : Nat} {base idx : Arg K (.bits n)} {outD sh : Nat} (hsh : sh < n) {disp : BitVec n}
    (hb : checkArgOut Γ' Γ'.length base = true) (hi : checkArgOut Γ' Γ'.length idx = true)
    (foldD : Bool) {k : TFlat rs} {ls' : List ((ts : List Ty) × Cont ts)} (vRes : BitVec n)
    (hsound : ((evalKArg vs' base).val + ((evalKArg vs' idx).val <<< sh)) + disp = vRes)
    (ih : ∀ (Γ'' : List Ty) (vs'' : List ((t : Ty) × Val t)),
        let r := applyARStep (rs := rs) next foldD (.addrShlDisp n base idx outD sh hsh disp)
          inVD inVE vs'.length
        r.next = next + 1 → r.inDepth = inVD + 1 → r.outDepth = Γ''.length →
        VEnvAR (fupd (t := .bits n) ρ next vRes) (next + 1) (.bits n :: Γ) Γ'' (inVD + 1)
          Γ''.length r.inEnv (⟨.bits n, vRes⟩ :: vs) vs'' →
        wp Γ₀ Q X (denote Val Cont k vs'' ls') m) :
    wp Γ₀ Q X (denote Val Cont
      ((applyARStep next foldD (.addrShlDisp n base idx outD sh hsh disp)
        inVD inVE vs'.length).mk k) vs' ls') m := by
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  have h1b := fun v0 => denoteArg_idxArg_suf (suf := [.bits n]) (vs_suf := [⟨.bits n, v0⟩])
    hV.2.2.1 (.cons .nil) hb
  dsimp only [applyARStep]
  refine let_shl_wp Γ₀ Q X m hsh (denoteArg_idxArg_evalKArg hV.2.2.1 hi)
    (let_add_wp Γ₀ Q X m (h1b _) (denoteArg_var0 _ _)
      (let_add_wp Γ₀ Q X m (denoteArg_var0 _ _) (denoteArg_imm _ _) ?_))
  dsimp only [Arg.val_var, Arg.val_imm]; rw [hsound]
  refine ih (.bits n :: .bits n :: .bits n :: Γ') _ rfl rfl
    (by dsimp only [applyARStep]; simp only [List.length_cons, hlen, Nat.add_assoc]) ?_
  dsimp only [applyARStep, insertTupEnv]
  simpa only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_zero,
    List.cons_append, List.nil_append] using
    VEnvAR_push_suf_fresh hV (suf := [.bits n, .bits n]) (.cons (.cons .nil)) outD

private theorem arStepFlat_keep_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (m : Mem 64) {Γ Γ' : List Ty} {inVD next curD outD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)} {ρ : FEnv}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {sig ts : List Ty} (code : OpCode sig ts) {args : Tup (Arg K) sig}
    {argsVal : Tup (Arg Val) sig}
    (harArgs : argsARWf Γ' Γ'.length (resolveEnvArgs inVD inVE args) = true)
    (hrel : TRel (ArgRel (toARCtx vs vs' inVE))
      (mapARArgs vs' (resolveEnvArgs inVD inVE args)) argsVal)
    (plan : LoopTree) (sameDepth : Bool)
    {k : TFlat rs} {ls ls' : List ((ts : List Ty) × Cont ts)}
    (ih : ∀ {ρ' next' Γ'' inVD'' inVE'' vs''} (xs : Tup Val ts),
      VEnvAR ρ' next' (pushTypes ts Γ) Γ'' inVD'' Γ''.length inVE'' (pushTup xs vs) vs'' →
      wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m →
      wp Γ₀ Q X (denote Val Cont
        (addrRangeSweepFlat curD next' plan.step1 k inVD'' inVE'' Γ''.length sameDepth) vs'' ls') m)
    (hw : OpCode.wp code (vals argsVal) fun xs =>
      wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) :
    wp Γ₀ Q X (denote Val Cont
      ((applyARStep next plan.foldDisp
        (.emit1 ⟨code, tupArOut (resolveEnvArgs inVD inVE args)⟩
          (wrapKept outD next code (resolveEnvArgs inVD inVE args)))
        inVD inVE vs'.length).mk
        (addrRangeSweepFlat curD (next + ts.length) plan.step1 k (inVD + ts.length)
          (insertTupEnv inVD inVE
            (wrapKept outD next code (resolveEnvArgs inVD inVE args) (Tup.levels ts vs'.length)))
          (vs'.length + ts.length) sameDepth)) vs' ls') m := by
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  dsimp only [applyARStep, denote]
  rw [denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ (checkArgs_tupArOut harArgs), evalKArgs_tupArOut]
  dsimp only [wp, Op.wp]; rw [hrel.arOut_vals hV.2.2.2]
  refine OpCode.wp_mono code (vals argsVal) (fun xs ⟨hk2, hG'⟩ => ?_)
    (wrapKept_good (outD := outD) hV.2.2.2 hrel hw)
  have hpt : Γ'.length + ts.length = (pushTypes ts Γ').length := by
    rw [PassFlatKit.pushTypes_length, Nat.add_comm]
  have hOutEq : vs'.length + ts.length = (pushTypes ts Γ').length := by rw [hlen, hpt]
  have hV' := VEnvAR_push_wrapKept outD hV code harArgs xs hG'
  rw [hOutEq]; exact ih xs (hpt ▸ hV') hk2

private theorem arStepFlat_boolAndOr_wp (isOr : Bool) (Γ₀ : Env) {rs : List Ty}
    (Q : Post rs) (X : XPost) (m : Mem 64) {Γ Γ' : List Ty} {inVD next curD outD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)} {ρ : FEnv}
    (hV : VEnvAR ρ next Γ Γ' inVD Γ'.length inVE vs vs')
    {ra rb : Arg (ARVal K) .bool} {av bv : Arg Val .bool}
    (ha1 : argARWf Γ' Γ'.length ra = true) (hb1 : argARWf Γ' Γ'.length rb = true)
    (ha : ArgRel (toARCtx vs vs' inVE) .bool (mapARArg vs' ra) av)
    (hb : ArgRel (toARCtx vs vs' inVE) .bool (mapARArg vs' rb) bv)
    (plan : LoopTree) (sameDepth : Bool)
    {k : TFlat rs} {ls ls' : List ((ts : List Ty) × Cont ts)}
    (ih : ∀ {ρ' next' Γ'' inVD'' inVE'' vs''} (xs : Tup Val [.bool]),
      VEnvAR ρ' next' (pushTypes [.bool] Γ) Γ'' inVD'' Γ''.length inVE'' (pushTup xs vs) vs'' →
      wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m →
      wp Γ₀ Q X (denote Val Cont
        (addrRangeSweepFlat curD next' plan.step1 k inVD'' inVE'' Γ''.length sameDepth) vs'' ls') m)
    (hw : wp Γ₀ Q X (denote Val Cont k
      (pushTup (as := [.bool]) ((if isOr then av.val || bv.val else av.val && bv.val), ()) vs)
      ls) m)
    {step : ARStep K [.bool]}
    (hstep : step =
      if ra.arOut.imm? == some isOr || rb.arOut.imm? == some isOr then
        ARStep.elim (ARVal.ofImm isOr, ())
      else if ra.arOut.imm? == some (Bool.rec true false isOr) then ARStep.elim (rb.toARVal, ())
      else if rb.arOut.imm? == some (Bool.rec true false isOr) then ARStep.elim (ra.toARVal, ())
      else match tryRangeStep isOr outD next ra rb with
        | some st => st
        | none => .emit1 (op2 (Bool.rec (.and .bool) (.or .bool) isOr) ra.arOut rb.arOut)
            (fun xs => freshARVals outD [.bool] xs next)) :
    wp Γ₀ Q X (denote Val Cont
      ((applyARStep (rs := rs) next plan.foldDisp step inVD inVE vs'.length).mk
        (addrRangeSweepFlat curD
          (applyARStep (rs := rs) next plan.foldDisp step inVD inVE vs'.length).next plan.step1 k
          (applyARStep (rs := rs) next plan.foldDisp step inVD inVE vs'.length).inDepth
          (applyARStep (rs := rs) next plan.foldDisp step inVD inVE vs'.length).inEnv
          (applyARStep (rs := rs) next plan.foldDisp step inVD inVE vs'.length).outDepth
          sameDepth)) vs' ls') m := by
  subst hstep; have hlen := (ctxTypes_len_eq hV.2.2.1).symm
  cases habs : (ra.arOut.imm? == some isOr || rb.arOut.imm? == some isOr) with
  | true =>
    dsimp only [applyARStep, insertTupEnv]; rw [hlen]
    have hval : (if isOr then av.val || bv.val else av.val && bv.val) = isOr := by
      rcases Bool.or_eq_true_iff.mp habs with h1 | h2
      · rw [arOut_imm?_eq_val hV.2.2.2 ha (step_evalKArg_imm_eq (eq_of_beq h1))]; cases isOr <;> rfl
      · rw [arOut_imm?_eq_val hV.2.2.2 hb (step_evalKArg_imm_eq (eq_of_beq h2))]
        cases isOr <;> simp only [Bool.or_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (isOr, ()) (VEnvAR_cons hV (ARVal.ofImm isOr) (arValWf_ofImm _ _ _ _) isOr
      (by dsimp only [mapARVal, ARVal.ofImm]; exact ARValGood.ofImm (t := .bool) isOr)) (hval ▸ hw)
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    cases ha1' : (ra.arOut.imm? == some (Bool.rec true false isOr)) with
    | true =>
      dsimp only [applyARStep, insertTupEnv]; rw [hlen]
      have hval : (if isOr then av.val || bv.val else av.val && bv.val) = bv.val := by
        rw [arOut_imm?_eq_val hV.2.2.2 ha (step_evalKArg_imm_eq (eq_of_beq ha1'))]
        cases isOr <;> simp only [Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      have heq_tov : mapARVal vs' rb.toARVal = (mapARArg vs' rb).toARVal := by cases rb <;> rfl
      exact ih (bv.val, ()) (VEnvAR_cons hV _ (arValWf_toARVal hb1) bv.val
        (by rw [heq_tov]; exact hb.toARVal_good hV.2.2.2)) (hval ▸ hw)
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases hb1' : (rb.arOut.imm? == some (Bool.rec true false isOr)) with
      | true =>
        dsimp only [applyARStep, insertTupEnv]; rw [hlen]
        have hval : (if isOr then av.val || bv.val else av.val && bv.val) = av.val := by
          rw [arOut_imm?_eq_val hV.2.2.2 hb (step_evalKArg_imm_eq (eq_of_beq hb1'))]
          cases isOr <;> simp only [Bool.or_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        have heq_tov : mapARVal vs' ra.toARVal = (mapARArg vs' ra).toARVal := by cases ra <;> rfl
        exact ih (av.val, ()) (VEnvAR_cons hV _ (arValWf_toARVal ha1) av.val
          (by rw [heq_tov]; exact ha.toARVal_good hV.2.2.2)) (hval ▸ hw)
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases hr : tryRangeStep isOr outD next ra rb with
        | none =>
          have harArgs : argsARWf Γ' Γ'.length (ts := [.bool, .bool]) (ra, rb, ()) = true :=
            (Bool.and_eq_true _ _).mpr ⟨ha1, (Bool.and_eq_true _ _).mpr ⟨hb1, rfl⟩⟩
          have hchk_ab := checkArgs_tupArOut harArgs
          dsimp only [tupArOut, tupMapArg] at hchk_ab
          dsimp only [applyARStep, denote, op2]
          rw [denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ hchk_ab]
          change Op.wp ⟨Bool.rec (.and .bool) (.or .bool) isOr, evalKArgs vs'
              (tupArOut (ts := [.bool, .bool]) (ra, rb, ()))⟩ _
          rw [evalKArgs_tupArOut]; dsimp only [Op.wp, mapARArgs]
          rw [(TRel.cons ha (.cons hb .nil)).arOut_vals hV.2.2.2]
          have hop_wp : OpCode.wp (Bool.rec (.and .bool) (.or .bool) isOr) (av.val, bv.val, ())
              (fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) := by
            cases isOr <;> exact hw
          refine OpCode.wp_mono _ _ (fun ⟨rv, ⟨⟩⟩ hpk => ?_) hop_wp
          have hfr := VEnvAR_pushTup_fresh outD (ts := [.bool]) (rv, ()) hV
          dsimp only [pushTypes, List.length_cons, List.length_nil] at hfr ⊢
          rw [hlen]; exact ih (rv, ()) hfr hpk
        | some st =>
          have hwf_st := tryRangeStep_wf isOr ha1 hb1 hr
          have hmap : tryRangeStep isOr outD next (mapARArg vs' ra) (mapARArg vs' rb) =
              some (mapARStep outD next vs' st) := by
            rw [tryRangeStep_mapARArg, hr]; rfl
          cases st with
          | elim res =>
            have hs := tryRangeStep_sound hV.2.2.2 isOr ha hb hmap
              (P := fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) hw
            obtain ⟨⟨rv, ⟨⟩⟩, hpk, hG'⟩ := hs; rcases res with ⟨r1, ⟨⟩⟩
            dsimp only [applyARStep, insertTupEnv]; rw [hlen]
            exact ih (rv, ()) (VEnvAR_cons hV r1 hwf_st rv (hG' _ (.head _))) hpk
          | emit1 op' wrap =>
            have hs := tryRangeStep_sound hV.2.2.2 isOr ha hb hmap
              (P := fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) hw
            dsimp only [applyARStep, denote]
            rw [denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ hwf_st.1]
            dsimp only [wp, Op.wp, vals, Tup.levels, List.length_cons, List.length_nil]
            exact OpCode.wp_mono _ _ (fun ⟨rv, ⟨⟩⟩ ⟨hpk, _⟩ => by
              have hfr := VEnvAR_pushTup_fresh outD (ts := [.bool]) (rv, ()) hV
              dsimp only [pushTypes, List.length_cons, List.length_nil, Tup.levels,
                freshARVals, tupFreshWith] at hfr
              rw [hlen, hwf_st.2]; exact ih (rv, ()) hfr hpk) hs
          | rangeSubCmp w cmpOp lhs lo width outD' =>
            have hs := tryRangeStep_sound hV.2.2.2 isOr ha hb hmap
              (P := fun xs => wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m) hw
            dsimp only [applyARStep, denote, denoteArgs, op2, insertTupEnv]
            rw [denoteArg_idxArg_evalKArg hV.2.2.1 hwf_st]
            dsimp only [denote, denoteArgs, denoteArg, pushTup, lookupV, listGet?, wp, Op.wp,
              OpCode.wp, op2, vals, lift2, liftCmp]
            rw [PassFlatKit.castTy_self]; dsimp only [Arg.val]
            have hV2 := VEnvAR_push_suf_fresh (u := .bool)
              (v := cmpOp.evalBits ((evalKArg vs' lhs).val - lo) width)
              (rest_vs := [⟨.bits w, (evalKArg vs' lhs).val - lo⟩])
              hV (suf := [.bits w]) (.cons .nil) outD'
            dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hV2
            rw [show vs'.length + 1 = Γ'.length + 1 by rw [hlen],
              show vs'.length + 2 = (Ty.bool :: Ty.bits w :: Γ').length by
                simp only [List.length_cons, hlen]] at *
            exact ih (_, ()) hV2 hs
          | _ => exact False.elim hwf_st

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
  refine opCode_arStep_cases code
    (P := fun {sig ts} c => ∀ {args argsVal} (_ : checkArgs Γ args = true)
      (_ : denoteArgs vs args = some argsVal)
      (ih : ∀ {ρ' next' Γ'' inVD'' inVE'' vs''} (xs : Tup Val ts),
        VEnvAR ρ' next' (pushTypes ts Γ) Γ'' inVD'' Γ''.length inVE'' (pushTup xs vs) vs'' →
        wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m →
        wp Γ₀ Q X (denote Val Cont
          (addrRangeSweepFlat curD next' plan.step1 k inVD'' inVE'' Γ''.length sameDepth)
          vs'' ls') m)
      (_ : OpCode.wp c (vals argsVal) fun xs =>
        wp Γ₀ Q X (denote Val Cont k (pushTup xs vs) ls) m),
      let res := applyARStep (rs := rs) next plan.foldDisp
        ((⟨c, resolveEnvArgs inVD inVE args⟩ : Op (ARVal K) ts).arStep curD next sameDepth)
        inVD inVE vs'.length
      wp Γ₀ Q X (denote Val Cont
        (res.mk (addrRangeSweepFlat curD res.next plan.step1 k res.inDepth res.inEnv res.outDepth
          sameDepth)) vs' ls') m)
    ?_ ?_ ?_ ?_ hchk hda ih hw
  · intro n ⟨a, b, ⟨⟩⟩ ⟨av, bv, ⟨⟩⟩ hchk hda ih hw
    have harArgs := argsARWf_resolveEnvArgs hV.1 hchk
    have hrel := resolveEnvArgs_rel hV hchk hda
    rcases hrel with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    have ha1 := ((Bool.and_eq_true _ _).mp harArgs).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp harArgs).2).1
    dsimp only [Op.arStep, resolveEnvArgs]
    have handleReassoc : ∀ {a₁ b₁ a₁' b₁'} {st : ARStep K [.bits n]},
        argARWf Γ' Γ'.length a₁ = true → argARWf Γ' Γ'.length b₁ = true →
        ArgRel (toARCtx vs vs' inVE) (.bits n) (mapARArg vs' a₁) a₁' →
        ArgRel (toARCtx vs vs' inVE) (.bits n) (mapARArg vs' b₁) b₁' →
        tryAddrReassocOne a₁ b₁ = some st → a₁'.val + b₁'.val = av.val + bv.val →
        let r := applyARStep (rs := rs) next plan.foldDisp st inVD inVE vs'.length
        wp Γ₀ Q X (denote Val Cont
          (r.mk (addrRangeSweepFlat curD r.next plan.step1 k r.inDepth r.inEnv r.outDepth
            sameDepth)) vs' ls') m := by
      intro a₁ b₁ a₁' b₁' st ha₁ hb₁ hra hrb hst hcomm
      have hst_wf := tryAddrReassocOne_wf ha₁ hb₁ hst
      have hst_m : tryAddrReassocOne (mapARArg vs' a₁) (mapARArg vs' b₁) =
          some (mapARStep 0 0 vs' st) := by rw [tryAddrReassocOne_mapARArg 0 0, hst]; rfl
      cases st with
      | addrShl _ isSub base inv iv ivD sh hsh disp =>
        have hs := tryAddrReassocOne_sound hV.2.2.2 hra hrb hst_m
        dsimp only [vals] at hw; rw [OpCode.wp_add] at hw; dsimp only [lift2] at hw
        rw [← hcomm, ← hs.2] at hw
        exact applyARStep_addrShl_wp Γ₀ Q X m hV isSub hsh disp plan.foldDisp
          hst_wf.1 hst_wf.2.1 hst_wf.2.2 fun _ _ vRes hv hN hI hO hV' => by
            rw [hN, hI, hO]; exact ih (vRes, ()) hV' (hv ▸ hw)
      | addrPlain _ isSub base inv iv invD ivD disp =>
        have hs := tryAddrReassocOne_sound hV.2.2.2 hra hrb hst_m
        dsimp only [vals] at hw; rw [OpCode.wp_add] at hw; dsimp only [lift2] at hw
        rw [← hcomm, ← hs.2] at hw
        exact applyARStep_addrPlain_wp Γ₀ Q X m hV isSub disp plan.foldDisp
          hst_wf.1 hst_wf.2.1 hst_wf.2.2 fun _ _ vRes hv hN hI hO hV' => by
            rw [hN, hI, hO]; exact ih (vRes, ()) hV' (hv ▸ hw)
      | _ => exact False.elim hst_wf
    have handleSame : ∀ {a₁ b₁ a₁' b₁'} {st : ARStep K [.bits n]},
        argARWf Γ' Γ'.length a₁ = true → argARWf Γ' Γ'.length b₁ = true →
        ArgRel (toARCtx vs vs' inVE) (.bits n) (mapARArg vs' a₁) a₁' →
        ArgRel (toARCtx vs vs' inVE) (.bits n) (mapARArg vs' b₁) b₁' →
        tryAddrSameDispOne a₁ b₁ = some st → a₁'.val + b₁'.val = av.val + bv.val →
        let r := applyARStep (rs := rs) next plan.foldDisp st inVD inVE vs'.length
        wp Γ₀ Q X (denote Val Cont
          (r.mk (addrRangeSweepFlat curD r.next plan.step1 k r.inDepth r.inEnv r.outDepth
            sameDepth)) vs' ls') m := by
      intro a₁ b₁ a₁' b₁' st ha₁ hb₁ hra hrb hst hcomm
      have hst_wf := tryAddrSameDispOne_wf ha₁ hb₁ hst
      have hst_m : tryAddrSameDispOne (mapARArg vs' a₁) (mapARArg vs' b₁) =
          some (mapARStep 0 0 vs' st) := by rw [tryAddrSameDispOne_mapARArg 0 0, hst]; rfl
      dsimp only [vals] at hw; rw [OpCode.wp_add] at hw; dsimp only [lift2] at hw
      cases st with
      | addrAddDisp _ base scaled outD disp =>
        have hs := tryAddrSameDispOne_sound hV.2.2.2 hra hrb hst_m
        exact applyARStep_addrAddDisp_wp Γ₀ Q X m hV hst_wf.1 hst_wf.2 plan.foldDisp
          (a₁'.val + b₁'.val) hs fun _ _ hN hI hO hV' => by
            rw [hN, hI, hO]; exact ih (a₁'.val + b₁'.val, ()) hV' (hcomm ▸ hw)
      | addrShlDisp _ base idx outD sh hsh disp =>
        have hs := tryAddrSameDispOne_sound hV.2.2.2 hra hrb hst_m
        exact applyARStep_addrShlDisp_wp Γ₀ Q X m hV hsh hst_wf.1 hst_wf.2 plan.foldDisp
          (a₁'.val + b₁'.val) hs fun _ _ hN hI hO hV' => by
            rw [hN, hI, hO]; exact ih (a₁'.val + b₁'.val, ()) hV' (hcomm ▸ hw)
      | _ => exact False.elim hst_wf
    have hKeep := fun {outD} => arStepFlat_keep_wp (outD := outD) Γ₀ Q X m hV (.add (.bits n))
      harArgs (.cons ha (.cons hb .nil)) plan sameDepth ih hw
    cases (n == 64 && decide (0 < curD)) with
    | false =>
      rw [ite_eq_right Bool.false_ne_true]; dsimp only
      cases (n == 64 && sameDepth) with
      | false => exact hKeep
      | true =>
        rw [ite_eq_left rfl]
        cases h3 : tryAddrSameDispOne (resolveEnvArg inVD inVE a) (resolveEnvArg inVD inVE b) with
        | some _ => exact handleSame ha1 hb1 ha hb h3 rfl
        | none =>
          cases h4 : tryAddrSameDispOne (resolveEnvArg inVD inVE b) (resolveEnvArg inVD inVE a) with
          | some _ => exact handleSame hb1 ha1 hb ha h4 (BitVec.add_comm bv.val av.val)
          | none => exact hKeep
    | true =>
      rw [ite_eq_left rfl]
      cases h1 : tryAddrReassocOne (resolveEnvArg inVD inVE a) (resolveEnvArg inVD inVE b) with
      | some _ => exact handleReassoc ha1 hb1 ha hb h1 rfl
      | none =>
        cases h2 : tryAddrReassocOne (resolveEnvArg inVD inVE b) (resolveEnvArg inVD inVE a) with
        | some _ => exact handleReassoc hb1 ha1 hb ha h2 (BitVec.add_comm bv.val av.val)
        | none =>
          dsimp only
          cases (n == 64 && sameDepth) with
          | false => exact hKeep
          | true =>
            rw [ite_eq_left rfl]
            cases h3 : tryAddrSameDispOne (resolveEnvArg inVD inVE a)
                (resolveEnvArg inVD inVE b) with
            | some _ => exact handleSame ha1 hb1 ha hb h3 rfl
            | none =>
              cases h4 : tryAddrSameDispOne (resolveEnvArg inVD inVE b)
                  (resolveEnvArg inVD inVE a) with
              | some _ => exact handleSame hb1 ha1 hb ha h4 (BitVec.add_comm bv.val av.val)
              | none => exact hKeep
  · intro ⟨a, b, ⟨⟩⟩ ⟨av, bv, ⟨⟩⟩ hchk hda ih hw
    have harArgs := argsARWf_resolveEnvArgs hV.1 hchk
    have hrel := resolveEnvArgs_rel hV hchk hda
    rcases hrel with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    have ha1 := ((Bool.and_eq_true _ _).mp harArgs).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp harArgs).2).1
    dsimp only [vals] at hw; rw [OpCode.wp_and] at hw; dsimp only [lift2] at hw
    dsimp only [Op.arStep, resolveEnvArgs]
    exact arStepFlat_boolAndOr_wp false Γ₀ Q X m
      (outD := if (OpCode.and .bool).isLicmPure then
        tupMaxDepth (ts := [.bool, .bool])
          (resolveEnvArg inVD inVE a, resolveEnvArg inVD inVE b, ())
      else curD) hV ha1 hb1 ha hb plan sameDepth ih hw
      (by congr 1; congr 1; congr 1; cases tryRangeStep false _ next _ _ <;> rfl)
  · intro ⟨a, b, ⟨⟩⟩ ⟨av, bv, ⟨⟩⟩ hchk hda ih hw
    have harArgs := argsARWf_resolveEnvArgs hV.1 hchk
    have hrel := resolveEnvArgs_rel hV hchk hda
    rcases hrel with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    have ha1 := ((Bool.and_eq_true _ _).mp harArgs).1
    have hb1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp harArgs).2).1
    dsimp only [vals] at hw; rw [OpCode.wp_or] at hw; dsimp only [lift2] at hw
    dsimp only [Op.arStep, resolveEnvArgs]
    exact arStepFlat_boolAndOr_wp true Γ₀ Q X m
      (outD := if (OpCode.or .bool).isLicmPure then
        tupMaxDepth (ts := [.bool, .bool])
          (resolveEnvArg inVD inVE a, resolveEnvArg inVD inVE b, ())
      else curD) hV ha1 hb1 ha hb plan sameDepth ih hw
      (by congr 1; congr 1; congr 1; cases tryRangeStep true _ next _ _ <;> rfl)
  · intro _ _ c hdef args argsVal hchk hda ih hw
    dsimp only; rw [hdef]
    exact arStepFlat_keep_wp Γ₀ Q X m hV c (argsARWf_resolveEnvArgs hV.1 hchk)
      (resolveEnvArgs_rel hV hchk hda) plan sameDepth ih hw

private theorem denoteArg_resolveOut_eq {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs') {t : Ty} (a : Arg K t)
    (ha : checkArg Γ t a = true) {av : Arg Val t} (hd : denoteArg vs a = some av) :
    denoteArg vs' (idxArg outVD (resolveEnvArg inVD inVE a).arOut) =
      some (evalKArg vs' (resolveEnvArg inVD inVE a).arOut) ∧
    (evalKArg vs' (resolveEnvArg inVD inVE a).arOut).val = av.val := by
  have hc : checkArgs (ts := [t]) Γ (a, ()) = true := (Bool.and_eq_true _ _).mpr ⟨ha, rfl⟩
  have har := argsARWf_resolveEnvArgs hV.1 hc
  have ho : checkArgOut Γ' Γ'.length (resolveEnvArg inVD inVE a).arOut = true :=
    hV.1.2.1 ▸ checkArgOut_arOut ((Bool.and_eq_true _ _).mp har).1
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
  refine ⟨hlen ▸ denoteArg_idxArg_evalKArg hV.2.2.1 ho, ?_⟩
  rw [← mapARArg_arOut]
  exact (resolveEnvArg_rel hV ha hd).arOut_val hV.2.2.2

private theorem denoteArgs_resolveOut_eq {ρ next Γ Γ' inVD outVD inVE vs vs'}
    (hV : VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs') {ts : List Ty} (args : Tup (Arg K) ts)
    (ha : checkArgs Γ args = true) {argsVal : Tup (Arg Val) ts}
    (hda : denoteArgs vs args = some argsVal) :
    ∃ outArgs, denoteArgs vs' (idxArgs outVD (tupArOut (resolveEnvArgs inVD inVE args))) =
        some outArgs ∧ vals outArgs = vals argsVal := by
  have har := argsARWf_resolveEnvArgs hV.1 ha
  have hlen := (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1
  refine ⟨_, hlen ▸ denoteArgs_idxArgs_evalKArgs hV.2.2.1 _ (hV.1.2.1 ▸ checkArgs_tupArOut har), ?_⟩
  rw [evalKArgs_tupArOut]; exact (resolveEnvArgs_rel hV ha hda).arOut_vals hV.2.2.2

mutual
private theorem addrRangeSweepFlat_wp (Γ₀ : Env) {rs : List Ty} {sameDepth : Bool} :
    (tf : TFlat rs) → ∀ (Q : Post rs) (X : XPost)
    {ρ : FEnv} {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (curD next : Nat) (plan : LoopTree),
    VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs' → toLblMono ls ls' →
    tf.wfCheck Γ Δ = true → (m : Mem 64) →
    wp Γ₀ Q X (denote Val Cont tf vs ls) m →
    wp Γ₀ Q X (denote Val Cont
      (addrRangeSweepFlat curD next plan tf inVD inVE outVD sameDepth) vs' ls') m
  | .let_ op k, Q, X, _, Γ, Γ', _, inVD, _, inVE, vs, vs', _, _,
      curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨hop, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    obtain ⟨argsVal, hda⟩ := PassFlatKit.denoteArgs_exists_of_checkArgs hV.2.1 hop
    dsimp only [denote] at hw; rw [hda] at hw; dsimp only [wp, Op.wp] at hw
    have hV0 : VEnvAR _ next Γ Γ' inVD Γ'.length inVE vs vs' := hV.1.2.1 ▸ hV
    rw [← (ctxTypes_len_eq hV.2.2.1).symm.trans hV.1.2.1]
    dsimp only [addrRangeSweepFlat]
    exact arStepFlat_wp Γ₀ Q X m hV0 op.code hop hda plan sameDepth
      (fun xs hV' hwk =>
        addrRangeSweepFlat_wp Γ₀ (sameDepth := sameDepth) k Q X curD _ plan.step1 hV' hL hk m hwk)
      hw
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw => False.elim hw
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw => False.elim hw
  | .load t a k, Q, X, _, _, _, _, _, _, _, _, _, _, _,
      curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨ha, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    obtain ⟨av, hv_eq⟩ := PassFlatKit.denoteArg_exists_of_checkArg hV.2.1 ha
    obtain ⟨hda_out, hev⟩ := denoteArg_resolveOut_eq hV a ha hv_eq
    dsimp only [denote] at hw; rw [hv_eq] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat, denote]; rw [hda_out]; dsimp only [wp]
    rcases hw with ⟨v, hv, hwk⟩
    exact ⟨v, hev ▸ hv, addrRangeSweepFlat_wp Γ₀ (sameDepth := sameDepth) k Q X curD (next + 1)
      plan.step1 (VEnvAR_pushTup_fresh curD (ts := [t]) (v, ()) hV) hL hk m hwk⟩
  | .store v a k, Q, X, _, _, _, _, _, _, _, _, _, _, _,
      curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hva, hk⟩ := (Bool.and_eq_true _ _).mp hwf; have ⟨hv, ha⟩ := (Bool.and_eq_true _ _).mp hva
    obtain ⟨vv, hdv⟩ := PassFlatKit.denoteArg_exists_of_checkArg hV.2.1 hv
    obtain ⟨av, hda⟩ := PassFlatKit.denoteArg_exists_of_checkArg hV.2.1 ha
    obtain ⟨hdv_out, hvev⟩ := denoteArg_resolveOut_eq hV v hv hdv
    obtain ⟨hda_out, haev⟩ := denoteArg_resolveOut_eq hV a ha hda
    dsimp only [denote] at hw; rw [hdv, hda] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat, denote]; rw [hdv_out, hda_out]; dsimp only [wp]
    rw [hvev, haev]
    exact ⟨hw.1, addrRangeSweepFlat_wp Γ₀ k Q X curD next plan.step1 hV hL hk _ hw.2⟩
  | .call _ _ args k _, Q, X, _, _, _, _, _, _, _, _, _, _, _,
      curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨ha, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    obtain ⟨argsVal, hda⟩ := PassFlatKit.denoteArgs_exists_of_checkArgs hV.2.1 ha
    obtain ⟨_, hda_out, hvals⟩ := denoteArgs_resolveOut_eq hV args ha hda
    dsimp only [denote] at hw; rw [hda] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat, denote]; rw [hda_out]; dsimp only [wp]; rw [hvals]
    rcases hw with ⟨P, E, hG', hP, hE⟩
    exact ⟨P, E, hG', fun r m' hp =>
      addrRangeSweepFlat_wp Γ₀ (sameDepth := sameDepth) k Q X curD _ plan.step1
        (VEnvAR_pushTup_fresh curD r hV) hL hk m' (hP r m' hp), hE⟩
  | .callTable _ _ idx args k, Q, X, _, _, _, _, _, _, _, _, _, _, _,
      curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hia, hk⟩ := (Bool.and_eq_true _ _).mp hwf; have ⟨hi, ha⟩ := (Bool.and_eq_true _ _).mp hia
    obtain ⟨idxVal, hdi⟩ := PassFlatKit.denoteArg_exists_of_checkArg hV.2.1 hi
    obtain ⟨argsVal, hda⟩ := PassFlatKit.denoteArgs_exists_of_checkArgs hV.2.1 ha
    obtain ⟨hdi_out, hiev⟩ := denoteArg_resolveOut_eq hV idx hi hdi
    obtain ⟨_, hda_out, hvals⟩ := denoteArgs_resolveOut_eq hV args ha hda
    dsimp only [denote] at hw; rw [hdi, hda] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat, denote]; rw [hdi_out, hda_out]; dsimp only [wp]
    rw [hiev, hvals]
    rcases hw with ⟨f, hf, P, E, hG', hP, hE⟩
    exact ⟨f, hf, P, E, hG', fun r m' hp =>
      addrRangeSweepFlat_wp Γ₀ (sameDepth := sameDepth) k Q X curD _ plan.step1
        (VEnvAR_pushTup_fresh curD r hV) hL hk m' (hP r m' hp), hE⟩
  | .callInd fn _ args _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hV, _, hwf, _, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hf, ha⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwf).1
    obtain ⟨_, hdf⟩ := PassFlatKit.denoteArg_exists_of_checkArg hV.2.1 hf
    obtain ⟨_, hda⟩ := PassFlatKit.denoteArgs_exists_of_checkArgs hV.2.1 ha
    dsimp only [denote] at hw; rw [hdf, hda] at hw; exact False.elim hw
  | .stackalloc size _ ts body k, Q, X, _, _, _, _, _, _, _, vs, _, ls, _,
      curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨hb, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepFlat, denote, wp] at hw ⊢
    refine ⟨hw.1, fun p bs hal hlen m_all hm done hdone => ?_⟩
    exact addrRangeSweepFlat_wp Γ₀ (sameDepth := sameDepth) body
      (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
      (fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
      curD (next + 1) plan.step2.1 (VEnvAR_pushTup_fresh curD (ts := [i64]) (p, ()) hV)
      (fun _ _ J hlk => ⟨J, hlk, fun _ _ h => h⟩) hb m_all
      (hw.2 p bs hal hlen m_all hm done fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          addrRangeSweepFlat_wp Γ₀ (sameDepth := sameDepth) k Q X curD (next + ts.length)
            plan.step2.2 (VEnvAR_pushTup_fresh curD res hV) hL hk m' hkr⟩)
  | .jnz c t e, Q, X, _, _, _, _, inVD, _, inVE, _, _, _, _,
      curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    have ⟨hct, he⟩ := (Bool.and_eq_true _ _).mp hwf; have ⟨hc, ht⟩ := (Bool.and_eq_true _ _).mp hct
    obtain ⟨cv, hdc⟩ := PassFlatKit.denoteArg_exists_of_checkArg hV.2.1 hc
    obtain ⟨hda_out, hcv⟩ := denoteArg_resolveOut_eq hV c hc hdc
    dsimp only [denote] at hw; rw [hdc] at hw; dsimp only [wp] at hw
    dsimp only [addrRangeSweepFlat]
    cases hcf : (resolveEnvArg inVD inVE c).arOut with
    | imm bv =>
      rw [hcf] at hcv
      cases bv
      · exact addrRangeSweepFlat_wp Γ₀ e Q X curD next plan.step2.2 hV hL he m (hw.2 hcv.symm)
      · exact addrRangeSweepFlat_wp Γ₀ t Q X curD next plan.step2.1 hV hL ht m (hw.1 hcv.symm)
    | var _ =>
      dsimp only [denote]; rw [hcf] at hda_out hcv; rw [hda_out]; dsimp only [wp]; rw [hcv]
      exact ⟨fun h => addrRangeSweepFlat_wp Γ₀ (sameDepth := sameDepth) t Q X curD next
          plan.step2.1 hV hL ht m (hw.1 h),
        fun h => addrRangeSweepFlat_wp Γ₀ (sameDepth := sameDepth) e Q X curD next
          plan.step2.2 hV hL he m (hw.2 h)⟩
  | .jump (ts := ts) j args, _, _, _, _, _, _, _, _, _, _, _, ls, _,
      _, _, _, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨_, ha⟩ := (Bool.and_eq_true _ _).mp hwf
    obtain ⟨argsVal, hda⟩ := PassFlatKit.denoteArgs_exists_of_checkArgs hV.2.1 ha
    obtain ⟨_, hda_out, hvals⟩ := denoteArgs_resolveOut_eq hV args ha hda
    dsimp only [addrRangeSweepFlat, denote] at hw ⊢; rw [hda] at hw; rw [hda_out]
    cases hlk : lookupL ls ts j with
    | none => rw [hlk] at hw; exact False.elim hw
    | some J =>
      rw [hlk] at hw; obtain ⟨J', hlk', hJ⟩ := hL ts j J hlk
      rw [hlk']; dsimp only [wp] at hw ⊢; rw [hvals]; exact hJ _ m hw
  | .ret args, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV, _, hwf, _, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    obtain ⟨argsVal, hda⟩ := PassFlatKit.denoteArgs_exists_of_checkArgs hV.2.1 hwf
    obtain ⟨_, hda_out, hvals⟩ := denoteArgs_resolveOut_eq hV args hwf hda
    dsimp only [addrRangeSweepFlat, denote] at hw ⊢; rw [hda] at hw; rw [hda_out]
    dsimp only [wp] at hw ⊢; rw [hvals]; exact hw
  | .exit _ args, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV, _, hwf, _, hw => by
    dsimp only [TFlat.wfCheck] at hwf
    obtain ⟨argsVal, hda⟩ := PassFlatKit.denoteArgs_exists_of_checkArgs hV.2.1 hwf
    obtain ⟨_, hda_out, hvals⟩ := denoteArgs_resolveOut_eq hV args hwf hda
    dsimp only [addrRangeSweepFlat, denote] at hw ⊢; rw [hda] at hw; rw [hda_out]
    dsimp only [wp] at hw ⊢; rw [hvals]; exact hw
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw => hw
  | .group bodies k, Q, X, _, _, _, _, _, _, _, _, _, _, _,
      curD, next, plan, hV, hL, hwf, m, hw => by
    dsimp only [TFlat.wfCheck] at hwf; have ⟨hb, hk⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepFlat, denote, wp] at hw ⊢
    intro Js hclosed'
    have hL' := toLblMono_pushTup hL Js
    exact addrRangeSweepFlat_wp Γ₀ k Q X curD next plan.stepGroup.2 hV hL' hk m
      (hw Js (addrRangeSweepBFlat_closed Γ₀ bodies Q X curD next plan.stepGroup.1 hV hL' Js
        hb hclosed'))

private theorem addrRangeSweepBFlat_closed (Γ₀ : Env) {rs : List Ty} {sameDepth : Bool} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → ∀ (Q : Post rs) (X : XPost)
    {ρ : FEnv} {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × ARVal K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (curD next : Nat) (bsPlan : LoopBlocks),
    VEnvAR ρ next Γ Γ' inVD outVD inVE vs vs' → toLblMono ls ls' →
    (Js : Tup Cont sig) → tb.wfCheck Γ Δ = true →
    Closed Γ₀ Q X (denoteB Val Cont
      (addrRangeSweepBFlat curD next bsPlan tb inVD inVE outVD sameDepth) vs' ls') Js →
    Closed Γ₀ Q X (denoteB Val Cont tb vs ls) Js
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, (), _, _ => trivial
  | _, .cons (ts := ts) b bs, Q, X, _, _, _, _, _, _, _, _, _, _, _,
      curD, next, bsPlan, hV, hL, (_, Js), hwf, hc' => by
    have ⟨hb, hbs⟩ := (Bool.and_eq_true _ _).mp hwf
    dsimp only [addrRangeSweepBFlat, denoteB, Closed] at hc' ⊢
    refine ⟨fun xs m hb' => ?_,
      addrRangeSweepBFlat_closed Γ₀ bs Q X curD next bsPlan.stepCons.2.2 hV hL Js hbs hc'.2⟩
    let bd := if bsPlan.stepCons.1 then curD + 1 else curD
    exact hc'.1 xs m (addrRangeSweepFlat_wp Γ₀ (sameDepth := sameDepth) b Q X bd
      (next + ts.length) bsPlan.stepCons.2.1 (VEnvAR_pushTup_fresh bd xs hV) hL hb m hb')
end

/-- `AddrRangeOpt.addrRangeOptFlatWith` refines `Func.spec` on `denoteFunc`. -/
public theorem addrRangeOptFlatWith_spec (foldDisp : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.spec Γ (denoteFunc (as := as) (addrRangeOptFlatWith foldDisp as tf)) xs m Q X := by
  dsimp only [addrRangeOptFlatWith]
  cases (buildAddrPlan foldDisp as.length tf).2
  · exact h
  · dsimp only [Func.spec, Func.wp, denoteFunc] at h ⊢
    exact addrRangeSweepFlat_wp Γ tf Q X 0 as.length _ (VEnvAR_init xs)
      (fun _ _ _ hlk => by cases hlk) hwf m h

/-- `denoteFunc (addrRangeOptFlatWith foldDisp as tf) =
Func.addrRangeOptWith foldDisp (denoteFunc tf)` under `wfCheck = true`. -/
public theorem denoteFunc_addrRangeOptFlatWith (foldDisp : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (addrRangeOptFlatWith foldDisp as tf) =
      Func.addrRangeOptWith foldDisp (denoteFunc (as := as) tf) := by
  dsimp only [addrRangeOptFlatWith, Func.addrRangeOptWith]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  cases (buildAddrPlan foldDisp as.length tf).2 <;> rfl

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

end AddrRangeOpt

/-- `Func.addrRangeOptWith` preserves well-formedness. -/
public theorem Func.addrRangeOptWith_wf (foldDisp : Bool) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.addrRangeOptWith foldDisp f).Wf := by
  dsimp only [Func.addrRangeOptWith]
  cases (AddrRangeOpt.buildAddrPlan foldDisp as.length (reifyFunc f)).2
  · exact hf
  · exact Func.wf_of_denote _ rfl

/-- `Func.addrRangeOptWith` refines function contracts. -/
public theorem Func.addrRangeOptWith_spec (foldDisp : Bool) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.addrRangeOptWith foldDisp f) xs m Q X := by
  dsimp only [Func.addrRangeOptWith]
  cases hw : (AddrRangeOpt.buildAddrPlan foldDisp as.length (reifyFunc f)).2 with
  | false => rw [ite_eq_right Bool.false_ne_true]; exact h
  | true =>
    rw [ite_eq_left rfl]
    have hsp := AddrRangeOpt.addrRangeOptFlatWith_spec foldDisp (reifyFunc f)
      (PassFlatKit.reifyFunc_wfCheck hf) (Func.renorm_spec hf h)
    dsimp only [AddrRangeOpt.addrRangeOptFlatWith] at hsp
    rw [hw] at hsp; exact hsp

/-- `Func.addrRangeOpt` preserves relational well-formedness. -/
public theorem Func.addrRangeOpt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.addrRangeOpt f).Wf := Func.addrRangeOptWith_wf false hf

/-- `Func.addrRangeOpt` refines function contracts. -/
public theorem Func.addrRangeOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.addrRangeOpt f) xs m Q X :=
  Func.addrRangeOptWith_spec false hf h

end LeanQbe.T
