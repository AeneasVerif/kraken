module

public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.Module
import LeanQbe.T.ZeroPeelLemmas1
import LeanQbe.T.ZeroPeelLemmas2
public import LeanQbe.T.ZeroPeelLemmas3
import LeanQbe.T.ZeroPeelLemmas4
import LeanQbe.T.ZeroPeelLemmas4a
import LeanQbe.T.ZeroPeelAffineLemmas
import LeanQbe.T.ZeroPeelPrefixLemmas
import LeanQbe.T.ZeroPeelLebLemmas
public import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.PassFlatKit
import Kraken.Mem

/-!
# Soundness & Well-Formedness of `LeanQbe.T.ZeroPeel`

Proves syntactic well-scopedness preservation (`TFlat.wfCheck_zeroPeelWith`), relational
PHOAS well-formedness (`Func.zeroPeelWith_wf`, `Func.zeroPeel_wf`, `Fn.zeroPeel_wf`), weakest
precondition semantic refinement (`Func.zeroPeelWith_spec`, `Func.zeroPeel_spec`,
`Fn.zeroPeel_spec`), and static call-closure + module safety (`Func.zeroPeelWith_callsOk`,
`Func.zeroPeel_callsOk`, `Fn.zeroPeel_callsOk`, `Module.zeroPeel_ok`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap

namespace ZeroPeel

open PassFlatKit (pushTup_singleton)

local macro "peel_w64" w:ident : tactic =>
  `(tactic|
    rcases ($w) with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)

/-! ## Section 4B: Semantics of Wide-Zero Idiom (`widenFillSingle_wp`) -/

private def SymRel (vsOuter : List ((t : Ty) × Val t)) (iVal : Val i64) :
    Sym64 → (t : Ty) × Val t → Prop
  | .loopI, tv => tv = ⟨i64, iVal⟩
  | .outer idx0, tv =>
    ∃ (a : Arg Val i64), denoteArg vsOuter (.var idx0) = some a ∧ tv = ⟨i64, a.val⟩
  | .const c, tv => tv = ⟨i64, c⟩
  | .add a b, tv =>
    ∃ (va vb : BitVec 64),
      SymRel vsOuter iVal a ⟨i64, va⟩ ∧ SymRel vsOuter iVal b ⟨i64, vb⟩ ∧ tv = ⟨i64, va + vb⟩
  | .shlConst a s, tv =>
    ∃ (va : BitVec 64), SymRel vsOuter iVal a ⟨i64, va⟩ ∧ tv = ⟨i64, va <<< s⟩
  | .cmpU isLt bnd, tv =>
    ∃ (bndA : Arg Val i64),
      denoteArg vsOuter bnd = some bndA ∧
      tv = ⟨Ty.bool, if isLt then decide (iVal < bndA.val) else decide (iVal ≤ bndA.val)⟩
  | .other, _ => True

private def offVal0 (vsOuter : List ((t : Ty) × Val t)) :
    Option (Arg K i64) → Option (BitVec 64)
  | none => some 0#64
  | some off => Option.map Arg.val (denoteArg vsOuter off)

private def SymEnvMatch (vsOuter : List ((t : Ty) × Val t)) (iVal : Val i64)
    (vsLocal : List ((t : Ty) × Val t)) (env : Array Sym64) : Prop :=
  env.size = vsLocal.length ∧
  ∀ (k : Nat) (hk : k < vsLocal.length),
    SymRel vsOuter iVal env[env.size - 1 - k]! vsLocal[k]

private theorem symEnvMatch_empty {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64} :
    SymEnvMatch vsOuter iVal [] #[] :=
  ⟨rfl, fun _ hk => by simp at hk⟩

private theorem symEnvMatch_push1 {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym64} {s : Sym64} {tv : (t : Ty) × Val t}
    (hm : SymEnvMatch vsOuter iVal vsLocal env) (hs : SymRel vsOuter iVal s tv) :
    SymEnvMatch vsOuter iVal (tv :: vsLocal) (env ++ #[s]) := by
  have hLen := hm.1
  refine ⟨by simp [hLen], fun k hk => ?_⟩
  cases k with
  | zero =>
    have hIdx : (env ++ #[s]).size - 1 - 0 = env.size := by simp
    rw [hIdx, array_getElem!_push_last]
    exact hs
  | succ k' =>
    have hk' : k' < vsLocal.length := Nat.lt_of_succ_lt_succ hk
    have hLt : env.size - 1 - k' < env.size := by omega
    have hIdx : (env ++ #[s]).size - 1 - (k' + 1) = env.size - 1 - k' := by simp; omega
    rw [hIdx, array_getElem!_append_left _ _ _ hLt]
    exact hm.2 k' hk'

private theorem symEnvMatch_push_other {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64} :
    ∀ {ts : List Ty} {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym64},
      SymEnvMatch vsOuter iVal vsLocal env →
      ∀ (res : Tup Val ts) (sy : List Sym64),
        sy.length = ts.length → (∀ s ∈ sy, s = .other) →
        SymEnvMatch vsOuter iVal (pushTup res vsLocal) (env ++ sy.toArray)
  | [], _, env, hm, ⟨⟩, [], _, _ => by
    rw [pushTup_nil_eq]
    have hEq : env ++ ([] : List Sym64).toArray = env := by
      apply Array.toList_inj.mp; rw [Array.toList_append]; exact List.append_nil env.toList
    rw [hEq]; exact hm
  | _ :: _, _, env, hm, (r, res), s :: sy, hlen, hoth => by
    have hs : SymRel vsOuter iVal s ⟨_, r⟩ := by rw [hoth s (List.Mem.head _)]; trivial
    have hApp : env ++ (s :: sy).toArray = (env ++ #[s]) ++ sy.toArray := by
      apply Array.toList_inj.mp
      rw [Array.toList_append, Array.toList_append, Array.toList_append]
      exact (List.append_assoc env.toList [s] sy).symm
    rw [pushTup_cons_eq, hApp]
    exact symEnvMatch_push_other (symEnvMatch_push1 hm hs) res sy
      (Nat.succ.inj hlen) (fun x hx => hoth x (List.Mem.tail _ hx))

private theorem argToSym64_correct {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym64}
    (hm : SymEnvMatch vsOuter iVal vsLocal env) {t : Ty} (a : Arg K t) {valA : Arg Val t}
    (hd : denoteArg (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) a = some valA) :
    SymRel vsOuter iVal (argToSym64 env a) ⟨t, valA.val⟩ := by
  cases a with
  | imm c =>
    dsimp only [denoteArg] at hd; cases hd
    cases t with
    | bool | float _ | pair _ _ => trivial
    | bits w => peel_w64 w <;> first | rfl | trivial
  | var idx =>
    rw [argToSym64_var]
    by_cases hLt : idx < env.size
    · rw [ite_eq_left hLt]
      have hk : idx < vsLocal.length := hm.1 ▸ hLt
      have hGet : listGet? (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) idx = some vsLocal[idx] := by
        rw [listGet?_eq_getElem?, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
      dsimp only [denoteArg, lookupV] at hd; rw [hGet] at hd; dsimp only at hd
      cases hCast : castTy vsLocal[idx].1 t vsLocal[idx].2 with
      | none => rw [hCast] at hd; cases hd
      | some v =>
        rw [hCast] at hd; cases hd
        have hTv : (⟨t, (Arg.var v).val⟩ : (t : Ty) × Val t) = vsLocal[idx] :=
          (castTy_some_eq hCast).symm
        rw [hTv]
        exact hm.2 idx hk
    · rw [ite_eq_right hLt]
      have hGe : vsLocal.length ≤ idx := hm.1 ▸ Nat.le_of_not_lt hLt
      have hDrop : listGet? (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) idx =
          listGet? (⟨i64, iVal⟩ :: vsOuter) (idx - env.size) := by
        rw [listGet?_eq_getElem?, listGet?_eq_getElem?, List.getElem?_append_right hGe, hm.1]
      dsimp only [denoteArg, lookupV] at hd; rw [hDrop] at hd
      by_cases hEq : idx = env.size
      · subst hEq
        rw [Nat.sub_self, listGet?_cons_zero_eq] at hd; dsimp only at hd
        cases hCast : castTy i64 t iVal with
        | none => rw [hCast] at hd; cases hd
        | some v =>
          rw [hCast] at hd; cases hd
          have hTy := castTy_some_eq hCast
          have ht : t = i64 := (congrArg Sigma.fst hTy).symm
          subst ht
          dsimp only [castTy] at hCast; rw [dite_eq_left rfl] at hCast; cases hCast
          rw [ite_eq_left (beq_self_eq_true i64), ite_eq_left (beq_self_eq_true env.size)]
          rfl
      · have hGt : env.size < idx := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (Ne.symm hEq)
        obtain ⟨m, hmSub⟩ := Nat.exists_eq_add_of_lt hGt
        have hSub1 : idx - env.size = m + 1 := by
          have : idx = env.size + (m + 1) := by dsimp [K] at *; omega
          rw [this, Nat.add_sub_cancel_left]
        have hSub2 : idx - (env.size + 1) = m := by
          have : idx = (env.size + 1) + m := by dsimp [K] at *; omega
          rw [this, Nat.add_sub_cancel_left]
        rw [hSub1, listGet?_cons_succ_eq] at hd
        rw [hSub2]
        by_cases ht : t = i64
        · subst ht
          rw [ite_eq_left (beq_self_eq_true i64),
            ite_eq_right (beq_false_of_ne hEq ▸ Bool.false_ne_true)]
          dsimp only [SymRel]
          cases hCast : listGet? vsOuter m with
          | none => rw [hCast] at hd; cases hd
          | some tv =>
            rw [hCast] at hd; dsimp only at hd
            cases hC : castTy tv.1 i64 tv.2 with
            | none => rw [hC] at hd; cases hd
            | some v =>
              rw [hC] at hd; cases hd
              refine ⟨.var v, ?_, rfl⟩
              dsimp only [denoteArg, lookupV]; rw [hCast]; dsimp only; rw [hC]
        · rw [ite_eq_right (beq_false_of_ne ht ▸ Bool.false_ne_true)]; exact trivial

private theorem symToOuterArg64_correct {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    {s : Sym64} {tv : (t : Ty) × Val t} {a : Arg K i64}
    (hrel : SymRel vsOuter iVal s tv) (hsym : symToOuterArg64 s = some a) :
    ∃ aVal : Arg Val i64, denoteArg vsOuter a = some aVal ∧ tv = ⟨i64, aVal.val⟩ := by
  cases s with
  | outer _ => dsimp only [symToOuterArg64] at hsym; cases hsym; exact hrel
  | const c => dsimp only [symToOuterArg64] at hsym; cases hsym; exact ⟨.imm c, rfl, hrel⟩
  | loopI | add _ _ | shlConst _ _ | cmpU _ _ | other =>
    dsimp only [symToOuterArg64] at hsym; cases hsym

private theorem matchOffLoop_add_arm {vsOuter : List ((t : Ty) × Val t)} {iVal va vb : Val i64}
    {s : Sym64} {off? : Option (Arg K i64)} (ha : va = iVal)
    (hb : SymRel vsOuter iVal s ⟨i64, vb⟩)
    (hm : Option.map some (symToOuterArg64 s) = some off?) :
    ∃ oVal : BitVec 64, offVal0 vsOuter off? = some oVal ∧ iVal + oVal = va + vb := by
  rcases Option.map_eq_some_iff.mp hm with ⟨off, hoff, rfl⟩
  obtain ⟨offA, hd, hEq⟩ := symToOuterArg64_correct hb hoff
  have hvb : vb = offA.val := sigma_val_eq hEq
  subst ha; subst hvb
  exact ⟨offA.val, by dsimp only [offVal0]; rw [hd]; rfl, rfl⟩

private theorem matchOffLoop_correct {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    {s : Sym64} {tv : (t : Ty) × Val t} {off? : Option (Arg K i64)}
    (hrel : SymRel vsOuter iVal s tv) (hm : matchOffLoop s = some off?) :
    ∃ oVal : BitVec 64, offVal0 vsOuter off? = some oVal ∧ tv = ⟨i64, iVal + oVal⟩ := by
  cases s with
  | loopI =>
    dsimp only [matchOffLoop] at hm; cases hm
    have hv : tv = ⟨i64, iVal⟩ := hrel
    exact ⟨0#64, rfl, by rw [BitVec.add_zero]; exact hv⟩
  | add a b =>
    rcases hrel with ⟨va, vb, ha, hb, rfl⟩
    cases a with
    | loopI =>
      have hva : va = iVal := sigma_val_eq ha
      dsimp only [matchOffLoop] at hm
      obtain ⟨oVal, hO, hSum⟩ := matchOffLoop_add_arm hva hb hm
      exact ⟨oVal, hO, by rw [hSum]⟩
    | outer _ | const _ | add _ _ | shlConst _ _ | cmpU _ _ | other =>
      cases b with
      | loopI =>
        have hvb : vb = iVal := sigma_val_eq hb
        dsimp only [matchOffLoop] at hm
        obtain ⟨oVal, hO, hSum⟩ := matchOffLoop_add_arm hvb ha hm
        exact ⟨oVal, hO, by rw [hSum, BitVec.add_comm]⟩
      | outer _ | const _ | add _ _ | shlConst _ _ | cmpU _ _ | other =>
        dsimp only [matchOffLoop] at hm; cases hm
  | outer _ | const _ | shlConst _ _ | cmpU _ _ | other =>
    dsimp only [matchOffLoop] at hm; cases hm

private theorem matchAddrCheck_correct {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    (sExpected : Nat) (sp sidx : Sym64) {vp vidx : BitVec 64}
    {base : Arg K i64} {off? : Option (Arg K i64)}
    (hc : (match symToOuterArg64 sp with
      | some base =>
        if sExpected == 0 then Option.map (base, ·) (matchOffLoop sidx)
        else match sidx with
          | .shlConst inner s =>
            if s == sExpected then Option.map (base, ·) (matchOffLoop inner) else none
          | _ => none
      | none => none) = some (base, off?))
    (hp : SymRel vsOuter iVal sp ⟨i64, vp⟩) (hidx : SymRel vsOuter iVal sidx ⟨i64, vidx⟩) :
    ∃ (baseVal : Arg Val i64) (oVal : BitVec 64),
      denoteArg vsOuter base = some baseVal ∧ offVal0 vsOuter off? = some oVal ∧
      vp + vidx = baseVal.val + ((iVal + oVal) <<< sExpected) := by
  cases hOuter : symToOuterArg64 sp with
  | none => rw [hOuter] at hc; cases hc
  | some base' =>
    rw [hOuter] at hc; dsimp only at hc
    obtain ⟨baseVal, hdBase, hBaseEq⟩ := symToOuterArg64_correct hp hOuter
    have hvp : vp = baseVal.val := sigma_val_eq hBaseEq
    subst hvp
    by_cases hZero : sExpected = 0
    · subst hZero
      rw [ite_eq_left (beq_self_eq_true 0)] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨off'', hmOff, hPair⟩
      rcases hPair with ⟨rfl, rfl⟩
      obtain ⟨oVal, hOffVal, hIdxEq⟩ := matchOffLoop_correct hidx hmOff
      have hvidx : vidx = iVal + oVal := sigma_val_eq hIdxEq
      subst hvidx
      exact ⟨baseVal, oVal, hdBase, hOffVal, by rw [BitVec.shiftLeft_zero]⟩
    · rw [ite_eq_right (beq_false_of_ne hZero ▸ Bool.false_ne_true)] at hc
      cases sidx with
      | shlConst inner s =>
        dsimp only at hc
        by_cases hs : s = sExpected
        · subst hs
          rw [ite_eq_left (beq_self_eq_true s)] at hc
          rcases Option.map_eq_some_iff.mp hc with ⟨off'', hmOff, hPair⟩
          rcases hPair with ⟨rfl, rfl⟩
          rcases hidx with ⟨va, hInner, hIdxEq⟩
          obtain ⟨oVal, hOffVal, hVaEq⟩ := matchOffLoop_correct hInner hmOff
          have hva : va = iVal + oVal := sigma_val_eq hVaEq
          have hvidx : vidx = va <<< s := sigma_val_eq hIdxEq
          subst hva; subst hvidx
          exact ⟨baseVal, oVal, hdBase, hOffVal, rfl⟩
        · rw [ite_eq_right (beq_false_of_ne hs ▸ Bool.false_ne_true)] at hc; cases hc
      | loopI | outer _ | const _ | add _ _ | cmpU _ _ | other => cases hc

private theorem matchAddr_correct {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    {sExpected : Nat} {s : Sym64} {tv : (t : Ty) × Val t}
    {base : Arg K i64} {off? : Option (Arg K i64)}
    (hrel : SymRel vsOuter iVal s tv) (hm : matchAddr sExpected s = some (base, off?)) :
    ∃ (baseVal : Arg Val i64) (oVal : BitVec 64),
      denoteArg vsOuter base = some baseVal ∧ offVal0 vsOuter off? = some oVal ∧
      tv = ⟨i64, baseVal.val + ((iVal + oVal) <<< sExpected)⟩ := by
  cases s with
  | add x y =>
    rcases hrel with ⟨vx, vy, hx, hy, htv⟩
    let check := fun (sp sidx : Sym64) =>
      match symToOuterArg64 sp with
      | some base =>
        if sExpected == 0 then Option.map (base, ·) (matchOffLoop sidx)
        else match sidx with
          | .shlConst inner s =>
            if s == sExpected then Option.map (base, ·) (matchOffLoop inner) else none
          | _ => none
      | none => none
    change (match check x y with | some r => some r | none => check y x) = some (base, off?) at hm
    cases hc1 : check x y with
    | some r =>
      rw [hc1] at hm; cases hm
      dsimp only [check] at hc1
      obtain ⟨baseVal, oVal, hd, ho, hAdd⟩ := matchAddrCheck_correct sExpected x y hc1 hx hy
      rw [hAdd] at htv; exact ⟨baseVal, oVal, hd, ho, htv⟩
    | none =>
      rw [hc1] at hm; dsimp only [check] at hm
      obtain ⟨baseVal, oVal, hd, ho, hAdd⟩ := matchAddrCheck_correct sExpected y x hm hy hx
      rw [BitVec.add_comm vx vy, hAdd] at htv; exact ⟨baseVal, oVal, hd, ho, htv⟩
  | loopI | outer _ | const _ | shlConst _ _ | cmpU _ _ | other =>
    dsimp only [matchAddr] at hm; cases hm

private theorem matchInc1_correct {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    {s : Sym64} {tv : (t : Ty) × Val t}
    (hrel : SymRel vsOuter iVal s tv) (hm : matchInc1 s = true) :
    tv = ⟨i64, iVal + 1#64⟩ := by
  cases s with
  | add a b =>
    rcases hrel with ⟨va, vb, ha, hb, htv⟩
    cases a with
    | loopI =>
      cases b with
      | const c =>
        rcases c with ⟨⟨_ | _ | _, _⟩⟩ <;> try cases hm
        rw [sigma_val_eq ha, sigma_val_eq hb] at htv; exact htv
      | _ => cases hm
    | const c =>
      rcases c with ⟨⟨_ | _ | _, _⟩⟩ <;> try cases hm
      cases b with
      | loopI => rw [sigma_val_eq ha, sigma_val_eq hb, BitVec.add_comm] at htv; exact htv
      | _ => cases hm
    | _ => cases hm
  | loopI | outer _ | const _ | shlConst _ _ | cmpU _ _ | other => cases hm

private theorem evalSymOp_push_other {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym64}
    (hm : SymEnvMatch vsOuter iVal vsLocal env) {ts : List Ty} (op : Op K ts)
    {valArgs : Tup (Arg Val) op.sig} {P : Tup Val ts → Prop}
    (hwp : op.code.wp (vals valArgs) P)
    (hOth : evalSymOp env op = ts.map (fun _ => Sym64.other)) :
    ∃ res : Tup Val ts, P res ∧
      SymEnvMatch vsOuter iVal (pushTup res vsLocal) (env ++ (evalSymOp env op).toArray) := by
  obtain ⟨res, hRes⟩ := OpCode.wp_exists _ _ hwp
  refine ⟨res, hRes, hOth ▸ symEnvMatch_push_other hm res _ (List.length_map ..) ?_⟩
  intro s hs; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl

private theorem evalSymCmp_left {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    (isLt : Bool) {sb : Sym64} {vb : BitVec 64}
    (hb : SymRel vsOuter iVal sb ⟨i64, vb⟩) :
    SymRel vsOuter iVal
      ((Option.map (Sym64.cmpU isLt) (symToOuterArg64 sb)).getD .other)
      ⟨Ty.bool, if isLt then CmpOp.ult.evalBits iVal vb else CmpOp.ule.evalBits iVal vb⟩ := by
  cases hs : symToOuterArg64 sb with
  | none => exact trivial
  | some bnd =>
    obtain ⟨bndA, hdb, hEq⟩ := symToOuterArg64_correct hb hs
    have hvb : vb = bndA.val := sigma_val_eq hEq
    subst hvb
    refine ⟨bndA, hdb, ?_⟩
    cases isLt <;> rfl

private theorem evalSymCmp_correct {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    (o : CmpOp) {sa sb : Sym64} {va vb : BitVec 64}
    (ha : SymRel vsOuter iVal sa ⟨i64, va⟩) (hb : SymRel vsOuter iVal sb ⟨i64, vb⟩) :
    SymRel vsOuter iVal
      ((match o, sa, sb with
        | .ult, .loopI, _ => Option.map (Sym64.cmpU true) (symToOuterArg64 sb)
        | .ule, .loopI, _ => Option.map (Sym64.cmpU false) (symToOuterArg64 sb)
        | .ugt, _, .loopI => Option.map (Sym64.cmpU true) (symToOuterArg64 sa)
        | .uge, _, .loopI => Option.map (Sym64.cmpU false) (symToOuterArg64 sa)
        | _, _, _ => none).getD .other)
      ⟨Ty.bool, o.evalBits va vb⟩ := by
  cases o with
  | ult =>
    cases sa <;> first
    | exact trivial
    | (have hva : va = iVal := sigma_val_eq ha; subst hva; exact evalSymCmp_left true hb)
  | ule =>
    cases sa <;> first
    | exact trivial
    | (have hva : va = iVal := sigma_val_eq ha; subst hva; exact evalSymCmp_left false hb)
  | ugt =>
    cases sb <;> first
    | exact trivial
    | (have hvb : vb = iVal := sigma_val_eq hb; subst hvb; exact evalSymCmp_left true ha)
  | uge =>
    cases sb <;> first
    | exact trivial
    | (have hvb : vb = iVal := sigma_val_eq hb; subst hvb; exact evalSymCmp_left false ha)
  | eq | ne | slt | sle | sgt | sge => exact trivial

private theorem evalSymOp_wp {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym64}
    (hm : SymEnvMatch vsOuter iVal vsLocal env)
    {ts : List Ty} (op : Op K ts) {valArgs : Tup (Arg Val) op.sig}
    (hargs : denoteArgs (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) op.args = some valArgs)
    {P : Tup Val ts → Prop} (hwp : op.code.wp (vals valArgs) P) :
    ∃ res : Tup Val ts, P res ∧
      SymEnvMatch vsOuter iVal (pushTup res vsLocal) (env ++ (evalSymOp env op).toArray) := by
  have hNone {ts' : List Ty} {op' : Op K ts'} {va' : Tup (Arg Val) op'.sig}
      {P' : Tup Val ts' → Prop} (hw' : op'.code.wp (vals va') P')
      (h1 : evalSymOp1 env op' = none) :
      ∃ res : Tup Val ts', P' res ∧
        SymEnvMatch vsOuter iVal (pushTup res vsLocal) (env ++ (evalSymOp env op').toArray) :=
    evalSymOp_push_other hm op' hw' (by
      dsimp only [evalSymOp]; rw [h1]; cases ts' with | nil => rfl | cons _ tl => cases tl <;> rfl)
  rcases op with ⟨code, args⟩; dsimp only at valArgs hargs hwp
  cases code with
  | copy t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases valArgs with ⟨va, ⟨⟩⟩
    have hda := denoteArgs_singleton_some hargs
    by_cases ht : t = i64
    · subst ht; rw [OpCode.wp_copy] at hwp; dsimp only [vals, Arg.val] at hwp
      refine ⟨(va.val, ()), hwp, ?_⟩
      dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl, pushTup_singleton]
      exact symEnvMatch_push1 hm (argToSym64_correct hm a hda)
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
  | add t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht : t = i64
    · subst ht; rw [OpCode.wp_add] at hwp
      dsimp only [lift2, vals, Arg.val, i64, Ty.hasFloat] at hwp
      refine ⟨(va.val + vb.val, ()), hwp, ?_⟩
      dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl, pushTup_singleton]
      exact symEnvMatch_push1 hm
        ⟨va.val, vb.val, argToSym64_correct hm a hda, argToSym64_correct hm b hdb, rfl⟩
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
  | shl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht : t = i64
    · subst ht
      cases hsb : argToSym64 env b with
      | const c =>
        rw [OpCode.wp_shl] at hwp; dsimp only [lift2, vals, Arg.val, i64, Ty.hasFloat] at hwp
        have hrelB := argToSym64_correct hm b hdb; rw [hsb] at hrelB
        refine ⟨(va.val <<< (vb.val.toNat % 64), ()), hwp, ?_⟩
        dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl, hsb, pushTup_singleton (t := i64)]
        exact symEnvMatch_push1 hm ⟨va.val, argToSym64_correct hm a hda, by rw [sigma_val_eq hrelB]⟩
      | loopI | outer _ | add _ _ | shlConst _ _ | cmpU _ _ | other =>
        exact evalSymOp_push_other hm _ hwp
          (by dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl, hsb]; rfl)
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
  | cmp o t m h =>
    subst h; rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht : t = i64
    · subst ht; rw [OpCode.wp_cmp _ _ rfl] at hwp
      dsimp only [liftCmp, vals, Arg.val, i64, Ty.hasFloat] at hwp
      refine ⟨(o.evalBits va.val vb.val, ()), hwp, ?_⟩
      dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl, pushTup_singleton (t := i64.mask)]
      exact symEnvMatch_push1 hm
        (evalSymCmp_correct o (argToSym64_correct hm a hda) (argToSym64_correct hm b hdb))
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
  | _ => exact hNone hwp rfl

private theorem checkJump0Inc1_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {JLoop : Cont [i64]} (cont : TFlat rs) :
    ∀ {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym64} {iVal : BitVec 64} {m : Mem 64},
      checkJump0Inc1 env cont = true →
      SymEnvMatch vsOuter iVal vsLocal env →
      wp Γ Q X
        (denote Val Cont cont (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) (⟨[i64], JLoop⟩ :: ls)) m →
      JLoop (iVal + 1#64, ()) m := by
  cases cont with
  | let_ op k =>
    intro vsLocal env iVal m hChk hm hwp
    dsimp only [checkJump0Inc1] at hChk
    rw [Bool.and_eq_true] at hChk
    rw [denote_let_eq] at hwp
    cases hda : denoteArgs (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) op.args with
    | none => rw [hda] at hwp; dsimp only at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
      obtain ⟨res, hP, hm'⟩ := evalSymOp_wp hm op hda hwp
      rw [pushTup_append_assoc] at hP
      exact checkJump0Inc1_wp k hChk.2 hm' hP
  | jump j args =>
    rename_i tsJ
    intro vsLocal env iVal m hChk hm hwp
    rcases tsJ with _ | ⟨t0, tsRest⟩
    · cases hChk
    · cases t0 with
      | bool | float _ | pair _ _ => cases hChk
      | bits w =>
        peel_w64 w <;> try cases hChk
        cases tsRest with
        | cons _ _ => cases hChk
        | nil =>
          cases j with
          | succ _ => cases hChk
          | zero =>
            rcases args with ⟨nextArg, ⟨⟩⟩
            change matchInc1 (argToSym64 env nextArg) = true at hChk
            rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
            have hL : lookupL (⟨[i64], JLoop⟩ :: ls) [i64] 0 = some JLoop := by
              dsimp only [lookupL]; rw [listGet?_cons_zero_eq]; dsimp only; rw [castListTy_self]
            cases hda : denoteArg (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) nextArg with
            | none => rw [hL, hda] at hwp; dsimp only at hwp; exact False.elim (wp_hlt_false hwp)
            | some nextA =>
              rw [hL, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
              dsimp only [vals] at hwp
              have hNext := matchInc1_correct (argToSym64_correct hm nextArg hda) hChk
              have hv : nextA.val = iVal + 1#64 := sigma_val_eq hNext
              rw [hv] at hwp; exact hwp
  | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ _ | callTable _ _ _ _ _
  | callInd _ _ _ _ | stackalloc _ _ _ _ _ | jnz _ _ _ | ret _ | exit _ _ | hlt | group _ _ =>
    intro _ _ _ _ hChk _ _; cases hChk

private theorem matchBodyTail_bound_eq {rs : List Ty} {isLt : Bool} {bound : Arg K i64} :
    ∀ (cont : TFlat rs) {env : Array Sym64} {spec : FillSpec},
      matchBodyTail env isLt bound cont = some spec → spec.isLt = isLt ∧ spec.bound = bound
  | .let_ op k, env, spec, hm => by
    dsimp only [matchBodyTail] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm; exact matchBodyTail_bound_eq k hm
    · rw [ite_eq_right hp] at hm; cases hm
  | .store valArg addrArg cont, env, spec, hm => by
    dsimp only [matchBodyTail] at hm
    cases valArg with
    | var _ => cases hm
    | imm v =>
      dsimp only at hm
      cases hSp : splatVal64 v with
      | none => rw [hSp] at hm; cases hm
      | some sf =>
        rw [hSp] at hm; dsimp only at hm
        cases hA : matchAddr sf.1 (argToSym64 env addrArg) with
        | none => rw [hA] at hm; cases hm
        | some bo =>
          rw [hA] at hm; dsimp only at hm
          by_cases hchk : checkJump0Inc1 env cont = true
          · rw [ite_eq_left hchk] at hm; cases hm; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hchk] at hm; cases hm
  | .roAddr _ _, _, _, hm | .fnAddr _ _, _, _, hm | .load _ _ _, _, _, hm
  | .call _ _ _ _ _, _, _, hm | .callInd _ _ _ _, _, _, hm
  | .jnz _ _ _, _, _, hm | .jump _ _, _, _, hm | .ret _, _, _, hm | .exit _ _, _, _, hm
  | .hlt, _, _, hm | .group _ _, _, _, hm => by dsimp only [matchBodyTail] at hm; cases hm

private theorem matchBodyTail_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {JLoop : Cont [i64]} {isLt : Bool} {bound : Arg K i64} :
    ∀ (cont : TFlat rs) {env : Array Sym64} {spec : FillSpec},
      matchBodyTail env isLt bound cont = some spec →
      ∃ (t_atom : Ty) (fillAtom : Val t_atom),
        splatVal64 fillAtom = some (spec.shift, spec.fill64) ∧
        ∀ (vsLocal : List ((t : Ty) × Val t)) (iVal : BitVec 64) (m : Mem 64),
          SymEnvMatch vsOuter iVal vsLocal env →
          wp Γ Q X
            (denote Val Cont cont (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) (⟨[i64], JLoop⟩ :: ls))
            m →
          ∀ (baseA : Arg Val i64) (oVal : BitVec 64),
            denoteArg vsOuter spec.base = some baseA →
            offVal0 vsOuter spec.off? = some oVal →
            storeOk m t_atom (baseA.val + ((iVal + oVal) <<< spec.shift)) ∧
            JLoop (iVal + 1#64, ())
              (storeMem m t_atom (baseA.val + ((iVal + oVal) <<< spec.shift)) fillAtom)
  | .let_ op k, env, spec, hm => by
    dsimp only [matchBodyTail] at hm
    by_cases hPure : isTotalPureOp op.code = true
    · rw [ite_eq_left hPure] at hm
      obtain ⟨t_atom, fillAtom, hSplat, hk⟩ := matchBodyTail_spec k hm
      refine ⟨t_atom, fillAtom, hSplat, fun vsLocal iVal m hEnv hwp baseA oVal hdB hdO => ?_⟩
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) op.args with
      | none => rw [hda] at hwp; dsimp only at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm'⟩ := evalSymOp_wp hEnv op hda hwp
        rw [pushTup_append_assoc] at hP
        exact hk (pushTup res vsLocal) iVal m hm' hP baseA oVal hdB hdO
    · rw [ite_eq_right hPure] at hm; cases hm
  | .store (t := t_atom) valArg addrArg cont, env, spec, hm => by
    dsimp only [matchBodyTail] at hm
    cases valArg with
    | var _ => cases hm
    | imm fillAtom =>
      dsimp only at hm
      cases hSp : splatVal64 fillAtom with
      | none => rw [hSp] at hm; cases hm
      | some sf =>
        rcases sf with ⟨sh, f64⟩; rw [hSp] at hm; dsimp only at hm
        cases hAddr : matchAddr sh (argToSym64 env addrArg) with
        | none => rw [hAddr] at hm; cases hm
        | some bo =>
          rcases bo with ⟨base, off?⟩; rw [hAddr] at hm; dsimp only at hm
          by_cases hChk : checkJump0Inc1 env cont = true
          · rw [ite_eq_left hChk] at hm; cases hm
            refine ⟨t_atom, fillAtom, hSp, fun vsLocal iVal m hEnv hwp baseA oVal hdB hdO => ?_⟩
            rw [denote_store_eq] at hwp
            have hdv : denoteArg (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) (.imm fillAtom) =
                some (.imm fillAtom) := rfl
            cases hda : denoteArg (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) addrArg with
            | none => exact absurd (by rw [hdv, hda] at hwp; exact hwp) wp_hlt_false
            | some addrA =>
              rw [hdv, hda] at hwp; dsimp only at hwp; rw [wp_store] at hwp
              obtain ⟨baseA', oVal', hdB', hdO', hEqAddr⟩ :=
                matchAddr_correct (argToSym64_correct hEnv addrArg hda) hAddr
              rw [hdB] at hdB'; rw [hdO] at hdO'; cases hdB'; cases hdO'
              have hAddrVal := sigma_val_eq hEqAddr
              exact ⟨hAddrVal ▸ hwp.1, checkJump0Inc1_wp cont hChk hEnv (hAddrVal ▸ hwp.2)⟩
          · rw [ite_eq_right hChk] at hm; cases hm
  | .roAddr _ _, _, _, hm | .fnAddr _ _, _, _, hm | .load _ _ _, _, _, hm
  | .call _ _ _ _ _, _, _, hm | .callInd _ _ _ _, _, _, hm
  | .jnz _ _ _, _, _, hm | .jump _ _, _, _, hm | .ret _, _, _, hm | .exit _ _, _, _, hm
  | .hlt, _, _, hm | .group _ _, _, _, hm => by dsimp only [matchBodyTail] at hm; cases hm

private theorem matchFillBody_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {JLoop : Cont [i64]} :
    ∀ (body : TFlat rs) {env : Array Sym64} {spec : FillSpec},
      matchFillBody env body = some spec →
      ∃ (t_atom : Ty) (fillAtom : Val t_atom),
        splatVal64 fillAtom = some (spec.shift, spec.fill64) ∧
        ∀ (vsLocal : List ((t : Ty) × Val t)) (iVal : BitVec 64) (m : Mem 64),
          SymEnvMatch vsOuter iVal vsLocal env →
          wp Γ Q X (denote Val Cont body (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter)
            (⟨[i64], JLoop⟩ :: ls)) m →
          ∀ (bndA baseA : Arg Val i64) (oVal : BitVec 64),
            denoteArg vsOuter spec.bound = some bndA → denoteArg vsOuter spec.base = some baseA →
            offVal0 vsOuter spec.off? = some oVal →
            (if spec.isLt then decide (iVal < bndA.val) else decide (iVal ≤ bndA.val)) = true →
            storeOk m t_atom (baseA.val + ((iVal + oVal) <<< spec.shift)) ∧
            JLoop (iVal + 1#64, ())
              (storeMem m t_atom (baseA.val + ((iVal + oVal) <<< spec.shift)) fillAtom)
  | .let_ op k, env, spec, hm => by
    dsimp only [matchFillBody] at hm
    by_cases hPure : isTotalPureOp op.code = true
    · rw [ite_eq_left hPure] at hm
      obtain ⟨t_atom, fillAtom, hSplat, hk⟩ := matchFillBody_spec k hm
      refine ⟨t_atom, fillAtom, hSplat,
        fun vsLocal iVal m hEnv hwp bndA baseA oVal hBnd hBs hO hC => ?_⟩
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) op.args with
      | none => exact absurd (by rw [hda] at hwp; exact hwp) wp_hlt_false
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm'⟩ := evalSymOp_wp hEnv op hda hwp
        rw [pushTup_append_assoc] at hP
        exact hk (pushTup res vsLocal) iVal m hm' hP bndA baseA oVal hBnd hBs hO hC
    · rw [ite_eq_right hPure] at hm; cases hm
  | .jnz c t e, env, spec, hm => by
    dsimp only [matchFillBody] at hm
    cases hc : argToSym64 env c with
    | cmpU isLt bnd =>
      rw [hc] at hm; dsimp only at hm
      obtain ⟨hLtEq, hBndEq⟩ := matchBodyTail_bound_eq t hm
      obtain ⟨t_atom, fillAtom, hSplat, ht⟩ := matchBodyTail_spec (Γ := Γ) (Q := Q) (X := X) t hm
      refine ⟨t_atom, fillAtom, hSplat,
        fun vsLocal iVal m hEnv hwp bndA baseA oVal hBnd hBs hO hC => ?_⟩
      rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) c with
      | none => exact absurd (by rw [hdc] at hwp; exact hwp) wp_hlt_false
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
        have hRel := argToSym64_correct hEnv c hdc; rw [hc] at hRel
        rcases hRel with ⟨bndA', hBnd', hCEq⟩
        rw [hBndEq] at hBnd; rw [hBnd] at hBnd'; cases hBnd'
        exact ht vsLocal iVal m hEnv
          (hwp.1 (by rw [sigma_val_eq hCEq, ← hLtEq]; exact hC)) baseA oVal hBs hO
    | loopI | outer _ | const _ | add _ _ | shlConst _ _ | other => rw [hc] at hm; cases hm
  | .roAddr _ _, _, _, hm | .fnAddr _ _, _, _, hm | .load _ _ _, _, _, hm | .store _ _ _, _, _, hm
  | .call _ _ _ _ _, _, _, hm | .callInd _ _ _ _, _, _, hm | .jump _ _, _, _, hm | .ret _, _, _, hm
  | .exit _ _, _, _, hm | .hlt, _, _, hm | .group _ _, _, _, hm => by
    dsimp only [matchFillBody] at hm; cases hm

private theorem liftOp_cmp_wp {o : CmpOp} {a b : Arg Val i64} {K : Tup Val [.bool] → Prop}
    (hK : K (o.evalBits a.val b.val, ())) :
    OpCode.wp (OpCode.cmp o i64 .bool rfl) (vals (a, b, ())) K :=
  liftOp_cmp_args_wp (Or.inr rfl) hK

private theorem liftOp_sub_arg_wp {a b : Arg Val i64} {K : Tup Val [i64] → Prop}
    (hK : K (a.val - b.val, ())) :
    OpCode.wp (OpCode.sub i64) (vals (a, b, ())) K :=
  liftOp_sub_args_wp (Or.inr rfl) hK

private theorem liftOp_sub_wp {a : Arg Val i64} {y : BitVec 64} {K : Tup Val [i64] → Prop}
    (hK : K (a.val - y, ())) :
    OpCode.wp (OpCode.sub i64) (vals (a, (.var y : Arg Val i64), ())) K :=
  liftOp_sub_args_wp (Or.inr rfl) hK

private theorem liftOp_shl_wp {a : Arg Val i64} {s : BitVec 64} {K : Tup Val [i64] → Prop}
    (hK : K (a.val <<< (s.toNat % 64), ())) :
    OpCode.wp (OpCode.shl i64) (vals (a, (.imm s : Arg Val i64), ())) K :=
  liftOp_shl_args_wp hK

private theorem totalPure_let_wp_step64
    {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64} {vsLocal : List ((t : Ty) × Val t)}
    {env : Array Sym64} (hm : SymEnvMatch vsOuter iVal vsLocal env)
    {ts : List Ty} (op : Op K ts) (htot : isTotalPureOp op.code = true)
    {valArgs : Tup (Arg Val) op.sig}
    (hda : denoteArgs (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) op.args = some valArgs)
    {P : Tup Val ts → Prop} (hwp : op.code.wp (vals valArgs) P) :
    ∃ res : Tup Val ts, P res ∧
      SymEnvMatch vsOuter iVal (pushTup res vsLocal) (env ++ (evalSymOp env op).toArray) ∧
      (∀ Q' : Tup Val ts → Prop, Q' res → op.code.wp (vals valArgs) Q') := by
  obtain ⟨v, hDet⟩ := opCode_wp_totalPure_det op.code htot (vals valArgs) P hwp
  have hvEq : op.code.wp (vals valArgs) (fun r => r = v) := (hDet (fun r => r = v)).1 rfl
  obtain ⟨res, hP, hm'⟩ := evalSymOp_wp hm op hda hvEq
  subst hP
  exact ⟨res, (hDet P).2 hwp, hm', fun Q' hQ => (hDet Q').1 hQ⟩

private theorem matchFillBody_stripJnz_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {iVal : Val i64} {spec : FillSpec} {bndA : Arg Val i64}
    (hBnd : denoteArg vsOuter spec.bound = some bndA) :
    (body : TFlat rs) → {env : Array Sym64} → {vsLocal : List ((t : Ty) × Val t)} →
    {m : Mem 64} →
    SymEnvMatch vsOuter iVal vsLocal env →
    matchFillBody env body = some spec →
    wp Γ Q X (denote Val Cont body (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) ls) m →
    (((if spec.isLt then decide (iVal < bndA.val) else decide (iVal ≤ bndA.val)) = true →
        wp Γ Q X (denote Val Cont (stripJnzTrue body)
          (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) ls) m) ∧
     (¬ ((if spec.isLt then decide (iVal < bndA.val) else decide (iVal ≤ bndA.val)) = true) →
        wp Γ Q X (denote Val Cont (stripJnzFalse body)
          (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) ls) m))
  | .let_ op k, _, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchFillBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [stripJnzTrue, stripJnzFalse]
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) op.args with
      | none =>
        rw [hda] at hwp
        exact ⟨fun _ => False.elim (wp_hlt_false hwp), fun _ => False.elim (wp_hlt_false hwp)⟩
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step64 hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP
        have hRec := matchFillBody_stripJnz_wp hBnd k hm' hm hP
        constructor
        · intro hc; rw [denote_let_eq, hda]; dsimp only [Op.wp]; rw [wp_let]
          refine hBack _ ?_; rw [pushTup_append_assoc]; exact hRec.1 hc
        · intro hc; rw [denote_let_eq, hda]; dsimp only [Op.wp]; rw [wp_let]
          refine hBack _ ?_; rw [pushTup_append_assoc]; exact hRec.2 hc
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t _, env, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchFillBody] at hm
    rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg (vsLocal ++ ⟨i64, iVal⟩ :: vsOuter) c with
    | none =>
      rw [hdc] at hwp
      exact ⟨fun _ => False.elim (wp_hlt_false hwp), fun _ => False.elim (wp_hlt_false hwp)⟩
    | some cA =>
      rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
      have hRel := argToSym64_correct hEnv c hdc
      cases hc : argToSym64 env c with
      | cmpU isLt bnd =>
        rw [hc] at hm hRel; dsimp only at hm
        obtain ⟨hLtEq, hBndEq⟩ := matchBodyTail_bound_eq t hm
        rcases hRel with ⟨bndA', hBnd', hCEq⟩
        rw [hBndEq] at hBnd; rw [hBnd] at hBnd'; cases hBnd'
        dsimp only [stripJnzTrue, stripJnzFalse]
        exact ⟨fun hC => hwp.1 (by rw [sigma_val_eq hCEq, ← hLtEq]; exact hC),
          fun hC => hwp.2 (Bool.eq_false_iff.mpr (by
            rw [sigma_val_eq hCEq, ← hLtEq]; exact hC))⟩
      | loopI | outer _ | const _ | add _ _ | shlConst _ _ | other => rw [hc] at hm; cases hm
  | .roAddr _ _, _, _, _, _, hm, _ | .fnAddr _ _, _, _, _, _, hm, _
  | .load _ _ _, _, _, _, _, hm, _ | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _ _, _, _, _, _, hm, _ | .callInd _ _ _ _, _, _, _, _, hm, _
  | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _ | .group _ _, _, _, _, _, hm, _ => by
    dsimp only [matchFillBody] at hm; cases hm

private theorem widenFillSingle_wide_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {unrollN : Nat} (hunroll1 : 1 ≤ unrollN) (hunroll64 : unrollN ≤ 64)
    {initArg : Arg K i64} {spec : FillSpec} {initA bndA baseA : Arg Val i64} {oVal : BitVec 64}
    {body : TFlat rs} {m : Mem 64}
    (hmFill : matchFillBody #[] body = some spec)
    (hShift3 : spec.shift ≤ 3) (hzp0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hdInit : denoteArg vs initArg = some initA) (hdBnd : denoteArg vs spec.bound = some bndA)
    (hdBase : denoteArg vs spec.base = some baseA) (hdOff : offVal0 vs spec.off? = some oVal)
    (hJInit :
      (lfp Γ Q X (fun Js : Tup Cont [[i64]] =>
        denoteB Val Cont (.cons (ts := [i64]) body .nil) vs (pushTup Js ls))).fst
        (initA.val, ()) m) :
    wp Γ Q X (denote Val Cont (mkWideWrapper spec unrollN initArg body) vs ls) m := by
  have hArm : checkTrueArmCounted false #[] 0 (stripJnzTrue body) = true :=
    matchFillBody_checkTrueArm_empty body hmFill
  have hStepT : ∀ (J : Cont [i64]) (i' : BitVec 64) (m' : Mem 64),
      (if spec.isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
      wp Γ Q X (denote Val Cont body (⟨i64, i'⟩ :: vs) (⟨[i64], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzTrue body) (⟨i64, i'⟩ :: vs)
        (⟨[i64], J⟩ :: ls)) m' := fun J i' m' hc hB =>
    (matchFillBody_stripJnz_wp (ls := ⟨[i64], J⟩ :: ls) hdBnd body
      symEnvMatch_empty hmFill hB).1 hc
  have hStepF : ∀ (J : Cont [i64]) (i' : BitVec 64) (m' : Mem 64),
      ¬ ((if spec.isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
      wp Γ Q X (denote Val Cont body (⟨i64, i'⟩ :: vs) (⟨[i64], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzFalse body) (⟨i64, i'⟩ :: vs)
        (⟨[i64], J⟩ :: ls)) m' := fun J i' m' hc hB =>
    (matchFillBody_stripJnz_wp (ls := ⟨[i64], J⟩ :: ls) hdBnd body
      symEnvMatch_empty hmFill hB).2 hc
  dsimp only [mkWideWrapper]
  refine mkDoWhileTail_wp false (w := 64) rfl spec.isLt hdBnd hzp0 hArm hStepT hStepF hJInit ?_
  intro JLoop JDoWhile JExit hJI hBodyStep hLoopTrue hLoopFalse
  obtain ⟨t_atom, fillAtom, hSplat, hBodyMatched⟩ :=
    matchFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
      (JLoop := JLoop) body hmFill
  obtain ⟨hShLe, hBytesEq, hK64Mul, hWideBytesEq⟩ := splatVal64_spec fillAtom hSplat
  have hBytesPos : 0 < t_atom.bytes := by rw [hBytesEq]; exact Nat.pow_pos (by omega)
  have hScalarStep (i' : BitVec 64) (m' : Mem 64) (hiLt : i'.toNat < bndA.val.toNat)
      (hJi : JLoop (i', ()) m') :
      storeOk m' t_atom (baseA.val + ((i' + oVal) <<< spec.shift)) ∧
      JLoop (i' + 1#64, ())
        (storeMem m' t_atom (baseA.val + ((i' + oVal) <<< spec.shift)) fillAtom) := by
    have hLe : i'.toNat ≤ bndA.val.toNat := Nat.le_of_lt hiLt
    have hCmpT :
        (if spec.isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true := by
      cases spec.isLt <;> simp [BitVec.lt_def, BitVec.le_def, hiLt, hLe]
    exact hBodyMatched [] i' m' symEnvMatch_empty (hBodyStep i' m' hJi) bndA baseA oVal
      hdBnd hdBase hdOff hCmpT
  dsimp only [op2]
  let k64 := 8 >>> spec.shift; let stepK := unrollN * k64
  let cmpOp := if spec.isLt = true then CmpOp.ult else CmpOp.ule
  let spec4 : FillSpec :=
    { spec with bound := tArgShift 4 spec.bound
                base := tArgShift 4 spec.base
                off? := spec.off?.map (tArgShift 4) }
  let wb := mkWideBody (rs := rs) spec4 unrollN
  have hVals1 : @vals [i64] (initA, ()) = (initA.val, ()) := by cases initA <;> rfl
  have hK64Bnd : 1 ≤ k64 ∧ k64 ≤ 8 := by
    dsimp only [k64]
    have : spec.shift = 0 ∨ spec.shift = 1 ∨ spec.shift = 2 ∨ spec.shift = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hStepPos : 1 ≤ stepK :=
    Nat.le_trans hunroll1 (Nat.le_mul_of_pos_right unrollN hK64Bnd.1)
  have hStep512 : stepK ≤ 512 := Nat.mul_le_mul hunroll64 hK64Bnd.2
  have hStep64 : stepK < 2 ^ 64 := by omega
  rw [denote_let_eq, denoteArgs_pair_eq, hdInit, hdBnd]; dsimp only
  rw [wp_let]; dsimp only [Op.wp]
  refine liftOp_cmp_wp (o := cmpOp) (a := initA) (b := bndA) ?_
  rw [pushTup_singleton (t := Ty.bool)]
  let cInit := cmpOp.evalBits initA.val bndA.val
  let vs1 : List ((t : Ty) × Val t) := ⟨Ty.bool, cInit⟩ :: vs
  have hInit1 : denoteArg vs1 (tArgShift 1 initArg) = some initA := by
    simpa [vs1, tArgShift] using
      (denoteArg_shiftArgAbove (vsPre := []) [⟨Ty.bool, cInit⟩] vs initArg).trans hdInit
  have hBnd1 : denoteArg vs1 (tArgShift 1 spec.bound) = some bndA := by
    simpa [vs1, tArgShift] using
      (denoteArg_shiftArgAbove (vsPre := []) [⟨Ty.bool, cInit⟩] vs spec.bound).trans hdBnd
  rw [denote_jnz_eq, denoteArg_var0]; dsimp only
  rw [wp_jnz, show (Arg.var cInit : Arg Val Ty.bool).val = cInit from rfl]
  constructor
  · intro hcInit
    have hCmpInitNat :
        (if spec.isLt then initA.val.toNat < bndA.val.toNat
         else initA.val.toNat ≤ bndA.val.toNat) := by
      dsimp only [cInit, cmpOp] at hcInit
      cases hIs : spec.isLt <;> rw [hIs] at hcInit <;> dsimp only [CmpOp.evalBits] at hcInit
      · exact of_decide_eq_true (by unfold BitVec.ule at hcInit; exact hcInit)
      · exact of_decide_eq_true (by unfold BitVec.ult at hcInit; exact hcInit)
    have hLeInit : initA.val.toNat ≤ bndA.val.toNat := by
      cases hIs : spec.isLt <;> simp only [hIs, Bool.false_eq_true, ↓reduceIte] at hCmpInitNat <;>
        omega
    rw [denote_let_eq, denoteArgs_pair_eq, hBnd1, hInit1]; dsimp only
    rw [wp_let]; dsimp only [Op.wp]
    refine liftOp_sub_arg_wp (a := bndA) (b := initA) ?_
    rw [pushTup_singleton (t := i64)]
    let rem := bndA.val - initA.val
    let vs2 : List ((t : Ty) × Val t) := ⟨i64, rem⟩ :: vs1
    rw [denote_let_eq, denoteArgs_pair_eq, denoteArg_var0]
    change wp Γ Q X (Expr.let_ (op2 (OpCode.cmp .uge (Ty.bits 64) .bool rfl)
      (.var rem) (.imm (BitVec.ofNat 64 stepK))) _) m
    rw [wp_let]; dsimp only [Op.wp]
    refine liftOp_cmp_wp (o := .uge) (a := (Arg.var rem : Arg Val i64))
      (b := (Arg.imm (BitVec.ofNat 64 stepK) : Arg Val i64)) ?_
    rw [pushTup_singleton (t := Ty.bool)]
    let cOk := CmpOp.uge.evalBits rem (BitVec.ofNat 64 stepK)
    let vs3 : List ((t : Ty) × Val t) := ⟨Ty.bool, cOk⟩ :: vs2
    have hInit3 : denoteArg vs3 (tArgShift 3 initArg) = some initA := by
      simpa [vs3, vs2, vs1, tArgShift] using
        (denoteArg_shiftArgAbove (vsPre := [])
          [⟨Ty.bool, cOk⟩, ⟨i64, rem⟩, ⟨Ty.bool, cInit⟩] vs initArg).trans hdInit
    have hBnd3 : denoteArg vs3 (tArgShift 3 spec.bound) = some bndA := by
      simpa [vs3, vs2, vs1, tArgShift] using
        (denoteArg_shiftArgAbove (vsPre := [])
          [⟨Ty.bool, cOk⟩, ⟨i64, rem⟩, ⟨Ty.bool, cInit⟩] vs spec.bound).trans hdBnd
    rw [show CmpOp.uge.evalBits (Arg.var rem : Arg Val i64).val
        (Arg.imm (BitVec.ofNat 64 stepK) : Arg Val i64).val = cOk from rfl,
      show bndA.val - initA.val = rem from rfl, denote_jnz_eq, denoteArg_var0]; dsimp only
    rw [wp_jnz, show (Arg.var cOk : Arg Val Ty.bool).val = cOk from rfl]
    constructor
    · intro hcOk
      have hRemGeInit : stepK ≤ bndA.val.toNat - initA.val.toNat := by
        have hc' : (BitVec.ofNat 64 stepK).toNat ≤ rem.toNat := by
          dsimp only [cOk, CmpOp.evalBits] at hcOk
          exact of_decide_eq_true (by unfold BitVec.ule at hcOk; exact hcOk)
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStep64,
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLeInit)] at hc'
      have hStepLeBnd : stepK ≤ bndA.val.toNat := by omega
      rw [denote_let_eq, denoteArgs_pair_eq, hBnd3]
      change wp Γ Q X (Expr.let_ (op2 (OpCode.sub i64) bndA
        (.imm (BitVec.ofNat 64 stepK))) _) m
      rw [wp_let]; dsimp only [Op.wp]
      refine liftOp_sub_arg_wp (a := bndA) (b := (.imm (BitVec.ofNat 64 stepK))) ?_
      rw [pushTup_singleton (t := i64)]
      let lim := bndA.val - BitVec.ofNat 64 stepK
      have hLimToNat : lim.toNat = bndA.val.toNat - stepK := by
        have hle : BitVec.ofNat 64 stepK ≤ bndA.val := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStep64]; exact hStepLeBnd
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStep64]
      let vsGuard : List ((t : Ty) × Val t) :=
        [⟨i64, lim⟩, ⟨Ty.bool, cOk⟩, ⟨i64, rem⟩, ⟨Ty.bool, cInit⟩]
      let vs4 : List ((t : Ty) × Val t) := vsGuard ++ vs
      have hInit4 : denoteArg vs4 (tArgShift 4 initArg) = some initA := by
        simpa [vs4, vsGuard, tArgShift] using
          (denoteArg_shiftArgAbove (vsPre := []) vsGuard vs initArg).trans hdInit
      have hBase4 : denoteArg vs4 spec4.base = some baseA := by
        simpa [spec4, vs4, vsGuard, tArgShift] using
          (denoteArg_shiftArgAbove (vsPre := []) vsGuard vs spec.base).trans hdBase
      have hBnd4 : denoteArg vs4 spec4.bound = some bndA := by
        simpa [spec4, vs4, vsGuard, tArgShift] using
          (denoteArg_shiftArgAbove (vsPre := []) vsGuard vs spec.bound).trans hdBnd
      let lsTail := ⟨[i64], JDoWhile⟩ :: ⟨[i64], JExit⟩ :: ls
      change wp Γ Q X (denote Val Cont (.group (sig := [[i64]]) (.cons wb .nil)
        (.jump (ts := [i64]) 0 (tArgShift 4 initArg, ()))) vs4 lsTail) m
      rw [denote_group_eq]
      let kEnter : TFlat rs := .jump (ts := [i64]) 0 (tArgShift 4 initArg, ())
      have hEqGroup :
          Expr.group (sig := [[i64]]) (fun Js => denoteB Val Cont (.cons (ts := [i64]) wb .nil)
              vs4 (pushTup Js lsTail))
            (fun Js => denote Val Cont kEnter vs4 (pushTup Js lsTail)) =
          Expr.group (sig := [[i64]])
            (fun Js : Tup Cont [[i64]] => Blocks.cons
              (fun xs => denote Val Cont wb (pushTup xs vs4) (⟨[i64], Js.fst⟩ :: lsTail))
              Blocks.nil)
            (fun Js => denote Val Cont kEnter vs4 (⟨[i64], Js.fst⟩ :: lsTail)) := by
        congr 1 <;> funext Js <;> rcases Js with ⟨jw, ⟨⟩⟩ <;>
          · dsimp only [pushTup]; try rw [denoteB_cons_eq, denoteB_nil_eq]; rfl
      rw [hEqGroup]
      let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun n xs m' =>
        xs.fst.toNat ≤ bndA.val.toNat ∧ n = bndA.val.toNat - xs.fst.toNat ∧ JLoop xs m'
      refine wp_loop
        (fun JWide xs =>
          denote Val Cont wb (pushTup xs vs4) (⟨[i64], JWide⟩ :: lsTail))
        (fun JWide => denote Val Cont kEnter vs4 (⟨[i64], JWide⟩ :: lsTail))
        Inv ?_ ?_
      · intro JWide n xs m' ih ⟨hLe, hn, hJL⟩
        rcases xs with ⟨i', ⟨⟩⟩
        dsimp only at hLe hn hJL; subst hn
        dsimp only [wb, mkWideBody, op2]
        rw [denote_let_eq, denoteArgs_pair_eq, pushTup_singleton]
        have hV1 : denoteArg (⟨i64, i'⟩ :: vs4) (.var 1 : Arg K i64) = some (.var lim) := rfl
        rw [denoteArg_var0, hV1]; dsimp only
        rw [wp_let]; dsimp only [Op.wp]
        refine liftOp_cmp_wp (o := .ule) (a := (Arg.var i' : Arg Val i64))
          (b := (Arg.var lim : Arg Val i64)) ?_
        rw [pushTup_singleton (t := Ty.bool)]
        let cStep := CmpOp.ule.evalBits i' lim
        rw [show CmpOp.ule.evalBits (Arg.var i' : Arg Val i64).val
            (Arg.var lim : Arg Val i64).val = cStep from rfl,
          denote_jnz_eq, denoteArg_var0]; dsimp only
        rw [wp_jnz, show (Arg.var cStep : Arg Val Ty.bool).val = cStep from rfl]
        constructor
        · intro hcTrue
          have hRemGe : stepK ≤ bndA.val.toNat - i'.toNat := by
            have hc' : i'.toNat ≤ lim.toNat := by
              dsimp only [cStep, CmpOp.evalBits] at hcTrue
              exact of_decide_eq_true (by unfold BitVec.ule at hcTrue; exact hcTrue)
            omega
          have hMulLe64 : stepK * t_atom.bytes ≤ 2 ^ 64 := by
            have : stepK * t_atom.bytes = unrollN * (k64 * t_atom.bytes) := Nat.mul_assoc _ _ _
            rw [this, hK64Mul]; omega
          obtain ⟨hOkSc, hJPostSc⟩ := runScalarMem_step hShLe hBytesEq hBytesPos hScalarStep
            i' hLe m' hJL stepK hRemGe hMulLe64
          let ptr0 := baseA.val + ((i' + oVal) <<< spec.shift)
          have hOkWide := storeOk_split_8 m' t_atom ptr0 unrollN k64 hK64Mul hBytesPos hOkSc
          have hWidePost : JWide (i' + BitVec.ofNat 64 stepK, ())
              (m'.storeBytes ptr0
                (List.replicate unrollN (Int.toBytes 8 spec.fill64.toInt)).flatten) := by
            rw [show (List.replicate unrollN (Int.toBytes 8 spec.fill64.toInt)).flatten =
              (List.replicate stepK (Int.toBytes t_atom.bytes
                (BitVec.setWidth (8 * t_atom.bytes) (toBits t_atom fillAtom)).toInt)).flatten by
              rw [hWideBytesEq, flatten_replicate_flatten]]
            have hSumLe : i'.toNat + stepK ≤ bndA.val.toNat := by omega
            have hAddNat : (i' + BitVec.ofNat 64 stepK).toNat = i'.toNat + stepK := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStep64,
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hSumLe bndA.val.isLt)]
            exact ih (bndA.val.toNat - (i'.toNat + stepK))
              (i' + BitVec.ofNat 64 stepK, ()) _ (by omega)
              ⟨by dsimp only; rw [hAddNat]; exact hSumLe, by dsimp only; rw [hAddNat], hJPostSc⟩
          have runWithShift (vsL : List ((t : Ty) × Val t)) (idxVar : Arg K i64)
              (idxA : Arg Val i64) (hL1 : vsL.length ≥ 1)
              (hDIdx : denoteArg (vsL ++ vs4) idxVar = some idxA)
              (hDIdxVal : idxA.val = i' + oVal)
              (hIL : lookupV (vsL ++ vs4) i64 (vsL.length - 1) = some i') :
              wp Γ Q X (denote Val Cont
                (if (spec4.shift == 0) = true then
                  TFlat.let_ (op2 (OpCode.add i64) (tArgShift vsL.length spec4.base) idxVar)
                    (mkStoreChain spec4.fill64 stepK unrollN vsL.length)
                 else
                  TFlat.let_ (op2 (OpCode.shl i64) idxVar (.imm (BitVec.ofNat 64 spec4.shift)))
                    (TFlat.let_ (op2 (OpCode.add i64) (tArgShift (vsL.length + 1) spec4.base)
                        (.var 0))
                      (mkStoreChain spec4.fill64 stepK unrollN (vsL.length + 1))))
                (vsL ++ vs4) (⟨[i64], JWide⟩ :: lsTail)) m' := by
            by_cases hS0 : spec.shift = 0
            · rw [ite_eq_left (by simp [spec4, hS0])]
              exact wideBody_withBase_wp (spec := spec4) (ls := lsTail)
                hunroll1 hunroll64 hL1 hBase4 hDIdx
                (by rw [show spec4.shift = 0 from hS0, BitVec.shiftLeft_zero, hDIdxVal])
                hIL hOkWide hWidePost
            · rw [ite_eq_right (show (spec4.shift == 0) ≠ true from
                beq_false_of_ne hS0 ▸ Bool.false_ne_true)]
              dsimp only [op2]; rw [denote_let_eq, denoteArgs_pair_eq, hDIdx]
              change wp Γ Q X (Expr.let_ (op2 (OpCode.shl i64) idxA
                (.imm (BitVec.ofNat 64 spec.shift))) _) m'
              rw [wp_let]; dsimp only [Op.wp]
              refine liftOp_shl_wp (a := idxA) (s := BitVec.ofNat 64 spec.shift) ?_
              rw [pushTup_singleton (t := i64)]
              have hMod : (BitVec.ofNat 64 spec.shift).toNat % 64 = spec.shift := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              let vsL' := ⟨i64, idxA.val <<< ((BitVec.ofNat 64 spec.shift).toNat % 64)⟩ :: vsL
              have hD0 : denoteArg (vsL' ++ vs4) (.var 0 : Arg K i64) =
                  some (.var (idxA.val <<< ((BitVec.ofNat 64 spec.shift).toNat % 64))) := by
                dsimp only [vsL']; rw [List.cons_append]; exact denoteArg_var0 _ _
              have hI' : lookupV (vsL' ++ vs4) i64 (vsL'.length - 1) = some i' := by
                have hSub : vsL.length = (vsL.length - 1) + 1 := by omega
                change lookupV (⟨i64, _⟩ :: (vsL ++ vs4)) i64 vsL.length = some i'
                rw [hSub]; exact hIL
              exact wideBody_withBase_wp (spec := spec4) (ls := lsTail)
                (vsLocal := vsL')
                (idxA := .var (idxA.val <<< ((BitVec.ofNat 64 spec.shift).toNat % 64)))
                hunroll1 hunroll64 (Nat.succ_pos _) hBase4 hD0
                (by dsimp only [Arg.val] at hDIdxVal ⊢; rw [hDIdxVal, hMod])
                hI' hOkWide hWidePost
          let vsL0 : List ((t : Ty) × Val t) := [⟨Ty.bool, cStep⟩, ⟨i64, i'⟩]
          cases hOff : spec.off? with
          | none =>
            have hOVar : oVal = 0#64 := by
              dsimp only [offVal0] at hdOff; rw [hOff] at hdOff; cases hdOff; rfl
            have hOff4 : spec4.off? = none := by simp [spec4, hOff]
            rw [hOff4]
            exact runWithShift vsL0 (.var 1) (.var i') (Nat.succ_pos _) rfl
              (by dsimp only [Arg.val]; rw [hOVar, BitVec.add_zero]) rfl
          | some off =>
            have hOffArg : ∃ aOff, denoteArg vs off = some aOff ∧ aOff.val = oVal := by
              dsimp only [offVal0] at hdOff; rw [hOff] at hdOff
              exact Option.map_eq_some_iff.mp hdOff
            obtain ⟨aOff, hdOffA, haOffVal⟩ := hOffArg
            have hOff4 : spec4.off? = some (tArgShift 4 off) := by simp [spec4, hOff]
            rw [hOff4]
            rw [denote_let_eq, denoteArgs_pair_eq]
            have hOff4Den : denoteArg vs4 (tArgShift 4 off) = some aOff := by
              simpa [vs4, vsGuard, tArgShift] using
                (denoteArg_shiftArgAbove (vsPre := []) vsGuard vs off).trans hdOffA
            have hOffSh :
                denoteArg (vsL0 ++ vs4) (tArgShift 2 (tArgShift 4 off)) = some aOff := by
              simpa [vsL0, tArgShift] using
                (denoteArg_shiftArgAbove (vsPre := []) vsL0 vs4 (tArgShift 4 off)).trans hOff4Den
            have hV1' : denoteArg (vsL0 ++ vs4) (.var 1 : Arg K i64) = some (.var i') := rfl
            rw [show (⟨Ty.bool, cStep⟩ :: ⟨i64, i'⟩ :: vs4) = vsL0 ++ vs4 from rfl,
              hV1', hOffSh]; dsimp only
            rw [wp_let]; dsimp only [Op.wp]
            refine liftOp_add64_args_wp (a := .var i') (b := aOff) ?_
            rw [pushTup_singleton (t := i64), haOffVal]
            exact runWithShift (⟨i64, i' + oVal⟩ :: vsL0) (.var 0) (.var (i' + oVal))
              (Nat.succ_pos _) rfl rfl rfl
        · intro _
          let vsL0 : List ((t : Ty) × Val t) := [⟨Ty.bool, cStep⟩, ⟨i64, i'⟩]
          change wp Γ Q X (denote Val Cont _ (vsL0 ++ vs4) _) m'
          have hV1' : denoteArg (vsL0 ++ vs4) (.var 1 : Arg K i64) = some (.var i') := rfl
          have hBndSh2 : denoteArg (vsL0 ++ vs4) (tArgShift 2 spec4.bound) = some bndA := by
            have h2 : vsL0.length = 2 := rfl
            simpa [vsL0, tArgShift, ← h2] using
              (denoteArg_shiftArgAbove (vsPre := []) vsL0 vs4 spec4.bound).trans hBnd4
          rw [denote_let_eq, denoteArgs_pair_eq, hV1', hBndSh2, wp_let]; dsimp only [Op.wp]
          refine liftOp_cmp_wp (o := if spec4.isLt then .ult else .ule)
            (a := (.var i' : Arg Val i64)) (b := bndA) ?_
          rw [show (Arg.var i' : Arg Val i64).val = i' from rfl]
          let cTail := (if spec4.isLt then CmpOp.ult else CmpOp.ule).evalBits i' bndA.val
          rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]
          dsimp only; rw [wp_jnz, show (Arg.var cTail : Arg Val Ty.bool).val = cTail from rfl]
          have hV2I : denoteArg (⟨Ty.bool, cTail⟩ :: (vsL0 ++ vs4)) (.var 2 : Arg K i64) =
              some (.var i') := rfl
          constructor
          · intro hcT
            have hcNat :
                (if spec.isLt then i'.toNat < bndA.val.toNat
                 else i'.toNat ≤ bndA.val.toNat) := by
              dsimp only [cTail, spec4] at hcT
              cases hIs : spec.isLt <;> rw [hIs] at hcT <;> dsimp only [CmpOp.evalBits] at hcT
              · exact of_decide_eq_true (by unfold BitVec.ule at hcT; exact hcT)
              · exact of_decide_eq_true (by unfold BitVec.ult at hcT; exact hcT)
            rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_1, hV2I]
            dsimp only; rw [wp_jump]; exact hLoopTrue i' m' hcNat hJL
          · intro hcF
            have hNotNat :
                ¬ (if spec.isLt then i'.toNat < bndA.val.toNat
                   else i'.toNat ≤ bndA.val.toNat) := by
              intro h
              have hcT : cTail = true := by
                dsimp only [cTail, spec4]
                cases hIs : spec.isLt
                · have h' : i'.toNat ≤ bndA.val.toNat := by simpa [hIs] using h
                  dsimp only [CmpOp.evalBits]; unfold BitVec.ule; exact decide_eq_true h'
                · have h' : i'.toNat < bndA.val.toNat := by simpa [hIs] using h
                  dsimp only [CmpOp.evalBits]; unfold BitVec.ult; exact decide_eq_true h'
              rw [hcF] at hcT; cases hcT
            rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_2, hV2I]
            dsimp only; rw [wp_jump]; exact hLoopFalse i' m' hNotNat hJL
      · intro JWide hInv
        dsimp only [kEnter]
        rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hInit4]; dsimp only
        rw [wp_jump, hVals1]
        exact hInv (bndA.val.toNat - initA.val.toNat) (initA.val, ()) m ⟨hLeInit, rfl, hJI⟩
    · intro _
      rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hInit3]; dsimp only
      rw [wp_jump, hVals1]; exact hLoopTrue initA.val m hCmpInitNat hJI
  · intro hcF
    have hNotInitNat :
        ¬ (if spec.isLt then initA.val.toNat < bndA.val.toNat
           else initA.val.toNat ≤ bndA.val.toNat) := by
      intro h
      have hcT : cInit = true := by
        dsimp only [cInit, cmpOp]
        cases hIs : spec.isLt
        · have h' : initA.val.toNat ≤ bndA.val.toNat := by simpa [hIs] using h
          dsimp only [CmpOp.evalBits]; unfold BitVec.ule; exact decide_eq_true h'
        · have h' : initA.val.toNat < bndA.val.toNat := by simpa [hIs] using h
          dsimp only [CmpOp.evalBits]; unfold BitVec.ult; exact decide_eq_true h'
      rw [hcF] at hcT; cases hcT
    rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_1, hInit1]; dsimp only
    rw [wp_jump, hVals1]; exact hLoopFalse initA.val m hNotInitNat hJI

private theorem widenFillSingle_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) (_hCtxL : CtxTypes DOuter ls)
    {constEnv : ConstEnv}
    (hConst : ∀ {t : Ty} (a : Arg K t) (v : Val t),
      resolveConstVal constEnv a = some v → ∃ a', denoteArg vs a = some a' ∧ a'.val = v)
    {unrollN : Nat} {body k res : TFlat rs} {m : Mem 64}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hw : widenFillSingle unrollN ts0 body k constEnv = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  obtain ⟨hunroll1, hunroll64, rfl, initArg, spec, rfl, hmFill, hSub⟩ :=
    widenFillSingle_eq_some hw
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true,
    wfCheck_jump_eq, Bool.and_eq_true] at hwf
  have hBodyWf : TFlat.wfCheck ([] ++ i64 :: GOuter) ([i64] :: DOuter) body = true := hwf.1
  have hSpec := matchFillBody_wf_empty body hBodyWf hmFill
  obtain ⟨initA, hdInit⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV
    (by have h22 := hwf.2.2; dsimp only [pushTypes, checkArgs] at h22
        rw [Bool.and_true] at h22; exact h22 : checkArg GOuter i64 initArg = true))
  obtain ⟨bndA, hdBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpec.1)
  obtain ⟨baseA, hdBase⟩ :=
    Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpec.2.1)
  obtain ⟨oVal, hdOff⟩ : ∃ oVal : BitVec 64, offVal0 vs spec.off? = some oVal := by
    cases hOff : spec.off? with
    | none => exact ⟨0#64, rfl⟩
    | some off =>
      have hOffWf := hSpec.2.2.1; rw [hOff, Option.all_some] at hOffWf
      obtain ⟨offA, hdOffA⟩ :=
        Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hOffWf)
      exact ⟨offA.val, by dsimp only [offVal0]; rw [hdOffA]; rfl⟩
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  let bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]] := fun Js =>
    denoteB Val Cont (.cons (ts := [i64]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[i64]]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := [i64]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [i64]) 0 (initArg, ())) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
  let JLoopOrig : Cont [i64] := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨[i64], JLoopOrig⟩ :: ls := by
    cases hEq : lfp Γ Q X bodies with
    | mk jl u => cases u; dsimp only [JLoopOrig]; rw [hEq]; rfl
  have hJInit : JLoopOrig (initA.val, ()) m := by
    rw [hPushJs, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInit] at hwp
    dsimp only [vals, Arg.val] at hwp; rw [wp_jump] at hwp; exact hwp
  rcases hSub with hts | ⟨hzp0, rfl⟩
  · let st : StoreSpec :=
      { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
    obtain ⟨hzp0, iv, bv, trip, hResI, hResB, hTrip, hTripPos, hBndSz, rfl⟩ :=
      trySmallConstFill_eq_some hts
    obtain ⟨initA', hdInit', hIV⟩ := hConst initArg iv hResI
    obtain ⟨bndA', hdBnd', hBV⟩ := hConst spec.bound bv hResB
    rw [hdInit] at hdInit'; cases hdInit'; rw [hdBnd] at hdBnd'; cases hdBnd'
    subst hIV; subst hBV
    have hBodyStep : ∀ i' m', JLoopOrig (i', ()) m' →
        wp Γ Q X (denote Val Cont body (⟨i64, i'⟩ :: vs) (⟨[i64], JLoopOrig⟩ :: ls)) m' := by
      intro i' m' hJi
      have hUnr := lfp_unroll_single hG hD hWfB (i', ()) m' hJi
      change wp Γ Q X ((denoteB Val Cont (.cons (ts := [i64]) body .nil) vs
        (pushTup (lfp Γ Q X bodies) ls)).get Member.here (i', ())) m' at hUnr
      rwa [hPushJs, denoteB_cons_eq] at hUnr
    obtain ⟨t_atom, fillAtom, hSplat, hBodyMatched⟩ :=
      matchFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
        (JLoop := JLoopOrig) body hmFill
    obtain ⟨hShLe, hBytesEq, hK64Mul, hWideBytesEq⟩ := splatVal64_spec fillAtom hSplat
    let sc : ScalarStream :=
      { tAtom := t_atom, fillAtom := fillAtom, baseA := baseA, oVal := oVal,
        sh := spec.shift, fill64 := spec.fill64, hSplat := hSplat,
        hShLe := hShLe, hBytesEq := hBytesEq, hK64Mul := hK64Mul,
        hWideBytes := hWideBytesEq.symm }
    have hMatchSc : StreamMatchesSpec vs sc st := ⟨hdBase, hdOff, rfl, rfl⟩
    have hStepSc : ∀ (i' : BitVec 64) (m' : Mem 64),
        (if spec.isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
        JLoopOrig (i', ()) m' →
        storeOk m' sc.tAtom (sc.ptr (bv64OfW i')) ∧
        JLoopOrig (i' + BitVec.ofNat 64 1, ())
          (storeMem m' sc.tAtom (sc.ptr (bv64OfW i')) sc.fillAtom) := by
      intro i' m' hCmp hJi
      have hRes := hBodyMatched [] i' m' symEnvMatch_empty (hBodyStep i' m' hJi)
        bndA baseA oVal hdBnd hdBase hdOff hCmp
      dsimp only [sc, ScalarStream.ptr, bv64OfW_64]
      rw [show BitVec.ofNat 64 1 = 1#64 from rfl]
      exact hRes
    have hFlsExit : ∀ (i' : BitVec 64) (m' : Mem 64),
        ¬ ((if spec.isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
        JLoopOrig (i', ()) m' →
        wp Γ Q X (denote Val Cont (stripJnzFalse body)
          (⟨i64, i'⟩ :: vs) (⟨[i64], JLoopOrig⟩ :: ls)) m' := fun i' m' hCmp hJi =>
      (matchFillBody_stripJnz_wp (ls := ⟨[i64], JLoopOrig⟩ :: ls) hdBnd body
        symEnvMatch_empty hmFill (hBodyStep i' m' hJi)).2 hCmp
    dsimp only [st] at hBndSz
    have hSh3 : spec.shift ≤ 3 := hSpec.2.2.2
    have h1Sh : 1 <<< spec.shift ≤ 8 := by
      rcases (show spec.shift = 0 ∨ spec.shift = 1 ∨ spec.shift = 2 ∨ spec.shift = 3 by omega)
        with h | h | h | h <;> simp [h]
    have hBytesSmall : trip * (1 <<< st.shift) ≤ 2 ^ 32 := by
      dsimp only [st]; have : 1 <<< spec.shift ≤ 8 := h1Sh; omega
    exact mkSmallFill_wp (is32 := false) rfl initA.val bndA.val hTrip hTripPos hBytesSmall hMatchSc
      hzp0 hJInit hStepSc hFlsExit
  · exact widenFillSingle_wide_wp hunroll1 hunroll64 hmFill hSpec.2.2.2 hzp0
      hdInit hdBnd hdBase hdOff hJInit

private theorem zpeelTFAux_let (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.let_ op k) =
      .let_ op (zpeelTFAux cfg (cenv ++ (evalConstOp cenv op).toArray)
        (hasOff ++ (evalHasConstOffOp hasOff op).toArray) k) := rfl
private theorem zpeelTFAux_roAddr (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (sym : Sym) (k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.roAddr sym k) =
      .roAddr sym (zpeelTFAux cfg (cenv.push none) (hasOff.push false) k) := rfl
private theorem zpeelTFAux_fnAddr (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (sym : Sym) (k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.fnAddr sym k) =
      .fnAddr sym (zpeelTFAux cfg (cenv.push none) (hasOff.push false) k) := rfl
private theorem zpeelTFAux_load (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (t : Ty) (a : Arg K i64) (k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.load t a k) =
      .load t a (zpeelTFAux cfg (cenv.push none) (hasOff.push false) k) := rfl
private theorem zpeelTFAux_store (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} {t : Ty} (v : Arg K t) (a : Arg K i64) (k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.store v a k) = .store v a (zpeelTFAux cfg cenv hasOff k) := rfl
private theorem zpeelTFAux_call (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (f : Sym) {as : List Ty} (bs : List Ty) {hint : InlineHint}
    (args : Tup (Arg K) as) (k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.call f bs (hint := hint) args k) =
      .call f bs (hint := hint) args (zpeelTFAux cfg (cenv ++ (bs.map fun _ => none).toArray)
        (hasOff ++ (bs.map fun _ => false).toArray) k) := rfl
private theorem zpeelTFAux_callTable (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (tbl : CallTable) {as : List Ty} (bs : List Ty) (idx : Arg K i32)
    (args : Tup (Arg K) as) (k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.callTable tbl bs idx args k) =
      .callTable tbl bs idx args (zpeelTFAux cfg (cenv ++ (bs.map fun _ => none).toArray)
        (hasOff ++ (bs.map fun _ => false).toArray) k) := rfl
private theorem zpeelTFAux_callInd (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (fn : Arg K i64) {as : List Ty} (bs : List Ty)
    (args : Tup (Arg K) as) (k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.callInd fn bs args k) =
      .callInd fn bs args (zpeelTFAux cfg (cenv ++ (bs.map fun _ => none).toArray)
        (hasOff ++ (bs.map fun _ => false).toArray) k) := rfl
private theorem zpeelTFAux_stackalloc (cfg : ZeroPeelConfig) (cenv : ConstEnv)
    (hasOff : Array Bool) {rs : List Ty} (size align : Nat) (ts : List Ty) (b k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.stackalloc size align ts b k) =
      .stackalloc size align ts (zpeelTFAux cfg (cenv.push none) (hasOff.push false) b)
        (zpeelTFAux cfg (cenv ++ (ts.map fun _ => none).toArray)
          (hasOff ++ (ts.map fun _ => false).toArray) k) := rfl
private theorem zpeelTFAux_jnz (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (c : Arg K Ty.bool) (t e : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.jnz c t e) =
      .jnz c (zpeelTFAux cfg cenv hasOff t) (zpeelTFAux cfg cenv hasOff e) := rfl
private theorem zpeelTFAux_jump (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs ts : List Ty} (j : Nat) (args : Tup (Arg K) ts) :
    zpeelTFAux cfg cenv hasOff (.jump j args : TFlat rs) = .jump j args := rfl
private theorem zpeelTFAux_ret (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (vs : Tup (Arg K) rs) :
    zpeelTFAux cfg cenv hasOff (.ret vs) = .ret vs := rfl
private theorem zpeelTFAux_exit (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (f : Sym) {as : List Ty} (args : Tup (Arg K) as) :
    zpeelTFAux cfg cenv hasOff (.exit f args : TFlat rs) = .exit f args := rfl
private theorem zpeelTFAux_hlt (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} :
    zpeelTFAux cfg cenv hasOff (.hlt : TFlat rs) = .hlt := rfl
private theorem zpeelBsAux_nil (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} :
    zpeelBsAux cfg cenv hasOff (.nil : TBlocks rs []) = .nil := rfl
private theorem zpeelBsAux_cons (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs ts : List Ty} {sig : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig) :
    zpeelBsAux cfg cenv hasOff (.cons (ts := ts) b bs) =
      .cons (zpeelTFAux cfg (cenv ++ (ts.map fun _ => none).toArray)
        (hasOff ++ (ts.map fun _ => false).toArray) b)
        (zpeelBsAux cfg cenv hasOff bs) := rfl

private def zpeelGroupWrap (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} {sig : List (List Ty)} (bs' : TBlocks rs sig) (k' : TFlat rs) : TFlat rs :=
  match sig, bs' with
  | [ts0], .cons body .nil =>
    if isDeferredBaseOffSmallFill cfg.unrollN cenv hasOff ts0 body k' then
      .group (sig := [ts0]) (.cons body .nil) k'
    else
      match constUnrollSingle cfg cenv ts0 body k' with
      | some g => g
      | none =>
        match widenFillSingle cfg.unrollN ts0 body k' cenv with
        | some g => g
        | none =>
          match widenFillExt cfg.unrollN ts0 body k' cenv with
          | some g => g
          | none =>
            match ZeroPeelAffine.widenAffine cfg.unrollN ts0 body k' with
            | some g => g
            | none =>
              if isCopyLikeSingle ts0 body k' then
                .group (sig := [ts0]) (.cons body .nil) k'
              else
                match unrollCountedSingle cfg.unrollN ts0 body k' with
                | some g => g
                | none =>
                  match tryPeelSwitchPrefix cfg cenv ts0 body k' with
                  | some g => g
                  | none =>
                    match unrollBoundedStep cfg cenv ts0 body k' with
                    | some g => g
                    | none =>
                      match peelSingle cfg ts0 body k' with
                      | some g => g
                      | none => .group (sig := [ts0]) (.cons body .nil) k'
  | _, _ => .group bs' k'
private theorem zpeelGroupWrap_nil (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} (k' : TFlat rs) :
    zpeelGroupWrap cfg cenv hasOff .nil k' = .group .nil k' := rfl
private theorem zpeelGroupWrap_cons2 (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} {ts0 ts1 : List Ty} {sig : List (List Ty)} (b0 b1 : TFlat rs)
    (bs : TBlocks rs sig) (k' : TFlat rs) :
    zpeelGroupWrap cfg cenv hasOff (.cons (ts := ts0) b0 (.cons (ts := ts1) b1 bs)) k' =
      .group (sig := ts0 :: ts1 :: sig) (.cons b0 (.cons b1 bs)) k' := rfl
private theorem zpeelGroupWrap_cons_nil (cfg : ZeroPeelConfig) (cenv : ConstEnv)
    (hasOff : Array Bool) {rs : List Ty} (ts0 : List Ty) (body k' : TFlat rs) :
    zpeelGroupWrap cfg cenv hasOff (.cons (ts := ts0) body .nil) k' =
      (if isDeferredBaseOffSmallFill cfg.unrollN cenv hasOff ts0 body k' then
        .group (sig := [ts0]) (.cons body .nil) k'
      else match constUnrollSingle cfg cenv ts0 body k' with
      | some g => g | none => match widenFillSingle cfg.unrollN ts0 body k' cenv with
        | some g => g | none => match widenFillExt cfg.unrollN ts0 body k' cenv with
          | some g => g | none => match ZeroPeelAffine.widenAffine cfg.unrollN ts0 body k' with
            | some g => g | none =>
              if isCopyLikeSingle ts0 body k' then .group (sig := [ts0]) (.cons body .nil) k'
              else match unrollCountedSingle cfg.unrollN ts0 body k' with
                | some g => g | none => match tryPeelSwitchPrefix cfg cenv ts0 body k' with
                  | some g => g | none => match unrollBoundedStep cfg cenv ts0 body k' with
                    | some g => g | none => match peelSingle cfg ts0 body k' with
                      | some g => g | none => .group (sig := [ts0]) (.cons body .nil) k') := rfl

private theorem zpeelTFAux_group (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {rs : List Ty} {sig : List (List Ty)} (bs : TBlocks rs sig) (k : TFlat rs) :
    zpeelTFAux cfg cenv hasOff (.group bs k) =
      zpeelGroupWrap cfg cenv hasOff (zpeelBsAux cfg cenv hasOff bs)
        (zpeelTFAux cfg cenv hasOff k) := by
  cases bs with | nil => rfl | cons _ bs1 => cases bs1 <;> rfl

private theorem zpeelGroupWrap_wf {rs : List Ty} (cfg : ZeroPeelConfig) (cenv : ConstEnv)
    (hasOff : Array Bool) {G : List Ty} {D : List (List Ty)} {sig : List (List Ty)}
    (bs' : TBlocks rs sig) (k' : TFlat rs)
    (hwf : TFlat.wfCheck G D (.group bs' k') = true) :
    TFlat.wfCheck G D (zpeelGroupWrap cfg cenv hasOff bs' k') = true := by
  cases bs' with
  | nil => rw [zpeelGroupWrap_nil]; exact hwf
  | @cons ts0 _ body bsNil =>
    cases bsNil with
    | nil =>
      rw [zpeelGroupWrap_cons_nil]
      by_cases hdef : isDeferredBaseOffSmallFill cfg.unrollN cenv hasOff ts0 body k' = true
      · simp only [hdef, ↓reduceIte]; exact hwf
      · simp only [hdef, Bool.false_eq_true, ↓reduceIte]
        cases hc : constUnrollSingle cfg cenv ts0 body k' with
        | some g => exact constUnrollSingle_wf hwf hc
        | none =>
          cases hw : widenFillSingle cfg.unrollN ts0 body k' cenv with
          | some g => exact wfCheck_widenFillSingle hwf hw
          | none =>
            cases he : widenFillExt cfg.unrollN ts0 body k' cenv with
            | some g => exact wfCheck_widenFillExt hwf he
            | none =>
              cases haff : ZeroPeelAffine.widenAffine cfg.unrollN ts0 body k' with
              | some g => exact ZeroPeelAffine.widenAffine_wf hwf haff
              | none =>
                by_cases hcp : isCopyLikeSingle ts0 body k' = true
                · simp only [hcp, ↓reduceIte]; exact hwf
                · simp only [hcp, Bool.false_eq_true, ↓reduceIte]
                  cases hu : unrollCountedSingle cfg.unrollN ts0 body k' with
                  | some g => exact unrollCountedSingle_wf hwf hu
                  | none =>
                    cases hsw : tryPeelSwitchPrefix cfg cenv ts0 body k' with
                    | some g => exact tryPeelSwitchPrefix_wf hwf hsw
                    | none =>
                      cases hbd : unrollBoundedStep cfg cenv ts0 body k' with
                      | some g => exact unrollBoundedStep_wf hwf hbd
                      | none =>
                        cases hp : peelSingle cfg ts0 body k' with
                        | some g =>
                          rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true,
                            Bool.and_eq_true] at hwf
                          exact wfCheck_peelSingle hwf.1 hwf.2 hp
                        | none => exact hwf
    | cons _ _ => exact hwf

mutual
private theorem wfCheck_zpeelTFAux (cfg : ZeroPeelConfig) {rs : List Ty} :
    (cenv : ConstEnv) → (hasOff : Array Bool) → (tf : TFlat rs) → (G : List Ty) →
    (D : List (List Ty)) → tf.wfCheck G D = true →
    (zpeelTFAux cfg cenv hasOff tf).wfCheck G D = true
  | cenv, hasOff, .let_ op k, G, D, h => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at h
    rw [zpeelTFAux_let, wfCheck_let_eq, Bool.and_eq_true]
    exact ⟨h.1, wfCheck_zpeelTFAux cfg _ _ k _ D h.2⟩
  | cenv, hasOff, .roAddr _ k, G, D, h => by
    rw [wfCheck_roAddr_eq] at h
    rw [zpeelTFAux_roAddr, wfCheck_roAddr_eq]
    exact wfCheck_zpeelTFAux cfg _ _ k (i64 :: G) D h
  | cenv, hasOff, .fnAddr _ k, G, D, h => by
    rw [wfCheck_fnAddr_eq] at h
    rw [zpeelTFAux_fnAddr, wfCheck_fnAddr_eq]
    exact wfCheck_zpeelTFAux cfg _ _ k (i64 :: G) D h
  | cenv, hasOff, .load t _ k, G, D, h => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at h
    rw [zpeelTFAux_load, wfCheck_load_eq, Bool.and_eq_true]
    exact ⟨h.1, wfCheck_zpeelTFAux cfg _ _ k (t :: G) D h.2⟩
  | cenv, hasOff, .store _ _ k, G, D, h => by
    rw [wfCheck_store_eq, Bool.and_eq_true] at h
    rw [zpeelTFAux_store, wfCheck_store_eq, Bool.and_eq_true]
    exact ⟨h.1, wfCheck_zpeelTFAux cfg cenv hasOff k G D h.2⟩
  | cenv, hasOff, .call _ bs _ k _, G, D, h => by
    rw [wfCheck_call_eq, Bool.and_eq_true] at h
    rw [zpeelTFAux_call, wfCheck_call_eq, Bool.and_eq_true]
    exact ⟨h.1, wfCheck_zpeelTFAux cfg _ _ k (pushTypes bs G) D h.2⟩
  | cenv, hasOff, .callTable _ bs _ _ k, G, D, h => by
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [zpeelTFAux_callTable, wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨h.1, wfCheck_zpeelTFAux cfg _ _ k (pushTypes bs G) D h.2⟩
  | cenv, hasOff, .callInd _ bs _ k, G, D, h => by
    rw [wfCheck_callInd_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [zpeelTFAux_callInd, wfCheck_callInd_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨h.1, wfCheck_zpeelTFAux cfg _ _ k (pushTypes bs G) D h.2⟩
  | cenv, hasOff, .stackalloc _ _ ts b k, G, D, h => by
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at h
    rw [zpeelTFAux_stackalloc, wfCheck_stackalloc_eq, Bool.and_eq_true]
    exact ⟨wfCheck_zpeelTFAux cfg _ _ b (i64 :: G) [ts] h.1,
      wfCheck_zpeelTFAux cfg _ _ k (pushTypes ts G) D h.2⟩
  | cenv, hasOff, .jnz _ t e, G, D, h => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [zpeelTFAux_jnz, wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨h.1.1, wfCheck_zpeelTFAux cfg cenv hasOff t G D h.1.2⟩,
      wfCheck_zpeelTFAux cfg cenv hasOff e G D h.2⟩
  | _, _, .jump _ _, _, _, h => by rw [zpeelTFAux_jump]; exact h
  | _, _, .ret _, _, _, h => by rw [zpeelTFAux_ret]; exact h
  | _, _, .exit _ _, _, _, h => by rw [zpeelTFAux_exit]; exact h
  | _, _, .hlt, _, _, h => by rw [zpeelTFAux_hlt]; exact h
  | cenv, hasOff, .group (sig := sig) bs k, G, D, h => by
    rw [wfCheck_group_eq, Bool.and_eq_true] at h; rw [zpeelTFAux_group]
    refine zpeelGroupWrap_wf cfg cenv hasOff _ _ ?_
    rw [wfCheck_group_eq, Bool.and_eq_true]
    exact ⟨wfCheck_zpeelBsAux cfg cenv hasOff bs G _ h.1,
      wfCheck_zpeelTFAux cfg cenv hasOff k G _ h.2⟩
private theorem wfCheck_zpeelBsAux (cfg : ZeroPeelConfig) {rs : List Ty} :
    {sig : List (List Ty)} → (cenv : ConstEnv) → (hasOff : Array Bool) → (bs : TBlocks rs sig) →
    (G : List Ty) → (D : List (List Ty)) →
    bs.wfCheck G D = true → (zpeelBsAux cfg cenv hasOff bs).wfCheck G D = true
  | _, _, _, .nil, _, _, h => by rw [zpeelBsAux_nil]; exact h
  | ts :: _, cenv, hasOff, .cons b bs, G, D, h => by
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at h
    rw [zpeelBsAux_cons, wfCheckB_cons_eq, Bool.and_eq_true]
    exact ⟨wfCheck_zpeelTFAux cfg _ _ b (pushTypes ts G) D h.1,
      wfCheck_zpeelBsAux cfg cenv hasOff bs G D h.2⟩
end

private theorem wfCheck_zpeelTF (cfg : ZeroPeelConfig) {rs : List Ty}
    (tf : TFlat rs) (G : List Ty) (D : List (List Ty))
    (h : tf.wfCheck G D = true) : (zpeelTF cfg tf).wfCheck G D = true :=
  wfCheck_zpeelTFAux cfg #[] #[] tf G D h

@[expose] public def ConstEnvMatch (vs : List ((t : Ty) × Val t)) (env : ConstEnv) : Prop :=
  env.size ≤ vs.length ∧
    ∀ (idx : Nat), idx < env.size →
      match env[env.size - 1 - idx]! with
      | some entry => vs[idx]? = some entry
      | none => True

public theorem constEnvMatch_empty {vs : List ((t : Ty) × Val t)} :
    ConstEnvMatch vs #[] := ⟨Nat.zero_le _, fun _ h => nomatch h⟩

public theorem constEnvMatch_push {vs : List ((t : Ty) × Val t)} {env : ConstEnv}
    (hm : ConstEnvMatch vs env) {t : Ty} (v : Val t) (opt : Option ((t : Ty) × Val t))
    (hOpt : ∀ u val, opt = some ⟨u, val⟩ → (⟨u, val⟩ : (t : Ty) × Val t) = ⟨t, v⟩) :
    ConstEnvMatch (⟨t, v⟩ :: vs) (env ++ #[opt]) := by
  have hLen := hm.1
  refine ⟨by rw [Array.size_append]; change env.size + 1 ≤ vs.length + 1; omega, fun idx hidx => ?_⟩
  rw [Array.size_append] at hidx; change idx < env.size + 1 at hidx
  cases idx with
  | zero =>
    rw [Array.size_append, show #[opt].size = 1 by rfl, Nat.sub_zero, Nat.add_sub_cancel,
      array_getElem!_push_last]
    cases opt with
    | none => trivial
    | some p => rcases p with ⟨u, val⟩; exact hOpt u val rfl ▸ rfl
  | succ k =>
    have hk : k < env.size := by omega
    rw [Array.size_append, show #[opt].size = 1 by rfl,
      show env.size + 1 - 1 - (k + 1) = env.size - 1 - k by omega,
      array_getElem!_append_left env #[opt] _ (by omega)]
    exact hm.2 k hk

public theorem constEnvMatch_push_nones {vs : List ((t : Ty) × Val t)} {env : ConstEnv}
    (hm : ConstEnvMatch vs env) : {ts : List Ty} → (xs : Tup Val ts) →
    ConstEnvMatch (pushTup xs vs) (env ++ (ts.map fun _ => none).toArray)
  | [], () => hm
  | _ :: _, (x, xs) => by
    dsimp only [pushTup, List.map]
    rw [List.toArray_cons, ← Array.append_assoc]
    exact constEnvMatch_push_nones (constEnvMatch_push hm x none fun _ _ h => by cases h) xs

public theorem resolveConstVal_correct {vs : List ((t : Ty) × Val t)} {env : ConstEnv}
    (hm : ConstEnvMatch vs env) {t : Ty} (a : Arg K t) (v : Val t)
    (hr : resolveConstVal env a = some v) :
    ∃ a', denoteArg vs a = some a' ∧ a'.val = v := by
  cases a with
  | imm v' => dsimp only [resolveConstVal] at hr; cases hr; exact ⟨.imm v, rfl, rfl⟩
  | var idx =>
    dsimp only [resolveConstVal] at hr
    by_cases hlt : idx < env.size
    · rw [ite_eq_left hlt] at hr
      have hmIdx := hm.2 idx hlt
      cases hE : env[env.size - 1 - idx]! with
      | none => rw [hE] at hr; cases hr
      | some entry =>
        rw [hE] at hmIdx hr; rcases entry with ⟨u, val⟩; dsimp only at hr
        by_cases heq : u = t
        · subst heq; rw [dite_eq_left rfl] at hr; cases hr
          have hLk : lookupV vs u idx = some val := by
            dsimp only [lookupV]; rw [listGet?_eq_getElem?, hmIdx]
            dsimp only; rw [PassFlatKit.castTy_self]
          exact ⟨.var val, by dsimp only [denoteArg]; rw [hLk], rfl⟩
        · rw [dite_eq_right heq] at hr; cases hr
    · rw [ite_eq_right hlt] at hr; cases hr

private theorem denoteArgs_pair_const {vs : List ((t : Ty) × Val t)} {env : ConstEnv}
    (hm : ConstEnvMatch vs env) {t : Ty} {a b : Arg K t} {va vb : Val t}
    (ha : resolveConstVal env a = some va) (hb : resolveConstVal env b = some vb)
    {valArgs : Tup (Arg Val) [t, t]} (hda : denoteArgs vs (a, b, ()) = some valArgs) :
    vals valArgs = (va, vb, ()) := by
  obtain ⟨a', hdaA, hva⟩ := resolveConstVal_correct hm a va ha
  obtain ⟨b', hdaB, hvb⟩ := resolveConstVal_correct hm b vb hb
  rw [denoteArgs_pair_eq, hdaA, hdaB] at hda; cases hda
  dsimp only [vals]; rw [hva, hvb]

private inductive EvalConst1Spec (env : ConstEnv) :
    {t : Ty} → Op K [t] → ((u : Ty) × Val u) → Prop
  | copy {t : Ty} (a : Arg K t) (v : Val t) :
      resolveConstVal env a = some v → EvalConst1Spec env ⟨.copy t, (a, ())⟩ ⟨t, v⟩
  | add32 (a b : Arg K i32) (va vb : BitVec 32) :
      resolveConstVal env a = some va → resolveConstVal env b = some vb →
      EvalConst1Spec env ⟨.add i32, (a, b, ())⟩ ⟨i32, va + vb⟩
  | add64 (a b : Arg K i64) (va vb : BitVec 64) :
      resolveConstVal env a = some va → resolveConstVal env b = some vb →
      EvalConst1Spec env ⟨.add i64, (a, b, ())⟩ ⟨i64, va + vb⟩
  | sub32 (a b : Arg K i32) (va vb : BitVec 32) :
      resolveConstVal env a = some va → resolveConstVal env b = some vb →
      EvalConst1Spec env ⟨.sub i32, (a, b, ())⟩ ⟨i32, va - vb⟩
  | sub64 (a b : Arg K i64) (va vb : BitVec 64) :
      resolveConstVal env a = some va → resolveConstVal env b = some vb →
      EvalConst1Spec env ⟨.sub i64, (a, b, ())⟩ ⟨i64, va - vb⟩

private theorem evalConstOp1_eq_some {env : ConstEnv} {t : Ty} {op : Op K [t]}
    {entry : (u : Ty) × Val u} (he : evalConstOp1 env op = some entry) :
    EvalConst1Spec env op entry := by
  rcases op with ⟨code, args⟩
  cases code with
  | copy _ =>
    rcases args with ⟨a, ⟨⟩⟩; dsimp only [evalConstOp1] at he
    cases ha : resolveConstVal env a with
    | none => rw [ha] at he; cases he
    | some v => rw [ha] at he; cases he; exact .copy a v ha
  | add _ =>
    dsimp only [evalConstOp1, evalConstBitsBin] at he
    by_cases h32 : t = i32
    · subst h32; rw [dite_eq_left rfl] at he; rcases args with ⟨a, b, ⟨⟩⟩
      cases ha : resolveConstVal env a <;> cases hb : resolveConstVal env b <;>
        rw [ha, hb] at he <;> cases he
      exact .add32 a b _ _ ha hb
    · rw [dite_eq_right h32] at he; by_cases h64 : t = i64
      · subst h64; rw [dite_eq_left rfl] at he; rcases args with ⟨a, b, ⟨⟩⟩
        cases ha : resolveConstVal env a <;> cases hb : resolveConstVal env b <;>
          rw [ha, hb] at he <;> cases he
        exact .add64 a b _ _ ha hb
      · rw [dite_eq_right h64] at he; cases he
  | sub _ =>
    dsimp only [evalConstOp1, evalConstBitsBin] at he
    by_cases h32 : t = i32
    · subst h32; rw [dite_eq_left rfl] at he; rcases args with ⟨a, b, ⟨⟩⟩
      cases ha : resolveConstVal env a <;> cases hb : resolveConstVal env b <;>
        rw [ha, hb] at he <;> cases he
      exact .sub32 a b _ _ ha hb
    · rw [dite_eq_right h32] at he; by_cases h64 : t = i64
      · subst h64; rw [dite_eq_left rfl] at he; rcases args with ⟨a, b, ⟨⟩⟩
        cases ha : resolveConstVal env a <;> cases hb : resolveConstVal env b <;>
          rw [ha, hb] at he <;> cases he
        exact .sub64 a b _ _ ha hb
      · rw [dite_eq_right h64] at he; cases he
  | _ => cases he

public theorem evalConstOp_wp {vs : List ((t : Ty) × Val t)} {env : ConstEnv}
    (hm : ConstEnvMatch vs env) {ts : List Ty} (op : Op K ts)
    {valArgs : Tup (Arg Val) op.sig} (hda : denoteArgs vs op.args = some valArgs)
    {P Q : Tup Val ts → Prop}
    (hStep : ∀ r, ConstEnvMatch (pushTup r vs) (env ++ (evalConstOp env op).toArray) → P r → Q r)
    (hwp : Op.wp ⟨op.code, valArgs⟩ P) : Op.wp ⟨op.code, valArgs⟩ Q := by
  dsimp only [evalConstOp] at hStep
  cases ts with
  | nil => exact Op.wp_mono (fun r hr => hStep r (constEnvMatch_push_nones hm r) hr) hwp
  | cons t tsTail =>
    cases tsTail with
    | cons _ _ => exact Op.wp_mono (fun r hr => hStep r (constEnvMatch_push_nones hm r) hr) hwp
    | nil =>
      cases he : evalConstOp1 env op with
      | none =>
        rw [he] at hStep
        exact Op.wp_mono (fun r hr => hStep r (constEnvMatch_push_nones hm r) hr) hwp
      | some entry =>
        rw [he] at hStep
        cases evalConstOp1_eq_some he with
        | copy a v ha =>
          obtain ⟨a', hdaA, hva⟩ := resolveConstVal_correct hm a v ha
          dsimp only at hda hwp
          rw [denoteArgs_singleton_eq, hdaA] at hda; cases hda
          dsimp only [Op.wp, OpCode.wp, vals] at hwp ⊢; rw [hva] at hwp ⊢
          exact hStep (v, ()) (constEnvMatch_push hm v (some ⟨t, v⟩) (fun _ _ h => by
            cases h; rfl)) hwp
        | add32 a b va vb ha hb =>
          dsimp only [pushTup] at hda hwp hStep
          have hv := denoteArgs_pair_const hm ha hb hda
          dsimp only [Op.wp, OpCode.wp, lift2, i32] at hwp ⊢; rw [hv] at hwp ⊢
          exact hStep (va + vb, ()) (constEnvMatch_push (t := i32) hm (va + vb)
            (some ⟨i32, va + vb⟩) (fun _ _ h => by cases h; rfl)) hwp
        | add64 a b va vb ha hb =>
          dsimp only [pushTup] at hda hwp hStep
          have hv := denoteArgs_pair_const hm ha hb hda
          dsimp only [Op.wp, OpCode.wp, lift2, i64] at hwp ⊢; rw [hv] at hwp ⊢
          exact hStep (va + vb, ()) (constEnvMatch_push (t := i64) hm (va + vb)
            (some ⟨i64, va + vb⟩) (fun _ _ h => by cases h; rfl)) hwp
        | sub32 a b va vb ha hb =>
          dsimp only [pushTup] at hda hwp hStep
          have hv := denoteArgs_pair_const hm ha hb hda
          dsimp only [Op.wp, OpCode.wp, lift2, i32] at hwp ⊢; rw [hv] at hwp ⊢
          exact hStep (va - vb, ()) (constEnvMatch_push (t := i32) hm (va - vb)
            (some ⟨i32, va - vb⟩) (fun _ _ h => by cases h; rfl)) hwp
        | sub64 a b va vb ha hb =>
          dsimp only [pushTup] at hda hwp hStep
          have hv := denoteArgs_pair_const hm ha hb hda
          dsimp only [Op.wp, OpCode.wp, lift2, i64] at hwp ⊢; rw [hv] at hwp ⊢
          exact hStep (va - vb, ()) (constEnvMatch_push (t := i64) hm (va - vb)
            (some ⟨i64, va - vb⟩) (fun _ _ h => by cases h; rfl)) hwp

/-- Extract concrete `ScalarStream`, single-step, and false-exit facts from
`matchFillBody #[] body`. -/
public theorem matchFillBody_steps {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {JLoop : Cont [i64]} {body : TFlat rs} {spec : FillSpec} {bndA : Arg Val i64}
    (hCtxV : CtxTypes GOuter vs)
    (hBodyWf : TFlat.wfCheck (i64 :: GOuter) ([i64] :: DOuter) body = true)
    (hmFill : matchFillBody #[] body = some spec)
    (hdBnd : denoteArg vs spec.bound = some bndA)
    (hBodyStep : ∀ i' m', JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont body (⟨i64, i'⟩ :: vs) (⟨[i64], JLoop⟩ :: ls)) m') :
    let st : StoreSpec :=
      { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
    ∃ sc : ScalarStream,
      StreamMatchesSpec vs sc st ∧
      (∀ (i' : BitVec 64) (m' : Mem 64),
        (if spec.isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
        JLoop (i', ()) m' →
        storeOk m' sc.tAtom (sc.ptr (bv64OfW i')) ∧
        JLoop (i' + BitVec.ofNat 64 1, ())
          (storeMem m' sc.tAtom (sc.ptr (bv64OfW i')) sc.fillAtom)) ∧
      (∀ (i' : BitVec 64) (m' : Mem 64),
        ¬ ((if spec.isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
        JLoop (i', ()) m' →
        wp Γ Q X (denote Val Cont (stripJnzFalse body)
          (⟨i64, i'⟩ :: vs) (⟨[i64], JLoop⟩ :: ls)) m') := by
  intro st
  have hSpec := matchFillBody_wf_empty body hBodyWf hmFill
  obtain ⟨baseA, hdBase⟩ :=
    Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpec.2.1)
  obtain ⟨oVal, hdOff⟩ : ∃ oVal : BitVec 64, offVal0 vs spec.off? = some oVal := by
    cases hOff : spec.off? with
    | none => exact ⟨0#64, rfl⟩
    | some off =>
      have hOffWf := hSpec.2.2.1; rw [hOff, Option.all_some] at hOffWf
      obtain ⟨offA, hdOffA⟩ :=
        Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hOffWf)
      exact ⟨offA.val, by dsimp only [offVal0]; rw [hdOffA]; rfl⟩
  obtain ⟨t_atom, fillAtom, hSplat, hBodyMatched⟩ :=
    matchFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
      (JLoop := JLoop) body hmFill
  obtain ⟨hShLe, hBytesEq, hK64Mul, hWideBytesEq⟩ := splatVal64_spec fillAtom hSplat
  let sc : ScalarStream :=
    { tAtom := t_atom, fillAtom := fillAtom, baseA := baseA, oVal := oVal,
      sh := spec.shift, fill64 := spec.fill64, hSplat := hSplat,
      hShLe := hShLe, hBytesEq := hBytesEq, hK64Mul := hK64Mul,
      hWideBytes := hWideBytesEq.symm }
  refine ⟨sc, ⟨hdBase, hdOff, rfl, rfl⟩, ?_, ?_⟩
  · intro i' m' hCmp hJi
    have hRes := hBodyMatched [] i' m' symEnvMatch_empty (hBodyStep i' m' hJi)
      bndA baseA oVal hdBnd hdBase hdOff hCmp
    dsimp only [sc, ScalarStream.ptr, bv64OfW_64]
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl]
    exact hRes
  · intro i' m' hCmp hJi
    exact (matchFillBody_stripJnz_wp (ls := ⟨[i64], JLoop⟩ :: ls) hdBnd body
      symEnvMatch_empty hmFill (hBodyStep i' m' hJi)).2 hCmp

/-- WP soundness for `trySmallConstFillSingle` (reused post-`Canon` by `CopyWiden`). -/
public theorem trySmallConstFillSingle_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) (hCtxL : CtxTypes DOuter ls)
    {unrollN : Nat} {cenv : ConstEnv} (hC : ConstEnvMatch vs cenv)
    {body k res : TFlat rs} {m : Mem 64}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (ht : trySmallConstFillSingle unrollN cenv ts0 body k = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  dsimp only [trySmallConstFillSingle] at ht
  by_cases hUnr : (unrollN == 0 || unrollN > 64) = true
  · rw [ite_eq_left hUnr] at ht; cases ht
  · rw [ite_eq_right hUnr] at ht
    have ht0 := singleJump0_elim ht; clear ht
    rcases ht0 with ⟨initArg, rfl, rfl, ht⟩ | ⟨initArg, rfl, rfl, ht⟩
    · cases hm : matchMultiFillBody true #[] body with
      | none => rw [hm] at ht; cases ht
      | some p =>
        rw [hm] at ht; rcases p with ⟨fb, stores⟩
        cases fb with
        | b32 isLt bnd =>
          cases stores with
          | nil => cases ht
          | cons st rest =>
            cases rest with
            | nil =>
              dsimp only at ht
              have hW : widenFillExt unrollN [.bits 32] body
                  (.jump (ts := [.bits 32]) 0 (initArg, ())) cenv = some res := by
                dsimp only [widenFillExt]; rw [ite_eq_right hUnr, hm]
                change (match trySmallConstFill unrollN cenv 32 isLt initArg bnd st body with
                  | some g => some g
                  | none =>
                    if zpJumps 0 (stripJnzFalse body) == 0 then
                      some (mkMultiWideWrapper 32 isLt initArg bnd [st]
                        (computeMultiStepK unrollN [st]) body)
                    else none) = some res
                rw [ht]
              exact widenFillExt_wp hCtxV hCtxL (resolveConstVal_correct hC)
                hwf hW hwp
            | cons _ _ => cases ht
        | b64 _ _ => cases ht
    · cases hm : matchFillBody #[] body with
      | none => rw [hm] at ht; cases ht
      | some spec =>
        rw [hm] at ht; dsimp only at ht
        have hW : widenFillSingle unrollN [.bits 64] body
            (.jump (ts := [.bits 64]) 0 (initArg, ())) cenv = some res := by
          dsimp only [widenFillSingle]; rw [ite_eq_right hUnr, hm]
          change (match trySmallConstFill unrollN cenv 64 spec.isLt initArg spec.bound
                { base := spec.base, off? := spec.off?, shift := spec.shift,
                  fill64 := spec.fill64 } body with
            | some g => some g
            | none =>
              if zpJumps 0 (stripJnzFalse body) == 0 then
                some (mkWideWrapper spec unrollN initArg body)
              else none) = some res
          rw [ht]
        exact widenFillSingle_wp hCtxV hCtxL (resolveConstVal_correct hC)
          hwf hW hwp

private theorem zpeelGroupWrap_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : List Ty} {D : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hG : CtxTypes G vs) (hD : CtxTypes D ls) (cfg : ZeroPeelConfig) (cenv : ConstEnv)
    (hasOff : Array Bool) (hC : ConstEnvMatch vs cenv) {sig : List (List Ty)}
    (bs' : TBlocks rs sig) (k' : TFlat rs)
    (hwf : TFlat.wfCheck G D (.group bs' k') = true) {m : Mem 64}
    (hwp : wp Γ Q X (denote Val Cont (.group bs' k') vs ls) m) :
    wp Γ Q X (denote Val Cont (zpeelGroupWrap cfg cenv hasOff bs' k') vs ls) m := by
  cases bs' with
  | nil => rw [zpeelGroupWrap_nil]; exact hwp
  | @cons ts0 _ body bsNil =>
    cases bsNil with
    | nil =>
      rw [zpeelGroupWrap_cons_nil]
      by_cases hdef : isDeferredBaseOffSmallFill cfg.unrollN cenv hasOff ts0 body k' = true
      · simp only [hdef, ↓reduceIte]; exact hwp
      · simp only [hdef, Bool.false_eq_true, ↓reduceIte]
        cases hc : constUnrollSingle cfg cenv ts0 body k' with
        | some g => exact constUnrollSingle_wp (resolveConstVal_correct hC) hc hwp
        | none =>
          cases hw : widenFillSingle cfg.unrollN ts0 body k' cenv with
          | some g => exact widenFillSingle_wp hG hD (resolveConstVal_correct hC) hwf hw hwp
          | none =>
            cases he : widenFillExt cfg.unrollN ts0 body k' cenv with
            | some g => exact widenFillExt_wp hG hD (resolveConstVal_correct hC) hwf he hwp
            | none =>
              cases haff : ZeroPeelAffine.widenAffine cfg.unrollN ts0 body k' with
              | some g => exact ZeroPeelAffine.widenAffine_wp hG hD hwf haff hwp
              | none =>
                by_cases hcp : isCopyLikeSingle ts0 body k' = true
                · simp only [hcp, ↓reduceIte]; exact hwp
                · simp only [hcp, Bool.false_eq_true, ↓reduceIte]
                  cases hu : unrollCountedSingle cfg.unrollN ts0 body k' with
                  | some g => exact unrollCountedSingle_wp hG hD hwf hu hwp
                  | none =>
                    cases hsw : tryPeelSwitchPrefix cfg cenv ts0 body k' with
                    | some g =>
                      exact tryPeelSwitchPrefix_wp hG (resolveConstVal_correct hC) hwf hsw hwp
                    | none =>
                      cases hbd : unrollBoundedStep cfg cenv ts0 body k' with
                      | some g => exact unrollBoundedStep_wp hG hD hwf hbd hwp
                      | none =>
                        cases hp : peelSingle cfg ts0 body k' with
                        | some g =>
                          rw [wfCheck_group_eq, Bool.and_eq_true] at hwf
                          exact peelSingle_wp hG hD hwf.2 hp hwp
                        | none => exact hwp
    | cons _ _ => rw [zpeelGroupWrap_cons2]; exact hwp

mutual
private theorem zpeelTFAux_wp {Γ : Env} {rs : List Ty}
    (cfg : ZeroPeelConfig) : (cenv : ConstEnv) → (hasOff : Array Bool) → (tf : TFlat rs) →
    (G : List Ty) → (D : List (List Ty)) → tf.wfCheck G D = true →
    ∀ (vs : List ((t : Ty) × Val t)) (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)),
      ConstEnvMatch vs cenv →
      CtxTypes G vs → CtxTypes D ls₁ → CtxTypes D ls₂ → LabelLe ls₁ ls₂ →
      ∀ {Q : Post rs} {X : XPost} {m : Mem 64},
        wp Γ Q X (denote Val Cont tf vs ls₁) m →
        wp Γ Q X (denote Val Cont (zpeelTFAux cfg cenv hasOff tf) vs ls₂) m
  | cenv, hasOff, .let_ op k, G, D, hwf, vs, ls₁, ls₂, hC, hG, hD₁, hD₂, hLs => by
    intro hwp
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf
    rw [zpeelTFAux_let, denote_let_eq]; rw [denote_let_eq] at hwp
    cases hda : denoteArgs vs op.args with
    | none => exact absurd (by rw [hda] at hwp; exact hwp) wp_hlt_false
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_let] at hwp ⊢
      exact evalConstOp_wp hC op hda (fun r hCr hr => zpeelTFAux_wp cfg _ _ k _ D hwf.2
        (pushTup r vs) ls₁ ls₂ hCr (CtxTypes_pushTup r hG) hD₁ hD₂ hLs hr) hwp
  | _, _, .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _
  | _, _, .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _ => fun hwp => False.elim hwp
  | cenv, hasOff, .load t a k, G, D, hwf, vs, ls₁, ls₂, hC, hG, hD₁, hD₂, hLs => by
    intro hwp
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf
    rw [zpeelTFAux_load, denote_load_eq]; rw [denote_load_eq] at hwp
    cases hda : denoteArg vs a with
    | none => exact absurd (by rw [hda] at hwp; exact hwp) wp_hlt_false
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp
      have hC' : ConstEnvMatch (⟨t, v⟩ :: vs) (cenv.push none) := by
        rw [← Array.append_singleton]
        exact constEnvMatch_push hC v none fun _ _ h => by cases h
      exact ⟨v, hv, zpeelTFAux_wp cfg _ _ k (t :: G) D hwf.2 (⟨t, v⟩ :: vs)
        ls₁ ls₂ hC' (.cons hG) hD₁ hD₂ hLs hk⟩
  | cenv, hasOff, .store v a k, G, D, hwf, vs, ls₁, ls₂, hC, hG, hD₁, hD₂, hLs => by
    intro hwp
    rw [wfCheck_store_eq, Bool.and_eq_true] at hwf
    rw [zpeelTFAux_store, denote_store_eq]; rw [denote_store_eq] at hwp
    cases hdv : denoteArg vs v with
    | none => exact absurd (by rw [hdv] at hwp; exact hwp) wp_hlt_false
    | some _ =>
      cases hda : denoteArg vs a with
      | none => exact absurd (by rw [hdv, hda] at hwp; exact hwp) wp_hlt_false
      | some _ =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, zpeelTFAux_wp cfg cenv hasOff k G D hwf.2 vs ls₁ ls₂ hC hG hD₁ hD₂ hLs hwp.2⟩
  | cenv, hasOff, .call f bs args k _, G, D, hwf, vs, ls₁, ls₂, hC, hG, hD₁, hD₂, hLs => by
    intro hwp
    rw [wfCheck_call_eq, Bool.and_eq_true] at hwf
    rw [zpeelTFAux_call, denote_call_eq]; rw [denote_call_eq] at hwp
    cases hda : denoteArgs vs args with
    | none => exact absurd (by rw [hda] at hwp; exact hwp) wp_hlt_false
    | some _ =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_call_eq] at hwp ⊢
      obtain ⟨P, E, hPre, hPost, hEx⟩ := hwp
      exact ⟨P, E, hPre, fun r m' hp => zpeelTFAux_wp cfg _ _ k (pushTypes bs G) D hwf.2
        (pushTup r vs) ls₁ ls₂ (constEnvMatch_push_nones hC r)
        (CtxTypes_pushTup r hG) hD₁ hD₂ hLs (hPost r m' hp), hEx⟩
  | cenv, hasOff, .callTable tbl bs idx args k, G, D, hwf, vs, ls₁, ls₂,
      hC, hG, hD₁, hD₂, hLs => by
    intro hwp
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
    rw [zpeelTFAux_callTable, denote_callTable_eq]; rw [denote_callTable_eq] at hwp
    cases hdi : denoteArg vs idx with
    | none => exact absurd (by rw [hdi] at hwp; exact hwp) wp_hlt_false
    | some _ =>
      cases hda : denoteArgs vs args with
      | none => exact absurd (by rw [hdi, hda] at hwp; exact hwp) wp_hlt_false
      | some _ =>
        rw [hdi, hda] at hwp; dsimp only [wp] at hwp ⊢
        obtain ⟨f, hf, P, E, hPre, hPost, hEx⟩ := hwp
        exact ⟨f, hf, P, E, hPre, fun r m' hp => zpeelTFAux_wp cfg _ _ k (pushTypes bs G) D hwf.2
          (pushTup r vs) ls₁ ls₂ (constEnvMatch_push_nones hC r)
          (CtxTypes_pushTup r hG) hD₁ hD₂ hLs (hPost r m' hp), hEx⟩
  | _, _, .callInd fn _ args _, _, _, _, vs, _, _, _, _, _, _, _ => by
    intro hwp; rw [denote_callInd_eq] at hwp
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at hwp <;> exact False.elim hwp
  | cenv, hasOff, .stackalloc size align ts b k, G, D, hwf, vs, ls₁, ls₂,
      hC, hG, hD₁, hD₂, hLs => by
    rename_i Q X m
    intro hwp
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at hwf
    rw [zpeelTFAux_stackalloc, denote_stackalloc_eq]; rw [denote_stackalloc_eq] at hwp
    dsimp only [wp] at hwp ⊢
    refine ⟨hwp.1, fun p bs hal hlen m_all hsep done hd₂ => ?_⟩
    have hd₁ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wp Γ Q X (denote Val Cont k (pushTup res vs) ls₁) m') → done res m_out :=
      fun res m_out ⟨m', hm', hk⟩ =>
        hd₂ res m_out ⟨m', hm',
          zpeelTFAux_wp cfg _ _ k (pushTypes ts G) D hwf.2 (pushTup res vs) ls₁ ls₂
            (constEnvMatch_push_nones hC res) (CtxTypes_pushTup res hG) hD₁ hD₂ hLs hk⟩
    have hCb : ConstEnvMatch (⟨i64, p⟩ :: vs) (cenv.push none) := by
      rw [← Array.append_singleton]
      exact constEnvMatch_push hC (t := i64) p none fun _ _ h => by cases h
    exact zpeelTFAux_wp cfg _ _ b (i64 :: G) [ts] hwf.1 (⟨i64, p⟩ :: vs) [⟨ts, done⟩] [⟨ts, done⟩]
      hCb (.cons hG) (.cons .nil) (.cons .nil) (labelLe_refl _)
      (hwp.2 p bs hal hlen m_all hsep done hd₁)
  | cenv, hasOff, .jnz c t e, G, D, hwf, vs, ls₁, ls₂, hC, hG, hD₁, hD₂, hLs => by
    intro hwp
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
    rw [zpeelTFAux_jnz, denote_jnz_eq]; rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg vs c with
    | none => exact absurd (by rw [hdc] at hwp; exact hwp) wp_hlt_false
    | some _ =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => zpeelTFAux_wp cfg cenv hasOff t G D hwf.1.2 vs ls₁ ls₂ hC hG hD₁ hD₂ hLs
          (hwp.1 ht),
        fun hf => zpeelTFAux_wp cfg cenv hasOff e G D hwf.2 vs ls₁ ls₂ hC hG hD₁ hD₂ hLs (hwp.2 hf)⟩
  | _, _, .jump (ts := ts) j args, _, _, _, vs, ls₁, ls₂, _, _, _, _, hLs => by
    rename_i Q X m
    intro hwp
    rw [zpeelTFAux_jump]; rw [denote_jump_eq] at hwp ⊢
    cases hLk : lookupL ls₁ ts j with
    | none => exact absurd (by rw [hLk] at hwp; exact hwp) wp_hlt_false
    | some l₁ =>
      cases hda : denoteArgs vs args with
      | none => exact absurd (by rw [hLk, hda] at hwp; exact hwp) wp_hlt_false
      | some _ =>
        obtain ⟨l₂, hLk₂, hImp⟩ := labelLe_lookupL hLs hLk
        rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
        rw [hLk₂]; dsimp only; rw [wp_jump]; exact hImp _ _ hwp
  | _, _, .ret _, _, _, _, _, _, _, _, _, _, _, _ => by intro hwp; rw [zpeelTFAux_ret]; exact hwp
  | _, _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _ => by
    intro hwp; rw [zpeelTFAux_exit]; exact hwp
  | _, _, .hlt, _, _, _, _, _, _, _, _, _, _, _ => by intro hwp; rw [zpeelTFAux_hlt]; exact hwp
  | cenv, hasOff, .group (sig := sig) bs k, G, D, hwf, vs, ls₁, ls₂, hC, hG, hD₁, hD₂, hLs => by
    rename_i Q X m
    intro hwp
    rw [wfCheck_group_eq, Bool.and_eq_true] at hwf
    let bs' := zpeelBsAux cfg cenv hasOff bs; let k' := zpeelTFAux cfg cenv hasOff k
    have hwf' : TFlat.wfCheck G D (.group bs' k') = true := by
      rw [wfCheck_group_eq, Bool.and_eq_true]
      exact ⟨wfCheck_zpeelBsAux cfg cenv hasOff bs G _ hwf.1,
        wfCheck_zpeelTFAux cfg cenv hasOff k G _ hwf.2⟩
    let bodies₁ : Tup Cont sig → Blocks Val Cont rs sig :=
      fun Js => denoteB Val Cont bs vs (pushTup Js ls₁)
    let k₁ : Tup Cont sig → Expr Val Cont rs := fun Js => denote Val Cont k vs (pushTup Js ls₁)
    let bodies₂ : Tup Cont sig → Blocks Val Cont rs sig :=
      fun Js => denoteB Val Cont bs' vs (pushTup Js ls₂)
    let k₂ : Tup Cont sig → Expr Val Cont rs := fun Js => denote Val Cont k' vs (pushTup Js ls₂)
    have hDiag := ctx_diagV_of_vs (vs := vs)
    have hMono1 := ctx_monoD_of_ls (ls := ls₁); have hMono2 := ctx_monoD_of_ls (ls := ls₂)
    have hRelV := ctxRel_refl_vs (vs := vs)
    have hRelL1 := ctxRel_refl_ls (ls := ls₁); have hRelL2 := ctxRel_refl_ls (ls := ls₂)
    have hwfB2 : ∀ Js₁ Js₂ : Tup Cont sig, WfB _
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls₂) (bodies₂ Js₁) (bodies₂ Js₂) :=
      fun Js₁ Js₂ => denoteB_wf bs' hRelV (ctxRel_pushTup Js₁ Js₂ hRelL2)
    rw [denote_group_eq] at hwp
    change wp Γ Q X (.group bodies₁ k₁) m at hwp
    rw [wp_group_iff hDiag hMono1
      (fun Js₁ Js₂ => denoteB_wf bs hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1))
      (fun Js₁ Js₂ => denote_wf k hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1))] at hwp
    let Js₁ := lfp Γ Q X bodies₁; let Js₂ := lfp Γ Q X bodies₂
    have hCl₁ : Closed Γ Q X (bodies₁ Js₂) Js₂ := by
      rw [closed_iff]; intro ts i xs m' hbi
      exact (closed_iff Γ Q X (bodies₂ Js₂) Js₂).mp (lfp_closed hDiag hMono2 hwfB2) i xs m'
        (zpeelBsAux_wp cfg cenv hasOff bs G (pushTypes sig D) hwf.1 vs
          (pushTup Js₂ ls₁) (pushTup Js₂ ls₂) hC
          hG (CtxTypes_pushTup Js₂ hD₁) (CtxTypes_pushTup Js₂ hD₂) (labelLe_pushTup Js₂ hLs)
          i xs m' hbi)
    have hwpK2 : wp Γ Q X (k₂ Js₂) m := zpeelTFAux_wp cfg cenv hasOff k G (pushTypes sig D) hwf.2 vs
      (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) hC hG (CtxTypes_pushTup Js₁ hD₁)
      (CtxTypes_pushTup Js₂ hD₂)
      (labelLe_pushTup2 (fun i xs m' h => lfp_le hCl₁ i xs m' h) hLs) hwp
    rw [zpeelTFAux_group]
    exact zpeelGroupWrap_wp hG hD₂ cfg cenv hasOff hC bs' k' hwf' (by
      rw [denote_group_eq]; change wp Γ Q X (.group bodies₂ k₂) m
      rw [wp_group_iff hDiag hMono2 hwfB2
        (fun Js₁ Js₂ => denote_wf k' hRelV (ctxRel_pushTup Js₁ Js₂ hRelL2))]; exact hwpK2)

private theorem zpeelBsAux_wp {Γ : Env} {rs : List Ty}
    (cfg : ZeroPeelConfig) : {sig : List (List Ty)} → (cenv : ConstEnv) → (hasOff : Array Bool) →
    (bs : TBlocks rs sig) → (G : List Ty) → (D : List (List Ty)) → bs.wfCheck G D = true →
    ∀ (vs : List ((t : Ty) × Val t)) (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)),
      ConstEnvMatch vs cenv →
      CtxTypes G vs → CtxTypes D ls₁ → CtxTypes D ls₂ → LabelLe ls₁ ls₂ →
      ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64)
        {Q : Post rs} {X : XPost},
        wp Γ Q X ((denoteB Val Cont bs vs ls₁).get i xs) m →
        wp Γ Q X ((denoteB Val Cont (zpeelBsAux cfg cenv hasOff bs) vs ls₂).get i xs) m
  | _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, i, _, _ => nomatch i
  | ts :: _, cenv, hasOff, .cons b bs, G, D, hwf, vs, ls₁, ls₂, hC, hG, hD₁, hD₂, hLs,
      _, .here, xs, m => by
    intro hwp
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at hwf
    rw [zpeelBsAux_cons, denoteB_cons_eq]; rw [denoteB_cons_eq] at hwp
    exact zpeelTFAux_wp cfg _ _ b (pushTypes ts G) D hwf.1 (pushTup xs vs) ls₁ ls₂
      (constEnvMatch_push_nones hC xs) (CtxTypes_pushTup xs hG) hD₁ hD₂ hLs hwp
  | _ :: _, cenv, hasOff, .cons b bs, G, D, hwf, vs, ls₁, ls₂, hC, hG, hD₁, hD₂, hLs,
      _, .there i, xs, m => by
    intro hwp
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at hwf
    rw [zpeelBsAux_cons, denoteB_cons_eq]; rw [denoteB_cons_eq] at hwp
    exact zpeelBsAux_wp cfg cenv hasOff bs G D hwf.2 vs ls₁ ls₂ hC hG hD₁ hD₂ hLs i xs m hwp
end

private theorem zpeelTF_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (cfg : ZeroPeelConfig) (tf : TFlat rs) (G : List Ty) (D : List (List Ty))
    (hwf : tf.wfCheck G D = true)
    (vs : List ((t : Ty) × Val t)) (ls₁ ls₂ : List ((ts : List Ty) × Cont ts))
    (hG : CtxTypes G vs) (hD₁ : CtxTypes D ls₁) (hD₂ : CtxTypes D ls₂) (hLs : LabelLe ls₁ ls₂)
    {m : Mem 64} (hwp : wp Γ Q X (denote Val Cont tf vs ls₁) m) :
    wp Γ Q X (denote Val Cont (zpeelTF cfg tf) vs ls₂) m :=
  zpeelTFAux_wp cfg #[] #[] tf G D hwf vs ls₁ ls₂ constEnvMatch_empty hG hD₁ hD₂ hLs hwp

/-! ## Section 5B: Syntactic `CallsOk` Preservation & Module Safety -/

section
open PassFlatKit (callsOkTF callsOkBs)

private theorem mkStoreChainGoRest_callsOk {allowed : List SigEntry}
    {exits : List Sym} {rs : List Ty} (fill64 : BitVec 64) (stepK : Nat) :
    ∀ (m remStores curIDepth : Nat),
      callsOkTF allowed exits (mkStoreChainGoRest (rs := rs) fill64 stepK m remStores curIDepth)
  | _, 0, _ => trivial
  | m, r + 1, curIDepth =>
    mkStoreChainGoRest_callsOk fill64 stepK (m + 1) r (curIDepth + 1)

private theorem mkStoreChain_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (fill64 : BitVec 64) (stepK : Nat) :
    ∀ (unrollN iDepth : Nat),
      callsOkTF allowed exits (mkStoreChain (rs := rs) fill64 stepK unrollN iDepth)
  | 0, _ | 1, _ => trivial
  | n + 2, iDepth => mkStoreChainGoRest_callsOk fill64 stepK 1 (n + 1) iDepth

private theorem mkWideWrapper_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (spec : FillSpec) (unrollN : Nat) (initArg : Arg K i64)
    {body : TFlat rs} (hb : callsOkTF allowed exits body) :
    callsOkTF allowed exits (mkWideWrapper (rs := rs) spec unrollN initArg body) := by
  let spec4 : FillSpec :=
    { spec with bound := tArgShift 4 spec.bound
                base := tArgShift 4 spec.base
                off? := spec.off?.map (tArgShift 4) }
  have hWithShift : ∀ d idx, callsOkTF allowed exits
      (if spec4.shift == 0 then
        TFlat.let_ (op2 (OpCode.add i64) (tArgShift d spec4.base) idx)
          (mkStoreChain (rs := rs) spec4.fill64 (unrollN * (8 >>> spec4.shift)) unrollN d)
      else
        TFlat.let_ (op2 (OpCode.shl i64) idx (Arg.imm (BitVec.ofNat 64 spec4.shift)))
          (TFlat.let_ (op2 (OpCode.add i64) (tArgShift (d + 1) spec4.base) (.var 0))
            (mkStoreChain (rs := rs) spec4.fill64
              (unrollN * (8 >>> spec4.shift)) unrollN (d + 1)))) := by
    intro d _
    by_cases hs : (spec4.shift == 0) = true
    · rw [ite_eq_left hs]; exact mkStoreChain_callsOk _ _ _ _
    · rw [ite_eq_right hs]; exact mkStoreChain_callsOk _ _ _ _
  dsimp only [mkWideWrapper]
  refine callsOk_mkDoWhileTail 64 spec.isLt spec.bound hb ?_
  dsimp only [mkWideBody]
  simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
    PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump, and_true]
  cases spec.off? with
  | none => exact hWithShift 2 (.var 1)
  | some _ =>
    dsimp only [Option.map]; simp only [PassFlatKit.callsOkTF_let]
    exact hWithShift 3 (.var 0)

private theorem zpeelGroupWrap_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (cfg : ZeroPeelConfig) (cenv : ConstEnv) (hasOff : Array Bool)
    {sig : List (List Ty)} (bs' : TBlocks rs sig) (k' : TFlat rs)
    (hbs : callsOkBs allowed exits bs') (hk : callsOkTF allowed exits k') :
    callsOkTF allowed exits (zpeelGroupWrap cfg cenv hasOff bs' k') := by
  cases bs' with
  | nil => rw [zpeelGroupWrap_nil]; simp [hbs, hk]
  | @cons ts0 _ body bsNil =>
    cases bsNil with
    | nil =>
      rw [zpeelGroupWrap_cons_nil]
      by_cases hdef : isDeferredBaseOffSmallFill cfg.unrollN cenv hasOff ts0 body k' = true
      · simp only [hdef, ↓reduceIte, PassFlatKit.callsOkTF_group, hbs, hk, and_self]
      · simp only [hdef, Bool.false_eq_true, ↓reduceIte]
        cases hc : constUnrollSingle cfg cenv ts0 body k' with
        | some g =>
          simp only [PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil] at hbs
          exact constUnrollSingle_callsOk hbs.1 hc
        | none =>
          cases hw : widenFillSingle cfg.unrollN ts0 body k' cenv with
          | some g =>
            obtain ⟨_, _, rfl, initArg, spec, _, _, hSub⟩ := widenFillSingle_eq_some hw
            simp only [PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil] at hbs
            rcases hSub with hts | ⟨_, rfl⟩
            · exact callsOk_trySmallConstFill hbs.1 hts
            · exact mkWideWrapper_callsOk spec cfg.unrollN initArg hbs.1
          | none =>
            cases he : widenFillExt cfg.unrollN ts0 body k' cenv with
            | some g =>
              simp only [PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil] at hbs
              exact widenFillExt_callsOk hbs.1 he
            | none =>
              cases haff : ZeroPeelAffine.widenAffine cfg.unrollN ts0 body k' with
              | some g =>
                simp only [PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil] at hbs
                exact ZeroPeelAffine.widenAffine_callsOk hbs.1 haff
              | none =>
                by_cases hcp : isCopyLikeSingle ts0 body k' = true
                · simp only [hcp, ↓reduceIte, PassFlatKit.callsOkTF_group, hbs, hk, and_self]
                · simp only [hcp, Bool.false_eq_true, ↓reduceIte]
                  cases hu : unrollCountedSingle cfg.unrollN ts0 body k' with
                  | some g =>
                    simp only [PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil] at hbs
                    exact unrollCountedSingle_callsOk hbs.1 hu
                  | none =>
                    cases hsw : tryPeelSwitchPrefix cfg cenv ts0 body k' with
                    | some g =>
                      simp only [PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil] at hbs
                      exact tryPeelSwitchPrefix_callsOk hbs.1 hsw
                    | none =>
                      cases hbd : unrollBoundedStep cfg cenv ts0 body k' with
                      | some g =>
                        simp only [PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil] at hbs
                        exact unrollBoundedStep_callsOk hbs.1 hbd
                      | none =>
                        cases hp : peelSingle cfg ts0 body k' with
                        | some g =>
                          dsimp only [peelSingle] at hp; split at hp
                          · simp only [Option.some.injEq] at hp; subst hp
                            simp only [PassFlatKit.callsOkBs_cons] at hbs
                            simp [hbs, inlineJump0_callsOk body ts0 hbs.1 0 k' hk]
                          · cases hp
                        | none => simp [hbs, hk]
    | cons _ _ => rw [zpeelGroupWrap_cons2]; simp [hbs, hk]

mutual
private theorem zpeelTFAux_callsOk {allowed : List SigEntry} {exits : List Sym}
    (cfg : ZeroPeelConfig) {rs : List Ty} : (cenv : ConstEnv) → (hasOff : Array Bool) →
    (tf : TFlat rs) → callsOkTF allowed exits tf →
    callsOkTF allowed exits (zpeelTFAux cfg cenv hasOff tf)
  | _, _, .let_ _ k, h => by
    rw [zpeelTFAux_let]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact zpeelTFAux_callsOk cfg _ _ k h
  | _, _, .roAddr _ k, h => by
    rw [zpeelTFAux_roAddr]; simp only [PassFlatKit.callsOkTF_roAddr] at h ⊢
    exact zpeelTFAux_callsOk cfg _ _ k h
  | _, _, .fnAddr _ k, h => by
    rw [zpeelTFAux_fnAddr]; simp only [PassFlatKit.callsOkTF_fnAddr] at h ⊢
    exact zpeelTFAux_callsOk cfg _ _ k h
  | _, _, .load _ _ k, h => by
    rw [zpeelTFAux_load]; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact zpeelTFAux_callsOk cfg _ _ k h
  | cenv, hasOff, .store _ _ k, h => by
    rw [zpeelTFAux_store]; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact zpeelTFAux_callsOk cfg cenv hasOff k h
  | _, _, .call _ _ _ k _, h => by
    rw [zpeelTFAux_call]; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, zpeelTFAux_callsOk cfg _ _ k h.2⟩
  | _, _, .callTable _ _ _ _ k, h => by
    rw [zpeelTFAux_callTable]; simp only [PassFlatKit.callsOkTF_callTable] at h ⊢
    exact ⟨h.1, zpeelTFAux_callsOk cfg _ _ k h.2⟩
  | _, _, .callInd _ _ _ k, h => by
    rw [zpeelTFAux_callInd]; simp only [PassFlatKit.callsOkTF_callInd] at h ⊢
    exact zpeelTFAux_callsOk cfg _ _ k h
  | cenv, hasOff, .stackalloc _ _ _ b k, h => by
    rw [zpeelTFAux_stackalloc]; simp only [PassFlatKit.callsOkTF_stackalloc] at h ⊢
    exact ⟨zpeelTFAux_callsOk cfg _ _ b h.1, zpeelTFAux_callsOk cfg _ _ k h.2⟩
  | cenv, hasOff, .jnz _ t e, h => by
    rw [zpeelTFAux_jnz]; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨zpeelTFAux_callsOk cfg cenv hasOff t h.1, zpeelTFAux_callsOk cfg cenv hasOff e h.2⟩
  | _, _, .jump _ _, _ => by rw [zpeelTFAux_jump]; simp
  | _, _, .ret _, _ => by rw [zpeelTFAux_ret]; simp
  | _, _, .hlt, _ => by rw [zpeelTFAux_hlt]; simp
  | _, _, .exit _ _, h => by rw [zpeelTFAux_exit]; exact h
  | cenv, hasOff, .group bs k, h => by
    rw [zpeelTFAux_group]; simp only [PassFlatKit.callsOkTF_group] at h
    exact zpeelGroupWrap_callsOk cfg cenv hasOff (zpeelBsAux cfg cenv hasOff bs)
      (zpeelTFAux cfg cenv hasOff k)
      (zpeelBsAux_callsOk cfg cenv hasOff bs h.1) (zpeelTFAux_callsOk cfg cenv hasOff k h.2)

private theorem zpeelBsAux_callsOk {allowed : List SigEntry} {exits : List Sym}
    (cfg : ZeroPeelConfig) {rs : List Ty} :
    {sig : List (List Ty)} → (cenv : ConstEnv) → (hasOff : Array Bool) → (bs : TBlocks rs sig) →
    callsOkBs allowed exits bs → callsOkBs allowed exits (zpeelBsAux cfg cenv hasOff bs)
  | _, _, _, .nil, _ => by rw [zpeelBsAux_nil]; simp
  | _ :: _, cenv, hasOff, .cons b bs, h => by
    rw [zpeelBsAux_cons]; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨zpeelTFAux_callsOk cfg _ _ b h.1, zpeelBsAux_callsOk cfg cenv hasOff bs h.2⟩
end

private theorem zpeelTF_callsOk {allowed : List SigEntry} {exits : List Sym}
    (cfg : ZeroPeelConfig) {rs : List Ty}
    (tf : TFlat rs) (h : callsOkTF allowed exits tf) :
    callsOkTF allowed exits (zpeelTF cfg tf) :=
  zpeelTFAux_callsOk cfg #[] #[] tf h

end

end ZeroPeel

/-- Syntactic well-scopedness preservation for `TFlat.zeroPeelWith`. -/
public theorem TFlat.wfCheck_zeroPeelWith (cfg : ZeroPeelConfig := {}) {rs : List Ty}
    {G : List Ty} {D : List (List Ty)} {tf : TFlat rs}
    (h : tf.wfCheck G D = true) : (tf.zeroPeelWith cfg).wfCheck G D = true := by
  dsimp only [TFlat.zeroPeelWith]
  split
  · exact ZeroPeel.wfCheck_zpeelTF (ZeroPeel.effConfig cfg tf) tf G D h
  · exact h

/-- Relational PHOAS well-formedness preservation for `Func.zeroPeelWith`. -/
public theorem Func.zeroPeelWith_wf (cfg : ZeroPeelConfig := {}) {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) : (f.zeroPeelWith cfg).Wf := by
  dsimp only [Func.zeroPeelWith]
  split
  · exact Func.wf_of_denote
      (ZeroPeel.zpeelTF (ZeroPeel.effConfig cfg (reifyFunc f)) (reifyFunc f)) rfl
  · exact hf

/-- Weakest-precondition semantic refinement for `Func.zeroPeelWith`. -/
public theorem Func.zeroPeelWith_spec (cfg : ZeroPeelConfig := {}) {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (f.zeroPeelWith cfg) xs m Q X := by
  dsimp only [Func.zeroPeelWith]
  split
  · rename_i hcond
    rw [Bool.and_eq_true] at hcond
    have hRen := Func.renorm_spec hf h
    exact ZeroPeel.zpeelTF_wp (ZeroPeel.effConfig cfg (reifyFunc f)) (reifyFunc f)
      (pushTypes as []) [] hcond.1 (pushTup xs []) [] []
      (ZeroPeel.CtxTypes_pushTup xs .nil) .nil .nil trivial hRen
  · exact h

/-- Call-closure preservation for `Func.zeroPeelWith`. -/
public theorem Func.zeroPeelWith_callsOk (cfg : ZeroPeelConfig := {})
    {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((f.zeroPeelWith cfg) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  dsimp only [Func.zeroPeelWith]
  split
  · have hSyn := (PassFlatKit.callsOkTF_reify_iff (allowed := allowed) (exits := exits) hf).2 hc
    exact PassFlatKit.callsOkTF_denote
      (ZeroPeel.zpeelTF (ZeroPeel.effConfig cfg (reifyFunc f)) (reifyFunc f))
      (ZeroPeel.zpeelTF_callsOk (ZeroPeel.effConfig cfg (reifyFunc f)) (reifyFunc f) hSyn) _ _
  · exact hc

/-- Closed-function relational well-formedness preservation for `Func.zeroPeel`. -/
public theorem Func.zeroPeel_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : ZeroPeelConfig := {}) : (f.zeroPeel cfg).Wf :=
  Func.zeroPeelWith_wf cfg hf

/-- Closed-function WP semantic refinement for `Func.zeroPeel`. -/
public theorem Func.zeroPeel_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : ZeroPeelConfig := {}) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (f.zeroPeel cfg) xs m Q X :=
  Func.zeroPeelWith_spec cfg hf h

/-- Closed-function call-closure preservation for `Func.zeroPeel`. -/
public theorem Func.zeroPeel_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits)
    (cfg : ZeroPeelConfig := {}) :
    ((f.zeroPeel cfg) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits :=
  Func.zeroPeelWith_callsOk cfg hf hc

/-- Named-function well-formedness preservation for `Fn.zeroPeel`. -/
public theorem Fn.zeroPeel_wf {fn : Fn} (hfn : fn.Wf) (cfg : ZeroPeelConfig := {}) :
    (fn.zeroPeel cfg).Wf := Func.zeroPeel_wf hfn cfg

/-- Named-function WP semantic refinement for `Fn.zeroPeel`. -/
public theorem Fn.zeroPeel_spec (fn : Fn) (hfn : fn.Wf) (cfg : ZeroPeelConfig := {})
    {Γ : Env} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) :
    Func.spec Γ (fn.zeroPeel cfg).body xs m Q X := Func.zeroPeel_spec hfn cfg h

/-- Named-function call-closure preservation for `Fn.zeroPeel`. -/
public theorem Fn.zeroPeel_callsOk {allowed : List SigEntry} {exits : List Sym}
    {fn : Fn} (hfn : fn.Wf) (hc : fn.callsOk allowed exits) (cfg : ZeroPeelConfig := {}) :
    (fn.zeroPeel cfg).callsOk allowed exits := Func.zeroPeel_callsOk hfn hc cfg

/-- Whole-module soundness preservation under `Fn.zeroPeel`. -/
public theorem Module.zeroPeel_ok {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    (cfg : ZeroPeelConfig := {}) :
    ModuleOk Γ { M with fns := M.fns.map (Fn.zeroPeel · cfg) } := by
  refine ⟨?_, ?_⟩
  · have hNames : (M.fns.map (Fn.zeroPeel · cfg)).map Fn.name = M.fns.map Fn.name := by
      rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
    dsimp only [Module.namesNodup, Module.names] at *; rw [hNames]; exact hM.nodup
  · intro pre fn' post hsplit; dsimp only at hsplit
    obtain ⟨pre₀, l₂, hMsplit, rfl, hl₂⟩ :=
      PassFlatKit.map_eq_append_split (Fn.zeroPeel · cfg) hsplit
    cases l₂ with
    | nil => cases hl₂
    | cons fn post₀ =>
      simp only [List.map_cons, List.cons.injEq] at hl₂; obtain ⟨rfl, rfl⟩ := hl₂
      obtain ⟨hWf, hCalls, hSpec⟩ := hM.fnsOk pre₀ fn post₀ hMsplit
      have hSigPre : (pre₀.map (Fn.zeroPeel · cfg)).map Fn.sig = pre₀.map Fn.sig := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
      exact ⟨Fn.zeroPeel_wf hWf cfg, hSigPre ▸ Fn.zeroPeel_callsOk hWf hCalls cfg,
        fun xs m Q X hPre => Fn.zeroPeel_spec fn hWf cfg (hSpec xs m Q X hPre)⟩

end LeanQbe.T
