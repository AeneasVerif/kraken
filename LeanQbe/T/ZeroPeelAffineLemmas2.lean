module

public import LeanQbe.T.ZeroPeelAffine
public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GroupLfpLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
public import LeanQbe.T.ZeroPeelAffineLemmas1
public import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.ZeroPeelLemmas2
public import LeanQbe.T.ZeroPeelLemmas3
public import Kraken.Mem
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness Helpers for `LeanQbe.T.ZeroPeelAffine` (Part 2: `SymAff` Semantics & Scalar Mem)
-/

set_option autoImplicit false

namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeelAffine
open PassFlatKit (pushTup_singleton)

/-! ## Section 2: `SymAff` Relational Semantics & `matchAffineBody_spec` -/

@[expose] public def varBiasVal (vsOuter : List ((t : Ty) × Val t)) :
    Option Nat → Option (BitVec 32)
  | none => some 0#32
  | some idx0 => (denoteArg vsOuter (.var idx0 : Arg K i32)).map Arg.val

private theorem varBiasVal_exists_of_wf {GOuter : List Ty} {vsOuter : List ((t : Ty) × Val t)}
    (hCtx : CtxTypes GOuter vsOuter) {v? : Option Nat}
    (hwf : v?.all (fun idx0 => checkArg GOuter i32 (.var idx0)) = true) :
    ∃ vb : BitVec 32, varBiasVal vsOuter v? = some vb := by
  cases v? with
  | none => exact ⟨0#32, rfl⟩
  | some idx0 =>
    rw [Option.all_some] at hwf
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtx hwf)
    exact ⟨a.val, by dsimp only [varBiasVal]; rw [ha]; rfl⟩

@[expose] public def SymAffRel (vsOuter : List ((t : Ty) × Val t)) (is32 : Bool)
    (iVal : Val (affIvTy is32)) : SymAff → (t : Ty) → Val t → Prop
  | .loopI, t, v => (⟨t, v⟩ : (u : Ty) × Val u) = ZeroPeel.loopVal is32 iVal
  | .loopZext64, t, v =>
    is32 = true ∧ (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i64, ZeroPeel.loopVal64 is32 iVal⟩
  | .aff32 k varIdx0? c, t, v =>
    ∃ vb : BitVec 32, varBiasVal vsOuter varIdx0? = some vb ∧
      (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i32, k * ZeroPeel.loopVal32 is32 iVal + vb + c⟩
  | .outer64 idx0, t, v =>
    ∃ a : Arg Val i64, denoteArg vsOuter (.var idx0) = some a ∧
      (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i64, a.val⟩
  | .outer32 idx0, t, v =>
    ∃ a : Arg Val i32, denoteArg vsOuter (.var idx0) = some a ∧
      (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i32, a.val⟩
  | .const64 c, t, v => (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i64, c⟩
  | .const32 c, t, v => (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i32, c⟩
  | .add64 a b, t, v =>
    ∃ va vb : BitVec 64, SymAffRel vsOuter is32 iVal a i64 va ∧
      SymAffRel vsOuter is32 iVal b i64 vb ∧
      (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i64, va + vb⟩
  | .shlConst64 a s, t, v =>
    ∃ va : BitVec 64, SymAffRel vsOuter is32 iVal a i64 va ∧
      (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i64, va <<< s⟩
  | .cmpU64 isLt bnd, t, v =>
    is32 = false ∧ ∃ bndA : Arg Val i64, denoteArg vsOuter bnd = some bndA ∧
      (⟨t, v⟩ : (u : Ty) × Val u) =
        ⟨.bool, if isLt then CmpOp.ult.evalBits (ZeroPeel.loopVal64 is32 iVal) bndA.val
                else CmpOp.ule.evalBits (ZeroPeel.loopVal64 is32 iVal) bndA.val⟩
  | .cmpU32 isLt bnd, t, v =>
    is32 = true ∧ ∃ bndA : Arg Val i32, denoteArg vsOuter bnd = some bndA ∧
      (⟨t, v⟩ : (u : Ty) × Val u) =
        ⟨.bool, if isLt then CmpOp.ult.evalBits (ZeroPeel.loopVal32 is32 iVal) bndA.val
                else CmpOp.ule.evalBits (ZeroPeel.loopVal32 is32 iVal) bndA.val⟩
  | .other, _, _ => True

@[expose] public def SymAffEnvMatch (vsOuter : List ((t : Ty) × Val t)) (is32 : Bool)
    (iVal : Val (affIvTy is32)) (vsLocal : List ((t : Ty) × Val t))
    (env : Array SymAff) : Prop :=
  env.size = vsLocal.length ∧
    ∀ (idx : Nat) (h : idx < vsLocal.length),
      SymAffRel vsOuter is32 iVal (env[env.size - 1 - idx]!) vsLocal[idx].1 vsLocal[idx].2

public theorem symAffEnvMatch_empty {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} : SymAffEnvMatch vsOuter is32 iVal [] #[] :=
  ⟨rfl, fun _ h => nomatch h⟩

private theorem symAffEnvMatch_push1 {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {vsLocal : List ((t : Ty) × Val t)}
    {env : Array SymAff} (hm : SymAffEnvMatch vsOuter is32 iVal vsLocal env)
    {t : Ty} {v : Val t} {s : SymAff} (hrel : SymAffRel vsOuter is32 iVal s t v) :
    SymAffEnvMatch vsOuter is32 iVal (⟨t, v⟩ :: vsLocal) (env ++ #[s]) := by
  refine ⟨by rw [Array.size_append, hm.1]; rfl, fun idx hidx => ?_⟩
  cases idx with
  | zero =>
    rw [Array.size_append, show #[s].size = 1 by rfl, Nat.sub_zero,
      Nat.add_sub_cancel, ZeroPeel.array_getElem!_push_last]
    exact hrel
  | succ k =>
    have hlen := hm.1
    have hk : k < vsLocal.length := by rw [List.length_cons] at hidx; omega
    rw [Array.size_append, show #[s].size = 1 by rfl,
      show env.size + 1 - 1 - (k + 1) = env.size - 1 - k by omega,
      ZeroPeel.array_getElem!_append_left env #[s] _ (by omega)]
    exact hm.2 k hk

private theorem symAffEnvMatch_push_other {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {vsLocal : List ((t : Ty) × Val t)}
    {env : Array SymAff} (hm : SymAffEnvMatch vsOuter is32 iVal vsLocal env) :
    {ts : List Ty} → (res : Tup Val ts) → (sy : List SymAff) →
    sy.length = ts.length → (∀ s ∈ sy, s = .other) →
    SymAffEnvMatch vsOuter is32 iVal (pushTup res vsLocal) (env ++ sy.toArray)
  | [], (), [], _, _ => by
    dsimp only [pushTup]
    have hEmpty : [].toArray = (#[] : Array SymAff) := rfl
    rw [hEmpty, Array.append_empty]; exact hm
  | _ :: _, (v, res), s :: sy, hlen, hs => by
    dsimp only [pushTup]
    have h1 := symAffEnvMatch_push1 hm
      (show SymAffRel vsOuter is32 iVal s _ v from (hs s List.mem_cons_self) ▸ trivial)
    rw [List.toArray_cons, ← Array.append_assoc]
    exact symAffEnvMatch_push_other h1 res sy (Nat.succ.inj hlen)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))

private theorem argToSymAff_imm_other (is32 : Bool) (env : Array SymAff) {w : Nat}
    (h64 : w ≠ 64) (h32 : w ≠ 32) (c : BitVec w) :
    argToSymAff is32 env (.imm (t := .bits w) c) = .other := by
  dsimp only [argToSymAff]; split <;> simp_all [Ty.bits.injEq]

private theorem argToSymAff_correct {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {vsLocal : List ((t : Ty) × Val t)}
    {env : Array SymAff} (hm : SymAffEnvMatch vsOuter is32 iVal vsLocal env)
    {t : Ty} (a : Arg K t) {vA : Arg Val t}
    (hd : denoteArg (vsLocal ++ ⟨affIvTy is32, iVal⟩ :: vsOuter) a = some vA) :
    SymAffRel vsOuter is32 iVal (argToSymAff is32 env a) t vA.val := by
  cases a with
  | imm c =>
    dsimp only [denoteArg] at hd; cases hd
    cases t with
    | bool | float _ | pair _ _ => dsimp only [argToSymAff]; exact trivial
    | bits w =>
      by_cases h64 : w = 64
      · subst h64; rfl
      · by_cases h32 : w = 32
        · subst h32; rfl
        · rw [argToSymAff_imm_other is32 env h64 h32 c]; exact trivial
  | var idx =>
    rw [argToSymAff_var]; dsimp only [denoteArg, lookupV] at hd
    rw [listGet?_eq_getElem?] at hd
    have hlen := hm.1; dsimp only [K] at idx hlen
    by_cases hlt : idx < env.size
    · have hltV : idx < vsLocal.length := by omega
      rw [ite_eq_left (by simp [hlt])]
      rw [List.getElem?_append_left hltV, List.getElem?_eq_getElem hltV] at hd
      dsimp only at hd
      cases hC : castTy vsLocal[idx].1 t vsLocal[idx].2 with
      | none => rw [hC] at hd; cases hd
      | some v =>
        rw [hC] at hd; cases hd
        have hElem := ZeroPeel.castTy_some_eq hC
        have hRel := hm.2 idx hltV
        have h1 : (⟨vsLocal[idx].1, vsLocal[idx].2⟩ : (u : Ty) × Val u) = ⟨t, v⟩ := hElem
        cases h1; exact hRel
    · rw [ite_eq_right (by simp [hlt])]
      have hgeV : vsLocal.length ≤ idx := by omega
      rw [List.getElem?_append_right hgeV] at hd
      by_cases heq : idx = env.size
      · subst heq; rw [ite_eq_left (beq_self_eq_true _)]
        have hSub : env.size - vsLocal.length = 0 := by omega
        rw [hSub, List.getElem?_cons_zero] at hd; dsimp only at hd
        cases hC : castTy (affIvTy is32) t iVal with
        | none => rw [hC] at hd; cases hd
        | some v =>
          rw [hC] at hd; cases hd
          have hElem := ZeroPeel.castTy_some_eq hC
          cases is32 with
          | true =>
            by_cases ht32 : t = i32
            · subst ht32; rw [ite_eq_left (by decide)]; exact hElem.symm
            · rw [ite_eq_right (by simp [ht32])]; exact trivial
          | false =>
            by_cases ht64 : t = i64
            · subst ht64; rw [ite_eq_left (by decide)]; exact hElem.symm
            · rw [ite_eq_right (by simp [ht64])]; exact trivial
      · rw [ite_eq_right (by simp [heq])]
        have hSub : idx - vsLocal.length = (idx - (env.size + 1)) + 1 := by omega
        rw [hSub, List.getElem?_cons_succ] at hd
        by_cases ht64 : t = i64
        · subst ht64; rw [ite_eq_left (by decide)]
          cases hGet : vsOuter[idx - (env.size + 1)]? with
          | none => rw [hGet] at hd; cases hd
          | some tv =>
            rw [hGet] at hd; dsimp only at hd
            cases hC : castTy tv.1 i64 tv.2 with
            | none => rw [hC] at hd; cases hd
            | some v =>
              rw [hC] at hd; cases hd
              refine ⟨.var v, ?_, rfl⟩
              dsimp only [denoteArg, lookupV]; rw [listGet?_eq_getElem?, hGet]; dsimp only; rw [hC]
        · rw [ite_eq_right (by simp [ht64])]
          by_cases ht32 : t = i32
          · subst ht32; rw [ite_eq_left (by decide)]
            cases hGet : vsOuter[idx - (env.size + 1)]? with
            | none => rw [hGet] at hd; cases hd
            | some tv =>
              rw [hGet] at hd; dsimp only at hd
              cases hC : castTy tv.1 i32 tv.2 with
              | none => rw [hC] at hd; cases hd
              | some v =>
                rw [hC] at hd; cases hd
                refine ⟨.var v, ?_, rfl⟩
                dsimp only [denoteArg, lookupV]
                rw [listGet?_eq_getElem?, hGet]; dsimp only; rw [hC]
          · rw [ite_eq_right (by simp [ht32])]; exact trivial

private theorem asAff32_correct {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {s : SymAff} {v : BitVec 32}
    {k : BitVec 32} {v? : Option Nat} {c : BitVec 32}
    (hrel : SymAffRel vsOuter is32 iVal s i32 v) (hm : asAff32 is32 s = some (k, v?, c)) :
    ∃ vb : BitVec 32, varBiasVal vsOuter v? = some vb ∧
      v = k * ZeroPeel.loopVal32 is32 iVal + vb + c := by
  cases s with
  | loopI =>
    dsimp only [asAff32] at hm
    cases is32 with
    | false => simp at hm
    | true =>
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩
      refine ⟨0#32, rfl, ?_⟩
      have hEq := ZeroPeel.sigma_val_eq hrel
      dsimp only [ZeroPeel.loopVal, ZeroPeel.loopVal32] at hEq ⊢
      rw [hEq, BitVec.one_mul, BitVec.add_zero, BitVec.add_zero]
  | aff32 k' v'? c' =>
    dsimp only [asAff32] at hm; cases hm
    rcases hrel with ⟨vb, hvb, hEq⟩
    exact ⟨vb, hvb, ZeroPeel.sigma_val_eq hEq⟩
  | outer32 idx0 =>
    dsimp only [asAff32] at hm; cases hm
    rcases hrel with ⟨a, ha, hEq⟩
    refine ⟨a.val, by dsimp only [varBiasVal]; rw [ha]; rfl, ?_⟩
    rw [ZeroPeel.sigma_val_eq hEq, BitVec.zero_mul, BitVec.zero_add, BitVec.add_zero]
  | const32 c' =>
    dsimp only [asAff32] at hm; cases hm
    refine ⟨0#32, rfl, ?_⟩
    rw [ZeroPeel.sigma_val_eq hrel, BitVec.zero_mul, BitVec.zero_add, BitVec.zero_add]
  | _ => dsimp only [asAff32] at hm; cases hm

private theorem bv32_sum4_reassoc (a b c d : BitVec 32) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [BitVec.add_assoc a b (c + d), ← BitVec.add_assoc b c d, BitVec.add_comm b c,
    BitVec.add_assoc c b d, ← BitVec.add_assoc a c (b + d)]

private theorem bv32_aff_add_l (k1 k2 c1 c2 x vb : BitVec 32) :
    (k1 * x + c1) + (k2 * x + vb + c2) = (k1 + k2) * x + vb + (c1 + c2) := by
  rw [BitVec.add_assoc (k2 * x) vb c2, bv32_sum4_reassoc, ← BitVec.add_assoc c1 vb c2,
    BitVec.add_comm c1 vb, BitVec.add_assoc vb c1 c2, ← BitVec.add_assoc, ← BitVec.add_mul]

private theorem bv32_aff_add_r (k1 k2 c1 c2 x vb : BitVec 32) :
    (k1 * x + vb + c1) + (k2 * x + c2) = (k1 + k2) * x + vb + (c1 + c2) := by
  rw [BitVec.add_assoc (k1 * x) vb c1, bv32_sum4_reassoc, BitVec.add_assoc vb c1 c2,
    ← BitVec.add_assoc, ← BitVec.add_mul]

private theorem bv32_aff_sub (k1 k2 c1 c2 x vb : BitVec 32) :
    (k1 * x + vb + c1) - (k2 * x + c2) = (k1 - k2) * x + vb + (c1 - c2) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.add_mul, BitVec.neg_mul, BitVec.neg_add, BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc (k1 * x) vb c1, bv32_sum4_reassoc, BitVec.add_assoc vb c1 (-c2),
    ← BitVec.add_assoc]

private theorem evalSymAff1_mul32 (is32 : Bool) (env : Array SymAff) (a b : Arg K i32)
    {k1 c1 k2 c2 : BitVec 32}
    (h1 : asAff32 is32 (argToSymAff is32 env a) = some (k1, none, c1))
    (h2 : asAff32 is32 (argToSymAff is32 env b) = some (k2, none, c2)) :
    evalSymAff1 is32 env ⟨.mul i32, (a, b, ())⟩ =
      if k2 = 0#32 then some (.aff32 (k1 * c2) none (c1 * c2))
      else if k1 = 0#32 then some (.aff32 (c1 * k2) none (c1 * c2))
      else none := by
  dsimp only [evalSymAff1]; rw [dite_eq_left rfl, h1, h2]
  by_cases hk2 : k2 = 0#32
  · subst hk2; simp
  · by_cases hk1 : k1 = 0#32
    · subst hk1; simp [hk2]
    · simp [hk2, hk1]

private theorem bv32_shl_aff (k1 c1 x : BitVec 32) (sh : Nat) :
    (k1 * x + c1) <<< sh = (k1 <<< sh) * x + (c1 <<< sh) := by
  have hL : ∀ z : BitVec 32, z <<< sh = z * BitVec.ofNat 32 (2 ^ sh) := by
    intro z; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mul_mod_mod]
  rw [hL, hL k1, hL c1, BitVec.add_mul]
  congr 1
  rw [BitVec.mul_assoc, BitVec.mul_comm x (BitVec.ofNat 32 (2 ^ sh)), ← BitVec.mul_assoc]

private theorem evalSymCmp64_left {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    (isLt : Bool) {sb : SymAff} {vb : BitVec 64}
    (hb : SymAffRel vsOuter false iVal sb i64 vb) :
    SymAffRel vsOuter false iVal
      ((Option.map (SymAff.cmpU64 isLt) (symToOuterArg64 sb)).getD .other)
      .bool (if isLt then CmpOp.ult.evalBits iVal vb else CmpOp.ule.evalBits iVal vb) := by
  cases sb with
  | outer64 idx0 =>
    rcases hb with ⟨a, ha, hEq⟩; rw [ZeroPeel.sigma_val_eq hEq]
    exact ⟨rfl, a, ha, rfl⟩
  | const64 c =>
    rw [ZeroPeel.sigma_val_eq hb]; exact ⟨rfl, .imm c, rfl, rfl⟩
  | _ => exact trivial

private theorem evalSymCmp32_left {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i32}
    (isLt : Bool) {sb : SymAff} {vb : BitVec 32}
    (hb : SymAffRel vsOuter true iVal sb i32 vb) :
    SymAffRel vsOuter true iVal
      ((Option.map (SymAff.cmpU32 isLt) (symToOuterArg32 sb)).getD .other)
      .bool (if isLt then CmpOp.ult.evalBits iVal vb else CmpOp.ule.evalBits iVal vb) := by
  cases sb with
  | outer32 idx0 =>
    rcases hb with ⟨a, ha, hEq⟩; rw [ZeroPeel.sigma_val_eq hEq]
    exact ⟨rfl, a, ha, rfl⟩
  | const32 c =>
    rw [ZeroPeel.sigma_val_eq hb]; exact ⟨rfl, .imm c, rfl, rfl⟩
  | _ => exact trivial

private theorem evalSymCmp64_correct {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i64}
    (o : CmpOp) {sa sb : SymAff} {va vb : BitVec 64}
    (ha : SymAffRel vsOuter false iVal sa i64 va)
    (hb : SymAffRel vsOuter false iVal sb i64 vb) :
    SymAffRel vsOuter false iVal
      ((match o, sa, sb with
        | .ult, .loopI, _ => Option.map (SymAff.cmpU64 true) (symToOuterArg64 sb)
        | .ule, .loopI, _ => Option.map (SymAff.cmpU64 false) (symToOuterArg64 sb)
        | .ugt, _, .loopI => Option.map (SymAff.cmpU64 true) (symToOuterArg64 sa)
        | .uge, _, .loopI => Option.map (SymAff.cmpU64 false) (symToOuterArg64 sa)
        | _, _, _ => none).getD .other)
      .bool (o.evalBits va vb) := by
  cases o with
  | ult =>
    cases sa <;>
      first | exact trivial | (rw [ZeroPeel.sigma_val_eq ha]; exact evalSymCmp64_left true hb)
  | ule =>
    cases sa <;>
      first | exact trivial | (rw [ZeroPeel.sigma_val_eq ha]; exact evalSymCmp64_left false hb)
  | ugt =>
    cases sb <;>
      first | exact trivial | (rw [ZeroPeel.sigma_val_eq hb]; exact evalSymCmp64_left true ha)
  | uge =>
    cases sb <;>
      first | exact trivial | (rw [ZeroPeel.sigma_val_eq hb]; exact evalSymCmp64_left false ha)
  | eq | ne | slt | sle | sgt | sge => exact trivial

private theorem evalSymCmp32_correct {vsOuter : List ((t : Ty) × Val t)} {iVal : Val i32}
    (o : CmpOp) {sa sb : SymAff} {va vb : BitVec 32}
    (ha : SymAffRel vsOuter true iVal sa i32 va)
    (hb : SymAffRel vsOuter true iVal sb i32 vb) :
    SymAffRel vsOuter true iVal
      ((match o, sa, sb with
        | .ult, .loopI, _ => Option.map (SymAff.cmpU32 true) (symToOuterArg32 sb)
        | .ule, .loopI, _ => Option.map (SymAff.cmpU32 false) (symToOuterArg32 sb)
        | .ugt, _, .loopI => Option.map (SymAff.cmpU32 true) (symToOuterArg32 sa)
        | .uge, _, .loopI => Option.map (SymAff.cmpU32 false) (symToOuterArg32 sa)
        | _, _, _ => none).getD .other)
      .bool (o.evalBits va vb) := by
  cases o with
  | ult =>
    cases sa <;>
      first | exact trivial | (rw [ZeroPeel.sigma_val_eq ha]; exact evalSymCmp32_left true hb)
  | ule =>
    cases sa <;>
      first | exact trivial | (rw [ZeroPeel.sigma_val_eq ha]; exact evalSymCmp32_left false hb)
  | ugt =>
    cases sb <;>
      first | exact trivial | (rw [ZeroPeel.sigma_val_eq hb]; exact evalSymCmp32_left true ha)
  | uge =>
    cases sb <;>
      first | exact trivial | (rw [ZeroPeel.sigma_val_eq hb]; exact evalSymCmp32_left false ha)
  | eq | ne | slt | sle | sgt | sge => exact trivial

private theorem denoteArgs_singleton_some {V : Ty → Type} {vs : List ((t : Ty) × V t)}
    {t : Ty} {a : Arg K t} {va : Arg V t}
    (h : denoteArgs vs (ts := [t]) (a, ()) = some (va, ())) : denoteArg vs a = some va := by
  rw [ZeroPeel.denoteArgs_singleton_eq] at h; cases hd : denoteArg vs a <;> simp_all

private theorem denoteArgs_pair_some {V : Ty → Type} {vs : List ((t : Ty) × V t)}
    {t1 t2 : Ty} {a : Arg K t1} {b : Arg K t2} {va : Arg V t1} {vb : Arg V t2}
    (h : denoteArgs vs (ts := [t1, t2]) (a, b, ()) = some (va, vb, ())) :
    denoteArg vs a = some va ∧ denoteArg vs b = some vb := by
  rw [ZeroPeel.denoteArgs_pair_eq] at h
  cases hda : denoteArg vs a <;> cases hdb : denoteArg vs b <;> simp_all

private theorem offVal_exists_of_wf {GOuter : List Ty} {vsOuter : List ((t : Ty) × Val t)}
    (hCtx : CtxTypes GOuter vsOuter) {off? : Option (Arg K i64)}
    (hwf : off?.all (checkArg GOuter i64) = true) :
    ∃ oVal : BitVec 64, ZeroPeel.offVal vsOuter off? = some oVal := by
  cases off? with
  | none => exact ⟨0#64, rfl⟩
  | some off =>
    rw [Option.all_some] at hwf
    obtain ⟨offA, hdo⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtx hwf)
    exact ⟨offA.val, by dsimp only [ZeroPeel.offVal]; rw [hdo]; rfl⟩

private theorem evalSymAff_push_other {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {vsLocal : List ((t : Ty) × Val t)}
    {env : Array SymAff} (hm : SymAffEnvMatch vsOuter is32 iVal vsLocal env)
    {ts : List Ty} (op : Op K ts) {valArgs : Tup (Arg Val) op.sig} {P : Tup Val ts → Prop}
    (hwp : op.code.wp (vals valArgs) P)
    (hOth : evalSymAff is32 env op = ts.map fun _ => SymAff.other) :
    ∃ res : Tup Val ts, P res ∧
      SymAffEnvMatch vsOuter is32 iVal (pushTup res vsLocal)
        (env ++ (evalSymAff is32 env op).toArray) := by
  obtain ⟨res, hRes⟩ := OpCode.wp_exists _ _ hwp
  refine ⟨res, hRes, hOth ▸ symAffEnvMatch_push_other hm res _ (List.length_map ..) ?_⟩
  intro s hs; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl

private theorem evalSymAff_wp {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {vsLocal : List ((t : Ty) × Val t)}
    {env : Array SymAff} (hm : SymAffEnvMatch vsOuter is32 iVal vsLocal env)
    {ts : List Ty} (op : Op K ts) {valArgs : Tup (Arg Val) op.sig}
    (hargs : denoteArgs (vsLocal ++ ⟨affIvTy is32, iVal⟩ :: vsOuter) op.args = some valArgs)
    {P : Tup Val ts → Prop} (hwp : op.code.wp (vals valArgs) P) :
    ∃ res : Tup Val ts, P res ∧
      SymAffEnvMatch vsOuter is32 iVal (pushTup res vsLocal)
        (env ++ (evalSymAff is32 env op).toArray) := by
  have hNone {ts' : List Ty} {op' : Op K ts'} {va' : Tup (Arg Val) op'.sig}
      {P' : Tup Val ts' → Prop} (hw' : op'.code.wp (vals va') P')
      (h1 : evalSymAff1 is32 env op' = none) :
      ∃ res : Tup Val ts', P' res ∧
        SymAffEnvMatch vsOuter is32 iVal (pushTup res vsLocal)
          (env ++ (evalSymAff is32 env op').toArray) :=
    evalSymAff_push_other hm op' hw' (by
      dsimp only [evalSymAff]; rw [h1]
      cases ts' with | nil => rfl | cons _ tl => cases tl <;> rfl)
  rcases op with ⟨code, args⟩; dsimp only at valArgs hargs hwp
  cases code with
  | copy t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases valArgs with ⟨va, ⟨⟩⟩
    have hda := denoteArgs_singleton_some hargs
    by_cases ht64 : t = i64
    · subst ht64; rw [OpCode.wp_copy] at hwp; dsimp only [vals, Arg.val] at hwp
      refine ⟨(va.val, ()), hwp, ?_⟩
      dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, pushTup_singleton]
      exact symAffEnvMatch_push1 hm (argToSymAff_correct hm a hda)
    · by_cases ht32 : t = i32
      · subst ht32; rw [OpCode.wp_copy] at hwp; dsimp only [vals, Arg.val] at hwp
        refine ⟨(va.val, ()), hwp, ?_⟩
        dsimp only [evalSymAff, evalSymAff1]
        rw [dite_eq_right ht64, dite_eq_left rfl, pushTup_singleton]
        exact symAffEnvMatch_push1 hm (argToSymAff_correct hm a hda)
      · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_right ht32])
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases valArgs with ⟨va, ⟨⟩⟩
    have hda := denoteArgs_singleton_some hargs
    by_cases hm32 : m = 32
    · subst hm32
      by_cases hn64 : n = 64
      · subst hn64
        cases hsa : argToSymAff is32 env a with
        | loopI =>
          cases is32
          · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl)
          · rw [OpCode.wp_zext] at hwp; dsimp only [vals, Arg.val] at hwp
            refine ⟨(va.val.setWidth 64, ()), hwp.2, ?_⟩
            have hEval : evalSymAff true env ⟨.zext 32 64, (a, ())⟩ = [SymAff.loopZext64] := by
              dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl
            rw [hEval]
            have hRel := argToSymAff_correct hm a hda; rw [hsa] at hRel
            exact symAffEnvMatch_push1 hm (t := i64) ⟨rfl, by rw [ZeroPeel.sigma_val_eq hRel]; rfl⟩
        | _ => exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl)
      · exact hNone hwp (by
          dsimp only [evalSymAff1]; rw [dite_eq_left rfl, ite_eq_right (by simp [hn64])])
    · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_right hm32])
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases valArgs with ⟨va, ⟨⟩⟩
    have hda := denoteArgs_singleton_some hargs
    by_cases hm64 : m = 64
    · subst hm64
      by_cases hn32 : n = 32
      · subst hn32
        cases is32
        · cases hsa : argToSymAff false env a with
          | loopI =>
            rw [OpCode.wp_trunc] at hwp; dsimp only [vals, Arg.val] at hwp
            refine ⟨(va.val.truncate 32, ()), hwp.2, ?_⟩
            have hEval : evalSymAff false env ⟨.trunc 64 32, (a, ())⟩ =
                [SymAff.aff32 1#32 none 0#32] := by
              dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl
            rw [hEval]
            have hRel := argToSymAff_correct hm a hda; rw [hsa] at hRel
            refine symAffEnvMatch_push1 hm ⟨0#32, rfl, ?_⟩
            rw [ZeroPeel.sigma_val_eq hRel, BitVec.one_mul, BitVec.add_zero, BitVec.add_zero]; rfl
          | const64 c =>
            rw [OpCode.wp_trunc] at hwp; dsimp only [vals, Arg.val] at hwp
            refine ⟨(va.val.truncate 32, ()), hwp.2, ?_⟩
            have hEval : evalSymAff false env ⟨.trunc 64 32, (a, ())⟩ =
                [SymAff.const32 (c.truncate 32)] := by
              dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl
            rw [hEval]
            have hRel := argToSymAff_correct hm a hda; rw [hsa] at hRel
            rw [ZeroPeel.sigma_val_eq hRel]
            exact symAffEnvMatch_push1 hm (t := i32) rfl
          | add64 sa sb =>
            have hRel := argToSymAff_correct hm a hda; rw [hsa] at hRel
            rcases hRel with ⟨va64, vb64, ha64, hb64, hEq⟩
            have hv := ZeroPeel.sigma_val_eq hEq
            cases sa with
            | loopI =>
              cases sb with
              | const64 c =>
                rw [OpCode.wp_trunc] at hwp; dsimp only [vals, Arg.val] at hwp
                refine ⟨(va.val.truncate 32, ()), hwp.2, ?_⟩
                have hEval : evalSymAff false env ⟨.trunc 64 32, (a, ())⟩ =
                    [SymAff.aff32 1#32 none (c.truncate 32)] := by
                  dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl
                rw [hEval]; refine symAffEnvMatch_push1 hm ⟨0#32, rfl, ?_⟩
                rw [hv, ZeroPeel.sigma_val_eq ha64, ZeroPeel.sigma_val_eq hb64]
                refine congrArg (Sigma.mk i32) ?_
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.one_mul,
                  BitVec.add_zero]
                rw [Nat.mod_mod_of_dvd _ (by decide), ZeroPeel.loopVal32, BitVec.toNat_setWidth,
                  Nat.mod_add_mod, Nat.add_mod_mod]
              | _ => exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl)
            | const64 c =>
              cases sb with
              | loopI =>
                rw [OpCode.wp_trunc] at hwp; dsimp only [vals, Arg.val] at hwp
                refine ⟨(va.val.truncate 32, ()), hwp.2, ?_⟩
                have hEval : evalSymAff false env ⟨.trunc 64 32, (a, ())⟩ =
                    [SymAff.aff32 1#32 none (c.truncate 32)] := by
                  dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl
                rw [hEval]; refine symAffEnvMatch_push1 hm ⟨0#32, rfl, ?_⟩
                rw [hv, ZeroPeel.sigma_val_eq ha64, ZeroPeel.sigma_val_eq hb64]
                refine congrArg (Sigma.mk i32) ?_
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.one_mul,
                  BitVec.add_zero]
                rw [Nat.mod_mod_of_dvd _ (by decide), ZeroPeel.loopVal32, BitVec.toNat_setWidth,
                  Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_comm]
              | _ => exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl)
            | _ => exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl)
          | _ => exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, hsa]; rfl)
        · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl]; rfl)
      · exact hNone hwp (by
          dsimp only [evalSymAff1]; rw [dite_eq_left rfl, ite_eq_right (by simp [hn32])])
    · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_right hm64])
  | add t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht64 : t = i64
    · subst ht64
      rw [OpCode.wp_add] at hwp; dsimp only [lift2, vals, Arg.val, i64, Ty.hasFloat] at hwp
      refine ⟨(va.val + vb.val, ()), hwp, ?_⟩
      dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, pushTup_singleton]
      exact symAffEnvMatch_push1 hm
        ⟨va.val, vb.val, argToSymAff_correct hm a hda, argToSymAff_correct hm b hdb, rfl⟩
    · by_cases ht32 : t = i32
      · subst ht32
        have hRelA := argToSymAff_correct hm a hda
        have hRelB := argToSymAff_correct hm b hdb
        cases h1 : asAff32 is32 (argToSymAff is32 env a) with
        | none =>
          exact hNone hwp
            (by dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_left rfl, h1])
        | some p1 =>
          rcases p1 with ⟨k1, v1?, c1⟩
          cases h2 : asAff32 is32 (argToSymAff is32 env b) with
          | none =>
            exact hNone hwp (by
              dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_left rfl, h1, h2]
              cases v1? <;> rfl)
          | some p2 =>
            rcases p2 with ⟨k2, v2?, c2⟩
            obtain ⟨vb1, hvb1, hva⟩ := asAff32_correct hRelA h1
            obtain ⟨vb2, hvb2, hvb⟩ := asAff32_correct hRelB h2
            cases v1? with
            | none =>
              dsimp only [varBiasVal] at hvb1; cases hvb1
              rw [OpCode.wp_add] at hwp
              dsimp only [lift2, vals, Arg.val, i32, Ty.hasFloat] at hwp
              refine ⟨(va.val + vb.val, ()), hwp, ?_⟩
              have hEval : evalSymAff is32 env ⟨.add i32, (a, b, ())⟩ =
                  [SymAff.aff32 (k1 + k2) v2? (c1 + c2)] := by
                dsimp only [evalSymAff, evalSymAff1]
                rw [dite_eq_right ht64, dite_eq_left rfl, h1, h2]
              rw [hEval]; refine symAffEnvMatch_push1 hm ⟨vb2, hvb2, ?_⟩
              rw [hva, hvb, BitVec.add_zero]
              exact congrArg (Sigma.mk i32) (bv32_aff_add_l k1 k2 c1 c2 _ vb2)
            | some idx1 =>
              cases v2? with
              | none =>
                dsimp only [varBiasVal] at hvb2; cases hvb2
                rw [OpCode.wp_add] at hwp
                dsimp only [lift2, vals, Arg.val, i32, Ty.hasFloat] at hwp
                refine ⟨(va.val + vb.val, ()), hwp, ?_⟩
                have hEval : evalSymAff is32 env ⟨.add i32, (a, b, ())⟩ =
                    [SymAff.aff32 (k1 + k2) (some idx1) (c1 + c2)] := by
                  dsimp only [evalSymAff, evalSymAff1]
                  rw [dite_eq_right ht64, dite_eq_left rfl, h1, h2]
                rw [hEval]; refine symAffEnvMatch_push1 hm ⟨vb1, hvb1, ?_⟩
                rw [hva, hvb, BitVec.add_zero]
                exact congrArg (Sigma.mk i32) (bv32_aff_add_r k1 k2 c1 c2 _ vb1)
              | some _ =>
                exact hNone hwp (by
                  dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_left rfl, h1, h2])
      · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_right ht32])
  | sub t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht32 : t = i32
    · subst ht32
      have hRelA := argToSymAff_correct hm a hda
      have hRelB := argToSymAff_correct hm b hdb
      cases h1 : asAff32 is32 (argToSymAff is32 env a) with
      | none => exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, h1])
      | some p1 =>
        rcases p1 with ⟨k1, v1?, c1⟩
        cases h2 : asAff32 is32 (argToSymAff is32 env b) with
        | none => exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, h1, h2])
        | some p2 =>
          rcases p2 with ⟨k2, v2?, c2⟩
          obtain ⟨vb1, hvb1, hva⟩ := asAff32_correct hRelA h1
          obtain ⟨vb2, hvb2, hvb⟩ := asAff32_correct hRelB h2
          cases v2? with
          | none =>
            dsimp only [varBiasVal] at hvb2; cases hvb2
            rw [OpCode.wp_sub] at hwp; dsimp only [lift2, vals, Arg.val, i32, Ty.hasFloat] at hwp
            refine ⟨(va.val - vb.val, ()), hwp, ?_⟩
            have hEval : evalSymAff is32 env ⟨.sub i32, (a, b, ())⟩ =
                [SymAff.aff32 (k1 - k2) v1? (c1 - c2)] := by
              dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, h1, h2]
            rw [hEval]; refine symAffEnvMatch_push1 hm ⟨vb1, hvb1, ?_⟩
            rw [hva, hvb, BitVec.add_zero]
            exact congrArg (Sigma.mk i32) (bv32_aff_sub k1 k2 c1 c2 _ vb1)
          | some _ =>
            exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, h1, h2])
    · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_right ht32])
  | mul t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht32 : t = i32
    · subst ht32
      have hRelA := argToSymAff_correct hm a hda
      have hRelB := argToSymAff_correct hm b hdb
      cases h1 : asAff32 is32 (argToSymAff is32 env a) with
      | none => exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, h1])
      | some p1 =>
        rcases p1 with ⟨k1, v1?, c1⟩
        cases h2 : asAff32 is32 (argToSymAff is32 env b) with
        | none =>
          exact hNone hwp (by
            dsimp only [evalSymAff1]; rw [dite_eq_left rfl, h1, h2]; cases v1? <;> rfl)
        | some p2 =>
          rcases p2 with ⟨k2, v2?, c2⟩
          obtain ⟨vb1, hvb1, hva⟩ := asAff32_correct hRelA h1
          obtain ⟨vb2, hvb2, hvb⟩ := asAff32_correct hRelB h2
          cases v1? with
          | some _ =>
            exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl, h1, h2])
          | none =>
            cases v2? with
            | some _ =>
              exact hNone hwp (by
                dsimp only [evalSymAff1]; rw [dite_eq_left rfl, h1, h2]
                split
                · next hEq => simp at hEq
                · next hEq => simp at hEq
                · rfl)
            | none =>
              dsimp only [varBiasVal] at hvb1 hvb2; cases hvb1; cases hvb2
              have hMul1 := evalSymAff1_mul32 is32 env a b h1 h2
              by_cases hk2 : k2 = 0#32
              · rw [OpCode.wp_mul] at hwp
                dsimp only [lift2, vals, Arg.val, i32, Ty.hasFloat] at hwp
                refine ⟨(va.val * vb.val, ()), hwp, ?_⟩
                have hEval : evalSymAff is32 env ⟨.mul i32, (a, b, ())⟩ =
                    [SymAff.aff32 (k1 * c2) none (c1 * c2)] := by
                  dsimp only [evalSymAff]; rw [hMul1, ite_eq_left hk2]
                rw [hEval]; refine symAffEnvMatch_push1 hm ⟨0#32, rfl, ?_⟩
                rw [hva, hvb, hk2, BitVec.zero_mul, BitVec.zero_add, BitVec.zero_add,
                  BitVec.add_zero, BitVec.add_zero, BitVec.add_mul, BitVec.mul_assoc,
                  BitVec.mul_comm (ZeroPeel.loopVal32 is32 iVal) c2, ← BitVec.mul_assoc]
              · by_cases hk1 : k1 = 0#32
                · rw [OpCode.wp_mul] at hwp
                  dsimp only [lift2, vals, Arg.val, i32, Ty.hasFloat] at hwp
                  refine ⟨(va.val * vb.val, ()), hwp, ?_⟩
                  have hEval : evalSymAff is32 env ⟨.mul i32, (a, b, ())⟩ =
                      [SymAff.aff32 (c1 * k2) none (c1 * c2)] := by
                    dsimp only [evalSymAff]
                    rw [hMul1, ite_eq_right (by simp [hk2]), ite_eq_left hk1]
                  rw [hEval]; refine symAffEnvMatch_push1 hm ⟨0#32, rfl, ?_⟩
                  rw [hva, hvb, hk1, BitVec.zero_mul, BitVec.zero_add, BitVec.zero_add,
                    BitVec.add_zero, BitVec.add_zero, BitVec.mul_add, ← BitVec.mul_assoc]
                · exact hNone hwp (by
                    rw [hMul1, ite_eq_right (by simp [hk2]), ite_eq_right (by simp [hk1])])
    · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_right ht32])
  | shl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht64 : t = i64
    · subst ht64
      cases hsb : argToSymAff is32 env b with
      | const64 c =>
        rw [OpCode.wp_shl] at hwp; dsimp only [lift2, vals, Arg.val, i64, Ty.hasFloat] at hwp
        have hrelB := argToSymAff_correct hm b hdb; rw [hsb] at hrelB
        refine ⟨(va.val <<< (vb.val.toNat % 64), ()), hwp, ?_⟩
        have hEval : evalSymAff is32 env ⟨.shl i64, (a, b, ())⟩ =
            [SymAff.shlConst64 (argToSymAff is32 env a) (c.toNat % 64)] := by
          dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, hsb]
        rw [hEval]
        exact symAffEnvMatch_push1 hm (t := i64)
          ⟨va.val, argToSymAff_correct hm a hda, by rw [ZeroPeel.sigma_val_eq hrelB]⟩
      | _ =>
        exact evalSymAff_push_other hm _ hwp
          (by dsimp only [evalSymAff, evalSymAff1]; rw [dite_eq_left rfl, hsb]; rfl)
    · by_cases ht32 : t = i32
      · subst ht32
        have hRelA := argToSymAff_correct hm a hda
        have hRelB := argToSymAff_correct hm b hdb
        cases h1 : asAff32 is32 (argToSymAff is32 env a) with
        | none =>
          exact hNone hwp
            (by dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_left rfl, h1])
        | some p1 =>
          rcases p1 with ⟨k1, v1?, c1⟩
          cases v1? with
          | some _ =>
            exact hNone hwp (by
              dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_left rfl, h1])
          | none =>
            cases hsb : argToSymAff is32 env b with
            | const32 s =>
              rw [hsb] at hRelB
              have hVbEq := ZeroPeel.sigma_val_eq hRelB
              obtain ⟨vb1, hvb1, hva⟩ := asAff32_correct hRelA h1
              dsimp only [varBiasVal] at hvb1; cases hvb1
              rw [OpCode.wp_shl] at hwp; dsimp only [lift2, vals, i32, Ty.hasFloat] at hwp
              rw [hVbEq] at hwp
              refine ⟨(va.val <<< (s.toNat % 32), ()), hwp, ?_⟩
              have hEval : evalSymAff is32 env ⟨.shl i32, (a, b, ())⟩ =
                  [SymAff.aff32 (k1 <<< (s.toNat % 32)) none (c1 <<< (s.toNat % 32))] := by
                dsimp only [evalSymAff, evalSymAff1]
                rw [dite_eq_right ht64, dite_eq_left rfl, h1, hsb]
              rw [hEval]; refine symAffEnvMatch_push1 hm ⟨0#32, rfl, ?_⟩
              rw [hva, BitVec.add_zero, BitVec.add_zero, bv32_shl_aff]
            | _ =>
              exact hNone hwp (by
                dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_left rfl, h1, hsb])
      · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_right ht32])
  | cmp o t m h =>
    subst h; rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    obtain ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht64 : t = i64
    · subst ht64
      cases is32
      · rw [OpCode.wp_cmp _ _ rfl] at hwp
        dsimp only [liftCmp, vals, Arg.val, i64, Ty.hasFloat] at hwp
        refine ⟨(o.evalBits va.val vb.val, ()), hwp, ?_⟩
        dsimp only [evalSymAff, evalSymAff1]
        rw [dite_eq_left rfl, pushTup_singleton (t := i64.mask)]
        exact symAffEnvMatch_push1 hm
          (evalSymCmp64_correct o (argToSymAff_correct hm a hda) (argToSymAff_correct hm b hdb))
      · exact hNone hwp (by dsimp only [evalSymAff1]; rw [dite_eq_left rfl]; rfl)
    · by_cases ht32 : t = i32
      · subst ht32
        cases is32
        · exact hNone hwp (by
            dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_left rfl]; rfl)
        · rw [OpCode.wp_cmp _ _ rfl] at hwp
          dsimp only [liftCmp, vals, Arg.val, i32, Ty.hasFloat] at hwp
          refine ⟨(o.evalBits va.val vb.val, ()), hwp, ?_⟩
          dsimp only [evalSymAff, evalSymAff1]
          rw [dite_eq_right ht64, dite_eq_left rfl, pushTup_singleton (t := i32.mask)]
          exact symAffEnvMatch_push1 hm
            (evalSymCmp32_correct o (argToSymAff_correct hm a hda) (argToSymAff_correct hm b hdb))
      · exact hNone hwp (by
          dsimp only [evalSymAff1]; rw [dite_eq_right ht64, dite_eq_right ht32])
  | _ => exact hNone hwp rfl

private theorem symToOuterArg64_correct {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {s : SymAff} {v : BitVec 64} {a : Arg K i64}
    (hrel : SymAffRel vsOuter is32 iVal s i64 v) (hsym : symToOuterArg64 s = some a) :
    ∃ aVal : Arg Val i64, denoteArg vsOuter a = some aVal ∧ v = aVal.val := by
  cases s <;> dsimp only [symToOuterArg64] at hsym <;> cases hsym
  · obtain ⟨aVal, ha, hEq⟩ := hrel; exact ⟨aVal, ha, ZeroPeel.sigma_val_eq hEq⟩
  · exact ⟨.imm _, rfl, ZeroPeel.sigma_val_eq hrel⟩

private theorem matchOffLoop_correct {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {s : SymAff} {v : BitVec 64}
    {off? : Option (Arg K i64)} (hrel : SymAffRel vsOuter is32 iVal s i64 v)
    (hm : matchOffLoop is32 s = some off?) :
    ∃ oVal : BitVec 64, ZeroPeel.offVal vsOuter off? = some oVal ∧
      v = ZeroPeel.loopVal64 is32 iVal + oVal := by
  have addArm : ∀ (sa sb : SymAff) {va vb : BitVec 64},
      isLoopIdx64 is32 sa = true →
      SymAffRel vsOuter is32 iVal sa i64 va → SymAffRel vsOuter is32 iVal sb i64 vb →
      Option.map some (symToOuterArg64 sb) = some off? →
      ∃ oVal : BitVec 64, ZeroPeel.offVal vsOuter off? = some oVal ∧
        va + vb = ZeroPeel.loopVal64 is32 iVal + oVal := by
    intro sa sb va vb hloop ha hb hmap
    rcases Option.map_eq_some_iff.mp hmap with ⟨off, hoff, rfl⟩
    obtain ⟨offA, hd, rfl⟩ := symToOuterArg64_correct hb hoff
    have hva : va = ZeroPeel.loopVal64 is32 iVal := by
      cases sa <;> cases is32 <;> simp [isLoopIdx64] at hloop
      · exact ZeroPeel.sigma_val_eq ha
      · exact ZeroPeel.sigma_val_eq ha.2
    subst hva; exact ⟨offA.val, by dsimp only [ZeroPeel.offVal]; rw [hd]; rfl, rfl⟩
  cases s with
  | loopI =>
    dsimp only [matchOffLoop] at hm; cases is32 <;> simp [isLoopIdx64] at hm
    subst hm; exact ⟨0#64, rfl, by rw [BitVec.add_zero]; exact ZeroPeel.sigma_val_eq hrel⟩
  | loopZext64 =>
    dsimp only [matchOffLoop] at hm; cases is32 <;> simp [isLoopIdx64] at hm
    subst hm; exact ⟨0#64, rfl, by rw [BitVec.add_zero]; exact ZeroPeel.sigma_val_eq hrel.2⟩
  | add64 a b =>
    rcases hrel with ⟨va, vb, ha, hb, hEq⟩
    have hv := ZeroPeel.sigma_val_eq hEq; subst hv
    dsimp only [matchOffLoop] at hm
    by_cases hlA : isLoopIdx64 is32 a = true
    · rw [ite_eq_left hlA] at hm; exact addArm a b hlA ha hb hm
    · rw [ite_eq_right hlA] at hm
      by_cases hlB : isLoopIdx64 is32 b = true
      · rw [ite_eq_left hlB] at hm
        obtain ⟨oVal, ho, hSum⟩ := addArm b a hlB hb ha hm
        exact ⟨oVal, ho, by rw [BitVec.add_comm, hSum]⟩
      · rw [ite_eq_right hlB] at hm; cases hm
  | _ => dsimp only [matchOffLoop] at hm; cases hm

private theorem matchAddrU32_correct {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {s : SymAff} {v : BitVec 64}
    {base : Arg K i64} {off? : Option (Arg K i64)}
    (hrel : SymAffRel vsOuter is32 iVal s i64 v)
    (hm : matchAddrU32 is32 s = some (base, off?)) :
    ∃ (baseVal : Arg Val i64) (oVal : BitVec 64),
      denoteArg vsOuter base = some baseVal ∧ ZeroPeel.offVal vsOuter off? = some oVal ∧
      v = baseVal.val + ((ZeroPeel.loopVal64 is32 iVal + oVal) <<< 2) := by
  cases s with
  | add64 x y =>
    rcases hrel with ⟨vx, vy, hx, hy, hEq⟩
    have hv := ZeroPeel.sigma_val_eq hEq; subst hv
    let check (sp sidx : SymAff) : Option (Arg K i64 × Option (Arg K i64)) :=
      match symToOuterArg64 sp, sidx with
      | some base, .shlConst64 inner 2 => Option.map (base, ·) (matchOffLoop is32 inner)
      | _, _ => none
    have check_ok : ∀ sp sidx vp vidx,
        SymAffRel vsOuter is32 iVal sp i64 vp → SymAffRel vsOuter is32 iVal sidx i64 vidx →
        check sp sidx = some (base, off?) →
        ∃ (baseVal : Arg Val i64) (oVal : BitVec 64),
          denoteArg vsOuter base = some baseVal ∧ ZeroPeel.offVal vsOuter off? = some oVal ∧
          vp + vidx = baseVal.val + ((ZeroPeel.loopVal64 is32 iVal + oVal) <<< 2) := by
      intro sp sidx vp vidx hp hidx hc; dsimp only [check] at hc
      cases ho : symToOuterArg64 sp with
      | none => rw [ho] at hc; cases hc
      | some base' =>
        rw [ho] at hc; obtain ⟨baseVal, hdB, rfl⟩ := symToOuterArg64_correct hp ho
        cases sidx with
        | shlConst64 inner sh =>
          cases sh with
          | succ sh1 =>
            cases sh1 with
            | succ sh2 =>
              cases sh2 with
              | zero =>
                rcases Option.map_eq_some_iff.mp hc with ⟨off'', hoff, hpair⟩; cases hpair
                rcases hidx with ⟨va, ha, hEq⟩; have hvidx := ZeroPeel.sigma_val_eq hEq; subst hvidx
                obtain ⟨oVal, hO, rfl⟩ := matchOffLoop_correct ha hoff
                exact ⟨baseVal, oVal, hdB, hO, rfl⟩
              | succ _ => cases hc
            | zero => cases hc
          | zero => cases hc
        | _ => cases hc
    change (match check x y with | some r => some r | none => check y x) = some (base, off?) at hm
    cases hc1 : check x y with
    | some r => rw [hc1] at hm; cases hm; exact check_ok x y vx vy hx hy hc1
    | none =>
      rw [hc1] at hm
      obtain ⟨bV, oV, hd, ho, hSum⟩ := check_ok y x vy vx hy hx hm
      exact ⟨bV, oV, hd, ho, by rw [BitVec.add_comm vx vy, hSum]⟩
  | _ => dsimp only [matchAddrU32] at hm; cases hm

private theorem matchInc1_correct {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (affIvTy is32)} {s : SymAff} {nextVal : Val (affIvTy is32)}
    (hrel : SymAffRel vsOuter is32 iVal s (affIvTy is32) nextVal)
    (hm : matchInc1 is32 s = true) : nextVal = ZeroPeel.incLoopVal is32 iVal := by
  dsimp only [matchInc1] at hm
  cases is32 with
  | true =>
    cases has : asAff32 true s with
    | none => simp [has] at hm
    | some p =>
      rcases p with ⟨k, v?, c⟩
      cases v? with
      | some _ => simp [has] at hm
      | none =>
        rw [has] at hm; rw [ite_eq_left rfl] at hm
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hm
        rcases hm with ⟨hk, hc⟩; subst hk hc
        obtain ⟨vb, hvb, heq⟩ := asAff32_correct hrel has
        dsimp only [varBiasVal] at hvb; cases hvb
        rw [heq, BitVec.one_mul, BitVec.add_zero]; rfl
  | false =>
    rw [ite_eq_right (by decide)] at hm
    split at hm
    · rcases hrel with ⟨va, vb, ha, hb, hEq⟩
      rw [ZeroPeel.sigma_val_eq hEq, ZeroPeel.sigma_val_eq ha, ZeroPeel.sigma_val_eq hb]; rfl
    · rcases hrel with ⟨va, vb, ha, hb, hEq⟩
      rw [ZeroPeel.sigma_val_eq hEq, ZeroPeel.sigma_val_eq ha, ZeroPeel.sigma_val_eq hb,
        BitVec.add_comm]; rfl
    · cases hm

private theorem checkJump0Inc1Aff_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {JLoop : Cont [affIvTy is32]} :
    (tf : TFlat rs) → {iVal : Val (affIvTy is32)} → {vsLocal : List ((t : Ty) × Val t)} →
    {env : Array SymAff} → {m : Mem 64} →
    checkJump0Inc1Aff is32 env tf = true → SymAffEnvMatch vsOuter is32 iVal vsLocal env →
    wp Γ Q X (denote Val Cont tf (vsLocal ++ ⟨affIvTy is32, iVal⟩ :: vsOuter)
      (⟨[affIvTy is32], JLoop⟩ :: ls)) m →
    JLoop (ZeroPeel.incLoopVal is32 iVal, ()) m
  | .let_ op k, _, _, _, _, hc, hm, hwp => by
    dsimp only [checkJump0Inc1Aff] at hc; rw [Bool.and_eq_true] at hc
    rw [ZeroPeel.denote_let_eq] at hwp
    cases hda : denoteArgs _ op.args with
    | none => exact absurd (by rw [hda] at hwp; exact hwp) ZeroPeel.wp_hlt_false
    | some valArgs =>
      rw [hda] at hwp; rw [wp_let] at hwp
      obtain ⟨res, hP, hm'⟩ := evalSymAff_wp hm op hda hwp
      rw [ZeroPeel.pushTup_append_assoc] at hP
      exact checkJump0Inc1Aff_wp k hc.2 hm' hP
  | .jump (ts := ts) j args, iVal, vsLocal, env, m, hc, hm, hwp => by
    cases j with
    | succ _ => simp [checkJump0Inc1Aff] at hc
    | zero =>
      cases ts with
      | nil => simp [checkJump0Inc1Aff] at hc
      | cons t tl =>
        cases tl with
        | cons _ _ => simp [checkJump0Inc1Aff] at hc
        | nil =>
          cases t with
          | bool | float _ | pair _ _ => simp [checkJump0Inc1Aff] at hc
          | bits w =>
            rcases args with ⟨nextArg, ⟨⟩⟩
            change ((w == (if is32 then 32 else 64)) &&
              matchInc1 is32 (argToSymAff is32 env nextArg)) = true at hc
            rw [Bool.and_eq_true, beq_iff_eq] at hc
            cases is32 with
            | false =>
              have hw : w = 64 := hc.1
              subst hw
              rw [ZeroPeel.denote_jump_eq] at hwp
              have hL0 : lookupL (⟨[affIvTy false], JLoop⟩ :: ls) [i64] 0 = some JLoop := by
                dsimp only [lookupL, listGet?]; exact ZeroPeel.castListTy_self _ _
              cases hda : denoteArgs _ (ts := [i64]) (nextArg, ()) with
              | none => rw [hL0, hda] at hwp; exact absurd hwp ZeroPeel.wp_hlt_false
              | some vArgs =>
                rcases vArgs with ⟨vA, ⟨⟩⟩
                rw [hL0, hda, wp_jump] at hwp; dsimp only [vals] at hwp
                have hInc := matchInc1_correct
                  (argToSymAff_correct hm nextArg (denoteArgs_singleton_some hda)) hc.2
                exact hInc ▸ hwp
            | true =>
              have hw : w = 32 := hc.1
              subst hw
              rw [ZeroPeel.denote_jump_eq] at hwp
              have hL0 : lookupL (⟨[affIvTy true], JLoop⟩ :: ls) [i32] 0 = some JLoop := by
                dsimp only [lookupL, listGet?]; exact ZeroPeel.castListTy_self _ _
              cases hda : denoteArgs _ (ts := [i32]) (nextArg, ()) with
              | none => rw [hL0, hda] at hwp; exact absurd hwp ZeroPeel.wp_hlt_false
              | some vArgs =>
                rcases vArgs with ⟨vA, ⟨⟩⟩
                rw [hL0, hda, wp_jump] at hwp; dsimp only [vals] at hwp
                have hInc := matchInc1_correct
                  (argToSymAff_correct hm nextArg (denoteArgs_singleton_some hda)) hc.2
                exact hInc ▸ hwp
  | .load _ _ _, _, _, _, _, hc, _, _ | .store _ _ _, _, _, _, _, hc, _, _
  | .call _ _ _ _, _, _, _, _, hc, _, _ | .jnz _ _ _, _, _, _, _, hc, _, _
  | .ret _, _, _, _, _, hc, _, _ | .exit _ _, _, _, _, _, hc, _, _
  | .hlt, _, _, _, _, hc, _, _ | .group _ _, _, _, _, _, hc, _, _ => by
    dsimp only [checkJump0Inc1Aff] at hc; cases hc

public structure AffStream where
  baseA : Arg Val i64
  oVal : BitVec 64
  k : BitVec 32
  varBias : BitVec 32
  c : BitVec 32
  hkNe : k ≠ 0#32

@[expose] public def AffStream.ptr (s : AffStream) (i64Val : BitVec 64) : BitVec 64 :=
  s.baseA.val + ((i64Val + s.oVal) <<< 2)

@[expose] public def AffStream.valAt (s : AffStream) (i32Val : BitVec 32) : BitVec 32 :=
  s.k * i32Val + s.varBias + s.c

@[expose] public def AffStream.pairAt (s : AffStream) (v : BitVec 32) : BitVec 64 :=
  v.setWidth 64 ||| ((v + s.k).setWidth 64 <<< 32)

@[expose] public def AffStreamMatchesSpec (vsOuter : List ((t : Ty) × Val t))
    (s : AffStream) (sp : AffStoreSpec) : Prop :=
  denoteArg vsOuter sp.base = some s.baseA ∧
  ZeroPeel.offVal vsOuter sp.off? = some s.oVal ∧
  s.k = sp.k ∧
  varBiasVal vsOuter sp.varIdx0? = some s.varBias ∧
  s.c = sp.c

@[expose] public def applyAffScalarChain (m : Mem 64) (iVal64 : BitVec 64) (iVal32 : BitVec 32) :
    List AffStream → Mem 64
  | [] => m
  | s :: rest =>
    applyAffScalarChain (storeMem m i32 (s.ptr iVal64) (s.valAt iVal32)) iVal64 iVal32 rest

@[expose] public def AffScalarChainOk (m : Mem 64) (iVal64 : BitVec 64) (iVal32 : BitVec 32) :
    List AffStream → Prop
  | [] => True
  | s :: rest =>
    storeOk m i32 (s.ptr iVal64) ∧
    AffScalarChainOk (storeMem m i32 (s.ptr iVal64) (s.valAt iVal32)) iVal64 iVal32 rest

private theorem matchAffineBodyTail_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {D : List (List Ty)} {vsOuter : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × Cont ts)} (hCtxV : CtxTypes GOuter vsOuter)
    {is32 : Bool} {JLoop : Cont [affIvTy is32]} :
    (cont : TFlat rs) → {GLocal : List Ty} → {env : Array SymAff} →
    {acc stores : List AffStoreSpec} →
    SymAffEnvWf GOuter GLocal env →
    cont.wfCheck (GLocal ++ affIvTy is32 :: GOuter) D = true →
    matchAffineBodyTail is32 env acc cont = some stores →
    (∀ st ∈ stores, st.k ≠ 0#32) →
    ∃ (tail : List AffStoreSpec) (streams : List AffStream),
      stores = acc.reverse ++ tail ∧
      ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) streams tail ∧
      ∀ (vsLocal : List ((t : Ty) × Val t)) (iVal : Val (affIvTy is32)) (m : Mem 64),
        SymAffEnvMatch vsOuter is32 iVal vsLocal env →
        wp Γ Q X (denote Val Cont cont
          (vsLocal ++ ⟨affIvTy is32, iVal⟩ :: vsOuter) (⟨[affIvTy is32], JLoop⟩ :: ls)) m →
        AffScalarChainOk m (ZeroPeel.loopVal64 is32 iVal) (ZeroPeel.loopVal32 is32 iVal) streams ∧
        JLoop (ZeroPeel.incLoopVal is32 iVal, ())
          (applyAffScalarChain m (ZeroPeel.loopVal64 is32 iVal)
            (ZeroPeel.loopVal32 is32 iVal) streams)
  | .let_ op k, GLocal, env, acc, stores, hwf, htf, hm, hkNz => by
    rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchAffineBodyTail] at hm
    split at hm
    · have hk := htf.2; rw [ZeroPeel.pushTypes_append] at hk
      obtain ⟨tail, streams, hEq, hF2, hBody⟩ :=
        matchAffineBodyTail_spec hCtxV k (evalSymAff_wf hwf op htf.1) hk hm hkNz
      refine ⟨tail, streams, hEq, hF2, fun vsLocal iVal m hEnv hwp => ?_⟩
      rw [ZeroPeel.denote_let_eq] at hwp
      split at hwp
      · next valArgs hda =>
        rw [wp_let] at hwp
        obtain ⟨res, hP, hm'⟩ := evalSymAff_wp hEnv op hda hwp
        rw [ZeroPeel.pushTup_append_assoc] at hP
        exact hBody (pushTup res vsLocal) iVal m hm' hP
      · exact False.elim (ZeroPeel.wp_hlt_false hwp)
    · cases hm
  | .store (t := t_atom) valArg addrArg cont, GLocal, env, acc, stores, hwf, htf, hm, hkNz => by
    rw [ZeroPeel.wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchAffineBodyTail] at hm
    split at hm
    · cases hm
    · split at hm
      · next ht =>
        subst ht
        cases hv : asAff32 is32 (argToSymAff is32 env valArg) with
        | none => rw [hv] at hm; cases hm
        | some kv =>
          rcases kv with ⟨kStep, varIdx0?, cBias⟩; rw [hv] at hm
          cases ha : matchAddrU32 is32 (argToSymAff is32 env addrArg) with
          | none => rw [ha] at hm; cases hm
          | some bo =>
            rcases bo with ⟨base, off?⟩; rw [ha] at hm; dsimp only at hm
            let st : AffStoreSpec := { base, off?, k := kStep, varIdx0?, c := cBias }
            have hvWf := asAff32_wf (argToSymAff_wf hwf htf.1.1) hv
            have haWf := matchAddrU32_wf (argToSymAff_wf hwf htf.1.2) ha
            obtain ⟨baseA, hdBase⟩ :=
              Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV haWf.1)
            obtain ⟨oVal, hdOff⟩ := offVal_exists_of_wf hCtxV haWf.2
            obtain ⟨varBias, hdVar⟩ := varBiasVal_exists_of_wf hCtxV hvWf
            have hKNe : kStep ≠ 0#32 := by
              split at hm
              · cases hm
                exact hkNz st (by simp [st])
              · obtain ⟨tail, _, hEq, _, _⟩ :=
                  matchAffineBodyTail_spec (Γ := Γ) (Q := Q) (X := X) (ls := ls) (JLoop := JLoop)
                    hCtxV cont hwf htf.2 hm hkNz
                have hMem : st ∈ stores := by rw [hEq]; simp [st]
                exact hkNz st hMem
            let sc : AffStream := { baseA, oVal, k := kStep, varBias, c := cBias, hkNe := hKNe }
            have hMatch : AffStreamMatchesSpec vsOuter sc st := ⟨hdBase, hdOff, rfl, hdVar, rfl⟩
            have stepOne : ∀ (vsLocal : List ((t : Ty) × Val t))
                (iVal : Val (affIvTy is32)) (m : Mem 64),
                SymAffEnvMatch vsOuter is32 iVal vsLocal env →
                wp Γ Q X (denote Val Cont (.store valArg addrArg cont)
                  (vsLocal ++ ⟨affIvTy is32, iVal⟩ :: vsOuter) (⟨[affIvTy is32], JLoop⟩ :: ls)) m →
                storeOk m i32 (sc.ptr (ZeroPeel.loopVal64 is32 iVal)) ∧
                wp Γ Q X (denote Val Cont cont
                  (vsLocal ++ ⟨affIvTy is32, iVal⟩ :: vsOuter) (⟨[affIvTy is32], JLoop⟩ :: ls))
                  (storeMem m i32 (sc.ptr (ZeroPeel.loopVal64 is32 iVal))
                    (sc.valAt (ZeroPeel.loopVal32 is32 iVal))) := by
              intro vsLocal iVal m hEnv hwp
              rw [ZeroPeel.denote_store_eq] at hwp
              cases hdv : denoteArg (vsLocal ++ ⟨affIvTy is32, iVal⟩ :: vsOuter) valArg with
              | none => exact absurd (by rw [hdv] at hwp; exact hwp) ZeroPeel.wp_hlt_false
              | some vVal =>
                cases hda : denoteArg (vsLocal ++ ⟨affIvTy is32, iVal⟩ :: vsOuter) addrArg with
                | none => exact absurd (by rw [hdv, hda] at hwp; exact hwp) ZeroPeel.wp_hlt_false
                | some addrA =>
                  rw [hdv, hda] at hwp; dsimp only at hwp; rw [wp_store] at hwp
                  obtain ⟨vb', hdV', hValEq⟩ :=
                    asAff32_correct (argToSymAff_correct hEnv valArg hdv) hv
                  obtain ⟨baseA', oVal', hdB', hdO', hAddrEq⟩ :=
                    matchAddrU32_correct (argToSymAff_correct hEnv addrArg hda) ha
                  rw [hdBase] at hdB'; rw [hdOff] at hdO'; rw [hdVar] at hdV'
                  cases hdB'; cases hdO'; cases hdV'
                  have hAEq : addrA.val = sc.ptr (ZeroPeel.loopVal64 is32 iVal) := hAddrEq
                  have hVEq : vVal.val = sc.valAt (ZeroPeel.loopVal32 is32 iVal) := hValEq
                  exact ⟨hAEq ▸ hwp.1, hAEq ▸ hVEq ▸ hwp.2⟩
            split at hm
            · next hChk =>
              cases hm
              refine ⟨[st], [sc], by simp [st], .cons hMatch .nil, ?_⟩
              intro vsLocal iVal m hEnv hwp
              obtain ⟨hOk1, hNext⟩ := stepOne vsLocal iVal m hEnv hwp
              exact ⟨⟨hOk1, trivial⟩, checkJump0Inc1Aff_wp cont hChk hEnv hNext⟩
            · obtain ⟨tail, streams, hEq, hF2, hCont⟩ :=
                matchAffineBodyTail_spec hCtxV cont hwf htf.2 hm hkNz
              refine ⟨st :: tail, sc :: streams, by simpa [st] using hEq, .cons hMatch hF2, ?_⟩
              intro vsLocal iVal m hEnv hwp
              obtain ⟨hOk1, hNext⟩ := stepOne vsLocal iVal m hEnv hwp
              obtain ⟨hOkRest, hJ⟩ := hCont vsLocal iVal _ hEnv hNext
              exact ⟨⟨hOk1, hOkRest⟩, hJ⟩
      · cases hm
  | .load _ _ _, _, _, _, _, _, _, hm, _ | .call _ _ _ _, _, _, _, _, _, _, hm, _
  | .jnz _ _ _, _, _, _, _, _, _, hm, _ | .jump _ _, _, _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, _, _, hm, _ | .group _ _, _, _, _, _, _, _, hm, _ => by
    dsimp only [matchAffineBodyTail] at hm; cases hm

public theorem matchAffineBody_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {D : List (List Ty)} {vsOuter : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × Cont ts)} (hCtxV : CtxTypes GOuter vsOuter)
    {is32 isLt : Bool} {bnd : Arg K (affIvTy is32)} {JLoop : Cont [affIvTy is32]} :
    (body : TFlat rs) → {GLocal : List Ty} → {env : Array SymAff} →
    {stores : List AffStoreSpec} →
    SymAffEnvWf GOuter GLocal env →
    body.wfCheck (GLocal ++ affIvTy is32 :: GOuter) D = true →
    matchAffineBody is32 env body = some (affBoundEq is32 isLt bnd, stores) →
    ∃ (bndA : Arg Val (affIvTy is32)) (streams : List AffStream),
      denoteArg vsOuter bnd = some bndA ∧
      ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) streams stores ∧
      ∀ (vsLocal : List ((t : Ty) × Val t)) (iVal : Val (affIvTy is32)) (m : Mem 64),
        SymAffEnvMatch vsOuter is32 iVal vsLocal env →
        ZeroPeel.cmpBoundOk is32 isLt iVal bndA.val →
        wp Γ Q X (denote Val Cont body
          (vsLocal ++ ⟨affIvTy is32, iVal⟩ :: vsOuter) (⟨[affIvTy is32], JLoop⟩ :: ls)) m →
        AffScalarChainOk m (ZeroPeel.loopVal64 is32 iVal) (ZeroPeel.loopVal32 is32 iVal) streams ∧
        JLoop (ZeroPeel.incLoopVal is32 iVal, ())
          (applyAffScalarChain m (ZeroPeel.loopVal64 is32 iVal)
            (ZeroPeel.loopVal32 is32 iVal) streams)
  | .let_ op k, GLocal, env, stores, hwf, htf, hm => by
    rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchAffineBody] at hm
    split at hm
    · have hk := htf.2; rw [ZeroPeel.pushTypes_append] at hk
      obtain ⟨bndA, streams, hdBnd, hF2, hBody⟩ :=
        matchAffineBody_spec hCtxV k (evalSymAff_wf hwf op htf.1) hk hm
      refine ⟨bndA, streams, hdBnd, hF2, fun vsLocal iVal m hEnv hcmp hwp => ?_⟩
      rw [ZeroPeel.denote_let_eq] at hwp
      split at hwp
      · next valArgs hda =>
        rw [wp_let] at hwp
        obtain ⟨res, hP, hm'⟩ := evalSymAff_wp hEnv op hda hwp
        rw [ZeroPeel.pushTup_append_assoc] at hP
        exact hBody (pushTup res vsLocal) iVal m hm' hcmp hP
      · exact False.elim (ZeroPeel.wp_hlt_false hwp)
    · cases hm
  | .jnz c t e, GLocal, env, stores, hwf, htf, hm => by
    rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchAffineBody] at hm
    cases hc : argToSymAff is32 env c with
    | cmpU32 isLt' bnd' =>
      rw [hc] at hm
      cases is32 with
      | false => cases hm
      | true =>
        dsimp only at hm
        cases ht : matchAffineBodyTail true env [] t with
        | none => rw [ht] at hm; cases hm
        | some sts =>
          rw [ht] at hm; dsimp only at hm
          by_cases hall : sts.all (fun s => s.k != 0#32) = true
          · rw [ite_eq_left hall] at hm; cases hm
            have hkNz : ∀ s ∈ stores, s.k ≠ 0#32 := by
              rw [List.all_eq_true] at hall; intro s hs; exact bne_iff_ne.mp (hall s hs)
            obtain ⟨tail, streams, hEq, hF2, hTail⟩ :=
              matchAffineBodyTail_spec hCtxV t hwf htf.1.2 ht hkNz
            simp only [List.reverse_nil, List.nil_append] at hEq; subst hEq
            have hcb : SymAffOuterOk GOuter (argToSymAff true env c) := argToSymAff_wf hwf htf.1.1
            rw [hc] at hcb
            obtain ⟨bndA, hdB⟩ :=
              Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hcb)
            refine ⟨bndA, streams, hdB, hF2, fun vsLocal iVal m hEnv hcmp hwp => ?_⟩
            rw [ZeroPeel.denote_jnz_eq] at hwp
            cases hdc : denoteArg (vsLocal ++ ⟨affIvTy true, iVal⟩ :: vsOuter) c with
            | none => exact absurd (by rw [hdc] at hwp; exact hwp) ZeroPeel.wp_hlt_false
            | some cA =>
              rw [hdc] at hwp
              have hRel := argToSymAff_correct hEnv c hdc; rw [hc] at hRel
              rcases hRel with ⟨_, bndA', hdB', hEqC⟩
              rw [hdB] at hdB'; cases hdB'
              have hcTrue : cA.val = true := by
                have hce := ZeroPeel.sigma_val_eq hEqC
                dsimp only [ZeroPeel.cmpBoundOk] at hcmp
                rw [hce]; dsimp only [ZeroPeel.loopVal32]
                cases isLt <;>
                  simpa [CmpOp.evalBits, BitVec.ult, BitVec.ule,
                    BitVec.lt_def, BitVec.le_def] using hcmp
              rw [wp_jnz] at hwp
              have hwpT : wp Γ Q X (denote Val Cont t (vsLocal ++ ⟨affIvTy true, iVal⟩ :: vsOuter)
                  (⟨[affIvTy true], JLoop⟩ :: ls)) m := by simpa [hcTrue] using hwp
              exact hTail vsLocal iVal m hEnv hwpT
          · rw [ite_eq_right hall] at hm; cases hm
    | cmpU64 isLt' bnd' =>
      rw [hc] at hm
      cases is32 with
      | true => cases hm
      | false =>
        dsimp only at hm
        cases ht : matchAffineBodyTail false env [] t with
        | none => rw [ht] at hm; cases hm
        | some sts =>
          rw [ht] at hm; dsimp only at hm
          by_cases hall : sts.all (fun s => s.k != 0#32) = true
          · rw [ite_eq_left hall] at hm; cases hm
            have hkNz : ∀ s ∈ stores, s.k ≠ 0#32 := by
              rw [List.all_eq_true] at hall; intro s hs; exact bne_iff_ne.mp (hall s hs)
            obtain ⟨tail, streams, hEq, hF2, hTail⟩ :=
              matchAffineBodyTail_spec hCtxV t hwf htf.1.2 ht hkNz
            simp only [List.reverse_nil, List.nil_append] at hEq; subst hEq
            have hcb : SymAffOuterOk GOuter (argToSymAff false env c) := argToSymAff_wf hwf htf.1.1
            rw [hc] at hcb
            obtain ⟨bndA, hdB⟩ :=
              Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hcb)
            refine ⟨bndA, streams, hdB, hF2, fun vsLocal iVal m hEnv hcmp hwp => ?_⟩
            rw [ZeroPeel.denote_jnz_eq] at hwp
            cases hdc : denoteArg (vsLocal ++ ⟨affIvTy false, iVal⟩ :: vsOuter) c with
            | none => exact absurd (by rw [hdc] at hwp; exact hwp) ZeroPeel.wp_hlt_false
            | some cA =>
              rw [hdc] at hwp
              have hRel := argToSymAff_correct hEnv c hdc; rw [hc] at hRel
              rcases hRel with ⟨_, bndA', hdB', hEqC⟩
              rw [hdB] at hdB'; cases hdB'
              have hcTrue : cA.val = true := by
                have hce := ZeroPeel.sigma_val_eq hEqC
                dsimp only [ZeroPeel.cmpBoundOk] at hcmp
                rw [hce]; dsimp only [ZeroPeel.loopVal64]
                cases isLt <;>
                  simpa [CmpOp.evalBits, BitVec.ult, BitVec.ule,
                    BitVec.lt_def, BitVec.le_def] using hcmp
              rw [wp_jnz] at hwp
              have hwpT : wp Γ Q X (denote Val Cont t (vsLocal ++ ⟨affIvTy false, iVal⟩ :: vsOuter)
                  (⟨[affIvTy false], JLoop⟩ :: ls)) m := by simpa [hcTrue] using hwp
              exact hTail vsLocal iVal m hEnv hwpT
          · rw [ite_eq_right hall] at hm; cases hm
    | loopI | loopZext64 | aff32 _ _ _ | outer64 _ | outer32 _ | const64 _ | const32 _
    | add64 _ _ | shlConst64 _ _ | other =>
      rw [hc] at hm; cases hm
  | .load _ _ _, _, _, _, _, _, hm | .store _ _ _, _, _, _, _, _, hm
  | .call _ _ _ _, _, _, _, _, _, hm | .jump _ _, _, _, _, _, _, hm
  | .ret _, _, _, _, _, _, hm | .exit _ _, _, _, _, _, _, hm
  | .hlt, _, _, _, _, _, hm | .group _ _, _, _, _, _, _, hm => by
    dsimp only [matchAffineBody] at hm; cases hm

/-! ## Section 3: Byte Packing, Carry-Free `affStep64`, & `runAffScalarMem_step` -/

private theorem toBytes_add (a b : Nat) (x : Nat) :
    Int.toBytes (a + b) (x : Int) =
      Int.toBytes a (x : Int) ++ Int.toBytes b ((x / 256 ^ a : Nat) : Int) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp only [Int.toBytes]
    congr 1
    have hd : ((x : Int) / 256) = ((x / 256 : Nat) : Int) := by omega
    rw [hd, ih (x / 256), Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rfl

private theorem toBytes_add_mul (a b x y : Nat) (hx : x < 2 ^ (8 * a)) :
    Int.toBytes (a + b) ((x + 2 ^ (8 * a) * y : Nat) : Int) =
      Int.toBytes a (x : Int) ++ Int.toBytes b (y : Int) := by
  have hp : 256 ^ a = 2 ^ (8 * a) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [toBytes_add, hp]
  congr 1
  · rw [← Int.toBytes_emod a ((x + 2 ^ (8 * a) * y : Nat) : Int), ← Int.toBytes_emod a (x : Int)]
    congr 1
    simp only [Int.take]
    have hpz : ((2 ^ (8 * a) : Nat) : Int) = (2 : Int) ^ (8 * a) := by push_cast; rfl
    rw [← hpz]
    push_cast
    rw [Int.add_mul_emod_self_left]
  · have hd : (x + 2 ^ (8 * a) * y) / 2 ^ (8 * a) = y := by
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx]; omega
    rw [hd]

private theorem nat_lor_two_mul (a b : Nat) :
    a ||| (2 * b) = 2 * ((a / 2) ||| b) + a % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (2 * b) / 2 = b := by omega
    have h2 : (2 * ((a / 2) ||| b) + a % 2) / 2 = (a / 2) ||| b := by omega
    rw [h1, h2, Nat.testBit_or]

private theorem nat_lor_shiftLeft (k x y : Nat) (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + 2 ^ k * y := by
  induction k generalizing x y with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    have hsh : y <<< (k + 1) = 2 * (y <<< k) := by rw [Nat.shiftLeft_succ, Nat.mul_comm]
    rw [hsh, nat_lor_two_mul, ih (x / 2) y (by rw [Nat.pow_succ] at hx; omega)]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    omega

private theorem toBytes_bv_mod {n m : Nat} (hm : 8 * m ≤ n) (x : BitVec n) :
    Int.toBytes m x.toInt = Int.toBytes m (x.toNat : Int) := by
  rw [← Int.toBytes_emod m x.toInt, ← Int.toBytes_emod m (x.toNat : Int)]
  congr 1
  simp only [Int.take]
  have hc := BitVec.toInt_eq_toNat_cond x
  have hd : ((2 : Int) ^ (8 * m)) ∣ ((2 ^ n : Nat) : Int) := by
    refine ⟨(2 : Int) ^ (n - 8 * m), ?_⟩
    have h1 : (2 : Int) ^ (8 * m) * (2 : Int) ^ (n - 8 * m) = (2 : Int) ^ n := by
      rw [← Int.pow_add, Nat.add_sub_cancel' hm]
    exact_mod_cast h1.symm
  split at hc
  · rw [hc]
  · rw [hc]
    obtain ⟨q, hq⟩ := hd
    have heq : (x.toNat : Int) - ((2 ^ n : Nat) : Int) =
        (x.toNat : Int) + (-q) * ((2 : Int) ^ (8 * m)) := by
      rw [hq, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_comm q]
    rw [heq, Int.add_mul_emod_self_right]

private theorem pair64_toNat (lo hi : BitVec 32) :
    (lo.setWidth 64 ||| (hi.setWidth 64 <<< 32)).toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
  have hPowLt : (2 ^ 32 : Nat) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hlo : (lo.setWidth 64).toNat = lo.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans lo.isLt hPowLt)]
  have hhi : (hi.setWidth 64).toNat = hi.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt hPowLt)]
  have hsh : (hi.setWidth 64).toNat <<< 32 = 2 ^ 32 * hi.toNat := by
    rw [hhi, Nat.shiftLeft_eq, Nat.mul_comm]
  have hlt : (hi.setWidth 64).toNat <<< 32 < 2 ^ 64 := by
    rw [hsh]
    calc 2 ^ 32 * hi.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hi.isLt (by decide)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hlt, hlo,
    nat_lor_shiftLeft 32 lo.toNat (hi.setWidth 64).toNat lo.isLt, hhi]

private theorem toBytes_pair64 (lo hi : BitVec 32) :
    Int.toBytes 8 (lo.setWidth 64 ||| (hi.setWidth 64 <<< 32)).toInt =
      Int.toBytes 4 lo.toInt ++ Int.toBytes 4 hi.toInt := by
  rw [toBytes_bv_mod (n := 64) (m := 8) (by decide), pair64_toNat,
    toBytes_bv_mod (n := 32) (m := 4) (by decide) lo,
    toBytes_bv_mod (n := 32) (m := 4) (by decide) hi]
  exact toBytes_add_mul 4 4 lo.toNat hi.toNat lo.isLt

private theorem affStep64_toNat (k : BitVec 32) (hk2 : 2 * k.toNat < 2 ^ 32) :
    (affStep64 k).toNat = 2 * k.toNat + 2 ^ 32 * (2 * k.toNat) := by
  dsimp only [affStep64]
  rw [BitVec.or_comm, pair64_toNat]
  have h2k : (2#32 * k).toNat = 2 * k.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; simp [Nat.mod_eq_of_lt hk2]
  rw [h2k]

public theorem affPairAt_add_step64 (s : AffStream) (v : BitVec 32)
    (hk2 : 2 * s.k.toNat < 2 ^ 32) (hNoWrap : v.toNat + 2 * s.k.toNat < 2 ^ 32) :
    s.pairAt v + affStep64 s.k = s.pairAt (v + 2#32 * s.k) := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [AffStream.pairAt]
  rw [BitVec.toNat_add, pair64_toNat, pair64_toNat, affStep64_toNat s.k hk2]
  have h2k : (2#32 * s.k).toNat = 2 * s.k.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; simp [Nat.mod_eq_of_lt hk2]
  have hLo : (v + 2#32 * s.k).toNat = v.toNat + 2 * s.k.toNat := by
    rw [BitVec.toNat_add, h2k, Nat.mod_eq_of_lt hNoWrap]
  have hHi : (v + 2#32 * s.k + s.k).toNat = ((v + s.k).toNat + 2 * s.k.toNat) % 2 ^ 32 := by
    rw [BitVec.add_assoc, BitVec.add_comm (2#32 * s.k) s.k, ← BitVec.add_assoc,
      BitVec.toNat_add, h2k]
  rw [hLo, hHi]
  have hMod : ((v + s.k).toNat + 2 * s.k.toNat) =
      2 ^ 32 * (((v + s.k).toNat + 2 * s.k.toNat) / 2 ^ 32) +
        ((v + s.k).toNat + 2 * s.k.toNat) % 2 ^ 32 :=
    (Nat.div_add_mod _ _).symm
  have hPow64 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by rw [← Nat.pow_add]
  have hSum : (v.toNat + 2 ^ 32 * (v + s.k).toNat) + (2 * s.k.toNat + 2 ^ 32 * (2 * s.k.toNat)) =
      (v.toNat + 2 * s.k.toNat + 2 ^ 32 * (((v + s.k).toNat + 2 * s.k.toNat) % 2 ^ 32)) +
        (((v + s.k).toNat + 2 * s.k.toNat) / 2 ^ 32) * 2 ^ 64 := by
    let hi := (v + s.k).toNat
    calc (v.toNat + 2 ^ 32 * hi) + (2 * s.k.toNat + 2 ^ 32 * (2 * s.k.toNat))
        = (v.toNat + 2 * s.k.toNat) + 2 ^ 32 * (hi + 2 * s.k.toNat) := by
          rw [Nat.mul_add]; omega
      _ = (v.toNat + 2 * s.k.toNat) +
            2 ^ 32 * (2 ^ 32 * ((hi + 2 * s.k.toNat) / 2 ^ 32) +
              (hi + 2 * s.k.toNat) % 2 ^ 32) := by rw [← hMod]
      _ = (v.toNat + 2 * s.k.toNat + 2 ^ 32 * ((hi + 2 * s.k.toNat) % 2 ^ 32)) +
            ((hi + 2 * s.k.toNat) / 2 ^ 32) * 2 ^ 64 := by
          rw [Nat.mul_add, ← Nat.mul_assoc, hPow64, Nat.mul_comm (2 ^ 64)]; omega
  have hLt64 : v.toNat + 2 * s.k.toNat + 2 ^ 32 * (((v + s.k).toNat + 2 * s.k.toNat) % 2 ^ 32) <
      2 ^ 64 := by
    have hM := Nat.mod_lt ((v + s.k).toNat + 2 * s.k.toNat) (by decide : 0 < 2 ^ 32)
    have hMul : 2 ^ 32 * (((v + s.k).toNat + 2 * s.k.toNat) % 2 ^ 32) ≤ 2 ^ 32 * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  rw [hSum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLt64]

public theorem affStream_valAt_add (s : AffStream) (x step : BitVec 32) :
    s.valAt (x + step) = s.valAt x + s.k * step := by
  dsimp only [AffStream.valAt]
  rw [BitVec.mul_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, Nat.mod_add_mod]
  exact congrArg (· % 2 ^ 32) (by omega)

private theorem affStream_valAt_succ (s : AffStream) (x : BitVec 32) :
    s.valAt (x + 1#32) = s.valAt x + s.k := by
  simpa using affStream_valAt_add s x 1#32

@[expose] public def ByteDisj (a : BitVec 64) (lenA : Nat) (b : BitVec 64) (lenB : Nat) : Prop :=
  lenA ≤ 2 ^ 64 ∧ lenB ≤ 2 ^ 64 ∧
  ∀ j1 < lenA, ∀ j2 < lenB, a + BitVec.ofNat 64 j1 ≠ b + BitVec.ofNat 64 j2

public theorem byteDisj_symm {a : BitVec 64} {lenA : Nat} {b : BitVec 64} {lenB : Nat}
    (h : ByteDisj a lenA b lenB) : ByteDisj b lenB a lenA :=
  ⟨h.2.1, h.1, fun j2 hj2 j1 hj1 heq => h.2.2 j1 hj1 j2 hj2 heq.symm⟩

public theorem byteDisj_sub {a : BitVec 64} {lenA : Nat} {b : BitVec 64} {lenB : Nat}
    (h : ByteDisj a lenA b lenB) {offA subA offB subB : Nat}
    (hA : offA + subA ≤ lenA) (hB : offB + subB ≤ lenB) :
    ByteDisj (a + BitVec.ofNat 64 offA) subA (b + BitVec.ofNat 64 offB) subB := by
  have h1 := h.1; have h2 := h.2.1
  refine ⟨by omega, by omega, fun j1 hj1 j2 hj2 heq => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at heq
  exact h.2.2 (offA + j1) (by omega) (offB + j2) (by omega) heq

public theorem byteDisj_of_intervals {loA : BitVec 64} {totA : Nat}
    {loB : BitVec 64} {totB : Nat}
    (hNoA : loA.toNat + totA < 2 ^ 64) (hNoB : loB.toNat + totB < 2 ^ 64)
    (hSep : loA.toNat + totA ≤ loB.toNat ∨ loB.toNat + totB ≤ loA.toNat) :
    ByteDisj loA totA loB totB := by
  refine ⟨by omega, by omega, fun j1 hj1 j2 hj2 heq => ?_⟩
  have h1 : (loA + BitVec.ofNat 64 j1).toNat = loA.toNat + j1 := by
    have hlt1 : j1 < 2 ^ 64 := by omega
    have hlt2 : loA.toNat + j1 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have h2 : (loB + BitVec.ofNat 64 j2).toNat = loB.toNat + j2 := by
    have hlt1 : j2 < 2 ^ 64 := by omega
    have hlt2 : loB.toNat + j2 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hNat := congrArg BitVec.toNat heq
  rw [h1, h2] at hNat
  omega

public theorem storeBytes_preserves_dom (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (hmem : ∀ j < bs.length, (m.get? (a + BitVec.ofNat 64 j)).isSome = true) (q : BitVec 64) :
    ((m.storeBytes a bs).get? q).isSome = (m.get? q).isSome := by
  simp only [mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  by_cases hkb : q ∈ bs.At a
  · obtain ⟨j, hj, rfl⟩ := (mem_At_iff bs a q).1 hkb
    have hm := hmem j hj
    rw [Std.ExtHashMap.get?_eq_getElem?] at hm
    cases hk1 : m[a + BitVec.ofNat 64 j]? with
    | none => simp [hk1] at hm
    | some _ => simp
  · rw [Std.ExtHashMap.getElem?_eq_none hkb, Option.none_or]

private theorem storeMem_preserves_dom (m : Mem 64) (t : Ty) (a : BitVec 64) (v : Val t)
    (hOk : storeOk m t a) (q : BitVec 64) :
    ((storeMem m t a v).get? q).isSome = (m.get? q).isSome := by
  rw [ZeroPeel.storeOk_iff_forall_mem] at hOk
  rw [ZeroPeel.storeMem_eq_storeBytes]
  exact storeBytes_preserves_dom m a _ (by simpa [Int.toBytes_length] using hOk) q

public theorem affScalarChainOk_preserves_dom (i64Val : BitVec 64) (i32Val : BitVec 32) :
    (ss : List AffStream) → (m : Mem 64) → AffScalarChainOk m i64Val i32Val ss →
    (∀ q, ((applyAffScalarChain m i64Val i32Val ss).get? q).isSome = (m.get? q).isSome) ∧
    (∀ s ∈ ss, storeOk m i32 (s.ptr i64Val))
  | [], _, _ => ⟨fun _ => rfl, fun _ h => nomatch h⟩
  | s :: rest, m, ⟨hOk, hRest⟩ => by
    let m1 := storeMem m i32 (s.ptr i64Val) (s.valAt i32Val)
    have hDom1 : ∀ q, (m1.get? q).isSome = (m.get? q).isSome :=
      storeMem_preserves_dom m i32 (s.ptr i64Val) (s.valAt i32Val) hOk
    obtain ⟨hDomR, hOkR⟩ := affScalarChainOk_preserves_dom i64Val i32Val rest m1 hRest
    refine ⟨fun q => (hDomR q).trans (hDom1 q), fun x hx => ?_⟩
    cases hx with
    | head => exact hOk
    | tail _ ht =>
      exact (ZeroPeel.storeOk_storeMem_iff m i32 (s.ptr i64Val) (s.valAt i32Val) hOk i32
        (x.ptr i64Val)).1 (hOkR x ht)

public theorem storeBytes_comm_disjoint (m : Mem 64) (a : BitVec 64) (bs1 : List UInt8)
    (b : BitVec 64) (bs2 : List UInt8) (hDisj : ByteDisj a bs1.length b bs2.length) :
    (m.storeBytes a bs1).storeBytes b bs2 = (m.storeBytes b bs2).storeBytes a bs1 := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  simp only [mem_storeBytes_def, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  by_cases hk1 : k ∈ bs1.At a
  · obtain ⟨j1, hj1, rfl⟩ := (mem_At_iff bs1 a k).1 hk1
    have hk2 : a + BitVec.ofNat 64 j1 ∉ bs2.At b := by
      intro hm
      obtain ⟨j2, hj2, heq⟩ := (mem_At_iff bs2 b _).1 hm
      exact hDisj.2.2 j1 hj1 j2 hj2 heq
    rw [Std.ExtHashMap.getElem?_eq_none hk2]
    cases (bs1.At a)[a + BitVec.ofNat 64 j1]? <;> cases m[a + BitVec.ofNat 64 j1]? <;> rfl
  · rw [Std.ExtHashMap.getElem?_eq_none hk1]
    cases (bs2.At b)[k]? <;> cases m[k]? <;> rfl

@[expose] public def AffStream.wideBytes (s : AffStream) (i32Init : BitVec 32) :
    Nat → List UInt8
  | 0 => []
  | k + 1 =>
    s.wideBytes i32Init k ++ Int.toBytes 4 (s.valAt (i32Init + BitVec.ofNat 32 k)).toInt

public theorem AffStream.wideBytes_length (s : AffStream) (i32Init : BitVec 32) :
    (k : Nat) → (s.wideBytes i32Init k).length = 4 * k
  | 0 => rfl
  | k + 1 => by
    dsimp only [AffStream.wideBytes]
    rw [List.length_append, s.wideBytes_length i32Init k, Int.toBytes_length]; omega

private theorem AffStream.wideBytes_add (s : AffStream) (i32Init : BitVec 32) (a : Nat) :
    (b : Nat) →
      s.wideBytes i32Init (a + b) =
        s.wideBytes i32Init a ++ s.wideBytes (i32Init + BitVec.ofNat 32 a) b
  | 0 => by simp [AffStream.wideBytes]
  | b + 1 => by
    rw [Nat.add_succ]; dsimp only [AffStream.wideBytes]
    rw [s.wideBytes_add i32Init a b, List.append_assoc,
      BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem AffStream.wideBytes_two (s : AffStream) (i32Init : BitVec 32) :
    s.wideBytes i32Init 2 =
      Int.toBytes 4 (s.valAt i32Init).toInt ++ Int.toBytes 4 (s.valAt i32Init + s.k).toInt := by
  dsimp only [AffStream.wideBytes]
  rw [List.nil_append, BitVec.add_zero, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    affStream_valAt_succ]

private theorem AffStream.pairBytes_eq_pair64 (s : AffStream) (v : BitVec 32) :
    Int.toBytes 8 (s.pairAt v).toInt =
      Int.toBytes 4 v.toInt ++ Int.toBytes 4 (v + s.k).toInt :=
  toBytes_pair64 v (v + s.k)

@[expose] public def AffStream.pairBytesSeq (s : AffStream) (v : BitVec 32) : Nat → List UInt8
  | 0 => []
  | r + 1 =>
    Int.toBytes 8 (s.pairAt v).toInt ++ s.pairBytesSeq (v + 2#32 * s.k) r

public theorem AffStream.pairBytesSeq_length (s : AffStream) (v : BitVec 32) :
    (r : Nat) → (s.pairBytesSeq v r).length = 8 * r
  | 0 => rfl
  | r + 1 => by
    dsimp only [AffStream.pairBytesSeq]
    rw [List.length_append, Int.toBytes_length, s.pairBytesSeq_length (v + 2#32 * s.k) r]; omega

public theorem AffStream.pairBytesSeq_eq_wideBytes (s : AffStream) (i32Init : BitVec 32) :
    (u : Nat) → s.pairBytesSeq (s.valAt i32Init) u = s.wideBytes i32Init (2 * u)
  | 0 => rfl
  | u + 1 => by
    dsimp only [AffStream.pairBytesSeq]
    rw [s.pairBytes_eq_pair64, ← s.wideBytes_two i32Init,
      show s.valAt i32Init + 2#32 * s.k = s.valAt (i32Init + 2#32) from by
        rw [affStream_valAt_add, BitVec.mul_comm],
      s.pairBytesSeq_eq_wideBytes (i32Init + 2#32) u,
      show 2 * (u + 1) = 2 + 2 * u by omega, s.wideBytes_add i32Init 2 (2 * u)]

@[expose] public def applyAffWideStreamsMem (m : Mem 64) (i64Init : BitVec 64) (i32Init : BitVec 32)
    (k : Nat) : List AffStream → Mem 64
  | [] => m
  | s :: rest =>
    let m1 := m.storeBytes (s.ptr i64Init) (s.wideBytes i32Init k)
    applyAffWideStreamsMem m1 i64Init i32Init k rest

private theorem applyAffWideStreamsMem_zero (m : Mem 64) (i64Init : BitVec 64)
    (i32Init : BitVec 32) :
    (ss : List AffStream) → applyAffWideStreamsMem m i64Init i32Init 0 ss = m
  | [] => rfl
  | s :: rest => by
    dsimp only [applyAffWideStreamsMem, AffStream.wideBytes]
    rw [ZeroPeel.storeBytes_nil]
    exact applyAffWideStreamsMem_zero m i64Init i32Init rest

private theorem applyAffWideStreamsMem_preserves_dom (i64Init : BitVec 64) (i32Init : BitVec 32)
    (k : Nat) :
    (ss : List AffStream) → (m : Mem 64) →
    (∀ s ∈ ss, ∀ j < 4 * k, (m.get? (s.ptr i64Init + BitVec.ofNat 64 j)).isSome = true) →
    ∀ q, ((applyAffWideStreamsMem m i64Init i32Init k ss).get? q).isSome = (m.get? q).isSome
  | [], _, _, _ => rfl
  | s :: rest, m, hMem, q => by
    dsimp only [applyAffWideStreamsMem]
    have hBsLen : (s.wideBytes i32Init k).length = 4 * k := s.wideBytes_length i32Init k
    have hS : ∀ j < (s.wideBytes i32Init k).length,
        (m.get? (s.ptr i64Init + BitVec.ofNat 64 j)).isSome = true := by
      intro j hj; rw [hBsLen] at hj; exact hMem s (List.Mem.head _) j hj
    have hDom1 : ∀ p, ((m.storeBytes (s.ptr i64Init) (s.wideBytes i32Init k)).get? p).isSome =
        (m.get? p).isSome :=
      storeBytes_preserves_dom m (s.ptr i64Init) _ hS
    have hRest : ∀ r ∈ rest, ∀ j < 4 * k,
        ((m.storeBytes (s.ptr i64Init) (s.wideBytes i32Init k)).get?
          (r.ptr i64Init + BitVec.ofNat 64 j)).isSome = true := by
      intro r hr j hj; rw [hDom1]; exact hMem r (List.Mem.tail _ hr) j hj
    exact (applyAffWideStreamsMem_preserves_dom i64Init i32Init k rest _ hRest q).trans (hDom1 q)

private theorem storeBytes_comm_affWideStreams (i64Init : BitVec 64) (i32Init : BitVec 32)
    (k : Nat) (a : BitVec 64) (bs : List UInt8) (m : Mem 64) :
    (rest : List AffStream) →
    (∀ s ∈ rest, ByteDisj a bs.length (s.ptr i64Init) (4 * k)) →
    (applyAffWideStreamsMem m i64Init i32Init k rest).storeBytes a bs =
      applyAffWideStreamsMem (m.storeBytes a bs) i64Init i32Init k rest
  | [], _ => rfl
  | s :: rest, hDisj => by
    dsimp only [applyAffWideStreamsMem]
    have hS := hDisj s (List.Mem.head _)
    have hBsLen : (s.wideBytes i32Init k).length = 4 * k := s.wideBytes_length i32Init k
    rw [storeBytes_comm_affWideStreams i64Init i32Init k a bs _ rest
      (fun x hx => hDisj x (List.Mem.tail _ hx))]
    rw [storeBytes_comm_disjoint m _ _ a bs (byteDisj_symm (by rw [← hBsLen] at hS; exact hS))]

public theorem affStream_ptr_add (s : AffStream) (i64Init : BitVec 64) (k : Nat) :
    s.ptr (i64Init + BitVec.ofNat 64 k) = s.ptr i64Init + BitVec.ofNat 64 (4 * k) := by
  dsimp only [AffStream.ptr]
  have h1 : (i64Init + BitVec.ofNat 64 k) + s.oVal = (i64Init + s.oVal) + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k) s.oVal, ← BitVec.add_assoc]
  rw [h1, ZeroPeel.bv64_shl_add, ZeroPeel.bv64_ofNat_shl,
    show k * 2 ^ 2 = 4 * k by omega, BitVec.add_assoc]

private theorem applyAffScalarChain_after_wideStreams (i64Init : BitVec 64) (i32Init : BitVec 32)
    (k : Nat) (m : Mem 64) :
    (ss : List AffStream) →
    ss.Pairwise (fun a b => ByteDisj (a.ptr i64Init) (4 * (k + 1)) (b.ptr i64Init) (4 * (k + 1))) →
    4 * (k + 1) ≤ 2 ^ 64 →
    applyAffScalarChain (applyAffWideStreamsMem m i64Init i32Init k ss)
      (i64Init + BitVec.ofNat 64 k) (i32Init + BitVec.ofNat 32 k) ss =
      applyAffWideStreamsMem m i64Init i32Init (k + 1) ss
  | [], _, _ => rfl
  | s :: rest, hPair, hBnd => by
    rw [List.pairwise_cons] at hPair
    dsimp only [applyAffScalarChain, applyAffWideStreamsMem]
    have hBsK : (s.wideBytes i32Init k).length = 4 * k := s.wideBytes_length i32Init k
    have hPtr := affStream_ptr_add s i64Init k
    rw [ZeroPeel.storeMem_eq_storeBytes]
    have hSubA : 4 * k + 4 ≤ 4 * (k + 1) := by omega
    have hDisjRest : ∀ r ∈ rest, ByteDisj (s.ptr (i64Init + BitVec.ofNat 64 k))
        (Int.toBytes (i32 : Ty).bytes
          ((toBits i32 (s.valAt (i32Init + BitVec.ofNat 32 k))).setWidth
            (8 * i32.bytes)).toInt).length
        (r.ptr i64Init) (4 * k) := by
      intro r hr
      rw [hPtr, Int.toBytes_length, show i32.bytes = 4 from rfl]
      have hSubB : 0 + 4 * k ≤ 4 * (k + 1) := by omega
      have hD := byteDisj_sub (offA := 4 * k) (subA := 4) (offB := 0) (subB := 4 * k)
        (hPair.1 r hr) hSubA hSubB
      simpa [BitVec.add_zero] using hD
    change applyAffScalarChain ((applyAffWideStreamsMem
        (m.storeBytes (s.ptr i64Init) (s.wideBytes i32Init k)) i64Init i32Init k rest).storeBytes
        (s.ptr (i64Init + BitVec.ofNat 64 k)) _)
      (i64Init + BitVec.ofNat 64 k) (i32Init + BitVec.ofNat 32 k) rest = _
    rw [storeBytes_comm_affWideStreams i64Init i32Init k _ _ _ rest hDisjRest]
    rw [hPtr, show 4 * k = (s.wideBytes i32Init k).length from hBsK.symm]
    rw [ZeroPeel.storeBytes_append _ _ _ _ (by rw [hBsK, Int.toBytes_length]; omega)]
    have hWbSucc : s.wideBytes i32Init k ++
        Int.toBytes i32.bytes ((toBits i32 (s.valAt (i32Init + BitVec.ofNat 32 k))).setWidth
          (8 * i32.bytes)).toInt = s.wideBytes i32Init (k + 1) := by
      have hSW : ((toBits i32 (s.valAt (i32Init + BitVec.ofNat 32 k))).setWidth 32) =
          s.valAt (i32Init + BitVec.ofNat 32 k) := by
        apply BitVec.eq_of_toNat_eq
        simp [toBits]
      dsimp only [AffStream.wideBytes]; rw [show i32.bytes = 4 from rfl,
        show 8 * 4 = 32 from rfl, hSW]
    rw [hWbSucc]
    exact applyAffScalarChain_after_wideStreams i64Init i32Init k _ rest hPair.2 hBnd

private theorem bvW_setWidth64_add {w : Nat} (hw : w = 32 ∨ w = 64)
    (iVal bndVal : BitVec w) (k : Nat) (hk : iVal.toNat + k ≤ bndVal.toNat) :
    ZeroPeel.bv64OfW (iVal + BitVec.ofNat w k) = ZeroPeel.bv64OfW iVal + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have hltW : iVal.toNat + k < 2 ^ w := Nat.lt_of_le_of_lt hk bndVal.isLt
  have hlt64 : iVal.toNat + k < 2 ^ 64 := by rcases hw with rfl | rfl <;> omega
  have hkW : k < 2 ^ w := by omega
  have hk64 : k < 2 ^ 64 := by omega
  have hIV64 : iVal.toNat < 2 ^ 64 := by rcases hw with rfl | rfl <;> omega
  dsimp only [ZeroPeel.bv64OfW]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hkW, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hltW,
    Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hIV64]

public theorem bvW_setWidth32_add {w : Nat} (hw : w = 32 ∨ w = 64)
    (iVal bndVal : BitVec w) (k : Nat) (hk : iVal.toNat + k ≤ bndVal.toNat) :
    (iVal + BitVec.ofNat w k).setWidth 32 = iVal.setWidth 32 + BitVec.ofNat 32 k := by
  rcases hw with rfl | rfl
  · rfl
  · have hlt64 : iVal.toNat + k < 2 ^ 64 := Nat.lt_of_le_of_lt hk bndVal.isLt
    have hk64 : k < 2 ^ 64 := by omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hlt64, Nat.add_mod_mod, Nat.mod_add_mod]

public theorem runAffScalarMem_step_w {w : Nat} (hw : w = 32 ∨ w = 64)
    {JLoop : Cont [.bits w]} {ss : List AffStream} {bndVal : BitVec w}
    (hStep : ∀ (i' : BitVec w) (m' : Mem 64),
      i'.toNat < bndVal.toNat → JLoop (i', ()) m' →
      AffScalarChainOk m' (ZeroPeel.bv64OfW i') (i'.setWidth 32) ss ∧
      JLoop (i' + BitVec.ofNat w 1, ())
        (applyAffScalarChain m' (ZeroPeel.bv64OfW i') (i'.setWidth 32) ss))
    (iVal : BitVec w) (m : Mem 64) (hJ : JLoop (iVal, ()) m) :
    (k : Nat) → k ≤ bndVal.toNat - iVal.toNat →
    4 * k ≤ 2 ^ 64 →
    ss.Pairwise (fun a b => ByteDisj (a.ptr (ZeroPeel.bv64OfW iVal)) (4 * k)
      (b.ptr (ZeroPeel.bv64OfW iVal)) (4 * k)) →
    (∀ s ∈ ss, ∀ j < k, storeOk m i32
      (s.ptr (ZeroPeel.bv64OfW iVal) + BitVec.ofNat 64 (4 * j))) ∧
    JLoop (iVal + BitVec.ofNat w k, ())
      (applyAffWideStreamsMem m (ZeroPeel.bv64OfW iVal) (iVal.setWidth 32) k ss)
  | 0, _, _, _ => ⟨fun _ _ _ hj => by omega, by
      rw [applyAffWideStreamsMem_zero, BitVec.add_zero]; exact hJ⟩
  | k + 1, hk, hBnd, hPair => by
    have hk' : k ≤ bndVal.toNat - iVal.toNat := by omega
    have hBnd' : 4 * k ≤ 2 ^ 64 := by omega
    have hPair' : ss.Pairwise (fun a b => ByteDisj (a.ptr (ZeroPeel.bv64OfW iVal))
        (4 * k) (b.ptr (ZeroPeel.bv64OfW iVal)) (4 * k)) := by
      refine hPair.imp (fun {a b} h => ?_)
      have hSub := byteDisj_sub (offA := 0) (subA := 4 * k) (offB := 0) (subB := 4 * k) h
        (by omega) (by omega)
      rwa [BitVec.add_zero, BitVec.add_zero] at hSub
    obtain ⟨hOkPrev, hJk⟩ := runAffScalarMem_step_w hw hStep iVal m hJ k hk' hBnd' hPair'
    have hltW : iVal.toNat + k < 2 ^ w := by have := bndVal.isLt; omega
    have hkW : k < 2 ^ w := by omega
    have hiK : (iVal + BitVec.ofNat w k).toNat < bndVal.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkW, Nat.mod_eq_of_lt hltW]
      omega
    obtain ⟨hOkCur, hJNext⟩ := hStep (iVal + BitVec.ofNat w k) _ hiK hJk
    have hMapped : ∀ s ∈ ss, ∀ j < 4 * k,
        (m.get? (s.ptr (ZeroPeel.bv64OfW iVal) + BitVec.ofNat 64 j)).isSome = true := by
      intro s hs j hj
      have hq : j / 4 < k := by omega
      have hr : j % 4 < 4 := by omega
      have hMem := (ZeroPeel.storeOk_iff_forall_mem m i32 (s.ptr (ZeroPeel.bv64OfW iVal) +
        BitVec.ofNat 64 (4 * (j / 4)))).1
        (hOkPrev s hs (j / 4) hq) (j % 4) hr
      have hSplit : 4 * (j / 4) + j % 4 = j := by omega
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, hSplit] at hMem
    have hDomEq : ∀ q,
        ((applyAffWideStreamsMem m (ZeroPeel.bv64OfW iVal) (iVal.setWidth 32) k ss).get? q).isSome =
          (m.get? q).isSome :=
      applyAffWideStreamsMem_preserves_dom _ _ k ss m hMapped
    have hL64 : ZeroPeel.bv64OfW (iVal + BitVec.ofNat w k) =
        ZeroPeel.bv64OfW iVal + BitVec.ofNat 64 k :=
      bvW_setWidth64_add hw iVal bndVal k (by omega)
    have hL32 : (iVal + BitVec.ofNat w k).setWidth 32 = iVal.setWidth 32 + BitVec.ofNat 32 k :=
      bvW_setWidth32_add hw iVal bndVal k (by omega)
    rw [hL64, hL32] at hOkCur hJNext
    obtain ⟨_, hOkEach⟩ := affScalarChainOk_preserves_dom _ _ ss _ hOkCur
    refine ⟨fun s hs j hj => ?_, ?_⟩
    · by_cases hjLt : j < k
      · exact hOkPrev s hs j hjLt
      · have hjEq : j = k := by omega
        subst hjEq
        have hCur := hOkEach s hs
        rw [affStream_ptr_add] at hCur
        rw [ZeroPeel.storeOk_iff_forall_mem] at hCur ⊢
        intro b hb; rw [← hDomEq]; exact hCur b hb
    · rw [applyAffScalarChain_after_wideStreams (ZeroPeel.bv64OfW iVal)
        (iVal.setWidth 32) k m ss hPair hBnd] at hJNext
      have hSucc : (iVal + BitVec.ofNat w k) + BitVec.ofNat w 1 =
          iVal + BitVec.ofNat w (k + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rwa [hSucc] at hJNext

end ZeroPeelAffine

end LeanQbe.T
