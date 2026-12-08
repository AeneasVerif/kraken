module

public import LeanQbe.T.ZeroPeelAffine
public import LeanQbe.T.ZeroPeelUnroll2Lemmas0
public import LeanQbe.T.ZeroPeelLemmas4a
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import Kraken.Mem

/-!
# Soundness Helpers for `LeanQbe.T.ZeroPeelUnroll2` (Part 1: `Sym2` Semantics & Generic `4×` Unroll)

Proves:
1. `Sym2Rel` / `Sym2EnvMatch` concrete value soundness (`argToSym2_correct`, `evalSym2Op_wp`,
   `totalPure_let_wp_step2`).
2. `stripJnzTrue` / `stripJnzFalse` WP stepping for `matchCountedBody2`, `matchScan4Body`, and
   `matchPrefixSum4Body`.
3. Shared 2-parameter bottom-tested `do-while` tail refinement (`mkDoWhileTail2_wp`) and
   order-preserving `u×` chain unrolling (`mkUnrollWrapper2_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace ZeroPeelUnroll2

/-! ## Section 1: Concrete 2-Param Value Helpers & `Sym2Rel` / `Sym2EnvMatch` -/

@[expose] public def mkPairVal (w : Nat) (tAcc : Ty) :
    (ivIsSecond : Bool) → BitVec w → Val tAcc → Tup Val (pairSig w tAcc ivIsSecond)
  | false, iv, acc => (iv, acc, ())
  | true, iv, acc => (acc, iv, ())

@[expose] public def getPairIvVal (w : Nat) (tAcc : Ty) :
    (ivIsSecond : Bool) → Tup Val (pairSig w tAcc ivIsSecond) → BitVec w
  | false, (iv, _, ()) => iv
  | true, (_, iv, ()) => iv

@[expose] public def getPairAccVal (w : Nat) (tAcc : Ty) :
    (ivIsSecond : Bool) → Tup Val (pairSig w tAcc ivIsSecond) → Val tAcc
  | false, (_, acc, ()) => acc
  | true, (acc, _, ()) => acc

public theorem mkPairVal_eta (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (xs : Tup Val (pairSig w tAcc ivIsSecond)) :
    mkPairVal w tAcc ivIsSecond (getPairIvVal w tAcc ivIsSecond xs)
      (getPairAccVal w tAcc ivIsSecond xs) = xs := by
  cases ivIsSecond with
  | false => rcases xs with ⟨iv, acc, u⟩; cases u; rfl
  | true => rcases xs with ⟨acc, iv, u⟩; cases u; rfl

public theorem denoteArgs_mkPairTup {vs : List ((t : Ty) × Val t)} (w : Nat) (tAcc : Ty)
    (ivIsSecond : Bool) {iv : Arg K (.bits w)} {acc : Arg K tAcc}
    {ivA : Arg Val (.bits w)} {accA : Arg Val tAcc}
    (hiv : denoteArg vs iv = some ivA) (hacc : denoteArg vs acc = some accA) :
    ∃ pA, denoteArgs vs (mkPairTup w tAcc ivIsSecond iv acc) = some pA ∧
      vals pA = mkPairVal w tAcc ivIsSecond ivA.val accA.val := by
  cases ivIsSecond with
  | false =>
    refine ⟨(ivA, accA, ()), ?_, rfl⟩
    dsimp only [mkPairTup]; rw [denoteArgs_pair_eq, hiv, hacc]
  | true =>
    refine ⟨(accA, ivA, ()), ?_, rfl⟩
    dsimp only [mkPairTup]; rw [denoteArgs_pair_eq, hacc, hiv]

public theorem denoteArg_getPairIv {vs : List ((t : Ty) × Val t)} (w : Nat) (tAcc : Ty)
    (ivIsSecond : Bool) {args : Tup (Arg K) (pairSig w tAcc ivIsSecond)}
    {pA : Tup (Arg Val) (pairSig w tAcc ivIsSecond)}
    (h : denoteArgs vs args = some pA) :
    denoteArg vs (getPairIv w tAcc ivIsSecond args) =
      some (.var (getPairIvVal w tAcc ivIsSecond (vals pA))) ∨
    ∃ a : Arg Val (.bits w), denoteArg vs (getPairIv w tAcc ivIsSecond args) = some a ∧
      a.val = getPairIvVal w tAcc ivIsSecond (vals pA) := by
  right
  cases ivIsSecond with
  | false =>
    rcases args with ⟨a0, a1, u⟩; cases u
    rw [denoteArgs_pair_eq] at h
    cases h0 : denoteArg vs a0 with
    | none => rw [h0] at h; cases h
    | some v0 =>
      rw [h0] at h
      cases h1 : denoteArg vs a1 with
      | none => rw [h1] at h; cases h
      | some v1 => rw [h1] at h; cases h; exact ⟨v0, h0, rfl⟩
  | true =>
    rcases args with ⟨a0, a1, u⟩; cases u
    rw [denoteArgs_pair_eq] at h
    cases h0 : denoteArg vs a0 with
    | none => rw [h0] at h; cases h
    | some v0 =>
      rw [h0] at h
      cases h1 : denoteArg vs a1 with
      | none => rw [h1] at h; cases h
      | some v1 => rw [h1] at h; cases h; exact ⟨v1, h1, rfl⟩

public theorem denoteArg_getPairIv_val {vs : List ((t : Ty) × Val t)} (w : Nat) (tAcc : Ty)
    (ivIsSecond : Bool) {args : Tup (Arg K) (pairSig w tAcc ivIsSecond)}
    {pA : Tup (Arg Val) (pairSig w tAcc ivIsSecond)}
    (h : denoteArgs vs args = some pA) :
    ∃ a : Arg Val (.bits w), denoteArg vs (getPairIv w tAcc ivIsSecond args) = some a ∧
      a.val = getPairIvVal w tAcc ivIsSecond (vals pA) := by
  rcases denoteArg_getPairIv w tAcc ivIsSecond h with h1 | h2
  · exact ⟨_, h1, rfl⟩
  · exact h2

public theorem castTy_self {V : Ty → Type} : ∀ (t : Ty) (v : V t), castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => by dsimp only [castTy]; rw [dite_eq_left rfl]
  | .float _, _ => by dsimp only [castTy]; rw [dite_eq_left rfl]
  | .pair a b, _ => by
    dsimp only [castTy]
    rw [tyDecEq_self a, tyDecEq_self b]

public theorem denoteArg_pairIvIdx {w : Nat} {tAcc : Ty} {ivIsSecond : Bool}
    (vsLocal vsRest : List ((t : Ty) × Val t)) (iv : BitVec w) (acc : Val tAcc) :
    denoteArg (vsLocal ++ pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsRest)
      (.var (pairIvIdx vsLocal.length ivIsSecond)) = some (.var (t := .bits w) iv) := by
  cases ivIsSecond with
  | false =>
    have hPush : pushTup (mkPairVal w tAcc false iv acc) vsRest =
        ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: vsRest := rfl
    have hGet : listGet? (vsLocal ++ ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: vsRest)
        (vsLocal.length + 1) = some ⟨.bits w, iv⟩ := by
      rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega)]
      have h1 : vsLocal.length + 1 - vsLocal.length = 1 := by omega
      rw [h1]; rfl
    rw [hPush]; simp only [pairIvIdx, Bool.false_eq_true, ↓reduceIte, denoteArg, lookupV]
    rw [hGet]; dsimp only; rw [castTy_self]
  | true =>
    have hPush : pushTup (mkPairVal w tAcc true iv acc) vsRest =
        ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: vsRest := rfl
    have hGet : listGet? (vsLocal ++ ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: vsRest)
        vsLocal.length = some ⟨.bits w, iv⟩ := by
      rw [listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [hPush]; simp only [pairIvIdx, ↓reduceIte, denoteArg, lookupV]
    rw [hGet]; dsimp only; rw [castTy_self]

public theorem denoteArg_pairAccIdx {w : Nat} {tAcc : Ty} {ivIsSecond : Bool}
    (vsLocal vsRest : List ((t : Ty) × Val t)) (iv : BitVec w) (acc : Val tAcc) :
    denoteArg (vsLocal ++ pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsRest)
      (.var (pairAccIdx vsLocal.length ivIsSecond)) = some (.var (t := tAcc) acc) := by
  cases ivIsSecond with
  | false =>
    have hPush : pushTup (mkPairVal w tAcc false iv acc) vsRest =
        ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: vsRest := rfl
    have hGet : listGet? (vsLocal ++ ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: vsRest)
        vsLocal.length = some ⟨tAcc, acc⟩ := by
      rw [listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [hPush]; simp only [pairAccIdx, Bool.false_eq_true, ↓reduceIte, denoteArg, lookupV]
    rw [hGet]; dsimp only; rw [castTy_self]
  | true =>
    have hPush : pushTup (mkPairVal w tAcc true iv acc) vsRest =
        ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: vsRest := rfl
    have hGet : listGet? (vsLocal ++ ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: vsRest)
        (vsLocal.length + 1) = some ⟨tAcc, acc⟩ := by
      rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega)]
      have h1 : vsLocal.length + 1 - vsLocal.length = 1 := by omega
      rw [h1]; rfl
    rw [hPush]; simp only [pairAccIdx, ↓reduceIte, denoteArg, lookupV]
    rw [hGet]; dsimp only; rw [castTy_self]

public theorem isTotalPureOp_eq : ∀ {as rs : List Ty} (c : OpCode as rs),
    ZeroPeelUnroll2.isTotalPureOp c = ZeroPeel.isTotalPureOp c
  | _, _, .copy _ | _, _, .add _ | _, _, .sub _ | _, _, .mul _ | _, _, .neg _
  | _, _, .shl _ | _, _, .lshr _ | _, _, .ashr _ | _, _, .rotl _ | _, _, .rotr _
  | _, _, .and _ | _, _, .or _ | _, _, .xor _ | _, _, .not _
  | _, _, .ternlog _ _ | _, _, .fshl _ | _, _, .fshr _
  | _, _, .clz _ | _, _, .cls _ | _, _, .rbit _ | _, _, .ctz _ | _, _, .popcnt _
  | _, _, .cmp _ _ _ _ | _, _, .select _ | _, _, .blend _ _ _ | _, _, .ofBool _
  | _, _, .zext _ _ | _, _, .sext _ _ | _, _, .trunc _ _
  | _, _, .addc _ | _, _, .subb _ | _, _, .umulw _ | _, _, .smulw _
  | _, _, .udiv0 _ | _, _, .sdiv0 _ | _, _, .mkpair _ _ | _, _, .unpair _ _
  | _, _, .bswap _ | _, _, .udiv _ | _, _, .sdiv _ | _, _, .urem _ | _, _, .srem _
  | _, _, .bitcast _ _ _ | _, _, .shufd _ _ | _, _, .shufb _ | _, _, .alignr _ _
  | _, _, .blendw _ _ | _, _, .sha256rnds2 | _, _, .sha256msg1 | _, _, .sha256msg2
  | _, _, .fadd _ | _, _, .fsub _ | _, _, .fmul _ | _, _, .fdiv _ | _, _, .ffma _
  | _, _, .fsqrt _ | _, _, .fneg _ | _, _, .fabs _ | _, _, .fcmp _ _ _ _
  | _, _, .fptoui _ _ | _, _, .fptosi _ _ | _, _, .uitofp _ _ | _, _, .sitofp _ _
  | _, _, .fcvt _ _ | _, _, .prefetch _ | _, _, .urem0 _ | _, _, .srem0 _ => rfl

public theorem opCode_wp_totalPure2_det {as rs : List Ty} (code : OpCode as rs)
    (htot : ZeroPeelUnroll2.isTotalPureOp code = true) (xs : Tup Val as) (P : Tup Val rs → Prop)
    (h : code.wp xs P) : ∃ v : Tup Val rs, ∀ Q : Tup Val rs → Prop, Q v ↔ code.wp xs Q := by
  obtain ⟨v, hv⟩ := opCode_wp_totalPure_det code (by rw [← isTotalPureOp_eq]; exact htot) xs P h
  exact ⟨v, fun Q => ⟨(hv Q).1, (hv Q).2⟩⟩

public theorem wp_let_op1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {t : Ty}
    (code : OpCode [t] ts) (a : Arg K t) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op1 code a) k) vs ls) m =
      match denoteArg vs a with
      | some va => code.wp (va.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | none => False := by
  rw [denote_let_eq]; dsimp only [op1]; rw [denoteArgs_singleton_eq]
  cases denoteArg vs a <;> rfl

public theorem wp_let_op2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {t1 t2 : Ty}
    (code : OpCode [t1, t2] ts) (a : Arg K t1) (b : Arg K t2) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op2 code a b) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b with
      | some va, some vb =>
        code.wp (va.val, vb.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _ => False := by
  rw [denote_let_eq]; dsimp only [op2]; rw [denoteArgs_pair_eq]
  cases denoteArg vs a <;> cases denoteArg vs b <;> rfl

/-- Evaluate optional outer `i64` offset to a concrete `BitVec 64` (`0` when `none`). -/
@[expose] public def offVal2 (vsOuter : List ((t : Ty) × Val t)) :
    Option (Arg K i64) → Option (BitVec 64)
  | none => some 0#64
  | some off => (denoteArg vsOuter off).map Arg.val

/-- Concrete `u32` element byte address `(base + disp) + ((iv64 + off?) <<< 2)`. -/
@[expose] public def scanElemAddr (baseVal baseDisp offVal iv64 : BitVec 64) : BitVec 64 :=
  (baseVal + baseDisp) + ((iv64 + offVal) <<< 2)

/-- Relational semantics of `Sym2` against outer scope `vsOuter`, loop IV `iVal`, accumulator
`accVal`, and initial memory `m0` (for loaded `u32` values). -/
@[expose] public def Sym2Rel (vsOuter : List ((t : Ty) × Val t)) (m0 : Mem 64) (is32 : Bool)
    (tAcc : Ty) (iVal : BitVec (if is32 then 32 else 64)) (accVal : Val tAcc) :
    Sym2 → (t : Ty) × Val t → Prop
  | .iv, tv => tv = ⟨.bits (if is32 then 32 else 64), iVal⟩
  | .acc, tv => tv = ⟨tAcc, accVal⟩
  | .ivZext64, tv => is32 = true ∧ tv = ⟨i64, iVal.setWidth 64⟩
  | .outer64 idx0, tv =>
    ∃ a : Arg Val i64, denoteArg vsOuter (.var idx0) = some a ∧ tv = ⟨i64, a.val⟩
  | .outer32 idx0, tv =>
    ∃ a : Arg Val i32, denoteArg vsOuter (.var idx0) = some a ∧ tv = ⟨i32, a.val⟩
  | .const64 c, tv => tv = ⟨i64, c⟩
  | .const32 c, tv => tv = ⟨i32, c⟩
  | .add64 a b, tv =>
    ∃ va vb : BitVec 64,
      Sym2Rel vsOuter m0 is32 tAcc iVal accVal a ⟨i64, va⟩ ∧
      Sym2Rel vsOuter m0 is32 tAcc iVal accVal b ⟨i64, vb⟩ ∧
      tv = ⟨i64, va + vb⟩
  | .add32 a b, tv =>
    ∃ va vb : BitVec 32,
      Sym2Rel vsOuter m0 is32 tAcc iVal accVal a ⟨i32, va⟩ ∧
      Sym2Rel vsOuter m0 is32 tAcc iVal accVal b ⟨i32, vb⟩ ∧
      tv = ⟨i32, va + vb⟩
  | .shlConst64 a s, tv =>
    ∃ va : BitVec 64,
      Sym2Rel vsOuter m0 is32 tAcc iVal accVal a ⟨i64, va⟩ ∧ tv = ⟨i64, va <<< s⟩
  | .cmpU32 isLt bnd, tv =>
    is32 = true ∧ ∃ bndA : Arg Val i32,
      denoteArg vsOuter bnd = some bndA ∧
      let iv32 : BitVec 32 := iVal.setWidth 32
      tv = ⟨.bool, if isLt then decide (iv32 < bndA.val) else decide (iv32 ≤ bndA.val)⟩
  | .cmpU64 isLt bnd, tv =>
    is32 = false ∧ ∃ bndA : Arg Val i64,
      denoteArg vsOuter bnd = some bndA ∧
      let iv64 : BitVec 64 := iVal.setWidth 64
      tv = ⟨.bool, if isLt then decide (iv64 < bndA.val) else decide (iv64 ≤ bndA.val)⟩
  | .loadedU32 bArg disp o?, tv =>
    ∃ (bA : Arg Val i64) (oVal : BitVec 64) (v : BitVec 32),
      denoteArg vsOuter bArg = some bA ∧ offVal2 vsOuter o? = some oVal ∧
      loadVal m0 i32 (scanElemAddr bA.val disp oVal (iVal.setWidth 64)) = some v ∧
      tv = ⟨i32, v⟩
  | .eqLoadedU32 bArg disp o? tgt, tv =>
    ∃ (bA : Arg Val i64) (oVal : BitVec 64) (tgtA : Arg Val i32) (v : BitVec 32),
      denoteArg vsOuter bArg = some bA ∧ offVal2 vsOuter o? = some oVal ∧
      denoteArg vsOuter tgt = some tgtA ∧
      loadVal m0 i32 (scanElemAddr bA.val disp oVal (iVal.setWidth 64)) = some v ∧
      tv = ⟨.bool, decide (v = tgtA.val)⟩
  | .accOrEqU32 bArg disp o? tgt, tv =>
    ∃ (accB : Bool) (bA : Arg Val i64) (oVal : BitVec 64)
      (tgtA : Arg Val i32) (v : BitVec 32),
      (⟨tAcc, accVal⟩ : (t : Ty) × Val t) = ⟨.bool, accB⟩ ∧
      denoteArg vsOuter bArg = some bA ∧ offVal2 vsOuter o? = some oVal ∧
      denoteArg vsOuter tgt = some tgtA ∧
      loadVal m0 i32 (scanElemAddr bA.val disp oVal (iVal.setWidth 64)) = some v ∧
      tv = ⟨.bool, accB || decide (v = tgtA.val)⟩
  | .accAddLoadedU32 bArg disp o?, tv =>
    ∃ (acc32 : BitVec 32) (bA : Arg Val i64) (oVal : BitVec 64) (v : BitVec 32),
      (⟨tAcc, accVal⟩ : (t : Ty) × Val t) = ⟨i32, acc32⟩ ∧
      denoteArg vsOuter bArg = some bA ∧ offVal2 vsOuter o? = some oVal ∧
      loadVal m0 i32 (scanElemAddr bA.val disp oVal (iVal.setWidth 64)) = some v ∧
      tv = ⟨i32, acc32 + v⟩
  | .other, _ => True

@[expose] public def Sym2EnvMatch (vsOuter : List ((t : Ty) × Val t)) (m0 : Mem 64)
    (is32 : Bool) (tAcc : Ty) (iVal : BitVec (if is32 then 32 else 64)) (accVal : Val tAcc)
    (vsLocal : List ((t : Ty) × Val t)) (env : Array Sym2) : Prop :=
  env.size = vsLocal.length ∧
  ∀ (k : Nat) (hk : k < vsLocal.length),
    Sym2Rel vsOuter m0 is32 tAcc iVal accVal env[env.size - 1 - k]! vsLocal[k]

public theorem sym2EnvMatch_empty {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc} :
    Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal [] #[] :=
  ⟨rfl, fun _ hk => by simp at hk⟩

public theorem sym2EnvMatch_push1 {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym2} {s : Sym2} {tv : (t : Ty) × Val t}
    (hm : Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal vsLocal env)
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s tv) :
    Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal (tv :: vsLocal) (env.push s) := by
  have hLen := hm.1
  refine ⟨by simp [hLen], fun k hk => ?_⟩
  cases k with
  | zero =>
    have hIdx : (env.push s).size - 1 - 0 = env.size := by simp
    rw [hIdx, getElem!_pos _ _ (by simp), Array.getElem_push_eq]; exact hs
  | succ k' =>
    have hk' : k' < vsLocal.length := Nat.lt_of_succ_lt_succ hk
    have hLt : env.size - 1 - k' < env.size := by omega
    have hIdx : (env.push s).size - 1 - (k' + 1) = env.size - 1 - k' := by simp; omega
    rw [hIdx, getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt hLt]
    have hOld := hm.2 k' hk'
    rwa [getElem!_pos env (env.size - 1 - k') hLt] at hOld

public theorem sym2EnvMatch_push_other {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc} :
    ∀ {ts : List Ty} {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym2},
      Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal vsLocal env →
      ∀ (res : Tup Val ts) (sy : List Sym2),
        sy.length = ts.length → (∀ s ∈ sy, s = .other) →
        Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal (pushTup res vsLocal) (env ++ sy.toArray)
  | [], _, env, hm, (), [], _, _ => by
    rw [pushTup_nil_eq]
    have heq : env ++ ([] : List Sym2).toArray = env := by apply Array.toList_inj.mp; simp
    rw [heq]; exact hm
  | _ :: _, _, env, hm, (r, res), s :: sy, hlen, hoth => by
    have hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨_, r⟩ := by
      rw [hoth s (List.Mem.head _)]; trivial
    have hApp : env ++ (s :: sy).toArray = (env.push s) ++ sy.toArray := by
      apply Array.toList_inj.mp; simp
    rw [pushTup_cons_eq, hApp]
    exact sym2EnvMatch_push_other (sym2EnvMatch_push1 hm hs) res sy (Nat.succ.inj hlen)
      (fun x hx => hoth x (List.Mem.tail _ hx))

public theorem argToSym2_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 ivIsSecond : Bool} {tAcc : Ty}
    {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym2}
    (hm : Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal vsLocal env)
    {t : Ty} (a : Arg K t) {valA : Arg Val t}
    (hd : denoteArg (vsLocal ++ pushTup (mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond
      iVal accVal) vsOuter) a = some valA) :
    Sym2Rel vsOuter m0 is32 tAcc iVal accVal (argToSym2 is32 ivIsSecond tAcc env a) ⟨t,
      valA.val⟩ := by
  cases a with
  | imm c =>
    cases hd
    cases t with
    | bits w =>
      by_cases h64 : w = 64
      · subst h64; rfl
      · by_cases h32 : w = 32
        · subst h32; rfl
        · have hOth : argToSym2 is32 ivIsSecond tAcc env (t := .bits w) (.imm c) = .other := by
            cases w with
            | zero => rfl
            | succ w' =>
              have h64' : w' ≠ 63 := fun h => h64 (by omega)
              have h32' : w' ≠ 31 := fun h => h32 (by omega)
              simp [argToSym2, h64', h32']
          rw [hOth]; trivial
    | _ => trivial
  | var idx =>
    dsimp only [K] at idx
    rw [argToSym2_var]; dsimp only
    have hLen := hm.1
    by_cases h1 : idx < env.size
    · rw [ite_eq_left h1]
      have hlt : idx < vsLocal.length := by omega
      dsimp only [denoteArg, lookupV] at hd
      rw [listGet?_eq_getElem?, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hd
      dsimp only at hd
      have hRel := hm.2 idx hlt
      cases hEqT : vsLocal[idx] with
      | mk t' v' =>
        rw [hEqT] at hd hRel
        cases hCast : castTy t' t v' with
        | none => rw [hCast] at hd; cases hd
        | some v'' =>
          rw [hCast] at hd; cases hd
          have hEqTT : t' = t := by
            cases t' <;> cases t <;> simp [castTy] at hCast
            · rfl
            · rename_i w1 w2; obtain ⟨hw, _⟩ := hCast; subst hw; rfl
            · rename_i f1 f2; obtain ⟨hf, _⟩ := hCast; subst hf; rfl
            · rename_i a1 b1 a2 b2
              cases hda : tyDecEq a1 a2 with
              | isFalse _ => simp [hda] at hCast
              | isTrue ha =>
                subst ha
                cases hdb : tyDecEq b1 b2 with
                | isFalse _ => simp [hda, hdb] at hCast
                | isTrue hb => subst hb; rfl
          subst hEqTT; rw [castTy_self] at hCast; cases hCast; exact hRel
    · rw [ite_eq_right h1]
      by_cases h2 : idx = pairIvIdx env.size ivIsSecond
      · simp only [h2, beq_self_eq_true, ↓reduceIte]
        by_cases htIv : ((is32 && t == i32) || (!is32 && t == i64)) = true
        · rw [ite_eq_left htIv]
          have htEq : t = .bits (if is32 then 32 else 64) := by
            cases is32 <;> simp at htIv <;> exact htIv
          subst htEq
          have hIv := denoteArg_pairIvIdx vsLocal vsOuter iVal accVal
            (w := if is32 then 32 else 64) (tAcc := tAcc) (ivIsSecond := ivIsSecond)
          rw [← hLen] at hIv; rw [h2, hIv] at hd; cases hd; rfl
        · rw [ite_eq_right htIv]; trivial
      · have h2f : (idx == pairIvIdx env.size ivIsSecond) = false := beq_false_of_ne h2
        rw [ite_eq_right (by simp [h2f])]
        by_cases h3 : idx = pairAccIdx env.size ivIsSecond
        · simp only [h3, beq_self_eq_true, ↓reduceIte]
          by_cases htAcc : t = tAcc
          · subst htAcc; simp only [beq_self_eq_true, ↓reduceIte]
            have hAcc := denoteArg_pairAccIdx vsLocal vsOuter iVal accVal
              (w := if is32 then 32 else 64) (tAcc := t) (ivIsSecond := ivIsSecond)
            rw [← hLen] at hAcc; rw [h3, hAcc] at hd; cases hd; rfl
          · have htf : (t == tAcc) = false := beq_false_of_ne htAcc
            rw [ite_eq_right (by simp [htf])]; trivial
        · have h3f : (idx == pairAccIdx env.size ivIsSecond) = false := beq_false_of_ne h3
          rw [ite_eq_right (by simp [h3f])]
          by_cases h4 : env.size + 2 ≤ idx
          · rw [ite_eq_left h4]
            have hOuter : denoteArg vsOuter (.var (idx - (env.size + 2))) = some valA := by
              dsimp only [denoteArg, lookupV] at hd ⊢
              rw [listGet?_eq_getElem?] at hd ⊢
              cases ivIsSecond with
              | false =>
                dsimp only [mkPairVal, pushTup] at hd
                rw [List.getElem?_append_right (by omega)] at hd
                have hSub : idx - vsLocal.length = (idx - (env.size + 2)) + 2 := by omega
                rw [hSub] at hd; exact hd
              | true =>
                dsimp only [mkPairVal, pushTup] at hd
                rw [List.getElem?_append_right (by omega)] at hd
                have hSub : idx - vsLocal.length = (idx - (env.size + 2)) + 2 := by omega
                rw [hSub] at hd; exact hd
            by_cases ht64 : t = i64
            · subst ht64; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨valA, hOuter, rfl⟩
            · have ht64f : (t == i64) = false := beq_false_of_ne ht64
              rw [ite_eq_right (by simp [ht64f])]
              by_cases ht32 : t = i32
              · subst ht32; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨valA, hOuter, rfl⟩
              · have ht32f : (t == i32) = false := beq_false_of_ne ht32
                rw [ite_eq_right (by simp [ht32f])]; trivial
          · rw [ite_eq_right h4]; trivial

public theorem sym2ToOuter64_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 64} {a : Arg K i64}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i64, v⟩)
    (hm : sym2ToOuter64 s = some a) :
    ∃ aV : Arg Val i64, denoteArg vsOuter a = some aV ∧ aV.val = v := by
  cases s with
  | outer64 idx0 =>
    simp only [sym2ToOuter64, Option.some.injEq] at hm; subst hm
    obtain ⟨aV, hda, heq⟩ := hs; exact ⟨aV, hda, (sigma_val_eq heq).symm⟩
  | const64 c =>
    simp only [sym2ToOuter64, Option.some.injEq] at hm; subst hm
    exact ⟨.imm c, rfl, (sigma_val_eq hs).symm⟩
  | _ => simp [sym2ToOuter64] at hm

public theorem sym2ToOuter32_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 32} {a : Arg K i32}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i32, v⟩)
    (hm : sym2ToOuter32 s = some a) :
    ∃ aV : Arg Val i32, denoteArg vsOuter a = some aV ∧ aV.val = v := by
  cases s with
  | outer32 idx0 =>
    simp only [sym2ToOuter32, Option.some.injEq] at hm; subst hm
    obtain ⟨aV, hda, heq⟩ := hs; exact ⟨aV, hda, (sigma_val_eq heq).symm⟩
  | const32 c =>
    simp only [sym2ToOuter32, Option.some.injEq] at hm; subst hm
    exact ⟨.imm c, rfl, (sigma_val_eq hs).symm⟩
  | _ => simp [sym2ToOuter32] at hm

public theorem sym2ToBaseDisp_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 64} {bArg : Arg K i64} {disp : BitVec 64}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i64, v⟩)
    (hm : sym2ToBaseDisp s = some (bArg, disp)) :
    ∃ bA : Arg Val i64, denoteArg vsOuter bArg = some bA ∧ bA.val + disp = v := by
  cases s with
  | outer64 idx0 =>
    simp only [sym2ToBaseDisp, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm; obtain ⟨aV, hda, heq⟩ := hs
    exact ⟨aV, hda, by rw [BitVec.add_zero]; exact (sigma_val_eq heq).symm⟩
  | const64 c =>
    simp only [sym2ToBaseDisp, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨.imm c, rfl, by rw [BitVec.add_zero]; exact (sigma_val_eq hs).symm⟩
  | add64 x y =>
    obtain ⟨vx, vy, hx, hy, heq⟩ := hs
    have hv := sigma_val_eq heq
    cases x <;> cases y <;> simp only [sym2ToBaseDisp, Option.some.injEq, Prod.mk.injEq] at hm
    case outer64.const64 =>
      obtain ⟨rfl, rfl⟩ := hm; obtain ⟨aV, hda, hxe⟩ := hx
      exact ⟨aV, hda, by rw [← sigma_val_eq hxe, ← sigma_val_eq hy, ← hv]⟩
    case const64.outer64 =>
      obtain ⟨rfl, rfl⟩ := hm; obtain ⟨aV, hda, hye⟩ := hy
      exact ⟨aV, hda, by rw [← sigma_val_eq hye, ← sigma_val_eq hx, BitVec.add_comm, ← hv]⟩
    all_goals cases hm
  | _ => simp [sym2ToBaseDisp] at hm

public theorem matchIdxOff_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 64} {o? : Option (Arg K i64)}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i64, v⟩)
    (hm : matchIdxOff is32 s = some o?) :
    ∃ oVal : BitVec 64, offVal2 vsOuter o? = some oVal ∧ iVal.setWidth 64 + oVal = v := by
  cases s with
  | ivZext64 =>
    cases is32 with
    | false => simp [matchIdxOff] at hm
    | true =>
      simp only [matchIdxOff, ↓reduceIte, Option.some.injEq] at hm; subst hm
      exact ⟨0#64, rfl, by rw [BitVec.add_zero]; exact (sigma_val_eq hs.2).symm⟩
  | iv =>
    cases is32 with
    | true => simp [matchIdxOff] at hm
    | false =>
      simp only [matchIdxOff, Bool.not_false, ↓reduceIte, Option.some.injEq] at hm; subst hm
      have hv := sigma_val_eq hs
      refine ⟨0#64, rfl, ?_⟩
      change iVal.setWidth 64 + 0#64 = v
      have hsw : iVal.setWidth 64 = iVal := rfl
      rw [BitVec.add_zero, hsw]; exact hv.symm
  | add64 a b =>
    obtain ⟨va, vb, ha, hb, heq⟩ := hs
    have hv := sigma_val_eq heq
    cases is32 with
    | true =>
      cases a <;> cases b <;> simp only [matchIdxOff, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        Option.map_eq_some_iff] at hm
      case ivZext64.outer64 | ivZext64.const64 =>
        obtain ⟨o, ho, rfl⟩ := hm
        obtain ⟨oA, hdo, hov⟩ := sym2ToOuter64_correct hb ho
        exact ⟨oA.val, by simp [offVal2, hdo], by rw [← sigma_val_eq ha.2, hov, hv]⟩
      case outer64.ivZext64 | const64.ivZext64 =>
        obtain ⟨o, ho, rfl⟩ := hm
        obtain ⟨oA, hdo, hov⟩ := sym2ToOuter64_correct ha ho
        exact ⟨oA.val, by simp [offVal2, hdo], by rw [← sigma_val_eq hb.2, hov, BitVec.add_comm,
          hv]⟩
      all_goals (first | (obtain ⟨_, ho, _⟩ := hm; simp [sym2ToOuter64] at ho) | cases hm)
    | false =>
      cases a <;> cases b <;> simp only [matchIdxOff, ↓reduceIte, Bool.not_false,
        Bool.false_eq_true,
        Option.map_eq_some_iff] at hm
      case iv.outer64 | iv.const64 =>
        obtain ⟨o, ho, rfl⟩ := hm
        obtain ⟨oA, hdo, hov⟩ := sym2ToOuter64_correct hb ho
        refine ⟨oA.val, by simp [offVal2, hdo], ?_⟩
        have hsw : iVal.setWidth 64 = iVal := rfl
        rw [hsw, ← sigma_val_eq ha, hov, hv]
      case outer64.iv | const64.iv =>
        obtain ⟨o, ho, rfl⟩ := hm
        obtain ⟨oA, hdo, hov⟩ := sym2ToOuter64_correct ha ho
        refine ⟨oA.val, by simp [offVal2, hdo], ?_⟩
        have hsw : iVal.setWidth 64 = iVal := rfl
        rw [hsw, ← sigma_val_eq hb, hov, BitVec.add_comm, hv]
      all_goals (first | (obtain ⟨_, ho, _⟩ := hm; simp [sym2ToOuter64] at ho) | cases hm)
  | _ => simp [matchIdxOff] at hm

public theorem matchAddrU32_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 64} {bArg : Arg K i64} {disp : BitVec 64} {o? : Option (Arg K i64)}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i64, v⟩)
    (hm : matchAddrU32 is32 s = some (bArg, disp, o?)) :
    ∃ (bA : Arg Val i64) (oVal : BitVec 64),
      denoteArg vsOuter bArg = some bA ∧ offVal2 vsOuter o? = some oVal ∧
      scanElemAddr bA.val disp oVal (iVal.setWidth 64) = v := by
  cases s with
  | add64 x y =>
    obtain ⟨vx, vy, hx, hy, heq⟩ := hs
    have hv := sigma_val_eq heq
    dsimp only [matchAddrU32] at hm
    have hCheck : ∀ (p idx : Sym2) (vp vi : BitVec 64),
        Sym2Rel vsOuter m0 is32 tAcc iVal accVal p ⟨i64, vp⟩ →
        Sym2Rel vsOuter m0 is32 tAcc iVal accVal idx ⟨i64, vi⟩ →
        vp + vi = v →
        (match sym2ToBaseDisp p, idx with
          | some (b', d'), .shlConst64 inner 2 =>
            (matchIdxOff is32 inner).map fun of? => (b', d', of?)
          | _, _ => none) = some (bArg, disp, o?) →
        ∃ (bA : Arg Val i64) (oVal : BitVec 64),
          denoteArg vsOuter bArg = some bA ∧ offVal2 vsOuter o? = some oVal ∧
          scanElemAddr bA.val disp oVal (iVal.setWidth 64) = v := by
      intro p idx vp vi hp hi hsum hc
      cases hbd : sym2ToBaseDisp p with
      | none => rw [hbd] at hc; cases hc
      | some bd =>
        rw [hbd] at hc
        cases idx with
        | shlConst64 inner sh =>
          cases sh with
          | zero => cases hc
          | succ s1 =>
            cases s1 with
            | zero => cases hc
            | succ s2 =>
              cases s2 with
              | zero =>
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
                obtain ⟨of', hof, rfl, rfl, rfl⟩ := hc
                obtain ⟨bA, hdb, hbv⟩ := sym2ToBaseDisp_correct hp hbd
                obtain ⟨vIn, hIn, hShEq⟩ := hi
                obtain ⟨oVal, hdo, hov⟩ := matchIdxOff_correct hIn hof
                refine ⟨bA, oVal, hdb, hdo, ?_⟩
                dsimp only [scanElemAddr]
                rw [hbv, hov, ← sigma_val_eq hShEq, hsum]
              | succ _ => cases hc
        | _ => cases hc
    split at hm
    · next r hr => cases hm; exact hCheck x y vx vy hx hy hv.symm hr
    · exact hCheck y x vy vx hy hx (by rw [BitVec.add_comm]; exact hv.symm) hm
  | _ => simp [matchAddrU32] at hm

public theorem matchInc1Sym2_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec (if is32 then 32 else 64)}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨.bits (if is32 then 32 else 64), v⟩)
    (hm : matchInc1Sym2 is32 s = true) :
    v = iVal + BitVec.ofNat (if is32 then 32 else 64) 1 := by
  unfold matchInc1Sym2 at hm
  split at hm
  · subst hm
    obtain ⟨va, vb, ha, hb, heq⟩ := hs
    rw [sigma_val_eq heq, sigma_val_eq ha, sigma_val_eq hb]; rfl
  · subst hm
    obtain ⟨va, vb, ha, hb, heq⟩ := hs
    rw [sigma_val_eq heq, sigma_val_eq ha, sigma_val_eq hb, BitVec.add_comm]; rfl
  · cases is32 with
    | true => cases hm
    | false =>
      obtain ⟨va, vb, ha, hb, heq⟩ := hs
      rw [sigma_val_eq heq, sigma_val_eq ha, sigma_val_eq hb]; rfl
  · cases is32 with
    | true => cases hm
    | false =>
      obtain ⟨va, vb, ha, hb, heq⟩ := hs
      rw [sigma_val_eq heq, sigma_val_eq ha, sigma_val_eq hb, BitVec.add_comm]; rfl
  · cases hm

public theorem evalSym2Op1_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 ivIsSecond : Bool} {tAcc : Ty}
    {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym2}
    (hm : Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal vsLocal env)
    {t : Ty} (op : Op K [t]) {valArgs : Tup (Arg Val) op.sig}
    (hda : denoteArgs (vsLocal ++ pushTup (mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond
      iVal accVal) vsOuter) op.args = some valArgs)
    {r : Val t} (hwp : op.code.wp (vals valArgs) (fun xs => xs = (r, ())))
    {s : Sym2} (he : evalSym2Op1 is32 ivIsSecond tAcc env op = some s) :
    Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨t, r⟩ := by
  rcases op with ⟨code, args⟩
  cases code with
  | copy =>
    rcases args with ⟨a, u⟩; cases u
    dsimp only [evalSym2Op1] at he
    rw [denoteArgs_singleton_eq] at hda
    cases ha : denoteArg _ a with
    | none => rw [ha] at hda; cases hda
    | some aV =>
      rw [ha] at hda; cases hda
      dsimp only [OpCode.wp, vals] at hwp; cases hwp
      have hr := argToSym2_correct hm a ha
      by_cases h64 : t = i64
      · subst h64; simp only [↓reduceDIte, Option.some.injEq] at he; subst he; exact hr
      · rw [dite_eq_right h64] at he
        by_cases h32 : t = i32
        · subst h32; simp only [↓reduceDIte, Option.some.injEq] at he; subst he; exact hr
        · rw [dite_eq_right h32] at he
          by_cases hb : t = .bool
          · subst hb; simp only [↓reduceDIte, Option.some.injEq] at he; subst he; exact hr
          · rw [dite_eq_right hb] at he; cases he
  | zext m n =>
    rcases args with ⟨a, u⟩; cases u
    dsimp only [evalSym2Op1] at he
    rw [denoteArgs_singleton_eq] at hda
    cases ha : denoteArg _ a with
    | none => rw [ha] at hda; cases hda
    | some aV =>
      rw [ha] at hda; cases hda
      dsimp only [OpCode.wp, vals] at hwp; obtain ⟨_, hEq⟩ := hwp; cases hEq
      by_cases hm32 : m = 32
      · subst hm32; simp only [↓reduceDIte] at he
        by_cases hn64 : n = 64
        · subst hn64; simp only [beq_self_eq_true, ↓reduceIte] at he
          have hr := argToSym2_correct hm a ha
          cases hs : argToSym2 is32 ivIsSecond tAcc env a with
          | iv =>
            rw [hs] at he hr
            cases is32 with
            | false => simp at he
            | true =>
              simp only [↓reduceIte, Option.some.injEq] at he; subst he
              exact ⟨rfl, by rw [sigma_val_eq hr]⟩
          | _ => rw [hs] at he; cases he
        · have hnf : (n == 64) = false := beq_false_of_ne hn64
          rw [ite_eq_right (by simp [hnf])] at he; cases he
      · rw [dite_eq_right hm32] at he; cases he
  | add =>
    rcases args with ⟨a, b, u⟩; cases u
    dsimp only [evalSym2Op1] at he
    rw [denoteArgs_pair_eq] at hda
    cases ha : denoteArg _ a with
    | none => rw [ha] at hda; cases hda
    | some aV =>
      rw [ha] at hda
      cases hb : denoteArg _ b with
      | none => rw [hb] at hda; cases hda
      | some bV =>
        rw [hb] at hda; cases hda
        have hra := argToSym2_correct hm a ha
        have hrb := argToSym2_correct hm b hb
        by_cases h64 : t = i64
        · subst h64; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
          dsimp only [OpCode.wp, vals, Ty.hasFloat, lift2, Bool.false_eq_true, ↓reduceIte] at hwp
          cases hwp; exact ⟨aV.val, bV.val, hra, hrb, rfl⟩
        · rw [dite_eq_right h64] at he
          by_cases h32 : t = i32
          · subst h32; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
            dsimp only [OpCode.wp, vals, Ty.hasFloat, lift2, Bool.false_eq_true, ↓reduceIte] at hwp
            cases hwp
            split
            · next bd dp of? h1 h2 =>
              rw [h1] at hra; rw [h2] at hrb
              obtain ⟨bA, oVal, v, hdb, hdo, hld, hv⟩ := hrb
              exact ⟨aV.val, bA, oVal, v, hra.symm, hdb, hdo, hld, by rw [sigma_val_eq hv]⟩
            · next bd dp of? h1 h2 =>
              rw [h1] at hra; rw [h2] at hrb
              obtain ⟨bA, oVal, v, hdb, hdo, hld, hv⟩ := hra
              exact ⟨bV.val, bA, oVal, v, hrb.symm, hdb, hdo, hld,
                by rw [sigma_val_eq hv, BitVec.add_comm]⟩
            · exact ⟨aV.val, bV.val, hra, hrb, rfl⟩
          · rw [dite_eq_right h32] at he; cases he
  | shl =>
    rcases args with ⟨a, b, u⟩; cases u
    dsimp only [evalSym2Op1] at he
    rw [denoteArgs_pair_eq] at hda
    cases ha : denoteArg _ a with
    | none => rw [ha] at hda; cases hda
    | some aV =>
      rw [ha] at hda
      cases hb : denoteArg _ b with
      | none => rw [hb] at hda; cases hda
      | some bV =>
        rw [hb] at hda; cases hda
        have hra := argToSym2_correct hm a ha
        have hrb := argToSym2_correct hm b hb
        by_cases h64 : t = i64
        · subst h64; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
          dsimp only [OpCode.wp, vals, Ty.hasFloat, lift2, Bool.false_eq_true, ↓reduceIte] at hwp
          cases hwp
          cases hs : argToSym2 is32 ivIsSecond tAcc env b with
          | const64 c =>
            rw [hs] at hrb
            have hc : bV.val = c := sigma_val_eq hrb
            refine ⟨aV.val, hra, ?_⟩; rw [hc]
          | _ => trivial
        · rw [dite_eq_right h64] at he; cases he
  | select =>
    rcases args with ⟨c, vt, vf, u⟩; cases u
    dsimp only [evalSym2Op1] at he
    dsimp only [denoteArgs] at hda
    cases hc : denoteArg _ c with
    | none => rw [hc] at hda; cases hda
    | some cV =>
      rw [hc] at hda
      cases hvt : denoteArg _ vt with
      | none => rw [hvt] at hda; cases hda
      | some vtV =>
        rw [hvt] at hda
        cases hvf : denoteArg _ vf with
        | none => rw [hvf] at hda; cases hda
        | some vfV =>
          rw [hvf] at hda; cases hda
          by_cases hb : t = .bool
          · subst hb; simp only [↓reduceDIte] at he
            dsimp only [OpCode.wp, vals] at hwp; cases hwp
            have hrc := argToSym2_correct hm c hc
            have hrf := argToSym2_correct hm vf hvf
            split at he
            · next _ _ _ b d o tgt h1 h3 =>
              cases he; rw [h1] at hrc; rw [h3] at hrf
              cases hvt
              obtain ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, hvEq⟩ := hrc
              refine ⟨vfV.val, bA, oVal, tgtA, v, hrf.symm, hdb, hdo, hdt, hld, ?_⟩
              have hcVal : cV.val = decide (v = tgtA.val) := sigma_val_eq hvEq
              rw [hcVal]; cases decide (v = tgtA.val) <;> cases vfV.val <;> rfl
            · cases he; trivial
          · rw [dite_eq_right hb] at he; cases he
  | or =>
    rcases args with ⟨a, b, u⟩; cases u
    dsimp only [evalSym2Op1] at he
    rw [denoteArgs_pair_eq] at hda
    cases ha : denoteArg _ a with
    | none => rw [ha] at hda; cases hda
    | some aV =>
      rw [ha] at hda
      cases hb : denoteArg _ b with
      | none => rw [hb] at hda; cases hda
      | some bV =>
        rw [hb] at hda; cases hda
        have hra := argToSym2_correct hm a ha
        have hrb := argToSym2_correct hm b hb
        by_cases htb : t = .bool
        · subst htb; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
          dsimp only [OpCode.wp, vals, lift2] at hwp; cases hwp
          split
          · next b' d o tgt h1 h2 =>
            rw [h1] at hra; rw [h2] at hrb
            obtain ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, hvEq⟩ := hra
            refine ⟨bV.val, bA, oVal, tgtA, v, hrb.symm, hdb, hdo, hdt, hld, ?_⟩
            rw [sigma_val_eq hvEq, Bool.or_comm]
          · next b' d o tgt h1 h2 =>
            rw [h1] at hra; rw [h2] at hrb
            obtain ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, hvEq⟩ := hrb
            refine ⟨aV.val, bA, oVal, tgtA, v, hra.symm, hdb, hdo, hdt, hld, ?_⟩
            rw [sigma_val_eq hvEq]
          · trivial
        · rw [dite_eq_right htb] at he; cases he
  | cmp o t' _ hm' =>
    rcases args with ⟨a, b, u⟩; cases u
    dsimp only [evalSym2Op1] at he
    rw [denoteArgs_pair_eq] at hda
    cases ha : denoteArg _ a with
    | none => rw [ha] at hda; cases hda
    | some aV =>
      rw [ha] at hda
      cases hb : denoteArg _ b with
      | none => rw [hb] at hda; cases hda
      | some bV =>
        rw [hb] at hda; cases hda
        have hra := argToSym2_correct hm a ha
        have hrb := argToSym2_correct hm b hb
        have hOpt : ∀ (x : Option Sym2),
            (∀ y, x = some y → Sym2Rel vsOuter m0 is32 tAcc iVal accVal y ⟨t, r⟩) →
            Sym2Rel vsOuter m0 is32 tAcc iVal accVal (x.getD .other) ⟨t, r⟩ := by
          intro x hx; cases x with | none => trivial | some y => exact hx y rfl
        by_cases h64 : t' = i64
        · subst h64; subst hm'; simp only [↓reduceDIte] at he
          cases is32 with
          | true => simp at he
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he; subst he
            dsimp only [OpCode.wp, vals, Ty.hasFloat, liftCmp, Bool.false_eq_true,
              ↓reduceIte] at hwp
            cases hwp
            apply hOpt; intro y hy
            split at hy <;> try cases hy
            · next _ h1 =>
              rw [h1] at hra
              simp only [Option.map_eq_some_iff] at hy; obtain ⟨bnd, hbnd, rfl⟩ := hy
              obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter64_correct hrb hbnd
              refine ⟨rfl, bndA, hdb, ?_⟩
              rw [sigma_val_eq hra, hbv]; simp [CmpOp.evalBits, BitVec.ult, BitVec.lt_def]
            · next _ h1 =>
              rw [h1] at hra
              simp only [Option.map_eq_some_iff] at hy; obtain ⟨bnd, hbnd, rfl⟩ := hy
              obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter64_correct hrb hbnd
              refine ⟨rfl, bndA, hdb, ?_⟩
              rw [sigma_val_eq hra, hbv]; simp [CmpOp.evalBits, BitVec.ule, BitVec.le_def]
            · next _ h2 =>
              rw [h2] at hrb
              simp only [Option.map_eq_some_iff] at hy; obtain ⟨bnd, hbnd, rfl⟩ := hy
              obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter64_correct hra hbnd
              refine ⟨rfl, bndA, hdb, ?_⟩
              rw [sigma_val_eq hrb, hbv]; simp [CmpOp.evalBits, BitVec.ult, BitVec.lt_def]
            · next _ h2 =>
              rw [h2] at hrb
              simp only [Option.map_eq_some_iff] at hy; obtain ⟨bnd, hbnd, rfl⟩ := hy
              obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter64_correct hra hbnd
              refine ⟨rfl, bndA, hdb, ?_⟩
              rw [sigma_val_eq hrb, hbv]; simp [CmpOp.evalBits, BitVec.ule, BitVec.le_def]
        · rw [dite_eq_right h64] at he
          by_cases h32 : t' = i32
          · subst h32; subst hm'; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
            dsimp only [OpCode.wp, vals, Ty.hasFloat, liftCmp, Bool.false_eq_true,
              ↓reduceIte] at hwp
            cases hwp
            apply hOpt; intro y hy
            split at hy <;> try cases hy
            · next _ h1 =>
              cases is32 with
              | false => simp at hy
              | true =>
                rw [h1] at hra
                simp only [↓reduceIte, Option.map_eq_some_iff] at hy; obtain ⟨bnd, hbnd, rfl⟩ := hy
                obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter32_correct hrb hbnd
                refine ⟨rfl, bndA, hdb, ?_⟩
                rw [sigma_val_eq hra, hbv]; simp [CmpOp.evalBits, BitVec.ult, BitVec.lt_def]
            · next _ h1 =>
              cases is32 with
              | false => simp at hy
              | true =>
                rw [h1] at hra
                simp only [↓reduceIte, Option.map_eq_some_iff] at hy; obtain ⟨bnd, hbnd, rfl⟩ := hy
                obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter32_correct hrb hbnd
                refine ⟨rfl, bndA, hdb, ?_⟩
                rw [sigma_val_eq hra, hbv]; simp [CmpOp.evalBits, BitVec.ule, BitVec.le_def]
            · next _ h2 =>
              cases is32 with
              | false => simp at hy
              | true =>
                rw [h2] at hrb
                simp only [↓reduceIte, Option.map_eq_some_iff] at hy; obtain ⟨bnd, hbnd, rfl⟩ := hy
                obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter32_correct hra hbnd
                refine ⟨rfl, bndA, hdb, ?_⟩
                rw [sigma_val_eq hrb, hbv]; simp [CmpOp.evalBits, BitVec.ult, BitVec.lt_def]
            · next _ h2 =>
              cases is32 with
              | false => simp at hy
              | true =>
                rw [h2] at hrb
                simp only [↓reduceIte, Option.map_eq_some_iff] at hy; obtain ⟨bnd, hbnd, rfl⟩ := hy
                obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter32_correct hra hbnd
                refine ⟨rfl, bndA, hdb, ?_⟩
                rw [sigma_val_eq hrb, hbv]; simp [CmpOp.evalBits, BitVec.ule, BitVec.le_def]
            · next b' d' o' _ _ _ h1 =>
              rw [h1] at hra
              obtain ⟨bA, oVal, v, hdb, hdo, hld, hvEq⟩ := hra
              simp only [Option.map_eq_some_iff] at hy; obtain ⟨tgt, htgt, rfl⟩ := hy
              obtain ⟨tgtA, hdt, htv⟩ := sym2ToOuter32_correct hrb htgt
              refine ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, ?_⟩
              rw [sigma_val_eq hvEq, htv]; simp [CmpOp.evalBits]
            · next _ _ b' d' o' h2 _ =>
              rw [h2] at hrb
              obtain ⟨bA, oVal, v, hdb, hdo, hld, hvEq⟩ := hrb
              simp only [Option.map_eq_some_iff] at hy; obtain ⟨tgt, htgt, rfl⟩ := hy
              obtain ⟨tgtA, hdt, htv⟩ := sym2ToOuter32_correct hra htgt
              refine ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, ?_⟩
              rw [sigma_val_eq hvEq, htv]; simp [CmpOp.evalBits, eq_comm]
          · rw [dite_eq_right h32] at he; cases he
  | _ => dsimp only [evalSym2Op1] at he; cases he

public theorem totalPure_let_wp_step2 {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 ivIsSecond : Bool} {tAcc : Ty}
    {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym2}
    (hm : Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal vsLocal env)
    {ts : List Ty} (op : Op K ts) (htot : isTotalPureOp op.code = true)
    {valArgs : Tup (Arg Val) op.sig}
    (hda : denoteArgs (vsLocal ++ pushTup (mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond
      iVal accVal) vsOuter) op.args = some valArgs)
    {P : Tup Val ts → Prop} (hwp : op.code.wp (vals valArgs) P) :
    ∃ res : Tup Val ts, P res ∧
      Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal (pushTup res vsLocal)
        (env ++ (evalSym2Op is32 ivIsSecond tAcc env op).toArray) ∧
      (∀ Q' : Tup Val ts → Prop, Q' res → op.code.wp (vals valArgs) Q') := by
  obtain ⟨v, hDet⟩ := opCode_wp_totalPure2_det op.code htot (vals valArgs) P hwp
  have hvEq : op.code.wp (vals valArgs) (fun r => r = v) := (hDet (fun r => r = v)).1 rfl
  refine ⟨v, (hDet P).2 hwp, ?_, fun Q' hQ => (hDet Q').1 hQ⟩
  dsimp only [evalSym2Op]
  cases ts with
  | nil =>
    exact sym2EnvMatch_push_other hm v _ (List.length_map _)
      (fun s hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl)
  | cons t ts' =>
    cases ts' with
    | cons _ _ =>
      exact sym2EnvMatch_push_other hm v _ (List.length_map _)
        (fun s hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl)
    | nil =>
      cases he : evalSym2Op1 is32 ivIsSecond tAcc env op with
      | none =>
        exact sym2EnvMatch_push_other hm v _ (List.length_map _)
          (fun s hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl)
      | some s =>
        rcases v with ⟨r, u⟩; cases u
        have hs := evalSym2Op1_correct hm op hda hvEq he
        have happ : env ++ [s].toArray = env.push s := by apply Array.toList_inj.mp; simp
        rw [pushTup_singleton, happ]
        exact sym2EnvMatch_push1 hm hs

/-! ## Section 2: `letBindTup`, `inlineJumpTarget2`, & `mkDoWhileTail2` WP -/

public theorem denote_letBindTup_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ {ts : List Ty} (args : Tup (Arg K) ts) (vsPre vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × Cont ts)) (body : TFlat rs) (m : Mem 64)
      {vArgs : Tup (Arg Val) ts},
      denoteArgs vs args = some vArgs →
      wp Γ Q X (denote Val Cont body (pushTup (vals vArgs) (vsPre ++ vs)) ls) m →
      wp Γ Q X (denote Val Cont (letBindTup args vsPre.length body) (vsPre ++ vs) ls) m
  | [], (), _, _, _, _, _, _, hda, hwp => by cases hda; exact hwp
  | t :: ts, (a, as), vsPre, vs, ls, body, m, (va, vas), hda, hwp => by
    rw [denoteArgs_cons_eq] at hda
    cases ha : denoteArg vs a with
    | none => rw [ha] at hda; cases hda
    | some va' =>
      rw [ha] at hda
      cases has : denoteArgs vs as with
      | none => rw [has] at hda; cases hda
      | some vas' =>
        rw [has] at hda; cases hda
        dsimp only [letBindTup]
        rw [wp_let_op1]
        have hSh : denoteArg (vsPre ++ vs) (shiftArgAbove 0 vsPre.length a) = some va := by
          have := denoteArg_shiftArgAbove [] vsPre vs a
          simpa [ha] using this
        rw [hSh]; dsimp only [OpCode.wp]; rw [pushTup_singleton]
        have hRec := denote_letBindTup_wp as (⟨t, va.val⟩ :: vsPre) vs ls body m has
          (by simpa [pushTup_cons_eq, vals] using hwp)
        simpa [List.length_cons, List.cons_append] using hRec

public theorem checkTrueArm2_inline_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {nextBody : TFlat rs} {JLoop : Cont (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    {lsTgt : List ((ts : List Ty) × Cont ts)}
    (hNext : ∀ (accNext : Val tAcc) (m' : Mem 64),
      JLoop (mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond
        (iVal + BitVec.ofNat (if is32 then 32 else 64) 1) accNext) m' →
      wp Γ Q X (denote Val Cont nextBody
        (pushTup (mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond
          (iVal + BitVec.ofNat (if is32 then 32 else 64) 1) accNext) vsOuter) lsTgt) m') :
    (tf : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal vsLocal env →
    checkTrueArm2 is32 ivIsSecond tAcc env tf = true →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ pushTup (mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont
      (inlineJumpTarget2 nextBody
        (if ivIsSecond then tAcc else .bits (if is32 then 32 else 64))
        (if ivIsSecond then .bits (if is32 then 32 else 64) else tAcc)
        0 vsLocal.length tf)
      (vsLocal ++ pushTup (mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond iVal accVal) vsOuter)
      lsTgt) m
  | .let_ (ts := ts) op k, env, vsLocal, m, hEnv, hc, hwp => by
    dsimp only [checkTrueArm2] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget2]
    rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs _ op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
      obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hc.1 hda hwp
      refine hBack _ ?_
      rw [pushTup_append_assoc] at hP ⊢
      have hRec := checkTrueArm2_inline_wp hNext k hm' hc.2 hP
      rw [pushTup_length, Nat.add_comm] at hRec
      simpa [Nat.add_comm] using hRec
  | .load t a k, env, vsLocal, m, hEnv, hc, hwp => by
    dsimp only [checkTrueArm2] at hc
    dsimp only [inlineJumpTarget2]
    rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg _ a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some va =>
      rw [hda] at hwp; dsimp only [wp] at hwp ⊢
      obtain ⟨v, hlv, hk⟩ := hwp
      refine ⟨v, hlv, ?_⟩
      have hRec := checkTrueArm2_inline_wp hNext k (vsLocal := ⟨t, v⟩ :: vsLocal)
        (sym2EnvMatch_push1 (s := .other) hEnv trivial) hc hk
      simpa [List.length_cons] using hRec
  | .store v a k, env, vsLocal, m, hEnv, hc, hwp => by
    dsimp only [checkTrueArm2] at hc
    dsimp only [inlineJumpTarget2]
    rw [denote_store_eq] at hwp ⊢
    cases hv : denoteArg _ v with
    | none => rw [hv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some vv =>
      cases ha : denoteArg _ a with
      | none => rw [hv, ha] at hwp; exact False.elim (wp_hlt_false hwp)
      | some va =>
        rw [hv, ha] at hwp; dsimp only [wp] at hwp ⊢
        exact ⟨hwp.1, checkTrueArm2_inline_wp hNext k hEnv hc hwp.2⟩
  | .jump (ts := ts) 0 args, env, vsLocal, m, hEnv, hc, hwp => by
    simp only [checkTrueArm2] at hc
    by_cases hTs : ts = pairSig (if is32 then 32 else 64) tAcc ivIsSecond
    · subst hTs
      rw [dite_eq_left rfl] at hc
      have hSig : pairSig (if is32 then 32 else 64) tAcc ivIsSecond =
          [if ivIsSecond then tAcc else .bits (if is32 then 32 else 64),
           if ivIsSecond then .bits (if is32 then 32 else 64) else tAcc] := by
        cases ivIsSecond <;> rfl
      rw [denote_jump_eq, lookupL_0] at hwp
      cases hda : denoteArgs _ args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some vArgs =>
        rw [hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
        obtain ⟨ivA, hdIv, hIvEq⟩ := denoteArg_getPairIv_val _ tAcc ivIsSecond hda
        have hInc := matchInc1Sym2_correct (argToSym2_correct hEnv _ hdIv) hc
        rw [hIvEq] at hInc
        have hPairEq : vals vArgs = mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond
            (iVal + BitVec.ofNat (if is32 then 32 else 64) 1)
            (getPairAccVal _ tAcc ivIsSecond (vals vArgs)) := by
          rw [← hInc]; exact (mkPairVal_eta _ tAcc ivIsSecond (vals vArgs)).symm
        rw [hPairEq] at hwp
        have hN := hNext (getPairAccVal _ tAcc ivIsSecond (vals vArgs)) m hwp
        dsimp only [inlineJumpTarget2]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [dite_eq_left hSig]
        have hShL : denote Val Cont (shiftLabelsTFlat 0 0 nextBody)
            (pushTup (vals vArgs) vsOuter) lsTgt =
            denote Val Cont nextBody (pushTup (vals vArgs) vsOuter) lsTgt := by
          simpa using denote_shiftLabelsTFlat Val Cont nextBody (pushTup (vals vArgs) vsOuter) []
            [] lsTgt
        cases ivIsSecond with
        | false =>
          rcases vArgs with ⟨v0, v1, u⟩; cases u
          let tw : Ty := .bits (if is32 then 32 else 64)
          have hShV : denote Val Cont (shiftTFlat 2 (vsLocal.length +
            2) (shiftLabelsTFlat 0 0 nextBody))
              (⟨tAcc, v1.val⟩ :: ⟨tw, v0.val⟩ :: (vsLocal ++ ⟨tAcc, accVal⟩ :: ⟨tw,
                iVal⟩ :: vsOuter)) lsTgt =
              denote Val Cont (shiftLabelsTFlat 0 0 nextBody)
                (⟨tAcc, v1.val⟩ :: ⟨tw, v0.val⟩ :: vsOuter) lsTgt := by
            let vPre : List ((t : Ty) × Val t) := [⟨tAcc, v1.val⟩, ⟨tw, v0.val⟩]
            let vMid : List ((t : Ty) × Val t) := vsLocal ++ [⟨tAcc, accVal⟩, ⟨tw, iVal⟩]
            have hPre : ⟨tAcc, v1.val⟩ :: ⟨tw, v0.val⟩ :: (vsLocal ++ ⟨tAcc, accVal⟩ :: ⟨tw,
              iVal⟩ :: vsOuter) =
                vPre ++ vMid ++ vsOuter := by simp [vPre, vMid, List.append_assoc]
            have hLen2 : vMid.length = vsLocal.length + 2 := by simp [vMid]
            rw [hPre, ← hLen2]
            exact denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 0 nextBody) vPre vMid vsOuter lsTgt
          refine denote_letBindTup_wp args [] _ lsTgt _ m hda ?_
          have hP3 : pushTup (vals (ts := [tw, tAcc]) (v0, v1, ())) vsOuter =
              ⟨tAcc, v1.val⟩ :: ⟨tw, v0.val⟩ :: vsOuter := rfl
          change wp Γ Q X (denote Val Cont
            (shiftTFlat 2 (vsLocal.length + 2) (shiftLabelsTFlat 0 0 nextBody))
            (⟨tAcc, v1.val⟩ :: ⟨tw, v0.val⟩ :: (vsLocal ++ ⟨tAcc, accVal⟩ :: ⟨tw, iVal⟩ :: vsOuter))
            lsTgt) m
          rw [hShV, ← hP3, hShL]
          rw [hPairEq]; exact hN
        | true =>
          rcases vArgs with ⟨v0, v1, u⟩; cases u
          let tw : Ty := .bits (if is32 then 32 else 64)
          have hShV : denote Val Cont (shiftTFlat 2 (vsLocal.length +
            2) (shiftLabelsTFlat 0 0 nextBody))
              (⟨tw, v1.val⟩ :: ⟨tAcc, v0.val⟩ :: (vsLocal ++ ⟨tw, iVal⟩ :: ⟨tAcc,
                accVal⟩ :: vsOuter)) lsTgt =
              denote Val Cont (shiftLabelsTFlat 0 0 nextBody)
                (⟨tw, v1.val⟩ :: ⟨tAcc, v0.val⟩ :: vsOuter) lsTgt := by
            let vPre : List ((t : Ty) × Val t) := [⟨tw, v1.val⟩, ⟨tAcc, v0.val⟩]
            let vMid : List ((t : Ty) × Val t) := vsLocal ++ [⟨tw, iVal⟩, ⟨tAcc, accVal⟩]
            have hPre : ⟨tw, v1.val⟩ :: ⟨tAcc, v0.val⟩ :: (vsLocal ++ ⟨tw, iVal⟩ :: ⟨tAcc,
              accVal⟩ :: vsOuter) =
                vPre ++ vMid ++ vsOuter := by simp [vPre, vMid, List.append_assoc]
            have hLen2 : vMid.length = vsLocal.length + 2 := by simp [vMid]
            rw [hPre, ← hLen2]
            exact denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 0 nextBody) vPre vMid vsOuter lsTgt
          refine denote_letBindTup_wp args [] _ lsTgt _ m hda ?_
          have hP3 : pushTup (vals (ts := [tAcc, tw]) (v0, v1, ())) vsOuter =
              ⟨tw, v1.val⟩ :: ⟨tAcc, v0.val⟩ :: vsOuter := rfl
          change wp Γ Q X (denote Val Cont
            (shiftTFlat 2 (vsLocal.length + 2) (shiftLabelsTFlat 0 0 nextBody))
            (⟨tw, v1.val⟩ :: ⟨tAcc, v0.val⟩ :: (vsLocal ++ ⟨tw, iVal⟩ :: ⟨tAcc, accVal⟩ :: vsOuter))
            lsTgt) m
          rw [hShV, ← hP3, hShL]
          rw [hPairEq]; exact hN
    · rw [dite_eq_right hTs] at hc; cases hc
  | .jump (_ + 1) _, _, _, _, _, hc, _ | .call _ _ _ _, _, _, _, _, hc, _
  | .jnz _ _ _, _, _, _, _, hc, _ | .ret _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, hc, _ | .hlt, _, _, _, _, hc, _
  | .group _ _, _, _, _, _, hc, _ => by
    simp only [checkTrueArm2] at hc; cases hc

/-! ## Section 3: Generic Header Stepping & Shared `mkDoWhileTail2_wp` -/

@[expose] public def mkBound2 (is32 isLt : Bool) :
    Arg K (.bits (if is32 then 32 else 64)) → Bound2 :=
  match is32 with
  | true => .b32 isLt
  | false => .b64 isLt

@[expose] public def cmpBoundOk2 (w : Nat) (isLt : Bool) (iv bnd : BitVec w) : Prop :=
  (if isLt then decide (iv < bnd) else decide (iv ≤ bnd)) = true

instance (w : Nat) (isLt : Bool) (iv bnd : BitVec w) : Decidable (cmpBoundOk2 w isLt iv bnd) :=
  inferInstanceAs (Decidable ((if isLt then decide (iv < bnd) else decide (iv ≤ bnd)) = true))

public theorem stripJnzTrue_of_matchCounted2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {isLt : Bool} {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hCmp : cmpBoundOk2 (if is32 then 32 else 64) isLt iVal bndA.val) :
    (body : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal vsLocal env →
    matchCountedBody2 is32 ivIsSecond tAcc env body = some (mkBound2 is32 isLt bnd) →
    wp Γ Q X (denote Val Cont body
      (vsLocal ++ pushTup (mkPairVal _ tAcc ivIsSecond iVal accVal) vsOuter) ls) m →
    wp Γ Q X (denote Val Cont (stripJnzTrue body)
      (vsLocal ++ pushTup (mkPairVal _ tAcc ivIsSecond iVal accVal) vsOuter) ls) m
  | .let_ op k, _, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchCountedBody2] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [stripJnzTrue]; rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_
        rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzTrue_of_matchCounted2 hBnd hCmp k hm' hm hP
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t _, env, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchCountedBody2] at hm
    split at hm
    · rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg _ c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
        have hRel := argToSym2_correct hEnv c hdc
        cases hc : argToSym2 is32 ivIsSecond tAcc env c <;> rw [hc] at hm hRel <;>
          first
          | cases hm
          | (cases is32 <;> simp at hm
             · obtain ⟨rfl, rfl⟩ := hm
               rcases hRel with ⟨_, bndA', hBnd', hCEq⟩; rw [hBnd] at hBnd'; cases hBnd'
               dsimp only [stripJnzTrue]
               exact hwp.1 (by rw [sigma_val_eq hCEq]; exact hCmp))
    · cases hm
  | .load _ _ _, _, _, _, _, hm, _ | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, _, hm, _ | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _ | .group _ _, _, _, _, _, hm, _ => by
    dsimp only [matchCountedBody2] at hm; cases hm

public theorem stripJnzFalse_of_matchCounted2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {isLt : Bool} {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hCmp : ¬ cmpBoundOk2 (if is32 then 32 else 64) isLt iVal bndA.val) :
    (body : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal vsLocal env →
    matchCountedBody2 is32 ivIsSecond tAcc env body = some (mkBound2 is32 isLt bnd) →
    wp Γ Q X (denote Val Cont body
      (vsLocal ++ pushTup (mkPairVal _ tAcc ivIsSecond iVal accVal) vsOuter) ls) m →
    wp Γ Q X (denote Val Cont (stripJnzFalse body)
      (vsLocal ++ pushTup (mkPairVal _ tAcc ivIsSecond iVal accVal) vsOuter) ls) m
  | .let_ op k, _, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchCountedBody2] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [stripJnzFalse]; rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_
        rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzFalse_of_matchCounted2 hBnd hCmp k hm' hm hP
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c _ _, env, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchCountedBody2] at hm
    split at hm
    · rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg _ c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
        have hRel := argToSym2_correct hEnv c hdc
        cases hc : argToSym2 is32 ivIsSecond tAcc env c <;> rw [hc] at hm hRel <;>
          first
          | cases hm
          | (cases is32 <;> simp at hm
             · obtain ⟨rfl, rfl⟩ := hm
               rcases hRel with ⟨_, bndA', hBnd', hCEq⟩; rw [hBnd] at hBnd'; cases hBnd'
               dsimp only [stripJnzFalse]
               exact hwp.2 (Bool.eq_false_iff.mpr (by rw [sigma_val_eq hCEq]; exact hCmp)))
    · cases hm
  | .load _ _ _, _, _, _, _, hm, _ | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, _, hm, _ | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _ | .group _ _, _, _, _, _, hm, _ => by
    dsimp only [matchCountedBody2] at hm; cases hm

public theorem denote_stripJnzFalse_irrel {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ts0 : List Ty} {J1 J2 : Cont ts0} (tf : TFlat rs) (hNo : zpJumps 0 tf = 0) (m : Mem 64) :
    wp Γ Q X (denote Val Cont tf vs (⟨ts0, J1⟩ :: ls)) m →
    wp Γ Q X (denote Val Cont tf vs (⟨ts0, J2⟩ :: ls)) m := by
  have h1 := denote_unshiftLabelsTFlat Val Cont J1 tf vs [] ls hNo
  have h2 := denote_unshiftLabelsTFlat Val Cont J2 tf vs [] ls hNo
  rw [List.length_nil, List.nil_append, List.nil_append] at h1 h2
  rw [← h2, h1]; exact id

private theorem checkTrueArm2_shiftLabels {rs : List Ty} (is32 ivIsSecond : Bool) (tAcc : Ty) :
    (tf : TFlat rs) → (env : Array Sym2) →
    checkTrueArm2 is32 ivIsSecond tAcc env tf = true →
    checkTrueArm2 is32 ivIsSecond tAcc env (shiftLabelsTFlat 1 1 tf) = true
  | .let_ op k, env, h => by
    simp only [shiftLabelsTFlat, checkTrueArm2, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkTrueArm2_shiftLabels is32 ivIsSecond tAcc k _ h.2⟩
  | .load _ _ k, env, h => by
    simp only [shiftLabelsTFlat, checkTrueArm2] at h ⊢
    exact checkTrueArm2_shiftLabels is32 ivIsSecond tAcc k _ h
  | .store _ _ k, env, h => by
    simp only [shiftLabelsTFlat, checkTrueArm2] at h ⊢
    exact checkTrueArm2_shiftLabels is32 ivIsSecond tAcc k _ h
  | .jump 0 _, _, h => by simp only [shiftLabelsTFlat]; exact h
  | .jump (_ + 1) _, _, h => by simp [checkTrueArm2] at h
  | .call _ _ _ _, _, h | .jnz _ _ _, _, h | .ret _, _, h
  | .exit _ _, _, h | .hlt, _, h | .group _ _, _, h => by simp [checkTrueArm2] at h

public theorem mkDoWhileTail2_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 ivIsSecond isLt : Bool} {tAcc : Ty}
    {initArgs : Tup (Arg K) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    {initA : Tup (Arg Val) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {body innerK : TFlat rs} {m : Mem 64}
    (hInit : denoteArgs vs initArgs = some initA)
    (hBnd : denoteArg vs bnd = some bndA)
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hArm : checkTrueArm2 is32 ivIsSecond tAcc #[] (stripJnzTrue body) = true)
    (hStepTrue : ∀ (J : Cont (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
      (iv : BitVec (if is32 then 32 else 64)) (acc : Val tAcc) (m' : Mem 64),
      cmpBoundOk2 _ isLt iv bndA.val →
      wp Γ Q X (denote Val Cont body (pushTup (mkPairVal _ tAcc ivIsSecond iv acc) vs)
        (⟨_, J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzTrue body)
        (pushTup (mkPairVal _ tAcc ivIsSecond iv acc) vs) (⟨_, J⟩ :: ls)) m')
    (hStepFalse : ∀ (J : Cont (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
      (iv : BitVec (if is32 then 32 else 64)) (acc : Val tAcc) (m' : Mem 64),
      ¬ cmpBoundOk2 _ isLt iv bndA.val →
      wp Γ Q X (denote Val Cont body (pushTup (mkPairVal _ tAcc ivIsSecond iv acc) vs)
        (⟨_, J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzFalse body)
        (pushTup (mkPairVal _ tAcc ivIsSecond iv acc) vs) (⟨_, J⟩ :: ls)) m')
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [pairSig (if is32 then 32 else 64) tAcc ivIsSecond]) (.cons body .nil)
        (.jump (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond) 0 initArgs)) vs ls) m)
    (hInner : ∀ (JLoop JDoWhile JExit : Cont (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)),
      JLoop (vals initA) m →
      (∀ xs m', JLoop xs m' →
        wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨_, JLoop⟩ :: ls)) m') →
      (∀ iv acc m', ¬ cmpBoundOk2 _ isLt iv bndA.val →
        JLoop (mkPairVal _ tAcc ivIsSecond iv acc) m' →
        JExit (mkPairVal _ tAcc ivIsSecond iv acc) m') →
      (∀ iv acc m', cmpBoundOk2 _ isLt iv bndA.val →
        JLoop (mkPairVal _ tAcc ivIsSecond iv acc) m' →
        JDoWhile (mkPairVal _ tAcc ivIsSecond iv acc) m') →
      wp Γ Q X (denote Val Cont innerK vs (⟨_, JDoWhile⟩ :: ⟨_, JExit⟩ :: ls)) m) :
    wp Γ Q X (denote Val Cont
      (mkDoWhileTail2 (if is32 then 32 else 64) tAcc ivIsSecond isLt bnd body innerK) vs ls) m := by
  let w := if is32 then 32 else 64
  let sig := pairSig w tAcc ivIsSecond
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  -- Unpack original loop `lfp`
  let origBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
    denoteB Val Cont (.cons (ts := sig) body .nil) vs (pushTup Js ls)
  have hWfOrig (Js₁ Js₂ : Tup Cont [sig]) :=
    denoteB_wf (.cons (ts := sig) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfOrig (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := sig) 0 initArgs) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
  let JLoop : Cont sig := (lfp Γ Q X origBodies).fst
  have hPushOrig : pushTup (lfp Γ Q X origBodies) ls = ⟨sig, JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X origBodies with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (vals initA) m := by
    rw [hPushOrig, denote_jump_eq, lookupL_0, hInit] at hwp; exact hwp
  have hLoopStep : ∀ xs m', JLoop xs m' →
      wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨sig, JLoop⟩ :: ls)) m' := by
    intro xs m' hJL
    have hPre := lfp_unroll_single hG hD hWfOrig xs m' hJL
    rw [hPushOrig, denoteB_cons_eq] at hPre; exact hPre
  -- Unfold `mkDoWhileTail2`
  dsimp only [mkDoWhileTail2]
  rw [denote_group_eq]
  let exitBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
    denoteB Val Cont (.cons (ts := sig) (stripJnzFalse body) .nil) vs (pushTup Js ls)
  have hWfExit (Js₁ Js₂ : Tup Cont [sig]) :=
    denoteB_wf (.cons (ts := sig) (stripJnzFalse body) .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [wp_group_iff hG hD hWfExit (fun Js₁ Js₂ =>
    denote_wf _ hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
  let JExit : Cont sig := (lfp Γ Q X exitBodies).fst
  have hPushExit : pushTup (lfp Γ Q X exitBodies) ls = ⟨sig, JExit⟩ :: ls := by
    cases hEq : lfp Γ Q X exitBodies with | mk je u => cases u; dsimp only [JExit]; rw [hEq]; rfl
  rw [hPushExit, denote_group_eq]
  let ls1 := ⟨sig, JExit⟩ :: ls
  have hD1 := ctx_monoD_of_ls (ls := ls1); have hRelL1 := ctxRel_refl_ls (ls := ls1)
  let dwBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
    denoteB Val Cont (.cons (ts := sig) (mkDoWhileBody2 w tAcc ivIsSecond isLt bnd body) .nil)
      vs (pushTup Js ls1)
  have hWfDw (Js₁ Js₂ : Tup Cont [sig]) :=
    denoteB_wf (.cons (ts := sig) (mkDoWhileBody2 w tAcc ivIsSecond isLt bnd body) .nil)
      hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1)
  rw [wp_group_iff hG hD1 hWfDw (fun Js₁ Js₂ =>
    denote_wf innerK hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1))]
  let JDoWhile : Cont sig := (lfp Γ Q X dwBodies).fst
  have hPushDw : pushTup (lfp Γ Q X dwBodies) ls1 = ⟨sig, JDoWhile⟩ :: ls1 := by
    cases hEq : lfp Γ Q X dwBodies with | mk jd u => cases u; dsimp only [JDoWhile]; rw [hEq]; rfl
  rw [hPushDw]
  -- Prove `JLoop ≤ JComb` by `lfp_le`
  let JComb : Cont sig := fun xs m' =>
    if cmpBoundOk2 w isLt (getPairIvVal w tAcc ivIsSecond xs) bndA.val then JDoWhile xs m'
    else JExit xs m'
  have hClosed : Closed Γ Q X (origBodies (JComb, ())) (JComb, ()) := by
    rw [closed_iff]; intro ts' i xs m' hbi
    cases i with
    | there i' => nomatch i'
    | here =>
      dsimp only [origBodies] at hbi; rw [denoteB_cons_eq] at hbi
      have hPushC : pushTup (as := [sig]) (JComb, ()) ls = ⟨sig, JComb⟩ :: ls := rfl
      rw [hPushC] at hbi
      let iv := getPairIvVal w tAcc ivIsSecond xs
      let acc := getPairAccVal w tAcc ivIsSecond xs
      have hEta : mkPairVal w tAcc ivIsSecond iv acc = xs := mkPairVal_eta w tAcc ivIsSecond xs
      rw [← hEta] at hbi ⊢
      change JComb (mkPairVal w tAcc ivIsSecond iv acc) m'
      dsimp only [JComb]
      have hGetIv : getPairIvVal w tAcc ivIsSecond (mkPairVal w tAcc ivIsSecond iv acc) = iv := by
        cases ivIsSecond <;> rfl
      rw [hGetIv]
      by_cases hCmp : cmpBoundOk2 w isLt iv bndA.val
      · rw [ite_eq_left hCmp]
        have hClDw := (closed_iff Γ Q X (dwBodies (lfp Γ Q X dwBodies)) (lfp Γ Q X dwBodies)).mp
          (lfp_closed hG hD1 hWfDw) .here (mkPairVal w tAcc ivIsSecond iv acc) m'
        apply hClDw
        dsimp only [dwBodies]; rw [denoteB_cons_eq, hPushDw]
        have hSt := hStepTrue JComb iv acc m' hCmp hbi
        have hShL : denote Val Cont (shiftLabelsTFlat 1 1 (stripJnzTrue body))
            (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs)
            (⟨sig, JComb⟩ :: ⟨sig, JExit⟩ :: ls) =
            denote Val Cont (stripJnzTrue body)
              (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs) (⟨sig, JComb⟩ :: ls) := by
          simpa using denote_shiftLabelsTFlat Val Cont (stripJnzTrue body)
            (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs)
            [⟨sig, JComb⟩] [⟨sig, JExit⟩] ls
        have hArmSh : checkTrueArm2 is32 ivIsSecond tAcc #[]
            (shiftLabelsTFlat 1 1 (stripJnzTrue body)) = true :=
          checkTrueArm2_shiftLabels is32 ivIsSecond tAcc _ #[] hArm
        dsimp only [mkDoWhileBody2]
        refine checkTrueArm2_inline_wp (m0 := m') (vsLocal := []) (lsOuter := ⟨sig, JExit⟩ :: ls)
          (lsTgt := ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls) ?_
          (shiftLabelsTFlat 1 1 (stripJnzTrue body)) sym2EnvMatch_empty hArmSh
          (by rw [List.nil_append, hShL]; exact hSt)
        intro accNext m'' hJC
        let ivNext := iv + BitVec.ofNat w 1
        let vsP := pushTup (mkPairVal w tAcc ivIsSecond ivNext accNext) vs
        rw [wp_let_op2]
        have hdIv : denoteArg vsP (.var (pairIvIdx 0 ivIsSecond)) =
            some (.var (t := .bits w) ivNext) :=
          denoteArg_pairIvIdx [] vs ivNext accNext
        have hdBnd2 : denoteArg vsP (tArgShift 2 bnd) = some bndA := by
          have hP : vsP = pushTup (mkPairVal w tAcc ivIsSecond ivNext accNext) [] ++ vs := by
            cases ivIsSecond <;> rfl
          have hL : (pushTup (mkPairVal w tAcc ivIsSecond ivNext accNext)
              ([] : List ((t : Ty) × Val t))).length = 2 := by
            cases ivIsSecond <;> rfl
          rw [hP, ← hL]; simpa [hBnd] using denoteArg_shiftArgAbove [] _ vs bnd
        rw [hdIv, hdBnd2]
        have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [w]
        refine liftOp_cmp_args_wp hwEq (o := if isLt then .ult else .ule)
          (a := (.var ivNext : Arg Val (.bits w))) (b := bndA) ?_
        rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
        have hJumpPair : ∀ (b : Bool) (J0 : Cont sig) (j : Nat)
            (hLook : lookupL (⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls) sig j = some J0),
            J0 (mkPairVal w tAcc ivIsSecond ivNext accNext) m'' →
            wp Γ Q X (denote Val Cont (.jump (ts := [if ivIsSecond then tAcc else .bits w,
                if ivIsSecond then .bits w else tAcc]) j (.var 2, .var 1, ()))
              (⟨.bool, b⟩ :: vsP) (⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls)) m'' := by
          intro b J0 j hLook hJ0
          rw [denote_jump_eq]
          cases ivIsSecond with
          | false =>
            have hL : lookupL (⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls)
                [if false = true then tAcc else .bits w, if false = true then .bits w else tAcc] j =
                some J0 := hLook
            have hPush : vsP = ⟨tAcc, accNext⟩ :: ⟨.bits w, ivNext⟩ :: vs := rfl
            rw [hL, denoteArgs_pair_eq]
            have h2 : denoteArg (⟨.bool, b⟩ :: vsP) (.var 2) =
                some (.var (t := .bits w) ivNext) := by
              rw [hPush]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
            have h1 : denoteArg (⟨.bool, b⟩ :: vsP) (.var 1) =
                some (.var (t := tAcc) accNext) := by
              rw [hPush]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
            rw [h2, h1]; exact hJ0
          | true =>
            have hL : lookupL (⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls)
                [if true = true then tAcc else .bits w, if true = true then .bits w else tAcc] j =
                some J0 := hLook
            have hPush : vsP = ⟨.bits w, ivNext⟩ :: ⟨tAcc, accNext⟩ :: vs := rfl
            rw [hL, denoteArgs_pair_eq]
            have h2 : denoteArg (⟨.bool, b⟩ :: vsP) (.var 2) =
                some (.var (t := tAcc) accNext) := by
              rw [hPush]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
            have h1 : denoteArg (⟨.bool, b⟩ :: vsP) (.var 1) =
                some (.var (t := .bits w) ivNext) := by
              rw [hPush]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
            rw [h2, h1]; exact hJ0
        dsimp only [JComb] at hJC
        have hGetIvN : getPairIvVal w tAcc ivIsSecond (mkPairVal w tAcc ivIsSecond ivNext accNext) =
            ivNext := by cases ivIsSecond <;> rfl
        rw [hGetIvN] at hJC
        have hCmpEq : (if isLt then ivNext.ult bndA.val else ivNext.ule bndA.val) =
            (if isLt then decide (ivNext < bndA.val) else decide (ivNext ≤ bndA.val)) := by
          cases isLt <;> rfl
        constructor
        · intro ht
          have hOk : cmpBoundOk2 w isLt ivNext bndA.val := by
            dsimp only [cmpBoundOk2]; rw [← hCmpEq]; cases isLt <;> exact ht
          rw [ite_eq_left hOk] at hJC
          exact hJumpPair _ JDoWhile 0 (lookupL_0 _ _) hJC
        · intro hf
          change (if isLt then CmpOp.ult else CmpOp.ule).evalBits ivNext bndA.val = false at hf
          have hNot : ¬ cmpBoundOk2 w isLt ivNext bndA.val := by
            cases isLt <;>
              simp [cmpBoundOk2, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
                BitVec.le_def] at hf ⊢ <;>
              omega
          rw [ite_eq_right hNot] at hJC
          exact hJumpPair _ JExit 1 (lookupL_1 _ _ _) hJC
      · rw [ite_eq_right hCmp]
        have hClEx :=
          (closed_iff Γ Q X (exitBodies (lfp Γ Q X exitBodies)) (lfp Γ Q X exitBodies)).mp
          (lfp_closed hG hD hWfExit) .here (mkPairVal w tAcc ivIsSecond iv acc) m'
        apply hClEx
        dsimp only [exitBodies]; rw [denoteB_cons_eq, hPushExit]
        exact denote_stripJnzFalse_irrel (stripJnzFalse body) hFlsJ0 m'
          (hStepFalse JComb iv acc m' hCmp hbi)
  have hLe := lfp_le hClosed .here
  refine hInner JLoop JDoWhile JExit hJInit hLoopStep ?_ ?_
  · intro iv acc m' hnc hJL
    have hC : JComb (mkPairVal w tAcc ivIsSecond iv acc) m' :=
      hLe (mkPairVal w tAcc ivIsSecond iv acc) m' hJL
    dsimp only [JComb] at hC
    have hGet : getPairIvVal w tAcc ivIsSecond (mkPairVal w tAcc ivIsSecond iv acc) = iv := by
      cases ivIsSecond <;> rfl
    rw [hGet, ite_eq_right hnc] at hC; exact hC
  · intro iv acc m' hc hJL
    have hC : JComb (mkPairVal w tAcc ivIsSecond iv acc) m' :=
      hLe (mkPairVal w tAcc ivIsSecond iv acc) m' hJL
    dsimp only [JComb] at hC
    have hGet : getPairIvVal w tAcc ivIsSecond (mkPairVal w tAcc ivIsSecond iv acc) = iv := by
      cases ivIsSecond <;> rfl
    rw [hGet, ite_eq_left hc] at hC; exact hC

/-! ## Section 4: Generic `u×` 2-Param Unroll Chain & Wrapper WP (`mkUnrollWrapper2_wp`) -/

public theorem mkUnrollChain2_succ_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter lsAny : List ((ts : List Ty) × Cont ts)}
    {is32 ivIsSecond isLt : Bool} {tAcc : Ty}
    {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {body : TFlat rs}
    {JLoop JUnr : Cont (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    (iv0 : BitVec (if is32 then 32 else 64))
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hm : matchCountedBody2 is32 ivIsSecond tAcc #[] body = some (mkBound2 is32 isLt bnd))
    (hLoopStep : ∀ xs m', JLoop xs m' →
      wp Γ Q X (denote Val Cont body (pushTup xs vsOuter) (⟨_, JLoop⟩ :: lsOuter)) m')
    (hDone : ∀ (ivEnd : BitVec (if is32 then 32 else 64)) (accEnd : Val tAcc) (mEnd : Mem 64),
      iv0.toNat < ivEnd.toNat → ivEnd.toNat ≤ bndA.val.toNat →
      JLoop (mkPairVal _ tAcc ivIsSecond ivEnd accEnd) mEnd →
      JUnr (mkPairVal _ tAcc ivIsSecond ivEnd accEnd) mEnd) :
    ∀ (k : Nat) (iv : BitVec (if is32 then 32 else 64)) (acc : Val tAcc) (m : Mem 64),
      iv0.toNat ≤ iv.toNat → iv.toNat + (k + 1) ≤ bndA.val.toNat →
      JLoop (mkPairVal _ tAcc ivIsSecond iv acc) m →
      wp Γ Q X (denote Val Cont
        (mkUnrollChain2 (stripJnzTrue body)
          (if ivIsSecond then tAcc else .bits (if is32 then 32 else 64))
          (if ivIsSecond then .bits (if is32 then 32 else 64) else tAcc) (k + 1))
        (pushTup (mkPairVal _ tAcc ivIsSecond iv acc) vsOuter)
        (⟨_, JUnr⟩ :: lsAny)) m := by
  let w := if is32 then 32 else 64
  have hArm := matchCountedBody2_checkTrueArm body hm
  intro k
  induction k with
  | zero =>
    intro iv acc m hGe0 hSum hJL
    have hLt : iv < bndA.val := by rw [BitVec.lt_def]; omega
    have hCmp : cmpBoundOk2 w isLt iv bndA.val := by
      dsimp only [cmpBoundOk2]; cases isLt
      · simp [BitVec.le_def]; omega
      · simp [hLt]
    have hSt := stripJnzTrue_of_matchCounted2 (m0 := m) hBnd hCmp body sym2EnvMatch_empty hm
      (hLoopStep _ m hJL)
    dsimp only [mkUnrollChain2]
    refine checkTrueArm2_inline_wp (m0 := m) (vsLocal := []) (lsOuter := lsOuter)
      (lsTgt := ⟨_, JUnr⟩ :: lsAny) ?_ (stripJnzTrue body) sym2EnvMatch_empty hArm hSt
    intro accNext m' hJNext
    have hNextNat : (iv + BitVec.ofNat w 1).toNat = iv.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hW : 1 < 2 ^ w := by cases is32 <;> decide
      have hB : bndA.val.toNat < 2 ^ w := bndA.val.isLt
      rw [Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (by omega)]
    have hU := hDone (iv + BitVec.ofNat w 1) accNext m' (by omega) (by omega) hJNext
    rw [denote_jump_eq]
    cases ivIsSecond with
    | false =>
      have hL0 : lookupL (⟨pairSig (if is32 then 32 else 64) tAcc false, JUnr⟩ :: lsAny)
          [if false = true then tAcc else .bits (if is32 then 32 else 64),
           if false = true then .bits (if is32 then 32 else 64) else tAcc] 0 = some JUnr :=
        lookupL_0 _ _
      rw [hL0, denoteArgs_pair_eq]
      have h1 : denoteArg (pushTup (mkPairVal w tAcc false (iv + BitVec.ofNat w 1) accNext) vsOuter)
          (.var 1) = some (.var (t := .bits w) (iv + BitVec.ofNat w 1)) :=
        denoteArg_pairIvIdx (ivIsSecond := false) [] vsOuter (iv + BitVec.ofNat w 1) accNext
      have h0 : denoteArg (pushTup (mkPairVal w tAcc false (iv + BitVec.ofNat w 1) accNext) vsOuter)
          (.var 0) = some (.var (t := tAcc) accNext) :=
        denoteArg_pairAccIdx (ivIsSecond := false) [] vsOuter (iv + BitVec.ofNat w 1) accNext
      rw [h1, h0]; exact hU
    | true =>
      have hL0 : lookupL (⟨pairSig (if is32 then 32 else 64) tAcc true, JUnr⟩ :: lsAny)
          [if true = true then tAcc else .bits (if is32 then 32 else 64),
           if true = true then .bits (if is32 then 32 else 64) else tAcc] 0 = some JUnr :=
        lookupL_0 _ _
      rw [hL0, denoteArgs_pair_eq]
      have h1 : denoteArg (pushTup (mkPairVal w tAcc true (iv + BitVec.ofNat w 1) accNext) vsOuter)
          (.var 1) = some (.var (t := tAcc) accNext) :=
        denoteArg_pairAccIdx (ivIsSecond := true) [] vsOuter (iv + BitVec.ofNat w 1) accNext
      have h0 : denoteArg (pushTup (mkPairVal w tAcc true (iv + BitVec.ofNat w 1) accNext) vsOuter)
          (.var 0) = some (.var (t := .bits w) (iv + BitVec.ofNat w 1)) :=
        denoteArg_pairIvIdx (ivIsSecond := true) [] vsOuter (iv + BitVec.ofNat w 1) accNext
      rw [h1, h0]; exact hU
  | succ k' ih =>
    intro iv acc m hGe0 hSum hJL
    have hLt : iv < bndA.val := by rw [BitVec.lt_def]; omega
    have hCmp : cmpBoundOk2 w isLt iv bndA.val := by
      dsimp only [cmpBoundOk2]; cases isLt
      · simp [BitVec.le_def]; omega
      · simp [hLt]
    have hSt := stripJnzTrue_of_matchCounted2 (m0 := m) hBnd hCmp body sym2EnvMatch_empty hm
      (hLoopStep _ m hJL)
    dsimp only [mkUnrollChain2]
    refine checkTrueArm2_inline_wp (m0 := m) (vsLocal := []) (lsOuter := lsOuter)
      (lsTgt := ⟨_, JUnr⟩ :: lsAny) ?_ (stripJnzTrue body) sym2EnvMatch_empty hArm hSt
    intro accNext m' hJNext
    have hNextNat : (iv + BitVec.ofNat w 1).toNat = iv.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hW : 1 < 2 ^ w := by cases is32 <;> decide
      have hB : bndA.val.toNat < 2 ^ w := bndA.val.isLt
      rw [Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (by omega)]
    exact ih (iv + BitVec.ofNat w 1) accNext m' (by omega) (by omega) hJNext

public theorem ule_sub_iff_nat {w : Nat} {iv bnd : BitVec w} {u : Nat}
    (huW : u < 2 ^ w) (huB : u ≤ bnd.toNat) (_hle : iv.toNat ≤ bnd.toNat) :
    iv.ule (bnd - BitVec.ofNat w u) = decide (iv.toNat + u ≤ bnd.toNat) := by
  have hSub : (bnd - BitVec.ofNat w u).toNat = bnd.toNat - u := by
    have hLe : BitVec.ofNat w u ≤ bnd := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW]
      exact huB
    rw [BitVec.toNat_sub_of_le hLe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW]
  simp only [BitVec.ule, hSub]
  exact decide_eq_decide.mpr (by omega)

public theorem mkUnrollWrapper2_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 ivIsSecond isLt : Bool} {tAcc : Ty} {u : Nat}
    (hu2 : 2 ≤ u) (hu4 : u ≤ 4)
    {initArgs : Tup (Arg K) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    {initA : Tup (Arg Val) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {body : TFlat rs} {m : Mem 64}
    (hInit : denoteArgs vs initArgs = some initA)
    (hBnd : denoteArg vs bnd = some bndA)
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hm : matchCountedBody2 is32 ivIsSecond tAcc #[] body = some (mkBound2 is32 isLt bnd))
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [pairSig (if is32 then 32 else 64) tAcc ivIsSecond]) (.cons body .nil)
        (.jump (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond) 0 initArgs)) vs ls) m) :
    wp Γ Q X (denote Val Cont
      (mkUnrollWrapper2 (if is32 then 32 else 64) tAcc ivIsSecond isLt initArgs bnd body u)
      vs ls) m := by
  let w := if is32 then 32 else 64
  let sig := pairSig w tAcc ivIsSecond
  let t0 := if ivIsSecond then tAcc else .bits w
  let t1 := if ivIsSecond then .bits w else tAcc
  dsimp only [mkUnrollWrapper2]
  refine mkDoWhileTail2_wp hInit hBnd hFlsJ0 (matchCountedBody2_checkTrueArm body hm)
    (fun J iv acc m' hc h => stripJnzTrue_of_matchCounted2 (m0 :=
      m') hBnd hc body sym2EnvMatch_empty hm h)
    (fun J iv acc m' hnc h => stripJnzFalse_of_matchCounted2 (m0 :=
      m') hBnd hnc body sym2EnvMatch_empty hm h)
    hwp ?_
  intro JLoop JDoWhile JExit hJInit hLoopStep hExitOk hDwOk
  obtain ⟨initIvA, hdInitIv, hInitIvEq⟩ := denoteArg_getPairIv_val w tAcc ivIsSecond hInit
  have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [w]
  rw [wp_let_op2, hdInitIv, hBnd]
  refine liftOp_cmp_args_wp hwEq (o := if isLt then .ult else .ule) (a := initIvA) (b := bndA) ?_
  rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
  have hInitCmpEq : (if isLt then initIvA.val.ult bndA.val else initIvA.val.ule bndA.val) =
      (if isLt then decide (initIvA.val < bndA.val) else decide (initIvA.val ≤ bndA.val)) := by
    cases isLt <;> rfl
  have hShiftPre : ∀ (vsPre : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) {aV : Arg Val t},
      denoteArg vs a = some aV → denoteArg (vsPre ++ vs) (tArgShift vsPre.length a) = some aV :=
    fun vsPre _ a _ ha => by simpa [ha] using denoteArg_shiftArgAbove [] vsPre vs a
  have hShiftInit : ∀ (vsPre : List ((t : Ty) × Val t)),
      denoteArgs (vsPre ++ vs) (shiftTupAbove 0 vsPre.length initArgs) = some initA :=
    fun vsPre => by simpa [hInit] using denoteArgs_shiftTupAbove [] vsPre vs initArgs
  constructor
  · intro hInitTrue
    have hInitOk : cmpBoundOk2 w isLt initIvA.val bndA.val := by
      dsimp only [cmpBoundOk2]; rw [← hInitCmpEq]; cases isLt <;> exact hInitTrue
    have hInitLe : initIvA.val ≤ bndA.val := by
      dsimp only [cmpBoundOk2] at hInitOk
      cases isLt <;> simp [BitVec.le_def, BitVec.lt_def] at hInitOk ⊢ <;> omega
    let cInit : Bool := (if isLt then CmpOp.ult else CmpOp.ule).evalBits initIvA.val bndA.val
    have hBnd1 : denoteArg (⟨.bool, cInit⟩ :: vs) (tArgShift 1 bnd) = some bndA :=
      hShiftPre [⟨.bool, cInit⟩] bnd hBnd
    have hInitIv1 : denoteArg (⟨.bool,
      cInit⟩ :: vs) (tArgShift 1 (getPairIv w tAcc ivIsSecond initArgs)) =
        some initIvA := hShiftPre [⟨.bool, cInit⟩] _ hdInitIv
    rw [wp_let_op2, hBnd1, hInitIv1]
    refine liftOp_sub_args_wp hwEq (a := bndA) (b := initIvA) ?_
    rw [pushTup_singleton (t := Ty.bits w), wp_let_op2, denoteArg_var0]
    have hImmU : denoteArg (⟨.bits w, bndA.val - initIvA.val⟩ :: ⟨.bool, cInit⟩ :: vs)
        (.imm (BitVec.ofNat w u) : Arg K (.bits w)) = some (.imm (BitVec.ofNat w u)) := rfl
    rw [hImmU]
    refine liftOp_cmp_args_wp hwEq (o := .uge)
      (a := (.var (bndA.val - initIvA.val) : Arg Val (.bits w)))
      (b := (.imm (BitVec.ofNat w u) : Arg Val (.bits w))) ?_
    rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
    constructor
    · intro hGeU
      have huW : u < 2 ^ w := by
        cases is32 <;> · simp only [w, Bool.false_eq_true, ↓reduceIte]; omega
      have hRemGe : u ≤ (bndA.val - initIvA.val).toNat := by
        change CmpOp.uge.evalBits (bndA.val - initIvA.val) (BitVec.ofNat w u) = true at hGeU
        simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] at hGeU
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW] at hGeU
        exact hGeU
      have hSubNat : (bndA.val - initIvA.val).toNat = bndA.val.toNat - initIvA.val.toNat :=
        BitVec.toNat_sub_of_le hInitLe
      have huBnd : u ≤ bndA.val.toNat := by omega
      let cGeU : Bool := CmpOp.uge.evalBits
        (Arg.var (t := .bits w) (bndA.val - initIvA.val)).val
        (Arg.imm (t := .bits w) (BitVec.ofNat w u)).val
      let vs3 : List ((t : Ty) × Val t) := [⟨.bool, cGeU⟩, ⟨.bits w, bndA.val - initIvA.val⟩,
        ⟨.bool, cInit⟩]
      have hBnd3 : denoteArg (⟨.bool, cGeU⟩ :: ⟨.bits w, bndA.val - initIvA.val⟩ :: ⟨.bool,
        cInit⟩ :: vs)
          (tArgShift 3 bnd) = some bndA := hShiftPre vs3 bnd hBnd
      rw [wp_let_op2, hBnd3]
      have hImmU3 : denoteArg
          (⟨.bool, cGeU⟩ :: ⟨.bits w, bndA.val - initIvA.val⟩ :: ⟨.bool, cInit⟩ :: vs)
          (.imm (BitVec.ofNat w u) : Arg K (.bits w)) =
          some (.imm (BitVec.ofNat w u)) := rfl
      rw [hImmU3]
      refine liftOp_sub_args_wp hwEq (a := bndA) (b :=
        (.imm (BitVec.ofNat w u) : Arg Val (.bits w))) ?_
      rw [pushTup_singleton (t := Ty.bits w)]
      let lim := bndA.val - BitVec.ofNat w u
      let vs4 : List ((t : Ty) × Val t) := ⟨.bits w, lim⟩ :: vs3
      let vsAll := vs4 ++ vs
      let ls2 : List ((ts : List Ty) × Cont ts) := ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls
      have hG4 := ctx_diagV_of_vs (vs := vsAll); have hD2 := ctx_monoD_of_ls (ls := ls2)
      have hRelV4 := ctxRel_refl_vs (vs := vsAll); have hRelL2 := ctxRel_refl_ls (ls := ls2)
      rw [denote_group_eq]
      let hMw : (Ty.bits w).mask = Ty.bool := rfl
      let cmpOp : CmpOp := if isLt then .ult else .ule
      let chain : TFlat rs :=
        .let_ (op1 (.copy t0) (.var 2))
          (.let_ (op1 (.copy t1) (.var 2))
            (shiftTFlat 2 7 (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)))
      let wb : TFlat rs :=
        .let_ (op2 (.cmp .ule (.bits w) .bool hMw) (.var (pairIvIdx 0 ivIsSecond)) (.var 2))
          (.jnz (.var 0) chain
            (.let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) (.var (pairIvIdx 0 ivIsSecond +
              1)) (tArgShift 7 bnd))
              (.jnz (.var 0)
                (.jump (ts := [t0, t1]) 1 (.var 3, .var 2, ()))
                (.jump (ts := [t0, t1]) 2 (.var 3, .var 2, ())))))
      let wbBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
        denoteB Val Cont (.cons (ts := sig) wb .nil) vsAll (pushTup Js ls2)
      have hWfWb (Js₁ Js₂ : Tup Cont [sig]) :=
        denoteB_wf (.cons (ts := sig) wb .nil) hRelV4 (ctxRel_pushTup Js₁ Js₂ hRelL2)
      change wp Γ Q X (Expr.group wbBodies (fun Js =>
        denote Val Cont (.jump (ts :=
          sig) 0 (shiftTupAbove 0 4 initArgs)) vsAll (pushTup Js ls2))) m
      rw [wp_group_iff hG4 hD2 hWfWb (fun Js₁ Js₂ =>
        denote_wf (.jump (ts :=
          sig) 0 (shiftTupAbove 0 4 initArgs)) hRelV4 (ctxRel_pushTup Js₁ Js₂ hRelL2))]
      let JWide : Cont sig := (lfp Γ Q X wbBodies).fst
      have hPushW : pushTup (lfp Γ Q X wbBodies) ls2 = ⟨sig, JWide⟩ :: ls2 := by
        cases hEq : lfp Γ Q X wbBodies with
        | mk jw u' => cases u'; dsimp only [JWide]; rw [hEq]; rfl
      have hInit4 : denoteArgs vsAll (shiftTupAbove 0 4 initArgs) = some initA := hShiftInit vs4
      rw [hPushW, denote_jump_eq, lookupL_0, hInit4]; dsimp only; rw [wp_jump]
      have hWideInd : ∀ (remN : Nat) (iv : BitVec w) (acc : Val tAcc) (m' : Mem 64),
          iv.toNat ≤ bndA.val.toNat → bndA.val.toNat - iv.toNat = remN →
          JLoop (mkPairVal w tAcc ivIsSecond iv acc) m' →
          JWide (mkPairVal w tAcc ivIsSecond iv acc) m' := by
        intro remN
        refine Nat.strongRecOn (motive := fun remN =>
          ∀ (iv : BitVec w) (acc : Val tAcc) (m' : Mem 64),
            iv.toNat ≤ bndA.val.toNat → bndA.val.toNat - iv.toNat = remN →
            JLoop (mkPairVal w tAcc ivIsSecond iv acc) m' →
            JWide (mkPairVal w tAcc ivIsSecond iv acc) m') remN fun remN ih => by
          intro iv acc m' hLeN hRemEq hJL
          have hClW := (closed_iff Γ Q X (wbBodies (lfp Γ Q X wbBodies)) (lfp Γ Q X wbBodies)).mp
            (lfp_closed hG4 hD2 hWfWb) .here (mkPairVal w tAcc ivIsSecond iv acc) m'
          apply hClW
          dsimp only [wbBodies]; rw [denoteB_cons_eq, hPushW]
          change wp Γ Q X (denote Val Cont wb (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsAll)
            (⟨sig, JWide⟩ :: ls2)) m'
          dsimp only [wb]
          let vsW := pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsAll
          rw [wp_let_op2]
          have hdIvW : denoteArg vsW (.var (pairIvIdx 0 ivIsSecond)) =
              some (.var (t := .bits w) iv) :=
            denoteArg_pairIvIdx [] vsAll iv acc
          have hdLimW : denoteArg vsW (.var 2) = some (.var (t := .bits w) lim) := by
            cases ivIsSecond with
            | false =>
              have hP : vsW = ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: ⟨.bits w, lim⟩ :: (vs3 ++ vs) := rfl
              rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
            | true =>
              have hP : vsW = ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: ⟨.bits w, lim⟩ :: (vs3 ++ vs) := rfl
              rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
          rw [hdIvW, hdLimW]
          refine liftOp_cmp_args_wp hwEq (o := .ule)
            (a := (.var iv : Arg Val (.bits w))) (b := (.var lim : Arg Val (.bits w))) ?_
          rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
          let cCanU : Bool := CmpOp.ule.evalBits
            (Arg.var (t := .bits w) iv).val (Arg.var (t := .bits w) lim).val
          have hcCanU : cCanU = decide (iv.toNat + u ≤ bndA.val.toNat) :=
            ule_sub_iff_nat huW huBnd hLeN
          constructor
          · intro hCanU
            have hSum : iv.toNat + u ≤ bndA.val.toNat := by
              have h1 : decide (iv.toNat + u ≤ bndA.val.toNat) = true := by
                rw [← hcCanU]; exact hCanU
              simpa using h1
            have hStepChain : wp Γ Q X (denote Val Cont
                (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)
                (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs)
                (⟨sig, JWide⟩ :: ls2)) m' := by
              let k' := u - 1
              have hkEq : k' + 1 = u := by omega
              rw [← hkEq]
              refine mkUnrollChain2_succ_wp (lsOuter := ls) (lsAny := ls2) iv hBnd hm hLoopStep ?_
                k' iv acc m' (Nat.le_refl _) (by omega) hJL
              intro ivEnd accEnd mEnd hGt hEndLe hJEnd
              exact ih (bndA.val.toNat - ivEnd.toNat) (by omega) ivEnd accEnd mEnd hEndLe rfl hJEnd
            dsimp only [chain]
            cases ivIsSecond with
            | false =>
              have hP : vsW = ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: vsAll := rfl
              rw [wp_let_op1]
              have hC0 : denoteArg (⟨.bool, cCanU⟩ :: vsW) (.var 2) =
                  some (.var (t := t0) iv) := by
                rw [hP]; dsimp only [denoteArg, lookupV, listGet?]
                have hC : castTy (f := Val) (.bits w) t0 iv = some iv := castTy_self (V :=
                  Val) (.bits w) iv
                rw [hC]
              rw [hC0]; dsimp only [OpCode.wp]; rw [pushTup_singleton]
              rw [wp_let_op1]
              have hC1 : denoteArg (⟨t0, (Arg.var (t := t0) iv).val⟩ :: ⟨.bool,
                cCanU⟩ :: vsW) (.var 2) =
                  some (.var (t := t1) acc) := by
                rw [hP]; dsimp only [denoteArg, lookupV, listGet?]
                have hC : castTy tAcc t1 acc = some acc := castTy_self tAcc acc
                rw [hC]
              rw [hC1]; dsimp only [OpCode.wp]; rw [pushTup_singleton]
              let vPre : List ((t : Ty) × Val t) := [⟨tAcc, acc⟩, ⟨.bits w, iv⟩]
              let vMid : List ((t : Ty) × Val t) := ⟨.bool, cCanU⟩ :: ⟨tAcc, acc⟩ :: ⟨.bits w,
                iv⟩ :: vs4
              have hSh := denote_shiftTFlat Val Cont (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)
                vPre vMid vs (⟨sig, JWide⟩ :: ls2)
              have hEqL : ⟨t1, (Arg.var (t := t1) acc).val⟩ :: ⟨t0, (Arg.var (t := t0) iv).val⟩ ::
                  ⟨.bool, cCanU⟩ :: vsW = vPre ++ (vMid ++ vs) := rfl
              have hLen2 : vPre.length = 2 := rfl
              have hLen7 : vMid.length = 7 := rfl
              rw [hEqL]; rw [hLen2, hLen7] at hSh; rw [hSh]; exact hStepChain
            | true =>
              have hP : vsW = ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: vsAll := rfl
              rw [wp_let_op1]
              have hC0 : denoteArg (⟨.bool, cCanU⟩ :: vsW) (.var 2) =
                  some (.var (t := t0) acc) := by
                rw [hP]; dsimp only [denoteArg, lookupV, listGet?]
                have hC : castTy tAcc t0 acc = some acc := castTy_self tAcc acc
                rw [hC]
              rw [hC0]; dsimp only [OpCode.wp]; rw [pushTup_singleton]
              rw [wp_let_op1]
              have hC1 : denoteArg (⟨t0, (Arg.var (t := t0) acc).val⟩ :: ⟨.bool,
                cCanU⟩ :: vsW) (.var 2) =
                  some (.var (t := t1) iv) := by
                rw [hP]; dsimp only [denoteArg, lookupV, listGet?]
                have hC : castTy (f := Val) (.bits w) t1 iv = some iv := castTy_self (V :=
                  Val) (.bits w) iv
                rw [hC]
              rw [hC1]; dsimp only [OpCode.wp]; rw [pushTup_singleton]
              let vPre : List ((t : Ty) × Val t) := [⟨.bits w, iv⟩, ⟨tAcc, acc⟩]
              let vMid : List ((t : Ty) × Val t) := ⟨.bool, cCanU⟩ :: ⟨.bits w, iv⟩ :: ⟨tAcc,
                acc⟩ :: vs4
              have hSh := denote_shiftTFlat Val Cont (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)
                vPre vMid vs (⟨sig, JWide⟩ :: ls2)
              have hEqL : ⟨t1, (Arg.var (t := t1) iv).val⟩ :: ⟨t0, (Arg.var (t := t0) acc).val⟩ ::
                  ⟨.bool, cCanU⟩ :: vsW = vPre ++ (vMid ++ vs) := rfl
              have hLen2 : vPre.length = 2 := rfl
              have hLen7 : vMid.length = 7 := rfl
              rw [hEqL]; rw [hLen2, hLen7] at hSh; rw [hSh]; exact hStepChain
          · intro hNoU
            have hIv1 : denoteArg (⟨.bool, cCanU⟩ :: vsW) (.var (pairIvIdx 0 ivIsSecond + 1)) =
                some (.var (t := .bits w) iv) := by
              have := denoteArg_pairIvIdx (ivIsSecond := ivIsSecond) [⟨.bool, cCanU⟩] vsAll iv acc
              cases ivIsSecond <;> simpa [pairIvIdx] using this
            have hBnd7 : denoteArg (⟨.bool, cCanU⟩ :: vsW) (tArgShift 7 bnd) = some bndA := by
              have hP : ⟨.bool, cCanU⟩ :: vsW =
                  (⟨.bool, cCanU⟩ :: pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs4) ++ vs := by
                cases ivIsSecond <;> rfl
              have hL : (⟨.bool,
                cCanU⟩ :: pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs4).length = 7 := by
                cases ivIsSecond <;> rfl
              rw [hP, ← hL]; exact hShiftPre _ bnd hBnd
            rw [wp_let_op2, hIv1, hBnd7]
            refine liftOp_cmp_args_wp hwEq (o := if isLt then .ult else .ule)
              (a := (.var iv : Arg Val (.bits w))) (b := bndA) ?_
            rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
            have hJump2 : ∀ (b : Bool) (J0 : Cont sig) (j : Nat)
                (hLook : lookupL (⟨sig, JWide⟩ :: ls2) sig j = some J0),
                J0 (mkPairVal w tAcc ivIsSecond iv acc) m' →
                wp Γ Q X (denote Val Cont (.jump (ts := [t0, t1]) j (.var 3, .var 2, ()))
                  (⟨.bool, b⟩ :: ⟨.bool, cCanU⟩ :: vsW) (⟨sig, JWide⟩ :: ls2)) m' := by
              intro b J0 j hLook hJ0
              rw [denote_jump_eq]
              cases ivIsSecond with
              | false =>
                have hL : lookupL (⟨sig, JWide⟩ :: ls2) [t0, t1] j = some J0 := hLook
                have hP : vsW = ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: vsAll := rfl
                rw [hL, denoteArgs_pair_eq]
                have h3 : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCanU⟩ :: vsW) (.var 3) =
                    some (.var (t := .bits w) iv) := by
                  rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
                have h2 : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCanU⟩ :: vsW) (.var 2) =
                    some (.var (t := tAcc) acc) := by
                  rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
                rw [h3, h2]; exact hJ0
              | true =>
                have hL : lookupL (⟨sig, JWide⟩ :: ls2) [t0, t1] j = some J0 := hLook
                have hP : vsW = ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: vsAll := rfl
                rw [hL, denoteArgs_pair_eq]
                have h3 : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCanU⟩ :: vsW) (.var 3) =
                    some (.var (t := tAcc) acc) := by
                  rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
                have h2 : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCanU⟩ :: vsW) (.var 2) =
                    some (.var (t := .bits w) iv) := by
                  rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
                rw [h3, h2]; exact hJ0
            have hCmpEq : (if isLt then iv.ult bndA.val else iv.ule bndA.val) =
                (if isLt then decide (iv < bndA.val) else decide (iv ≤ bndA.val)) := by
              cases isLt <;> rfl
            constructor
            · intro ht
              have hc : cmpBoundOk2 w isLt iv bndA.val := by
                dsimp only [cmpBoundOk2]; rw [← hCmpEq]; cases isLt <;> exact ht
              exact hJump2 _ JDoWhile 1 (lookupL_1 _ _ _) (hDwOk iv acc m' hc hJL)
            · intro hf
              change (if isLt then CmpOp.ult else CmpOp.ule).evalBits iv bndA.val = false at hf
              have hnc : ¬ cmpBoundOk2 w isLt iv bndA.val := by
                cases isLt <;>
                  simp [cmpBoundOk2, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
                    BitVec.le_def] at hf ⊢ <;>
                  omega
              exact hJump2 _ JExit 2 (by
                dsimp only [ls2, lookupL, listGet?]; exact castListTy_self _ _)
                (hExitOk iv acc m' hnc hJL)
      have hEtaI := mkPairVal_eta w tAcc ivIsSecond (vals initA)
      rw [← hEtaI] at hJInit ⊢
      rw [← hInitIvEq]
      exact hWideInd (bndA.val.toNat - initIvA.val.toNat) initIvA.val
        (getPairAccVal w tAcc ivIsSecond (vals initA)) m
        (BitVec.le_def.mp hInitLe) rfl (by rw [hInitIvEq]; exact hJInit)
    · intro _
      let cGeU : Bool := CmpOp.uge.evalBits
        (Arg.var (t := .bits w) (bndA.val - initIvA.val)).val
        (Arg.imm (t := .bits w) (BitVec.ofNat w u)).val
      let vs3 : List ((t : Ty) × Val t) := [⟨.bool, cGeU⟩, ⟨.bits w, bndA.val - initIvA.val⟩,
        ⟨.bool, cInit⟩]
      have hInit3 : denoteArgs
          (⟨.bool, cGeU⟩ :: ⟨.bits w, bndA.val - initIvA.val⟩ :: ⟨.bool, cInit⟩ :: vs)
          (shiftTupAbove 0 3 initArgs) = some initA := hShiftInit vs3
      rw [denote_jump_eq, lookupL_0, hInit3]; dsimp only; rw [wp_jump]
      have hEtaI := mkPairVal_eta w tAcc ivIsSecond (vals initA)
      rw [← hEtaI] at hJInit ⊢
      exact hDwOk _ _ m (by rw [← hInitIvEq]; exact hInitOk) hJInit
  · intro hInitFalse
    let cInit : Bool := (if isLt then CmpOp.ult else CmpOp.ule).evalBits initIvA.val bndA.val
    change (if isLt then CmpOp.ult else CmpOp.ule).evalBits initIvA.val bndA.val =
      false at hInitFalse
    have hInitNot : ¬ cmpBoundOk2 w isLt initIvA.val bndA.val := by
      cases isLt <;>
        simp [cmpBoundOk2, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
          BitVec.le_def] at hInitFalse ⊢ <;>
        omega
    have hInit1 : denoteArgs (⟨.bool, cInit⟩ :: vs) (shiftTupAbove 0 1 initArgs) = some initA :=
      hShiftInit [⟨.bool, cInit⟩]
    rw [denote_jump_eq, lookupL_1, hInit1]; dsimp only; rw [wp_jump]
    have hEtaI := mkPairVal_eta w tAcc ivIsSecond (vals initA)
    rw [← hEtaI] at hJInit ⊢
    exact hExitOk _ _ m (by rw [← hInitIvEq]; exact hInitNot) hJInit

end ZeroPeelUnroll2
end LeanQbe.T
