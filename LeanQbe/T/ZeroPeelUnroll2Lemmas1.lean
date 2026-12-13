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
1. `Sym2Rel` / `Sym2EnvMatch` concrete value soundness (`argToSym2_correct`, `evalSym2Op1_correct`,
   `totalPure_let_wp_step2`).
2. `stripJnzTrue` / `stripJnzFalse` WP stepping for `matchCountedBody2`.
3. Shared 2-parameter bottom-tested `do-while` tail refinement (`mkDoWhileTail2_wp`), shared
   wrapper entry combinator (`countedWrapperEntry_wp`), and order-preserving `u×` chain unrolling
   (`mkUnrollWrapper2_wp`).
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
  cases ivIsSecond <;> (rcases xs with ⟨_, _, ⟨⟩⟩; rfl)

public theorem denoteArgs_mkPairTup {vs : List ((t : Ty) × Val t)} (w : Nat) (tAcc : Ty)
    (ivIsSecond : Bool) {iv : Arg K (.bits w)} {acc : Arg K tAcc}
    {ivA : Arg Val (.bits w)} {accA : Arg Val tAcc}
    (hiv : denoteArg vs iv = some ivA) (hacc : denoteArg vs acc = some accA) :
    ∃ pA, denoteArgs vs (mkPairTup w tAcc ivIsSecond iv acc) = some pA ∧
      vals pA = mkPairVal w tAcc ivIsSecond ivA.val accA.val := by
  cases ivIsSecond
  · refine ⟨(ivA, accA, ()), ?_, rfl⟩
    delta mkPairTup; dsimp only; rw [denoteArgs_pair_eq, hiv, hacc]
  · refine ⟨(accA, ivA, ()), ?_, rfl⟩
    delta mkPairTup; dsimp only; rw [denoteArgs_pair_eq, hacc, hiv]

private theorem denoteArgs_1 {vs : List ((t : Ty) × Val t)} {t : Ty} {a : Arg K t}
    {vA : Tup (Arg Val) [t]} (hd : denoteArgs vs (a, ()) = some vA) :
    ∃ aV, denoteArg vs a = some aV ∧ vA = (aV, ()) := by
  rw [denoteArgs_singleton_eq] at hd
  cases ha : denoteArg vs a <;> rw [ha] at hd <;> cases hd
  exact ⟨_, rfl, rfl⟩

private theorem denoteArgs_2 {vs : List ((t : Ty) × Val t)} {t1 t2 : Ty} {a : Arg K t1}
    {b : Arg K t2} {vA : Tup (Arg Val) [t1, t2]} (hd : denoteArgs vs (a, b, ()) = some vA) :
    ∃ aV bV, denoteArg vs a = some aV ∧ denoteArg vs b = some bV ∧ vA = (aV, bV, ()) := by
  rw [denoteArgs_pair_eq] at hd
  cases ha : denoteArg vs a <;> rw [ha] at hd
  case none => cases hd
  case some aV =>
    cases hb : denoteArg vs b <;> rw [hb] at hd <;> cases hd
    exact ⟨aV, _, rfl, rfl, rfl⟩

private theorem denoteArgs_3 {vs : List ((t : Ty) × Val t)} {t1 t2 t3 : Ty}
    {a : Arg K t1} {b : Arg K t2} {c : Arg K t3} {vA : Tup (Arg Val) [t1, t2, t3]}
    (hd : denoteArgs vs (a, b, c, ()) = some vA) :
    ∃ aV bV cV, denoteArg vs a = some aV ∧ denoteArg vs b = some bV ∧ denoteArg vs c = some cV ∧
      vA = (aV, bV, cV, ()) := by
  rw [denoteArgs_cons_eq (ts := [t2, t3])] at hd
  cases ha : denoteArg vs a <;> rw [ha] at hd
  case none => cases hd
  case some aV =>
    cases hbc : denoteArgs (ts := [t2, t3]) vs (b, c, ()) <;> rw [hbc] at hd <;> cases hd
    obtain ⟨bV, cV, hb, hc, rfl⟩ := denoteArgs_2 hbc
    exact ⟨aV, bV, cV, rfl, hb, hc, rfl⟩

public theorem denoteArg_getPairIv {vs : List ((t : Ty) × Val t)} (w : Nat) (tAcc : Ty)
    (ivIsSecond : Bool) {args : Tup (Arg K) (pairSig w tAcc ivIsSecond)}
    {pA : Tup (Arg Val) (pairSig w tAcc ivIsSecond)}
    (h : denoteArgs vs args = some pA) :
    denoteArg vs (getPairIv w tAcc ivIsSecond args) =
      some (.var (getPairIvVal w tAcc ivIsSecond (vals pA))) ∨
    ∃ a : Arg Val (.bits w), denoteArg vs (getPairIv w tAcc ivIsSecond args) = some a ∧
      a.val = getPairIvVal w tAcc ivIsSecond (vals pA) := by
  right
  cases ivIsSecond <;> rcases args with ⟨a0, a1, ⟨⟩⟩ <;>
    obtain ⟨v0, v1, h0, h1, rfl⟩ := denoteArgs_2 h
  · exact ⟨v0, h0, rfl⟩
  · exact ⟨v1, h1, rfl⟩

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
  | .bits _, _ => by delta castTy; dsimp only; rw [dite_eq_left rfl]
  | .float _, _ => by delta castTy; dsimp only; rw [dite_eq_left rfl]
  | .pair a b, _ => by delta castTy; dsimp only; rw [tyDecEq_self a, tyDecEq_self b]

open PassFlatKit (denoteArg_var_of_listGet?)

public theorem denoteArg_pairIvIdx {w : Nat} {tAcc : Ty} {ivIsSecond : Bool}
    (vsLocal vsRest : List ((t : Ty) × Val t)) (iv : BitVec w) (acc : Val tAcc) :
    denoteArg (vsLocal ++ pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsRest)
      (.var (pairIvIdx vsLocal.length ivIsSecond)) = some (.var (t := .bits w) iv) := by
  refine denoteArg_var_of_listGet? ?_
  rw [listGet?_eq_getElem?]
  cases ivIsSecond
  · change (vsLocal ++ ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: vsRest)[vsLocal.length + 1]? = _
    rw [List.getElem?_append_right (by omega),
      show vsLocal.length + 1 - vsLocal.length = 1 by omega]; rfl
  · change (vsLocal ++ ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: vsRest)[vsLocal.length]? = _
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

public theorem denoteArg_pairAccIdx {w : Nat} {tAcc : Ty} {ivIsSecond : Bool}
    (vsLocal vsRest : List ((t : Ty) × Val t)) (iv : BitVec w) (acc : Val tAcc) :
    denoteArg (vsLocal ++ pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsRest)
      (.var (pairAccIdx vsLocal.length ivIsSecond)) = some (.var (t := tAcc) acc) := by
  refine denoteArg_var_of_listGet? ?_
  rw [listGet?_eq_getElem?]
  cases ivIsSecond
  · change (vsLocal ++ ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: vsRest)[vsLocal.length]? = _
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · change (vsLocal ++ ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: vsRest)[vsLocal.length + 1]? = _
    rw [List.getElem?_append_right (by omega),
      show vsLocal.length + 1 - vsLocal.length = 1 by omega]; rfl

private theorem isTotalPureOp_eq : ∀ {as rs : List Ty} (c : OpCode as rs),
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
  | _, _, .fcvt _ _ | _, _, .vfcvt _ _ | _, _, .prefetch _ | _, _, .urem0 _ | _, _, .srem0 _
  | _, _, .pcmpMask _ _ | _, _, .vmovemask _ | _, _, .splat _ _ | _, _, .insertLane _ _ _
  | _, _, .extractLane _ _ _ | _, _, .perm128 _ _ | _, _, .permd _ _
  | _, _, .declassify _ => rfl

private theorem opCode_wp_totalPure2_det {as rs : List Ty} (code : OpCode as rs)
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
  rw [denote_let_eq]; delta op1; dsimp only; rw [denoteArgs_singleton_eq]
  cases denoteArg vs a <;> rfl

public theorem wp_let_op2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {t1 t2 : Ty}
    (code : OpCode [t1, t2] ts) (a : Arg K t1) (b : Arg K t2) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op2 code a b) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b with
      | some va, some vb =>
        code.wp (va.val, vb.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _ => False := by
  rw [denote_let_eq]; delta op2; dsimp only; rw [denoteArgs_pair_eq]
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

private theorem sym2EnvMatch_push_other {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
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

private theorem castTy_eq_ty {V : Ty → Type} :
    ∀ {t1 t2 : Ty} {v1 : V t1} {v2 : V t2}, castTy t1 t2 v1 = some v2 → t1 = t2
  | .bool, .bool, _, _, _ => rfl
  | .bits w1, .bits w2, _, _, h => by
    delta castTy at h; dsimp only at h
    if hw : w1 = w2 then exact congrArg Ty.bits hw else rw [dite_eq_right hw] at h; cases h
  | .float f1, .float f2, _, _, h => by
    delta castTy at h; dsimp only at h
    if hf : f1 = f2 then exact congrArg Ty.float hf else rw [dite_eq_right hf] at h; cases h
  | .pair a1 b1, .pair a2 b2, _, _, h => by
    delta castTy at h; dsimp only at h
    cases ha : tyDecEq a1 a2 <;> rw [ha] at h
    case isFalse => cases h
    case isTrue ea =>
      cases hb : tyDecEq b1 b2 <;> rw [hb] at h
      case isFalse => cases h
      case isTrue eb => exact ea ▸ eb ▸ rfl
  | .bool, .bits _, _, _, h | .bool, .float _, _, _, h | .bool, .pair _ _, _, _, h
  | .bits _, .bool, _, _, h | .bits _, .float _, _, _, h | .bits _, .pair _ _, _, _, h
  | .float _, .bool, _, _, h | .float _, .bits _, _, _, h | .float _, .pair _ _, _, _, h
  | .pair _ _, .bool, _, _, h | .pair _ _, .bits _, _, _, h | .pair _ _, .float _, _, _, h => by
    cases h

public theorem argToSym2_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 ivIsSecond : Bool} {tAcc : Ty}
    {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array Sym2}
    (hm : Sym2EnvMatch vsOuter m0 is32 tAcc iVal accVal vsLocal env)
    {t : Ty} (a : Arg K t) {valA : Arg Val t}
    (hd : denoteArg (vsLocal ++ pushTup (mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond
      iVal accVal) vsOuter) a = some valA) :
    Sym2Rel vsOuter m0 is32 tAcc iVal accVal (argToSym2 is32 ivIsSecond tAcc env a)
      ⟨t, valA.val⟩ := by
  cases a with
  | imm c =>
    cases hd
    cases t with
    | bits w =>
      if h64 : w = 64 then subst h64; rfl
      else if h32 : w = 32 then subst h32; rfl
      else rw [argToSym2_imm_bits_ne is32 ivIsSecond tAcc env h64 h32 c]; trivial
    | _ => trivial
  | var idx =>
    dsimp only [K] at idx; rw [argToSym2_var]; dsimp only
    have hLen := hm.1
    if h1 : idx < env.size then
      rw [ite_eq_left h1]
      have hlt : idx < vsLocal.length := by omega
      delta denoteArg lookupV at hd; dsimp only at hd
      rw [listGet?_eq_getElem?, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hd
      dsimp only at hd
      have hRel := hm.2 idx hlt
      cases hEqT : vsLocal[idx] with
      | mk t' v' =>
        rw [hEqT] at hd hRel
        cases hCast : castTy t' t v' <;> rw [hCast] at hd
        case none => cases hd
        case some v'' =>
          cases hd; have hEq := castTy_eq_ty hCast; subst hEq
          rw [castTy_self] at hCast; cases hCast; exact hRel
    else
      rw [ite_eq_right h1]
      if h2 : idx = pairIvIdx env.size ivIsSecond then
        simp only [h2, beq_self_eq_true, ↓reduceIte]
        if htIv : ((is32 && t == i32) || (!is32 && t == i64)) = true then
          rw [ite_eq_left htIv]
          have htEq : t = .bits (if is32 then 32 else 64) := by
            cases is32 <;> simp at htIv <;> exact htIv
          subst htEq
          have hIv := denoteArg_pairIvIdx vsLocal vsOuter iVal accVal
            (w := if is32 then 32 else 64) (tAcc := tAcc) (ivIsSecond := ivIsSecond)
          rw [← hLen] at hIv; rw [h2, hIv] at hd; cases hd; rfl
        else rw [ite_eq_right htIv]; trivial
      else
        rw [ite_eq_right (by simp [beq_false_of_ne h2])]
        if h3 : idx = pairAccIdx env.size ivIsSecond then
          simp only [h3, beq_self_eq_true, ↓reduceIte]
          if htAcc : t = tAcc then
            subst htAcc; simp only [beq_self_eq_true, ↓reduceIte]
            have hAcc := denoteArg_pairAccIdx vsLocal vsOuter iVal accVal
              (w := if is32 then 32 else 64) (tAcc := t) (ivIsSecond := ivIsSecond)
            rw [← hLen] at hAcc; rw [h3, hAcc] at hd; cases hd; rfl
          else rw [ite_eq_right (by simp [beq_false_of_ne htAcc])]; trivial
        else
          rw [ite_eq_right (by simp [beq_false_of_ne h3])]
          if h4 : env.size + 2 ≤ idx then
            rw [ite_eq_left h4]
            have hOuter : denoteArg vsOuter (.var (idx - (env.size + 2))) = some valA := by
              delta denoteArg lookupV at hd ⊢; dsimp only at hd ⊢
              rw [listGet?_eq_getElem?] at hd ⊢
              have hSub : idx - vsLocal.length = (idx - (env.size + 2)) + 2 := by omega
              cases ivIsSecond <;>
                (delta mkPairVal at hd; dsimp only [pushTup] at hd
                 rw [List.getElem?_append_right (by omega), hSub] at hd; exact hd)
            if ht64 : t = i64 then
              subst ht64; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨valA, hOuter, rfl⟩
            else
              rw [ite_eq_right (by simp [beq_false_of_ne ht64])]
              if ht32 : t = i32 then
                subst ht32; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨valA, hOuter, rfl⟩
              else rw [ite_eq_right (by simp [beq_false_of_ne ht32])]; trivial
          else rw [ite_eq_right h4]; trivial

private theorem sym2ToOuter64_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 64} {a : Arg K i64}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i64, v⟩)
    (hm : sym2ToOuter64 s = some a) :
    ∃ aV : Arg Val i64, denoteArg vsOuter a = some aV ∧ aV.val = v := by
  rcases sym2ToOuter64_elim hm with ⟨_, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨aV, hda, heq⟩ := hs; exact ⟨aV, hda, (sigma_val_eq heq).symm⟩
  · exact ⟨.imm c, rfl, (sigma_val_eq hs).symm⟩

private theorem sym2ToOuter32_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 32} {a : Arg K i32}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i32, v⟩)
    (hm : sym2ToOuter32 s = some a) :
    ∃ aV : Arg Val i32, denoteArg vsOuter a = some aV ∧ aV.val = v := by
  rcases sym2ToOuter32_elim hm with ⟨_, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨aV, hda, heq⟩ := hs; exact ⟨aV, hda, (sigma_val_eq heq).symm⟩
  · exact ⟨.imm c, rfl, (sigma_val_eq hs).symm⟩

private theorem sym2ToBaseDisp_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 64} {bArg : Arg K i64} {disp : BitVec 64}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i64, v⟩)
    (hm : sym2ToBaseDisp s = some (bArg, disp)) :
    ∃ bA : Arg Val i64, denoteArg vsOuter bArg = some bA ∧ bA.val + disp = v := by
  rcases sym2ToBaseDisp_elim hm with
    ⟨_, rfl, rfl, rfl⟩ | ⟨c, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩
  · obtain ⟨aV, hda, heq⟩ := hs
    exact ⟨aV, hda, by rw [BitVec.add_zero]; exact (sigma_val_eq heq).symm⟩
  · exact ⟨.imm c, rfl, by rw [BitVec.add_zero]; exact (sigma_val_eq hs).symm⟩
  · obtain ⟨vx, vy, ⟨aV, hda, hxe⟩, hy, heq⟩ := hs
    exact ⟨aV, hda, by rw [← sigma_val_eq hxe, ← sigma_val_eq hy, ← sigma_val_eq heq]⟩
  · obtain ⟨vx, vy, hx, ⟨aV, hda, hye⟩, heq⟩ := hs
    exact ⟨aV, hda,
      by rw [← sigma_val_eq hye, ← sigma_val_eq hx, BitVec.add_comm, ← sigma_val_eq heq]⟩

private theorem matchIdxOff_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 64} {o? : Option (Arg K i64)}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i64, v⟩)
    (hm : matchIdxOff is32 s = some o?) :
    ∃ oVal : BitVec 64, offVal2 vsOuter o? = some oVal ∧ iVal.setWidth 64 + oVal = v := by
  have hOffSome : ∀ {o : Arg K i64} {oA : Arg Val i64},
      denoteArg vsOuter o = some oA → offVal2 vsOuter (some o) = some oA.val := by
    intro o oA hdo; change (denoteArg vsOuter o).map Arg.val = _; rw [hdo]; rfl
  rcases matchIdxOff_elim hm with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨x, o, rfl, hEq, ho, rfl⟩ | ⟨x, o, rfl, hEq, ho, rfl⟩
  · exact ⟨0#64, rfl, by rw [BitVec.add_zero]; exact (sigma_val_eq hs.2).symm⟩
  · refine ⟨0#64, rfl, ?_⟩
    have hsw : iVal.setWidth 64 = iVal := rfl
    rw [BitVec.add_zero, hsw]; exact (sigma_val_eq hs).symm
  · rcases hEq with rfl | rfl <;> obtain ⟨va, vb, ha, hb, heq⟩ := hs
    · obtain ⟨oA, hdo, hov⟩ := sym2ToOuter64_correct hb ho
      exact ⟨oA.val, hOffSome hdo, by rw [← sigma_val_eq ha.2, hov, sigma_val_eq heq]⟩
    · obtain ⟨oA, hdo, hov⟩ := sym2ToOuter64_correct ha ho
      exact ⟨oA.val, hOffSome hdo,
        by rw [← sigma_val_eq hb.2, hov, BitVec.add_comm, sigma_val_eq heq]⟩
  · have hsw : iVal.setWidth 64 = iVal := rfl
    rcases hEq with rfl | rfl <;> obtain ⟨va, vb, ha, hb, heq⟩ := hs
    · obtain ⟨oA, hdo, hov⟩ := sym2ToOuter64_correct hb ho
      exact ⟨oA.val, hOffSome hdo, by rw [hsw, ← sigma_val_eq ha, hov, sigma_val_eq heq]⟩
    · obtain ⟨oA, hdo, hov⟩ := sym2ToOuter64_correct ha ho
      exact ⟨oA.val, hOffSome hdo,
        by rw [hsw, ← sigma_val_eq hb, hov, BitVec.add_comm, sigma_val_eq heq]⟩

public theorem matchAddrU32_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec 64} {bArg : Arg K i64} {disp : BitVec 64} {o? : Option (Arg K i64)}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨i64, v⟩)
    (hm : matchAddrU32 is32 s = some (bArg, disp, o?)) :
    ∃ (bA : Arg Val i64) (oVal : BitVec 64),
      denoteArg vsOuter bArg = some bA ∧ offVal2 vsOuter o? = some oVal ∧
      scanElemAddr bA.val disp oVal (iVal.setWidth 64) = v := by
  obtain ⟨p, inner, hEq, hbd, hof⟩ := matchAddrU32_elim hm
  have hGo : ∀ vp vi, Sym2Rel vsOuter m0 is32 tAcc iVal accVal p ⟨i64, vp⟩ →
      Sym2Rel vsOuter m0 is32 tAcc iVal accVal (.shlConst64 inner 2) ⟨i64, vi⟩ → vp + vi = v →
      ∃ bA oVal, denoteArg vsOuter bArg = some bA ∧ offVal2 vsOuter o? = some oVal ∧
        scanElemAddr bA.val disp oVal (iVal.setWidth 64) = v := by
    intro vp vi hp hi hsum
    obtain ⟨bA, hdb, hbv⟩ := sym2ToBaseDisp_correct hp hbd
    obtain ⟨vIn, hIn, hShEq⟩ := hi
    obtain ⟨oVal, hdo, hov⟩ := matchIdxOff_correct hIn hof
    refine ⟨bA, oVal, hdb, hdo, ?_⟩
    delta scanElemAddr; rw [hbv, hov, ← sigma_val_eq hShEq, hsum]
  rcases hEq with rfl | rfl <;> obtain ⟨vx, vy, hx, hy, heq⟩ := hs
  · exact hGo vx vy hx hy (sigma_val_eq heq).symm
  · exact hGo vy vx hy hx (by rw [BitVec.add_comm]; exact (sigma_val_eq heq).symm)

public theorem matchInc1Sym2_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
    {is32 : Bool} {tAcc : Ty} {iVal : BitVec (if is32 then 32 else 64)} {accVal : Val tAcc}
    {s : Sym2} {v : BitVec (if is32 then 32 else 64)}
    (hs : Sym2Rel vsOuter m0 is32 tAcc iVal accVal s ⟨.bits (if is32 then 32 else 64), v⟩)
    (hm : matchInc1Sym2 is32 s = true) :
    v = iVal + BitVec.ofNat (if is32 then 32 else 64) 1 := by
  rcases matchInc1Sym2_elim hm with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    obtain ⟨va, vb, ha, hb, heq⟩ := hs
  · rw [sigma_val_eq heq, sigma_val_eq ha, sigma_val_eq hb]; rfl
  · rw [sigma_val_eq heq, sigma_val_eq ha, sigma_val_eq hb, BitVec.add_comm]; rfl
  · rw [sigma_val_eq heq, sigma_val_eq ha, sigma_val_eq hb]; rfl
  · rw [sigma_val_eq heq, sigma_val_eq ha, sigma_val_eq hb, BitVec.add_comm]; rfl

private theorem evalSym2Op1_correct {vsOuter : List ((t : Ty) × Val t)} {m0 : Mem 64}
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
  let vsF := vsLocal ++ pushTup (mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond
    iVal accVal) vsOuter
  refine (evalSym2Op1_elim
    (P := fun {ts} op' s' => ∀ (ht : ts = [t]) (vA : Tup (Arg Val) op'.sig),
      denoteArgs vsF op'.args = some vA →
      op'.code.wp (vals vA) (fun xs => xs = ht ▸ (r, ())) →
      Sym2Rel vsOuter m0 is32 tAcc iVal accVal s' ⟨t, r⟩)
    (fun _ _ _ _ _ => trivial)
    (fun a _ ht vA hd hw => by
      cases ht; obtain ⟨aV, ha, rfl⟩ := denoteArgs_1 hd
      dsimp only [OpCode.wp, vals] at hw; cases hw; exact argToSym2_correct hm a ha)
    (fun a h32 hsa ht vA hd hw => by
      cases ht; subst h32; obtain ⟨aV, ha, rfl⟩ := denoteArgs_1 hd
      dsimp only [OpCode.wp, vals] at hw; cases hw
      have hr := argToSym2_correct hm a ha; rw [hsa] at hr; exact ⟨rfl, by rw [sigma_val_eq hr]⟩)
    (fun a b ht vA hd hw => by
      cases ht; obtain ⟨aV, bV, ha, hb, rfl⟩ := denoteArgs_2 hd
      dsimp only [OpCode.wp, vals, lift2] at hw; cases hw
      exact ⟨aV.val, bV.val, argToSym2_correct hm a ha, argToSym2_correct hm b hb, rfl⟩)
    (fun a b bd dp of? hOr ht vA hd hw => by
      cases ht; obtain ⟨aV, bV, ha, hb, rfl⟩ := denoteArgs_2 hd
      dsimp only [OpCode.wp, vals, lift2] at hw; cases hw
      have hra := argToSym2_correct hm a ha; have hrb := argToSym2_correct hm b hb
      rcases hOr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hra; rw [h2] at hrb; obtain ⟨bA, oVal, v, hdb, hdo, hld, hv⟩ := hrb
        exact ⟨aV.val, bA, oVal, v, hra.symm, hdb, hdo, hld, by rw [sigma_val_eq hv]⟩
      · rw [h1] at hra; rw [h2] at hrb; obtain ⟨bA, oVal, v, hdb, hdo, hld, hv⟩ := hra
        exact ⟨bV.val, bA, oVal, v, hrb.symm, hdb, hdo, hld,
          by rw [sigma_val_eq hv, BitVec.add_comm]⟩)
    (fun a b ht vA hd hw => by
      cases ht; obtain ⟨aV, bV, ha, hb, rfl⟩ := denoteArgs_2 hd
      dsimp only [OpCode.wp, vals, Ty.hasFloat, lift2] at hw; cases hw
      exact ⟨aV.val, bV.val, argToSym2_correct hm a ha, argToSym2_correct hm b hb, rfl⟩)
    (fun a b c hsb ht vA hd hw => by
      cases ht; obtain ⟨aV, bV, ha, hb, rfl⟩ := denoteArgs_2 hd
      dsimp only [OpCode.wp, vals, Ty.hasFloat, lift2] at hw; cases hw
      have hrb := argToSym2_correct hm b hb; rw [hsb] at hrb
      exact ⟨aV.val, argToSym2_correct hm a ha, by rw [sigma_val_eq hrb]⟩)
    (fun c vf bd dp of? tgt hsc hsf ht vA hd hw => by
      cases ht; obtain ⟨cV, vtV, vfV, hc, hvt, hvf, rfl⟩ := denoteArgs_3 hd
      cases hvt; dsimp only [OpCode.wp, vals] at hw; cases hw
      have hrc := argToSym2_correct hm c hc; have hrf := argToSym2_correct hm vf hvf
      rw [hsc] at hrc; rw [hsf] at hrf
      obtain ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, hvEq⟩ := hrc
      refine ⟨vfV.val, bA, oVal, tgtA, v, hrf.symm, hdb, hdo, hdt, hld, ?_⟩
      rw [sigma_val_eq hvEq]; cases decide (v = tgtA.val) <;> cases vfV.val <;> rfl)
    (fun a b bd dp of? tgt hOr ht vA hd hw => by
      cases ht; obtain ⟨aV, bV, ha, hb, rfl⟩ := denoteArgs_2 hd
      dsimp only [OpCode.wp, vals, lift2] at hw; cases hw
      have hra := argToSym2_correct hm a ha; have hrb := argToSym2_correct hm b hb
      rcases hOr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hra; rw [h2] at hrb
        obtain ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, hvEq⟩ := hra
        exact ⟨bV.val, bA, oVal, tgtA, v, hrb.symm, hdb, hdo, hdt, hld,
          by rw [sigma_val_eq hvEq, Bool.or_comm]⟩
      · rw [h1] at hra; rw [h2] at hrb
        obtain ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, hvEq⟩ := hrb
        exact ⟨aV.val, bA, oVal, tgtA, v, hra.symm, hdb, hdo, hdt, hld,
          by rw [sigma_val_eq hvEq]⟩)
    (fun o hM a b isLt bnd h32 hOr ht vA hd hw => by
      cases ht; subst h32; cases hM; obtain ⟨aV, bV, ha, hb, rfl⟩ := denoteArgs_2 hd
      dsimp only [OpCode.wp, vals, Ty.hasFloat, liftCmp] at hw; cases hw
      have hra := argToSym2_correct hm a ha; have hrb := argToSym2_correct hm b hb
      rcases hOr with ⟨hO, hIv, hOut⟩ | ⟨hO, hIv, hOut⟩
      · rw [hIv] at hra; obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter64_correct hrb hOut
        refine ⟨rfl, bndA, hdb, ?_⟩; rw [sigma_val_eq hra, hbv]
        rcases hO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def]
      · rw [hIv] at hrb; obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter64_correct hra hOut
        refine ⟨rfl, bndA, hdb, ?_⟩; rw [sigma_val_eq hrb, hbv]
        rcases hO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def])
    (fun o hM a b isLt bnd h32 hOr ht vA hd hw => by
      cases ht; subst h32; cases hM; obtain ⟨aV, bV, ha, hb, rfl⟩ := denoteArgs_2 hd
      dsimp only [OpCode.wp, vals, Ty.hasFloat, liftCmp] at hw; cases hw
      have hra := argToSym2_correct hm a ha; have hrb := argToSym2_correct hm b hb
      rcases hOr with ⟨hO, hIv, hOut⟩ | ⟨hO, hIv, hOut⟩
      · rw [hIv] at hra; obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter32_correct hrb hOut
        refine ⟨rfl, bndA, hdb, ?_⟩; rw [sigma_val_eq hra, hbv]
        rcases hO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def]
      · rw [hIv] at hrb; obtain ⟨bndA, hdb, hbv⟩ := sym2ToOuter32_correct hra hOut
        refine ⟨rfl, bndA, hdb, ?_⟩; rw [sigma_val_eq hrb, hbv]
        rcases hO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def])
    (fun hM a b bd dp of? tgt hOr ht vA hd hw => by
      cases ht; cases hM; obtain ⟨aV, bV, ha, hb, rfl⟩ := denoteArgs_2 hd
      dsimp only [OpCode.wp, vals, Ty.hasFloat, liftCmp] at hw; cases hw
      have hra := argToSym2_correct hm a ha; have hrb := argToSym2_correct hm b hb
      rcases hOr with ⟨hL, hOut⟩ | ⟨hL, hOut⟩
      · rw [hL] at hra; obtain ⟨bA, oVal, v, hdb, hdo, hld, hvEq⟩ := hra
        obtain ⟨tgtA, hdt, htv⟩ := sym2ToOuter32_correct hrb hOut
        exact ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld,
          by rw [sigma_val_eq hvEq, htv]; simp [CmpOp.evalBits]⟩
      · rw [hL] at hrb; obtain ⟨bA, oVal, v, hdb, hdo, hld, hvEq⟩ := hrb
        obtain ⟨tgtA, hdt, htv⟩ := sym2ToOuter32_correct hra hOut
        exact ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld,
          by rw [sigma_val_eq hvEq, htv]; simp [CmpOp.evalBits, eq_comm]⟩)
    op he) rfl valArgs hda hwp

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
  cases ts with
  | nil =>
    rw [evalSym2Op_nil]
    exact sym2EnvMatch_push_other hm v [] rfl (fun _ h => by nomatch h)
  | cons t ts' =>
    cases ts' with
    | cons _ _ =>
      rw [evalSym2Op_cons2]
      exact sym2EnvMatch_push_other hm v _ (List.length_map _)
        (fun s hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl)
    | nil =>
      rw [evalSym2Op_singleton]
      cases he : evalSym2Op1 is32 ivIsSecond tAcc env op with
      | none =>
        exact sym2EnvMatch_push_other hm v [.other] rfl
          (fun _ hs => by rcases List.mem_singleton.mp hs with rfl; rfl)
      | some s =>
        rcases v with ⟨r, ⟨⟩⟩; dsimp only [Option.getD]
        have happ : env ++ [s].toArray = env.push s := by apply Array.toList_inj.mp; simp
        rw [pushTup_singleton, happ]
        exact sym2EnvMatch_push1 hm (evalSym2Op1_correct hm op hda hvEq he)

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
    cases ha : denoteArg vs a <;> rw [ha] at hda
    case none => cases hda
    case some va' =>
      cases has : denoteArgs vs as <;> rw [has] at hda <;> cases hda
      rw [letBindTup_cons, wp_let_op1]
      have hSh : denoteArg (vsPre ++ vs) (shiftArgAbove 0 vsPre.length a) = some va := by
        simpa [ha] using denoteArg_shiftArgAbove [] vsPre vs a
      rw [hSh]; dsimp only [OpCode.wp]; rw [pushTup_singleton]
      simpa [List.length_cons, List.cons_append] using
        denote_letBindTup_wp as (⟨t, va.val⟩ :: vsPre) vs ls body m has
          (by simpa [pushTup_cons_eq, vals] using hwp)

private theorem checkTrueArm2_inline_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
  | .let_ op k, _, _, _, hEnv, hc, hwp => by
    rw [checkTrueArm2_let, Bool.and_eq_true] at hc
    rw [inlineJumpTarget2_let, denote_let_eq]
    rw [denote_let_eq] at hwp
    cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some valArgs =>
      dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
      obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hc.1 hda hwp
      refine hBack _ ?_
      rw [pushTup_append_assoc] at hP ⊢
      have hRec := checkTrueArm2_inline_wp hNext k hm' hc.2 hP
      rw [pushTup_length, Nat.add_comm] at hRec
      simpa [Nat.add_comm] using hRec
  | .load t a k, _, vsLocal, _, hEnv, hc, hwp => by
    rw [checkTrueArm2_load] at hc; rw [inlineJumpTarget2_load, denote_load_eq]
    rw [denote_load_eq] at hwp
    cases hda : denoteArg _ a <;> rw [hda] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some va =>
      dsimp only [wp] at hwp ⊢; obtain ⟨v, hlv, hk⟩ := hwp
      refine ⟨v, hlv, ?_⟩
      simpa [List.length_cons] using checkTrueArm2_inline_wp hNext k (vsLocal := ⟨t, v⟩ :: vsLocal)
        (sym2EnvMatch_push1 (s := .other) hEnv trivial) hc hk
  | .store v a k, _, _, _, hEnv, hc, hwp => by
    rw [checkTrueArm2_store] at hc; rw [inlineJumpTarget2_store, denote_store_eq]
    rw [denote_store_eq] at hwp
    cases hv : denoteArg _ v <;> rw [hv] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some =>
      cases ha : denoteArg _ a <;> rw [ha] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some =>
        dsimp only [wp] at hwp ⊢; exact ⟨hwp.1, checkTrueArm2_inline_wp hNext k hEnv hc hwp.2⟩
  | .jump (ts := ts) 0 args, _, vsLocal, m, hEnv, hc, hwp => by
    rw [checkTrueArm2_jump0] at hc; dsimp only at hc
    if hTs : ts = pairSig (if is32 then 32 else 64) tAcc ivIsSecond then
      subst hTs; rw [dite_eq_left rfl] at hc
      have hSig : pairSig (if is32 then 32 else 64) tAcc ivIsSecond =
          [if ivIsSecond then tAcc else .bits (if is32 then 32 else 64),
           if ivIsSecond then .bits (if is32 then 32 else 64) else tAcc] := by
        cases ivIsSecond <;> rfl
      rw [denote_jump_eq, lookupL_0] at hwp
      cases hda : denoteArgs _ args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some vArgs =>
        dsimp only at hwp; rw [wp_jump] at hwp
        obtain ⟨ivA, hdIv, hIvEq⟩ := denoteArg_getPairIv_val _ tAcc ivIsSecond hda
        have hInc := matchInc1Sym2_correct (argToSym2_correct hEnv _ hdIv) hc
        rw [hIvEq] at hInc
        have hPairEq : vals vArgs = mkPairVal (if is32 then 32 else 64) tAcc ivIsSecond
            (iVal + BitVec.ofNat (if is32 then 32 else 64) 1)
            (getPairAccVal _ tAcc ivIsSecond (vals vArgs)) := by
          rw [← hInc]; exact (mkPairVal_eta _ tAcc ivIsSecond (vals vArgs)).symm
        rw [hPairEq] at hwp
        have hN := hNext (getPairAccVal _ tAcc ivIsSecond (vals vArgs)) m hwp
        rw [inlineJumpTarget2_jump]; simp only [beq_self_eq_true, ↓reduceIte]
        rw [dite_eq_left hSig]
        have hShL : denote Val Cont (shiftLabelsTFlat 0 0 nextBody)
            (pushTup (vals vArgs) vsOuter) lsTgt =
            denote Val Cont nextBody (pushTup (vals vArgs) vsOuter) lsTgt := by
          simpa using denote_shiftLabelsTFlat Val Cont nextBody (pushTup (vals vArgs) vsOuter) []
            [] lsTgt
        let tw : Ty := .bits (if is32 then 32 else 64)
        cases ivIsSecond with
        | false =>
          rcases vArgs with ⟨v0, v1, ⟨⟩⟩
          refine denote_letBindTup_wp args [] _ lsTgt _ m hda ?_
          let vPre : List ((t : Ty) × Val t) := [⟨tAcc, v1.val⟩, ⟨tw, v0.val⟩]
          let vMid : List ((t : Ty) × Val t) := vsLocal ++ [⟨tAcc, accVal⟩, ⟨tw, iVal⟩]
          have hSh := denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 0 nextBody)
            vPre vMid vsOuter lsTgt
          have hL2 : vMid.length = vsLocal.length + 2 := by simp [vMid]
          have hPre : ⟨tAcc, v1.val⟩ :: ⟨tw, v0.val⟩ ::
              (vsLocal ++ ⟨tAcc, accVal⟩ :: ⟨tw, iVal⟩ :: vsOuter) =
              vPre ++ (vMid ++ vsOuter) := by simp [vPre, vMid]
          rw [show vPre.length = 2 from rfl, hL2] at hSh
          change wp Γ Q X (denote Val Cont _
            (⟨tAcc, v1.val⟩ :: ⟨tw, v0.val⟩ ::
              (vsLocal ++ ⟨tAcc, accVal⟩ :: ⟨tw, iVal⟩ :: vsOuter)) _) m
          rw [hPre, hSh]; change wp Γ Q X (denote Val Cont _
            (pushTup (vals (ts := [tw, tAcc]) (v0, v1, ())) vsOuter) _) m
          rw [hShL, hPairEq]; exact hN
        | true =>
          rcases vArgs with ⟨v0, v1, ⟨⟩⟩
          refine denote_letBindTup_wp args [] _ lsTgt _ m hda ?_
          let vPre : List ((t : Ty) × Val t) := [⟨tw, v1.val⟩, ⟨tAcc, v0.val⟩]
          let vMid : List ((t : Ty) × Val t) := vsLocal ++ [⟨tw, iVal⟩, ⟨tAcc, accVal⟩]
          have hSh := denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 0 nextBody)
            vPre vMid vsOuter lsTgt
          have hL2 : vMid.length = vsLocal.length + 2 := by simp [vMid]
          have hPre : ⟨tw, v1.val⟩ :: ⟨tAcc, v0.val⟩ ::
              (vsLocal ++ ⟨tw, iVal⟩ :: ⟨tAcc, accVal⟩ :: vsOuter) =
              vPre ++ (vMid ++ vsOuter) := by simp [vPre, vMid]
          rw [show vPre.length = 2 from rfl, hL2] at hSh
          change wp Γ Q X (denote Val Cont _
            (⟨tw, v1.val⟩ :: ⟨tAcc, v0.val⟩ ::
              (vsLocal ++ ⟨tw, iVal⟩ :: ⟨tAcc, accVal⟩ :: vsOuter)) _) m
          rw [hPre, hSh]; change wp Γ Q X (denote Val Cont _
            (pushTup (vals (ts := [tAcc, tw]) (v0, v1, ())) vsOuter) _) m
          rw [hShL, hPairEq]; exact hN
    else rw [dite_eq_right hTs] at hc; cases hc
  | .jump (_ + 1) _, _, _, _, _, hc, _ | .call _ _ _ _ _, _, _, _, _, hc, _
  | .jnz _ _ _, _, _, _, _, hc, _ | .ret _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, hc, _ | .hlt, _, _, _, _, hc, _
  | .group _ _, _, _, _, _, hc, _ => by cases hc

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

private theorem evalBits_cmpOp_iff {w : Nat} (isLt : Bool) (iv bnd : BitVec w) :
    (if isLt then CmpOp.ult else CmpOp.ule).evalBits iv bnd = true ↔
      cmpBoundOk2 w isLt iv bnd := by
  cases isLt <;>
    simp [cmpBoundOk2, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def]

private theorem evalBits_cmpOp_false_iff {w : Nat} (isLt : Bool) (iv bnd : BitVec w) :
    (if isLt then CmpOp.ult else CmpOp.ule).evalBits iv bnd = false ↔
      ¬ cmpBoundOk2 w isLt iv bnd := by
  rw [← Bool.not_eq_true]; exact not_congr (evalBits_cmpOp_iff isLt iv bnd)

private theorem stripJnzTrue_of_matchCounted2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
  | .let_ op k, _, _, _, hEnv, hm, hwp => by
    rw [matchCountedBody2_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [stripJnzTrue_let, denote_let_eq]
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some valArgs =>
        dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_; rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzTrue_of_matchCounted2 hBnd hCmp k hm' hm hP
  | .jnz c _ _, _, _, _, hEnv, hm, hwp => by
    rw [stripJnzTrue_jnz]; rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg _ c <;> rw [hdc] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some cA =>
      dsimp only at hwp; rw [wp_jnz] at hwp
      have hRel := argToSym2_correct hEnv c hdc
      rcases (matchCountedBody2_jnz_elim hm).2 with ⟨_, _, rfl, hFb, hsc⟩ | ⟨_, _, rfl, hFb, hsc⟩
      · cases hFb; rw [hsc] at hRel; rcases hRel with ⟨_, bndA', hBnd', hCEq⟩
        rw [hBnd] at hBnd'; cases hBnd'; exact hwp.1 (by rw [sigma_val_eq hCEq]; exact hCmp)
      · cases hFb; rw [hsc] at hRel; rcases hRel with ⟨_, bndA', hBnd', hCEq⟩
        rw [hBnd] at hBnd'; cases hBnd'; exact hwp.1 (by rw [sigma_val_eq hCEq]; exact hCmp)
  | .load _ _ _, _, _, _, _, hm, _ | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _ _, _, _, _, _, hm, _ | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _ | .group _ _, _, _, _, _, hm, _ => by cases hm

private theorem stripJnzFalse_of_matchCounted2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
  | .let_ op k, _, _, _, hEnv, hm, hwp => by
    rw [matchCountedBody2_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [stripJnzFalse_let, denote_let_eq]
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some valArgs =>
        dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_; rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzFalse_of_matchCounted2 hBnd hCmp k hm' hm hP
  | .jnz c _ _, _, _, _, hEnv, hm, hwp => by
    rw [stripJnzFalse_jnz]; rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg _ c <;> rw [hdc] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some cA =>
      dsimp only at hwp; rw [wp_jnz] at hwp
      have hRel := argToSym2_correct hEnv c hdc
      rcases (matchCountedBody2_jnz_elim hm).2 with ⟨_, _, rfl, hFb, hsc⟩ | ⟨_, _, rfl, hFb, hsc⟩
      · cases hFb; rw [hsc] at hRel; rcases hRel with ⟨_, bndA', hBnd', hCEq⟩
        rw [hBnd] at hBnd'; cases hBnd'
        exact hwp.2 (Bool.eq_false_iff.mpr (by rw [sigma_val_eq hCEq]; exact hCmp))
      · cases hFb; rw [hsc] at hRel; rcases hRel with ⟨_, bndA', hBnd', hCEq⟩
        rw [hBnd] at hBnd'; cases hBnd'
        exact hwp.2 (Bool.eq_false_iff.mpr (by rw [sigma_val_eq hCEq]; exact hCmp))
  | .load _ _ _, _, _, _, _, hm, _ | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _ _, _, _, _, _, hm, _ | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _ | .group _ _, _, _, _, _, hm, _ => by cases hm

private theorem denote_stripJnzFalse_irrel {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
  | .let_ op k, _, h => by
    have hs : shiftLabelsTFlat 1 1 (.let_ op k) = .let_ op (shiftLabelsTFlat 1 1 k) := by
      delta TFlatShiftKit.shiftLabelsTFlat TFlatShiftKit.shiftLabelsTFlat._mutual
      exact WellFounded.Nat.fix_eq _ _ _
    rw [hs]; rw [checkTrueArm2_let, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkTrueArm2_shiftLabels is32 ivIsSecond tAcc k _ h.2⟩
  | .load t a k, _, h => by
    have hs : shiftLabelsTFlat 1 1 (.load t a k) = .load t a (shiftLabelsTFlat 1 1 k) := by
      delta TFlatShiftKit.shiftLabelsTFlat TFlatShiftKit.shiftLabelsTFlat._mutual
      exact WellFounded.Nat.fix_eq _ _ _
    rw [hs]; rw [checkTrueArm2_load] at h ⊢
    exact checkTrueArm2_shiftLabels is32 ivIsSecond tAcc k _ h
  | .store v a k, _, h => by
    have hs : shiftLabelsTFlat 1 1 (.store v a k) = .store v a (shiftLabelsTFlat 1 1 k) := by
      delta TFlatShiftKit.shiftLabelsTFlat TFlatShiftKit.shiftLabelsTFlat._mutual
      exact WellFounded.Nat.fix_eq _ _ _
    rw [hs]; rw [checkTrueArm2_store] at h ⊢
    exact checkTrueArm2_shiftLabels is32 ivIsSecond tAcc k _ h
  | .jump 0 args, _, h => by
    have hs : shiftLabelsTFlat (rs := rs) 1 1 (.jump 0 args) = .jump 0 args := by
      delta TFlatShiftKit.shiftLabelsTFlat TFlatShiftKit.shiftLabelsTFlat._mutual
      exact WellFounded.Nat.fix_eq _ _ _
    rw [hs]; exact h
  | .jump (_ + 1) _, _, h | .call _ _ _ _ _, _, h | .jnz _ _ _, _, h | .ret _, _, h
  | .exit _ _, _, h | .hlt, _, h | .group _ _, _, h => by cases h

private theorem mkDoWhileTail2_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
  let origBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
    denoteB Val Cont (.cons (ts := sig) body .nil) vs (pushTup Js ls)
  have hWfOrig (Js₁ Js₂ : Tup Cont [sig]) :=
    denoteB_wf (.cons (ts := sig) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfOrig (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := sig) 0 initArgs) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
  let JLoop : Cont sig := (lfp Γ Q X origBodies).fst
  have hPushOrig : pushTup (lfp Γ Q X origBodies) ls = ⟨sig, JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X origBodies with | mk _ u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (vals initA) m := by
    rw [hPushOrig, denote_jump_eq, lookupL_0, hInit] at hwp; exact hwp
  have hLoopStep : ∀ xs m', JLoop xs m' →
      wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨sig, JLoop⟩ :: ls)) m' := by
    intro xs m' hJL
    have hPre := lfp_unroll_single hG hD hWfOrig xs m' hJL
    rw [hPushOrig, denoteB_cons_eq] at hPre; exact hPre
  delta mkDoWhileTail2; dsimp only; rw [denote_group_eq]
  let exitBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
    denoteB Val Cont (.cons (ts := sig) (stripJnzFalse body) .nil) vs (pushTup Js ls)
  have hWfExit (Js₁ Js₂ : Tup Cont [sig]) :=
    denoteB_wf (.cons (ts := sig) (stripJnzFalse body) .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [wp_group_iff hG hD hWfExit (fun Js₁ Js₂ =>
    denote_wf _ hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
  let JExit : Cont sig := (lfp Γ Q X exitBodies).fst
  have hPushExit : pushTup (lfp Γ Q X exitBodies) ls = ⟨sig, JExit⟩ :: ls := by
    cases hEq : lfp Γ Q X exitBodies with | mk _ u => cases u; dsimp only [JExit]; rw [hEq]; rfl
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
    cases hEq : lfp Γ Q X dwBodies with | mk _ u => cases u; dsimp only [JDoWhile]; rw [hEq]; rfl
  rw [hPushDw]
  let JComb : Cont sig := fun xs m' =>
    if cmpBoundOk2 w isLt (getPairIvVal w tAcc ivIsSecond xs) bndA.val then JDoWhile xs m'
    else JExit xs m'
  have hGetIv : ∀ iv acc,
      getPairIvVal w tAcc ivIsSecond (mkPairVal w tAcc ivIsSecond iv acc) = iv := by
    intro _ _; cases ivIsSecond <;> rfl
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
      dsimp only [JComb]; rw [hGetIv]
      if hCmp : cmpBoundOk2 w isLt iv bndA.val then
        rw [ite_eq_left hCmp]
        apply (closed_iff Γ Q X (dwBodies (lfp Γ Q X dwBodies)) (lfp Γ Q X dwBodies)).mp
          (lfp_closed hG hD1 hWfDw) .here (mkPairVal w tAcc ivIsSecond iv acc) m'
        dsimp only [dwBodies]; rw [denoteB_cons_eq, hPushDw]
        have hSt := hStepTrue JComb iv acc m' hCmp hbi
        have hShL : denote Val Cont (shiftLabelsTFlat 1 1 (stripJnzTrue body))
            (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs)
            (⟨sig, JComb⟩ :: ⟨sig, JExit⟩ :: ls) =
            denote Val Cont (stripJnzTrue body)
              (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs) (⟨sig, JComb⟩ :: ls) := by
          simpa using denote_shiftLabelsTFlat Val Cont (stripJnzTrue body)
            (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs) [⟨sig, JComb⟩] [⟨sig, JExit⟩] ls
        delta mkDoWhileBody2; dsimp only
        refine checkTrueArm2_inline_wp (m0 := m') (vsLocal := []) (lsOuter := ⟨sig, JExit⟩ :: ls)
          (lsTgt := ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls) ?_
          (shiftLabelsTFlat 1 1 (stripJnzTrue body)) sym2EnvMatch_empty
          (checkTrueArm2_shiftLabels is32 ivIsSecond tAcc _ #[] hArm)
          (by rw [List.nil_append, hShL]; exact hSt)
        intro accNext m'' hJC
        let ivNext := iv + BitVec.ofNat w 1
        let vsP := pushTup (mkPairVal w tAcc ivIsSecond ivNext accNext) vs
        have hdIv : denoteArg vsP (.var (pairIvIdx 0 ivIsSecond)) =
            some (.var (t := .bits w) ivNext) := denoteArg_pairIvIdx [] vs ivNext accNext
        rw [wp_let_op2, hdIv]
        have hdBnd2 : denoteArg vsP (tArgShift 2 bnd) = some bndA := by
          have hP : vsP = pushTup (mkPairVal w tAcc ivIsSecond ivNext accNext) [] ++ vs := by
            cases ivIsSecond <;> rfl
          have hL : (pushTup (mkPairVal w tAcc ivIsSecond ivNext accNext)
              ([] : List ((t : Ty) × Val t))).length = 2 := by cases ivIsSecond <;> rfl
          rw [hP, ← hL]; simpa [hBnd] using denoteArg_shiftArgAbove [] _ vs bnd
        rw [hdBnd2]
        have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [w]
        refine liftOp_cmp_args_wp hwEq (o := if isLt then .ult else .ule)
          (a := (.var ivNext : Arg Val (.bits w))) (b := bndA) ?_
        rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
        have hJumpPair : ∀ (b : Bool) (J0 : Cont sig) (j : Nat),
            lookupL (⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls) sig j = some J0 →
            J0 (mkPairVal w tAcc ivIsSecond ivNext accNext) m'' →
            wp Γ Q X (denote Val Cont (.jump (ts := [if ivIsSecond then tAcc else .bits w,
                if ivIsSecond then .bits w else tAcc]) j (.var 2, .var 1, ()))
              (⟨.bool, b⟩ :: vsP) (⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls)) m'' := by
          intro b J0 j hLook hJ0; rw [denote_jump_eq]
          cases ivIsSecond
          · have hL : lookupL (⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls)
                [if false = true then tAcc else .bits w, if false = true then .bits w else tAcc] j =
                some J0 := hLook
            rw [hL, denoteArgs_pair_eq, denoteArg_var_of_listGet? rfl,
              denoteArg_var_of_listGet? rfl]; exact hJ0
          · have hL : lookupL (⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls)
                [if true = true then tAcc else .bits w, if true = true then .bits w else tAcc] j =
                some J0 := hLook
            rw [hL, denoteArgs_pair_eq, denoteArg_var_of_listGet? rfl,
              denoteArg_var_of_listGet? rfl]; exact hJ0
        dsimp only [JComb] at hJC; rw [hGetIv] at hJC
        refine ⟨fun ht => ?_, fun hf => ?_⟩
        · rw [ite_eq_left ((evalBits_cmpOp_iff isLt ivNext bndA.val).mp ht)] at hJC
          exact hJumpPair _ JDoWhile 0 (lookupL_0 _ _) hJC
        · rw [ite_eq_right ((evalBits_cmpOp_false_iff isLt ivNext bndA.val).mp hf)] at hJC
          exact hJumpPair _ JExit 1 (lookupL_1 _ _ _) hJC
      else
        rw [ite_eq_right hCmp]
        apply (closed_iff Γ Q X (exitBodies (lfp Γ Q X exitBodies)) (lfp Γ Q X exitBodies)).mp
          (lfp_closed hG hD hWfExit) .here (mkPairVal w tAcc ivIsSecond iv acc) m'
        dsimp only [exitBodies]; rw [denoteB_cons_eq, hPushExit]
        exact denote_stripJnzFalse_irrel (stripJnzFalse body) hFlsJ0 m'
          (hStepFalse JComb iv acc m' hCmp hbi)
  have hLe := lfp_le hClosed .here
  refine hInner JLoop JDoWhile JExit hJInit hLoopStep
    (fun iv acc m' hnc hJL => by
      have hC : JComb (mkPairVal w tAcc ivIsSecond iv acc) m' :=
        hLe (mkPairVal w tAcc ivIsSecond iv acc) m' hJL
      dsimp only [JComb] at hC; rw [hGetIv, ite_eq_right hnc] at hC; exact hC)
    (fun iv acc m' hc hJL => by
      have hC : JComb (mkPairVal w tAcc ivIsSecond iv acc) m' :=
        hLe (mkPairVal w tAcc ivIsSecond iv acc) m' hJL
      dsimp only [JComb] at hC; rw [hGetIv, ite_eq_left hc] at hC; exact hC)

/-! ## Section 4: Shared Counted Wrapper Entry, `mkUnrollChain2`, & `mkUnrollWrapper2_wp` -/

private theorem mkUnrollChain2_succ_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
  have hW : 1 < 2 ^ w := by cases is32 <;> decide
  have hB : bndA.val.toNat < 2 ^ w := bndA.val.isLt
  intro k; induction k with
  | zero =>
    intro iv acc m hGe0 hSum hJL
    have hCmp : cmpBoundOk2 w isLt iv bndA.val := by
      dsimp only [cmpBoundOk2]; cases isLt <;> simp [BitVec.lt_def, BitVec.le_def] <;> omega
    have hSt := stripJnzTrue_of_matchCounted2 (m0 := m) hBnd hCmp body sym2EnvMatch_empty hm
      (hLoopStep _ m hJL)
    rw [mkUnrollChain2_succ, mkUnrollChain2_zero]
    refine checkTrueArm2_inline_wp (m0 := m) (vsLocal := []) (lsOuter := lsOuter)
      (lsTgt := ⟨_, JUnr⟩ :: lsAny) ?_ (stripJnzTrue body) sym2EnvMatch_empty hArm hSt
    intro accNext m' hJNext
    have hNextNat : (iv + BitVec.ofNat w 1).toNat = iv.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (by omega)]
    have hU := hDone (iv + BitVec.ofNat w 1) accNext m' (by omega) (by omega) hJNext
    rw [denote_jump_eq]
    cases ivIsSecond
    · have hL0 : lookupL (⟨pairSig _ tAcc false, JUnr⟩ :: lsAny)
          [if false = true then tAcc else .bits w, if false = true then .bits w else tAcc] 0 =
          some JUnr := lookupL_0 _ _
      rw [hL0, denoteArgs_pair_eq, denoteArg_var_of_listGet? rfl, denoteArg_var_of_listGet? rfl]
      exact hU
    · have hL0 : lookupL (⟨pairSig _ tAcc true, JUnr⟩ :: lsAny)
          [if true = true then tAcc else .bits w, if true = true then .bits w else tAcc] 0 =
          some JUnr := lookupL_0 _ _
      rw [hL0, denoteArgs_pair_eq, denoteArg_var_of_listGet? rfl, denoteArg_var_of_listGet? rfl]
      exact hU
  | succ k' ih =>
    intro iv acc m hGe0 hSum hJL
    have hCmp : cmpBoundOk2 w isLt iv bndA.val := by
      dsimp only [cmpBoundOk2]; cases isLt <;> simp [BitVec.lt_def, BitVec.le_def] <;> omega
    have hSt := stripJnzTrue_of_matchCounted2 (m0 := m) hBnd hCmp body sym2EnvMatch_empty hm
      (hLoopStep _ m hJL)
    rw [mkUnrollChain2_succ]
    refine checkTrueArm2_inline_wp (m0 := m) (vsLocal := []) (lsOuter := lsOuter)
      (lsTgt := ⟨_, JUnr⟩ :: lsAny) ?_ (stripJnzTrue body) sym2EnvMatch_empty hArm hSt
    intro accNext m' hJNext
    have hNextNat : (iv + BitVec.ofNat w 1).toNat = iv.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (by omega)]
    exact ih (iv + BitVec.ofNat w 1) accNext m' (by omega) (by omega) hJNext

public theorem ule_sub_iff_nat {w : Nat} {iv bnd : BitVec w} {u : Nat}
    (huW : u < 2 ^ w) (huB : u ≤ bnd.toNat) (_hle : iv.toNat ≤ bnd.toNat) :
    iv.ule (bnd - BitVec.ofNat w u) = decide (iv.toNat + u ≤ bnd.toNat) := by
  have hSub : (bnd - BitVec.ofNat w u).toNat = bnd.toNat - u := by
    have hLe : BitVec.ofNat w u ≤ bnd := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW]; exact huB
    rw [BitVec.toNat_sub_of_le hLe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW]
  simp only [BitVec.ule, hSub]
  exact decide_eq_decide.mpr (by omega)

public theorem countedWrapperEntry_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 ivIsSecond isLt : Bool} {tAcc : Ty} {u : Nat} (hu4 : u ≤ 4)
    {initArgs : Tup (Arg K) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    {initA : Tup (Arg Val) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {body wideSetup : TFlat rs} {m : Mem 64}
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
    (hWide : ∀ (JLoop JDoWhile JExit : Cont (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
      (vs3 : List ((t : Ty) × Val t)),
      vs3.length = 3 →
      u < 2 ^ (if is32 then 32 else 64) →
      u ≤ bndA.val.toNat →
      (getPairIvVal _ tAcc ivIsSecond (vals initA)).toNat ≤ bndA.val.toNat →
      JLoop (vals initA) m →
      (∀ xs m', JLoop xs m' →
        wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨_, JLoop⟩ :: ls)) m') →
      (∀ iv acc m', ¬ cmpBoundOk2 _ isLt iv bndA.val →
        JLoop (mkPairVal _ tAcc ivIsSecond iv acc) m' →
        JExit (mkPairVal _ tAcc ivIsSecond iv acc) m') →
      (∀ iv acc m', cmpBoundOk2 _ isLt iv bndA.val →
        JLoop (mkPairVal _ tAcc ivIsSecond iv acc) m' →
        JDoWhile (mkPairVal _ tAcc ivIsSecond iv acc) m') →
      wp Γ Q X (denote Val Cont wideSetup
        ((⟨.bits (if is32 then 32 else 64),
            bndA.val - BitVec.ofNat (if is32 then 32 else 64) u⟩ :: vs3) ++ vs)
        (⟨_, JDoWhile⟩ :: ⟨_, JExit⟩ :: ls)) m) :
    wp Γ Q X (denote Val Cont
      (mkDoWhileTail2 (if is32 then 32 else 64) tAcc ivIsSecond isLt bnd body
        (.let_ (op2 (.cmp (if isLt then .ult else .ule) (.bits (if is32 then 32 else 64)) .bool rfl)
            (getPairIv _ tAcc ivIsSecond initArgs) bnd)
          (.jnz (.var 0)
            (.let_ (op2 (.sub (.bits (if is32 then 32 else 64))) (tArgShift 1 bnd)
                (tArgShift 1 (getPairIv _ tAcc ivIsSecond initArgs)))
              (.let_ (op2 (.cmp .uge (.bits (if is32 then 32 else 64)) .bool rfl) (.var 0)
                  (.imm (BitVec.ofNat (if is32 then 32 else 64) u)))
                (.jnz (.var 0)
                  (.let_ (op2 (.sub (.bits (if is32 then 32 else 64))) (tArgShift 3 bnd)
                      (.imm (BitVec.ofNat (if is32 then 32 else 64) u)))
                    wideSetup)
                  (.jump (ts := pairSig _ tAcc ivIsSecond) 0 (shiftTupAbove 0 3 initArgs)))))
            (.jump (ts := pairSig _ tAcc ivIsSecond) 1 (shiftTupAbove 0 1 initArgs)))))
      vs ls) m := by
  let w := if is32 then 32 else 64
  refine mkDoWhileTail2_wp hInit hBnd hFlsJ0 hArm hStepTrue hStepFalse hwp ?_
  intro JLoop JDoWhile JExit hJInit hLoopStep hExitOk hDwOk
  obtain ⟨initIvA, hdInitIv, hInitIvEq⟩ := denoteArg_getPairIv_val w tAcc ivIsSecond hInit
  have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [w]
  have hShiftPre : ∀ (vsPre : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) {aV : Arg Val t},
      denoteArg vs a = some aV → denoteArg (vsPre ++ vs) (tArgShift vsPre.length a) = some aV :=
    fun vsPre _ a _ ha => by simpa [ha] using denoteArg_shiftArgAbove [] vsPre vs a
  have hShiftInit : ∀ (vsPre : List ((t : Ty) × Val t)),
      denoteArgs (vsPre ++ vs) (shiftTupAbove 0 vsPre.length initArgs) = some initA :=
    fun vsPre => by simpa [hInit] using denoteArgs_shiftTupAbove [] vsPre vs initArgs
  rw [wp_let_op2, hdInitIv, hBnd]
  refine liftOp_cmp_args_wp hwEq (o := if isLt then .ult else .ule) (a := initIvA) (b := bndA) ?_
  rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
  let cInit : Bool := (if isLt then CmpOp.ult else CmpOp.ule).evalBits initIvA.val bndA.val
  constructor
  · intro hInitTrue
    have hInitOk : cmpBoundOk2 w isLt initIvA.val bndA.val :=
      (evalBits_cmpOp_iff isLt initIvA.val bndA.val).mp hInitTrue
    have hInitLe : initIvA.val ≤ bndA.val := by
      dsimp only [cmpBoundOk2] at hInitOk
      cases isLt <;> simp [BitVec.le_def, BitVec.lt_def] at hInitOk ⊢ <;> omega
    have hBnd1 : denoteArg (⟨.bool, cInit⟩ :: vs) (tArgShift 1 bnd) = some bndA :=
      hShiftPre [⟨.bool, cInit⟩] bnd hBnd
    have hInitIv1 : denoteArg (⟨.bool, cInit⟩ :: vs)
        (tArgShift 1 (getPairIv w tAcc ivIsSecond initArgs)) = some initIvA :=
      hShiftPre [⟨.bool, cInit⟩] _ hdInitIv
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
    let cGeU : Bool := CmpOp.uge.evalBits
      (Arg.var (t := .bits w) (bndA.val - initIvA.val)).val
      (Arg.imm (t := .bits w) (BitVec.ofNat w u)).val
    let vs3 : List ((t : Ty) × Val t) :=
      [⟨.bool, cGeU⟩, ⟨.bits w, bndA.val - initIvA.val⟩, ⟨.bool, cInit⟩]
    constructor
    · intro hGeU
      have huW : u < 2 ^ w := by
        cases is32 <;> · simp only [w, Bool.false_eq_true, ↓reduceIte]; omega
      have hRemGe : u ≤ (bndA.val - initIvA.val).toNat := by
        change CmpOp.uge.evalBits (bndA.val - initIvA.val) (BitVec.ofNat w u) = true at hGeU
        simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] at hGeU
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW] at hGeU; exact hGeU
      have hSubNat := BitVec.toNat_sub_of_le hInitLe
      have hBnd3 : denoteArg (vs3 ++ vs) (tArgShift 3 bnd) = some bndA := hShiftPre vs3 bnd hBnd
      have hImmU3 : denoteArg (vs3 ++ vs) (.imm (BitVec.ofNat w u) : Arg K (.bits w)) =
          some (.imm (BitVec.ofNat w u)) := rfl
      change wp Γ Q X (denote Val Cont _ (vs3 ++ vs) _) m
      rw [wp_let_op2, hBnd3, hImmU3]
      refine liftOp_sub_args_wp hwEq (a := bndA)
        (b := (.imm (BitVec.ofNat w u) : Arg Val (.bits w))) ?_
      rw [pushTup_singleton (t := Ty.bits w)]
      exact hWide JLoop JDoWhile JExit vs3 rfl huW (by omega)
        (by rw [← hInitIvEq]; exact BitVec.le_def.mp hInitLe) hJInit hLoopStep hExitOk hDwOk
    · intro _
      have hInit3 : denoteArgs (vs3 ++ vs) (shiftTupAbove 0 3 initArgs) = some initA :=
        hShiftInit vs3
      change wp Γ Q X (denote Val Cont _ (vs3 ++ vs) _) m
      rw [denote_jump_eq, lookupL_0, hInit3]; dsimp only; rw [wp_jump]
      rw [← mkPairVal_eta w tAcc ivIsSecond (vals initA)] at hJInit ⊢
      exact hDwOk _ _ m (by rw [← hInitIvEq]; exact hInitOk) hJInit
  · intro hInitFalse
    have hInitNot : ¬ cmpBoundOk2 w isLt initIvA.val bndA.val :=
      (evalBits_cmpOp_false_iff isLt initIvA.val bndA.val).mp hInitFalse
    have hInit1 : denoteArgs (⟨.bool, cInit⟩ :: vs) (shiftTupAbove 0 1 initArgs) = some initA :=
      hShiftInit [⟨.bool, cInit⟩]
    rw [denote_jump_eq, lookupL_1, hInit1]; dsimp only; rw [wp_jump]
    rw [← mkPairVal_eta w tAcc ivIsSecond (vals initA)] at hJInit ⊢
    exact hExitOk _ _ m (by rw [← hInitIvEq]; exact hInitNot) hJInit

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
  have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [w]
  delta mkUnrollWrapper2; dsimp only
  refine countedWrapperEntry_wp hu4 hInit hBnd hFlsJ0 (matchCountedBody2_checkTrueArm body hm)
    (fun _ _ _ m' hc h => stripJnzTrue_of_matchCounted2 (m0 := m') hBnd hc body sym2EnvMatch_empty
      hm h)
    (fun _ _ _ m' hnc h => stripJnzFalse_of_matchCounted2 (m0 := m') hBnd hnc body
      sym2EnvMatch_empty hm h)
    hwp ?_
  intro JLoop JDoWhile JExit vs3 hVs3Len huW huBnd hInitLe hJInit hLoopStep hExitOk hDwOk
  let lim := bndA.val - BitVec.ofNat w u
  let vs4 : List ((t : Ty) × Val t) := ⟨.bits w, lim⟩ :: vs3
  let vsAll := vs4 ++ vs
  let ls2 : List ((ts : List Ty) × Cont ts) := ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls
  have hVs4Len : vs4.length = 4 := by simp [vs4, hVs3Len]
  have hG4 := ctx_diagV_of_vs (vs := vsAll); have hD2 := ctx_monoD_of_ls (ls := ls2)
  have hRelV4 := ctxRel_refl_vs (vs := vsAll); have hRelL2 := ctxRel_refl_ls (ls := ls2)
  rw [denote_group_eq]
  let chain : TFlat rs :=
    .let_ (op1 (.copy t0) (.var 2))
      (.let_ (op1 (.copy t1) (.var 2))
        (shiftTFlat 2 7 (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)))
  let wb : TFlat rs :=
    .let_ (op2 (.cmp .ule (.bits w) .bool rfl) (.var (pairIvIdx 0 ivIsSecond)) (.var 2))
      (.jnz (.var 0) chain
        (.let_ (op2 (.cmp (if isLt then .ult else .ule) (.bits w) .bool rfl)
            (.var (pairIvIdx 0 ivIsSecond + 1)) (tArgShift 7 bnd))
          (.jnz (.var 0)
            (.jump (ts := [t0, t1]) 1 (.var 3, .var 2, ()))
            (.jump (ts := [t0, t1]) 2 (.var 3, .var 2, ())))))
  let wbBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
    denoteB Val Cont (.cons (ts := sig) wb .nil) vsAll (pushTup Js ls2)
  have hWfWb (Js₁ Js₂ : Tup Cont [sig]) :=
    denoteB_wf (.cons (ts := sig) wb .nil) hRelV4 (ctxRel_pushTup Js₁ Js₂ hRelL2)
  change wp Γ Q X (Expr.group wbBodies (fun Js =>
    denote Val Cont (.jump (ts := sig) 0 (shiftTupAbove 0 4 initArgs)) vsAll (pushTup Js ls2))) m
  rw [wp_group_iff hG4 hD2 hWfWb (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := sig) 0 (shiftTupAbove 0 4 initArgs)) hRelV4
      (ctxRel_pushTup Js₁ Js₂ hRelL2))]
  let JWide : Cont sig := (lfp Γ Q X wbBodies).fst
  have hPushW : pushTup (lfp Γ Q X wbBodies) ls2 = ⟨sig, JWide⟩ :: ls2 := by
    cases hEq : lfp Γ Q X wbBodies with | mk _ u' => cases u'; dsimp only [JWide]; rw [hEq]; rfl
  have hInit4 : denoteArgs vsAll (shiftTupAbove 0 4 initArgs) = some initA := by
    rw [← hVs4Len]; simpa [vsAll, hInit] using denoteArgs_shiftTupAbove [] vs4 vs initArgs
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
      apply (closed_iff Γ Q X (wbBodies (lfp Γ Q X wbBodies)) (lfp Γ Q X wbBodies)).mp
        (lfp_closed hG4 hD2 hWfWb) .here (mkPairVal w tAcc ivIsSecond iv acc) m'
      dsimp only [wbBodies]; rw [denoteB_cons_eq, hPushW]
      change wp Γ Q X (denote Val Cont wb (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsAll)
        (⟨sig, JWide⟩ :: ls2)) m'
      dsimp only [wb]
      let vsW := pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsAll
      have hdIvW : denoteArg vsW (.var (pairIvIdx 0 ivIsSecond)) =
          some (.var (t := .bits w) iv) := denoteArg_pairIvIdx [] vsAll iv acc
      have hdLimW : denoteArg vsW (.var 2) = some (.var (t := .bits w) lim) := by
        cases ivIsSecond <;> exact denoteArg_var_of_listGet? rfl
      rw [wp_let_op2, hdIvW, hdLimW]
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
          exact of_decide_eq_true (hcCanU.symm.trans hCanU)
        have hStepChain : wp Γ Q X (denote Val Cont
            (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)
            (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs)
            (⟨sig, JWide⟩ :: ls2)) m' := by
          have hkEq : (u - 1) + 1 = u := by omega
          rw [← hkEq]
          refine mkUnrollChain2_succ_wp (lsOuter := ls) (lsAny := ls2) iv hBnd hm hLoopStep ?_
            (u - 1) iv acc m' (Nat.le_refl _) (by omega) hJL
          intro ivEnd accEnd mEnd _ hEndLe hJEnd
          exact ih (bndA.val.toNat - ivEnd.toNat) (by omega) ivEnd accEnd mEnd hEndLe rfl hJEnd
        dsimp only [chain]
        cases ivIsSecond with
        | false =>
          rw [wp_let_op1, denoteArg_var_of_listGet? rfl]; dsimp only [OpCode.wp]
          rw [pushTup_singleton, wp_let_op1, denoteArg_var_of_listGet? rfl]
          dsimp only [OpCode.wp]; rw [pushTup_singleton]
          let vPre : List ((t : Ty) × Val t) := [⟨tAcc, acc⟩, ⟨.bits w, iv⟩]
          let vMid : List ((t : Ty) × Val t) :=
            ⟨.bool, cCanU⟩ :: ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: vs4
          have hSh := denote_shiftTFlat Val Cont (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)
            vPre vMid vs (⟨sig, JWide⟩ :: ls2)
          have hL7 : vMid.length = 7 := by simp [vMid, hVs4Len]
          rw [show vPre.length = 2 from rfl, hL7] at hSh
          have hEqL : ⟨t1, (Arg.var (t := t1) acc).val⟩ :: ⟨t0, (Arg.var (t := t0) iv).val⟩ ::
              ⟨.bool, cCanU⟩ :: vsW = vPre ++ (vMid ++ vs) := rfl
          rw [hEqL, hSh]; exact hStepChain
        | true =>
          rw [wp_let_op1, denoteArg_var_of_listGet? rfl]; dsimp only [OpCode.wp]
          rw [pushTup_singleton, wp_let_op1, denoteArg_var_of_listGet? rfl]
          dsimp only [OpCode.wp]; rw [pushTup_singleton]
          let vPre : List ((t : Ty) × Val t) := [⟨.bits w, iv⟩, ⟨tAcc, acc⟩]
          let vMid : List ((t : Ty) × Val t) :=
            ⟨.bool, cCanU⟩ :: ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: vs4
          have hSh := denote_shiftTFlat Val Cont (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)
            vPre vMid vs (⟨sig, JWide⟩ :: ls2)
          have hL7 : vMid.length = 7 := by simp [vMid, hVs4Len]
          rw [show vPre.length = 2 from rfl, hL7] at hSh
          have hEqL : ⟨t1, (Arg.var (t := t1) iv).val⟩ :: ⟨t0, (Arg.var (t := t0) acc).val⟩ ::
              ⟨.bool, cCanU⟩ :: vsW = vPre ++ (vMid ++ vs) := rfl
          rw [hEqL, hSh]; exact hStepChain
      · intro _
        have hIv1 : denoteArg (⟨.bool, cCanU⟩ :: vsW) (.var (pairIvIdx 0 ivIsSecond + 1)) =
            some (.var (t := .bits w) iv) := by
          have h := denoteArg_pairIvIdx (ivIsSecond := ivIsSecond) [⟨.bool, cCanU⟩] vsAll iv acc
          cases ivIsSecond <;> simpa [pairIvIdx] using h
        have hBnd7 : denoteArg (⟨.bool, cCanU⟩ :: vsW) (tArgShift 7 bnd) = some bndA := by
          let vPre7 := ⟨.bool, cCanU⟩ :: pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs4
          have hP : ⟨.bool, cCanU⟩ :: vsW = vPre7 ++ vs := by cases ivIsSecond <;> rfl
          have hL : vPre7.length = 7 := by
            dsimp only [vPre7]; rw [List.length_cons, pushTup_length, hVs4Len]
            cases ivIsSecond <;> rfl
          rw [hP, ← hL]; simpa [hBnd] using denoteArg_shiftArgAbove [] vPre7 vs bnd
        rw [wp_let_op2, hIv1, hBnd7]
        refine liftOp_cmp_args_wp hwEq (o := if isLt then .ult else .ule)
          (a := (.var iv : Arg Val (.bits w))) (b := bndA) ?_
        rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
        have hJump2 : ∀ (b : Bool) (J0 : Cont sig) (j : Nat),
            lookupL (⟨sig, JWide⟩ :: ls2) sig j = some J0 →
            J0 (mkPairVal w tAcc ivIsSecond iv acc) m' →
            wp Γ Q X (denote Val Cont (.jump (ts := [t0, t1]) j (.var 3, .var 2, ()))
              (⟨.bool, b⟩ :: ⟨.bool, cCanU⟩ :: vsW) (⟨sig, JWide⟩ :: ls2)) m' := by
          intro b J0 j hLook hJ0; rw [denote_jump_eq]
          cases ivIsSecond <;>
            (have hL : lookupL (⟨sig, JWide⟩ :: ls2) [t0, t1] j = some J0 := hLook
             rw [hL, denoteArgs_pair_eq, denoteArg_var_of_listGet? rfl,
               denoteArg_var_of_listGet? rfl]
             exact hJ0)
        refine ⟨fun ht => hJump2 _ JDoWhile 1 (lookupL_1 _ _ _)
          (hDwOk iv acc m' ((evalBits_cmpOp_iff isLt iv bndA.val).mp ht) hJL),
          fun hf => hJump2 _ JExit 2
            (by dsimp only [ls2, lookupL, listGet?]; exact castListTy_self _ _)
            (hExitOk iv acc m' ((evalBits_cmpOp_false_iff isLt iv bndA.val).mp hf) hJL)⟩
  rw [← mkPairVal_eta w tAcc ivIsSecond (vals initA)] at hJInit ⊢
  exact hWideInd _ _ _ m hInitLe rfl hJInit

end ZeroPeelUnroll2
end LeanQbe.T
