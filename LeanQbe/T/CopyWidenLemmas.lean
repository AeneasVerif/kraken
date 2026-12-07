module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.CopyWidenLemmas0
public import LeanQbe.T.Module
import LeanQbe.T.CopyWidenLemmas1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.PassFlatKit
import Kraken.Mem

/-!
# Soundness & Well-Formedness of `LeanQbe.T.CopyWiden`

Proves:
* Wide copy loop body refinement (`emitBodyAddr_wp`, `emitWideCopyStreams_wp`, `mkCopyWideBody_wp`).
* Runtime pairwise-disjointness & no-wrap guard refinement (`mkPairChecksTup_wp`,
  `emitGuardInterval_wp`, `mkCopyBounds_wp`, `mkCopyGuard_wp`, `widenCopySingle_wp`).
* Bottom-up `TFlat` pass soundness (`copyWidenTF_wp`) and top-level closed-function / module
  contracts (`Func.copyWidenWith_spec`, `Func.copyWiden_wf`, `Func.copyWiden_spec`,
  `Func.copyWiden_callsOk`, `Fn.copyWiden_wf`, `Fn.copyWiden_spec`, `Fn.copyWiden_callsOk`,
  `Module.copyWiden_ok`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace CopyWiden

/-! ## Section 1: Concrete Value & Context Lookup Helpers -/

private theorem lookupL_0 {L : List Ty → Type} {ts : List Ty} (l : L ts)
    (ls : List ((ts : List Ty) × L ts)) : lookupL (⟨ts, l⟩ :: ls) ts 0 = some l := by
  dsimp only [lookupL, listGet?]; exact castListTy_self _ _

private theorem lookupL_1 {L : List Ty → Type} {ts0 ts1 : List Ty} (l0 : L ts0) (l1 : L ts1)
    (ls : List ((ts : List Ty) × L ts)) :
    lookupL (⟨ts0, l0⟩ :: ⟨ts1, l1⟩ :: ls) ts1 1 = some l1 := by
  dsimp only [lookupL, listGet?]; exact castListTy_self _ _

private theorem castTy_self {V : Ty → Type} : ∀ (t : Ty) (v : V t), castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => by dsimp only [castTy]; rw [dite_eq_left rfl]
  | .float _, _ => by dsimp only [castTy]; rw [dite_eq_left rfl]
  | .pair a b, _ => by
    dsimp only [castTy]
    cases tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue _ =>
      cases tyDecEq b b with
      | isFalse h => exact absurd rfl h
      | isTrue _ => rfl

private theorem arg_val_var {t : Ty} (v : Val t) : (Arg.var v).val = v := rfl
private theorem arg_val_imm {t : Ty} (v : Val t) : (Arg.imm (V := Val) v).val = v := rfl

private theorem wp_let_op1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {t : Ty}
    (code : OpCode [t] ts) (a : Arg K t) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op1 code a) k) vs ls) m =
      match denoteArg vs a with
      | some va => code.wp (va.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | none => False := by
  rw [denote_let_eq]; dsimp only [op1]; rw [denoteArgs_singleton_eq]
  cases denoteArg vs a <;> rfl

private theorem wp_let_op2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {t1 t2 : Ty}
    (code : OpCode [t1, t2] ts) (a : Arg K t1) (b : Arg K t2) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op2 code a b) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b with
      | some va, some vb =>
        code.wp (va.val, vb.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _ => False := by
  rw [denote_let_eq]; dsimp only [op2]; rw [denoteArgs_pair_eq]
  cases denoteArg vs a <;> cases denoteArg vs b <;> rfl

private theorem denoteArg_lvl {vsLocal vsRest : List ((t : Ty) × Val t)} {lvl d : Nat}
    {t : Ty} {v : Val t} (hd : vsLocal.length = d)
    (h : vsLocal.reverse[lvl]? = some ⟨t, v⟩) :
    denoteArg (vsLocal ++ vsRest) (.var (d - 1 - lvl)) = some (.var v) := by
  have hlt : lvl < vsLocal.length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  have hget : listGet? (vsLocal ++ vsRest) (d - 1 - lvl) = some ⟨t, v⟩ := by
    rw [listGet?_eq_getElem?, List.getElem?_append_left (by omega), ← listGet?_eq_getElem?]
    subst hd; exact listGet?_lvl h
  dsimp only [denoteArg, lookupV]; rw [hget]; dsimp only; rw [castTy_self]

private theorem denoteArg_var0 {vs : List ((t : Ty) × Val t)} {t : Ty} {v : Val t} :
    denoteArg (⟨t, v⟩ :: vs) (.var 0) = some (.var v) := by
  dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]

private theorem denoteArg_var0_app {vs rest : List ((t : Ty) × Val t)} {t : Ty} {v : Val t} :
    denoteArg ((⟨t, v⟩ :: vs) ++ rest) (.var 0) = some (.var v) := by
  rw [List.cons_append]; exact denoteArg_var0

private theorem denoteArg_var1 {vs : List ((t : Ty) × Val t)} {t0 t1 : Ty} {v0 : Val t0} {v1 : Val
  t1} :
    denoteArg (⟨t0, v0⟩ :: ⟨t1, v1⟩ :: vs) (.var 1) = some (.var v1) := by
  dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]

private theorem denoteArg_var1_app {vs rest : List ((t : Ty) × Val t)} {t0 t1 : Ty}
    {v0 : Val t0} {v1 : Val t1} :
    denoteArg (⟨t0, v0⟩ :: ((⟨t1, v1⟩ :: vs) ++ rest)) (.var 1) = some (.var v1) := by
  rw [List.cons_append]; exact denoteArg_var1

private theorem denoteArg_tArgShift_1 {x : (t : Ty) × Val t} {vsOuter : List ((t : Ty) × Val t)}
    {t : Ty} (a : Arg K t) {va : Arg Val t} (ha : denoteArg vsOuter a = some va) :
    denoteArg (x :: vsOuter) (tArgShift 1 a) = some va := by
  have h := denoteArg_shiftArgAbove [] [x] vsOuter a
  simpa [tArgShift] using h.trans ha

private theorem denoteArgs_shiftTupAbove_1 {x : (t : Ty) × Val t} {vsOuter : List ((t : Ty) × Val
  t)}
    {ts : List Ty} (as : Tup (Arg K) ts) {vs : Tup (Arg Val) ts}
    (has : denoteArgs vsOuter as = some vs) :
    denoteArgs (x :: vsOuter) (shiftTupAbove 0 1 as) = some vs := by
  have h := denoteArgs_shiftTupAbove [] [x] vsOuter as
  simpa using h.trans has

private theorem denoteArg_tArgShift_len {vsLocal vsOuter : List ((t : Ty) × Val t)} {t : Ty}
    (a : Arg K t) (d : Nat) (hd : vsLocal.length = d) {va : Arg Val t}
    (ha : denoteArg vsOuter a = some va) :
    denoteArg (vsLocal ++ vsOuter) (tArgShift d a) = some va := by
  subst hd
  have h := denoteArg_shiftArgAbove [] vsLocal vsOuter a
  simpa [tArgShift] using h.trans ha

private theorem denoteArg_tArgShift_body {vsLocal vsOuter : List ((t : Ty) × Val t)}
    {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)} {t : Ty}
    (a : Arg K t) (d : Nat) (hd : vsLocal.length = d) {va : Arg Val t}
    (ha : denoteArg vsOuter a = some va) :
    denoteArg (vsLocal ++ pushTup ivs vsOuter) (tArgShift (d + numIVs isTwo) a) = some va := by
  have hlen : (vsLocal ++ pushTup ivs []).length = d + numIVs isTwo := by
    rw [List.length_append, hd, pushTup_length]; cases isTwo <;> simp [ivSig, numIVs]
  have happ : vsLocal ++ pushTup ivs vsOuter = (vsLocal ++ pushTup ivs []) ++ vsOuter := by
    rw [pushTup_eq_append, List.append_assoc]
  rw [happ]
  exact denoteArg_tArgShift_len a (d + numIVs isTwo) hlen ha

private theorem denoteArgs_shiftTupAbove_len {vsLocal vsOuter : List ((t : Ty) × Val t)}
    {ts : List Ty} (args : Tup (Arg K) ts) (d : Nat) (hd : vsLocal.length = d)
    {vargs : Tup (Arg Val) ts} (ha : denoteArgs vsOuter args = some vargs) :
    denoteArgs (vsLocal ++ vsOuter) (shiftTupAbove 0 d args) = some vargs := by
  subst hd
  have h := denoteArgs_shiftTupAbove [] vsLocal vsOuter args
  simpa using h.trans ha

private theorem denoteArg_getIVArg {vsOuter : List ((t : Ty) × Val t)} (w : Nat) (isTwo : Bool)
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    (h : denoteArgs vsOuter initArgs = some initVals) (idx : Nat) :
    ∃ a : Arg Val (.bits w), denoteArg vsOuter (getIVArg w isTwo initArgs idx) = some a ∧
      a.val = ivTupVal w isTwo (vals initVals) idx := by
  cases isTwo with
  | false =>
    cases initArgs with | mk a0 u =>
    cases u
    cases initVals with | mk v0 u =>
    cases u
    rw [denoteArgs_singleton_eq] at h
    cases hd0 : denoteArg vsOuter a0 with
    | none => simp [hd0] at h
    | some x0 =>
      simp only [hd0, Option.some.injEq] at h
      have hx : x0 = v0 := by cases h; rfl
      subst hx; exact ⟨x0, hd0, rfl⟩
  | true =>
    cases initArgs with | mk a0 r =>
    cases r with | mk a1 u =>
    cases u
    cases initVals with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    rw [denoteArgs_pair_eq] at h
    cases hd0 : denoteArg vsOuter a0 with
    | none => simp [hd0] at h
    | some x0 =>
      cases hd1 : denoteArg vsOuter a1 with
      | none => simp [hd0, hd1] at h
      | some x1 =>
        simp only [hd0, hd1, Option.some.injEq] at h
        have ⟨hx0, hx1⟩ : x0 = v0 ∧ x1 = v1 := by cases h; exact ⟨rfl, rfl⟩
        subst hx0; subst hx1
        by_cases h0 : (idx == 0) = true
        · refine ⟨x0, by simp [getIVArg, h0, hd0], ?_⟩
          change x0.val = (if idx == 0 then x0.val else x1.val); simp [h0]
        · refine ⟨x1, by simp [getIVArg, h0, hd1], ?_⟩
          change x1.val = (if idx == 0 then x0.val else x1.val); simp [h0]

private theorem denoteArg_ivVarIdx {vsLocal vsOuter : List ((t : Ty) × Val t)}
    (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (d : Nat) (hd : vsLocal.length = d) (idx : Nat) :
    denoteArg (vsLocal ++ pushTup ivs vsOuter) (.var (ivVarIdx d isTwo idx)) =
      some (.var (t := .bits w) (ivTupVal w isTwo ivs idx)) := by
  cases isTwo with
  | false =>
    cases ivs with | mk v0 u =>
    cases u
    have hpt : pushTup (as := ivSig w false) (v0, ()) vsOuter = ⟨.bits w, v0⟩ :: vsOuter := rfl
    simp only [ivVarIdx, ivTupVal, Bool.false_eq_true, ↓reduceIte]
    rw [hpt]; dsimp only [denoteArg, lookupV]
    rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega),
      show d - vsLocal.length = 0 by omega]
    dsimp only [List.getElem?_cons_zero]; rw [castTy_self]
  | true =>
    cases ivs with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    have hpt : pushTup (as := ivSig w true) (v0, v1, ()) vsOuter =
        ⟨.bits w, v1⟩ :: ⟨.bits w, v0⟩ :: vsOuter := rfl
    dsimp only [ivVarIdx, ivTupVal]
    rw [hpt]
    by_cases hidx : idx == 0
    · simp only [hidx, ↓reduceIte]
      dsimp only [denoteArg, lookupV]
      rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega),
        show d + 1 - vsLocal.length = 1 by omega]
      dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; rw [castTy_self]
    · simp only [hidx, Bool.false_eq_true, ↓reduceIte]
      dsimp only [denoteArg, lookupV]
      rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega),
        show d - vsLocal.length = 0 by omega]
      dsimp only [List.getElem?_cons_zero]; rw [castTy_self]

private def BodyVal64Ok (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (vsLocal : List ((t : Ty) × Val t)) : Prop :=
  (w = 32 ∨ w = 64) ∧
  (w = 32 →
    vsLocal.reverse[2]? = some ⟨i64, ivTupVal64 w isTwo ivs 0⟩ ∧
    (isTwo = true → vsLocal.reverse[3]? = some ⟨i64, ivTupVal64 w isTwo ivs 1⟩))

private theorem bodyVal64Ok_cons {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {vsLocal : List ((t : Ty) × Val t)} {x : (t : Ty) × Val t}
    (h : BodyVal64Ok w isTwo ivs vsLocal) : BodyVal64Ok w isTwo ivs (x :: vsLocal) :=
  ⟨h.1, fun hw => ⟨rev_getElem?_cons (h.2 hw).1, fun ht => rev_getElem?_cons ((h.2 hw).2 ht)⟩⟩

private theorem denoteArg_bodyIv64Arg {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {d : Nat}
    (hd : vsLocal.length = d) (hok : BodyVal64Ok w isTwo ivs vsLocal) (idx : Nat) :
    denoteArg (vsLocal ++ pushTup ivs vsOuter) (bodyIv64Arg w isTwo d idx) =
      some (.var (ivTupVal64 w isTwo ivs idx)) := by
  dsimp only [bodyIv64Arg]
  by_cases hw32 : (w == 32) = true
  · simp only [hw32, ↓reduceIte]
    have hw : w = 32 := beq_iff_eq.mp hw32
    have ⟨h2, h3⟩ := hok.2 hw
    by_cases hc : (isTwo && idx != 0) = true
    · simp only [hc, ↓reduceIte]
      have ⟨ht, hne⟩ := Bool.and_eq_true_iff.mp hc
      have hidx1 : (idx == 0) = false := by
        cases h0 : (idx == 0) <;> simp_all
      have hvalEq : ivTupVal64 w isTwo ivs 1 = ivTupVal64 w isTwo ivs idx := by
        subst ht
        cases ivs with | mk v0 r =>
        cases r with | mk v1 u =>
        cases u; simp [ivTupVal64, ivTupVal, hidx1]
      rw [← hvalEq]; exact denoteArg_lvl hd (h3 ht)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hvalEq : ivTupVal64 w isTwo ivs 0 = ivTupVal64 w isTwo ivs idx := by
        cases isTwo with
        | false => rfl
        | true =>
          have h0 : (idx == 0) = true := by
            cases h0' : (idx == 0) <;> simp_all
          cases ivs with | mk v0 r =>
          cases r with | mk v1 u =>
          cases u; simp [ivTupVal64, ivTupVal, h0]
      rw [← hvalEq]; exact denoteArg_lvl hd h2
  · simp only [hw32, Bool.false_eq_true, ↓reduceIte]
    have hw64 : w = 64 := by
      rcases hok.1 with h | h
      · exact absurd (beq_iff_eq.mpr h) hw32
      · exact h
    subst hw64
    have h := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsOuter := vsOuter) 64 isTwo ivs d hd idx
    simpa [ivTupVal64, BitVec.setWidth_eq] using h

/-! ## Section 2: Wide Loop Body WP (`mkCopyWideBody_wp`) -/

private theorem emitBodyAddr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {addr : AddrSpec} {sb so : BitVec 64} {sh d : Nat} {m : Mem 64}
    {cont : Nat → Nat → TFlat rs}
    (hd : vsLocal.length = d) (hok : BodyVal64Ok w isTwo ivs vsLocal)
    (hev : evalAddrSpec vsOuter addr = some (sb, so))
    (hsh : sh < 64)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)) (ptrLvl d' : Nat),
      vs'.length = d' →
      vs'.reverse[ptrLvl]? = some ⟨i64, sb + ((ivTupVal64 w isTwo ivs addr.ivIdx + so) <<< sh)⟩ →
      (∀ (lvl : Nat) (x : (t : Ty) × Val t), vsLocal.reverse[lvl]? = some x → vs'.reverse[lvl]? =
        some x) →
      BodyVal64Ok w isTwo ivs vs' →
      wp Γ Q X (denote Val Cont (cont ptrLvl d') (vs' ++ pushTup ivs vsOuter) ls) m) :
    wp Γ Q X (denote Val Cont (emitBodyAddr w isTwo addr sh d cont)
      (vsLocal ++ pushTup ivs vsOuter) ls) m := by
  dsimp only [evalAddrSpec] at hev
  cases hdb : denoteArg vsOuter addr.base with
  | none => simp [hdb] at hev
  | some baseA =>
    rw [hdb] at hev; simp only [Option.bind_eq_bind, Option.bind_some] at hev
    have hmod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh]
    have hwith
      : ∀ (vs1 : List ((t : Ty) × Val t)) (d1 : Nat) (idxVar : Arg K i64) (idxVal : BitVec 64),
        vs1.length = d1 → BodyVal64Ok w isTwo ivs vs1 →
        (∀ (lvl : Nat) (x : (t : Ty) × Val t), vsLocal.reverse[lvl]? = some x → vs1.reverse[lvl]? =
          some x) →
        denoteArg (vs1 ++ pushTup ivs vsOuter) idxVar = some (.var idxVal) →
        idxVal = ivTupVal64 w isTwo ivs addr.ivIdx + so →
        wp Γ Q X (denote Val Cont
          (.let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 sh)))
            (.let_ (op2 (.add i64) (tArgShift (d1 + 1 + numIVs isTwo) addr.base) (.var 0))
              (cont (d1 + 1) (d1 + 2))))
          (vs1 ++ pushTup ivs vsOuter) ls) m := by
      intro vs1 d1 idxVar idxVal hd1 hok1 hext1 hidx hidxEq
      rw [wp_let_op2, hidx]
      simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat, Bool.false_eq_true,
        ↓reduceIte, lift2, pushTup]
      rw [← List.cons_append, wp_let_op2,
        denoteArg_tArgShift_body (vsLocal := ⟨i64, _⟩ :: vs1) addr.base (d1 + 1) (by
          simp [hd1]) hdb,
        denoteArg_var0_app]
      simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
        pushTup]
      rw [hmod, hidxEq]
      have hsb : baseA.val = sb := by
        cases hoff : addr.off? with
        | none => rw [hoff] at hev; simp at hev; exact hev.1
        | some o =>
          rw [hoff] at hev
          cases hdo : denoteArg vsOuter o with
          | none => simp [hdo] at hev
          | some oA => simp [hdo] at hev; exact hev.1
      rw [hsb, ← List.cons_append]
      exact hcont (⟨i64, sb + ((ivTupVal64 w isTwo ivs addr.ivIdx + so) <<< sh)⟩ ::
          ⟨i64, (ivTupVal64 w isTwo ivs addr.ivIdx + so) <<< sh⟩ :: vs1)
        (d1 + 1) (d1 + 2) (by simp [hd1]) (by simp [List.reverse_cons, hd1])
        (fun lvl x h => rev_getElem?_cons (rev_getElem?_cons (hext1 lvl x h)))
        (bodyVal64Ok_cons (bodyVal64Ok_cons hok1))
    dsimp only [emitBodyAddr]
    cases hoff : addr.off? with
    | none =>
      rw [hoff] at hev; simp at hev
      exact hwith vsLocal d _ _ hd hok (fun _ _ h => h) (denoteArg_bodyIv64Arg hd hok addr.ivIdx)
        (by rw [← hev.2, BitVec.add_zero])
    | some o =>
      rw [hoff] at hev
      cases hdo : denoteArg vsOuter o with
      | none => simp [hdo] at hev
      | some oA =>
        simp [hdo] at hev
        rw [wp_let_op2, denoteArg_bodyIv64Arg hd hok addr.ivIdx,
          denoteArg_tArgShift_body (vsLocal := vsLocal) o d hd hdo]
        simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
          pushTup]
        rw [← List.cons_append]
        exact hwith (⟨i64, ivTupVal64 w isTwo ivs addr.ivIdx + oA.val⟩ :: vsLocal) (d + 1) (.var 0)
          _ (by simp [hd]) (bodyVal64Ok_cons hok) (fun _ _ h => rev_getElem?_cons h)
          denoteArg_var0 (by rw [hev.2])

private theorem mkStepJump_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JWide : Cont (ivSig w isTwo)}
    {ivs : Tup Val (ivSig w isTwo)} {d step : Nat} {m : Mem 64}
    (hd : vsLocal.length = d)
    (hJ : JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w step)) m) :
    wp Γ Q X (denote Val Cont (mkStepJump (rs := rs) w isTwo d step)
      (vsLocal ++ pushTup ivs vsOuter) (⟨ivSig w isTwo, JWide⟩ :: lsOuter)) m := by
  cases isTwo with
  | false =>
    cases ivs with | mk v0 u =>
    cases u
    dsimp only [mkStepJump]
    rw [wp_let_op2]
    have h0 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsOuter := vsOuter) w false (v0, ()) d hd 0
    simp only [ivVarIdx, ivTupVal, Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0]; simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat,
      Bool.false_eq_true, ↓reduceIte, lift2, pushTup]
    rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq, denoteArg_var0]
    exact hJ
  | true =>
    cases ivs with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    dsimp only [mkStepJump]
    rw [wp_let_op2]
    have h0 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsOuter := vsOuter) w true (v0, v1,
      ()) d hd 0
    simp only [ivVarIdx, ivTupVal, beq_self_eq_true, ↓reduceIte] at h0
    rw [h0]; simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat,
      Bool.false_eq_true, ↓reduceIte, lift2, pushTup]
    rw [← List.cons_append, wp_let_op2]
    have h1 := denoteArg_ivVarIdx (vsLocal := ⟨.bits w, v0 + BitVec.ofNat w step⟩ :: vsLocal)
      (vsOuter := vsOuter) w true (v0, v1, ()) (d + 1) (by simp [hd]) 1
    simp only [ivVarIdx, ivTupVal, show (1 == 0) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at h1
    rw [h1]; simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat,
      Bool.false_eq_true, ↓reduceIte, lift2, pushTup]
    rw [denote_jump_eq, lookupL_0, denoteArgs_pair_eq, denoteArg_var1_app, denoteArg_var0]
    exact hJ

private theorem mkTailJump_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JWide JLoop : Cont (ivSig w isTwo)}
    {ivs : Tup Val (ivSig w isTwo)} {d : Nat} {m : Mem 64}
    (hd : vsLocal.length = d) (hJ : JLoop ivs m) :
    wp Γ Q X (denote Val Cont (mkTailJump (rs := rs) w isTwo d)
      (vsLocal ++ pushTup ivs vsOuter)
      (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m := by
  cases isTwo with
  | false =>
    cases ivs with | mk v0 u =>
    cases u
    dsimp only [mkTailJump]
    rw [denote_jump_eq, lookupL_1, denoteArgs_singleton_eq]
    have h0 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsOuter := vsOuter) w false (v0, ()) d hd 0
    simp only [ivVarIdx, ivTupVal, Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0]; exact hJ
  | true =>
    cases ivs with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    dsimp only [mkTailJump]
    rw [denote_jump_eq, lookupL_1, denoteArgs_pair_eq]
    have h0 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsOuter := vsOuter) w true (v0, v1,
      ()) d hd 0
    have h1 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsOuter := vsOuter) w true (v0, v1,
      ()) d hd 1
    simp only [ivVarIdx, ivTupVal, beq_self_eq_true, show (1 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at h0 h1
    rw [h0, h1]; exact hJ

/-- Wide destination byte intervals (`2 * elemBytes` each) for `csts` at `ivs`. -/
private def wideDstRanges (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (csts : List ConcCopyStream) : List (BitVec 64 × Nat) :=
  csts.map fun s => (s.dstPtr w isTwo ivs, 2 * s.elemBytes)

private theorem emitWideCopyStreams_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo useVec16 : Bool} {JWide : Cont (ivSig w isTwo)}
    {ivs : Tup Val (ivSig w isTwo)} {m0 : Mem 64} {cAll : List ConcCopyStream}
    (hAllDisj : ∀ s ∈ cAll, RangeDisjFrom (wideDstRanges w isTwo ivs cAll)
      (s.srcPtr w isTwo ivs) (2 * s.elemBytes)) :
    ∀ {streams : List CopyStream} {csts : List ConcCopyStream}
      {vsLocal : List ((t : Ty) × Val t)} {d : Nat} {m : Mem 64},
      vsLocal.length = d →
      BodyVal64Ok w isTwo ivs vsLocal →
      evalCopyStreams vsOuter streams = some csts →
      (∀ s ∈ csts, s ∈ cAll) →
      CopyStep2Ok w isTwo ivs m0 csts →
      MemAgreesOutside (wideDstRanges w isTwo ivs cAll) m0 m →
      (∀ q, (m.get? q).isSome = (m0.get? q).isSome) →
      JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) (applyWideCopyBytes w isTwo ivs m0 csts m) →
      wp Γ Q X (denote Val Cont (emitWideCopyStreams w isTwo useVec16 streams d)
        (vsLocal ++ pushTup ivs vsOuter) (⟨ivSig w isTwo, JWide⟩ :: lsOuter)) m
  | [], csts, vsLocal, d, m, hd, _, hev, _, _, _, _, hJ => by
    cases hev; exact mkStepJump_wp hd hJ
  | st :: rest, csts, vsLocal, d, m, hd, hok, hev, hsub, hstep2, hagr, hdom, hJ => by
    dsimp only [evalCopyStreams] at hev
    cases hcs : evalCopyStream vsOuter st with
    | none => simp [hcs] at hev
    | some cs =>
      rw [hcs] at hev; simp only [Option.bind_eq_bind, Option.bind_some] at hev
      cases hcr : evalCopyStreams vsOuter rest with
      | none => simp [hcr] at hev
      | some cr =>
        rw [hcr] at hev; simp only [Option.bind_some, Option.some.injEq] at hev
        subst hev
        dsimp only [evalCopyStream] at hcs
        cases hsrcEv : evalAddrSpec vsOuter st.src with
        | none => simp [hsrcEv] at hcs
        | some sp =>
          rcases sp with ⟨sb, so⟩
          rw [hsrcEv] at hcs; simp only [Option.bind_eq_bind, Option.bind_some] at hcs
          cases hdstEv : evalAddrSpec vsOuter st.dst with
          | none => simp [hdstEv] at hcs
          | some dp =>
            rcases dp with ⟨db, doff⟩
            rw [hdstEv] at hcs; simp only [Option.bind_some, Option.some.injEq] at hcs
            subst hcs
            let cst0 : ConcCopyStream :=
              { is64 := st.is64, srcBase := sb, srcOff := so, srcIvIdx := st.src.ivIdx,
                dstBase := db, dstOff := doff, dstIvIdx := st.dst.ivIdx }
            have hcsIn : cst0 ∈ cAll := hsub _ (List.mem_cons_self ..)
            have hcrSub : ∀ s ∈ cr, s ∈ cAll := fun s hs => hsub s (List.mem_cons_of_mem _ hs)
            have hcsOk := hstep2 _ (List.mem_cons_self ..)
            have hcrOk : CopyStep2Ok w isTwo ivs m0 cr :=
              fun s hs => hstep2 s (List.mem_cons_of_mem _ hs)
            obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.mp hcsOk.1
            have hlen2 := loadBytes_length hbs2
            have hbs2M : m.loadBytes (cst0.srcPtr w isTwo ivs) (2 * cst0.elemBytes) = some bs2 :=
              (loadBytes_eq_of_agreesOutside hagr (hAllDisj _ hcsIn)).trans hbs2
            have hdstIn : (cst0.dstPtr w isTwo ivs, bs2.length) ∈ wideDstRanges w isTwo ivs cAll :=
              by
              rw [hlen2]; exact List.mem_map.mpr ⟨cst0, hcsIn, rfl⟩
            have hdom' : ∀ q, ((m.storeBytes (cst0.dstPtr w isTwo ivs) bs2).get? q).isSome =
              (m0.get? q).isSome := by
              intro q; rw [storeBytes_preserves_dom m (cst0.dstPtr w isTwo ivs) bs2 (fun j hj => by
                rw [hdom]; exact hcsOk.2 j (hlen2 ▸ hj)), hdom]
            have hagr' : MemAgreesOutside (wideDstRanges w isTwo ivs cAll) m0
                (m.storeBytes (cst0.dstPtr w isTwo ivs) bs2) :=
              memAgreesOutside_storeBytes hagr hdstIn
            dsimp only [applyWideCopyBytes] at hJ
            rw [hbs2] at hJ
            dsimp only [emitWideCopyStreams]
            have hshLt : st.shift < 64 := by dsimp [CopyStream.shift]; cases st.is64 <;> decide
            refine emitBodyAddr_wp hd hok hsrcEv hshLt fun vs1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
            refine emitBodyAddr_wp hd1 hok1 hdstEv hshLt fun
              vs2 dstLvl d2 hd2 hdst2 hext2 hok2 => ?_
            have hsrc2 := hext2 srcLvl _ hsrc1
            cases his64 : st.is64 with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              simp only [cst0, his64, ConcCopyStream.elemBytes, ConcCopyStream.srcPtr,
                ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift,
                Bool.false_eq_true, ↓reduceIte]
                at hbs2 hbs2M hlen2 hcsOk hdom' hagr' hJ hsrc2 hdst2 ⊢
              rw [denote_load_eq, denoteArg_lvl hd2 hsrc2]; dsimp only [wp]
              obtain ⟨v64, hlv64⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hbs2M
              obtain ⟨bs', hbs', _, hstEq⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv64
              change m.loadBytes _ (2 * 4) = some bs' at hbs'
              rw [hbs2M] at hbs'; cases hbs'
              refine ⟨v64, hlv64, ?_⟩
              rw [← List.cons_append, denote_store_eq, denoteArg_var0_app]
              have hdst3 := denoteArg_lvl (vsLocal := ⟨i64, v64⟩ :: vs2) (vsRest :=
                pushTup ivs vsOuter)
                (d := d2 + 1) (by simp [hd2]) (rev_getElem?_cons hdst2)
              rw [Nat.add_sub_cancel] at hdst3
              rw [hdst3]; simp only [wp, arg_val_var]
              refine ⟨?_, ?_⟩
              · rw [storeOk_of_dom hdom, storeOk_iff_forall_mem]
                exact fun j hj => hcsOk.2 j hj
              · rw [hstEq]
                exact emitWideCopyStreams_wp hAllDisj (by simp [hd2]) (bodyVal64Ok_cons hok2)
                  hcr hcrSub hcrOk hagr' hdom' hJ
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases useVec16 with
              | true =>
                simp only [↓reduceIte]
                simp only [cst0, his64, ConcCopyStream.elemBytes, ConcCopyStream.srcPtr,
                  ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift, ↓reduceIte]
                  at hbs2 hbs2M hlen2 hcsOk hdom' hagr' hJ hsrc2 hdst2 ⊢
                rw [denote_load_eq, denoteArg_lvl hd2 hsrc2]; dsimp only [wp]
                obtain ⟨v128, hlv128⟩ := loadVal_of_loadBytes_nonBool (t := v4i32) (by decide) hbs2M
                obtain ⟨bs', hbs', _, hstEq⟩ := loadVal_nonBool_spec (t := v4i32) (by
                  decide) rfl hlv128
                change m.loadBytes _ (2 * 8) = some bs' at hbs'
                rw [hbs2M] at hbs'; cases hbs'
                refine ⟨v128, hlv128, ?_⟩
                rw [← List.cons_append, denote_store_eq, denoteArg_var0_app]
                have hdst3 := denoteArg_lvl (vsLocal := ⟨v4i32, v128⟩ :: vs2) (vsRest :=
                  pushTup ivs vsOuter)
                  (d := d2 + 1) (by simp [hd2]) (rev_getElem?_cons hdst2)
                rw [Nat.add_sub_cancel] at hdst3
                rw [hdst3]; simp only [wp, arg_val_var]
                refine ⟨?_, ?_⟩
                · rw [storeOk_of_dom hdom, storeOk_iff_forall_mem]
                  exact fun j hj => hcsOk.2 j hj
                · rw [hstEq]
                  exact emitWideCopyStreams_wp hAllDisj (by simp [hd2]) (bodyVal64Ok_cons hok2)
                    hcr hcrSub hcrOk hagr' hdom' hJ
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                simp only [cst0, his64, ConcCopyStream.elemBytes, ConcCopyStream.srcPtr,
                  ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift, ↓reduceIte]
                  at hbs2 hbs2M hlen2 hcsOk hdom' hagr' hJ hsrc2 hdst2 ⊢
                have hsplit := hbs2M
                rw [show 2 * 8 = 8 + 8 from rfl, loadBytes_add] at hsplit
                cases hlb0 : m.loadBytes (sb + ((ivTupVal64 w isTwo ivs st.src.ivIdx + so) <<< 3)) 8
                  with
                | none => rw [hlb0] at hsplit; cases hsplit
                | some bs0 =>
                  rw [hlb0] at hsplit
                  cases hlb1 : m.loadBytes ((sb + ((ivTupVal64 w isTwo ivs st.src.ivIdx + so) <<<
                    3)) + 8#64) 8 with
                  | none => rw [hlb1] at hsplit; cases hsplit
                  | some bs1 =>
                    rw [hlb1] at hsplit
                    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hsplit
                    have hlen0 := loadBytes_length hlb0
                    have hlen1 := loadBytes_length hlb1
                    rw [denote_load_eq, denoteArg_lvl hd2 hsrc2]; dsimp only [wp]
                    obtain ⟨v0, hlv0⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hlb0
                    obtain ⟨bs0', hbs0', _, hst0⟩ := loadVal_nonBool_spec (t := i64) (by
                      decide) rfl hlv0
                    change m.loadBytes _ 8 = some bs0' at hbs0'
                    rw [hlb0] at hbs0'; cases hbs0'
                    refine ⟨v0, hlv0, ?_⟩
                    rw [← List.cons_append, wp_let_op2,
                      denoteArg_lvl (vsLocal := ⟨i64, v0⟩ :: vs2) (d := d2 + 1) (by
                        simp [hd2]) (rev_getElem?_cons hsrc2)]
                    simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat,
                      Bool.false_eq_true, ↓reduceIte, lift2, pushTup]
                    rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]
                    obtain ⟨v1, hlv1⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hlb1
                    obtain ⟨bs1', hbs1', _, hst1⟩ := loadVal_nonBool_spec (t := i64) (by
                      decide) rfl hlv1
                    change m.loadBytes _ 8 = some bs1' at hbs1'
                    rw [hlb1] at hbs1'; cases hbs1'
                    refine ⟨v1, hlv1, ?_⟩
                    let vs5 := ⟨i64, v1⟩ :: ⟨i64,
                      (sb + ((ivTupVal64 w isTwo ivs st.src.ivIdx + so) <<< 3)) + 8#64⟩ ::
                      ⟨i64, v0⟩ :: vs2
                    have hv0_5 : vs5.reverse[d2]? = some ⟨i64, v0⟩ :=
                      rev_getElem?_cons (rev_getElem?_cons (by simp [List.reverse_cons, hd2]))
                    have hdst_5 : vs5.reverse[dstLvl]? = some ⟨i64,
                      db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff) <<< 3)⟩ :=
                      rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hdst2))
                    rw [← List.cons_append, ← List.cons_append, denote_store_eq,
                      denoteArg_lvl (vsLocal := vs5) (d := d2 + 3) (by simp [vs5, hd2]) hv0_5,
                      denoteArg_lvl (vsLocal := vs5) (d := d2 + 3) (by simp [vs5, hd2]) hdst_5]
                    simp only [wp, arg_val_var]
                    have hstOk0 : storeOk m i64 (db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff)
                      <<< 3)) := by
                      rw [storeOk_of_dom hdom, storeOk_iff_forall_mem]
                      exact fun j hj => hcsOk.2 j (by omega)
                    refine ⟨hstOk0, ?_⟩
                    rw [hst0]
                    have hdom0 : ∀ q,
                      ((m.storeBytes (db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff) <<< 3))
                      bs0).get? q).isSome = (m0.get? q).isSome := by
                      intro q;
                      rw [storeBytes_preserves_dom m (db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx +
                        doff) <<< 3)) bs0 (fun j hj => by
                        rw [hdom]; exact hcsOk.2 j (by omega)), hdom]
                    rw [wp_let_op2,
                      denoteArg_lvl (vsLocal := vs5) (d := d2 + 3) (by simp [vs5, hd2]) hdst_5]
                    simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat,
                      Bool.false_eq_true, ↓reduceIte, lift2, pushTup]
                    rw [← List.cons_append, denote_store_eq]
                    let vs6 := ⟨i64,
                      (db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff) <<< 3)) + 8#64⟩ :: vs5
                    have hv1_6 : vs6.reverse[d2 + 2]? = some ⟨i64, v1⟩ :=
                      rev_getElem?_cons (by simp [vs5, List.reverse_cons, hd2])
                    have hargV1 := denoteArg_lvl (vsLocal := vs6) (vsRest := pushTup ivs vsOuter)
                      (d := d2 + 4) (by simp [vs6, vs5, hd2]) hv1_6
                    have heqIdx : d2 + 4 - 1 - (d2 + 2) = d2 + 1 + 2 - (d2 + 1 + 1) := by omega
                    rw [heqIdx] at hargV1
                    rw [hargV1, denoteArg_var0_app]; simp only [wp, arg_val_var]
                    have hstOk1 : storeOk (m.storeBytes (db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx
                      + doff) <<< 3)) bs0) i64
                        ((db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff) <<< 3)) + 8#64) := by
                      rw [storeOk_of_dom hdom0, storeOk_iff_forall_mem]
                      intro j hj
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                      exact hcsOk.2 (8 + j) (by omega)
                    refine ⟨hstOk1, ?_⟩
                    rw [hst1, show (8#64 : BitVec 64) = BitVec.ofNat 64 bs0.length by rw [hlen0],
                      storeBytes_append m _ bs0 bs1 (by rw [hlen0, hlen1]; decide), hsplit]
                    exact emitWideCopyStreams_wp hAllDisj (by simp [hd2])
                      (bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons
                        hok2))))
                      hcr hcrSub hcrOk hagr' hdom' hJ

private theorem stepDisj_of_copyDisjInv {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem k : Nat} {cAll : List ConcCopyStream}
    (hinv : CopyDisjInv w isTwo ivs rem cAll) (hk : k < rem) :
    ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w k)) cAll)
      (s.srcPtr w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w k))) s.elemBytes := by
  rcases hinv with ⟨hnw, _, hst, hsd, _⟩
  intro s hs p hp i hi j hj
  rw [stepDstRanges, List.mem_map] at hp
  rcases hp with ⟨s2, hs2, rfl⟩
  have ⟨hsi1, hdi1, hsnw1, _⟩ := hst s hs
  have ⟨hsi2, hdi2, _, hdnw2⟩ := hst s2 hs2
  have ⟨hps1, _⟩ := ptr_add_step hnw hk hsi1 hdi1
  have ⟨_, hpd2⟩ := ptr_add_step hnw hk hsi2 hdi2
  rw [hps1, hpd2]
  have hsub1 : k * s.elemBytes + s.elemBytes ≤ rem * s.elemBytes := by
    have : (k + 1) * s.elemBytes ≤ rem * s.elemBytes := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hsub2 : k * s2.elemBytes + s2.elemBytes ≤ rem * s2.elemBytes := by
    have : (k + 1) * s2.elemBytes ≤ rem * s2.elemBytes := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  exact interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj

private theorem wideDisj_of_copyDisjInv {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem : Nat} {cAll : List ConcCopyStream}
    (hinv : CopyDisjInv w isTwo ivs rem cAll) (hge : 2 ≤ rem) :
    ∀ s ∈ cAll, RangeDisjFrom (wideDstRanges w isTwo ivs cAll)
      (s.srcPtr w isTwo ivs) (2 * s.elemBytes) := by
  rcases hinv with ⟨_, _, hst, hsd, _⟩
  intro s hs p hp i hi j hj
  rw [wideDstRanges, List.mem_map] at hp
  rcases hp with ⟨s2, hs2, rfl⟩
  have ⟨_, _, hsnw1, _⟩ := hst s hs
  have ⟨_, _, _, hdnw2⟩ := hst s2 hs2
  have hsub1 : 0 + 2 * s.elemBytes ≤ rem * s.elemBytes := by
    have := Nat.mul_le_mul_right s.elemBytes hge; omega
  have hsub2 : 0 + 2 * s2.elemBytes ≤ rem * s2.elemBytes := by
    have := Nat.mul_le_mul_right s2.elemBytes hge; omega
  simpa using interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj

/-- Wide copy loop body WP: strong induction on `rem = (bnd - iv_c).toNat`! -/
private theorem mkCopyWideBody_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo useVec16 isLt : Bool} {ivIdx : Nat}
    {body : TFlat rs} {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {streams : List CopyStream} {cAll : List ConcCopyStream}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hEv : evalCopyStreams vsOuter streams = some cAll)
    (hm : matchCopyBody is32 isTwo #[] body = some (mkCopyBound is32 isLt ivIdx bnd, streams))
    (hJLoopUnfold : ∀ ivs m,
      let JLoop := (lfp Γ Q X (fun
        Js => denoteB Val Cont (.cons body .nil) vsOuter (pushTup Js lsOuter))).1
      JLoop ivs m →
      wp Γ Q X (denote Val Cont body (pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m)
    (hJWideUnfold : ∀ ivs m,
      let JLoop := (lfp Γ Q X (fun
        Js => denoteB Val Cont (.cons body .nil) vsOuter (pushTup Js lsOuter))).1
      let wb := mkCopyWideBody (if is32 then 32 else 64) isTwo useVec16 ivIdx bnd streams
      let JWide := (lfp Γ Q X (fun Js => denoteB Val Cont (.cons wb .nil) vsOuter
        (pushTup Js (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)))).1
      wp Γ Q X (denote Val Cont wb (pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JWide⟩ ::
         ⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m →
      JWide ivs m) :
    let w := if is32 then 32 else 64
    let JLoop := (lfp Γ Q X (fun
      Js => denoteB Val Cont (.cons body .nil) vsOuter (pushTup Js lsOuter))).1
    let wb : TFlat rs := mkCopyWideBody w isTwo useVec16 ivIdx bnd streams
    let JWide := (lfp Γ Q X (fun Js => denoteB Val Cont (.cons wb .nil) vsOuter
      (pushTup Js (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)))).1
    ∀ (rem : Nat) (ivs : Tup Val (ivSig w isTwo)) (m : Mem 64),
      (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat = rem →
      ivTupVal w isTwo ivs ivIdx ≤ bndA.val →
      CopyDisjInv w isTwo ivs rem cAll →
      JLoop ivs m →
      JWide ivs m := by
  intro w JLoop wb JWide rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro ivs m hrem hle hinv hJLoop
    apply hJWideUnfold ivs m
    dsimp only [wb, mkCopyWideBody]
    rw [wp_let_op2]
    have hbndShift := denoteArg_tArgShift_body (vsLocal := []) (vsOuter := vsOuter)
      (ivs := ivs) bnd 0 rfl hBnd
    have hiv0 := denoteArg_ivVarIdx (vsLocal := []) (vsOuter := vsOuter) w isTwo ivs 0 rfl ivIdx
    simp only [List.nil_append, Nat.zero_add] at hbndShift hiv0
    rw [hbndShift, hiv0]
    simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2, pushTup]
    let remVal : BitVec w := bndA.val - ivTupVal w isTwo ivs ivIdx
    rw [wp_let_op2, denoteArg_var0]
    simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat, Bool.false_eq_true,
      ↓reduceIte, liftCmp, CmpOp.evalBits, pushTup]
    rw [denote_jnz_eq, denoteArg_var0]
    simp only [wp, arg_val_var]
    have h2lt : 2 < 2 ^ w := by dsimp [w]; cases is32 <;> decide
    have hgeIff : (BitVec.ofNat w 2).ule remVal = decide (2 ≤ rem) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt, remVal, hrem]
    rw [hgeIff]
    constructor
    · intro hgeB
      have hge : 2 ≤ rem := of_decide_eq_true hgeB
      -- Unroll JLoop twice using matchCopyBody_spec!
      have hleNat : (ivTupVal w isTwo ivs ivIdx).toNat ≤ bndA.val.toNat := BitVec.le_def.mp hle
      have hsubNat : (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat =
          bndA.val.toNat - (ivTupVal w isTwo ivs ivIdx).toNat := by
        rw [BitVec.toNat_sub_of_le hle]
      have hlt0 : ivTupVal w isTwo ivs ivIdx < bndA.val := by
        rw [BitVec.lt_def]; omega
      have hCond0 : (if isLt then decide (ivTupVal w isTwo ivs ivIdx < bndA.val)
                     else decide (ivTupVal w isTwo ivs ivIdx ≤ bndA.val)) = true := by
        cases isLt <;> simp [hlt0, hle]
      have hDisj0 : ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges w isTwo ivs cAll)
          (s.srcPtr w isTwo ivs) s.elemBytes := by
        have h := stepDisj_of_copyDisjInv hinv (by omega : 0 < rem)
        simpa [BitVec.ofNat_eq_ofNat, ivTupAdd_zero] using h
      have hStep0 := matchCopyBody_spec (vsLocal := []) (env := #[]) hBnd hCond0 hDisj0
        symEnvMatch_empty hEv hm (hJLoopUnfold ivs m hJLoop)
      let ivs1 := ivTupAdd w isTwo ivs (BitVec.ofNat w 1)
      let m1 := applyCopyBytes w isTwo ivs m cAll m
      have h1lt : 1 < 2 ^ w := by dsimp [w]; cases is32 <;> decide
      have hBndLt : bndA.val.toNat < 2 ^ w := bndA.val.isLt
      have hiv1Nat : (ivTupVal w isTwo ivs1 ivIdx).toNat = (ivTupVal w isTwo ivs ivIdx).toNat
        + 1 := by
        rw [ivTupVal_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
          Nat.mod_eq_of_lt (by omega)]
      have hlt1 : ivTupVal w isTwo ivs1 ivIdx < bndA.val := by
        rw [BitVec.lt_def]; omega
      have hle1 : ivTupVal w isTwo ivs1 ivIdx ≤ bndA.val := BitVec.le_of_lt hlt1
      have hCond1 : (if isLt then decide (ivTupVal w isTwo ivs1 ivIdx < bndA.val)
                     else decide (ivTupVal w isTwo ivs1 ivIdx ≤ bndA.val)) = true := by
        cases isLt <;> simp [hlt1, hle1]
      have hDisj1 := stepDisj_of_copyDisjInv hinv (by omega : 1 < rem)
      have hStep1 := matchCopyBody_spec (vsLocal := []) (env := #[]) hBnd hCond1 hDisj1
        symEnvMatch_empty hEv hm (hJLoopUnfold ivs1 m1 hStep0.2)
      -- Establish that m1 has same domain as m and agrees with m on all src1 ranges!
      have hm1Props : (∀ q, (m1.get? q).isSome = (m.get? q).isSome) ∧
          MemAgreesOutside (stepDstRanges w isTwo ivs cAll) m m1 := by
        have hgo : ∀ (xs : List ConcCopyStream) (mc : Mem 64),
            (∀ s ∈ xs, s ∈ cAll) → Step1Ok w isTwo ivs m xs →
            (∀ q, (mc.get? q).isSome = (m.get? q).isSome) →
            MemAgreesOutside (stepDstRanges w isTwo ivs cAll) m mc →
            (∀ q, ((applyCopyBytes w isTwo ivs m xs mc).get? q).isSome = (m.get? q).isSome) ∧
            MemAgreesOutside (stepDstRanges w isTwo ivs cAll) m (applyCopyBytes w isTwo ivs m xs mc)
              := by
          intro xs
          induction xs with
          | nil => intro mc _ _ hd ha; exact ⟨hd, ha⟩
          | cons s xs ih =>
            intro mc hsub hokX hdm hag
            have hsIn := hsub s (List.mem_cons_self ..)
            have hsOk := hokX s (List.mem_cons_self ..)
            obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsOk.1
            have hlen := loadBytes_length hbs
            dsimp only [applyCopyBytes]; rw [hbs]
            refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
              (fun x hx => hokX x (List.mem_cons_of_mem _ hx)) ?_ ?_
            · intro q; rw [storeBytes_preserves_dom mc _ bs (fun j hj => by
                rw [hdm]; exact hsOk.2 j (hlen ▸ hj)), hdm]
            · exact memAgreesOutside_storeBytes hag
                (by rw [hlen]; exact List.mem_map.mpr ⟨s, hsIn, rfl⟩)
        exact hgo cAll m (fun _ h => h) hStep0.1 (fun _ => rfl) (fun _ _ => rfl)
      have hSrc1Agr : ∀ s ∈ cAll, m1.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes =
          m.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes := by
        intro s hs
        apply loadBytes_eq_of_agreesOutside hm1Props.2
        rcases hinv with ⟨hnw, _, hst, hsd, _⟩
        intro p hp i hi j hj
        rw [stepDstRanges, List.mem_map] at hp
        rcases hp with ⟨s2, hs2, rfl⟩
        have ⟨hsi1, hdi1, hsnw1, _⟩ := hst s hs
        have ⟨_, _, _, hdnw2⟩ := hst s2 hs2
        have ⟨hps1, _⟩ := ptr_add_step hnw (by omega : 1 < rem) hsi1 hdi1
        rw [hps1]
        have hsub1 : 1 * s.elemBytes + s.elemBytes ≤ rem * s.elemBytes := by
          have := Nat.mul_le_mul_right s.elemBytes hge; omega
        have hsub2 : 0 + s2.elemBytes ≤ rem * s2.elemBytes := by
          have := Nat.mul_le_mul_right s2.elemBytes (by omega : 1 ≤ rem); omega
        simpa using interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj
      -- Combine hStep0.1 and hStep1.1 into CopyStep2Ok!
      have hStep2Ok : CopyStep2Ok w isTwo ivs m cAll := by
        intro s hs
        have ⟨hsi, hdi, _, _⟩ := hinv.2.2.1 s hs
        have ⟨hps1, hpd1⟩ := ptr_add_step hinv.1 (by omega : 1 < rem) hsi hdi
        simp only [Nat.one_mul] at hps1 hpd1
        have h0 := hStep0.1 s hs
        have h1 := hStep1.1 s hs
        constructor
        · obtain ⟨bs0, hbs0⟩ := Option.isSome_iff_exists.mp h0.1
          have h1m : (m.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes).isSome = true := by
            rw [← hSrc1Agr s hs]; exact h1.1
          obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.mp h1m
          rw [hps1] at hbs1
          rw [Nat.two_mul, loadBytes_add, hbs0, Option.bind_some, hbs1]; rfl
        · intro j hj
          by_cases hj0 : j < s.elemBytes
          · exact h0.2 j hj0
          · have hj1 : j - s.elemBytes < s.elemBytes := by omega
            have hget1 := h1.2 (j - s.elemBytes) hj1
            rw [hm1Props.1, hpd1, BitVec.add_assoc, ← BitVec.ofNat_add,
              Nat.add_sub_of_le (by omega)] at hget1
            exact hget1
      -- Show m2 = applyWideCopyBytes w isTwo ivs m cAll m!
      have hm2Eq : applyCopyBytes w isTwo ivs1 m1 cAll m1 =
          applyCopyBytes w isTwo ivs1 m cAll m1 := by
        have hgo : ∀ (xs : List ConcCopyStream) (mc : Mem 64), (∀ s ∈ xs, s ∈ cAll) →
            applyCopyBytes w isTwo ivs1 m1 xs mc = applyCopyBytes w isTwo ivs1 m xs mc := by
          intro xs
          induction xs with
          | nil => intro _ _; rfl
          | cons s xs ih =>
            intro mc hsub
            dsimp only [applyCopyBytes]
            rw [hSrc1Agr s (hsub s (List.mem_cons_self ..))]
            cases m.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes <;>
              exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        exact hgo cAll m1 (fun _ h => h)
      have hWideEq : applyWideCopyBytes w isTwo ivs m cAll m =
          applyCopyBytes w isTwo ivs1 m1 cAll m1 := by
        rw [hm2Eq]
        exact wideStep_eq_two_scalarSteps hinv hge hStep2Ok
      have hJLoop2 : JLoop (ivTupAdd w isTwo ivs (BitVec.ofNat w 2))
          (applyWideCopyBytes w isTwo ivs m cAll m) := by
        rw [hWideEq]
        have hadd2 : ivTupAdd w isTwo ivs1 (BitVec.ofNat w 1) =
            ivTupAdd w isTwo ivs (BitVec.ofNat w 2) := by
          dsimp only [ivs1]; rw [ivTupAdd_add]; congr 1; simp [← BitVec.ofNat_add]
        rw [← hadd2]; exact hStep1.2
      have hrem2 : (bndA.val - ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat
        w 2)) ivIdx).toNat =
          rem - 2 := by
        rw [ivTupVal_add]
        have hiv2Nat : (ivTupVal w isTwo ivs ivIdx + BitVec.ofNat w 2).toNat =
            (ivTupVal w isTwo ivs ivIdx).toNat + 2 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt,
            Nat.mod_eq_of_lt (by omega)]
        have hle2 : ivTupVal w isTwo ivs ivIdx + BitVec.ofNat w 2 ≤ bndA.val := by
          rw [BitVec.le_def, hiv2Nat]; omega
        rw [BitVec.toNat_sub_of_le hle2, hiv2Nat]; omega
      have hle2 : ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) ivIdx ≤ bndA.val := by
        rw [ivTupVal_add, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h2lt,
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hJWide2 : JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w 2))
          (applyWideCopyBytes w isTwo ivs m cAll m) :=
        ih (rem - 2) (by omega) _ _ hrem2 hle2 (copyDisjInv_step2 hinv hge) hJLoop2
      have hWideDisj := wideDisj_of_copyDisjInv hinv hge
      -- Step through zext (when w = 32) and emitWideCopyStreams_wp!
      cases is32 with
      | true =>
        simp only [w, ↓reduceIte, beq_self_eq_true]
        let vsPre : List ((t : Ty) × Val t) := [⟨.bool, decide (2 ≤ rem)⟩, ⟨i32, remVal⟩]
        cases isTwo with
        | true =>
          simp only [↓reduceIte]
          change wp Γ Q X (denote Val Cont _ (vsPre ++ pushTup ivs vsOuter) _) m
          rw [wp_let_op1, denoteArg_ivVarIdx (vsLocal := vsPre) 32 true ivs 2 rfl 0]
          simp only [OpCode.wp, arg_val_var, pushTup]
          refine ⟨by decide, ?_⟩
          rw [← List.cons_append, wp_let_op1,
            denoteArg_ivVarIdx (vsLocal := ⟨i64, _⟩ :: vsPre) 32 true ivs 3 rfl 1]
          simp only [OpCode.wp, arg_val_var, pushTup]
          refine ⟨by decide, ?_⟩
          rw [← List.cons_append]
          exact emitWideCopyStreams_wp hWideDisj rfl
            ⟨Or.inl rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩ hEv (fun _ h => h) hStep2Ok
            (fun _ _ => rfl) (fun _ => rfl) hJWide2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          change wp Γ Q X (denote Val Cont _ (vsPre ++ pushTup ivs vsOuter) _) m
          rw [wp_let_op1, denoteArg_ivVarIdx (vsLocal := vsPre) 32 false ivs 2 rfl 0]
          simp only [OpCode.wp, arg_val_var, pushTup]
          refine ⟨by decide, ?_⟩
          rw [← List.cons_append]
          exact emitWideCopyStreams_wp hWideDisj rfl
            ⟨Or.inl rfl, fun _ => ⟨rfl, fun h => by cases h⟩⟩ hEv (fun _ h => h) hStep2Ok
            (fun _ _ => rfl) (fun _ => rfl) hJWide2
      | false =>
        simp only [w, Bool.false_eq_true, ↓reduceIte, show (64 == 32) = false from rfl]
        let vsPre : List ((t : Ty) × Val t) := [⟨.bool, decide (2 ≤ rem)⟩, ⟨i64, remVal⟩]
        change wp Γ Q X (denote Val Cont _ (vsPre ++ pushTup ivs vsOuter) _) m
        exact emitWideCopyStreams_wp hWideDisj rfl
          ⟨Or.inr rfl, fun h => by dsimp only [w] at h; cases h⟩ hEv (fun _ h => h) hStep2Ok
          (fun _ _ => rfl) (fun _ => rfl) hJWide2
    · intro _
      exact mkTailJump_wp (vsLocal := [⟨.bool, _⟩, ⟨.bits w, remVal⟩]) rfl hJLoop

/-! ## Section 3: Runtime Guard WP (`mkCopyGuard_wp`) & Pass Refinement -/

private theorem mkPairChecksTup_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JWide JLoop : Cont (ivSig w isTwo)}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    {m : Mem 64}
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hFall : JLoop (vals initVals) m) :
    ∀ (pairs : List ((Nat × Nat) × (Nat × Nat)))
      (vsLocal : List ((t : Ty) × Val t)) (d : Nat),
      vsLocal.length = d →
      (∀ p ∈ pairs,
        ∃ loA hiA loB hiB : BitVec 64,
          vsLocal.reverse[p.1.1]? = some ⟨i64, loA⟩ ∧
          vsLocal.reverse[p.1.2]? = some ⟨i64, hiA⟩ ∧
          vsLocal.reverse[p.2.1]? = some ⟨i64, loB⟩ ∧
          vsLocal.reverse[p.2.2]? = some ⟨i64, hiB⟩) →
      ((∀ p ∈ pairs, ∀ loA hiA loB hiB : BitVec 64,
        vsLocal.reverse[p.1.1]? = some ⟨i64, loA⟩ →
        vsLocal.reverse[p.1.2]? = some ⟨i64, hiA⟩ →
        vsLocal.reverse[p.2.1]? = some ⟨i64, loB⟩ →
        vsLocal.reverse[p.2.2]? = some ⟨i64, hiB⟩ →
        hiA ≤ loB ∨ hiB ≤ loA) → JWide (vals initVals) m) →
      wp Γ Q X (denote Val Cont (mkPairChecksTup w isTwo initArgs pairs d)
        (vsLocal ++ vsOuter) (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m
  | [], vsLocal, d, hd, _, hPass => by
    dsimp only [mkPairChecksTup]
    rw [denote_jump_eq, lookupL_0, denoteArgs_shiftTupAbove_len initArgs d hd hInit]
    exact hPass (fun _ h => by cases h)
  | ((loA, hiA), (loB, hiB)) :: rest, vsLocal, d, hd, hEx, hPass => by
    obtain ⟨vLoA, vHiA, vLoB, vHiB, h1, h2, h3, h4⟩ := hEx _ (List.mem_cons_self ..)
    dsimp only [mkPairChecksTup]
    rw [wp_let_op2, denoteArg_lvl hd h2, denoteArg_lvl hd h3]
    simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
      CmpOp.evalBits, pushTup]
    have h4' := denoteArg_lvl (vsLocal := ⟨.bool, vHiA.ule vLoB⟩ :: vsLocal) (vsRest := vsOuter)
      (d := d + 1) (by simp [hd]) (rev_getElem?_cons h4)
    have h1' := denoteArg_lvl (vsLocal := ⟨.bool, vHiA.ule vLoB⟩ :: vsLocal) (vsRest := vsOuter)
      (d := d + 1) (by simp [hd]) (rev_getElem?_cons h1)
    rw [Nat.add_sub_cancel] at h4' h1'
    rw [← List.cons_append, wp_let_op2, h4', h1']
    simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
      CmpOp.evalBits, pushTup]
    rw [wp_let_op2, denoteArg_var1_app, denoteArg_var0]
    simp only [OpCode.wp, arg_val_var, lift2, pushTup]
    rw [denote_jnz_eq, denoteArg_var0]
    simp only [wp, arg_val_var]
    constructor
    · intro hOr
      have hDisj0 : vHiA ≤ vLoB ∨ vHiB ≤ vLoA := by
        rw [Bool.or_eq_true] at hOr
        rcases hOr with h | h
        · left; exact BitVec.le_def.mpr (of_decide_eq_true h)
        · right; exact BitVec.le_def.mpr (of_decide_eq_true h)
      let vs3 := ⟨.bool, vHiA.ule vLoB || vHiB.ule vLoA⟩ :: ⟨.bool, vHiB.ule vLoA⟩ ::
        ⟨.bool, vHiA.ule vLoB⟩ :: vsLocal
      have hExR : ∀ p ∈ rest, ∃ a b c e : BitVec 64,
          vs3.reverse[p.1.1]? = some ⟨i64, a⟩ ∧ vs3.reverse[p.1.2]? = some ⟨i64, b⟩ ∧
          vs3.reverse[p.2.1]? = some ⟨i64, c⟩ ∧ vs3.reverse[p.2.2]? = some ⟨i64, e⟩ := by
        intro p hp
        obtain ⟨a, b, c, e, ha, hb, hc, he⟩ := hEx p (List.mem_cons_of_mem _ hp)
        exact ⟨a, b, c, e, rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons ha)),
          rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hb)),
          rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hc)),
          rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons he))⟩
      rw [← List.cons_append, ← List.cons_append]
      refine mkPairChecksTup_wp hInit hFall rest vs3 (d + 3) (by simp [vs3, hd]) hExR (fun
        hR => hPass ?_)
      intro p hp a b c e ha hb hc he
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [h1] at ha; rw [h2] at hb; rw [h3] at hc; rw [h4] at he
        have ea := sigma_val_eq (Option.some.inj ha)
        have eb := sigma_val_eq (Option.some.inj hb)
        have ec := sigma_val_eq (Option.some.inj hc)
        have ee := sigma_val_eq (Option.some.inj he)
        subst ea eb ec ee; exact hDisj0
      · exact hR p hp a b c e
          (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons ha)))
          (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hb)))
          (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hc)))
          (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons he)))
    · intro _
      rw [← List.cons_append, ← List.cons_append, denote_jump_eq, lookupL_1,
        denoteArgs_shiftTupAbove_len (vsLocal := ⟨.bool, _⟩ :: ⟨.bool, _⟩ :: ⟨.bool, _⟩ :: vsLocal)
          initArgs (d + 3) (by simp [hd]) hInit]
      exact hFall

private theorem emitGuardInterval_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JWide JLoop : Cont (ivSig w isTwo)}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    {rem64Lvl init64Lvl0 init64Lvl1 : Nat} {remVal : Nat}
    {addr : AddrSpec} {sb so : BitVec 64} {sh d : Nat} {m : Mem 64}
    {cont : Nat → Nat → Nat → TFlat rs}
    (hd : vsLocal.length = d)
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hFall : JLoop (vals initVals) m)
    (hRem : vsLocal.reverse[rem64Lvl]? = some ⟨i64, BitVec.ofNat 64 remVal⟩)
    (hRem60 : remVal < 2 ^ 60)
    (hi0 : vsLocal.reverse[init64Lvl0]? = some ⟨i64, ivTupVal64 w isTwo (vals initVals) 0⟩)
    (hi1 : isTwo = true → vsLocal.reverse[init64Lvl1]? = some ⟨i64,
      ivTupVal64 w isTwo (vals initVals) 1⟩)
    (hEv : evalAddrSpec vsOuter addr = some (sb, so))
    (hsh : sh = 2 ∨ sh = 3)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)) (loLvl hiLvl d' : Nat),
      let lo := sb + ((ivTupVal64 w isTwo (vals initVals) addr.ivIdx + so) <<< sh)
      let len := remVal * 2 ^ sh
      vs'.length = d' →
      vs'.reverse[loLvl]? = some ⟨i64, lo⟩ →
      vs'.reverse[hiLvl]? = some ⟨i64, lo + BitVec.ofNat 64 len⟩ →
      IntervalNoWrap lo len →
      (∀ (lvl : Nat) (x : (t : Ty) × Val t), vsLocal.reverse[lvl]? = some x → vs'.reverse[lvl]? =
        some x) →
      wp Γ Q X (denote Val Cont (cont loLvl hiLvl d') (vs' ++ vsOuter)
        (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m) :
    wp Γ Q X (denote Val Cont
      (emitGuardInterval w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 addr sh d cont)
      (vsLocal ++ vsOuter) (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m := by
  dsimp only [evalAddrSpec] at hEv
  cases hdb : denoteArg vsOuter addr.base with
  | none => simp [hdb] at hEv
  | some baseA =>
    rw [hdb] at hEv; simp only [Option.bind_eq_bind, Option.bind_some] at hEv
    have hsh64 : sh < 64 := by rcases hsh with rfl | rfl <;> omega
    have hmod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh64]
    have hlenLt : remVal * 2 ^ sh < 2 ^ 64 := by rcases hsh with rfl | rfl <;> omega
    have hshMul : BitVec.ofNat 64 remVal <<< sh = BitVec.ofNat 64 (remVal * 2 ^ sh) := by
      rw [bv64_ofNat_shl]
    have hinitLvl : vsLocal.reverse[if (isTwo && addr.ivIdx != 0) = true then init64Lvl1 else
      init64Lvl0]? =
        some ⟨i64, ivTupVal64 w isTwo (vals initVals) addr.ivIdx⟩ := by
      by_cases hc : (isTwo && addr.ivIdx != 0) = true
      · simp only [hc, ↓reduceIte]
        have ⟨ht, hne⟩ := Bool.and_eq_true_iff.mp hc
        have h0 : (addr.ivIdx == 0) = false := by cases h0' : (addr.ivIdx == 0) <;> simp_all
        have heq : ivTupVal64 w isTwo (vals initVals) 1 =
          ivTupVal64 w isTwo (vals initVals) addr.ivIdx := by
          subst ht
          cases vals initVals with | mk v0 r =>
          cases r with | mk v1 u =>
          cases u; simp [ivTupVal64, ivTupVal, h0]
        rw [← heq]; exact hi1 ht
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have heq : ivTupVal64 w isTwo (vals initVals) 0 =
          ivTupVal64 w isTwo (vals initVals) addr.ivIdx := by
          cases isTwo with
          | false => rfl
          | true =>
            have h0 : (addr.ivIdx == 0) = true := by cases h0' : (addr.ivIdx == 0) <;> simp_all
            cases vals initVals with | mk v0 r =>
            cases r with | mk v1 u =>
            cases u; simp [ivTupVal64, ivTupVal, h0]
        rw [← heq]; exact hi0
    have hsb : baseA.val = sb := by
      cases hoff : addr.off? with
      | none => rw [hoff] at hEv; simp at hEv; exact hEv.1
      | some o =>
        rw [hoff] at hEv
        cases hdo : denoteArg vsOuter o with
        | none => simp [hdo] at hEv
        | some oA => simp [hdo] at hEv; exact hEv.1
    have hwith
      : ∀ (vs1 : List ((t : Ty) × Val t)) (d1 : Nat) (idxVar : Arg K i64) (idxVal : BitVec 64),
        vs1.length = d1 →
        (∀ (lvl : Nat) (x : (t : Ty) × Val t), vsLocal.reverse[lvl]? = some x → vs1.reverse[lvl]? =
          some x) →
        denoteArg (vs1 ++ vsOuter) idxVar = some (.var idxVal) →
        idxVal = ivTupVal64 w isTwo (vals initVals) addr.ivIdx + so →
        wp Γ Q X (denote Val Cont
          (.let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 sh)))
            (.let_ (op2 (.add i64) (tArgShift (d1 + 1) addr.base) (.var 0))
              (.let_ (op2 (.shl i64) (.var (d1 + 2 - 1 - rem64Lvl)) (.imm (BitVec.ofNat 64 sh)))
                (.let_ (op2 (.add i64) (.var (d1 + 2 - (d1 + 1))) (.var 0))
                  (.let_ (op2 (.cmp .ule i64 .bool rfl) (.var (d1 + 4 - 1 - (d1 + 1))) (.var 0))
                    (.jnz (.var 0)
                      (cont (d1 + 1) (d1 + 3) (d1 + 5))
                      (.jump (ts := ivSig w isTwo) 1 (shiftTupAbove 0 (d1 + 5) initArgs))))))))
          (vs1 ++ vsOuter) (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m := by
      intro vs1 d1 idxVar idxVal hd1 hext1 hidx hidxEq
      let lo := sb + ((ivTupVal64 w isTwo (vals initVals) addr.ivIdx + so) <<< sh)
      let tot := BitVec.ofNat 64 (remVal * 2 ^ sh)
      rw [wp_let_op2, hidx]
      simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat, Bool.false_eq_true,
        ↓reduceIte, lift2, pushTup]
      rw [hmod, hidxEq, ← List.cons_append]
      rw [wp_let_op2,
        denoteArg_tArgShift_len (vsLocal := ⟨i64, _⟩ :: vs1) addr.base (d1 + 1) (by simp [hd1]) hdb,
        denoteArg_var0_app]
      simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
        pushTup]
      rw [hsb, ← List.cons_append]
      let vs3 := ⟨i64, lo⟩ :: ⟨i64,
        (ivTupVal64 w isTwo (vals initVals) addr.ivIdx + so) <<< sh⟩ :: vs1
      have hrem3 : vs3.reverse[rem64Lvl]? = some ⟨i64, BitVec.ofNat 64 remVal⟩ :=
        rev_getElem?_cons (rev_getElem?_cons (hext1 rem64Lvl _ hRem))
      rw [wp_let_op2,
        denoteArg_lvl (vsLocal := vs3) (d := d1 + 2) (by simp [vs3, hd1]) hrem3]
      simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat, Bool.false_eq_true,
        ↓reduceIte, lift2, pushTup]
      rw [hmod, hshMul, ← List.cons_append]
      let vs4 := ⟨i64, tot⟩ :: vs3
      have hlo3 : vs3.reverse[d1 + 1]? = some ⟨i64, lo⟩ := by simp [vs3, List.reverse_cons, hd1]
      have hloArg4 := denoteArg_lvl (vsLocal := vs4) (vsRest := vsOuter) (d := d1 + 3)
        (by simp [vs4, vs3, hd1]) (rev_getElem?_cons hlo3)
      have heqIdx4 : d1 + 3 - 1 - (d1 + 1) = d1 + 2 - (d1 + 1) := by omega
      rw [heqIdx4] at hloArg4
      rw [wp_let_op2, hloArg4, denoteArg_var0_app]
      simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
        pushTup]
      rw [← List.cons_append]
      let vs5 := ⟨i64, lo + tot⟩ :: vs4
      have hlo5 : vs5.reverse[d1 + 1]? = some ⟨i64, lo⟩ :=
        rev_getElem?_cons (rev_getElem?_cons hlo3)
      have hhi5 : vs5.reverse[d1 + 3]? = some ⟨i64, lo + tot⟩ := by
        simp [vs5, vs4, vs3, List.reverse_cons, hd1]
      rw [wp_let_op2,
        denoteArg_lvl (vsLocal := vs5) (d := d1 + 4) (by simp [vs5, vs4, vs3, hd1]) hlo5,
        denoteArg_var0_app]
      simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp,
        CmpOp.evalBits, pushTup]
      rw [denote_jnz_eq, denoteArg_var0]
      simp only [wp, arg_val_var]
      constructor
      · intro hule
        have hNW : IntervalNoWrap lo (remVal * 2 ^ sh) :=
          intervalNoWrap_of_ule hlenLt (BitVec.le_def.mpr (of_decide_eq_true hule))
        rw [← List.cons_append]
        exact hcont (⟨.bool, lo.ule (lo + tot)⟩ :: vs5) (d1 + 1) (d1 + 3) (d1 + 5)
          (by simp [vs5, vs4, vs3, hd1]) (rev_getElem?_cons hlo5) (rev_getElem?_cons hhi5) hNW
          (fun lvl x h => rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
            (rev_getElem?_cons (rev_getElem?_cons (hext1 lvl x h))))))
      · intro _
        rw [← List.cons_append, denote_jump_eq, lookupL_1,
          denoteArgs_shiftTupAbove_len (vsLocal := ⟨.bool, lo.ule (lo + tot)⟩ :: vs5)
            initArgs (d1 + 5) (by simp [vs5, vs4, vs3, hd1]) hInit]
        exact hFall
    dsimp only [emitGuardInterval]
    cases hoff : addr.off? with
    | none =>
      rw [hoff] at hEv; simp at hEv
      exact hwith vsLocal d _ _ hd (fun _ _ h => h)
        (denoteArg_lvl hd (by simpa [Bool.and_eq_true] using hinitLvl))
        (by rw [← hEv.2, BitVec.add_zero])
    | some o =>
      rw [hoff] at hEv
      cases hdo : denoteArg vsOuter o with
      | none => simp [hdo] at hEv
      | some oA =>
        simp [hdo] at hEv
        rw [wp_let_op2,
          denoteArg_lvl hd (by simpa [Bool.and_eq_true] using hinitLvl),
          denoteArg_tArgShift_len (vsLocal := vsLocal) o d hd hdo]
        simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
          pushTup]
        rw [← List.cons_append]
        exact hwith (⟨i64,
          ivTupVal64 w isTwo (vals initVals) addr.ivIdx + oA.val⟩ :: vsLocal) (d + 1)
          (.var 0) _ (by simp [hd]) (fun _ _ h => rev_getElem?_cons h) denoteArg_var0 (by
            rw [hEv.2])

private theorem allIdxPairs_of_lt {α : Type} : ∀ {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length), i < j → (xs[i], xs[j]) ∈ allIdxPairs xs
  | [], _, _, hi, _, _ => by cases hi
  | x :: xs, i, j, hi, hj, hlt => by
    dsimp only [allIdxPairs]
    rw [List.mem_append]
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        left; exact List.mem_map.mpr ⟨xs[j']'(by simpa using hj), List.getElem_mem _, rfl⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        right
        exact allIdxPairs_of_lt (by simpa using hi) (by simpa using hj) (by omega)

/-- Record for an interval `(loLvl, hiLvl)` matching a concrete `(ptr, len)` in `vsLocal`. -/
private def IvRecMatch (vsLocal : List ((t : Ty) × Val t)) (iv : Nat × Nat)
    (lo : BitVec 64) (len : Nat) : Prop :=
  vsLocal.reverse[iv.1]? = some ⟨i64, lo⟩ ∧
  vsLocal.reverse[iv.2]? = some ⟨i64, lo + BitVec.ofNat 64 len⟩ ∧
  IntervalNoWrap lo len

private theorem mkCopyBounds_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JWide JLoop : Cont (ivSig w isTwo)}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    {rem64Lvl init64Lvl0 init64Lvl1 remVal : Nat} {m : Mem 64}
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hFall : JLoop (vals initVals) m)
    (hNwIv : IvNoWrap w isTwo (vals initVals) remVal)
    (hRem60 : remVal < 2 ^ 60) :
    ∀ (streams : List CopyStream) (csts cAcc : List ConcCopyStream)
      (vsLocal : List ((t : Ty) × Val t)) (d : Nat)
      (srcIvs dstIvs : List (Nat × Nat)),
      vsLocal.length = d →
      vsLocal.reverse[rem64Lvl]? = some ⟨i64, BitVec.ofNat 64 remVal⟩ →
      vsLocal.reverse[init64Lvl0]? = some ⟨i64, ivTupVal64 w isTwo (vals initVals) 0⟩ →
      (isTwo = true → vsLocal.reverse[init64Lvl1]? = some ⟨i64,
        ivTupVal64 w isTwo (vals initVals) 1⟩) →
      evalCopyStreams vsOuter streams = some csts →
      (∀ s ∈ csts, s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo) →
      (∀ s ∈ cAcc, s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo) →
      (hLenS : srcIvs.length = cAcc.length) →
      (hLenD : dstIvs.length = cAcc.length) →
      (∀ k (hk : k < cAcc.length),
        IvRecMatch vsLocal (srcIvs[k]'(hLenS.symm ▸ hk)) (cAcc[k].srcPtr w isTwo (vals initVals))
          (remVal * cAcc[k].elemBytes) ∧
        IvRecMatch vsLocal (dstIvs[k]'(hLenD.symm ▸ hk)) (cAcc[k].dstPtr w isTwo (vals initVals))
          (remVal * cAcc[k].elemBytes)) →
      (CopyDisjInv w isTwo (vals initVals) remVal (cAcc.reverse ++ csts) →
        JWide (vals initVals) m) →
      wp Γ Q X (denote Val Cont
        (mkCopyBounds w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 streams d srcIvs dstIvs)
        (vsLocal ++ vsOuter) (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m
  | [], csts, cAcc, vsLocal, d, srcIvs, dstIvs, hd, _, _, _, hev, _, hAccIv,
      hLenS, hLenD, hRec, hPass => by
    cases hev
    dsimp only [mkCopyBounds]
    have hEx : ∀ p ∈ (srcIvs.flatMap fun s => dstIvs.map (s, ·)) ++ allIdxPairs dstIvs,
        ∃ loA hiA loB hiB : BitVec 64,
          vsLocal.reverse[p.1.1]? = some ⟨i64, loA⟩ ∧ vsLocal.reverse[p.1.2]? = some ⟨i64, hiA⟩ ∧
          vsLocal.reverse[p.2.1]? = some ⟨i64, loB⟩ ∧ vsLocal.reverse[p.2.2]? = some ⟨i64, hiB⟩ :=
            by
      intro p hp
      rw [List.mem_append] at hp
      rcases hp with hsd | hdd
      · rw [List.mem_flatMap] at hsd
        rcases hsd with ⟨s, hs, hdm⟩
        rw [List.mem_map] at hdm
        rcases hdm with ⟨dst, hd', rfl⟩
        obtain ⟨ks, hks, rfl⟩ := List.getElem_of_mem hs
        obtain ⟨kd, hkd, rfl⟩ := List.getElem_of_mem hd'
        have rS := (hRec ks (by omega)).1
        have rD := (hRec kd (by omega)).2
        exact ⟨_, _, _, _, rS.1, rS.2.1, rD.1, rD.2.1⟩
      · have ⟨hp1, hp2⟩ := allIdxPairs_mem hdd
        obtain ⟨k1, hk1, h1eq⟩ := List.getElem_of_mem hp1
        obtain ⟨k2, hk2, h2eq⟩ := List.getElem_of_mem hp2
        have r1 := (hRec k1 (by omega)).2
        have r2 := (hRec k2 (by omega)).2
        rw [← h1eq, ← h2eq]
        exact ⟨_, _, _, _, r1.1, r1.2.1, r2.1, r2.2.1⟩
    refine mkPairChecksTup_wp hInit hFall _ vsLocal d hd hEx fun hAll => hPass ?_
    rw [List.append_nil]
    refine ⟨hNwIv, hRem60, ?_, ?_, ?_⟩
    · intro s hs
      have hs' := List.mem_reverse.mp hs
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs'
      have ⟨hsi, hdi⟩ := hAccIv _ (List.getElem_mem hk)
      exact ⟨hsi, hdi, (hRec k hk).1.2.2, (hRec k hk).2.2.2⟩
    · intro s1 hs1 s2 hs2
      obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hs1)
      obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hs2)
      have r1 := (hRec k1 hk1).1
      have r2 := (hRec k2 hk2).2
      have hmem : (srcIvs[k1]'(by omega), dstIvs[k2]'(by omega)) ∈
          (srcIvs.flatMap fun s => dstIvs.map (s, ·)) ++ allIdxPairs dstIvs :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨srcIvs[k1]'(by omega), List.getElem_mem _,
          List.mem_map.mpr ⟨dstIvs[k2]'(by omega), List.getElem_mem _, rfl⟩⟩)
      exact intervalsDisj_of_or_ule r1.2.2 r2.2.2 (hAll _ hmem _ _ _ _ r1.1 r1.2.1 r2.1 r2.2.1)
    · intro i j hi hj hne
      have hi' : cAcc.length - 1 - i < cAcc.length := by rw [List.length_reverse] at hi; omega
      have hj' : cAcc.length - 1 - j < cAcc.length := by rw [List.length_reverse] at hj; omega
      have hri : cAcc.reverse[i] = cAcc[cAcc.length - 1 - i] := List.getElem_reverse hi
      have hrj : cAcc.reverse[j] = cAcc[cAcc.length - 1 - j] := List.getElem_reverse hj
      rw [hri, hrj]
      have r1 := (hRec (cAcc.length - 1 - i) hi').2
      have r2 := (hRec (cAcc.length - 1 - j) hj').2
      have hne' : cAcc.length - 1 - i ≠ cAcc.length - 1 - j := by
        rw [List.length_reverse] at hi hj; omega
      by_cases hlt : cAcc.length - 1 - i < cAcc.length - 1 - j
      · have hmem :
            (dstIvs[cAcc.length - 1 - i]'(by omega), dstIvs[cAcc.length - 1 - j]'(by omega)) ∈
            (srcIvs.flatMap fun s => dstIvs.map (s, ·)) ++ allIdxPairs dstIvs :=
          List.mem_append_right _ (allIdxPairs_of_lt (by omega) (by omega) hlt)
        exact intervalsDisj_of_or_ule r1.2.2 r2.2.2 (hAll _ hmem _ _ _ _ r1.1 r1.2.1 r2.1 r2.2.1)
      · have hgt : cAcc.length - 1 - j < cAcc.length - 1 - i := by omega
        have hmem : (dstIvs[cAcc.length - 1 - j]'(by omega), dstIvs[cAcc.length - 1 - i]'(by
          omega)) ∈
            (srcIvs.flatMap fun s => dstIvs.map (s, ·)) ++ allIdxPairs dstIvs :=
          List.mem_append_right _ (allIdxPairs_of_lt (by omega) (by omega) hgt)
        have hdisj :=
          intervalsDisj_of_or_ule r2.2.2 r1.2.2 (hAll _ hmem _ _ _ _ r2.1 r2.2.1 r1.1 r1.2.1)
        exact hdisj.symm
  | st :: rest, csts, cAcc, vsLocal, d, srcIvs, dstIvs, hd, hRem, hi0, hi1,
      hev, hStsIv, hAccIv, hLenS, hLenD, hRec, hPass => by
    dsimp only [evalCopyStreams] at hev
    cases hcs : evalCopyStream vsOuter st with
    | none => simp [hcs] at hev
    | some cs =>
      rw [hcs] at hev; simp only [Option.bind_eq_bind, Option.bind_some] at hev
      cases hcr : evalCopyStreams vsOuter rest with
      | none => simp [hcr] at hev
      | some cr =>
        rw [hcr] at hev; simp only [Option.bind_some, Option.some.injEq] at hev
        subst hev
        dsimp only [evalCopyStream] at hcs
        cases hsrcEv : evalAddrSpec vsOuter st.src with
        | none => simp [hsrcEv] at hcs
        | some sp =>
          rcases sp with ⟨sb, so⟩
          rw [hsrcEv] at hcs; simp only [Option.bind_eq_bind, Option.bind_some] at hcs
          cases hdstEv : evalAddrSpec vsOuter st.dst with
          | none => simp [hdstEv] at hcs
          | some dp =>
            rcases dp with ⟨db, doff⟩
            rw [hdstEv] at hcs; simp only [Option.bind_some, Option.some.injEq] at hcs
            subst hcs
            dsimp only [mkCopyBounds]
            have hsh : st.shift = 2 ∨ st.shift = 3 := by
              dsimp [CopyStream.shift]; cases st.is64 <;> simp
            have hpow : (2 : Nat) ^ st.shift = (if st.is64 then 8 else 4) := by
              dsimp [CopyStream.shift]; cases st.is64 <;> decide
            refine emitGuardInterval_wp hd hInit hFall hRem hRem60 hi0 hi1 hsrcEv hsh
              fun vs1 sLo sHi d1 hd1 hsLo hsHi hsNW hext1 => ?_
            refine emitGuardInterval_wp hd1 hInit hFall (hext1 _ _ hRem) hRem60 (hext1 _ _ hi0)
              (fun ht => hext1 _ _ (hi1 ht)) hdstEv hsh
              fun vs2 dLo dHi d2 hd2 hdLo hdHi hdNW hext2 => ?_
            let cst : ConcCopyStream :=
              { is64 := st.is64, srcBase := sb, srcOff := so, srcIvIdx := st.src.ivIdx,
                dstBase := db, dstOff := doff, dstIvIdx := st.dst.ivIdx }
            refine mkCopyBounds_wp hInit hFall hNwIv hRem60 rest cr (cst :: cAcc) vs2 d2
              ((sLo, sHi) :: srcIvs) ((dLo, dHi) :: dstIvs) hd2
              (hext2 _ _ (hext1 _ _ hRem)) (hext2 _ _ (hext1 _ _ hi0))
              (fun ht => hext2 _ _ (hext1 _ _ (hi1 ht))) hcr
              (fun s hs => hStsIv s (List.mem_cons_of_mem _ hs))
              (fun s hs => by
                rw [List.mem_cons] at hs
                rcases hs with rfl | hs
                · exact hStsIv cst (List.mem_cons_self ..)
                · exact hAccIv s hs)
              (by simp [hLenS]) (by simp [hLenD]) ?_ ?_
            · intro k hk
              cases k with
              | zero =>
                refine ⟨⟨hext2 _ _ hsLo, ?_, ?_⟩, ⟨hdLo, ?_, ?_⟩⟩
                · have h := hext2 _ _ hsHi
                  simp only [cst, ConcCopyStream.srcPtr, ConcCopyStream.shift, CopyStream.shift,
                    ConcCopyStream.elemBytes, hpow] at h ⊢; exact h
                · simp only [cst, ConcCopyStream.srcPtr, ConcCopyStream.shift, CopyStream.shift,
                    ConcCopyStream.elemBytes, hpow] at hsNW ⊢; exact hsNW
                · simp only [cst, ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift,
                    ConcCopyStream.elemBytes, hpow] at hdHi ⊢; exact hdHi
                · simp only [cst, ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift,
                    ConcCopyStream.elemBytes, hpow] at hdNW ⊢; exact hdNW
              | succ k' =>
                have ⟨rS, rD⟩ := hRec k' (by simpa using hk)
                exact ⟨⟨hext2 _ _ (hext1 _ _ rS.1), hext2 _ _ (hext1 _ _ rS.2.1), rS.2.2⟩,
                  ⟨hext2 _ _ (hext1 _ _ rD.1), hext2 _ _ (hext1 _ _ rD.2.1), rD.2.2⟩⟩
            · intro hinv'
              have hEq : (cst :: cAcc).reverse ++ cr = cAcc.reverse ++ cst :: cr := by
                simp [List.reverse_cons, List.append_assoc]
              rw [hEq] at hinv'
              exact hPass hinv'

private theorem mkCopyGuard_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx : Nat}
    {JWide JLoop : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    {initArgs : Tup (Arg K) (ivSig (if is32 then 32 else 64) isTwo)}
    {initVals : Tup (Arg Val) (ivSig (if is32 then 32 else 64) isTwo)}
    {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {streams : List CopyStream} {cAll : List ConcCopyStream} {m : Mem 64}
    (hivIdx : ivIdx < numIVs isTwo)
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hEv : evalCopyStreams vsOuter streams = some cAll)
    (hStsIv : ∀ s ∈ cAll, s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo)
    (hFall : JLoop (vals initVals) m)
    (hWide : ∀ rem,
      (bndA.val - ivTupVal (if is32 then 32 else 64) isTwo (vals initVals) ivIdx).toNat = rem →
      ivTupVal (if is32 then 32 else 64) isTwo (vals initVals) ivIdx ≤ bndA.val →
      CopyDisjInv (if is32 then 32 else 64) isTwo (vals initVals) rem cAll →
      JWide (vals initVals) m) :
    wp Γ Q X (denote Val Cont
      (mkCopyGuard (if is32 then 32 else 64) isTwo isLt ivIdx initArgs bnd streams)
      vsOuter (⟨ivSig (if is32 then 32 else 64) isTwo, JWide⟩ ::
               ⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m := by
  let w := if is32 then 32 else 64
  obtain ⟨initCA, hdInitC, hvInitC⟩ := denoteArg_getIVArg w isTwo hInit ivIdx
  let cmpB : Bool := (if isLt then CmpOp.ult else CmpOp.ule).evalBits initCA.val bndA.val
  dsimp only [mkCopyGuard]
  rw [wp_let_op2, hdInitC, hBnd]
  simp only [OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, liftCmp, pushTup]
  rw [denote_jnz_eq, denoteArg_var0]
  simp only [wp, arg_val_var]
  constructor
  · intro hCmp
    have hLe : ivTupVal w isTwo (vals initVals) ivIdx ≤ bndA.val := by
      rw [← hvInitC]
      cases isLt with
      | true =>
        dsimp only [↓reduceIte, CmpOp.evalBits] at hCmp
        exact BitVec.le_of_lt (BitVec.lt_def.mpr (of_decide_eq_true hCmp))
      | false =>
        dsimp only [Bool.false_eq_true, ↓reduceIte, CmpOp.evalBits] at hCmp
        exact BitVec.le_def.mpr (of_decide_eq_true hCmp)
    rw [wp_let_op2, denoteArg_tArgShift_1 bnd hBnd, denoteArg_tArgShift_1 _ hdInitC]
    simp only [OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2, pushTup]
    let remBv : BitVec w := bndA.val - initCA.val
    have hremEq : remBv = bndA.val - ivTupVal w isTwo (vals initVals) ivIdx := by
      dsimp only [remBv]; rw [hvInitC]
    rw [wp_let_op2, denoteArg_var0]
    simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat, Bool.false_eq_true,
      ↓reduceIte, liftCmp, CmpOp.evalBits, pushTup]
    rw [denote_jnz_eq, denoteArg_var0]
    simp only [wp, arg_val_var]
    constructor
    · intro hStep
      obtain ⟨init0A, hdInit0, hvInit0⟩ := denoteArg_getIVArg w isTwo hInit 0
      cases is32 with
      | true =>
        simp only [↓reduceIte, ↓reduceDIte]
        rw [wp_let_op1, denoteArg_var1]
        simp only [OpCode.wp, arg_val_var, pushTup]
        refine ⟨by decide, ?_⟩
        let vs4 : List ((t : Ty) × Val t) :=
          [⟨i64, remBv.setWidth 64⟩, ⟨.bool, (2#32).ule remBv⟩, ⟨i32, remBv⟩, ⟨.bool, cmpB⟩]
        change wp Γ Q X (denote Val Cont _ (vs4 ++ vsOuter) _) m
        rw [wp_let_op1, denoteArg_tArgShift_len (vsLocal := vs4) _ 4 rfl hdInit0]
        simp only [OpCode.wp, pushTup]
        refine ⟨by decide, ?_⟩
        have hremLt32 : remBv.toNat < 2 ^ 32 := remBv.isLt
        have hbndLt32 : bndA.val.toNat < 2 ^ 32 := bndA.val.isLt
        have hrem64 : remBv.setWidth 64 = BitVec.ofNat 64 remBv.toNat := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hrem60 : remBv.toNat < 2 ^ 60 := by omega
        have hremC : (ivTupVal 32 isTwo (vals initVals) ivIdx).toNat + remBv.toNat ≤ 2 ^ 32 := by
          have hsub : remBv.toNat = bndA.val.toNat
            - (ivTupVal 32 isTwo (vals initVals) ivIdx).toNat := by
            rw [hremEq, BitVec.toNat_sub_of_le hLe]; rfl
          have hleN : (ivTupVal 32 isTwo (vals initVals) ivIdx).toNat ≤ bndA.val.toNat :=
            BitVec.le_def.mp hLe
          omega
        cases isTwo with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨init1A, hdInit1, hvInit1⟩ := denoteArg_getIVArg w true hInit 1
          rw [← List.cons_append, wp_let_op1,
            denoteArg_tArgShift_len (vsLocal := ⟨i64,
              init0A.val.setWidth 64⟩ :: vs4) _ 5 rfl hdInit1]
          simp only [OpCode.wp, pushTup]
          refine ⟨by decide, ?_⟩
          rw [← List.cons_append]
          let vs6 : List ((t : Ty) × Val t) :=
            ⟨i64, init1A.val.setWidth 64⟩ :: ⟨i64, init0A.val.setWidth 64⟩ :: vs4
          let otherIdx := if ivIdx == 0 then 1 else 0
          have hOtherVal : vs6.reverse[if ivIdx == 0 then 5 else 4]? =
              some ⟨i64, (ivTupVal 32 true (vals initVals) otherIdx).setWidth 64⟩ := by
            by_cases h0 : (ivIdx == 0) = true
            · simp only [otherIdx, h0, ↓reduceIte, vs6, vs4, List.reverse_cons, hvInit1]; rfl
            · simp only [otherIdx, h0, Bool.false_eq_true, ↓reduceIte, vs6, vs4, List.reverse_cons,
              hvInit0]; rfl
          have hOtherArg := denoteArg_lvl (vsLocal := vs6) (vsRest := vsOuter) (d :=
            6) rfl hOtherVal
          have hRemArg := denoteArg_lvl (vsLocal := vs6) (vsRest := vsOuter) (d := 6) rfl
            (lvl := 3) (v := remBv.setWidth 64) (by dsimp [vs6, vs4]; rfl)
          rw [wp_let_op2, hOtherArg, hRemArg]
          simp only [OpCode.wp, arg_val_var, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
            pushTup]
          rw [wp_let_op2, denoteArg_var0]
          simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte, liftCmp, CmpOp.evalBits, pushTup]
          rw [denote_jnz_eq, denoteArg_var0]
          simp only [wp, arg_val_var]
          constructor
          · intro hNoWrap
            have hOtherLe : (ivTupVal 32 true (vals initVals) otherIdx).toNat + remBv.toNat
              ≤ 2 ^ 32 := by
              have hle64 := BitVec.le_def.mpr (of_decide_eq_true hNoWrap)
              rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
                BitVec.toNat_ofNat] at hle64
              have h1 := (ivTupVal 32 true (vals initVals) otherIdx).isLt
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by decide : 2 ^ 32 < 2 ^ 64)] at hle64
              exact hle64
            have hIvNw : IvNoWrap 32 true (vals initVals) remBv.toNat := by
              refine ⟨Or.inl rfl, fun _ idx hidx => ?_⟩
              dsimp [numIVs] at hidx hivIdx
              have hcases : idx = ivIdx ∨ idx = otherIdx := by
                dsimp [otherIdx]; by_cases h0 : ivIdx = 0 <;> simp [h0] <;> omega
              rcases hcases with rfl | rfl
              · exact hremC
              · exact hOtherLe
            rw [← List.cons_append, ← List.cons_append]
            refine mkCopyBounds_wp hInit hFall hIvNw hrem60 streams cAll []
              (⟨.bool, _⟩ :: ⟨i64, _⟩ :: vs6) 8 [] [] rfl
              (by dsimp [vs6, vs4]; rw [hrem64]; rfl)
              (by dsimp [vs6, vs4, ivTupVal64]; rw [hvInit0]; rfl)
              (fun _ => by dsimp [vs6, vs4, ivTupVal64]; rw [hvInit1]; rfl)
              hEv hStsIv (fun _ h => by cases h)
              rfl rfl (fun _ hk => by cases hk) (fun hinv => hWide remBv.toNat (by
                rw [← hremEq]) hLe hinv)
          · intro _
            rw [← List.cons_append, ← List.cons_append, denote_jump_eq, lookupL_1,
              denoteArgs_shiftTupAbove_len (vsLocal := ⟨.bool, _⟩ :: ⟨i64,
                _⟩ :: vs6) initArgs 8 rfl hInit]
            exact hFall
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hIvNw : IvNoWrap 32 false (vals initVals) remBv.toNat := by
            refine ⟨Or.inl rfl, fun _ idx hidx => ?_⟩
            dsimp [numIVs] at hidx hivIdx
            have heq : idx = ivIdx := by omega
            rw [heq]; exact hremC
          rw [← List.cons_append]
          let vs5 : List ((t : Ty) × Val t) := ⟨i64, init0A.val.setWidth 64⟩ :: vs4
          refine mkCopyBounds_wp hInit hFall hIvNw hrem60 streams cAll []
            vs5 5 [] [] rfl
            (by dsimp [vs5, vs4]; rw [hrem64]; rfl)
            (by dsimp [vs5, vs4, ivTupVal64]; rw [hvInit0]; rfl)
            (fun h => by cases h) hEv hStsIv (fun _ h => by cases h)
            rfl rfl (fun _ hk => by cases hk) (fun hinv => hWide remBv.toNat (by
              rw [← hremEq]) hLe hinv)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, show (64 = 32) ↔ False by decide, ↓reduceDIte]
        rw [wp_let_op2, denoteArg_var1]
        simp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, Ty.hasFloat, Bool.false_eq_true,
          ↓reduceIte, liftCmp, CmpOp.evalBits, pushTup]
        rw [denote_jnz_eq, denoteArg_var0]
        simp only [wp, arg_val_var]
        constructor
        · intro hRemOk
          have hrem60 : remBv.toNat < 2 ^ 60 := by
            have h : remBv.toNat ≤ (BitVec.ofNat 64 (2 ^ 60 - 1)).toNat := of_decide_eq_true hRemOk
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 ^ 60 - 1 < 2 ^ 64)] at h
            omega
          have hremOfNat : remBv = BitVec.ofNat 64 remBv.toNat := by
            apply BitVec.eq_of_toNat_eq
            have hlt64 : remBv.toNat < 2 ^ 64 := remBv.isLt
            exact (Nat.mod_eq_of_lt hlt64).symm
          have hIvNw : IvNoWrap 64 isTwo (vals initVals) remBv.toNat :=
            ⟨Or.inr rfl, fun h => by omega⟩
          let vs4 : List ((t : Ty) × Val t) :=
            [⟨.bool, remBv.ule (BitVec.ofNat 64 (2 ^ 60 - 1))⟩, ⟨.bool, (2#64).ule remBv⟩, ⟨i64,
              remBv⟩, ⟨.bool, cmpB⟩]
          change wp Γ Q X (denote Val Cont _ (vs4 ++ vsOuter) _) m
          rw [wp_let_op1, denoteArg_tArgShift_len (vsLocal := vs4) _ 4 rfl hdInit0]
          simp only [OpCode.wp, pushTup]
          cases isTwo with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨init1A, hdInit1, hvInit1⟩ := denoteArg_getIVArg w true hInit 1
            rw [← List.cons_append, wp_let_op1,
              denoteArg_tArgShift_len (vsLocal := ⟨i64, init0A.val⟩ :: vs4) _ 5 rfl hdInit1]
            simp only [OpCode.wp, pushTup]
            rw [← List.cons_append]
            let vs6 : List ((t : Ty) × Val t) := ⟨i64, init1A.val⟩ :: ⟨i64, init0A.val⟩ :: vs4
            refine mkCopyBounds_wp hInit hFall hIvNw hrem60 streams cAll [] vs6 6 [] [] rfl
              (by dsimp [vs6, vs4]; rw [← hremOfNat]; rfl)
              (by dsimp [vs6, vs4, ivTupVal64]; rw [hvInit0, BitVec.setWidth_eq]; rfl)
              (fun _ => by dsimp [vs6, vs4, ivTupVal64]; rw [hvInit1, BitVec.setWidth_eq]; rfl)
              hEv hStsIv (fun _ h => by cases h) rfl rfl (fun _ hk => by cases hk)
              (fun hinv => hWide remBv.toNat (by rw [← hremEq]) hLe hinv)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← List.cons_append]
            let vs5 : List ((t : Ty) × Val t) := ⟨i64, init0A.val⟩ :: vs4
            refine mkCopyBounds_wp hInit hFall hIvNw hrem60 streams cAll [] vs5 5 [] [] rfl
              (by dsimp [vs5, vs4]; rw [← hremOfNat]; rfl)
              (by dsimp [vs5, vs4, ivTupVal64]; rw [hvInit0, BitVec.setWidth_eq]; rfl)
              (fun h => by cases h)
              hEv hStsIv (fun _ h => by cases h) rfl rfl (fun _ hk => by cases hk)
              (fun hinv => hWide remBv.toNat (by rw [← hremEq]) hLe hinv)
        · intro _
          let vs4 : List ((t : Ty) × Val t) :=
            [⟨.bool, remBv.ule (BitVec.ofNat 64 (2 ^ 60 - 1))⟩, ⟨.bool, (2#64).ule remBv⟩, ⟨i64,
              remBv⟩, ⟨.bool, cmpB⟩]
          change wp Γ Q X (denote Val Cont _ (vs4 ++ vsOuter) _) m
          rw [denote_jump_eq, lookupL_1, denoteArgs_shiftTupAbove_len (vsLocal :=
            vs4) initArgs 4 rfl hInit]
          exact hFall
    · intro _
      let vs3 : List ((t : Ty) × Val t) :=
        [⟨.bool, (BitVec.ofNat w 2).ule remBv⟩, ⟨.bits w, remBv⟩, ⟨.bool, cmpB⟩]
      change wp Γ Q X (denote Val Cont _ (vs3 ++ vsOuter) _) m
      rw [denote_jump_eq, lookupL_1, denoteArgs_shiftTupAbove_len (vsLocal :=
        vs3) initArgs 3 rfl hInit]
      exact hFall
  · intro _
    rw [denote_jump_eq, lookupL_1, denoteArgs_shiftTupAbove_1 initArgs hInit]
    exact hFall

private theorem widenCopySingle_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {useVec16 : Bool} {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ts0 : List Ty} {body k g : TFlat rs} {m : Mem 64}
    (hCtxV : CtxTypes GOuter vs)
    (hwfB : body.wfCheck (pushTypes ts0 GOuter) (ts0 :: DOuter) = true)
    (hwfK : k.wfCheck GOuter (ts0 :: DOuter) = true)
    (h : widenCopySingle useVec16 ts0 body k = some g)
    (hwp : wp Γ Q X (denote Val Cont (.group (sig := [ts0]) (.cons body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont g vs ls) m := by
  obtain ⟨is32, isTwo, isLt, ivIdx, hts, initArgs, bnd, streams, hk, hm, _, _, hg⟩ :=
    widenCopySingle_eq_some h
  subst hts; subst hk; subst hg
  let w := if is32 then 32 else 64
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwfK
  have hmWf := matchCopyBody_wf (GOuter := GOuter) (D := ivSig w isTwo :: DOuter)
    (is32 := is32) (isTwo := isTwo) symEnvWf_empty (by simpa [w] using hwfB) hm
  have hivIdx : ivIdx < numIVs isTwo := by cases is32 <;> exact hmWf.1.2.1
  have hbndWf : checkArg GOuter (.bits w) bnd = true := by cases is32 <;> exact hmWf.1.2.2
  obtain ⟨initVals, hInit⟩ :=
    Option.isSome_iff_exists.mp (denoteArgs_isSome_of_checkArgs hCtxV hwfK.2)
  obtain ⟨bndA, hBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hbndWf)
  obtain ⟨cAll, hEv⟩ := evalCopyStreams_isSome_of_wf hCtxV hmWf.2
  have hStsIv : ∀ s ∈ cAll, s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo := by
    have hgo : ∀ (ss : List CopyStream) (cs : List ConcCopyStream),
        (∀ st ∈ ss, st.Wf GOuter (numIVs isTwo)) →
        evalCopyStreams vs ss = some cs →
        ∀ c ∈ cs, c.srcIvIdx < numIVs isTwo ∧ c.dstIvIdx < numIVs isTwo := by
      intro ss
      induction ss with
      | nil => intro cs _ he c hc; cases he; cases hc
      | cons st ss ih =>
        intro cs hwf he c hc
        dsimp only [evalCopyStreams] at he
        cases h1 : evalCopyStream vs st with
        | none => simp [h1] at he
        | some c1 =>
          rw [h1] at he; simp only [Option.bind_eq_bind, Option.bind_some] at he
          cases h2 : evalCopyStreams vs ss with
          | none => simp [h2] at he
          | some c2 =>
            rw [h2] at he; simp only [Option.bind_some, Option.some.injEq] at he
            subst he; rw [List.mem_cons] at hc
            rcases hc with rfl | hc
            · dsimp only [evalCopyStream] at h1
              cases hs1 : evalAddrSpec vs st.src with
              | none => simp [hs1] at h1
              | some _ =>
                rw [hs1] at h1; simp only [Option.bind_eq_bind, Option.bind_some] at h1
                cases hd1 : evalAddrSpec vs st.dst with
                | none => simp [hd1] at h1
                | some _ =>
                  rw [hd1] at h1; simp only [Option.bind_some, Option.some.injEq] at h1
                  subst h1
                  have hwst := hwf st (List.mem_cons_self ..)
                  exact ⟨hwst.1.2.2, hwst.2.2.2⟩
            · exact ih c2 (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) h2 c hc
    exact hgo streams cAll hmWf.2 hEv
  let bodies : Tup Cont [ivSig w isTwo] → Blocks Val Cont rs [ivSig w isTwo] := fun Js =>
    denoteB Val Cont (.cons (ts := ivSig w isTwo) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [ivSig w isTwo]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := ivSig w isTwo) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp ⊢
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := ivSig w isTwo) 0 initArgs) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (mkCopyWideWrapper w isTwo useVec16 isLt ivIdx initArgs bnd streams)
      hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
  let JLoop : Cont (ivSig w isTwo) := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨ivSig w isTwo, JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X bodies with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (vals initVals) m := by
    rw [hPushJs, denote_jump_eq, lookupL_0, hInit] at hwp; exact hwp
  -- Unfold inner group `mkCopyWideWrapper`!
  rw [hPushJs]
  dsimp only [mkCopyWideWrapper]
  rw [denote_group_eq]
  let wb : TFlat rs := mkCopyWideBody w isTwo useVec16 ivIdx bnd streams
  let ls1 := ⟨ivSig w isTwo, JLoop⟩ :: ls
  have hD1 := ctx_monoD_of_ls (ls := ls1)
  have hRelL1 := ctxRel_refl_ls (ls := ls1)
  let wbBodies : Tup Cont [ivSig w isTwo] → Blocks Val Cont rs [ivSig w isTwo] := fun Js =>
    denoteB Val Cont (.cons (ts := ivSig w isTwo) wb .nil) vs (pushTup Js ls1)
  have hWfW (Js₁ Js₂ : Tup Cont [ivSig w isTwo]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls1) (wbBodies Js₁) (wbBodies Js₂) :=
    denoteB_wf (.cons (ts := ivSig w isTwo) wb .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1)
  rw [wp_group_iff hG hD1 hWfW (fun Js₁ Js₂ =>
    denote_wf (mkCopyGuard w isTwo isLt ivIdx initArgs bnd streams)
      hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1))]
  let JWide : Cont (ivSig w isTwo) := (lfp Γ Q X wbBodies).fst
  have hPushJW : pushTup (lfp Γ Q X wbBodies) ls1 = ⟨ivSig w isTwo, JWide⟩ :: ls1 := by
    cases hEq : lfp Γ Q X wbBodies with | mk jw u => cases u; dsimp only [JWide]; rw [hEq]; rfl
  rw [hPushJW]
  have hUnfL : ∀ ivs' m', JLoop ivs' m' →
      wp Γ Q X (denote Val Cont body (pushTup ivs' vs) (⟨ivSig w isTwo, JLoop⟩ :: ls)) m' := by
    intro ivs' m' hj
    have hu := lfp_unroll_single hG hD hWfB ivs' m' hj
    dsimp only [bodies] at hu; rw [hPushJs, denoteB_cons_eq] at hu; exact hu
  have hUnfW : ∀ ivs' m',
      wp Γ Q X (denote Val Cont wb (pushTup ivs' vs)
        (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: ls)) m' → JWide ivs' m' := by
    intro ivs' m' hwb
    have hcl := (closed_iff Γ Q X _ _).1 (lfp_closed hG hD1 hWfW) .here ivs' m'
    dsimp only [wbBodies, Blocks.get, Tup.get] at hcl
    rw [hPushJW, denoteB_cons_eq] at hcl
    exact hcl hwb
  exact mkCopyGuard_wp hivIdx hInit hBnd hEv hStsIv hJInit fun rem hrem hle hinv =>
    mkCopyWideBody_wp hBnd hEv hm hUnfL hUnfW rem (vals initVals) m hrem hle hinv hJInit

/-! ## Section 4: Bottom-Up Pass Soundness (`copyWidenTF_wp`) & Public API -/

private theorem CtxTypes_pushTup {α : Type} {f : α → Type} :
    ∀ {ts : List α} (xs : Tup f ts) {G : List α} {vs : List ((x : α) × f x)},
      CtxTypes G vs → CtxTypes (pushTypes ts G) (pushTup xs vs)
  | [], (), _, _, h => h
  | _ :: _, (_, xs), _, _, h => CtxTypes_pushTup xs (.cons h)

private def LabelLe (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ (j : Nat) (ts : List Ty) (l₁ : Cont ts),
    lookupL ls₁ ts j = some l₁ →
    ∃ l₂ : Cont ts, lookupL ls₂ ts j = some l₂ ∧ ∀ xs m, l₁ xs m → l₂ xs m

private theorem labelLe_cons {ts : List Ty} {l₁ l₂ : Cont ts}
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}
    (hl : ∀ xs m, l₁ xs m → l₂ xs m) (hrest : LabelLe ls₁ ls₂) :
    LabelLe (⟨ts, l₁⟩ :: ls₁) (⟨ts, l₂⟩ :: ls₂) := by
  intro j ts' c₁ h1
  cases j with
  | zero =>
    dsimp only [lookupL, listGet?, castListTy] at h1 ⊢
    cases hdec : listTyDecEq ts ts' with
    | isFalse _ => rw [hdec] at h1; cases h1
    | isTrue heq =>
      rw [hdec] at h1; cases h1
      subst heq
      exact ⟨l₂, rfl, hl⟩
  | succ j' => exact hrest j' ts' c₁ h1

private theorem labelLe_pushTup2 :
    ∀ {sig : List (List Ty)} {Js₁ Js₂ : Tup Cont sig} {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      (∀ {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64),
        Js₁.get i xs m → Js₂.get i xs m) →
      LabelLe ls₁ ls₂ →
      LabelLe (pushTup Js₁ ls₁) (pushTup Js₂ ls₂)
  | [], (), (), _, _, _, h => h
  | _ :: _, (_, Js₁), (_, Js₂), _, _, hJs, h =>
    labelLe_pushTup2 (Js₁ := Js₁) (Js₂ := Js₂) (fun i => hJs (.there i))
      (labelLe_cons (hJs .here) h)

private theorem labelLe_pushTup {sig : List (List Ty)} (Js : Tup Cont sig)
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} (h : LabelLe ls₁ ls₂) :
    LabelLe (pushTup Js ls₁) (pushTup Js ls₂) :=
  labelLe_pushTup2 (fun _ _ _ hx => hx) h

mutual
private theorem copyWidenTF_wp (cfg : CopyWidenConfig) {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ (tf : TFlat rs) (G : List Ty) (D : List (List Ty)),
      tf.wfCheck G D = true →
      ∀ (vs : List ((t : Ty) × Val t)) (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)),
        CtxTypes G vs → CtxTypes D ls₁ → CtxTypes D ls₂ → LabelLe ls₁ ls₂ →
        ∀ {m : Mem 64},
          wp Γ Q X (denote Val Cont tf vs ls₁) m →
          wp Γ Q X (denote Val Cont (copyWidenTF cfg tf) vs ls₂) m
  | .let_ (ts := ts) op k, G, D, hwf, vs, ls₁, ls₂, hCtxV, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf
    rw [denote_let_eq] at hwp
    dsimp only [copyWidenTF]; rw [denote_let_eq]
    cases hd : denoteArgs vs op.args with
    | none => rw [hd] at hwp; exact hwp
    | some vargs =>
      rw [hd] at hwp
      exact OpCode.wp_mono _ _ (fun xs hx =>
        copyWidenTF_wp cfg k (pushTypes ts G) D hwf.2 (pushTup xs vs) ls₁ ls₂
          (CtxTypes_pushTup xs hCtxV) hD₁ hD₂ hLe hx) hwp
  | .load t a k, G, D, hwf, vs, ls₁, ls₂, hCtxV, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf
    rw [denote_load_eq] at hwp
    dsimp only [copyWidenTF]; rw [denote_load_eq]
    cases hd : denoteArg vs a with
    | none => rw [hd] at hwp; exact hwp
    | some va =>
      rw [hd] at hwp; dsimp only [wp] at hwp ⊢
      obtain ⟨v, hlv, hk⟩ := hwp
      exact ⟨v, hlv, copyWidenTF_wp cfg k (t :: G) D hwf.2 (⟨t, v⟩ :: vs) ls₁ ls₂
        (.cons hCtxV) hD₁ hD₂ hLe hk⟩
  | .store v a k, G, D, hwf, vs, ls₁, ls₂, hCtxV, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_store_eq, Bool.and_eq_true] at hwf
    rw [denote_store_eq] at hwp
    dsimp only [copyWidenTF]; rw [denote_store_eq]
    cases hv : denoteArg vs v with
    | none => rw [hv] at hwp; exact hwp
    | some vv =>
      cases ha : denoteArg vs a with
      | none => rw [hv, ha] at hwp; exact hwp
      | some va =>
        rw [hv, ha] at hwp; dsimp only [wp] at hwp ⊢
        exact ⟨hwp.1, copyWidenTF_wp cfg k G D hwf.2 vs ls₁ ls₂ hCtxV hD₁ hD₂ hLe hwp.2⟩
  | .call f bs args k, G, D, hwf, vs, ls₁, ls₂, hCtxV, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_call_eq, Bool.and_eq_true] at hwf
    rw [denote_call_eq] at hwp
    dsimp only [copyWidenTF]; rw [denote_call_eq]
    cases hd : denoteArgs vs args with
    | none => rw [hd] at hwp; exact hwp
    | some vargs =>
      rw [hd] at hwp; dsimp only [wp] at hwp ⊢
      obtain ⟨P, E, hcall, hP, hE⟩ := hwp
      exact ⟨P, E, hcall, fun xs m' hx =>
        copyWidenTF_wp cfg k (pushTypes bs G) D hwf.2 (pushTup xs vs) ls₁ ls₂
          (CtxTypes_pushTup xs hCtxV) hD₁ hD₂ hLe (hP xs m' hx), hE⟩
  | .jnz c t e, G, D, hwf, vs, ls₁, ls₂, hCtxV, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
    rw [denote_jnz_eq] at hwp
    dsimp only [copyWidenTF]; rw [denote_jnz_eq]
    cases hc : denoteArg vs c with
    | none => rw [hc] at hwp; exact hwp
    | some vc =>
      rw [hc] at hwp; dsimp only [wp] at hwp ⊢
      exact ⟨fun ht => copyWidenTF_wp cfg t G D hwf.1.2 vs ls₁ ls₂ hCtxV hD₁ hD₂ hLe (hwp.1 ht),
        fun he => copyWidenTF_wp cfg e G D hwf.2 vs ls₁ ls₂ hCtxV hD₁ hD₂ hLe (hwp.2 he)⟩
  | .jump (ts := ts) j args, _, _, _, vs, ls₁, ls₂, _, _, _, hLe, m, hwp => by
    dsimp only [copyWidenTF]
    rw [denote_jump_eq] at hwp ⊢
    cases hl₁ : lookupL ls₁ ts j with
    | none => rw [hl₁] at hwp; exact False.elim (wp_hlt_false hwp)
    | some l₁ =>
      rw [hl₁] at hwp
      cases hda : denoteArgs vs args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some vargs =>
        rw [hda] at hwp
        obtain ⟨l₂, hl₂, himp⟩ := hLe j ts l₁ hl₁
        rw [hl₂]; exact himp _ _ hwp
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .group (sig := sig) bs k, G, D, hwf, vs, ls₁, ls₂, hCtxV, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_group_eq, Bool.and_eq_true] at hwf
    have hG := ctx_diagV_of_vs (vs := vs)
    have hD1 := ctx_monoD_of_ls (ls := ls₁); have hD2 := ctx_monoD_of_ls (ls := ls₂)
    have hRelV := ctxRel_refl_vs (vs := vs)
    have hRelL1 := ctxRel_refl_ls (ls := ls₁); have hRelL2 := ctxRel_refl_ls (ls := ls₂)
    let bodies₁ : Tup Cont sig → Blocks Val Cont rs sig := fun Js =>
      denoteB Val Cont bs vs (pushTup Js ls₁)
    let bodies₂ : Tup Cont sig → Blocks Val Cont rs sig := fun Js =>
      denoteB Val Cont (copyWidenBs cfg bs) vs (pushTup Js ls₂)
    have hWfB₁ (Js₁ Js₂ : Tup Cont sig) :=
      denoteB_wf bs hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1)
    have hWfB₂ (Js₁ Js₂ : Tup Cont sig) :=
      denoteB_wf (copyWidenBs cfg bs) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL2)
    have hGroupStep : wp Γ Q X (denote Val Cont (.group (copyWidenBs cfg bs) (copyWidenTF cfg k)) vs
      ls₂) m := by
      rw [denote_group_eq] at hwp ⊢
      rw [wp_group_iff hG hD1 hWfB₁ (fun Js₁ Js₂ =>
        denote_wf k hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1))] at hwp
      rw [wp_group_iff hG hD2 hWfB₂ (fun Js₁ Js₂ =>
        denote_wf (copyWidenTF cfg k) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL2))]
      let L₁ := lfp Γ Q X bodies₁
      let L₂ := lfp Γ Q X bodies₂
      have hCl₁ : Closed Γ Q X (bodies₁ L₂) L₂ := by
        rw [closed_iff]; intro ts' i xs m' hbi
        exact (closed_iff Γ Q X (bodies₂ L₂) L₂).mp (lfp_closed hG hD2 hWfB₂) i xs m'
          (copyWidenBs_wp cfg bs G (pushTypes sig D) hwf.1 vs (pushTup L₂ ls₁) (pushTup L₂ ls₂)
            hCtxV (CtxTypes_pushTup L₂ hD₁) (CtxTypes_pushTup L₂ hD₂) (labelLe_pushTup L₂ hLe)
            i xs m' hbi)
      exact copyWidenTF_wp cfg k G (pushTypes sig D) hwf.2 vs (pushTup L₁ ls₁) (pushTup L₂ ls₂)
        hCtxV (CtxTypes_pushTup L₁ hD₁) (CtxTypes_pushTup L₂ hD₂)
        (labelLe_pushTup2 (fun i xs m' h => lfp_le hCl₁ i xs m' h) hLe) hwp
    cases sig with
    | nil => dsimp only [copyWidenTF]; exact hGroupStep
    | cons ts0 sig' =>
      cases sig' with
      | cons _ _ => dsimp only [copyWidenTF]; exact hGroupStep
      | nil =>
        cases bs with
        | cons body rest =>
          cases rest with
          | nil =>
            rw [copyWidenTF_group_single]
            dsimp only [copyWidenBs] at hGroupStep
            cases hw : widenCopySingle cfg.useVec16 ts0 (copyWidenTF cfg body) (copyWidenTF cfg k)
              with
            | none => exact hGroupStep
            | some g =>
              have hwfB' := wfCheck_copyWidenTF cfg body (pushTypes ts0 G) (ts0 :: D)
                (by rw [wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true] at hwf; exact hwf.1)
              have hwfK' := wfCheck_copyWidenTF cfg k G (ts0 :: D) hwf.2
              exact widenCopySingle_wp hCtxV hwfB' hwfK' hw hGroupStep

private theorem copyWidenBs_wp (cfg : CopyWidenConfig) {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (G : List Ty) (D : List (List Ty)),
      bs.wfCheck G D = true →
      ∀ (vs : List ((t : Ty) × Val t)) (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)),
        CtxTypes G vs → CtxTypes D ls₁ → CtxTypes D ls₂ → LabelLe ls₁ ls₂ →
        ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64),
          wp Γ Q X ((denoteB Val Cont bs vs ls₁).get i xs) m →
          wp Γ Q X ((denoteB Val Cont (copyWidenBs cfg bs) vs ls₂).get i xs) m
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, i, _, _, _ => nomatch i
  | ts :: _, .cons b bs, G, D, hwf, vs, ls₁, ls₂, hCtxV, hD₁, hD₂, hLe, _, .here, xs, m, hwp => by
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at hwf
    dsimp only [copyWidenBs]; rw [denoteB_cons_eq]; rw [denoteB_cons_eq] at hwp
    exact copyWidenTF_wp cfg b (pushTypes ts G) D hwf.1 (pushTup xs vs) ls₁ ls₂
      (CtxTypes_pushTup xs hCtxV) hD₁ hD₂ hLe hwp
  | _ :: _, .cons b bs, G, D, hwf, vs, ls₁, ls₂, hCtxV, hD₁, hD₂, hLe, _, .there i, xs, m, hwp => by
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at hwf
    dsimp only [copyWidenBs]; rw [denoteB_cons_eq]; rw [denoteB_cons_eq] at hwp
    exact copyWidenBs_wp cfg bs G D hwf.2 vs ls₁ ls₂ hCtxV hD₁ hD₂ hLe i xs m hwp
end

end CopyWiden

/-! ## Section 5: Public Top-Level Correctness Theorems -/

/-- Weakest-precondition semantic refinement for `Func.copyWidenWith`. -/
public theorem Func.copyWidenWith_spec (cfg : CopyWidenConfig := {}) {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (f.copyWidenWith cfg) xs m Q X := by
  dsimp only [Func.copyWidenWith]
  split
  · rename_i hcond
    rw [Bool.and_eq_true] at hcond
    have hRen := Func.renorm_spec hf h
    exact CopyWiden.copyWidenTF_wp cfg (reifyFunc f) (pushTypes as []) [] hcond.1
      (pushTup xs []) [] [] (CopyWiden.CtxTypes_pushTup xs .nil) .nil .nil
      (fun j _ _ hj => by cases j <;> simp [lookupL, listGet?] at hj) hRen
  · exact h

/-- Closed-function relational well-formedness preservation for `Func.copyWiden`. -/
public theorem Func.copyWiden_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : CopyWidenConfig := {}) : (f.copyWiden cfg).Wf :=
  Func.copyWidenWith_wf cfg hf

/-- Closed-function WP semantic refinement for `Func.copyWiden`. -/
public theorem Func.copyWiden_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : CopyWidenConfig := {}) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (f.copyWiden cfg) xs m Q X :=
  Func.copyWidenWith_spec cfg hf h

/-- Closed-function call-closure preservation for `Func.copyWiden`. -/
public theorem Func.copyWiden_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits)
    (cfg : CopyWidenConfig := {}) :
    ((f.copyWiden cfg) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits :=
  Func.copyWidenWith_callsOk cfg hf hc

/-- Named-function well-formedness preservation for `Fn.copyWiden`. -/
public theorem Fn.copyWiden_wf {fn : Fn} (hfn : fn.Wf) (cfg : CopyWidenConfig := {}) :
    (fn.copyWiden cfg).Wf := Func.copyWiden_wf hfn cfg

/-- Named-function WP semantic refinement for `Fn.copyWiden`. -/
public theorem Fn.copyWiden_spec (fn : Fn) (hfn : fn.Wf) (cfg : CopyWidenConfig := {})
    {Γ : Env} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) :
    Func.spec Γ (fn.copyWiden cfg).body xs m Q X := Func.copyWiden_spec hfn cfg h

/-- Named-function call-closure preservation for `Fn.copyWiden`. -/
public theorem Fn.copyWiden_callsOk {allowed : List SigEntry} {exits : List Sym}
    {fn : Fn} (hfn : fn.Wf) (hc : fn.callsOk allowed exits) (cfg : CopyWidenConfig := {}) :
    (fn.copyWiden cfg).callsOk allowed exits := Func.copyWiden_callsOk hfn hc cfg

/-- Whole-module soundness preservation under `Fn.copyWiden`. -/
public theorem Module.copyWiden_ok {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    (cfg : CopyWidenConfig := {}) :
    ModuleOk Γ { M with fns := M.fns.map (Fn.copyWiden · cfg) } := by
  refine ⟨?_, ?_⟩
  · have hNames : (M.fns.map (Fn.copyWiden · cfg)).map Fn.name = M.fns.map Fn.name := by
      rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
    dsimp only [Module.namesNodup, Module.names] at *; rw [hNames]; exact hM.nodup
  · intro pre fn' post hsplit; dsimp only at hsplit
    obtain ⟨pre₀, l₂, hMsplit, rfl, hl₂⟩ :=
      PassFlatKit.map_eq_append_split (Fn.copyWiden · cfg) hsplit
    cases l₂ with
    | nil => cases hl₂
    | cons fn post₀ =>
      simp only [List.map_cons, List.cons.injEq] at hl₂; obtain ⟨rfl, rfl⟩ := hl₂
      obtain ⟨hWf, hCalls, hSpec⟩ := hM.fnsOk pre₀ fn post₀ hMsplit
      have hSigPre : (pre₀.map (Fn.copyWiden · cfg)).map Fn.sig = pre₀.map Fn.sig := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
      exact ⟨Fn.copyWiden_wf hWf cfg, hSigPre ▸ Fn.copyWiden_callsOk hWf hCalls cfg,
        fun xs m Q X hPre => Fn.copyWiden_spec fn hWf cfg (hSpec xs m Q X hPre)⟩

end LeanQbe.T
