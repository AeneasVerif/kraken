module

public import LeanQbe.T.ZeroPeelAffine
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.TFlatShiftKitLemmas
public import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.ZeroPeelLemmasBase
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness Helpers for `LeanQbe.T.ZeroPeelUnroll2` (Part 0: WF & `CallsOk`)

Proves syntactic well-scopedness (`wfCheck`) and static call-closure (`callsOkTF`) preservation
for `unrollScan4Single`, `unrollPrefixSum4Single`, and `unrollCounted2Single`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open TFlatShiftKit
open ZeroPeel

namespace ZeroPeelUnroll2

/-! ## Section 1: Context, `pairSig`, `letBindTup`, & `stripJnz*` WF Helpers -/

public theorem tyDecEq_self (t : Ty) : tyDecEq t t = isTrue rfl := by
  cases h : tyDecEq t t with
  | isTrue _ => rfl
  | isFalse hn => exact absurd rfl hn

public theorem listTyDecEq_self (ts : List Ty) : listTyDecEq ts ts = isTrue rfl := by
  cases h : listTyDecEq ts ts with
  | isTrue _ => rfl
  | isFalse hn => exact absurd rfl hn

public theorem checkArg_var_of_listGet? {G : List Ty} {idx : Nat} {t : Ty}
    (h : listGet? G idx = some t) : checkArg G t (.var idx) = true := by
  dsimp only [checkArg]; rw [h]; dsimp only; rw [tyDecEq_self]

private theorem checkArgs_cons_eq {G : List Ty} {t : Ty} {ts : List Ty}
    (a : Arg K t) (as : Tup (Arg K) ts) :
    checkArgs (ts := t :: ts) G (a, as) = (checkArg G t a && checkArgs G as) := rfl

private theorem checkArgs_singleton_eq {G : List Ty} {t : Ty} (a : Arg K t) :
    checkArgs (ts := [t]) G (a, ()) = checkArg G t a := by
  dsimp only [checkArgs]; exact Bool.and_true _

private theorem wfCheckB_cons_nil {rs : List Ty} {G : List Ty} {D : List (List Ty)}
    {ts : List Ty} (b : TFlat rs) :
    (TBlocks.cons (ts := ts) b .nil).wfCheck G D = b.wfCheck (pushTypes ts G) D := by
  rw [wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true]

public theorem checkArg_var0 (G : List Ty) (t : Ty) : checkArg (t :: G) t (.var 0) = true :=
  checkArg_var_of_listGet? rfl

public theorem checkArg_tArgShift_pre (GPre GOuter : List Ty) {t : Ty} (a : Arg K t)
    (ha : checkArg GOuter t a = true) :
    checkArg (GPre ++ GOuter) t (tArgShift GPre.length a) = true :=
  (wfCheck_tArgShift GPre GOuter a).trans ha

public theorem checkArgs_shiftTupAbove_pre (GPre GOuter : List Ty) {ts : List Ty}
    (args : Tup (Arg K) ts) (ha : checkArgs GOuter args = true) :
    checkArgs (GPre ++ GOuter) (shiftTupAbove 0 GPre.length args) = true := by
  have h := checkArgs_shiftTupAbove [] GPre GOuter args
  simpa using h.trans ha

public theorem pushTypes_pairSig (w : Nat) (tAcc : Ty) (ivIsSecond : Bool) (G : List Ty) :
    pushTypes (pairSig w tAcc ivIsSecond) G =
      if ivIsSecond then .bits w :: tAcc :: G else tAcc :: .bits w :: G := by
  cases ivIsSecond <;> rfl

public theorem checkArg_getPairIv {G : List Ty} (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    {args : Tup (Arg K) (pairSig w tAcc ivIsSecond)} (h : checkArgs G args = true) :
    checkArg G (.bits w) (getPairIv w tAcc ivIsSecond args) = true := by
  cases ivIsSecond with
  | false =>
    rcases args with ⟨a0, a1, u⟩; cases u
    dsimp only [getPairIv]; rw [checkArgs_pair_eq, Bool.and_eq_true] at h; exact h.1
  | true =>
    rcases args with ⟨a0, a1, u⟩; cases u
    dsimp only [getPairIv]; rw [checkArgs_pair_eq, Bool.and_eq_true] at h; exact h.2

public theorem checkArgs_mkPairTup {G : List Ty} (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    {iv : Arg K (.bits w)} {acc : Arg K tAcc}
    (hiv : checkArg G (.bits w) iv = true) (hacc : checkArg G tAcc acc = true) :
    checkArgs G (mkPairTup w tAcc ivIsSecond iv acc) = true := by
  cases ivIsSecond <;>
    · dsimp only [mkPairTup]; rw [checkArgs_pair_eq, Bool.and_eq_true]; exact ⟨by assumption,
        by assumption⟩

public theorem listGet?_pairIvIdx (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) :
    listGet? (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest)
      (pairIvIdx GLocal.length ivIsSecond) = some (.bits w) := by
  rw [listGet?_eq_getElem?, pushTypes_pairSig]
  cases ivIsSecond with
  | false =>
    change (GLocal ++ tAcc :: .bits w :: GRest)[GLocal.length + 1]? = some (.bits w)
    rw [List.getElem?_append_right (by omega)]
    have h1 : GLocal.length + 1 - GLocal.length = 1 := by omega
    rw [h1]; rfl
  | true =>
    change (GLocal ++ .bits w :: tAcc :: GRest)[GLocal.length]? = some (.bits w)
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

public theorem listGet?_pairAccIdx (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) :
    listGet? (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest)
      (pairAccIdx GLocal.length ivIsSecond) = some tAcc := by
  rw [listGet?_eq_getElem?, pushTypes_pairSig]
  cases ivIsSecond with
  | false =>
    change (GLocal ++ tAcc :: .bits w :: GRest)[GLocal.length]? = some tAcc
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  | true =>
    change (GLocal ++ .bits w :: tAcc :: GRest)[GLocal.length + 1]? = some tAcc
    rw [List.getElem?_append_right (by omega)]
    have h1 : GLocal.length + 1 - GLocal.length = 1 := by omega
    rw [h1]; rfl

public theorem checkArg_pairIvIdx (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) :
    checkArg (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest) (.bits w)
      (.var (pairIvIdx GLocal.length ivIsSecond)) = true :=
  checkArg_var_of_listGet? (listGet?_pairIvIdx w tAcc ivIsSecond GLocal GRest)

public theorem checkArg_pairAccIdx (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) :
    checkArg (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest) tAcc
      (.var (pairAccIdx GLocal.length ivIsSecond)) = true :=
  checkArg_var_of_listGet? (listGet?_pairAccIdx w tAcc ivIsSecond GLocal GRest)

public theorem wfCheck_letBindTup {rs : List Ty} :
    ∀ {ts : List Ty} (args : Tup (Arg K) ts) (GPre G : List Ty) (D : List (List Ty))
      (body : TFlat rs),
      checkArgs G args = true →
      body.wfCheck (pushTypes ts (GPre ++ G)) D = true →
      (letBindTup args GPre.length body).wfCheck (GPre ++ G) D = true
  | [], (), _, _, _, _, _, hb => hb
  | t :: ts, (a, as), GPre, G, D, body, hArgs, hb => by
    rw [checkArgs_cons_eq, Bool.and_eq_true] at hArgs
    dsimp only [letBindTup]
    rw [wfCheck_let_eq, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · dsimp only [op1, checkArgs]; rw [Bool.and_true]
      have hSh := checkArg_shiftArgAbove [] GPre G t a
      simpa using hSh.trans hArgs.1
    · have hb' : body.wfCheck (pushTypes ts ((t :: GPre) ++ G)) D = true := by
        simpa [pushTypes, List.cons_append] using hb
      have hRec := wfCheck_letBindTup as (t :: GPre) G D body hArgs.2 hb'
      simpa [pushTypes, List.length_cons, List.cons_append] using hRec

public theorem wfCheck_stripJnzTrue {rs : List Ty} :
    ∀ (tf : TFlat rs) (G : List Ty) (D : List (List Ty)),
      tf.wfCheck G D = true → (stripJnzTrue tf).wfCheck G D = true
  | .let_ op k, G, D, h => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at h
    dsimp only [stripJnzTrue]; rw [wfCheck_let_eq, Bool.and_eq_true]
    exact ⟨h.1, wfCheck_stripJnzTrue k _ D h.2⟩
  | .jnz _ t _, G, D, h => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.1.2
  | .load _ _ _, _, _, h | .store _ _ _, _, _, h | .call _ _ _ _, _, _, h
  | .jump _ _, _, _, h | .ret _, _, _, h | .exit _ _, _, _, h | .hlt, _, _, h
  | .group _ _, _, _, h => h

public theorem wfCheck_stripJnzFalse {rs : List Ty} :
    ∀ (tf : TFlat rs) (G : List Ty) (D : List (List Ty)),
      tf.wfCheck G D = true → (stripJnzFalse tf).wfCheck G D = true
  | .let_ op k, G, D, h => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at h
    dsimp only [stripJnzFalse]; rw [wfCheck_let_eq, Bool.and_eq_true]
    exact ⟨h.1, wfCheck_stripJnzFalse k _ D h.2⟩
  | .jnz _ _ e, G, D, h => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.2
  | .load _ _ _, _, _, h | .store _ _ _, _, _, h | .call _ _ _ _, _, _, h
  | .jump _ _, _, _, h | .ret _, _, _, h | .exit _ _, _, _, h | .hlt, _, _, h
  | .group _ _, _, _, h => h

/-! ## Section 2: `inlineJumpTarget2`, `mkUnrollChain2`, `mkDoWhileTail2` WF -/

mutual
public theorem wfCheck_inlineJumpTarget2 {rs : List Ty} (nextBody : TFlat rs) (t0 t1 : Ty)
    (GOuter : List Ty) (DOuter : List (List Ty))
    (hNext : nextBody.wfCheck (t1 :: t0 :: GOuter) ([t0, t1] :: DOuter) = true) :
    ∀ (tf : TFlat rs) (GLocal : List Ty) (DLocal : List (List Ty)),
      tf.wfCheck (GLocal ++ t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true →
      (inlineJumpTarget2 nextBody t0 t1 DLocal.length GLocal.length tf).wfCheck
        (GLocal ++ t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true
  | .let_ (ts := ts) op k, GLocal, DLocal, h => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at h
    dsimp only [inlineJumpTarget2]; rw [wfCheck_let_eq, Bool.and_eq_true]
    refine ⟨h.1, ?_⟩
    have hk := h.2; rw [pushTypes_append] at hk
    have hRec := wfCheck_inlineJumpTarget2 nextBody t0 t1 GOuter DOuter hNext
      k (pushTypes ts GLocal) DLocal hk
    rw [pushTypes_length] at hRec
    simpa [pushTypes_append, Nat.add_comm] using hRec
  | .load t a k, GLocal, DLocal, h => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at h
    dsimp only [inlineJumpTarget2]; rw [wfCheck_load_eq, Bool.and_eq_true]
    refine ⟨h.1, ?_⟩
    have hRec := wfCheck_inlineJumpTarget2 nextBody t0 t1 GOuter DOuter hNext
      k (t :: GLocal) DLocal h.2
    simpa [List.length_cons] using hRec
  | .store v a k, GLocal, DLocal, h => by
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [inlineJumpTarget2]; rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨h.1, wfCheck_inlineJumpTarget2 nextBody t0 t1 GOuter DOuter hNext k GLocal DLocal h.2⟩
  | .call f bs args k, GLocal, DLocal, h => by
    rw [wfCheck_call_eq, Bool.and_eq_true] at h
    dsimp only [inlineJumpTarget2]; rw [wfCheck_call_eq, Bool.and_eq_true]
    refine ⟨h.1, ?_⟩
    have hk := h.2; rw [pushTypes_append] at hk
    have hRec := wfCheck_inlineJumpTarget2 nextBody t0 t1 GOuter DOuter hNext
      k (pushTypes bs GLocal) DLocal hk
    rw [pushTypes_length] at hRec
    simpa [pushTypes_append, Nat.add_comm] using hRec
  | .jnz c t e, GLocal, DLocal, h => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [inlineJumpTarget2]; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨h.1.1,
      wfCheck_inlineJumpTarget2 nextBody t0 t1 GOuter DOuter hNext t GLocal DLocal h.1.2⟩,
      wfCheck_inlineJumpTarget2 nextBody t0 t1 GOuter DOuter hNext e GLocal DLocal h.2⟩
  | .jump (ts := ts) j args, GLocal, DLocal, h => by
    rw [wfCheck_jump_eq, Bool.and_eq_true] at h
    dsimp only [inlineJumpTarget2]
    by_cases hj : j = DLocal.length
    · subst hj; simp only [beq_self_eq_true, ↓reduceIte]
      have hGet : listGet? (DLocal ++ [t0, t1] :: DOuter) DLocal.length = some [t0, t1] := by
        rw [listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hEqTs : ts = [t0, t1] := by
        have h1 := h.1; rw [hGet] at h1; dsimp only at h1
        cases hdec : listTyDecEq [t0, t1] ts with
        | isTrue he => exact he.symm
        | isFalse _ => rw [hdec] at h1; cases h1
      subst hEqTs; simp only [↓reduceDIte]
      have hShL : (shiftLabelsTFlat 0 DLocal.length nextBody).wfCheck
          (t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true := by
        have := wfCheck_shiftLabelsTFlat (t1 :: t0 :: GOuter) [] DLocal ([t0,
          t1] :: DOuter) nextBody
        simpa using this.trans hNext
      have hShV : (shiftTFlat 2 (GLocal.length + 2)
          (shiftLabelsTFlat 0 DLocal.length nextBody)).wfCheck
          (pushTypes [t0, t1] (GLocal ++ t1 :: t0 :: GOuter)) (DLocal ++ [t0, t1] :: DOuter) =
            true := by
        have h2 := wfCheck_shiftTFlat [t1, t0] (GLocal ++ [t1, t0]) GOuter
          (DLocal ++ [t0, t1] :: DOuter) (shiftLabelsTFlat 0 DLocal.length nextBody)
        simpa [pushTypes, List.length_append, List.append_assoc] using h2.trans hShL
      exact wfCheck_letBindTup args [] (GLocal ++ t1 :: t0 :: GOuter)
        (DLocal ++ [t0, t1] :: DOuter) _ h.2 hShV
    · have hne : (j == DLocal.length) = false := beq_false_of_ne hj
      rw [ite_eq_right (by simp [hne]), wfCheck_jump_eq, Bool.and_eq_true]; exact h
  | .ret vs, _, _, h => h
  | .exit f args, _, _, h => h
  | .hlt, _, _, _ => rfl
  | .group (sig := sig) bs k, GLocal, DLocal, h => by
    rw [wfCheck_group_eq, Bool.and_eq_true] at h
    dsimp only [inlineJumpTarget2]; rw [wfCheck_group_eq, Bool.and_eq_true]
    have hPush : pushTypes sig (DLocal ++ [t0, t1] :: DOuter) =
        (pushTypes sig DLocal) ++ [t0, t1] :: DOuter := pushTypes_append sig DLocal _
    have hLen : (pushTypes sig DLocal).length = DLocal.length + sig.length := by
      rw [pushTypes_length, Nat.add_comm]
    rw [hPush] at h ⊢; rw [← hLen]
    exact ⟨wfCheck_inlineJumpTarget2B nextBody t0 t1 GOuter DOuter hNext bs GLocal _ h.1,
      wfCheck_inlineJumpTarget2 nextBody t0 t1 GOuter DOuter hNext k GLocal _ h.2⟩

public theorem wfCheck_inlineJumpTarget2B {rs : List Ty} (nextBody : TFlat rs) (t0 t1 : Ty)
    (GOuter : List Ty) (DOuter : List (List Ty))
    (hNext : nextBody.wfCheck (t1 :: t0 :: GOuter) ([t0, t1] :: DOuter) = true) :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (GLocal : List Ty) (DLocal : List (List Ty)),
      bs.wfCheck (GLocal ++ t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true →
      (inlineJumpTarget2B nextBody t0 t1 DLocal.length GLocal.length bs).wfCheck
        (GLocal ++ t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true
  | _, .nil, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, GLocal, DLocal, h => by
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at h
    dsimp only [inlineJumpTarget2B]; rw [wfCheckB_cons_eq, Bool.and_eq_true]
    refine ⟨?_, wfCheck_inlineJumpTarget2B nextBody t0 t1 GOuter DOuter hNext bs GLocal DLocal h.2⟩
    have hb := h.1; rw [pushTypes_append] at hb
    have hRec := wfCheck_inlineJumpTarget2 nextBody t0 t1 GOuter DOuter hNext
      b (pushTypes ts GLocal) DLocal hb
    rw [pushTypes_length] at hRec
    simpa [pushTypes_append, Nat.add_comm] using hRec
end

public theorem wfCheck_mkUnrollChain2 {rs : List Ty} (stepBody : TFlat rs) (t0 t1 : Ty)
    (GOuter : List Ty) (DOuter : List (List Ty))
    (hStep : stepBody.wfCheck (t1 :: t0 :: GOuter) ([t0, t1] :: DOuter) = true) :
    ∀ u : Nat, (mkUnrollChain2 stepBody t0 t1 u).wfCheck
      (t1 :: t0 :: GOuter) ([t0, t1] :: DOuter) = true
  | 0 => by
    dsimp only [mkUnrollChain2]
    rw [wfCheck_jump_eq, Bool.and_eq_true]; dsimp only [listGet?]
    rw [listTyDecEq_self]; refine ⟨rfl, ?_⟩
    rw [checkArgs_pair_eq, Bool.and_eq_true]
    exact ⟨checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩
  | u + 1 => by
    dsimp only [mkUnrollChain2]
    exact wfCheck_inlineJumpTarget2 _ t0 t1 GOuter DOuter
      (wfCheck_mkUnrollChain2 stepBody t0 t1 GOuter DOuter hStep u) stepBody [] [] hStep

public theorem wfCheck_mkDoWhileBody2 {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool}
    {bound : Arg K (.bits w)} {body : TFlat rs}
    (hBody : body.wfCheck (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: DOuter) = true)
    (hBndWf : checkArg GOuter (.bits w) bound = true) :
    (mkDoWhileBody2 w tAcc ivIsSecond isLt bound body).wfCheck
      (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond :: DOuter) = true := by
  dsimp only [mkDoWhileBody2]
  let t0 := if ivIsSecond then tAcc else .bits w
  let t1 := if ivIsSecond then .bits w else tAcc
  have hSig : pairSig w tAcc ivIsSecond = [t0, t1] := by cases ivIsSecond <;> rfl
  have hPush : pushTypes (pairSig w tAcc ivIsSecond) GOuter = t1 :: t0 :: GOuter := by
    rw [hSig]; rfl
  rw [hPush, hSig] at hBody ⊢
  have hStep0 := wfCheck_stripJnzTrue body (t1 :: t0 :: GOuter) ([t0, t1] :: DOuter) hBody
  have hStep1 : (shiftLabelsTFlat 1 1 (stripJnzTrue body)).wfCheck
      (t1 :: t0 :: GOuter) ([t0, t1] :: [t0, t1] :: DOuter) = true := by
    have hSh := wfCheck_shiftLabelsTFlat (t1 :: t0 :: GOuter) [[t0, t1]] [[t0, t1]] DOuter
      (stripJnzTrue body)
    simpa using hSh.trans hStep0
  have hJumpOrExit : TFlat.wfCheck (rs := rs) (t1 :: t0 :: GOuter)
      ([t0, t1] :: [t0, t1] :: DOuter)
      (.let_ (op2 (.cmp (if isLt then .ult else .ule) (.bits w) .bool rfl)
          (.var (pairIvIdx 0 ivIsSecond)) (tArgShift 2 bound))
        (.jnz (.var 0) (.jump (ts := [t0, t1]) 0 (.var 2, .var 1, ()))
          (.jump (ts := [t0, t1]) 1 (.var 2, .var 1, ())))) = true := by
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hIv : checkArg (t1 :: t0 :: GOuter) (.bits w) (.var (pairIvIdx 0 ivIsSecond)) = true := by
      have := checkArg_pairIvIdx w tAcc ivIsSecond [] GOuter
      simpa [hPush] using this
    have hBnd2 : checkArg (t1 :: t0 :: GOuter) (.bits w) (tArgShift 2 bound) = true :=
      checkArg_tArgShift_pre [t1, t0] GOuter bound hBndWf
    refine ⟨⟨hIv, hBnd2⟩, ?_⟩
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hJ : ∀ j, j = 0 ∨ j = 1 →
        TFlat.wfCheck (rs := rs) (.bool :: t1 :: t0 :: GOuter)
          ([t0, t1] :: [t0, t1] :: DOuter) (.jump (ts := [t0, t1]) j (.var 2, .var 1, ())) =
          true := fun j hj => by
      rcases hj with rfl | rfl <;>
        · rw [wfCheck_jump_eq, Bool.and_eq_true]; dsimp only [listGet?]
          rw [listTyDecEq_self]; refine ⟨rfl, ?_⟩
          rw [checkArgs_pair_eq, Bool.and_eq_true]
          exact ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩
    exact ⟨⟨rfl, hJ 0 (Or.inl rfl)⟩, hJ 1 (Or.inr rfl)⟩
  exact wfCheck_inlineJumpTarget2 _ t0 t1 GOuter ([t0, t1] :: DOuter) hJumpOrExit _ [] [] hStep1

public theorem wfCheck_mkDoWhileTail2 {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool}
    {bound : Arg K (.bits w)} {body innerK : TFlat rs}
    (hBody : body.wfCheck (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: DOuter) = true)
    (hBndWf : checkArg GOuter (.bits w) bound = true)
    (hInner : innerK.wfCheck GOuter
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond :: DOuter) = true) :
    (mkDoWhileTail2 w tAcc ivIsSecond isLt bound body innerK).wfCheck GOuter DOuter = true := by
  dsimp only [mkDoWhileTail2]
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  refine ⟨wfCheck_stripJnzFalse body _ _ hBody, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  exact ⟨wfCheck_mkDoWhileBody2 hBody hBndWf, hInner⟩

/-! ## Section 3: `Sym2` Well-Scopedness & Matcher WF Lemmas -/

@[expose] public def Sym2OuterOk (GOuter : List Ty) : Sym2 → Prop
  | .outer64 idx0 => checkArg GOuter i64 (.var idx0) = true
  | .outer32 idx0 => checkArg GOuter i32 (.var idx0) = true
  | .add64 a b => Sym2OuterOk GOuter a ∧ Sym2OuterOk GOuter b
  | .add32 a b => Sym2OuterOk GOuter a ∧ Sym2OuterOk GOuter b
  | .shlConst64 a _ => Sym2OuterOk GOuter a
  | .cmpU32 _ bnd => checkArg GOuter i32 bnd = true
  | .cmpU64 _ bnd => checkArg GOuter i64 bnd = true
  | .loadedU32 b _ o? => checkArg GOuter i64 b = true ∧ (∀ o,
      o? = some o → checkArg GOuter i64 o = true)
  | .eqLoadedU32 b _ o? tgt =>
    checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true) ∧
      checkArg GOuter i32 tgt = true
  | .accOrEqU32 b _ o? tgt =>
    checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true) ∧
      checkArg GOuter i32 tgt = true
  | .accAddLoadedU32 b _ o? =>
    checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true)
  | .iv | .acc | .ivZext64 | .const64 _ | .const32 _ | .other => True

@[expose] public def Sym2EnvWf (GOuter GLocal : List Ty) (env : Array Sym2) : Prop :=
  env.size = GLocal.length ∧
  ∀ k (hk : k < env.size), Sym2OuterOk GOuter env[k]

public theorem sym2EnvWf_empty (GOuter : List Ty) : Sym2EnvWf GOuter [] #[] :=
  ⟨rfl, fun _ hk => by simp at hk⟩

public theorem sym2EnvWf_push {GOuter GLocal : List Ty} {env : Array Sym2} {t : Ty} {s : Sym2}
    (h : Sym2EnvWf GOuter GLocal env) (hs : Sym2OuterOk GOuter s) :
    Sym2EnvWf GOuter (t :: GLocal) (env.push s) := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  rw [Array.size_push] at hk
  by_cases hlt : k < env.size
  · rw [Array.getElem_push_lt hlt]; exact h.2 k hlt
  · have heq : k = env.size := by omega
    subst heq; rw [Array.getElem_push_eq]; exact hs

public theorem sym2EnvWf_append_other {GOuter : List Ty} :
    ∀ {ts GLocal : List Ty} {env : Array Sym2},
      Sym2EnvWf GOuter GLocal env →
      Sym2EnvWf GOuter (pushTypes ts GLocal) (env ++ (ts.map fun _ => Sym2.other).toArray)
  | [], _, env, h => by
    have heq : env ++ (([] : List Ty).map fun _ => Sym2.other).toArray = env := by
      apply Array.toList_inj.mp; simp
    rw [pushTypes_nil_eq, heq]; exact h
  | t :: ts, GLocal, env, h => by
    have happ : env ++ ((t :: ts).map fun _ => Sym2.other).toArray =
        (env.push .other) ++ (ts.map fun _ => Sym2.other).toArray := by
      apply Array.toList_inj.mp; simp
    rw [pushTypes_cons_eq, happ]
    exact sym2EnvWf_append_other (sym2EnvWf_push h trivial)

public theorem sym2ToOuter64_wf {GOuter : List Ty} {s : Sym2} {a : Arg K i64}
    (hs : Sym2OuterOk GOuter s) (hm : sym2ToOuter64 s = some a) :
    checkArg GOuter i64 a = true := by
  cases s <;> simp [sym2ToOuter64] at hm
  · subst hm; exact hs
  · subst hm; rfl

public theorem sym2ToOuter32_wf {GOuter : List Ty} {s : Sym2} {a : Arg K i32}
    (hs : Sym2OuterOk GOuter s) (hm : sym2ToOuter32 s = some a) :
    checkArg GOuter i32 a = true := by
  cases s <;> simp [sym2ToOuter32] at hm
  · subst hm; exact hs
  · subst hm; rfl

public theorem sym2ToBaseDisp_wf {GOuter : List Ty} {s : Sym2} {b : Arg K i64} {disp : BitVec 64}
    (hs : Sym2OuterOk GOuter s) (hm : sym2ToBaseDisp s = some (b, disp)) :
    checkArg GOuter i64 b = true := by
  cases s with
  | outer64 idx0 =>
    simp [sym2ToBaseDisp] at hm; obtain ⟨rfl, rfl⟩ := hm; exact hs
  | const64 v =>
    simp [sym2ToBaseDisp] at hm; obtain ⟨rfl, rfl⟩ := hm; rfl
  | add64 x y =>
    cases x <;> cases y <;> simp [sym2ToBaseDisp] at hm
    · obtain ⟨rfl, rfl⟩ := hm; exact hs.1
    · obtain ⟨rfl, rfl⟩ := hm; exact hs.2
  | _ => simp [sym2ToBaseDisp] at hm

public theorem matchIdxOff_wf {GOuter : List Ty} {is32 : Bool} {s : Sym2}
    {o? : Option (Arg K i64)} (hs : Sym2OuterOk GOuter s)
    (hm : matchIdxOff is32 s = some o?) :
    ∀ o, o? = some o → checkArg GOuter i64 o = true := by
  intro o ho; subst ho
  cases s with
  | ivZext64 => cases is32 <;> simp [matchIdxOff] at hm
  | iv => cases is32 <;> simp [matchIdxOff] at hm
  | add64 a b =>
    cases a <;> cases b <;> cases is32 <;> simp [matchIdxOff] at hm <;>
      first
      | exact sym2ToOuter64_wf hs.1 hm
      | exact sym2ToOuter64_wf hs.2 hm
  | _ => simp [matchIdxOff] at hm

public theorem matchAddrU32_wf {GOuter : List Ty} {is32 : Bool} {s : Sym2}
    {b : Arg K i64} {disp : BitVec 64} {o? : Option (Arg K i64)}
    (hs : Sym2OuterOk GOuter s) (hm : matchAddrU32 is32 s = some (b, disp, o?)) :
    checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true) := by
  cases s with
  | add64 x y =>
    dsimp only [matchAddrU32] at hm
    have hCheck : ∀ (p idx : Sym2), Sym2OuterOk GOuter p → Sym2OuterOk GOuter idx →
        (match sym2ToBaseDisp p, idx with
          | some (b', d'), .shlConst64 inner 2 =>
            (matchIdxOff is32 inner).map fun of? => (b', d', of?)
          | _, _ => none) = some (b, disp, o?) →
        checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true) := by
      intro p idx hp hi hc
      cases hbd : sym2ToBaseDisp p with
      | none => rw [hbd] at hc; cases hc
      | some bd =>
        rw [hbd] at hc
        cases idx with
        | shlConst64 inner sh =>
          cases sh with
          | zero => cases hc
          | succ sh1 =>
            cases sh1 with
            | zero => cases hc
            | succ sh2 =>
              cases sh2 with
              | zero =>
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
                obtain ⟨of', hof, rfl, rfl, rfl⟩ := hc
                exact ⟨sym2ToBaseDisp_wf hp hbd, matchIdxOff_wf (s := inner) hi hof⟩
              | succ _ => cases hc
        | _ => cases hc
    split at hm
    · next r hr => cases hm; exact hCheck x y hs.1 hs.2 hr
    · exact hCheck y x hs.2 hs.1 hm
  | _ => simp [matchAddrU32] at hm

public theorem argToSym2_var (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    (t : Ty) (idx : Nat) :
    argToSym2 is32 ivIsSecond tAcc env (t := t) (.var idx) =
      let d := env.size
      if idx < d then env[d - 1 - idx]!
      else if idx == pairIvIdx d ivIsSecond then
        if (is32 && t == i32) || (!is32 && t == i64) then .iv else .other
      else if idx == pairAccIdx d ivIsSecond then
        if t == tAcc then .acc else .other
      else if idx ≥ d + 2 then
        if t == i64 then .outer64 (idx - (d + 2))
        else if t == i32 then .outer32 (idx - (d + 2))
        else .other
      else .other := by
  simp only [argToSym2]

public theorem argToSym2_wf {GOuter GLocal : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {env : Array Sym2} (hEnv : Sym2EnvWf GOuter GLocal env) {t : Ty} {a : Arg K t}
    (ha : checkArg (GLocal ++ pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter)
      t a = true) :
    Sym2OuterOk GOuter (argToSym2 is32 ivIsSecond tAcc env a) := by
  cases a with
  | imm v =>
    cases t with
    | bits w =>
      unfold argToSym2; split <;> trivial
    | _ => trivial
  | var idx =>
    dsimp only [K] at idx
    rw [argToSym2_var]; dsimp only
    by_cases h1 : idx < env.size
    · rw [ite_eq_left h1]
      have hlt : env.size - 1 - idx < env.size := by omega
      rw [getElem!_pos env (env.size - 1 - idx) hlt]; exact hEnv.2 _ hlt
    · rw [ite_eq_right h1]
      by_cases h2 : idx = pairIvIdx env.size ivIsSecond
      · simp only [h2, beq_self_eq_true, ↓reduceIte]; split <;> trivial
      · have h2f : (idx == pairIvIdx env.size ivIsSecond) = false := beq_false_of_ne h2
        rw [ite_eq_right (by simp [h2f])]
        by_cases h3 : idx = pairAccIdx env.size ivIsSecond
        · simp only [h3, beq_self_eq_true, ↓reduceIte]; split <;> trivial
        · have h3f : (idx == pairAccIdx env.size ivIsSecond) = false := beq_false_of_ne h3
          rw [ite_eq_right (by simp [h3f])]
          by_cases h4 : env.size + 2 ≤ idx
          · rw [ite_eq_left h4]
            have hGet : listGet? GOuter (idx - (env.size + 2)) = some t := by
              dsimp only [checkArg] at ha
              rw [listGet?_eq_getElem?, pushTypes_pairSig] at ha
              have hLen : GLocal.length = env.size := hEnv.1.symm
              cases ivIsSecond with
              | false =>
                change (match (GLocal ++ tAcc :: _ :: GOuter)[idx]? with
                  | some t' => _
                  | none => false) = true at ha
                rw [List.getElem?_append_right (by omega)] at ha
                have hSub : idx - GLocal.length = (idx - (env.size + 2)) + 2 := by omega
                rw [hSub] at ha
                cases hO : GOuter[idx - (env.size + 2)]? with
                | none => simp [hO] at ha
                | some t' =>
                  simp only [List.getElem?_cons_succ, hO] at ha
                  cases hd : tyDecEq t' t with
                  | isTrue he => subst he; rw [listGet?_eq_getElem?]; exact hO
                  | isFalse _ => rw [hd] at ha; cases ha
              | true =>
                change (match (GLocal ++ _ :: tAcc :: GOuter)[idx]? with
                  | some t' => _
                  | none => false) = true at ha
                rw [List.getElem?_append_right (by omega)] at ha
                have hSub : idx - GLocal.length = (idx - (env.size + 2)) + 2 := by omega
                rw [hSub] at ha
                cases hO : GOuter[idx - (env.size + 2)]? with
                | none => simp [hO] at ha
                | some t' =>
                  simp only [List.getElem?_cons_succ, hO] at ha
                  cases hd : tyDecEq t' t with
                  | isTrue he => subst he; rw [listGet?_eq_getElem?]; exact hO
                  | isFalse _ => rw [hd] at ha; cases ha
            by_cases ht64 : t = i64
            · subst ht64; simp only [beq_self_eq_true, ↓reduceIte]
              exact checkArg_var_of_listGet? hGet
            · have ht64f : (t == i64) = false := beq_false_of_ne ht64
              rw [ite_eq_right (by simp [ht64f])]
              by_cases ht32 : t = i32
              · subst ht32; simp only [beq_self_eq_true, ↓reduceIte]
                exact checkArg_var_of_listGet? hGet
              · have ht32f : (t == i32) = false := beq_false_of_ne ht32
                rw [ite_eq_right (by simp [ht32f])]; trivial
          · rw [ite_eq_right h4]; trivial

public theorem evalSym2Op1_wf {GOuter GLocal : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {env : Array Sym2} (hEnv : Sym2EnvWf GOuter GLocal env) {ts : List Ty} (op : Op K ts)
    (hOp : checkArgs (GLocal ++
      pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter)
      op.args = true)
    {s : Sym2} (he : evalSym2Op1 is32 ivIsSecond tAcc env op = some s) :
    Sym2OuterOk GOuter s := by
  rcases op with ⟨code, args⟩
  dsimp only [evalSym2Op1] at he
  cases code with
  | copy t =>
    dsimp only at he
    by_cases h64 : t = i64
    · subst h64; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
      rw [checkArgs_singleton_eq] at hOp; exact argToSym2_wf hEnv hOp
    · rw [dite_eq_right h64] at he
      by_cases h32 : t = i32
      · subst h32; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
        rw [checkArgs_singleton_eq] at hOp; exact argToSym2_wf hEnv hOp
      · rw [dite_eq_right h32] at he
        by_cases hb : t = .bool
        · subst hb; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
          rw [checkArgs_singleton_eq] at hOp; exact argToSym2_wf hEnv hOp
        · rw [dite_eq_right hb] at he; cases he
  | zext m n =>
    dsimp only at he
    by_cases hm : m = 32
    · subst hm; simp only [↓reduceDIte] at he
      split at he
      · split at he
        · split at he <;> (simp at he; try (subst he; trivial))
        · cases he
      · cases he
    · rw [dite_eq_right hm] at he; cases he
  | add t =>
    dsimp only at he
    by_cases h64 : t = i64
    · subst h64; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
      rw [checkArgs_pair_eq, Bool.and_eq_true] at hOp
      exact ⟨argToSym2_wf hEnv hOp.1, argToSym2_wf hEnv hOp.2⟩
    · rw [dite_eq_right h64] at he
      by_cases h32 : t = i32
      · subst h32; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
        rcases args with ⟨a, b, u⟩; cases u
        rw [checkArgs_pair_eq, Bool.and_eq_true] at hOp
        have ha := argToSym2_wf hEnv hOp.1
        have hb := argToSym2_wf hEnv hOp.2
        split
        · next bd dp of? h1 h2 => rw [h2] at hb; exact hb
        · next bd dp of? h1 h2 => rw [h1] at ha; exact ha
        · exact ⟨ha, hb⟩
      · rw [dite_eq_right h32] at he; cases he
  | shl t =>
    dsimp only at he
    by_cases h64 : t = i64
    · subst h64; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
      rw [checkArgs_pair_eq, Bool.and_eq_true] at hOp
      split
      · exact argToSym2_wf hEnv hOp.1
      · trivial
    · rw [dite_eq_right h64] at he; cases he
  | select t =>
    dsimp only at he
    by_cases hb : t = .bool
    · subst hb; simp only [↓reduceDIte] at he
      rcases args with ⟨c, vt, vf, u⟩; cases u
      dsimp only [checkArgs] at hOp
      simp only [Bool.and_eq_true] at hOp
      have hc := argToSym2_wf hEnv hOp.1
      cases hsc : argToSym2 is32 ivIsSecond tAcc env c <;> rw [hsc] at he hc
      case eqLoadedU32 b d o tgt =>
        cases vt with
        | imm bv =>
          cases bv with
          | true =>
            cases hsf : argToSym2 is32 ivIsSecond tAcc env vf <;> rw [hsf] at he <;>
              simp at he <;> subst he <;> first | exact hc | trivial
          | false => simp at he; subst he; trivial
        | var _ => simp at he; subst he; trivial
      all_goals (simp at he; subst he; trivial)
    · rw [dite_eq_right hb] at he; cases he
  | or t =>
    dsimp only at he
    by_cases hb : t = .bool
    · subst hb; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
      rcases args with ⟨a, b, u⟩; cases u
      rw [checkArgs_pair_eq, Bool.and_eq_true] at hOp
      have ha := argToSym2_wf hEnv hOp.1
      have hb' := argToSym2_wf hEnv hOp.2
      split
      · next b d o tgt _ h1 _ => rw [h1] at ha; exact ha
      · next b d o tgt _ _ h2 => rw [h2] at hb'; exact hb'
      · trivial
    · rw [dite_eq_right hb] at he; cases he
  | cmp o t _ _ =>
    dsimp only at he
    by_cases h64 : t = i64
    · subst h64; simp only [↓reduceDIte] at he
      cases is32 with
      | true => simp at he
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he; subst he
        rw [checkArgs_pair_eq, Bool.and_eq_true] at hOp
        have ha := argToSym2_wf hEnv hOp.1
        have hb := argToSym2_wf hEnv hOp.2
        have hOpt : ∀ (x : Option Sym2), (∀ y, x = some y → Sym2OuterOk GOuter y) →
            Sym2OuterOk GOuter (x.getD .other) := by
          intro x hx; cases x with | none => trivial | some y => exact hx y rfl
        apply hOpt; intro y hy
        split at hy <;> try cases hy
        · simp only [Option.map_eq_some_iff] at hy
          obtain ⟨v, hv, rfl⟩ := hy; exact sym2ToOuter64_wf hb hv
        · simp only [Option.map_eq_some_iff] at hy
          obtain ⟨v, hv, rfl⟩ := hy; exact sym2ToOuter64_wf hb hv
        · simp only [Option.map_eq_some_iff] at hy
          obtain ⟨v, hv, rfl⟩ := hy; exact sym2ToOuter64_wf ha hv
        · simp only [Option.map_eq_some_iff] at hy
          obtain ⟨v, hv, rfl⟩ := hy; exact sym2ToOuter64_wf ha hv
    · rw [dite_eq_right h64] at he
      by_cases h32 : t = i32
      · subst h32; simp only [↓reduceDIte, Option.some.injEq] at he; subst he
        rw [checkArgs_pair_eq, Bool.and_eq_true] at hOp
        have ha := argToSym2_wf hEnv hOp.1
        have hb := argToSym2_wf hEnv hOp.2
        have hOpt : ∀ (x : Option Sym2), (∀ y, x = some y → Sym2OuterOk GOuter y) →
            Sym2OuterOk GOuter (x.getD .other) := by
          intro x hx; cases x with | none => trivial | some y => exact hx y rfl
        apply hOpt; intro y hy
        split at hy <;> try cases hy
        · split at hy
          · simp only [Option.map_eq_some_iff] at hy
            obtain ⟨v, hv, rfl⟩ := hy; exact sym2ToOuter32_wf hb hv
          · cases hy
        · split at hy
          · simp only [Option.map_eq_some_iff] at hy
            obtain ⟨v, hv, rfl⟩ := hy; exact sym2ToOuter32_wf hb hv
          · cases hy
        · split at hy
          · simp only [Option.map_eq_some_iff] at hy
            obtain ⟨v, hv, rfl⟩ := hy; exact sym2ToOuter32_wf ha hv
          · cases hy
        · split at hy
          · simp only [Option.map_eq_some_iff] at hy
            obtain ⟨v, hv, rfl⟩ := hy; exact sym2ToOuter32_wf ha hv
          · cases hy
        · next b d o _ _ _ h1 =>
          rw [h1] at ha
          simp only [Option.map_eq_some_iff] at hy
          obtain ⟨v, hv, rfl⟩ := hy; exact ⟨ha.1, ha.2, sym2ToOuter32_wf hb hv⟩
        · next _ _ b d o h2 _ =>
          rw [h2] at hb
          simp only [Option.map_eq_some_iff] at hy
          obtain ⟨v, hv, rfl⟩ := hy; exact ⟨hb.1, hb.2, sym2ToOuter32_wf ha hv⟩
      · rw [dite_eq_right h32] at he; cases he
  | _ => cases he

public theorem evalSym2Op_wf {GOuter GLocal : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {env : Array Sym2} (hEnv : Sym2EnvWf GOuter GLocal env) {ts : List Ty} (op : Op K ts)
    (hOp : checkArgs (GLocal ++
      pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter)
      op.args = true) :
    Sym2EnvWf GOuter (pushTypes ts GLocal)
      (env ++ (evalSym2Op is32 ivIsSecond tAcc env op).toArray) := by
  dsimp only [evalSym2Op]
  cases ts with
  | nil => simpa using sym2EnvWf_append_other (ts := []) hEnv
  | cons t ts' =>
    cases ts' with
    | cons t2 ts'' => exact sym2EnvWf_append_other (ts := t :: t2 :: ts'') hEnv
    | nil =>
      cases he : evalSym2Op1 is32 ivIsSecond tAcc env op with
      | none => exact sym2EnvWf_append_other (ts := [t]) hEnv
      | some s =>
        have hs := evalSym2Op1_wf hEnv op hOp he
        have happ : env ++ [s].toArray = env.push s := by apply Array.toList_inj.mp; simp
        rw [pushTypes_cons_eq, pushTypes_nil_eq, happ]
        exact sym2EnvWf_push hEnv hs

public theorem matchScan4Tail_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ivIsSecond : Bool} {isLt : Bool} {bnd : Arg K i32} {sp : Scan4Spec}
    (hBnd : checkArg GOuter i32 bnd = true) :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} → {hasLoad : Bool} →
    Sym2EnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ pushTypes (pairSig 32 .bool ivIsSecond) GOuter) D = true →
    matchScan4Tail ivIsSecond env hasLoad isLt bnd tf = some sp →
    checkArg GOuter i32 sp.bound = true ∧
    checkArg GOuter i64 sp.baseArg = true ∧
    (∀ o, sp.off? = some o → checkArg GOuter i64 o = true) ∧
    checkArg GOuter i32 sp.target = true
  | .let_ op k, GLocal, env, _, hEnv, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchScan4Tail] at hm
    split at hm
    · have hk := htf.2; rw [pushTypes_append] at hk
      exact matchScan4Tail_wf hBnd k (evalSym2Op_wf hEnv op htf.1) hk hm
    · cases hm
  | .load t a k, GLocal, env, hasLoad, hEnv, htf, hm => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at htf
    dsimp only [matchScan4Tail] at hm
    split at hm
    · cases hm
    · cases hma : matchAddrU32 true (argToSym2 true ivIsSecond .bool env a) with
      | none => rw [hma] at hm; cases hm
      | some bdo =>
        rcases bdo with ⟨b, disp, o?⟩; rw [hma] at hm
        have ⟨hb, ho⟩ := matchAddrU32_wf (argToSym2_wf (is32 := true) hEnv htf.1) hma
        exact matchScan4Tail_wf hBnd k
          (sym2EnvWf_push (s := .loadedU32 b disp o?) hEnv ⟨hb, ho⟩) htf.2 hm
  | .jump (ts := ts) 0 args, GLocal, env, _, hEnv, htf, hm => by
    rw [wfCheck_jump_eq, Bool.and_eq_true] at htf
    simp only [matchScan4Tail] at hm
    split at hm
    · next hTs =>
      subst hTs
      split at hm
      · cases ivIsSecond with
        | false =>
          rcases args with ⟨a0, a1, u⟩; cases u
          dsimp only at hm
          cases hAcc : argToSym2 true false .bool env a1 with
          | accOrEqU32 b d o tgt =>
            rw [hAcc] at hm; cases hm
            rw [checkArgs_pair_eq, Bool.and_eq_true] at htf
            have hOk := argToSym2_wf (is32 := true) hEnv htf.2.2
            rw [hAcc] at hOk
            exact ⟨hBnd, hOk.1, hOk.2.1, hOk.2.2⟩
          | _ => rw [hAcc] at hm; cases hm
        | true =>
          rcases args with ⟨a0, a1, u⟩; cases u
          dsimp only at hm
          cases hAcc : argToSym2 true true .bool env a0 with
          | accOrEqU32 b d o tgt =>
            rw [hAcc] at hm; cases hm
            rw [checkArgs_pair_eq, Bool.and_eq_true] at htf
            have hOk := argToSym2_wf (is32 := true) hEnv htf.2.1
            rw [hAcc] at hOk
            exact ⟨hBnd, hOk.1, hOk.2.1, hOk.2.2⟩
          | _ => rw [hAcc] at hm; cases hm
      · cases hm
    · cases hm
  | .jump (_ + 1) _, _, _, _, _, _, hm | .store _ _ _, _, _, _, _, _, hm
  | .call _ _ _ _, _, _, _, _, _, hm | .jnz _ _ _, _, _, _, _, _, hm
  | .ret _, _, _, _, _, _, hm | .exit _ _, _, _, _, _, _, hm
  | .hlt, _, _, _, _, _, hm | .group _ _, _, _, _, _, _, hm => by
    simp only [matchScan4Tail] at hm; cases hm

public theorem matchScan4Body_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ivIsSecond : Bool} {sp : Scan4Spec} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} →
    Sym2EnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ pushTypes (pairSig 32 .bool ivIsSecond) GOuter) D = true →
    matchScan4Body ivIsSecond env tf = some sp →
    checkArg GOuter i32 sp.bound = true ∧
    checkArg GOuter i64 sp.baseArg = true ∧
    (∀ o, sp.off? = some o → checkArg GOuter i64 o = true) ∧
    checkArg GOuter i32 sp.target = true
  | .let_ op k, GLocal, env, hEnv, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchScan4Body] at hm
    split at hm
    · have hk := htf.2; rw [pushTypes_append] at hk
      exact matchScan4Body_wf k (evalSym2Op_wf (is32 := true) hEnv op htf.1) hk hm
    · cases hm
  | .jnz c t _, GLocal, env, hEnv, htf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchScan4Body] at hm
    have hc := argToSym2_wf (is32 := true) hEnv htf.1.1
    cases hsc : argToSym2 true ivIsSecond .bool env c with
    | cmpU32 isLt bnd =>
      rw [hsc] at hm hc
      exact matchScan4Tail_wf hc t hEnv htf.1.2 hm
    | _ => rw [hsc] at hm; cases hm
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm
  | .call _ _ _ _, _, _, _, _, hm | .jump _ _, _, _, _, _, hm
  | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by
    dsimp only [matchScan4Body] at hm; cases hm

public theorem matchPrefixSum4Tail_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ivIsSecond : Bool} {isLt : Bool} {bnd : Arg K i64} {sp : PrefixSum4Spec}
    (hBnd : checkArg GOuter i64 bnd = true) :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} →
    {loadedAddr? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))} → {hasStored : Bool} →
    Sym2EnvWf GOuter GLocal env →
    (∀ b d o?, loadedAddr? = some (b, d, o?) →
      checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true)) →
    tf.wfCheck (GLocal ++ pushTypes (pairSig 64 i32 ivIsSecond) GOuter) D = true →
    matchPrefixSum4Tail ivIsSecond env loadedAddr? hasStored isLt bnd tf = some sp →
    checkArg GOuter i64 sp.bound = true ∧
    checkArg GOuter i64 sp.baseArg = true ∧
    (∀ o, sp.off? = some o → checkArg GOuter i64 o = true)
  | .let_ op k, GLocal, env, _, _, hEnv, hLd, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchPrefixSum4Tail] at hm
    split at hm
    · have hk := htf.2; rw [pushTypes_append] at hk
      exact matchPrefixSum4Tail_wf hBnd k (evalSym2Op_wf (is32 := false) hEnv op htf.1) hLd hk hm
    · cases hm
  | .load t a k, GLocal, env, _, _, hEnv, _, htf, hm => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at htf
    dsimp only [matchPrefixSum4Tail] at hm
    split at hm
    · cases hm
    · cases hma : matchAddrU32 false (argToSym2 false ivIsSecond i32 env a) with
      | none => rw [hma] at hm; cases hm
      | some bdo =>
        rcases bdo with ⟨b, disp, o?⟩; rw [hma] at hm
        have ⟨hb, ho⟩ := matchAddrU32_wf (argToSym2_wf (is32 := false) hEnv htf.1) hma
        exact matchPrefixSum4Tail_wf hBnd k
          (sym2EnvWf_push (s := .loadedU32 b disp o?) hEnv ⟨hb, ho⟩)
          (fun b' d' o?' heq => by cases heq; exact ⟨hb, ho⟩) htf.2 hm
  | .store v a k, GLocal, env, loadedAddr?, hasStored, hEnv, hLd, htf, hm => by
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchPrefixSum4Tail] at hm
    split at hm
    · cases hm
    · split at hm
      · next _ _ _ _ =>
        split at hm
        · exact matchPrefixSum4Tail_wf hBnd k hEnv hLd htf.2 hm
        · cases hm
      · cases hm
  | .jump (ts := ts) 0 args, GLocal, env, loadedAddr?, hasStored, _, hLd, _, hm => by
    simp only [matchPrefixSum4Tail] at hm
    split at hm
    · cases hm
    · split at hm
      · split at hm
        · cases loadedAddr? with
          | none => cases hm
          | some bdo =>
            rcases bdo with ⟨b0, d0, o0⟩
            cases hAcc : argToSym2 false ivIsSecond i32 env _ with
            | accAddLoadedU32 b1 d1 o1 =>
              rw [hAcc] at hm
              by_cases hEqB : ((b0, d0, o0) == (b1, d1, o1)) = true
              · simp only [hEqB, ↓reduceIte, Option.some.injEq] at hm; subst hm
                have ⟨hb, ho⟩ := hLd b0 d0 o0 rfl
                exact ⟨hBnd, hb, ho⟩
              · simp only [hEqB] at hm; cases hm
            | _ => rw [hAcc] at hm; cases hm
        · cases hm
      · cases hm
  | .jump (_ + 1) _, _, _, _, _, _, _, _, hm
  | .call _ _ _ _, _, _, _, _, _, _, _, hm | .jnz _ _ _, _, _, _, _, _, _, _, hm
  | .ret _, _, _, _, _, _, _, _, hm | .exit _ _, _, _, _, _, _, _, _, hm
  | .hlt, _, _, _, _, _, _, _, hm | .group _ _, _, _, _, _, _, _, _, hm => by
    simp only [matchPrefixSum4Tail] at hm; cases hm

public theorem matchPrefixSum4Body_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ivIsSecond : Bool} {sp : PrefixSum4Spec} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} →
    Sym2EnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ pushTypes (pairSig 64 i32 ivIsSecond) GOuter) D = true →
    matchPrefixSum4Body ivIsSecond env tf = some sp →
    checkArg GOuter i64 sp.bound = true ∧
    checkArg GOuter i64 sp.baseArg = true ∧
    (∀ o, sp.off? = some o → checkArg GOuter i64 o = true)
  | .let_ op k, GLocal, env, hEnv, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchPrefixSum4Body] at hm
    split at hm
    · have hk := htf.2; rw [pushTypes_append] at hk
      exact matchPrefixSum4Body_wf k (evalSym2Op_wf (is32 := false) hEnv op htf.1) hk hm
    · cases hm
  | .jnz c t _, GLocal, env, hEnv, htf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchPrefixSum4Body] at hm
    have hc := argToSym2_wf (is32 := false) hEnv htf.1.1
    cases hsc : argToSym2 false ivIsSecond i32 env c with
    | cmpU64 isLt bnd =>
      rw [hsc] at hm hc
      exact matchPrefixSum4Tail_wf hc t hEnv (fun _ _ _ h => by cases h) htf.1.2 hm
    | _ => rw [hsc] at hm; cases hm
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm
  | .call _ _ _ _, _, _, _, _, hm | .jump _ _, _, _, _, _, hm
  | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by
    dsimp only [matchPrefixSum4Body] at hm; cases hm

@[expose] public def Bound2Wf (GOuter : List Ty) (is32 : Bool) : Bound2 → Prop
  | .b32 _ bnd => is32 = true ∧ checkArg GOuter i32 bnd = true
  | .b64 _ bnd => is32 = false ∧ checkArg GOuter i64 bnd = true

public theorem matchCountedBody2_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {is32 ivIsSecond : Bool} {tAcc : Ty} {fb : Bound2} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} →
    Sym2EnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter)
      D = true →
    matchCountedBody2 is32 ivIsSecond tAcc env tf = some fb →
    Bound2Wf GOuter is32 fb
  | .let_ op k, GLocal, env, hEnv, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchCountedBody2] at hm
    split at hm
    · have hk := htf.2; rw [pushTypes_append] at hk
      exact matchCountedBody2_wf k (evalSym2Op_wf hEnv op htf.1) hk hm
    · cases hm
  | .jnz c t _, GLocal, env, hEnv, htf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchCountedBody2] at hm
    split at hm
    · have hc := argToSym2_wf hEnv htf.1.1
      cases hsc : argToSym2 is32 ivIsSecond tAcc env c <;> rw [hsc] at hm hc <;>
        first | cases hm | (cases is32 <;> simp at hm; subst hm; exact ⟨rfl, hc⟩)
    · cases hm
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm
  | .call _ _ _ _, _, _, _, _, hm | .jump _ _, _, _, _, _, hm
  | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by
    dsimp only [matchCountedBody2] at hm; cases hm

public theorem checkTrueArm2_wf_labels {rs : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty} :
    (tf : TFlat rs) → {G : List Ty} → {D1 D2 : List (List Ty)} → {env : Array Sym2} →
    checkTrueArm2 is32 ivIsSecond tAcc env tf = true →
    tf.wfCheck G (pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: D1) = true →
    tf.wfCheck G (pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: D2) = true
  | .let_ op k, G, D1, D2, env, hc, hwf => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    dsimp only [checkTrueArm2] at hc; rw [Bool.and_eq_true] at hc
    exact ⟨hwf.1, checkTrueArm2_wf_labels k hc.2 hwf.2⟩
  | .load t a k, G, D1, D2, env, hc, hwf => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, checkTrueArm2_wf_labels k hc hwf.2⟩
  | .store v a k, G, D1, D2, env, hc, hwf => by
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, checkTrueArm2_wf_labels k hc hwf.2⟩
  | .jump (ts := ts) 0 args, G, D1, D2, _, hc, hwf => by
    rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
    simp only [checkTrueArm2] at hc
    by_cases hTs : ts = pairSig (if is32 then 32 else 64) tAcc ivIsSecond
    · subst hTs; dsimp only [listGet?]; rw [listTyDecEq_self]; exact ⟨rfl, hwf.2⟩
    · rw [dite_eq_right hTs] at hc; cases hc
  | .jump (_ + 1) _, _, _, _, _, hc, _ | .call _ _ _ _, _, _, _, _, hc, _
  | .jnz _ _ _, _, _, _, _, hc, _ | .ret _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, hc, _ | .hlt, _, _, _, _, hc, _
  | .group _ _, _, _, _, _, hc, _ => by
    simp only [checkTrueArm2] at hc; cases hc

public theorem matchCountedBody2_checkTrueArm {rs : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {fb : Bound2} :
    (tf : TFlat rs) → {env : Array Sym2} →
    matchCountedBody2 is32 ivIsSecond tAcc env tf = some fb →
    checkTrueArm2 is32 ivIsSecond tAcc env (stripJnzTrue tf) = true
  | .let_ op k, env, hm => by
    dsimp only [matchCountedBody2] at hm
    split at hm
    · next hp =>
      dsimp only [stripJnzTrue, checkTrueArm2]; rw [Bool.and_eq_true]
      exact ⟨hp, matchCountedBody2_checkTrueArm k hm⟩
    · cases hm
  | .jnz _ t _, env, hm => by
    dsimp only [matchCountedBody2] at hm
    split at hm
    · next hc => exact hc
    · cases hm
  | .load _ _ _, _, hm | .store _ _ _, _, hm | .call _ _ _ _, _, hm | .jump _ _, _, hm
  | .ret _, _, hm | .exit _ _, _, hm | .hlt, _, hm | .group _ _, _, hm => by
    dsimp only [matchCountedBody2] at hm; cases hm

/-! ## Section 4: Wrapper WF (`mkScan4Wrapper`, `mkPrefixSum4Wrapper`, `mkUnrollWrapper2`) -/

private theorem checkJumpPair {rs : List Ty} {G : List Ty} {D : List (List Ty)}
    {ts : List Ty} {j : Nat} {args : Tup (Arg K) ts}
    (hL : listGet? D j = some ts) (hA : checkArgs G args = true) :
    (TFlat.jump (rs := rs) j args).wfCheck G D = true := by
  rw [wfCheck_jump_eq, Bool.and_eq_true, hL]; dsimp only
  rw [listTyDecEq_self]; exact ⟨rfl, hA⟩

public theorem wfCheck_mkScan4Wrapper {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {ivIsSecond : Bool}
    {initArgs : Tup (Arg K) (pairSig 32 .bool ivIsSecond)} {sp : Scan4Spec} {body : TFlat rs}
    (hBody : body.wfCheck (pushTypes (pairSig 32 .bool ivIsSecond) GOuter)
      (pairSig 32 .bool ivIsSecond :: DOuter) = true)
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter i32 sp.bound = true)
    (hBase : checkArg GOuter i64 sp.baseArg = true)
    (hOff : ∀ o, sp.off? = some o → checkArg GOuter i64 o = true)
    (hTgt : checkArg GOuter i32 sp.target = true) :
    (mkScan4Wrapper ivIsSecond initArgs sp body).wfCheck GOuter DOuter = true := by
  dsimp only [mkScan4Wrapper]
  let sig := pairSig 32 .bool ivIsSecond
  refine wfCheck_mkDoWhileTail2 hBody hBnd ?_
  have hInitIv := checkArg_getPairIv 32 .bool ivIsSecond hInit
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hInitIv, hBnd⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [.bool] GOuter sp.bound hBnd,
    checkArg_tArgShift_pre [.bool] GOuter _ hInitIv⟩, ?_⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_var0 _ _, rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩,
    checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool, i32, .bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [.bool, i32, .bool] GOuter sp.bound hBnd, rfl⟩, ?_⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [i32, .bool, i32, .bool] GOuter sp.baseArg hBase, rfl⟩, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  let G5 : List Ty := [i64, i32, .bool, i32, .bool] ++ GOuter
  let DWb : List (List Ty) := sig :: sig :: sig :: DOuter
  refine ⟨?_, checkJumpPair rfl
    (checkArgs_shiftTupAbove_pre [i64, i32, .bool, i32, .bool] GOuter initArgs hInit)⟩
  -- Wide body `wb`
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hIv0 : checkArg (pushTypes sig G5) i32 (.var (pairIvIdx 0 ivIsSecond)) = true :=
    checkArg_pairIvIdx 32 .bool ivIsSecond [] G5
  have hLim0 : checkArg (pushTypes sig G5) i32 (.var 3) = true := by
    cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl
  refine ⟨⟨hIv0, hLim0⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · -- wideBody
    have hEmitCore : ∀ (GPre : List Ty), GPre.length ≥ 1 →
        listGet? GPre 0 = some i64 →
        (let d2 := GPre.length
         let d3 := d2 + 7
         let tgt := tArgShift (d3 + 7) sp.target
         let hitBlk : TFlat rs :=
           if sp.isLt then
             .jump (ts := sig) 3 (mkPairTup 32 .bool ivIsSecond (tArgShift (d3 +
               7) sp.bound) (.imm true))
           else
             .let_ (op2 (.add i32) (.var (d3 + pairIvIdx 0 ivIsSecond)) (.imm 4#32))
               (.jump (ts := sig) 1 (mkPairTup 32 .bool ivIsSecond (.var 0) (.imm true)))
         let miss : TFlat rs :=
           .let_ (op2 (.add i32) (.var (d3 + 4 + pairIvIdx 0 ivIsSecond)) (.imm 4#32))
             (.jump (ts := sig) 1
               (mkPairTup 32 .bool ivIsSecond (.var 0) (.var (d3 + 5 + pairAccIdx 0 ivIsSecond))))
         let cmpChain : TFlat rs :=
           .let_ (op2 (.eq i32) (.var 6) tgt)
             (.jnz (.var 0) (.jump (ts := []) 0 ())
               (.let_ (op2 (.eq i32) (.var 5) (tArgShift 1 tgt))
                 (.jnz (.var 0) (.jump (ts := []) 0 ())
                   (.let_ (op2 (.eq i32) (.var 4) (tArgShift 2 tgt))
                     (.jnz (.var 0) (.jump (ts := []) 0 ())
                       (.let_ (op2 (.eq i32) (.var 3) (tArgShift 3 tgt))
                         (.jnz (.var 0) (.jump (ts := []) 0 ()) miss)))))))
         TFlat.wfCheck (GPre ++ pushTypes sig G5) DWb
           (.load i32 (.var 0)
             (.let_ (op2 (.add i64) (.var 1) (.imm 4#64))
               (.load i32 (.var 0)
                 (.let_ (op2 (.add i64) (.var 3) (.imm 8#64))
                   (.load i32 (.var 0)
                     (.let_ (op2 (.add i64) (.var 5) (.imm 12#64))
                       (.load i32 (.var 0)
                         (.group (sig := [[]]) (.cons hitBlk .nil) cmpChain))))))))) = true := by
      intro GPre hLen hPtr0
      cases GPre with
      | nil => simp at hLen
      | cons t0 GRest =>
        have ht0 : t0 = i64 := by simpa [listGet?] using hPtr0
        subst ht0
        simp only [List.cons_append, wfCheck_load_eq, wfCheck_let_eq, pushTypes, Bool.and_eq_true]
        refine ⟨checkArg_var0 _ _,
          ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
               exact ⟨checkArg_var_of_listGet? rfl, rfl⟩),
          ⟨checkArg_var0 _ _,
          ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
               exact ⟨checkArg_var_of_listGet? rfl, rfl⟩),
          ⟨checkArg_var0 _ _,
          ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
               exact ⟨checkArg_var_of_listGet? rfl, rfl⟩),
          ⟨checkArg_var0 _ _, ?_⟩⟩⟩⟩⟩⟩⟩
        rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
        let G3 : List Ty := [i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest
        have hShiftOuter : ∀ (extra : List Ty) {t : Ty} (a : Arg K t),
            checkArg GOuter t a = true →
            checkArg (extra ++ G3 ++ pushTypes sig G5) t
              (tArgShift (extra.length + ((i64 :: GRest).length + 7 + 7)) a) = true := by
          intro extra t a ha
          have hPre : extra ++ G3 ++ pushTypes sig G5 =
              (extra ++ G3 ++ pushTypes sig [i64, i32, .bool, i32, .bool]) ++ GOuter := by
            cases ivIsSecond <;> simp [G5, sig, pairSig, pushTypes, List.append_assoc]
          have hPreLen : (extra ++ G3 ++ pushTypes sig [i64, i32, .bool, i32, .bool]).length =
              extra.length + ((i64 :: GRest).length + 7 + 7) := by
            cases ivIsSecond <;> simp [G3, sig, pairSig, pushTypes] <;> omega
          rw [hPre, ← hPreLen]
          exact checkArg_tArgShift_pre _ GOuter a ha
        have hTgtWf : ∀ (extra : List Ty),
            checkArg (extra ++ G3 ++ pushTypes sig G5) i32
              (tArgShift extra.length (tArgShift ((i64 :: GRest).length + 7 + 7) sp.target)) =
              true := by
          intro extra
          have hAdd : tArgShift extra.length (tArgShift ((i64 :: GRest).length + 7 + 7) sp.target) =
              tArgShift (extra.length + ((i64 :: GRest).length + 7 + 7)) sp.target := by
            cases sp.target with
            | imm _ => rfl
            | var idx => dsimp only [K] at idx; simp [tArgShift, shiftArgAbove]; ac_rfl
          rw [hAdd]; exact hShiftOuter extra sp.target hTgt
        constructor
        · -- hitBlk
          cases sp.isLt with
          | true =>
            simp only [↓reduceIte, pushTypes]
            refine checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond ?_ rfl)
            simpa [G3, List.append_assoc] using hShiftOuter [] sp.bound hBnd
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, pushTypes]
            rw [wfCheck_let_eq]; dsimp only [op2]
            rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
            have hIv3 : checkArg (G3 ++ pushTypes sig G5) i32
                (.var ((i64 :: GRest).length + 7 + pairIvIdx 0 ivIsSecond)) = true := by
              have hEq : (i64 :: GRest).length + 7 + pairIvIdx 0 ivIsSecond =
                  pairIvIdx G3.length ivIsSecond := by cases ivIsSecond <;> simp [G3,
                    pairIvIdx] <;> omega
              rw [hEq]; exact checkArg_pairIvIdx 32 .bool ivIsSecond G3 G5
            refine ⟨⟨by simpa [G3, List.append_assoc] using hIv3, rfl⟩,
              checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond (checkArg_var0 _ _) rfl)⟩
        · -- cmpChain
          have hHitJ : ∀ (extra : List Ty),
              TFlat.wfCheck (rs := rs) (extra ++ G3 ++ pushTypes sig G5) ([] :: DWb)
                (.jump (ts := []) 0 ()) = true := fun _ => checkJumpPair rfl rfl
          rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
          rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨checkArg_var_of_listGet? rfl,
            (by simpa [G3, List.append_assoc] using hShiftOuter [] sp.target hTgt)⟩, ?_⟩
          rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨rfl, by simpa [G3, List.append_assoc] using hHitJ [.bool]⟩, ?_⟩
          rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
          rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨checkArg_var_of_listGet? rfl,
            (by simpa [G3, List.append_assoc] using hTgtWf [.bool])⟩, ?_⟩
          rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨rfl, by simpa [G3, List.append_assoc] using hHitJ [.bool, .bool]⟩, ?_⟩
          rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
          rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨checkArg_var_of_listGet? rfl,
            (by simpa [G3, List.append_assoc] using hTgtWf [.bool, .bool])⟩, ?_⟩
          rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨rfl, by simpa [G3, List.append_assoc] using hHitJ [.bool, .bool, .bool]⟩, ?_⟩
          rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
          rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨checkArg_var_of_listGet? rfl,
            (by simpa [G3, List.append_assoc] using hTgtWf [.bool, .bool, .bool])⟩, ?_⟩
          rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨rfl, by simpa [G3, List.append_assoc] using hHitJ [.bool, .bool, .bool, .bool]⟩,
            ?_⟩
          -- miss
          rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
          rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
          have hIvM : checkArg ([Ty.bool, Ty.bool, Ty.bool, Ty.bool] ++ G3 ++ pushTypes sig G5) i32
              (.var ((i64 :: GRest).length + 7 + 4 + pairIvIdx 0 ivIsSecond)) = true := by
            have hEq : (i64 :: GRest).length + 7 + 4 + pairIvIdx 0 ivIsSecond =
                pairIvIdx ([Ty.bool, Ty.bool, Ty.bool, Ty.bool] ++ G3).length ivIsSecond := by
              cases ivIsSecond <;> simp [G3, pairIvIdx] <;> omega
            rw [hEq, List.append_assoc]
            exact checkArg_pairIvIdx 32 .bool ivIsSecond ([Ty.bool, Ty.bool, Ty.bool,
              Ty.bool] ++ G3) G5
          have hAccM : checkArg ([i32, Ty.bool, Ty.bool, Ty.bool,
            Ty.bool] ++ G3 ++ pushTypes sig G5) .bool
              (.var ((i64 :: GRest).length + 7 + 5 + pairAccIdx 0 ivIsSecond)) = true := by
            have hEq : (i64 :: GRest).length + 7 + 5 + pairAccIdx 0 ivIsSecond =
                pairAccIdx ([i32, Ty.bool, Ty.bool, Ty.bool, Ty.bool] ++ G3).length ivIsSecond := by
              cases ivIsSecond <;> simp [G3, pairAccIdx] <;> omega
            rw [hEq, List.append_assoc]
            exact checkArg_pairAccIdx 32 .bool ivIsSecond ([i32, Ty.bool, Ty.bool, Ty.bool,
              Ty.bool] ++ G3) G5
          refine ⟨⟨by simpa [G3, List.append_assoc] using hIvM, rfl⟩,
            checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond (checkArg_var0 _ _)
              (by simpa [G3, List.append_assoc] using hAccM))⟩
    -- Discharge zext + off? + shl + add + emitCore:
    dsimp only [pushTypes]
    have hIv1 : checkArg ([Ty.bool] ++ pushTypes sig G5) i32 (.var (pairIvIdx 0 ivIsSecond + 1)) =
      true := by
      have hEq : pairIvIdx 0 ivIsSecond + 1 = pairIvIdx ([Ty.bool] : List Ty).length ivIsSecond :=
        by
        cases ivIsSecond <;> simp [pairIvIdx]
      rw [hEq]; exact checkArg_pairIvIdx 32 .bool ivIsSecond [Ty.bool] G5
    rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
    refine ⟨by simpa [G5] using hIv1, ?_⟩
    cases hOffEq : sp.off? with
    | none =>
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨checkArg_var0 _ _, rfl⟩, ?_⟩
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hBasePtr : checkArg (i64 :: i64 :: .bool :: pushTypes sig G5) i64 (.var 5) = true := by
        cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl
      refine ⟨⟨by simpa [G5] using hBasePtr, checkArg_var0 _ _⟩, ?_⟩
      exact hEmitCore [i64, i64, i64, Ty.bool] (by simp) rfl
    | some off =>
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hOff9 : checkArg (i64 :: .bool :: pushTypes sig G5) i64 (tArgShift 9 off) = true := by
        have hPre : i64 :: .bool :: pushTypes sig G5 =
            ([i64, .bool] ++ pushTypes sig [i64, i32, .bool, i32, .bool]) ++ GOuter := by
          cases ivIsSecond <;> simp [G5, sig, pairSig, pushTypes]
        have hLen9 : ([i64, .bool] ++ pushTypes sig [i64, i32, .bool, i32, .bool]).length = 9 := by
          cases ivIsSecond <;> simp [sig, pairSig, pushTypes]
        rw [hPre, ← hLen9]
        exact checkArg_tArgShift_pre _ GOuter off (hOff off hOffEq)
      refine ⟨⟨checkArg_var0 _ _, by simpa [G5] using hOff9⟩, ?_⟩
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨checkArg_var0 _ _, rfl⟩, ?_⟩
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hBasePtr : checkArg (i64 :: i64 :: i64 :: .bool :: pushTypes sig G5) i64 (.var 6) =
        true := by
        cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl
      refine ⟨⟨by simpa [G5] using hBasePtr, checkArg_var0 _ _⟩, ?_⟩
      exact hEmitCore [i64, i64, i64, i64, Ty.bool] (by simp) rfl
  · -- fallToTail
    dsimp only [pushTypes]
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hIv1 : checkArg (Ty.bool :: pushTypes sig G5) i32 (.var (pairIvIdx 0 ivIsSecond + 1)) =
      true := by
      have hEq : pairIvIdx 0 ivIsSecond + 1 = pairIvIdx ([Ty.bool] : List Ty).length ivIsSecond :=
        by
        cases ivIsSecond <;> simp [pairIvIdx]
      rw [hEq]; exact checkArg_pairIvIdx 32 .bool ivIsSecond [Ty.bool] G5
    have hBnd8 : checkArg (Ty.bool :: pushTypes sig G5) i32 (tArgShift 8 sp.bound) = true := by
      have hPre : Ty.bool :: pushTypes sig G5 =
          ([Ty.bool] ++ pushTypes sig [i64, i32, Ty.bool, i32, Ty.bool]) ++ GOuter := by
        cases ivIsSecond <;> simp [G5, sig, pairSig, pushTypes]
      have hLen8 : ([Ty.bool] ++ pushTypes sig [i64, i32, Ty.bool, i32, Ty.bool]).length = 8 := by
        cases ivIsSecond <;> simp [sig, pairSig, pushTypes]
      rw [hPre, ← hLen8]
      exact checkArg_tArgShift_pre _ GOuter sp.bound hBnd
    refine ⟨⟨by simpa [G5] using hIv1, by simpa [G5] using hBnd8⟩, ?_⟩
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hIv2 : checkArg (Ty.bool :: Ty.bool :: pushTypes sig G5) i32
        (.var (pairIvIdx 0 ivIsSecond + 2)) = true := by
      have hEq : pairIvIdx 0 ivIsSecond + 2 = pairIvIdx ([Ty.bool,
        Ty.bool] : List Ty).length ivIsSecond := by
        cases ivIsSecond <;> simp [pairIvIdx]
      rw [hEq]; exact checkArg_pairIvIdx 32 .bool ivIsSecond [Ty.bool, Ty.bool] G5
    have hAcc2 : checkArg (Ty.bool :: Ty.bool :: pushTypes sig G5) .bool
        (.var (pairAccIdx 0 ivIsSecond + 2)) = true := by
      have hEq : pairAccIdx 0 ivIsSecond + 2 = pairAccIdx ([Ty.bool,
        Ty.bool] : List Ty).length ivIsSecond := by
        cases ivIsSecond <;> simp [pairAccIdx]
      rw [hEq]; exact checkArg_pairAccIdx 32 .bool ivIsSecond [Ty.bool, Ty.bool] G5
    refine ⟨⟨rfl, checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond
      (by simpa [G5, pushTypes] using hIv2) (by simpa [G5, pushTypes] using hAcc2))⟩,
      checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond
        (by simpa [G5, pushTypes] using hIv2) (by simpa [G5, pushTypes] using hAcc2))⟩

public theorem wfCheck_mkPrefixSum4Wrapper {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {ivIsSecond : Bool}
    {initArgs : Tup (Arg K) (pairSig 64 i32 ivIsSecond)} {sp : PrefixSum4Spec} {body : TFlat rs}
    (hBody : body.wfCheck (pushTypes (pairSig 64 i32 ivIsSecond) GOuter)
      (pairSig 64 i32 ivIsSecond :: DOuter) = true)
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter i64 sp.bound = true)
    (hBase : checkArg GOuter i64 sp.baseArg = true)
    (hOff : ∀ o, sp.off? = some o → checkArg GOuter i64 o = true) :
    (mkPrefixSum4Wrapper ivIsSecond initArgs sp body).wfCheck GOuter DOuter = true := by
  dsimp only [mkPrefixSum4Wrapper]
  let sig := pairSig 64 i32 ivIsSecond
  refine wfCheck_mkDoWhileTail2 hBody hBnd ?_
  have hInitIv := checkArg_getPairIv 64 i32 ivIsSecond hInit
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hInitIv, hBnd⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [.bool] GOuter sp.bound hBnd,
    checkArg_tArgShift_pre [.bool] GOuter _ hInitIv⟩, ?_⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_var0 _ _, rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩,
    checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool, i64, .bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [.bool, i64, .bool] GOuter sp.bound hBnd, rfl⟩, ?_⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [i64, .bool, i64, .bool] GOuter sp.baseArg hBase, rfl⟩, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  let G5 : List Ty := [i64, i64, .bool, i64, .bool] ++ GOuter
  let DWb : List (List Ty) := sig :: sig :: sig :: DOuter
  refine ⟨?_, checkJumpPair rfl
    (checkArgs_shiftTupAbove_pre [i64, i64, .bool, i64, .bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hIv0 : checkArg (pushTypes sig G5) i64 (.var (pairIvIdx 0 ivIsSecond)) = true :=
    checkArg_pairIvIdx 64 i32 ivIsSecond [] G5
  have hLim0 : checkArg (pushTypes sig G5) i64 (.var 3) = true := by
    cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl
  refine ⟨⟨hIv0, hLim0⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · -- wideBody
    have hEmitCore : ∀ (GRest : List Ty),
        (let d2 := (i64 :: GRest).length
         TFlat.wfCheck (rs := rs) ((i64 :: GRest) ++ pushTypes sig G5) DWb
           (.load i32 (.var 0)
             (.let_ (op2 (.add i64) (.var 1) (.imm 4#64))
               (.load i32 (.var 0)
                 (.let_ (op2 (.add i64) (.var 3) (.imm 8#64))
                   (.load i32 (.var 0)
                     (.let_ (op2 (.add i64) (.var 5) (.imm 12#64))
                       (.load i32 (.var 0)
                         (.let_ (op2 (.add i32) (.var (d2 + 7 + pairAccIdx 0 ivIsSecond)) (.var 6))
                           (.let_ (op2 (.add i32) (.var 0) (.var 5))
                             (.let_ (op2 (.add i32) (.var 0) (.var 4))
                               (.let_ (op2 (.add i32) (.var 0) (.var 3))
                                 (.store (t := i32) (.var (d2 + 11 +
                                   pairAccIdx 0 ivIsSecond)) (.var 11)
                                   (.store (t := i32) (.var 3) (.var 9)
                                     (.store (t := i32) (.var 2) (.var 7)
                                       (.store (t := i32) (.var 1) (.var 5)
                                         (.let_ (op2 (.add i64) (.var (d2 + 11 +
                                           pairIvIdx 0 ivIsSecond)) (.imm 4#64))
                                           (.jump (ts := sig) 0
                                             (mkPairTup 64 i32 ivIsSecond (.var 0) (.var
                                               1)))))))))))))))))))) =
          true := by
      intro GRest
      let G7 : List Ty := [i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest
      let G11 : List Ty := [i32, i32, i32, i32] ++ G7
      have hAcc7 : checkArg (G7 ++ pushTypes sig G5) i32
          (.var ((i64 :: GRest).length + 7 + pairAccIdx 0 ivIsSecond)) = true := by
        have hEq : (i64 :: GRest).length + 7 + pairAccIdx 0 ivIsSecond =
            pairAccIdx G7.length ivIsSecond := by cases ivIsSecond <;> simp [G7,
              pairAccIdx] <;> omega
        rw [hEq]; exact checkArg_pairAccIdx 64 i32 ivIsSecond G7 G5
      have hAcc11 : checkArg (G11 ++ pushTypes sig G5) i32
          (.var ((i64 :: GRest).length + 11 + pairAccIdx 0 ivIsSecond)) = true := by
        have hEq : (i64 :: GRest).length + 11 + pairAccIdx 0 ivIsSecond =
            pairAccIdx G11.length ivIsSecond := by
          cases ivIsSecond <;> simp [G11, G7, pairAccIdx] <;> omega
        rw [hEq]; exact checkArg_pairAccIdx 64 i32 ivIsSecond G11 G5
      have hIv11 : checkArg (G11 ++ pushTypes sig G5) i64
          (.var ((i64 :: GRest).length + 11 + pairIvIdx 0 ivIsSecond)) = true := by
        have hEq : (i64 :: GRest).length + 11 + pairIvIdx 0 ivIsSecond =
            pairIvIdx G11.length ivIsSecond := by
          cases ivIsSecond <;> simp [G11, G7, pairIvIdx] <;> omega
        rw [hEq]; exact checkArg_pairIvIdx 64 i32 ivIsSecond G11 G5
      simp only [List.cons_append, wfCheck_load_eq, wfCheck_let_eq, wfCheck_store_eq,
        pushTypes, Bool.and_eq_true]
      refine ⟨checkArg_var0 _ _,
        ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
             exact ⟨checkArg_var_of_listGet? rfl, rfl⟩),
        ⟨checkArg_var0 _ _,
        ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
             exact ⟨checkArg_var_of_listGet? rfl, rfl⟩),
        ⟨checkArg_var0 _ _,
        ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
             exact ⟨checkArg_var_of_listGet? rfl, rfl⟩),
        ⟨checkArg_var0 _ _,
        ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
             exact ⟨by simpa [G7, List.append_assoc] using hAcc7, checkArg_var_of_listGet? rfl⟩),
        ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
             exact ⟨checkArg_var0 _ _, checkArg_var_of_listGet? rfl⟩),
        ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
             exact ⟨checkArg_var0 _ _, checkArg_var_of_listGet? rfl⟩),
        ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
             exact ⟨checkArg_var0 _ _, checkArg_var_of_listGet? rfl⟩),
        ⟨⟨by simpa [G11, G7, List.append_assoc] using hAcc11, checkArg_var_of_listGet? rfl⟩,
        ⟨⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩,
        ⟨⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩,
        ⟨⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩,
        ⟨(by dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true]
             exact ⟨by simpa [G11, G7, List.append_assoc] using hIv11, rfl⟩),
        checkJumpPair rfl (checkArgs_mkPairTup 64 i32 ivIsSecond
          (checkArg_var0 _ _) (checkArg_var_of_listGet? rfl))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    dsimp only [pushTypes]
    have hIv1 : checkArg (Ty.bool :: pushTypes sig G5) i64 (.var (pairIvIdx 0 ivIsSecond + 1)) =
      true := by
      have hEq : pairIvIdx 0 ivIsSecond + 1 = pairIvIdx ([Ty.bool] : List Ty).length ivIsSecond :=
        by
        cases ivIsSecond <;> simp [pairIvIdx]
      rw [hEq]; exact checkArg_pairIvIdx 64 i32 ivIsSecond [Ty.bool] G5
    cases hOffEq : sp.off? with
    | none =>
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨by simpa [G5] using hIv1, rfl⟩, ?_⟩
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hBasePtr : checkArg (i64 :: Ty.bool :: pushTypes sig G5) i64 (.var 4) = true := by
        cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl
      refine ⟨⟨by simpa [G5] using hBasePtr, checkArg_var0 _ _⟩, ?_⟩
      exact hEmitCore [i64, Ty.bool]
    | some off =>
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hOff8 : checkArg (Ty.bool :: pushTypes sig G5) i64 (tArgShift 8 off) = true := by
        have hPre : Ty.bool :: pushTypes sig G5 =
            ([Ty.bool] ++ pushTypes sig [i64, i64, Ty.bool, i64, Ty.bool]) ++ GOuter := by
          cases ivIsSecond <;> simp [G5, sig, pairSig, pushTypes]
        have hLen8 : ([Ty.bool] ++ pushTypes sig [i64, i64, Ty.bool, i64, Ty.bool]).length = 8 := by
          cases ivIsSecond <;> simp [sig, pairSig, pushTypes]
        rw [hPre, ← hLen8]
        exact checkArg_tArgShift_pre _ GOuter off (hOff off hOffEq)
      refine ⟨⟨by simpa [G5] using hIv1, by simpa [G5] using hOff8⟩, ?_⟩
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨checkArg_var0 _ _, rfl⟩, ?_⟩
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hBasePtr : checkArg (i64 :: i64 :: Ty.bool :: pushTypes sig G5) i64 (.var 5) = true := by
        cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl
      refine ⟨⟨by simpa [G5] using hBasePtr, checkArg_var0 _ _⟩, ?_⟩
      exact hEmitCore [i64, i64, Ty.bool]
  · -- fallToTail
    dsimp only [pushTypes]
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hIv1 : checkArg (Ty.bool :: pushTypes sig G5) i64 (.var (pairIvIdx 0 ivIsSecond + 1)) =
      true := by
      have hEq : pairIvIdx 0 ivIsSecond + 1 = pairIvIdx ([Ty.bool] : List Ty).length ivIsSecond :=
        by
        cases ivIsSecond <;> simp [pairIvIdx]
      rw [hEq]; exact checkArg_pairIvIdx 64 i32 ivIsSecond [Ty.bool] G5
    have hBnd8 : checkArg (Ty.bool :: pushTypes sig G5) i64 (tArgShift 8 sp.bound) = true := by
      have hPre : Ty.bool :: pushTypes sig G5 =
          ([Ty.bool] ++ pushTypes sig [i64, i64, Ty.bool, i64, Ty.bool]) ++ GOuter := by
        cases ivIsSecond <;> simp [G5, sig, pairSig, pushTypes]
      have hLen8 : ([Ty.bool] ++ pushTypes sig [i64, i64, Ty.bool, i64, Ty.bool]).length = 8 := by
        cases ivIsSecond <;> simp [sig, pairSig, pushTypes]
      rw [hPre, ← hLen8]
      exact checkArg_tArgShift_pre _ GOuter sp.bound hBnd
    refine ⟨⟨by simpa [G5] using hIv1, by simpa [G5] using hBnd8⟩, ?_⟩
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hIv2 : checkArg (Ty.bool :: Ty.bool :: pushTypes sig G5) i64
        (.var (pairIvIdx 0 ivIsSecond + 2)) = true := by
      have hEq : pairIvIdx 0 ivIsSecond + 2 = pairIvIdx ([Ty.bool,
        Ty.bool] : List Ty).length ivIsSecond := by
        cases ivIsSecond <;> simp [pairIvIdx]
      rw [hEq]; exact checkArg_pairIvIdx 64 i32 ivIsSecond [Ty.bool, Ty.bool] G5
    have hAcc2 : checkArg (Ty.bool :: Ty.bool :: pushTypes sig G5) i32
        (.var (pairAccIdx 0 ivIsSecond + 2)) = true := by
      have hEq : pairAccIdx 0 ivIsSecond + 2 = pairAccIdx ([Ty.bool,
        Ty.bool] : List Ty).length ivIsSecond := by
        cases ivIsSecond <;> simp [pairAccIdx]
      rw [hEq]; exact checkArg_pairAccIdx 64 i32 ivIsSecond [Ty.bool, Ty.bool] G5
    refine ⟨⟨rfl, checkJumpPair rfl (checkArgs_mkPairTup 64 i32 ivIsSecond
      (by simpa [G5, pushTypes] using hIv2) (by simpa [G5, pushTypes] using hAcc2))⟩,
      checkJumpPair rfl (checkArgs_mkPairTup 64 i32 ivIsSecond
        (by simpa [G5, pushTypes] using hIv2) (by simpa [G5, pushTypes] using hAcc2))⟩

public theorem wfCheck_mkUnrollWrapper2 {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool}
    {initArgs : Tup (Arg K) (pairSig w tAcc ivIsSecond)} {bnd : Arg K (.bits w)}
    {body : TFlat rs} {u : Nat}
    (hBody : body.wfCheck (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: DOuter) = true)
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter (.bits w) bnd = true)
    (hChain : (mkUnrollChain2 (stripJnzTrue body) (if ivIsSecond then tAcc else .bits w)
        (if ivIsSecond then .bits w else tAcc) u).wfCheck
      (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond ::
        pairSig w tAcc ivIsSecond :: DOuter) = true) :
    (mkUnrollWrapper2 w tAcc ivIsSecond isLt initArgs bnd body u).wfCheck GOuter DOuter = true := by
  dsimp only [mkUnrollWrapper2]
  let sig := pairSig w tAcc ivIsSecond
  let t0 := if ivIsSecond then tAcc else .bits w
  let t1 := if ivIsSecond then .bits w else tAcc
  have hSigEq : sig = [t0, t1] := by cases ivIsSecond <;> rfl
  refine wfCheck_mkDoWhileTail2 hBody hBnd ?_
  have hInitIv := checkArg_getPairIv w tAcc ivIsSecond hInit
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hInitIv, hBnd⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [.bool] GOuter bnd hBnd,
    checkArg_tArgShift_pre [.bool] GOuter _ hInitIv⟩, ?_⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_var0 _ _, rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩,
    checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool, .bits w, .bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [.bool, .bits w, .bool] GOuter bnd hBnd, rfl⟩, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  let G4 : List Ty := [.bits w, .bool, .bits w, .bool] ++ GOuter
  let DWb : List (List Ty) := sig :: sig :: sig :: DOuter
  refine ⟨?_, checkJumpPair rfl
    (checkArgs_shiftTupAbove_pre [.bits w, .bool, .bits w, .bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hIv0 : checkArg (pushTypes sig G4) (.bits w) (.var (pairIvIdx 0 ivIsSecond)) = true :=
    checkArg_pairIvIdx w tAcc ivIsSecond [] G4
  have hLim0 : checkArg (pushTypes sig G4) (.bits w) (.var 2) = true := by
    cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl
  refine ⟨⟨hIv0, hLim0⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · -- chain
    have hPush : pushTypes sig G4 = t1 :: t0 :: G4 := by rw [hSigEq]; rfl
    change TFlat.wfCheck (Ty.bool :: pushTypes sig G4) DWb _ = true
    rw [hPush]
    rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
    refine ⟨checkArg_var_of_listGet? rfl, ?_⟩
    rw [wfCheck_let_eq]; dsimp only [op1, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]
    refine ⟨checkArg_var_of_listGet? rfl, ?_⟩
    have hSh := wfCheck_shiftTFlat [t1, t0] [Ty.bool, t1, t0, .bits w, Ty.bool, .bits w, Ty.bool]
      GOuter DWb (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)
    have hPushOut : pushTypes sig GOuter = t1 :: t0 :: GOuter := by rw [hSigEq]; rfl
    rw [hPushOut] at hChain
    simpa [G4, pushTypes, List.append_assoc] using hSh.trans hChain
  · -- fallToTail
    change TFlat.wfCheck (Ty.bool :: pushTypes sig G4) DWb _ = true
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hIv1 : checkArg (Ty.bool :: pushTypes sig G4) (.bits w)
        (.var (pairIvIdx 0 ivIsSecond + 1)) = true := by
      have hEq : pairIvIdx 0 ivIsSecond + 1 = pairIvIdx ([Ty.bool] : List Ty).length ivIsSecond :=
        by
        cases ivIsSecond <;> simp [pairIvIdx]
      rw [hEq]; exact checkArg_pairIvIdx w tAcc ivIsSecond [Ty.bool] G4
    have hBnd7 : checkArg (Ty.bool :: pushTypes sig G4) (.bits w) (tArgShift 7 bnd) = true := by
      have hPre : Ty.bool :: pushTypes sig G4 =
          ([Ty.bool] ++ pushTypes sig [.bits w, Ty.bool, .bits w, Ty.bool]) ++ GOuter := by
        cases ivIsSecond <;> simp [G4, sig, pairSig, pushTypes]
      have hLen7 : ([Ty.bool] ++ pushTypes sig [.bits w, Ty.bool, .bits w,
        Ty.bool]).length = 7 := by
        cases ivIsSecond <;> simp [sig, pairSig, pushTypes]
      rw [hPre, ← hLen7]
      exact checkArg_tArgShift_pre _ GOuter bnd hBnd
    refine ⟨⟨hIv1, hBnd7⟩, ?_⟩
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hPush : pushTypes sig G4 = t1 :: t0 :: G4 := by rw [hSigEq]; rfl
    dsimp only [pushTypes]; rw [hPush]
    have hJ : ∀ j, j = 1 ∨ j = 2 →
        TFlat.wfCheck (rs := rs) (Ty.bool :: Ty.bool :: t1 :: t0 :: G4) DWb
          (.jump (ts := [t0, t1]) j (.var 3, .var 2, ())) = true := fun j hj => by
      rcases hj with rfl | rfl <;>
        · refine checkJumpPair (by dsimp only [DWb, listGet?]; rw [hSigEq]) ?_
          rw [checkArgs_pair_eq, Bool.and_eq_true]
          exact ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩
    exact ⟨⟨rfl, hJ 1 (Or.inl rfl)⟩, hJ 2 (Or.inr rfl)⟩

public theorem unrollScan4Single_wf {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollScan4Single unrollN flsJ0 ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf
  dsimp only [unrollScan4Single] at hu
  split at hu
  · cases hu
  · split at hu
    · next initArgs =>
      cases hm : matchScan4Body true #[] body with
      | none => rw [hm] at hu; cases hu
      | some sp =>
        rw [hm] at hu; cases hu
        have hInit : checkArgs GOuter initArgs = true := by
          rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf; exact hwf.2.2
        have ⟨hBnd, hBase, hOff, hTgt⟩ :=
          matchScan4Body_wf (ivIsSecond := true) body (sym2EnvWf_empty GOuter) hwf.1 hm
        exact wfCheck_mkScan4Wrapper hwf.1 hInit hBnd hBase hOff hTgt
    · next initArgs =>
      cases hm : matchScan4Body false #[] body with
      | none => rw [hm] at hu; cases hu
      | some sp =>
        rw [hm] at hu; cases hu
        have hInit : checkArgs GOuter initArgs = true := by
          rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf; exact hwf.2.2
        have ⟨hBnd, hBase, hOff, hTgt⟩ :=
          matchScan4Body_wf (ivIsSecond := false) body (sym2EnvWf_empty GOuter) hwf.1 hm
        exact wfCheck_mkScan4Wrapper hwf.1 hInit hBnd hBase hOff hTgt
    · cases hu

public theorem unrollPrefixSum4Single_wf {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf
  dsimp only [unrollPrefixSum4Single] at hu
  split at hu
  · cases hu
  · split at hu
    · next initArgs =>
      cases hm : matchPrefixSum4Body false #[] body with
      | none => rw [hm] at hu; cases hu
      | some sp =>
        rw [hm] at hu; cases hu
        have hInit : checkArgs GOuter initArgs = true := by
          rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf; exact hwf.2.2
        have ⟨hBnd, hBase, hOff⟩ :=
          matchPrefixSum4Body_wf (ivIsSecond := false) body (sym2EnvWf_empty GOuter) hwf.1 hm
        exact wfCheck_mkPrefixSum4Wrapper hwf.1 hInit hBnd hBase hOff
    · next initArgs =>
      cases hm : matchPrefixSum4Body true #[] body with
      | none => rw [hm] at hu; cases hu
      | some sp =>
        rw [hm] at hu; cases hu
        have hInit : checkArgs GOuter initArgs = true := by
          rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf; exact hwf.2.2
        have ⟨hBnd, hBase, hOff⟩ :=
          matchPrefixSum4Body_wf (ivIsSecond := true) body (sym2EnvWf_empty GOuter) hwf.1 hm
        exact wfCheck_mkPrefixSum4Wrapper hwf.1 hInit hBnd hBase hOff
    · cases hu

public theorem unrollCounted2Single_wf {unrollN sz loops jnz flsJ0 : Nat}
    {hasSt hasInd : Bool} {rs ts0 : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollCounted2Single unrollN sz loops jnz flsJ0 hasSt hasInd ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  dsimp only [unrollCounted2Single] at hu
  split at hu
  · cases hu
  · split at hu
    · next g hg =>
      cases hu
      cases hasSt with
      | false => exact unrollScan4Single_wf hwf hg
      | true => exact unrollPrefixSum4Single_wf hwf hg
    · split at hu
      · cases hu
      · split at hu
        · next t0 t1 t0' t1' initArgs _ =>
          split at hu
          · next hEq =>
            split at hu
            · rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf
              have hInit : checkArgs GOuter initArgs = true := by
                rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf; exact hwf.2.2
              obtain ⟨rfl, rfl⟩ := hEq
              have hDoArm : ∀ (is32 ivIsSecond : Bool) (tAcc : Ty)
                  (args : Tup (Arg K) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
                  (isLt : Bool) (bnd : Arg K (.bits (if is32 then 32 else 64))) (fb : Bound2),
                  body.wfCheck (pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)
                    GOuter)
                    (pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: DOuter) = true →
                  checkArgs GOuter args = true →
                  matchCountedBody2 is32 ivIsSecond tAcc #[] body = some fb →
                  (Bound2Wf GOuter is32 fb → checkArg GOuter (.bits (if is32 then 32 else 64)) bnd =
                    true) →
                  (mkUnrollWrapper2 (if is32 then 32 else 64) tAcc ivIsSecond isLt args bnd body
                    (min unrollN 4)).wfCheck GOuter DOuter = true := by
                intro is32 ivIsSecond tAcc args isLt bnd fb hB hI hm hFb
                have hBnd := hFb (matchCountedBody2_wf body (sym2EnvWf_empty GOuter) hB hm)
                have hArm := matchCountedBody2_checkTrueArm body hm
                have hStep0 := wfCheck_stripJnzTrue body _ _ hB
                have hStep1 := checkTrueArm2_wf_labels (D2 :=
                  pairSig (if is32 then 32 else 64) tAcc ivIsSecond ::
                  pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: DOuter) (stripJnzTrue body)
                    hArm hStep0
                have hChain := wfCheck_mkUnrollChain2 (stripJnzTrue body)
                  (if ivIsSecond then tAcc else .bits (if is32 then 32 else 64))
                  (if ivIsSecond then .bits (if is32 then 32 else 64) else tAcc)
                  GOuter (pairSig (if is32 then 32 else 64) tAcc ivIsSecond ::
                    pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: DOuter)
                  (by cases ivIsSecond <;> exact hStep1) (min unrollN 4)
                exact wfCheck_mkUnrollWrapper2 hB hI hBnd (by cases ivIsSecond <;> exact hChain)
              dsimp only [tryUnroll2Arms] at hu
              split at hu
              · next g hA0 =>
                cases hu
                split at hA0
                · split at hA0
                  · next isLt bnd hm =>
                    cases hA0; exact hDoArm true false t1' _ isLt bnd _ hwf.1 hInit hm (·.2)
                  · cases hA0
                · split at hA0
                  · next isLt bnd hm =>
                    cases hA0; exact hDoArm false false t1' _ isLt bnd _ hwf.1 hInit hm (·.2)
                  · cases hA0
                · cases hA0
              · split at hu
                · split at hu
                  · next isLt bnd hm =>
                    cases hu; exact hDoArm true true t0' _ isLt bnd _ hwf.1 hInit hm (·.2)
                  · cases hu
                · split at hu
                  · next isLt bnd hm =>
                    cases hu; exact hDoArm false true t0' _ isLt bnd _ hwf.1 hInit hm (·.2)
                  · cases hu
                · cases hu
            · cases hu
          · cases hu
        · cases hu

/-! ## Section 5: Static Call-Closure (`callsOkTF`) Preservation -/

public theorem callsOk_letBindTup {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {cont : TFlat rs} (hCont : PassFlatKit.callsOkTF allowed exits cont) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (d : Nat) →
    PassFlatKit.callsOkTF allowed exits (letBindTup args d cont)
  | [], (), _ => hCont
  | _ :: _, (_, rest), d => by
    dsimp only [letBindTup]; simp only [PassFlatKit.callsOkTF_let]
    exact callsOk_letBindTup hCont rest (d + 1)

public theorem callsOk_stripJnzTrue {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (tf : TFlat rs), PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (stripJnzTrue tf)
  | .let_ _ k, h => by
    simp only [stripJnzTrue, PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_stripJnzTrue k h
  | .jnz _ t _, h => by
    simp only [stripJnzTrue, PassFlatKit.callsOkTF_jnz] at h ⊢; exact h.1
  | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _, h | .jump _ _, h
  | .ret _, h | .exit _ _, h | .hlt, h | .group _ _, h => h

public theorem callsOk_stripJnzFalse {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (tf : TFlat rs), PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (stripJnzFalse tf)
  | .let_ _ k, h => by
    simp only [stripJnzFalse, PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_stripJnzFalse k h
  | .jnz _ _ e, h => by
    simp only [stripJnzFalse, PassFlatKit.callsOkTF_jnz] at h ⊢; exact h.2
  | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _, h | .jump _ _, h
  | .ret _, h | .exit _ _, h | .hlt, h | .group _ _, h => h

mutual
public theorem callsOk_inlineJumpTarget2 {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nextBody : TFlat rs) (t0 t1 : Ty)
    (hNext : PassFlatKit.callsOkTF allowed exits nextBody) :
    ∀ (targetL d : Nat) (tf : TFlat rs),
      PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (inlineJumpTarget2 nextBody t0 t1 targetL d tf)
  | targetL, d, .let_ (ts := ts) _ k, h => by
    simp only [inlineJumpTarget2, PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_inlineJumpTarget2 nextBody t0 t1 hNext targetL (d + ts.length) k h
  | targetL, d, .load _ _ k, h => by
    simp only [inlineJumpTarget2, PassFlatKit.callsOkTF_load] at h ⊢
    exact callsOk_inlineJumpTarget2 nextBody t0 t1 hNext targetL (d + 1) k h
  | targetL, d, .store _ _ k, h => by
    simp only [inlineJumpTarget2, PassFlatKit.callsOkTF_store] at h ⊢
    exact callsOk_inlineJumpTarget2 nextBody t0 t1 hNext targetL d k h
  | targetL, d, .call _ bs _ k, h => by
    simp only [inlineJumpTarget2, PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, callsOk_inlineJumpTarget2 nextBody t0 t1 hNext targetL (d + bs.length) k h.2⟩
  | targetL, d, .jnz _ t e, h => by
    simp only [inlineJumpTarget2, PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨callsOk_inlineJumpTarget2 nextBody t0 t1 hNext targetL d t h.1,
      callsOk_inlineJumpTarget2 nextBody t0 t1 hNext targetL d e h.2⟩
  | targetL, d, .jump j args, _ => by
    dsimp only [inlineJumpTarget2]
    split
    · split
      · exact callsOk_letBindTup
          (callsOk_shiftTFlat 2 (d + 2) _ (callsOk_shiftLabelsTFlat 0 targetL _ hNext)) _ 0
      · simp
    · simp
  | _, _, .ret _, _ => by simp [inlineJumpTarget2]
  | _, _, .exit _ _, h => h
  | _, _, .hlt, _ => by simp [inlineJumpTarget2]
  | targetL, d, .group (sig := sig) bs k, h => by
    simp only [inlineJumpTarget2, PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨callsOk_inlineJumpTarget2B nextBody t0 t1 hNext (targetL + sig.length) d bs h.1,
      callsOk_inlineJumpTarget2 nextBody t0 t1 hNext (targetL + sig.length) d k h.2⟩

public theorem callsOk_inlineJumpTarget2B {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nextBody : TFlat rs) (t0 t1 : Ty)
    (hNext : PassFlatKit.callsOkTF allowed exits nextBody) :
    ∀ {sig : List (List Ty)} (targetL d : Nat) (bs : TBlocks rs sig),
      PassFlatKit.callsOkBs allowed exits bs →
      PassFlatKit.callsOkBs allowed exits (inlineJumpTarget2B nextBody t0 t1 targetL d bs)
  | _, _, _, .nil, _ => by simp [inlineJumpTarget2B]
  | _, targetL, d, .cons (ts := ts) b bs, h => by
    simp only [inlineJumpTarget2B, PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨callsOk_inlineJumpTarget2 nextBody t0 t1 hNext targetL (d + ts.length) b h.1,
      callsOk_inlineJumpTarget2B nextBody t0 t1 hNext targetL d bs h.2⟩
end

public theorem callsOk_mkUnrollChain2 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (stepBody : TFlat rs) (t0 t1 : Ty) (hStep : PassFlatKit.callsOkTF allowed exits stepBody) :
    ∀ u : Nat, PassFlatKit.callsOkTF allowed exits (mkUnrollChain2 stepBody t0 t1 u)
  | 0 => by simp [mkUnrollChain2]
  | u + 1 =>
    callsOk_inlineJumpTarget2 _ t0 t1 (callsOk_mkUnrollChain2 stepBody t0 t1 hStep u) 0 0
      stepBody hStep

public theorem callsOk_mkDoWhileTail2 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool} {bound : Arg K (.bits w)}
    {body innerK : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hk : PassFlatKit.callsOkTF allowed exits innerK) :
    PassFlatKit.callsOkTF allowed exits (mkDoWhileTail2 w tAcc ivIsSecond isLt bound body innerK) :=
      by
  dsimp only [mkDoWhileTail2, mkDoWhileBody2]
  simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
    and_true]
  refine ⟨callsOk_stripJnzFalse body hb, ?_, hk⟩
  exact callsOk_inlineJumpTarget2 _ _ _ (by simp) 0 0 _
    (callsOk_shiftLabelsTFlat 1 1 _ (callsOk_stripJnzTrue body hb))

public theorem unrollCounted2Single_callsOk {allowed : List SigEntry} {exits : List Sym}
    {unrollN sz loops jnz flsJ0 : Nat} {hasSt hasInd : Bool} {rs ts0 : List Ty}
    {body k res : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hu : unrollCounted2Single unrollN sz loops jnz flsJ0 hasSt hasInd ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  have hScan : ∀ (ivIsSecond : Bool) initArgs sp,
      PassFlatKit.callsOkTF allowed exits
        (mkScan4Wrapper (rs := rs) ivIsSecond initArgs sp body) := by
    intro ivIsSecond initArgs sp
    dsimp only [mkScan4Wrapper]
    refine callsOk_mkDoWhileTail2 hb ?_
    cases sp.off? <;> cases sp.isLt <;> simp
  have hPref : ∀ (ivIsSecond : Bool) initArgs sp,
      PassFlatKit.callsOkTF allowed exits
        (mkPrefixSum4Wrapper (rs := rs) ivIsSecond initArgs sp body) := by
    intro ivIsSecond initArgs sp
    dsimp only [mkPrefixSum4Wrapper]
    refine callsOk_mkDoWhileTail2 hb ?_
    cases sp.off? <;> simp
  have hWrap2 : ∀ (w : Nat) (tAcc : Ty) (ivIsSecond isLt : Bool) initArgs bnd u,
      PassFlatKit.callsOkTF allowed exits
        (mkUnrollWrapper2 (rs := rs) w tAcc ivIsSecond isLt initArgs bnd body u) := by
    intro w tAcc ivIsSecond isLt initArgs bnd u
    dsimp only [mkUnrollWrapper2]
    refine callsOk_mkDoWhileTail2 hb ?_
    simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
      PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump, and_true]
    exact callsOk_shiftTFlat 2 7 _ (callsOk_mkUnrollChain2 _ _ _ (callsOk_stripJnzTrue body hb) u)
  dsimp only [unrollCounted2Single] at hu
  split at hu
  · cases hu
  · split at hu
    · next g hg =>
      cases hu
      cases hasSt with
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at hg
        dsimp only [unrollScan4Single] at hg
        split at hg
        · cases hg
        · split at hg
          · split at hg <;> (try cases hg); exact hScan true _ _
          · split at hg <;> (try cases hg); exact hScan false _ _
          · cases hg
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
        dsimp only [unrollPrefixSum4Single] at hg
        split at hg
        · cases hg
        · split at hg
          · split at hg <;> (try cases hg); exact hPref false _ _
          · split at hg <;> (try cases hg); exact hPref true _ _
          · cases hg
    · split at hu
      · cases hu
      · split at hu
        · split at hu
          · split at hu
            · dsimp only [tryUnroll2Arms] at hu
              split at hu
              · cases hu; rename_i hArm0
                split at hArm0
                · split at hArm0 <;> (try cases hArm0); exact hWrap2 _ _ _ _ _ _ _
                · split at hArm0 <;> (try cases hArm0); exact hWrap2 _ _ _ _ _ _ _
                · cases hArm0
              · split at hu
                · split at hu <;> (try cases hu); exact hWrap2 _ _ _ _ _ _ _
                · split at hu <;> (try cases hu); exact hWrap2 _ _ _ _ _ _ _
                · cases hu
            · cases hu
          · cases hu
        · cases hu

end ZeroPeelUnroll2
end LeanQbe.T
