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
for `unrollScan4Single`, `unrollPrefixSum4Single`, and `unrollCounted2Single`, together with
shared zero-bloat elimination lemmas for `Sym2` and `ZeroPeelUnroll2` matchers.
-/

set_option autoImplicit false

namespace LeanQbe.T

open TFlatShiftKit
open ZeroPeel

namespace ZeroPeelUnroll2

/-! ## Section 1: Context, `pairSig`, `letBindTup`, & `stripJnz*` WF Helpers -/
public theorem tyDecEq_self (t : Ty) : tyDecEq t t = isTrue rfl := by
  cases h : tyDecEq t t with | isTrue _ => rfl | isFalse hn => exact absurd rfl hn
public theorem listTyDecEq_self (ts : List Ty) : listTyDecEq ts ts = isTrue rfl := by
  cases h : listTyDecEq ts ts with | isTrue _ => rfl | isFalse hn => exact absurd rfl hn
public theorem checkArg_var_of_listGet? {G : List Ty} {idx : Nat} {t : Ty}
    (h : listGet? G idx = some t) : checkArg G t (.var idx) = true := by
  delta checkArg; dsimp only; rw [h]; dsimp only; rw [tyDecEq_self]
private theorem checkArgs_cons_eq {G : List Ty} {t : Ty} {ts : List Ty}
    (a : Arg K t) (as : Tup (Arg K) ts) :
    checkArgs (ts := t :: ts) G (a, as) = (checkArg G t a && checkArgs G as) := rfl
private theorem checkArgs_singleton_eq {G : List Ty} {t : Ty} (a : Arg K t) :
    checkArgs (ts := [t]) G (a, ()) = checkArg G t a := Bool.and_true _
private theorem wfCheckB_cons_nil {rs : List Ty} {G : List Ty} {D : List (List Ty)}
    {ts : List Ty} (b : TFlat rs) :
    (TBlocks.cons (ts := ts) b .nil).wfCheck G D = b.wfCheck (pushTypes ts G) D := by
  rw [wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true]
private theorem checkJumpPair {rs : List Ty} {G : List Ty} {D : List (List Ty)}
    {ts : List Ty} {j : Nat} {args : Tup (Arg K) ts}
    (hL : listGet? D j = some ts) (hA : checkArgs G args = true) :
    (TFlat.jump (rs := rs) j args).wfCheck G D = true := by
  rw [wfCheck_jump_eq, Bool.and_eq_true, hL]; dsimp only; rw [listTyDecEq_self]; exact ⟨rfl, hA⟩
public theorem checkArg_var0 (G : List Ty) (t : Ty) : checkArg (t :: G) t (.var 0) = true :=
  checkArg_var_of_listGet? rfl
public theorem checkArg_tArgShift_pre (GPre GOuter : List Ty) {t : Ty} (a : Arg K t)
    (ha : checkArg GOuter t a = true) :
    checkArg (GPre ++ GOuter) t (tArgShift GPre.length a) = true :=
  (wfCheck_tArgShift GPre GOuter a).trans ha
public theorem checkArgs_shiftTupAbove_pre (GPre GOuter : List Ty) {ts : List Ty}
    (args : Tup (Arg K) ts) (ha : checkArgs GOuter args = true) :
    checkArgs (GPre ++ GOuter) (shiftTupAbove 0 GPre.length args) = true := by
  simpa using (checkArgs_shiftTupAbove [] GPre GOuter args).trans ha
public theorem pushTypes_pairSig (w : Nat) (tAcc : Ty) (ivIsSecond : Bool) (G : List Ty) :
    pushTypes (pairSig w tAcc ivIsSecond) G =
      if ivIsSecond then .bits w :: tAcc :: G else tAcc :: .bits w :: G := by
  cases ivIsSecond <;> rfl
@[expose] public def getPairAcc (w : Nat) (tAcc : Ty) :
    (ivIsSecond : Bool) → Tup (Arg K) (pairSig w tAcc ivIsSecond) → Arg K tAcc
  | false, (_, acc, ()) => acc | true, (acc, _, ()) => acc

public theorem checkArg_getPairIv {G : List Ty} (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    {args : Tup (Arg K) (pairSig w tAcc ivIsSecond)} (h : checkArgs G args = true) :
    checkArg G (.bits w) (getPairIv w tAcc ivIsSecond args) = true := by
  cases ivIsSecond <;> (rcases args with ⟨_, _, ⟨⟩⟩; rw [checkArgs_pair_eq, Bool.and_eq_true] at h)
  · exact h.1
  · exact h.2
public theorem checkArg_getPairAcc {G : List Ty} (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    {args : Tup (Arg K) (pairSig w tAcc ivIsSecond)} (h : checkArgs G args = true) :
    checkArg G tAcc (getPairAcc w tAcc ivIsSecond args) = true := by
  cases ivIsSecond <;> (rcases args with ⟨_, _, ⟨⟩⟩; rw [checkArgs_pair_eq, Bool.and_eq_true] at h)
  · exact h.2
  · exact h.1

public theorem checkArgs_mkPairTup {G : List Ty} (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    {iv : Arg K (.bits w)} {acc : Arg K tAcc}
    (hiv : checkArg G (.bits w) iv = true) (hacc : checkArg G tAcc acc = true) :
    checkArgs G (mkPairTup w tAcc ivIsSecond iv acc) = true := by
  cases ivIsSecond <;>
    (delta mkPairTup; dsimp only; rw [checkArgs_pair_eq, Bool.and_eq_true]
     exact ⟨by assumption, by assumption⟩)

public theorem listGet?_pairIvIdx (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) :
    listGet? (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest)
      (pairIvIdx GLocal.length ivIsSecond) = some (.bits w) := by
  rw [listGet?_eq_getElem?, pushTypes_pairSig]
  cases ivIsSecond
  · change (GLocal ++ tAcc :: .bits w :: GRest)[GLocal.length + 1]? = some (.bits w)
    rw [List.getElem?_append_right (by omega),
      show GLocal.length + 1 - GLocal.length = 1 by omega]; rfl
  · change (GLocal ++ .bits w :: tAcc :: GRest)[GLocal.length]? = some (.bits w)
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

public theorem listGet?_pairAccIdx (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) :
    listGet? (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest)
      (pairAccIdx GLocal.length ivIsSecond) = some tAcc := by
  rw [listGet?_eq_getElem?, pushTypes_pairSig]
  cases ivIsSecond
  · change (GLocal ++ tAcc :: .bits w :: GRest)[GLocal.length]? = some tAcc
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · change (GLocal ++ .bits w :: tAcc :: GRest)[GLocal.length + 1]? = some tAcc
    rw [List.getElem?_append_right (by omega),
      show GLocal.length + 1 - GLocal.length = 1 by omega]; rfl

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

public theorem letBindTup_cons {rs : List Ty} {t : Ty} {ts : List Ty}
    (a : Arg K t) (as : Tup (Arg K) ts) (d : Nat) (body : TFlat rs) :
    letBindTup (ts := t :: ts) (a, as) d body =
      .let_ (op1 (.copy t) (shiftArgAbove 0 d a)) (letBindTup as (d + 1) body) := rfl

public theorem stripJnzTrue_let {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) :
    stripJnzTrue (.let_ op k) = .let_ op (stripJnzTrue k) := rfl
public theorem stripJnzTrue_jnz {rs : List Ty} (c : Arg K .bool) (t e : TFlat rs) :
    stripJnzTrue (.jnz c t e) = t := rfl
public theorem stripJnzFalse_let {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) :
    stripJnzFalse (.let_ op k) = .let_ op (stripJnzFalse k) := rfl
public theorem stripJnzFalse_jnz {rs : List Ty} (c : Arg K .bool) (t e : TFlat rs) :
    stripJnzFalse (.jnz c t e) = e := rfl

public theorem wfCheck_letBindTup {rs : List Ty} :
    ∀ {ts : List Ty} (args : Tup (Arg K) ts) (GPre G : List Ty) (D : List (List Ty))
      (body : TFlat rs), checkArgs G args = true →
      body.wfCheck (pushTypes ts (GPre ++ G)) D = true →
      (letBindTup args GPre.length body).wfCheck (GPre ++ G) D = true
  | [], (), _, _, _, _, _, hb => hb
  | t :: ts, (a, as), GPre, G, D, body, hArgs, hb => by
    rw [checkArgs_cons_eq, Bool.and_eq_true] at hArgs
    rw [letBindTup_cons, wfCheck_let_eq, Bool.and_eq_true]
    refine ⟨by delta op1; dsimp only; rw [checkArgs_singleton_eq]
               simpa using (checkArg_shiftArgAbove [] GPre G t a).trans hArgs.1, ?_⟩
    simpa [pushTypes, List.length_cons, List.cons_append] using wfCheck_letBindTup as (t :: GPre) G
      D body hArgs.2 (by simpa [pushTypes, List.cons_append] using hb)
public theorem wfCheck_stripJnzTrue {rs : List Ty} :
    ∀ (tf : TFlat rs) (G : List Ty) (D : List (List Ty)),
      tf.wfCheck G D = true → (stripJnzTrue tf).wfCheck G D = true
  | .let_ _ k, _, D, h => by
    rw [stripJnzTrue_let]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_stripJnzTrue k _ D h.2⟩
  | .jnz _ _ _, _, _, h => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h; exact h.1.2
  | .load _ _ _, _, _, h | .store _ _ _, _, _, h | .call _ _ _ _, _, _, h | .jump _ _, _, _, h
  | .ret _, _, _, h | .exit _ _, _, _, h | .hlt, _, _, h | .group _ _, _, _, h => h
public theorem wfCheck_stripJnzFalse {rs : List Ty} :
    ∀ (tf : TFlat rs) (G : List Ty) (D : List (List Ty)),
      tf.wfCheck G D = true → (stripJnzFalse tf).wfCheck G D = true
  | .let_ _ k, _, D, h => by
    rw [stripJnzFalse_let]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_stripJnzFalse k _ D h.2⟩
  | .jnz _ _ _, _, _, h => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h; exact h.2
  | .load _ _ _, _, _, h | .store _ _ _, _, _, h | .call _ _ _ _, _, _, h | .jump _ _, _, _, h
  | .ret _, _, _, h | .exit _ _, _, _, h | .hlt, _, _, h | .group _ _, _, _, h => h

/-! ## Section 2: `inlineJumpTarget2`, `mkUnrollChain2`, `mkDoWhileTail2` WF -/

public theorem inlineJumpTarget2_let {rs ts : List Ty} (nb : TFlat rs) (t0 t1 : Ty)
    (tl d : Nat) (op : Op K ts) (k : TFlat rs) :
    inlineJumpTarget2 nb t0 t1 tl d (.let_ op k) =
      .let_ op (inlineJumpTarget2 nb t0 t1 tl (d + ts.length) k) := rfl
public theorem inlineJumpTarget2_load {rs : List Ty} (nb : TFlat rs) (t0 t1 t : Ty)
    (tl d : Nat) (a : Arg K i64) (k : TFlat rs) :
    inlineJumpTarget2 nb t0 t1 tl d (.load t a k) =
      .load t a (inlineJumpTarget2 nb t0 t1 tl (d + 1) k) := rfl
public theorem inlineJumpTarget2_store {rs : List Ty} {t : Ty} (nb : TFlat rs) (t0 t1 : Ty)
    (tl d : Nat) (v : Arg K t) (a : Arg K i64) (k : TFlat rs) :
    inlineJumpTarget2 nb t0 t1 tl d (.store v a k) =
      .store v a (inlineJumpTarget2 nb t0 t1 tl d k) := rfl
private theorem inlineJumpTarget2_call {rs as : List Ty} (nb : TFlat rs) (t0 t1 : Ty)
    (tl d : Nat) (f : Sym) (bs : List Ty) (args : Tup (Arg K) as) (k : TFlat rs) :
    inlineJumpTarget2 nb t0 t1 tl d (.call f bs args k) =
      .call f bs args (inlineJumpTarget2 nb t0 t1 tl (d + bs.length) k) := rfl
private theorem inlineJumpTarget2_jnz {rs : List Ty} (nb : TFlat rs) (t0 t1 : Ty)
    (tl d : Nat) (c : Arg K .bool) (t e : TFlat rs) :
    inlineJumpTarget2 nb t0 t1 tl d (.jnz c t e) =
      .jnz c (inlineJumpTarget2 nb t0 t1 tl d t) (inlineJumpTarget2 nb t0 t1 tl d e) := rfl
public theorem inlineJumpTarget2_jump {rs ts : List Ty} (nb : TFlat rs) (t0 t1 : Ty)
    (tl d j : Nat) (args : Tup (Arg K) ts) :
    inlineJumpTarget2 nb t0 t1 tl d (.jump (ts := ts) j args) =
      if j == tl then
        if h : ts = [t0, t1] then
          letBindTup (h ▸ args) 0 (shiftTFlat 2 (d + 2) (shiftLabelsTFlat 0 tl nb))
        else .jump j args
      else .jump j args := rfl
private theorem inlineJumpTarget2_group {rs : List Ty} {sig : List (List Ty)}
    (nb : TFlat rs) (t0 t1 : Ty) (tl d : Nat) (bs : TBlocks rs sig) (k : TFlat rs) :
    inlineJumpTarget2 nb t0 t1 tl d (.group bs k) =
      .group (inlineJumpTarget2B nb t0 t1 (tl + sig.length) d bs)
        (inlineJumpTarget2 nb t0 t1 (tl + sig.length) d k) := rfl
private theorem inlineJumpTarget2B_cons {rs ts : List Ty} {sig : List (List Ty)}
    (nb : TFlat rs) (t0 t1 : Ty) (tl d : Nat) (b : TFlat rs) (bs : TBlocks rs sig) :
    inlineJumpTarget2B nb t0 t1 tl d (.cons (ts := ts) b bs) =
      .cons (inlineJumpTarget2 nb t0 t1 tl (d + ts.length) b)
        (inlineJumpTarget2B nb t0 t1 tl d bs) := rfl
public theorem mkUnrollChain2_zero {rs : List Ty} (stepBody : TFlat rs) (t0 t1 : Ty) :
    mkUnrollChain2 stepBody t0 t1 0 = .jump (ts := [t0, t1]) 0 (.var 1, .var 0, ()) := rfl
public theorem mkUnrollChain2_succ {rs : List Ty} (stepBody : TFlat rs) (t0 t1 : Ty) (u : Nat) :
    mkUnrollChain2 stepBody t0 t1 (u + 1) =
      inlineJumpTarget2 (mkUnrollChain2 stepBody t0 t1 u) t0 t1 0 0 stepBody := rfl

mutual
public theorem wfCheck_inlineJumpTarget2 {rs : List Ty} (nb : TFlat rs) (t0 t1 : Ty)
    (GOuter : List Ty) (DOuter : List (List Ty))
    (hNext : nb.wfCheck (t1 :: t0 :: GOuter) ([t0, t1] :: DOuter) = true) :
    ∀ (tf : TFlat rs) (GLocal : List Ty) (DLocal : List (List Ty)),
      tf.wfCheck (GLocal ++ t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true →
      (inlineJumpTarget2 nb t0 t1 DLocal.length GLocal.length tf).wfCheck
        (GLocal ++ t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true
  | .let_ (ts := ts) _ k, GLocal, DLocal, h => by
    rw [inlineJumpTarget2_let]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢; refine ⟨h.1, ?_⟩
    have hk := h.2; rw [pushTypes_append] at hk
    have hRec := wfCheck_inlineJumpTarget2 nb t0 t1 GOuter DOuter hNext k (pushTypes ts GLocal)
      DLocal hk
    rw [pushTypes_length] at hRec; simpa [pushTypes_append, Nat.add_comm] using hRec
  | .load t _ k, GLocal, DLocal, h => by
    rw [inlineJumpTarget2_load]; rw [wfCheck_load_eq, Bool.and_eq_true] at h ⊢; refine ⟨h.1, ?_⟩
    simpa [List.length_cons] using
      wfCheck_inlineJumpTarget2 nb t0 t1 GOuter DOuter hNext k (t :: GLocal) DLocal h.2
  | .store _ _ k, GLocal, DLocal, h => by
    rw [inlineJumpTarget2_store]; rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_inlineJumpTarget2 nb t0 t1 GOuter DOuter hNext k GLocal DLocal h.2⟩
  | .call _ bs _ k, GLocal, DLocal, h => by
    rw [inlineJumpTarget2_call]; rw [wfCheck_call_eq, Bool.and_eq_true] at h ⊢; refine ⟨h.1, ?_⟩
    have hk := h.2; rw [pushTypes_append] at hk
    have hRec := wfCheck_inlineJumpTarget2 nb t0 t1 GOuter DOuter hNext k (pushTypes bs GLocal)
      DLocal hk
    rw [pushTypes_length] at hRec; simpa [pushTypes_append, Nat.add_comm] using hRec
  | .jnz _ t e, GLocal, DLocal, h => by
    rw [inlineJumpTarget2_jnz]; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, wfCheck_inlineJumpTarget2 nb t0 t1 GOuter DOuter hNext t GLocal DLocal h.1.2⟩,
      wfCheck_inlineJumpTarget2 nb t0 t1 GOuter DOuter hNext e GLocal DLocal h.2⟩
  | .jump (ts := ts) j args, GLocal, DLocal, h => by
    rw [wfCheck_jump_eq, Bool.and_eq_true] at h; rw [inlineJumpTarget2_jump]
    if hj : j = DLocal.length then
      subst hj; simp only [beq_self_eq_true, ↓reduceIte]
      have hGet : listGet? (DLocal ++ [t0, t1] :: DOuter) DLocal.length = some [t0, t1] := by
        rw [listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hEqTs : ts = [t0, t1] := by
        have h1 := h.1; rw [hGet] at h1; dsimp only at h1
        cases hdec : listTyDecEq [t0, t1] ts with
        | isTrue he => exact he.symm | isFalse _ => rw [hdec] at h1; cases h1
      subst hEqTs; simp only [↓reduceDIte]
      have hShL : (shiftLabelsTFlat 0 DLocal.length nb).wfCheck
          (t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true := by
        simpa using (wfCheck_shiftLabelsTFlat (t1 :: t0 :: GOuter) [] DLocal
          ([t0, t1] :: DOuter) nb).trans hNext
      have hShV : (shiftTFlat 2 (GLocal.length + 2) (shiftLabelsTFlat 0 DLocal.length nb)).wfCheck
          (pushTypes [t0, t1] (GLocal ++ t1 :: t0 :: GOuter))
          (DLocal ++ [t0, t1] :: DOuter) = true := by
        have h2 := wfCheck_shiftTFlat [t1, t0] (GLocal ++ [t1, t0]) GOuter
          (DLocal ++ [t0, t1] :: DOuter) (shiftLabelsTFlat 0 DLocal.length nb)
        simpa [pushTypes, List.length_append, List.append_assoc] using h2.trans hShL
      exact wfCheck_letBindTup args [] (GLocal ++ t1 :: t0 :: GOuter)
        (DLocal ++ [t0, t1] :: DOuter) _ h.2 hShV
    else
      rw [ite_eq_right (by simp [beq_false_of_ne hj]), wfCheck_jump_eq, Bool.and_eq_true]; exact h
  | .ret _, _, _, h | .exit _ _, _, _, h => h
  | .hlt, _, _, _ => rfl
  | .group (sig := sig) bs k, GLocal, DLocal, h => by
    rw [wfCheck_group_eq, Bool.and_eq_true] at h
    rw [inlineJumpTarget2_group, wfCheck_group_eq, Bool.and_eq_true]
    have hPush : pushTypes sig (DLocal ++ [t0, t1] :: DOuter) =
        (pushTypes sig DLocal) ++ [t0, t1] :: DOuter := pushTypes_append sig DLocal _
    have hLen : (pushTypes sig DLocal).length = DLocal.length + sig.length := by
      rw [pushTypes_length, Nat.add_comm]
    rw [hPush] at h ⊢; rw [← hLen]
    exact ⟨wfCheck_inlineJumpTarget2B nb t0 t1 GOuter DOuter hNext bs GLocal _ h.1,
      wfCheck_inlineJumpTarget2 nb t0 t1 GOuter DOuter hNext k GLocal _ h.2⟩

public theorem wfCheck_inlineJumpTarget2B {rs : List Ty} (nb : TFlat rs) (t0 t1 : Ty)
    (GOuter : List Ty) (DOuter : List (List Ty))
    (hNext : nb.wfCheck (t1 :: t0 :: GOuter) ([t0, t1] :: DOuter) = true) :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (GLocal : List Ty) (DLocal : List (List Ty)),
      bs.wfCheck (GLocal ++ t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true →
      (inlineJumpTarget2B nb t0 t1 DLocal.length GLocal.length bs).wfCheck
        (GLocal ++ t1 :: t0 :: GOuter) (DLocal ++ [t0, t1] :: DOuter) = true
  | _, .nil, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, GLocal, DLocal, h => by
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at h
    rw [inlineJumpTarget2B_cons, wfCheckB_cons_eq, Bool.and_eq_true]
    refine ⟨?_, wfCheck_inlineJumpTarget2B nb t0 t1 GOuter DOuter hNext bs GLocal DLocal h.2⟩
    have hb := h.1; rw [pushTypes_append] at hb
    have hRec := wfCheck_inlineJumpTarget2 nb t0 t1 GOuter DOuter hNext
      b (pushTypes ts GLocal) DLocal hb
    rw [pushTypes_length] at hRec; simpa [pushTypes_append, Nat.add_comm] using hRec
end

public theorem wfCheck_mkUnrollChain2 {rs : List Ty} (stepBody : TFlat rs) (t0 t1 : Ty)
    (GOuter : List Ty) (DOuter : List (List Ty))
    (hStep : stepBody.wfCheck (t1 :: t0 :: GOuter) ([t0, t1] :: DOuter) = true) :
    ∀ u : Nat, (mkUnrollChain2 stepBody t0 t1 u).wfCheck
      (t1 :: t0 :: GOuter) ([t0, t1] :: DOuter) = true
  | 0 => by
    rw [mkUnrollChain2_zero]; refine checkJumpPair rfl ?_
    rw [checkArgs_pair_eq, Bool.and_eq_true]
    exact ⟨checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩
  | u + 1 => by
    rw [mkUnrollChain2_succ]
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
  delta mkDoWhileBody2; dsimp only
  let t0 := if ivIsSecond then tAcc else .bits w
  let t1 := if ivIsSecond then .bits w else tAcc
  have hSig : pairSig w tAcc ivIsSecond = [t0, t1] := by cases ivIsSecond <;> rfl
  have hPush : pushTypes (pairSig w tAcc ivIsSecond) GOuter = t1 :: t0 :: GOuter := by
    rw [hSig]; rfl
  rw [hPush, hSig] at hBody ⊢
  have hStep1 : (shiftLabelsTFlat 1 1 (stripJnzTrue body)).wfCheck
      (t1 :: t0 :: GOuter) ([t0, t1] :: [t0, t1] :: DOuter) = true := by
    simpa using (wfCheck_shiftLabelsTFlat (t1 :: t0 :: GOuter) [[t0, t1]] [[t0, t1]] DOuter
      (stripJnzTrue body)).trans (wfCheck_stripJnzTrue body _ _ hBody)
  refine wfCheck_inlineJumpTarget2 _ t0 t1 GOuter ([t0, t1] :: DOuter) ?_ _ [] [] hStep1
  rw [wfCheck_let_eq]; delta op2; dsimp only
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hIv : checkArg (t1 :: t0 :: GOuter) (.bits w) (.var (pairIvIdx 0 ivIsSecond)) = true := by
    simpa [hPush] using checkArg_pairIvIdx w tAcc ivIsSecond [] GOuter
  refine ⟨⟨hIv, checkArg_tArgShift_pre [t1, t0] GOuter bound hBndWf⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hPair : checkArgs (ts := [t0, t1]) (.bool :: t1 :: t0 :: GOuter) (.var 2, .var 1, ()) =
      true := by
    rw [checkArgs_pair_eq, Bool.and_eq_true]
    exact ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩
  exact ⟨⟨rfl, checkJumpPair rfl hPair⟩, checkJumpPair rfl hPair⟩

public theorem wfCheck_mkDoWhileTail2 {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool}
    {bound : Arg K (.bits w)} {body innerK : TFlat rs}
    (hBody : body.wfCheck (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: DOuter) = true)
    (hBndWf : checkArg GOuter (.bits w) bound = true)
    (hInner : innerK.wfCheck GOuter
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond :: DOuter) = true) :
    (mkDoWhileTail2 w tAcc ivIsSecond isLt bound body innerK).wfCheck GOuter DOuter = true := by
  delta mkDoWhileTail2; dsimp only
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  refine ⟨wfCheck_stripJnzFalse body _ _ hBody, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  exact ⟨wfCheck_mkDoWhileBody2 hBody hBndWf, hInner⟩

/-! ## Section 3: `Sym2` Well-Scopedness & Matcher Elimination / WF Lemmas -/

@[expose] public def Sym2OuterOk (GOuter : List Ty) : Sym2 → Prop
  | .outer64 idx0 => checkArg GOuter i64 (.var idx0) = true
  | .outer32 idx0 => checkArg GOuter i32 (.var idx0) = true
  | .add64 a b | .add32 a b => Sym2OuterOk GOuter a ∧ Sym2OuterOk GOuter b
  | .shlConst64 a _ => Sym2OuterOk GOuter a
  | .cmpU32 _ bnd => checkArg GOuter i32 bnd = true
  | .cmpU64 _ bnd => checkArg GOuter i64 bnd = true
  | .loadedU32 b _ o? | .accAddLoadedU32 b _ o? =>
    checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true)
  | .eqLoadedU32 b _ o? tgt | .accOrEqU32 b _ o? tgt =>
    checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true) ∧
      checkArg GOuter i32 tgt = true
  | .iv | .acc | .ivZext64 | .const64 _ | .const32 _ | .other => True

@[expose] public def Sym2EnvWf (GOuter GLocal : List Ty) (env : Array Sym2) : Prop :=
  env.size = GLocal.length ∧ ∀ k (hk : k < env.size), Sym2OuterOk GOuter env[k]

public theorem sym2EnvWf_empty (GOuter : List Ty) : Sym2EnvWf GOuter [] #[] :=
  ⟨rfl, fun _ hk => by simp at hk⟩
public theorem sym2EnvWf_push {GOuter GLocal : List Ty} {env : Array Sym2} {t : Ty} {s : Sym2}
    (h : Sym2EnvWf GOuter GLocal env) (hs : Sym2OuterOk GOuter s) :
    Sym2EnvWf GOuter (t :: GLocal) (env.push s) := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  rw [Array.size_push] at hk
  if hlt : k < env.size then rw [Array.getElem_push_lt hlt]; exact h.2 k hlt
  else have heq : k = env.size := by omega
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

public theorem sym2ToOuter64_elim {s : Sym2} {a : Arg K i64} (hm : sym2ToOuter64 s = some a) :
    (∃ idx0, s = .outer64 idx0 ∧ a = .var idx0) ∨ (∃ v, s = .const64 v ∧ a = .imm v) := by
  delta sym2ToOuter64 at hm; cases s <;> cases hm; · exact Or.inl ⟨_, rfl, rfl⟩
  · exact Or.inr ⟨_, rfl, rfl⟩
public theorem sym2ToOuter32_elim {s : Sym2} {a : Arg K i32} (hm : sym2ToOuter32 s = some a) :
    (∃ idx0, s = .outer32 idx0 ∧ a = .var idx0) ∨ (∃ v, s = .const32 v ∧ a = .imm v) := by
  delta sym2ToOuter32 at hm; cases s <;> cases hm; · exact Or.inl ⟨_, rfl, rfl⟩
  · exact Or.inr ⟨_, rfl, rfl⟩

private theorem no_some {α : Type} {v : α} (h : (none : Option α) = some v) {P : Prop} : P := by
  cases h
private theorem inj_some {α : Type} {x y : α} (h : some x = some y) {P : α → Prop} (hp : P x) :
    P y := Option.some.inj h ▸ hp

public theorem sym2ToBaseDisp_elim {s : Sym2} {b : Arg K i64} {disp : BitVec 64}
    (hm : sym2ToBaseDisp s = some (b, disp)) :
    (∃ idx0, s = .outer64 idx0 ∧ b = .var idx0 ∧ disp = 0#64) ∨
    (∃ v, s = .const64 v ∧ b = .imm v ∧ disp = 0#64) ∨
    (∃ idx0 c, s = .add64 (.outer64 idx0) (.const64 c) ∧ b = .var idx0 ∧ disp = c) ∨
    (∃ c idx0, s = .add64 (.const64 c) (.outer64 idx0) ∧ b = .var idx0 ∧ disp = c) := by
  cases s with
  | outer64 idx0 => cases hm; exact Or.inl ⟨idx0, rfl, rfl, rfl⟩
  | const64 v => cases hm; exact Or.inr (Or.inl ⟨v, rfl, rfl, rfl⟩)
  | add64 x y =>
    cases x with
    | outer64 idx0 =>
      cases y with
      | const64 c => cases hm; exact Or.inr (Or.inr (Or.inl ⟨idx0, disp, rfl, rfl, rfl⟩))
      | _ => exact no_some hm
    | const64 c =>
      cases y with
      | outer64 idx0 => cases hm; exact Or.inr (Or.inr (Or.inr ⟨disp, idx0, rfl, rfl, rfl⟩))
      | _ => exact no_some hm
    | _ => exact no_some hm
  | _ => exact no_some hm

public theorem matchIdxOff_elim {is32 : Bool} {s : Sym2} {o? : Option (Arg K i64)}
    (hm : matchIdxOff is32 s = some o?) :
    (is32 = true ∧ s = .ivZext64 ∧ o? = none) ∨
    (is32 = false ∧ s = .iv ∧ o? = none) ∨
    (∃ x o, is32 = true ∧ (s = .add64 .ivZext64 x ∨ s = .add64 x .ivZext64) ∧
      sym2ToOuter64 x = some o ∧ o? = some o) ∨
    (∃ x o, is32 = false ∧ (s = .add64 .iv x ∨ s = .add64 x .iv) ∧
      sym2ToOuter64 x = some o ∧ o? = some o) := by
  cases s with
  | ivZext64 => cases is32; · exact no_some hm
                · cases hm; exact Or.inl ⟨rfl, rfl, rfl⟩
  | iv => cases is32; · cases hm; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · exact no_some hm
  | add64 a b =>
    cases is32 with
    | true =>
      cases a with
      | ivZext64 =>
        change Option.map some (sym2ToOuter64 b) = some o? at hm
        rw [Option.map_eq_some_iff] at hm
        obtain ⟨o, ho, rfl⟩ := hm; exact Or.inr (Or.inr (Or.inl ⟨b, o, rfl, Or.inl rfl, ho, rfl⟩))
      | outer64 idx0 =>
        cases b with
        | ivZext64 =>
          cases hm
          exact Or.inr (Or.inr (Or.inl ⟨.outer64 idx0, .var idx0, rfl, Or.inr rfl, rfl, rfl⟩))
        | _ => exact no_some hm
      | const64 c =>
        cases b with
        | ivZext64 =>
          cases hm; exact Or.inr (Or.inr (Or.inl ⟨.const64 c, .imm c, rfl, Or.inr rfl, rfl, rfl⟩))
        | _ => exact no_some hm
      | _ => exfalso; cases b <;> exact no_some hm
    | false =>
      cases a with
      | iv =>
        cases b with
        | outer64 idx0 =>
          cases hm
          exact Or.inr (Or.inr (Or.inr ⟨.outer64 idx0, .var idx0, rfl, Or.inl rfl, rfl, rfl⟩))
        | const64 c =>
          cases hm; exact Or.inr (Or.inr (Or.inr ⟨.const64 c, .imm c, rfl, Or.inl rfl, rfl, rfl⟩))
        | _ => exact no_some hm
      | outer64 idx0 =>
        cases b with
        | iv =>
          cases hm
          exact Or.inr (Or.inr (Or.inr ⟨.outer64 idx0, .var idx0, rfl, Or.inr rfl, rfl, rfl⟩))
        | _ => exact no_some hm
      | const64 c =>
        cases b with
        | iv =>
          cases hm; exact Or.inr (Or.inr (Or.inr ⟨.const64 c, .imm c, rfl, Or.inr rfl, rfl, rfl⟩))
        | _ => exact no_some hm
      | _ => exfalso; cases b <;> exact no_some hm
  | _ => exact no_some hm

private theorem matchAddrU32_pair_elim {is32 : Bool} {p idx : Sym2}
    {b : Arg K i64} {disp : BitVec 64} {o? : Option (Arg K i64)}
    (hc : matchAddrU32.match_1
      (fun _ _ => Option (Arg K i64 × BitVec 64 × Option (Arg K i64)))
      (sym2ToBaseDisp p) idx
      (fun b' d' inner => (matchIdxOff is32 inner).map fun of? => (b', d', of?))
      (fun _ _ => none) = some (b, disp, o?)) :
    ∃ inner, idx = .shlConst64 inner 2 ∧
      sym2ToBaseDisp p = some (b, disp) ∧ matchIdxOff is32 inner = some o? := by
  delta matchAddrU32.match_1 matchAddrU32._sparseCasesOn_1
    ZeroPeelAffine.matchAddrU32._sparseCasesOn_1 at hc
  cases hbd : sym2ToBaseDisp p with
  | none => rw [hbd] at hc; cases hc
  | some bd =>
    rcases bd with ⟨b', d'⟩; rw [hbd] at hc
    cases idx with
    | shlConst64 inner sh =>
      rcases sh with _ | _ | _ | _
      · cases hc
      · cases hc
      · dsimp only at hc; rw [dite_eq_left rfl, Option.map_eq_some_iff] at hc
        obtain ⟨of', hof, hEq⟩ := hc; cases hEq; exact ⟨inner, rfl, rfl, hof⟩
      · cases hc
    | _ => cases hc

public theorem matchAddrU32_elim {is32 : Bool} {s : Sym2}
    {b : Arg K i64} {disp : BitVec 64} {o? : Option (Arg K i64)}
    (hm : matchAddrU32 is32 s = some (b, disp, o?)) :
    ∃ p inner, (s = .add64 p (.shlConst64 inner 2) ∨ s = .add64 (.shlConst64 inner 2) p) ∧
      sym2ToBaseDisp p = some (b, disp) ∧
      matchIdxOff is32 inner = some o? := by
  delta matchAddrU32 matchAddrU32.match_6 matchAddrU32._sparseCasesOn_6 matchAddrU32.match_4 at hm
  cases s with
  | add64 x y =>
    have h1 : (matchAddrU32.match_1
        (fun _ _ => Option (Arg K i64 × BitVec 64 × Option (Arg K i64)))
        (sym2ToBaseDisp x) y
        (fun b' d' inner => (matchIdxOff is32 inner).map fun of? => (b', d', of?))
        (fun _ _ => none) = none) ∨
      (∃ inner, y = .shlConst64 inner 2 ∧
        sym2ToBaseDisp x = some (b, disp) ∧ matchIdxOff is32 inner = some o?) := by
      cases hTry : matchAddrU32.match_1
          (fun _ _ => Option (Arg K i64 × BitVec 64 × Option (Arg K i64)))
          (sym2ToBaseDisp x) y
          (fun b' d' inner => (matchIdxOff is32 inner).map fun of? => (b', d', of?))
          (fun _ _ => none) with
      | none => exact Or.inl rfl
      | some r =>
        dsimp only at hm; rw [hTry] at hm; cases hm
        exact Or.inr (matchAddrU32_pair_elim hTry)
    rcases h1 with hNone | ⟨inner, rfl, hbd, hof⟩
    · dsimp only at hm; rw [hNone] at hm
      obtain ⟨in', rfl, hbd, hof⟩ := matchAddrU32_pair_elim hm
      exact ⟨y, in', Or.inr rfl, hbd, hof⟩
    · exact ⟨x, inner, Or.inl rfl, hbd, hof⟩
  | _ => cases hm

public theorem matchInc1Sym2_elim {is32 : Bool} {s : Sym2}
    (hm : matchInc1Sym2 is32 s = true) :
    (is32 = true ∧ (s = .add32 .iv (.const32 1#32) ∨ s = .add32 (.const32 1#32) .iv)) ∨
    (is32 = false ∧ (s = .add64 .iv (.const64 1#64) ∨ s = .add64 (.const64 1#64) .iv)) := by
  cases s with
  | add32 a b =>
    cases a with
    | iv =>
      cases b with
      | const32 bv =>
        rcases bv with ⟨⟨_ | _ | _, _⟩⟩; · cases hm
        · exact Or.inl ⟨hm, Or.inl rfl⟩
        · cases hm
      | _ => cases hm
    | const32 bv =>
      rcases bv with ⟨⟨_ | _ | _, _⟩⟩; · cases hm
      · cases b with | iv => exact Or.inl ⟨hm, Or.inr rfl⟩ | _ => cases hm
      · cases hm
    | _ => cases hm
  | add64 a b =>
    cases a with
    | iv =>
      cases b with
      | const64 bv =>
        rcases bv with ⟨⟨_ | _ | _, _⟩⟩; · cases hm
        · cases is32 with | true => cases hm | false => exact Or.inr ⟨rfl, Or.inl rfl⟩
        · cases hm
      | _ => cases hm
    | const64 bv =>
      rcases bv with ⟨⟨_ | _ | _, _⟩⟩; · cases hm
      · cases b with
        | iv => cases is32 with | true => cases hm | false => exact Or.inr ⟨rfl, Or.inr rfl⟩
        | _ => cases hm
      · cases hm
    | _ => cases hm
  | _ => cases hm

public theorem sym2ToOuter64_wf {GOuter : List Ty} {s : Sym2} {a : Arg K i64}
    (hs : Sym2OuterOk GOuter s) (hm : sym2ToOuter64 s = some a) :
    checkArg GOuter i64 a = true := by
  rcases sym2ToOuter64_elim hm with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩; · exact hs
  · rfl
public theorem sym2ToOuter32_wf {GOuter : List Ty} {s : Sym2} {a : Arg K i32}
    (hs : Sym2OuterOk GOuter s) (hm : sym2ToOuter32 s = some a) :
    checkArg GOuter i32 a = true := by
  rcases sym2ToOuter32_elim hm with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩; · exact hs
  · rfl
public theorem sym2ToBaseDisp_wf {GOuter : List Ty} {s : Sym2} {b : Arg K i64} {disp : BitVec 64}
    (hs : Sym2OuterOk GOuter s) (hm : sym2ToBaseDisp s = some (b, disp)) :
    checkArg GOuter i64 b = true := by
  rcases sym2ToBaseDisp_elim hm with
    ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩
  · exact hs
  · rfl
  · exact hs.1
  · exact hs.2

public theorem matchIdxOff_wf {GOuter : List Ty} {is32 : Bool} {s : Sym2}
    {o? : Option (Arg K i64)} (hs : Sym2OuterOk GOuter s) (hm : matchIdxOff is32 s = some o?) :
    ∀ o, o? = some o → checkArg GOuter i64 o = true := by
  intro o ho; subst ho
  rcases matchIdxOff_elim hm with
    ⟨_, _, hN⟩ | ⟨_, _, hN⟩ | ⟨_, _, _, hEq, ho, hS⟩ | ⟨_, _, _, hEq, ho, hS⟩
  · cases hN
  · cases hN
  · cases hS; rcases hEq with rfl | rfl
    · exact sym2ToOuter64_wf hs.2 ho
    · exact sym2ToOuter64_wf hs.1 ho
  · cases hS; rcases hEq with rfl | rfl
    · exact sym2ToOuter64_wf hs.2 ho
    · exact sym2ToOuter64_wf hs.1 ho

public theorem matchAddrU32_wf {GOuter : List Ty} {is32 : Bool} {s : Sym2}
    {b : Arg K i64} {disp : BitVec 64} {o? : Option (Arg K i64)}
    (hs : Sym2OuterOk GOuter s) (hm : matchAddrU32 is32 s = some (b, disp, o?)) :
    checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true) := by
  obtain ⟨p, inner, hEq, hbd, hof⟩ := matchAddrU32_elim hm
  rcases hEq with rfl | rfl
  · exact ⟨sym2ToBaseDisp_wf hs.1 hbd, matchIdxOff_wf (s := inner) hs.2 hof⟩
  · exact ⟨sym2ToBaseDisp_wf hs.2 hbd, matchIdxOff_wf (s := inner) hs.1 hof⟩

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
        else if t == i32 then .outer32 (idx - (d + 2)) else .other
      else .other := by
  delta argToSym2 ZeroPeelAffine.argToSymAff.match_1 ZeroPeelAffine.argToSymAff._sparseCasesOn_1
  cases t with
  | bits n =>
    dsimp only
    if h64 : n = 64 then subst h64; rfl
    else rw [dite_eq_right h64]; if h32 : n = 32 then subst h32; rfl else rw [dite_eq_right h32]
  | _ => rfl

public theorem argToSym2_imm_bits_ne (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {w : Nat} (h64 : w ≠ 64) (h32 : w ≠ 32) (v : BitVec w) :
    argToSym2 is32 ivIsSecond tAcc env (t := .bits w) (.imm v) = .other := by
  delta argToSym2 ZeroPeelAffine.argToSymAff.match_1 ZeroPeelAffine.argToSymAff._sparseCasesOn_1
  dsimp only; rw [dite_eq_right h64, dite_eq_right h32]

public theorem argToSym2_wf {GOuter GLocal : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {env : Array Sym2} (hEnv : Sym2EnvWf GOuter GLocal env) {t : Ty} {a : Arg K t}
    (ha : checkArg (GLocal ++ pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter)
      t a = true) :
    Sym2OuterOk GOuter (argToSym2 is32 ivIsSecond tAcc env a) := by
  cases a with
  | imm v =>
    cases t with
    | bits w =>
      if h64 : w = 64 then subst h64; trivial
      else if h32 : w = 32 then subst h32; trivial
      else rw [argToSym2_imm_bits_ne is32 ivIsSecond tAcc env h64 h32 v]; trivial
    | _ => trivial
  | var idx =>
    dsimp only [K] at idx; rw [argToSym2_var]; dsimp only
    if h1 : idx < env.size then
      rw [ite_eq_left h1]
      have hlt : env.size - 1 - idx < env.size := by omega
      rw [getElem!_pos env (env.size - 1 - idx) hlt]; exact hEnv.2 _ hlt
    else
      rw [ite_eq_right h1]
      if h2 : idx = pairIvIdx env.size ivIsSecond then
        simp only [h2, beq_self_eq_true, ↓reduceIte]
        cases ((is32 && t == i32) || (!is32 && t == i64)) <;> trivial
      else
        rw [ite_eq_right (by simp [beq_false_of_ne h2])]
        if h3 : idx = pairAccIdx env.size ivIsSecond then
          simp only [h3, beq_self_eq_true, ↓reduceIte]; cases (t == tAcc) <;> trivial
        else
          rw [ite_eq_right (by simp [beq_false_of_ne h3])]
          if h4 : env.size + 2 ≤ idx then
            rw [ite_eq_left h4]
            have hGet : listGet? GOuter (idx - (env.size + 2)) = some t := by
              delta checkArg at ha; dsimp only at ha; rw [listGet?_eq_getElem?] at ha ⊢
              have hApp : GLocal ++ pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)
                  GOuter = (GLocal ++ pushTypes
                    (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) []) ++ GOuter := by
                cases ivIsSecond <;> simp [pairSig, pushTypes, List.append_assoc]
              have hPreL : (GLocal ++ pushTypes
                  (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) []).length =
                  env.size + 2 := by cases ivIsSecond <;> simp [pairSig, pushTypes, hEnv.1]
              rw [hApp, List.getElem?_append_right (by omega), hPreL] at ha
              cases hO : GOuter[idx - (env.size + 2)]? <;> rw [hO] at ha
              case none => cases ha
              case some t' =>
                dsimp only at ha; cases hd : tyDecEq t' t <;> rw [hd] at ha
                case isTrue he => exact he ▸ rfl
                case isFalse => cases ha
            if ht64 : t = i64 then
              subst ht64; simp only [beq_self_eq_true, ↓reduceIte]
              exact checkArg_var_of_listGet? hGet
            else
              rw [ite_eq_right (by simp [beq_false_of_ne ht64])]
              if ht32 : t = i32 then
                subst ht32; simp only [beq_self_eq_true, ↓reduceIte]
                exact checkArg_var_of_listGet? hGet
              else rw [ite_eq_right (by simp [beq_false_of_ne ht32])]; trivial
          else rw [ite_eq_right h4]; trivial
public theorem evalSym2Op1_copy_eq {is32 ivIsSecond : Bool} {tAcc t : Ty} (env : Array Sym2)
    (a : Arg K t) (ht : t = i64 ∨ t = i32 ∨ t = .bool) :
    evalSym2Op1 is32 ivIsSecond tAcc env ⟨.copy t, (a, ())⟩ =
      some (argToSym2 is32 ivIsSecond tAcc env a) := by rcases ht with rfl | rfl | rfl <;> rfl
public theorem evalSym2Op1_add64_eq (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    (a b : Arg K i64) :
    evalSym2Op1 is32 ivIsSecond tAcc env ⟨.add i64, (a, b, ())⟩ =
      some (.add64 (argToSym2 is32 ivIsSecond tAcc env a)
        (argToSym2 is32 ivIsSecond tAcc env b)) := rfl
public theorem evalSym2Op1_add32_noLoaded (is32 ivIsSecond : Bool) (tAcc : Ty)
    (env : Array Sym2) (a b : Arg K i32)
    (hA : ∀ bd dp of?, argToSym2 is32 ivIsSecond tAcc env a ≠ .loadedU32 bd dp of?)
    (hB : ∀ bd dp of?, argToSym2 is32 ivIsSecond tAcc env b ≠ .loadedU32 bd dp of?) :
    evalSym2Op1 is32 ivIsSecond tAcc env ⟨.add i32, (a, b, ())⟩ =
      some (.add32 (argToSym2 is32 ivIsSecond tAcc env a)
        (argToSym2 is32 ivIsSecond tAcc env b)) := by
  delta evalSym2Op1
  simp only [show (i32 : Ty) ≠ i64 from by decide, ↓reduceDIte]
  cases ha : argToSym2 is32 ivIsSecond tAcc env a with
  | acc =>
    cases hb : argToSym2 is32 ivIsSecond tAcc env b with
    | loadedU32 bd dp of? => exact absurd hb (hB bd dp of?)
    | _ => rfl
  | loadedU32 bd dp of? => exact absurd ha (hA bd dp of?)
  | _ => rfl

public theorem evalSym2Op1_elim {is32 ivIsSecond : Bool} {tAcc : Ty} {env : Array Sym2}
    {P : ∀ {ts : List Ty}, Op K ts → Sym2 → Prop}
    (hOther : ∀ {ts : List Ty} (op : Op K ts), P op .other)
    (hCopy : ∀ {t : Ty} (a : Arg K t), (t = i64 ∨ t = i32 ∨ t = .bool) →
      P ⟨.copy t, (a, ())⟩ (argToSym2 is32 ivIsSecond tAcc env a))
    (hZext : ∀ (a : Arg K i32), is32 = true → argToSym2 is32 ivIsSecond tAcc env a = .iv →
      P ⟨.zext 32 64, (a, ())⟩ .ivZext64)
    (hAdd64 : ∀ (a b : Arg K i64), P ⟨.add i64, (a, b, ())⟩
      (.add64 (argToSym2 is32 ivIsSecond tAcc env a) (argToSym2 is32 ivIsSecond tAcc env b)))
    (hAdd32Acc : ∀ (a b : Arg K i32) bd dp of?,
      ((argToSym2 is32 ivIsSecond tAcc env a = .acc ∧
          argToSym2 is32 ivIsSecond tAcc env b = .loadedU32 bd dp of?) ∨
        (argToSym2 is32 ivIsSecond tAcc env a = .loadedU32 bd dp of? ∧
          argToSym2 is32 ivIsSecond tAcc env b = .acc)) →
      P ⟨.add i32, (a, b, ())⟩ (.accAddLoadedU32 bd dp of?))
    (hAdd32 : ∀ (a b : Arg K i32), P ⟨.add i32, (a, b, ())⟩
      (.add32 (argToSym2 is32 ivIsSecond tAcc env a) (argToSym2 is32 ivIsSecond tAcc env b)))
    (hShl64 : ∀ (a b : Arg K i64) (c : BitVec 64),
      argToSym2 is32 ivIsSecond tAcc env b = .const64 c →
      P ⟨.shl i64, (a, b, ())⟩ (.shlConst64 (argToSym2 is32 ivIsSecond tAcc env a) (c.toNat % 64)))
    (hSelect : ∀ (c vf : Arg K .bool) bd dp of? tgt,
      argToSym2 is32 ivIsSecond tAcc env c = .eqLoadedU32 bd dp of? tgt →
      argToSym2 is32 ivIsSecond tAcc env vf = .acc →
      P ⟨.select .bool, (c, .imm true, vf, ())⟩ (.accOrEqU32 bd dp of? tgt))
    (hOr : ∀ (a b : Arg K .bool) bd dp of? tgt,
      ((argToSym2 is32 ivIsSecond tAcc env a = .eqLoadedU32 bd dp of? tgt ∧
          argToSym2 is32 ivIsSecond tAcc env b = .acc) ∨
        (argToSym2 is32 ivIsSecond tAcc env a = .acc ∧
          argToSym2 is32 ivIsSecond tAcc env b = .eqLoadedU32 bd dp of? tgt)) →
      P ⟨.or .bool, (a, b, ())⟩ (.accOrEqU32 bd dp of? tgt))
    (hCmp64 : ∀ (o : CmpOp) (hM : Ty.bool = i64.mask) (a b : Arg K i64) (isLt : Bool)
      (bnd : Arg K i64), is32 = false →
      ((((o = .ult ∧ isLt = true) ∨ (o = .ule ∧ isLt = false)) ∧
          argToSym2 false ivIsSecond tAcc env a = .iv ∧
          sym2ToOuter64 (argToSym2 false ivIsSecond tAcc env b) = some bnd) ∨
        (((o = .ugt ∧ isLt = true) ∨ (o = .uge ∧ isLt = false)) ∧
          argToSym2 false ivIsSecond tAcc env b = .iv ∧
          sym2ToOuter64 (argToSym2 false ivIsSecond tAcc env a) = some bnd)) →
      P ⟨.cmp o i64 .bool hM, (a, b, ())⟩ (.cmpU64 isLt bnd))
    (hCmp32 : ∀ (o : CmpOp) (hM : Ty.bool = i32.mask) (a b : Arg K i32) (isLt : Bool)
      (bnd : Arg K i32), is32 = true →
      ((((o = .ult ∧ isLt = true) ∨ (o = .ule ∧ isLt = false)) ∧
          argToSym2 true ivIsSecond tAcc env a = .iv ∧
          sym2ToOuter32 (argToSym2 true ivIsSecond tAcc env b) = some bnd) ∨
        (((o = .ugt ∧ isLt = true) ∨ (o = .uge ∧ isLt = false)) ∧
          argToSym2 true ivIsSecond tAcc env b = .iv ∧
          sym2ToOuter32 (argToSym2 true ivIsSecond tAcc env a) = some bnd)) →
      P ⟨.cmp o i32 .bool hM, (a, b, ())⟩ (.cmpU32 isLt bnd))
    (hCmp32Eq : ∀ (hM : Ty.bool = i32.mask) (a b : Arg K i32) bd dp of? tgt,
      ((argToSym2 is32 ivIsSecond tAcc env a = .loadedU32 bd dp of? ∧
          sym2ToOuter32 (argToSym2 is32 ivIsSecond tAcc env b) = some tgt) ∨
        (argToSym2 is32 ivIsSecond tAcc env b = .loadedU32 bd dp of? ∧
          sym2ToOuter32 (argToSym2 is32 ivIsSecond tAcc env a) = some tgt)) →
      P ⟨.cmp .eq i32 .bool hM, (a, b, ())⟩ (.eqLoadedU32 bd dp of? tgt))
    {ts : List Ty} (op : Op K ts) {s : Sym2}
    (he : evalSym2Op1 is32 ivIsSecond tAcc env op = some s) : P op s := by
  rcases op with ⟨code, args⟩
  cases code with
  | copy t =>
    rcases args with ⟨a, ⟨⟩⟩
    if h64 : t = i64 then subst h64; exact inj_some he (hCopy a (Or.inl rfl))
    else if h32 : t = i32 then subst h32; exact inj_some he (hCopy a (Or.inr (Or.inl rfl)))
    else if hb : t = .bool then subst hb; exact inj_some he (hCopy a (Or.inr (Or.inr rfl)))
    else
      exfalso; delta evalSym2Op1 at he; dsimp only at he
      rw [dite_eq_right h64, dite_eq_right h32, dite_eq_right hb] at he; exact no_some he
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩; delta evalSym2Op1 at he; dsimp only at he
    if hm : m = 32 then
      subst hm; rw [dite_eq_left rfl] at he
      if hn : n = 64 then
        subst hn; dsimp only at he
        cases hsa : argToSym2 is32 ivIsSecond tAcc env a <;> rw [hsa] at he
        case iv =>
          cases is32; · exact no_some he
          · exact inj_some he (hZext a rfl hsa)
        all_goals exact no_some he
      else rw [beq_false_of_ne hn] at he; exact no_some he
    else rw [dite_eq_right hm] at he; exact no_some he
  | add t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    if h64 : t = i64 then subst h64; exact inj_some he (hAdd64 a b)
    else
      delta evalSym2Op1 at he; dsimp only at he; rw [dite_eq_right h64] at he
      if h32 : t = i32 then
        subst h32; rw [dite_eq_left rfl] at he; dsimp only at he; have hGoal := hAdd32 a b
        generalize hsa : argToSym2 is32 ivIsSecond tAcc env a = sa at he hGoal
        generalize hsb : argToSym2 is32 ivIsSecond tAcc env b = sb at he hGoal
        cases sa with
        | acc =>
          cases sb with
          | loadedU32 bd dp of? =>
            exact inj_some he (hAdd32Acc a b bd dp of? (Or.inl ⟨hsa, hsb⟩))
          | _ => exact inj_some he hGoal
        | loadedU32 bd dp of? =>
          cases sb with
          | acc => exact inj_some he (hAdd32Acc a b bd dp of? (Or.inr ⟨hsa, hsb⟩))
          | _ => exact inj_some he hGoal
        | _ => exact inj_some he hGoal
      else rw [dite_eq_right h32] at he; exact no_some he
  | shl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; delta evalSym2Op1 at he; dsimp only at he
    if h64 : t = i64 then
      subst h64; rw [dite_eq_left rfl] at he; dsimp only at he
      generalize hsb : argToSym2 is32 ivIsSecond tAcc env b = sb at he
      cases sb with
      | const64 c => exact inj_some he (hShl64 a b c hsb)
      | _ => exact inj_some he (hOther _)
    else rw [dite_eq_right h64] at he; exact no_some he
  | select t =>
    rcases args with ⟨c, vt, vf, ⟨⟩⟩; delta evalSym2Op1 at he; dsimp only at he
    if hb : t = .bool then
      subst hb; rw [dite_eq_left rfl] at he; dsimp only at he
      generalize hsc : argToSym2 is32 ivIsSecond tAcc env c = sc at he
      cases sc with
      | eqLoadedU32 bd dp of? tgt =>
        cases vt with
        | imm bv =>
          cases bv with
          | true =>
            generalize hsf : argToSym2 is32 ivIsSecond tAcc env vf = sf at he
            cases sf with
            | acc => exact inj_some he (hSelect c vf bd dp of? tgt hsc hsf)
            | _ => exact inj_some he (hOther _)
          | false => exact inj_some he (hOther _)
        | var _ => exact inj_some he (hOther _)
      | _ => exact inj_some he (hOther _)
    else rw [dite_eq_right hb] at he; exact no_some he
  | or t =>
    rcases args with ⟨a, b, ⟨⟩⟩; delta evalSym2Op1 at he; dsimp only at he
    if hb : t = .bool then
      subst hb; rw [dite_eq_left rfl] at he; dsimp only at he
      generalize hsa : argToSym2 is32 ivIsSecond tAcc env a = sa at he
      generalize hsb : argToSym2 is32 ivIsSecond tAcc env b = sb at he
      cases sa with
      | eqLoadedU32 bd dp of? tgt =>
        cases sb with
        | acc => exact inj_some he (hOr a b bd dp of? tgt (Or.inl ⟨hsa, hsb⟩))
        | _ => exact inj_some he (hOther _)
      | acc =>
        cases sb with
        | eqLoadedU32 bd dp of? tgt =>
          exact inj_some he (hOr a b bd dp of? tgt (Or.inr ⟨hsa, hsb⟩))
        | _ => exact inj_some he (hOther _)
      | _ => exact inj_some he (hOther _)
    else rw [dite_eq_right hb] at he; exact no_some he
  | cmp o t tr hM =>
    rcases args with ⟨a, b, ⟨⟩⟩
    if h64 : t = i64 then
      subst h64; subst hM
      cases is32; · (
        delta evalSym2Op1 at he; dsimp only at he
        rw [dite_eq_left rfl, ite_eq_right Bool.false_ne_true] at he
        generalize hsa : argToSym2 false ivIsSecond tAcc env a = sa at he
        generalize hsb : argToSym2 false ivIsSecond tAcc env b = sb at he
        cases o with
        | ult =>
          cases sa with
          | iv =>
            cases hOut : sym2ToOuter64 sb <;> rw [hOut] at he; · exact inj_some he (hOther _)
            · exact inj_some he
                (hCmp64 .ult rfl a b true _ rfl (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hsa, hsb ▸ hOut⟩))
          | _ => exact inj_some he (hOther _)
        | ule =>
          cases sa with
          | iv =>
            cases hOut : sym2ToOuter64 sb <;> rw [hOut] at he; · exact inj_some he (hOther _)
            · exact inj_some he
                (hCmp64 .ule rfl a b false _ rfl (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, hsa, hsb ▸ hOut⟩))
          | _ => exact inj_some he (hOther _)
        | ugt =>
          cases sb with
          | iv =>
            cases hOut : sym2ToOuter64 sa <;> rw [hOut] at he; · exact inj_some he (hOther _)
            · exact inj_some he
                (hCmp64 .ugt rfl a b true _ rfl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hsb, hsa ▸ hOut⟩))
          | _ => exact inj_some he (hOther _)
        | uge =>
          cases sb with
          | iv =>
            cases hOut : sym2ToOuter64 sa <;> rw [hOut] at he; · exact inj_some he (hOther _)
            · exact inj_some he
                (hCmp64 .uge rfl a b false _ rfl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hsb, hsa ▸ hOut⟩))
          | _ => exact inj_some he (hOther _)
        | _ => exact inj_some he (hOther _))
      · exact no_some he
    else if h32 : t = i32 then
      subst h32; subst hM; delta evalSym2Op1 at he; dsimp only at he
      rw [dite_eq_right h64, dite_eq_left rfl] at he
      generalize hsa : argToSym2 is32 ivIsSecond tAcc env a = sa at he
      generalize hsb : argToSym2 is32 ivIsSecond tAcc env b = sb at he
      cases o with
      | ult =>
        cases sa with
        | iv =>
          cases is32; · exact inj_some he (hOther _)
          · cases hOut : sym2ToOuter32 sb <;> rw [hOut] at he; · exact inj_some he (hOther _)
            · exact inj_some he
                (hCmp32 .ult rfl a b true _ rfl (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hsa, hsb ▸ hOut⟩))
        | _ => exact inj_some he (hOther _)
      | ule =>
        cases sa with
        | iv =>
          cases is32; · exact inj_some he (hOther _)
          · cases hOut : sym2ToOuter32 sb <;> rw [hOut] at he; · exact inj_some he (hOther _)
            · exact inj_some he
                (hCmp32 .ule rfl a b false _ rfl (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, hsa, hsb ▸ hOut⟩))
        | _ => exact inj_some he (hOther _)
      | ugt =>
        cases sb with
        | iv =>
          cases is32; · exact inj_some he (hOther _)
          · cases hOut : sym2ToOuter32 sa <;> rw [hOut] at he; · exact inj_some he (hOther _)
            · exact inj_some he
                (hCmp32 .ugt rfl a b true _ rfl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hsb, hsa ▸ hOut⟩))
        | _ => exact inj_some he (hOther _)
      | uge =>
        cases sb with
        | iv =>
          cases is32; · exact inj_some he (hOther _)
          · cases hOut : sym2ToOuter32 sa <;> rw [hOut] at he; · exact inj_some he (hOther _)
            · exact inj_some he
                (hCmp32 .uge rfl a b false _ rfl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hsb, hsa ▸ hOut⟩))
        | _ => exact inj_some he (hOther _)
      | eq =>
        cases sa with
        | loadedU32 bd dp of? =>
          cases hOut : sym2ToOuter32 sb <;> rw [hOut] at he; · exact inj_some he (hOther _)
          · exact inj_some he (hCmp32Eq rfl a b bd dp of? _ (Or.inl ⟨hsa, hsb ▸ hOut⟩))
        | outer32 idx0 =>
          cases sb with
          | loadedU32 bd dp of? =>
            exact inj_some he (hCmp32Eq rfl a b bd dp of? (.var idx0) (Or.inr ⟨hsb, hsa ▸ rfl⟩))
          | _ => exact inj_some he (hOther _)
        | const32 c =>
          cases sb with
          | loadedU32 bd dp of? =>
            exact inj_some he (hCmp32Eq rfl a b bd dp of? (.imm c) (Or.inr ⟨hsb, hsa ▸ rfl⟩))
          | _ => exact inj_some he (hOther _)
        | _ => cases sb <;> exact inj_some he (hOther _)
      | _ => exact inj_some he (hOther _)
    else
      exfalso; delta evalSym2Op1 at he; dsimp only at he
      rw [dite_eq_right h64, dite_eq_right h32] at he; exact no_some he
  | _ => exact no_some he

public theorem evalSym2Op1_wf {GOuter GLocal : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {env : Array Sym2} (hEnv : Sym2EnvWf GOuter GLocal env) {ts : List Ty} (op : Op K ts)
    (hOp : checkArgs (GLocal ++
      pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter) op.args = true)
    {s : Sym2} (he : evalSym2Op1 is32 ivIsSecond tAcc env op = some s) :
    Sym2OuterOk GOuter s := by
  let G := GLocal ++ pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter
  revert hOp
  refine evalSym2Op1_elim (P := fun op' s' => checkArgs G op'.args = true → Sym2OuterOk GOuter s')
    (fun _ _ => trivial)
    (fun _ _ hA => by
      dsimp only at hA; rw [checkArgs_singleton_eq] at hA; exact argToSym2_wf hEnv hA)
    (fun _ _ _ _ => trivial)
    (fun _ _ hA => by
      dsimp only at hA; rw [checkArgs_pair_eq, Bool.and_eq_true] at hA
      exact ⟨argToSym2_wf hEnv hA.1, argToSym2_wf hEnv hA.2⟩)
    (fun _ _ _ _ _ hOr hA => by
      dsimp only at hA; rw [checkArgs_pair_eq, Bool.and_eq_true] at hA
      rcases hOr with ⟨_, hb⟩ | ⟨ha, _⟩
      · have h := argToSym2_wf hEnv hA.2; rwa [hb] at h
      · have h := argToSym2_wf hEnv hA.1; rwa [ha] at h)
    (fun _ _ hA => by
      dsimp only at hA; rw [checkArgs_pair_eq, Bool.and_eq_true] at hA
      exact ⟨argToSym2_wf hEnv hA.1, argToSym2_wf hEnv hA.2⟩)
    (fun _ _ _ _ hA => by
      dsimp only at hA; rw [checkArgs_pair_eq, Bool.and_eq_true] at hA
      exact argToSym2_wf hEnv hA.1)
    (fun _ _ _ _ _ _ hc _ hA => by
      dsimp only at hA; rw [checkArgs_cons_eq (ts := [.bool, .bool]), Bool.and_eq_true] at hA
      have h := argToSym2_wf hEnv hA.1; rwa [hc] at h)
    (fun _ _ _ _ _ _ hOr hA => by
      dsimp only at hA; rw [checkArgs_pair_eq, Bool.and_eq_true] at hA
      rcases hOr with ⟨ha, _⟩ | ⟨_, hb⟩
      · have h := argToSym2_wf hEnv hA.1; rwa [ha] at h
      · have h := argToSym2_wf hEnv hA.2; rwa [hb] at h)
    (fun _ _ _ _ _ _ h32 hOr hA => by
      dsimp only at hA; rw [checkArgs_pair_eq, Bool.and_eq_true] at hA; subst h32
      rcases hOr with ⟨_, _, hb⟩ | ⟨_, _, ha⟩
      · exact sym2ToOuter64_wf (argToSym2_wf hEnv hA.2) hb
      · exact sym2ToOuter64_wf (argToSym2_wf hEnv hA.1) ha)
    (fun _ _ _ _ _ _ h32 hOr hA => by
      dsimp only at hA; rw [checkArgs_pair_eq, Bool.and_eq_true] at hA; subst h32
      rcases hOr with ⟨_, _, hb⟩ | ⟨_, _, ha⟩
      · exact sym2ToOuter32_wf (argToSym2_wf hEnv hA.2) hb
      · exact sym2ToOuter32_wf (argToSym2_wf hEnv hA.1) ha)
    (fun _ _ _ _ _ _ _ hOr hA => by
      dsimp only at hA; rw [checkArgs_pair_eq, Bool.and_eq_true] at hA
      rcases hOr with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have h1 := argToSym2_wf hEnv hA.1; rw [ha] at h1
        exact ⟨h1.1, h1.2, sym2ToOuter32_wf (argToSym2_wf hEnv hA.2) hb⟩
      · have h2 := argToSym2_wf hEnv hA.2; rw [hb] at h2
        exact ⟨h2.1, h2.2, sym2ToOuter32_wf (argToSym2_wf hEnv hA.1) ha⟩) op he

public theorem evalSym2Op_nil (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    (op : Op K []) : evalSym2Op is32 ivIsSecond tAcc env op = [] := rfl
public theorem evalSym2Op_cons2 (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {t1 t2 : Ty} {ts : List Ty} (op : Op K (t1 :: t2 :: ts)) :
    evalSym2Op is32 ivIsSecond tAcc env op = (t1 :: t2 :: ts).map fun _ => .other := rfl
public theorem evalSym2Op_singleton (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {t : Ty} (op : Op K [t]) :
    evalSym2Op is32 ivIsSecond tAcc env op =
      [(evalSym2Op1 is32 ivIsSecond tAcc env op).getD .other] := by
  delta evalSym2Op; cases evalSym2Op1 is32 ivIsSecond tAcc env op <;> rfl

public theorem evalSym2Op_wf {GOuter GLocal : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {env : Array Sym2} (hEnv : Sym2EnvWf GOuter GLocal env) {ts : List Ty} (op : Op K ts)
    (hOp : checkArgs (GLocal ++
      pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter)
      op.args = true) :
    Sym2EnvWf GOuter (pushTypes ts GLocal)
      (env ++ (evalSym2Op is32 ivIsSecond tAcc env op).toArray) := by
  cases ts with
  | nil => rw [evalSym2Op_nil]; simpa using sym2EnvWf_append_other (ts := []) hEnv
  | cons t ts' =>
    cases ts' with
    | cons t2 ts'' =>
      rw [evalSym2Op_cons2]; exact sym2EnvWf_append_other (ts := t :: t2 :: ts'') hEnv
    | nil =>
      rw [evalSym2Op_singleton]
      cases he : evalSym2Op1 is32 ivIsSecond tAcc env op with
      | none => exact sym2EnvWf_append_other (ts := [t]) hEnv
      | some s =>
        have hs := evalSym2Op1_wf hEnv op hOp he
        have happ : env ++ [s].toArray = env.push s := by apply Array.toList_inj.mp; simp
        rw [pushTypes_cons_eq, pushTypes_nil_eq]; dsimp only [Option.getD]; rw [happ]
        exact sym2EnvWf_push hEnv hs

/-! ### Body & Tail Matcher Elimination & WF Lemmas -/

public theorem matchScan4Tail_let (ivIsSecond : Bool) (env : Array Sym2) (hl isLt : Bool)
    (bnd : Arg K i32) {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) :
    matchScan4Tail ivIsSecond env hl isLt bnd (.let_ op k) =
      if isTotalPureOp op.code then
        matchScan4Tail ivIsSecond (env ++ (evalSym2Op true ivIsSecond .bool env op).toArray)
          hl isLt bnd k
      else none := rfl

public theorem matchScan4Tail_load_elim {ivIsSecond : Bool} {env : Array Sym2} {hl isLt : Bool}
    {bnd : Arg K i32} {rs : List Ty} {t : Ty} {a : Arg K i64} {k : TFlat rs} {sp : Scan4Spec}
    (hm : matchScan4Tail ivIsSecond env hl isLt bnd (.load t a k) = some sp) :
    hl = false ∧ t = i32 ∧ ∃ bArg disp o?,
      matchAddrU32 true (argToSym2 true ivIsSecond .bool env a) = some (bArg, disp, o?) ∧
      matchScan4Tail ivIsSecond (env.push (.loadedU32 bArg disp o?)) true isLt bnd k =
        some sp := by
  change (if hl || t != i32 then none else _) = some sp at hm
  cases hBad : (hl || t != i32) <;> rw [hBad] at hm
  · rw [ite_eq_right Bool.false_ne_true] at hm
    have hP : hl = false ∧ t = i32 := by
      simpa [Bool.or_eq_false_iff, bne_eq_false_iff_eq] using hBad
    cases hma : matchAddrU32 true (argToSym2 true ivIsSecond .bool env a) with
    | none => rw [hma] at hm; cases hm
    | some bdo =>
      rcases bdo with ⟨bArg, disp, o?⟩; rw [hma] at hm
      exact ⟨hP.1, hP.2, bArg, disp, o?, rfl, hm⟩
  · cases hm

public theorem matchScan4Tail_jump0_elim {ivIsSecond : Bool} {env : Array Sym2} {hl isLt : Bool}
    {bnd : Arg K i32} {rs ts : List Ty} {args : Tup (Arg K) ts} {sp : Scan4Spec}
    (hm : matchScan4Tail ivIsSecond env hl isLt bnd (rs := rs) (.jump (ts := ts) 0 args) =
      some sp) :
    ∃ (hTs : ts = pairSig 32 .bool ivIsSecond)
      (baseArg : Arg K i64) (baseDisp : BitVec 64) (off? : Option (Arg K i64)) (target : Arg K i32),
      matchInc1Sym2 true (argToSym2 true ivIsSecond .bool env
        (getPairIv 32 .bool ivIsSecond (hTs ▸ args))) = true ∧
      argToSym2 true ivIsSecond .bool env (getPairAcc 32 .bool ivIsSecond (hTs ▸ args)) =
        .accOrEqU32 baseArg baseDisp off? target ∧
      sp = { isLt, bound := bnd, baseArg, baseDisp, off?, target } := by
  change (if h : ts = pairSig 32 .bool ivIsSecond then _ else none) = some sp at hm
  if hTs : ts = pairSig 32 .bool ivIsSecond then
    subst hTs; rw [dite_eq_left rfl] at hm; dsimp only at hm
    cases hInc : matchInc1Sym2 true
        (argToSym2 true ivIsSecond .bool env (getPairIv 32 .bool ivIsSecond args)) with
    | false => rw [hInc] at hm; cases hm
    | true =>
      rw [hInc, ite_eq_left rfl] at hm
      have hm' : (match argToSym2 true ivIsSecond .bool env
          (getPairAcc 32 .bool ivIsSecond args) with
          | .accOrEqU32 b d o tg => some (Scan4Spec.mk isLt bnd b d o tg)
          | _ => none) = some sp := by
        cases ivIsSecond <;> rcases args with ⟨_, _, ⟨⟩⟩ <;> exact hm
      cases hAcc : argToSym2 true ivIsSecond .bool env (getPairAcc 32 .bool ivIsSecond args) with
      | accOrEqU32 b d o tg =>
        rw [hAcc] at hm'; cases hm'; exact ⟨rfl, b, d, o, tg, hInc, hAcc, rfl⟩
      | _ => rw [hAcc] at hm'; cases hm'
  else rw [dite_eq_right hTs] at hm; cases hm

public theorem matchScan4Body_let (ivIsSecond : Bool) (env : Array Sym2) {rs ts : List Ty}
    (op : Op K ts) (k : TFlat rs) :
    matchScan4Body ivIsSecond env (.let_ op k) =
      if isTotalPureOp op.code then
        matchScan4Body ivIsSecond (env ++ (evalSym2Op true ivIsSecond .bool env op).toArray) k
      else none := rfl

public theorem matchScan4Body_jnz_elim {ivIsSecond : Bool} {env : Array Sym2} {rs : List Ty}
    {c : Arg K .bool} {t e : TFlat rs} {sp : Scan4Spec}
    (hm : matchScan4Body ivIsSecond env (.jnz c t e) = some sp) :
    ∃ isLt bnd, argToSym2 true ivIsSecond .bool env c = .cmpU32 isLt bnd ∧
      matchScan4Tail ivIsSecond env false isLt bnd t = some sp := by
  change (match argToSym2 true ivIsSecond .bool env c with
    | .cmpU32 isLt bnd => matchScan4Tail ivIsSecond env false isLt bnd t
    | _ => none) = some sp at hm
  cases hc : argToSym2 true ivIsSecond .bool env c with
  | cmpU32 isLt bnd => rw [hc] at hm; exact ⟨isLt, bnd, rfl, hm⟩
  | _ => rw [hc] at hm; cases hm

public theorem matchPrefixSum4Tail_let (ivIsSecond : Bool) (env : Array Sym2)
    (la? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))) (hs isLt : Bool)
    (bnd : Arg K i64) {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) :
    matchPrefixSum4Tail ivIsSecond env la? hs isLt bnd (.let_ op k) =
      if isTotalPureOp op.code then
        matchPrefixSum4Tail ivIsSecond (env ++ (evalSym2Op false ivIsSecond i32 env op).toArray)
          la? hs isLt bnd k
      else none := rfl

public theorem matchPrefixSum4Tail_load_elim {ivIsSecond : Bool} {env : Array Sym2}
    {la? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))} {hs isLt : Bool}
    {bnd : Arg K i64} {rs : List Ty} {t : Ty} {a : Arg K i64} {k : TFlat rs} {sp : PrefixSum4Spec}
    (hm : matchPrefixSum4Tail ivIsSecond env la? hs isLt bnd (.load t a k) = some sp) :
    la? = none ∧ hs = false ∧ t = i32 ∧ ∃ bArg disp o?,
      matchAddrU32 false (argToSym2 false ivIsSecond i32 env a) = some (bArg, disp, o?) ∧
      matchPrefixSum4Tail ivIsSecond (env.push (.loadedU32 bArg disp o?))
        (some (bArg, disp, o?)) false isLt bnd k = some sp := by
  change (if la?.isSome || hs || t != i32 then none else _) = some sp at hm
  cases hBad : (la?.isSome || hs || t != i32) <;> rw [hBad] at hm
  · rw [ite_eq_right Bool.false_ne_true] at hm
    have hP : la?.isSome = false ∧ hs = false ∧ t = i32 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hBad
      exact ⟨hBad.1.1, hBad.1.2, hBad.2⟩
    have hLa : la? = none := by cases la? with | none => rfl | some _ => cases hP.1
    cases hma : matchAddrU32 false (argToSym2 false ivIsSecond i32 env a) with
    | none => rw [hma] at hm; cases hm
    | some bdo =>
      rcases bdo with ⟨bArg, disp, o?⟩; rw [hma] at hm
      exact ⟨hLa, hP.2.1, hP.2.2, bArg, disp, o?, rfl, hm⟩
  · cases hm

public theorem matchPrefixSum4Tail_store_elim {ivIsSecond : Bool} {env : Array Sym2}
    {la? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))} {hs isLt : Bool}
    {bnd : Arg K i64} {rs : List Ty} {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs}
    {sp : PrefixSum4Spec}
    (hm : matchPrefixSum4Tail ivIsSecond env la? hs isLt bnd (.store (t := t) v a k) = some sp) :
    hs = false ∧ ∃ (ht : t = i32) (bArg : Arg K i64) (disp : BitVec 64) (o? : Option (Arg K i64)),
      la? = some (bArg, disp, o?) ∧ argToSym2 false ivIsSecond i32 env (ht ▸ v) = .acc ∧
      matchAddrU32 false (argToSym2 false ivIsSecond i32 env a) = some (bArg, disp, o?) ∧
      matchPrefixSum4Tail ivIsSecond env (some (bArg, disp, o?)) true isLt bnd k = some sp := by
  change (if hs || t != i32 then none else _) = some sp at hm
  cases hBad : (hs || t != i32) <;> rw [hBad] at hm
  · rw [ite_eq_right Bool.false_ne_true] at hm
    have hP : hs = false ∧ t = i32 := by
      simpa [Bool.or_eq_false_iff, bne_eq_false_iff_eq] using hBad
    rcases hP with ⟨rfl, ht⟩; subst ht
    cases la? with
    | none => cases hm
    | some lAddr =>
      cases hvS : argToSym2 false ivIsSecond i32 env v with
      | acc =>
        rw [hvS] at hm
        cases hAddr : matchAddrU32 false (argToSym2 false ivIsSecond i32 env a) with
        | none => rw [hAddr] at hm; cases hm
        | some sAddr =>
          rw [hAddr] at hm; dsimp only at hm
          cases hEqA : (sAddr == lAddr) with
          | false => rw [hEqA] at hm; cases hm
          | true =>
            rw [hEqA, ite_eq_left rfl] at hm; rcases lAddr with ⟨bArg, disp, o?⟩
            have hsEq := beq_iff_eq.mp hEqA; subst hsEq
            exact ⟨rfl, ⟨rfl, bArg, disp, o?, rfl, hvS, rfl, hm⟩⟩
      | _ => rw [hvS] at hm; cases hm
  · cases hm

public theorem matchPrefixSum4Tail_jump0_elim {ivIsSecond : Bool} {env : Array Sym2}
    {la? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))} {hs isLt : Bool}
    {bnd : Arg K i64} {rs ts : List Ty} {args : Tup (Arg K) ts} {sp : PrefixSum4Spec}
    (hm : matchPrefixSum4Tail ivIsSecond env la? hs isLt bnd (rs := rs) (.jump (ts := ts) 0 args) =
      some sp) :
    hs = true ∧ ∃ (hTs : ts = pairSig 64 i32 ivIsSecond)
      (b0 : Arg K i64) (d0 : BitVec 64) (o0 : Option (Arg K i64)),
      la? = some (b0, d0, o0) ∧
      matchInc1Sym2 false (argToSym2 false ivIsSecond i32 env
        (getPairIv 64 i32 ivIsSecond (hTs ▸ args))) = true ∧
      argToSym2 false ivIsSecond i32 env (getPairAcc 64 i32 ivIsSecond (hTs ▸ args)) =
        .accAddLoadedU32 b0 d0 o0 ∧
      sp = { isLt, bound := bnd, baseArg := b0, baseDisp := d0, off? := o0 } := by
  change (if !hs then none else if h : ts = pairSig 64 i32 ivIsSecond then _ else none) =
    some sp at hm
  cases hs with
  | false => cases hm
  | true =>
    rw [show (!true) = false from rfl, ite_eq_right Bool.false_ne_true] at hm
    if hTs : ts = pairSig 64 i32 ivIsSecond then
      subst hTs; rw [dite_eq_left rfl] at hm; dsimp only at hm
      cases hInc : matchInc1Sym2 false
          (argToSym2 false ivIsSecond i32 env (getPairIv 64 i32 ivIsSecond args)) with
      | false => rw [hInc] at hm; cases hm
      | true =>
        rw [hInc, ite_eq_left rfl] at hm
        cases la? with
        | none => cases ivIsSecond <;> (rcases args with ⟨_, _, ⟨⟩⟩; cases hm)
        | some bdo =>
          rcases bdo with ⟨b0, d0, o0⟩
          have hm' : (match argToSym2 false ivIsSecond i32 env
              (getPairAcc 64 i32 ivIsSecond args) with
              | .accAddLoadedU32 b1 d1 o1 =>
                if (b0, d0, o0) == (b1, d1, o1) then some (PrefixSum4Spec.mk isLt bnd b0 d0 o0)
                else none
              | _ => none) = some sp := by
            cases ivIsSecond <;> rcases args with ⟨a0, a1, ⟨⟩⟩ <;> dsimp only [getPairAcc] at hm ⊢
            · cases h : argToSym2 false false i32 env a1 <;> (rw [h] at hm; exact hm)
            · cases h : argToSym2 false true i32 env a0 <;> (rw [h] at hm; exact hm)
          cases hAcc : argToSym2 false ivIsSecond i32 env (getPairAcc 64 i32 ivIsSecond args) with
          | accAddLoadedU32 b1 d1 o1 =>
            rw [hAcc] at hm'; dsimp only at hm'
            cases hEqT : ((b0, d0, o0) == (b1, d1, o1)) with
            | false => rw [hEqT] at hm'; cases hm'
            | true =>
              rw [hEqT, ite_eq_left rfl] at hm'; cases hm'
              obtain ⟨rfl, rfl, rfl⟩ := beq_iff_eq.mp hEqT
              exact ⟨rfl, ⟨rfl, b0, d0, o0, rfl, hInc, hAcc, rfl⟩⟩
          | _ => rw [hAcc] at hm'; cases hm'
    else rw [dite_eq_right hTs] at hm; cases hm

public theorem matchPrefixSum4Body_let (ivIsSecond : Bool) (env : Array Sym2) {rs ts : List Ty}
    (op : Op K ts) (k : TFlat rs) :
    matchPrefixSum4Body ivIsSecond env (.let_ op k) =
      if isTotalPureOp op.code then
        matchPrefixSum4Body ivIsSecond (env ++ (evalSym2Op false ivIsSecond i32 env op).toArray) k
      else none := rfl

public theorem matchPrefixSum4Body_jnz_elim {ivIsSecond : Bool} {env : Array Sym2} {rs : List Ty}
    {c : Arg K .bool} {t e : TFlat rs} {sp : PrefixSum4Spec}
    (hm : matchPrefixSum4Body ivIsSecond env (.jnz c t e) = some sp) :
    ∃ isLt bnd,
      argToSym2 false ivIsSecond i32 env c = .cmpU64 isLt bnd ∧
      matchPrefixSum4Tail ivIsSecond env none false isLt bnd t = some sp := by
  change (match argToSym2 false ivIsSecond i32 env c with
    | .cmpU64 isLt bnd => matchPrefixSum4Tail ivIsSecond env none false isLt bnd t
    | _ => none) = some sp at hm
  cases hc : argToSym2 false ivIsSecond i32 env c with
  | cmpU64 isLt bnd => rw [hc] at hm; exact ⟨isLt, bnd, rfl, hm⟩
  | _ => rw [hc] at hm; cases hm

public theorem checkTrueArm2_let (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) :
    checkTrueArm2 is32 ivIsSecond tAcc env (.let_ op k) =
      (isTotalPureOp op.code &&
        checkTrueArm2 is32 ivIsSecond tAcc
          (env ++ (evalSym2Op is32 ivIsSecond tAcc env op).toArray) k) := rfl
public theorem checkTrueArm2_load (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {rs : List Ty} (t : Ty) (a : Arg K i64) (k : TFlat rs) :
    checkTrueArm2 is32 ivIsSecond tAcc env (.load t a k) =
      checkTrueArm2 is32 ivIsSecond tAcc (env.push .other) k := rfl
public theorem checkTrueArm2_store (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {rs : List Ty} {t : Ty} (v : Arg K t) (a : Arg K i64) (k : TFlat rs) :
    checkTrueArm2 is32 ivIsSecond tAcc env (.store v a k) =
      checkTrueArm2 is32 ivIsSecond tAcc env k := rfl
public theorem checkTrueArm2_jump0 (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {rs ts : List Ty} (args : Tup (Arg K) ts) :
    checkTrueArm2 is32 ivIsSecond tAcc env (rs := rs) (.jump (ts := ts) 0 args) =
      let w := if is32 then 32 else 64
      if h : ts = pairSig w tAcc ivIsSecond then
        matchInc1Sym2 is32 (argToSym2 is32 ivIsSecond tAcc env
          (getPairIv w tAcc ivIsSecond (h ▸ args)))
      else false := rfl
public theorem matchCountedBody2_let (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) :
    matchCountedBody2 is32 ivIsSecond tAcc env (.let_ op k) =
      if isTotalPureOp op.code then
        matchCountedBody2 is32 ivIsSecond tAcc
          (env ++ (evalSym2Op is32 ivIsSecond tAcc env op).toArray) k
      else none := rfl

public theorem matchCountedBody2_jnz_elim {is32 ivIsSecond : Bool} {tAcc : Ty} {env : Array Sym2}
    {rs : List Ty} {c : Arg K .bool} {t e : TFlat rs} {fb : Bound2}
    (hm : matchCountedBody2 is32 ivIsSecond tAcc env (.jnz c t e) = some fb) :
    checkTrueArm2 is32 ivIsSecond tAcc env t = true ∧
      ((∃ isLt bnd, is32 = true ∧ fb = .b32 isLt bnd ∧
          argToSym2 is32 ivIsSecond tAcc env c = .cmpU32 isLt bnd) ∨
       (∃ isLt bnd, is32 = false ∧ fb = .b64 isLt bnd ∧
          argToSym2 is32 ivIsSecond tAcc env c = .cmpU64 isLt bnd)) := by
  change (if checkTrueArm2 is32 ivIsSecond tAcc env t then _ else none) = some fb at hm
  cases hcArm : checkTrueArm2 is32 ivIsSecond tAcc env t <;> rw [hcArm] at hm
  case false => cases hm
  case true =>
    rw [ite_eq_left rfl] at hm; refine ⟨rfl, ?_⟩
    cases is32 with
    | true =>
      cases hsc : argToSym2 true ivIsSecond tAcc env c <;> rw [hsc] at hm <;> cases hm
      exact Or.inl ⟨_, _, rfl, rfl, rfl⟩
    | false =>
      cases hsc : argToSym2 false ivIsSecond tAcc env c <;> rw [hsc] at hm <;> cases hm
      exact Or.inr ⟨_, _, rfl, rfl, rfl⟩

public theorem matchScan4Tail_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ivIsSecond isLt : Bool} {bnd : Arg K i32} {sp : Scan4Spec}
    (hBnd : checkArg GOuter i32 bnd = true) :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} → {hasLoad : Bool} →
    Sym2EnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ pushTypes (pairSig 32 .bool ivIsSecond) GOuter) D = true →
    matchScan4Tail ivIsSecond env hasLoad isLt bnd tf = some sp →
    checkArg GOuter i32 sp.bound = true ∧ checkArg GOuter i64 sp.baseArg = true ∧
    (∀ o, sp.off? = some o → checkArg GOuter i64 o = true) ∧ checkArg GOuter i32 sp.target = true
  | .let_ op k, _, _, _, hEnv, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf; rw [matchScan4Tail_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; have hk := htf.2; rw [pushTypes_append] at hk
      exact matchScan4Tail_wf hBnd k (evalSym2Op_wf hEnv op htf.1) hk hm
  | .load _ _ k, _, _, _, hEnv, htf, hm => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at htf
    obtain ⟨_, rfl, b, disp, o?, hma, hm'⟩ := matchScan4Tail_load_elim hm
    have ⟨hb, ho⟩ := matchAddrU32_wf (argToSym2_wf (is32 := true) hEnv htf.1) hma
    exact matchScan4Tail_wf hBnd k
      (sym2EnvWf_push (s := .loadedU32 b disp o?) hEnv ⟨hb, ho⟩) htf.2 hm'
  | .jump 0 _, _, _, _, hEnv, htf, hm => by
    rw [wfCheck_jump_eq, Bool.and_eq_true] at htf
    obtain ⟨rfl, _, _, _, _, _, hAcc, rfl⟩ := matchScan4Tail_jump0_elim hm
    have hOk := argToSym2_wf (is32 := true) hEnv (checkArg_getPairAcc 32 .bool ivIsSecond htf.2)
    rw [hAcc] at hOk; exact ⟨hBnd, hOk.1, hOk.2.1, hOk.2.2⟩
  | .jump (_ + 1) _, _, _, _, _, _, hm | .store _ _ _, _, _, _, _, _, hm
  | .call _ _ _ _, _, _, _, _, _, hm | .jnz _ _ _, _, _, _, _, _, hm
  | .ret _, _, _, _, _, _, hm | .exit _ _, _, _, _, _, _, hm
  | .hlt, _, _, _, _, _, hm | .group _ _, _, _, _, _, _, hm => by cases hm

public theorem matchScan4Body_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ivIsSecond : Bool} {sp : Scan4Spec} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} →
    Sym2EnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ pushTypes (pairSig 32 .bool ivIsSecond) GOuter) D = true →
    matchScan4Body ivIsSecond env tf = some sp →
    checkArg GOuter i32 sp.bound = true ∧ checkArg GOuter i64 sp.baseArg = true ∧
    (∀ o, sp.off? = some o → checkArg GOuter i64 o = true) ∧ checkArg GOuter i32 sp.target = true
  | .let_ op k, _, _, hEnv, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf; rw [matchScan4Body_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; have hk := htf.2; rw [pushTypes_append] at hk
      exact matchScan4Body_wf k (evalSym2Op_wf (is32 := true) hEnv op htf.1) hk hm
  | .jnz _ t _, _, _, hEnv, htf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    obtain ⟨_, _, hsc, hm'⟩ := matchScan4Body_jnz_elim hm
    have hc := argToSym2_wf (is32 := true) hEnv htf.1.1; rw [hsc] at hc
    exact matchScan4Tail_wf hc t hEnv htf.1.2 hm'
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm | .call _ _ _ _, _, _, _, _, hm
  | .jump _ _, _, _, _, _, hm | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by cases hm

public theorem matchPrefixSum4Tail_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ivIsSecond isLt : Bool} {bnd : Arg K i64} {sp : PrefixSum4Spec}
    (hBnd : checkArg GOuter i64 bnd = true) :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} →
    {loadedAddr? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))} → {hasStored : Bool} →
    Sym2EnvWf GOuter GLocal env →
    (∀ b d o?, loadedAddr? = some (b, d, o?) →
      checkArg GOuter i64 b = true ∧ (∀ o, o? = some o → checkArg GOuter i64 o = true)) →
    tf.wfCheck (GLocal ++ pushTypes (pairSig 64 i32 ivIsSecond) GOuter) D = true →
    matchPrefixSum4Tail ivIsSecond env loadedAddr? hasStored isLt bnd tf = some sp →
    checkArg GOuter i64 sp.bound = true ∧ checkArg GOuter i64 sp.baseArg = true ∧
    (∀ o, sp.off? = some o → checkArg GOuter i64 o = true)
  | .let_ op k, _, _, _, _, hEnv, hLd, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf; rw [matchPrefixSum4Tail_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; have hk := htf.2; rw [pushTypes_append] at hk
      exact matchPrefixSum4Tail_wf hBnd k (evalSym2Op_wf (is32 := false) hEnv op htf.1) hLd hk hm
  | .load _ _ k, _, _, _, _, hEnv, _, htf, hm => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at htf
    obtain ⟨_, _, rfl, b, disp, o?, hma, hm'⟩ := matchPrefixSum4Tail_load_elim hm
    have ⟨hb, ho⟩ := matchAddrU32_wf (argToSym2_wf (is32 := false) hEnv htf.1) hma
    exact matchPrefixSum4Tail_wf hBnd k
      (sym2EnvWf_push (s := .loadedU32 b disp o?) hEnv ⟨hb, ho⟩)
      (fun _ _ _ heq => by cases heq; exact ⟨hb, ho⟩) htf.2 hm'
  | .store _ _ k, _, _, _, _, hEnv, hLd, htf, hm => by
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    obtain ⟨_, rfl, _, _, _, rfl, _, _, hm'⟩ := matchPrefixSum4Tail_store_elim hm
    exact matchPrefixSum4Tail_wf hBnd k hEnv hLd htf.2 hm'
  | .jump 0 _, _, _, _, _, _, hLd, _, hm => by
    obtain ⟨_, _, b0, d0, o0, hLa, _, _, rfl⟩ := matchPrefixSum4Tail_jump0_elim hm
    have ⟨hb, ho⟩ := hLd b0 d0 o0 hLa; exact ⟨hBnd, hb, ho⟩
  | .jump (_ + 1) _, _, _, _, _, _, _, _, hm
  | .call _ _ _ _, _, _, _, _, _, _, _, hm | .jnz _ _ _, _, _, _, _, _, _, _, hm
  | .ret _, _, _, _, _, _, _, _, hm | .exit _ _, _, _, _, _, _, _, _, hm
  | .hlt, _, _, _, _, _, _, _, hm | .group _ _, _, _, _, _, _, _, _, hm => by cases hm

public theorem matchPrefixSum4Body_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {ivIsSecond : Bool} {sp : PrefixSum4Spec} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} →
    Sym2EnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ pushTypes (pairSig 64 i32 ivIsSecond) GOuter) D = true →
    matchPrefixSum4Body ivIsSecond env tf = some sp →
    checkArg GOuter i64 sp.bound = true ∧ checkArg GOuter i64 sp.baseArg = true ∧
    (∀ o, sp.off? = some o → checkArg GOuter i64 o = true)
  | .let_ op k, _, _, hEnv, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf; rw [matchPrefixSum4Body_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; have hk := htf.2; rw [pushTypes_append] at hk
      exact matchPrefixSum4Body_wf k (evalSym2Op_wf (is32 := false) hEnv op htf.1) hk hm
  | .jnz _ t _, _, _, hEnv, htf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    obtain ⟨_, _, hsc, hm'⟩ := matchPrefixSum4Body_jnz_elim hm
    have hc := argToSym2_wf (is32 := false) hEnv htf.1.1; rw [hsc] at hc
    exact matchPrefixSum4Tail_wf hc t hEnv (fun _ _ _ h => by cases h) htf.1.2 hm'
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm | .call _ _ _ _, _, _, _, _, hm
  | .jump _ _, _, _, _, _, hm | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by cases hm

@[expose] public def Bound2Wf (GOuter : List Ty) (is32 : Bool) : Bound2 → Prop
  | .b32 _ bnd => is32 = true ∧ checkArg GOuter i32 bnd = true
  | .b64 _ bnd => is32 = false ∧ checkArg GOuter i64 bnd = true

public theorem matchCountedBody2_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {is32 ivIsSecond : Bool} {tAcc : Ty} {fb : Bound2} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym2} →
    Sym2EnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter)
      D = true →
    matchCountedBody2 is32 ivIsSecond tAcc env tf = some fb → Bound2Wf GOuter is32 fb
  | .let_ op k, _, _, hEnv, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf; rw [matchCountedBody2_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; have hk := htf.2; rw [pushTypes_append] at hk
      exact matchCountedBody2_wf k (evalSym2Op_wf hEnv op htf.1) hk hm
  | .jnz _ _ _, _, _, hEnv, htf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    have hc := argToSym2_wf hEnv htf.1.1
    rcases (matchCountedBody2_jnz_elim hm).2 with ⟨_, _, rfl, rfl, hsc⟩ | ⟨_, _, rfl, rfl, hsc⟩ <;>
      (rw [hsc] at hc; exact ⟨rfl, hc⟩)
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm | .call _ _ _ _, _, _, _, _, hm
  | .jump _ _, _, _, _, _, hm | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by cases hm

public theorem checkTrueArm2_wf_labels {rs : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty} :
    (tf : TFlat rs) → {G : List Ty} → {D1 D2 : List (List Ty)} → {env : Array Sym2} →
    checkTrueArm2 is32 ivIsSecond tAcc env tf = true →
    tf.wfCheck G (pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: D1) = true →
    tf.wfCheck G (pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: D2) = true
  | .let_ _ k, _, _, _, _, hc, hwf => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢; rw [checkTrueArm2_let, Bool.and_eq_true] at hc
    exact ⟨hwf.1, checkTrueArm2_wf_labels k hc.2 hwf.2⟩
  | .load _ _ k, _, _, _, _, hc, hwf => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, checkTrueArm2_wf_labels k hc hwf.2⟩
  | .store _ _ k, _, _, _, _, hc, hwf => by
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, checkTrueArm2_wf_labels k hc hwf.2⟩
  | .jump (ts := ts) 0 _, _, _, _, _, hc, hwf => by
    rw [checkTrueArm2_jump0] at hc; rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf
    if hTs : ts = pairSig (if is32 then 32 else 64) tAcc ivIsSecond then
      subst hTs; exact checkJumpPair rfl hwf.2
    else rw [dite_eq_right hTs] at hc; cases hc
  | .jump (_ + 1) _, _, _, _, _, hc, _ | .call _ _ _ _, _, _, _, _, hc, _
  | .jnz _ _ _, _, _, _, _, hc, _ | .ret _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, hc, _ | .hlt, _, _, _, _, hc, _
  | .group _ _, _, _, _, _, hc, _ => by cases hc

public theorem matchCountedBody2_checkTrueArm {rs : List Ty} {is32 ivIsSecond : Bool} {tAcc : Ty}
    {fb : Bound2} :
    (tf : TFlat rs) → {env : Array Sym2} → matchCountedBody2 is32 ivIsSecond tAcc env tf = some fb →
    checkTrueArm2 is32 ivIsSecond tAcc env (stripJnzTrue tf) = true
  | .let_ op k, _, hm => by
    rw [matchCountedBody2_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [stripJnzTrue_let, checkTrueArm2_let, Bool.and_eq_true]
      exact ⟨hp, matchCountedBody2_checkTrueArm k hm⟩
  | .jnz _ _ _, _, hm => (matchCountedBody2_jnz_elim hm).1
  | .load _ _ _, _, hm | .store _ _ _, _, hm | .call _ _ _ _, _, hm | .jump _ _, _, hm
  | .ret _, _, hm | .exit _ _, _, hm | .hlt, _, hm | .group _ _, _, hm => by cases hm

/-! ## Section 4: Factored Wrapper WF -/

private theorem wfCheck_countedWrapperEntry {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool}
    {initArgs : Tup (Arg K) (pairSig w tAcc ivIsSecond)} {bnd : Arg K (.bits w)}
    {body wideSetup : TFlat rs} {u : Nat}
    (hBody : body.wfCheck (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: DOuter) = true)
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter (.bits w) bnd = true)
    (hWide : wideSetup.wfCheck ([.bits w, .bool, .bits w, .bool] ++ GOuter)
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond :: DOuter) = true) :
    (mkDoWhileTail2 w tAcc ivIsSecond isLt bnd body
      (.let_ (op2 (.cmp (if isLt then .ult else .ule) (.bits w) .bool rfl)
          (getPairIv w tAcc ivIsSecond initArgs) bnd)
        (.jnz (.var 0)
          (.let_ (op2 (.sub (.bits w)) (tArgShift 1 bnd)
              (tArgShift 1 (getPairIv w tAcc ivIsSecond initArgs)))
            (.let_ (op2 (.cmp .uge (.bits w) .bool rfl) (.var 0) (.imm (BitVec.ofNat w u)))
              (.jnz (.var 0)
                (.let_ (op2 (.sub (.bits w)) (tArgShift 3 bnd) (.imm (BitVec.ofNat w u)))
                  wideSetup)
                (.jump (ts := pairSig w tAcc ivIsSecond) 0 (shiftTupAbove 0 3 initArgs)))))
          (.jump (ts := pairSig w tAcc ivIsSecond) 1 (shiftTupAbove 0 1 initArgs))))).wfCheck
      GOuter DOuter = true := by
  refine wfCheck_mkDoWhileTail2 hBody hBnd ?_
  have hInitIv := checkArg_getPairIv w tAcc ivIsSecond hInit
  simp only [wfCheck_let_eq, wfCheck_jnz_eq, pushTypes, Bool.and_eq_true]
  dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
  exact ⟨⟨hInitIv, hBnd⟩, ⟨rfl,
    ⟨checkArg_tArgShift_pre [.bool] GOuter bnd hBnd,
      checkArg_tArgShift_pre [.bool] GOuter _ hInitIv⟩,
    ⟨checkArg_var0 _ _, rfl⟩,
    ⟨rfl, ⟨checkArg_tArgShift_pre [.bool, .bits w, .bool] GOuter bnd hBnd, rfl⟩, hWide⟩,
    checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool, .bits w, .bool] GOuter initArgs hInit)⟩,
    checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool] GOuter initArgs hInit)⟩

private theorem checkArg_pairIvIdx_off (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) (idx : Nat) (h : idx = GLocal.length + pairIvIdx 0 ivIsSecond) :
    checkArg (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest) (.bits w) (.var idx) =
      true := by
  have hEq : idx = pairIvIdx GLocal.length ivIsSecond := by
    cases ivIsSecond <;> simp [pairIvIdx] at h ⊢ <;> omega
  rw [hEq]; exact checkArg_pairIvIdx w tAcc ivIsSecond GLocal GRest

private theorem checkArg_pairAccIdx_off (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) (idx : Nat) (h : idx = GLocal.length + pairAccIdx 0 ivIsSecond) :
    checkArg (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest) tAcc (.var idx) =
      true := by
  have hEq : idx = pairAccIdx GLocal.length ivIsSecond := by
    cases ivIsSecond <;> simp [pairAccIdx] at h ⊢ <;> omega
  rw [hEq]; exact checkArg_pairAccIdx w tAcc ivIsSecond GLocal GRest

private theorem checkArg_tArgShift_pair (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GMid GOuter : List Ty) {t : Ty} {n : Nat} (a : Arg K t)
    (hn : n = GLocal.length + 2 + GMid.length) (ha : checkArg GOuter t a = true) :
    checkArg (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) (GMid ++ GOuter)) t
      (tArgShift n a) = true := by
  have hPre : GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) (GMid ++ GOuter) =
      (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GMid) ++ GOuter := by
    cases ivIsSecond <;> simp [pairSig, pushTypes, List.append_assoc]
  have hLen : (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GMid).length = n := by
    cases ivIsSecond <;> simp [pairSig, pushTypes] <;> omega
  rw [hPre, ← hLen]; exact checkArg_tArgShift_pre _ GOuter a ha

private theorem wfCheck_hoistBaseWideLoop4 {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool}
    {initArgs : Tup (Arg K) (pairSig w tAcc ivIsSecond)} {bnd : Arg K (.bits w)}
    {baseArg : Arg K i64} {baseDisp : BitVec 64} {wideBody : TFlat rs}
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter (.bits w) bnd = true)
    (hBase : checkArg GOuter i64 baseArg = true)
    (hWideBody : wideBody.wfCheck
      (Ty.bool :: pushTypes (pairSig w tAcc ivIsSecond)
        ([i64, .bits w, .bool, .bits w, .bool] ++ GOuter))
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond ::
        pairSig w tAcc ivIsSecond :: DOuter) = true) :
    (TFlat.let_ (op2 (.add i64) (tArgShift 4 baseArg) (.imm baseDisp))
      (.group (sig := [pairSig w tAcc ivIsSecond])
        (.cons
          (.let_ (op2 (.cmp .ule (.bits w) .bool rfl) (.var (pairIvIdx 0 ivIsSecond)) (.var 3))
            (.jnz (.var 0) wideBody
              (.let_ (op2 (.cmp (if isLt then .ult else .ule) (.bits w) .bool rfl)
                  (.var (pairIvIdx 0 ivIsSecond + 1)) (tArgShift 8 bnd))
                (.jnz (.var 0)
                  (.jump (ts := pairSig w tAcc ivIsSecond) 1
                    (mkPairTup w tAcc ivIsSecond (.var (pairIvIdx 0 ivIsSecond + 2))
                      (.var (pairAccIdx 0 ivIsSecond + 2))))
                  (.jump (ts := pairSig w tAcc ivIsSecond) 2
                    (mkPairTup w tAcc ivIsSecond (.var (pairIvIdx 0 ivIsSecond + 2))
                      (.var (pairAccIdx 0 ivIsSecond + 2))))))))
          .nil)
        (.jump (ts := pairSig w tAcc ivIsSecond) 0 (shiftTupAbove 0 5 initArgs)))).wfCheck
      ([.bits w, .bool, .bits w, .bool] ++ GOuter)
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond :: DOuter) = true := by
  let sig := pairSig w tAcc ivIsSecond
  let G5 : List Ty := [i64, .bits w, .bool, .bits w, .bool] ++ GOuter
  rw [wfCheck_let_eq]; dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [.bits w, .bool, .bits w, .bool] GOuter baseArg hBase, rfl⟩, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  refine ⟨?_, checkJumpPair rfl
    (checkArgs_shiftTupAbove_pre [i64, .bits w, .bool, .bits w, .bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_pairIvIdx w tAcc ivIsSecond [] G5,
    by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, hWideBody⟩, ?_⟩
  dsimp only [pushTypes]; rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hIv1 := checkArg_pairIvIdx_off w tAcc ivIsSecond [.bool] G5
    (pairIvIdx 0 ivIsSecond + 1) (by simp; omega)
  have hBnd8 := checkArg_tArgShift_pair w tAcc ivIsSecond [.bool]
    [i64, .bits w, .bool, .bits w, .bool] GOuter bnd rfl hBnd
  refine ⟨⟨by simpa [G5] using hIv1, by simpa [G5] using hBnd8⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hIv2 := checkArg_pairIvIdx_off w tAcc ivIsSecond [.bool, .bool] G5
    (pairIvIdx 0 ivIsSecond + 2) (by simp; omega)
  have hAcc2 := checkArg_pairAccIdx_off w tAcc ivIsSecond [.bool, .bool] G5
    (pairAccIdx 0 ivIsSecond + 2) (by simp; omega)
  have hPair := checkArgs_mkPairTup w tAcc ivIsSecond
    (by simpa [G5, pushTypes] using hIv2) (by simpa [G5, pushTypes] using hAcc2)
  exact ⟨⟨rfl, checkJumpPair rfl hPair⟩, checkJumpPair rfl hPair⟩

private theorem wfCheck_load4Contig {rs : List Ty} {GRest GTail : List Ty}
    {D : List (List Ty)} {k4 : TFlat rs}
    (hk4 : k4.wfCheck (([i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest) ++ GTail) D = true) :
    TFlat.wfCheck ((i64 :: GRest) ++ GTail) D
      (.load i32 (.var 0) (.let_ (op2 (.add i64) (.var 1) (.imm 4#64))
        (.load i32 (.var 0) (.let_ (op2 (.add i64) (.var 3) (.imm 8#64))
          (.load i32 (.var 0) (.let_ (op2 (.add i64) (.var 5) (.imm 12#64))
            (.load i32 (.var 0) k4))))))) = true := by
  have hAdd : ∀ {G : List Ty} {n : Nat} (c : BitVec 64), listGet? G n = some i64 →
      checkArgs G (op2 (.add i64) (.var n) (.imm c)).args = true := fun _ h => by
    delta op2; dsimp only; rw [checkArgs_pair_eq, Bool.and_eq_true]
    exact ⟨checkArg_var_of_listGet? h, rfl⟩
  simp only [List.cons_append, wfCheck_load_eq, wfCheck_let_eq, pushTypes, Bool.and_eq_true]
  exact ⟨checkArg_var0 _ _, hAdd _ rfl, checkArg_var0 _ _, hAdd _ rfl, checkArg_var0 _ _,
    hAdd _ rfl, checkArg_var0 _ _, by simpa [List.append_assoc] using hk4⟩

private theorem tArgShift_add (a b : Nat) {t : Ty} (x : Arg K t) :
    tArgShift a (tArgShift b x) = tArgShift (a + b) x := by
  cases x with
  | imm _ => rfl
  | var idx => dsimp only [K] at idx; delta tArgShift shiftArgAbove; dsimp only
               exact congrArg Arg.var (by ac_rfl)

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
  delta mkScan4Wrapper; dsimp only
  let sig := pairSig 32 .bool ivIsSecond
  let G5Pre : List Ty := [i64, i32, .bool, i32, .bool]
  let G5 : List Ty := G5Pre ++ GOuter
  let DWb : List (List Ty) := sig :: sig :: sig :: DOuter
  refine wfCheck_countedWrapperEntry (u := 4) hBody hInit hBnd
    (wfCheck_hoistBaseWideLoop4 hInit hBnd hBase ?_)
  have hCore : ∀ (GRest : List Ty),
      (let d3 := (i64 :: GRest).length + 7
       let tgt := tArgShift (d3 + 7) sp.target
       let hitBlk : TFlat rs :=
         if sp.isLt then
           .jump (ts := sig) 3
             (mkPairTup 32 .bool ivIsSecond (tArgShift (d3 + 7) sp.bound) (.imm true))
         else
           .let_ (op2 (.add i32) (.var (d3 + pairIvIdx 0 ivIsSecond)) (.imm 4#32))
             (.jump (ts := sig) 1 (mkPairTup 32 .bool ivIsSecond (.var 0) (.imm true)))
       let miss : TFlat rs :=
         .let_ (op2 (.add i32) (.var (d3 + 4 + pairIvIdx 0 ivIsSecond)) (.imm 4#32))
           (.jump (ts := sig) 1
             (mkPairTup 32 .bool ivIsSecond (.var 0) (.var (d3 + 5 + pairAccIdx 0 ivIsSecond))))
       let cmpChain : TFlat rs :=
         .let_ (op2 (.eq i32) (.var 6) tgt) (.jnz (.var 0) (.jump (ts := []) 0 ())
           (.let_ (op2 (.eq i32) (.var 5) (tArgShift 1 tgt)) (.jnz (.var 0) (.jump (ts := []) 0 ())
             (.let_ (op2 (.eq i32) (.var 4) (tArgShift 2 tgt))
               (.jnz (.var 0) (.jump (ts := []) 0 ())
                 (.let_ (op2 (.eq i32) (.var 3) (tArgShift 3 tgt))
                   (.jnz (.var 0) (.jump (ts := []) 0 ()) miss)))))))
       TFlat.wfCheck (([i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest) ++ pushTypes sig G5) DWb
         (.group (sig := [[]]) (.cons hitBlk .nil) cmpChain)) = true := by
    intro GRest
    rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
    let G3 : List Ty := [i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest
    have hShO : ∀ (extra : List Ty) {t : Ty} (a : Arg K t), checkArg GOuter t a = true →
        checkArg ((extra ++ G3) ++ pushTypes sig G5) t
          (tArgShift (extra.length + ((i64 :: GRest).length + 7 + 7)) a) = true :=
      fun extra _ a ha => checkArg_tArgShift_pair 32 .bool ivIsSecond (extra ++ G3) G5Pre GOuter a
        (by simp [G3, G5Pre]; omega) ha
    have hTgtWf : ∀ (extra : List Ty), checkArg (extra ++ G3 ++ pushTypes sig G5) i32
        (tArgShift extra.length (tArgShift ((i64 :: GRest).length + 7 + 7) sp.target)) = true :=
      fun extra => by rw [tArgShift_add]; simpa [List.append_assoc] using hShO extra sp.target hTgt
    constructor
    · cases sp.isLt with
      | true =>
        simp only [↓reduceIte, pushTypes]
        refine checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond ?_ rfl)
        simpa [G3, List.append_assoc] using hShO [] sp.bound hBnd
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pushTypes, wfCheck_let_eq]
        dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
        have hIv3 := checkArg_pairIvIdx_off 32 .bool ivIsSecond G3 G5
          ((i64 :: GRest).length + 7 + pairIvIdx 0 ivIsSecond) (by simp [G3])
        exact ⟨⟨by simpa [G3, List.append_assoc] using hIv3, rfl⟩,
          checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond (checkArg_var0 _ _) rfl)⟩
    · have hCmpStep : ∀ (extra : List Ty) {idx : Nat} {tgtArg : Arg K i32} {kNext : TFlat rs},
          listGet? (extra ++ (G3 ++ pushTypes sig G5)) idx = some i32 →
          checkArg (extra ++ G3 ++ pushTypes sig G5) i32 tgtArg = true →
          kNext.wfCheck ((Ty.bool :: extra) ++ (G3 ++ pushTypes sig G5)) ([] :: DWb) = true →
          TFlat.wfCheck (extra ++ (G3 ++ pushTypes sig G5)) ([] :: DWb)
            (.let_ (op2 (.eq i32) (.var idx) tgtArg)
              (.jnz (.var 0) (.jump (ts := []) 0 ()) kNext)) = true := by
        intro extra idx tgtArg kNext hIdx hTg hkN
        rw [wfCheck_let_eq]; dsimp only [op2]
        rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨checkArg_var_of_listGet? hIdx, by simpa [List.append_assoc] using hTg⟩, ?_⟩
        rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨rfl, checkJumpPair rfl rfl⟩, by simpa [pushTypes, List.cons_append] using hkN⟩
      refine hCmpStep [] (idx := 6) rfl (by simpa using hShO [] sp.target hTgt)
        (hCmpStep [.bool] (idx := 5) rfl (hTgtWf [.bool])
          (hCmpStep [.bool, .bool] (idx := 4) rfl (hTgtWf [.bool, .bool])
            (hCmpStep [.bool, .bool, .bool] (idx := 3) rfl (hTgtWf [.bool, .bool, .bool]) ?_)))
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hIvM := checkArg_pairIvIdx_off 32 .bool ivIsSecond
        ([.bool, .bool, .bool, .bool] ++ G3) G5
        ((i64 :: GRest).length + 7 + 4 + pairIvIdx 0 ivIsSecond) (by simp [G3])
      have hAccM := checkArg_pairAccIdx_off 32 .bool ivIsSecond
        ([i32, .bool, .bool, .bool, .bool] ++ G3) G5
        ((i64 :: GRest).length + 7 + 5 + pairAccIdx 0 ivIsSecond) (by simp [G3])
      exact ⟨⟨by simpa [G3, List.append_assoc] using hIvM, rfl⟩,
        checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond (checkArg_var0 _ _)
          (by simpa [G3, List.append_assoc] using hAccM))⟩
  have hIv1 := checkArg_pairIvIdx_off 32 .bool ivIsSecond [.bool] G5
    (pairIvIdx 0 ivIsSecond + 1) (by simp; omega)
  rw [wfCheck_let_eq]; dsimp only [op1]; rw [checkArgs_singleton_eq, Bool.and_eq_true]
  refine ⟨by simpa [G5, G5Pre] using hIv1, ?_⟩
  cases hOffEq : sp.off? with
  | none =>
    simp only [wfCheck_let_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨checkArg_var0 _ _, rfl⟩,
      ⟨by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩,
      wfCheck_load4Contig (hCore [i64, i64, .bool])⟩
  | some off =>
    have hOff9 := checkArg_tArgShift_pair 32 .bool ivIsSecond [i64, .bool] G5Pre GOuter off rfl
      (hOff off hOffEq)
    simp only [wfCheck_let_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨checkArg_var0 _ _, by simpa [G5, G5Pre] using hOff9⟩, ⟨checkArg_var0 _ _, rfl⟩,
      ⟨by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩,
      wfCheck_load4Contig (hCore [i64, i64, i64, .bool])⟩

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
  delta mkPrefixSum4Wrapper; dsimp only
  let sig := pairSig 64 i32 ivIsSecond
  let G5Pre : List Ty := [i64, i64, .bool, i64, .bool]
  let G5 : List Ty := G5Pre ++ GOuter
  let DWb : List (List Ty) := sig :: sig :: sig :: DOuter
  refine wfCheck_countedWrapperEntry (u := 4) hBody hInit hBnd
    (wfCheck_hoistBaseWideLoop4 hInit hBnd hBase ?_)
  have hCore : ∀ (GRest : List Ty),
      (let d2 := (i64 :: GRest).length
       TFlat.wfCheck (rs := rs)
         (([i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest) ++ pushTypes sig G5) DWb
         (.let_ (op2 (.add i32) (.var (d2 + 7 + pairAccIdx 0 ivIsSecond)) (.var 6))
           (.let_ (op2 (.add i32) (.var 0) (.var 5))
             (.let_ (op2 (.add i32) (.var 0) (.var 4))
               (.let_ (op2 (.add i32) (.var 0) (.var 3))
                 (.store (t := i32) (.var (d2 + 11 + pairAccIdx 0 ivIsSecond)) (.var 11)
                   (.store (t := i32) (.var 3) (.var 9)
                     (.store (t := i32) (.var 2) (.var 7)
                       (.store (t := i32) (.var 1) (.var 5)
                         (.let_ (op2 (.add i64) (.var (d2 + 11 + pairIvIdx 0 ivIsSecond))
                             (.imm 4#64))
                           (.jump (ts := sig) 0
                             (mkPairTup 64 i32 ivIsSecond (.var 0) (.var 1))))))))))))) = true := by
    intro GRest
    let G7 : List Ty := [i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest
    let G11 : List Ty := [i32, i32, i32, i32] ++ G7
    have hAcc7 := checkArg_pairAccIdx_off 64 i32 ivIsSecond G7 G5
      ((i64 :: GRest).length + 7 + pairAccIdx 0 ivIsSecond) (by simp [G7])
    have hAcc11 := checkArg_pairAccIdx_off 64 i32 ivIsSecond G11 G5
      ((i64 :: GRest).length + 11 + pairAccIdx 0 ivIsSecond) (by simp [G11, G7])
    have hIv11 := checkArg_pairIvIdx_off 64 i32 ivIsSecond G11 G5
      ((i64 :: GRest).length + 11 + pairIvIdx 0 ivIsSecond) (by simp [G11, G7])
    simp only [wfCheck_let_eq, wfCheck_store_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by simpa [G7, List.append_assoc] using hAcc7, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var0 _ _, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var0 _ _, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var0 _ _, checkArg_var_of_listGet? rfl⟩,
      ⟨by simpa [G11, G7, List.append_assoc] using hAcc11, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩,
      ⟨by simpa [G11, G7, List.append_assoc] using hIv11, rfl⟩,
      checkJumpPair rfl (checkArgs_mkPairTup 64 i32 ivIsSecond
        (checkArg_var0 _ _) (checkArg_var_of_listGet? rfl))⟩
  have hIv1 := checkArg_pairIvIdx_off 64 i32 ivIsSecond [.bool] G5
    (pairIvIdx 0 ivIsSecond + 1) (by simp; omega)
  cases hOffEq : sp.off? with
  | none =>
    simp only [wfCheck_let_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by simpa [G5, G5Pre] using hIv1, rfl⟩,
      ⟨by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩,
      wfCheck_load4Contig (hCore [i64, .bool])⟩
  | some off =>
    have hOff8 := checkArg_tArgShift_pair 64 i32 ivIsSecond [.bool] G5Pre GOuter off rfl
      (hOff off hOffEq)
    simp only [wfCheck_let_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by simpa [G5, G5Pre] using hIv1, by simpa [G5, G5Pre] using hOff8⟩,
      ⟨checkArg_var0 _ _, rfl⟩,
      ⟨by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩,
      wfCheck_load4Contig (hCore [i64, i64, .bool])⟩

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
  delta mkUnrollWrapper2; dsimp only
  let sig := pairSig w tAcc ivIsSecond
  let t0 := if ivIsSecond then tAcc else .bits w
  let t1 := if ivIsSecond then .bits w else tAcc
  have hSigEq : sig = [t0, t1] := by cases ivIsSecond <;> rfl
  refine wfCheck_countedWrapperEntry hBody hInit hBnd ?_
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  let G4Pre : List Ty := [.bits w, .bool, .bits w, .bool]
  let G4 : List Ty := G4Pre ++ GOuter
  let DWb : List (List Ty) := sig :: sig :: sig :: DOuter
  refine ⟨?_, checkJumpPair rfl (checkArgs_shiftTupAbove_pre G4Pre GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_pairIvIdx w tAcc ivIsSecond [] G4,
    by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hPush : pushTypes sig G4 = t1 :: t0 :: G4 := by rw [hSigEq]; rfl
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · change TFlat.wfCheck (Ty.bool :: pushTypes sig G4) DWb _ = true
    rw [hPush, wfCheck_let_eq]; dsimp only [op1]; rw [checkArgs_singleton_eq, Bool.and_eq_true]
    refine ⟨checkArg_var_of_listGet? rfl, ?_⟩
    rw [wfCheck_let_eq]; dsimp only [op1]; rw [checkArgs_singleton_eq, Bool.and_eq_true]
    refine ⟨checkArg_var_of_listGet? rfl, ?_⟩
    have hSh := wfCheck_shiftTFlat [t1, t0] [Ty.bool, t1, t0, .bits w, Ty.bool, .bits w, Ty.bool]
      GOuter DWb (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)
    have hPushOut : pushTypes sig GOuter = t1 :: t0 :: GOuter := by rw [hSigEq]; rfl
    rw [hPushOut] at hChain; simpa [G4, G4Pre, pushTypes, List.append_assoc] using hSh.trans hChain
  · change TFlat.wfCheck (Ty.bool :: pushTypes sig G4) DWb _ = true
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hIv1 := checkArg_pairIvIdx_off w tAcc ivIsSecond [.bool] G4
      (pairIvIdx 0 ivIsSecond + 1) (by simp; omega)
    have hBnd7 := checkArg_tArgShift_pair w tAcc ivIsSecond [.bool] G4Pre GOuter bnd rfl hBnd
    refine ⟨⟨hIv1, hBnd7⟩, ?_⟩
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]; dsimp only [pushTypes]; rw [hPush]
    have hPair : checkArgs (ts := [t0, t1]) (Ty.bool :: Ty.bool :: t1 :: t0 :: G4)
        (.var 3, .var 2, ()) = true := by
      rw [checkArgs_pair_eq, Bool.and_eq_true]
      exact ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩
    exact ⟨⟨rfl, checkJumpPair (by dsimp only [DWb, listGet?]; rw [hSigEq]) hPair⟩,
      checkJumpPair (by dsimp only [DWb, listGet?]; rw [hSigEq]) hPair⟩

/-! ### Top-Level Unroller Elimination & WF Lemmas -/

private theorem sc_list1 {α : Type} {xs : List Ty} {f : Ty → List Ty → Option α} {v : α}
    (h : ZeroPeelAffine.evalSymAff._sparseCasesOn_1 (motive := fun _ => Option α) xs f
      (fun _ => none) = some v) : ∃ hd tl, xs = hd :: tl ∧ f hd tl = some v := by
  cases xs with | nil => cases h | cons hd tl => exact ⟨hd, tl, rfl, h⟩
private theorem sc_list_nil {α : Type} {xs : List Ty} {x : Option α} {v : α}
    (h : ZeroPeelAffine.evalSymAff._sparseCasesOn_2 (motive := fun _ => Option α) xs x
      (fun _ => none) = some v) : xs = [] ∧ x = some v := by
  cases xs with | nil => exact ⟨rfl, h⟩ | cons _ _ => cases h
private theorem sc_ty_bits {α : Type} {t : Ty} {f : Nat → Option α} {v : α}
    (h : ZeroPeelAffine.argToSymAff._sparseCasesOn_1 (motive := fun _ => Option α) t f
      (fun _ => none) = some v) : ∃ n, t = .bits n ∧ f n = some v := by
  cases t with | bits n => exact ⟨n, rfl, h⟩ | _ => cases h
private theorem sc_tflat_jump {α : Type} {rs : List Ty} {k : TFlat rs}
    {f : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → Option α} {v : α}
    (h : ZeroPeelAffine.widenAffine._sparseCasesOn_7 (motive_1 := fun _ => Option α) k f
      (fun _ => none) = some v) : ∃ ts j args, k = .jump (ts := ts) j args ∧ f j args = some v := by
  cases k with | jump j args => exact ⟨_, j, args, rfl, h⟩ | _ => cases h
private theorem sc_list1_dep {β : List Ty → Type} {α : Type} {xs : List Ty} {x : β xs}
    {f : ∀ (hd : Ty) (tl : List Ty), β (hd :: tl) → Option α} {v : α}
    (h : ZeroPeelAffine.evalSymAff._sparseCasesOn_1 (motive := fun l => β l → Option α) xs f
      (fun _ _ => none) x = some v) :
    ∃ (hd : Ty) (tl : List Ty) (x' : β (hd :: tl)),
      xs = hd :: tl ∧ HEq x x' ∧ f hd tl x' = some v := by
  cases xs with | nil => cases h | cons hd tl => exact ⟨hd, tl, x, rfl, HEq.rfl, h⟩
private theorem sc_list_nil_dep {β : List Ty → Type} {α : Type} {xs : List Ty} {x : β xs}
    {f : β [] → Option α} {v : α}
    (h : ZeroPeelAffine.evalSymAff._sparseCasesOn_2 (motive := fun l => β l → Option α) xs f
      (fun _ _ => none) x = some v) : ∃ (x' : β []), xs = [] ∧ HEq x x' ∧ f x' = some v := by
  cases xs with | nil => exact ⟨x, rfl, HEq.rfl, h⟩ | cons _ _ => cases h
private theorem sc_ty_bits_dep {β : Ty → Type} {α : Type} {t : Ty} {x : β t}
    {f : ∀ n, β (.bits n) → Option α} {v : α}
    (h : ZeroPeelAffine.argToSymAff._sparseCasesOn_1 (motive := fun t => β t → Option α) t f
      (fun _ _ => none) x = some v) :
    ∃ (n : Nat) (x' : β (.bits n)), t = .bits n ∧ HEq x x' ∧ f n x' = some v := by
  cases t with | bits n => exact ⟨n, x, rfl, HEq.rfl, h⟩ | _ => cases h

private theorem scan4_match3_elim {α : Type} {rs : List Ty} {ts0 : List Ty} {k : TFlat rs}
    {fT : Tup (Arg K) [.bool, .bits 32] → Option α}
    {fF : Tup (Arg K) [.bits 32, .bool] → Option α} {out : α}
    (hu : unrollScan4Single.match_3 (fun _ _ => Option α) ts0 k fT fF (fun _ _ => none) =
      some out) :
    (∃ args, ts0 = [.bool, i32] ∧ k = .jump (ts := [.bool, i32]) 0 args ∧ fT args = some out) ∨
    (∃ args, ts0 = [i32, .bool] ∧ k = .jump (ts := [i32, .bool]) 0 args ∧ fF args = some out) := by
  delta unrollScan4Single.match_3 at hu
  obtain ⟨t0, ts1, rfl, h1⟩ := sc_list1 hu; clear hu
  cases t0 with
  | bool =>
    dsimp only at h1; obtain ⟨t1, ts2, rfl, h2⟩ := sc_list1 h1; clear h1
    obtain ⟨w1, rfl, h3⟩ := sc_ty_bits h2; clear h2
    if hw1 : w1 = 32 then
      subst hw1; rw [dite_eq_left rfl] at h3; dsimp only at h3
      obtain ⟨rfl, h4⟩ := sc_list_nil h3; clear h3
      obtain ⟨tsJ, j, args, rfl, h5⟩ := sc_tflat_jump h4; clear h4
      obtain ⟨j0, js1, args1, rfl, hE1, h6⟩ := sc_list1_dep h5; clear h5; cases hE1
      rcases args1 with ⟨a0, rest⟩
      cases j0 with
      | bool =>
        obtain ⟨j1, js2, args2, rfl, hE2, h7⟩ :=
          sc_list1_dep (β := fun l => Tup (Arg K) (.bool :: l)) (x := (a0, rest)) h6
        clear h6; cases hE2
        obtain ⟨wj1, args3, rfl, hE3, h8⟩ :=
          sc_ty_bits_dep (β := fun t => Tup (Arg K) (.bool :: t :: js2)) h7; clear h7; cases hE3
        if hwj1 : wj1 = 32 then
          subst hwj1; rw [dite_eq_left rfl] at h8; dsimp only at h8
          obtain ⟨_, rfl, hE4, h9⟩ :=
            sc_list_nil_dep (β := fun l => Tup (Arg K) (.bool :: .bits 32 :: l)) h8
          clear h8; cases hE4
          cases j with
          | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h9; cases h9
          | zero => rw [dite_eq_left rfl] at h9; exact Or.inl ⟨_, rfl, rfl, h9⟩
        else rw [dite_eq_right hwj1] at h8; cases h8
      | _ => cases h6
    else rw [dite_eq_right hw1] at h3; cases h3
  | bits w0 =>
    delta unrollScan4Single._sparseCasesOn_3 at h1; dsimp only at h1
    if hw0 : w0 = 32 then
      subst hw0; rw [dite_eq_left rfl] at h1; dsimp only at h1
      obtain ⟨t1, ts2, rfl, h2⟩ := sc_list1 h1; clear h1
      cases t1 with
      | bool =>
        obtain ⟨rfl, h3⟩ := sc_list_nil h2; clear h2
        obtain ⟨tsJ, j, args, rfl, h4⟩ := sc_tflat_jump h3; clear h3
        obtain ⟨j0, js1, args1, rfl, hE1, h5⟩ := sc_list1_dep h4; clear h4; cases hE1
        obtain ⟨wj0, args2, rfl, hE2, h6⟩ :=
          sc_ty_bits_dep (β := fun t => Tup (Arg K) (t :: js1)) h5; clear h5; cases hE2
        if hwj0 : wj0 = 32 then
          subst hwj0; rw [dite_eq_left rfl] at h6; dsimp only at h6
          obtain ⟨j1, js2, args3, rfl, hE3, h7⟩ :=
            sc_list1_dep (β := fun l => Tup (Arg K) (.bits 32 :: l)) h6
          clear h6; cases hE3; rcases args3 with ⟨_, a1, rest2⟩
          cases j1 with
          | bool =>
            obtain ⟨_, rfl, hE4, h8⟩ :=
              sc_list_nil_dep (β := fun l => Tup (Arg K) (.bits 32 :: .bool :: l)) h7
            clear h7; cases hE4
            cases j with
            | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h8; cases h8
            | zero => rw [dite_eq_left rfl] at h8; exact Or.inr ⟨_, rfl, rfl, h8⟩
          | _ => cases h7
        else rw [dite_eq_right hwj0] at h6; cases h6
      | _ => cases h2
    else rw [dite_eq_right hw0] at h1; cases h1
  | _ => cases h1

public theorem unrollScan4Single_elim {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {body k out : TFlat rs} (hu : unrollScan4Single unrollN flsJ0 ts0 body k = some out) :
    4 ≤ unrollN ∧ unrollN ≤ 64 ∧ flsJ0 = 0 ∧
      ∃ (ivIsSecond : Bool) (initArgs : Tup (Arg K) (pairSig 32 .bool ivIsSecond)) (sp : Scan4Spec),
        ts0 = pairSig 32 .bool ivIsSecond ∧
        k = .jump (ts := pairSig 32 .bool ivIsSecond) 0 initArgs ∧
        matchScan4Body ivIsSecond #[] body = some sp ∧
        out = mkScan4Wrapper ivIsSecond initArgs sp body := by
  delta unrollScan4Single at hu
  cases hCond : (decide (unrollN < 4) || decide (unrollN > 64) || decide (flsJ0 > 0)) <;>
    rw [hCond] at hu
  · rw [ite_eq_right Bool.false_ne_true] at hu
    have hB : 4 ≤ unrollN ∧ unrollN ≤ 64 ∧ flsJ0 = 0 := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hCond
      exact ⟨by omega, by omega, by omega⟩
    rcases scan4_match3_elim hu with ⟨args, rfl, rfl, hf⟩ | ⟨args, rfl, rfl, hf⟩
    · cases hm : matchScan4Body true #[] body with
      | none => rw [hm] at hf; cases hf
      | some sp =>
        rw [hm] at hf; cases hf; exact ⟨hB.1, hB.2.1, hB.2.2, true, args, sp, rfl, rfl, hm, rfl⟩
    · cases hm : matchScan4Body false #[] body with
      | none => rw [hm] at hf; cases hf
      | some sp =>
        rw [hm] at hf; cases hf; exact ⟨hB.1, hB.2.1, hB.2.2, false, args, sp, rfl, rfl, hm, rfl⟩
  · cases hu

private theorem prefixSum4_match3_elim {α : Type} {rs : List Ty} {ts0 : List Ty} {k : TFlat rs}
    {fF : Tup (Arg K) [.bits 64, .bits 32] → Option α}
    {fT : Tup (Arg K) [.bits 32, .bits 64] → Option α} {out : α}
    (hu : unrollPrefixSum4Single.match_3 (fun _ _ => Option α) ts0 k fF fT (fun _ _ => none) =
      some out) :
    (∃ args, ts0 = [i64, i32] ∧ k = .jump (ts := [i64, i32]) 0 args ∧ fF args = some out) ∨
    (∃ args, ts0 = [i32, i64] ∧ k = .jump (ts := [i32, i64]) 0 args ∧ fT args = some out) := by
  delta unrollPrefixSum4Single.match_3 at hu
  obtain ⟨t0, ts1, rfl, h1⟩ := sc_list1 hu; clear hu
  obtain ⟨w0, rfl, h2⟩ := sc_ty_bits h1; clear h1
  if h64 : w0 = 64 then
    subst h64; rw [dite_eq_left rfl] at h2; dsimp only at h2
    obtain ⟨t1, ts2, rfl, h3⟩ := sc_list1 h2; clear h2
    obtain ⟨w1, rfl, h4⟩ := sc_ty_bits h3; clear h3
    if h32 : w1 = 32 then
      subst h32; rw [dite_eq_left rfl] at h4; dsimp only at h4
      obtain ⟨rfl, h5⟩ := sc_list_nil h4; clear h4
      obtain ⟨tsJ, j, args, rfl, h6⟩ := sc_tflat_jump h5; clear h5
      obtain ⟨j0, js1, args1, rfl, hE1, h7⟩ := sc_list1_dep h6; clear h6; cases hE1
      obtain ⟨wj0, args2, rfl, hE2, h8⟩ :=
        sc_ty_bits_dep (β := fun t => Tup (Arg K) (t :: js1)) h7; clear h7; cases hE2
      if hj0 : wj0 = 64 then
        subst hj0; rw [dite_eq_left rfl] at h8; dsimp only at h8
        obtain ⟨j1, js2, args3, rfl, hE3, h9⟩ :=
          sc_list1_dep (β := fun l => Tup (Arg K) (.bits 64 :: l)) h8; clear h8; cases hE3
        obtain ⟨wj1, args4, rfl, hE4, h10⟩ :=
          sc_ty_bits_dep (β := fun t => Tup (Arg K) (.bits 64 :: t :: js2)) h9; clear h9; cases hE4
        if hj1 : wj1 = 32 then
          subst hj1; rw [dite_eq_left rfl] at h10; dsimp only at h10
          obtain ⟨argsF, rfl, hE5, h11⟩ :=
            sc_list_nil_dep (β := fun l => Tup (Arg K) (.bits 64 :: .bits 32 :: l)) h10
          clear h10; cases hE5
          cases j with
          | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h11; cases h11
          | zero => rw [dite_eq_left rfl] at h11; exact Or.inl ⟨argsF, rfl, rfl, h11⟩
        else rw [dite_eq_right hj1] at h10; cases h10
      else rw [dite_eq_right hj0] at h8; cases h8
    else rw [dite_eq_right h32] at h4; cases h4
  else
    rw [dite_eq_right h64] at h2
    if h32 : w0 = 32 then
      subst h32; rw [dite_eq_left rfl] at h2; dsimp only at h2
      obtain ⟨t1, ts2, rfl, h3⟩ := sc_list1 h2; clear h2
      obtain ⟨w1, rfl, h4⟩ := sc_ty_bits h3; clear h3
      if h1_64 : w1 = 64 then
        subst h1_64; rw [dite_eq_left rfl] at h4; dsimp only at h4
        obtain ⟨rfl, h5⟩ := sc_list_nil h4; clear h4
        obtain ⟨tsJ, j, args, rfl, h6⟩ := sc_tflat_jump h5; clear h5
        obtain ⟨j0, js1, args1, rfl, hE1, h7⟩ := sc_list1_dep h6; clear h6; cases hE1
        obtain ⟨wj0, args2, rfl, hE2, h8⟩ :=
          sc_ty_bits_dep (β := fun t => Tup (Arg K) (t :: js1)) h7; clear h7; cases hE2
        if hj0 : wj0 = 32 then
          subst hj0; rw [dite_eq_left rfl] at h8; dsimp only at h8
          obtain ⟨j1, js2, args3, rfl, hE3, h9⟩ :=
            sc_list1_dep (β := fun l => Tup (Arg K) (.bits 32 :: l)) h8; clear h8; cases hE3
          obtain ⟨wj1, args4, rfl, hE4, h10⟩ :=
            sc_ty_bits_dep (β := fun t => Tup (Arg K) (.bits 32 :: t :: js2)) h9
          clear h9; cases hE4
          if hj1 : wj1 = 64 then
            subst hj1; rw [dite_eq_left rfl] at h10; dsimp only at h10
            obtain ⟨argsF, rfl, hE5, h11⟩ :=
              sc_list_nil_dep (β := fun l => Tup (Arg K) (.bits 32 :: .bits 64 :: l)) h10
            clear h10; cases hE5
            cases j with
            | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h11; cases h11
            | zero => rw [dite_eq_left rfl] at h11; exact Or.inr ⟨argsF, rfl, rfl, h11⟩
          else rw [dite_eq_right hj1] at h10; cases h10
        else rw [dite_eq_right hj0] at h8; cases h8
      else rw [dite_eq_right h1_64] at h4; cases h4
    else rw [dite_eq_right h32] at h2; cases h2

public theorem unrollPrefixSum4Single_elim {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {body k out : TFlat rs} (hu : unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some out) :
    4 ≤ unrollN ∧ unrollN ≤ 64 ∧ flsJ0 = 0 ∧
      ∃ (ivIsSecond : Bool) (initArgs : Tup (Arg K) (pairSig 64 i32 ivIsSecond))
        (sp : PrefixSum4Spec),
        ts0 = pairSig 64 i32 ivIsSecond ∧
        k = .jump (ts := pairSig 64 i32 ivIsSecond) 0 initArgs ∧
        matchPrefixSum4Body ivIsSecond #[] body = some sp ∧
        out = mkPrefixSum4Wrapper ivIsSecond initArgs sp body := by
  delta unrollPrefixSum4Single at hu
  cases hCond : (decide (unrollN < 4) || decide (unrollN > 64) || decide (flsJ0 > 0)) <;>
    rw [hCond] at hu
  · rw [ite_eq_right Bool.false_ne_true] at hu
    have hB : 4 ≤ unrollN ∧ unrollN ≤ 64 ∧ flsJ0 = 0 := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hCond
      exact ⟨by omega, by omega, by omega⟩
    rcases prefixSum4_match3_elim hu with ⟨args, rfl, rfl, hf⟩ | ⟨args, rfl, rfl, hf⟩
    · cases hm : matchPrefixSum4Body false #[] body with
      | none => rw [hm] at hf; cases hf
      | some sp =>
        rw [hm] at hf; cases hf; exact ⟨hB.1, hB.2.1, hB.2.2, false, args, sp, rfl, rfl, hm, rfl⟩
    · cases hm : matchPrefixSum4Body true #[] body with
      | none => rw [hm] at hf; cases hf
      | some sp =>
        rw [hm] at hf; cases hf; exact ⟨hB.1, hB.2.1, hB.2.2, true, args, sp, rfl, rfl, hm, rfl⟩
  · cases hu

public theorem tryUnroll2Arms_elim {rs : List Ty} {t0 t1 : Ty}
    {initArgs : Tup (Arg K) [t0, t1]} {body out : TFlat rs} {u : Nat}
    (hu : tryUnroll2Arms t0 t1 initArgs body u = some out) {P : Prop}
    (h32F : ∀ (args : Tup (Arg K) [i32, t1]) (isLt : Bool) (bnd : Arg K i32),
      t0 = i32 → HEq initArgs args →
      matchCountedBody2 true false t1 #[] body = some (.b32 isLt bnd) →
      out = mkUnrollWrapper2 32 t1 false isLt args bnd body u → P)
    (h64F : ∀ (args : Tup (Arg K) [i64, t1]) (isLt : Bool) (bnd : Arg K i64),
      t0 = i64 → HEq initArgs args →
      matchCountedBody2 false false t1 #[] body = some (.b64 isLt bnd) →
      out = mkUnrollWrapper2 64 t1 false isLt args bnd body u → P)
    (h32T : ∀ (args : Tup (Arg K) [t0, i32]) (isLt : Bool) (bnd : Arg K i32),
      t1 = i32 → HEq initArgs args →
      matchCountedBody2 true true t0 #[] body = some (.b32 isLt bnd) →
      out = mkUnrollWrapper2 32 t0 true isLt args bnd body u → P)
    (h64T : ∀ (args : Tup (Arg K) [t0, i64]) (isLt : Bool) (bnd : Arg K i64),
      t1 = i64 → HEq initArgs args →
      matchCountedBody2 false true t0 #[] body = some (.b64 isLt bnd) →
      out = mkUnrollWrapper2 64 t0 true isLt args bnd body u → P) : P := by
  rcases initArgs with ⟨a0, a1, ⟨⟩⟩
  have hSplit : ∀ (o0 o1 : Option (TFlat rs)),
      tryUnroll2Arms.match_11 (fun _ => Option (TFlat rs)) o0 (fun g => some g) (fun _ => o1) =
        some out → o0 = some out ∨ o1 = some out :=
    fun o0 _ h => by cases o0 with | none => exact Or.inr h | some _ => exact Or.inl h
  delta tryUnroll2Arms at hu
  rcases hSplit _ _ hu with h0 | h1
  · delta tryUnroll2Arms.match_1 tryUnroll2Arms.match_4 tryUnroll2Arms.match_7
      tryUnroll2Arms._sparseCasesOn_1 tryUnroll2Arms._sparseCasesOn_4
      ZeroPeelAffine.argToSymAff._sparseCasesOn_1
      ZeroPeelAffine.matchAddrU32._sparseCasesOn_1 at h0
    cases t0 with
    | bits w0 =>
      dsimp only at h0
      if h32 : w0 = 32 then
        subst h32; rw [dite_eq_left rfl] at h0
        cases hm : matchCountedBody2 true false t1 #[] body <;> rw [hm] at h0
        case none => cases h0
        case some fb => cases fb <;> cases h0; exact h32F (a0, a1, ()) _ _ rfl HEq.rfl hm rfl
      else
        rw [dite_eq_right h32] at h0
        if h64 : w0 = 64 then
          subst h64; rw [dite_eq_left rfl] at h0
          cases hm : matchCountedBody2 false false t1 #[] body <;> rw [hm] at h0
          case none => cases h0
          case some fb => cases fb <;> cases h0; exact h64F (a0, a1, ()) _ _ rfl HEq.rfl hm rfl
        else rw [dite_eq_right h64] at h0; cases h0
    | _ => cases h0
  · delta tryUnroll2Arms.match_1 tryUnroll2Arms.match_4 tryUnroll2Arms.match_7
      tryUnroll2Arms.match_9 tryUnroll2Arms._sparseCasesOn_1 tryUnroll2Arms._sparseCasesOn_4
      ZeroPeelAffine.argToSymAff._sparseCasesOn_1
      ZeroPeelAffine.matchAddrU32._sparseCasesOn_1 at h1
    cases t1 with
    | bits w1 =>
      dsimp only at h1
      if h32 : w1 = 32 then
        subst h32; rw [dite_eq_left rfl] at h1
        cases hm : matchCountedBody2 true true t0 #[] body <;> rw [hm] at h1
        case none => cases h1
        case some fb => cases fb <;> cases h1; exact h32T (a0, a1, ()) _ _ rfl HEq.rfl hm rfl
      else
        rw [dite_eq_right h32] at h1
        if h64 : w1 = 64 then
          subst h64; rw [dite_eq_left rfl] at h1
          cases hm : matchCountedBody2 false true t0 #[] body <;> rw [hm] at h1
          case none => cases h1
          case some fb => cases fb <;> cases h1; exact h64T (a0, a1, ()) _ _ rfl HEq.rfl hm rfl
        else rw [dite_eq_right h64] at h1; cases h1
    | _ => cases h1

public theorem unrollCounted2Single_elim {unrollN sz loops jnz flsJ0 : Nat}
    {hasSt hasInd : Bool} {rs ts0 : List Ty} {body k out : TFlat rs}
    (hu : unrollCounted2Single unrollN sz loops jnz flsJ0 hasSt hasInd ts0 body k = some out) :
    (hasSt = false ∧ unrollScan4Single unrollN flsJ0 ts0 body k = some out) ∨
    (hasSt = true ∧ unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some out) ∨
    (flsJ0 = 0 ∧ 2 ≤ min unrollN 4 ∧
      ∃ (t0 t1 : Ty) (initArgs : Tup (Arg K) [t0, t1]),
        ts0 = [t0, t1] ∧ k = .jump (ts := [t0, t1]) 0 initArgs ∧
        isEligibleSig2 hasSt t0 t1 = true ∧
        tryUnroll2Arms t0 t1 initArgs body (min unrollN 4) = some out) := by
  delta unrollCounted2Single tryUnroll2Arms.match_11 at hu
  cases hCond :
      (decide (unrollN < 2) || decide (unrollN > 64) || decide (loops > 0) ||
        decide (jnz > 0) || decide (flsJ0 > 0) || (hasSt && hasInd) || decide (sz > 16)) <;>
    rw [hCond] at hu
  · have hFls0 : flsJ0 = 0 := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hCond; omega
    rw [ite_eq_right Bool.false_ne_true] at hu
    have hSpec : ((if (!hasSt) = true then unrollScan4Single unrollN flsJ0 ts0 body k
        else unrollPrefixSum4Single unrollN flsJ0 ts0 body k) = none) ∨
        ((hasSt = false ∧ unrollScan4Single unrollN flsJ0 ts0 body k = some out) ∨
          (hasSt = true ∧ unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some out)) := by
      cases hasSt
      · rw [show (!false) = true from rfl, ite_eq_left rfl] at hu ⊢
        cases hs : unrollScan4Single unrollN flsJ0 ts0 body k
        · exact Or.inl rfl
        · rw [hs] at hu; cases hu; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rw [show (!true) = false from rfl, ite_eq_right Bool.false_ne_true] at hu ⊢
        cases hs : unrollPrefixSum4Single unrollN flsJ0 ts0 body k
        · exact Or.inl rfl
        · rw [hs] at hu; cases hu; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    rcases hSpec with hNone | (hS | hP)
    · dsimp only at hu; rw [hNone] at hu; dsimp only at hu
      if hU : min unrollN 4 < 2 then rw [ite_eq_left hU] at hu; cases hu
      else
        have hu2 : 2 ≤ min unrollN 4 := by omega
        rw [ite_eq_right hU] at hu
        delta unrollCounted2Single.match_1 at hu
        obtain ⟨t0, ts1, rfl, h1⟩ := sc_list1 hu; clear hu
        obtain ⟨t1, ts2, rfl, h2⟩ := sc_list1 h1; clear h1
        obtain ⟨rfl, h3⟩ := sc_list_nil h2; clear h2
        obtain ⟨tsJ, j, args, rfl, h4⟩ := sc_tflat_jump h3; clear h3
        obtain ⟨t0', js1, args1, rfl, hE1, h5⟩ := sc_list1_dep h4; clear h4; cases hE1
        obtain ⟨t1', js2, args2, rfl, hE2, h6⟩ :=
          sc_list1_dep (β := fun l => Tup (Arg K) (t0' :: l)) h5
        clear h5; cases hE2
        obtain ⟨initArgs, rfl, hE3, h7⟩ :=
          sc_list_nil_dep (β := fun l => Tup (Arg K) (t0' :: t1' :: l)) h6
        clear h6; cases hE3
        cases j with
        | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h7; cases h7
        | zero =>
          rw [dite_eq_left rfl] at h7; dsimp only at h7
          if hEq : t0' = t0 ∧ t1' = t1 then
            obtain ⟨rfl, rfl⟩ := hEq; rw [dite_eq_left ⟨rfl, rfl⟩] at h7
            cases hEl : isEligibleSig2 hasSt t0' t1' with
            | false => rw [hEl] at h7; cases h7
            | true =>
              rw [hEl, ite_eq_left rfl] at h7
              exact Or.inr (Or.inr ⟨hFls0, hu2, t0', t1', initArgs, rfl, rfl, hEl, h7⟩)
          else rw [dite_eq_right hEq] at h7; cases h7
    · exact Or.inl hS
    · exact Or.inr (Or.inl hP)
  · cases hu

public theorem unrollScan4Single_wf {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollScan4Single unrollN flsJ0 ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf
  obtain ⟨_, _, _, ivIsSecond, initArgs, sp, rfl, rfl, hm, rfl⟩ := unrollScan4Single_elim hu
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf
  have ⟨hBnd, hBase, hOff, hTgt⟩ := matchScan4Body_wf body (sym2EnvWf_empty GOuter) hwf.1 hm
  exact wfCheck_mkScan4Wrapper hwf.1 hwf.2.2 hBnd hBase hOff hTgt

public theorem unrollPrefixSum4Single_wf {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf
  obtain ⟨_, _, _, ivIsSecond, initArgs, sp, rfl, rfl, hm, rfl⟩ := unrollPrefixSum4Single_elim hu
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf
  have ⟨hBnd, hBase, hOff⟩ := matchPrefixSum4Body_wf body (sym2EnvWf_empty GOuter) hwf.1 hm
  exact wfCheck_mkPrefixSum4Wrapper hwf.1 hwf.2.2 hBnd hBase hOff

public theorem unrollCounted2Single_wf {unrollN sz loops jnz flsJ0 : Nat}
    {hasSt hasInd : Bool} {rs ts0 : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollCounted2Single unrollN sz loops jnz flsJ0 hasSt hasInd ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rcases unrollCounted2Single_elim hu with
    ⟨_, hs⟩ | ⟨_, hp⟩ | ⟨_, _, t0, t1, initArgs, rfl, rfl, _, hTry⟩
  · exact unrollScan4Single_wf hwf hs
  · exact unrollPrefixSum4Single_wf hwf hp
  · rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf
    have hInit : checkArgs GOuter initArgs = true := by
      rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf; exact hwf.2.2
    have hDoArm : ∀ (is32 ivIsSecond : Bool) (tAcc : Ty)
        (args : Tup (Arg K) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
        (isLt : Bool) (bnd : Arg K (.bits (if is32 then 32 else 64))) (fb : Bound2),
        body.wfCheck (pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter)
          (pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: DOuter) = true →
        checkArgs GOuter args = true →
        matchCountedBody2 is32 ivIsSecond tAcc #[] body = some fb →
        (Bound2Wf GOuter is32 fb →
          checkArg GOuter (.bits (if is32 then 32 else 64)) bnd = true) →
        (mkUnrollWrapper2 (if is32 then 32 else 64) tAcc ivIsSecond isLt args bnd body
          (min unrollN 4)).wfCheck GOuter DOuter = true := by
      intro is32 ivIsSecond tAcc args isLt bnd fb hB hI hm hFb
      have hBnd := hFb (matchCountedBody2_wf body (sym2EnvWf_empty GOuter) hB hm)
      have hArm := matchCountedBody2_checkTrueArm body hm
      have hStep1 := checkTrueArm2_wf_labels
        (D2 := pairSig (if is32 then 32 else 64) tAcc ivIsSecond ::
          pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: DOuter)
        (stripJnzTrue body) hArm (wfCheck_stripJnzTrue body _ _ hB)
      have hChain := wfCheck_mkUnrollChain2 (stripJnzTrue body)
        (if ivIsSecond then tAcc else .bits (if is32 then 32 else 64))
        (if ivIsSecond then .bits (if is32 then 32 else 64) else tAcc)
        GOuter (pairSig (if is32 then 32 else 64) tAcc ivIsSecond ::
          pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: DOuter)
        (by cases ivIsSecond <;> exact hStep1) (min unrollN 4)
      exact wfCheck_mkUnrollWrapper2 hB hI hBnd (by cases ivIsSecond <;> exact hChain)
    exact tryUnroll2Arms_elim hTry
      (fun a lt b ht hE hm h => by
        subst ht; cases hE; exact h ▸ hDoArm true false t1 a lt b _ hwf.1 hInit hm (·.2))
      (fun a lt b ht hE hm h => by
        subst ht; cases hE; exact h ▸ hDoArm false false t1 a lt b _ hwf.1 hInit hm (·.2))
      (fun a lt b ht hE hm h => by
        subst ht; cases hE; exact h ▸ hDoArm true true t0 a lt b _ hwf.1 hInit hm (·.2))
      (fun a lt b ht hE hm h => by
        subst ht; cases hE; exact h ▸ hDoArm false true t0 a lt b _ hwf.1 hInit hm (·.2))

/-! ## Section 5: Static Call-Closure (`callsOkTF`) Preservation -/

public theorem callsOk_letBindTup {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {cont : TFlat rs} (hCont : PassFlatKit.callsOkTF allowed exits cont) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (d : Nat) →
    PassFlatKit.callsOkTF allowed exits (letBindTup args d cont)
  | [], (), _ => hCont
  | _ :: _, (_, rest), d => by
    rw [letBindTup_cons, PassFlatKit.callsOkTF_let]; exact callsOk_letBindTup hCont rest (d + 1)

public theorem callsOk_stripJnzTrue {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (tf : TFlat rs), PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (stripJnzTrue tf)
  | .let_ _ k, h => by
    rw [stripJnzTrue_let]; rw [PassFlatKit.callsOkTF_let] at h ⊢; exact callsOk_stripJnzTrue k h
  | .jnz _ _ _, h => by rw [stripJnzTrue_jnz]; rw [PassFlatKit.callsOkTF_jnz] at h; exact h.1
  | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _, h | .jump _ _, h | .ret _, h | .exit _ _, h
  | .hlt, h | .group _ _, h => h

public theorem callsOk_stripJnzFalse {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (tf : TFlat rs), PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (stripJnzFalse tf)
  | .let_ _ k, h => by
    rw [stripJnzFalse_let]; rw [PassFlatKit.callsOkTF_let] at h ⊢; exact callsOk_stripJnzFalse k h
  | .jnz _ _ _, h => by rw [stripJnzFalse_jnz]; rw [PassFlatKit.callsOkTF_jnz] at h; exact h.2
  | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _, h | .jump _ _, h | .ret _, h | .exit _ _, h
  | .hlt, h | .group _ _, h => h

mutual
public theorem callsOk_inlineJumpTarget2 {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nb : TFlat rs) (t0 t1 : Ty) (hNext : PassFlatKit.callsOkTF allowed exits nb) :
    ∀ (tl d : Nat) (tf : TFlat rs), PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (inlineJumpTarget2 nb t0 t1 tl d tf)
  | tl, d, .let_ (ts := ts) _ k, h => by
    rw [inlineJumpTarget2_let]; rw [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + ts.length) k h
  | tl, d, .load _ _ k, h => by
    rw [inlineJumpTarget2_load]; rw [PassFlatKit.callsOkTF_load] at h ⊢
    exact callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + 1) k h
  | tl, d, .store _ _ k, h => by
    rw [inlineJumpTarget2_store]; rw [PassFlatKit.callsOkTF_store] at h ⊢
    exact callsOk_inlineJumpTarget2 nb t0 t1 hNext tl d k h
  | tl, d, .call _ bs _ k, h => by
    rw [inlineJumpTarget2_call]; rw [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + bs.length) k h.2⟩
  | tl, d, .jnz _ t e, h => by
    rw [inlineJumpTarget2_jnz]; rw [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨callsOk_inlineJumpTarget2 nb t0 t1 hNext tl d t h.1,
      callsOk_inlineJumpTarget2 nb t0 t1 hNext tl d e h.2⟩
  | tl, d, .jump (ts := ts) j _, h => by
    rw [inlineJumpTarget2_jump]
    cases hj : (j == tl) with
    | false => exact h
    | true =>
      rw [ite_eq_left rfl]
      if hTs : ts = [t0, t1] then
        subst hTs; rw [dite_eq_left rfl]
        exact callsOk_letBindTup
          (callsOk_shiftTFlat 2 (d + 2) _ (callsOk_shiftLabelsTFlat 0 tl _ hNext)) _ 0
      else rw [dite_eq_right hTs]; exact h
  | _, _, .ret _, h | _, _, .exit _ _, h | _, _, .hlt, h => h
  | tl, d, .group (sig := sig) bs k, h => by
    rw [inlineJumpTarget2_group]; rw [PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨callsOk_inlineJumpTarget2B nb t0 t1 hNext (tl + sig.length) d bs h.1,
      callsOk_inlineJumpTarget2 nb t0 t1 hNext (tl + sig.length) d k h.2⟩

public theorem callsOk_inlineJumpTarget2B {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nb : TFlat rs) (t0 t1 : Ty) (hNext : PassFlatKit.callsOkTF allowed exits nb) :
    ∀ {sig : List (List Ty)} (tl d : Nat) (bs : TBlocks rs sig),
      PassFlatKit.callsOkBs allowed exits bs →
      PassFlatKit.callsOkBs allowed exits (inlineJumpTarget2B nb t0 t1 tl d bs)
  | _, _, _, .nil, h => h
  | _, tl, d, .cons (ts := ts) b bs, h => by
    rw [inlineJumpTarget2B_cons]; rw [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + ts.length) b h.1,
      callsOk_inlineJumpTarget2B nb t0 t1 hNext tl d bs h.2⟩
end

public theorem callsOk_mkUnrollChain2 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (stepBody : TFlat rs) (t0 t1 : Ty) (hStep : PassFlatKit.callsOkTF allowed exits stepBody) :
    ∀ u : Nat, PassFlatKit.callsOkTF allowed exits (mkUnrollChain2 stepBody t0 t1 u)
  | 0 => by rw [mkUnrollChain2_zero, PassFlatKit.callsOkTF_jump]; trivial
  | u + 1 => by
    rw [mkUnrollChain2_succ]
    exact callsOk_inlineJumpTarget2 _ t0 t1 (callsOk_mkUnrollChain2 stepBody t0 t1 hStep u) 0 0
      stepBody hStep

public theorem callsOk_mkDoWhileTail2 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool} {bound : Arg K (.bits w)}
    {body innerK : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hk : PassFlatKit.callsOkTF allowed exits innerK) :
    PassFlatKit.callsOkTF allowed exits
      (mkDoWhileTail2 w tAcc ivIsSecond isLt bound body innerK) := by
  delta mkDoWhileTail2 mkDoWhileBody2; dsimp only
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
  have hWrap2 : ∀ (w : Nat) (tAcc : Ty) (ivIsSecond isLt : Bool) initArgs bnd u,
      PassFlatKit.callsOkTF allowed exits
        (mkUnrollWrapper2 (rs := rs) w tAcc ivIsSecond isLt initArgs bnd body u) := by
    intro w tAcc ivIsSecond isLt initArgs bnd u
    delta mkUnrollWrapper2; dsimp only
    refine callsOk_mkDoWhileTail2 hb ?_
    simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
      PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump, and_true]
    exact callsOk_shiftTFlat 2 7 _ (callsOk_mkUnrollChain2 _ _ _ (callsOk_stripJnzTrue body hb) u)
  rcases unrollCounted2Single_elim hu with
    ⟨_, hs⟩ | ⟨_, hp⟩ | ⟨_, _, _, _, _, _, _, _, hTry⟩
  · obtain ⟨_, _, _, _, _, sp, _, _, _, rfl⟩ := unrollScan4Single_elim hs
    delta mkScan4Wrapper; dsimp only; refine callsOk_mkDoWhileTail2 hb ?_
    cases sp.off? <;> cases sp.isLt <;> simp
  · obtain ⟨_, _, _, _, _, sp, _, _, _, rfl⟩ := unrollPrefixSum4Single_elim hp
    delta mkPrefixSum4Wrapper; dsimp only; refine callsOk_mkDoWhileTail2 hb ?_
    cases sp.off? <;> simp
  · exact tryUnroll2Arms_elim hTry
      (fun _ _ _ _ _ _ h => h ▸ hWrap2 _ _ _ _ _ _ _)
      (fun _ _ _ _ _ _ h => h ▸ hWrap2 _ _ _ _ _ _ _)
      (fun _ _ _ _ _ _ h => h ▸ hWrap2 _ _ _ _ _ _ _)
      (fun _ _ _ _ _ _ h => h ▸ hWrap2 _ _ _ _ _ _ _)

end ZeroPeelUnroll2
end LeanQbe.T
