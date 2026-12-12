module

public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
public import Kraken.Mem
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.TFlatShiftKitLemmas

namespace LeanQbe.T.ZeroPeel

open PassFlatKit
open TFlatShiftKit

/-! ## Environment, argument, and label lookup helpers -/

/-- Unpacks `denoteArgs` on a singleton argument tuple. -/
public theorem denoteArgs_singleton_some {V : Ty → Type} {vs : List ((t : Ty) × V t)}
    {t : Ty} {a : Arg K t} {va : Arg V t}
    (h : denoteArgs (ts := [t]) vs (a, ()) = some ((va, ()) : Tup (Arg V) [t])) :
    denoteArg vs a = some va := by
  rw [denoteArgs_cons_eq (ts := []), denoteArgs_nil_eq] at h
  cases hd : denoteArg vs a <;> simp_all

/-- Unpacks `denoteArgs` on a pair argument tuple. -/
public theorem denoteArgs_pair_some {V : Ty → Type} {vs : List ((t : Ty) × V t)}
    {t1 t2 : Ty} {a : Arg K t1} {b : Arg K t2} {va : Arg V t1} {vb : Arg V t2}
    (h : denoteArgs (ts := [t1, t2]) vs (a, b, ()) =
      some ((va, vb, ()) : Tup (Arg V) [t1, t2])) :
    denoteArg vs a = some va ∧ denoteArg vs b = some vb := by
  rw [denoteArgs_cons_eq (ts := [t2]), denoteArgs_cons_eq (ts := []), denoteArgs_nil_eq] at h
  cases h1 : denoteArg vs a <;> cases h2 : denoteArg vs b <;> simp_all

/-- Denoting variable `0` recovers the head binding of the value environment. -/
public theorem denoteArg_var0 {V : Ty → Type} {t : Ty} (v : V t)
    (vs : List ((t' : Ty) × V t')) :
    denoteArg (⟨t, v⟩ :: vs) (.var 0) = some (.var v) := by
  dsimp only [denoteArg, lookupV, listGet?]
  rw [PassFlatKit.castTy_self]

/-- Denoting variable `1` recovers the second binding of the value environment. -/
public theorem denoteArg_var1 {V : Ty → Type} {t0 t1 : Ty} (v0 : V t0) (v1 : V t1)
    (vs : List ((t' : Ty) × V t')) :
    denoteArg (⟨t0, v0⟩ :: ⟨t1, v1⟩ :: vs) (.var 1) = some (.var v1) := by
  dsimp only [denoteArg, lookupV, listGet?]
  rw [PassFlatKit.castTy_self]

/-- Variable lookup shifts by one across a single cons entry. -/
public theorem lookupV_cons_succ {V : Ty → Type} (vs : List ((t' : Ty) × V t'))
    {t' : Ty} (v' : V t') {t : Ty} (d : Nat) :
    lookupV (⟨t', v'⟩ :: vs) t (d + 1) = lookupV vs t d := rfl

/-- Variable lookup skips an appended prefix of local bindings. -/
public theorem lookupV_append_extra {V : Ty → Type} :
    (extra : List ((t' : Ty) × V t')) → (vs : List ((t' : Ty) × V t')) →
    {t : Ty} → {idx : Nat} →
    lookupV (extra ++ vs) t (idx + extra.length) = lookupV vs t idx
  | [], _, _, _ => rfl
  | ⟨_, _⟩ :: extra, vs, _, _ => by
    rw [List.cons_append, List.length_cons, ← Nat.add_assoc]
    exact lookupV_append_extra extra vs

/-- Label lookup at index `0` returns the head label continuation. -/
public theorem lookupL_0 {L : List Ty → Type} {ts : List Ty} (l : L ts)
    (ls : List ((ts' : List Ty) × L ts')) :
    lookupL (⟨ts, l⟩ :: ls) ts 0 = some l := by
  dsimp only [lookupL, listGet?]; rw [PassFlatKit.castListTy_self]

/-- Label lookup at index `1` returns the second label continuation. -/
public theorem lookupL_1 {L : List Ty → Type} {ts ts0 : List Ty} (l0 : L ts0) (l : L ts)
    (ls : List ((ts' : List Ty) × L ts')) :
    lookupL (⟨ts0, l0⟩ :: ⟨ts, l⟩ :: ls) ts 1 = some l := by
  dsimp only [lookupL, listGet?]; rw [PassFlatKit.castListTy_self]

/-- Label lookup shifts by one across a single cons label entry. -/
public theorem lookupL_cons_succ {L : List Ty → Type} (e : (ts : List Ty) × L ts)
    (ls : List ((ts' : List Ty) × L ts')) (ts : List Ty) (idx : Nat) :
    lookupL (e :: ls) ts (idx + 1) = lookupL ls ts idx := rfl

/-- `CtxTypes` is preserved by pushing a tuple onto the environment. -/
public theorem CtxTypes_pushTup {α : Type} {f : α → Type} :
    {ts : List α} → (xs : Tup f ts) → {Γ : List α} → {rest : List ((a : α) × f a)} →
      CtxTypes Γ rest → CtxTypes (pushTypes ts Γ) (pushTup xs rest) :=
  fun {_ts} xs {_Γ} {_rest} h => CtxTypes.push xs h

/-- Well-typed variable `i` yields a typing entry in `listGet?`. -/
public theorem checkArg_listGet?_some {G : List Ty} {t : Ty} {i : Nat}
    (h : checkArg G t (.var i) = true) :
    listGet? G i = some t :=
  PassFlatKit.checkArg_var_iff.mp h

/-- Well-typed variable remains well-typed under right context weakening. -/
public theorem checkArg_append_left {G1 G2 : List Ty} {t : Ty} {i : Nat}
    (h : checkArg G1 t (.var i) = true) :
    checkArg (G1 ++ G2) t (.var i) = true :=
  PassFlatKit.checkArg_var_of_listGet?
    ((PassFlatKit.listGet?_append_left
      (PassFlatKit.listGet?_lt_length (PassFlatKit.checkArg_var_iff.mp h))).trans
      (PassFlatKit.checkArg_var_iff.mp h))

/-! ## Monotone continuation lattice -/

/-- Pointwise precondition-strengthening order on continuation environments. -/
@[expose] public def LabelLe :
    List ((ts : List Ty) × Cont ts) → List ((ts : List Ty) × Cont ts) → Prop
  | [], [] => True
  | ⟨ts₁, l₁⟩ :: xs₁, ⟨ts₂, l₂⟩ :: xs₂ =>
    ∃ (h : ts₁ = ts₂), (∀ args m, l₁ args m → l₂ (h ▸ args) m) ∧ LabelLe xs₁ xs₂
  | _, _ => False

/-- Reflexivity of `LabelLe`. -/
public theorem labelLe_refl : ∀ (ls : List ((ts : List Ty) × Cont ts)), LabelLe ls ls
  | [] => trivial
  | ⟨_, _⟩ :: ls => ⟨rfl, fun _ _ h => h, labelLe_refl ls⟩

/-- Congruence of `LabelLe` under `pushTup`. -/
public theorem labelLe_pushTup :
    ∀ {sig : List (List Ty)} (Js : Tup Cont sig) {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      LabelLe ls₁ ls₂ → LabelLe (pushTup Js ls₁) (pushTup Js ls₂)
  | [], (), _, _, h => h
  | _ :: _, (_, Js), _, _, h => labelLe_pushTup Js ⟨rfl, fun _ _ hx => hx, h⟩

/-- Congruence of `LabelLe` under `pushTup` with pointwise continuation weakening. -/
public theorem labelLe_pushTup2 :
    ∀ {sig : List (List Ty)} {Js₁ Js₂ : Tup Cont sig},
      (∀ {ts} (i : Member ts sig) args m, (Js₁.get i) args m → (Js₂.get i) args m) →
      ∀ {ls₁ ls₂}, LabelLe ls₁ ls₂ → LabelLe (pushTup Js₁ ls₁) (pushTup Js₂ ls₂)
  | [], (), (), _, _, _, h => h
  | _ :: _, (_, Js₁), (_, Js₂), hJs, _, _, h => by
    refine labelLe_pushTup2 (fun {ts'} i xs m hy => hJs (Member.there i) xs m hy) ?_
    exact ⟨rfl, fun xs m hx => hJs Member.here xs m hx, h⟩

/-- Lookup monotonicity for `LabelLe`. -/
public theorem labelLe_lookupL :
    ∀ {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} {ts idx} {l₁ : Cont ts},
      LabelLe ls₁ ls₂ → lookupL ls₁ ts idx = some l₁ →
      ∃ l₂ : Cont ts, lookupL ls₂ ts idx = some l₂ ∧ ∀ args m, l₁ args m → l₂ args m
  | [], _, _, _, _, _, hLk => by cases hLk
  | _ :: _, [], _, _, _, hLe, _ => False.elim hLe
  | ⟨ts₁, l₁⟩ :: xs₁, ⟨ts₂, l₂⟩ :: xs₂, ts, 0, l, hLe, hLk => by
    obtain ⟨hEq, hImp, _⟩ := hLe
    subst hEq
    dsimp only [lookupL, listGet?] at hLk ⊢
    cases hT : castListTy ts₁ ts l₁ with
    | none => rw [hT] at hLk; cases hLk
    | some _ =>
      dsimp only [castListTy] at hT
      cases hDec : listTyDecEq ts₁ ts with
      | isFalse _ => rw [hDec] at hT; cases hT
      | isTrue heq =>
        subst heq
        rw [PassFlatKit.castListTy_self, Option.some.injEq] at hLk
        subst hLk
        exact ⟨l₂, by rw [PassFlatKit.castListTy_self], fun args m h => hImp args m h⟩
  | ⟨ts₁, l₁⟩ :: xs₁, ⟨ts₂, l₂⟩ :: xs₂, ts, idx + 1, l, hLe, hLk => by
    obtain ⟨_, _, hTail⟩ := hLe
    obtain ⟨l₂', hLk₂, hImp⟩ := labelLe_lookupL hTail hLk
    exact ⟨l₂', hLk₂, hImp⟩

/-! ## Call-closure helpers -/

/-- `letBindTup` preserves `callsOkTF`. -/
public theorem letBindTup_callsOk {allowed : List SigEntry} {exits : List Sym} :
    ∀ {ts : List Ty} (as : Tup (Arg K) ts) (d : Nat) {rs : List Ty} {k : TFlat rs},
      callsOkTF allowed exits k → callsOkTF allowed exits (letBindTup as d k)
  | [], (), _, _, _, h => h
  | _ :: _, (_, as), d, _, _, h => by
    dsimp only [letBindTup, callsOkTF]
    exact letBindTup_callsOk as (d + 1) h

/-- `inlineJump0` preserves `callsOkTF`. -/
public theorem inlineJump0_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (body : TFlat rs) (ts0 : List Ty)
    (hb : callsOkTF allowed exits body) :
    ∀ d (k : TFlat rs),
      callsOkTF allowed exits k →
      callsOkTF allowed exits (inlineJump0 body ts0 d k)
  | _, .let_ _ k, hk => by
    dsimp only [inlineJump0, callsOkTF] at hk ⊢
    exact inlineJump0_callsOk body ts0 hb _ k hk
  | _, .roAddr _ k, hk | _, .fnAddr _ k, hk => inlineJump0_callsOk body ts0 hb _ k hk
  | _, .load _ _ k, hk => inlineJump0_callsOk body ts0 hb _ k hk
  | _, .store _ _ k, hk => inlineJump0_callsOk body ts0 hb _ k hk
  | _, .call _ _ _ k _, hk => by
    dsimp only [inlineJump0, callsOkTF] at hk ⊢
    exact ⟨hk.1, inlineJump0_callsOk body ts0 hb _ k hk.2⟩
  | _, .callTable _ _ _ _ k, hk => by
    dsimp only [inlineJump0, callsOkTF] at hk ⊢
    exact ⟨hk.1, inlineJump0_callsOk body ts0 hb _ k hk.2⟩
  | _, .callInd _ _ _ k, hk => by
    dsimp only [inlineJump0, callsOkTF] at hk ⊢
    exact inlineJump0_callsOk body ts0 hb _ k hk
  | _, .stackalloc _ _ _ _ k, hk => by
    dsimp only [inlineJump0, callsOkTF] at hk ⊢
    exact ⟨hk.1, inlineJump0_callsOk body ts0 hb _ k hk.2⟩
  | _, .jnz _ t e, hk => by
    dsimp only [inlineJump0, callsOkTF] at hk ⊢
    exact ⟨inlineJump0_callsOk body ts0 hb _ t hk.1,
      inlineJump0_callsOk body ts0 hb _ e hk.2⟩
  | d, .jump (ts := ts) j _, hk => by
    dsimp only [inlineJump0]
    by_cases hj : (j == 0) = true
    · rw [ite_eq_left hj]
      by_cases hts : ts = ts0
      · rw [dite_eq_left hts]
        exact letBindTup_callsOk _ 0 (callsOk_shiftTFlat ts0.length d body hb)
      · rw [dite_eq_right hts]; exact hk
    · rw [ite_eq_right hj]; exact hk
  | _, .ret _, hk => hk
  | _, .exit _ _, hk => hk
  | _, .hlt, hk => hk
  | _, .group _ _, hk => hk

/-! ## Generic De Bruijn variable-remapping kit -/

/-- Maps an argument tuple by applying `rArg` at binder depth `extra`. -/
@[expose] public def remapTupWith
    (rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)) (extra : Nat) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup (Arg K) ts)
  | [], () => some ()
  | _ :: _, (a, rest) =>
    match rArg extra a, remapTupWith rArg extra rest with
    | some a', some rest' => some (a', rest')
    | _, _ => none

mutual
/-- Maps a `TFlat` term by applying `rArg` under tracked local binder depths. -/
@[expose] public def remapTFlatWith
    (rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t))
    {rs : List Ty} (extra : Nat) : TFlat rs → Option (TFlat rs)
  | .let_ (ts := ts) op k =>
    match remapTupWith rArg extra op.args,
        remapTFlatWith rArg (extra + ts.length) k with
    | some args', some k' => some (.let_ ⟨op.code, args'⟩ k')
    | _, _ => none
  | .roAddr sym k => (remapTFlatWith rArg (extra + 1) k).map (.roAddr sym)
  | .fnAddr sym k => (remapTFlatWith rArg (extra + 1) k).map (.fnAddr sym)
  | .load t a k =>
    match rArg extra a, remapTFlatWith rArg (extra + 1) k with
    | some a', some k' => some (.load t a' k')
    | _, _ => none
  | .store v a k =>
    match rArg extra v, rArg extra a, remapTFlatWith rArg extra k with
    | some v', some a', some k' => some (.store v' a' k')
    | _, _, _ => none
  | .call f bs (hint := h) args k =>
    match remapTupWith rArg extra args,
        remapTFlatWith rArg (extra + bs.length) k with
    | some args', some k' => some (.call f bs (hint := h) args' k')
    | _, _ => none
  | .callTable tbl bs idx args k =>
    match rArg extra idx, remapTupWith rArg extra args,
        remapTFlatWith rArg (extra + bs.length) k with
    | some idx', some args', some k' => some (.callTable tbl bs idx' args' k')
    | _, _, _ => none
  | .callInd fn bs args k =>
    match rArg extra fn, remapTupWith rArg extra args,
        remapTFlatWith rArg (extra + bs.length) k with
    | some fn', some args', some k' => some (.callInd fn' bs args' k')
    | _, _, _ => none
  | .stackalloc size align ts b k =>
    match remapTFlatWith rArg (extra + 1) b, remapTFlatWith rArg (extra + ts.length) k with
    | some b', some k' => some (.stackalloc size align ts b' k')
    | _, _ => none
  | .jnz c t e =>
    match rArg extra c, remapTFlatWith rArg extra t, remapTFlatWith rArg extra e with
    | some c', some t', some e' => some (.jnz c' t' e')
    | _, _, _ => none
  | .jump j args => (remapTupWith rArg extra args).map (.jump j)
  | .ret vs => (remapTupWith rArg extra vs).map .ret
  | .exit f args => (remapTupWith rArg extra args).map (.exit f)
  | .hlt => some .hlt
  | .group bs k =>
    match remapTBlocksWith rArg extra bs, remapTFlatWith rArg extra k with
    | some bs', some k' => some (.group bs' k')
    | _, _ => none

/-- Block-list companion of `remapTFlatWith`. -/
@[expose] public def remapTBlocksWith
    (rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t))
    {rs : List Ty} (extra : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Option (TBlocks rs sig)
  | _, .nil => some .nil
  | _, .cons (ts := ts) b bs =>
    match remapTFlatWith rArg (extra + ts.length) b,
        remapTBlocksWith rArg extra bs with
    | some b', some bs' => some (.cons b' bs')
    | _, _ => none
end

local macro "peel_opt1" h1:ident ":" e1:term "at" hr:ident : tactic =>
  `(tactic| (
    cases $h1:ident : ($e1)
    · rw [$h1:ident] at $hr:ident; cases $hr:ident
    rw [$h1:ident] at $hr:ident; dsimp only [Option.map] at $hr:ident
    injection $hr:ident with $hr:ident))

local macro "peel_opt2" h1:ident ":" e1:term "," h2:ident ":" e2:term "at" hr:ident : tactic =>
  `(tactic| (
    cases $h1:ident : ($e1)
    · rw [$h1:ident] at $hr:ident; cases ($e2) <;> cases $hr:ident
    cases $h2:ident : ($e2)
    · rw [$h1:ident, $h2:ident] at $hr:ident; cases $hr:ident
    rw [$h1:ident, $h2:ident] at $hr:ident; injection $hr:ident with $hr:ident))

local macro "peel_opt3"
    h1:ident ":" e1:term "," h2:ident ":" e2:term "," h3:ident ":" e3:term "at" hr:ident :
    tactic =>
  `(tactic| (
    cases $h1:ident : ($e1)
    · rw [$h1:ident] at $hr:ident; cases ($e2) <;> cases ($e3) <;> cases $hr:ident
    cases $h2:ident : ($e2)
    · rw [$h1:ident, $h2:ident] at $hr:ident; cases ($e3) <;> cases $hr:ident
    cases $h3:ident : ($e3)
    · rw [$h1:ident, $h2:ident, $h3:ident] at $hr:ident; cases $hr:ident
    rw [$h1:ident, $h2:ident, $h3:ident] at $hr:ident; injection $hr:ident with $hr:ident))

/-- Lifts single-argument typing preservation across `remapTupWith`. -/
private theorem remapTupWith_wf
    {rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)}
    {GExtra G1 G2 : List Ty}
    (hArg : ∀ (GEx : List Ty) {t : Ty} {a a' : Arg K t},
      rArg GEx.length a = some a' →
      checkArg (GEx ++ G1) t a = true → checkArg (GEx ++ G2) t a' = true) :
    ∀ {ts : List Ty} {args args' : Tup (Arg K) ts},
      remapTupWith rArg GExtra.length args = some args' →
      checkArgs (GExtra ++ G1) args = true → checkArgs (GExtra ++ G2) args' = true
  | [], (), (), _, _ => rfl
  | _ :: _, (a, rest), _, hr, ha => by
    dsimp only [remapTupWith] at hr
    peel_opt2 h1 : rArg GExtra.length a, h2 : remapTupWith rArg GExtra.length rest at hr
    subst hr
    dsimp only [checkArgs] at ha ⊢; rw [Bool.and_eq_true] at ha ⊢
    exact ⟨hArg GExtra h1 ha.1, remapTupWith_wf hArg h2 ha.2⟩

mutual
/-- Lifts single-argument typing preservation across `remapTFlatWith`. -/
public theorem remapTFlatWith_wf
    {rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)}
    {G1 G2 : List Ty}
    (hArg : ∀ (GEx : List Ty) {t : Ty} {a a' : Arg K t},
      rArg GEx.length a = some a' →
      checkArg (GEx ++ G1) t a = true → checkArg (GEx ++ G2) t a' = true)
    {rs : List Ty} :
    ∀ (tf : TFlat rs) (GExtra : List Ty) {tf' : TFlat rs},
      remapTFlatWith rArg GExtra.length tf = some tf' →
      ∀ {D : List (List Ty)},
      tf.wfCheck (GExtra ++ G1) D = true → tf'.wfCheck (GExtra ++ G2) D = true
  | .let_ (ts := ts) op k, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTupWith rArg GExtra.length op.args,
      h2 : remapTFlatWith rArg (GExtra.length + ts.length) k at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; rw [Bool.and_eq_true] at hwf ⊢
    rw [PassFlatKit.pushTypes_append] at hwf
    have hLen : (pushTypes ts GExtra).length = GExtra.length + ts.length := by
      rw [PassFlatKit.pushTypes_length, Nat.add_comm]
    have hk := remapTFlatWith_wf hArg k (pushTypes ts GExtra) (by rwa [hLen]) hwf.2
    exact ⟨remapTupWith_wf hArg h1 hwf.1,
      by simpa only [PassFlatKit.pushTypes_append] using hk⟩
  | .roAddr _ k, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt1 h2 : remapTFlatWith rArg (GExtra.length + 1) k at hr
    subst hr; exact remapTFlatWith_wf hArg k (i64 :: GExtra) h2 hwf
  | .fnAddr _ k, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt1 h2 : remapTFlatWith rArg (GExtra.length + 1) k at hr
    subst hr; exact remapTFlatWith_wf hArg k (i64 :: GExtra) h2 hwf
  | .load t a k, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : rArg GExtra.length a, h2 : remapTFlatWith rArg (GExtra.length + 1) k at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; rw [Bool.and_eq_true] at hwf ⊢
    exact ⟨hArg GExtra h1 hwf.1, remapTFlatWith_wf hArg k (t :: GExtra) h2 hwf.2⟩
  | .store v a k, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt3 h1 : rArg GExtra.length v, h2 : rArg GExtra.length a,
      h3 : remapTFlatWith rArg GExtra.length k at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢
    simp only [Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hArg GExtra h1 hwf.1.1, hArg GExtra h2 hwf.1.2⟩,
      remapTFlatWith_wf hArg k GExtra h3 hwf.2⟩
  | .call _ bs args k _, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTupWith rArg GExtra.length args,
      h2 : remapTFlatWith rArg (GExtra.length + bs.length) k at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; rw [Bool.and_eq_true] at hwf ⊢
    rw [PassFlatKit.pushTypes_append] at hwf
    have hLen : (pushTypes bs GExtra).length = GExtra.length + bs.length := by
      rw [PassFlatKit.pushTypes_length, Nat.add_comm]
    have hk := remapTFlatWith_wf hArg k (pushTypes bs GExtra) (by rwa [hLen]) hwf.2
    exact ⟨remapTupWith_wf hArg h1 hwf.1,
      by simpa only [PassFlatKit.pushTypes_append] using hk⟩
  | .callTable _ bs idx args k, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt3 h0 : rArg GExtra.length idx, h1 : remapTupWith rArg GExtra.length args,
      h2 : remapTFlatWith rArg (GExtra.length + bs.length) k at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; simp only [Bool.and_eq_true] at hwf ⊢
    rw [PassFlatKit.pushTypes_append] at hwf
    have hLen : (pushTypes bs GExtra).length = GExtra.length + bs.length := by
      rw [PassFlatKit.pushTypes_length, Nat.add_comm]
    have hk := remapTFlatWith_wf hArg k (pushTypes bs GExtra) (by rwa [hLen]) hwf.2
    exact ⟨⟨hArg GExtra h0 hwf.1.1, remapTupWith_wf hArg h1 hwf.1.2⟩,
      by simpa only [PassFlatKit.pushTypes_append] using hk⟩
  | .callInd fn bs args k, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt3 h0 : rArg GExtra.length fn, h1 : remapTupWith rArg GExtra.length args,
      h2 : remapTFlatWith rArg (GExtra.length + bs.length) k at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; simp only [Bool.and_eq_true] at hwf ⊢
    rw [PassFlatKit.pushTypes_append] at hwf
    have hLen : (pushTypes bs GExtra).length = GExtra.length + bs.length := by
      rw [PassFlatKit.pushTypes_length, Nat.add_comm]
    have hk := remapTFlatWith_wf hArg k (pushTypes bs GExtra) (by rwa [hLen]) hwf.2
    exact ⟨⟨hArg GExtra h0 hwf.1.1, remapTupWith_wf hArg h1 hwf.1.2⟩,
      by simpa only [PassFlatKit.pushTypes_append] using hk⟩
  | .stackalloc _ _ ts b k, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTFlatWith rArg (GExtra.length + 1) b,
      h2 : remapTFlatWith rArg (GExtra.length + ts.length) k at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; rw [Bool.and_eq_true] at hwf ⊢
    rw [PassFlatKit.pushTypes_append] at hwf
    have hLen : (pushTypes ts GExtra).length = GExtra.length + ts.length := by
      rw [PassFlatKit.pushTypes_length, Nat.add_comm]
    have hk := remapTFlatWith_wf hArg k (pushTypes ts GExtra) (by rwa [hLen]) hwf.2
    exact ⟨remapTFlatWith_wf hArg b (i64 :: GExtra) h1 hwf.1,
      by simpa only [PassFlatKit.pushTypes_append] using hk⟩
  | .jnz c t e, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt3 h1 : rArg GExtra.length c, h2 : remapTFlatWith rArg GExtra.length t,
      h3 : remapTFlatWith rArg GExtra.length e at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; simp only [Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hArg GExtra h1 hwf.1.1, remapTFlatWith_wf hArg t GExtra h2 hwf.1.2⟩,
      remapTFlatWith_wf hArg e GExtra h3 hwf.2⟩
  | .jump _ args, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt1 h1 : remapTupWith rArg GExtra.length args at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; rw [Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, remapTupWith_wf hArg h1 hwf.2⟩
  | .ret vs, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt1 h1 : remapTupWith rArg GExtra.length vs at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; exact remapTupWith_wf hArg h1 hwf
  | .exit _ args, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt1 h1 : remapTupWith rArg GExtra.length args at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; exact remapTupWith_wf hArg h1 hwf
  | .hlt, _, _, hr => by
    intro _; dsimp only [remapTFlatWith] at hr; cases hr; rfl
  | .group bs k, GExtra, _, hr => by
    intro hwf; dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTBlocksWith rArg GExtra.length bs,
      h2 : remapTFlatWith rArg GExtra.length k at hr
    subst hr; dsimp only [TFlat.wfCheck] at hwf ⊢; rw [Bool.and_eq_true] at hwf ⊢
    exact ⟨remapTBlocksWith_wf hArg bs GExtra h1 hwf.1,
      remapTFlatWith_wf hArg k GExtra h2 hwf.2⟩

/-- Lifts single-argument typing preservation across `remapTBlocksWith`. -/
private theorem remapTBlocksWith_wf
    {rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)}
    {G1 G2 : List Ty}
    (hArg : ∀ (GEx : List Ty) {t : Ty} {a a' : Arg K t},
      rArg GEx.length a = some a' →
      checkArg (GEx ++ G1) t a = true → checkArg (GEx ++ G2) t a' = true)
    {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (GExtra : List Ty)
      {bs' : TBlocks rs sig},
      remapTBlocksWith rArg GExtra.length bs = some bs' →
      ∀ {D : List (List Ty)},
      bs.wfCheck (GExtra ++ G1) D = true → bs'.wfCheck (GExtra ++ G2) D = true
  | _, .nil, _, _, hr => by
    intro _; dsimp only [remapTBlocksWith] at hr; cases hr; rfl
  | _, .cons (ts := ts) b bs, GExtra, _, hr => by
    intro hwf; dsimp only [remapTBlocksWith] at hr
    peel_opt2 h1 : remapTFlatWith rArg (GExtra.length + ts.length) b,
      h2 : remapTBlocksWith rArg GExtra.length bs at hr
    subst hr; dsimp only [TBlocks.wfCheck] at hwf ⊢; rw [Bool.and_eq_true] at hwf ⊢
    rw [PassFlatKit.pushTypes_append] at hwf
    have hLen : (pushTypes ts GExtra).length = GExtra.length + ts.length := by
      rw [PassFlatKit.pushTypes_length, Nat.add_comm]
    have hb := remapTFlatWith_wf hArg b (pushTypes ts GExtra) (by rwa [hLen]) hwf.1
    exact ⟨by simpa only [PassFlatKit.pushTypes_append] using hb,
      remapTBlocksWith_wf hArg bs GExtra h2 hwf.2⟩
end

mutual
/-- Jump-count invariance for `remapTFlatWith`. -/
public theorem zpJumps_remapTFlatWith
    (rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)) {rs : List Ty} :
    ∀ (tf : TFlat rs) (extra l : Nat) {tf' : TFlat rs},
      remapTFlatWith rArg extra tf = some tf' → zpJumps l tf' = zpJumps l tf
  | .let_ (ts := ts) op k, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTupWith rArg extra op.args,
      h2 : remapTFlatWith rArg (extra + ts.length) k at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlatWith rArg k (extra + ts.length) l h2
  | .roAddr _ k, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h2 : remapTFlatWith rArg (extra + 1) k at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlatWith rArg k (extra + 1) l h2
  | .fnAddr _ k, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h2 : remapTFlatWith rArg (extra + 1) k at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlatWith rArg k (extra + 1) l h2
  | .load _ a k, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : rArg extra a, h2 : remapTFlatWith rArg (extra + 1) k at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlatWith rArg k (extra + 1) l h2
  | .store v a k, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 h1 : rArg extra v, h2 : rArg extra a, h3 : remapTFlatWith rArg extra k at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlatWith rArg k extra l h3
  | .call _ bs args k _, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTupWith rArg extra args,
      h2 : remapTFlatWith rArg (extra + bs.length) k at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlatWith rArg k (extra + bs.length) l h2
  | .callTable _ bs idx args k, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 h0 : rArg extra idx, h1 : remapTupWith rArg extra args,
      h2 : remapTFlatWith rArg (extra + bs.length) k at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlatWith rArg k (extra + bs.length) l h2
  | .callInd fn bs args k, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 h0 : rArg extra fn, h1 : remapTupWith rArg extra args,
      h2 : remapTFlatWith rArg (extra + bs.length) k at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlatWith rArg k (extra + bs.length) l h2
  | .stackalloc _ _ ts b k, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTFlatWith rArg (extra + 1) b,
      h2 : remapTFlatWith rArg (extra + ts.length) k at hr
    subst hr; dsimp only [zpJumps]; exact zpJumps_remapTFlatWith rArg k (extra + ts.length) l h2
  | .jnz c t e, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 h1 : rArg extra c, h2 : remapTFlatWith rArg extra t,
      h3 : remapTFlatWith rArg extra e at hr
    subst hr; dsimp only [zpJumps]
    rw [zpJumps_remapTFlatWith rArg t extra l h2, zpJumps_remapTFlatWith rArg e extra l h3]
  | .jump _ args, extra, _, _, hr => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h1 : remapTupWith rArg extra args at hr
    subst hr; rfl
  | .ret vs, extra, _, _, hr => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h1 : remapTupWith rArg extra vs at hr
    subst hr; rfl
  | .exit _ args, extra, _, _, hr => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h1 : remapTupWith rArg extra args at hr
    subst hr; rfl
  | .hlt, _, _, _, hr => by dsimp only [remapTFlatWith] at hr; cases hr; rfl
  | .group (sig := sig) bs k, extra, l, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTBlocksWith rArg extra bs, h2 : remapTFlatWith rArg extra k at hr
    subst hr; dsimp only [zpJumps]
    rw [zpJumpsB_remapTBlocksWith rArg bs extra (l + sig.length) h1,
      zpJumps_remapTFlatWith rArg k extra (l + sig.length) h2]

/-- Jump-count invariance for `remapTBlocksWith`. -/
private theorem zpJumpsB_remapTBlocksWith
    (rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)) {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (extra l : Nat)
      {bs' : TBlocks rs sig},
      remapTBlocksWith rArg extra bs = some bs' → zpJumpsB l bs' = zpJumpsB l bs
  | _, .nil, _, _, _, hr => by dsimp only [remapTBlocksWith] at hr; cases hr; rfl
  | _, .cons (ts := ts) b bs, extra, l, _, hr => by
    dsimp only [remapTBlocksWith] at hr
    peel_opt2 h1 : remapTFlatWith rArg (extra + ts.length) b,
      h2 : remapTBlocksWith rArg extra bs at hr
    subst hr; dsimp only [zpJumpsB]
    rw [zpJumps_remapTFlatWith rArg b (extra + ts.length) l h1,
      zpJumpsB_remapTBlocksWith rArg bs extra l h2]
end

/-- Lifts single-argument denotation invariance across `remapTupWith`. -/
private theorem denoteArgs_remapTupWith
    (V : Ty → Type) {rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)}
    {vsExtra vs1 vs2 : List ((t : Ty) × V t)}
    (hArg : ∀ (vsEx : List ((t : Ty) × V t)) {t : Ty} {a a' : Arg K t},
      rArg vsEx.length a = some a' →
      denoteArg (vsEx ++ vs1) a = denoteArg (vsEx ++ vs2) a') :
    ∀ {ts : List Ty} {args args' : Tup (Arg K) ts},
      remapTupWith rArg vsExtra.length args = some args' →
      denoteArgs (vsExtra ++ vs1) args = denoteArgs (vsExtra ++ vs2) args'
  | [], (), (), _ => rfl
  | _ :: _, (a, rest), _, hr => by
    dsimp only [remapTupWith] at hr
    peel_opt2 h1' : rArg vsExtra.length a, h2' : remapTupWith rArg vsExtra.length rest at hr
    subst hr
    rw [denoteArgs_cons_eq, denoteArgs_cons_eq, hArg vsExtra h1',
      denoteArgs_remapTupWith V hArg h2']

mutual
/-- Lifts single-argument denotation invariance across `remapTFlatWith`. -/
public theorem denote_remapTFlatWith
    (V : Ty → Type) (L : List Ty → Type)
    {rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)}
    {vs1 vs2 : List ((t : Ty) × V t)}
    (hArg : ∀ (vsEx : List ((t : Ty) × V t)) {t : Ty} {a a' : Arg K t},
      rArg vsEx.length a = some a' →
      denoteArg (vsEx ++ vs1) a = denoteArg (vsEx ++ vs2) a')
    {rs : List Ty} :
    ∀ (tf : TFlat rs) (vsExtra : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts))
      {tf' : TFlat rs},
      remapTFlatWith rArg vsExtra.length tf = some tf' →
      denote V L tf (vsExtra ++ vs1) ls = denote V L tf' (vsExtra ++ vs2) ls
  | .let_ (ts := ts) op k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 ha : remapTupWith rArg vsExtra.length op.args,
      hk : remapTFlatWith rArg (vsExtra.length + ts.length) k at hr
    subst hr; rw [denote_let_eq, denote_let_eq, denoteArgs_remapTupWith V hArg ha]
    cases denoteArgs (vsExtra ++ vs2) _ with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext res
      have hRec := denote_remapTFlatWith V L hArg k (pushTup res vsExtra) ls
        (by rwa [PassFlatKit.pushTup_length])
      simpa only [PassFlatKit.pushTup_append] using hRec
  | .roAddr _ k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt1 hk : remapTFlatWith rArg (vsExtra.length + 1) k at hr
    subst hr; dsimp only [denote]; congr 1; funext v
    exact denote_remapTFlatWith V L hArg k (⟨i64, v⟩ :: vsExtra) ls hk
  | .fnAddr _ k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt1 hk : remapTFlatWith rArg (vsExtra.length + 1) k at hr
    subst hr; dsimp only [denote]; congr 1; funext v
    exact denote_remapTFlatWith V L hArg k (⟨i64, v⟩ :: vsExtra) ls hk
  | .load t a k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 ha : rArg vsExtra.length a, hk : remapTFlatWith rArg (vsExtra.length + 1) k at hr
    subst hr; rw [denote_load_eq, denote_load_eq, hArg vsExtra ha]
    cases denoteArg (vsExtra ++ vs2) _ with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext v
      exact denote_remapTFlatWith V L hArg k (⟨t, v⟩ :: vsExtra) ls hk
  | .store v a k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 hv : rArg vsExtra.length v, ha : rArg vsExtra.length a,
      hk : remapTFlatWith rArg vsExtra.length k at hr
    subst hr; rw [denote_store_eq, denote_store_eq, hArg vsExtra hv,
      hArg vsExtra ha, denote_remapTFlatWith V L hArg k vsExtra ls hk]
  | .call _ bs args k _, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 ha : remapTupWith rArg vsExtra.length args,
      hk : remapTFlatWith rArg (vsExtra.length + bs.length) k at hr
    subst hr; rw [denote_call_eq, denote_call_eq, denoteArgs_remapTupWith V hArg ha]
    cases denoteArgs (vsExtra ++ vs2) _ with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext res
      have hRec := denote_remapTFlatWith V L hArg k (pushTup res vsExtra) ls
        (by rwa [PassFlatKit.pushTup_length])
      simpa only [PassFlatKit.pushTup_append] using hRec
  | .callTable _ bs idx args k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 hi : rArg vsExtra.length idx, ha : remapTupWith rArg vsExtra.length args,
      hk : remapTFlatWith rArg (vsExtra.length + bs.length) k at hr
    subst hr
    rw [denote_callTable_eq, denote_callTable_eq, hArg vsExtra hi,
      denoteArgs_remapTupWith V hArg ha]
    cases denoteArg (vsExtra ++ vs2) _ with
    | none => rfl
    | some _ =>
      cases denoteArgs (vsExtra ++ vs2) _ with
      | none => rfl
      | some _ =>
        dsimp only; congr 1; funext res
        have hRec := denote_remapTFlatWith V L hArg k (pushTup res vsExtra) ls
          (by rwa [PassFlatKit.pushTup_length])
        simpa only [PassFlatKit.pushTup_append] using hRec
  | .callInd fn bs args k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 hf : rArg vsExtra.length fn, ha : remapTupWith rArg vsExtra.length args,
      hk : remapTFlatWith rArg (vsExtra.length + bs.length) k at hr
    subst hr
    rw [denote_callInd_eq, denote_callInd_eq, hArg vsExtra hf,
      denoteArgs_remapTupWith V hArg ha]
    cases denoteArg (vsExtra ++ vs2) _ with
    | none => rfl
    | some _ =>
      cases denoteArgs (vsExtra ++ vs2) _ with
      | none => rfl
      | some _ =>
        dsimp only; congr 1; funext res
        have hRec := denote_remapTFlatWith V L hArg k (pushTup res vsExtra) ls
          (by rwa [PassFlatKit.pushTup_length])
        simpa only [PassFlatKit.pushTup_append] using hRec
  | .stackalloc _ _ ts b k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 hb : remapTFlatWith rArg (vsExtra.length + 1) b,
      hk : remapTFlatWith rArg (vsExtra.length + ts.length) k at hr
    subst hr; rw [denote_stackalloc_eq, denote_stackalloc_eq]; congr 1
    · funext p d
      exact denote_remapTFlatWith V L hArg b (⟨i64, p⟩ :: vsExtra) [⟨ts, d⟩] hb
    · funext res
      have hRec := denote_remapTFlatWith V L hArg k (pushTup res vsExtra) ls
        (by rwa [PassFlatKit.pushTup_length])
      simpa only [PassFlatKit.pushTup_append] using hRec
  | .jnz c t e, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 hc : rArg vsExtra.length c, ht : remapTFlatWith rArg vsExtra.length t,
      he : remapTFlatWith rArg vsExtra.length e at hr
    subst hr; rw [denote_jnz_eq, denote_jnz_eq, hArg vsExtra hc,
      denote_remapTFlatWith V L hArg t vsExtra ls ht,
      denote_remapTFlatWith V L hArg e vsExtra ls he]
  | .jump _ args, vsExtra, _, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt1 ha : remapTupWith rArg vsExtra.length args at hr
    subst hr; dsimp only [denote]; rw [denoteArgs_remapTupWith V hArg ha]
  | .ret vs, vsExtra, _, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt1 ha : remapTupWith rArg vsExtra.length vs at hr
    subst hr; dsimp only [denote]; rw [denoteArgs_remapTupWith V hArg ha]
  | .exit _ args, vsExtra, _, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt1 ha : remapTupWith rArg vsExtra.length args at hr
    subst hr; dsimp only [denote]; rw [denoteArgs_remapTupWith V hArg ha]
  | .hlt, _, _, _, hr => by dsimp only [remapTFlatWith] at hr; cases hr; rfl
  | .group bs k, vsExtra, ls, _, hr => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 hb : remapTBlocksWith rArg vsExtra.length bs,
      hk : remapTFlatWith rArg vsExtra.length k at hr
    subst hr; rw [denote_group_eq, denote_group_eq]; congr 1
    · funext Js; exact denoteB_remapTBlocksWith V L hArg bs vsExtra (pushTup Js ls) hb
    · funext Js; exact denote_remapTFlatWith V L hArg k vsExtra (pushTup Js ls) hk

/-- Lifts single-argument denotation invariance across `remapTBlocksWith`. -/
private theorem denoteB_remapTBlocksWith
    (V : Ty → Type) (L : List Ty → Type)
    {rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)}
    {vs1 vs2 : List ((t : Ty) × V t)}
    (hArg : ∀ (vsEx : List ((t : Ty) × V t)) {t : Ty} {a a' : Arg K t},
      rArg vsEx.length a = some a' →
      denoteArg (vsEx ++ vs1) a = denoteArg (vsEx ++ vs2) a')
    {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vsExtra : List ((t : Ty) × V t))
      (ls : List ((ts : List Ty) × L ts)) {bs' : TBlocks rs sig},
      remapTBlocksWith rArg vsExtra.length bs = some bs' →
      denoteB V L bs (vsExtra ++ vs1) ls = denoteB V L bs' (vsExtra ++ vs2) ls
  | _, .nil, _, _, _, hr => by dsimp only [remapTBlocksWith] at hr; cases hr; rfl
  | _, .cons (ts := ts) b bs, vsExtra, ls, _, hr => by
    dsimp only [remapTBlocksWith] at hr
    peel_opt2 hb : remapTFlatWith rArg (vsExtra.length + ts.length) b,
      hbs : remapTBlocksWith rArg vsExtra.length bs at hr
    subst hr; rw [denoteB_cons_eq, denoteB_cons_eq]; congr 1
    · funext xs
      have hRec := denote_remapTFlatWith V L hArg b (pushTup xs vsExtra) ls
        (by rwa [PassFlatKit.pushTup_length])
      simpa only [PassFlatKit.pushTup_append] using hRec
    · exact denoteB_remapTBlocksWith V L hArg bs vsExtra ls hbs
end

mutual
/-- Call-closure preservation for `remapTFlatWith`. -/
public theorem remapTFlatWith_callsOk
    {allowed : List SigEntry} {exits : List Sym}
    {rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)} {rs : List Ty} :
    ∀ (tf : TFlat rs) (extra : Nat) {tf' : TFlat rs},
      remapTFlatWith rArg extra tf = some tf' →
      callsOkTF allowed exits tf → callsOkTF allowed exits tf'
  | .let_ (ts := ts) op k, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTupWith rArg extra op.args,
      h2 : remapTFlatWith rArg (extra + ts.length) k at hr
    subst hr; dsimp only [callsOkTF] at h ⊢; exact remapTFlatWith_callsOk k (extra + ts.length) h2 h
  | .roAddr _ k, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h2 : remapTFlatWith rArg (extra + 1) k at hr
    subst hr; dsimp only [callsOkTF] at h ⊢; exact remapTFlatWith_callsOk k (extra + 1) h2 h
  | .fnAddr _ k, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h2 : remapTFlatWith rArg (extra + 1) k at hr
    subst hr; dsimp only [callsOkTF] at h ⊢; exact remapTFlatWith_callsOk k (extra + 1) h2 h
  | .load _ a k, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : rArg extra a, h2 : remapTFlatWith rArg (extra + 1) k at hr
    subst hr; dsimp only [callsOkTF] at h ⊢; exact remapTFlatWith_callsOk k (extra + 1) h2 h
  | .store v a k, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 h1 : rArg extra v, h2 : rArg extra a, h3 : remapTFlatWith rArg extra k at hr
    subst hr; dsimp only [callsOkTF] at h ⊢; exact remapTFlatWith_callsOk k extra h3 h
  | .call _ bs args k _, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTupWith rArg extra args,
      h2 : remapTFlatWith rArg (extra + bs.length) k at hr
    subst hr; exact ⟨h.1, remapTFlatWith_callsOk k (extra + bs.length) h2 h.2⟩
  | .callTable _ bs idx args k, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 h0 : rArg extra idx, h1 : remapTupWith rArg extra args,
      h2 : remapTFlatWith rArg (extra + bs.length) k at hr
    subst hr; exact ⟨h.1, remapTFlatWith_callsOk k (extra + bs.length) h2 h.2⟩
  | .callInd fn bs args k, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 h0 : rArg extra fn, h1 : remapTupWith rArg extra args,
      h2 : remapTFlatWith rArg (extra + bs.length) k at hr
    subst hr; dsimp only [callsOkTF] at h ⊢; exact remapTFlatWith_callsOk k (extra + bs.length) h2 h
  | .stackalloc _ _ ts b k, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTFlatWith rArg (extra + 1) b,
      h2 : remapTFlatWith rArg (extra + ts.length) k at hr
    subst hr; exact ⟨remapTFlatWith_callsOk b (extra + 1) h1 h.1,
      remapTFlatWith_callsOk k (extra + ts.length) h2 h.2⟩
  | .jnz c t e, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr
    peel_opt3 h1 : rArg extra c, h2 : remapTFlatWith rArg extra t,
      h3 : remapTFlatWith rArg extra e at hr
    subst hr; exact ⟨remapTFlatWith_callsOk t extra h2 h.1, remapTFlatWith_callsOk e extra h3 h.2⟩
  | .jump _ args, extra, _, hr, _ => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h1 : remapTupWith rArg extra args at hr
    subst hr; trivial
  | .ret vs, extra, _, hr, _ => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h1 : remapTupWith rArg extra vs at hr
    subst hr; trivial
  | .exit _ args, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr; peel_opt1 h1 : remapTupWith rArg extra args at hr
    subst hr; exact h
  | .hlt, _, _, hr, h => by dsimp only [remapTFlatWith] at hr; cases hr; exact h
  | .group bs k, extra, _, hr, h => by
    dsimp only [remapTFlatWith] at hr
    peel_opt2 h1 : remapTBlocksWith rArg extra bs, h2 : remapTFlatWith rArg extra k at hr
    subst hr
    exact ⟨remapTBlocksWith_callsOk bs extra h1 h.1, remapTFlatWith_callsOk k extra h2 h.2⟩

/-- Call-closure preservation for `remapTBlocksWith`. -/
private theorem remapTBlocksWith_callsOk
    {allowed : List SigEntry} {exits : List Sym}
    {rArg : Nat → {t : Ty} → Arg K t → Option (Arg K t)} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (extra : Nat)
      {bs' : TBlocks rs sig},
      remapTBlocksWith rArg extra bs = some bs' →
      callsOkBs allowed exits bs → callsOkBs allowed exits bs'
  | _, .nil, _, _, hr, _ => by dsimp only [remapTBlocksWith] at hr; cases hr; trivial
  | _, .cons (ts := ts) b bs, extra, _, hr, h => by
    dsimp only [remapTBlocksWith] at hr
    peel_opt2 h1 : remapTFlatWith rArg (extra + ts.length) b,
      h2 : remapTBlocksWith rArg extra bs at hr
    subst hr; exact ⟨remapTFlatWith_callsOk b (extra + ts.length) h1 h.1,
      remapTBlocksWith_callsOk bs extra h2 h.2⟩
end

local macro "peel_w64_base" w:ident : tactic =>
  `(tactic|
    rcases ($w) with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)

/-- Generic eliminator for 32/64-bit single-IV `jump 0` group dispatchers (avoids `.olean`
`match_1` leaks and avoids duplicating branch ASTs across 66 width cases). -/
public theorem singleJump0_cases {β : Type} {rs : List Ty} (ts0 : List Ty) (k : TFlat rs)
    (f32 : Arg K i32 → β) (f64 : Arg K i64 → β) (dflt : List Ty → TFlat rs → β) :
    (∃ initArg : Arg K i32,
      ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()) ∧
      (match ts0, k with
        | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) => f32 initArg
        | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) => f64 initArg
        | ts, k' => dflt ts k') = f32 initArg) ∨
    (∃ initArg : Arg K i64,
      ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧
      (match ts0, k with
        | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) => f32 initArg
        | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) => f64 initArg
        | ts, k' => dflt ts k') = f64 initArg) ∨
    (match ts0, k with
      | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) => f32 initArg
      | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) => f64 initArg
      | ts, k' => dflt ts k') = dflt ts0 k := by
  rcases ts0 with _ | ⟨t0, tsRest⟩
  · exact Or.inr (Or.inr rfl)
  · cases t0 with
    | bool | float _ | pair _ _ => exact Or.inr (Or.inr rfl)
    | bits w =>
      peel_w64_base w <;> try exact Or.inr (Or.inr rfl)
      · cases tsRest with
        | cons _ _ => exact Or.inr (Or.inr rfl)
        | nil =>
          cases k with
          | jump j args =>
            rename_i tsJ
            rcases tsJ with _ | ⟨tj, tsJRest⟩
            · exact Or.inr (Or.inr rfl)
            · cases tj with
              | bool | float _ | pair _ _ => exact Or.inr (Or.inr rfl)
              | bits wj =>
                peel_w64_base wj <;> try exact Or.inr (Or.inr rfl)
                cases tsJRest with
                | cons _ _ => exact Or.inr (Or.inr rfl)
                | nil =>
                  cases j with
                  | succ _ => exact Or.inr (Or.inr rfl)
                  | zero => rcases args with ⟨initArg, ⟨⟩⟩; exact Or.inl ⟨initArg, rfl, rfl, rfl⟩
          | _ => exact Or.inr (Or.inr rfl)
      · cases tsRest with
        | cons _ _ => exact Or.inr (Or.inr rfl)
        | nil =>
          cases k with
          | jump j args =>
            rename_i tsJ
            rcases tsJ with _ | ⟨tj, tsJRest⟩
            · exact Or.inr (Or.inr rfl)
            · cases tj with
              | bool | float _ | pair _ _ => exact Or.inr (Or.inr rfl)
              | bits wj =>
                peel_w64_base wj <;> try exact Or.inr (Or.inr rfl)
                cases tsJRest with
                | cons _ _ => exact Or.inr (Or.inr rfl)
                | nil =>
                  cases j with
                  | succ _ => exact Or.inr (Or.inr rfl)
                  | zero =>
                    rcases args with ⟨initArg, ⟨⟩⟩; exact Or.inr (Or.inl ⟨initArg, rfl, rfl, rfl⟩)
          | _ => exact Or.inr (Or.inr rfl)

/-- Equality-inversion form of `singleJump0_cases` with arbitrary fallback `dflt ts0 k`. -/
public theorem singleJump0_elim_dflt {β : Type} {rs ts0 : List Ty} {k : TFlat rs} {y : β}
    {f32 : Arg K i32 → β} {f64 : Arg K i64 → β} {dflt : List Ty → TFlat rs → β}
    (h : (match ts0, k with
      | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) => f32 initArg
      | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) => f64 initArg
      | ts, k' => dflt ts k') = y) :
    (∃ initArg : Arg K i32,
      ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()) ∧ f32 initArg = y) ∨
    (∃ initArg : Arg K i64,
      ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧ f64 initArg = y) ∨
    dflt ts0 k = y := by
  rcases singleJump0_cases ts0 k f32 f64 dflt with
    ⟨initArg, h1, h2, hEq⟩ | ⟨initArg, h1, h2, hEq⟩ | hEq
  · exact Or.inl ⟨initArg, h1, h2, hEq ▸ h⟩
  · exact Or.inr (Or.inl ⟨initArg, h1, h2, hEq ▸ h⟩)
  · exact Or.inr (Or.inr (hEq ▸ h))

/-- `Option`-returning specialization of `singleJump0_cases`. -/
public theorem singleJump0_elim {α : Type} {rs ts0 : List Ty} {k : TFlat rs} {res : α}
    {f32 : Arg K i32 → Option α} {f64 : Arg K i64 → Option α}
    (h : (match ts0, k with
      | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) => f32 initArg
      | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) => f64 initArg
      | _, _ => none) = some res) :
    (∃ initArg : Arg K i32,
      ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()) ∧ f32 initArg = some res) ∨
    (∃ initArg : Arg K i64,
      ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧ f64 initArg = some res) := by
  rcases singleJump0_elim_dflt h with h32 | h64 | hNone
  · exact Or.inl h32
  · exact Or.inr h64
  · cases hNone

/-- 64-bit-only `Option` specialization for `widenFillSingle`. -/
public theorem singleJump0_64_elim {α : Type} {rs ts0 : List Ty} {k : TFlat rs} {res : α}
    {f64 : Arg K i64 → Option α}
    (h : (match ts0, k with
      | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) => f64 initArg
      | _, _ => none) = some res) :
    ∃ initArg : Arg K i64,
      ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧ f64 initArg = some res := by
  rcases ts0 with _ | ⟨t0, tsRest⟩
  · cases h
  · cases t0 with
    | bool | float _ | pair _ _ => cases h
    | bits w =>
      peel_w64_base w <;> try cases h
      cases tsRest with
      | cons _ _ => cases h
      | nil =>
        cases k with
        | jump j args =>
          rename_i tsJ
          rcases tsJ with _ | ⟨tj, tsJRest⟩
          · cases h
          · cases tj with
            | bool | float _ | pair _ _ => cases h
            | bits wj =>
              peel_w64_base wj <;> try cases h
              cases tsJRest with
              | cons _ _ => cases h
              | nil =>
                cases j with
                | succ _ => cases h
                | zero => rcases args with ⟨initArg, ⟨⟩⟩; exact ⟨initArg, rfl, rfl, h⟩
        | _ => cases h

end LeanQbe.T.ZeroPeel
