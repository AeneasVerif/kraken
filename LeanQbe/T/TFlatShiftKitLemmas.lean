module

public import LeanQbe.T.TFlatShiftKit
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.PassFlatKit

/-!
# Soundness, Well-Scopedness, & `CallsOk` Kit for `TFlatShiftKit`

Consolidates `wfCheck`, `denote`, and `PassFlatKit.callsOkTF`/`callsOkBs` preservation lemmas for
`shiftArgAbove`, `shiftTupAbove`, `shiftTFlat`, `shiftTBlocks`, `shiftLabelsTFlat`, and
`shiftLabelsTBlocks`, along with foundational `TFlat` unfolding equations and mid-list context
insertion lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T

namespace TFlatShiftKit

/-! ## 1. Unfolding equations & context-append helpers -/

@[grind =] public theorem denoteArgs_nil_eq {V : Ty → Type} (vs : List ((t : Ty) × V t)) :
    denoteArgs vs (ts := []) () = some () := rfl

@[grind =] public theorem denoteArgs_cons_eq {V : Ty → Type} (vs : List ((t : Ty) × V t))
    {t : Ty} {ts : List Ty} (a : Arg K t) (as : Tup (Arg K) ts) :
    denoteArgs vs (ts := t :: ts) (a, as) =
      match denoteArg vs a, denoteArgs vs as with
      | some a', some as' => some (a', as')
      | _, _ => none := rfl

@[grind =] public theorem wfCheck_let_eq {rs ts : List Ty} (G : List Ty) (D : List (List Ty))
    (op : Op K ts) (k : TFlat rs) :
    (TFlat.let_ op k).wfCheck G D = (checkArgs G op.args && k.wfCheck (pushTypes ts G) D) := rfl

@[grind =] public theorem wfCheck_roAddr_eq {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (sym : Sym) (k : TFlat rs) :
    (TFlat.roAddr sym k).wfCheck G D = k.wfCheck (i64 :: G) D := rfl

@[grind =] public theorem wfCheck_fnAddr_eq {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (sym : Sym) (k : TFlat rs) :
    (TFlat.fnAddr sym k).wfCheck G D = k.wfCheck (i64 :: G) D := rfl

@[grind =] public theorem wfCheck_load_eq {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (t : Ty) (a : Arg K i64) (k : TFlat rs) :
    (TFlat.load t a k).wfCheck G D = (checkArg G i64 a && k.wfCheck (t :: G) D) := rfl

@[grind =] public theorem wfCheck_store_eq {rs : List Ty} (G : List Ty) (D : List (List Ty))
    {u : Ty} (v : Arg K u) (a : Arg K i64) (k : TFlat rs) :
    (TFlat.store v a k).wfCheck G D =
      (checkArg G u v && checkArg G i64 a && k.wfCheck G D) := rfl

@[grind =] public theorem wfCheck_call_eq {rs as : List Ty} {hint : InlineHint}
    (G : List Ty) (D : List (List Ty))
    (f : Sym) (bs : List Ty) (args : Tup (Arg K) as) (k : TFlat rs) :
    (TFlat.call f bs (hint := hint) args k).wfCheck G D =
      (checkArgs G args && k.wfCheck (pushTypes bs G) D) := rfl

@[grind =] public theorem wfCheck_callTable_eq {rs as : List Ty} (G : List Ty) (D : List (List Ty))
    (tbl : CallTable) (bs : List Ty) (idx : Arg K i32) (args : Tup (Arg K) as) (k : TFlat rs) :
    (TFlat.callTable tbl bs idx args k).wfCheck G D =
      (checkArg G i32 idx && checkArgs G args && k.wfCheck (pushTypes bs G) D) := rfl

@[grind =] public theorem wfCheck_callInd_eq {rs as : List Ty} (G : List Ty) (D : List (List Ty))
    (fn : Arg K i64) (bs : List Ty) (args : Tup (Arg K) as) (k : TFlat rs) :
    (TFlat.callInd fn bs args k).wfCheck G D =
      (checkArg G i64 fn && checkArgs G args && k.wfCheck (pushTypes bs G) D) := rfl

@[grind =] public theorem wfCheck_stackalloc_eq {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (size align : Nat) (ts : List Ty) (body k : TFlat rs) :
    (TFlat.stackalloc size align ts body k).wfCheck G D =
      (body.wfCheck (i64 :: G) [ts] && k.wfCheck (pushTypes ts G) D) := rfl

@[grind =] public theorem wfCheck_jnz_eq {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (c : Arg K .bool) (t e : TFlat rs) :
    (TFlat.jnz c t e).wfCheck G D =
      (checkArg G .bool c && t.wfCheck G D && e.wfCheck G D) := rfl

@[grind =] public theorem wfCheck_group_eq {rs : List Ty} {sig : List (List Ty)}
    (G : List Ty) (D : List (List Ty)) (bs : TBlocks rs sig) (k : TFlat rs) :
    (TFlat.group bs k).wfCheck G D =
      (bs.wfCheck G (pushTypes sig D) && k.wfCheck G (pushTypes sig D)) := rfl

@[grind =] public theorem wfCheckB_cons_eq {rs : List Ty} {ts : List Ty} {sig : List (List Ty)}
    (G : List Ty) (D : List (List Ty)) (b : TFlat rs) (bs : TBlocks rs sig) :
    (TBlocks.cons (ts := ts) b bs).wfCheck G D =
      (b.wfCheck (pushTypes ts G) D && bs.wfCheck G D) := rfl

@[grind =] public theorem denote_let_eq (V : Ty → Type) (L : List Ty → Type) {rs ts : List Ty}
    (op : Op K ts) (k : TFlat rs) (vs : List ((t : Ty) × V t))
    (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.let_ op k) vs ls =
      match denoteArgs vs op.args with
      | some args' => .let_ ⟨op.code, args'⟩ (fun res => denote V L k (pushTup res vs) ls)
      | none => .hlt := rfl

@[grind =] public theorem denote_roAddr_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    (sym : Sym) (k : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.roAddr sym k) vs ls =
      .roAddr sym (fun p => denote V L k (⟨i64, p⟩ :: vs) ls) := rfl

@[grind =] public theorem denote_fnAddr_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    (sym : Sym) (k : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.fnAddr sym k) vs ls =
      .fnAddr sym (fun p => denote V L k (⟨i64, p⟩ :: vs) ls) := rfl

@[grind =] public theorem denote_load_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    (t : Ty) (a : Arg K i64) (k : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.load t a k) vs ls =
      match denoteArg vs a with
      | some a' => .load t a' (fun v => denote V L k (⟨t, v⟩ :: vs) ls)
      | none => .hlt := rfl

@[grind =] public theorem denote_store_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {t : Ty} (v : Arg K t) (a : Arg K i64) (k : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.store v a k) vs ls =
      match denoteArg vs v, denoteArg vs a with
      | some v', some a' => .store v' a' (denote V L k vs ls)
      | _, _ => .hlt := rfl

@[grind =] public theorem denote_call_eq (V : Ty → Type) (L : List Ty → Type) {rs as : List Ty}
    {hint : InlineHint} (f : Sym) (bs : List Ty) (args : Tup (Arg K) as) (k : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.call f bs (hint := hint) args k) vs ls =
      match denoteArgs vs args with
      | some args' =>
        .call f (hint := hint) args' (fun (res : Tup V bs) => denote V L k (pushTup res vs) ls)
      | none => .hlt := rfl

@[grind =] public theorem denote_callTable_eq (V : Ty → Type) (L : List Ty → Type) {rs as : List Ty}
    (tbl : CallTable) (bs : List Ty) (idx : Arg K i32) (args : Tup (Arg K) as) (k : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.callTable tbl bs idx args k) vs ls =
      match denoteArg vs idx, denoteArgs vs args with
      | some idx', some args' =>
        .callTable tbl idx' args' (fun (res : Tup V bs) => denote V L k (pushTup res vs) ls)
      | _, _ => .hlt := rfl

@[grind =] public theorem denote_callInd_eq (V : Ty → Type) (L : List Ty → Type) {rs as : List Ty}
    (fn : Arg K i64) (bs : List Ty) (args : Tup (Arg K) as) (k : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.callInd fn bs args k) vs ls =
      match denoteArg vs fn, denoteArgs vs args with
      | some fn', some args' =>
        .callInd fn' args' (fun (res : Tup V bs) => denote V L k (pushTup res vs) ls)
      | _, _ => .hlt := rfl

@[grind =] public theorem denote_stackalloc_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    (size align : Nat) (ts : List Ty) (body k : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.stackalloc size align ts body k) vs ls =
      .stackalloc size align (ts := ts)
        (fun p d => denote V L body (⟨i64, p⟩ :: vs) [⟨ts, d⟩])
        (fun res => denote V L k (pushTup res vs) ls) := rfl

@[grind =] public theorem denote_jnz_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    (c : Arg K .bool) (t e : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.jnz c t e) vs ls =
      match denoteArg vs c with
      | some c' => .jnz c' (denote V L t vs ls) (denote V L e vs ls)
      | none => .hlt := rfl

@[grind =] public theorem denote_group_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {sig : List (List Ty)} (bs : TBlocks rs sig) (k : TFlat rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.group bs k) vs ls =
      .group (fun Js => denoteB V L bs vs (pushTup Js ls))
        (fun Js => denote V L k vs (pushTup Js ls)) := rfl

@[grind =] public theorem denoteB_cons_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {ts : List Ty} {sig : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denoteB V L (.cons (ts := ts) b bs) vs ls =
      .cons (fun xs => denote V L b (pushTup xs vs) ls) (denoteB V L bs vs ls) := rfl

@[grind =] public theorem wfCheck_jump_eq {rs ts : List Ty} (G : List Ty) (D : List (List Ty))
    (j : Nat) (args : Tup (Arg K) ts) :
    (TFlat.jump (rs := rs) j args).wfCheck G D =
      ((match listGet? D j with
        | some ts' => match listTyDecEq ts' ts with | isTrue _ => true | isFalse _ => false
        | none => false) && checkArgs G args) := rfl

@[grind =] public theorem wfCheck_ret_eq {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (vs : Tup (Arg K) rs) :
    (TFlat.ret vs).wfCheck G D = checkArgs G vs := rfl

@[grind =] public theorem wfCheck_exit_eq {rs as : List Ty} (G : List Ty) (D : List (List Ty))
    (f : Sym) (args : Tup (Arg K) as) :
    (TFlat.exit (rs := rs) f args).wfCheck G D = checkArgs G args := rfl

@[grind =] public theorem wfCheck_hlt_eq {rs : List Ty} (G : List Ty) (D : List (List Ty)) :
    (TFlat.hlt : TFlat rs).wfCheck G D = true := rfl

@[grind =] public theorem wfCheckB_nil_eq {rs : List Ty} (G : List Ty) (D : List (List Ty)) :
    (TBlocks.nil : TBlocks rs []).wfCheck G D = true := rfl

@[grind =] public theorem denote_jump_eq (V : Ty → Type) (L : List Ty → Type) {rs ts : List Ty}
    (j : Nat) (args : Tup (Arg K) ts)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.jump j args : TFlat rs) vs ls =
      match lookupL ls ts j, denoteArgs vs args with
      | some l', some args' => .jump l' args'
      | _, _ => .hlt := rfl

@[grind =] public theorem denote_ret_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    (vsA : Tup (Arg K) rs)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.ret vsA) vs ls =
      match denoteArgs vs vsA with | some vs' => .ret vs' | none => .hlt := rfl

@[grind =] public theorem denote_exit_eq (V : Ty → Type) (L : List Ty → Type) {rs as : List Ty}
    (f : Sym) (args : Tup (Arg K) as)
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.exit f args : TFlat rs) vs ls =
      match denoteArgs vs args with | some args' => .exit f args' | none => .hlt := rfl

@[grind =] public theorem denote_hlt_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denote V L (.hlt : TFlat rs) vs ls = .hlt := rfl

@[grind =] public theorem denoteB_nil_eq (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    (vs : List ((t : Ty) × V t)) (ls : List ((ts : List Ty) × L ts)) :
    denoteB V L (.nil : TBlocks rs []) vs ls = .nil := rfl

@[grind =] public theorem pushTypes_nil_eq {α : Type} (G : List α) : pushTypes [] G = G := rfl

@[grind =] public theorem pushTypes_cons_eq {α : Type} (t : α) (ts G : List α) :
    pushTypes (t :: ts) G = pushTypes ts (t :: G) := rfl

@[grind =] public theorem pushTup_nil_eq {α : Type} {f : α → Type} (acc : List ((x : α) × f x)) :
    pushTup (f := f) (as := []) () acc = acc := rfl

@[grind =] public theorem pushTup_cons_eq {α : Type} {f : α → Type} {t : α} {ts : List α}
    (x : f t) (xs : Tup f ts) (acc : List ((x : α) × f x)) :
    pushTup (f := f) (as := t :: ts) (x, xs) acc = pushTup xs (⟨t, x⟩ :: acc) := rfl

@[grind =] public theorem listGet?_nil_eq {α : Type} (i : Nat) :
    listGet? ([] : List α) i = none := rfl

@[grind =] public theorem listGet?_cons_zero_eq {α : Type} (x : α) (xs : List α) :
    listGet? (x :: xs) 0 = some x := rfl

@[grind =] public theorem listGet?_cons_succ_eq {α : Type} (x : α) (xs : List α) (i : Nat) :
    listGet? (x :: xs) (i + 1) = listGet? xs i := rfl

public theorem pushTup_append {α : Type} {f : α → Type} :
    {ts : List α} → (xs : Tup f ts) → (a b : List ((x : α) × f x)) →
    pushTup xs (a ++ b) = pushTup xs a ++ b
  | [], (), _, _ => rfl
  | _ :: _, (x, xs), a, b => by
    have h := pushTup_append xs (⟨_, x⟩ :: a) b
    dsimp only [pushTup]
    rw [← List.cons_append]
    exact h

public theorem pushTypes_append {α : Type} :
    (ts a b : List α) → pushTypes ts (a ++ b) = pushTypes ts a ++ b
  | [], _, _ => rfl
  | t :: ts, a, b => pushTypes_append ts (t :: a) b

public theorem pushTypes_length {α : Type} :
    (ts G : List α) → (pushTypes ts G).length = G.length + ts.length
  | [], _ => rfl
  | t :: ts, G => by
    have h := pushTypes_length ts (t :: G)
    dsimp only [pushTypes]
    rw [List.length_cons] at h
    rw [List.length_cons]
    omega

public theorem CtxTypes_length {α : Type} {f : α → Type} :
    {G : List α} → {vs : List ((x : α) × f x)} → CtxTypes G vs → vs.length = G.length
  | _, _, .nil => rfl
  | _, _, .cons h => by rw [List.length_cons, List.length_cons, CtxTypes_length h]

public theorem CtxTypes_append {α : Type} {f : α → Type} {G₁ G₂ : List α}
    {vs₁ vs₂ : List ((x : α) × f x)} (h₁ : CtxTypes G₁ vs₁) (h₂ : CtxTypes G₂ vs₂) :
    CtxTypes (G₁ ++ G₂) (vs₁ ++ vs₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons _ ih => exact .cons ih

public theorem listGet?_append_mid_lt {α : Type} :
    (pre mid post : List α) → (i : Nat) → i < pre.length →
    listGet? (pre ++ (mid ++ post)) i = listGet? (pre ++ post) i
  | [], _, _, _, hi => by simp at hi
  | _ :: _, _, _, 0, _ => rfl
  | _ :: pre, mid, post, i + 1, hi =>
    listGet?_append_mid_lt pre mid post i (Nat.lt_of_succ_lt_succ hi)

public theorem listGet?_append_mid_ge {α : Type} :
    (pre mid post : List α) → (i : Nat) → pre.length ≤ i →
    listGet? (pre ++ (mid ++ post)) (i + mid.length) = listGet? (pre ++ post) i
  | [], mid, post, i, _ => by
    simp only [List.nil_append]
    induction mid with
    | nil => rfl
    | cons _ mid ih =>
      show listGet? (_ :: (mid ++ post)) (i + (mid.length + 1)) = listGet? post i
      rw [← Nat.add_assoc]
      exact ih
  | _ :: pre, mid, post, 0, hi => by simp at hi
  | _ :: pre, mid, post, i + 1, hi => by
    have h : (i + 1) + mid.length = (i + mid.length) + 1 := by omega
    rw [h]
    exact listGet?_append_mid_ge pre mid post i (Nat.le_of_succ_le_succ hi)

public theorem lookupV_append_mid {V : Ty → Type} (vsPre vsNew vsPost : List ((t : Ty) × V t))
    (t : Ty) (i : Nat) :
    lookupV (vsPre ++ (vsNew ++ vsPost)) t
        (if i >= vsPre.length then i + vsNew.length else i) =
      lookupV (vsPre ++ vsPost) t i := by
  dsimp only [lookupV]
  by_cases hi : vsPre.length ≤ i
  · simp only [ge_iff_le, hi, ↓reduceIte]
    rw [listGet?_append_mid_ge vsPre vsNew vsPost i hi]
  · have hlt : i < vsPre.length := Nat.lt_of_not_le hi
    simp only [ge_iff_le, hi, ↓reduceIte]
    rw [listGet?_append_mid_lt vsPre vsNew vsPost i hlt]

public theorem lookupL_append_mid_lt {L : List Ty → Type}
    (lsPre lsMid lsPost : List ((ts : List Ty) × L ts)) (ts : List Ty) {i : Nat}
    (hlt : i < lsPre.length) :
    lookupL (lsPre ++ (lsMid ++ lsPost)) ts i = lookupL (lsPre ++ lsPost) ts i := by
  dsimp only [lookupL]
  rw [listGet?_append_mid_lt lsPre lsMid lsPost i hlt]

public theorem lookupL_append_mid_ge {L : List Ty → Type}
    (lsPre lsMid lsPost : List ((ts : List Ty) × L ts)) (ts : List Ty) {i : Nat}
    (hge : lsPre.length ≤ i) :
    lookupL (lsPre ++ (lsMid ++ lsPost)) ts (i + lsMid.length) =
      lookupL (lsPre ++ lsPost) ts i := by
  dsimp only [lookupL]
  rw [listGet?_append_mid_ge lsPre lsMid lsPost i hge]

public theorem lookupL_append_drop {L : List Ty → Type}
    (ls1 ls2 : List ((ts : List Ty) × L ts)) (ts : List Ty) :
    lookupL (ls1 ++ ls2) ts ls1.length = lookupL ls2 ts 0 := by
  have h := lookupL_append_mid_ge (L := L) ([] : List ((ts : List Ty) × L ts)) ls1 ls2 ts
    (i := 0) (Nat.zero_le _)
  simpa using h

/-! ## 2. Variable shifting (`shiftArgAbove`, `shiftTupAbove`, `shiftTFlat`, `shiftTBlocks`) -/

public theorem denoteArg_shiftArgAbove {V : Ty → Type} (vsPre vsNew vsPost : List ((t : Ty) × V t))
    {t : Ty} (a : Arg K t) :
    denoteArg (vsPre ++ (vsNew ++ vsPost)) (shiftArgAbove vsPre.length vsNew.length a) =
      denoteArg (vsPre ++ vsPost) a := by
  cases a with
  | imm c => rfl
  | var i =>
    dsimp only [shiftArgAbove]
    by_cases hi : vsPre.length ≤ i
    · have h1 := lookupV_append_mid vsPre vsNew vsPost t i
      simp only [ge_iff_le, hi, ↓reduceIte] at h1 ⊢
      dsimp only [denoteArg]; rw [h1]
    · have h1 := lookupV_append_mid vsPre vsNew vsPost t i
      simp only [ge_iff_le, hi, ↓reduceIte] at h1 ⊢
      dsimp only [denoteArg]; rw [h1]

public theorem denoteArgs_shiftTupAbove {V : Ty → Type}
    (vsPre vsNew vsPost : List ((t : Ty) × V t)) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    denoteArgs (vsPre ++ (vsNew ++ vsPost)) (shiftTupAbove vsPre.length vsNew.length args) =
      denoteArgs (vsPre ++ vsPost) args
  | [], () => rfl
  | _ :: _, (a, as) => by
    dsimp only [shiftTupAbove]
    rw [denoteArgs_cons_eq, denoteArgs_cons_eq, denoteArg_shiftArgAbove,
      denoteArgs_shiftTupAbove vsPre vsNew vsPost as]

public theorem checkArg_shiftArgAbove (GPre GNew GPost : List Ty) (t : Ty) (a : Arg K t) :
    checkArg (GPre ++ (GNew ++ GPost)) t (shiftArgAbove GPre.length GNew.length a) =
      checkArg (GPre ++ GPost) t a := by
  cases a with
  | imm c => rfl
  | var i =>
    dsimp only [shiftArgAbove]
    by_cases hi : GPre.length ≤ i
    · simp only [ge_iff_le, hi, ↓reduceIte]; dsimp only [checkArg]
      rw [listGet?_append_mid_ge GPre GNew GPost i hi]
    · have hlt : i < GPre.length := Nat.lt_of_not_le hi
      simp only [ge_iff_le, hi, ↓reduceIte]; dsimp only [checkArg]
      rw [listGet?_append_mid_lt GPre GNew GPost i hlt]

public theorem checkArgs_shiftTupAbove (GPre GNew GPost : List Ty) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    checkArgs (GPre ++ (GNew ++ GPost)) (shiftTupAbove GPre.length GNew.length args) =
      checkArgs (GPre ++ GPost) args
  | [], () => rfl
  | _ :: _, (a, as) => by
    dsimp only [shiftTupAbove, checkArgs]
    rw [checkArg_shiftArgAbove, checkArgs_shiftTupAbove GPre GNew GPost as]

mutual
public theorem wfCheck_shiftTFlat {rs : List Ty} (GPre GNew GPost : List Ty) (D : List (List Ty)) :
    (tf : TFlat rs) →
    (shiftTFlat GPre.length GNew.length tf).wfCheck (GPre ++ (GNew ++ GPost)) D =
      tf.wfCheck (GPre ++ GPost) D
  | .let_ (ts := ts) ⟨code, args⟩ k => by
    unfold shiftTFlat
    rw [wfCheck_let_eq, wfCheck_let_eq, checkArgs_shiftTupAbove]
    have hk := wfCheck_shiftTFlat (pushTypes ts GPre) GNew GPost D k
    rw [pushTypes_length] at hk
    rw [pushTypes_append, pushTypes_append, hk]
  | .roAddr _ k => by
    unfold shiftTFlat
    rw [wfCheck_roAddr_eq, wfCheck_roAddr_eq]
    have hk := wfCheck_shiftTFlat (i64 :: GPre) GNew GPost D k
    rw [List.cons_append, List.cons_append] at hk
    exact hk
  | .fnAddr _ k => by
    unfold shiftTFlat
    rw [wfCheck_fnAddr_eq, wfCheck_fnAddr_eq]
    have hk := wfCheck_shiftTFlat (i64 :: GPre) GNew GPost D k
    rw [List.cons_append, List.cons_append] at hk
    exact hk
  | .load t a k => by
    unfold shiftTFlat
    rw [wfCheck_load_eq, wfCheck_load_eq, checkArg_shiftArgAbove]
    have hk := wfCheck_shiftTFlat (t :: GPre) GNew GPost D k
    rw [List.cons_append, List.cons_append] at hk
    exact congrArg _ hk
  | .store v a k => by
    unfold shiftTFlat
    rw [wfCheck_store_eq, wfCheck_store_eq, checkArg_shiftArgAbove, checkArg_shiftArgAbove,
      wfCheck_shiftTFlat GPre GNew GPost D k]
  | .call f bs args k _ => by
    unfold shiftTFlat
    rw [wfCheck_call_eq, wfCheck_call_eq, checkArgs_shiftTupAbove]
    have hk := wfCheck_shiftTFlat (pushTypes bs GPre) GNew GPost D k
    rw [pushTypes_length] at hk
    rw [pushTypes_append, pushTypes_append, hk]
  | .callTable tbl bs idx args k => by
    unfold shiftTFlat
    rw [wfCheck_callTable_eq, wfCheck_callTable_eq, checkArg_shiftArgAbove,
      checkArgs_shiftTupAbove]
    have hk := wfCheck_shiftTFlat (pushTypes bs GPre) GNew GPost D k
    rw [pushTypes_length] at hk
    rw [pushTypes_append, pushTypes_append, hk]
  | .callInd fn bs args k => by
    unfold shiftTFlat
    rw [wfCheck_callInd_eq, wfCheck_callInd_eq, checkArg_shiftArgAbove,
      checkArgs_shiftTupAbove]
    have hk := wfCheck_shiftTFlat (pushTypes bs GPre) GNew GPost D k
    rw [pushTypes_length] at hk
    rw [pushTypes_append, pushTypes_append, hk]
  | .stackalloc size align ts body k => by
    unfold shiftTFlat
    rw [wfCheck_stackalloc_eq, wfCheck_stackalloc_eq]
    have hb := wfCheck_shiftTFlat (i64 :: GPre) GNew GPost [ts] body
    rw [List.length_cons, List.cons_append, List.cons_append] at hb
    have hk := wfCheck_shiftTFlat (pushTypes ts GPre) GNew GPost D k
    rw [pushTypes_length] at hk
    rw [pushTypes_append, pushTypes_append, hb, hk]
  | .jnz c t e => by
    unfold shiftTFlat
    rw [wfCheck_jnz_eq, wfCheck_jnz_eq, checkArg_shiftArgAbove,
      wfCheck_shiftTFlat GPre GNew GPost D t, wfCheck_shiftTFlat GPre GNew GPost D e]
  | .jump j args => by
    unfold shiftTFlat; rw [wfCheck_jump_eq, wfCheck_jump_eq, checkArgs_shiftTupAbove]
  | .ret vs => by
    unfold shiftTFlat; rw [wfCheck_ret_eq, wfCheck_ret_eq, checkArgs_shiftTupAbove]
  | .exit f args => by
    unfold shiftTFlat; rw [wfCheck_exit_eq, wfCheck_exit_eq, checkArgs_shiftTupAbove]
  | .hlt => by unfold shiftTFlat; rfl
  | .group (sig := sig) bs k => by
    unfold shiftTFlat
    rw [wfCheck_group_eq, wfCheck_group_eq,
      wfCheck_shiftTBlocks GPre GNew GPost (pushTypes sig D) bs,
      wfCheck_shiftTFlat GPre GNew GPost (pushTypes sig D) k]

public theorem wfCheck_shiftTBlocks {rs : List Ty} (GPre GNew GPost : List Ty)
    (D : List (List Ty)) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    (shiftTBlocks GPre.length GNew.length bs).wfCheck (GPre ++ (GNew ++ GPost)) D =
      bs.wfCheck (GPre ++ GPost) D
  | _, .nil => by unfold shiftTBlocks; rfl
  | _, .cons (ts := ts) b bs => by
    unfold shiftTBlocks
    rw [wfCheckB_cons_eq, wfCheckB_cons_eq]
    have hb := wfCheck_shiftTFlat (pushTypes ts GPre) GNew GPost D b
    have hbs := wfCheck_shiftTBlocks GPre GNew GPost D bs
    rw [pushTypes_length] at hb
    rw [pushTypes_append, pushTypes_append, hb, hbs]
end

mutual
public theorem denote_shiftTFlat (V : Ty → Type) (L : List Ty → Type) {rs : List Ty} :
    (tf : TFlat rs) → (vsPre vsNew vsPost : List ((t : Ty) × V t)) →
    (ls : List ((ts : List Ty) × L ts)) →
    denote V L (shiftTFlat vsPre.length vsNew.length tf) (vsPre ++ (vsNew ++ vsPost)) ls =
      denote V L tf (vsPre ++ vsPost) ls
  | .let_ (ts := ts) ⟨code, args⟩ k, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_let_eq, denote_let_eq, denoteArgs_shiftTupAbove]
    cases denoteArgs (vsPre ++ vsPost) args with
    | none => rfl
    | some args' =>
      dsimp only
      congr 1; funext res
      have hk := denote_shiftTFlat V L k (pushTup res vsPre) vsNew vsPost ls
      rw [pushTup_length] at hk
      rw [pushTup_append, pushTup_append]
      exact hk
  | .roAddr sym k, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_roAddr_eq, denote_roAddr_eq]
    congr 1; funext p
    have hk := denote_shiftTFlat V L k (⟨i64, p⟩ :: vsPre) vsNew vsPost ls
    rw [List.cons_append, List.cons_append] at hk
    exact hk
  | .fnAddr sym k, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_fnAddr_eq, denote_fnAddr_eq]
    congr 1; funext p
    have hk := denote_shiftTFlat V L k (⟨i64, p⟩ :: vsPre) vsNew vsPost ls
    rw [List.cons_append, List.cons_append] at hk
    exact hk
  | .load t a k, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_load_eq, denote_load_eq, denoteArg_shiftArgAbove]
    cases denoteArg (vsPre ++ vsPost) a with
    | none => rfl
    | some a' =>
      dsimp only
      congr 1; funext v
      have hk := denote_shiftTFlat V L k (⟨t, v⟩ :: vsPre) vsNew vsPost ls
      rw [List.cons_append, List.cons_append] at hk
      exact hk
  | .store v a k, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_store_eq, denote_store_eq, denoteArg_shiftArgAbove, denoteArg_shiftArgAbove,
      denote_shiftTFlat V L k vsPre vsNew vsPost ls]
  | .call f bs args k _, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_call_eq, denote_call_eq, denoteArgs_shiftTupAbove]
    cases denoteArgs (vsPre ++ vsPost) args with
    | none => rfl
    | some args' =>
      dsimp only
      congr 1; funext res
      have hk := denote_shiftTFlat V L k (pushTup res vsPre) vsNew vsPost ls
      rw [pushTup_length] at hk
      rw [pushTup_append, pushTup_append]
      exact hk
  | .callTable tbl bs idx args k, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_callTable_eq, denote_callTable_eq, denoteArg_shiftArgAbove,
      denoteArgs_shiftTupAbove]
    cases denoteArg (vsPre ++ vsPost) idx with
    | none => rfl
    | some idx' =>
      cases denoteArgs (vsPre ++ vsPost) args with
      | none => rfl
      | some args' =>
        dsimp only
        congr 1; funext res
        have hk := denote_shiftTFlat V L k (pushTup res vsPre) vsNew vsPost ls
        rw [pushTup_length] at hk
        rw [pushTup_append, pushTup_append]
        exact hk
  | .callInd fn bs args k, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_callInd_eq, denote_callInd_eq, denoteArg_shiftArgAbove,
      denoteArgs_shiftTupAbove]
    cases denoteArg (vsPre ++ vsPost) fn with
    | none => rfl
    | some fn' =>
      cases denoteArgs (vsPre ++ vsPost) args with
      | none => rfl
      | some args' =>
        dsimp only
        congr 1; funext res
        have hk := denote_shiftTFlat V L k (pushTup res vsPre) vsNew vsPost ls
        rw [pushTup_length] at hk
        rw [pushTup_append, pushTup_append]
        exact hk
  | .stackalloc size align ts body k, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_stackalloc_eq, denote_stackalloc_eq]
    congr 1
    · funext p d
      have hb := denote_shiftTFlat V L body (⟨i64, p⟩ :: vsPre) vsNew vsPost [⟨ts, d⟩]
      rw [List.cons_append, List.cons_append] at hb
      exact hb
    · funext res
      have hk := denote_shiftTFlat V L k (pushTup res vsPre) vsNew vsPost ls
      rw [pushTup_length] at hk
      rw [pushTup_append, pushTup_append]
      exact hk
  | .jnz c t e, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_jnz_eq, denote_jnz_eq, denoteArg_shiftArgAbove,
      denote_shiftTFlat V L t vsPre vsNew vsPost ls,
      denote_shiftTFlat V L e vsPre vsNew vsPost ls]
  | .jump j args, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat; rw [denote_jump_eq, denote_jump_eq, denoteArgs_shiftTupAbove]
  | .ret vs, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat; rw [denote_ret_eq, denote_ret_eq, denoteArgs_shiftTupAbove]
  | .exit f args, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat; rw [denote_exit_eq, denote_exit_eq, denoteArgs_shiftTupAbove]
  | .hlt, _, _, _, _ => by unfold shiftTFlat; rfl
  | .group (sig := sig) bs k, vsPre, vsNew, vsPost, ls => by
    unfold shiftTFlat
    rw [denote_group_eq, denote_group_eq]
    congr 1
    · funext Js; exact denoteB_shiftTBlocks V L bs vsPre vsNew vsPost (pushTup Js ls)
    · funext Js; exact denote_shiftTFlat V L k vsPre vsNew vsPost (pushTup Js ls)

public theorem denoteB_shiftTBlocks (V : Ty → Type) (L : List Ty → Type) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    (vsPre vsNew vsPost : List ((t : Ty) × V t)) → (ls : List ((ts : List Ty) × L ts)) →
    denoteB V L (shiftTBlocks vsPre.length vsNew.length bs) (vsPre ++ (vsNew ++ vsPost)) ls =
      denoteB V L bs (vsPre ++ vsPost) ls
  | _, .nil, _, _, _, _ => by unfold shiftTBlocks; rfl
  | _, .cons (ts := ts) b bs, vsPre, vsNew, vsPost, ls => by
    unfold shiftTBlocks
    rw [denoteB_cons_eq, denoteB_cons_eq]
    congr 1
    · funext xs
      have hb := denote_shiftTFlat V L b (pushTup xs vsPre) vsNew vsPost ls
      rw [pushTup_length] at hb
      rw [pushTup_append, pushTup_append]
      exact hb
    · exact denoteB_shiftTBlocks V L bs vsPre vsNew vsPost ls
end

mutual
public theorem callsOk_shiftTFlat {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (d n : Nat) : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf → PassFlatKit.callsOkTF allowed exits (shiftTFlat d n tf)
  | .let_ (ts := ts) _ k, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_shiftTFlat (d + ts.length) n k h
  | .roAddr _ k, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_roAddr] at h ⊢
    exact callsOk_shiftTFlat (d + 1) n k h
  | .fnAddr _ k, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_fnAddr] at h ⊢
    exact callsOk_shiftTFlat (d + 1) n k h
  | .load _ _ k, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact callsOk_shiftTFlat (d + 1) n k h
  | .store _ _ k, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact callsOk_shiftTFlat d n k h
  | .call _ bs _ k _, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, callsOk_shiftTFlat (d + bs.length) n k h.2⟩
  | .callTable _ bs _ _ k, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_callTable] at h ⊢
    exact ⟨h.1, callsOk_shiftTFlat (d + bs.length) n k h.2⟩
  | .callInd _ bs _ k, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_callInd] at h ⊢
    exact callsOk_shiftTFlat (d + bs.length) n k h
  | .stackalloc _ _ ts body k, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_stackalloc] at h ⊢
    exact ⟨callsOk_shiftTFlat (d + 1) n body h.1, callsOk_shiftTFlat (d + ts.length) n k h.2⟩
  | .jnz _ t e, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨callsOk_shiftTFlat d n t h.1, callsOk_shiftTFlat d n e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => by unfold shiftTFlat; trivial
  | .exit _ _, h => by unfold shiftTFlat; exact h
  | .group bs k, h => by
    unfold shiftTFlat; simp only [PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨callsOkB_shiftTBlocks d n bs h.1, callsOk_shiftTFlat d n k h.2⟩

public theorem callsOkB_shiftTBlocks {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (d n : Nat) : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    PassFlatKit.callsOkBs allowed exits bs →
    PassFlatKit.callsOkBs allowed exits (shiftTBlocks d n bs)
  | _, .nil, _ => by unfold shiftTBlocks; simp [PassFlatKit.callsOkBs_nil]
  | _, .cons (ts := ts) b bs, h => by
    unfold shiftTBlocks; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨callsOk_shiftTFlat (d + ts.length) n b h.1, callsOkB_shiftTBlocks d n bs h.2⟩
end

/-! ## 3. Label shifting (`shiftLabelsTFlat`, `shiftLabelsTBlocks`) -/

mutual
public theorem wfCheck_shiftLabelsTFlat {rs : List Ty} (G : List Ty)
    (DPre DMid DPost : List (List Ty)) : (tf : TFlat rs) →
    (shiftLabelsTFlat DPre.length DMid.length tf).wfCheck G (DPre ++ (DMid ++ DPost)) =
      tf.wfCheck G (DPre ++ DPost)
  | .let_ _ k => by
    unfold shiftLabelsTFlat; rw [wfCheck_let_eq, wfCheck_let_eq]
    exact congrArg _ (wfCheck_shiftLabelsTFlat _ DPre DMid DPost k)
  | .roAddr _ k => by
    unfold shiftLabelsTFlat; rw [wfCheck_roAddr_eq, wfCheck_roAddr_eq]
    exact wfCheck_shiftLabelsTFlat _ DPre DMid DPost k
  | .fnAddr _ k => by
    unfold shiftLabelsTFlat; rw [wfCheck_fnAddr_eq, wfCheck_fnAddr_eq]
    exact wfCheck_shiftLabelsTFlat _ DPre DMid DPost k
  | .load _ _ k => by
    unfold shiftLabelsTFlat; rw [wfCheck_load_eq, wfCheck_load_eq]
    exact congrArg _ (wfCheck_shiftLabelsTFlat _ DPre DMid DPost k)
  | .store _ _ k => by
    unfold shiftLabelsTFlat; rw [wfCheck_store_eq, wfCheck_store_eq]
    exact congrArg _ (wfCheck_shiftLabelsTFlat _ DPre DMid DPost k)
  | .call _ _ _ k _ => by
    unfold shiftLabelsTFlat; rw [wfCheck_call_eq, wfCheck_call_eq]
    exact congrArg _ (wfCheck_shiftLabelsTFlat _ DPre DMid DPost k)
  | .callTable _ _ _ _ k => by
    unfold shiftLabelsTFlat; rw [wfCheck_callTable_eq, wfCheck_callTable_eq]
    exact congrArg _ (wfCheck_shiftLabelsTFlat _ DPre DMid DPost k)
  | .callInd _ _ _ k => by
    unfold shiftLabelsTFlat; rw [wfCheck_callInd_eq, wfCheck_callInd_eq]
    exact congrArg _ (wfCheck_shiftLabelsTFlat _ DPre DMid DPost k)
  | .stackalloc _ _ _ _ k => by
    unfold shiftLabelsTFlat; rw [wfCheck_stackalloc_eq, wfCheck_stackalloc_eq]
    exact congrArg _ (wfCheck_shiftLabelsTFlat _ DPre DMid DPost k)
  | .jnz _ t e => by
    unfold shiftLabelsTFlat; rw [wfCheck_jnz_eq, wfCheck_jnz_eq,
      wfCheck_shiftLabelsTFlat G DPre DMid DPost t,
      wfCheck_shiftLabelsTFlat G DPre DMid DPost e]
  | .jump j _ => by
    unfold shiftLabelsTFlat
    by_cases hj : DPre.length ≤ j
    · simp only [ge_iff_le, hj, ↓reduceIte, wfCheck_jump_eq]
      rw [listGet?_append_mid_ge DPre DMid DPost j hj]
    · have hlt : j < DPre.length := Nat.lt_of_not_le hj
      simp only [ge_iff_le, hj, ↓reduceIte, wfCheck_jump_eq]
      rw [listGet?_append_mid_lt DPre DMid DPost j hlt]
  | .ret _ | .exit _ _ | .hlt => by unfold shiftLabelsTFlat; rfl
  | .group (sig := sig) bs k => by
    unfold shiftLabelsTFlat
    rw [wfCheck_group_eq, wfCheck_group_eq]
    have hb := wfCheckB_shiftLabelsTBlocks G (pushTypes sig DPre) DMid DPost bs
    have hk := wfCheck_shiftLabelsTFlat G (pushTypes sig DPre) DMid DPost k
    rw [pushTypes_length] at hb hk
    rw [pushTypes_append, pushTypes_append, hb, hk]

public theorem wfCheckB_shiftLabelsTBlocks {rs : List Ty} (G : List Ty)
    (DPre DMid DPost : List (List Ty)) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    (shiftLabelsTBlocks DPre.length DMid.length bs).wfCheck G (DPre ++ (DMid ++ DPost)) =
      bs.wfCheck G (DPre ++ DPost)
  | _, .nil => by unfold shiftLabelsTBlocks; rfl
  | _, .cons b bs => by
    unfold shiftLabelsTBlocks
    rw [wfCheckB_cons_eq, wfCheckB_cons_eq, wfCheck_shiftLabelsTFlat _ DPre DMid DPost b,
      wfCheckB_shiftLabelsTBlocks G DPre DMid DPost bs]
end

mutual
public theorem denote_shiftLabelsTFlat (V : Ty → Type) (L : List Ty → Type) {rs : List Ty} :
    (tf : TFlat rs) → (vs : List ((t : Ty) × V t)) →
    (lsPre lsMid lsPost : List ((ts : List Ty) × L ts)) →
    denote V L (shiftLabelsTFlat lsPre.length lsMid.length tf) vs
      (lsPre ++ (lsMid ++ lsPost)) =
      denote V L tf vs (lsPre ++ lsPost)
  | .let_ op k, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_let_eq, denote_let_eq]
    cases denoteArgs vs op.args with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext res
      exact denote_shiftLabelsTFlat V L k (pushTup res vs) lsPre lsMid lsPost
  | .roAddr sym k, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_roAddr_eq, denote_roAddr_eq]
    congr 1; funext p
    exact denote_shiftLabelsTFlat V L k (⟨i64, p⟩ :: vs) lsPre lsMid lsPost
  | .fnAddr sym k, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_fnAddr_eq, denote_fnAddr_eq]
    congr 1; funext p
    exact denote_shiftLabelsTFlat V L k (⟨i64, p⟩ :: vs) lsPre lsMid lsPost
  | .load t a k, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_load_eq, denote_load_eq]
    cases denoteArg vs a with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext v
      exact denote_shiftLabelsTFlat V L k (⟨t, v⟩ :: vs) lsPre lsMid lsPost
  | .store v a k, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_store_eq, denote_store_eq,
      denote_shiftLabelsTFlat V L k vs lsPre lsMid lsPost]
  | .call f bs args k _, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_call_eq, denote_call_eq]
    cases denoteArgs vs args with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext res
      exact denote_shiftLabelsTFlat V L k (pushTup res vs) lsPre lsMid lsPost
  | .callTable tbl bs idx args k, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_callTable_eq, denote_callTable_eq]
    cases denoteArg vs idx with
    | none => rfl
    | some _ =>
      cases denoteArgs vs args with
      | none => rfl
      | some _ =>
        dsimp only; congr 1; funext res
        exact denote_shiftLabelsTFlat V L k (pushTup res vs) lsPre lsMid lsPost
  | .callInd fn bs args k, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_callInd_eq, denote_callInd_eq]
    cases denoteArg vs fn with
    | none => rfl
    | some _ =>
      cases denoteArgs vs args with
      | none => rfl
      | some _ =>
        dsimp only; congr 1; funext res
        exact denote_shiftLabelsTFlat V L k (pushTup res vs) lsPre lsMid lsPost
  | .stackalloc _ _ _ _ k, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_stackalloc_eq, denote_stackalloc_eq]
    congr 1; funext res
    exact denote_shiftLabelsTFlat V L k (pushTup res vs) lsPre lsMid lsPost
  | .jnz c t e, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_jnz_eq, denote_jnz_eq,
      denote_shiftLabelsTFlat V L t vs lsPre lsMid lsPost,
      denote_shiftLabelsTFlat V L e vs lsPre lsMid lsPost]
  | .jump (ts := ts) j args, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat
    by_cases hj : lsPre.length ≤ j
    · simp only [ge_iff_le, hj, ↓reduceIte, denote_jump_eq]
      rw [lookupL_append_mid_ge lsPre lsMid lsPost ts hj]
    · have hlt : j < lsPre.length := Nat.lt_of_not_le hj
      simp only [ge_iff_le, hj, ↓reduceIte, denote_jump_eq]
      rw [lookupL_append_mid_lt lsPre lsMid lsPost ts hlt]
  | .ret _, _, _, _, _ | .exit _ _, _, _, _, _ | .hlt, _, _, _, _ => by
    unfold shiftLabelsTFlat; rfl
  | .group (sig := sig) bs k, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTFlat; rw [denote_group_eq, denote_group_eq]
    congr 1
    · funext Js
      have hb := denoteB_shiftLabelsTBlocks V L bs vs (pushTup Js lsPre) lsMid lsPost
      rw [pushTup_length] at hb
      rw [pushTup_append, pushTup_append]; exact hb
    · funext Js
      have hk := denote_shiftLabelsTFlat V L k vs (pushTup Js lsPre) lsMid lsPost
      rw [pushTup_length] at hk
      rw [pushTup_append, pushTup_append]; exact hk

public theorem denoteB_shiftLabelsTBlocks (V : Ty → Type) (L : List Ty → Type) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (vs : List ((t : Ty) × V t)) →
    (lsPre lsMid lsPost : List ((ts : List Ty) × L ts)) →
    denoteB V L (shiftLabelsTBlocks lsPre.length lsMid.length bs) vs
      (lsPre ++ (lsMid ++ lsPost)) =
      denoteB V L bs vs (lsPre ++ lsPost)
  | _, .nil, _, _, _, _ => by unfold shiftLabelsTBlocks; rfl
  | _, .cons b bs, vs, lsPre, lsMid, lsPost => by
    unfold shiftLabelsTBlocks; rw [denoteB_cons_eq, denoteB_cons_eq]
    congr 1
    · funext xs; exact denote_shiftLabelsTFlat V L b (pushTup xs vs) lsPre lsMid lsPost
    · exact denoteB_shiftLabelsTBlocks V L bs vs lsPre lsMid lsPost
end

mutual
public theorem callsOk_shiftLabelsTFlat {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (dl nl : Nat) : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (shiftLabelsTFlat dl nl tf)
  | .let_ _ k, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_shiftLabelsTFlat dl nl k h
  | .roAddr _ k, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_roAddr] at h ⊢
    exact callsOk_shiftLabelsTFlat dl nl k h
  | .fnAddr _ k, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_fnAddr] at h ⊢
    exact callsOk_shiftLabelsTFlat dl nl k h
  | .load _ _ k, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact callsOk_shiftLabelsTFlat dl nl k h
  | .store _ _ k, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact callsOk_shiftLabelsTFlat dl nl k h
  | .call _ _ _ k _, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, callsOk_shiftLabelsTFlat dl nl k h.2⟩
  | .callTable _ _ _ _ k, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_callTable] at h ⊢
    exact ⟨h.1, callsOk_shiftLabelsTFlat dl nl k h.2⟩
  | .callInd _ _ _ k, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_callInd] at h ⊢
    exact callsOk_shiftLabelsTFlat dl nl k h
  | .stackalloc _ _ _ _ k, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_stackalloc] at h ⊢
    exact ⟨h.1, callsOk_shiftLabelsTFlat dl nl k h.2⟩
  | .jnz _ t e, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨callsOk_shiftLabelsTFlat dl nl t h.1, callsOk_shiftLabelsTFlat dl nl e h.2⟩
  | .jump _ _, _ => by unfold shiftLabelsTFlat; split <;> simp
  | .ret _, _ | .hlt, _ => by unfold shiftLabelsTFlat; simp
  | .exit _ _, h => by unfold shiftLabelsTFlat; exact h
  | .group (sig := sig) bs k, h => by
    unfold shiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨callsOkB_shiftLabelsTBlocks (dl + sig.length) nl bs h.1,
      callsOk_shiftLabelsTFlat (dl + sig.length) nl k h.2⟩

public theorem callsOkB_shiftLabelsTBlocks {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (dl nl : Nat) : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    PassFlatKit.callsOkBs allowed exits bs →
    PassFlatKit.callsOkBs allowed exits (shiftLabelsTBlocks dl nl bs)
  | _, .nil, _ => by unfold shiftLabelsTBlocks; trivial
  | _, .cons b bs, h => by
    unfold shiftLabelsTBlocks; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨callsOk_shiftLabelsTFlat dl nl b h.1, callsOkB_shiftLabelsTBlocks dl nl bs h.2⟩
end

end TFlatShiftKit

end LeanQbe.T
