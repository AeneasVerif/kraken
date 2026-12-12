module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GroupLfpLemmas
public import LeanQbe.T.Module
public import LeanQbe.T.OptFlatPlanKit
public import LeanQbe.T.OptUtilLemmas
public import LeanQbe.T.PassEnvKit
public import LeanQbe.T.StepSimp

/-!
# Shared Flat-IR, `CallsOk`, and Context-Predicate Kit (`PassFlatKit`)

Factorizes proof boilerplate shared across mid-end flat/reified passes (`LoopRotateLemmas`,
`ZeroPeelLemmas*`, `CopyWidenLemmas*`, `LicmRoLemmas`, `LicmLemmas`, `OptFlat*`,
`MainFlatLemmas`, `AddrRangeOptLemmas*`, `PeelLemmas`, `SimplifyGroupPlanLemmas`):

1. **`PassEnvKit` / `CtxPred` combinators**: `DiagCtx`, `ArgPred` / `ArgsPred`, `OptDeadCtx`, and
   `SomeValCtx` for masked/optional-binder and diagonal contexts.
2. **`TFlatSimpKit` & `FlatWf`**: `castTy_self`, `castTy_some_eq`, `listGet?` / `checkArg*` /
   `lookupV` / `lookupL` / `denoteArg*` existence & inversion lemmas, `FlatWf` combined
   `wfCheck`+`denote` destructuring steps, `pushTup` / `pushTypes` / `TBlocks.get` identities,
   `RelCtxMatch` + `denote_wf_src` transfer, `ContEnvLe` continuation-lattice monotonicity, and
   `wp_iff_of_diag_eq`.
3. **`CallsOkCombinators`**: `callsOkTF`, `callsOkBs`, `callsOkTF_denote`, `callsOkTF_of_denote`,
   `callsOkTF_toTFlat`, `toTFlat_wfCheck_of_wf`, `Func.renorm_callsOk`, `denoteFunc_callsOk_iff`,
   and `map_eq_append_split`.
4. **`PassFlatEnvKit`**: `LvlExtends`, `FlatVEnv` (`Trie` lexical environments), `TrieEnvBound`,
   `TrieEnvWp`, `TrieEnvRel`, `flatEnvResolveArg*`, `TrieListRel`, and reification bridge helpers.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace PassFlatKit

/-! ## 1. Context-predicate and optional-binder combinators -/

/-- Diagonal context predicate: every entry's left and right witnesses coincide. -/
abbrev DiagCtx {α : Type} {V : α → Type} (G : Ctx V V) : Prop :=
  CtxPred (fun _ v₁ v₂ => v₁ = v₂) G

namespace DiagCtx

theorem nil {α : Type} {V : α → Type} : DiagCtx (V := V) ([] : Ctx V V) :=
  CtxPred.nil _

theorem cons {α : Type} {V : α → Type} {G : Ctx V V} {a : α} {v : V a}
    (hG : DiagCtx G) : DiagCtx (⟨a, (v, v)⟩ :: G) :=
  CtxPred.cons rfl hG

theorem append {α : Type} {V : α → Type} {G₁ G₂ : Ctx V V}
    (h₁ : DiagCtx G₁) (h₂ : DiagCtx G₂) : DiagCtx (G₁ ++ G₂) :=
  CtxPred.append h₁ h₂

theorem zip_self {α : Type} {V : α → Type} :
    {ts : List α} → (xs : Tup V ts) → DiagCtx (Tup.zip xs xs)
  | [], () => nil
  | _ :: _, (_, xs) => cons (zip_self xs)

theorem mem_eq {α : Type} {V : α → Type} {G : Ctx V V} (hG : DiagCtx G)
    {a : α} {v₁ v₂ : V a} (hm : ⟨a, (v₁, v₂)⟩ ∈ G) : v₁ = v₂ :=
  hG ⟨a, (v₁, v₂)⟩ hm

theorem argRel_eq {V : Ty → Type} {G : Ctx V V} (hG : DiagCtx G)
    {t : Ty} {a₁ a₂ : Arg V t} : ArgRel G t a₁ a₂ → a₁ = a₂
  | .var hm => congrArg Arg.var (hG.mem_eq hm)
  | .imm _ => rfl

theorem trel_eq {V : Ty → Type} {G : Ctx V V} (hG : DiagCtx G) :
    {ts : List Ty} → {as₁ as₂ : Tup (Arg V) ts} → TRel (ArgRel G) as₁ as₂ → as₁ = as₂
  | [], (), (), _ => rfl
  | _ :: _, (_, _), (_, _), .cons ha has =>
    congr (congrArg Prod.mk (hG.argRel_eq ha)) (hG.trel_eq has)

theorem opRel_eq {V : Ty → Type} {G : Ctx V V} (hG : DiagCtx G)
    {rs : List Ty} {op₁ op₂ : Op V rs} : OpRel G op₁ op₂ → op₁ = op₂
  | .mk _ hargs => by
    have := hG.trel_eq hargs
    cases op₁; cases op₂; cases this; rfl

end DiagCtx

/-! ## 2. `TFlatSimpKit`: casts, `pushTup`, `RelCtxMatch`, and `wp` equality -/

theorem castTy_self {f : Ty → Type} : (t : Ty) → (v : f t) → castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => dite_eq_left rfl
  | .float _, _ => dite_eq_left rfl
  | .pair a b, _ => by
    dsimp only [castTy]
    cases h1 : tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue eq1 =>
      cases h2 : tyDecEq b b with
      | isFalse h => exact absurd rfl h
      | isTrue eq2 => cases eq1; cases eq2; rfl

theorem castTy_some_eq {f : Ty → Type} {t₁ t₂ : Ty} {v₁ : f t₁} {v₂ : f t₂}
    (h : castTy t₁ t₂ v₁ = some v₂) : ∃ eq : t₁ = t₂, eq ▸ v₁ = v₂ := by
  cases t₁ with
  | bool => cases t₂ with
    | bool => cases h; exact ⟨rfl, rfl⟩
    | bits _ | float _ | pair _ _ => nomatch h
  | bits m => cases t₂ with
    | bits n =>
      dsimp only [castTy] at h
      by_cases heq : m = n
      · subst heq; rw [dite_eq_left rfl] at h; exact ⟨rfl, Option.some.inj h⟩
      · rw [dite_eq_right heq] at h; nomatch h
    | bool | float _ | pair _ _ => nomatch h
  | float f₁ => cases t₂ with
    | float f₂ =>
      dsimp only [castTy] at h
      by_cases heq : f₁ = f₂
      · subst heq; rw [dite_eq_left rfl] at h; exact ⟨rfl, Option.some.inj h⟩
      · rw [dite_eq_right heq] at h; nomatch h
    | bool | bits _ | pair _ _ => nomatch h
  | pair a₁ b₁ => cases t₂ with
    | pair a₂ b₂ =>
      dsimp only [castTy] at h
      cases h1 : tyDecEq a₁ a₂ with
      | isFalse _ => rw [h1] at h; nomatch h
      | isTrue eq1 =>
        cases h2 : tyDecEq b₁ b₂ with
        | isFalse _ => rw [h1, h2] at h; nomatch h
        | isTrue eq2 =>
          cases eq1; cases eq2
          rw [h1, h2] at h
          exact ⟨rfl, Option.some.inj h⟩
    | bool | bits _ | float _ => nomatch h

theorem castListTy_self {f : List Ty → Type} (ts : List Ty) (v : f ts) :
    castListTy ts ts v = some v := by
  dsimp only [castListTy]
  cases h : listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne
  | isTrue eq => cases eq; rfl

theorem listGet?_append_left {α : Type} :
    ∀ {xs ys : List α} {i : Nat}, i < xs.length → listGet? (xs ++ ys) i = listGet? xs i
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h =>
    listGet?_append_left (xs := xs) (ys := ys) (i := i) (Nat.lt_of_succ_lt_succ h)

theorem listGet?_append_right {α : Type} :
    ∀ (xs : List α) {ys : List α} (j : Nat), listGet? (xs ++ ys) (xs.length + j) = listGet? ys j
  | [], _, j => by dsimp only [List.nil_append, List.length_nil]; rw [Nat.zero_add]
  | _ :: xs, _, j => by
    dsimp only [List.cons_append, List.length_cons]
    rw [Nat.succ_add]
    exact listGet?_append_right xs j

theorem listGet?_eq_getElem? {α : Type} :
    (l : List α) → (i : Nat) → listGet? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGet?_eq_getElem? xs i

theorem listGet?_lt_length {α : Type} :
    {l : List α} → {i : Nat} → {x : α} → listGet? l i = some x → i < l.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (listGet?_lt_length h)

theorem listGet?_ge_none {α : Type} :
    {l : List α} → {i : Nat} → l.length ≤ i → listGet? l i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | _ :: xs, _ + 1, h => listGet?_ge_none (l := xs) (Nat.le_of_succ_le_succ h)

theorem listGet?_self_none {α : Type} (l : List α) : listGet? l l.length = none :=
  listGet?_ge_none (Nat.le_refl _)

theorem listGet?_some_of_lt {α : Type} :
    {l : List α} → {i : Nat} → i < l.length → ∃ x : α, listGet? l i = some x
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, _ + 1, hi => listGet?_some_of_lt (l := xs) (Nat.lt_of_succ_lt_succ hi)

theorem listGet?_mem {α : Type} :
    {l : List α} → {i : Nat} → {x : α} → listGet? l i = some x → x ∈ l
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (listGet?_mem h)

theorem listGet?_map {α β : Type} (f : α → β) :
    (l : List α) → (i : Nat) → listGet? (l.map f) i = (listGet? l i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGet?_map f xs i

theorem listGet?_append_drop {α : Type} (xs ys : List α) (i : Nat) (hi : xs.length ≤ i) :
    listGet? (xs ++ ys) i = listGet? ys (i - xs.length) := by
  conv => lhs; rw [show i = xs.length + (i - xs.length) by omega]
  exact listGet?_append_right xs (i - xs.length)

theorem listGet?_append_self {α : Type} (l₁ : List α) (x : α) (l₂ : List α) :
    listGet? (l₁ ++ x :: l₂) l₁.length = some x := by
  have h := listGet?_append_right l₁ (ys := x :: l₂) 0
  dsimp only [listGet?] at h
  simpa only [Nat.add_zero] using h

theorem listGet?_lvl {α : Type} {l : List α} {lvl : Nat} {x : α}
    (h : l.reverse[lvl]? = some x) : listGet? l (l.length - 1 - lvl) = some x := by
  rw [listGet?_eq_getElem?]
  have hlt : lvl < l.length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  rwa [List.getElem?_reverse (by omega)] at h

theorem listGet?_pushTypes_right {α : Type} :
    (ts Γ : List α) → (idx : Nat) →
      listGet? (pushTypes ts Γ) (idx + ts.length) = listGet? Γ idx
  | [], _, _ => rfl
  | t :: ts, Γ, idx => by
    dsimp only [pushTypes]; simp only [List.length_cons]
    rw [show idx + (ts.length + 1) = (idx + 1) + ts.length by omega]
    exact listGet?_pushTypes_right ts (t :: Γ) (idx + 1)

theorem tyDecEq_self (t : Ty) : tyDecEq t t = isTrue rfl := by
  cases h : tyDecEq t t with
  | isTrue _ => rfl
  | isFalse hne => exact absurd rfl hne

theorem listTyDecEq_self (ts : List Ty) : listTyDecEq ts ts = isTrue rfl := by
  cases h : listTyDecEq ts ts with
  | isTrue _ => rfl
  | isFalse hne => exact absurd rfl hne

theorem ctxTypes_len_eq {α : Type} {f : α → Type} :
    {Γ : List α} → {vs : List ((a : α) × f a)} → CtxTypes Γ vs → Γ.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons h => congrArg Nat.succ (ctxTypes_len_eq h)

theorem ctxTypes_pushTup {α : Type} {f : α → Type} :
    {ts : List α} → {Γ : List α} → {vs : List ((a : α) × f a)} →
    CtxTypes Γ vs → (xs : Tup f ts) → CtxTypes (pushTypes ts Γ) (pushTup xs vs)
  | [], _, _, h, () => h
  | _ :: _, _, _, h, (_, xs) => ctxTypes_pushTup (.cons h) xs

theorem ctxTypes_listGet? {α : Type} {f : α → Type} :
    {Γ : List α} → {vs : List ((a : α) × f a)} → CtxTypes Γ vs →
    ∀ {i : Nat} {a : α}, listGet? Γ i = some a →
      ∃ v : f a, listGet? vs i = some ⟨a, v⟩ ∧ i < vs.length
  | [], [], .nil, _, _, h => nomatch h
  | _ :: _, ⟨_, v⟩ :: _, .cons _, 0, _, h => by
    dsimp only [listGet?] at h; cases h
    exact ⟨v, rfl, Nat.zero_lt_succ _⟩
  | _ :: _, _ :: _, .cons hrest, _ + 1, _, h => by
    obtain ⟨v, hg, hlt⟩ := ctxTypes_listGet? hrest h
    exact ⟨v, hg, Nat.succ_lt_succ hlt⟩

theorem ctxTypes_listGet?_some {α : Type} {f : α → Type}
    {Γ : List α} {vs : List ((a : α) × f a)} (hΓ : CtxTypes Γ vs)
    {i : Nat} {a : α} (h : listGet? Γ i = some a) :
    ∃ v : f a, listGet? vs i = some ⟨a, v⟩ :=
  let ⟨v, hg, _⟩ := ctxTypes_listGet? hΓ h; ⟨v, hg⟩

theorem ctxTypes_listGet?_rev {α : Type} {f : α → Type} :
    {Γ : List α} → {vs : List ((a : α) × f a)} → CtxTypes Γ vs →
    ∀ {i : Nat} {a : α} {v : f a}, listGet? vs i = some ⟨a, v⟩ → listGet? Γ i = some a
  | [], [], .nil, _, _, _, h => nomatch h
  | _ :: _, ⟨_, _⟩ :: _, .cons _, 0, _, _, h => by dsimp only [listGet?] at h; cases h; rfl
  | _ :: _, _ :: _, .cons hrest, _ + 1, _, _, h => ctxTypes_listGet?_rev hrest h

theorem checkArg_var_iff {Γ : List Ty} {t : Ty} {idx : Nat} :
    checkArg Γ t (.var idx) = true ↔ listGet? Γ idx = some t := by
  dsimp only [checkArg]
  cases h : listGet? Γ idx with
  | none => dsimp only; exact ⟨fun hc => (nomatch hc), fun hg => (nomatch hg)⟩
  | some t' =>
    dsimp only
    cases hdec : tyDecEq t' t with
    | isFalse hne =>
      exact ⟨fun hc => (nomatch hc), fun hg => absurd (Option.some.inj hg) hne⟩
    | isTrue heq => subst heq; exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem checkArg_var_of_listGet? {Γ : List Ty} {t : Ty} {idx : Nat}
    (h : listGet? Γ idx = some t) : checkArg Γ t (.var idx) = true :=
  checkArg_var_iff.mpr h

theorem checkJump_eq_true_iff {Δ : List (List Ty)} {ts : List Ty} {j : Nat} :
    (match listGet? Δ j with
     | some ts' => match listTyDecEq ts' ts with | isTrue _ => true | isFalse _ => false
     | none => false) = true ↔ listGet? Δ j = some ts := by
  cases h : listGet? Δ j with
  | none => dsimp only; exact ⟨fun hc => (nomatch hc), fun hg => (nomatch hg)⟩
  | some ts' =>
    dsimp only
    cases hdec : listTyDecEq ts' ts with
    | isFalse hne =>
      exact ⟨fun hc => (nomatch hc), fun hg => absurd (Option.some.inj hg) hne⟩
    | isTrue heq => subst heq; exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem lookupV_lt {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t : Ty} {idx : Nat}
    {v : V t} (h : lookupV vs t idx = some v) : idx < vs.length := by
  dsimp only [lookupV] at h
  cases hg : listGet? vs idx with
  | none => rw [hg] at h; cases h
  | some _ => exact listGet?_lt_length hg

theorem denoteArg_var_of_listGet? {V : Ty → Type} {vs : List ((t : Ty) × V t)}
    {idx : Nat} {t : Ty} {v : V t} (h : listGet? vs idx = some ⟨t, v⟩) :
    denoteArg vs (.var idx) = some (.var v) := by
  dsimp only [denoteArg, lookupV]; rw [h]; dsimp only; rw [castTy_self]

theorem denoteArg_exists_of_checkArg {V : Ty → Type} {Γ : List Ty} {vs : List ((t : Ty) × V t)}
    (hΓ : CtxTypes Γ vs) {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    ∃ a' : Arg V t, denoteArg vs a = some a' :=
  Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hc)

theorem denoteArgs_exists_of_checkArgs {V : Ty → Type} {Γ : List Ty} {vs : List ((t : Ty) × V t)}
    (hΓ : CtxTypes Γ vs) {ts : List Ty} {args : Tup (Arg K) ts} (hc : checkArgs Γ args = true) :
    ∃ args' : Tup (Arg V) ts, denoteArgs vs args = some args' :=
  Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hc)

theorem lookupV_exists_of_check {V : Ty → Type} {Γ : List Ty} {vs : List ((t : Ty) × V t)}
    (hΓ : CtxTypes Γ vs) {t : Ty} {idx : Nat} (hc : checkArg Γ t (.var idx) = true) :
    ∃ v : V t, lookupV vs t idx = some v := by
  obtain ⟨v, hget⟩ := ctxTypes_listGet?_some hΓ (checkArg_var_iff.mp hc)
  exact ⟨v, by dsimp only [lookupV]; rw [hget]; exact castTy_self t v⟩

theorem lookupL_exists_of_check {L : List Ty → Type} {Δ : List (List Ty)}
    {ls : List ((ts : List Ty) × L ts)} (hΔ : CtxTypes Δ ls)
    {ts : List Ty} {j : Nat} (hj : listGet? Δ j = some ts) :
    ∃ l : L ts, lookupL ls ts j = some l := by
  obtain ⟨l, hget⟩ := ctxTypes_listGet?_some hΔ hj
  exact ⟨l, by dsimp only [lookupL]; rw [hget]; exact castListTy_self ts l⟩

theorem lookupL_exists_of_checkJump {L : List Ty → Type} {Δ : List (List Ty)}
    {ls : List ((ts : List Ty) × L ts)} (hΔ : CtxTypes Δ ls) {ts : List Ty} {j : Nat}
    (hj : (match listGet? Δ j with
      | some ts' => match listTyDecEq ts' ts with | isTrue _ => true | isFalse _ => false
      | none => false) = true) :
    ∃ l : L ts, lookupL ls ts j = some l :=
  lookupL_exists_of_check hΔ (checkJump_eq_true_iff.mp hj)

theorem denoteArg_imm_iff {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t : Ty}
    {c : Val t} {a' : Arg V t} :
    denoteArg vs (.imm c) = some a' ↔ a' = .imm c := by
  dsimp only [denoteArg]; exact ⟨fun h => (Option.some.inj h).symm, fun h => by subst h; rfl⟩

theorem denoteArg_var_iff {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t : Ty}
    {i : Nat} {v : V t} :
    denoteArg vs (.var i) = some (.var v) ↔ lookupV vs t i = some v := by
  dsimp only [denoteArg]
  cases h : lookupV vs t i <;> simp

theorem denoteArg_var_some_inv {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t : Ty}
    {i : Nat} {a' : Arg V t} (h : denoteArg vs (.var i) = some a') :
    ∃ v : V t, a' = .var v ∧ lookupV vs t i = some v := by
  dsimp only [denoteArg] at h
  cases hl : lookupV vs t i with
  | none => rw [hl] at h; cases h
  | some v => rw [hl] at h; cases h; exact ⟨v, rfl, rfl⟩

theorem denoteArgs_single_iff {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t : Ty}
    {a : Arg K t} {va : Arg V t} :
    denoteArgs (ts := [t]) vs (a, ()) = some (va, ()) ↔ denoteArg vs a = some va := by
  dsimp only [denoteArgs]
  cases h : denoteArg vs a <;> simp

theorem denoteArgs_pair_iff {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t₁ t₂ : Ty}
    {a : Arg K t₁} {b : Arg K t₂} {va : Arg V t₁} {vb : Arg V t₂} :
    denoteArgs (ts := [t₁, t₂]) vs (a, b, ()) = some (va, vb, ()) ↔
      denoteArg vs a = some va ∧ denoteArg vs b = some vb := by
  dsimp only [denoteArgs]
  cases h1 : denoteArg vs a <;> cases h2 : denoteArg vs b <;> simp

theorem denoteArgs_triple_iff {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t₁ t₂ t₃ : Ty}
    {a : Arg K t₁} {b : Arg K t₂} {c : Arg K t₃}
    {va : Arg V t₁} {vb : Arg V t₂} {vc : Arg V t₃} :
    denoteArgs (ts := [t₁, t₂, t₃]) vs (a, b, c, ()) = some (va, vb, vc, ()) ↔
      denoteArg vs a = some va ∧ denoteArg vs b = some vb ∧ denoteArg vs c = some vc := by
  dsimp only [denoteArgs]
  cases h1 : denoteArg vs a <;> cases h2 : denoteArg vs b <;> cases h3 : denoteArg vs c <;> simp

theorem checkArg_append_right_weaken {Γ₁ Γ₂ : List Ty} {t : Ty} {a : Arg K t}
    (h : checkArg Γ₁ t a = true) : checkArg (Γ₁ ++ Γ₂) t a = true := by
  cases a with
  | imm _ => rfl
  | var i =>
    have hg := checkArg_var_iff.mp h
    exact checkArg_var_of_listGet? (by rw [listGet?_append_left (listGet?_lt_length hg), hg])

theorem checkArgs_append_right_weaken {Γ₁ Γ₂ : List Ty} :
    {ts : List Ty} → {args : Tup (Arg K) ts} →
    checkArgs Γ₁ args = true → checkArgs (Γ₁ ++ Γ₂) args = true
  | [], (), _ => rfl
  | _ :: _, (_, _), h => by
    simp only [t_step_simp] at h ⊢
    exact ⟨checkArg_append_right_weaken h.1, checkArgs_append_right_weaken h.2⟩

theorem checkArg_of_rev_getElem? {Γ : List Ty} {lvl : Nat} {t : Ty}
    (h : Γ.reverse[lvl]? = some t) : checkArg Γ t (.var (Γ.length - 1 - lvl)) = true :=
  checkArg_var_of_listGet? (listGet?_lvl h)

theorem lookupV_cons_zero {V : Ty → Type} {t : Ty} (v : V t) (vs : List ((u : Ty) × V u)) :
    lookupV (⟨t, v⟩ :: vs) t 0 = some v :=
  StepSimp.lookupV_zero v vs

theorem lookupV_append_left {V : Ty → Type} {vs₁ vs₂ : List ((u : Ty) × V u)}
    {t : Ty} {i : Nat} (hi : i < vs₁.length) :
    lookupV (vs₁ ++ vs₂) t i = lookupV vs₁ t i := by
  dsimp only [lookupV]; rw [listGet?_append_left hi]

theorem lookupV_append_right {V : Ty → Type} (vs₁ vs₂ : List ((u : Ty) × V u))
    (t : Ty) (j : Nat) :
    lookupV (vs₁ ++ vs₂) t (vs₁.length + j) = lookupV vs₂ t j := by
  dsimp only [lookupV]; rw [listGet?_append_right]

theorem lookupL_of_listGet? {L : List Ty → Type} {ls : List ((ts : List Ty) × L ts)}
    {j : Nat} {ts : List Ty} {l : L ts} (h : listGet? ls j = some ⟨ts, l⟩) :
    lookupL ls ts j = some l := by
  dsimp only [lookupL]; rw [h]; exact castListTy_self ts l

theorem lookupL_append_left {L : List Ty → Type} {ls₁ ls₂ : List ((ts : List Ty) × L ts)}
    {ts : List Ty} {j : Nat} (hj : j < ls₁.length) :
    lookupL (ls₁ ++ ls₂) ts j = lookupL ls₁ ts j := by
  dsimp only [lookupL]; rw [listGet?_append_left hj]

theorem lookupL_append_right {L : List Ty → Type} (ls₁ ls₂ : List ((ts : List Ty) × L ts))
    (ts : List Ty) (j : Nat) :
    lookupL (ls₁ ++ ls₂) ts (ls₁.length + j) = lookupL ls₂ ts j := by
  dsimp only [lookupL]; rw [listGet?_append_right]

theorem denoteArg_append_left {V : Ty → Type} {vs₁ vs₂ : List ((u : Ty) × V u)}
    {t : Ty} {a : Arg K t} {a' : Arg V t} (h : denoteArg vs₁ a = some a') :
    denoteArg (vs₁ ++ vs₂) a = some a' := by
  cases a with
  | imm c => exact h
  | var i =>
    obtain ⟨v, rfl, hl⟩ := denoteArg_var_some_inv h
    rw [denoteArg_var_iff, lookupV_append_left (lookupV_lt hl)]
    exact hl

theorem denoteArgs_append_left {V : Ty → Type} {vs₁ vs₂ : List ((u : Ty) × V u)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {args' : Tup (Arg V) ts} →
    denoteArgs vs₁ args = some args' → denoteArgs (vs₁ ++ vs₂) args = some args'
  | [], (), (), _ => rfl
  | _ :: _, (a, as), (_, _), h => by
    dsimp only [denoteArgs] at h ⊢
    cases h1 : denoteArg vs₁ a <;> rw [h1] at h <;> try cases h
    cases h2 : denoteArgs vs₁ as <;> rw [h2] at h <;> try cases h
    rw [denoteArg_append_left h1, denoteArgs_append_left h2]

theorem ctxTypes_append {α : Type} {f : α → Type} :
    {Γ₁ Γ₂ : List α} → {vs₁ vs₂ : List ((a : α) × f a)} →
    CtxTypes Γ₁ vs₁ → CtxTypes Γ₂ vs₂ → CtxTypes (Γ₁ ++ Γ₂) (vs₁ ++ vs₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons h₁, h₂ => .cons (ctxTypes_append h₁ h₂)

theorem ctxTypes_cons_inv {α : Type} {f : α → Type} {a : α} {Γ : List α}
    {p : (u : α) × f u} {vs : List ((u : α) × f u)}
    (h : CtxTypes (a :: Γ) (p :: vs)) : p.1 = a ∧ CtxTypes Γ vs := by
  cases h; exact ⟨rfl, ‹_›⟩

/-! ### Combined `TFlat.wfCheck` destructuring & `denote` witness extraction (`FlatWf`)

Eliminates repeated `dsimp only [TFlat.wfCheck]; obtain ⟨…, …⟩ := Option.isSome_iff_exists.1 …;
dsimp only [denote]; rw […]` scripts across flat-pass proofs. -/
namespace FlatWf

theorem let_ {rs ts : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {op : Op K ts} {k : TFlat rs} (h : (TFlat.let_ op k).wfCheck Γ Δ = true) :
    checkArgs Γ op.args = true ∧ k.wfCheck (pushTypes ts Γ) Δ = true :=
  StepSimp.wfCheck_let.mp h

theorem roAddr {rs : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {sym : Sym} {k : TFlat rs} (h : (TFlat.roAddr sym k).wfCheck Γ Δ = true) :
    k.wfCheck (i64 :: Γ) Δ = true := h

theorem fnAddr {rs : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {sym : Sym} {k : TFlat rs} (h : (TFlat.fnAddr sym k).wfCheck Γ Δ = true) :
    k.wfCheck (i64 :: Γ) Δ = true := h

theorem load {rs : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {t : Ty} {a : Arg K i64} {k : TFlat rs} (h : (TFlat.load t a k).wfCheck Γ Δ = true) :
    checkArg Γ i64 a = true ∧ k.wfCheck (t :: Γ) Δ = true :=
  StepSimp.wfCheck_load.mp h

theorem store {rs : List Ty} {t : Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {v : Arg K t} {a : Arg K i64} {k : TFlat rs} (h : (TFlat.store v a k).wfCheck Γ Δ = true) :
    checkArg Γ t v = true ∧ checkArg Γ i64 a = true ∧ k.wfCheck Γ Δ = true :=
  StepSimp.wfCheck_store.mp h

theorem call {rs as : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {f : Sym} {bs : List Ty} {hint : InlineHint} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : (TFlat.call f bs (hint := hint) args k).wfCheck Γ Δ = true) :
    checkArgs Γ args = true ∧ k.wfCheck (pushTypes bs Γ) Δ = true :=
  StepSimp.wfCheck_call.mp h

theorem callTable {rs as : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {tbl : CallTable} {bs : List Ty} {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : (TFlat.callTable tbl bs idx args k).wfCheck Γ Δ = true) :
    checkArg Γ i32 idx = true ∧ checkArgs Γ args = true ∧ k.wfCheck (pushTypes bs Γ) Δ = true :=
  StepSimp.wfCheck_callTable.mp h

theorem callInd {rs as : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {fn : Arg K i64} {bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : (TFlat.callInd fn bs args k).wfCheck Γ Δ = true) :
    checkArg Γ i64 fn = true ∧ checkArgs Γ args = true ∧ k.wfCheck (pushTypes bs Γ) Δ = true :=
  StepSimp.wfCheck_callInd.mp h

theorem stackalloc {rs : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {size align : Nat} {ts : List Ty} {body k : TFlat rs}
    (h : (TFlat.stackalloc size align ts body k).wfCheck Γ Δ = true) :
    body.wfCheck (i64 :: Γ) [ts] = true ∧ k.wfCheck (pushTypes ts Γ) Δ = true :=
  StepSimp.wfCheck_stackalloc.mp h

theorem jnz {rs : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {c : Arg K .bool} {t e : TFlat rs} (h : (TFlat.jnz c t e).wfCheck Γ Δ = true) :
    checkArg Γ .bool c = true ∧ t.wfCheck Γ Δ = true ∧ e.wfCheck Γ Δ = true :=
  StepSimp.wfCheck_jnz.mp h

theorem jump {rs ts : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {j : Nat} {args : Tup (Arg K) ts} (h : (TFlat.jump (rs := rs) j args).wfCheck Γ Δ = true) :
    listGet? Δ j = some ts ∧ checkArgs Γ args = true :=
  StepSimp.wfCheck_jump.mp h

theorem group {rs : List Ty} {sig : List (List Ty)} {Γ : List Ty} {Δ : List (List Ty)}
    {bs : TBlocks rs sig} {k : TFlat rs} (h : (TFlat.group bs k).wfCheck Γ Δ = true) :
    bs.wfCheck Γ (pushTypes sig Δ) = true ∧ k.wfCheck Γ (pushTypes sig Δ) = true :=
  StepSimp.wfCheck_group.mp h

theorem cons {rs ts : List Ty} {sig : List (List Ty)} {Γ : List Ty} {Δ : List (List Ty)}
    {b : TFlat rs} {bs : TBlocks rs sig} (h : (TBlocks.cons (ts := ts) b bs).wfCheck Γ Δ = true) :
    b.wfCheck (pushTypes ts Γ) Δ = true ∧ bs.wfCheck Γ Δ = true :=
  StepSimp.wfCheckB_cons.mp h

theorem denote_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) {op : Op K ts} {k : TFlat rs}
    (hwf : (TFlat.let_ op k).wfCheck Γ Δ = true) :
    ∃ args', denoteArgs vs op.args = some args' ∧
      checkArgs Γ op.args = true ∧ k.wfCheck (pushTypes ts Γ) Δ = true ∧
      denote V L (.let_ op k) vs ls =
        .let_ ⟨op.code, args'⟩ fun xs => denote V L k (pushTup xs vs) ls := by
  obtain ⟨ha, hk⟩ := let_ hwf
  obtain ⟨args', hda⟩ := denoteArgs_exists_of_checkArgs hΓ ha
  exact ⟨args', hda, ha, hk, by simp only [t_step_simp, hda]⟩

theorem denote_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) {t : Ty} {a : Arg K i64} {k : TFlat rs}
    (hwf : (TFlat.load t a k).wfCheck Γ Δ = true) :
    ∃ a', denoteArg vs a = some a' ∧
      checkArg Γ i64 a = true ∧ k.wfCheck (t :: Γ) Δ = true ∧
      denote V L (.load t a k) vs ls =
        .load t a' fun v => denote V L k (⟨t, v⟩ :: vs) ls := by
  obtain ⟨ha, hk⟩ := load hwf
  obtain ⟨a', hda⟩ := denoteArg_exists_of_checkArg hΓ ha
  exact ⟨a', hda, ha, hk, by simp only [t_step_simp, hda]⟩

theorem denote_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) {v : Arg K t} {a : Arg K i64} {k : TFlat rs}
    (hwf : (TFlat.store v a k).wfCheck Γ Δ = true) :
    ∃ v' a', denoteArg vs v = some v' ∧ denoteArg vs a = some a' ∧
      checkArg Γ t v = true ∧ checkArg Γ i64 a = true ∧ k.wfCheck Γ Δ = true ∧
      denote V L (.store v a k) vs ls = .store v' a' (denote V L k vs ls) := by
  obtain ⟨hv, ha, hk⟩ := store hwf
  obtain ⟨v', hdv⟩ := denoteArg_exists_of_checkArg hΓ hv
  obtain ⟨a', hda⟩ := denoteArg_exists_of_checkArg hΓ ha
  exact ⟨v', a', hdv, hda, hv, ha, hk, by simp only [t_step_simp, hdv, hda]⟩

theorem denote_call {V : Ty → Type} {L : List Ty → Type} {rs as : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) {f : Sym} {bs : List Ty} {hint : InlineHint}
    {args : Tup (Arg K) as} {k : TFlat rs}
    (hwf : (TFlat.call f bs (hint := hint) args k).wfCheck Γ Δ = true) :
    ∃ args', denoteArgs vs args = some args' ∧
      checkArgs Γ args = true ∧ k.wfCheck (pushTypes bs Γ) Δ = true ∧
      denote V L (.call f bs (hint := hint) args k) vs ls =
        .call f (bs := bs) (hint := hint) args' fun xs => denote V L k (pushTup xs vs) ls := by
  obtain ⟨ha, hk⟩ := call hwf
  obtain ⟨args', hda⟩ := denoteArgs_exists_of_checkArgs hΓ ha
  exact ⟨args', hda, ha, hk, by simp only [t_step_simp, hda]⟩

theorem denote_callTable {V : Ty → Type} {L : List Ty → Type} {rs as : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) {tbl : CallTable} {bs : List Ty}
    {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs}
    (hwf : (TFlat.callTable tbl bs idx args k).wfCheck Γ Δ = true) :
    ∃ idx' args', denoteArg vs idx = some idx' ∧ denoteArgs vs args = some args' ∧
      checkArg Γ i32 idx = true ∧ checkArgs Γ args = true ∧
      k.wfCheck (pushTypes bs Γ) Δ = true ∧
      denote V L (.callTable tbl bs idx args k) vs ls =
        .callTable tbl (bs := bs) idx' args' fun xs => denote V L k (pushTup xs vs) ls := by
  obtain ⟨hi, ha, hk⟩ := callTable hwf
  obtain ⟨idx', hdi⟩ := denoteArg_exists_of_checkArg hΓ hi
  obtain ⟨args', hda⟩ := denoteArgs_exists_of_checkArgs hΓ ha
  exact ⟨idx', args', hdi, hda, hi, ha, hk, by simp only [t_step_simp, hdi, hda]⟩

theorem denote_callInd {V : Ty → Type} {L : List Ty → Type} {rs as : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) {fn : Arg K i64} {bs : List Ty}
    {args : Tup (Arg K) as} {k : TFlat rs}
    (hwf : (TFlat.callInd fn bs args k).wfCheck Γ Δ = true) :
    ∃ fn' args', denoteArg vs fn = some fn' ∧ denoteArgs vs args = some args' ∧
      checkArg Γ i64 fn = true ∧ checkArgs Γ args = true ∧
      k.wfCheck (pushTypes bs Γ) Δ = true ∧
      denote V L (.callInd fn bs args k) vs ls =
        .callInd fn' (bs := bs) args' fun xs => denote V L k (pushTup xs vs) ls := by
  obtain ⟨hf, ha, hk⟩ := callInd hwf
  obtain ⟨fn', hdf⟩ := denoteArg_exists_of_checkArg hΓ hf
  obtain ⟨args', hda⟩ := denoteArgs_exists_of_checkArgs hΓ ha
  exact ⟨fn', args', hdf, hda, hf, ha, hk, by simp only [t_step_simp, hdf, hda]⟩

theorem denote_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) {c : Arg K .bool} {t e : TFlat rs}
    (hwf : (TFlat.jnz c t e).wfCheck Γ Δ = true) :
    ∃ c', denoteArg vs c = some c' ∧
      checkArg Γ .bool c = true ∧ t.wfCheck Γ Δ = true ∧ e.wfCheck Γ Δ = true ∧
      denote V L (.jnz c t e) vs ls = .jnz c' (denote V L t vs ls) (denote V L e vs ls) := by
  obtain ⟨hc, ht, he⟩ := jnz hwf
  obtain ⟨c', hdc⟩ := denoteArg_exists_of_checkArg hΓ hc
  exact ⟨c', hdc, hc, ht, he, by simp only [t_step_simp, hdc]⟩

theorem denote_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) {j : Nat} {args : Tup (Arg K) ts}
    (hwf : (TFlat.jump (rs := rs) j args).wfCheck Γ Δ = true) :
    ∃ j' args', lookupL ls ts j = some j' ∧ denoteArgs vs args = some args' ∧
      listGet? Δ j = some ts ∧ checkArgs Γ args = true ∧
      denote V L (.jump (rs := rs) j args) vs ls = .jump j' args' := by
  obtain ⟨hj, ha⟩ := jump hwf
  obtain ⟨j', hdj⟩ := lookupL_exists_of_check hΔ hj
  obtain ⟨args', hda⟩ := denoteArgs_exists_of_checkArgs hΓ ha
  exact ⟨j', args', hdj, hda, hj, ha, by simp only [t_step_simp, hdj, hda]⟩

theorem denote_ret {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) {vsA : Tup (Arg K) rs}
    (hwf : (TFlat.ret vsA).wfCheck Γ Δ = true) :
    ∃ vs', denoteArgs vs vsA = some vs' ∧ checkArgs Γ vsA = true ∧
      denote V L (.ret vsA) vs ls = .ret vs' := by
  have ha : checkArgs Γ vsA = true := hwf
  obtain ⟨vs', hdv⟩ := denoteArgs_exists_of_checkArgs hΓ ha
  exact ⟨vs', hdv, ha, by simp only [t_step_simp, hdv]⟩

theorem denote_exit {V : Ty → Type} {L : List Ty → Type} {rs as : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((u : Ty) × V u)} {ls : List ((us : List Ty) × L us)}
    (hΓ : CtxTypes Γ vs) {f : Sym} {args : Tup (Arg K) as}
    (hwf : (TFlat.exit (rs := rs) f args).wfCheck Γ Δ = true) :
    ∃ args', denoteArgs vs args = some args' ∧ checkArgs Γ args = true ∧
      denote V L (.exit (rs := rs) f args) vs ls = .exit f args' := by
  have ha : checkArgs Γ args = true := hwf
  obtain ⟨args', hda⟩ := denoteArgs_exists_of_checkArgs hΓ ha
  exact ⟨args', hda, ha, by simp only [t_step_simp, hda]⟩

end FlatWf

theorem pushTup_eq_append {α : Type} {f : α → Type} :
    {as : List α} → (xs : Tup f as) → (acc : List ((a : α) × f a)) →
      pushTup xs acc = pushTup xs [] ++ acc
  | [], (), _ => rfl
  | a :: as, (x, xs), acc => by
    dsimp only [pushTup]
    rw [pushTup_eq_append (as := as) xs (⟨a, x⟩ :: acc)]
    rw [pushTup_eq_append (as := as) xs [⟨a, x⟩], List.append_assoc]
    rfl

theorem pushTup_append {α : Type} {f : α → Type} {as : List α}
    (xs : Tup f as) (acc₁ acc₂ : List ((a : α) × f a)) :
    pushTup xs (acc₁ ++ acc₂) = pushTup xs acc₁ ++ acc₂ := by
  rw [pushTup_eq_append xs (acc₁ ++ acc₂), pushTup_eq_append xs acc₁, List.append_assoc]

theorem pushTup_singleton {α : Type} {f : α → Type} {t : α}
    (x : f t) (acc : List ((u : α) × f u)) :
    pushTup (as := [t]) (x, ()) acc = ⟨t, x⟩ :: acc := rfl

@[scoped grind =]
theorem pushTup_len_eq {α : Type} {f : α → Type} :
    {as : List α} → (xs : Tup f as) → (acc : List ((a : α) × f a)) →
      (pushTup xs acc).length = as.length + acc.length
  | [], (), acc => (Nat.zero_add acc.length).symm
  | a :: as, (x, xs), acc => by
    dsimp only [pushTup]
    rw [pushTup_len_eq xs (⟨a, x⟩ :: acc), List.length_cons, List.length_cons]
    omega

theorem pushTup_length {α : Type} {f : α → Type} {as : List α}
    (xs : Tup f as) (acc : List ((a : α) × f a)) :
    (pushTup xs acc).length = acc.length + as.length := by
  rw [pushTup_len_eq, Nat.add_comm]

@[scoped grind =]
theorem listGet?_cons_zero {α : Type} (x : α) (xs : List α) :
    listGet? (x :: xs) 0 = some x := rfl

@[scoped grind =]
theorem listGet?_cons_succ {α : Type} (x : α) (xs : List α) (i : Nat) :
    listGet? (x :: xs) (i + 1) = listGet? xs i := rfl

attribute [scoped grind =] lookupV_cons_zero

@[scoped grind =]
theorem lookupV_cons_succ {V : Ty → Type} {u t : Ty} (v : V u) (vs : List ((w : Ty) × V w))
    (i : Nat) : lookupV (⟨u, v⟩ :: vs) t (i + 1) = lookupV vs t i := rfl

@[scoped grind =]
theorem lookupL_cons_zero {L : List Ty → Type} {ts : List Ty} (l : L ts)
    (ls : List ((us : List Ty) × L us)) : lookupL (⟨ts, l⟩ :: ls) ts 0 = some l :=
  lookupL_of_listGet? rfl

@[scoped grind =]
theorem lookupL_cons_succ {L : List Ty → Type} {us ts : List Ty} (l : L us)
    (ls : List ((ws : List Ty) × L ws)) (j : Nat) :
    lookupL (⟨us, l⟩ :: ls) ts (j + 1) = lookupL ls ts j := rfl

@[scoped grind =]
theorem denoteArg_imm_eq {V : Ty → Type} (vs : List ((t : Ty) × V t)) {t : Ty} (c : Val t) :
    denoteArg vs (.imm c) = some (.imm c) := rfl

@[scoped grind =]
theorem denoteArg_var_zero {V : Ty → Type} {t : Ty} (v : V t) (vs : List ((u : Ty) × V u)) :
    denoteArg (⟨t, v⟩ :: vs) (.var 0) = some (.var v) :=
  denoteArg_var_of_listGet? rfl

@[scoped grind =]
theorem denoteArg_var_succ {V : Ty → Type} {u t : Ty} (v : V u) (vs : List ((w : Ty) × V w))
    (i : Nat) : denoteArg (⟨u, v⟩ :: vs) (t := t) (.var (i + 1)) = denoteArg vs (.var i) := rfl

theorem pushTypes_eq_append {α : Type} :
    ∀ (as acc : List α), pushTypes as acc = pushTypes as [] ++ acc
  | [], _ => rfl
  | a :: as, acc => by
    dsimp only [pushTypes]
    rw [pushTypes_eq_append as (a :: acc), pushTypes_eq_append as [a], List.append_assoc]
    rfl

theorem pushTypes_append {α : Type} (as acc₁ acc₂ : List α) :
    pushTypes as (acc₁ ++ acc₂) = pushTypes as acc₁ ++ acc₂ := by
  rw [pushTypes_eq_append as (acc₁ ++ acc₂), pushTypes_eq_append as acc₁, List.append_assoc]

@[scoped grind =]
theorem pushTypes_length {α : Type} :
    ∀ (as acc : List α), (pushTypes as acc).length = as.length + acc.length
  | [], acc => (Nat.zero_add acc.length).symm
  | a :: as, acc => by
    dsimp only [pushTypes]
    rw [pushTypes_length as (a :: acc), List.length_cons, List.length_cons]
    omega

/-- Positional lookup of block `i` in `TBlocks rs sig`. -/
@[expose] def tblocksGet {rs : List Ty} :
    {sig : List (List Ty)} → {ts : List Ty} → TBlocks rs sig → Member ts sig → TFlat rs
  | _, _, .cons b _, .here => b
  | _, _, .cons _ bs, .there i => tblocksGet bs i

theorem denoteB_get_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {vs : List ((t : Ty) × V t)} {ls : List ((ts : List Ty) × L ts)} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    {ts : List Ty} → (i : Member ts sig) → (xs : Tup V ts) →
    (denoteB V L bs vs ls).get i xs = denote V L (tblocksGet bs i) (pushTup xs vs) ls
  | _, .cons _ _, _, .here, _ => rfl
  | _, .cons _ bs, _, .there i, xs => denoteB_get_eq bs i xs

/-- Relational version of `FlatLemmas.CtxMatch` bridging `V₁ ↔ K` and `V₁ ↔ V₂` into `vs`. -/
@[expose] def RelCtxMatch {α : Type} {V₁ V₂ : α → Type} (nv : Nat)
    (G₁₂ : Ctx V₁ (fun _ => Nat)) (G₁₃ : Ctx V₁ V₂) (vs : List ((a : α) × V₂ a)) : Prop :=
  ∀ {a} {v₁ : V₁ a} {k : Nat}, ⟨a, (v₁, k)⟩ ∈ G₁₂ →
    k < nv ∧ ∃ v₂, listGet? vs (nv - 1 - k) = some ⟨a, v₂⟩ ∧ ⟨a, (v₁, v₂)⟩ ∈ G₁₃

namespace RelCtxMatch

theorem weaken {α : Type} {V₁ V₂ : α → Type} {nv : Nat}
    {G₁₂ G₁₂' : Ctx V₁ (fun _ => Nat)} {G₁₃ G₁₃' : Ctx V₁ V₂}
    {vs : List ((a : α) × V₂ a)}
    (h12 : ∀ p ∈ G₁₂', p ∈ G₁₂) (h13 : ∀ p ∈ G₁₃, p ∈ G₁₃')
    (h : RelCtxMatch nv G₁₂ G₁₃ vs) : RelCtxMatch nv G₁₂' G₁₃' vs := by
  intro a v₁ k hm
  obtain ⟨hlt, v₂, hget, h13m⟩ := h (h12 _ hm)
  exact ⟨hlt, v₂, hget, h13 _ h13m⟩

theorem cons {α : Type} {V₁ V₂ : α → Type} {nv : Nat}
    {G₁₂ : Ctx V₁ (fun _ => Nat)} {G₁₃ : Ctx V₁ V₂} {vs : List ((a : α) × V₂ a)}
    {a : α} (v₁ : V₁ a) (v₂ : V₂ a) (h : RelCtxMatch nv G₁₂ G₁₃ vs) :
    RelCtxMatch (nv + 1) (⟨a, (v₁, nv)⟩ :: G₁₂) (⟨a, (v₁, v₂)⟩ :: G₁₃) (⟨a, v₂⟩ :: vs) := by
  intro a' v₁' k hm
  rcases List.mem_cons.1 hm with ⟨rfl, rfl⟩ | hm'
  · refine ⟨Nat.lt_succ_self _, v₂, ?_, List.mem_cons_self⟩
    have : nv + 1 - 1 - nv = 0 := by omega
    rw [this]; rfl
  · obtain ⟨hlt, v₂', hget, h13m⟩ := h hm'
    have heq : nv + 1 - 1 - k = (nv - 1 - k) + 1 := by omega
    refine ⟨Nat.lt_succ_of_lt hlt, v₂', ?_, List.mem_cons_of_mem _ h13m⟩
    rw [heq]
    exact hget

theorem pushTup {α : Type} {V₁ V₂ : α → Type} :
    {ts : List α} → (xs₁ : Tup V₁ ts) → (xs₂ : Tup V₂ ts) →
    {nv : Nat} → {G₁₂ : Ctx V₁ (fun _ => Nat)} → {G₁₃ : Ctx V₁ V₂} →
    {vs : List ((a : α) × V₂ a)} →
    RelCtxMatch nv G₁₂ G₁₃ vs →
    RelCtxMatch (nv + ts.length) (Tup.zip xs₁ (Tup.levels ts nv) ++ G₁₂)
      (Tup.zip xs₁ xs₂ ++ G₁₃) (LeanQbe.T.pushTup xs₂ vs)
  | [], (), (), _, _, _, _, h => fun hm => h hm
  | t :: ts, (x₁, xs₁), (x₂, xs₂), nv, G₁₂, G₁₃, vs, h => fun hm => by
    have hstep : RelCtxMatch (nv + 1) (⟨t, (x₁, nv)⟩ :: G₁₂)
        (⟨t, (x₁, x₂)⟩ :: G₁₃) (⟨t, x₂⟩ :: vs) := RelCtxMatch.cons x₁ x₂ h
    have hrec : RelCtxMatch ((nv + 1) + ts.length)
        (Tup.zip xs₁ (Tup.levels ts (nv + 1)) ++ ⟨t, (x₁, nv)⟩ :: G₁₂)
        (Tup.zip xs₁ xs₂ ++ ⟨t, (x₁, x₂)⟩ :: G₁₃) (LeanQbe.T.pushTup xs₂ (⟨t, x₂⟩ :: vs)) :=
      RelCtxMatch.pushTup xs₁ xs₂ hstep
    have hlen : nv + (t :: ts).length = (nv + 1) + ts.length := by
      simp [List.length_cons]; omega
    dsimp only [Tup.levels, Tup.zip, LeanQbe.T.pushTup] at hm ⊢
    rw [hlen]
    refine hrec.weaken ?_ ?_ hm
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ hp

end RelCtxMatch

private theorem denoteArg_idxArg_rel {V₁ V₂ : Ty → Type} {nv : Nat}
    {G₁₂ : Ctx V₁ K} {G₁₃ : Ctx V₁ V₂} {vs : List ((t : Ty) × V₂ t)}
    (hG : RelCtxMatch nv G₁₂ G₁₃ vs) {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg K t}
    (ha : ArgRel G₁₂ t a₁ a₂) :
    ∃ a₂', denoteArg vs (idxArg nv a₂) = some a₂' ∧ ArgRel G₁₃ t a₁ a₂' := by
  cases ha with
  | imm c => exact ⟨.imm c, rfl, .imm c⟩
  | @var v₁ k hm =>
    obtain ⟨hlt, v₂, hget, h13m⟩ := hG hm
    refine ⟨.var v₂, ?_, .var h13m⟩
    dsimp only [idxArg]; rw [ite_eq_left hlt]
    exact denoteArg_var_of_listGet? hget

private theorem denoteArgs_idxArgs_rel {V₁ V₂ : Ty → Type} {nv : Nat}
    {G₁₂ : Ctx V₁ K} {G₁₃ : Ctx V₁ V₂} {vs : List ((t : Ty) × V₂ t)}
    (hG : RelCtxMatch nv G₁₂ G₁₃ vs) :
    {ts : List Ty} → {as₁ : Tup (Arg V₁) ts} → {as₂ : Tup (Arg K) ts} →
    TRel (ArgRel G₁₂) as₁ as₂ →
    ∃ as₂', denoteArgs vs (idxArgs nv as₂) = some as₂' ∧ TRel (ArgRel G₁₃) as₁ as₂'
  | [], (), (), _ => ⟨(), rfl, .nil⟩
  | _ :: _, (a₁, as₁), (a₂, as₂), .cons ha has => by
    obtain ⟨a₂', ha', hrel⟩ := denoteArg_idxArg_rel hG ha
    obtain ⟨as₂', has', hrels⟩ := denoteArgs_idxArgs_rel hG has
    exact ⟨(a₂', as₂'), by dsimp only [idxArgs, denoteArgs]; rw [ha', has'], .cons hrel hrels⟩

theorem denote_wf_src {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} :
    {G₁₂ : Ctx V₁ K} → {D₁₂ : Ctx L₁ KL} →
    {e₁ : Expr V₁ L₁ rs} → {e₂ : Expr K KL rs} →
    Wf G₁₂ D₁₂ e₁ e₂ →
    ∀ {nv nl : Nat} {G₁₃ : Ctx V₁ V₂} {D₁₃ : Ctx L₁ L₂}
      {vs : List ((t : Ty) × V₂ t)} {ls : List ((ts : List Ty) × L₂ ts)},
      RelCtxMatch nv G₁₂ G₁₃ vs →
      RelCtxMatch nl D₁₂ D₁₃ ls →
      Wf G₁₃ D₁₃ e₁ (denote V₂ L₂ (toTFlat e₂ nv nl) vs ls) := by
  intro G₁₂ D₁₂ e₁ e₂ hwf
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    cases hop with
    | mk code hargs =>
      obtain ⟨args', hda, hrels⟩ := denoteArgs_idxArgs_rel hG hargs
      dsimp only [toTFlat, denote]
      rw [hda]
      exact .let_ (.mk _ hrels) fun xs₁ xs₃ =>
        ih xs₁ (Tup.levels ts nv) (RelCtxMatch.pushTup xs₁ xs₃ hG) hD
  | @roAddr G D sym k₁ k₂ _ ih =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    dsimp only [toTFlat, denote]
    exact .roAddr sym fun p₁ p₃ => ih p₁ nv (RelCtxMatch.cons p₁ p₃ hG) hD
  | @fnAddr G D sym k₁ k₂ _ ih =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    dsimp only [toTFlat, denote]
    exact .fnAddr sym fun p₁ p₃ => ih p₁ nv (RelCtxMatch.cons p₁ p₃ hG) hD
  | @load G D t a₁ a₂ k₁ k₂ ha _ ih =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    obtain ⟨a', hda, hrel⟩ := denoteArg_idxArg_rel hG ha
    dsimp only [toTFlat, denote]
    rw [hda]
    exact .load t hrel fun v₁ v₃ => ih v₁ nv (RelCtxMatch.cons v₁ v₃ hG) hD
  | @store G D t v₁ v₂ a₁ a₂ k₁ k₂ hv ha _ ih =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    obtain ⟨v', hdv, hrelv⟩ := denoteArg_idxArg_rel hG hv
    obtain ⟨a', hda, hrela⟩ := denoteArg_idxArg_rel hG ha
    dsimp only [toTFlat, denote]
    rw [hdv, hda]
    exact .store hrelv hrela (ih hG hD)
  | @call G D f as bs _ args₁ args₂ k₁ k₂ hargs _ ih =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    obtain ⟨args', hda, hrels⟩ := denoteArgs_idxArgs_rel hG hargs
    dsimp only [toTFlat, denote]
    rw [hda]
    exact .call f hrels fun xs₁ xs₃ =>
      ih xs₁ (Tup.levels bs nv) (RelCtxMatch.pushTup xs₁ xs₃ hG) hD
  | @callTable G D tbl as bs idx₁ idx₂ args₁ args₂ k₁ k₂ hidx hargs _ ih =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    obtain ⟨idx', hdi, hreli⟩ := denoteArg_idxArg_rel hG hidx
    obtain ⟨args', hda, hrels⟩ := denoteArgs_idxArgs_rel hG hargs
    dsimp only [toTFlat, denote]
    rw [hdi, hda]
    exact .callTable tbl hreli hrels fun xs₁ xs₃ =>
      ih xs₁ (Tup.levels bs nv) (RelCtxMatch.pushTup xs₁ xs₃ hG) hD
  | @callInd G D as bs fn₁ fn₂ args₁ args₂ k₁ k₂ hfn hargs _ ih =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    obtain ⟨fn', hdf, hrelf⟩ := denoteArg_idxArg_rel hG hfn
    obtain ⟨args', hda, hrels⟩ := denoteArgs_idxArgs_rel hG hargs
    dsimp only [toTFlat, denote]
    rw [hdf, hda]
    exact .callInd hrelf hrels fun xs₁ xs₃ =>
      ih xs₁ (Tup.levels bs nv) (RelCtxMatch.pushTup xs₁ xs₃ hG) hD
  | @stackalloc G D size align ts body₁ body₂ k₁ k₂ _ _ ihb ihk =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    dsimp only [toTFlat, denote]
    refine .stackalloc size align (fun p₁ p₃ d₁ d₃ => ?_) (fun xs₁ xs₃ => ?_)
    · have hG' : RelCtxMatch (nv + 1) (⟨i64, (p₁, nv)⟩ :: G) (⟨i64, (p₁, p₃)⟩ :: G₁₃)
          (⟨i64, p₃⟩ :: vs) := RelCtxMatch.cons p₁ p₃ hG
      have hD0 : RelCtxMatch 0 ([] : Ctx L₁ KL) ([] : Ctx L₁ L₂)
          ([] : List ((ts : List Ty) × L₂ ts)) :=
        fun h => nomatch h
      have hD' : RelCtxMatch 1 [⟨ts, (d₁, 0)⟩] [⟨ts, (d₁, d₃)⟩] [⟨ts, d₃⟩] :=
        RelCtxMatch.cons d₁ d₃ hD0
      exact ihb p₁ nv d₁ 0 hG' hD'
    · exact ihk xs₁ (Tup.levels ts nv) (RelCtxMatch.pushTup xs₁ xs₃ hG) hD
  | @jnz G D c₁ c₂ t₁ t₂ e₁ e₂ hc _ _ iht ihe =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    obtain ⟨c', hdc, hrelc⟩ := denoteArg_idxArg_rel hG hc
    dsimp only [toTFlat, denote]
    rw [hdc]
    exact .jnz hrelc (iht hG hD) (ihe hG hD)
  | @jump G D ts j₁ j₂ args₁ args₂ hj hargs =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    obtain ⟨hlt, l₂, hget, h13m⟩ := hD hj
    obtain ⟨args', hda, hrels⟩ := denoteArgs_idxArgs_rel hG hargs
    dsimp only [toTFlat]
    rw [ite_eq_left hlt]
    dsimp only [denote]
    rw [lookupL_of_listGet? hget, hda]
    exact .jump h13m hrels
  | @ret G D vs₁ vs₂ hvs =>
    intro nv nl G₁₃ D₁₃ vs ls hG _
    obtain ⟨vs', hdv, hrels⟩ := denoteArgs_idxArgs_rel hG hvs
    dsimp only [toTFlat, denote]
    rw [hdv]
    exact .ret hrels
  | @exit G D f as args₁ args₂ hargs =>
    intro nv nl G₁₃ D₁₃ vs ls hG _
    obtain ⟨args', hda, hrels⟩ := denoteArgs_idxArgs_rel hG hargs
    dsimp only [toTFlat, denote]
    rw [hda]
    exact .exit f hrels
  | hlt =>
    intro _ _ _ _ _ _ _ _
    exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro nv nl G₁₃ D₁₃ vs ls hG hD
    dsimp only [toTFlat, denote]
    refine .group (fun Js₁ Js₃ => WfB.of_get fun i xs₁ xs₃ => ?_) (fun Js₁ Js₃ => ?_)
    · rw [denoteB_toTBlocks_get]
      exact ihb Js₁ (Tup.levels sig nl) i xs₁ (Tup.levels _ nv)
        (RelCtxMatch.pushTup xs₁ xs₃ hG) (RelCtxMatch.pushTup Js₁ Js₃ hD)
    · exact ihk Js₁ (Tup.levels sig nl) hG (RelCtxMatch.pushTup Js₁ Js₃ hD)

theorem wp_iff_of_diag_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val Val} {D : Ctx Cont Cont} {e₁ e₂ : Expr Val Cont rs}
    (hWf : Wf G D e₁ e₂)
    (hG : ∀ p ∈ G, p.2.1 = p.2.2) (hD : ∀ p ∈ D, p.2.1 = p.2.2)
    {m : Mem 64} : wp Γ Q X e₁ m ↔ wp Γ Q X e₂ m := by
  refine ⟨?_, ?_⟩
  · exact wp_label_mono hWf hG (fun p hp xs m' hm => hD p hp ▸ hm) m
  · exact wp_label_mono hWf.symm
      (fun p hp => by
        rcases List.mem_map.1 hp with ⟨⟨a, v₁, v₂⟩, hq, rfl⟩
        exact (hG ⟨a, v₁, v₂⟩ hq).symm)
      (fun p hp xs m' hm => by
        rcases List.mem_map.1 hp with ⟨⟨a, l₁, l₂⟩, hq, hEq⟩
        dsimp only at hEq
        cases hEq
        have hl : l₁ = l₂ := hD ⟨a, (l₁, l₂)⟩ hq
        exact hl ▸ hm) m

/-- Pointwise continuation-strengthening order on flat label environments (`Cont`).
Unifies pass-local `LabelLe` lattices (`ZeroPeelLemmasBase`, `CopyWidenLemmas`). -/
@[expose] def ContEnvLe :
    List ((ts : List Ty) × Cont ts) → List ((ts : List Ty) × Cont ts) → Prop
  | [], [] => True
  | ⟨ts₁, l₁⟩ :: xs₁, ⟨ts₂, l₂⟩ :: xs₂ =>
    ∃ (h : ts₁ = ts₂), (∀ args m, l₁ args m → l₂ (h ▸ args) m) ∧ ContEnvLe xs₁ xs₂
  | _, _ => False

namespace ContEnvLe

theorem refl : ∀ (ls : List ((ts : List Ty) × Cont ts)), ContEnvLe ls ls
  | [] => trivial
  | ⟨_, _⟩ :: ls => ⟨rfl, fun _ _ h => h, refl ls⟩

theorem trans :
    ∀ {ls₁ ls₂ ls₃ : List ((ts : List Ty) × Cont ts)},
      ContEnvLe ls₁ ls₂ → ContEnvLe ls₂ ls₃ → ContEnvLe ls₁ ls₃
  | [], [], [], _, _ => trivial
  | ⟨_, _⟩ :: _, ⟨_, _⟩ :: _, ⟨_, _⟩ :: _, ⟨rfl, h12, ht12⟩, ⟨rfl, h23, ht23⟩ =>
    ⟨rfl, fun args m h => h23 args m (h12 args m h), trans ht12 ht23⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], _, h => False.elim h

theorem cons {ts : List Ty} {l₁ l₂ : Cont ts} {ls₁ ls₂ : List ((us : List Ty) × Cont us)}
    (hl : ∀ args m, l₁ args m → l₂ args m) (h : ContEnvLe ls₁ ls₂) :
    ContEnvLe (⟨ts, l₁⟩ :: ls₁) (⟨ts, l₂⟩ :: ls₂) :=
  ⟨rfl, hl, h⟩

theorem pushTup :
    ∀ {sig : List (List Ty)} (Js : Tup Cont sig) {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      ContEnvLe ls₁ ls₂ → ContEnvLe (LeanQbe.T.pushTup Js ls₁) (LeanQbe.T.pushTup Js ls₂)
  | [], (), _, _, h => h
  | _ :: _, (_, Js), _, _, h => pushTup Js ⟨rfl, fun _ _ hx => hx, h⟩

theorem pushTup_mono :
    ∀ {sig : List (List Ty)} {Js₁ Js₂ : Tup Cont sig},
      (∀ {ts} (i : Member ts sig) args m, (Js₁.get i) args m → (Js₂.get i) args m) →
      ∀ {ls₁ ls₂}, ContEnvLe ls₁ ls₂ →
        ContEnvLe (LeanQbe.T.pushTup Js₁ ls₁) (LeanQbe.T.pushTup Js₂ ls₂)
  | [], (), (), _, _, _, h => h
  | _ :: _, (_, _), (_, _), hJs, _, _, h =>
    pushTup_mono (fun i xs m hy => hJs (.there i) xs m hy)
      ⟨rfl, fun xs m hx => hJs .here xs m hx, h⟩

theorem lookupL :
    ∀ {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} {ts idx} {l₁ : Cont ts},
      ContEnvLe ls₁ ls₂ → LeanQbe.T.lookupL ls₁ ts idx = some l₁ →
      ∃ l₂ : Cont ts, LeanQbe.T.lookupL ls₂ ts idx = some l₂ ∧ ∀ args m, l₁ args m → l₂ args m
  | [], _, _, _, _, _, hLk => nomatch hLk
  | _ :: _, [], _, _, _, hLe, _ => False.elim hLe
  | ⟨ts₁, l₁⟩ :: _, ⟨ts₂, l₂⟩ :: _, ts, 0, l, hLe, hLk => by
    obtain ⟨hEq, hImp, _⟩ := hLe
    subst hEq
    dsimp only [LeanQbe.T.lookupL, listGet?, castListTy] at hLk ⊢
    cases hDec : listTyDecEq ts₁ ts with
    | isFalse _ => rw [hDec] at hLk; nomatch hLk
    | isTrue heq =>
      subst heq
      rw [hDec] at hLk
      injection hLk with hLk
      subst hLk
      exact ⟨l₂, rfl, hImp⟩
  | ⟨_, _⟩ :: xs₁, ⟨_, _⟩ :: xs₂, _, _ + 1, _, ⟨_, _, hTail⟩, hLk =>
    lookupL (ls₁ := xs₁) (ls₂ := xs₂) hTail hLk

private theorem exists_diag_ctxRel (vs : List ((t : Ty) × Val t)) :
    ∃ G : Ctx Val Val, CtxRel G vs vs ∧ DiagV G := by
  induction vs with
  | nil => exact ⟨[], .nil, fun _ h => nomatch h⟩
  | cons p rest ih =>
    rcases p with ⟨t, v⟩
    obtain ⟨G, hrel, hdiag⟩ := ih
    refine ⟨⟨t, v, v⟩ :: G,
      .cons List.mem_cons_self (hrel.mono fun _ hp => List.mem_cons_of_mem _ hp), ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    · exact hdiag q hq

private theorem exists_mono_ctxRel :
    ∀ {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}, ContEnvLe ls₁ ls₂ →
      ∃ D : Ctx Cont Cont, CtxRel D ls₁ ls₂ ∧ MonoD D
  | [], [], _ => ⟨[], .nil, fun _ h => nomatch h⟩
  | ⟨ts, l₁⟩ :: xs₁, ⟨_, l₂⟩ :: xs₂, ⟨rfl, hImp, hTail⟩ => by
    obtain ⟨D, hrel, hmono⟩ := exists_mono_ctxRel hTail
    refine ⟨⟨ts, l₁, l₂⟩ :: D,
      .cons List.mem_cons_self (hrel.mono fun _ hp => List.mem_cons_of_mem _ hp), ?_⟩
    intro q hq xs m hm
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hImp xs m hm
    · exact hmono q hq xs m hm
  | [], _ :: _, h | _ :: _, [], h => False.elim h

/-- `TFlat` denotation WP is monotone in the label continuation environment under `ContEnvLe`. -/
theorem wp_denote_mono {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} (hLe : ContEnvLe ls₁ ls₂) (m : Mem 64) :
    wp Γ Q X (denote Val Cont tf vs ls₁) m → wp Γ Q X (denote Val Cont tf vs ls₂) m := by
  obtain ⟨G, hvs, hG⟩ := exists_diag_ctxRel vs
  obtain ⟨D, hls, hD⟩ := exists_mono_ctxRel hLe
  exact wp_label_mono (denote_wf tf hvs hls) hG hD m

end ContEnvLe

/-! ## 3. `CallsOkCombinators`: flat-IR call/exit obligations -/

mutual
/-- Flat-IR mirror of `Expr.callsOk`. -/
@[expose] def callsOkTF (allowed : List SigEntry) (exits : List Sym)
    {rs : List Ty} : TFlat rs → Prop
  | .let_ _ k => callsOkTF allowed exits k
  | .roAddr _ k => callsOkTF allowed exits k
  | .fnAddr _ k => callsOkTF allowed exits k
  | .load _ _ k => callsOkTF allowed exits k
  | .store _ _ k => callsOkTF allowed exits k
  | .call f (as := as) bs _ k _ => (f, as, bs) ∈ allowed ∧ callsOkTF allowed exits k
  | .callTable tbl (as := as) bs _ _ k =>
      (∀ f ∈ tbl.targets, (f, as, bs) ∈ allowed) ∧ callsOkTF allowed exits k
  | .callInd _ _ _ k => callsOkTF allowed exits k
  | .stackalloc _ _ _ body k => callsOkTF allowed exits body ∧ callsOkTF allowed exits k
  | .jnz _ t e => callsOkTF allowed exits t ∧ callsOkTF allowed exits e
  | .jump _ _ | .ret _ | .hlt => True
  | .exit f _ => f ∈ exits
  | .group bs k => callsOkBs allowed exits bs ∧ callsOkTF allowed exits k

/-- Block-list companion of `callsOkTF`. -/
@[expose] def callsOkBs (allowed : List SigEntry) (exits : List Sym)
    {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Prop
  | _, .nil => True
  | _, .cons b bs => callsOkTF allowed exits b ∧ callsOkBs allowed exits bs
end

@[simp] theorem callsOkTF_let (a : List SigEntry) (e : List Sym) {rs ts : List Ty}
    (op : Op K ts) (k : TFlat rs) :
    callsOkTF a e (.let_ op k) = callsOkTF a e k := rfl
@[simp] theorem callsOkTF_roAddr (a : List SigEntry) (e : List Sym) {rs : List Ty}
    (sym : Sym) (k : TFlat rs) :
    callsOkTF a e (.roAddr sym k) = callsOkTF a e k := rfl
@[simp] theorem callsOkTF_fnAddr (a : List SigEntry) (e : List Sym) {rs : List Ty}
    (sym : Sym) (k : TFlat rs) :
    callsOkTF a e (.fnAddr sym k) = callsOkTF a e k := rfl
@[simp] theorem callsOkTF_load (a : List SigEntry) (e : List Sym) {rs : List Ty} (t : Ty)
    (ptr : Arg K i64) (k : TFlat rs) :
    callsOkTF a e (.load t ptr k) = callsOkTF a e k := rfl
@[simp] theorem callsOkTF_store (a : List SigEntry) (e : List Sym) {rs : List Ty} {t : Ty}
    (v : Arg K t) (ptr : Arg K i64) (k : TFlat rs) :
    callsOkTF a e (.store v ptr k) = callsOkTF a e k := rfl
@[simp] theorem callsOkTF_call (a : List SigEntry) (e : List Sym) {rs : List Ty} (f : Sym)
    {as : List Ty} (bs : List Ty) {hint : InlineHint} (args : Tup (Arg K) as) (k : TFlat rs) :
    callsOkTF a e (.call f bs (hint := hint) args k) = ((f, as, bs) ∈ a ∧ callsOkTF a e k) := rfl
@[simp] theorem callsOkTF_callTable (a : List SigEntry) (e : List Sym) {rs : List Ty}
    (tbl : CallTable) {as : List Ty} (bs : List Ty) (idx : Arg K i32)
    (args : Tup (Arg K) as) (k : TFlat rs) :
    callsOkTF a e (.callTable tbl bs idx args k) =
      ((∀ f ∈ tbl.targets, (f, as, bs) ∈ a) ∧ callsOkTF a e k) := rfl
@[simp] theorem callsOkTF_callInd (a : List SigEntry) (e : List Sym) {rs : List Ty}
    (fn : Arg K i64) {as : List Ty} (bs : List Ty)
    (args : Tup (Arg K) as) (k : TFlat rs) :
    callsOkTF a e (.callInd fn bs args k) = callsOkTF a e k := rfl
@[simp] theorem callsOkTF_stackalloc (a : List SigEntry) (e : List Sym) {rs : List Ty}
    (size align : Nat) (ts : List Ty) (body k : TFlat rs) :
    callsOkTF a e (.stackalloc size align ts body k) =
      (callsOkTF a e body ∧ callsOkTF a e k) := rfl
@[simp] theorem callsOkTF_jnz (a : List SigEntry) (e : List Sym) {rs : List Ty}
    (c : Arg K .bool) (t k : TFlat rs) :
    callsOkTF a e (.jnz c t k) = (callsOkTF a e t ∧ callsOkTF a e k) := rfl
@[simp] theorem callsOkTF_jump (a : List SigEntry) (e : List Sym) {rs ts : List Ty} (j : Nat)
    (args : Tup (Arg K) ts) :
    callsOkTF a e (TFlat.jump j args : TFlat rs) = True := rfl
@[simp] theorem callsOkTF_ret (a : List SigEntry) (e : List Sym) {rs : List Ty}
    (vs : Tup (Arg K) rs) :
    callsOkTF a e (.ret vs) = True := rfl
@[simp] theorem callsOkTF_exit (a : List SigEntry) (e : List Sym) {rs : List Ty} (f : Sym)
    {as : List Ty} (args : Tup (Arg K) as) :
    callsOkTF a e (TFlat.exit f args : TFlat rs) = (f ∈ e) := rfl
@[simp] theorem callsOkTF_hlt (a : List SigEntry) (e : List Sym) {rs : List Ty} :
    callsOkTF a e (.hlt : TFlat rs) = True := rfl
@[simp] theorem callsOkTF_group (a : List SigEntry) (e : List Sym) {rs : List Ty}
    {sig : List (List Ty)} (bs : TBlocks rs sig) (k : TFlat rs) :
    callsOkTF a e (.group bs k) = (callsOkBs a e bs ∧ callsOkTF a e k) := rfl
@[simp] theorem callsOkBs_nil (a : List SigEntry) (e : List Sym) {rs : List Ty} :
    callsOkBs a e (.nil : TBlocks rs []) = True := rfl
@[simp] theorem callsOkBs_cons (a : List SigEntry) (e : List Sym) {rs : List Ty}
    {ts : List Ty} {sig : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig) :
    callsOkBs a e (.cons (ts := ts) b bs) = (callsOkTF a e b ∧ callsOkBs a e bs) := rfl

theorem callsOkBs_get {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → {bs : TBlocks rs sig} → callsOkBs allowed exits bs →
    ∀ {ts} (i : Member ts sig), callsOkTF allowed exits (tblocksGet bs i)
  | _, .cons _ _, h, _, .here => h.1
  | _, .cons _ _, h, _, .there i => callsOkBs_get h.2 i

theorem callsOkBs_of_get {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → {bs : TBlocks rs sig} →
    (∀ {ts} (i : Member ts sig), callsOkTF allowed exits (tblocksGet bs i)) →
    callsOkBs allowed exits bs
  | _, .nil, _ => trivial
  | _, .cons _ _, h => ⟨h .here, callsOkBs_of_get (fun i => h (.there i))⟩

private theorem tup_units_eq {α : Type} :
    {ts : List α} → (xs : Tup (fun _ => Unit) ts) → xs = Tup.units ts
  | [], () => rfl
  | _ :: _, ((), xs) => congrArg ((), ·) (tup_units_eq xs)

mutual
private theorem callsOkTF_denote_aux {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    (tf : TFlat rs) → callsOkTF allowed exits tf →
    ∀ (vs : List ((t : Ty) × (fun _ => Unit) t))
      (ls : List ((ts : List Ty) × (fun _ => Unit) ts)),
      (denote (fun _ => Unit) (fun _ => Unit) tf vs ls).callsOk allowed exits
  | .let_ op k, h, vs, ls => by
    dsimp only [denote]
    cases denoteArgs vs op.args with
    | none => trivial
    | some _ =>
      change (denote (fun _ => Unit) (fun _ => Unit) k (pushTup (Tup.units _) vs) ls).callsOk _ _
      exact callsOkTF_denote_aux k h _ ls
  | .roAddr _ k, h, vs, ls => by
    dsimp only [denote, Expr.callsOk]
    exact callsOkTF_denote_aux k h (⟨i64, ()⟩ :: vs) ls
  | .fnAddr _ k, h, vs, ls => by
    dsimp only [denote, Expr.callsOk]
    exact callsOkTF_denote_aux k h (⟨i64, ()⟩ :: vs) ls
  | .load _ a k, h, vs, ls => by
    dsimp only [denote]
    cases denoteArg vs a with
    | none => trivial
    | some _ => exact callsOkTF_denote_aux k h _ ls
  | .store v a k, h, vs, ls => by
    dsimp only [denote]
    cases denoteArg vs v <;> cases denoteArg vs a <;>
      first | trivial | exact callsOkTF_denote_aux k h vs ls
  | .call _ bs args k _, h, vs, ls => by
    dsimp only [denote]
    cases denoteArgs vs args with
    | none => trivial
    | some _ =>
      refine ⟨h.1, ?_⟩
      change (denote (fun _ => Unit) (fun _ => Unit) k (pushTup (Tup.units bs) vs) ls).callsOk _ _
      exact callsOkTF_denote_aux k h.2 _ ls
  | .callTable _ bs idx args k, h, vs, ls => by
    dsimp only [denote]
    cases denoteArg vs idx <;> cases denoteArgs vs args
    · trivial
    · trivial
    · trivial
    · refine ⟨h.1, ?_⟩
      change (denote (fun _ => Unit) (fun _ => Unit) k (pushTup (Tup.units bs) vs) ls).callsOk _ _
      exact callsOkTF_denote_aux k h.2 _ ls
  | .callInd fn bs args k, h, vs, ls => by
    dsimp only [denote]
    cases denoteArg vs fn <;> cases denoteArgs vs args
    · trivial
    · trivial
    · trivial
    · change (denote (fun _ => Unit) (fun _ => Unit) k (pushTup (Tup.units bs) vs) ls).callsOk _ _
      exact callsOkTF_denote_aux k h _ ls
  | .stackalloc _ _ ts body k, h, vs, ls => by
    dsimp only [denote, Expr.callsOk]
    exact ⟨callsOkTF_denote_aux body h.1 (⟨i64, ()⟩ :: vs) [⟨ts, ()⟩],
           callsOkTF_denote_aux k h.2 (pushTup (Tup.units ts) vs) ls⟩
  | .jnz c t e, h, vs, ls => by
    dsimp only [denote]
    cases denoteArg vs c with
    | none => trivial
    | some _ => exact ⟨callsOkTF_denote_aux t h.1 vs ls, callsOkTF_denote_aux e h.2 vs ls⟩
  | .jump j args, _, vs, ls => by
    dsimp only [denote]
    cases lookupL ls _ j <;> cases denoteArgs vs args <;> trivial
  | .ret xs, _, vs, _ => by
    dsimp only [denote]
    cases denoteArgs vs xs <;> trivial
  | .exit _ args, h, vs, _ => by
    dsimp only [denote]
    cases denoteArgs vs args with
    | none => trivial
    | some _ => exact h
  | .hlt, _, _, _ => trivial
  | .group (sig := sig) bs k, h, vs, ls => by
    dsimp only [denote, Expr.callsOk]
    exact ⟨callsOkBs_denote_aux bs h.1 vs (pushTup (Tup.units sig) ls),
           callsOkTF_denote_aux k h.2 vs (pushTup (Tup.units sig) ls)⟩

private theorem callsOkBs_denote_aux {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → callsOkBs allowed exits bs →
    ∀ (vs : List ((t : Ty) × (fun _ => Unit) t))
      (ls : List ((ts : List Ty) × (fun _ => Unit) ts)),
      (denoteB (fun _ => Unit) (fun _ => Unit) bs vs ls).callsOk allowed exits
  | _, .nil, _, _, _ => trivial
  | _, .cons (ts := ts) b bs, h, vs, ls => by
    dsimp only [denoteB, Blocks.callsOk]
    exact ⟨callsOkTF_denote_aux b h.1 (pushTup (Tup.units ts) vs) ls,
           callsOkBs_denote_aux bs h.2 vs ls⟩
end

theorem callsOkTF_denote {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (tf : TFlat rs) (h : callsOkTF allowed exits tf)
    (vs : List ((t : Ty) × (fun _ => Unit) t))
    (ls : List ((ts : List Ty) × (fun _ => Unit) ts)) :
    (denote (fun _ => Unit) (fun _ => Unit) tf vs ls).callsOk allowed exits :=
  callsOkTF_denote_aux tf h vs ls

mutual
private theorem callsOkTF_of_denote {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × (fun _ => Unit) t)} →
    {ls : List ((ts : List Ty) × (fun _ => Unit) ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → tf.wfCheck Γ Δ = true →
    (denote (fun _ => Unit) (fun _ => Unit) tf vs ls).callsOk allowed exits →
    callsOkTF allowed exits tf
  | .let_ op k, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨_, _, _, hk, hden⟩ := FlatWf.denote_let hΓ hwf
    rw [hden] at hc
    exact callsOkTF_of_denote k (CtxTypes.push (Tup.units _) hΓ) hΔ hk hc
  | .roAddr _ k, _, _, _, _, hΓ, hΔ, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [denote, Expr.callsOk] at hc
    exact callsOkTF_of_denote k (CtxTypes.cons hΓ) hΔ hwf hc
  | .fnAddr _ k, _, _, _, _, hΓ, hΔ, hwf, hc => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [denote, Expr.callsOk] at hc
    exact callsOkTF_of_denote k (CtxTypes.cons hΓ) hΔ hwf hc
  | .load _ _ k, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨_, _, _, hk, hden⟩ := FlatWf.denote_load hΓ hwf
    rw [hden] at hc
    exact callsOkTF_of_denote k (CtxTypes.cons hΓ) hΔ hk hc
  | .store _ _ k, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨_, _, _, _, _, _, hk, hden⟩ := FlatWf.denote_store hΓ hwf
    rw [hden] at hc
    exact callsOkTF_of_denote k hΓ hΔ hk hc
  | .call _ bs _ k _, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨_, _, _, hk, hden⟩ := FlatWf.denote_call hΓ hwf
    rw [hden] at hc
    exact ⟨hc.1, callsOkTF_of_denote k (CtxTypes.push (Tup.units bs) hΓ) hΔ hk hc.2⟩
  | .callTable _ bs _ _ k, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨_, _, _, _, _, _, hk, hden⟩ := FlatWf.denote_callTable hΓ hwf
    rw [hden] at hc
    exact ⟨hc.1, callsOkTF_of_denote k (CtxTypes.push (Tup.units bs) hΓ) hΔ hk hc.2⟩
  | .callInd _ bs _ k, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨_, _, _, _, _, _, hk, hden⟩ := FlatWf.denote_callInd hΓ hwf
    rw [hden] at hc
    exact callsOkTF_of_denote k (CtxTypes.push (Tup.units bs) hΓ) hΔ hk hc
  | .stackalloc _ _ ts body k, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨hb, hk⟩ := FlatWf.stackalloc hwf
    exact ⟨callsOkTF_of_denote body (CtxTypes.cons hΓ) (CtxTypes.cons .nil) hb hc.1,
           callsOkTF_of_denote k (CtxTypes.push (Tup.units ts) hΓ) hΔ hk hc.2⟩
  | .jnz _ t e, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨_, _, _, ht, he, hden⟩ := FlatWf.denote_jnz hΓ hwf
    rw [hden] at hc
    exact ⟨callsOkTF_of_denote t hΓ hΔ ht hc.1, callsOkTF_of_denote e hΓ hΔ he hc.2⟩
  | .jump _ _, _, _, _, _, _, _, _, _ => trivial
  | .ret _, _, _, _, _, _, _, _, _ => trivial
  | .exit _ _, _, _, _, _, hΓ, _, hwf, hc => by
    obtain ⟨_, _, _, hden⟩ := FlatWf.denote_exit hΓ hwf
    rw [hden] at hc
    exact hc
  | .hlt, _, _, _, _, _, _, _, _ => trivial
  | .group (sig := sig) bs k, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨hbs, hk⟩ := FlatWf.group hwf
    exact ⟨callsOkBs_of_denote bs hΓ (CtxTypes.push (Tup.units sig) hΔ) hbs hc.1,
           callsOkTF_of_denote k hΓ (CtxTypes.push (Tup.units sig) hΔ) hk hc.2⟩

private theorem callsOkBs_of_denote {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × (fun _ => Unit) t)} →
    {ls : List ((ts : List Ty) × (fun _ => Unit) ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → bs.wfCheck Γ Δ = true →
    (denoteB (fun _ => Unit) (fun _ => Unit) bs vs ls).callsOk allowed exits →
    callsOkBs allowed exits bs
  | _, .nil, _, _, _, _, _, _, _, _ => trivial
  | _, .cons (ts := ts) b bs, _, _, _, _, hΓ, hΔ, hwf, hc => by
    obtain ⟨hb, hbs⟩ := FlatWf.cons hwf
    exact ⟨callsOkTF_of_denote b (CtxTypes.push (Tup.units ts) hΓ) hΔ hb hc.1,
           callsOkBs_of_denote bs hΓ hΔ hbs hc.2⟩
end

mutual
private theorem callsOkTF_toTFlat_aux {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    {G : Ctx (fun _ => Unit) K} → {D : Ctx (fun _ => Unit) KL} →
    {e₁ : Expr (fun _ => Unit) (fun _ => Unit) rs} → {e₂ : Expr K KL rs} →
    Wf G D e₁ e₂ → (nv nl : Nat) →
    callsOkTF allowed exits (toTFlat e₂ nv nl) ↔ e₁.callsOk allowed exits
  | _, _, _, _, .let_ hop hk, nv, nl => by
    cases hop
    exact callsOkTF_toTFlat_aux (hk (Tup.units _) (Tup.levels _ nv)) (nv + _) nl
  | _, _, _, _, .roAddr _ hk, nv, nl =>
    callsOkTF_toTFlat_aux (hk () nv) (nv + 1) nl
  | _, _, _, _, .fnAddr _ hk, nv, nl =>
    callsOkTF_toTFlat_aux (hk () nv) (nv + 1) nl
  | _, _, _, _, .load _ _ hk, nv, nl =>
    callsOkTF_toTFlat_aux (hk () nv) (nv + 1) nl
  | _, _, _, _, .store _ _ hk, nv, nl =>
    callsOkTF_toTFlat_aux hk nv nl
  | _, _, _, _, .call _ _ hk, nv, nl =>
    and_congr_right fun _ => callsOkTF_toTFlat_aux (hk (Tup.units _) (Tup.levels _ nv)) (nv + _) nl
  | _, _, _, _, .callTable _ _ _ hk, nv, nl =>
    and_congr_right fun _ => callsOkTF_toTFlat_aux (hk (Tup.units _) (Tup.levels _ nv)) (nv + _) nl
  | _, _, _, _, .callInd _ _ hk, nv, nl =>
    callsOkTF_toTFlat_aux (hk (Tup.units _) (Tup.levels _ nv)) (nv + _) nl
  | _, _, _, _, .stackalloc _ _ hbody hk, nv, nl =>
    and_congr (callsOkTF_toTFlat_aux (hbody () nv () 0) (nv + 1) 1)
      (callsOkTF_toTFlat_aux (hk (Tup.units _) (Tup.levels _ nv)) (nv + _) nl)
  | _, _, _, _, .jnz _ ht he, nv, nl =>
    and_congr (callsOkTF_toTFlat_aux ht nv nl) (callsOkTF_toTFlat_aux he nv nl)
  | _, _, _, _, .jump _ _, _, _ => Iff.rfl
  | _, _, _, _, .ret _, _, _ => Iff.rfl
  | _, _, _, _, .exit _ _, _, _ => Iff.rfl
  | _, _, _, _, .hlt, _, _ => Iff.rfl
  | _, _, _, _, .group (sig := sig) hb hk, nv, nl => by
    dsimp only [toTFlat, callsOkTF, Expr.callsOk]
    exact and_congr
      (callsOkBs_toTBlocks_aux (hb (Tup.units sig) (Tup.levels sig nl)) nv (nl + sig.length))
      (callsOkTF_toTFlat_aux (hk (Tup.units sig) (Tup.levels sig nl)) nv (nl + sig.length))

private theorem callsOkBs_toTBlocks_aux {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    {G : Ctx (fun _ => Unit) K} → {D : Ctx (fun _ => Unit) KL} →
    {sig : List (List Ty)} → {b₁ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig} →
    {b₂ : Blocks K KL rs sig} →
    WfB G D b₁ b₂ → (nv nl : Nat) →
    callsOkBs allowed exits (toTBlocks b₂ nv nl) ↔ b₁.callsOk allowed exits
  | _, _, _, _, _, .nil, _, _ => Iff.rfl
  | _, _, ts :: _, _, _, .cons hb hbs, nv, nl => by
    dsimp only [toTBlocks, callsOkBs, Blocks.callsOk]
    exact and_congr
      (callsOkTF_toTFlat_aux (hb (Tup.units ts) (Tup.levels ts nv)) (nv + ts.length) nl)
      (callsOkBs_toTBlocks_aux hbs nv nl)
end

theorem callsOkTF_toTFlat {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx (fun _ => Unit) K} {D : Ctx (fun _ => Unit) KL}
    {e₁ : Expr (fun _ => Unit) (fun _ => Unit) rs} {e₂ : Expr K KL rs}
    (hwf : Wf G D e₁ e₂) (nv nl : Nat) :
    callsOkTF allowed exits (toTFlat e₂ nv nl) ↔ e₁.callsOk allowed exits :=
  callsOkTF_toTFlat_aux hwf nv nl

/-- Context agreement between level witnesses `K` and flat type list `Γ`. -/
private def LvlsWf {α : Type} {V : α → Type} (Γ : List α)
    (G : Ctx V (fun _ => Nat)) : Prop :=
  ∀ {a} {v : V a} {k : Nat}, ⟨a, (v, k)⟩ ∈ G →
    k < Γ.length ∧ listGet? Γ (Γ.length - 1 - k) = some a

namespace LvlsWf

private theorem cons {α : Type} {V : α → Type} {Γ : List α} {G : Ctx V (fun _ => Nat)}
    {a : α} {v : V a} (hG : LvlsWf Γ G) :
    LvlsWf (a :: Γ) (⟨a, (v, Γ.length)⟩ :: G) := by
  intro a' v' k hm
  rcases List.mem_cons.1 hm with ⟨rfl, rfl⟩ | hm'
  · refine ⟨Nat.lt_succ_self _, ?_⟩
    have : (a :: Γ).length - 1 - Γ.length = 0 := by simp [List.length_cons]
    rw [this]; rfl
  · obtain ⟨hlt, hget⟩ := hG hm'
    have heq : (a :: Γ).length - 1 - k = (Γ.length - 1 - k) + 1 := by
      simp [List.length_cons]; omega
    refine ⟨Nat.lt_succ_of_lt hlt, ?_⟩
    rw [heq]
    exact hget

private theorem weaken {α : Type} {V : α → Type} {Γ : List α} {G₁ G₂ : Ctx V (fun _ => Nat)}
    (hsub : ∀ p ∈ G₂, p ∈ G₁) (h : LvlsWf Γ G₁) : LvlsWf Γ G₂ :=
  fun hm => h (hsub _ hm)

private theorem pushTup {α : Type} {V : α → Type} :
    {ts : List α} → (xs : Tup V ts) → {Γ : List α} → {G : Ctx V (fun _ => Nat)} →
    LvlsWf Γ G →
    LvlsWf (pushTypes ts Γ) (Tup.zip xs (Tup.levels ts Γ.length) ++ G)
  | [], (), _, _, h => fun hm => h hm
  | a :: ts, (x, xs), Γ, G, h => fun hm => by
    have hstep : LvlsWf (a :: Γ) (⟨a, (x, Γ.length)⟩ :: G) := LvlsWf.cons (v := x) h
    have hrec : LvlsWf (pushTypes ts (a :: Γ))
        (Tup.zip xs (Tup.levels ts (Γ.length + 1)) ++ ⟨a, (x, Γ.length)⟩ :: G) := by
      rw [← List.length_cons (a := a) (as := Γ)]
      exact LvlsWf.pushTup xs hstep
    dsimp only [Tup.levels, Tup.zip, pushTypes] at hm ⊢
    refine hrec.weaken ?_ hm
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)

end LvlsWf

private theorem checkArg_idxArg_of_lvlsWf {V : Ty → Type} {Γ : List Ty}
    {G : Ctx V K} (hG : LvlsWf Γ G) {t : Ty} {a₁ : Arg V t} {a₂ : Arg K t}
    (ha : ArgRel G t a₁ a₂) : checkArg Γ t (idxArg Γ.length a₂) = true := by
  cases ha with
  | imm _ => rfl
  | var hm =>
    obtain ⟨hlt, hget⟩ := hG hm
    dsimp only [idxArg]; rw [ite_eq_left hlt]
    exact checkArg_var_of_listGet? hget

private theorem checkArgs_idxArgs_of_lvlsWf {V : Ty → Type} {Γ : List Ty}
    {G : Ctx V K} (hG : LvlsWf Γ G) :
    {ts : List Ty} → {as₁ : Tup (Arg V) ts} → {as₂ : Tup (Arg K) ts} →
    TRel (ArgRel G) as₁ as₂ → checkArgs Γ (idxArgs Γ.length as₂) = true
  | [], (), (), _ => rfl
  | _ :: _, (_, _), (_, _), .cons ha has => by
    dsimp only [idxArgs, checkArgs]
    rw [checkArg_idxArg_of_lvlsWf hG ha, checkArgs_idxArgs_of_lvlsWf hG has]
    rfl

mutual
private theorem toTFlat_wfCheck_of_wf {rs : List Ty} :
    {G : Ctx (fun _ => Unit) K} → {D : Ctx (fun _ => Unit) KL} →
    {e₁ : Expr (fun _ => Unit) (fun _ => Unit) rs} → {e₂ : Expr K KL rs} →
    Wf G D e₁ e₂ → {Γ : List Ty} → {Δ : List (List Ty)} →
      LvlsWf Γ G → LvlsWf Δ D →
      (toTFlat e₂ Γ.length Δ.length).wfCheck Γ Δ = true
  | _, _, _, _, .let_ hop hk, Γ, _, hG, hD => by
    cases hop with
    | mk _ hargs =>
      dsimp only [toTFlat, TFlat.wfCheck]; rw [Bool.and_eq_true]
      refine ⟨checkArgs_idxArgs_of_lvlsWf hG hargs, ?_⟩
      simpa only [pushTypes_length, Nat.add_comm] using
        toTFlat_wfCheck_of_wf (hk (Tup.units _) (Tup.levels _ Γ.length))
          (LvlsWf.pushTup (Tup.units _) hG) hD
  | _, _, _, _, .roAddr _ hk, Γ, _, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]
    exact toTFlat_wfCheck_of_wf (hk () Γ.length) (LvlsWf.cons hG) hD
  | _, _, _, _, .fnAddr _ hk, Γ, _, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]
    exact toTFlat_wfCheck_of_wf (hk () Γ.length) (LvlsWf.cons hG) hD
  | _, _, _, _, .load _ ha hk, Γ, _, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]; rw [Bool.and_eq_true]
    exact ⟨checkArg_idxArg_of_lvlsWf hG ha,
      toTFlat_wfCheck_of_wf (hk () Γ.length) (LvlsWf.cons hG) hD⟩
  | _, _, _, _, .store hv ha hk, _, _, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]; rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨checkArg_idxArg_of_lvlsWf hG hv, checkArg_idxArg_of_lvlsWf hG ha⟩,
      toTFlat_wfCheck_of_wf hk hG hD⟩
  | _, _, _, _, .call _ hargs hk, Γ, _, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]; rw [Bool.and_eq_true]
    refine ⟨checkArgs_idxArgs_of_lvlsWf hG hargs, ?_⟩
    simpa only [pushTypes_length, Nat.add_comm] using
      toTFlat_wfCheck_of_wf (hk (Tup.units _) (Tup.levels _ Γ.length))
        (LvlsWf.pushTup (Tup.units _) hG) hD
  | _, _, _, _, .callTable _ hidx hargs hk, Γ, _, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]; rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨checkArg_idxArg_of_lvlsWf hG hidx, checkArgs_idxArgs_of_lvlsWf hG hargs⟩, ?_⟩
    simpa only [pushTypes_length, Nat.add_comm] using
      toTFlat_wfCheck_of_wf (hk (Tup.units _) (Tup.levels _ Γ.length))
        (LvlsWf.pushTup (Tup.units _) hG) hD
  | _, _, _, _, .callInd hfn hargs hk, Γ, _, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]; rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨checkArg_idxArg_of_lvlsWf hG hfn, checkArgs_idxArgs_of_lvlsWf hG hargs⟩, ?_⟩
    simpa only [pushTypes_length, Nat.add_comm] using
      toTFlat_wfCheck_of_wf (hk (Tup.units _) (Tup.levels _ Γ.length))
        (LvlsWf.pushTup (Tup.units _) hG) hD
  | _, _, _, _, .stackalloc _ _ (ts := ts) hbody hk, Γ, _, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]; rw [Bool.and_eq_true]
    have hD0 : LvlsWf ([] : List (List Ty)) ([] : Ctx (fun _ => Unit) KL) := fun h => nomatch h
    have hD1 : LvlsWf [ts] [⟨ts, ((), 0)⟩] := LvlsWf.cons hD0
    refine ⟨?_, ?_⟩
    · simpa only [List.length_cons, List.length_nil] using
        toTFlat_wfCheck_of_wf (hbody () Γ.length () 0) (LvlsWf.cons hG) hD1
    · simpa only [pushTypes_length, Nat.add_comm] using
        toTFlat_wfCheck_of_wf (hk (Tup.units _) (Tup.levels _ Γ.length))
          (LvlsWf.pushTup (Tup.units _) hG) hD
  | _, _, _, _, .jnz hc ht he, _, _, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]; rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨checkArg_idxArg_of_lvlsWf hG hc, toTFlat_wfCheck_of_wf ht hG hD⟩,
      toTFlat_wfCheck_of_wf he hG hD⟩
  | _, _, _, _, .jump hj hargs, _, _, hG, hD => by
    obtain ⟨hlt, hget⟩ := hD hj
    dsimp only [toTFlat]; rw [ite_eq_left hlt]
    dsimp only [TFlat.wfCheck]; rw [Bool.and_eq_true]
    refine ⟨?_, checkArgs_idxArgs_of_lvlsWf hG hargs⟩
    rw [hget]; dsimp only; rw [listTyDecEq_self]
  | _, _, _, _, .ret hvs, _, _, hG, _ =>
    checkArgs_idxArgs_of_lvlsWf hG hvs
  | _, _, _, _, .exit _ hargs, _, _, hG, _ =>
    checkArgs_idxArgs_of_lvlsWf hG hargs
  | _, _, _, _, .hlt, _, _, _, _ => rfl
  | _, D, _, _, .group (sig := sig) hb hk, _, Δ, hG, hD => by
    dsimp only [toTFlat, TFlat.wfCheck]; rw [Bool.and_eq_true]
    have hD' : LvlsWf (pushTypes sig Δ)
        (Tup.zip (Tup.units sig) (Tup.levels sig Δ.length) ++ D) :=
      LvlsWf.pushTup (Tup.units sig) hD
    refine ⟨?_, ?_⟩
    · simpa only [pushTypes_length, Nat.add_comm] using
        toTBlocks_wfCheck_of_wfB (hb (Tup.units sig) (Tup.levels sig Δ.length)) hG hD'
    · simpa only [pushTypes_length, Nat.add_comm] using
        toTFlat_wfCheck_of_wf (hk (Tup.units sig) (Tup.levels sig Δ.length)) hG hD'

private theorem toTBlocks_wfCheck_of_wfB {rs : List Ty} :
    {G : Ctx (fun _ => Unit) K} → {D : Ctx (fun _ => Unit) KL} →
    {sig : List (List Ty)} → {b₁ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig} →
    {b₂ : Blocks K KL rs sig} →
    WfB G D b₁ b₂ → {Γ : List Ty} → {Δ : List (List Ty)} →
      LvlsWf Γ G → LvlsWf Δ D →
      (toTBlocks b₂ Γ.length Δ.length).wfCheck Γ Δ = true
  | _, _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, ts :: _, _, _, .cons hb hbs, Γ, _, hG, hD => by
    dsimp only [toTBlocks, TBlocks.wfCheck]; rw [Bool.and_eq_true]
    refine ⟨?_, toTBlocks_wfCheck_of_wfB hbs hG hD⟩
    simpa only [pushTypes_length, Nat.add_comm] using
      toTFlat_wfCheck_of_wf (hb (Tup.units ts) (Tup.levels ts Γ.length))
        (LvlsWf.pushTup (Tup.units ts) hG) hD
end

theorem reifyFunc_wfCheck {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (reifyFunc f).wfCheck (pushTypes as []) [] = true := by
  have h0 : LvlsWf (α := Ty) (V := fun _ => Unit) [] [] := fun {_ _ _} hm => nomatch hm
  have hG : LvlsWf (pushTypes as []) (Tup.zip (Tup.units as) (Tup.levels as 0)) := by
    have h1 : LvlsWf (pushTypes as [])
        (Tup.zip (Tup.units as) (Tup.levels as ([] : List Ty).length) ++ []) :=
      LvlsWf.pushTup (Tup.units as) h0
    intro a v k hm
    exact h1 (by simpa only [List.length_nil, List.append_nil] using hm)
  have hD0 : LvlsWf (α := List Ty) (V := fun _ => Unit) [] [] := fun {_ _ _} hm => nomatch hm
  have h := toTFlat_wfCheck_of_wf (hf (fun _ => Unit) K (fun _ => Unit) KL (Tup.units as)
    (Tup.levels as 0)) hG hD0
  dsimp only [reifyFunc]
  rwa [pushTypes_length, List.length_nil, Nat.add_zero] at h

theorem callsOkTF_reify_iff {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    callsOkTF allowed exits (reifyFunc f) ↔
      (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits :=
  callsOkTF_toTFlat
    (hf (fun _ => Unit) K (fun _ => Unit) KL (Tup.units as) (Tup.levels as 0)) as.length 0

theorem denoteFunc_callsOk_iff {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {tf : TFlat rs}
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (denoteFunc (as := as) tf (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits ↔ callsOkTF allowed exits tf := by
  refine ⟨fun h => ?_, fun h => callsOkTF_denote tf h _ _⟩
  exact callsOkTF_of_denote tf (CtxTypes.push (Tup.units as) .nil) .nil hwf h

theorem Func.renorm_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (f.renorm (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits ↔
      (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  dsimp only [Func.renorm]
  rw [denoteFunc_callsOk_iff (reifyFunc_wfCheck hf)]
  exact callsOkTF_reify_iff hf

theorem map_eq_append_split {α : Type _} {β : Type _} (f : α → β) :
    ∀ {l : List α} {a b : List β}, l.map f = a ++ b →
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.map f = a ∧ l₂.map f = b
  | l, [], b, h => ⟨[], l, rfl, rfl, h⟩
  | [], _ :: _, _, h => nomatch h
  | x :: xs, _ :: _, _, h => by
    dsimp only [List.map_cons, List.cons_append] at h
    injection h with h1 h2
    obtain ⟨l₁, l₂, hl, h₁, h₂'⟩ := map_eq_append_split f h2
    exact ⟨x :: l₁, l₂, congrArg (x :: ·) hl, congr (congrArg List.cons h1) h₁, h₂'⟩

/-! ## 4. `PassFlatEnvKit`: De Bruijn Level Context Extensions & `Trie` Lexical Environments -/

/-- Polymorphic de Bruijn level-preserving context extension (`0` = newest binder at head):
`xs₁` extends `xs₀` on the left so every level `l < xs₀.length` denotes the same entry. -/
@[expose] def LvlExtends {α : Type} (xs₀ xs₁ : List α) : Prop :=
  xs₀.length ≤ xs₁.length ∧
  ∀ l < xs₀.length, listGet? xs₁ (xs₁.length - 1 - l) = listGet? xs₀ (xs₀.length - 1 - l)

namespace LvlExtends

theorem refl {α : Type} (xs : List α) : LvlExtends xs xs :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem trans {α : Type} {xs₀ xs₁ xs₂ : List α}
    (h1 : LvlExtends xs₀ xs₁) (h2 : LvlExtends xs₁ xs₂) : LvlExtends xs₀ xs₂ :=
  ⟨Nat.le_trans h1.1 h2.1, fun l hl =>
    (h2.2 l (Nat.lt_of_lt_of_le hl h1.1)).trans (h1.2 l hl)⟩

theorem cons_right {α : Type} (x : α) (xs : List α) : LvlExtends xs (x :: xs) :=
  ⟨Nat.le_succ _, fun l hl => by
    rw [List.length_cons, show xs.length + 1 - 1 - l = (xs.length - 1 - l) + 1 by omega]
    rfl⟩

theorem append_right {α : Type} (pre xs : List α) : LvlExtends xs (pre ++ xs) :=
  ⟨by rw [List.length_append]; omega, fun l hl => by
    rw [List.length_append, show pre.length + xs.length - 1 - l =
      pre.length + (xs.length - 1 - l) by omega]
    exact listGet?_append_right pre (xs.length - 1 - l)⟩

theorem pushTypes_right {α : Type} :
    (ts xs : List α) → LvlExtends xs (pushTypes ts xs)
  | [], xs => refl xs
  | t :: ts, xs => (cons_right t xs).trans (pushTypes_right ts (t :: xs))

theorem pushTup_right {α : Type} {f : α → Type} :
    {ts : List α} → (xs : Tup f ts) → (vs : List ((a : α) × f a)) →
      LvlExtends vs (pushTup xs vs)
  | [], (), vs => refl vs
  | _ :: _, (x, xs), vs =>
    (cons_right ⟨_, x⟩ vs).trans (pushTup_right xs (⟨_, x⟩ :: vs))

theorem checkArg_idxArg {Γ₀ Γ₁ : List Ty} (hExt : LvlExtends Γ₀ Γ₁) {t : Ty} {a : Arg K t}
    (ha : checkArg Γ₀ t (idxArg Γ₀.length a) = true) :
    checkArg Γ₁ t (idxArg Γ₁.length a) = true := by
  cases a with
  | imm _ => rfl
  | var lvl =>
    dsimp only [idxArg] at ha ⊢
    by_cases hlt : lvl < Γ₀.length
    · rw [ite_eq_left hlt] at ha
      have hg0 := checkArg_var_iff.mp ha
      have hlt1 : lvl < Γ₁.length := Nat.lt_of_lt_of_le hlt hExt.1
      rw [ite_eq_left hlt1]
      exact checkArg_var_of_listGet? ((hExt.2 lvl hlt).trans hg0)
    · rw [ite_eq_right hlt, checkArg_var_iff, listGet?_self_none] at ha; nomatch ha

theorem checkArgs_idxArgs {Γ₀ Γ₁ : List Ty} (hExt : LvlExtends Γ₀ Γ₁) :
    {ts : List Ty} → {ws : Tup (Arg K) ts} →
    checkArgs Γ₀ (idxArgs Γ₀.length ws) = true →
    checkArgs Γ₁ (idxArgs Γ₁.length ws) = true
  | [], (), _ => rfl
  | _ :: _, (_, _), hc => by
    dsimp only [idxArgs, checkArgs] at hc ⊢; rw [Bool.and_eq_true] at hc ⊢
    exact ⟨hExt.checkArg_idxArg hc.1, hExt.checkArgs_idxArgs hc.2⟩

theorem denoteArg_idxArg {V : Ty → Type} {vs₀ vs₁ : List ((t : Ty) × V t)}
    (hExt : LvlExtends vs₀ vs₁) {t : Ty} {a : Arg K t} {a' : Arg V t}
    (ha : denoteArg vs₀ (idxArg vs₀.length a) = some a') :
    denoteArg vs₁ (idxArg vs₁.length a) = some a' := by
  cases a with
  | imm _ => exact ha
  | var lvl =>
    dsimp only [idxArg] at ha ⊢
    by_cases hlt : lvl < vs₀.length
    · rw [ite_eq_left hlt] at ha
      obtain ⟨v, rfl, hl⟩ := denoteArg_var_some_inv ha
      have hlt1 : lvl < vs₁.length := Nat.lt_of_lt_of_le hlt hExt.1
      rw [ite_eq_left hlt1, denoteArg_var_iff]
      dsimp only [lookupV] at hl ⊢
      rwa [hExt.2 lvl hlt]
    · rw [ite_eq_right hlt] at ha
      obtain ⟨_, _, hl⟩ := denoteArg_var_some_inv ha
      exact absurd (lookupV_lt hl) (Nat.lt_irrefl _)

theorem denoteArg_idxArg_isSome {V : Ty → Type} {vs₀ vs₁ : List ((t : Ty) × V t)}
    (hExt : LvlExtends vs₀ vs₁) {t : Ty} {w : Arg K t}
    (hs : (denoteArg vs₀ (idxArg vs₀.length w)).isSome = true) :
    denoteArg vs₁ (idxArg vs₁.length w) = denoteArg vs₀ (idxArg vs₀.length w) := by
  obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 hs
  rw [ha, hExt.denoteArg_idxArg ha]

theorem denoteArgs_idxArgs {V : Ty → Type} {vs₀ vs₁ : List ((t : Ty) × V t)}
    (hExt : LvlExtends vs₀ vs₁) :
    {ts : List Ty} → {ws : Tup (Arg K) ts} → {ws' : Tup (Arg V) ts} →
    denoteArgs vs₀ (idxArgs vs₀.length ws) = some ws' →
    denoteArgs vs₁ (idxArgs vs₁.length ws) = some ws'
  | [], (), (), _ => rfl
  | _ :: _, (a, as), (_, _), hd => by
    dsimp only [idxArgs, denoteArgs] at hd ⊢
    cases hda : denoteArg vs₀ (idxArg vs₀.length a) with
    | none => rw [hda] at hd; nomatch hd
    | some av =>
      rw [hda] at hd
      cases hdas : denoteArgs vs₀ (idxArgs vs₀.length as) with
      | none => rw [hdas] at hd; nomatch hd
      | some ar =>
        rw [hdas] at hd; dsimp only at hd
        rw [hExt.denoteArg_idxArg hda, hExt.denoteArgs_idxArgs hdas]
        exact hd

end LvlExtends

/-- Lexical `Trie` variable environment indexed by de Bruijn levels. -/
abbrev FlatVEnv (V : Ty → Type) : Type := Trie ((t : Ty) × V t)

/-- Insert a tuple of bindings into a lexical `FlatVEnv` starting at level `b`. -/
@[expose] def flatEnvInsertTup {V : Ty → Type} (env : FlatVEnv V) (b : Nat) :
    {ts : List Ty} → Tup V ts → FlatVEnv V
  | [], () => env
  | t :: _, (x, xs) => flatEnvInsertTup (env.insert b ⟨t, x⟩) (b + 1) xs

theorem find?_insert_lt {α : Type} {env : Trie α} {lvl next : Nat} {v : α}
    (hlt : lvl < next) : (env.insert next v).find? lvl = env.find? lvl :=
  Trie.find?_insert_ne _ _ (Nat.ne_of_lt hlt)

theorem find?_flatEnvInsertTup_lt {V : Ty → Type} {env : FlatVEnv V} :
    {ts : List Ty} → (xs : Tup V ts) → (next lvl : Nat) → lvl < next →
      (flatEnvInsertTup env next xs).find? lvl = env.find? lvl
  | [], (), _, _, _ => rfl
  | _ :: _, (_, xs), next, lvl, hlt => by
    dsimp only [flatEnvInsertTup]
    rw [find?_flatEnvInsertTup_lt xs (next + 1) lvl (by omega)]
    exact find?_insert_lt hlt

/-- Semantic agreement invariant between `ρ : FEnv`, level bound `b`, and `env : FlatVEnv Val`. -/
@[expose] def TrieEnvWp (ρ : FEnv) (b : Nat) (env : FlatVEnv Val) : Prop :=
  ∀ (lvl : Nat) (p : (t : Ty) × Val t), env.find? lvl = some p → lvl < b ∧ ρ p.1 lvl = p.2

namespace TrieEnvWp

theorem empty (ρ : FEnv) (b : Nat) : TrieEnvWp ρ b .empty :=
  fun _ _ h => nomatch h

theorem insert_fresh {ρ : FEnv} {b : Nat} {env : FlatVEnv Val} (hE : TrieEnvWp ρ b env)
    {t : Ty} (v : Val t) : TrieEnvWp (fupd ρ b v) (b + 1) (env.insert b ⟨t, v⟩) := by
  intro lvl p hfind
  by_cases heq : lvl = b
  · subst heq
    rw [Trie.find?_insert_self] at hfind
    cases hfind
    exact ⟨Nat.lt_succ_self _, fupd_eq ρ lvl v⟩
  · rw [Trie.find?_insert_ne _ _ heq] at hfind
    obtain ⟨hlt, hev⟩ := hE lvl p hfind
    exact ⟨Nat.lt_succ_of_lt hlt, (fupd_ne ρ v heq).trans hev⟩

theorem insertTup {ρ : FEnv} {b : Nat} {env : FlatVEnv Val} (hE : TrieEnvWp ρ b env) :
    {ts : List Ty} → (xs : Tup Val ts) →
      TrieEnvWp (fupdTup ρ b xs) (b + ts.length) (flatEnvInsertTup env b xs)
  | [], () => hE
  | _ :: ts, (x, xs) => by
    dsimp only [flatEnvInsertTup, fupdTup]; simp only [List.length_cons]
    have h1 := (hE.insert_fresh x).insertTup xs
    rwa [show b + 1 + ts.length = b + (ts.length + 1) by omega] at h1

end TrieEnvWp

/-- Pointwise relational correspondence between two lexical `FlatVEnv` tries under `G'`. -/
@[expose] def TrieEnvRel {V₁ V₂ : Ty → Type} (G' : Ctx V₁ V₂)
    (env₁ : FlatVEnv V₁) (env₂ : FlatVEnv V₂) : Prop :=
  ∀ lvl : Nat, ORel (fun p q => ∃ t v₁ v₂, p = ⟨t, v₁⟩ ∧ q = ⟨t, v₂⟩ ∧ ⟨t, v₁, v₂⟩ ∈ G')
    (env₁.find? lvl) (env₂.find? lvl)

namespace TrieEnvRel

theorem empty {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} : TrieEnvRel G' .empty .empty :=
  fun _ => trivial

theorem weaken {V₁ V₂ : Ty → Type} {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {env₁ : FlatVEnv V₁} {env₂ : FlatVEnv V₂} (hE : TrieEnvRel G₁ env₁ env₂) :
    TrieEnvRel G₂ env₁ env₂ := by
  intro lvl
  have hl := hE lvl
  cases h1 : env₁.find? lvl <;> cases h2 : env₂.find? lvl <;> rw [h1, h2] at hl
  · trivial
  · exact False.elim hl
  · exact False.elim hl
  · rcases hl with ⟨t, v₁, v₂, rfl, rfl, hm⟩
    exact ⟨t, v₁, v₂, rfl, rfl, hsub _ hm⟩

theorem insert {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {env₁ : FlatVEnv V₁} {env₂ : FlatVEnv V₂}
    (hE : TrieEnvRel G' env₁ env₂) (b : Nat) {t : Ty} {v₁ : V₁ t} {v₂ : V₂ t}
    (hm : ⟨t, v₁, v₂⟩ ∈ G') :
    TrieEnvRel G' (env₁.insert b ⟨t, v₁⟩) (env₂.insert b ⟨t, v₂⟩) := by
  intro lvl
  by_cases h : lvl = b
  · subst h; rw [Trie.find?_insert_self, Trie.find?_insert_self]
    exact ⟨t, v₁, v₂, rfl, rfl, hm⟩
  · rw [Trie.find?_insert_ne _ _ h, Trie.find?_insert_ne _ _ h]; exact hE lvl

private theorem insertTup_aux {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} :
    {ts : List Ty} → {xs₁ : Tup V₁ ts} → {xs₂ : Tup V₂ ts} →
    {env₁ : FlatVEnv V₁} → {env₂ : FlatVEnv V₂} → (b : Nat) →
    (∀ p ∈ Tup.zip xs₁ xs₂, p ∈ G') →
    TrieEnvRel G' env₁ env₂ →
    TrieEnvRel G' (flatEnvInsertTup env₁ b xs₁) (flatEnvInsertTup env₂ b xs₂)
  | [], (), (), _, _, _, _, hE => hE
  | _ :: _, (_, _), (_, _), _, _, b, hsub, hE =>
    insertTup_aux (b + 1) (fun _ hp => hsub _ (List.mem_cons_of_mem _ hp))
      (hE.insert b (hsub _ List.mem_cons_self))

theorem insertTup {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {env₁ : FlatVEnv V₁} {env₂ : FlatVEnv V₂}
    (hE : TrieEnvRel G' env₁ env₂) {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (b : Nat) :
    TrieEnvRel (Tup.zip xs₁ xs₂ ++ G')
      (flatEnvInsertTup env₁ b xs₁) (flatEnvInsertTup env₂ b xs₂) :=
  insertTup_aux b (fun _ hp => List.mem_append_left G' hp)
    (hE.weaken fun _ hp => List.mem_append_right _ hp)

theorem insert_fresh {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {env₁ : FlatVEnv V₁} {env₂ : FlatVEnv V₂}
    (hE : TrieEnvRel G' env₁ env₂) (b : Nat) {t : Ty} (v₁ : V₁ t) (v₂ : V₂ t) :
    TrieEnvRel (⟨t, v₁, v₂⟩ :: G') (env₁.insert b ⟨t, v₁⟩) (env₂.insert b ⟨t, v₂⟩) :=
  (hE.weaken fun _ hp => List.mem_cons_of_mem _ hp).insert b List.mem_cons_self

end TrieEnvRel

/-- Resolve a level-indexed operand `Arg K t` against a lexical `FlatVEnv V`. -/
@[expose] def flatEnvResolveArg {V : Ty → Type} (env : FlatVEnv V) {t : Ty} :
    Arg K t → Option (Arg V t)
  | .imm c => some (.imm c)
  | .var lvl =>
    match env.find? lvl with
    | some ⟨t', v⟩ => (castTy t' t v).map Arg.var
    | none => none

/-- Resolve a tuple of level-indexed operands against a lexical `FlatVEnv V`. -/
@[expose] def flatEnvResolveArgs {V : Ty → Type} (env : FlatVEnv V) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup (Arg V) ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match flatEnvResolveArg env a, flatEnvResolveArgs env as with
    | some a', some as' => some (a', as')
    | _, _ => none

theorem TrieEnvWp.resolveArg_wp {ρ : FEnv} {b : Nat} {env : FlatVEnv Val}
    (hE : TrieEnvWp ρ b env) {t : Ty} {a : Arg K t} {a' : Arg Val t}
    (h : flatEnvResolveArg env a = some a') :
    FKey.FLt b a ∧ a'.val = FKey.fev ρ a := by
  cases a with
  | imm c => cases h; exact ⟨trivial, rfl⟩
  | var lvl =>
    dsimp only [flatEnvResolveArg] at h
    cases hf : env.find? lvl with
    | none => rw [hf] at h; cases h
    | some p =>
      rcases p with ⟨t', v⟩
      rw [hf] at h; dsimp only at h
      cases hc : castTy t' t v with
      | none => rw [hc] at h; nomatch h
      | some v' =>
        rw [hc] at h; injection h with h
        subst h
        obtain ⟨rfl, rfl⟩ := castTy_some_eq hc
        obtain ⟨hlt, hev⟩ := hE lvl ⟨t', v⟩ hf
        exact ⟨hlt, hev.symm⟩

theorem TrieEnvRel.resolveArg_rel {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂}
    {env₁ : FlatVEnv V₁} {env₂ : FlatVEnv V₂} (hE : TrieEnvRel G' env₁ env₂)
    {t : Ty} (a : Arg K t) :
    ORel (ArgRel G' t) (flatEnvResolveArg env₁ a) (flatEnvResolveArg env₂ a) := by
  cases a with
  | imm c => exact .imm c
  | var lvl =>
    have hl := hE lvl
    dsimp only [flatEnvResolveArg]
    cases h1 : env₁.find? lvl <;> cases h2 : env₂.find? lvl <;> rw [h1, h2] at hl
    · trivial
    · exact False.elim hl
    · exact False.elim hl
    · rcases hl with ⟨t', v₁, v₂, rfl, rfl, hm⟩
      dsimp only
      have hcr := castTy_rel (G := G') (t' := t') (t := t) hm
      cases hc1 : castTy t' t v₁ <;> cases hc2 : castTy t' t v₂ <;> rw [hc1, hc2] at hcr
      · trivial
      · exact False.elim hcr
      · exact False.elim hcr
      · exact ArgRel.var hcr

theorem TrieEnvRel.resolveArgs_rel {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂}
    {env₁ : FlatVEnv V₁} {env₂ : FlatVEnv V₂} (hE : TrieEnvRel G' env₁ env₂) :
    {ts : List Ty} → (as : Tup (Arg K) ts) →
    ORel (TRel (ArgRel G')) (flatEnvResolveArgs env₁ as) (flatEnvResolveArgs env₂ as)
  | [], () => .nil
  | _ :: _, (a, as) => by
    have ha := hE.resolveArg_rel a
    have has := hE.resolveArgs_rel as
    dsimp only [flatEnvResolveArgs]
    cases h1 : flatEnvResolveArg env₁ a <;> cases h2 : flatEnvResolveArg env₂ a <;>
      rw [h1, h2] at ha <;> try exact False.elim ha
    · trivial
    · cases hs1 : flatEnvResolveArgs env₁ as <;> cases hs2 : flatEnvResolveArgs env₂ as <;>
        rw [hs1, hs2] at has <;> try exact False.elim has
      · trivial
      · exact .cons ha has

/-! ## 5. `OutLvlOk` & `InEValOk`: Output-Level & `OptFlatPlanKit` Input-`Trie` Invariants -/

/-- Well-scopedness of a level-indexed output operand `a` in `(Γ', outD)`. -/
@[expose] def OutArgOk (Γ' : List Ty) (outD : Nat) {t : Ty} (a : Arg K t) : Bool :=
  checkArg Γ' t (idxArg outD a)

theorem OutArgOk.ext {Γ' Γc : List Ty} (hExt : LvlExtends Γ' Γc) {t : Ty} {w : Arg K t}
    (hw : OutArgOk Γ' Γ'.length w = true) : OutArgOk Γc Γc.length w = true :=
  hExt.checkArg_idxArg hw

theorem OutArgOk.fresh_self (Γ' : List Ty) (t : Ty) :
    OutArgOk (t :: Γ') (Γ'.length + 1) (t := t) (.var Γ'.length) = true := by
  dsimp only [OutArgOk, idxArg]
  rw [ite_eq_left (Nat.lt_succ_self _), Nat.add_sub_cancel, Nat.sub_self]
  exact checkArg_var_of_listGet? rfl

/-- Well-scopedness of a tuple of output variable levels `ks : Tup K ts` in `Γ'`. -/
@[expose] def OutLvlOk (Γ' : List Ty) : {ts : List Ty} → Tup K ts → Prop
  | [], () => True
  | t :: _, (k, ks) => checkArg Γ' t (idxArg Γ'.length (.var k)) = true ∧ OutLvlOk Γ' ks

namespace OutLvlOk

theorem ext {Γ' Γc : List Ty} (hExt : LvlExtends Γ' Γc) :
    {ts : List Ty} → {ks : Tup K ts} → OutLvlOk Γ' ks → OutLvlOk Γc ks
  | [], (), _ => trivial
  | _ :: _, (_, _), ⟨h1, h2⟩ => ⟨hExt.checkArg_idxArg h1, ext hExt h2⟩

theorem of_pushTypes : (ts : List Ty) → (Γ : List Ty) →
    OutLvlOk (pushTypes ts Γ) (Tup.levels ts Γ.length)
  | [], _ => trivial
  | t :: ts, Γ =>
    ⟨(LvlExtends.pushTypes_right ts (t :: Γ)).checkArg_idxArg (OutArgOk.fresh_self Γ t),
     of_pushTypes ts (t :: Γ)⟩

theorem toArgTup_checkArgs {Γ' : List Ty} : {ts : List Ty} → {ks : Tup K ts} →
    OutLvlOk Γ' ks → checkArgs Γ' (idxArgs Γ'.length (toArgTup ks)) = true
  | [], (), _ => rfl
  | _ :: _, (_, _), ⟨h1, h2⟩ => by
    dsimp only [toArgTup, idxArgs, checkArgs]; rw [h1, toArgTup_checkArgs h2]; rfl

end OutLvlOk

/-- Syntactic input-depth `Trie` environment invariant parameterized by per-entry predicate `P`. -/
@[expose] def InETypeOk {W : Ty → Type} (P : ∀ (t : Ty), W t → Prop)
    (Γ : List Ty) (inVD : Nat) (inVE : Trie ((t : Ty) × W t)) : Prop :=
  Γ.length = inVD ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ w : W t, inVE.find? (inVD - 1 - idx) = some ⟨t, w⟩ ∧ P t w

namespace InETypeOk

theorem empty {W : Ty → Type} (P : ∀ (t : Ty), W t → Prop) :
    InETypeOk P [] 0 .empty :=
  ⟨rfl, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩

theorem mono {W : Ty → Type} {P₁ P₂ : ∀ (t : Ty), W t → Prop}
    (himp : ∀ {t} {w : W t}, P₁ t w → P₂ t w)
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)}
    (h : InETypeOk P₁ Γ inVD inVE) : InETypeOk P₂ Γ inVD inVE :=
  ⟨h.1, fun t idx hi hg => let ⟨w, hf, hp⟩ := h.2 t idx hi hg; ⟨w, hf, himp hp⟩⟩

theorem cons {W : Ty → Type} {P : ∀ (t : Ty), W t → Prop}
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)}
    (h : InETypeOk P Γ inVD inVE) {t : Ty} (w : W t) (hw : P t w) :
    InETypeOk P (t :: Γ) (inVD + 1) (inVE.insert inVD ⟨t, w⟩) := by
  refine ⟨by rw [List.length_cons, h.1], fun t' idx hi hg => ?_⟩
  cases idx with
  | zero =>
    dsimp only [listGet?] at hg; injection hg with hg; subst hg
    refine ⟨w, ?_, hw⟩
    rw [show inVD + 1 - 1 - 0 = inVD by omega, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hg; simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    obtain ⟨w', hf', hp'⟩ := h.2 t' i hi hg
    have hne : inVD - 1 - i ≠ inVD := by have := h.1; omega
    refine ⟨w', ?_, hp'⟩
    rwa [show inVD + 1 - 1 - (i + 1) = inVD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]

theorem insertTupEnv {W : Ty → Type} {P : ∀ (t : Ty), W t → Prop}
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)} :
    {ts : List Ty} → (ws : Tup W ts) →
    (∀ {t} (i : Member t ts), P t (ws.get i)) →
    InETypeOk P Γ inVD inVE →
    InETypeOk P (pushTypes ts Γ) (inVD + ts.length) (OptFlatPlanKit.insertTupEnv inVD inVE ws)
  | [], (), _, h => h
  | _ :: ts, (w, ws), hws, h => by
    dsimp only [pushTypes, OptFlatPlanKit.insertTupEnv]
    have h1 := insertTupEnv ws (fun i => hws (.there i)) (h.cons w (hws .here))
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using h1

theorem find_of_lt {W : Ty → Type} {P : ∀ (t : Ty), W t → Prop}
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)}
    (h : InETypeOk P Γ inVD inVE) {l : Nat} {t : Ty} {w : W t}
    (hl : l < inVD) (hf : inVE.find? l = some ⟨t, w⟩) : P t w := by
  have hlt : inVD - 1 - l < Γ.length := by rw [h.1]; omega
  obtain ⟨t', hg⟩ := listGet?_some_of_lt hlt
  obtain ⟨w', hf', hp'⟩ := h.2 t' (inVD - 1 - l) hlt hg
  rw [show inVD - 1 - (inVD - 1 - l) = l by omega, hf] at hf'
  cases hf'
  exact hp'

theorem lookupEnv_some {W : Ty → Type} {P : ∀ (t : Ty), W t → Prop}
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)}
    (h : InETypeOk P Γ inVD inVE) {t : Ty} {idx : Nat}
    (hc : checkArg Γ t (.var idx) = true) :
    ∃ w : W t, OptFlatPlanKit.lookupEnv inVD inVE t idx = some w ∧ P t w := by
  have hg := checkArg_var_iff.mp hc
  obtain ⟨w, hf, hp⟩ := h.2 t idx (listGet?_lt_length hg) hg
  exact ⟨w, by dsimp only [OptFlatPlanKit.lookupEnv]; rw [hf]; exact castTy_self t w, hp⟩

end InETypeOk

/-- Semantic input-depth `Trie` environment agreement relating `inVE` and runtime values `vs`. -/
@[expose] def InEValOk {W : Ty → Type} (R : ∀ (t : Ty), W t → Val t → Prop)
    (Γ : List Ty) (inVD : Nat) (inVE : Trie ((t : Ty) × W t))
    (vs : List ((t : Ty) × Val t)) : Prop :=
  Γ.length = inVD ∧ CtxTypes Γ vs ∧
  ∀ (t : Ty) (idx : Nat), idx < Γ.length → listGet? Γ idx = some t →
    ∃ (w : W t) (v : Val t),
      inVE.find? (inVD - 1 - idx) = some ⟨t, w⟩ ∧ lookupV vs t idx = some v ∧ R t w v

namespace InEValOk

theorem empty {W : Ty → Type} (R : ∀ (t : Ty), W t → Val t → Prop) :
    InEValOk R [] 0 .empty [] :=
  ⟨rfl, .nil, fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩

theorem toTypeOk {W : Ty → Type} {R : ∀ (t : Ty), W t → Val t → Prop}
    {P : ∀ (t : Ty), W t → Prop} (himp : ∀ {t w v}, R t w v → P t w)
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)} {vs : List ((t : Ty) × Val t)}
    (h : InEValOk R Γ inVD inVE vs) : InETypeOk P Γ inVD inVE :=
  ⟨h.1, fun t idx hi hg => let ⟨w, _, hf, _, hr⟩ := h.2.2 t idx hi hg; ⟨w, hf, himp hr⟩⟩

theorem mono {W : Ty → Type} {R₁ R₂ : ∀ (t : Ty), W t → Val t → Prop}
    (himp : ∀ {t w v}, R₁ t w v → R₂ t w v)
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)} {vs : List ((t : Ty) × Val t)}
    (h : InEValOk R₁ Γ inVD inVE vs) : InEValOk R₂ Γ inVD inVE vs :=
  ⟨h.1, h.2.1, fun t idx hi hg =>
    let ⟨w, v, hf, hl, hr⟩ := h.2.2 t idx hi hg; ⟨w, v, hf, hl, himp hr⟩⟩

theorem cons {W : Ty → Type} {R : ∀ (t : Ty), W t → Val t → Prop}
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)} {vs : List ((t : Ty) × Val t)}
    (h : InEValOk R Γ inVD inVE vs) {t : Ty} (w : W t) (v : Val t) (hr : R t w v) :
    InEValOk R (t :: Γ) (inVD + 1) (inVE.insert inVD ⟨t, w⟩) (⟨t, v⟩ :: vs) := by
  refine ⟨by rw [List.length_cons, h.1], .cons h.2.1, fun t' idx hi hg => ?_⟩
  cases idx with
  | zero =>
    dsimp only [listGet?] at hg; injection hg with hg; subst hg
    refine ⟨w, v, ?_, lookupV_cons_zero v vs, hr⟩
    rw [show inVD + 1 - 1 - 0 = inVD by omega, Trie.find?_insert_self]
  | succ i =>
    dsimp only [listGet?] at hg; simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    obtain ⟨w', v', hf', hl', hr'⟩ := h.2.2 t' i hi hg
    have hne : inVD - 1 - i ≠ inVD := by have := h.1; omega
    refine ⟨w', v', ?_, hl', hr'⟩
    rwa [show inVD + 1 - 1 - (i + 1) = inVD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]

theorem insertTupEnv {W : Ty → Type} {R : ∀ (t : Ty), W t → Val t → Prop}
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)} {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → (ws : Tup W ts) → (xs : Tup Val ts) →
    TRel R ws xs → InEValOk R Γ inVD inVE vs →
    InEValOk R (pushTypes ts Γ) (inVD + ts.length) (OptFlatPlanKit.insertTupEnv inVD inVE ws)
      (pushTup xs vs)
  | [], (), (), .nil, h => h
  | _ :: ts, (w, ws), (x, xs), .cons hr hrs, h => by
    dsimp only [pushTypes, pushTup, OptFlatPlanKit.insertTupEnv]
    have h1 := insertTupEnv ws xs hrs (h.cons w x hr)
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using h1

theorem resolveEnvArg_some {W : Ty → Type} {R : ∀ (t : Ty), W t → Val t → Prop}
    {Γ : List Ty} {inVD : Nat} {inVE : Trie ((t : Ty) × W t)} {vs : List ((t : Ty) × Val t)}
    (h : InEValOk R Γ inVD inVE vs) {t : Ty} {idx : Nat} {v : Val t}
    (hc : checkArg Γ t (.var idx) = true) (hl : lookupV vs t idx = some v)
    (dflt : ∀ t, Arg W t := fun _ => .imm default) :
    ∃ w : W t, OptFlatPlanKit.resolveEnvArg inVD inVE (.var idx) dflt = .var w ∧ R t w v := by
  have hg := checkArg_var_iff.mp hc
  obtain ⟨w, v', hf, hl', hr⟩ := h.2.2 t idx (listGet?_lt_length hg) hg
  rw [hl] at hl'; injection hl' with heq; subst heq
  refine ⟨w, ?_, hr⟩
  dsimp only [OptFlatPlanKit.resolveEnvArg, OptFlatPlanKit.lookupEnv]
  rw [hf]; dsimp only; rw [castTy_self]

end InEValOk

end PassFlatKit

end LeanQbe.T
