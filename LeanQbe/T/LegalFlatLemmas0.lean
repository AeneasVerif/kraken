module

public import LeanQbe.T.LegalFlat
public import LeanQbe.T.FlatDirectLemmas
public import LeanQbe.T.MainLemmas

/-!
# Helper Lemmas for `LegalFlat` Simulation (`LegalFlatLemmas0`)

Context relations and congruence/tree-projection helpers supporting `legalFlat_eq` in
`LeanQbe.T.LegalFlatLemmas`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Simulation proof (`legalFlat_eq`) -/

theorem beq_false_ne {n m : Nat} (h : n ≠ m) : (n == m) = false := by
  simp [h]

theorem directScalarTy_spec {lt : LegalTarget} {t : Ty}
    (h : isDirectScalarTy lt t = true) : lt.legalTys t = [t] := by
  cases t with
  | bool => rfl
  | bits n =>
    dsimp only [isDirectScalarTy] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [LegalTarget.legalTys, h.2]
  | float _ => rfl
  | pair _ _ => cases h

theorem directScalarTy_sig_spec {lt : LegalTarget} :
    ∀ {ts : List Ty}, ts.all (isDirectScalarTy lt) = true → lt.legalSig ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    dsimp only [LegalTarget.legalSig]
    rw [directScalarTy_spec h.1, directScalarTy_sig_spec h.2]; rfl

theorem directScalarTy_sig_map_spec {lt : LegalTarget} :
    ∀ {sig : List (List Ty)}, sig.all (·.all (isDirectScalarTy lt)) = true →
      sig.map lt.legalSig = sig
  | [], _ => rfl
  | ts :: sig, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, directScalarTy_sig_spec h.1, directScalarTy_sig_map_spec h.2]

theorem directBits_parts {lt : LegalTarget} {n : Nat}
    (h : isDirectScalarTy lt (.bits n) = true) :
    0 < n ∧ n ∈ lt.bitWidths ∧ lt.widenWidth n = n := by
  dsimp only [isDirectScalarTy] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem keepsPacked_of_legalTys_pair {lt : LegalTarget} {a b : Ty}
    (h : lt.legalTys (.pair a b) = [.pair a b]) :
    lt.keepsPacked (.pair a b) = true := by
  by_cases hp : lt.keepsPacked (.pair a b) = true
  · exact hp
  · exfalso
    have hf := Bool.eq_false_iff.mpr hp
    have hlen := congrArg List.length h
    simp only [LegalTarget.legalTys, hf, Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_singleton] at hlen
    have ha := legalTys_length_ge_one lt a
    have hb := legalTys_length_ge_one lt b
    omega

private theorem setWidth_tup_heq {V : Ty → Type} {m n : Nat} (h : m = n) (c : BitVec n) :
    HEq (show Tup (Arg V) [.bits m] from (.imm (c.setWidth m), ()))
        (show Tup (Arg V) [.bits n] from (.imm c, ())) := by
  subst h; simp [BitVec.setWidth_eq]

private theorem encodeImm_heq {lt : LegalTarget} {V : Ty → Type} {t : Ty}
    (ht : lt.legalTys t = [t]) (c : Val t) :
    HEq (encodeImm (V := V) lt t c) (show Tup (Arg V) [t] from (.imm c, ())) := by
  cases t with
  | bool => exact HEq.rfl
  | bits n =>
    simp only [LegalTarget.legalTys, List.cons.injEq, Ty.bits.injEq, and_true] at ht
    dsimp only [encodeImm]
    exact setWidth_tup_heq ht c
  | float _ => exact HEq.rfl
  | pair a b =>
    have hp := keepsPacked_of_legalTys_pair ht
    dsimp only [encodeImm]
    rw [dite_eq_left hp]; dsimp only [tupToPacked]
    exact cast_heq _ _

private theorem tupAppend_heq {α : Type} {f : α → Type} :
    {a a' b b' : List α} → (ha : a = a') → (hb : b = b') →
    {x : Tup f a} → {x' : Tup f a'} → {y : Tup f b} → {y' : Tup f b'} →
    HEq x x' → HEq y y' → HEq (tupAppend x y) (tupAppend x' y')
  | _, _, _, _, rfl, rfl, _, _, _, _, hx, hy => by
    cases eq_of_heq hx; cases eq_of_heq hy; exact HEq.rfl

private theorem tupAppend_heq_right {α : Type} {f : α → Type} {a b b' : List α} (x : Tup f a)
    (hb : b = b') {y : Tup f b} {y' : Tup f b'} (hy : HEq y y') :
    HEq (tupAppend x y) (tupAppend x y') :=
  tupAppend_heq rfl hb HEq.rfl hy

theorem tupAppend_nil_heq {α : Type} {f : α → Type} :
    {ts : List α} → (xs : Tup f ts) → HEq (tupAppend xs (bs := []) ()) xs
  | [], () => HEq.rfl
  | _ :: _, (x, xs) => by
    have ih := tupAppend_nil_heq xs
    dsimp only [tupAppend]
    have hcons : ∀ {a : α} {as bs : List α} (h : as = bs) (x : f a)
        {u : Tup f as} {v : Tup f bs},
        HEq u v → HEq (show Tup f (a :: as) from (x, u)) (show Tup f (a :: bs) from (x, v)) :=
      fun h x _ _ huv => by subst h; cases eq_of_heq huv; exact HEq.rfl
    exact hcons (List.append_nil _) x ih

private theorem tupSplit_heq {α : Type} {f : α → Type} :
    {a a' b b' : List α} → (ha : a = a') → (hb : b = b') →
    {xy : Tup f (a ++ b)} → {xs : Tup f a'} → {ys : Tup f b'} →
    HEq xy (tupAppend xs ys) →
    HEq (tupSplit xy).1 xs ∧ HEq (tupSplit xy).2 ys
  | [], [], _, _, rfl, rfl, _, (), _, h => by
    cases eq_of_heq h; exact ⟨HEq.rfl, HEq.rfl⟩
  | _ :: a, _ :: _, _, _, rfl, rfl, (z, rest), (x, xs), ys, h => by
    dsimp only [tupAppend] at h
    have h0 : z = x ∧ HEq rest (tupAppend xs ys) := by
      cases eq_of_heq h; exact ⟨rfl, HEq.rfl⟩
    have ih := tupSplit_heq (a := a) rfl rfl h0.2
    dsimp only [tupSplit]
    cases h0.1
    refine ⟨?_, ih.2⟩
    cases eq_of_heq ih.1; exact HEq.rfl

private theorem tupAppend_split_heq {α : Type} {f : α → Type}
    {a a' b b' : List α} (ha : a = a') (hb : b = b')
    {x : Tup f a} {y : Tup f b} {x' : Tup f a'} {y' : Tup f b'}
    (h : HEq (tupAppend x y) (tupAppend x' y')) :
    HEq x x' ∧ HEq y y' := by
  subst ha; subst hb
  induction a with
  | nil =>
    rcases x with ⟨⟩; rcases x' with ⟨⟩
    cases eq_of_heq h; exact ⟨HEq.rfl, HEq.rfl⟩
  | cons _ _ ih =>
    rcases x with ⟨v, x⟩; rcases x' with ⟨v', x'⟩
    dsimp only [tupAppend] at h
    have heq := eq_of_heq h
    have hv : v = v' := (Prod.mk.inj heq).1
    have hr : HEq (tupAppend x y) (tupAppend x' y') := heq_of_eq (Prod.mk.inj heq).2
    have ihr := ih hr
    cases hv
    refine ⟨?_, ihr.2⟩
    cases eq_of_heq ihr.1; exact HEq.rfl

theorem heq_of_eq1 {α : Type _} {β : α → Type _} (f : (x : α) → β x)
    {a b : α} (h : a = b) : HEq (f a) (f b) := by
  subst h; exact HEq.rfl

theorem heq_of_eq2 {α γ : Type _} {β : α → γ → Type _} (f : (x : α) → (y : γ) → β x y)
    {a₁ a₂ : α} {b₁ b₂ : γ} (ha : a₁ = a₂) (hb : b₁ = b₂) : HEq (f a₁ b₁) (f a₂ b₂) := by
  subst ha; subst hb; exact HEq.rfl

theorem var_bits_heq {V : Ty → Type} {w n : Nat} (hw : w = n)
    {r₁ : V (.bits w)} {r₂ : V (.bits n)} (hr : HEq r₁ r₂) :
    HEq (@Arg.var V (.bits w) r₁) (@Arg.var V (.bits n) r₂) := by
  subst hw; cases eq_of_heq hr; exact HEq.rfl

theorem tup1_heq {α : Type} {f : α → Type} {a b : α} (hab : a = b)
    {xs : Tup f [a]} {y : f b} (h : HEq xs (show Tup f [b] from (y, ()))) :
    HEq xs.1 y := by
  subst hab; cases eq_of_heq h; exact HEq.rfl

theorem tup1_list_heq {α : Type} {f : α → Type} {a b : α} (hl : [a] = [b])
    {xs : Tup f [a]} {y : f b} (h : HEq xs (show Tup f [b] from (y, ()))) :
    HEq xs.1 y :=
  tup1_heq (List.cons.inj hl).1 h

private theorem tup1_cast_heq {α : Type} {f : α → Type} {l : List α} {b : α}
    (hl : l = [b]) {xs : Tup f l} {y : f b} (h : HEq xs (show Tup f [b] from (y, ()))) :
    HEq (cast (congrArg (Tup f) hl) xs).1 y := by
  subst hl; cases eq_of_heq h; exact HEq.rfl

private theorem varsTup_single_heq {V : Ty → Type} {u : List Ty} {t : Ty}
    (h : u = [t]) {xs : Tup V u} {x : V t}
    (hx : HEq xs (show Tup V [t] from (x, ()))) :
    HEq (varsTup xs) (show Tup (Arg V) [t] from (.var x, ())) := by
  subst h; cases eq_of_heq hx; exact HEq.rfl

theorem single_tup_heq {α : Type} {f : α → Type} {a b : α} (hab : a = b)
    {x : f a} {y : f b} (h : HEq x y) :
    HEq (show Tup f [a] from (x, ())) (show Tup f [b] from (y, ())) := by
  subst hab; cases eq_of_heq h; exact HEq.rfl

theorem pair_tup_heq {α : Type} {f : α → Type} {a₁ a₂ b₁ b₂ : α}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    {x₁ : f a₁} {x₂ : f a₂} {y₁ : f b₁} {y₂ : f b₂} (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    HEq (show Tup f [a₁, b₁] from (x₁, y₁, ())) (show Tup f [a₂, b₂] from (x₂, y₂, ())) := by
  subst ha; subst hb; cases eq_of_heq hx; cases eq_of_heq hy; exact HEq.rfl

theorem triple_tup_heq {α : Type} {f : α → Type} {a₁ a₂ b₁ b₂ c₁ c₂ : α}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {x₁ : f a₁} {x₂ : f a₂} {y₁ : f b₁} {y₂ : f b₂} {z₁ : f c₁} {z₂ : f c₂}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (hz : HEq z₁ z₂) :
    HEq (show Tup f [a₁, b₁, c₁] from (x₁, y₁, z₁, ()))
        (show Tup f [a₂, b₂, c₂] from (x₂, y₂, z₂, ())) := by
  subst ha; subst hb; subst hc
  cases eq_of_heq hx; cases eq_of_heq hy; cases eq_of_heq hz; exact HEq.rfl

inductive DirectTupRel (lt : LegalTarget) (V : Ty → Type) :
    {ts : List Ty} → Tup (LVar lt V) ts → Tup V ts → Prop
  | nil : DirectTupRel lt V (ts := []) () ()
  | cons {t : Ty} {ts : List Ty} {v₁ : LVar lt V t} {xs₁ : Tup (LVar lt V) ts}
      {v₂ : V t} {xs₂ : Tup V ts} :
      (∀ (_ : lt.legalTys t = [t]), HEq v₁ (show Tup (Arg V) [t] from (.var v₂, ()))) →
      DirectTupRel lt V xs₁ xs₂ →
      DirectTupRel lt V (ts := t :: ts) (v₁, xs₁) (v₂, xs₂)

theorem DirectTupRel.single {lt : LegalTarget} {V : Ty → Type} {t : Ty}
    {v₁ : LVar lt V t} {v₂ : V t}
    (h : ∀ (_ : lt.legalTys t = [t]), HEq v₁ (show Tup (Arg V) [t] from (.var v₂, ()))) :
    DirectTupRel lt V (ts := [t]) (v₁, ()) (v₂, ()) :=
  .cons h .nil

inductive DirectValCtx (lt : LegalTarget) (V : Ty → Type) :
    List Ty → List ((t : Ty) × LVar lt V t) → List ((t : Ty) × V t) → Prop
  | nil : DirectValCtx lt V [] [] []
  | cons {t : Ty} {Γ : List Ty} {v₁ : LVar lt V t} {vs₁ : List ((t : Ty) × LVar lt V t)}
      {v₂ : V t} {vs₂ : List ((t : Ty) × V t)} :
      (∀ (_ : lt.legalTys t = [t]), HEq v₁ (show Tup (Arg V) [t] from (.var v₂, ()))) →
      DirectValCtx lt V Γ vs₁ vs₂ →
      DirectValCtx lt V (t :: Γ) (⟨t, v₁⟩ :: vs₁) (⟨t, v₂⟩ :: vs₂)

theorem DirectValCtx.push {lt : LegalTarget} {V : Ty → Type} :
    {ts : List Ty} → {xs₁ : Tup (LVar lt V) ts} → {xs₂ : Tup V ts} →
    DirectTupRel lt V xs₁ xs₂ →
    {Γ : List Ty} → {vs₁ : List ((t : Ty) × LVar lt V t)} → {vs₂ : List ((t : Ty) × V t)} →
    DirectValCtx lt V Γ vs₁ vs₂ →
    DirectValCtx lt V (pushTypes ts Γ) (pushTup xs₁ vs₁) (pushTup xs₂ vs₂)
  | [], (), (), .nil, _, _, _, h => h
  | _ :: _, (_, _), (_, _), .cons hv hr, _, _, _, h =>
    DirectValCtx.push hr (.cons hv h)

theorem DirectValCtx.push_splitParams {lt : LegalTarget} {V : Ty → Type} :
    {ts : List Ty} → (hts : lt.legalSig ts = ts) →
    {xs₁ : Tup V (lt.legalSig ts)} → {xs₂ : Tup V ts} → HEq xs₁ xs₂ →
    {Γ : List Ty} → {vs₁ : List ((t : Ty) × LVar lt V t)} → {vs₂ : List ((t : Ty) × V t)} →
    DirectValCtx lt V Γ vs₁ vs₂ →
    DirectValCtx lt V (pushTypes ts Γ)
      (pushTup (splitParams lt ts xs₁) vs₁) (pushTup xs₂ vs₂)
  | [], _, _, (), _, _, _, _, h => h
  | t :: ts, hts, xs₁, (x₂, xs₂), hheq, Γ, vs₁, vs₂, h => by
    obtain ⟨ht, hts'⟩ := legalSig_eq_cons_iff hts
    have happ : HEq xs₁ (tupAppend (as := [t]) (bs := ts) (x₂, ()) xs₂) := hheq
    obtain ⟨hx1, hx2⟩ := tupSplit_heq (a := lt.legalTys t) (a' := [t]) ht hts' happ
    dsimp only [splitParams, pushTup, pushTypes]
    exact DirectValCtx.push_splitParams hts' hx2 (.cons (fun h' => varsTup_single_heq h' hx1) h)

inductive DirectLabCtx (lt : LegalTarget) (L : List Ty → Type) :
    List (List Ty) → List ((ts : List Ty) × LLab lt L ts) → List ((ts : List Ty) × L ts) → Prop
  | nil : DirectLabCtx lt L [] [] []
  | cons {ts : List Ty} {Δ : List (List Ty)}
      {l₁ : LLab lt L ts} {ls₁ : List ((ts : List Ty) × LLab lt L ts)}
      {l₂ : L ts} {ls₂ : List ((ts : List Ty) × L ts)} :
      (∀ (_ : lt.legalSig ts = ts), HEq l₁ l₂) →
      DirectLabCtx lt L Δ ls₁ ls₂ →
      DirectLabCtx lt L (ts :: Δ) (⟨ts, l₁⟩ :: ls₁) (⟨ts, l₂⟩ :: ls₂)

private theorem tupLab_split_heq {L : List Ty → Type} :
    {a a' : List Ty} → {b b' : List (List Ty)} → a = a' → b = b' →
    {j₁ : L a} → {Js₁ : Tup L b} → {j₂ : L a'} → {Js₂ : Tup L b'} →
    HEq (show Tup L (a :: b) from (j₁, Js₁)) (show Tup L (a' :: b') from (j₂, Js₂)) →
    HEq j₁ j₂ ∧ HEq Js₁ Js₂
  | _, _, _, _, rfl, rfl, _, _, _, _, h => by cases eq_of_heq h; exact ⟨HEq.rfl, HEq.rfl⟩

theorem DirectLabCtx.push_tupLiftMap {lt : LegalTarget} {L : List Ty → Type} :
    {sig : List (List Ty)} → (hsig : sig.map lt.legalSig = sig) →
    {Js₁ : Tup L (sig.map lt.legalSig)} → {Js₂ : Tup L sig} → HEq Js₁ Js₂ →
    {Δ : List (List Ty)} → {ls₁ : List ((ts : List Ty) × LLab lt L ts)} →
    {ls₂ : List ((ts : List Ty) × L ts)} →
    DirectLabCtx lt L Δ ls₁ ls₂ →
    DirectLabCtx lt L (pushTypes sig Δ)
      (pushTup (tupLiftMap lt.legalSig L Js₁) ls₁) (pushTup Js₂ ls₂)
  | [], _, _, _, _, _, _, _, h => h
  | ts :: sig, hsig, (j₁, Js₁), (j₂, Js₂), hheq, Δ, ls₁, ls₂, h => by
    simp only [List.map_cons, List.cons.injEq] at hsig
    have hj := tupLab_split_heq hsig.1 hsig.2 hheq
    dsimp only [tupLiftMap, pushTup, pushTypes]
    exact DirectLabCtx.push_tupLiftMap hsig.2 hj.2 (.cons (fun _ => hj.1) h)

private theorem directValCtx_lookupV {lt : LegalTarget} {V : Ty → Type} :
    {Γ : List Ty} → {vs₁ : List ((t : Ty) × LVar lt V t)} → {vs₂ : List ((t : Ty) × V t)} →
    DirectValCtx lt V Γ vs₁ vs₂ → {t : Ty} → (idx : Nat) →
    checkArg Γ t (.var idx) = true →
    ∃ v₁ v₂, lookupV vs₁ t idx = some v₁ ∧ lookupV vs₂ t idx = some v₂ ∧
      (∀ (_ : lt.legalTys t = [t]), HEq v₁ (show Tup (Arg V) [t] from (.var v₂, ())))
  | [], [], [], .nil, _, idx, hc => by cases idx <;> cases hc
  | t' :: _, ⟨_, v₁⟩ :: _, ⟨_, v₂⟩ :: _, .cons hv _, t, 0, hc => by
    dsimp only [checkArg, listGet?] at hc
    cases hdec : tyDecEq t' t with
    | isFalse _ => simp [hdec] at hc
    | isTrue heq =>
      subst heq
      dsimp only [lookupV, listGet?]
      rw [PassFlatKit.castTy_self, PassFlatKit.castTy_self]
      exact ⟨v₁, v₂, rfl, rfl, hv⟩
  | _ :: _, _ :: _, _ :: _, .cons _ hrest, t, idx + 1, hc =>
    directValCtx_lookupV hrest idx hc

theorem directValCtx_denoteArg {lt : LegalTarget} {V : Ty → Type}
    {Γ : List Ty} {vs₁ : List ((t : Ty) × LVar lt V t)} {vs₂ : List ((t : Ty) × V t)}
    (hvs : DirectValCtx lt V Γ vs₁ vs₂) {t : Ty} (a : Arg K t)
    (hc : checkArg Γ t a = true) :
    ∃ a₁ a₂, denoteArg vs₁ a = some a₁ ∧ denoteArg vs₂ a = some a₂ ∧
      (∀ (_ : lt.legalTys t = [t]), HEq (legalArg lt a₁) (show Tup (Arg V) [t] from (a₂, ()))) := by
  cases a with
  | imm c => exact ⟨.imm c, .imm c, rfl, rfl, fun ht => encodeImm_heq ht c⟩
  | var idx =>
    obtain ⟨v₁, v₂, h1, h2, hv⟩ := directValCtx_lookupV hvs idx hc
    refine ⟨.var v₁, .var v₂, ?_, ?_, hv⟩
    · dsimp only [denoteArg]; rw [h1]
    · dsimp only [denoteArg]; rw [h2]

theorem directValCtx_denoteArgs {lt : LegalTarget} {V : Ty → Type}
    {Γ : List Ty} {vs₁ : List ((t : Ty) × LVar lt V t)} {vs₂ : List ((t : Ty) × V t)}
    (hvs : DirectValCtx lt V Γ vs₁ vs₂) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → checkArgs Γ args = true →
    ∃ args₁ args₂, denoteArgs vs₁ args = some args₁ ∧ denoteArgs vs₂ args = some args₂ ∧
      (∀ (_ : lt.legalSig ts = ts), HEq (joinArgs lt args₁) args₂)
  | [], (), _ => ⟨(), (), rfl, rfl, fun _ => HEq.rfl⟩
  | _ :: _, (a, as), hc => by
    dsimp only [checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨a₁, a₂, ha1, ha2, ha⟩ := directValCtx_denoteArg hvs a hc.1
    obtain ⟨as₁, as₂, has1, has2, has⟩ := directValCtx_denoteArgs hvs as hc.2
    refine ⟨(a₁, as₁), (a₂, as₂), ?_, ?_, fun hts => ?_⟩
    · dsimp only [denoteArgs]; rw [ha1, has1]
    · dsimp only [denoteArgs]; rw [ha2, has2]
    · obtain ⟨ht, hts'⟩ := legalSig_eq_cons_iff hts
      dsimp only [joinArgs]
      exact tupAppend_heq ht hts' (ha ht) (has hts')

theorem directLabCtx_lookupL {lt : LegalTarget} {L : List Ty → Type} :
    {Δ : List (List Ty)} → {ls₁ : List ((ts : List Ty) × LLab lt L ts)} →
    {ls₂ : List ((ts : List Ty) × L ts)} →
    DirectLabCtx lt L Δ ls₁ ls₂ → {ts : List Ty} → (j : Nat) →
    (match listGet? Δ j with
     | some ts' => match listTyDecEq ts' ts with | isTrue _ => true | isFalse _ => false
     | none => false) = true →
    ∃ l₁ l₂, lookupL ls₁ ts j = some l₁ ∧ lookupL ls₂ ts j = some l₂ ∧
      (∀ (_ : lt.legalSig ts = ts), HEq l₁ l₂)
  | [], [], [], .nil, _, j, hc => by cases j <;> cases hc
  | ts' :: _, ⟨_, l₁⟩ :: _, ⟨_, l₂⟩ :: _, .cons hl _, ts, 0, hc => by
    dsimp only [listGet?] at hc
    cases hdec : listTyDecEq ts' ts with
    | isFalse _ => simp [hdec] at hc
    | isTrue heq =>
      subst heq
      dsimp only [lookupL, listGet?]
      rw [PassFlatKit.castListTy_self, PassFlatKit.castListTy_self]
      exact ⟨l₁, l₂, rfl, rfl, hl⟩
  | _ :: _, _ :: _, _ :: _, .cons _ hrest, ts, j + 1, hc =>
    directLabCtx_lookupL hrest j hc

theorem expr_let_gen_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {sig₁ sig₂ ts₁ ts₂ : List Ty}
    (hsig : sig₁ = sig₂) (hts : ts₁ = ts₂)
    {code₁ : OpCode sig₁ ts₁} {code₂ : OpCode sig₂ ts₂} (hcode : HEq code₁ code₂)
    {args₁ : Tup (Arg V) sig₁} {args₂ : Tup (Arg V) sig₂} (hargs : HEq args₁ args₂)
    {k₁ : Tup V ts₁ → Expr V L rs₁} {k₂ : Tup V ts₂ → Expr V L rs₂}
    (hk : ∀ xs₁ xs₂, HEq xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (Expr.let_ ⟨code₁, args₁⟩ k₁) (Expr.let_ ⟨code₂, args₂⟩ k₂) := by
  subst hrs; subst hsig; subst hts
  cases eq_of_heq hcode
  cases eq_of_heq hargs
  have : k₁ = k₂ := funext fun xs => eq_of_heq (hk xs xs HEq.rfl)
  subst this
  exact HEq.rfl

theorem expr_roAddr_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (sym : Sym)
    {k₁ : V i64 → Expr V L rs₁} {k₂ : V i64 → Expr V L rs₂}
    (hk : ∀ v₁ v₂, v₁ = v₂ → HEq (k₁ v₁) (k₂ v₂)) :
    HEq (Expr.roAddr sym k₁) (Expr.roAddr sym k₂) := by
  subst hrs
  have : k₁ = k₂ := funext fun v => eq_of_heq (hk v v rfl)
  subst this
  exact HEq.rfl

theorem expr_fnAddr_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (sym : Sym)
    {k₁ : V i64 → Expr V L rs₁} {k₂ : V i64 → Expr V L rs₂}
    (hk : ∀ v₁ v₂, v₁ = v₂ → HEq (k₁ v₁) (k₂ v₂)) :
    HEq (Expr.fnAddr sym k₁) (Expr.fnAddr sym k₂) := by
  subst hrs
  have : k₁ = k₂ := funext fun v => eq_of_heq (hk v v rfl)
  subst this
  exact HEq.rfl

theorem expr_load_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {t₁ t₂ : Ty} (ht : t₁ = t₂)
    {a₁ a₂ : Arg V i64} (ha : a₁ = a₂)
    {k₁ : V t₁ → Expr V L rs₁} {k₂ : V t₂ → Expr V L rs₂}
    (hk : ∀ v₁ v₂, HEq v₁ v₂ → HEq (k₁ v₁) (k₂ v₂)) :
    HEq (Expr.load t₁ a₁ k₁) (Expr.load t₂ a₂ k₂) := by
  subst hrs; subst ht; subst ha
  have : k₁ = k₂ := funext fun v => eq_of_heq (hk v v HEq.rfl)
  subst this
  exact HEq.rfl

theorem expr_store_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {t₁ t₂ : Ty} (ht : t₁ = t₂)
    {v₁ : Arg V t₁} {v₂ : Arg V t₂} (hv : HEq v₁ v₂)
    {a₁ a₂ : Arg V i64} (ha : a₁ = a₂)
    {k₁ : Expr V L rs₁} {k₂ : Expr V L rs₂} (hk : HEq k₁ k₂) :
    HEq (Expr.store v₁ a₁ k₁) (Expr.store v₂ a₂ k₂) := by
  subst hrs; subst ht; subst ha
  cases eq_of_heq hv; cases eq_of_heq hk; exact HEq.rfl

theorem expr_call_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (f : Sym)
    {as₁ as₂ bs₁ bs₂ : List Ty} {hint : InlineHint} (has : as₁ = as₂) (hbs : bs₁ = bs₂)
    {args₁ : Tup (Arg V) as₁} {args₂ : Tup (Arg V) as₂} (hargs : HEq args₁ args₂)
    {k₁ : Tup V bs₁ → Expr V L rs₁} {k₂ : Tup V bs₂ → Expr V L rs₂}
    (hk : ∀ xs₁ xs₂, HEq xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (Expr.call f (as := as₁) (bs := bs₁) (hint := hint) args₁ k₁)
        (Expr.call f (as := as₂) (bs := bs₂) (hint := hint) args₂ k₂) := by
  subst hrs; subst has; subst hbs
  cases eq_of_heq hargs
  have : k₁ = k₂ := funext fun xs => eq_of_heq (hk xs xs HEq.rfl)
  subst this
  exact HEq.rfl

theorem expr_callTable_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (tbl : CallTable)
    {as₁ as₂ bs₁ bs₂ : List Ty} (has : as₁ = as₂) (hbs : bs₁ = bs₂)
    {idx₁ idx₂ : Arg V i32} (hidx : idx₁ = idx₂)
    {args₁ : Tup (Arg V) as₁} {args₂ : Tup (Arg V) as₂} (hargs : HEq args₁ args₂)
    {k₁ : Tup V bs₁ → Expr V L rs₁} {k₂ : Tup V bs₂ → Expr V L rs₂}
    (hk : ∀ xs₁ xs₂, HEq xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (Expr.callTable tbl (as := as₁) (bs := bs₁) idx₁ args₁ k₁)
        (Expr.callTable tbl (as := as₂) (bs := bs₂) idx₂ args₂ k₂) := by
  subst hrs; subst has; subst hbs; subst hidx
  cases eq_of_heq hargs
  have : k₁ = k₂ := funext fun xs => eq_of_heq (hk xs xs HEq.rfl)
  subst this
  exact HEq.rfl

theorem expr_callInd_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂)
    {as₁ as₂ bs₁ bs₂ : List Ty} (has : as₁ = as₂) (hbs : bs₁ = bs₂)
    {fn₁ fn₂ : Arg V i64} (hfn : fn₁ = fn₂)
    {args₁ : Tup (Arg V) as₁} {args₂ : Tup (Arg V) as₂} (hargs : HEq args₁ args₂)
    {k₁ : Tup V bs₁ → Expr V L rs₁} {k₂ : Tup V bs₂ → Expr V L rs₂}
    (hk : ∀ xs₁ xs₂, HEq xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (Expr.callInd (as := as₁) (bs := bs₁) fn₁ args₁ k₁)
        (Expr.callInd (as := as₂) (bs := bs₂) fn₂ args₂ k₂) := by
  subst hrs; subst has; subst hbs; subst hfn
  cases eq_of_heq hargs
  have : k₁ = k₂ := funext fun xs => eq_of_heq (hk xs xs HEq.rfl)
  subst this
  exact HEq.rfl

theorem expr_stackalloc_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (size align : Nat)
    {ts₁ ts₂ : List Ty} (hts : ts₁ = ts₂)
    {b₁ : V i64 → L ts₁ → Expr V L rs₁} {b₂ : V i64 → L ts₂ → Expr V L rs₂}
    (hb : ∀ p d₁ d₂, HEq d₁ d₂ → HEq (b₁ p d₁) (b₂ p d₂))
    {k₁ : Tup V ts₁ → Expr V L rs₁} {k₂ : Tup V ts₂ → Expr V L rs₂}
    (hk : ∀ xs₁ xs₂, HEq xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (Expr.stackalloc size align (ts := ts₁) b₁ k₁)
        (Expr.stackalloc size align (ts := ts₂) b₂ k₂) := by
  subst hrs; subst hts
  have hb' : b₁ = b₂ := funext fun p => funext fun d => eq_of_heq (hb p d d HEq.rfl)
  have hk' : k₁ = k₂ := funext fun xs => eq_of_heq (hk xs xs HEq.rfl)
  subst hb'; subst hk'
  exact HEq.rfl

theorem expr_jnz_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {c₁ c₂ : Arg V .bool} (hc : c₁ = c₂)
    {t₁ : Expr V L rs₁} {t₂ : Expr V L rs₂} (ht : HEq t₁ t₂)
    {e₁ : Expr V L rs₁} {e₂ : Expr V L rs₂} (he : HEq e₁ e₂) :
    HEq (Expr.jnz c₁ t₁ e₁) (Expr.jnz c₂ t₂ e₂) := by
  subst hrs; subst hc; cases eq_of_heq ht; cases eq_of_heq he; exact HEq.rfl

theorem expr_jump_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {ts₁ ts₂ : List Ty} (hts : ts₁ = ts₂)
    {j₁ : L ts₁} {j₂ : L ts₂} (hj : HEq j₁ j₂)
    {args₁ : Tup (Arg V) ts₁} {args₂ : Tup (Arg V) ts₂} (hargs : HEq args₁ args₂) :
    HEq (Expr.jump j₁ args₁ : Expr V L rs₁) (Expr.jump j₂ args₂ : Expr V L rs₂) := by
  subst hrs; subst hts; cases eq_of_heq hj; cases eq_of_heq hargs; exact HEq.rfl

theorem expr_ret_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂)
    {vs₁ : Tup (Arg V) rs₁} {vs₂ : Tup (Arg V) rs₂} (hvs : HEq vs₁ vs₂) :
    HEq (Expr.ret vs₁ : Expr V L rs₁) (Expr.ret vs₂ : Expr V L rs₂) := by
  subst hrs; cases eq_of_heq hvs; exact HEq.rfl

theorem expr_exit_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (f : Sym) {as₁ as₂ : List Ty} (has : as₁ = as₂)
    {args₁ : Tup (Arg V) as₁} {args₂ : Tup (Arg V) as₂} (hargs : HEq args₁ args₂) :
    HEq (Expr.exit f args₁ : Expr V L rs₁) (Expr.exit f args₂ : Expr V L rs₂) := by
  subst hrs; subst has; cases eq_of_heq hargs; exact HEq.rfl

theorem expr_hlt_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) :
    HEq (Expr.hlt : Expr V L rs₁) (Expr.hlt : Expr V L rs₂) := by
  subst hrs; exact HEq.rfl

theorem expr_group_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {sig₁ sig₂ : List (List Ty)} (hsig : sig₁ = sig₂)
    {b₁ : Tup L sig₁ → Blocks V L rs₁ sig₁} {b₂ : Tup L sig₂ → Blocks V L rs₂ sig₂}
    (hb : ∀ Js₁ Js₂, HEq Js₁ Js₂ → HEq (b₁ Js₁) (b₂ Js₂))
    {k₁ : Tup L sig₁ → Expr V L rs₁} {k₂ : Tup L sig₂ → Expr V L rs₂}
    (hk : ∀ Js₁ Js₂, HEq Js₁ Js₂ → HEq (k₁ Js₁) (k₂ Js₂)) :
    HEq (Expr.group b₁ k₁) (Expr.group b₂ k₂) := by
  subst hrs; subst hsig
  have hbeq : b₁ = b₂ := funext fun Js => eq_of_heq (hb Js Js HEq.rfl)
  have hkeq : k₁ = k₂ := funext fun Js => eq_of_heq (hk Js Js HEq.rfl)
  subst hbeq; subst hkeq; exact HEq.rfl

theorem blocks_nil_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) :
    HEq (Blocks.nil : Blocks V L rs₁ []) (Blocks.nil : Blocks V L rs₂ []) := by
  subst hrs; exact HEq.rfl

theorem blocks_cons_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {ts₁ ts₂ : List Ty} (hts : ts₁ = ts₂)
    {sig₁ sig₂ : List (List Ty)} (hsig : sig₁ = sig₂)
    {b₁ : Tup V ts₁ → Expr V L rs₁} {b₂ : Tup V ts₂ → Expr V L rs₂}
    (hb : ∀ xs₁ xs₂, HEq xs₁ xs₂ → HEq (b₁ xs₁) (b₂ xs₂))
    {bs₁ : Blocks V L rs₁ sig₁} {bs₂ : Blocks V L rs₂ sig₂} (hbs : HEq bs₁ bs₂) :
    HEq (Blocks.cons b₁ bs₁) (Blocks.cons b₂ bs₂) := by
  subst hrs; subst hts; subst hsig
  have hbeq : b₁ = b₂ := funext fun xs => eq_of_heq (hb xs xs HEq.rfl)
  cases hbeq; cases eq_of_heq hbs; exact HEq.rfl

theorem unary_args_heq {lt : LegalTarget} {V : Ty → Type} {t : Ty}
    (ht : lt.legalTys t = [t])
    {args₁ : Tup (Arg (LVar lt V)) [t]} {args₂ : Tup (Arg V) [t]}
    (hargs : ∀ _ : lt.legalSig [t] = [t], HEq (joinArgs lt args₁) args₂) :
    HEq (legalArg lt args₁.1) (show Tup (Arg V) [t] from (args₂.1, ())) := by
  rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
  have hsig : lt.legalSig [t] = [t] := by simp [LegalTarget.legalSig, ht]
  have hj := hargs hsig
  dsimp only [joinArgs] at hj
  exact (tupAppend_nil_heq (legalArg lt a₁)).symm.trans hj

theorem binary_args_heq {lt : LegalTarget} {V : Ty → Type} {t₁ t₂ : Ty}
    (ht₁ : lt.legalTys t₁ = [t₁]) (ht₂ : lt.legalTys t₂ = [t₂])
    {args₁ : Tup (Arg (LVar lt V)) [t₁, t₂]} {args₂ : Tup (Arg V) [t₁, t₂]}
    (hargs : ∀ _ : lt.legalSig [t₁, t₂] = [t₁, t₂], HEq (joinArgs lt args₁) args₂) :
    HEq (legalArg lt args₁.1) (show Tup (Arg V) [t₁] from (args₂.1, ())) ∧
      HEq (legalArg lt args₁.2.1) (show Tup (Arg V) [t₂] from (args₂.2.1, ())) := by
  rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
  have hsig : lt.legalSig [t₁, t₂] = [t₁, t₂] := by simp [LegalTarget.legalSig, ht₁, ht₂]
  have hj := hargs hsig
  dsimp only [joinArgs] at hj
  have ha := tupAppend_heq_right (legalArg lt a₁) (List.append_nil _)
    (tupAppend_nil_heq (legalArg lt b₁))
  have hj' : HEq (tupAppend (legalArg lt a₁) (legalArg lt b₁))
      (tupAppend (as := [t₁]) (bs := [t₂]) (a₂, ()) (b₂, ())) := ha.symm.trans hj
  exact tupAppend_split_heq ht₁ ht₂ hj'

theorem ternary_args_heq {lt : LegalTarget} {V : Ty → Type} {t₁ t₂ t₃ : Ty}
    (ht₁ : lt.legalTys t₁ = [t₁]) (ht₂ : lt.legalTys t₂ = [t₂]) (ht₃ : lt.legalTys t₃ = [t₃])
    {args₁ : Tup (Arg (LVar lt V)) [t₁, t₂, t₃]} {args₂ : Tup (Arg V) [t₁, t₂, t₃]}
    (hargs : ∀ _ : lt.legalSig [t₁, t₂, t₃] = [t₁, t₂, t₃], HEq (joinArgs lt args₁) args₂) :
    HEq (legalArg lt args₁.1) (show Tup (Arg V) [t₁] from (args₂.1, ())) ∧
      HEq (legalArg lt args₁.2.1) (show Tup (Arg V) [t₂] from (args₂.2.1, ())) ∧
      HEq (legalArg lt args₁.2.2.1) (show Tup (Arg V) [t₃] from (args₂.2.2.1, ())) := by
  rcases args₁ with ⟨a₁, b₁, c₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, c₂, ⟨⟩⟩
  have hsig : lt.legalSig [t₁, t₂, t₃] = [t₁, t₂, t₃] := by
    simp [LegalTarget.legalSig, ht₁, ht₂, ht₃]
  have hj := hargs hsig
  dsimp only [joinArgs] at hj
  have htail : lt.legalTys t₂ ++ (lt.legalTys t₃ ++ []) = lt.legalTys t₂ ++ lt.legalTys t₃ := by
    simp [List.append_nil]
  have ha := tupAppend_heq_right (legalArg lt a₁) htail
    (tupAppend_heq_right (legalArg lt b₁) (List.append_nil _)
      (tupAppend_nil_heq (legalArg lt c₁)))
  have hbc : HEq (tupAppend (legalArg lt a₁) (tupAppend (legalArg lt b₁) (legalArg lt c₁)))
      (tupAppend (as := [t₁]) (bs := [t₂, t₃]) (a₂, ())
        (tupAppend (as := [t₂]) (bs := [t₃]) (b₂, ()) (c₂, ()))) := ha.symm.trans hj
  have h23 : lt.legalTys t₂ ++ lt.legalTys t₃ = [t₂, t₃] := by simp [ht₂, ht₃]
  have hsp1 := tupAppend_split_heq ht₁ h23 hbc
  have hsp2 := tupAppend_split_heq ht₂ ht₃ hsp1.2
  exact ⟨hsp1.1, hsp2.1, hsp2.2⟩

private theorem directTupRel_single_cast {lt : LegalTarget} {V : Ty → Type} {t : Ty}
    (ht : lt.legalTys t = [t]) (r : V t) :
    DirectTupRel lt V (ts := [t])
      (cast (congrArg (Tup (Arg V)) ht.symm) (show Tup (Arg V) [t] from (.var r, ())), ())
      (r, ()) :=
  DirectTupRel.single (t := t) fun _ =>
    cast_heq (congrArg (Tup (Arg V)) ht.symm) (show Tup (Arg V) [t] from (.var r, ()))

theorem directTupRel_bits1 {lt : LegalTarget} {V : Ty → Type} {n : Nat}
    (hw : lt.widenWidth n = n) {r₁ : V (.bits (lt.widenWidth n))} {r₂ : V (.bits n)}
    (hr : HEq r₁ r₂) :
    DirectTupRel lt V (ts := [.bits n])
      ((@Arg.var V (.bits (lt.widenWidth n)) r₁, ()), ()) (r₂, ()) :=
  DirectTupRel.single (t := .bits n) fun _ =>
    single_tup_heq (congrArg Ty.bits hw) (var_bits_heq hw hr)

theorem directTupRel_bitsBool {lt : LegalTarget} {V : Ty → Type} {n : Nat}
    (hw : lt.widenWidth n = n) {s₁ : V (.bits (lt.widenWidth n))} {s₂ : V (.bits n)}
    {co₁ co₂ : V .bool} (hs : HEq s₁ s₂) (hc : co₁ = co₂) :
    DirectTupRel lt V (ts := [.bits n, .bool])
      ((@Arg.var V (.bits (lt.widenWidth n)) s₁, ()), (@Arg.var V .bool co₁, ()), ())
      (s₂, co₂, ()) :=
  .cons (t := .bits n) (ts := [.bool])
    (fun _ => single_tup_heq (congrArg Ty.bits hw) (var_bits_heq hw hs))
    (DirectTupRel.single (t := .bool) fun _ => by cases hc; exact HEq.rfl)

theorem directTupRel_bits2 {lt : LegalTarget} {V : Ty → Type} {n : Nat}
    (hw : lt.widenWidth n = n) {lo₁ hi₁ : V (.bits (lt.widenWidth n))}
    {lo₂ hi₂ : V (.bits n)} (hlo : HEq lo₁ lo₂) (hhi : HEq hi₁ hi₂) :
    DirectTupRel lt V (ts := [.bits n, .bits n])
      ((@Arg.var V (.bits (lt.widenWidth n)) lo₁, ()),
       (@Arg.var V (.bits (lt.widenWidth n)) hi₁, ()), ())
      (lo₂, hi₂, ()) :=
  .cons (t := .bits n) (ts := [.bits n])
    (fun _ => single_tup_heq (congrArg Ty.bits hw) (var_bits_heq hw hlo))
    (DirectTupRel.single (t := .bits n) fun _ =>
      single_tup_heq (congrArg Ty.bits hw) (var_bits_heq hw hhi))

theorem legalUnaryTree_bool (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (mkCode : (u : Ty) → OpCode [u] [u]) (vecS : (u : Ty) → Bool)
    (onBool : Arg V .bool → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (xs : Tup (Arg V) [.bool]) (k : Tup (Arg V) [.bool] → Expr V L rs) :
    legalUnaryTree target mkCode vecS onBool onBits onFloat .bool xs k =
      onBool xs.1 fun r => k (r, ()) := rfl

theorem legalUnaryTree_bits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (mkCode : (u : Ty) → OpCode [u] [u]) (vecS : (u : Ty) → Bool)
    (onBool : Arg V .bool → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (n : Nat) (xs : Tup (Arg V) [.bits (target.widenWidth n)])
    (k : Tup (Arg V) [.bits (target.widenWidth n)] → Expr V L rs) :
    legalUnaryTree target mkCode vecS onBool onBits onFloat (.bits n) xs k =
      onBits n xs.1 fun r => k (r, ()) := rfl

theorem legalUnaryTree_float (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (mkCode : (u : Ty) → OpCode [u] [u]) (vecS : (u : Ty) → Bool)
    (onBool : Arg V .bool → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (f : Fmt) (xs : Tup (Arg V) [.float f]) (k : Tup (Arg V) [.float f] → Expr V L rs) :
    legalUnaryTree target mkCode vecS onBool onBits onFloat (.float f) xs k =
      onFloat f xs.1 fun r => k (r, ()) := rfl

theorem legalBinTree_bool (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (mkCode : (u : Ty) → OpCode [u, u] [u]) (vecS : (u : Ty) → Bool → Bool)
    (onBool : Arg V .bool → Arg V .bool → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → Arg V (.float f) →
      (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (unif : (u : Ty) → Arg (LVar target V) u → Bool)
    (xs ys : Tup (Arg V) [.bool]) (rawRhs : Option (Arg (LVar target V) .bool))
    (k : Tup (Arg V) [.bool] → Expr V L rs) :
    legalBinTree target mkCode vecS onBool onBits onFloat unif .bool xs ys rawRhs k =
      onBool xs.1 ys.1 fun r => k (r, ()) := rfl

theorem legalBinTree_bits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (mkCode : (u : Ty) → OpCode [u, u] [u]) (vecS : (u : Ty) → Bool → Bool)
    (onBool : Arg V .bool → Arg V .bool → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → Arg V (.float f) →
      (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (unif : (u : Ty) → Arg (LVar target V) u → Bool) (n : Nat)
    (xs ys : Tup (Arg V) [.bits (target.widenWidth n)])
    (rawRhs : Option (Arg (LVar target V) (.bits n)))
    (k : Tup (Arg V) [.bits (target.widenWidth n)] → Expr V L rs) :
    legalBinTree target mkCode vecS onBool onBits onFloat unif (.bits n) xs ys rawRhs k =
      onBits n xs.1 ys.1 fun r => k (r, ()) := rfl

theorem legalBinTree_float (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (mkCode : (u : Ty) → OpCode [u, u] [u]) (vecS : (u : Ty) → Bool → Bool)
    (onBool : Arg V .bool → Arg V .bool → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → Arg V (.float f) →
      (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (unif : (u : Ty) → Arg (LVar target V) u → Bool) (f : Fmt)
    (xs ys : Tup (Arg V) [.float f]) (rawRhs : Option (Arg (LVar target V) (.float f)))
    (k : Tup (Arg V) [.float f] → Expr V L rs) :
    legalBinTree target mkCode vecS onBool onBits onFloat unif (.float f) xs ys rawRhs k =
      onFloat f xs.1 ys.1 fun r => k (r, ()) := rfl

theorem legalTernaryTree_bits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (mkCode : (u : Ty) → OpCode [u, u, u] [u]) (vecS : (u : Ty) → Bool)
    (onBool : Arg V .bool → Arg V .bool → Arg V .bool →
      (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      Arg V (.bits (target.widenWidth n)) → Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → Arg V (.float f) → Arg V (.float f) →
      (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (n : Nat) (xs ys zs : Tup (Arg V) [.bits (target.widenWidth n)])
    (k : Tup (Arg V) [.bits (target.widenWidth n)] → Expr V L rs) :
    legalTernaryTree target mkCode vecS onBool onBits onFloat (.bits n) xs ys zs k =
      onBits n xs.1 ys.1 zs.1 fun r => k (r, ()) := rfl

theorem legalTernaryTree_float (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (mkCode : (u : Ty) → OpCode [u, u, u] [u]) (vecS : (u : Ty) → Bool)
    (onBool : Arg V .bool → Arg V .bool → Arg V .bool →
      (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      Arg V (.bits (target.widenWidth n)) → Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → Arg V (.float f) → Arg V (.float f) →
      (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (f : Fmt) (xs ys zs : Tup (Arg V) [.float f])
    (k : Tup (Arg V) [.float f] → Expr V L rs) :
    legalTernaryTree target mkCode vecS onBool onBits onFloat (.float f) xs ys zs k =
      onFloat f xs.1 ys.1 zs.1 fun r => k (r, ()) := rfl

theorem legalCmpTree_bool (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (o : CmpOp) (xs ys : Tup (Arg V) [.bool])
    (k : Tup (Arg V) [.bool] → Expr V L rs) :
    legalCmpTree target o .bool xs ys k =
      (if target.boolCmp then Expr.let_ (op2 (.cmp o .bool) xs.1 ys.1) fun (r, ()) => k (.var r, ())
       else emitBoolCmp o xs.1 ys.1 fun r => k (r, ())) := rfl

theorem legalCmpTree_bits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (o : CmpOp) (n : Nat)
    (xs ys : Tup (Arg V) [.bits (target.widenWidth n)])
    (k : Tup (Arg V) [.bool] → Expr V L rs) :
    legalCmpTree target o (.bits n) xs ys k =
      let w := target.widenWidth n
      (if n == 0 then k (.imm (o.evalBits 0#0 0#0), ())
       else if n == w then
         Expr.let_ (op2 (.cmp o (.bits w)) xs.1 ys.1) fun (r, ()) => k (.var r, ())
       else
         let isSigned := match o with | .slt | .sle | .sgt | .sge => true | _ => false
         if isSigned then
           emitSextToW n w xs.1 fun sa => emitSextToW n w ys.1 fun sb =>
             Expr.let_ (op2 (.cmp o (.bits w)) sa sb) fun (r, ()) => k (.var r, ())
         else Expr.let_ (op2 (.cmp o (.bits w)) xs.1 ys.1) fun (r, ()) => k (.var r, ())) := rfl

theorem legalSelectTree_bool (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (c : Arg V .bool) (xs ys : Tup (Arg V) [.bool])
    (k : Tup (Arg V) [.bool] → Expr V L rs) :
    legalSelectTree target c .bool xs ys k =
      (if target.boolSelect then
         Expr.let_ (op3 (.select .bool) c xs.1 ys.1) fun (r, ()) => k (.var r, ())
       else emitBoolSelect c xs.1 ys.1 fun r => k (r, ())) := rfl

theorem legalSelectTree_bits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (c : Arg V .bool) (n : Nat)
    (xs ys : Tup (Arg V) [.bits (target.widenWidth n)])
    (k : Tup (Arg V) [.bits (target.widenWidth n)] → Expr V L rs) :
    legalSelectTree target c (.bits n) xs ys k =
      Expr.let_ (op3 (.select (.bits (target.widenWidth n))) c xs.1 ys.1)
        fun (r, ()) => k (.var r, ()) := rfl

theorem legalSelectTree_float (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (c : Arg V .bool) (f : Fmt) (xs ys : Tup (Arg V) [.float f])
    (k : Tup (Arg V) [.float f] → Expr V L rs) :
    legalSelectTree target c (.float f) xs ys k =
      Expr.let_ (op3 (.select (.float f)) c xs.1 ys.1) fun (r, ()) => k (.var r, ()) := rfl

theorem legalFCmpTree_float (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (o : FCmpOp) (f : Fmt) (xs ys : Tup (Arg V) [.float f])
    (k : Tup (Arg V) [.bool] → Expr V L rs) :
    legalFCmpTree target o (.float f) xs ys k =
      Expr.let_ (op2 (.fcmp o (.float f)) xs.1 ys.1) fun (r, ()) => k (.var r, ()) := rfl

theorem legalLoad_bits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (n : Nat) (ptr : Arg V i64)
    (k : LVar target V (.bits n) → Expr V L rs) :
    legalLoad target (.bits n) ptr k =
      let w := target.widenWidth n
      if n == w then Expr.load (.bits w) ptr fun v => k (.var v, ())
      else emitLoadBits target.bitWidths n w ptr fun r => k (r, ()) := rfl

theorem legalStore_bool (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (xs : LVar target V .bool) (ptr : Arg V i64) (k : Expr V L rs) :
    legalStore target .bool xs ptr k = Expr.store (t := .bool) xs.1 ptr k := rfl

theorem legalStore_float (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (f : Fmt) (xs : LVar target V (.float f)) (ptr : Arg V i64) (k : Expr V L rs) :
    legalStore target (.float f) xs ptr k = Expr.store (t := .float f) xs.1 ptr k := rfl

theorem legalStore_bits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (n : Nat) (xs : LVar target V (.bits n)) (ptr : Arg V i64) (k : Expr V L rs) :
    legalStore target (.bits n) xs ptr k =
      let w := target.widenWidth n
      if n == w then Expr.store (t := .bits w) xs.1 ptr k
      else emitStoreBits target.bitWidths n w xs.1 ptr k := rfl

theorem single_direct_let_heq {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {lt : LegalTarget} {sig : List Ty} {t : Ty}
    (ht : lt.legalTys t = [t]) (code : OpCode sig [t])
    {args₁ args₂ : Tup (Arg V) sig} (hargs : args₁ = args₂)
    {k₁ : Tup (LVar lt V) [t] → Expr V L rs₁} {k₂ : Tup V [t] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [t]) (xs₂ : Tup V [t]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (Expr.let_ ⟨code, args₁⟩
          fun (r, ()) => k₁ (cast (congrArg (Tup (Arg V)) ht.symm)
            (show Tup (Arg V) [t] from (.var r, ())), ()))
        (Expr.let_ ⟨code, args₂⟩ k₂) := by
  subst hargs
  refine expr_let_gen_heq hrs rfl rfl HEq.rfl HEq.rfl fun xs₁ xs₂ hxs => ?_
  rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
  have hreq : r₁ = r₂ := (Prod.mk.inj (eq_of_heq hxs)).1
  subst hreq
  exact hk _ (r₁, ()) (directTupRel_single_cast ht r₁)

theorem bits1_let_heq (lt : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {n : Nat}
    (mkCode : (w : Nat) → OpCode [.bits w] [.bits w])
    (hw : lt.widenWidth n = n)
    {a₁ : Arg V (.bits (lt.widenWidth n))} {a₂ : Arg V (.bits n)} (ha : HEq a₁ a₂)
    {k₁ : Tup (LVar lt V) [.bits n] → Expr V L rs₁} {k₂ : Tup V [.bits n] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.bits n]) (xs₂ : Tup V [.bits n]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (Expr.let_ (op1 (mkCode (lt.widenWidth n)) a₁)
          fun x => k₁ ((@Arg.var V (.bits (lt.widenWidth n)) x.1, ()), ()))
        (Expr.let_ ⟨mkCode n, (a₂, ())⟩ k₂) := by
  refine expr_let_gen_heq hrs (by simp [hw]) (by simp [hw])
    (heq_of_eq1 mkCode hw) (single_tup_heq (congrArg Ty.bits hw) ha) fun xs₁ xs₂ hxs => ?_
  rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
  exact hk _ _ (directTupRel_bits1 hw (tup1_heq (congrArg Ty.bits hw) hxs))

theorem bits2_let_heq (lt : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {n : Nat}
    (mkCode : (w : Nat) → OpCode [.bits w, .bits w] [.bits w])
    (hw : lt.widenWidth n = n)
    {a₁ b₁ : Arg V (.bits (lt.widenWidth n))} {a₂ b₂ : Arg V (.bits n)}
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂)
    {k₁ : Tup (LVar lt V) [.bits n] → Expr V L rs₁} {k₂ : Tup V [.bits n] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.bits n]) (xs₂ : Tup V [.bits n]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (Expr.let_ (op2 (mkCode (lt.widenWidth n)) a₁ b₁)
          fun x => k₁ ((@Arg.var V (.bits (lt.widenWidth n)) x.1, ()), ()))
        (Expr.let_ ⟨mkCode n, (a₂, b₂, ())⟩ k₂) := by
  refine expr_let_gen_heq hrs (by simp [hw]) (by simp [hw])
    (heq_of_eq1 mkCode hw) (pair_tup_heq (congrArg Ty.bits hw) (congrArg Ty.bits hw) ha hb)
    fun xs₁ xs₂ hxs => ?_
  rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
  exact hk _ _ (directTupRel_bits1 hw (tup1_heq (congrArg Ty.bits hw) hxs))

theorem bits3_let_heq (lt : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {n : Nat}
    (mkCode : (w : Nat) → OpCode [.bits w, .bits w, .bits w] [.bits w])
    (hw : lt.widenWidth n = n)
    {a₁ b₁ c₁ : Arg V (.bits (lt.widenWidth n))} {a₂ b₂ c₂ : Arg V (.bits n)}
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) (hc : HEq c₁ c₂)
    {k₁ : Tup (LVar lt V) [.bits n] → Expr V L rs₁} {k₂ : Tup V [.bits n] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.bits n]) (xs₂ : Tup V [.bits n]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (Expr.let_ (op3 (mkCode (lt.widenWidth n)) a₁ b₁ c₁)
          fun x => k₁ ((@Arg.var V (.bits (lt.widenWidth n)) x.1, ()), ()))
        (Expr.let_ ⟨mkCode n, (a₂, b₂, c₂, ())⟩ k₂) := by
  refine expr_let_gen_heq hrs (by simp [hw]) (by simp [hw])
    (heq_of_eq1 mkCode hw)
    (triple_tup_heq (congrArg Ty.bits hw) (congrArg Ty.bits hw) (congrArg Ty.bits hw) ha hb hc)
    fun xs₁ xs₂ hxs => ?_
  rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
  exact hk _ _ (directTupRel_bits1 hw (tup1_heq (congrArg Ty.bits hw) hxs))

theorem legalOp_bitcast_direct_heq (lt : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {t u : Ty} (h : t.size = u.size) (hne : t ≠ u)
    (ht_sc : isDirectScalarTy lt t = true) (hu_sc : isDirectScalarTy lt u = true)
    (a₁ : Arg (LVar lt V) t) (a₂ : Arg V t)
    (ha : ∀ (_ : lt.legalSig [t] = [t]), HEq (legalArg lt a₁) (show Tup (Arg V) [t] from (a₂, ())))
    {k₁ : Tup (LVar lt V) [u] → Expr V L rs₁} {k₂ : Tup V [u] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [u]) (xs₂ : Tup V [u]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (legalOp lt ⟨.bitcast t u h, (a₁, ())⟩ k₁)
        (Expr.let_ (op1 (.bitcast t u h) a₂) k₂) := by
  have ht := directScalarTy_spec ht_sc
  have hu := directScalarTy_spec hu_sc
  have ha' : HEq (legalArg lt a₁) (show Tup (Arg V) [t] from (a₂, ())) :=
    ha (by simp [LegalTarget.legalSig, ht])
  have hBody :
      legalOp lt ⟨.bitcast t u h, (a₁, ())⟩ k₁ =
        Expr.let_ (op1 (.bitcast t u h) (cast (congrArg (Tup (Arg V)) ht) (legalArg lt a₁)).1)
          fun (r, ()) =>
            k₁ (cast (congrArg (Tup (Arg V)) hu.symm)
                  (show Tup (Arg V) [u] from (.var r, ())), ()) := by
    cases t with
    | pair _ _ => cases ht_sc
    | bool | bits _ | float _ =>
      cases u with
      | pair _ _ => cases hu_sc
      | bool | bits _ | float _ =>
        try dsimp only [isDirectScalarTy] at ht_sc
        try dsimp only [isDirectScalarTy] at hu_sc
        try simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht_sc
        try simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu_sc
        first
        | exact absurd rfl hne
        | (dsimp only [legalOp, LegalTarget.isLegalTy]; simp [eq_false hne, ht_sc, hu_sc])
  rw [hBody]
  refine expr_let_gen_heq hrs rfl rfl HEq.rfl
    (single_tup_heq rfl (tup1_cast_heq ht ha')) fun xs₁ xs₂ hxs => ?_
  rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
  have hreq : r₁ = r₂ := (Prod.mk.inj (eq_of_heq hxs)).1
  subst hreq
  exact hk _ (r₁, ()) (DirectTupRel.single (t := u) fun _ => cast_heq _ _)


end LeanQbe.T
