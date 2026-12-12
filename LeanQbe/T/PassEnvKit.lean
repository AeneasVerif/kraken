module

public import LeanQbe.T.OptUtilLemmas

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-!
# Shared Pass Environment & Relational Context Kit

Generic relational-context (`CtxPred`, `RelKit`, `OutMetaKit`), operand/key projections
(`outArg`, `keyArg`), fresh-key semantic context (`PassFValGood`, `FCtxGood`, `PassFArgGood`,
`PassFArgsGood`), and lexical identity environment (`IdEnv`) helpers shared across mid-end pass
proof modules (`CanonLemmas`, `DceParamLemmas`, `AssumeBitsLemmas`, `MemLoadLemmas`,
`IfOptLemmas`, `CopyLemmas`, `CondThreadOptLemmas`, `FoldLemmas`).
-/

section ContextPredicates

/-- Pointwise invariant over entries of a typed context `Ctx V₁ V₂`. -/
def CtxPred {α : Type} {V₁ V₂ : α → Type}
    (P : (a : α) → V₁ a → V₂ a → Prop) (G : Ctx V₁ V₂) : Prop :=
  ∀ p ∈ G, P p.1 p.2.1 p.2.2

namespace CtxPred

theorem nil {α : Type} {V₁ V₂ : α → Type} (P : (a : α) → V₁ a → V₂ a → Prop) :
    CtxPred P ([] : Ctx V₁ V₂) :=
  fun _ h => by cases h

section
variable {α : Type} {V₁ V₂ : α → Type} {P : (a : α) → V₁ a → V₂ a → Prop}

theorem cons {a : α} {v₁ : V₁ a} {v₂ : V₂ a} {G : Ctx V₁ V₂}
    (h : P a v₁ v₂) (hG : CtxPred P G) : CtxPred P (⟨a, (v₁, v₂)⟩ :: G) :=
  fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; exact h; exact hG p hp

theorem append {G₁ G₂ : Ctx V₁ V₂} (h₁ : CtxPred P G₁) (h₂ : CtxPred P G₂) :
    CtxPred P (G₁ ++ G₂) :=
  fun p hp => by rcases List.mem_append.mp hp with hp | hp; exact h₁ p hp; exact h₂ p hp

theorem mono {Q : (a : α) → V₁ a → V₂ a → Prop}
    (hPQ : ∀ {a : α} {v₁ : V₁ a} {v₂ : V₂ a}, P a v₁ v₂ → Q a v₁ v₂)
    {G : Ctx V₁ V₂} (hG : CtxPred P G) : CtxPred Q G :=
  fun p hp => hPQ (hG p hp)

theorem mem {G : Ctx V₁ V₂} (hG : CtxPred P G) {a : α} {v₁ : V₁ a} {v₂ : V₂ a}
    (hm : ⟨a, (v₁, v₂)⟩ ∈ G) : P a v₁ v₂ :=
  hG ⟨a, (v₁, v₂)⟩ hm

theorem append_zip : ∀ {as : List α} {xs : Tup V₁ as} {ys : Tup V₂ as} {G : Ctx V₁ V₂},
    TRel P xs ys → CtxPred P G → CtxPred P (Tup.zip xs ys ++ G)
  | [], (), (), _, .nil, hG => hG
  | _ :: _, (_, _), (_, _), _, .cons hx hxs, hG => cons hx (append_zip hxs hG)

theorem weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂) (hG : CtxPred P G₂) :
    CtxPred P G₁ :=
  fun p hp => hG p (hsub p hp)

theorem cons_iff {a : α} {v₁ : V₁ a} {v₂ : V₂ a} {G : Ctx V₁ V₂} :
    CtxPred P (⟨a, (v₁, v₂)⟩ :: G) ↔ P a v₁ v₂ ∧ CtxPred P G :=
  ⟨fun h => ⟨h _ List.mem_cons_self, fun p hp => h p (List.mem_cons_of_mem _ hp)⟩,
   fun ⟨h1, h2⟩ => cons h1 h2⟩

theorem append_iff {G₁ G₂ : Ctx V₁ V₂} :
    CtxPred P (G₁ ++ G₂) ↔ CtxPred P G₁ ∧ CtxPred P G₂ :=
  ⟨fun h => ⟨fun p hp => h p (List.mem_append_left _ hp),
             fun p hp => h p (List.mem_append_right _ hp)⟩,
   fun ⟨h1, h2⟩ => append h1 h2⟩

end

theorem zip_tupFreshWith_left_const
    {V W : Ty → Type} {mk : ∀ {t : Ty}, V t → Nat → W t}
    {P : (t : Ty) → W t → V t → Prop}
    (hmk : ∀ {t : Ty} (v : V t) (k : Nat), P t (mk v k) v) :
    ∀ {ts : List Ty} (xs : Tup V ts) (next : Nat),
      CtxPred P (Tup.zip (tupFreshWith mk ts xs next) xs)
  | [], (), _ => fun _ h => by simp [Tup.zip] at h
  | _ :: _, (x, xs), next => fun p hp => by
      simp only [tupFreshWith, Tup.zip, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hmk x next
      · exact zip_tupFreshWith_left_const hmk xs (next + 1) p hp

end CtxPred

theorem argRel_imm?_eq {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {t : Ty}
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (h : ArgRel G t a₁ a₂) : a₁.imm? = a₂.imm? := by
  cases h <;> simp [Arg.imm?]

theorem imm?_eq_some_val {t : Ty} {a : Arg Val t} {c : Val t}
    (h : a.imm? = some c) : a.val = c := by
  cases a <;> simp [Arg.imm?, Arg.val] at h ⊢; exact h

theorem tupMapArg_id {V : Ty → Type} :
    {ts : List Ty} → (as : Tup (Arg V) ts) → tupMapArg (fun _ a => a) as = as
  | [], () => rfl
  | _ :: _, (_, as) => congrArg _ (tupMapArg_id as)

theorem trel_argVal_eq : {ts : List Ty} → {as₁ as₂ : Tup (Arg Val) ts} →
    TRel (fun _ a₁ a₂ => a₁.val = a₂.val) as₁ as₂ → vals as₁ = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs => Prod.ext h (trel_argVal_eq hs)

/-- Map a wrapped variable operand through projection `out`, leaving immediates unchanged. -/
def outArg {W V : Ty → Type} (out : ∀ {t : Ty}, W t → Arg V t) {t : Ty} :
    Arg W t → Arg V t
  | .var w => out w
  | .imm c => .imm c

/-- Map a wrapped variable operand through symbolic-key projection `key`, leaving immediates. -/
def keyArg {W : Ty → Type} (key : ∀ {t : Ty}, W t → FKey t) {t : Ty} :
    Arg W t → FKey t
  | .var w => key w
  | .imm c => .imm c

theorem CtxPred.argRel_out_val {W : Ty → Type} {out : ∀ {t : Ty}, W t → Arg Val t}
    {P : (t : Ty) → W t → Val t → Prop}
    (hout : ∀ {t : Ty} {w : W t} {v : Val t}, P t w v → (out w).val = v)
    {G : Ctx W Val} (hG : CtxPred P G) {t : Ty} {a₁ : Arg W t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → (outArg out a₁).val = a₂.val
  | .var hm => hout (CtxPred.mem hG hm)
  | .imm _ => rfl

theorem CtxPred.trel_out_vals {W : Ty → Type} {out : ∀ {t : Ty}, W t → Arg Val t}
    {P : (t : Ty) → W t → Val t → Prop}
    (hout : ∀ {t : Ty} {w : W t} {v : Val t}, P t w v → (out w).val = v)
    {G : Ctx W Val} (hG : CtxPred P G) {ts : List Ty}
    {as₁ : Tup (Arg W) ts} {as₂ : Tup (Arg Val) ts}
    (has : TRel (ArgRel G) as₁ as₂) :
    vals (tupMapArg (fun _ => outArg out) as₁) = vals as₂ :=
  TRel.tupMapArg_vals (fun _ => outArg out) (fun ha => CtxPred.argRel_out_val hout hG ha) has

theorem TRel.single_inv {α : Type} {f g : α → Type} {R : (a : α) → f a → g a → Prop}
    {a : α} {x : Tup f [a]} {y : Tup g [a]} (h : TRel R x y) :
    R a x.1 y.1 := by
  rcases x with ⟨a₁, ⟨⟩⟩; rcases y with ⟨a₂, ⟨⟩⟩
  cases h with | cons h1 _ => exact h1

theorem TRel.pair_inv {α : Type} {f g : α → Type} {R : (a : α) → f a → g a → Prop}
    {a b : α} {x : Tup f [a, b]} {y : Tup g [a, b]} (h : TRel R x y) :
    R a x.1 y.1 ∧ R b x.2.1 y.2.1 := by
  rcases x with ⟨a₁, b₁, ⟨⟩⟩; rcases y with ⟨a₂, b₂, ⟨⟩⟩
  cases h with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3⟩

theorem TRel.triple_inv {α : Type} {f g : α → Type} {R : (a : α) → f a → g a → Prop}
    {a b c : α} {x : Tup f [a, b, c]} {y : Tup g [a, b, c]} (h : TRel R x y) :
    R a x.1 y.1 ∧ R b x.2.1 y.2.1 ∧ R c x.2.2.1 y.2.2.1 := by
  rcases x with ⟨a₁, b₁, c₁, ⟨⟩⟩; rcases y with ⟨a₂, b₂, c₂, ⟨⟩⟩
  cases h with | cons h1 h2 => cases h2 with | cons h3 h4 => cases h4 with | cons h5 _ =>
    exact ⟨h1, h3, h5⟩

end ContextPredicates

section RelKit

/-- Parameterized relational context interface for pass value wrappers `W V t`. -/
structure RelKit (W : (Ty → Type) → Ty → Type) where
  out : ∀ {V : Ty → Type} {t : Ty}, W V t → Arg V t
  fresh : ∀ {V : Ty → Type} {t : Ty}, V t → Nat → W V t
  rel : ∀ {V₁ V₂ : Ty → Type}, Ctx V₁ V₂ → (t : Ty) → W V₁ t → W V₂ t → Prop
  rel_weaken : ∀ {V₁ V₂ : Ty → Type} {G₁' G₂' : Ctx V₁ V₂},
    (∀ p, p ∈ G₁' → p ∈ G₂') → ∀ {t : Ty} {w₁ : W V₁ t} {w₂ : W V₂ t},
      rel G₁' t w₁ w₂ → rel G₂' t w₁ w₂
  rel_out : ∀ {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {t : Ty}
    {w₁ : W V₁ t} {w₂ : W V₂ t}, rel G' t w₁ w₂ → ArgRel G' t (out w₁) (out w₂)
  rel_fresh : ∀ {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {t : Ty}
    {x : V₁ t} {y : V₂ t} (k : Nat), ⟨t, (x, y)⟩ ∈ G' → rel G' t (fresh x k) (fresh y k)

namespace RelKit

variable {W : (Ty → Type) → Ty → Type} (K : RelKit W)

/-- Context relation lifted pointwise across a `RelKit`. -/
def RelG {V₁ V₂ : Ty → Type} (G' : Ctx V₁ V₂) (G : Ctx (W V₁) (W V₂)) : Prop :=
  CtxPred (K.rel G') G

theorem relG_cons {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    {t : Ty} {w₁ : W V₁ t} {w₂ : W V₂ t}
    (hw : K.rel G' t w₁ w₂) (hG : K.RelG G' G) : K.RelG G' (⟨t, (w₁, w₂)⟩ :: G) :=
  CtxPred.cons hw hG

theorem relG_append {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G₁ G₂ : Ctx (W V₁) (W V₂)}
    (h₁ : K.RelG G' G₁) (h₂ : K.RelG G' G₂) : K.RelG G' (G₁ ++ G₂) :=
  CtxPred.append h₁ h₂

theorem relG_weaken {V₁ V₂ : Ty → Type} {G₁' G₂' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    (hsub : ∀ p, p ∈ G₁' → p ∈ G₂') (hG : K.RelG G₁' G) : K.RelG G₂' G :=
  CtxPred.mono (K.rel_weaken hsub) hG

theorem relG_append_tup {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    {ts : List Ty} {w₁s : Tup (W V₁) ts} {w₂s : Tup (W V₂) ts}
    (hT : TRel (K.rel G') w₁s w₂s) (hG : K.RelG G' G) : K.RelG G' (Tup.zip w₁s w₂s ++ G) :=
  CtxPred.append_zip hT hG

theorem trel_freshTup {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂}
    (ts : List Ty) (xs : Tup V₁ ts) (ys : Tup V₂ ts) (next : Nat) :
    TRel (fun t w₁ w₂ => K.rel (Tup.zip xs ys ++ G') t w₁ w₂)
      (tupFreshWith K.fresh ts xs next) (tupFreshWith K.fresh ts ys next) :=
  TRel_tupFreshWith (P := K.rel) K.fresh K.fresh
    (fun hsub => K.rel_weaken hsub) (fun _ _ b => K.rel_fresh b List.mem_cons_self) xs ys next

theorem relG_freshTup {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    (ts : List Ty) (xs : Tup V₁ ts) (ys : Tup V₂ ts) (next : Nat) (hG : K.RelG G' G) :
    K.RelG (Tup.zip xs ys ++ G')
      (Tup.zip (tupFreshWith K.fresh ts xs next) (tupFreshWith K.fresh ts ys next) ++ G) :=
  K.relG_append_tup (K.trel_freshTup (G' := G') ts xs ys next)
    (K.relG_weaken (fun _ hp => List.mem_append_right _ hp) hG)

theorem relG_freshOne {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    {t : Ty} (x : V₁ t) (y : V₂ t) (next : Nat) (hG : K.RelG G' G) :
    K.RelG (⟨t, (x, y)⟩ :: G') (⟨t, (K.fresh x next, K.fresh y next)⟩ :: G) :=
  K.relG_cons (K.rel_fresh next List.mem_cons_self)
    (K.relG_weaken (fun _ hp => List.mem_cons_of_mem _ hp) hG)

theorem relG_nil {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} :
    K.RelG G' ([] : Ctx (W V₁) (W V₂)) :=
  CtxPred.nil _

theorem argRel_out {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    (hG : K.RelG G' G) {t : Ty} {a₁ : Arg (W V₁) t} {a₂ : Arg (W V₂) t} :
    ArgRel G t a₁ a₂ → ArgRel G' t (outArg K.out a₁) (outArg K.out a₂)
  | .var hm => K.rel_out (CtxPred.mem hG hm)
  | .imm c => .imm c

theorem trel_out {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    (hG : K.RelG G' G) {ts : List Ty} {as₁ : Tup (Arg (W V₁)) ts} {as₂ : Tup (Arg (W V₂)) ts}
    (has : TRel (ArgRel G) as₁ as₂) :
    TRel (ArgRel G') (tupMapArg (fun _ => outArg K.out) as₁)
      (tupMapArg (fun _ => outArg K.out) as₂) :=
  TRel.tupMapArg_rel (fun _ => outArg K.out) (fun _ => outArg K.out) (fun ha => K.argRel_out hG ha)
    has

theorem opRel_out {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    (hG : K.RelG G' G) {rs : List Ty} {op₁ : Op (W V₁) rs} {op₂ : Op (W V₂) rs} :
    OpRel G op₁ op₂ →
    OpRel G' ⟨op₁.code, tupMapArg (fun _ => outArg K.out) op₁.args⟩
      ⟨op₂.code, tupMapArg (fun _ => outArg K.out) op₂.args⟩
  | .mk code hargs => .mk code (K.trel_out hG hargs)

end RelKit

/-- Specialized `RelKit` for wrappers storing `out : Arg V t` plus a `V`-independent `Meta t`. -/
structure OutMetaKit (W : (Ty → Type) → Ty → Type) (Meta : Ty → Type) where
  out : ∀ {V : Ty → Type} {t : Ty}, W V t → Arg V t
  tag : ∀ {V : Ty → Type} {t : Ty}, W V t → Meta t
  fresh : ∀ {V : Ty → Type} {t : Ty}, V t → Nat → W V t
  out_fresh : ∀ {V : Ty → Type} {t : Ty} (x : V t) (k : Nat), out (fresh x k) = .var x
  tag_fresh : ∀ {V₁ V₂ : Ty → Type} {t : Ty} (x : V₁ t) (y : V₂ t) (k : Nat),
    tag (fresh x k) = tag (fresh y k)

namespace OutMetaKit

variable {W : (Ty → Type) → Ty → Type} {Meta : Ty → Type} (M : OutMetaKit W Meta)

/-- Pointwise relation: `out` values are `ArgRel G'` and `tag` fields are equal. -/
def rel {V₁ V₂ : Ty → Type} (G' : Ctx V₁ V₂) (t : Ty) (w₁ : W V₁ t) (w₂ : W V₂ t) : Prop :=
  ArgRel G' t (M.out w₁) (M.out w₂) ∧ M.tag w₁ = M.tag w₂

/-- Convert an `OutMetaKit` into a `RelKit`. -/
def toRelKit : RelKit W where
  out := M.out
  fresh := M.fresh
  rel := M.rel
  rel_weaken hsub _ _ _ h := ⟨ArgRel.weaken hsub h.1, h.2⟩
  rel_out h := h.1
  rel_fresh k hm := ⟨by simpa [M.out_fresh] using ArgRel.var hm, M.tag_fresh _ _ k⟩

theorem rel_weaken {V₁ V₂ : Ty → Type} {G₁' G₂' : Ctx V₁ V₂} {t : Ty}
    {w₁ : W V₁ t} {w₂ : W V₂ t} (hsub : ∀ p, p ∈ G₁' → p ∈ G₂') (h : M.rel G₁' t w₁ w₂) :
    M.rel G₂' t w₁ w₂ :=
  ⟨ArgRel.weaken hsub h.1, h.2⟩

/-- Context relation lifted pointwise across an `OutMetaKit`. -/
abbrev RelG {V₁ V₂ : Ty → Type} (G' : Ctx V₁ V₂) (G : Ctx (W V₁) (W V₂)) : Prop :=
  M.toRelKit.RelG G' G

theorem relG_nil {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} :
    M.RelG G' ([] : Ctx (W V₁) (W V₂)) :=
  M.toRelKit.relG_nil

theorem relG_cons {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    {t : Ty} {w₁ : W V₁ t} {w₂ : W V₂ t}
    (hw : M.rel G' t w₁ w₂) (hG : M.RelG G' G) : M.RelG G' (⟨t, (w₁, w₂)⟩ :: G) :=
  M.toRelKit.relG_cons hw hG

theorem relG_weaken {V₁ V₂ : Ty → Type} {G₁' G₂' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    (hsub : ∀ p, p ∈ G₁' → p ∈ G₂') (hG : M.RelG G₁' G) : M.RelG G₂' G :=
  M.toRelKit.relG_weaken hsub hG

theorem relG_freshOne {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    {t : Ty} (x : V₁ t) (y : V₂ t) (next : Nat) (hG : M.RelG G' G) :
    M.RelG (⟨t, (x, y)⟩ :: G') (⟨t, (M.fresh x next, M.fresh y next)⟩ :: G) :=
  M.toRelKit.relG_freshOne x y next hG

theorem relG_freshTup {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    (ts : List Ty) (xs : Tup V₁ ts) (ys : Tup V₂ ts) (next : Nat) (hG : M.RelG G' G) :
    M.RelG (Tup.zip xs ys ++ G')
      (Tup.zip (tupFreshWith M.fresh ts xs next) (tupFreshWith M.fresh ts ys next) ++ G) :=
  M.toRelKit.relG_freshTup ts xs ys next hG

theorem argRel_out {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    (hG : M.RelG G' G) {t : Ty} {a₁ : Arg (W V₁) t} {a₂ : Arg (W V₂) t}
    (ha : ArgRel G t a₁ a₂) : ArgRel G' t (outArg M.out a₁) (outArg M.out a₂) :=
  M.toRelKit.argRel_out hG ha

theorem trel_out {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {G : Ctx (W V₁) (W V₂)}
    (hG : M.RelG G' G) {ts : List Ty} {as₁ : Tup (Arg (W V₁)) ts} {as₂ : Tup (Arg (W V₂)) ts}
    (has : TRel (ArgRel G) as₁ as₂) :
    TRel (ArgRel G') (tupMapArg (fun _ => outArg M.out) as₁)
      (tupMapArg (fun _ => outArg M.out) as₂) :=
  M.toRelKit.trel_out hG has

end OutMetaKit

end RelKit

section PassFValGood

/-- Semantic invariant tying lowered `out : Arg Val t` and `k : FKey t` to `v : Val t` below
`next` in `fenv : FEnv`. -/
def PassFValGood (next : Nat) (fenv : FEnv) {t : Ty}
    (out : Arg Val t) (k : FKey t) (v : Val t) : Prop :=
  out.val = v ∧ FKey.FLt next k ∧ FKey.fev fenv k = v

/-- Pointwise `PassFValGood` context invariant parameterized by `out` and `key` projections. -/
def FCtxGood {W : Ty → Type}
    (out : ∀ {t : Ty}, W t → Arg Val t) (key : ∀ {t : Ty}, W t → FKey t)
    (next : Nat) (fenv : FEnv) (G : Ctx W Val) : Prop :=
  CtxPred (fun _ w v => PassFValGood next fenv (out w) (key w) v) G

namespace FCtxGood

section
variable {W : Ty → Type} {out : ∀ {t : Ty}, W t → Arg Val t} {key : ∀ {t : Ty}, W t → FKey t}

theorem cons {next : Nat} {fenv : FEnv} {G : Ctx W Val} {t : Ty} {w : W t} {v : Val t}
    (hw : PassFValGood next fenv (out w) (key w) v) (hG : FCtxGood out key next fenv G) :
    FCtxGood out key next fenv (⟨t, (w, v)⟩ :: G) :=
  CtxPred.cons hw hG

theorem append {next : Nat} {fenv : FEnv} {G₁ G₂ : Ctx W Val}
    (h₁ : FCtxGood out key next fenv G₁) (h₂ : FCtxGood out key next fenv G₂) :
    FCtxGood out key next fenv (G₁ ++ G₂) :=
  CtxPred.append h₁ h₂

theorem fupd {next next' i : Nat} {fenv : FEnv} {G : Ctx W Val} {t : Ty} (v : Val t)
    (hn : next ≤ next') (hi : next ≤ i) (hG : FCtxGood out key next fenv G) :
    FCtxGood out key next' (LeanQbe.T.fupd fenv i v) G :=
  CtxPred.mono (fun h => ⟨h.1, FKey.FLt.le hn h.2.1,
    by rw [FKey.fev_fupd v (FKey.FLt.le hi h.2.1), h.2.2]⟩) hG

theorem fupdTup {next next' start : Nat} {fenv : FEnv} {G : Ctx W Val}
    {ts : List Ty} (xs : Tup Val ts)
    (hn : next ≤ next') (hs : next ≤ start) (hG : FCtxGood out key next fenv G) :
    FCtxGood out key next' (LeanQbe.T.fupdTup fenv start xs) G :=
  CtxPred.mono (fun h => ⟨h.1, FKey.FLt.le hn h.2.1,
    by rw [FKey.fev_fupdTup xs (FKey.FLt.le hs h.2.1), h.2.2]⟩) hG

theorem freshOne {mk : ∀ {t : Ty}, Val t → Nat → W t}
    (hout : ∀ {t : Ty} (v : Val t) (k : Nat), out (mk v k) = .var v)
    (hkey : ∀ {t : Ty} (v : Val t) (k : Nat), key (mk v k) = .var k)
    {next : Nat} {fenv : FEnv} {G : Ctx W Val} {t : Ty} (v : Val t)
    (hG : FCtxGood out key next fenv G) :
    FCtxGood out key (next + 1) (LeanQbe.T.fupd fenv next v) (⟨t, (mk v next, v)⟩ :: G) :=
  cons (by simp [PassFValGood, hout, hkey, FKey.FLt, FKey.fev, fupd_eq])
    (fupd v (Nat.le_succ next) (Nat.le_refl next) hG)

theorem freshTup {mk : ∀ {t : Ty}, Val t → Nat → W t}
    (hout : ∀ {t : Ty} (v : Val t) (k : Nat), out (mk v k) = .var v)
    (hkey : ∀ {t : Ty} (v : Val t) (k : Nat), key (mk v k) = .var k) :
    ∀ {ts : List Ty} (xs : Tup Val ts) (next : Nat) {fenv : FEnv} {G : Ctx W Val},
      FCtxGood out key next fenv G →
      FCtxGood out key (next + ts.length) (LeanQbe.T.fupdTup fenv next xs)
        (Tup.zip (tupFreshWith mk ts xs next) xs ++ G)
  | [], (), next, fenv, G, hG => by simpa [tupFreshWith, Tup.zip, LeanQbe.T.fupdTup] using hG
  | t :: ts, (x, xs), next, fenv, G, hG => by
      have ih := freshTup hout hkey xs (next + 1)
        (fupd x (Nat.le_succ next) (Nat.le_refl next) hG)
      have hhead : PassFValGood (next + 1 + ts.length)
          (LeanQbe.T.fupdTup (LeanQbe.T.fupd fenv next x) (next + 1) xs)
          (out (mk x next)) (key (mk x next)) x := by
        rw [hout, hkey]
        refine ⟨rfl, show next < next + 1 + ts.length by omega, ?_⟩
        rw [FKey.fev_fupdTup xs (show FKey.FLt (next + 1) (.var next) from Nat.lt_succ_self next)]
        exact fupd_eq fenv next x
      have hres := cons hhead ih
      have hlen : next + 1 + ts.length = next + (t :: ts).length := by
        simp [List.length_cons]; omega
      rw [← hlen]; exact hres

theorem argRel_val {next : Nat} {fenv : FEnv} {G : Ctx W Val} {t : Ty} {a : Arg W t}
    {a₂ : Arg Val t} (hG : FCtxGood out key next fenv G) (ha : ArgRel G t a a₂) :
    (match a with | .var w => out w | .imm u => .imm u).val = a₂.val := by
  cases ha with | imm => rfl | var hm => exact (CtxPred.mem hG hm).1

theorem argRel_lt {next : Nat} {fenv : FEnv} {G : Ctx W Val} {t : Ty} {a : Arg W t}
    {a₂ : Arg Val t} (hG : FCtxGood out key next fenv G) (ha : ArgRel G t a a₂) :
    FKey.FLt next (match a with | .var w => key w | .imm u => .imm u) := by
  cases ha with | imm => trivial | var hm => exact (CtxPred.mem hG hm).2.1

theorem argRel_ev {next : Nat} {fenv : FEnv} {G : Ctx W Val} {t : Ty} {a : Arg W t}
    {a₂ : Arg Val t} (hG : FCtxGood out key next fenv G) (ha : ArgRel G t a a₂) :
    FKey.fev fenv (match a with | .var w => key w | .imm u => .imm u) = a₂.val := by
  cases ha with | imm => rfl | var hm => exact (CtxPred.mem hG hm).2.2

theorem trel_vals {next : Nat} {fenv : FEnv} {G : Ctx W Val} {ts : List Ty}
    {as : Tup (Arg W) ts} {as₂ : Tup (Arg Val) ts}
    (f : (t : Ty) → Arg W t → Arg Val t)
    (hf : ∀ {t : Ty} (a : Arg W t), f t a = match a with | .var w => out w | .imm u => .imm u)
    (hG : FCtxGood out key next fenv G) (has : TRel (ArgRel G) as as₂) :
    vals (tupMapArg f as) = vals as₂ :=
  TRel.tupMapArg_vals f (fun ha => by rw [hf]; exact argRel_val hG ha) has

theorem nil {next : Nat} {fenv : FEnv} :
    FCtxGood out key next fenv ([] : Ctx W Val) :=
  CtxPred.nil _

theorem mono {next next' : Nat} {fenv fenv' : FEnv} {G : Ctx W Val}
    (hn : next ≤ next') (hρ : ∀ {u} (k : FKey u), k.FLt next → k.fev fenv' = k.fev fenv)
    (hG : FCtxGood out key next fenv G) :
    FCtxGood out key next' fenv' G :=
  CtxPred.mono (fun h => ⟨h.1, FKey.FLt.le hn h.2.1, (hρ _ h.2.1).trans h.2.2⟩) hG

theorem weaken {next : Nat} {fenv : FEnv} {G₁ G₂ : Ctx W Val}
    (hsub : ∀ p ∈ G₁, p ∈ G₂) (hG : FCtxGood out key next fenv G₂) :
    FCtxGood out key next fenv G₁ :=
  CtxPred.weaken hsub hG

end

end FCtxGood

theorem PassFValGood.mono {next next' : Nat} {fenv fenv' : FEnv} {t : Ty}
    {out : Arg Val t} {k : FKey t} {v : Val t}
    (hn : next ≤ next') (hρ : ∀ {u} (k' : FKey u), k'.FLt next → k'.fev fenv' = k'.fev fenv)
    (h : PassFValGood next fenv out k v) :
    PassFValGood next' fenv' out k v :=
  ⟨h.1, FKey.FLt.le hn h.2.1, (hρ k h.2.1).trans h.2.2⟩

/-- Operand-level counterpart of `PassFValGood` for wrapped arguments `Arg W t`. -/
def PassFArgGood {W : Ty → Type}
    (out : ∀ {t : Ty}, W t → Arg Val t) (key : ∀ {t : Ty}, W t → FKey t)
    (next : Nat) (fenv : FEnv) {t : Ty} (a : Arg W t) (v : Val t) : Prop :=
  PassFValGood next fenv (outArg out a) (keyArg key a) v

/-- Tuple-level counterpart of `PassFArgGood`. -/
def PassFArgsGood {W : Ty → Type}
    (out : ∀ {t : Ty}, W t → Arg Val t) (key : ∀ {t : Ty}, W t → FKey t)
    (next : Nat) (fenv : FEnv) : {ts : List Ty} → Tup (Arg W) ts → Tup Val ts → Prop
  | [], (), () => True
  | _ :: _, (a, as), (v, vs) =>
      PassFArgGood out key next fenv a v ∧ PassFArgsGood out key next fenv as vs

namespace PassFArgGood
section
variable {W : Ty → Type} {out : ∀ {t : Ty}, W t → Arg Val t} {key : ∀ {t : Ty}, W t → FKey t}

theorem imm {next : Nat} {fenv : FEnv} {t : Ty} (c : Val t) :
    PassFArgGood out key next fenv (.imm c : Arg W t) c :=
  ⟨rfl, trivial, rfl⟩

theorem mono {next next' : Nat} {fenv fenv' : FEnv} {t : Ty} {a : Arg W t} {v : Val t}
    (hn : next ≤ next') (hρ : ∀ {u} (k : FKey u), k.FLt next → k.fev fenv' = k.fev fenv)
    (h : PassFArgGood out key next fenv a v) :
    PassFArgGood out key next' fenv' a v :=
  PassFValGood.mono hn hρ h

theorem fupd {next next' i : Nat} {fenv : FEnv} {u t : Ty} (x : Val u)
    (hn : next ≤ next') (hi : next ≤ i) {a : Arg W t} {v : Val t}
    (h : PassFArgGood out key next fenv a v) :
    PassFArgGood out key next' (LeanQbe.T.fupd fenv i x) a v :=
  mono hn (fun _ hk => FKey.fev_fupd x (FKey.FLt.le hi hk)) h

theorem fupdTup {next next' start : Nat} {fenv : FEnv} {ts : List Ty} (xs : Tup Val ts)
    (hn : next ≤ next') (hs : next ≤ start) {t : Ty} {a : Arg W t} {v : Val t}
    (h : PassFArgGood out key next fenv a v) :
    PassFArgGood out key next' (LeanQbe.T.fupdTup fenv start xs) a v :=
  mono hn (fun _ hk => FKey.fev_fupdTup xs (FKey.FLt.le hs hk)) h

theorem of_argRel {next : Nat} {fenv : FEnv} {G : Ctx W Val} {t : Ty}
    {a₁ : Arg W t} {a₂ : Arg Val t}
    (hG : FCtxGood out key next fenv G) :
    ArgRel G t a₁ a₂ → PassFArgGood out key next fenv a₁ a₂.val
  | .var hm => CtxPred.mem hG hm
  | .imm c => imm c

end
end PassFArgGood

namespace PassFArgsGood
section
variable {W : Ty → Type} {out : ∀ {t : Ty}, W t → Arg Val t} {key : ∀ {t : Ty}, W t → FKey t}

theorem mono {next next' : Nat} {fenv fenv' : FEnv}
    (hn : next ≤ next') (hρ : ∀ {u} (k : FKey u), k.FLt next → k.fev fenv' = k.fev fenv) :
    {ts : List Ty} → {as : Tup (Arg W) ts} → {vs : Tup Val ts} →
    PassFArgsGood out key next fenv as vs → PassFArgsGood out key next' fenv' as vs
  | [], (), (), _ => trivial
  | _ :: _, (_, _), (_, _), ⟨ha, has⟩ => ⟨PassFArgGood.mono hn hρ ha, mono hn hρ has⟩

theorem of_trel {next : Nat} {fenv : FEnv} {G : Ctx W Val} (hG : FCtxGood out key next fenv G) :
    {ts : List Ty} → {as₁ : Tup (Arg W) ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → PassFArgsGood out key next fenv as₁ (vals as₂)
  | [], (), (), .nil => trivial
  | _ :: _, (_, _), (_, _), .cons ha has =>
      ⟨PassFArgGood.of_argRel hG ha, of_trel hG has⟩

theorem out_vals {next : Nat} {fenv : FEnv} :
    {ts : List Ty} → {as : Tup (Arg W) ts} → {vs : Tup Val ts} →
    PassFArgsGood out key next fenv as vs →
    vals (tupMapArg (fun _ => outArg out) as) = vs
  | [], (), (), _ => rfl
  | _ :: _, (_, _), (_, _), ⟨ha, has⟩ => Prod.ext ha.1 (out_vals has)

end
end PassFArgsGood

end PassFValGood

section IdEnvKit

/-- Partial lexical identity environment mapping de Bruijn/fresh variable IDs to typed values.
Unifies pass-local `ABEnv`, `PEnv`, `CEnv`, `SimEnv`, `SpecSimEnv`, and `VEnv` definitions. -/
abbrev IdEnv : Type := Nat → Option ((t : Ty) × Val t)

namespace IdEnv

/-- Empty partial identity environment. -/
def empty : IdEnv := fun _ => none

/-- Bind identity `b` to `v`. -/
def upd (ρ : IdEnv) {t : Ty} (b : Nat) (v : Val t) : IdEnv :=
  fun k => if k = b then some ⟨t, v⟩ else ρ k

/-- Bind consecutive identities `b, b + 1, …` to tuple `xs`. -/
def updTup (ρ : IdEnv) (b : Nat) : {ts : List Ty} → Tup Val ts → IdEnv
  | [], () => ρ
  | _ :: _, (x, xs) => updTup (upd ρ b x) (b + 1) xs

theorem upd_eq (ρ : IdEnv) {t : Ty} (b : Nat) (v : Val t) :
    upd ρ b v b = some ⟨t, v⟩ := by
  dsimp only [upd]; exact ite_eq_left rfl

theorem upd_ne (ρ : IdEnv) {t : Ty} {b k : Nat} (v : Val t) (h : k ≠ b) :
    upd ρ b v k = ρ k := by
  dsimp only [upd]; exact ite_eq_right h

theorem updTup_nil (ρ : IdEnv) (b : Nat) : updTup ρ b (ts := []) () = ρ := rfl

theorem updTup_cons (ρ : IdEnv) (b : Nat) {t : Ty} {ts : List Ty} (x : Val t) (xs : Tup Val ts) :
    updTup ρ b (ts := t :: ts) (x, xs) = updTup (upd ρ b x) (b + 1) xs := rfl

theorem updTup_lt (ρ : IdEnv) :
    {ts : List Ty} → (xs : Tup Val ts) → {b k : Nat} → k < b → updTup ρ b xs k = ρ k
  | [], (), _, _, _ => rfl
  | _ :: _, (x, xs), b, k, hk => by
    dsimp only [updTup]
    rw [updTup_lt (upd ρ b x) xs (by omega)]
    exact upd_ne ρ x (by omega)

/-- Evaluate an `FKey t` against a partial `IdEnv` via `castTy`. -/
def evalFKey (ρ : IdEnv) : {t : Ty} → FKey t → Option (Val t)
  | _, .imm c => some c
  | t, .var i =>
    match ρ i with
    | some ⟨t', v⟩ => castTy t' t v
    | none => none

theorem evalFKey_imm (ρ : IdEnv) {t : Ty} (c : Val t) :
    evalFKey ρ (.imm c : FKey t) = some c := rfl

theorem evalFKey_mono {ρ ρ' : IdEnv} {b : Nat} (hρ : ∀ k, k < b → ρ' k = ρ k) {t : Ty} :
    {k : FKey t} → k.FLt b → evalFKey ρ' k = evalFKey ρ k
  | .imm _, _ => rfl
  | .var i, hk => by dsimp only [evalFKey]; rw [hρ i hk]

theorem evalFKey_upd {ρ : IdEnv} {b : Nat} {u : Ty} (v : Val u) {t : Ty} {k : FKey t}
    (hk : k.FLt b) : evalFKey (upd ρ b v) k = evalFKey ρ k :=
  evalFKey_mono (fun _ h => upd_ne ρ v (Nat.ne_of_lt h)) hk

theorem evalFKey_updTup {ρ : IdEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {t : Ty} {k : FKey t} (hk : k.FLt b) : evalFKey (updTup ρ b xs) k = evalFKey ρ k :=
  evalFKey_mono (fun _ h => updTup_lt ρ xs h) hk

theorem evalFKey_upd_self (ρ : IdEnv) {t : Ty} (b : Nat) (v : Val t) :
    evalFKey (upd ρ b v) (.var b : FKey t) = some v := by
  dsimp only [evalFKey]
  rw [upd_eq]
  cases t with
  | bool => rfl
  | bits _ => exact dite_eq_left rfl
  | float _ => exact dite_eq_left rfl
  | pair a b' =>
    dsimp only [castTy]
    cases ha : tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue ea =>
      cases hb : tyDecEq b' b' with
      | isFalse h => exact absurd rfl h
      | isTrue eb => cases ea; cases eb; rfl

end IdEnv

end IdEnvKit

end LeanQbe.T
