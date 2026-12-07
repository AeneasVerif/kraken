module

public import LeanQbe.T.FoldLemmas1
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassEnvKit
import LeanQbe.T.FoldSimpKit

/-!
# Correctness of `fold`

Relational `Wf` invariants (`FRelG`, `OpRel.simpAct_eq`, `OpRel.simpProv?_rel`,
`OpRel.foldEmitCore_rel`, `OpRel.peekWant2_eq`) and closed-function `fold_wp`, `fold_wf`,
`Func.fold_spec`, and `Func.fold_wf` theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## `Wf` relations for `fold` -/

section
variable {V₁ V₂ : Ty → Type}

/-- Relational invariant for `BitsExt`. -/
inductive BitsExtRel (G' : Ctx V₁ V₂) {n : Nat} : BitsExt V₁ n → BitsExt V₂ n → Prop
  | mk (kind : ExtKind) {m : Nat} (hpos : 0 < m) (hlt : m < n)
      {s₁ : Arg V₁ (.bits m)} {s₂ : Arg V₂ (.bits m)} {sk : FKey (.bits m)}
      (hs : ArgRel G' (.bits m) s₁ s₂) :
      BitsExtRel G' ⟨kind, m, hpos, hlt, s₁, sk⟩ ⟨kind, m, hpos, hlt, s₂, sk⟩

/-- Relational invariant for extension provenance `ExtDef`. -/
@[expose] def ExtDefRel (G' : Ctx V₁ V₂) : {t : Ty} → ExtDef V₁ t → ExtDef V₂ t → Prop
  | .bits _, some e₁, some e₂ => BitsExtRel G' e₁ e₂
  | .bits _, none, none => True
  | .bits _, _, _ => False
  | .bool, _, _ | .float _, _, _ | .pair _ _, _, _ => True

/-- Relational invariant for unary-involution provenance `UnInv`. -/
inductive UnInvRel (G' : Ctx V₁ V₂) {t : Ty} : UnInv V₁ t → UnInv V₂ t → Prop
  | mk (kind : InvKind) {s₁ : Arg V₁ t} {s₂ : Arg V₂ t} {sk : FKey t}
      (hs : ArgRel G' t s₁ s₂) : UnInvRel G' ⟨kind, s₁, sk⟩ ⟨kind, s₂, sk⟩

/-- Relational invariant for optional unary-involution provenance `Option (UnInv V t)`. -/
@[expose] def UnInvOptRel (G' : Ctx V₁ V₂) {t : Ty} : Option (UnInv V₁ t) → Option
  (UnInv V₂ t) → Prop
  | some iv₁, some iv₂ => UnInvRel G' iv₁ iv₂
  | none, none => True
  | _, _ => False

/-- Relational invariant for `BitsIdiom`. -/
inductive BitsIdiomRel (G' : Ctx V₁ V₂) : {n : Nat} → BitsIdiom V₁ n → BitsIdiom V₂ n → Prop
  | none {n : Nat} : BitsIdiomRel G' (n := n) .none .none
  | addPlain {n : Nat} {a₁ b₁ : Arg V₁ (.bits n)} {a₂ b₂ : Arg V₂ (.bits n)}
      {ak bk : FKey (.bits n)} (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂) :
      BitsIdiomRel G' (.addPlain a₁ b₁ ak bk) (.addPlain a₂ b₂ ak bk)
  | subPlain {n : Nat} {a₁ b₁ : Arg V₁ (.bits n)} {a₂ b₂ : Arg V₂ (.bits n)}
      {ak bk : FKey (.bits n)} (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂) :
      BitsIdiomRel G' (.subPlain a₁ b₁ ak bk) (.subPlain a₂ b₂ ak bk)
  | addcSum {n : Nat} {a₁ b₁ : Arg V₁ (.bits n)} {a₂ b₂ : Arg V₂ (.bits n)}
      {ak bk : FKey (.bits n)} {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} {ck : FKey .bool}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂)
      (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.addcSum a₁ b₁ ak bk c₁ ck) (.addcSum a₂ b₂ ak bk c₂ ck)
  | subbDiff {n : Nat} {a₁ b₁ : Arg V₁ (.bits n)} {a₂ b₂ : Arg V₂ (.bits n)}
      {ak bk : FKey (.bits n)} {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} {ck : FKey .bool}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂)
      (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.subbDiff a₁ b₁ ak bk c₁ ck) (.subbDiff a₂ b₂ ak bk c₂ ck)
  | addcChain {n : Nat} {s1Key : FKey (.bits n)} {c1Key coutKey : FKey .bool}
      {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.addcChain s1Key c1Key c₁ coutKey) (.addcChain s1Key c1Key c₂ coutKey)
  | ofBoolVal {n : Nat} (hpos : 0 < n) {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} {ck : FKey .bool}
      (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.ofBoolVal hpos c₁ ck) (.ofBoolVal hpos c₂ ck)
  | selectConst {n : Nat} {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} {ck : FKey .bool}
      {k1 k2 : BitVec n} (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.selectConst c₁ ck k1 k2) (.selectConst c₂ ck k1 k2)
  | addOfBool {n : Nat} (hpos : 0 < n) {a₁ : Arg V₁ (.bits n)} {a₂ : Arg V₂ (.bits n)}
      {ak : FKey (.bits n)} {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} {ck : FKey .bool}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.addOfBool hpos a₁ ak c₁ ck) (.addOfBool hpos a₂ ak c₂ ck)
  | subOfBool {n : Nat} (hpos : 0 < n) {a₁ : Arg V₁ (.bits n)} {a₂ : Arg V₂ (.bits n)}
      {ak : FKey (.bits n)} {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} {ck : FKey .bool}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.subOfBool hpos a₁ ak c₁ ck) (.subOfBool hpos a₂ ak c₂ ck)
  | trunc64 {s₁ : Arg V₁ i64} {s₂ : Arg V₂ i64} {sk : FKey i64} (hs : ArgRel G' i64 s₁ s₂) :
      BitsIdiomRel G' (.trunc64 s₁ sk) (.trunc64 s₂ sk)
  | half32 (isHi : Bool) {s₁ : Arg V₁ i64} {s₂ : Arg V₂ i64} {sk : FKey i64}
      (hs : ArgRel G' i64 s₁ s₂) :
      BitsIdiomRel G' (.half32 isHi s₁ sk) (.half32 isHi s₂ sk)
  | mulSame32 (isHi : Bool) {a₁ b₁ : Arg V₁ i64} {a₂ b₂ : Arg V₂ i64} {ak bk : FKey i64}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.mulSame32 isHi a₁ b₁ ak bk) (.mulSame32 isHi a₂ b₂ ak bk)
  | mulLoHi32 {a₁ b₁ : Arg V₁ i64} {a₂ b₂ : Arg V₂ i64} {ak bk : FKey i64}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.mulLoHi32 a₁ b₁ ak bk) (.mulLoHi32 a₂ b₂ ak bk)
  | p00Lo32 {a₁ b₁ : Arg V₁ i64} {a₂ b₂ : Arg V₂ i64} {ak bk : FKey i64}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.p00Lo32 a₁ b₁ ak bk) (.p00Lo32 a₂ b₂ ak bk)
  | midPart (m0 m1 m2 : Bool) {a₁ b₁ : Arg V₁ i64} {a₂ b₂ : Arg V₂ i64} {ak bk : FKey i64}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.midPart m0 m1 m2 a₁ b₁ ak bk) (.midPart m0 m1 m2 a₂ b₂ ak bk)
  | midShl32 {a₁ b₁ : Arg V₁ i64} {a₂ b₂ : Arg V₂ i64} {ak bk : FKey i64}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.midShl32 a₁ b₁ ak bk) (.midShl32 a₂ b₂ ak bk)
  | crossSum32 {a₁ b₁ : Arg V₁ i64} {a₂ b₂ : Arg V₂ i64} {ak bk : FKey i64}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.crossSum32 a₁ b₁ ak bk) (.crossSum32 a₂ b₂ ak bk)
  | crossShl32 {a₁ b₁ : Arg V₁ i64} {a₂ b₂ : Arg V₂ i64} {ak bk : FKey i64}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.crossShl32 a₁ b₁ ak bk) (.crossShl32 a₂ b₂ ak bk)
  | hiPart (h0 h1 h2 h3 : Bool) {a₁ b₁ : Arg V₁ i64} {a₂ b₂ : Arg V₂ i64} {ak bk : FKey i64}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.hiPart h0 h1 h2 h3 a₁ b₁ ak bk) (.hiPart h0 h1 h2 h3 a₂ b₂ ak bk)

/-- Relational invariant for `BoolIdiom`. -/
inductive BoolIdiomRel (G' : Ctx V₁ V₂) : BoolIdiom V₁ → BoolIdiom V₂ → Prop
  | none : BoolIdiomRel G' .none .none
  | chainFlag2 {c1Key outKey : FKey .bool} {o₁ : Arg V₁ .bool} {o₂ : Arg V₂ .bool}
      (ho : ArgRel G' .bool o₁ o₂) :
      BoolIdiomRel G' (.chainFlag2 c1Key o₁ outKey) (.chainFlag2 c1Key o₂ outKey)
  | carry1 (n : Nat) {a₁ b₁ : Arg V₁ (.bits n)} {a₂ b₂ : Arg V₂ (.bits n)}
      {ak bk : FKey (.bits n)} (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂) :
      BoolIdiomRel G' (.carry1 n a₁ b₁ ak bk) (.carry1 n a₂ b₂ ak bk)
  | borrow1 (n : Nat) {a₁ b₁ : Arg V₁ (.bits n)} {a₂ b₂ : Arg V₂ (.bits n)}
      {ak bk : FKey (.bits n)} (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂) :
      BoolIdiomRel G' (.borrow1 n a₁ b₁ ak bk) (.borrow1 n a₂ b₂ ak bk)
  | borrow2 (n : Nat) {a₁ b₁ : Arg V₁ (.bits n)} {a₂ b₂ : Arg V₂ (.bits n)}
      {ak bk : FKey (.bits n)} {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} {ck : FKey .bool}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂)
      (hc : ArgRel G' .bool c₁ c₂) :
      BoolIdiomRel G' (.borrow2 n a₁ b₁ ak bk c₁ ck) (.borrow2 n a₂ b₂ ak bk c₂ ck)

/-- Relational invariant for `IdiomDef`. -/
@[expose] def IdiomDefRel (G' : Ctx V₁ V₂) : {t : Ty} → IdiomDef V₁ t → IdiomDef V₂ t → Prop
  | .bits _, i₁, i₂ => BitsIdiomRel G' i₁ i₂
  | .bool, i₁, i₂ => BoolIdiomRel G' i₁ i₂
  | .float _, _, _ | .pair _ _, _, _ => True

theorem IdiomDefRel.none {G' : Ctx V₁ V₂} {t : Ty} :
    IdiomDefRel G' (IdiomDef.none (t := t)) (IdiomDef.none (t := t)) := by
  cases t <;> first | exact BitsIdiomRel.none | exact BoolIdiomRel.none | trivial

theorem BitsIdiomRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n} :
    BitsIdiomRel G₁ i₁ i₂ → BitsIdiomRel G₂ i₁ i₂
  | .none => .none
  | .addPlain ha hb => .addPlain (ha.weaken hsub) (hb.weaken hsub)
  | .subPlain ha hb => .subPlain (ha.weaken hsub) (hb.weaken hsub)
  | .addcSum ha hb hc => .addcSum (ha.weaken hsub) (hb.weaken hsub) (hc.weaken hsub)
  | .subbDiff ha hb hc => .subbDiff (ha.weaken hsub) (hb.weaken hsub) (hc.weaken hsub)
  | .addcChain hc => .addcChain (hc.weaken hsub)
  | .ofBoolVal hpos hc => .ofBoolVal hpos (hc.weaken hsub)
  | .selectConst hc => .selectConst (hc.weaken hsub)
  | .addOfBool hpos ha hc => .addOfBool hpos (ha.weaken hsub) (hc.weaken hsub)
  | .subOfBool hpos ha hc => .subOfBool hpos (ha.weaken hsub) (hc.weaken hsub)
  | .trunc64 hs => .trunc64 (hs.weaken hsub)
  | .half32 isHi hs => .half32 isHi (hs.weaken hsub)
  | .mulSame32 isHi ha hb => .mulSame32 isHi (ha.weaken hsub) (hb.weaken hsub)
  | .mulLoHi32 ha hb => .mulLoHi32 (ha.weaken hsub) (hb.weaken hsub)
  | .p00Lo32 ha hb => .p00Lo32 (ha.weaken hsub) (hb.weaken hsub)
  | .midPart m0 m1 m2 ha hb => .midPart m0 m1 m2 (ha.weaken hsub) (hb.weaken hsub)
  | .midShl32 ha hb => .midShl32 (ha.weaken hsub) (hb.weaken hsub)
  | .crossSum32 ha hb => .crossSum32 (ha.weaken hsub) (hb.weaken hsub)
  | .crossShl32 ha hb => .crossShl32 (ha.weaken hsub) (hb.weaken hsub)
  | .hiPart h0 h1 h2 h3 ha hb => .hiPart h0 h1 h2 h3 (ha.weaken hsub) (hb.weaken hsub)

theorem BoolIdiomRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {i₁ : BoolIdiom V₁} {i₂ : BoolIdiom V₂} :
    BoolIdiomRel G₁ i₁ i₂ → BoolIdiomRel G₂ i₁ i₂
  | .none => .none
  | .chainFlag2 ho => .chainFlag2 (ho.weaken hsub)
  | .carry1 n ha hb => .carry1 n (ha.weaken hsub) (hb.weaken hsub)
  | .borrow1 n ha hb => .borrow1 n (ha.weaken hsub) (hb.weaken hsub)
  | .borrow2 n ha hb hc => .borrow2 n (ha.weaken hsub) (hb.weaken hsub) (hc.weaken hsub)

theorem IdiomDefRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {i₁ : IdiomDef V₁ t} {i₂ : IdiomDef V₂ t} (h : IdiomDefRel G₁ i₁ i₂) :
    IdiomDefRel G₂ i₁ i₂ := by
  cases t with
  | bits _ => exact BitsIdiomRel.weaken hsub h
  | bool => exact BoolIdiomRel.weaken hsub h
  | float _ | pair _ _ => trivial

theorem ExtDefRel.none {G' : Ctx V₁ V₂} {t : Ty} :
    ExtDefRel G' (ExtDef.none (t := t)) (ExtDef.none (t := t)) := by cases t <;> trivial

theorem ExtDefRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {e₁ : ExtDef V₁ t} {e₂ : ExtDef V₂ t} (h : ExtDefRel G₁ e₁ e₂) :
    ExtDefRel G₂ e₁ e₂ := by
  cases t with
  | bits _ =>
    cases e₁ <;> cases e₂
    · trivial
    · exact False.elim h
    · exact False.elim h
    · cases h with | mk k hpos hlt hs => exact .mk k hpos hlt (ArgRel.weaken hsub hs)
  | bool | float _ | pair _ _ => trivial

theorem UnInvRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {iv₁ : UnInv V₁ t} {iv₂ : UnInv V₂ t} : UnInvRel G₁ iv₁ iv₂ → UnInvRel G₂ iv₁ iv₂
  | .mk k hs => .mk k (ArgRel.weaken hsub hs)

theorem UnInvOptRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {iv₁ : Option (UnInv V₁ t)} {iv₂ : Option (UnInv V₂ t)} :
    UnInvOptRel G₁ iv₁ iv₂ → UnInvOptRel G₂ iv₁ iv₂ := by
  cases iv₁ <;> cases iv₂ <;> intro h <;> first | exact h | exact UnInvRel.weaken hsub h

/-- Value relation for `FVal` entries in `FRelG`. -/
@[expose] def FValRel (G' : Ctx V₁ V₂) {t : Ty} (w₁ : FVal V₁ t) (w₂ : FVal V₂ t) : Prop :=
  ArgRel G' t w₁.out w₂.out ∧ w₁.key = w₂.key ∧
  ExtDefRel G' w₁.ext w₂.ext ∧ UnInvOptRel G' w₁.inv w₂.inv ∧ IdiomDefRel G' w₁.idiom w₂.idiom

theorem FValRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {w₁ : FVal V₁ t} {w₂ : FVal V₂ t} (h : FValRel G₁ w₁ w₂) : FValRel G₂ w₁ w₂ :=
  ⟨ArgRel.weaken hsub h.1, h.2.1, h.2.2.1.weaken hsub, h.2.2.2.1.weaken hsub,
    h.2.2.2.2.weaken hsub⟩

/-- Two `FVal` contexts are related when output operands, keys, and provenances match. -/
@[expose] def FRelG (G' : Ctx V₁ V₂) (G : Ctx (FVal V₁) (FVal V₂)) : Prop :=
  ∀ p ∈ G, FValRel G' p.2.1 p.2.2

private def fRelKit : RelKit FVal where
  out w := w.out
  fresh v b := FVal.fresh v b
  rel G' _ w₁ w₂ := FValRel G' w₁ w₂
  rel_weaken hsub _ _ _ h := h.weaken hsub
  rel_out h := h.1
  rel_fresh _ hmem := ⟨.var hmem, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩

theorem FRelG.cons {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {t : Ty} {w₁ : FVal V₁ t} {w₂ : FVal V₂ t} (hw : FValRel G' w₁ w₂) :
    FRelG G' (⟨t, w₁, w₂⟩ :: G) := fRelKit.relG_cons hw hG

theorem FRelG.append {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {H : Ctx (FVal V₁) (FVal V₂)} (hH : FRelG G' H) : FRelG G' (H ++ G) :=
  fRelKit.relG_append hH hG

theorem FRelG.weaken {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {G'' : Ctx V₁ V₂} (hsub : ∀ p ∈ G', p ∈ G'') : FRelG G'' G :=
  fRelKit.relG_weaken hsub hG

theorem FRelG.freshFVals {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (b : Nat) :
    FRelG (Tup.zip xs₁ xs₂ ++ G')
      (Tup.zip (freshFVals ts xs₁ b) (freshFVals ts xs₂ b) ++ G) := by
  intro p hp
  exact fRelKit.relG_freshTup (ts := ts) xs₁ xs₂ b hG p (by simpa [freshFVals, fRelKit] using hp)

theorem FRelG.freshOne {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {t : Ty} (v₁ : V₁ t) (v₂ : V₂ t) (b : Nat) :
    FRelG (⟨t, v₁, v₂⟩ :: G') (⟨t, FVal.fresh v₁ b, FVal.fresh v₂ b⟩ :: G) :=
  fRelKit.relG_freshOne v₁ v₂ b hG

private theorem FRelG.cons_ext {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {n : Nat} {r₁ : V₁ (.bits n)} {r₂ : V₂ (.bits n)} {b : Nat}
    {e₁ : BitsExt V₁ n} {e₂ : BitsExt V₂ n} (he : BitsExtRel G' e₁ e₂)
    {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n} (hi : BitsIdiomRel G' i₁ i₂) :
    FRelG (Tup.zip (as := [.bits n]) (r₁, ()) (r₂, ()) ++ G')
      (⟨.bits n, ⟨.var r₁, .var b, some e₁, none, i₁⟩,
                 ⟨.var r₂, .var b, some e₂, none, i₂⟩⟩ :: G) :=
  (hG.weaken (fun _ hp => List.mem_cons_of_mem _ hp)).cons
    ⟨.var List.mem_cons_self, rfl,
      ExtDefRel.weaken (fun _ hp => List.mem_cons_of_mem _ hp) he, trivial,
      hi.weaken (fun _ hp => List.mem_cons_of_mem _ hp)⟩

private theorem FRelG.cons_inv {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {t : Ty} {r₁ : V₁ t} {r₂ : V₂ t} {b : Nat} (k : InvKind)
    {s₁ : Arg V₁ t} {s₂ : Arg V₂ t} (hs : ArgRel G' t s₁ s₂) {sk : FKey t} :
    FRelG (Tup.zip (as := [t]) (r₁, ()) (r₂, ()) ++ G')
      (⟨t, ⟨.var r₁, .var b, .none, some ⟨k, s₁, sk⟩, .none⟩,
           ⟨.var r₂, .var b, .none, some ⟨k, s₂, sk⟩, .none⟩⟩ :: G) :=
  (hG.weaken (fun _ hp => List.mem_cons_of_mem _ hp)).cons
    ⟨.var List.mem_cons_self, rfl, ExtDefRel.none,
      .mk k (ArgRel.weaken (fun _ hp => List.mem_cons_of_mem _ hp) hs), IdiomDefRel.none⟩

private theorem FRelG.cons_idiom {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {t : Ty} {r₁ : V₁ t} {r₂ : V₂ t} {b : Nat}
    {i₁ : IdiomDef V₁ t} {i₂ : IdiomDef V₂ t} (hi : IdiomDefRel G' i₁ i₂) :
    FRelG (Tup.zip (as := [t]) (r₁, ()) (r₂, ()) ++ G')
      (⟨t, ⟨.var r₁, .var b, .none, none, i₁⟩,
           ⟨.var r₂, .var b, .none, none, i₂⟩⟩ :: G) :=
  (hG.weaken (fun _ hp => List.mem_cons_of_mem _ hp)).cons
    ⟨.var List.mem_cons_self, rfl, ExtDefRel.none, trivial,
      hi.weaken (fun _ hp => List.mem_cons_of_mem _ hp)⟩

private theorem FRelG.cons_two_first {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)}
    (hG : FRelG G' G) {t₀ t₁ : Ty} (x₀ : V₁ t₀) (x₁ : V₁ t₁) (y₀ : V₂ t₀) (y₁ : V₂ t₁) {b : Nat}
    {i₁ : IdiomDef V₁ t₀} {i₂ : IdiomDef V₂ t₀}
    (hi : IdiomDefRel (Tup.zip (as := [t₀, t₁]) (x₀, x₁, ()) (y₀, y₁, ()) ++ G') i₁ i₂) :
    FRelG (Tup.zip (as := [t₀, t₁]) (x₀, x₁, ()) (y₀, y₁, ()) ++ G')
      (⟨t₀, ⟨.var x₀, .var b, .none, none, i₁⟩,
            ⟨.var y₀, .var b, .none, none, i₂⟩⟩ :: G) :=
  (hG.weaken (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).cons
    ⟨.var List.mem_cons_self, rfl, ExtDefRel.none, trivial, hi⟩

private theorem FRelG.cons_two_second {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)}
    (hG : FRelG G' G) {t₀ t₁ : Ty} (x₀ : V₁ t₀) (x₁ : V₁ t₁) (y₀ : V₂ t₀) (y₁ : V₂ t₁) {b : Nat}
    {i₁ : IdiomDef V₁ t₁} {i₂ : IdiomDef V₂ t₁}
    (hi : IdiomDefRel (Tup.zip (as := [t₀, t₁]) (x₀, x₁, ()) (y₀, y₁, ()) ++ G') i₁ i₂) :
    FRelG (Tup.zip (as := [t₀, t₁]) (x₀, x₁, ()) (y₀, y₁, ()) ++ G')
      (⟨t₁, ⟨.var x₁, .var (b + 1), .none, none, i₁⟩,
            ⟨.var y₁, .var (b + 1), .none, none, i₂⟩⟩ :: G) :=
  (hG.weaken (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).cons
    ⟨.var (List.mem_cons_of_mem _ List.mem_cons_self), rfl, ExtDefRel.none, trivial, hi⟩

variable {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)}

theorem ArgRel.imm?_eq {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} :
    ArgRel G' t a₁ a₂ → a₁.imm? = a₂.imm? := argRel_imm?_eq

theorem ArgRel.isZero_eq {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (h : ArgRel G' t a₁ a₂) :
    isZeroArg? a₁ = isZeroArg? a₂ := by simp only [isZeroArg?, h.imm?_eq]

theorem ArgRel.isOnes_eq {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (h : ArgRel G' t a₁ a₂) :
    isOnesArg? a₁ = isOnesArg? a₂ := by simp only [isOnesArg?, h.imm?_eq]

theorem ArgRel.isOne_eq {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (h : ArgRel G' t a₁ a₂) :
    isOneArg? a₁ = isOneArg? a₂ := by simp only [isOneArg?, h.imm?_eq]

theorem ArgRel.fout (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t} :
    ArgRel G t a₁ a₂ → ArgRel G' t a₁.fout a₂.fout
  | .var h => (hG _ h).1 | .imm _ => .imm _

theorem ArgRel.fkey_eq (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t} :
    ArgRel G t a₁ a₂ → a₁.fkey = a₂.fkey
  | .var h => (hG _ h).2.1 | .imm _ => rfl

theorem ArgRel.fext_rel (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t} :
    ArgRel G t a₁ a₂ → ExtDefRel G' a₁.fext a₂.fext
  | .var h => (hG _ h).2.2.1 | .imm _ => ExtDefRel.none

theorem ArgRel.finv_rel (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t} :
    ArgRel G t a₁ a₂ → UnInvOptRel G' a₁.finv a₂.finv
  | .var h => (hG _ h).2.2.2.1 | .imm _ => trivial

theorem ArgRel.fidiom_rel (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t} :
    ArgRel G t a₁ a₂ → IdiomDefRel G' a₁.fidiom a₂.fidiom
  | .var h => (hG _ h).2.2.2.2 | .imm _ => IdiomDefRel.none

/-- Relational invariant for `narrowCmp`. -/
inductive NarrowCmpRel (G' : Ctx V₁ V₂) : NarrowCmp V₁ → NarrowCmp V₂ → Prop
  | mk {w : Nat} {o : CmpOp} {l₁ r₁ : Arg V₁ (.bits w)} {l₂ r₂ : Arg V₂ (.bits w)}
      {lk rk : FKey (.bits w)} (hl : ArgRel G' (.bits w) l₁ l₂)
      (hr : ArgRel G' (.bits w) r₁ r₂) :
      NarrowCmpRel G' ⟨w, o, l₁, r₁, lk, rk⟩ ⟨w, o, l₂, r₂, lk, rk⟩

private theorem narrowCmpCore_rel (hG : FRelG G' G) {n : Nat} (o : CmpOp)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    NarrowCmpRel G' (narrowCmpCore o n a₁ b₁) (narrowCmpCore o n a₂ b₂) := by
  have hbase : NarrowCmpRel G' ⟨n, o, a₁.fout, b₁.fout, a₁.fkey, b₁.fkey⟩
      ⟨n, o, a₂.fout, b₂.fout, a₂.fkey, b₂.fkey⟩ := by
    rw [ha.fkey_eq hG, hb.fkey_eq hG]; exact .mk (ha.fout hG) (hb.fout hG)
  have hfeA := ha.fext_rel hG; have hfeB := hb.fext_rel hG
  dsimp only [narrowCmpCore]; rw [(hb.fout hG).imm?_eq]
  cases ha₁ : a₁.fext <;> cases ha₂ : a₂.fext <;> rw [ha₁, ha₂] at hfeA
  · exact hbase
  · exact False.elim hfeA
  · exact False.elim hfeA
  · cases hfeA with
    | @mk ka m₁ hposa hlta _ _ _ hsa =>
      cases b₂.fout.imm? with
      | some c =>
        dsimp only; cases ka
        · by_cases hfit : ((c.setWidth m₁).signExtend n == c) = true
          · simp only [hfit, ↓reduceIte]; exact .mk hsa (.imm _)
          · simp only [hfit, Bool.false_eq_true, ↓reduceIte]; exact hbase
        · by_cases hfit : ((c.setWidth m₁).setWidth n == c) = true
          · simp only [hfit, ↓reduceIte]; exact .mk hsa (.imm _)
          · simp only [hfit, Bool.false_eq_true, ↓reduceIte]; exact hbase
      | none =>
        dsimp only
        cases hb₁ : b₁.fext <;> cases hb₂ : b₂.fext <;> rw [hb₁, hb₂] at hfeB
        · exact hbase
        · exact False.elim hfeB
        · exact False.elim hfeB
        · cases hfeB with
          | @mk kb m₂ hposb hltb _ _ _ hsb =>
            dsimp only; cases ka <;> cases kb <;> dsimp only
            · by_cases hm : m₁ = m₂
              · simp only [hm, ↓reduceDIte]; subst hm; exact .mk hsa hsb
              · simp only [hm, ↓reduceDIte]; exact hbase
            · exact hbase
            · exact hbase
            · by_cases hm : m₁ = m₂
              · simp only [hm, ↓reduceDIte]; subst hm; exact .mk hsa hsb
              · simp only [hm, ↓reduceDIte]; exact hbase

theorem narrowCmp_rel (hG : FRelG G' G) {n : Nat} (o : CmpOp)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    NarrowCmpRel G' (narrowCmp o n a₁ b₁) (narrowCmp o n a₂ b₂) := by
  dsimp only [narrowCmp]; rw [(ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq]
  cases a₂.fout.imm? <;> cases b₂.fout.imm?
  · exact narrowCmpCore_rel hG o ha hb
  · exact narrowCmpCore_rel hG o ha hb
  · exact narrowCmpCore_rel hG o.swap hb ha
  · exact narrowCmpCore_rel hG o ha hb

theorem TRel.fout (hG : FRelG G' G) {ts : List Ty} {as₁ : Tup (Arg (FVal V₁)) ts}
    {as₂ : Tup (Arg (FVal V₂)) ts} (h : TRel (ArgRel G) as₁ as₂) :
    TRel (ArgRel G') (tupMapArg (fun _ => Arg.fout) as₁) (tupMapArg (fun _ => Arg.fout) as₂) :=
  TRel.tupMapArg_rel (fun _ => Arg.fout) (fun _ => Arg.fout) (fun ha => ha.fout hG) h

theorem TRel.imm?_eq {ts : List Ty} {as₁ : Tup (Arg V₁) ts} {as₂ : Tup (Arg V₂) ts}
    (h : TRel (ArgRel G') as₁ as₂) : tupImms? as₁ = tupImms? as₂ :=
  TRel.tupImms?_eq (fun ha => ha.imm?_eq) h

theorem OpRel.simpAct_eq (hG : FRelG G' G) :
    ∀ {sig rs : List Ty} {code : OpCode sig rs}
      {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig},
      TRel (ArgRel G) args₁ args₂ →
      ({ code := code, args := args₁ } : Op (FVal V₁) rs).simpAct =
      ({ code := code, args := args₂ } : Op (FVal V₂) rs).simpAct := by
  intro sig rs code args₁ args₂ hargs
  delta Op.simpAct; dsimp only
  have hite_f : ∀ {α : Type} (x y : α), (if false = true then x else y) = y := fun _ _ => rfl
  cases code.isEffectful with
  | true => rfl
  | false =>
  rw [hite_f, hite_f]
  rw [TRel.imm?_eq (TRel.fout hG hargs)]
  cases (tupImms? (tupMapArg (fun _ => Arg.fout) args₂)).bind code.eval? with
  | some _ => rfl
  | none =>
    dsimp only
    cases code with
    | copy _ => rfl
    | neg t => cases t <;> rfl
    | add _ | sub _ | mul _ | and _ | or _ | xor _ | shl _ | lshr _ | ashr _ | rotl _ | rotr _
    | udiv _ | sdiv _ | urem _ | srem _ | udiv0 _ | sdiv0 _ | umulw _ | smulw _ =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩
      dsimp only
      have ha' := ha.fout hG; have hb' := hb.fout hG
      simp only [ha'.isZero_eq, hb'.isZero_eq, ha'.isOnes_eq, hb'.isOnes_eq,
        ha'.isOne_eq, hb'.isOne_eq, hb'.imm?_eq, ha.fkey_eq hG, hb.fkey_eq hG]
    | cmp o t _ h =>
      subst h; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩
      cases t with
      | bits n =>
        dsimp only; have hnc := narrowCmp_rel hG o ha hb
        generalize narrowCmp o n a₁ b₁ = nc₁ at hnc ⊢
        generalize narrowCmp o n a₂ b₂ = nc₂ at hnc ⊢
        cases hnc with | mk _ hr => simp only [hr.imm?_eq]
      | float f => rfl
      | bool =>
        change (if (!Ty.bool.hasFloat && a₁.fkey == b₁.fkey) = true then
            some (SimpElem.imm (cast (congrArg Val (rfl : Ty.bool.mask = Ty.bool.mask))
              (splatMaskVal .bool o.isRefl)), ())
          else none) =
          (if (!Ty.bool.hasFloat && a₂.fkey == b₂.fkey) = true then
            some (SimpElem.imm (cast (congrArg Val (rfl : Ty.bool.mask = Ty.bool.mask))
              (splatMaskVal .bool o.isRefl)), ())
          else none)
        simp only [ha.fkey_eq hG, hb.fkey_eq hG]
      | pair u v =>
        change (if (!(Ty.pair u v).hasFloat && a₁.fkey == b₁.fkey) = true then
            some (SimpElem.imm (cast (congrArg Val (rfl : (Ty.pair u v).mask = (Ty.pair u v).mask))
              (splatMaskVal (.pair u v) o.isRefl)), ())
          else none) =
          (if (!(Ty.pair u v).hasFloat && a₂.fkey == b₂.fkey) = true then
            some (SimpElem.imm (cast (congrArg Val (rfl : (Ty.pair u v).mask = (Ty.pair u v).mask))
              (splatMaskVal (.pair u v) o.isRefl)), ())
          else none)
        simp only [ha.fkey_eq hG, hb.fkey_eq hG]
    | select t =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, ⟨⟩⟩⟩⟩
      dsimp only
      have ha' := ha.fout hG; have hb' := hb.fout hG; have hc' := hc.fout hG
      cases t <;> simp only [ha'.imm?_eq, hb'.imm?_eq, hc'.imm?_eq, hb.fkey_eq hG, hc.fkey_eq hG]
    | blend _ _ _ | addc _ | subb _ =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, ⟨⟩⟩⟩⟩
      dsimp only
      have ha' := ha.fout hG; have hb' := hb.fout hG; have hc' := hc.fout hG
      simp only [ha'.isZero_eq, hb'.isZero_eq, ha'.imm?_eq, hc'.imm?_eq,
        ha.fkey_eq hG, hb.fkey_eq hG, hc.fkey_eq hG]
    | _ => rfl

private theorem ArgRel.fpair_rel (hG : FRelG G' G) {t : Ty}
    {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t} :
    ArgRel G t a₁ a₂ → FValRel G' a₁.fpair a₂.fpair
  | .var hmem => hG _ hmem | .imm c => ⟨.imm c, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩

private theorem applySimpActRhs_fpair {sig : List Ty} (as₂ : Tup (Arg (FVal V₂)) sig) :
    {rs : List Ty} → (act : SimpAct sig rs) →
    applySimpActRhs fimm (fun i => (as₂.get i).fpair) act = act.apply as₂
  | [], () => rfl
  | _ :: _, (.imm _, act) => congrArg (_, ·) (applySimpActRhs_fpair as₂ act)
  | _ :: _, (.arg _, act) => congrArg (_, ·) (applySimpActRhs_fpair as₂ act)

theorem FRelG.apply_simpAct (hG : FRelG G' G) :
    {sig rs : List Ty} → {as₁ : Tup (Arg (FVal V₁)) sig} → {as₂ : Tup (Arg (FVal V₂)) sig} →
    TRel (ArgRel G) as₁ as₂ → (act : SimpAct sig rs) →
    FRelG G' (Tup.zip (act.apply as₁) (act.apply as₂) ++ G) := by
  intro sig rs as₁ as₂ has act; rw [← applySimpActRhs_fpair as₂ act]
  exact CtxPred.apply_simpAct hG fimm (fun i => (as₂.get i).fpair)
    (fun c => ⟨.imm c, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩)
    (fun i => (TRel.get i has).fpair_rel hG) act

private theorem OpRel.rewrite_mul_a {t : Ty} {a₁ b₁ : Arg V₁ t} {a₂ b₂ : Arg V₂ t}
    (ha : ArgRel G' t a₁ a₂) (hb : ArgRel G' t b₁ b₂) :
    OpRel G'
      (match a₁.imm?.bind (leafPow2Shift? t) with
        | some s => op2 (.shl t) b₁ (.imm s) | none => op2 (.mul t) a₁ b₁)
      (match a₂.imm?.bind (leafPow2Shift? t) with
        | some s => op2 (.shl t) b₂ (.imm s) | none => op2 (.mul t) a₂ b₂) := by
  cases ha with
  | @var _ _ hma => exact .mk (.mul t) (.cons (.var hma) (.cons hb .nil))
  | imm ca =>
    simp only [Arg.imm?, Option.bind_some]
    cases leafPow2Shift? t ca with
    | some s => exact .mk (.shl t) (.cons hb (.cons (.imm s) .nil))
    | none => exact .mk (.mul t) (.cons (.imm ca) (.cons hb .nil))

theorem OpRel.rewrite {rs : List Ty} {o₁ : Op V₁ rs} {o₂ : Op V₂ rs} (ho : OpRel G' o₁ o₂) :
    OpRel G' o₁.rewrite o₂.rewrite := by
  cases ho with
  | mk code hargs =>
    cases code with
    | mul t =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩; dsimp only [Op.rewrite]; split
      · exact .mk (.mul t) (.cons ha (.cons hb .nil))
      · cases hb with
        | @var _ _ hmb => exact OpRel.rewrite_mul_a ha (.var hmb)
        | imm cb =>
          simp only [Arg.imm?, Option.bind_some]
          cases leafPow2Shift? t cb with
          | some s => exact .mk (.shl t) (.cons ha (.cons (.imm s) .nil))
          | none => exact OpRel.rewrite_mul_a ha (.imm cb)
    | udiv n | urem n =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩; dsimp only [Op.rewrite]
      cases hb with
      | @var _ _ hmb => exact .mk _ (.cons ha (.cons (.var hmb) .nil))
      | imm cb =>
        simp only [Arg.imm?, Option.bind_some]
        cases findPow2 n cb n with
        | some _ => exact .mk _ (.cons ha (.cons (.imm _) .nil))
        | none => exact .mk _ (.cons ha (.cons (.imm cb) .nil))
    | _ => exact .mk _ hargs

private theorem extTarget_rel (hG : FRelG G' G) (k : ExtKind) {m n : Nat}
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    ExtDefRel G' (t := .bits n) (extTarget (n := n) k a₁) (extTarget (n := n) k a₂) := by
  have hfe := ha.fext_rel hG
  dsimp only [extTarget]; split
  · next hm =>
    cases h₁ : a₁.fext <;> cases h₂ : a₂.fext <;> rw [h₁, h₂] at hfe
    · dsimp only; split; · rw [ha.fkey_eq hG]; exact .mk k _ hm (ha.fout hG)
      · trivial
    · exact False.elim hfe
    · exact False.elim hfe
    · cases hfe with | mk ek hpos hlt hs =>
      dsimp only; split; · exact .mk k hpos (Nat.lt_trans hlt hm) hs
      · split; · rw [ha.fkey_eq hG]; exact .mk k _ hm (ha.fout hG)
        · trivial
  · trivial

private inductive TruncTargetRel (G' : Ctx V₁ V₂) {m n : Nat} :
    Option (TruncTarget V₁ m n) → Option (TruncTarget V₂ m n) → Prop
  | none : TruncTargetRel G' Option.none Option.none
  | narrow (w : Nat) (hle : n ≤ w) {s₁ : Arg V₁ (.bits w)} {s₂ : Arg V₂ (.bits w)}
      (hs : ArgRel G' (.bits w) s₁ s₂) :
      TruncTargetRel G' (some (.narrow w hle s₁)) (some (.narrow w hle s₂))
  | lift {t₁ : BitsExt V₁ n} {t₂ : BitsExt V₂ n} (ht : BitsExtRel G' t₁ t₂) :
      TruncTargetRel G' (some (.lift t₁)) (some (.lift t₂))

private theorem truncTarget?_rel (hG : FRelG G' G) (m n : Nat)
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    TruncTargetRel G' (truncTarget? m n a₁) (truncTarget? m n a₂) := by
  have hfe := ha.fext_rel hG
  dsimp only [truncTarget?]; split
  · cases h₁ : a₁.fext <;> cases h₂ : a₂.fext <;> rw [h₁, h₂] at hfe
    · exact .none
    · exact False.elim hfe
    · exact False.elim hfe
    · cases hfe with | mk ek hpos _ hs =>
      dsimp only; split; exact .narrow _ _ hs; exact .lift (.mk ek hpos _ hs)
  · exact .none

private inductive OptFValRel (G' : Ctx V₁ V₂) {t : Ty} :
    Option (FVal V₁ t) → Option (FVal V₂ t) → Prop
  | none : OptFValRel G' Option.none Option.none
  | some {fv₁ : FVal V₁ t} {fv₂ : FVal V₂ t} (h : FValRel G' fv₁ fv₂) :
      OptFValRel G' (Option.some fv₁) (Option.some fv₂)

private theorem simpProvCarryCmp_rel (hG : FRelG G' G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    OptFValRel G' (simpProvCarryCmp? o n a₁ b₁) (simpProvCarryCmp? o n a₂ b₂) := by
  dsimp only [simpProvCarryCmp?]
  have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  have hak := ha.fkey_eq hG; have hbk := hb.fkey_eq hG
  have haim := (ha.fout hG).imm?_eq; have hbim := (hb.fout hG).imm?_eq
  cases o with
  | ult =>
    dsimp only; rw [hbk]
    generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
    cases hai with
    | addcSum hx hy hc =>
      dsimp only; split
      · exact .some ⟨hc, rfl, ExtDefRel.none, trivial, .carry1 _ hx hy⟩
      · exact .none
    | _ => exact .none
  | ugt =>
    dsimp only; rw [hak]
    generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
    cases hbi with
    | addcSum hx hy hc =>
      dsimp only; split
      · exact .some ⟨hc, rfl, ExtDefRel.none, trivial, .carry1 _ hx hy⟩
      · exact .none
    | _ => exact .none
  | eq =>
    dsimp only; split; rotate_left; · exact .none
    rw [haim, hbim]
    split
    · generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
      cases hai with
      | addcSum hx hy hc =>
        dsimp only; split
        · exact .some ⟨hc, rfl, ExtDefRel.none, trivial, .carry1 _ hx hy⟩
        · exact .none
      | _ => exact .none
    · split; rotate_left; · exact .none
      generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
      cases hbi with
      | addcSum hx hy hc =>
        dsimp only; split
        · exact .some ⟨hc, rfl, ExtDefRel.none, trivial, .carry1 _ hx hy⟩
        · exact .none
      | _ => exact .none
  | _ => exact .none

private inductive AsSelectConstRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (Arg V₁ .bool × FKey .bool × BitVec n × BitVec n) →
    Option (Arg V₂ .bool × FKey .bool × BitVec n × BitVec n) → Prop
  | none : AsSelectConstRel G' Option.none Option.none
  | some {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} {ck : FKey .bool} {k1 k2 : BitVec n}
      (hc : ArgRel G' .bool c₁ c₂) :
      AsSelectConstRel G' (Option.some (c₁, ck, k1, k2)) (Option.some (c₂, ck, k1, k2))

private theorem asSelectConst_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) :
    AsSelectConstRel G' (asSelectConst? i₁) (asSelectConst? i₂) := by
  cases hi with
  | selectConst hc => exact .some hc
  | ofBoolVal _ hc => exact .some hc
  | _ => exact .none

private theorem simpProvSelectCmpOne_rel (hG : FRelG G' G) (o : CmpOp) {n : Nat}
    {a₁ : Arg (FVal V₁) (.bits n)} {a₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (k3 : BitVec n) :
    OptFValRel G' (simpProvSelectCmpOne? o a₁ k3) (simpProvSelectCmpOne? o a₂ k3) := by
  dsimp only [simpProvSelectCmpOne?]
  have hs := asSelectConst_rel (ha.fidiom_rel hG)
  generalize asSelectConst? a₁.fidiom = s₁ at hs ⊢
  generalize asSelectConst? a₂.fidiom = s₂ at hs ⊢
  cases hs with
  | none => exact .none
  | some hc =>
    dsimp only; split
    · exact .some ⟨.imm _, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩
    · split
      · exact .some ⟨hc, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩
      · exact .none

private theorem simpProvSelectCmp_rel (hG : FRelG G' G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    OptFValRel G' (simpProvSelectCmp? o n a₁ b₁) (simpProvSelectCmp? o n a₂ b₂) := by
  dsimp only [simpProvSelectCmp?]
  have haim := (ha.fout hG).imm?_eq; have hbim := (hb.fout hG).imm?_eq
  rw [hbim]
  cases b₂.fout.imm? with
  | some k3 => exact simpProvSelectCmpOne_rel hG o ha k3
  | none =>
    rw [haim]
    cases a₂.fout.imm? with
    | some k3 => exact simpProvSelectCmpOne_rel hG o.swap hb k3
    | none => exact .none

private inductive SelectConstNegRel (G' : Ctx V₁ V₂) :
    Option (Arg V₁ .bool × FKey .bool) → Option (Arg V₂ .bool × FKey .bool) → Prop
  | none : SelectConstNegRel G' Option.none Option.none
  | some {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} {ck : FKey .bool}
      (hc : ArgRel G' .bool c₁ c₂) :
      SelectConstNegRel G' (Option.some (c₁, ck)) (Option.some (c₂, ck))

private theorem selectConstNegOne_rel (hG : FRelG G' G) (o : CmpOp) {n : Nat}
    {a₁ : Arg (FVal V₁) (.bits n)} {a₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (k3 : BitVec n) :
    SelectConstNegRel G' (selectConstNegOne? o a₁ k3) (selectConstNegOne? o a₂ k3) := by
  dsimp only [selectConstNegOne?]
  have hs := asSelectConst_rel (ha.fidiom_rel hG)
  generalize asSelectConst? a₁.fidiom = s₁ at hs ⊢
  generalize asSelectConst? a₂.fidiom = s₂ at hs ⊢
  cases hs with
  | none => exact .none
  | some hc =>
    dsimp only; split
    · exact .some hc
    · exact .none

private theorem selectConstNeg_rel (hG : FRelG G' G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    SelectConstNegRel G' (selectConstNeg? o n a₁ b₁) (selectConstNeg? o n a₂ b₂) := by
  dsimp only [selectConstNeg?]
  have haim := (ha.fout hG).imm?_eq; have hbim := (hb.fout hG).imm?_eq
  rw [hbim]
  cases b₂.fout.imm? with
  | some k3 => exact selectConstNegOne_rel hG o ha k3
  | none =>
    rw [haim]
    cases a₂.fout.imm? with
    | some k3 => exact selectConstNegOne_rel hG o.swap hb k3
    | none => exact .none

private theorem selectBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {c₁ : Arg (FVal V₁) .bool} {c₂ : Arg (FVal V₂) .bool}
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (hc : ArgRel G .bool c₁ c₂) (ha : ArgRel G (.bits n) a₁ a₂)
    (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (selectBitsIdiom n c₁ a₁ b₁) (selectBitsIdiom n c₂ a₂ b₂) := by
  dsimp only [selectBitsIdiom]
  rw [(ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq, hc.fkey_eq hG]
  have hsc : BitsIdiomRel G'
      (match a₂.fout.imm?, b₂.fout.imm? with
        | some k1, some k2 => .selectConst c₁.fout c₂.fkey k1 k2
        | _, _ => .none)
      (match a₂.fout.imm?, b₂.fout.imm? with
        | some k1, some k2 => .selectConst c₂.fout c₂.fkey k1 k2
        | _, _ => .none) := by
    cases a₂.fout.imm? <;> cases b₂.fout.imm?
    · exact .none
    · exact .none
    · exact .none
    · exact .selectConst (hc.fout hG)
  by_cases hpos : 0 < n
  · simp only [hpos, ↓reduceDIte]
    split
    · exact .ofBoolVal hpos (hc.fout hG)
    · exact hsc
  · simp only [hpos, ↓reduceDIte]; exact hsc

private theorem simpProvBoolOr_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) .bool} {a₂ b₂ : Arg (FVal V₂) .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂) :
    OptFValRel G' (simpProvBoolOr? a₁ b₁) (simpProvBoolOr? a₂ b₂) := by
  dsimp only [simpProvBoolOr?]
  rw [ha.fkey_eq hG, hb.fkey_eq hG]
  have hai : BoolIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  have hbi : BoolIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  have hfall : OptFValRel G'
      (match a₁.fidiom with
        | .chainFlag2 c1Key cout coutKey =>
          if b₂.fkey == c1Key then some ⟨cout, coutKey, .none, none, .none⟩ else none
        | _ => none)
      (match a₂.fidiom with
        | .chainFlag2 c1Key cout coutKey =>
          if b₂.fkey == c1Key then some ⟨cout, coutKey, .none, none, .none⟩ else none
        | _ => none) := by
    generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
    cases hai with
    | chainFlag2 ho' =>
      dsimp only; split
      · exact .some ⟨ho', rfl, ExtDefRel.none, trivial, BoolIdiomRel.none⟩
      · exact .none
    | _ => exact .none
  generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
  cases hbi with
  | chainFlag2 ho =>
    dsimp only; split
    · exact .some ⟨ho, rfl, ExtDefRel.none, trivial, BoolIdiomRel.none⟩
    · exact hfall
  | _ => exact hfall

theorem OpRel.simpProv?_rel (hG : FRelG G' G) :
    ∀ {sig ts : List Ty} {code : OpCode sig ts}
      {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig},
      TRel (ArgRel G) args₁ args₂ →
      match ({ code := code, args := args₁ } : Op (FVal V₁) ts).simpProv?,
            ({ code := code, args := args₂ } : Op (FVal V₂) ts).simpProv? with
      | some res₁, some res₂ => FRelG G' (Tup.zip res₁ res₂ ++ G)
      | none, none => True
      | _, _ => False := by
  intro sig ts code args₁ args₂ hargs
  cases code with
  | not _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    have hfi := ha.finv_rel hG; dsimp only [Op.simpProv?]
    cases h₁ : a₁.finv <;> cases h₂ : a₂.finv <;> rw [h₁, h₂] at hfi
    · trivial
    · exact False.elim hfi
    · exact False.elim hfi
    · cases hfi with | mk kind hs =>
      dsimp only; by_cases hk : (kind == .not_) = true
      · simp only [hk, ↓reduceIte]; exact hG.cons ⟨hs, rfl, ExtDefRel.none, trivial,
        IdiomDefRel.none⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
  | bswap t =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    have hfi := ha.finv_rel hG; dsimp only [Op.simpProv?]
    by_cases hok : t.bswapOk = true
    · simp only [hok, ↓reduceIte]
      cases h₁ : a₁.finv <;> cases h₂ : a₂.finv <;> rw [h₁, h₂] at hfi
      · trivial
      · exact False.elim hfi
      · exact False.elim hfi
      · cases hfi with | mk kind hs =>
        dsimp only; by_cases hk : (kind == .bswap) = true
        · simp only [hk, ↓reduceIte]; exact hG.cons ⟨hs, rfl, ExtDefRel.none, trivial,
          IdiomDefRel.none⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
  | rbit _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    have hfi := ha.finv_rel hG; dsimp only [Op.simpProv?]
    cases h₁ : a₁.finv <;> cases h₂ : a₂.finv <;> rw [h₁, h₂] at hfi
    · trivial
    · exact False.elim hfi
    · exact False.elim hfi
    · cases hfi with | mk kind hs =>
      dsimp only; by_cases hk : (kind == .rbit) = true
      · simp only [hk, ↓reduceIte]; exact hG.cons ⟨hs, rfl, ExtDefRel.none, trivial,
        IdiomDefRel.none⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
  | trunc _ n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    have hfe := ha.fext_rel hG; dsimp only [Op.simpProv?]
    cases h₁ : a₁.fext <;> cases h₂ : a₂.fext <;> rw [h₁, h₂] at hfe
    · trivial
    · exact False.elim hfe
    · exact False.elim hfe
    · cases hfe with | @mk _ m' _ _ _ _ _ hs =>
      dsimp only
      by_cases hm : m' = n
      · subst hm; simp only [↓reduceDIte]
        exact hG.cons ⟨hs, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩
      · simp only [hm, ↓reduceDIte]
  | cmp o t m h =>
    subst h
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.simpProv?]
      have hc := simpProvCarryCmp_rel hG o n ha hb
      generalize simpProvCarryCmp? o n a₁ b₁ = c₁ at hc ⊢
      generalize simpProvCarryCmp? o n a₂ b₂ = c₂ at hc ⊢
      cases hc with
      | some h => exact hG.cons h
      | none =>
        have hs := simpProvSelectCmp_rel hG o n ha hb
        generalize simpProvSelectCmp? o n a₁ b₁ = s₁ at hs ⊢
        generalize simpProvSelectCmp? o n a₂ b₂ = s₂ at hs ⊢
        cases hs with
        | none => trivial
        | some h => exact hG.cons h
    | _ => trivial
  | or t =>
    cases t with
    | bool =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.simpProv?]
      have hc := simpProvBoolOr_rel hG ha hb
      generalize simpProvBoolOr? a₁ b₁ = c₁ at hc ⊢
      generalize simpProvBoolOr? a₂ b₂ = c₂ at hc ⊢
      cases hc with
      | none => trivial
      | some h => exact hG.cons h
    | _ => trivial
  | _ => all_goals trivial

private theorem foldRewrite_ext_rel (hG : FRelG G' G) (k : ExtKind) {m n : Nat}
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    OpRel G'
      (({ code := k.toOpCode m n, args := (a₁, ()) } : Op (FVal V₁) [.bits n]).foldRewrite)
      (({ code := k.toOpCode m n, args := (a₂, ()) } : Op (FVal V₂) [.bits n]).foldRewrite) := by
  have htg := extTarget_rel hG k (n := n) ha
  cases k <;> (
    dsimp only [ExtKind.toOpCode, Op.foldRewrite]
    cases h₁ : extTarget (n := n) _ a₁ <;> cases h₂ : extTarget (n := n) _ a₂ <;>
      rw [h₁, h₂] at htg
    · exact .mk _ (.cons (ha.fout hG) .nil)
    · exact False.elim htg
    · exact False.elim htg
    · cases htg with | mk _ _ _ hs => exact .mk _ (.cons hs .nil))

theorem OpRel.foldRewrite_rel (hG : FRelG G' G) {sig rs : List Ty} {code : OpCode sig rs}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) :
    OpRel G'
      (({ code := code, args := args₁ } : Op (FVal V₁) rs).foldRewrite)
      (({ code := code, args := args₂ } : Op (FVal V₂) rs).foldRewrite) := by
  cases code with
  | cmp o t m h =>
    subst h; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    cases t with
    | bits n =>
      dsimp only [Op.foldRewrite]
      have hneg := selectConstNeg_rel hG o n ha hb
      generalize selectConstNeg? o n a₁ b₁ = neg₁ at hneg ⊢
      generalize selectConstNeg? o n a₂ b₂ = neg₂ at hneg ⊢
      cases hneg with
      | some hc => exact .mk _ (.cons hc .nil)
      | none =>
        have hnc := narrowCmp_rel hG o ha hb
        generalize narrowCmp o n a₁ b₁ = nc₁ at hnc ⊢
        generalize narrowCmp o n a₂ b₂ = nc₂ at hnc ⊢
        cases hnc with | mk hl hr => cases hr with
          | var hm => exact .mk _ (.cons hl (.cons (.var hm) .nil))
          | imm _ => exact .mk _ (.cons hl (.cons (.imm _) .nil))
    | _ =>
      have ha' := ha.fout hG; have hb' := hb.fout hG
      dsimp only [Op.foldRewrite]; rw [ha'.imm?_eq, hb'.imm?_eq]; split
      · exact .mk _ (.cons hb' (.cons ha' .nil))
      · exact .mk _ (.cons ha' (.cons hb' .nil))
  | select t =>
    cases t with
    | bool =>
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _⟩⟩⟩
      have hc' := hc.fout hG; have ha' := ha.fout hG; have hb' := hb.fout hG
      dsimp only [Op.foldRewrite]; rw [ha'.imm?_eq, hb'.imm?_eq]; split
      · exact .mk _ (.cons hc' .nil)
      · split
        · exact .mk _ (.cons hc' (.cons hb' .nil))
        · split
          · exact .mk _ (.cons hc' (.cons ha' .nil))
          · exact .mk _ (.cons hc' (.cons ha' (.cons hb' .nil)))
    | bits n =>
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _⟩⟩⟩
      have hc' := hc.fout hG; have ha' := ha.fout hG; have hb' := hb.fout hG
      dsimp only [Op.foldRewrite]; rw [ha'.imm?_eq, hb'.imm?_eq]; split
      · exact .mk _ (.cons hc' .nil)
      · exact .mk _ (.cons hc' (.cons ha' (.cons hb' .nil)))
    | _ => dsimp only [Op.foldRewrite]; exact OpRel.rewrite (.mk _ (TRel.fout hG hargs))
  | sext m n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    exact foldRewrite_ext_rel hG .sext ha
  | zext m n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    exact foldRewrite_ext_rel hG .zext ha
  | trunc m n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    dsimp only [Op.foldRewrite]; have ht := truncTarget?_rel hG m n ha
    cases h₁ : truncTarget? m n a₁ <;> cases h₂ : truncTarget? m n a₂ <;> rw [h₁, h₂] at ht
    · exact .mk _ (.cons (ha.fout hG) .nil)
    · cases ht
    · cases ht
    · cases ht with
      | narrow _ _ hs => exact .mk _ (.cons hs .nil)
      | lift hte => cases hte with | mk _ _ _ hs => exact .mk _ (.cons hs .nil)
  | _ => all_goals (dsimp only [Op.foldRewrite]; exact OpRel.rewrite (.mk _ (TRel.fout hG hargs)))

private theorem zextIdiom_rel (hG : FRelG G' G) (m n : Nat)
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    BitsIdiomRel G' (zextIdiom m n a₁) (zextIdiom m n a₂) := by
  by_cases hmn : m = 32 ∧ n = 64
  · obtain ⟨rfl, rfl⟩ := hmn
    simp only [zextIdiom]
    have hai : BitsIdiomRel G' _ _ := ha.fidiom_rel hG
    generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
    cases hai <;> first | exact .none | (rename_i hs; exact .half32 false hs)
  · rw [zextIdiom.eq_def (V := V₁), zextIdiom.eq_def (V := V₂)]
    split
    · exact False.elim (hmn ⟨rfl, rfl⟩)
    · split
      · exact False.elim (hmn ⟨rfl, rfl⟩)
      · exact .none

private theorem truncIdiom_rel (hG : FRelG G' G) (m n : Nat)
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    BitsIdiomRel G' (truncIdiom m n a₁) (truncIdiom m n a₂) := by
  by_cases hmn : m = 64 ∧ n = 32
  · obtain ⟨rfl, rfl⟩ := hmn
    simp only [truncIdiom]; rw [ha.fkey_eq hG]; exact .trunc64 (ha.fout hG)
  · rw [truncIdiom.eq_def (V := V₁), truncIdiom.eq_def (V := V₂)]
    split
    · exact False.elim (hmn ⟨rfl, rfl⟩)
    · split
      · exact False.elim (hmn ⟨rfl, rfl⟩)
      · exact .none

private theorem and64MaskIdiom_rel (hG : FRelG G' G)
    {x₁ : Arg (FVal V₁) i64} {x₂ : Arg (FVal V₂) i64}
    (hx : ArgRel G i64 x₁ x₂) :
    BitsIdiomRel G' (and64MaskIdiom x₁) (and64MaskIdiom x₂) := by
  have hxi : BitsIdiomRel G' x₁.fidiom x₂.fidiom := hx.fidiom_rel hG
  dsimp only [and64MaskIdiom]
  generalize x₁.fidiom = fx₁ at hxi ⊢; generalize x₂.fidiom = fx₂ at hxi ⊢
  cases hxi with
  | mulSame32 isHi hu hw =>
    cases isHi
    · exact .p00Lo32 hu hw
    · dsimp only; rw [hx.fkey_eq hG]; exact .half32 false (hx.fout hG)
  | mulLoHi32 hu hw =>
    dsimp only; split
    · exact .midPart false true false hu hw
    · exact .midPart false false true hw hu
  | _ => dsimp only; rw [hx.fkey_eq hG]; exact .half32 false (hx.fout hG)

private theorem and64Idiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomRel G' (and64Idiom a₁ b₁) (and64Idiom a₂ b₂) := by
  dsimp only [and64Idiom]; rw [(ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq]
  split
  · exact and64MaskIdiom_rel hG ha
  · split
    · exact and64MaskIdiom_rel hG hb
    · exact .none

private theorem lshr64Idiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomRel G' (lshr64Idiom a₁ b₁) (lshr64Idiom a₂ b₂) := by
  dsimp only [lshr64Idiom]; rw [(hb.fout hG).imm?_eq]
  split; rotate_left; · exact .none
  have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
  cases hai with
  | mulSame32 isHi hu hw =>
    cases isHi
    · exact .midPart true false false hu hw
    · dsimp only; rw [ha.fkey_eq hG]; exact .half32 true (ha.fout hG)
  | mulLoHi32 hu hw =>
    dsimp only; split
    · exact .hiPart false true false false hu hw
    · exact .hiPart false false true false hw hu
  | midPart m0 m1 m2 hu hw =>
    cases m0 <;> cases m1 <;> cases m2 <;>
      try (dsimp only; rw [ha.fkey_eq hG]; exact .half32 true (ha.fout hG))
    exact .hiPart false false false true hu hw
  | _ => dsimp only; rw [ha.fkey_eq hG]; exact .half32 true (ha.fout hG)

private theorem shl32CoreIdiom_rel (hG : FRelG G' G)
    {a₁ : Arg (FVal V₁) i64} {a₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) :
    BitsIdiomRel G' (shl32CoreIdiom a₁) (shl32CoreIdiom a₂) := by
  have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  dsimp only [shl32CoreIdiom]
  generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
  cases hai with
  | midPart m0 m1 m2 hu hw =>
    cases m0 <;> cases m1 <;> cases m2 <;> try exact .none
    · exact .crossShl32 hu hw
    · exact .midShl32 hu hw
  | crossSum32 hu hw => exact .crossShl32 hu hw
  | _ => exact .none

private theorem shl64Idiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomRel G' (shl64Idiom a₁ b₁) (shl64Idiom a₂ b₂) := by
  dsimp only [shl64Idiom]; rw [(hb.fout hG).imm?_eq]
  split
  · exact shl32CoreIdiom_rel hG ha
  · exact .none

private theorem mul64Idiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomRel G' (mul64Idiom a₁ b₁) (mul64Idiom a₂ b₂) := by
  dsimp only [mul64Idiom]; rw [(ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq]
  split
  · exact shl32CoreIdiom_rel hG ha
  · split
    · exact shl32CoreIdiom_rel hG hb
    · have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
      have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
      generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
      generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
      cases hai with
      | half32 isHiA hu =>
        cases isHiA
        · cases hbi with
          | half32 isHiB hw =>
            cases isHiB <;> dsimp only [canonPair64]
            · split
              · exact .mulSame32 false hu hw
              · exact .mulSame32 false hw hu
            · exact .mulLoHi32 hu hw
          | _ => exact .none
        · cases hbi with
          | half32 isHiB hw =>
            cases isHiB <;> dsimp only [canonPair64]
            · exact .mulLoHi32 hw hu
            · split
              · exact .mulSame32 true hu hw
              · exact .mulSame32 true hw hu
          | _ => exact .none
      | _ => exact .none

private inductive AsHiPartRel (G' : Ctx V₁ V₂) :
    Option (Bool × Bool × Bool × Bool × Arg V₁ i64 × Arg V₁ i64 × FKey i64 × FKey i64) →
    Option (Bool × Bool × Bool × Bool × Arg V₂ i64 × Arg V₂ i64 × FKey i64 × FKey i64) → Prop
  | none : AsHiPartRel G' Option.none Option.none
  | some (h0 h1 h2 h3 : Bool) {u₁ w₁ : Arg V₁ i64} {u₂ w₂ : Arg V₂ i64} {uk wk : FKey i64}
      (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      AsHiPartRel G' (Option.some (h0, h1, h2, h3, u₁, w₁, uk, wk))
                     (Option.some (h0, h1, h2, h3, u₂, w₂, uk, wk))

private theorem asHiPart_rel {i₁ : BitsIdiom V₁ 64} {i₂ : BitsIdiom V₂ 64}
    (hi : BitsIdiomRel G' i₁ i₂) : AsHiPartRel G' (asHiPart? i₁) (asHiPart? i₂) := by
  cases hi with
  | mulSame32 isHi hu hw =>
    cases isHi
    · exact .none
    · exact .some true false false false hu hw
  | hiPart h0 h1 h2 h3 hu hw => exact .some h0 h1 h2 h3 hu hw
  | _ => exact .none

private inductive AsSubPairRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (Arg V₁ (.bits n) × Arg V₁ (.bits n) × FKey (.bits n) × FKey (.bits n)) →
    Option (Arg V₂ (.bits n) × Arg V₂ (.bits n) × FKey (.bits n) × FKey (.bits n)) → Prop
  | none : AsSubPairRel G' Option.none Option.none
  | some {x₁ y₁ : Arg V₁ (.bits n)} {x₂ y₂ : Arg V₂ (.bits n)} {xk yk : FKey (.bits n)}
      (hx : ArgRel G' (.bits n) x₁ x₂) (hy : ArgRel G' (.bits n) y₁ y₂) :
      AsSubPairRel G' (Option.some (x₁, y₁, xk, yk)) (Option.some (x₂, y₂, xk, yk))

private theorem asSubPair_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) : AsSubPairRel G' (asSubPair? i₁) (asSubPair? i₂) := by
  cases hi with
  | subPlain hx hy => exact .some hx hy
  | subbDiff hx hy _ => exact .some hx hy
  | _ => exact .none

private inductive OptBitsIdiomRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (BitsIdiom V₁ n) → Option (BitsIdiom V₂ n) → Prop
  | none : OptBitsIdiomRel G' Option.none Option.none
  | some {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n} (hi : BitsIdiomRel G' i₁ i₂) :
      OptBitsIdiomRel G' (Option.some i₁) (Option.some i₂)

private theorem add64MulIdiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    OptBitsIdiomRel G' (add64MulIdiom? a₁ b₁) (add64MulIdiom? a₂ b₂) := by
  have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  dsimp only [add64MulIdiom?]
  have hpa := asHiPart_rel hai; have hpb := asHiPart_rel hbi
  generalize asHiPart? a₁.fidiom = pa₁ at hpa ⊢; generalize asHiPart? a₂.fidiom = pa₂ at hpa ⊢
  generalize asHiPart? b₁.fidiom = pb₁ at hpb ⊢; generalize asHiPart? b₂.fidiom = pb₂ at hpb ⊢
  have hinner : OptBitsIdiomRel G'
      (match a₁.fidiom, b₁.fidiom with
        | .midPart m0 m1 m2 u w uk wk, .midPart n0 n1 n2 _ _ uk' wk' =>
          if uk == uk' && wk == wk' && !(m0 && n0) then
            match combineCrossBits? (uk == wk) m1 m2 n1 n2 with
            | some (r1, r2) => some (.midPart (m0 || n0) r1 r2 u w uk wk)
            | none => none
          else none
        | .mulLoHi32 u w uk wk, .mulLoHi32 w' u' wk' uk' =>
          if uk == uk' && wk == wk' then
            let _ := (u', w')
            let (ao, bo, ako, bko) := canonPair64 u w uk wk
            some (.crossSum32 ao bo ako bko)
          else none
        | _, _ => none)
      (match a₂.fidiom, b₂.fidiom with
        | .midPart m0 m1 m2 u w uk wk, .midPart n0 n1 n2 _ _ uk' wk' =>
          if uk == uk' && wk == wk' && !(m0 && n0) then
            match combineCrossBits? (uk == wk) m1 m2 n1 n2 with
            | some (r1, r2) => some (.midPart (m0 || n0) r1 r2 u w uk wk)
            | none => none
          else none
        | .mulLoHi32 u w uk wk, .mulLoHi32 w' u' wk' uk' =>
          if uk == uk' && wk == wk' then
            let _ := (u', w')
            let (ao, bo, ako, bko) := canonPair64 u w uk wk
            some (.crossSum32 ao bo ako bko)
          else none
        | _, _ => none) := by
    generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
    generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
    cases hai with
    | midPart m0 m1 m2 hu hw =>
      cases hbi with
      | midPart n0 n1 n2 _ _ =>
        dsimp only; split
        · cases combineCrossBits? _ m1 m2 n1 n2 with
          | some rr => rcases rr with ⟨r1, r2⟩; exact .some (.midPart _ r1 r2 hu hw)
          | none => exact .none
        · exact .none
      | _ => exact .none
    | mulLoHi32 hu hw =>
      cases hbi with
      | mulLoHi32 _ _ =>
        dsimp only [canonPair64]; split
        · split
          · exact .some (.crossSum32 hu hw)
          · exact .some (.crossSum32 hw hu)
        · exact .none
      | _ => exact .none
    | _ => exact .none
  cases hpa with
  | none => exact hinner
  | some h0 h1 h2 h3 hu hw =>
    cases hpb with
    | none => exact hinner
    | some k0 k1 k2 k3 _ _ =>
      dsimp only; split
      · cases combineCrossBits? _ h1 h2 k1 k2 with
        | some rr => rcases rr with ⟨r1, r2⟩; exact .some (.hiPart _ r1 r2 _ hu hw)
        | none => exact .none
      · exact .none

private theorem addCarryBaseIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (addCarryBaseIdiom n a₁ b₁) (addCarryBaseIdiom n a₂ b₂) := by
  have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  dsimp only [addCarryBaseIdiom]
  have hfall : BitsIdiomRel G'
      (match a₁.fidiom with
        | .ofBoolVal hpos cin cink => .addOfBool hpos b₁.fout b₁.fkey cin cink
        | _ => .addPlain a₁.fout b₁.fout a₁.fkey b₁.fkey)
      (match a₂.fidiom with
        | .ofBoolVal hpos cin cink => .addOfBool hpos b₂.fout b₂.fkey cin cink
        | _ => .addPlain a₂.fout b₂.fout a₂.fkey b₂.fkey) := by
    generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
    cases hai with
    | ofBoolVal hpos hc => rw [hb.fkey_eq hG]; exact .addOfBool hpos (hb.fout hG) hc
    | _ => rw [ha.fkey_eq hG, hb.fkey_eq hG]; exact .addPlain (ha.fout hG) (hb.fout hG)
  generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
  cases hbi with
  | ofBoolVal hpos hc => rw [ha.fkey_eq hG]; exact .addOfBool hpos (ha.fout hG) hc
  | _ => exact hfall

private theorem andBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (andBitsIdiom n a₁ b₁) (andBitsIdiom n a₂ b₂) := by
  by_cases hn : n = 64
  · subst hn; simp only [andBitsIdiom]; exact and64Idiom_rel hG ha hb
  · rw [andBitsIdiom.eq_def (V := V₁), andBitsIdiom.eq_def (V := V₂)]
    split
    · exact False.elim (hn rfl)
    · split
      · exact False.elim (hn rfl)
      · exact .none

private theorem lshrBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (lshrBitsIdiom n a₁ b₁) (lshrBitsIdiom n a₂ b₂) := by
  by_cases hn : n = 64
  · subst hn; simp only [lshrBitsIdiom]; exact lshr64Idiom_rel hG ha hb
  · rw [lshrBitsIdiom.eq_def (V := V₁), lshrBitsIdiom.eq_def (V := V₂)]
    split
    · exact False.elim (hn rfl)
    · split
      · exact False.elim (hn rfl)
      · exact .none

private theorem shlBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (shlBitsIdiom n a₁ b₁) (shlBitsIdiom n a₂ b₂) := by
  by_cases hn : n = 64
  · subst hn; simp only [shlBitsIdiom]; exact shl64Idiom_rel hG ha hb
  · rw [shlBitsIdiom.eq_def (V := V₁), shlBitsIdiom.eq_def (V := V₂)]
    split
    · exact False.elim (hn rfl)
    · split
      · exact False.elim (hn rfl)
      · exact .none

private theorem mulBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (mulBitsIdiom n a₁ b₁) (mulBitsIdiom n a₂ b₂) := by
  by_cases hn : n = 64
  · subst hn; simp only [mulBitsIdiom]; exact mul64Idiom_rel hG ha hb
  · rw [mulBitsIdiom.eq_def (V := V₁), mulBitsIdiom.eq_def (V := V₂)]
    split
    · exact False.elim (hn rfl)
    · split
      · exact False.elim (hn rfl)
      · exact .none

private theorem addBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (addBitsIdiom n a₁ b₁) (addBitsIdiom n a₂ b₂) := by
  by_cases hn : n = 64
  · subst hn; simp only [addBitsIdiom]
    have hm := add64MulIdiom_rel hG ha hb
    generalize add64MulIdiom? a₁ b₁ = m₁ at hm ⊢
    generalize add64MulIdiom? a₂ b₂ = m₂ at hm ⊢
    cases hm with
    | some hi => exact hi
    | none => exact addCarryBaseIdiom_rel hG 64 ha hb
  · rw [addBitsIdiom.eq_def (V := V₁), addBitsIdiom.eq_def (V := V₂)]
    split
    · exact False.elim (hn rfl)
    · split
      · exact False.elim (hn rfl)
      · exact addCarryBaseIdiom_rel hG n ha hb

private theorem subBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (subBitsIdiom n a₁ b₁) (subBitsIdiom n a₂ b₂) := by
  have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  dsimp only [subBitsIdiom]
  generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
  cases hbi with
  | ofBoolVal hpos hc => rw [ha.fkey_eq hG]; exact .subOfBool hpos (ha.fout hG) hc
  | _ => rw [ha.fkey_eq hG, hb.fkey_eq hG]; exact .subPlain (ha.fout hG) (hb.fout hG)

private theorem cmpBitsBoolIdiom_rel (hG : FRelG G' G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BoolIdiomRel G' (cmpBitsBoolIdiom o n a₁ b₁) (cmpBitsBoolIdiom o n a₂ b₂) := by
  have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  have hak := ha.fkey_eq hG; have hbk := hb.fkey_eq hG
  have hbor_ult : BoolIdiomRel G' (.borrow1 n a₁.fout b₁.fout a₁.fkey b₁.fkey)
      (.borrow1 n a₂.fout b₂.fout a₂.fkey b₂.fkey) := by
    rw [hak, hbk]; exact .borrow1 n (ha.fout hG) (hb.fout hG)
  have hbor_ugt : BoolIdiomRel G' (.borrow1 n b₁.fout a₁.fout b₁.fkey a₁.fkey)
      (.borrow1 n b₂.fout a₂.fout b₂.fkey a₂.fkey) := by
    rw [hak, hbk]; exact .borrow1 n (hb.fout hG) (ha.fout hG)
  dsimp only [cmpBitsBoolIdiom]
  cases o with
  | ult =>
    dsimp only
    generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
    cases hai with
    | addcChain hc =>
      dsimp only; rw [hbk]; split
      · exact .chainFlag2 hc
      · rw [hak]; exact .borrow1 _ (ha.fout hG) (hb.fout hG)
    | subPlain hx hy =>
      dsimp only [asSubPair?]
      generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
      cases hbi with
      | ofBoolVal _ hbin => exact .borrow2 _ hx hy hbin
      | _ => exact hbor_ult
    | subbDiff hx hy _ =>
      dsimp only [asSubPair?]
      generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
      cases hbi with
      | ofBoolVal _ hbin => exact .borrow2 _ hx hy hbin
      | _ => exact hbor_ult
    | _ => exact hbor_ult
  | ugt =>
    dsimp only
    generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
    cases hbi with
    | addcChain hc =>
      dsimp only; rw [hak]; split
      · exact .chainFlag2 hc
      · rw [hbk]; exact .borrow1 _ (hb.fout hG) (ha.fout hG)
    | subPlain hx hy =>
      dsimp only [asSubPair?]
      generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
      cases hai with
      | ofBoolVal _ hbin => exact .borrow2 _ hx hy hbin
      | _ => exact hbor_ugt
    | subbDiff hx hy _ =>
      dsimp only [asSubPair?]
      generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
      cases hai with
      | ofBoolVal _ hbin => exact .borrow2 _ hx hy hbin
      | _ => exact hbor_ugt
    | _ =>
      dsimp only [asSubPair?]
      cases a₁.fidiom <;> cases a₂.fidiom <;> exact hbor_ugt
  | _ => exact .none

private theorem foldWrap_ext_rel (hG : FRelG G' G) (k : ExtKind) {m n : Nat}
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) (b : Nat) (r₁ : V₁ (.bits n)) (r₂ : V₂ (.bits n)) :
    FRelG (Tup.zip (as := [.bits n]) (r₁, ()) (r₂, ()) ++ G')
      (Tup.zip (({ code := k.toOpCode m n, args := (a₁, ()) } :
          Op (FVal V₁) [.bits n]).foldWrap b (r₁, ()))
        (({ code := k.toOpCode m n, args := (a₂, ()) } :
          Op (FVal V₂) [.bits n]).foldWrap b (r₂, ())) ++ G) := by
  have htg := extTarget_rel hG k (n := n) ha
  cases k
  · dsimp only [ExtKind.toOpCode, Op.foldWrap]
    cases h₁ : extTarget (n := n) .sext a₁ <;> cases h₂ : extTarget (n := n) .sext a₂ <;>
      rw [h₁, h₂] at htg
    · exact hG.freshFVals (ts := [.bits n]) (r₁, ()) (r₂, ()) b
    · exact False.elim htg
    · exact False.elim htg
    · exact hG.cons_ext htg .none
  · dsimp only [ExtKind.toOpCode, Op.foldWrap]
    cases h₁ : extTarget (n := n) .zext a₁ <;> cases h₂ : extTarget (n := n) .zext a₂ <;>
      rw [h₁, h₂] at htg
    · exact hG.freshFVals (ts := [.bits n]) (r₁, ()) (r₂, ()) b
    · exact False.elim htg
    · exact False.elim htg
    · exact hG.cons_ext htg (zextIdiom_rel hG m n ha)

theorem FRelG.foldWrap (hG : FRelG G' G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (b : Nat) (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) :
    FRelG (Tup.zip xs₁ xs₂ ++ G')
      (Tup.zip (({ code := code, args := args₁ } : Op (FVal V₁) ts).foldWrap b xs₁)
               (({ code := code, args := args₂ } : Op (FVal V₂) ts).foldWrap b xs₂) ++ G) := by
  cases code with
  | sext _ _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩; exact foldWrap_ext_rel hG .sext ha b r₁ r₂
  | zext _ _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩; exact foldWrap_ext_rel hG .zext ha b r₁ r₂
  | trunc m n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
    dsimp only [Op.foldWrap]; have ht := truncTarget?_rel hG m n ha
    cases h₁ : truncTarget? m n a₁ <;> cases h₂ : truncTarget? m n a₂ <;> rw [h₁, h₂] at ht
    · exact hG.cons_idiom (t := .bits n) (truncIdiom_rel hG m n ha)
    · cases ht
    · cases ht
    · cases ht with
      | narrow _ _ _ => exact hG.freshFVals (ts := [.bits n]) (r₁, ()) (r₂, ()) b
      | lift hte => exact hG.cons_ext hte .none
  | not _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
    dsimp only [Op.foldWrap]; rw [ha.fkey_eq hG]; exact hG.cons_inv .not_ (ha.fout hG)
  | bswap _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
    dsimp only [Op.foldWrap]; split
    · rw [ha.fkey_eq hG]; exact hG.cons_inv .bswap (ha.fout hG)
    · exact hG.freshFVals (ts := [_]) (r₁, ()) (r₂, ()) b
  | rbit _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
    dsimp only [Op.foldWrap]; rw [ha.fkey_eq hG]; exact hG.cons_inv .rbit (ha.fout hG)
  | select t =>
    cases t with
    | bool =>
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _⟩⟩⟩
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      have ha' := ha.fout hG; have hb' := hb.fout hG
      dsimp only [Op.foldWrap]; rw [ha'.imm?_eq, hb'.imm?_eq]; split
      · rw [hc.fkey_eq hG]; exact hG.cons_inv .not_ (hc.fout hG)
      · exact hG.freshFVals (ts := [.bool]) (r₁, ()) (r₂, ()) b
    | bits n =>
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _⟩⟩⟩
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      dsimp only [Op.foldWrap]
      exact hG.cons_idiom (t := .bits n) (selectBitsIdiom_rel hG n hc ha hb)
    | _ => dsimp only [Op.foldWrap]; exact hG.freshFVals xs₁ xs₂ b
  | ofBool n =>
    rcases args₁ with ⟨c₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, ⟨⟩⟩; rcases hargs with _ | ⟨hc, _⟩
    rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
    dsimp only [Op.foldWrap]
    by_cases hpos : 0 < n
    · simp only [hpos, ↓reduceDIte]; rw [hc.fkey_eq hG]
      exact hG.cons_idiom (t := .bits n) (.ofBoolVal hpos (hc.fout hG))
    · simp only [hpos, ↓reduceDIte]
      exact hG.freshFVals (ts := [.bits n]) (r₁, ()) (r₂, ()) b
  | and t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      dsimp only [Op.foldWrap]
      exact hG.cons_idiom (t := .bits n) (andBitsIdiom_rel hG n ha hb)
    | _ => dsimp only [Op.foldWrap]; exact hG.freshFVals xs₁ xs₂ b
  | lshr t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      dsimp only [Op.foldWrap]
      exact hG.cons_idiom (t := .bits n) (lshrBitsIdiom_rel hG n ha hb)
    | _ => dsimp only [Op.foldWrap]; exact hG.freshFVals xs₁ xs₂ b
  | shl t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      dsimp only [Op.foldWrap]
      exact hG.cons_idiom (t := .bits n) (shlBitsIdiom_rel hG n ha hb)
    | _ => dsimp only [Op.foldWrap]; exact hG.freshFVals xs₁ xs₂ b
  | mul t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      dsimp only [Op.foldWrap]
      exact hG.cons_idiom (t := .bits n) (mulBitsIdiom_rel hG n ha hb)
    | _ => dsimp only [Op.foldWrap]; exact hG.freshFVals xs₁ xs₂ b
  | add t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      dsimp only [Op.foldWrap]
      exact hG.cons_idiom (t := .bits n) (addBitsIdiom_rel hG n ha hb)
    | _ => dsimp only [Op.foldWrap]; exact hG.freshFVals xs₁ xs₂ b
  | sub t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      dsimp only [Op.foldWrap]
      exact hG.cons_idiom (t := .bits n) (subBitsIdiom_rel hG n ha hb)
    | _ => dsimp only [Op.foldWrap]; exact hG.freshFVals xs₁ xs₂ b
  | cmp o t m h =>
    subst h
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      dsimp only [Op.foldWrap]
      have hneg := selectConstNeg_rel hG o n ha hb
      generalize selectConstNeg? o n a₁ b₁ = neg₁ at hneg ⊢
      generalize selectConstNeg? o n a₂ b₂ = neg₂ at hneg ⊢
      cases hneg with
      | some hc => exact hG.cons_inv .not_ hc
      | none => exact hG.cons_idiom (t := .bool) (cmpBitsBoolIdiom_rel hG o n ha hb)
    | _ => dsimp only [Op.foldWrap]; exact hG.freshFVals xs₁ xs₂ b
  | _ => all_goals (dsimp only [Op.foldWrap]; exact hG.freshFVals xs₁ xs₂ b)

/-! ## Relational proofs for `FoldEmit`, `idiomEmit?`, `peekFlagsExpr`, and `foldEmit` -/

inductive FoldEmitRel (G' : Ctx V₁ V₂) (G : Ctx (FVal V₁) (FVal V₂)) {ts : List Ty} (b : Nat) :
    FoldEmit V₁ ts → FoldEmit V₂ ts → Prop
  | mk {ts' : List Ty} {op₁ : Op V₁ ts'} {op₂ : Op V₂ ts'}
      {wrap₁ : Tup V₁ ts' → Tup (FVal V₁) ts} {wrap₂ : Tup V₂ ts' → Tup (FVal V₂) ts}
      (hop : OpRel G' op₁ op₂)
      (hwrap : ∀ (xs₁ : Tup V₁ ts') (xs₂ : Tup V₂ ts'),
        FRelG (Tup.zip xs₁ xs₂ ++ G') (Tup.zip (wrap₁ xs₁) (wrap₂ xs₂) ++ G)) :
      FoldEmitRel G' G b ⟨ts', op₁, wrap₁⟩ ⟨ts', op₂, wrap₂⟩

private inductive OptFoldEmitRel (G' : Ctx V₁ V₂) (G : Ctx (FVal V₁) (FVal V₂))
    {ts : List Ty} (b : Nat) :
    Option (FoldEmit V₁ ts) → Option (FoldEmit V₂ ts) → Prop
  | none : OptFoldEmitRel G' G b Option.none Option.none
  | some {s₁ : FoldEmit V₁ ts} {s₂ : FoldEmit V₂ ts} (hs : FoldEmitRel G' G b s₁ s₂) :
      OptFoldEmitRel G' G b (Option.some s₁) (Option.some s₂)

private inductive MatchMul128LoOrRel (G' : Ctx V₁ V₂) :
    Option (Arg V₁ i64 × Arg V₁ i64) → Option (Arg V₂ i64 × Arg V₂ i64) → Prop
  | none : MatchMul128LoOrRel G' Option.none Option.none
  | some {u₁ w₁ : Arg V₁ i64} {u₂ w₂ : Arg V₂ i64}
      (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      MatchMul128LoOrRel G' (Option.some (u₁, w₁)) (Option.some (u₂, w₂))

private theorem matchMul128LoOr_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    MatchMul128LoOrRel G' (matchMul128LoOr? a₁ b₁) (matchMul128LoOr? a₂ b₂) := by
  have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  dsimp only [matchMul128LoOr?]
  generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
  generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
  cases hai with
  | p00Lo32 hu hw =>
    cases hbi with
    | midShl32 _ _ => dsimp only; split; exact .some hu hw; exact .none
    | _ => exact .none
  | midShl32 hu hw =>
    cases hbi with
    | p00Lo32 _ _ => dsimp only; split; exact .some hu hw; exact .none
    | _ => exact .none
  | _ => exact .none

private inductive MatchMul128AddRel (G' : Ctx V₁ V₂) :
    Option (Bool × Arg V₁ i64 × Arg V₁ i64) → Option (Bool × Arg V₂ i64 × Arg V₂ i64) → Prop
  | none : MatchMul128AddRel G' Option.none Option.none
  | some (isHi : Bool) {u₁ w₁ : Arg V₁ i64} {u₂ w₂ : Arg V₂ i64}
      (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      MatchMul128AddRel G' (Option.some (isHi, u₁, w₁)) (Option.some (isHi, u₂, w₂))

private theorem matchMul128Add_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    MatchMul128AddRel G' (matchMul128Add? a₁ b₁) (matchMul128Add? a₂ b₂) := by
  dsimp only [matchMul128Add?]
  have hlo := matchMul128LoOr_rel hG ha hb
  generalize matchMul128LoOr? a₁ b₁ = lo₁ at hlo ⊢
  generalize matchMul128LoOr? a₂ b₂ = lo₂ at hlo ⊢
  cases hlo with
  | some hu hw => exact .some false hu hw
  | none =>
    dsimp only
    have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
    have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
    have hhi : MatchMul128AddRel G'
        (match asHiPart? a₁.fidiom, asHiPart? b₁.fidiom with
          | some (h0, h1, h2, h3, u, w, uk, wk), some (k0, k1, k2, k3, _, _, uk', wk') =>
            if uk == uk' && wk == wk' && !(h0 && k0) && !(h3 && k3) then
              match combineCrossBits? (uk == wk) h1 h2 k1 k2 with
              | some (r1, r2) =>
                if (h0 || k0) && r1 && r2 && (h3 || k3) then some (true, u, w) else none
              | none => none
            else none
          | _, _ => none)
        (match asHiPart? a₂.fidiom, asHiPart? b₂.fidiom with
          | some (h0, h1, h2, h3, u, w, uk, wk), some (k0, k1, k2, k3, _, _, uk', wk') =>
            if uk == uk' && wk == wk' && !(h0 && k0) && !(h3 && k3) then
              match combineCrossBits? (uk == wk) h1 h2 k1 k2 with
              | some (r1, r2) =>
                if (h0 || k0) && r1 && r2 && (h3 || k3) then some (true, u, w) else none
              | none => none
            else none
          | _, _ => none) := by
      have hpa := asHiPart_rel hai; have hpb := asHiPart_rel hbi
      generalize asHiPart? a₁.fidiom = pa₁ at hpa ⊢; generalize asHiPart? a₂.fidiom = pa₂ at hpa ⊢
      generalize asHiPart? b₁.fidiom = pb₁ at hpb ⊢; generalize asHiPart? b₂.fidiom = pb₂ at hpb ⊢
      cases hpa with
      | none => exact .none
      | some h0 h1 h2 h3 hu hw =>
        cases hpb with
        | none => exact .none
        | some k0 k1 k2 k3 _ _ =>
          dsimp only; split
          · cases combineCrossBits? _ h1 h2 k1 k2 with
            | none => exact .none
            | some rr =>
              rcases rr with ⟨r1, r2⟩; dsimp only; split
              · exact .some true hu hw
              · exact .none
          · exact .none
    generalize ha₁ : a₁.fidiom = fa₁ at hai ⊢; generalize ha₂ : a₂.fidiom = fa₂ at hai ⊢
    generalize hb₁ : b₁.fidiom = fb₁ at hbi ⊢; generalize hb₂ : b₂.fidiom = fb₂ at hbi ⊢
    cases hai with
    | mulSame32 isHiA hu hw =>
      cases isHiA
      · cases hbi with
        | crossShl32 _ _ => dsimp only; split; exact .some false hu hw; exact .none
        | _ => dsimp only; rw [← ha₁, ← ha₂, ← hb₁, ← hb₂]; exact hhi
      · dsimp only; rw [← ha₁, ← ha₂, ← hb₁, ← hb₂]; exact hhi
    | crossShl32 hu hw =>
      cases hbi with
      | mulSame32 isHiB _ _ =>
        cases isHiB
        · dsimp only; split; exact .some false hu hw; exact .none
        · dsimp only; rw [← ha₁, ← ha₂, ← hb₁, ← hb₂]; exact hhi
      | _ => dsimp only; rw [← ha₁, ← ha₂, ← hb₁, ← hb₂]; exact hhi
    | _ => dsimp only; rw [← ha₁, ← ha₂, ← hb₁, ← hb₂]; exact hhi

private theorem matchMul128AddStep_rel (hG : FRelG G' G) (b n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    OptFoldEmitRel G' G b (matchMul128AddStep? b n a₁ b₁) (matchMul128AddStep? b n a₂ b₂) := by
  by_cases hn : n = 64
  · subst hn; simp only [matchMul128AddStep?]
    have hm := matchMul128Add_rel hG ha hb
    generalize matchMul128Add? a₁ b₁ = m₁ at hm ⊢
    generalize matchMul128Add? a₂ b₂ = m₂ at hm ⊢
    cases hm with
    | none => exact .none
    | some isHi hu hw =>
      cases isHi
      · exact .some (.mk (.mk (.umulw 64) (.cons hu (.cons hw .nil)))
          fun (x₀, x₁, ()) (y₀, y₁, ()) => FRelG.cons_two_first hG x₀ x₁ y₀ y₁ IdiomDefRel.none)
      · exact .some (.mk (.mk (.umulw 64) (.cons hu (.cons hw .nil)))
          fun (x₀, x₁, ()) (y₀, y₁, ()) => FRelG.cons_two_second hG x₀ x₁ y₀ y₁ IdiomDefRel.none)
  · rw [matchMul128AddStep?.eq_def (V := V₁), matchMul128AddStep?.eq_def (V := V₂)]
    split
    · exact False.elim (hn rfl)
    · split
      · exact False.elim (hn rfl)
      · exact .none

private inductive AddcInMatchRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (AddcInMatch V₁ n) → Option (AddcInMatch V₂ n) → Prop
  | none : AddcInMatchRel G' Option.none Option.none
  | plain {x₁ y₁ : Arg V₁ (.bits n)} {x₂ y₂ : Arg V₂ (.bits n)}
      {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool}
      (hx : ArgRel G' (.bits n) x₁ x₂) (hy : ArgRel G' (.bits n) y₁ y₂)
      (hc : ArgRel G' .bool c₁ c₂) :
      AddcInMatchRel G' (Option.some (.plain x₁ y₁ c₁)) (Option.some (.plain x₂ y₂ c₂))
  | chain {x₁ y₁ : Arg V₁ (.bits n)} {x₂ y₂ : Arg V₂ (.bits n)}
      {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool}
      (s1Key : FKey (.bits n)) (c1Key : FKey .bool)
      (hx : ArgRel G' (.bits n) x₁ x₂) (hy : ArgRel G' (.bits n) y₁ y₂)
      (hc : ArgRel G' .bool c₁ c₂) :
      AddcInMatchRel G' (Option.some (.chain x₁ y₁ c₁ s1Key c1Key))
                        (Option.some (.chain x₂ y₂ c₂ s1Key c1Key))

private theorem matchAddcIn_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    AddcInMatchRel G' (matchAddcIn? n a₁ b₁) (matchAddcIn? n a₂ b₂) := by
  have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  dsimp only [matchAddcIn?]
  generalize ha₁ : a₁.fidiom = fa₁ at hai ⊢; generalize ha₂ : a₂.fidiom = fa₂ at hai ⊢
  cases hai with
  | addcSum hx hy _ =>
    generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
    cases hbi with
    | ofBoolVal _ hcin => rw [ha.fkey_eq hG]; exact .chain _ _ hx hy hcin
    | addOfBool _ hx' hc' => exact .plain (ha.fout hG) hx' hc'
    | _ => exact .none
  | addPlain hx hy =>
    generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
    cases hbi with
    | ofBoolVal _ hcin => exact .plain hx hy hcin
    | addOfBool _ hx' hc' => exact .plain (ha.fout hG) hx' hc'
    | _ => exact .none
  | ofBoolVal _ hcin =>
    generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
    cases hbi with
    | addcSum hx hy _ => rw [hb.fkey_eq hG]; exact .chain _ _ hx hy hcin
    | addPlain hx hy => exact .plain hx hy hcin
    | addOfBool _ hx' hc' => exact .plain (ha.fout hG) hx' hc'
    | _ => exact .none
  | addOfBool _ hx hc => exact .plain hx (hb.fout hG) hc
  | _ =>
    generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
    cases hbi with
    | addOfBool _ hx hc => exact .plain (ha.fout hG) hx hc
    | _ => exact .none

private inductive SubbInMatchRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (Arg V₁ (.bits n) × Arg V₁ (.bits n) × Arg V₁ .bool) →
    Option (Arg V₂ (.bits n) × Arg V₂ (.bits n) × Arg V₂ .bool) → Prop
  | none : SubbInMatchRel G' Option.none Option.none
  | some {x₁ y₁ : Arg V₁ (.bits n)} {x₂ y₂ : Arg V₂ (.bits n)}
      {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool}
      (hx : ArgRel G' (.bits n) x₁ x₂) (hy : ArgRel G' (.bits n) y₁ y₂)
      (hc : ArgRel G' .bool c₁ c₂) :
      SubbInMatchRel G' (Option.some (x₁, y₁, c₁)) (Option.some (x₂, y₂, c₂))

private theorem matchSubbIn_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    SubbInMatchRel G' (matchSubbIn? n a₁ b₁) (matchSubbIn? n a₂ b₂) := by
  have hai : BitsIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  have hbi : BitsIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  dsimp only [matchSubbIn?]
  have hfall : SubbInMatchRel G'
      (match a₁.fidiom with
        | .subOfBool _ x _ bin _ => some (x, b₁.fout, bin)
        | _ => none)
      (match a₂.fidiom with
        | .subOfBool _ x _ bin _ => some (x, b₂.fout, bin)
        | _ => none) := by
    generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
    cases hai with
    | subOfBool _ hx hc => exact .some hx (hb.fout hG) hc
    | _ => exact .none
  have hsp := asSubPair_rel hai
  generalize asSubPair? a₁.fidiom = sp₁ at hsp ⊢
  generalize asSubPair? a₂.fidiom = sp₂ at hsp ⊢
  cases hsp with
  | none => exact hfall
  | some hx hy =>
    generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
    cases hbi with
    | ofBoolVal _ hbin => exact .some hx hy hbin
    | _ => exact hfall

private inductive BoolOrSubbMatchRel (G' : Ctx V₁ V₂) :
    Option (BoolOrSubbMatch V₁) → Option (BoolOrSubbMatch V₂) → Prop
  | none : BoolOrSubbMatchRel G' Option.none Option.none
  | some (n : Nat) {x₁ y₁ : Arg V₁ (.bits n)} {x₂ y₂ : Arg V₂ (.bits n)}
      {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool}
      (hx : ArgRel G' (.bits n) x₁ x₂) (hy : ArgRel G' (.bits n) y₁ y₂)
      (hc : ArgRel G' .bool c₁ c₂) :
      BoolOrSubbMatchRel G' (Option.some (.mk n x₁ y₁ c₁)) (Option.some (.mk n x₂ y₂ c₂))

private theorem matchBoolOrSubbDir_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) .bool} {a₂ b₂ : Arg (FVal V₂) .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂) :
    BoolOrSubbMatchRel G' (matchBoolOrSubbDir? a₁ b₁) (matchBoolOrSubbDir? a₂ b₂) := by
  have hai : BoolIdiomRel G' a₁.fidiom a₂.fidiom := ha.fidiom_rel hG
  have hbi : BoolIdiomRel G' b₁.fidiom b₂.fidiom := hb.fidiom_rel hG
  dsimp only [matchBoolOrSubbDir?]
  generalize a₁.fidiom = fa₁ at hai ⊢; generalize a₂.fidiom = fa₂ at hai ⊢
  generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
  cases hai with
  | borrow1 n hx hy =>
    cases hbi with
    | borrow2 n' _ _ hbin =>
      dsimp only; split
      · next hnn =>
        subst hnn; dsimp only; split
        · exact .some n hx hy hbin
        · exact .none
      · exact .none
    | _ => exact .none
  | _ => exact .none

private theorem matchBoolOrSubb_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) .bool} {a₂ b₂ : Arg (FVal V₂) .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂) :
    BoolOrSubbMatchRel G' (matchBoolOrSubb? a₁ b₁) (matchBoolOrSubb? a₂ b₂) := by
  dsimp only [matchBoolOrSubb?]
  have hd := matchBoolOrSubbDir_rel hG ha hb
  generalize matchBoolOrSubbDir? a₁ b₁ = d₁ at hd ⊢
  generalize matchBoolOrSubbDir? a₂ b₂ = d₂ at hd ⊢
  cases hd with
  | some n hx hy hbin => exact .some n hx hy hbin
  | none => exact matchBoolOrSubbDir_rel hG hb ha

private theorem idiomEmit?_rel (hG : FRelG G' G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (b : Nat) (want2 : Bool) :
    OptFoldEmitRel G' G b
      (({ code := code, args := args₁ } : Op (FVal V₁) ts).idiomEmit? b want2)
      (({ code := code, args := args₂ } : Op (FVal V₂) ts).idiomEmit? b want2) := by
  cases code with
  | or t =>
    cases t with
    | bits w =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?]
      by_cases hw64 : w = 64
      · subst hw64; simp only [matchMul128LoOrStep?]
        have hm := matchMul128LoOr_rel hG ha hb
        generalize matchMul128LoOr? a₁ b₁ = m₁ at hm ⊢
        generalize matchMul128LoOr? a₂ b₂ = m₂ at hm ⊢
        cases hm with
        | none => exact .none
        | some hu hw =>
          exact .some (.mk (.mk (.umulw 64) (.cons hu (.cons hw .nil)))
            fun (x₀, x₁, ()) (y₀, y₁, ()) => FRelG.cons_two_first hG x₀ x₁ y₀ y₁ IdiomDefRel.none)
      · rw [matchMul128LoOrStep?.eq_def (V := V₁), matchMul128LoOrStep?.eq_def (V := V₂)]
        split
        · exact False.elim (hw64 rfl)
        · split
          · exact False.elim (hw64 rfl)
          · exact .none
    | bool =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?]
      have hm := matchBoolOrSubb_rel hG ha hb
      generalize matchBoolOrSubb? a₁ b₁ = m₁ at hm ⊢
      generalize matchBoolOrSubb? a₂ b₂ = m₂ at hm ⊢
      cases hm with
      | none => exact .none
      | some n hx hy hbin =>
        exact .some (.mk (.mk (.subb n) (.cons hx (.cons hy (.cons hbin .nil))))
          fun (x₀, x₁, ()) (y₀, y₁, ()) => FRelG.cons_two_second hG x₀ x₁ y₀ y₁ IdiomDefRel.none)
    | _ => exact .none
  | add t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?]
      have hms := matchMul128AddStep_rel hG b n ha hb
      generalize matchMul128AddStep? b n a₁ b₁ = ms₁ at hms ⊢
      generalize matchMul128AddStep? b n a₂ b₂ = ms₂ at hms ⊢
      cases hms with
      | some hs => exact .some hs
      | none =>
        dsimp only; split; rotate_left; · exact .none
        have hac := matchAddcIn_rel hG n ha hb
        generalize matchAddcIn? n a₁ b₁ = ac₁ at hac ⊢
        generalize matchAddcIn? n a₂ b₂ = ac₂ at hac ⊢
        cases hac with
        | chain s1Key c1Key hx hy hcin =>
          exact .some (.mk (.mk (.addc n) (.cons hx (.cons hy (.cons hcin .nil))))
            fun (x₀, x₁, ()) (y₀, y₁, ()) =>
              FRelG.cons_two_first hG x₀ x₁ y₀ y₁
                (.addcChain (.var (List.mem_cons_of_mem _ List.mem_cons_self))))
        | plain hx hy hcin =>
          exact .some (.mk (.mk (.addc n) (.cons hx (.cons hy (.cons hcin .nil))))
            fun (x₀, x₁, ()) (y₀, y₁, ()) => FRelG.cons_two_first hG x₀ x₁ y₀ y₁ IdiomDefRel.none)
        | none =>
          dsimp only; split; rotate_left; · exact .none
          rw [ha.fkey_eq hG, hb.fkey_eq hG]
          exact .some (.mk (.mk (.addc n) (.cons (ha.fout hG) (.cons (hb.fout hG) (.cons
            (ArgRel.imm (t := .bool) false) .nil))))
            fun (x₀, x₁, ()) (y₀, y₁, ()) =>
              FRelG.cons_two_first hG x₀ x₁ y₀ y₁
                (.addcSum
                  ((ha.fout hG).weaken (fun _ hp => List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ hp)))
                  ((hb.fout hG).weaken (fun _ hp => List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ hp)))
                  (.var (List.mem_cons_of_mem _ List.mem_cons_self))))
    | _ => exact .none
  | sub t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?]
      split; rotate_left; · exact .none
      have hsb := matchSubbIn_rel hG n ha hb
      generalize matchSubbIn? n a₁ b₁ = sb₁ at hsb ⊢
      generalize matchSubbIn? n a₂ b₂ = sb₂ at hsb ⊢
      cases hsb with
      | some hx hy hbin =>
        exact .some (.mk (.mk (.subb n) (.cons hx (.cons hy (.cons hbin .nil))))
          fun (x₀, x₁, ()) (y₀, y₁, ()) => FRelG.cons_two_first hG x₀ x₁ y₀ y₁ IdiomDefRel.none)
      | none =>
        dsimp only; split; rotate_left; · exact .none
        rw [ha.fkey_eq hG, hb.fkey_eq hG]
        exact .some (.mk (.mk (.subb n) (.cons (ha.fout hG) (.cons (hb.fout hG) (.cons
          (ArgRel.imm (t := .bool) false) .nil))))
          fun (x₀, x₁, ()) (y₀, y₁, ()) =>
            FRelG.cons_two_first hG x₀ x₁ y₀ y₁
              (.subbDiff
                ((ha.fout hG).weaken (fun _ hp => List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ hp)))
                ((hb.fout hG).weaken (fun _ hp => List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ hp)))
                (.var (List.mem_cons_of_mem _ List.mem_cons_self))))
    | _ => exact .none
  | cmp o t m h =>
    subst h
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?]
      split; rotate_left; · exact .none
      cases o with
      | ult =>
        exact .some (.mk (.mk (.subb n) (.cons (ha.fout hG) (.cons (hb.fout hG) (.cons
          (ArgRel.imm (t := .bool) false) .nil))))
          fun (x₀, x₁, ()) (y₀, y₁, ()) =>
            FRelG.cons_two_second hG x₀ x₁ y₀ y₁
              ((cmpBitsBoolIdiom_rel hG .ult n ha hb).weaken
                (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
      | ugt =>
        exact .some (.mk (.mk (.subb n) (.cons (hb.fout hG) (.cons (ha.fout hG) (.cons
          (ArgRel.imm (t := .bool) false) .nil))))
          fun (x₀, x₁, ()) (y₀, y₁, ()) =>
            FRelG.cons_two_second hG x₀ x₁ y₀ y₁
              ((cmpBitsBoolIdiom_rel hG .ugt n ha hb).weaken
                (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
      | _ => exact .none
    | _ => exact .none
  | _ => all_goals exact .none

theorem OpRel.foldEmitCore_rel (hG : FRelG G' G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (b : Nat) (want2 : Bool) :
    FoldEmitRel G' G b
      (({ code := code, args := args₁ } : Op (FVal V₁) ts).foldEmitCore b want2)
      (({ code := code, args := args₂ } : Op (FVal V₂) ts).foldEmitCore b want2) := by
  dsimp only [Op.foldEmitCore]
  have hidm := idiomEmit?_rel hG hargs b want2 (code := code)
  generalize ({ code := code, args := args₁ } : Op (FVal V₁) ts).idiomEmit? b want2 = id₁ at hidm ⊢
  generalize ({ code := code, args := args₂ } : Op (FVal V₂) ts).idiomEmit? b want2 = id₂ at hidm ⊢
  cases hidm with
  | some hs => exact hs
  | none => exact .mk (OpRel.foldRewrite_rel hG hargs) fun xs₁ xs₂ => hG.foldWrap hargs b xs₁ xs₂

private def FKeyRelG (G : Ctx (FVal V₁) (FVal V₂)) : Prop :=
  ∀ p ∈ G, p.2.1.key = p.2.2.key

private theorem FRelG.toKeyRelG (hG : FRelG G' G) : FKeyRelG G :=
  fun p hp => (hG p hp).2.1

private theorem FKeyRelG.dummyOne {G : Ctx (FVal V₁) (FVal V₂)} (hK : FKeyRelG G)
    (t : Ty) (nk : Nat) :
    FKeyRelG (⟨t, dummyFVal (V := V₁) nk, dummyFVal (V := V₂) nk⟩ :: G) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hmem
  · rfl
  · exact hK p hmem

private theorem FKeyRelG.dummyTup :
    ∀ (ts : List Ty) (nk : Nat) {G : Ctx (FVal V₁) (FVal V₂)}, FKeyRelG G →
      FKeyRelG (Tup.zip (dummyFVals (V := V₁) ts nk) (dummyFVals (V := V₂) ts nk) ++ G)
  | [], _, _, hK => hK
  | t :: ts, nk, _, hK => by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · rfl
    · exact FKeyRelG.dummyTup ts (nk + 1) hK p hmem

private theorem ArgRel.fkey_eq_of_keyRel {G : Ctx (FVal V₁) (FVal V₂)} (hK : FKeyRelG G)
    {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t} :
    ArgRel G t a₁ a₂ → a₁.fkey = a₂.fkey
  | .var h => hK _ h | .imm _ => rfl

private theorem TRel.fkey_eq_of_keyRel {G : Ctx (FVal V₁) (FVal V₂)} (hK : FKeyRelG G) :
    ∀ {sig : List Ty} {as₁ : Tup (Arg (FVal V₁)) sig} {as₂ : Tup (Arg (FVal V₂)) sig},
      TRel (ArgRel G) as₁ as₂ →
      tupMapArg (fun _ => Arg.fkey) as₁ = tupMapArg (fun _ => Arg.fkey) as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons ha hs => by
    dsimp only [tupMapArg]
    rw [ha.fkey_eq_of_keyRel hK, TRel.fkey_eq_of_keyRel hK hs]

private theorem peekFlagsExpr_eq {L₁ L₂ : List Ty → Type} {D : Ctx L₁ L₂} {rs : List Ty}
    (stepFlags : {sig ts : List Ty} → OpCode sig ts → Tup FKey sig → UInt8) :
    ∀ (fuel nk : Nat) {G : Ctx (FVal V₁) (FVal V₂)}
      {e₁ : Expr (FVal V₁) L₁ rs} {e₂ : Expr (FVal V₂) L₂ rs},
      FKeyRelG G → Wf G D e₁ e₂ →
      peekFlagsExpr stepFlags fuel nk e₁ = peekFlagsExpr stepFlags fuel nk e₂
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, nk, _, _, _, hK, hwf => by
    cases hwf with
    | let_ hop hwk =>
      cases hop with
      | mk code hargs =>
        dsimp only [peekFlagsExpr]
        rw [TRel.fkey_eq_of_keyRel hK hargs,
          peekFlagsExpr_eq stepFlags fuel (nk + _) (hK.dummyTup _ nk) (hwk _ _)]
    | load t _ hwk =>
      dsimp only [peekFlagsExpr]
      exact peekFlagsExpr_eq stepFlags fuel (nk + 1) (hK.dummyOne t nk) (hwk _ _)
    | store _ _ hwk =>
      dsimp only [peekFlagsExpr]
      exact peekFlagsExpr_eq stepFlags fuel nk hK hwk
    | call _ _ hwk =>
      dsimp only [peekFlagsExpr]
      exact peekFlagsExpr_eq stepFlags fuel (nk + _) (hK.dummyTup _ nk) (hwk _ _)
    | _ => rfl

theorem OpRel.peekWant2_eq {L₁ L₂ : List Ty → Type} {D : Ctx L₁ L₂} {rs : List Ty}
    (hG : FRelG G' G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (b : Nat)
    {k₁ : Tup (FVal V₁) ts → Expr (FVal V₁) L₁ rs}
    {k₂ : Tup (FVal V₂) ts → Expr (FVal V₂) L₂ rs}
    (hwk : ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)) :
    ({ code := code, args := args₁ } : Op (FVal V₁) ts).peekWant2 b k₁ =
    ({ code := code, args := args₂ } : Op (FVal V₂) ts).peekWant2 b k₂ := by
  have hK := hG.toKeyRelG
  cases code with
  | add t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.peekWant2]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
      split; rotate_left; · rfl
      rw [peekFlagsExpr_eq _ peekBudget (b + 1) (hK.dummyTup [.bits n] b) (hwk _ _)]
    | _ => rfl
  | sub t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.peekWant2]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
      split; rotate_left; · rfl
      rw [peekFlagsExpr_eq _ peekBudget (b + 1) (hK.dummyTup [.bits n] b) (hwk _ _)]
    | _ => rfl
  | cmp o t m h =>
    subst h
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      cases o with
      | ult | ugt =>
        dsimp only [Op.peekWant2]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
        split; rotate_left; · rfl
        rw [peekFlagsExpr_eq _ peekBudget (b + 1) (hK.dummyTup [.bool] b) (hwk _ _)]
      | _ => rfl
    | _ => rcases args₁ with ⟨_, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, ⟨⟩⟩; cases o <;> rfl
  | _ => rfl

end

/-! ## Block projection helper and `Wf.induct` correctness proofs -/

theorem foldB_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (b : Nat) :
    {sig : List (List Ty)} → {ts : List Ty} → (bs : Blocks (FVal V) L rs sig) →
    (i : Member ts sig) → (xs : Tup V ts) →
    (foldB b bs).get i xs = fold (b + ts.length) (bs.get i (freshFVals ts xs b))
  | _, _, .cons _ _, .here, _ => rfl
  | _, _, .cons _ bs, .there i, xs => foldB_get b bs i xs

private theorem fold_let {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (next : Nat) (op : Op (FVal V) ts) (k : Tup (FVal V) ts → Expr (FVal V) L rs) :
    fold next (.let_ op k) =
      match op.simpAct with
      | some act => fold next (k (act.apply op.args))
      | none =>
        match op.simpProv? with
        | some res => fold next (k res)
        | none =>
          let step := op.foldEmit next k
          .let_ step.op fun xs => fold (next + step.ts'.length) (k (step.wrap xs)) := by
  delta fold; dsimp only [Expr.brecOn, Expr.rec, fold._f]
  cases op.simpAct <;> cases op.simpProv? <;> rfl

/-- Weakest-precondition preservation for `fold`, proved via `Wf.induct`. -/
theorem fold_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (FVal Val) Val} {D : Ctx Cont Cont}
    {e₁ : Expr (FVal Val) Cont rs} {e₂ : Expr Val Cont rs} (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ D, p.2.1 = p.2.2) →
    ∀ b ρ, FGood ρ b G → ∀ m, wp Γ Q X e₂ m → wp Γ Q X (fold b e₁) m := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro hD b ρ hG m hw; dsimp only [wp] at hw
    cases hop with
    | @mk sig _ code args₁ args₂ hargs =>
      rw [fold_let]
      cases hact : ({ code := code, args := args₁ } : Op (FVal Val) ts).simpAct with
      | some act =>
        obtain ⟨hk2, hfg⟩ := OpRel.simpAct_sound hG hargs hact hw
        exact ih (act.apply args₁) (SimpAct.vals (vals args₂) act) hD b ρ hfg m hk2
      | none =>
        cases hprov : ({ code := code, args := args₁ } : Op (FVal Val) ts).simpProv? with
        | some res =>
          obtain ⟨xs, hk2, hfg⟩ := OpRel.simpProv?_sound hG hargs hprov hw
          exact ih res xs hD b ρ hfg m hk2
        | none =>
          dsimp only [Op.foldEmit, wp]
          exact Op.wp_mono (fun xs ⟨ys, hys, hG'⟩ =>
            ih _ ys hD (b + _) (fupdTup ρ b xs) hG' m hys)
            (OpRel.foldEmitCore_wp hG hargs
              (({ code := code, args := args₁ } : Op (FVal Val) ts).peekWant2 b k₁) hw)
  | load t ha _ ih =>
    intro hD b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; rcases hw with ⟨v, hv, hk⟩
    exact ⟨v, ha.fout_val hG ▸ hv,
      ih (FVal.fresh v b) v hD (b + 1) (fupd ρ b v) (hG.freshOne v) m hk⟩
  | store hv ha _ ih =>
    intro hD b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; rw [ha.fout_val hG, hv.fout_val hG]
    exact ⟨hw.1, ih hD b ρ hG _ hw.2⟩
  | call f hargs _ ih =>
    intro hD b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; rcases hw with ⟨P, E, hΓ, hP, hE⟩
    rw [hargs.fout_vals hG]
    exact ⟨P, E, hΓ, fun r m' hp =>
      ih (freshFVals _ r b) r hD (b + _) (fupdTup ρ b r) (hG.freshFVals r) m' (hP r m' hp), hE⟩
  | @jnz G D c₁ c₂ t₁ t₂ e₁ e₂ hc _ _ iht ihe =>
    intro hD b ρ hG m hw; dsimp only [wp] at hw; have hcv := hc.fout_val hG; dsimp only [fold]
    cases hcf : c₁.fout with
    | imm bv =>
      rw [hcf] at hcv
      cases bv
      · exact ihe hD b ρ hG m (hw.2 hcv.symm)
      · exact iht hD b ρ hG m (hw.1 hcv.symm)
    | var _ =>
      rw [hcf] at hcv; dsimp only [wp]
      exact ⟨fun h => iht hD b ρ hG m (hw.1 (hcv ▸ h)), fun h => ihe hD b ρ hG m (hw.2 (hcv ▸ h))⟩
  | jump hj hargs =>
    intro hD b ρ hG m hw; have hj' := hD _ hj; dsimp only at hj'
    dsimp only [wp, fold] at hw ⊢; rw [hj', hargs.fout_vals hG]; exact hw
  | ret hvs | exit _ hvs =>
    intro _ b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; rw [hvs.fout_vals hG]; exact hw
  | hlt => intro _ _ _ _ _ hw; exact hw
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro hD b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; intro Js hclosed
    refine ihk Js Js (tup_zip_self_eq hD Js) b ρ hG m (hw Js ?_)
    rw [closed_iff] at hclosed ⊢; intro ts i xs m' hb
    have hfold := ihb Js Js i (freshFVals ts xs b) xs (tup_zip_self_eq hD Js)
      (b + ts.length) (fupdTup ρ b xs) (hG.freshFVals xs) m' hb
    rw [← foldB_get b (b₁ Js) i xs] at hfold; exact hclosed i xs m' hfold

/-- Well-formedness preservation for `fold`, proved via `Wf.induct`. -/
theorem fold_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (FVal V₁) (FVal V₂)} {D : Ctx L₁ L₂}
    {e₁ : Expr (FVal V₁) L₁ rs} {e₂ : Expr (FVal V₂) L₂ rs} (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂}, FRelG G' G → ∀ b, Wf G' D (fold b e₁) (fold b e₂) := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop hwk ih =>
    intro G' hG b
    cases hop with
    | @mk sig _ code args₁ args₂ hargs =>
      rw [fold_let, fold_let, OpRel.simpAct_eq hG hargs (code := code)]
      cases hact : ({ code := code, args := args₂ } : Op (FVal V₂) ts).simpAct with
      | some act => exact ih _ _ (hG.apply_simpAct hargs act) b
      | none =>
        have hpr := OpRel.simpProv?_rel hG hargs (code := code)
        cases hp₁ : ({ code := code, args := args₁ } : Op (FVal V₁) ts).simpProv? <;>
          cases hp₂ : ({ code := code, args := args₂ } : Op (FVal V₂) ts).simpProv? <;>
          rw [hp₁, hp₂] at hpr
        · dsimp only [Op.foldEmit]
          rw [OpRel.peekWant2_eq hG hargs b hwk (code := code)]
          have hstep := OpRel.foldEmitCore_rel hG hargs b
            (({ code := code, args := args₂ } : Op (FVal V₂) ts).peekWant2 b k₂) (code := code)
          generalize ({ code := code, args := args₁ } : Op (FVal V₁) ts).foldEmitCore b _ = s₁
            at hstep ⊢
          generalize ({ code := code, args := args₂ } : Op (FVal V₂) ts).foldEmitCore b _ = s₂
            at hstep ⊢
          cases hstep with
          | mk hop' hwrap =>
            exact .let_ hop' fun xs₁ xs₂ => ih _ _ (hwrap xs₁ xs₂) (b + _)
        · exact False.elim hpr
        · exact False.elim hpr
        · exact ih _ _ hpr b
  | load t ha _ ih =>
    intro _ hG b; exact .load t (ha.fout hG) fun v₁ v₂ => ih _ _ (hG.freshOne v₁ v₂ b) (b + 1)
  | store hv ha _ ih => intro _ hG b; exact .store (hv.fout hG) (ha.fout hG) (ih hG b)
  | call f hargs _ ih =>
    intro _ hG b
    exact .call f (TRel.fout hG hargs) fun xs₁ xs₂ => ih _ _ (hG.freshFVals xs₁ xs₂ b) (b + _)
  | @jnz G D c₁ c₂ t₁ t₂ e₁ e₂ hc _ _ iht ihe =>
    intro _ hG b; dsimp only [fold]
    cases hc with
    | @var v₁ v₂ h =>
      rcases v₁ with ⟨a₁, κ₁, ex₁, iv₁, id₁⟩; rcases v₂ with ⟨a₂, κ₂, ex₂, iv₂, id₂⟩
      obtain ⟨h', _, _, _, _⟩ := hG _ h; dsimp only at h' ⊢
      cases h' with
      | var hm => exact .jnz (.var hm) (iht hG b) (ihe hG b)
      | imm bv => cases bv <;> first | exact iht hG b | exact ihe hG b
    | imm bv => cases bv <;> first | exact iht hG b | exact ihe hG b
  | jump hj hargs => intro _ hG _; exact .jump hj (TRel.fout hG hargs)
  | ret hvs => intro _ hG _; exact .ret (TRel.fout hG hvs)
  | exit f hargs => intro _ hG _; exact .exit f (TRel.fout hG hargs)
  | hlt => intro _ _ _; exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro _ hG b
    refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) (fun Js₁ Js₂ => ihk Js₁ Js₂ hG b)
    simpa [foldB_get] using ihb Js₁ Js₂ i _ _ (hG.freshFVals xs₁ xs₂ b) (b + _)

/-! ## Closed functions -/

theorem Func.fold_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) : (Func.fold f).Wf := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have hwf := hf (FVal V₁) (FVal V₂) L₁ L₂ (freshFVals as xs₁ 0) (freshFVals as xs₂ 0)
  have hrel : FRelG (Tup.zip xs₁ xs₂)
      (Tup.zip (freshFVals as xs₁ 0) (freshFVals as xs₂ 0)) := by
    simpa using FRelG.freshFVals (G := []) (G' := []) (fun _ hp => nomatch hp) xs₁ xs₂ 0
  exact LeanQbe.T.fold_wf hwf hrel as.length

/-- Folding refines function contracts: any source contract holds on `Func.fold f`. -/
theorem Func.fold_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.fold f) xs m Q X := by
  have hwf := hf (FVal Val) Val Cont Cont (freshFVals as xs 0) xs
  have hgood : FGood (fupdTup (fun _ _ => default) 0 xs) as.length
      (Tup.zip (freshFVals as xs 0) xs) := by
    simpa using FGood.freshFVals (ρ := fun _ _ => default) (b := 0) (G := [])
      (fun _ hp => nomatch hp) xs
  exact LeanQbe.T.fold_wp hwf (fun _ hp => nomatch hp) as.length _ hgood m h

end LeanQbe.T
