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
def ExtDefRel (G' : Ctx V₁ V₂) : {t : Ty} → ExtDef V₁ t → ExtDef V₂ t → Prop
  | .bits _, some e₁, some e₂ => BitsExtRel G' e₁ e₂
  | .bits _, none, none => True
  | .bits _, _, _ => False
  | .bool, _, _ | .float _, _, _ | .pair _ _, _, _ => True
/-- Relational invariant for unary-involution provenance `UnInv`. -/
inductive UnInvRel (G' : Ctx V₁ V₂) {t : Ty} : UnInv V₁ t → UnInv V₂ t → Prop
  | mk (kind : InvKind) {s₁ : Arg V₁ t} {s₂ : Arg V₂ t} {sk : FKey t}
      (hs : ArgRel G' t s₁ s₂) : UnInvRel G' ⟨kind, s₁, sk⟩ ⟨kind, s₂, sk⟩
/-- Relational invariant for optional unary-involution provenance `Option (UnInv V t)`. -/
def UnInvOptRel (G' : Ctx V₁ V₂) {t : Ty} : Option (UnInv V₁ t) → Option
  (UnInv V₂ t) → Prop
  | some iv₁, some iv₂ => UnInvRel G' iv₁ iv₂
  | none, none => True
  | _, _ => False
/-- Relational invariant for `BitsIdiom`. -/
inductive BitsIdiomRel (G' : Ctx V₁ V₂) : {n : Nat} → BitsIdiom V₁ n → BitsIdiom V₂ n → Prop
  | none {n : Nat} : BitsIdiomRel G' (n := n) .none .none
  | addPlain {n : Nat} {a₁ b₁ a₂ b₂ ak bk}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂) :
      BitsIdiomRel G' (.addPlain a₁ b₁ ak bk) (.addPlain a₂ b₂ ak bk)
  | subPlain {n : Nat} {a₁ b₁ a₂ b₂ ak bk}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂) :
      BitsIdiomRel G' (.subPlain a₁ b₁ ak bk) (.subPlain a₂ b₂ ak bk)
  | addcSum {n : Nat} {a₁ b₁ a₂ b₂ ak bk c₁ c₂ ck}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂)
      (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.addcSum a₁ b₁ ak bk c₁ ck) (.addcSum a₂ b₂ ak bk c₂ ck)
  | subbDiff {n : Nat} {a₁ b₁ a₂ b₂ ak bk c₁ c₂ ck}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hb : ArgRel G' (.bits n) b₁ b₂)
      (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.subbDiff a₁ b₁ ak bk c₁ ck) (.subbDiff a₂ b₂ ak bk c₂ ck)
  | addcChain {n : Nat} {s1Key : FKey (.bits n)} {c1Key coutKey c₁ c₂}
      (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.addcChain s1Key c1Key c₁ coutKey) (.addcChain s1Key c1Key c₂ coutKey)
  | ofBoolVal {n : Nat} (hpos : 0 < n) {c₁ c₂ ck} (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.ofBoolVal hpos c₁ ck) (.ofBoolVal hpos c₂ ck)
  | selectConst {n : Nat} {c₁ c₂ ck} {k1 k2 : BitVec n} (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.selectConst c₁ ck k1 k2) (.selectConst c₂ ck k1 k2)
  | addOfBool {n : Nat} (hpos : 0 < n) {a₁ a₂ ak c₁ c₂ ck}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.addOfBool hpos a₁ ak c₁ ck) (.addOfBool hpos a₂ ak c₂ ck)
  | subOfBool {n : Nat} (hpos : 0 < n) {a₁ a₂ ak c₁ c₂ ck}
      (ha : ArgRel G' (.bits n) a₁ a₂) (hc : ArgRel G' .bool c₁ c₂) :
      BitsIdiomRel G' (.subOfBool hpos a₁ ak c₁ ck) (.subOfBool hpos a₂ ak c₂ ck)
  | trunc64 {s₁ s₂ sk} (hs : ArgRel G' i64 s₁ s₂) :
      BitsIdiomRel G' (.trunc64 s₁ sk) (.trunc64 s₂ sk)
  | half32 (isHi : Bool) {s₁ s₂ sk} (hs : ArgRel G' i64 s₁ s₂) :
      BitsIdiomRel G' (.half32 isHi s₁ sk) (.half32 isHi s₂ sk)
  | mulSame32 (isHi : Bool) {a₁ b₁ a₂ b₂ ak bk}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.mulSame32 isHi a₁ b₁ ak bk) (.mulSame32 isHi a₂ b₂ ak bk)
  | mulLoHi32 {a₁ b₁ a₂ b₂ ak bk} (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.mulLoHi32 a₁ b₁ ak bk) (.mulLoHi32 a₂ b₂ ak bk)
  | p00Lo32 {a₁ b₁ a₂ b₂ ak bk} (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.p00Lo32 a₁ b₁ ak bk) (.p00Lo32 a₂ b₂ ak bk)
  | midPart (m0 m1 m2 : Bool) {a₁ b₁ a₂ b₂ ak bk}
      (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.midPart m0 m1 m2 a₁ b₁ ak bk) (.midPart m0 m1 m2 a₂ b₂ ak bk)
  | midShl32 {a₁ b₁ a₂ b₂ ak bk} (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.midShl32 a₁ b₁ ak bk) (.midShl32 a₂ b₂ ak bk)
  | crossSum32 {a₁ b₁ a₂ b₂ ak bk} (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.crossSum32 a₁ b₁ ak bk) (.crossSum32 a₂ b₂ ak bk)
  | crossShl32 {a₁ b₁ a₂ b₂ ak bk} (ha : ArgRel G' i64 a₁ a₂) (hb : ArgRel G' i64 b₁ b₂) :
      BitsIdiomRel G' (.crossShl32 a₁ b₁ ak bk) (.crossShl32 a₂ b₂ ak bk)
  | hiPart (h0 h1 h2 h3 : Bool) {a₁ b₁ a₂ b₂ ak bk}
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
def IdiomDefRel (G' : Ctx V₁ V₂) : {t : Ty} → IdiomDef V₁ t → IdiomDef V₂ t → Prop
  | .bits _, i₁, i₂ => BitsIdiomRel G' i₁ i₂
  | .bool, i₁, i₂ => BoolIdiomRel G' i₁ i₂
  | .float _, _, _ | .pair _ _, _, _ => True
theorem IdiomDefRel.none {G' : Ctx V₁ V₂} {t : Ty} :
    IdiomDefRel G' (IdiomDef.none (t := t)) (IdiomDef.none (t := t)) := by
  cases t <;> first | exact BitsIdiomRel.none | exact BoolIdiomRel.none | trivial
theorem BitsIdiomRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n} (h : BitsIdiomRel G₁ i₁ i₂) :
    BitsIdiomRel G₂ i₁ i₂ := by
  induction h <;> constructor <;> exact ArgRel.weaken hsub ‹_›
theorem BoolIdiomRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {i₁ : BoolIdiom V₁} {i₂ : BoolIdiom V₂} (h : BoolIdiomRel G₁ i₁ i₂) :
    BoolIdiomRel G₂ i₁ i₂ := by
  cases h with
  | none => exact .none
  | chainFlag2 ho => exact .chainFlag2 (ho.weaken hsub)
  | carry1 n ha hb => exact .carry1 n (ha.weaken hsub) (hb.weaken hsub)
  | borrow1 n ha hb => exact .borrow1 n (ha.weaken hsub) (hb.weaken hsub)
  | borrow2 n ha hb hc => exact .borrow2 n (ha.weaken hsub) (hb.weaken hsub) (hc.weaken hsub)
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
  | _ => trivial
theorem UnInvRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {iv₁ : UnInv V₁ t} {iv₂ : UnInv V₂ t} : UnInvRel G₁ iv₁ iv₂ → UnInvRel G₂ iv₁ iv₂
  | .mk k hs => .mk k (ArgRel.weaken hsub hs)
theorem UnInvOptRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {iv₁ : Option (UnInv V₁ t)} {iv₂ : Option (UnInv V₂ t)} :
    UnInvOptRel G₁ iv₁ iv₂ → UnInvOptRel G₂ iv₁ iv₂ := by
  cases iv₁ <;> cases iv₂ <;> intro h <;> first | exact h | exact UnInvRel.weaken hsub h
/-- Value relation for `FVal` entries in `FRelG`. -/
def FValRel (G' : Ctx V₁ V₂) {t : Ty} (w₁ : FVal V₁ t) (w₂ : FVal V₂ t) : Prop :=
  ArgRel G' t w₁.out w₂.out ∧ w₁.key = w₂.key ∧
  ExtDefRel G' w₁.ext w₂.ext ∧ UnInvOptRel G' w₁.inv w₂.inv ∧ IdiomDefRel G' w₁.idiom w₂.idiom
theorem FValRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {w₁ : FVal V₁ t} {w₂ : FVal V₂ t} (h : FValRel G₁ w₁ w₂) : FValRel G₂ w₁ w₂ :=
  ⟨ArgRel.weaken hsub h.1, h.2.1, h.2.2.1.weaken hsub, h.2.2.2.1.weaken hsub,
    h.2.2.2.2.weaken hsub⟩
/-- Two `FVal` contexts are related when output operands, keys, and provenances match. -/
public def FRelG (G' : Ctx V₁ V₂) (G : Ctx (FVal V₁) (FVal V₂)) : Prop :=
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
theorem FRelG.weaken {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {G'' : Ctx V₁ V₂} (hsub : ∀ p ∈ G', p ∈ G'') : FRelG G'' G :=
  fRelKit.relG_weaken hsub hG

theorem FRelG.freshFVals {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)} (hG : FRelG G' G)
    {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (b : Nat) :
    FRelG (Tup.zip xs₁ xs₂ ++ G')
      (Tup.zip (freshFVals ts xs₁ b) (freshFVals ts xs₂ b) ++ G) :=
  fRelKit.relG_freshTup (ts := ts) xs₁ xs₂ b hG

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
    ⟨.var List.mem_cons_self, rfl, ExtDefRel.weaken (fun _ hp => List.mem_cons_of_mem _ hp) he,
      trivial, hi.weaken (fun _ hp => List.mem_cons_of_mem _ hp)⟩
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
      (⟨t, ⟨.var r₁, .var b, .none, none, i₁⟩, ⟨.var r₂, .var b, .none, none, i₂⟩⟩ :: G) :=
  (hG.weaken (fun _ hp => List.mem_cons_of_mem _ hp)).cons
    ⟨.var List.mem_cons_self, rfl, ExtDefRel.none, trivial,
      hi.weaken (fun _ hp => List.mem_cons_of_mem _ hp)⟩
private theorem FRelG.cons_two_first {G' : Ctx V₁ V₂} {G : Ctx (FVal V₁) (FVal V₂)}
    (hG : FRelG G' G) {t₀ t₁ : Ty} (x₀ : V₁ t₀) (x₁ : V₁ t₁) (y₀ : V₂ t₀) (y₁ : V₂ t₁) {b : Nat}
    {i₁ : IdiomDef V₁ t₀} {i₂ : IdiomDef V₂ t₀}
    (hi : IdiomDefRel (Tup.zip (as := [t₀, t₁]) (x₀, x₁, ()) (y₀, y₁, ()) ++ G') i₁ i₂) :
    FRelG (Tup.zip (as := [t₀, t₁]) (x₀, x₁, ()) (y₀, y₁, ()) ++ G')
      (⟨t₀, ⟨.var x₀, .var b, .none, none, i₁⟩, ⟨.var y₀, .var b, .none, none, i₂⟩⟩ :: G) :=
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
private theorem trel1 {A B : Ty → Type} {R : (t : Ty) → A t → B t → Prop} {t₀ : Ty}
    {a : Tup A [t₀]} {b : Tup B [t₀]} (h : TRel R a b) : R t₀ a.1 b.1 := TRel.get .here h
private theorem trel2 {A B : Ty → Type} {R : (t : Ty) → A t → B t → Prop} {t₀ t₁ : Ty}
    {a : Tup A [t₀, t₁]} {b : Tup B [t₀, t₁]} (h : TRel R a b) :
    R t₀ a.1 b.1 ∧ R t₁ a.2.1 b.2.1 := ⟨TRel.get .here h, TRel.get (.there .here) h⟩
private theorem trel3 {A B : Ty → Type} {R : (t : Ty) → A t → B t → Prop} {t₀ t₁ t₂ : Ty}
    {a : Tup A [t₀, t₁, t₂]} {b : Tup B [t₀, t₁, t₂]} (h : TRel R a b) :
    R t₀ a.1 b.1 ∧ R t₁ a.2.1 b.2.1 ∧ R t₂ a.2.2.1 b.2.2.1 :=
  ⟨TRel.get .here h, TRel.get (.there .here) h, TRel.get (.there (.there .here)) h⟩
private theorem rel_ite {α₁ α₂ : Type} (R : α₁ → α₂ → Prop) (b : Bool)
    {t₁ e₁ : α₁} {t₂ e₂ : α₂} (ht : R t₁ t₂) (he : R e₁ e₂) :
    R (if b then t₁ else e₁) (if b then t₂ else e₂) := by cases b; exact he; exact ht
private theorem rel_dite {α₁ α₂ : Type} (R : α₁ → α₂ → Prop) (P : Prop) [Decidable P]
    {t₁ : P → α₁} {e₁ : ¬P → α₁} {t₂ : P → α₂} {e₂ : ¬P → α₂}
    (ht : ∀ h, R (t₁ h) (t₂ h)) (he : ∀ h, R (e₁ h) (e₂ h)) :
    R (if h : P then t₁ h else e₁ h) (if h : P then t₂ h else e₂ h) := by
  cases ‹Decidable P› with | isFalse h => exact he h | isTrue h => exact ht h

theorem ArgRel.imm?_eq {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} :
    ArgRel G' t a₁ a₂ → a₁.imm? = a₂.imm? := argRel_imm?_eq
theorem ArgRel.isZero_eq {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (h : ArgRel G' t a₁ a₂) :
    isZeroArg? a₁ = isZeroArg? a₂ := by dsimp only [isZeroArg?]; rw [h.imm?_eq]
theorem ArgRel.isOnes_eq {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (h : ArgRel G' t a₁ a₂) :
    isOnesArg? a₁ = isOnesArg? a₂ := by dsimp only [isOnesArg?]; rw [h.imm?_eq]
theorem ArgRel.isOne_eq {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} (h : ArgRel G' t a₁ a₂) :
    isOneArg? a₁ = isOneArg? a₂ := by dsimp only [isOneArg?]; rw [h.imm?_eq]
theorem ArgRel.fout (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t}
    (h : ArgRel G t a₁ a₂) : ArgRel G' t a₁.fout a₂.fout := by
  cases h with | var h => exact (hG _ h).1 | imm _ => exact .imm _
theorem ArgRel.fkey_eq (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t}
    (h : ArgRel G t a₁ a₂) : a₁.fkey = a₂.fkey := by
  cases h with | var h => exact (hG _ h).2.1 | imm _ => rfl
theorem ArgRel.fext_rel (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t}
    (h : ArgRel G t a₁ a₂) : ExtDefRel G' a₁.fext a₂.fext := by
  cases h with | var h => exact (hG _ h).2.2.1 | imm _ => exact ExtDefRel.none
theorem ArgRel.finv_rel (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t}
    (h : ArgRel G t a₁ a₂) : UnInvOptRel G' a₁.finv a₂.finv := by
  cases h with | var h => exact (hG _ h).2.2.2.1 | imm _ => trivial
theorem ArgRel.fidiom_rel (hG : FRelG G' G) {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t}
    (h : ArgRel G t a₁ a₂) : IdiomDefRel G' a₁.fidiom a₂.fidiom := by
  cases h with | var h => exact (hG _ h).2.2.2.2 | imm _ => exact IdiomDefRel.none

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
  generalize a₁.fext = ea₁ at hfeA ⊢; generalize a₂.fext = ea₂ at hfeA ⊢
  cases ea₁ <;> cases ea₂ <;> try exact False.elim hfeA
  · exact hbase
  · cases hfeA with
    | @mk ka m₁ hposa hlta _ _ _ hsa =>
      cases b₂.fout.imm? with
      | some c => dsimp only; cases ka <;> exact rel_ite _ _ (.mk hsa (.imm _)) hbase
      | none =>
        dsimp only
        generalize b₁.fext = eb₁ at hfeB ⊢; generalize b₂.fext = eb₂ at hfeB ⊢
        cases eb₁ <;> cases eb₂ <;> try exact False.elim hfeB
        · exact hbase
        · cases hfeB with
          | @mk kb m₂ hposb hltb _ _ _ hsb =>
            dsimp only; cases ka <;> cases kb <;> dsimp only
            · exact rel_dite _ _ (fun hm => by subst hm; exact .mk hsa hsb) (fun _ => hbase)
            · exact hbase
            · exact hbase
            · exact rel_dite _ _ (fun hm => by subst hm; exact .mk hsa hsb) (fun _ => hbase)

theorem narrowCmp_rel (hG : FRelG G' G) {n : Nat} (o : CmpOp)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    NarrowCmpRel G' (narrowCmp o n a₁ b₁) (narrowCmp o n a₂ b₂) := by
  dsimp only [narrowCmp]; rw [(ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq]
  cases a₂.fout.imm? <;> cases b₂.fout.imm? <;>
    first | exact narrowCmpCore_rel hG o ha hb | exact narrowCmpCore_rel hG o.swap hb ha

theorem TRel.fout (hG : FRelG G' G) {ts : List Ty} {as₁ : Tup (Arg (FVal V₁)) ts}
    {as₂ : Tup (Arg (FVal V₂)) ts} (h : TRel (ArgRel G) as₁ as₂) :
    TRel (ArgRel G') (tupMapArg (fun _ => Arg.fout) as₁) (tupMapArg (fun _ => Arg.fout) as₂) :=
  TRel.tupMapArg_rel (fun _ => Arg.fout) (fun _ => Arg.fout) (fun ha => ha.fout hG) h

theorem TRel.imm?_eq {ts : List Ty} {as₁ : Tup (Arg V₁) ts} {as₂ : Tup (Arg V₂) ts}
    (h : TRel (ArgRel G') as₁ as₂) : tupImms? as₁ = tupImms? as₂ :=
  TRel.tupImms?_eq (fun ha => ha.imm?_eq) h
private theorem simpAct_match_eval {sig rs : List Ty} {code : OpCode sig rs}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hG : FRelG G' G) (hargs : TRel (ArgRel G) args₁ args₂)
    {r₁ r₂ : Option (SimpAct sig rs)} (hr : r₁ = r₂) :
    (match (tupImms? (tupMapArg (fun _ => Arg.fout) args₁)).bind code.eval? with
      | some res => some (simpImms res) | none => r₁) =
    (match (tupImms? (tupMapArg (fun _ => Arg.fout) args₂)).bind code.eval? with
      | some res => some (simpImms res) | none => r₂) := by
  rw [TRel.imm?_eq (TRel.fout hG hargs), hr]

private theorem simpAct_none {sig rs : List Ty} {code : OpCode sig rs}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hG : FRelG G' G) (hargs : TRel (ArgRel G) args₁ args₂)
    (h₁ : ({ code := code, args := args₁ } : Op (FVal V₁) rs).simpAct =
      match (tupImms? (tupMapArg (fun _ => Arg.fout) args₁)).bind code.eval? with
      | some res => some (simpImms res) | none => none)
    (h₂ : ({ code := code, args := args₂ } : Op (FVal V₂) rs).simpAct =
      match (tupImms? (tupMapArg (fun _ => Arg.fout) args₂)).bind code.eval? with
      | some res => some (simpImms res) | none => none) :
    ({ code := code, args := args₁ } : Op (FVal V₁) rs).simpAct =
    ({ code := code, args := args₂ } : Op (FVal V₂) rs).simpAct := by
  rw [h₁, h₂, TRel.imm?_eq (TRel.fout hG hargs)]

theorem OpRel.simpAct_eq (hG : FRelG G' G) :
    ∀ {sig rs : List Ty} {code : OpCode sig rs}
      {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig},
      TRel (ArgRel G) args₁ args₂ →
      ({ code := code, args := args₁ } : Op (FVal V₁) rs).simpAct =
      ({ code := code, args := args₂ } : Op (FVal V₂) rs).simpAct := by
  intro sig rs code
  induction code with
  | add _ | shl _ | lshr _ | ashr _ | rotl _ | rotr _ =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    have ⟨ha, hb⟩ := trel2 hargs; dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [(ha.fout hG).isZero_eq, (hb.fout hG).isZero_eq]
  | sub _ =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    have ⟨ha, hb⟩ := trel2 hargs; dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [(hb.fout hG).isZero_eq, ha.fkey_eq hG, hb.fkey_eq hG]
  | xor _ =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    have ⟨ha, hb⟩ := trel2 hargs; dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [(ha.fout hG).isZero_eq, (hb.fout hG).isZero_eq, ha.fkey_eq hG, hb.fkey_eq hG]
  | mul _ =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    have ⟨ha, hb⟩ := trel2 hargs; have ha' := ha.fout hG; have hb' := hb.fout hG
    dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [ha'.isZero_eq, hb'.isZero_eq, ha'.isOne_eq, hb'.isOne_eq]
  | and _ | or _ =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    have ⟨ha, hb⟩ := trel2 hargs; have ha' := ha.fout hG; have hb' := hb.fout hG
    dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [ha'.isZero_eq, hb'.isZero_eq, ha'.isOnes_eq, hb'.isOnes_eq, ha.fkey_eq hG, hb.fkey_eq hG]
  | udiv _ | sdiv _ | urem _ | srem _ | udiv0 _ | sdiv0 _ =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨_, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, ⟨⟩⟩
    dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [((trel2 hargs).2.fout hG).imm?_eq]
  | umulw _ | smulw _ =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨_, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, ⟨⟩⟩
    have ⟨ha, hb⟩ := trel2 hargs; dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [(ha.fout hG).isZero_eq, (hb.fout hG).isZero_eq]
  | cmp o t _ h =>
    subst h; intro args₁ args₂ hargs
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    have ⟨ha, hb⟩ := trel2 hargs
    cases t with
    | bits n =>
      dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
      have hnc := narrowCmp_rel hG o ha hb
      generalize narrowCmp o n a₁ b₁ = nc₁ at hnc ⊢
      generalize narrowCmp o n a₂ b₂ = nc₂ at hnc ⊢
      cases hnc with | mk _ hr => dsimp only; rw [hr.imm?_eq]
    | float _ => exact simpAct_none hG hargs rfl rfl
    | bool | pair _ _ =>
      dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
      rw [ha.fkey_eq hG, hb.fkey_eq hG]
  | select t =>
    intro args₁ args₂ hargs
    rcases args₁ with ⟨_, _, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, _, ⟨⟩⟩
    have ⟨ha, hb, hc⟩ := trel3 hargs; dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [(ha.fout hG).imm?_eq, hb.fkey_eq hG, hc.fkey_eq hG]
    cases t with
    | bool => dsimp only; rw [(hb.fout hG).imm?_eq, (hc.fout hG).imm?_eq]
    | _ => rfl
  | blend _ _ _ =>
    intro args₁ args₂ hargs
    rcases args₁ with ⟨_, _, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, _, ⟨⟩⟩
    have ⟨ha, hb, hc⟩ := trel3 hargs; dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [(ha.fout hG).imm?_eq, hb.fkey_eq hG, hc.fkey_eq hG]
  | addc _ =>
    intro args₁ args₂ hargs
    rcases args₁ with ⟨_, _, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, _, ⟨⟩⟩
    have ⟨ha, hb, hc⟩ := trel3 hargs; dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [(hc.fout hG).imm?_eq, (ha.fout hG).isZero_eq, (hb.fout hG).isZero_eq]
  | subb _ =>
    intro args₁ args₂ hargs
    rcases args₁ with ⟨_, _, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, _, ⟨⟩⟩
    have ⟨ha, hb, hc⟩ := trel3 hargs; dsimp only [Op.simpAct]; refine simpAct_match_eval hG hargs ?_
    rw [(hc.fout hG).imm?_eq, (hb.fout hG).isZero_eq, ha.fkey_eq hG, hb.fkey_eq hG]
  | copy _ | zext _ _ | sext _ _ | trunc _ _ | bitcast _ _ _ =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨_, ⟨⟩⟩; rcases args₂ with ⟨_, ⟨⟩⟩
    dsimp only [Op.simpAct]; exact simpAct_match_eval hG hargs rfl
  | ternlog _ _ =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨_, _, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, _, ⟨⟩⟩
    dsimp only [Op.simpAct]; exact simpAct_match_eval hG hargs rfl
  | neg t =>
    intro args₁ args₂ hargs; rcases args₁ with ⟨_, ⟨⟩⟩; rcases args₂ with ⟨_, ⟨⟩⟩
    cases t with
    | bool => dsimp only [Op.simpAct]; exact simpAct_match_eval hG hargs rfl
    | _ => exact simpAct_none hG hargs rfl rfl
  | prefetch _ | declassify _ => intro _ _ _; rfl
  | _ => intro _ _ hargs; exact simpAct_none hG hargs rfl rfl
private theorem ArgRel.fpair_rel (hG : FRelG G' G) {t : Ty}
    {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t} (h : ArgRel G t a₁ a₂) :
    FValRel G' a₁.fpair a₂.fpair := by
  cases h with
  | var hmem => exact hG _ hmem
  | imm c => exact ⟨.imm c, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩
private theorem applySimpActRhs_fpair {sig : List Ty} (as₂ : Tup (Arg (FVal V₂)) sig) :
    {rs : List Ty} → (act : SimpAct sig rs) →
    applySimpActRhs fimm (fun i => (as₂.get i).fpair) act = act.apply as₂ := by
  intro rs; induction rs with
  | nil => intro _; rfl
  | cons _ _ ih =>
    intro act; rcases act with ⟨a, act⟩; cases a with
    | imm _ => exact congrArg (_, ·) (ih act)
    | arg _ => exact congrArg (_, ·) (ih act)

theorem FRelG.apply_simpAct (hG : FRelG G' G) :
    {sig rs : List Ty} → {as₁ : Tup (Arg (FVal V₁)) sig} → {as₂ : Tup (Arg (FVal V₂)) sig} →
    TRel (ArgRel G) as₁ as₂ → (act : SimpAct sig rs) →
    FRelG G' (Tup.zip (act.apply as₁) (act.apply as₂) ++ G) := by
  intro sig rs as₁ as₂ has act; rw [← applySimpActRhs_fpair as₂ act]
  exact CtxPred.apply_simpAct hG fimm (fun i => (as₂.get i).fpair)
    (fun c => ⟨.imm c, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩)
    (fun i => (TRel.get i has).fpair_rel hG) act

private theorem OpRel.rewrite_core {sig rs : List Ty} (code : OpCode sig rs) :
    ∀ {args₁ : Tup (Arg V₁) sig} {args₂ : Tup (Arg V₂) sig},
      TRel (ArgRel G') args₁ args₂ →
      OpRel G' ({ code := code, args := args₁ } : Op V₁ rs).rewrite
               ({ code := code, args := args₂ } : Op V₂ rs).rewrite := by
  induction code with
  | mul t =>
    intro args₁ args₂ hargs
    have ⟨ha, hb⟩ := trel2 hargs
    dsimp only [Op.rewrite]
    refine rel_ite _ _ (.mk (.mul t) (.cons ha (.cons hb .nil))) ?_
    rw [hb.imm?_eq]
    cases args₂.2.1.imm?.bind (leafPow2Shift? t) with
    | some s => exact .mk (.shl t) (.cons ha (.cons (.imm s) .nil))
    | none =>
      dsimp only; rw [ha.imm?_eq]
      cases args₂.1.imm?.bind (leafPow2Shift? t) with
      | some s => exact .mk (.shl t) (.cons hb (.cons (.imm s) .nil))
      | none => exact .mk (.mul t) (.cons ha (.cons hb .nil))
  | udiv n | urem n =>
    intro args₁ args₂ hargs
    have ⟨ha, hb⟩ := trel2 hargs
    dsimp only [Op.rewrite]; rw [hb.imm?_eq]
    cases args₂.2.1.imm?.bind (fun c => findPow2 n c n) with
    | some _ => exact .mk _ (.cons ha (.cons (.imm _) .nil))
    | none => exact .mk _ (.cons ha (.cons hb .nil))
  | _ =>
    intro _ _ hargs; exact .mk _ hargs

theorem OpRel.rewrite {rs : List Ty} {o₁ : Op V₁ rs} {o₂ : Op V₂ rs} (ho : OpRel G' o₁ o₂) :
    OpRel G' o₁.rewrite o₂.rewrite := by
  cases ho with | mk code hargs => exact OpRel.rewrite_core code hargs

private theorem extTarget_rel (hG : FRelG G' G) (k : ExtKind) {m n : Nat}
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    ExtDefRel G' (t := .bits n) (extTarget (n := n) k a₁) (extTarget (n := n) k a₂) := by
  have hfe := ha.fext_rel hG
  dsimp only [extTarget]
  refine rel_dite (ExtDefRel G' (t := .bits n)) (m < n) (fun hm => ?_) (fun _ => trivial)
  have hbase : ExtDefRel G' (t := .bits n)
      (if hpos : 0 < m then some ⟨k, m, hpos, hm, a₁.fout, a₁.fkey⟩ else none)
      (if hpos : 0 < m then some ⟨k, m, hpos, hm, a₂.fout, a₂.fkey⟩ else none) :=
    rel_dite (ExtDefRel G' (t := .bits n)) (0 < m)
      (fun hp => by rw [ha.fkey_eq hG]; exact .mk k hp hm (ha.fout hG)) (fun _ => trivial)
  generalize a₁.fext = e₁ at hfe ⊢; generalize a₂.fext = e₂ at hfe ⊢
  cases e₁ <;> cases e₂ <;> try exact False.elim hfe
  · exact hbase
  · cases hfe with | mk ek hpos hlt hs =>
    dsimp only
    exact rel_ite (ExtDefRel G' (t := .bits n)) (ek == k)
      (.mk k hpos (Nat.lt_trans hlt hm) hs) hbase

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
  dsimp only [truncTarget?]
  refine rel_dite (TruncTargetRel G') (n < m) (fun _ => ?_) (fun _ => .none)
  generalize a₁.fext = e₁ at hfe ⊢; generalize a₂.fext = e₂ at hfe ⊢
  cases e₁ <;> cases e₂ <;> try exact False.elim hfe
  · exact .none
  · cases hfe with | mk ek hpos _ hs =>
    dsimp only
    exact rel_dite (TruncTargetRel G') _
      (fun hle => .narrow _ hle hs) (fun hnle => .lift (.mk ek hpos (Nat.lt_of_not_ge hnle) hs))

/-! ### Small non-indexed idiom views for compact relational proofs -/

private inductive OptFValRel (G' : Ctx V₁ V₂) {t : Ty} :
    Option (FVal V₁ t) → Option (FVal V₂ t) → Prop
  | none : OptFValRel G' Option.none Option.none
  | some {fv₁ : FVal V₁ t} {fv₂ : FVal V₂ t} (h : FValRel G' fv₁ fv₂) :
      OptFValRel G' (Option.some fv₁) (Option.some fv₂)

private theorem carryCmpSideG_rel {n : Nat} {fa₁ : BitsIdiom V₁ n} {fa₂ : BitsIdiom V₂ n}
    (pred : FKey (.bits n) → FKey (.bits n) → Bool) :
    BitsIdiomRel G' fa₁ fa₂ →
      OptFValRel G'
        (match fa₁ with
          | .addcSum x y xk yk cout coutKey =>
            if pred xk yk then some ⟨cout, coutKey, .none, none, .carry1 n x y xk yk⟩ else none
          | _ => none)
        (match fa₂ with
          | .addcSum x y xk yk cout coutKey =>
            if pred xk yk then some ⟨cout, coutKey, .none, none, .carry1 n x y xk yk⟩ else none
          | _ => none) := by
  intro hai; revert pred; induction hai with
  | addcSum hx hy hc =>
    intro _; exact rel_ite (OptFValRel G') _
      (.some ⟨hc, rfl, ExtDefRel.none, trivial, .carry1 _ hx hy⟩) .none
  | _ => intro _; exact .none

private theorem simpProvCarryCmp_rel (hG : FRelG G' G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    OptFValRel G' (simpProvCarryCmp? o n a₁ b₁) (simpProvCarryCmp? o n a₂ b₂) := by
  have hai := ha.fidiom_rel hG; have hbi := hb.fidiom_rel hG
  cases o with
  | ult =>
    dsimp only [simpProvCarryCmp?]; rw [hb.fkey_eq hG]
    exact carryCmpSideG_rel (fun xk yk => b₂.fkey == xk || b₂.fkey == yk) hai
  | ugt =>
    dsimp only [simpProvCarryCmp?]; rw [ha.fkey_eq hG]
    exact carryCmpSideG_rel (fun xk yk => a₂.fkey == xk || a₂.fkey == yk) hbi
  | eq =>
    dsimp only [simpProvCarryCmp?]; rw [(ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq]
    exact rel_dite (OptFValRel G') (0 < n)
      (fun _ => rel_ite (OptFValRel G') _
        (carryCmpSideG_rel (fun xk yk => yk == .imm 1#n || xk == .imm 1#n) hai)
        (rel_ite (OptFValRel G') _
          (carryCmpSideG_rel (fun xk yk => yk == .imm 1#n || xk == .imm 1#n) hbi) .none))
      (fun _ => .none)
  | _ => exact .none

private inductive AsSelectConstRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (Arg V₁ .bool × FKey .bool × BitVec n × BitVec n) →
    Option (Arg V₂ .bool × FKey .bool × BitVec n × BitVec n) → Prop
  | none : AsSelectConstRel G' Option.none Option.none
  | some {c₁ c₂ ck k1 k2} (hc : ArgRel G' .bool c₁ c₂) :
      AsSelectConstRel G' (some (c₁, ck, k1, k2)) (some (c₂, ck, k1, k2))

private theorem asSelectConst_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) : AsSelectConstRel G' (asSelectConst? i₁) (asSelectConst? i₂) := by
  induction hi <;> first | exact .some ‹_› | exact .none

private theorem simpProvSelectCmpOne_rel (hG : FRelG G' G) (o : CmpOp) {n : Nat}
    {a₁ : Arg (FVal V₁) (.bits n)} {a₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (k3 : BitVec n) :
    OptFValRel G' (simpProvSelectCmpOne? o a₁ k3) (simpProvSelectCmpOne? o a₂ k3) := by
  dsimp only [simpProvSelectCmpOne?]; have hs := asSelectConst_rel (ha.fidiom_rel hG)
  generalize asSelectConst? a₁.fidiom = s₁ at hs ⊢; generalize asSelectConst? a₂.fidiom = s₂ at hs ⊢
  cases hs with
  | none => exact .none
  | some hc =>
    exact rel_ite (OptFValRel G') _ (.some ⟨.imm _, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩)
      (rel_ite (OptFValRel G') _ (.some ⟨hc, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩) .none)

private theorem simpProvSelectCmp_rel (hG : FRelG G' G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    OptFValRel G' (simpProvSelectCmp? o n a₁ b₁) (simpProvSelectCmp? o n a₂ b₂) := by
  dsimp only [simpProvSelectCmp?]; rw [(hb.fout hG).imm?_eq]
  cases b₂.fout.imm? with
  | some k3 => exact simpProvSelectCmpOne_rel hG o ha k3
  | none =>
    rw [(ha.fout hG).imm?_eq]
    cases a₂.fout.imm? with
    | some k3 => exact simpProvSelectCmpOne_rel hG o.swap hb k3
    | none => exact .none

private inductive SelectConstNegRel (G' : Ctx V₁ V₂) :
    Option (Arg V₁ .bool × FKey .bool) → Option (Arg V₂ .bool × FKey .bool) → Prop
  | none : SelectConstNegRel G' Option.none Option.none
  | some {c₁ c₂ ck} (hc : ArgRel G' .bool c₁ c₂) :
      SelectConstNegRel G' (some (c₁, ck)) (some (c₂, ck))

private theorem selectConstNegOne_rel (hG : FRelG G' G) (o : CmpOp) {n : Nat}
    {a₁ : Arg (FVal V₁) (.bits n)} {a₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (k3 : BitVec n) :
    SelectConstNegRel G' (selectConstNegOne? o a₁ k3) (selectConstNegOne? o a₂ k3) := by
  dsimp only [selectConstNegOne?]; have hs := asSelectConst_rel (ha.fidiom_rel hG)
  generalize asSelectConst? a₁.fidiom = s₁ at hs ⊢; generalize asSelectConst? a₂.fidiom = s₂ at hs ⊢
  cases hs with
  | none => exact .none
  | some hc => exact rel_ite (SelectConstNegRel G') _ (.some hc) .none

private theorem selectConstNeg_rel (hG : FRelG G' G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    SelectConstNegRel G' (selectConstNeg? o n a₁ b₁) (selectConstNeg? o n a₂ b₂) := by
  dsimp only [selectConstNeg?]; rw [(hb.fout hG).imm?_eq]
  cases b₂.fout.imm? with
  | some k3 => exact selectConstNegOne_rel hG o ha k3
  | none =>
    rw [(ha.fout hG).imm?_eq]
    cases a₂.fout.imm? with
    | some k3 => exact selectConstNegOne_rel hG o.swap hb k3
    | none => exact .none

private theorem selectBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {c₁ : Arg (FVal V₁) .bool} {c₂ : Arg (FVal V₂) .bool}
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (hc : ArgRel G .bool c₁ c₂) (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (selectBitsIdiom n c₁ a₁ b₁) (selectBitsIdiom n c₂ a₂ b₂) := by
  dsimp only [selectBitsIdiom]; rw [(ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq, hc.fkey_eq hG]
  have hsc : BitsIdiomRel G'
      (match a₂.fout.imm?, b₂.fout.imm? with
        | some k1, some k2 => .selectConst c₁.fout c₂.fkey k1 k2 | _, _ => .none)
      (match a₂.fout.imm?, b₂.fout.imm? with
        | some k1, some k2 => .selectConst c₂.fout c₂.fkey k1 k2 | _, _ => .none) := by
    cases a₂.fout.imm? <;> cases b₂.fout.imm?
    all_goals first | exact .selectConst (hc.fout hG) | exact .none
  exact rel_dite (BitsIdiomRel G') (0 < n)
    (fun hpos => rel_ite (BitsIdiomRel G') _ (.ofBoolVal hpos (hc.fout hG)) hsc) (fun _ => hsc)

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
      exact rel_ite (OptFValRel G') _ (.some ⟨ho', rfl, ExtDefRel.none, trivial, .none⟩) .none
    | _ => exact .none
  generalize b₁.fidiom = fb₁ at hbi ⊢; generalize b₂.fidiom = fb₂ at hbi ⊢
  cases hbi with
  | chainFlag2 ho =>
    exact rel_ite (OptFValRel G') _ (.some ⟨ho, rfl, ExtDefRel.none, trivial, .none⟩) hfall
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
  intro sig ts code
  induction code with
  | not _ =>
    intro args₁ args₂ hargs; have hfi := (trel1 hargs).finv_rel hG; dsimp only [Op.simpProv?]
    generalize args₁.1.finv = i₁ at hfi ⊢; generalize args₂.1.finv = i₂ at hfi ⊢
    cases i₁ <;> cases i₂ <;> try exact False.elim hfi
    · trivial
    · cases hfi with | mk kind hs =>
      dsimp only; cases (kind == .not_); · trivial
      · exact hG.cons ⟨hs, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩
  | bswap t =>
    intro args₁ args₂ hargs; have hfi := (trel1 hargs).finv_rel hG; dsimp only [Op.simpProv?]
    cases t.bswapOk; · trivial
    · generalize args₁.1.finv = i₁ at hfi ⊢; generalize args₂.1.finv = i₂ at hfi ⊢
      cases i₁ <;> cases i₂ <;> try exact False.elim hfi
      · trivial
      · cases hfi with | mk kind hs =>
        dsimp only; cases (kind == .bswap); · trivial
        · exact hG.cons ⟨hs, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩
  | rbit _ =>
    intro args₁ args₂ hargs; have hfi := (trel1 hargs).finv_rel hG; dsimp only [Op.simpProv?]
    generalize args₁.1.finv = i₁ at hfi ⊢; generalize args₂.1.finv = i₂ at hfi ⊢
    cases i₁ <;> cases i₂ <;> try exact False.elim hfi
    · trivial
    · cases hfi with | mk kind hs =>
      dsimp only; cases (kind == .rbit); · trivial
      · exact hG.cons ⟨hs, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩
  | trunc _ n =>
    intro args₁ args₂ hargs; have hfe := (trel1 hargs).fext_rel hG; dsimp only [Op.simpProv?]
    generalize args₁.1.fext = e₁ at hfe ⊢; generalize args₂.1.fext = e₂ at hfe ⊢
    cases e₁ <;> cases e₂ <;> try exact False.elim hfe
    · trivial
    · cases hfe with | @mk _ m' _ _ _ _ _ hs =>
      dsimp only; cases instDecidableEqNat m' n with
      | isFalse _ => trivial
      | isTrue hm => subst hm; exact hG.cons ⟨hs, rfl, ExtDefRel.none, trivial, IdiomDefRel.none⟩
  | cmp o t m h =>
    subst h; intro args₁ args₂ hargs
    cases t with
    | bits n =>
      have ⟨ha, hb⟩ := trel2 hargs
      dsimp only [Op.simpProv?]
      have hc := simpProvCarryCmp_rel hG o n ha hb
      generalize simpProvCarryCmp? o n args₁.1 args₁.2.1 = c₁ at hc ⊢
      generalize simpProvCarryCmp? o n args₂.1 args₂.2.1 = c₂ at hc ⊢
      cases hc with
      | some h => exact hG.cons h
      | none =>
        have hs := simpProvSelectCmp_rel hG o n ha hb
        generalize simpProvSelectCmp? o n args₁.1 args₁.2.1 = s₁ at hs ⊢
        generalize simpProvSelectCmp? o n args₂.1 args₂.2.1 = s₂ at hs ⊢
        cases hs with
        | none => trivial
        | some h => exact hG.cons h
    | _ => trivial
  | or t =>
    intro args₁ args₂ hargs
    cases t with
    | bool =>
      have ⟨ha, hb⟩ := trel2 hargs
      dsimp only [Op.simpProv?]
      have hc := simpProvBoolOr_rel hG ha hb
      generalize simpProvBoolOr? args₁.1 args₁.2.1 = c₁ at hc ⊢
      generalize simpProvBoolOr? args₂.1 args₂.2.1 = c₂ at hc ⊢
      cases hc with
      | none => trivial
      | some h => exact hG.cons h
    | _ => trivial
  | _ => intro _ _ _; trivial

private theorem foldRewrite_ext_rel (hG : FRelG G' G) (k : ExtKind) {m n : Nat}
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    OpRel G'
      (({ code := k.toOpCode m n, args := (a₁, ()) } : Op (FVal V₁) [.bits n]).foldRewrite)
      (({ code := k.toOpCode m n, args := (a₂, ()) } : Op (FVal V₂) [.bits n]).foldRewrite) := by
  have htg := extTarget_rel hG k (n := n) ha
  cases k <;> (
    dsimp only [ExtKind.toOpCode, Op.foldRewrite]
    generalize extTarget (n := n) _ a₁ = e₁ at htg ⊢
    generalize extTarget (n := n) _ a₂ = e₂ at htg ⊢
    cases e₁ <;> cases e₂ <;> try exact False.elim htg
    · exact .mk _ (.cons (ha.fout hG) .nil)
    · cases htg with | mk _ _ _ hs => exact .mk _ (.cons hs .nil))

theorem OpRel.foldRewrite_rel (hG : FRelG G' G) {sig rs : List Ty} {code : OpCode sig rs}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) :
    OpRel G'
      (({ code := code, args := args₁ } : Op (FVal V₁) rs).foldRewrite)
      (({ code := code, args := args₂ } : Op (FVal V₂) rs).foldRewrite) := by
  revert args₁ args₂ hargs
  induction code with
  | cmp o t m h =>
    subst h; intro args₁ args₂ hargs
    have ⟨ha, hb⟩ := trel2 hargs
    cases t with
    | bits n =>
      dsimp only [Op.foldRewrite]
      have hneg := selectConstNeg_rel hG o n ha hb
      generalize selectConstNeg? o n args₁.1 args₁.2.1 = neg₁ at hneg ⊢
      generalize selectConstNeg? o n args₂.1 args₂.2.1 = neg₂ at hneg ⊢
      cases hneg with
      | some hc => exact .mk _ (.cons hc .nil)
      | none =>
        have hnc := narrowCmp_rel hG o ha hb
        generalize narrowCmp o n args₁.1 args₁.2.1 = nc₁ at hnc ⊢
        generalize narrowCmp o n args₂.1 args₂.2.1 = nc₂ at hnc ⊢
        cases hnc with | mk hl hr => cases hr with
          | var hm => exact .mk _ (.cons hl (.cons (.var hm) .nil))
          | imm _ => exact .mk _ (.cons hl (.cons (.imm _) .nil))
    | _ =>
      have ha' := ha.fout hG; have hb' := hb.fout hG
      dsimp only [Op.foldRewrite]; rw [ha'.imm?_eq, hb'.imm?_eq]
      exact rel_ite (OpRel G') _
        (.mk _ (.cons hb' (.cons ha' .nil))) (.mk _ (.cons ha' (.cons hb' .nil)))
  | select t =>
    intro args₁ args₂ hargs
    cases t with
    | bool =>
      have ⟨hc, ha, hb⟩ := trel3 hargs
      have hc' := hc.fout hG; have ha' := ha.fout hG; have hb' := hb.fout hG
      dsimp only [Op.foldRewrite]; rw [ha'.imm?_eq, hb'.imm?_eq]
      exact rel_ite (OpRel G') _ (.mk _ (.cons hc' .nil))
        (rel_ite (OpRel G') _ (.mk _ (.cons hc' (.cons hb' .nil)))
          (rel_ite (OpRel G') _ (.mk _ (.cons hc' (.cons ha' .nil)))
            (.mk _ (.cons hc' (.cons ha' (.cons hb' .nil))))))
    | bits n =>
      have ⟨hc, ha, hb⟩ := trel3 hargs
      have hc' := hc.fout hG; have ha' := ha.fout hG; have hb' := hb.fout hG
      dsimp only [Op.foldRewrite]; rw [ha'.imm?_eq, hb'.imm?_eq]
      exact rel_ite (OpRel G') _ (.mk _ (.cons hc' .nil))
        (.mk _ (.cons hc' (.cons ha' (.cons hb' .nil))))
    | _ => delta Op.foldRewrite; exact OpRel.rewrite (.mk _ (TRel.fout hG hargs))
  | sext _ _ =>
    intro _ _ hargs; exact foldRewrite_ext_rel hG .sext (trel1 hargs)
  | zext _ _ =>
    intro _ _ hargs; exact foldRewrite_ext_rel hG .zext (trel1 hargs)
  | trunc m n =>
    intro args₁ args₂ hargs; have ha := trel1 hargs
    dsimp only [Op.foldRewrite]; have ht := truncTarget?_rel hG m n ha
    generalize truncTarget? m n args₁.1 = t₁ at ht ⊢
    generalize truncTarget? m n args₂.1 = t₂ at ht ⊢
    cases ht with
    | none => exact .mk _ (.cons (ha.fout hG) .nil)
    | narrow _ _ hs => exact .mk _ (.cons hs .nil)
    | lift hte => cases hte with | mk _ _ _ hs => exact .mk _ (.cons hs .nil)
  | _ => intro _ _ hargs; delta Op.foldRewrite; exact OpRel.rewrite (.mk _ (TRel.fout hG hargs))

private def asTrunc64G {V : Ty → Type} {n : Nat} : BitsIdiom V n → Option (Arg V i64 × FKey i64)
  | .trunc64 s sk => some (s, sk) | _ => none

private inductive AsTrunc64Rel (G' : Ctx V₁ V₂) :
    Option (Arg V₁ i64 × FKey i64) → Option (Arg V₂ i64 × FKey i64) → Prop
  | none : AsTrunc64Rel G' Option.none Option.none
  | some {s₁ s₂ sk} (hs : ArgRel G' i64 s₁ s₂) : AsTrunc64Rel G' (some (s₁, sk)) (some (s₂, sk))

private theorem asTrunc64G_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) : AsTrunc64Rel G' (asTrunc64G i₁) (asTrunc64G i₂) := by
  induction hi <;> first | exact .some ‹_› | exact .none

private theorem bitsIdiom32_cases {V : Ty → Type} {P : BitsIdiom V 32 → Prop}
    (none : P .none) (addPlain : ∀ a b ak bk, P (.addPlain a b ak bk))
    (subPlain : ∀ a b ak bk, P (.subPlain a b ak bk))
    (addcSum : ∀ a b ak bk c ck, P (.addcSum a b ak bk c ck))
    (subbDiff : ∀ a b ak bk c ck, P (.subbDiff a b ak bk c ck))
    (addcChain : ∀ s1 c1 c ck, P (.addcChain s1 c1 c ck))
    (ofBoolVal : ∀ hp c ck, P (.ofBoolVal hp c ck))
    (selectConst : ∀ c ck k1 k2, P (.selectConst c ck k1 k2))
    (addOfBool : ∀ hp a ak c ck, P (.addOfBool hp a ak c ck))
    (subOfBool : ∀ hp a ak c ck, P (.subOfBool hp a ak c ck))
    (trunc64 : ∀ s sk, P (.trunc64 s sk)) (i : BitsIdiom V 32) : P i := by
  cases i with
  | none => exact none | addPlain a b ak bk => exact addPlain a b ak bk
  | subPlain a b ak bk => exact subPlain a b ak bk
  | addcSum a b ak bk c ck => exact addcSum a b ak bk c ck
  | subbDiff a b ak bk c ck => exact subbDiff a b ak bk c ck
  | addcChain s1 c1 c ck => exact addcChain s1 c1 c ck
  | ofBoolVal hp c ck => exact ofBoolVal hp c ck
  | selectConst c ck k1 k2 => exact selectConst c ck k1 k2
  | addOfBool hp a ak c ck => exact addOfBool hp a ak c ck
  | subOfBool hp a ak c ck => exact subOfBool hp a ak c ck
  | trunc64 s sk => exact trunc64 s sk

private theorem bitsIdiom64_cases {V : Ty → Type} {P : BitsIdiom V 64 → Prop}
    (none : P .none) (addPlain : ∀ a b ak bk, P (.addPlain a b ak bk))
    (subPlain : ∀ a b ak bk, P (.subPlain a b ak bk))
    (addcSum : ∀ a b ak bk c ck, P (.addcSum a b ak bk c ck))
    (subbDiff : ∀ a b ak bk c ck, P (.subbDiff a b ak bk c ck))
    (addcChain : ∀ s1 c1 c ck, P (.addcChain s1 c1 c ck))
    (ofBoolVal : ∀ hp c ck, P (.ofBoolVal hp c ck))
    (selectConst : ∀ c ck k1 k2, P (.selectConst c ck k1 k2))
    (addOfBool : ∀ hp a ak c ck, P (.addOfBool hp a ak c ck))
    (subOfBool : ∀ hp a ak c ck, P (.subOfBool hp a ak c ck))
    (half32 : ∀ b s sk, P (.half32 b s sk))
    (mulSame32 : ∀ b a b' ak bk, P (.mulSame32 b a b' ak bk))
    (mulLoHi32 : ∀ a b ak bk, P (.mulLoHi32 a b ak bk))
    (p00Lo32 : ∀ a b ak bk, P (.p00Lo32 a b ak bk))
    (midPart : ∀ m0 m1 m2 a b ak bk, P (.midPart m0 m1 m2 a b ak bk))
    (midShl32 : ∀ a b ak bk, P (.midShl32 a b ak bk))
    (crossSum32 : ∀ a b ak bk, P (.crossSum32 a b ak bk))
    (crossShl32 : ∀ a b ak bk, P (.crossShl32 a b ak bk))
    (hiPart : ∀ h0 h1 h2 h3 a b ak bk, P (.hiPart h0 h1 h2 h3 a b ak bk))
    (i : BitsIdiom V 64) : P i := by
  cases i with
  | none => exact none | addPlain a b ak bk => exact addPlain a b ak bk
  | subPlain a b ak bk => exact subPlain a b ak bk
  | addcSum a b ak bk c ck => exact addcSum a b ak bk c ck
  | subbDiff a b ak bk c ck => exact subbDiff a b ak bk c ck
  | addcChain s1 c1 c ck => exact addcChain s1 c1 c ck
  | ofBoolVal hp c ck => exact ofBoolVal hp c ck
  | selectConst c ck k1 k2 => exact selectConst c ck k1 k2
  | addOfBool hp a ak c ck => exact addOfBool hp a ak c ck
  | subOfBool hp a ak c ck => exact subOfBool hp a ak c ck
  | half32 b s sk => exact half32 b s sk
  | mulSame32 b a b' ak bk => exact mulSame32 b a b' ak bk
  | mulLoHi32 a b ak bk => exact mulLoHi32 a b ak bk
  | p00Lo32 a b ak bk => exact p00Lo32 a b ak bk
  | midPart m0 m1 m2 a b ak bk => exact midPart m0 m1 m2 a b ak bk
  | midShl32 a b ak bk => exact midShl32 a b ak bk
  | crossSum32 a b ak bk => exact crossSum32 a b ak bk
  | crossShl32 a b ak bk => exact crossShl32 a b ak bk
  | hiPart h0 h1 h2 h3 a b ak bk => exact hiPart h0 h1 h2 h3 a b ak bk

private theorem zextIdiom_32_64_eq {V : Ty → Type} (a : Arg (FVal V) (.bits 32)) :
    zextIdiom 32 64 a =
      match asTrunc64G a.fidiom with | some (s, sk) => .half32 false s sk | none => .none := by
  delta zextIdiom zextIdiom.match_4; dsimp only
  induction a.fidiom using bitsIdiom32_cases <;> rfl

private theorem zextIdiom_rel (hG : FRelG G' G) (m n : Nat)
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) : BitsIdiomRel G' (zextIdiom m n a₁) (zextIdiom m n a₂) := by
  delta zextIdiom zextIdiom.match_4
  refine rel_dite (BitsIdiomRel G') (m = 32) (fun hm => ?_) (fun _ => .none); subst hm
  refine rel_dite (BitsIdiomRel G') (n = 64) (fun hn => ?_) (fun _ => .none); subst hn
  change BitsIdiomRel G' (zextIdiom 32 64 a₁) (zextIdiom 32 64 a₂)
  rw [zextIdiom_32_64_eq, zextIdiom_32_64_eq]; have ht := asTrunc64G_rel (ha.fidiom_rel hG)
  generalize asTrunc64G a₁.fidiom = t₁ at ht ⊢; generalize asTrunc64G a₂.fidiom = t₂ at ht ⊢
  cases ht with | some hs => exact .half32 false hs | none => exact .none

private theorem truncIdiom_rel (hG : FRelG G' G) (m n : Nat)
    {a₁ : Arg (FVal V₁) (.bits m)} {a₂ : Arg (FVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) : BitsIdiomRel G' (truncIdiom m n a₁) (truncIdiom m n a₂) := by
  delta truncIdiom truncIdiom.match_1
  refine rel_dite (BitsIdiomRel G') (m = 64) (fun hm => ?_) (fun _ => .none); subst hm
  refine rel_dite (BitsIdiomRel G') (n = 32) (fun hn => ?_) (fun _ => .none)
  subst hn; dsimp only; rw [ha.fkey_eq hG]; exact .trunc64 (ha.fout hG)

private def and64MaskG {V : Ty → Type} {n : Nat} (xo : Arg V i64) (xk : FKey i64) :
    BitsIdiom V n → BitsIdiom V 64
  | .mulSame32 false u w uk wk => .p00Lo32 u w uk wk
  | .mulLoHi32 u w uk wk =>
    if fkey64Le uk wk then .midPart false true false u w uk wk
    else .midPart false false true w u wk uk
  | _ => .half32 false xo xk

private theorem and64MaskIdiom_eq {V : Ty → Type} (x : Arg (FVal V) i64) :
    and64MaskIdiom x = and64MaskG x.fout x.fkey x.fidiom := by
  dsimp only [and64MaskIdiom]; induction x.fidiom using bitsIdiom64_cases with
  | mulSame32 b _ _ _ _ => cases b <;> rfl | _ => rfl

private theorem and64MaskG_rel {n : Nat} {xo₁ : Arg V₁ i64} {xo₂ : Arg V₂ i64}
    (hxo : ArgRel G' i64 xo₁ xo₂) (xk : FKey i64)
    {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n} (hi : BitsIdiomRel G' i₁ i₂) :
    BitsIdiomRel G' (and64MaskG xo₁ xk i₁) (and64MaskG xo₂ xk i₂) := by
  induction hi with
  | mulSame32 isHi hu hw => cases isHi; exact .p00Lo32 hu hw; exact .half32 false hxo
  | mulLoHi32 hu hw =>
    exact rel_ite (BitsIdiomRel G') _
      (.midPart false true false hu hw) (.midPart false false true hw hu)
  | _ => exact .half32 false hxo

private theorem and64MaskIdiom_rel (hG : FRelG G' G)
    {x₁ : Arg (FVal V₁) i64} {x₂ : Arg (FVal V₂) i64} (hx : ArgRel G i64 x₁ x₂) :
    BitsIdiomRel G' (and64MaskIdiom x₁) (and64MaskIdiom x₂) := by
  rw [and64MaskIdiom_eq, and64MaskIdiom_eq, hx.fkey_eq hG]
  exact and64MaskG_rel (hx.fout hG) x₂.fkey (hx.fidiom_rel hG)

private theorem and64Idiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomRel G' (and64Idiom a₁ b₁) (and64Idiom a₂ b₂) := by
  dsimp only [and64Idiom]; rw [(ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq]
  exact rel_ite (BitsIdiomRel G') _ (and64MaskIdiom_rel hG ha)
    (rel_ite (BitsIdiomRel G') _ (and64MaskIdiom_rel hG hb) .none)

private def lshr64CoreG {V : Ty → Type} {n : Nat} (ao : Arg V i64) (ak : FKey i64) :
    BitsIdiom V n → BitsIdiom V 64
  | .mulSame32 false u w uk wk => .midPart true false false u w uk wk
  | .mulLoHi32 u w uk wk =>
    if fkey64Le uk wk then .hiPart false true false false u w uk wk
    else .hiPart false false true false w u wk uk
  | .midPart true true true u w uk wk => .hiPart false false false true u w uk wk
  | _ => .half32 true ao ak

private theorem lshr64Idiom_eq {V : Ty → Type} (a b : Arg (FVal V) i64) :
    lshr64Idiom a b =
      if b.fout.imm? == some 32#64 then lshr64CoreG a.fout a.fkey a.fidiom else .none := by
  dsimp only [lshr64Idiom]; cases (b.fout.imm? == some 32#64); · rfl
  · induction a.fidiom using bitsIdiom64_cases with
    | mulSame32 b0 _ _ _ _ => cases b0 <;> rfl
    | midPart m0 m1 m2 _ _ _ _ => cases m0 <;> cases m1 <;> cases m2 <;> rfl | _ => rfl

private theorem lshr64CoreG_rel {n : Nat} {ao₁ : Arg V₁ i64} {ao₂ : Arg V₂ i64}
    (hao : ArgRel G' i64 ao₁ ao₂) (ak : FKey i64)
    {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n} (hi : BitsIdiomRel G' i₁ i₂) :
    BitsIdiomRel G' (lshr64CoreG ao₁ ak i₁) (lshr64CoreG ao₂ ak i₂) := by
  induction hi with
  | mulSame32 isHi hu hw =>
    cases isHi; exact .midPart true false false hu hw; exact .half32 true hao
  | mulLoHi32 hu hw =>
    exact rel_ite (BitsIdiomRel G') _
      (.hiPart false true false false hu hw) (.hiPart false false true false hw hu)
  | midPart m0 m1 m2 hu hw =>
    cases m0 <;> cases m1 <;> cases m2
    all_goals first | exact .hiPart false false false true hu hw | exact .half32 true hao
  | _ => exact .half32 true hao

private theorem lshr64Idiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomRel G' (lshr64Idiom a₁ b₁) (lshr64Idiom a₂ b₂) := by
  rw [lshr64Idiom_eq, lshr64Idiom_eq, (hb.fout hG).imm?_eq, ha.fkey_eq hG]
  exact rel_ite (BitsIdiomRel G') _
    (lshr64CoreG_rel (ha.fout hG) a₂.fkey (ha.fidiom_rel hG)) .none

private def shl32CoreG {V : Ty → Type} {n : Nat} : BitsIdiom V n → BitsIdiom V 64
  | .midPart true true true u w uk wk => .midShl32 u w uk wk
  | .crossSum32 u w uk wk | .midPart false true true u w uk wk => .crossShl32 u w uk wk
  | _ => .none

private theorem shl32CoreIdiom_eq {V : Ty → Type} (a : Arg (FVal V) i64) :
    shl32CoreIdiom a = shl32CoreG a.fidiom := by
  dsimp only [shl32CoreIdiom]; induction a.fidiom using bitsIdiom64_cases with
  | midPart m0 m1 m2 _ _ _ _ => cases m0 <;> cases m1 <;> cases m2 <;> rfl | _ => rfl

private theorem shl32CoreG_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) : BitsIdiomRel G' (shl32CoreG i₁) (shl32CoreG i₂) := by
  induction hi with
  | midPart m0 m1 m2 hu hw =>
    cases m0 <;> cases m1 <;> cases m2
    all_goals first | exact .midShl32 hu hw | exact .crossShl32 hu hw | exact .none
  | crossSum32 hu hw => exact .crossShl32 hu hw
  | _ => exact .none

private theorem shl32CoreIdiom_rel (hG : FRelG G' G)
    {a₁ : Arg (FVal V₁) i64} {a₂ : Arg (FVal V₂) i64} (ha : ArgRel G i64 a₁ a₂) :
    BitsIdiomRel G' (shl32CoreIdiom a₁) (shl32CoreIdiom a₂) := by
  rw [shl32CoreIdiom_eq, shl32CoreIdiom_eq]; exact shl32CoreG_rel (ha.fidiom_rel hG)

private theorem shl64Idiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomRel G' (shl64Idiom a₁ b₁) (shl64Idiom a₂ b₂) := by
  dsimp only [shl64Idiom]; rw [(hb.fout hG).imm?_eq]
  exact rel_ite (BitsIdiomRel G') _ (shl32CoreIdiom_rel hG ha) .none

private inductive Half32View (V : Ty → Type) : Type
  | none
  | some (isHi : Bool) (u : Arg V i64) (uk : FKey i64)

private def toHalf32View {V : Ty → Type} {n : Nat} : BitsIdiom V n → Half32View V
  | .half32 isHi u uk => .some isHi u uk | _ => .none

private inductive Half32ViewRel (G' : Ctx V₁ V₂) : Half32View V₁ → Half32View V₂ → Prop
  | none : Half32ViewRel G' .none .none
  | some (isHi : Bool) {u₁ u₂ uk} (hu : ArgRel G' i64 u₁ u₂) :
      Half32ViewRel G' (.some isHi u₁ uk) (.some isHi u₂ uk)

private theorem toHalf32View_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) : Half32ViewRel G' (toHalf32View i₁) (toHalf32View i₂) := by
  induction hi <;> first | exact .some _ ‹_› | exact .none

private def mul64PairView {V : Ty → Type} : Half32View V → Half32View V → BitsIdiom V 64
  | .some false u uk, .some false w wk =>
    let (u', w', uk', wk') := canonPair64 u w uk wk; .mulSame32 false u' w' uk' wk'
  | .some true u uk, .some true w wk =>
    let (u', w', uk', wk') := canonPair64 u w uk wk; .mulSame32 true u' w' uk' wk'
  | .some false u uk, .some true w wk | .some true w wk, .some false u uk =>
    .mulLoHi32 u w uk wk
  | _, _ => .none

private theorem mul64Idiom_eq {V : Ty → Type} (a b : Arg (FVal V) i64) :
    mul64Idiom a b =
      if b.fout.imm? == some 0x100000000#64 then shl32CoreIdiom a
      else if a.fout.imm? == some 0x100000000#64 then shl32CoreIdiom b
      else mul64PairView (toHalf32View a.fidiom) (toHalf32View b.fidiom) := by
  dsimp only [mul64Idiom]; cases (b.fout.imm? == some 0x100000000#64)
  · cases (a.fout.imm? == some 0x100000000#64)
    · induction a.fidiom using bitsIdiom64_cases with
      | half32 hA _ _ =>
        cases hA <;> (induction b.fidiom using bitsIdiom64_cases with
          | half32 hB _ _ => cases hB <;> rfl | _ => rfl)
      | _ => rfl
    · rfl
  · rfl

private theorem mul64PairView_rel {va₁ vb₁ : Half32View V₁} {va₂ vb₂ : Half32View V₂}
    (ha : Half32ViewRel G' va₁ va₂) (hb : Half32ViewRel G' vb₁ vb₂) :
    BitsIdiomRel G' (mul64PairView va₁ vb₁) (mul64PairView va₂ vb₂) := by
  cases ha with
  | none => exact .none
  | some isHiA hu =>
    cases hb with
    | none => cases isHiA <;> exact .none
    | some isHiB hw =>
      cases isHiA <;> cases isHiB <;> dsimp only [mul64PairView, canonPair64]
      · cases fkey64Le _ _; exact .mulSame32 false hw hu; exact .mulSame32 false hu hw
      · exact .mulLoHi32 hu hw
      · exact .mulLoHi32 hw hu
      · cases fkey64Le _ _; exact .mulSame32 true hw hu; exact .mulSame32 true hu hw

private theorem mul64Idiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomRel G' (mul64Idiom a₁ b₁) (mul64Idiom a₂ b₂) := by
  rw [mul64Idiom_eq, mul64Idiom_eq, (ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq]
  exact rel_ite (BitsIdiomRel G') _ (shl32CoreIdiom_rel hG ha)
    (rel_ite (BitsIdiomRel G') _ (shl32CoreIdiom_rel hG hb)
      (mul64PairView_rel (toHalf32View_rel (ha.fidiom_rel hG))
        (toHalf32View_rel (hb.fidiom_rel hG))))

private inductive AsHiPartRel (G' : Ctx V₁ V₂) :
    Option (Bool × Bool × Bool × Bool × Arg V₁ i64 × Arg V₁ i64 × FKey i64 × FKey i64) →
    Option (Bool × Bool × Bool × Bool × Arg V₂ i64 × Arg V₂ i64 × FKey i64 × FKey i64) → Prop
  | none : AsHiPartRel G' Option.none Option.none
  | some (h0 h1 h2 h3 : Bool) {u₁ w₁ u₂ w₂ uk wk} (hu : ArgRel G' i64 u₁ u₂)
      (hw : ArgRel G' i64 w₁ w₂) : AsHiPartRel G' (some (h0, h1, h2, h3, u₁, w₁, uk, wk))
        (some (h0, h1, h2, h3, u₂, w₂, uk, wk))

private def asHiPartG {V : Ty → Type} {n : Nat} : BitsIdiom V n →
    Option (Bool × Bool × Bool × Bool × Arg V i64 × Arg V i64 × FKey i64 × FKey i64)
  | .mulSame32 true a b ak bk => some (true, false, false, false, a, b, ak, bk)
  | .hiPart h0 h1 h2 h3 a b ak bk => some (h0, h1, h2, h3, a, b, ak, bk)
  | _ => none

private theorem asHiPart_eq {V : Ty → Type} (i : BitsIdiom V 64) : asHiPart? i = asHiPartG i := by
  induction i using bitsIdiom64_cases with | mulSame32 b _ _ _ _ => cases b <;> rfl | _ => rfl

private theorem asHiPartG_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) : AsHiPartRel G' (asHiPartG i₁) (asHiPartG i₂) := by
  induction hi with
  | mulSame32 isHi hu hw => cases isHi; exact .none; exact .some true false false false hu hw
  | hiPart h0 h1 h2 h3 hu hw => exact .some h0 h1 h2 h3 hu hw
  | _ => exact .none

private theorem asHiPart_rel {i₁ : BitsIdiom V₁ 64} {i₂ : BitsIdiom V₂ 64}
    (hi : BitsIdiomRel G' i₁ i₂) : AsHiPartRel G' (asHiPart? i₁) (asHiPart? i₂) := by
  rw [asHiPart_eq, asHiPart_eq]; exact asHiPartG_rel hi

private inductive OptBitsIdiomRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (BitsIdiom V₁ n) → Option (BitsIdiom V₂ n) → Prop
  | none : OptBitsIdiomRel G' Option.none Option.none
  | some {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n} (hi : BitsIdiomRel G' i₁ i₂) :
      OptBitsIdiomRel G' (Option.some i₁) (Option.some i₂)

private inductive Add64MulView (V : Ty → Type) : Type
  | other
  | mulLoHi32 (u w : Arg V i64) (uk wk : FKey i64)
  | midPart (m0 m1 m2 : Bool) (u w : Arg V i64) (uk wk : FKey i64)

private def toAdd64MulView {V : Ty → Type} {n : Nat} : BitsIdiom V n → Add64MulView V
  | .mulLoHi32 u w uk wk => .mulLoHi32 u w uk wk
  | .midPart m0 m1 m2 u w uk wk => .midPart m0 m1 m2 u w uk wk
  | _ => .other

private inductive Add64MulViewRel (G' : Ctx V₁ V₂) : Add64MulView V₁ → Add64MulView V₂ → Prop
  | other : Add64MulViewRel G' .other .other
  | mulLoHi32 {u₁ w₁ u₂ w₂ uk wk} (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      Add64MulViewRel G' (.mulLoHi32 u₁ w₁ uk wk) (.mulLoHi32 u₂ w₂ uk wk)
  | midPart (m0 m1 m2 : Bool) {u₁ w₁ u₂ w₂ uk wk}
      (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      Add64MulViewRel G' (.midPart m0 m1 m2 u₁ w₁ uk wk) (.midPart m0 m1 m2 u₂ w₂ uk wk)

private theorem toAdd64MulView_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) : Add64MulViewRel G' (toAdd64MulView i₁) (toAdd64MulView i₂) := by
  induction hi with
  | mulLoHi32 hu hw => exact .mulLoHi32 hu hw
  | midPart m0 m1 m2 hu hw => exact .midPart m0 m1 m2 hu hw
  | _ => exact .other

private def add64MulInnerView {V : Ty → Type} :
    Add64MulView V → Add64MulView V → Option (BitsIdiom V 64)
  | .midPart m0 m1 m2 u w uk wk, .midPart n0 n1 n2 _ _ uk' wk' =>
    if uk == uk' && wk == wk' && !(m0 && n0) then
      match combineCrossBits? (uk == wk) m1 m2 n1 n2 with
      | some (r1, r2) => some (.midPart (m0 || n0) r1 r2 u w uk wk)
      | none => none
    else none
  | .mulLoHi32 u w uk wk, .mulLoHi32 _ _ wk' uk' =>
    if uk == uk' && wk == wk' then
      let (ao, bo, ako, bko) := canonPair64 u w uk wk
      some (.crossSum32 ao bo ako bko)
    else none
  | _, _ => none

private theorem add64MulIdiom_eq {V : Ty → Type} (a b : Arg (FVal V) i64) :
    add64MulIdiom? a b =
      match asHiPart? a.fidiom, asHiPart? b.fidiom with
      | some (h0, h1, h2, h3, u, w, uk, wk), some (k0, k1, k2, k3, _, _, uk', wk') =>
        if uk == uk' && wk == wk' && !(h0 && k0) && !(h3 && k3) then
          match combineCrossBits? (uk == wk) h1 h2 k1 k2 with
          | some (r1, r2) => some (.hiPart (h0 || k0) r1 r2 (h3 || k3) u w uk wk)
          | none => none
        else none
      | _, _ => add64MulInnerView (toAdd64MulView a.fidiom) (toAdd64MulView b.fidiom) := by
  dsimp only [add64MulIdiom?]
  generalize a.fidiom = fa, b.fidiom = fb; clear a b
  have hinner :
      (match fa, fb with
        | .midPart m0 m1 m2 u w uk wk, .midPart n0 n1 n2 _ _ uk' wk' =>
          if uk == uk' && wk == wk' && !(m0 && n0) then
            match combineCrossBits? (uk == wk) m1 m2 n1 n2 with
            | some (r1, r2) => some (.midPart (m0 || n0) r1 r2 u w uk wk)
            | none => none
          else none
        | .mulLoHi32 u w uk wk, .mulLoHi32 _ _ wk' uk' =>
          if uk == uk' && wk == wk' then
            let (ao, bo, ako, bko) := canonPair64 u w uk wk
            some (.crossSum32 ao bo ako bko)
          else none
        | _, _ => none) =
      add64MulInnerView (toAdd64MulView fa) (toAdd64MulView fb) := by
    induction fa using bitsIdiom64_cases with
    | midPart _ _ _ _ _ _ _ | mulLoHi32 _ _ _ _ => induction fb using bitsIdiom64_cases <;> rfl
    | _ => rfl
  cases asHiPart? fa <;> cases asHiPart? fb <;> first | exact hinner | rfl

private theorem add64MulInnerView_rel {va₁ vb₁ : Add64MulView V₁} {va₂ vb₂ : Add64MulView V₂}
    (ha : Add64MulViewRel G' va₁ va₂) (hb : Add64MulViewRel G' vb₁ vb₂) :
    OptBitsIdiomRel G' (add64MulInnerView va₁ vb₁) (add64MulInnerView va₂ vb₂) := by
  cases ha with
  | other => exact .none
  | midPart m0 m1 m2 hu hw =>
    cases hb with
    | midPart n0 n1 n2 _ _ =>
      dsimp only [add64MulInnerView]
      refine rel_ite (OptBitsIdiomRel G') _ ?_ .none
      cases combineCrossBits? _ m1 m2 n1 n2 with
      | some rr => exact .some (.midPart _ rr.1 rr.2 hu hw)
      | none => exact .none
    | _ => exact .none
  | mulLoHi32 hu hw =>
    cases hb with
    | mulLoHi32 _ _ =>
      dsimp only [add64MulInnerView, canonPair64]
      refine rel_ite (OptBitsIdiomRel G') _ ?_ .none
      cases fkey64Le _ _; exact .some (.crossSum32 hw hu); exact .some (.crossSum32 hu hw)
    | _ => exact .none

private theorem add64MulIdiom_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    OptBitsIdiomRel G' (add64MulIdiom? a₁ b₁) (add64MulIdiom? a₂ b₂) := by
  rw [add64MulIdiom_eq, add64MulIdiom_eq]
  have hai := ha.fidiom_rel hG; have hbi := hb.fidiom_rel hG
  have hinner := add64MulInnerView_rel (toAdd64MulView_rel hai) (toAdd64MulView_rel hbi)
  have hpa := asHiPart_rel hai; have hpb := asHiPart_rel hbi
  generalize asHiPart? a₁.fidiom = pa₁ at hpa ⊢; generalize asHiPart? a₂.fidiom = pa₂ at hpa ⊢
  generalize asHiPart? b₁.fidiom = pb₁ at hpb ⊢; generalize asHiPart? b₂.fidiom = pb₂ at hpb ⊢
  cases hpa with
  | none => exact hinner
  | some h0 h1 h2 h3 hu hw =>
    cases hpb with
    | none => exact hinner
    | some k0 k1 k2 k3 _ _ =>
      dsimp only
      refine rel_ite (OptBitsIdiomRel G') _ ?_ .none
      cases combineCrossBits? _ h1 h2 k1 k2 with
      | some rr => exact .some (.hiPart _ rr.1 rr.2 _ hu hw)
      | none => exact .none

private theorem addOfBoolA_rel {n : Nat} {fa₁ : BitsIdiom V₁ n} {fa₂ : BitsIdiom V₂ n}
    {ao₁ bo₁ : Arg V₁ (.bits n)} {ao₂ bo₂ : Arg V₂ (.bits n)} (ak bk : FKey (.bits n)) :
    BitsIdiomRel G' fa₁ fa₂ → ArgRel G' (.bits n) ao₁ ao₂ → ArgRel G' (.bits n) bo₁ bo₂ →
      BitsIdiomRel G'
        (match fa₁ with
          | .ofBoolVal hpos cin cink => .addOfBool hpos bo₁ bk cin cink
          | _ => .addPlain ao₁ bo₁ ak bk)
        (match fa₂ with
          | .ofBoolVal hpos cin cink => .addOfBool hpos bo₂ bk cin cink
          | _ => .addPlain ao₂ bo₂ ak bk) := by
  intro hai; revert ao₁ bo₁ ao₂ bo₂ ak bk; induction hai with
  | ofBoolVal hpos hc => intro _ _ _ _ _ _ _ hbo; exact .addOfBool hpos hbo hc
  | _ => intro _ _ _ _ _ _ hao hbo; exact .addPlain hao hbo

private theorem addCarryBaseG_rel {n : Nat} {fb₁ fa₁ : BitsIdiom V₁ n} {fb₂ fa₂ : BitsIdiom V₂ n}
    {ao₁ bo₁ : Arg V₁ (.bits n)} {ao₂ bo₂ : Arg V₂ (.bits n)} (ak bk : FKey (.bits n)) :
    BitsIdiomRel G' fb₁ fb₂ → BitsIdiomRel G' fa₁ fa₂ →
      ArgRel G' (.bits n) ao₁ ao₂ → ArgRel G' (.bits n) bo₁ bo₂ →
      BitsIdiomRel G'
        (match fb₁ with
          | .ofBoolVal hpos cin cink => .addOfBool hpos ao₁ ak cin cink
          | _ => match fa₁ with
            | .ofBoolVal hpos cin cink => .addOfBool hpos bo₁ bk cin cink
            | _ => .addPlain ao₁ bo₁ ak bk)
        (match fb₂ with
          | .ofBoolVal hpos cin cink => .addOfBool hpos ao₂ ak cin cink
          | _ => match fa₂ with
            | .ofBoolVal hpos cin cink => .addOfBool hpos bo₂ bk cin cink
            | _ => .addPlain ao₂ bo₂ ak bk) := by
  intro hbi; revert fa₁ fa₂ ao₁ bo₁ ao₂ bo₂ ak bk; induction hbi with
  | ofBoolVal hpos hc => intro _ _ _ _ _ _ _ _ _ hao _; exact .addOfBool hpos hao hc
  | _ => intro _ _ _ _ _ _ ak bk hai hao hbo; exact addOfBoolA_rel ak bk hai hao hbo

private theorem addCarryBaseIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (addCarryBaseIdiom n a₁ b₁) (addCarryBaseIdiom n a₂ b₂) := by
  dsimp only [addCarryBaseIdiom]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
  exact addCarryBaseG_rel a₂.fkey b₂.fkey (hb.fidiom_rel hG) (ha.fidiom_rel hG)
    (ha.fout hG) (hb.fout hG)

private theorem andBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (andBitsIdiom n a₁ b₁) (andBitsIdiom n a₂ b₂) := by
  delta andBitsIdiom andBitsIdiom.match_1
  exact rel_dite _ (n = 64) (fun h => by subst h; exact and64Idiom_rel hG ha hb) (fun _ => .none)

private theorem lshrBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (lshrBitsIdiom n a₁ b₁) (lshrBitsIdiom n a₂ b₂) := by
  delta lshrBitsIdiom andBitsIdiom.match_1
  exact rel_dite _ (n = 64) (fun h => by subst h; exact lshr64Idiom_rel hG ha hb) (fun _ => .none)

private theorem shlBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (shlBitsIdiom n a₁ b₁) (shlBitsIdiom n a₂ b₂) := by
  delta shlBitsIdiom andBitsIdiom.match_1
  exact rel_dite _ (n = 64) (fun h => by subst h; exact shl64Idiom_rel hG ha hb) (fun _ => .none)

private theorem mulBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (mulBitsIdiom n a₁ b₁) (mulBitsIdiom n a₂ b₂) := by
  delta mulBitsIdiom andBitsIdiom.match_1
  exact rel_dite _ (n = 64) (fun h => by subst h; exact mul64Idiom_rel hG ha hb) (fun _ => .none)

private theorem addBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (addBitsIdiom n a₁ b₁) (addBitsIdiom n a₂ b₂) := by
  delta addBitsIdiom andBitsIdiom.match_1
  refine rel_dite (BitsIdiomRel G') (n = 64) (fun hn => ?_)
    (fun _ => addCarryBaseIdiom_rel hG n ha hb)
  subst hn; dsimp only; have hm := add64MulIdiom_rel hG ha hb
  generalize add64MulIdiom? a₁ b₁ = m₁ at hm ⊢; generalize add64MulIdiom? a₂ b₂ = m₂ at hm ⊢
  cases hm with | some hi => exact hi | none => exact addCarryBaseIdiom_rel hG 64 ha hb

private theorem subBitsG_rel {n : Nat} {fb₁ : BitsIdiom V₁ n} {fb₂ : BitsIdiom V₂ n}
    {ao₁ bo₁ : Arg V₁ (.bits n)} {ao₂ bo₂ : Arg V₂ (.bits n)} (ak bk : FKey (.bits n)) :
    BitsIdiomRel G' fb₁ fb₂ → ArgRel G' (.bits n) ao₁ ao₂ → ArgRel G' (.bits n) bo₁ bo₂ →
      BitsIdiomRel G'
        (match fb₁ with
          | .ofBoolVal hpos bin bink => .subOfBool hpos ao₁ ak bin bink
          | _ => .subPlain ao₁ bo₁ ak bk)
        (match fb₂ with
          | .ofBoolVal hpos bin bink => .subOfBool hpos ao₂ ak bin bink
          | _ => .subPlain ao₂ bo₂ ak bk) := by
  intro hbi; revert ao₁ bo₁ ao₂ bo₂ ak bk; induction hbi with
  | ofBoolVal hpos hc => intro _ _ _ _ _ _ hao _; exact .subOfBool hpos hao hc
  | _ => intro _ _ _ _ _ _ hao hbo; exact .subPlain hao hbo

private theorem subBitsIdiom_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomRel G' (subBitsIdiom n a₁ b₁) (subBitsIdiom n a₂ b₂) := by
  dsimp only [subBitsIdiom]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
  exact subBitsG_rel a₂.fkey b₂.fkey (hb.fidiom_rel hG) (ha.fout hG) (hb.fout hG)

private inductive AsSubPairRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (Arg V₁ (.bits n) × Arg V₁ (.bits n) × FKey (.bits n) × FKey (.bits n)) →
    Option (Arg V₂ (.bits n) × Arg V₂ (.bits n) × FKey (.bits n) × FKey (.bits n)) → Prop
  | none : AsSubPairRel G' Option.none Option.none
  | some {x₁ y₁ x₂ y₂ xk yk} (hx : ArgRel G' (.bits n) x₁ x₂) (hy : ArgRel G' (.bits n) y₁ y₂) :
      AsSubPairRel G' (some (x₁, y₁, xk, yk)) (some (x₂, y₂, xk, yk))

private theorem cmpUltOfBoolB_rel {n : Nat} {fb₁ : BitsIdiom V₁ n} {fb₂ : BitsIdiom V₂ n}
    {x₁ y₁ ao₁ bo₁ : Arg V₁ (.bits n)} {x₂ y₂ ao₂ bo₂ : Arg V₂ (.bits n)}
    (xk yk ak bk : FKey (.bits n)) :
    BitsIdiomRel G' fb₁ fb₂ →
      ArgRel G' (.bits n) x₁ x₂ → ArgRel G' (.bits n) y₁ y₂ →
      ArgRel G' (.bits n) ao₁ ao₂ → ArgRel G' (.bits n) bo₁ bo₂ →
      BoolIdiomRel G'
        (match some (x₁, y₁, xk, yk), fb₁ with
          | some (x, y, xk, yk), .ofBoolVal _ bin bink => .borrow2 n x y xk yk bin bink
          | _, _ => .borrow1 n ao₁ bo₁ ak bk)
        (match some (x₂, y₂, xk, yk), fb₂ with
          | some (x, y, xk, yk), .ofBoolVal _ bin bink => .borrow2 n x y xk yk bin bink
          | _, _ => .borrow1 n ao₂ bo₂ ak bk) := by
  intro hbi; revert x₁ y₁ ao₁ bo₁ x₂ y₂ ao₂ bo₂ xk yk ak bk; induction hbi with
  | ofBoolVal _ hbin => intro _ _ _ _ _ _ _ _ _ _ _ _ hx hy _ _; exact .borrow2 _ hx hy hbin
  | _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hao hbo; exact .borrow1 _ hao hbo

private theorem cmpUltG_rel {n : Nat} {fa₁ fb₁ : BitsIdiom V₁ n} {fa₂ fb₂ : BitsIdiom V₂ n}
    {ao₁ bo₁ : Arg V₁ (.bits n)} {ao₂ bo₂ : Arg V₂ (.bits n)} (ak bk : FKey (.bits n)) :
    BitsIdiomRel G' fa₁ fa₂ → BitsIdiomRel G' fb₁ fb₂ →
      ArgRel G' (.bits n) ao₁ ao₂ → ArgRel G' (.bits n) bo₁ bo₂ →
      BoolIdiomRel G'
        (match fa₁ with
          | .addcChain s1Key c1Key cout coutKey =>
            if bk == s1Key then .chainFlag2 c1Key cout coutKey else .borrow1 n ao₁ bo₁ ak bk
          | _ => match asSubPair? fa₁, fb₁ with
            | some (x, y, xk, yk), .ofBoolVal _ bin bink => .borrow2 n x y xk yk bin bink
            | _, _ => .borrow1 n ao₁ bo₁ ak bk)
        (match fa₂ with
          | .addcChain s1Key c1Key cout coutKey =>
            if bk == s1Key then .chainFlag2 c1Key cout coutKey else .borrow1 n ao₂ bo₂ ak bk
          | _ => match asSubPair? fa₂, fb₂ with
            | some (x, y, xk, yk), .ofBoolVal _ bin bink => .borrow2 n x y xk yk bin bink
            | _, _ => .borrow1 n ao₂ bo₂ ak bk) := by
  intro hai; revert fb₁ fb₂ ao₁ bo₁ ao₂ bo₂ ak bk; induction hai with
  | addcChain hc =>
    intro _ _ _ _ _ _ _ _ _ hao hbo
    exact rel_ite (BoolIdiomRel G') _ (.chainFlag2 hc) (.borrow1 _ hao hbo)
  | subPlain hx hy | subbDiff hx hy _ =>
    intro _ _ _ _ _ _ ak bk hbi hao hbo
    dsimp only; exact cmpUltOfBoolB_rel _ _ ak bk hbi hx hy hao hbo
  | _ => intro _ _ _ _ _ _ _ _ _ hao hbo; exact .borrow1 _ hao hbo

private theorem cmpUgtOfBoolA_rel {n : Nat} {fa₁ : BitsIdiom V₁ n} {fa₂ : BitsIdiom V₂ n}
    {sp₁ : Option (Arg V₁ (.bits n) × Arg V₁ (.bits n) × FKey (.bits n) × FKey (.bits n))}
    {sp₂ : Option (Arg V₂ (.bits n) × Arg V₂ (.bits n) × FKey (.bits n) × FKey (.bits n))}
    {ao₁ bo₁ : Arg V₁ (.bits n)} {ao₂ bo₂ : Arg V₂ (.bits n)} (ak bk : FKey (.bits n)) :
    BitsIdiomRel G' fa₁ fa₂ → AsSubPairRel G' sp₁ sp₂ →
      ArgRel G' (.bits n) ao₁ ao₂ → ArgRel G' (.bits n) bo₁ bo₂ →
      BoolIdiomRel G'
        (match fa₁, sp₁ with
          | .ofBoolVal _ bin bink, some (x, y, xk, yk) => .borrow2 n x y xk yk bin bink
          | _, _ => .borrow1 n bo₁ ao₁ bk ak)
        (match fa₂, sp₂ with
          | .ofBoolVal _ bin bink, some (x, y, xk, yk) => .borrow2 n x y xk yk bin bink
          | _, _ => .borrow1 n bo₂ ao₂ bk ak) := by
  intro hai; revert sp₁ sp₂ ao₁ bo₁ ao₂ bo₂ ak bk; induction hai with
  | ofBoolVal _ hbin =>
    intro _ _ _ _ _ _ _ _ hsp hao hbo
    cases hsp with | some hx hy => exact .borrow2 _ hx hy hbin | none => exact .borrow1 _ hbo hao
  | _ => intro _ _ _ _ _ _ _ _ _ hao hbo; exact .borrow1 _ hbo hao

private theorem cmpUgtG_rel {n : Nat} {fb₁ : BitsIdiom V₁ n} {fb₂ : BitsIdiom V₂ n}
    {fa₁ : BitsIdiom V₁ n} {fa₂ : BitsIdiom V₂ n}
    {ao₁ bo₁ : Arg V₁ (.bits n)} {ao₂ bo₂ : Arg V₂ (.bits n)} (ak bk : FKey (.bits n)) :
    BitsIdiomRel G' fb₁ fb₂ → BitsIdiomRel G' fa₁ fa₂ →
      ArgRel G' (.bits n) ao₁ ao₂ → ArgRel G' (.bits n) bo₁ bo₂ →
      BoolIdiomRel G'
        (match fb₁ with
          | .addcChain s1Key c1Key cout coutKey =>
            if ak == s1Key then .chainFlag2 c1Key cout coutKey else .borrow1 n bo₁ ao₁ bk ak
          | _ => match fa₁, asSubPair? fb₁ with
            | .ofBoolVal _ bin bink, some (x, y, xk, yk) => .borrow2 n x y xk yk bin bink
            | _, _ => .borrow1 n bo₁ ao₁ bk ak)
        (match fb₂ with
          | .addcChain s1Key c1Key cout coutKey =>
            if ak == s1Key then .chainFlag2 c1Key cout coutKey else .borrow1 n bo₂ ao₂ bk ak
          | _ => match fa₂, asSubPair? fb₂ with
            | .ofBoolVal _ bin bink, some (x, y, xk, yk) => .borrow2 n x y xk yk bin bink
            | _, _ => .borrow1 n bo₂ ao₂ bk ak) := by
  intro hbi; revert fa₁ fa₂ ao₁ bo₁ ao₂ bo₂ ak bk; induction hbi with
  | addcChain hc =>
    intro _ _ _ _ _ _ _ _ _ hao hbo
    exact rel_ite (BoolIdiomRel G') _ (.chainFlag2 hc) (.borrow1 _ hbo hao)
  | subPlain hx hy | subbDiff hx hy _ =>
    intro _ _ _ _ _ _ ak bk hai hao hbo; exact cmpUgtOfBoolA_rel ak bk hai (.some hx hy) hao hbo
  | _ =>
    intro _ _ _ _ _ _ ak bk hai hao hbo; exact cmpUgtOfBoolA_rel ak bk hai .none hao hbo

private theorem cmpBitsBoolIdiom_rel (hG : FRelG G' G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BoolIdiomRel G' (cmpBitsBoolIdiom o n a₁ b₁) (cmpBitsBoolIdiom o n a₂ b₂) := by
  cases o with
  | ult =>
    dsimp only [cmpBitsBoolIdiom]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
    exact cmpUltG_rel a₂.fkey b₂.fkey (ha.fidiom_rel hG) (hb.fidiom_rel hG)
      (ha.fout hG) (hb.fout hG)
  | ugt =>
    dsimp only [cmpBitsBoolIdiom]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
    exact cmpUgtG_rel a₂.fkey b₂.fkey (hb.fidiom_rel hG) (ha.fidiom_rel hG)
      (ha.fout hG) (hb.fout hG)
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
    generalize extTarget (n := n) .sext a₁ = e₁ at htg ⊢
    generalize extTarget (n := n) .sext a₂ = e₂ at htg ⊢
    cases e₁ <;> cases e₂ <;> try exact False.elim htg
    · exact hG.freshFVals (ts := [.bits n]) (r₁, ()) (r₂, ()) b
    · exact hG.cons_ext htg .none
  · dsimp only [ExtKind.toOpCode, Op.foldWrap]
    generalize extTarget (n := n) .zext a₁ = e₁ at htg ⊢
    generalize extTarget (n := n) .zext a₂ = e₂ at htg ⊢
    cases e₁ <;> cases e₂ <;> try exact False.elim htg
    · exact hG.freshFVals (ts := [.bits n]) (r₁, ()) (r₂, ()) b
    · exact hG.cons_ext htg (zextIdiom_rel hG m n ha)

theorem FRelG.foldWrap (hG : FRelG G' G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (b : Nat) (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) :
    FRelG (Tup.zip xs₁ xs₂ ++ G')
      (Tup.zip (({ code := code, args := args₁ } : Op (FVal V₁) ts).foldWrap b xs₁)
               (({ code := code, args := args₂ } : Op (FVal V₂) ts).foldWrap b xs₂) ++ G) := by
  revert args₁ args₂ hargs b xs₁ xs₂
  induction code with
  | sext _ _ =>
    intro _ _ hargs b xs₁ xs₂; exact foldWrap_ext_rel hG .sext (trel1 hargs) b xs₁.1 xs₂.1
  | zext _ _ =>
    intro _ _ hargs b xs₁ xs₂; exact foldWrap_ext_rel hG .zext (trel1 hargs) b xs₁.1 xs₂.1
  | trunc m n =>
    intro args₁ args₂ hargs b xs₁ xs₂; have ha := trel1 hargs
    dsimp only [Op.foldWrap]; have ht := truncTarget?_rel hG m n ha
    generalize truncTarget? m n args₁.1 = t₁ at ht ⊢
    generalize truncTarget? m n args₂.1 = t₂ at ht ⊢
    cases ht with
    | none => exact hG.cons_idiom (t := .bits n) (truncIdiom_rel hG m n ha)
    | narrow _ _ _ => exact hG.freshFVals (ts := [.bits n]) xs₁ xs₂ b
    | lift hte => exact hG.cons_ext hte .none
  | not _ =>
    intro _ _ hargs _ _ _; have ha := trel1 hargs
    dsimp only [Op.foldWrap]; rw [ha.fkey_eq hG]; exact hG.cons_inv .not_ (ha.fout hG)
  | bswap t =>
    intro _ _ hargs b xs₁ xs₂; have ha := trel1 hargs; dsimp only [Op.foldWrap]
    cases t.bswapOk
    · exact hG.freshFVals (ts := [t]) xs₁ xs₂ b
    · rw [ha.fkey_eq hG]; exact hG.cons_inv .bswap (ha.fout hG)
  | rbit _ =>
    intro _ _ hargs _ _ _; have ha := trel1 hargs
    dsimp only [Op.foldWrap]; rw [ha.fkey_eq hG]; exact hG.cons_inv .rbit (ha.fout hG)
  | select t =>
    intro args₁ args₂ hargs b xs₁ xs₂
    cases t with
    | bool =>
      have ⟨hc, ha, hb⟩ := trel3 hargs
      dsimp only [Op.foldWrap]; rw [(ha.fout hG).imm?_eq, (hb.fout hG).imm?_eq]
      cases (args₂.2.1.fout.imm? == some false && args₂.2.2.1.fout.imm? == some true)
      · exact hG.freshFVals (ts := [.bool]) xs₁ xs₂ b
      · rw [hc.fkey_eq hG]; exact hG.cons_inv .not_ (hc.fout hG)
    | bits n =>
      have ⟨hc, ha, hb⟩ := trel3 hargs; dsimp only [Op.foldWrap]
      exact hG.cons_idiom (t := .bits n) (selectBitsIdiom_rel hG n hc ha hb)
    | _ => exact hG.freshFVals xs₁ xs₂ b
  | ofBool n =>
    intro _ _ hargs b xs₁ xs₂; have hc := trel1 hargs; dsimp only [Op.foldWrap]
    cases Nat.decLt 0 n with
    | isFalse _ => exact hG.freshFVals (ts := [.bits n]) xs₁ xs₂ b
    | isTrue hpos =>
      rw [hc.fkey_eq hG]; exact hG.cons_idiom (t := .bits n) (.ofBoolVal hpos (hc.fout hG))
  | and t =>
    intro _ _ h b x₁ x₂; cases t with
    | bits _ => exact hG.cons_idiom (andBitsIdiom_rel hG _ (trel2 h).1 (trel2 h).2)
    | _ => exact hG.freshFVals x₁ x₂ b
  | lshr t =>
    intro _ _ h b x₁ x₂; cases t with
    | bits _ => exact hG.cons_idiom (lshrBitsIdiom_rel hG _ (trel2 h).1 (trel2 h).2)
    | _ => exact hG.freshFVals x₁ x₂ b
  | shl t =>
    intro _ _ h b x₁ x₂; cases t with
    | bits _ => exact hG.cons_idiom (shlBitsIdiom_rel hG _ (trel2 h).1 (trel2 h).2)
    | _ => exact hG.freshFVals x₁ x₂ b
  | mul t =>
    intro _ _ h b x₁ x₂; cases t with
    | bits _ => exact hG.cons_idiom (mulBitsIdiom_rel hG _ (trel2 h).1 (trel2 h).2)
    | _ => exact hG.freshFVals x₁ x₂ b
  | add t =>
    intro _ _ h b x₁ x₂; cases t with
    | bits _ => exact hG.cons_idiom (addBitsIdiom_rel hG _ (trel2 h).1 (trel2 h).2)
    | _ => exact hG.freshFVals x₁ x₂ b
  | sub t =>
    intro _ _ h b x₁ x₂; cases t with
    | bits _ => exact hG.cons_idiom (subBitsIdiom_rel hG _ (trel2 h).1 (trel2 h).2)
    | _ => exact hG.freshFVals x₁ x₂ b
  | cmp o t m h =>
    subst h; intro args₁ args₂ hargs b xs₁ xs₂
    cases t with
    | bits n =>
      have ⟨ha, hb⟩ := trel2 hargs
      dsimp only [Op.foldWrap]
      have hneg := selectConstNeg_rel hG o n ha hb
      generalize selectConstNeg? o n args₁.1 args₁.2.1 = neg₁ at hneg ⊢
      generalize selectConstNeg? o n args₂.1 args₂.2.1 = neg₂ at hneg ⊢
      cases hneg with
      | some hc => exact hG.cons_inv .not_ hc
      | none => exact hG.cons_idiom (t := .bool) (cmpBitsBoolIdiom_rel hG o n ha hb)
    | _ => exact hG.freshFVals xs₁ xs₂ b
  | _ => intro _ _ _ b xs₁ xs₂; exact hG.freshFVals xs₁ xs₂ b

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

private inductive LoOr64View (V : Ty → Type) : Type
  | other
  | p00Lo32 (u w : Arg V i64) (uk wk : FKey i64)
  | midShl32 (u w : Arg V i64) (uk wk : FKey i64)

private def toLoOr64View {V : Ty → Type} {n : Nat} : BitsIdiom V n → LoOr64View V
  | .p00Lo32 u w uk wk => .p00Lo32 u w uk wk
  | .midShl32 u w uk wk => .midShl32 u w uk wk
  | _ => .other

private inductive LoOr64ViewRel (G' : Ctx V₁ V₂) : LoOr64View V₁ → LoOr64View V₂ → Prop
  | other : LoOr64ViewRel G' .other .other
  | p00Lo32 {u₁ w₁ u₂ w₂ uk wk} (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      LoOr64ViewRel G' (.p00Lo32 u₁ w₁ uk wk) (.p00Lo32 u₂ w₂ uk wk)
  | midShl32 {u₁ w₁ u₂ w₂ uk wk} (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      LoOr64ViewRel G' (.midShl32 u₁ w₁ uk wk) (.midShl32 u₂ w₂ uk wk)

private theorem toLoOr64View_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) : LoOr64ViewRel G' (toLoOr64View i₁) (toLoOr64View i₂) := by
  induction hi with
  | p00Lo32 hu hw => exact .p00Lo32 hu hw
  | midShl32 hu hw => exact .midShl32 hu hw
  | _ => exact .other

private def matchMul128LoOrView {V : Ty → Type} :
    LoOr64View V → LoOr64View V → Option (Arg V i64 × Arg V i64)
  | .p00Lo32 u w uk wk, .midShl32 _ _ uk' wk' =>
    if uk == uk' && wk == wk' then some (u, w) else none
  | .midShl32 u w uk wk, .p00Lo32 _ _ uk' wk' =>
    if uk == uk' && wk == wk' then some (u, w) else none
  | _, _ => none

private theorem matchMul128LoOr_eq {V : Ty → Type} (a b : Arg (FVal V) i64) :
    matchMul128LoOr? a b =
      matchMul128LoOrView (toLoOr64View a.fidiom) (toLoOr64View b.fidiom) := by
  dsimp only [matchMul128LoOr?]; generalize a.fidiom = fa, b.fidiom = fb; clear a b
  induction fa using bitsIdiom64_cases with
  | p00Lo32 _ _ _ _ | midShl32 _ _ _ _ => induction fb using bitsIdiom64_cases <;> rfl
  | _ => rfl

private theorem matchMul128LoOrView_rel {va₁ vb₁ : LoOr64View V₁} {va₂ vb₂ : LoOr64View V₂}
    (ha : LoOr64ViewRel G' va₁ va₂) (hb : LoOr64ViewRel G' vb₁ vb₂) :
    MatchMul128LoOrRel G' (matchMul128LoOrView va₁ vb₁) (matchMul128LoOrView va₂ vb₂) := by
  cases ha with
  | other => exact .none
  | p00Lo32 hu hw =>
    cases hb with
    | midShl32 _ _ => exact rel_ite (MatchMul128LoOrRel G') _ (.some hu hw) .none
    | _ => exact .none
  | midShl32 hu hw =>
    cases hb with
    | p00Lo32 _ _ => exact rel_ite (MatchMul128LoOrRel G') _ (.some hu hw) .none
    | _ => exact .none

private theorem matchMul128LoOr_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    MatchMul128LoOrRel G' (matchMul128LoOr? a₁ b₁) (matchMul128LoOr? a₂ b₂) := by
  rw [matchMul128LoOr_eq, matchMul128LoOr_eq]
  exact matchMul128LoOrView_rel
    (toLoOr64View_rel (ha.fidiom_rel hG)) (toLoOr64View_rel (hb.fidiom_rel hG))

private inductive MatchMul128AddRel (G' : Ctx V₁ V₂) :
    Option (Bool × Arg V₁ i64 × Arg V₁ i64) → Option (Bool × Arg V₂ i64 × Arg V₂ i64) → Prop
  | none : MatchMul128AddRel G' Option.none Option.none
  | some (isHi : Bool) {u₁ w₁ u₂ w₂} (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      MatchMul128AddRel G' (some (isHi, u₁, w₁)) (some (isHi, u₂, w₂))

private inductive Cross64View (V : Ty → Type) : Type
  | other
  | mulLo32 (u w : Arg V i64) (uk wk : FKey i64)
  | crossShl32 (u w : Arg V i64) (uk wk : FKey i64)

private def toCross64View {V : Ty → Type} {n : Nat} : BitsIdiom V n → Cross64View V
  | .mulSame32 false u w uk wk => .mulLo32 u w uk wk
  | .crossShl32 u w uk wk => .crossShl32 u w uk wk
  | _ => .other

private inductive Cross64ViewRel (G' : Ctx V₁ V₂) : Cross64View V₁ → Cross64View V₂ → Prop
  | other : Cross64ViewRel G' .other .other
  | mulLo32 {u₁ w₁ u₂ w₂ uk wk} (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      Cross64ViewRel G' (.mulLo32 u₁ w₁ uk wk) (.mulLo32 u₂ w₂ uk wk)
  | crossShl32 {u₁ w₁ u₂ w₂ uk wk} (hu : ArgRel G' i64 u₁ u₂) (hw : ArgRel G' i64 w₁ w₂) :
      Cross64ViewRel G' (.crossShl32 u₁ w₁ uk wk) (.crossShl32 u₂ w₂ uk wk)

private theorem toCross64View_rel {n : Nat} {i₁ : BitsIdiom V₁ n} {i₂ : BitsIdiom V₂ n}
    (hi : BitsIdiomRel G' i₁ i₂) : Cross64ViewRel G' (toCross64View i₁) (toCross64View i₂) := by
  induction hi with
  | mulSame32 isHi hu hw => cases isHi; exact .mulLo32 hu hw; exact .other
  | crossShl32 hu hw => exact .crossShl32 hu hw
  | _ => exact .other

private def matchMul128CrossView {V : Ty → Type}
    (va vb : Cross64View V) (hi : Option (Bool × Arg V i64 × Arg V i64)) :
    Option (Bool × Arg V i64 × Arg V i64) :=
  match va, vb with
  | .mulLo32 u w uk wk, .crossShl32 _ _ uk' wk' =>
    if uk == uk' && wk == wk' then some (false, u, w) else none
  | .crossShl32 u w uk wk, .mulLo32 _ _ uk' wk' =>
    if uk == uk' && wk == wk' then some (false, u, w) else none
  | _, _ => hi

private theorem matchMul128CrossView_rel {va₁ vb₁ : Cross64View V₁} {va₂ vb₂ : Cross64View V₂}
    (ha : Cross64ViewRel G' va₁ va₂) (hb : Cross64ViewRel G' vb₁ vb₂)
    {hi₁ : Option (Bool × Arg V₁ i64 × Arg V₁ i64)}
    {hi₂ : Option (Bool × Arg V₂ i64 × Arg V₂ i64)} (hhi : MatchMul128AddRel G' hi₁ hi₂) :
    MatchMul128AddRel G' (matchMul128CrossView va₁ vb₁ hi₁) (matchMul128CrossView va₂ vb₂ hi₂) := by
  cases ha with
  | other => exact hhi
  | mulLo32 hu hw =>
    cases hb with
    | crossShl32 _ _ => exact rel_ite (MatchMul128AddRel G') _ (.some false hu hw) .none
    | _ => exact hhi
  | crossShl32 hu hw =>
    cases hb with
    | mulLo32 _ _ => exact rel_ite (MatchMul128AddRel G') _ (.some false hu hw) .none
    | _ => exact hhi

private theorem matchMul128Add_eq {V : Ty → Type} (a b : Arg (FVal V) i64) :
    matchMul128Add? a b =
      match matchMul128LoOr? a b with
      | some (u, w) => some (false, u, w)
      | none =>
        matchMul128CrossView (toCross64View a.fidiom) (toCross64View b.fidiom)
          (match asHiPart? a.fidiom, asHiPart? b.fidiom with
            | some (h0, h1, h2, h3, u, w, uk, wk), some (k0, k1, k2, k3, _, _, uk', wk') =>
              if uk == uk' && wk == wk' && !(h0 && k0) && !(h3 && k3) then
                match combineCrossBits? (uk == wk) h1 h2 k1 k2 with
                | some (r1, r2) =>
                  if (h0 || k0) && r1 && r2 && (h3 || k3) then some (true, u, w) else none
                | none => none
              else none
            | _, _ => none) := by
  dsimp only [matchMul128Add?]; cases matchMul128LoOr? a b with
  | some _ => rfl
  | none =>
    generalize a.fidiom = fa, b.fidiom = fb; clear a b
    induction fa using bitsIdiom64_cases with
    | mulSame32 b0 _ _ _ _ =>
      cases b0
      · induction fb using bitsIdiom64_cases with
        | mulSame32 b1 _ _ _ _ => cases b1 <;> rfl | _ => rfl
      · rfl
    | crossShl32 _ _ _ _ =>
      induction fb using bitsIdiom64_cases with
      | mulSame32 b1 _ _ _ _ => cases b1 <;> rfl | _ => rfl
    | _ => rfl

private theorem matchMul128Add_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) i64} {a₂ b₂ : Arg (FVal V₂) i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    MatchMul128AddRel G' (matchMul128Add? a₁ b₁) (matchMul128Add? a₂ b₂) := by
  rw [matchMul128Add_eq, matchMul128Add_eq]; have hlo := matchMul128LoOr_rel hG ha hb
  generalize matchMul128LoOr? a₁ b₁ = lo₁ at hlo ⊢; generalize matchMul128LoOr? a₂ b₂ = lo₂ at hlo ⊢
  cases hlo with
  | some hu hw => exact .some false hu hw
  | none =>
    have hai := ha.fidiom_rel hG; have hbi := hb.fidiom_rel hG
    refine matchMul128CrossView_rel (toCross64View_rel hai) (toCross64View_rel hbi) ?_
    have hpa := asHiPart_rel hai; have hpb := asHiPart_rel hbi
    generalize asHiPart? a₁.fidiom = pa₁ at hpa ⊢; generalize asHiPart? a₂.fidiom = pa₂ at hpa ⊢
    generalize asHiPart? b₁.fidiom = pb₁ at hpb ⊢; generalize asHiPart? b₂.fidiom = pb₂ at hpb ⊢
    cases hpa with
    | none => exact .none
    | some h0 h1 h2 h3 hu hw =>
      cases hpb with
      | none => exact .none
      | some k0 k1 k2 k3 _ _ =>
        dsimp only; refine rel_ite (MatchMul128AddRel G') _ ?_ .none
        cases combineCrossBits? _ h1 h2 k1 k2 with
        | none => exact .none
        | some _ => exact rel_ite (MatchMul128AddRel G') _ (.some true hu hw) .none

private theorem matchMul128AddStep_rel (hG : FRelG G' G) (b n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    OptFoldEmitRel G' G b (matchMul128AddStep? b n a₁ b₁) (matchMul128AddStep? b n a₂ b₂) := by
  delta matchMul128AddStep? andBitsIdiom.match_1
  refine rel_dite (OptFoldEmitRel G' G b) (n = 64) (fun hn => ?_) (fun _ => .none)
  subst hn; dsimp only; have hm := matchMul128Add_rel hG ha hb
  generalize matchMul128Add? a₁ b₁ = m₁ at hm ⊢; generalize matchMul128Add? a₂ b₂ = m₂ at hm ⊢
  cases hm with
  | none => exact .none
  | some isHi hu hw =>
    cases isHi
    · exact .some (.mk (.mk (.umulw 64) (.cons hu (.cons hw .nil)))
        fun xs₁ xs₂ => FRelG.cons_two_first hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1 IdiomDefRel.none)
    · exact .some (.mk (.mk (.umulw 64) (.cons hu (.cons hw .nil)))
        fun xs₁ xs₂ => FRelG.cons_two_second hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1 IdiomDefRel.none)

private inductive AddcInMatchRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (AddcInMatch V₁ n) → Option (AddcInMatch V₂ n) → Prop
  | none : AddcInMatchRel G' Option.none Option.none
  | plain {x₁ y₁ x₂ y₂ c₁ c₂} (hx : ArgRel G' (.bits n) x₁ x₂) (hy : ArgRel G' (.bits n) y₁ y₂)
      (hc : ArgRel G' .bool c₁ c₂) : AddcInMatchRel G' (some (.plain x₁ y₁ c₁))
        (some (.plain x₂ y₂ c₂))
  | chain {x₁ y₁ x₂ y₂ c₁ c₂} (s1Key : FKey (.bits n)) (c1Key : FKey .bool)
      (hx : ArgRel G' (.bits n) x₁ x₂) (hy : ArgRel G' (.bits n) y₁ y₂)
      (hc : ArgRel G' .bool c₁ c₂) : AddcInMatchRel G' (some (.chain x₁ y₁ c₁ s1Key c1Key))
        (some (.chain x₂ y₂ c₂ s1Key c1Key))

private def matchAddcInRaw {V : Ty → Type} {n : Nat} (ao bo : Arg V (.bits n))
    (ak bk : FKey (.bits n)) (fa fb : BitsIdiom V n) : Option (AddcInMatch V n) :=
  matchAddcIn?.match_1 n (fun _ _ => Option (AddcInMatch V n)) fa fb
    (fun x y _ _ _ c1Key _ cin _ => some (.chain x y cin ak c1Key))
    (fun _ cin _ x y _ _ _ c1Key => some (.chain x y cin bk c1Key))
    (fun x y _ _ _ cin _ => some (.plain x y cin))
    (fun _ cin _ x y _ _ => some (.plain x y cin))
    (fun _ x _ cin _ _ => some (.plain x bo cin))
    (fun _ _ x _ cin _ => some (.plain ao x cin))
    (fun _ _ => none)

private def isAddcOther {V : Ty → Type} {n : Nat} : BitsIdiom V n → Bool
  | .addcSum _ _ _ _ _ _ | .addPlain _ _ _ _ | .ofBoolVal _ _ _ | .addOfBool _ _ _ _ _ => false
  | _ => true

private theorem matchAddcInRaw_other_eq {V : Ty → Type} {n : Nat}
    (ao bo : Arg V (.bits n)) (ak bk : FKey (.bits n)) (fa fb : BitsIdiom V n)
    (h : isAddcOther fa = true) :
    matchAddcInRaw ao bo ak bk fa fb = matchAddcInRaw ao bo ak bk .none fb := by
  cases fa <;> first
    | exact absurd h Bool.false_ne_true
    | (delta matchAddcInRaw matchAddcIn?.match_1 matchAddcIn?._sparseCasesOn_1; dsimp only)

private theorem matchAddcIn_other_rel {n : Nat} {ao₁ bo₁ : Arg V₁ (.bits n)}
    {ao₂ bo₂ : Arg V₂ (.bits n)} (ak bk : FKey (.bits n))
    {fb₁ : BitsIdiom V₁ n} {fb₂ : BitsIdiom V₂ n}
    (hbi : BitsIdiomRel G' fb₁ fb₂) (hao : ArgRel G' (.bits n) ao₁ ao₂)
    {fa₁ : BitsIdiom V₁ n} {fa₂ : BitsIdiom V₂ n}
    (h₁ : isAddcOther fa₁ = true) (h₂ : isAddcOther fa₂ = true) :
    AddcInMatchRel G' (matchAddcInRaw ao₁ bo₁ ak bk fa₁ fb₁)
      (matchAddcInRaw ao₂ bo₂ ak bk fa₂ fb₂) := by
  rw [matchAddcInRaw_other_eq ao₁ bo₁ ak bk fa₁ fb₁ h₁,
    matchAddcInRaw_other_eq ao₂ bo₂ ak bk fa₂ fb₂ h₂]
  clear h₁ h₂ fa₁ fa₂
  revert ao₁ bo₁ ao₂ bo₂ ak bk hao; induction hbi with
  | addOfBool _ hx hc => intro _ _ _ _ _ _ hao; exact .plain hao hx hc
  | _ => intro _ _ _ _ _ _ _; exact .none

private theorem matchAddcIn_addcSum_rel {n : Nat} {ao₁ bo₁ x₁ y₁ : Arg V₁ (.bits n)}
    {ao₂ bo₂ x₂ y₂ : Arg V₂ (.bits n)} (ak bk xk yk : FKey (.bits n))
    {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} (c1Key : FKey .bool)
    {fb₁ : BitsIdiom V₁ n} {fb₂ : BitsIdiom V₂ n} :
    BitsIdiomRel G' fb₁ fb₂ → ArgRel G' (.bits n) ao₁ ao₂ →
    ArgRel G' (.bits n) x₁ x₂ → ArgRel G' (.bits n) y₁ y₂ →
    AddcInMatchRel G' (matchAddcInRaw ao₁ bo₁ ak bk (.addcSum x₁ y₁ xk yk c₁ c1Key) fb₁)
      (matchAddcInRaw ao₂ bo₂ ak bk (.addcSum x₂ y₂ xk yk c₂ c1Key) fb₂) := by
  intro hbi; revert ao₁ bo₁ x₁ y₁ ao₂ bo₂ x₂ y₂ ak bk xk yk c₁ c₂ c1Key; induction hbi with
  | ofBoolVal _ hcin =>
    intro _ _ _ _ _ _ _ _ ak _ _ _ _ _ c1Key _ hx hy; exact .chain ak c1Key hx hy hcin
  | addOfBool _ hx' hc' =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hao _ _; exact .plain hao hx' hc'
  | _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact .none

private theorem matchAddcIn_addPlain_rel {n : Nat} {ao₁ bo₁ x₁ y₁ : Arg V₁ (.bits n)}
    {ao₂ bo₂ x₂ y₂ : Arg V₂ (.bits n)} (ak bk xk yk : FKey (.bits n))
    {fb₁ : BitsIdiom V₁ n} {fb₂ : BitsIdiom V₂ n} :
    BitsIdiomRel G' fb₁ fb₂ → ArgRel G' (.bits n) ao₁ ao₂ →
    ArgRel G' (.bits n) x₁ x₂ → ArgRel G' (.bits n) y₁ y₂ →
    AddcInMatchRel G' (matchAddcInRaw ao₁ bo₁ ak bk (.addPlain x₁ y₁ xk yk) fb₁)
      (matchAddcInRaw ao₂ bo₂ ak bk (.addPlain x₂ y₂ xk yk) fb₂) := by
  intro hbi; revert ao₁ bo₁ x₁ y₁ ao₂ bo₂ x₂ y₂ ak bk xk yk; induction hbi with
  | ofBoolVal _ hcin => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy; exact .plain hx hy hcin
  | addOfBool _ hx' hc' => intro _ _ _ _ _ _ _ _ _ _ _ _ hao _ _; exact .plain hao hx' hc'
  | _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact .none

private theorem matchAddcIn_ofBool_rel {n : Nat} {ao₁ bo₁ : Arg V₁ (.bits n)}
    {ao₂ bo₂ : Arg V₂ (.bits n)} (ak bk : FKey (.bits n)) (hpos : 0 < n)
    {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} (ck : FKey .bool)
    {fb₁ : BitsIdiom V₁ n} {fb₂ : BitsIdiom V₂ n} :
    BitsIdiomRel G' fb₁ fb₂ → ArgRel G' (.bits n) ao₁ ao₂ → ArgRel G' .bool c₁ c₂ →
    AddcInMatchRel G' (matchAddcInRaw ao₁ bo₁ ak bk (.ofBoolVal hpos c₁ ck) fb₁)
      (matchAddcInRaw ao₂ bo₂ ak bk (.ofBoolVal hpos c₂ ck) fb₂) := by
  intro hbi; revert ao₁ bo₁ ao₂ bo₂ ak bk hpos c₁ c₂ ck; induction hbi with
  | addcSum hx hy _ => intro _ _ _ _ _ bk _ _ _ _ _ hc; exact .chain bk _ hx hy hc
  | addPlain hx hy => intro _ _ _ _ _ _ _ _ _ _ _ hc; exact .plain hx hy hc
  | addOfBool _ hx' hc' => intro _ _ _ _ _ _ _ _ _ _ hao _; exact .plain hao hx' hc'
  | _ => intro _ _ _ _ _ _ _ _ _ _ _ _; exact .none

private theorem matchAddcInG_rel {n : Nat} {ao₁ bo₁ : Arg V₁ (.bits n)}
    {ao₂ bo₂ : Arg V₂ (.bits n)} (ak bk : FKey (.bits n))
    {fa₁ fb₁ : BitsIdiom V₁ n} {fa₂ fb₂ : BitsIdiom V₂ n} :
    BitsIdiomRel G' fa₁ fa₂ → BitsIdiomRel G' fb₁ fb₂ →
    ArgRel G' (.bits n) ao₁ ao₂ → ArgRel G' (.bits n) bo₁ bo₂ →
    AddcInMatchRel G' (matchAddcInRaw ao₁ bo₁ ak bk fa₁ fb₁)
      (matchAddcInRaw ao₂ bo₂ ak bk fa₂ fb₂) := by
  intro hai; revert fb₁ fb₂ ao₁ bo₁ ao₂ bo₂ ak bk; induction hai with
  | addOfBool _ hx hc => intro _ _ _ _ _ _ _ _ _ _ hbo; exact .plain hx hbo hc
  | addcSum hx hy _ =>
    intro _ _ _ _ ak bk _ _ hbi hao _; exact matchAddcIn_addcSum_rel ak bk _ _ _ hbi hao hx hy
  | addPlain hx hy =>
    intro _ _ _ _ ak bk _ _ hbi hao _; exact matchAddcIn_addPlain_rel ak bk _ _ hbi hao hx hy
  | ofBoolVal hpos hc =>
    intro _ _ _ _ ak bk _ _ hbi hao _; exact matchAddcIn_ofBool_rel ak bk hpos _ hbi hao hc
  | _ =>
    intro _ _ _ _ ak bk _ _ hbi hao _
    exact matchAddcIn_other_rel ak bk hbi hao rfl rfl

private theorem matchAddcIn_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    AddcInMatchRel G' (matchAddcIn? n a₁ b₁) (matchAddcIn? n a₂ b₂) := by
  dsimp only [matchAddcIn?]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
  exact matchAddcInG_rel a₂.fkey b₂.fkey (ha.fidiom_rel hG) (hb.fidiom_rel hG)
    (ha.fout hG) (hb.fout hG)

private inductive SubbInMatchRel (G' : Ctx V₁ V₂) {n : Nat} :
    Option (Arg V₁ (.bits n) × Arg V₁ (.bits n) × Arg V₁ .bool) →
    Option (Arg V₂ (.bits n) × Arg V₂ (.bits n) × Arg V₂ .bool) → Prop
  | none : SubbInMatchRel G' Option.none Option.none
  | some {x₁ y₁ x₂ y₂ c₁ c₂} (hx : ArgRel G' (.bits n) x₁ x₂) (hy : ArgRel G' (.bits n) y₁ y₂)
      (hc : ArgRel G' .bool c₁ c₂) : SubbInMatchRel G' (some (x₁, y₁, c₁)) (some (x₂, y₂, c₂))

private theorem subbOfBoolB_rel {n : Nat} {fb₁ : BitsIdiom V₁ n} {fb₂ : BitsIdiom V₂ n}
    {x₁ y₁ : Arg V₁ (.bits n)} {x₂ y₂ : Arg V₂ (.bits n)} (xk yk : FKey (.bits n)) :
    BitsIdiomRel G' fb₁ fb₂ → ArgRel G' (.bits n) x₁ x₂ → ArgRel G' (.bits n) y₁ y₂ →
      SubbInMatchRel G'
        (match some (x₁, y₁, xk, yk), fb₁ with
          | some (x, y, _, _), .ofBoolVal _ bin _ => some (x, y, bin) | _, _ => none)
        (match some (x₂, y₂, xk, yk), fb₂ with
          | some (x, y, _, _), .ofBoolVal _ bin _ => some (x, y, bin) | _, _ => none) := by
  intro hbi; revert x₁ y₁ x₂ y₂ xk yk; induction hbi with
  | ofBoolVal _ hbin => intro _ _ _ _ _ _ hx hy; exact .some hx hy hbin
  | _ => intro _ _ _ _ _ _ _ _; exact .none

private theorem matchSubbInG_rel {n : Nat} {fa₁ fb₁ : BitsIdiom V₁ n} {fa₂ fb₂ : BitsIdiom V₂ n}
    {bo₁ : Arg V₁ (.bits n)} {bo₂ : Arg V₂ (.bits n)} :
    BitsIdiomRel G' fa₁ fa₂ → BitsIdiomRel G' fb₁ fb₂ → ArgRel G' (.bits n) bo₁ bo₂ →
      SubbInMatchRel G'
        (match asSubPair? fa₁, fb₁ with
          | some (x, y, _, _), .ofBoolVal _ bin _ => some (x, y, bin)
          | _, _ => match fa₁ with | .subOfBool _ x _ bin _ => some (x, bo₁, bin) | _ => none)
        (match asSubPair? fa₂, fb₂ with
          | some (x, y, _, _), .ofBoolVal _ bin _ => some (x, y, bin)
          | _, _ => match fa₂ with | .subOfBool _ x _ bin _ => some (x, bo₂, bin) | _ => none) := by
  intro hai; revert fb₁ fb₂ bo₁ bo₂; induction hai with
  | subPlain hx hy | subbDiff hx hy _ =>
    intro _ _ _ _ hbi _; dsimp only; exact subbOfBoolB_rel _ _ hbi hx hy
  | subOfBool _ hx hc => intro _ _ _ _ _ hbo; exact .some hx hbo hc
  | _ => intro _ _ _ _ _ _; exact .none

private theorem matchSubbIn_rel (hG : FRelG G' G) (n : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits n)} {a₂ b₂ : Arg (FVal V₂) (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    SubbInMatchRel G' (matchSubbIn? n a₁ b₁) (matchSubbIn? n a₂ b₂) := by
  dsimp only [matchSubbIn?]
  exact matchSubbInG_rel (ha.fidiom_rel hG) (hb.fidiom_rel hG) (hb.fout hG)

private inductive BoolOrSubbMatchRel (G' : Ctx V₁ V₂) :
    Option (BoolOrSubbMatch V₁) → Option (BoolOrSubbMatch V₂) → Prop
  | none : BoolOrSubbMatchRel G' Option.none Option.none
  | some (n : Nat) {x₁ y₁ x₂ y₂ c₁ c₂} (hx : ArgRel G' (.bits n) x₁ x₂)
      (hy : ArgRel G' (.bits n) y₁ y₂) (hc : ArgRel G' .bool c₁ c₂) :
      BoolOrSubbMatchRel G' (some (.mk n x₁ y₁ c₁)) (some (.mk n x₂ y₂ c₂))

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
      refine rel_dite (BoolOrSubbMatchRel G') (n = n') (fun hnn => ?_) (fun _ => .none)
      subst hnn; exact rel_ite (BoolOrSubbMatchRel G') _ (.some _ hx hy hbin) .none
    | _ => exact .none
  | _ => exact .none

private theorem matchBoolOrSubb_rel (hG : FRelG G' G)
    {a₁ b₁ : Arg (FVal V₁) .bool} {a₂ b₂ : Arg (FVal V₂) .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂) :
    BoolOrSubbMatchRel G' (matchBoolOrSubb? a₁ b₁) (matchBoolOrSubb? a₂ b₂) := by
  dsimp only [matchBoolOrSubb?]; have hd := matchBoolOrSubbDir_rel hG ha hb
  generalize matchBoolOrSubbDir? a₁ b₁ = d₁ at hd ⊢
  generalize matchBoolOrSubbDir? a₂ b₂ = d₂ at hd ⊢
  cases hd with
  | some n hx hy hbin => exact .some n hx hy hbin
  | none => exact matchBoolOrSubbDir_rel hG hb ha

private theorem matchMul128LoOrStep_rel (hG : FRelG G' G) (b w : Nat)
    {a₁ b₁ : Arg (FVal V₁) (.bits w)} {a₂ b₂ : Arg (FVal V₂) (.bits w)}
    (ha : ArgRel G (.bits w) a₁ a₂) (hb : ArgRel G (.bits w) b₁ b₂) :
    OptFoldEmitRel G' G b (matchMul128LoOrStep? b w a₁ b₁) (matchMul128LoOrStep? b w a₂ b₂) := by
  delta matchMul128LoOrStep? andBitsIdiom.match_1
  refine rel_dite (OptFoldEmitRel G' G b) (w = 64) (fun hw64 => ?_) (fun _ => .none)
  subst hw64; dsimp only; have hm := matchMul128LoOr_rel hG ha hb
  generalize matchMul128LoOr? a₁ b₁ = m₁ at hm ⊢; generalize matchMul128LoOr? a₂ b₂ = m₂ at hm ⊢
  cases hm with
  | none => exact .none
  | some hu hw =>
    exact .some (.mk (.mk (.umulw 64) (.cons hu (.cons hw .nil)))
      fun xs₁ xs₂ => FRelG.cons_two_first hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1 IdiomDefRel.none)

private theorem idiomEmit?_rel (hG : FRelG G' G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal V₁)) sig} {args₂ : Tup (Arg (FVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (b : Nat) (want2 : Bool) :
    OptFoldEmitRel G' G b
      (({ code := code, args := args₁ } : Op (FVal V₁) ts).idiomEmit? b want2)
      (({ code := code, args := args₂ } : Op (FVal V₂) ts).idiomEmit? b want2) := by
  have hw2 : ∀ {u₀ u₁ t : Ty} {x₀ : V₁ u₀} {x₁ : V₁ u₁} {y₀ : V₂ u₀} {y₁ : V₂ u₁}
      {p₁ : Arg V₁ t} {p₂ : Arg V₂ t}, ArgRel G' t p₁ p₂ →
      ArgRel (Tup.zip (as := [u₀, u₁]) (x₀, x₁, ()) (y₀, y₁, ()) ++ G') t p₁ p₂ :=
    fun h => h.weaken (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
  revert args₁ args₂ hargs b want2
  induction code with
  | or t =>
    intro _ _ hargs b _
    cases t with
    | bits w => have ⟨ha, hb⟩ := trel2 hargs; exact matchMul128LoOrStep_rel hG b w ha hb
    | bool =>
      have ⟨ha, hb⟩ := trel2 hargs; dsimp only [Op.idiomEmit?]
      have hm := matchBoolOrSubb_rel hG ha hb
      generalize matchBoolOrSubb? _ _ = m₁ at hm ⊢; generalize matchBoolOrSubb? _ _ = m₂ at hm ⊢
      cases hm with
      | none => exact .none
      | some n hx hy hbin =>
        exact .some (.mk (.mk (.subb n) (.cons hx (.cons hy (.cons hbin .nil))))
          fun xs₁ xs₂ => FRelG.cons_two_second hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1 IdiomDefRel.none)
    | _ => exact .none
  | add t =>
    intro args₁ args₂ hargs b want2
    cases t with
    | bits n =>
      have ⟨ha, hb⟩ := trel2 hargs; dsimp only [Op.idiomEmit?]
      have hms := matchMul128AddStep_rel hG b n ha hb
      generalize matchMul128AddStep? b n args₁.1 args₁.2.1 = ms₁ at hms ⊢
      generalize matchMul128AddStep? b n args₂.1 args₂.2.1 = ms₂ at hms ⊢
      cases hms with
      | some hs => exact .some hs
      | none =>
        dsimp only; refine rel_ite (OptFoldEmitRel G' G b) _ ?_ .none
        have hac := matchAddcIn_rel hG n ha hb
        generalize matchAddcIn? n args₁.1 args₁.2.1 = ac₁ at hac ⊢
        generalize matchAddcIn? n args₂.1 args₂.2.1 = ac₂ at hac ⊢
        cases hac with
        | chain _ _ hx hy hcin =>
          exact .some (.mk (.mk (.addc n) (.cons hx (.cons hy (.cons hcin .nil))))
            fun xs₁ xs₂ => FRelG.cons_two_first hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1
              (.addcChain (.var (List.mem_cons_of_mem _ List.mem_cons_self))))
        | plain hx hy hcin =>
          exact .some (.mk (.mk (.addc n) (.cons hx (.cons hy (.cons hcin .nil))))
            fun xs₁ xs₂ => FRelG.cons_two_first hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1 IdiomDefRel.none)
        | none =>
          dsimp only; refine rel_ite (OptFoldEmitRel G' G b) want2 ?_ .none
          rw [ha.fkey_eq hG, hb.fkey_eq hG]
          exact .some (.mk (.mk (.addc n) (.cons (ha.fout hG) (.cons (hb.fout hG)
            (.cons (ArgRel.imm (t := .bool) false) .nil))))
            fun xs₁ xs₂ => FRelG.cons_two_first hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1
              (.addcSum (hw2 (ha.fout hG)) (hw2 (hb.fout hG))
                (.var (List.mem_cons_of_mem _ List.mem_cons_self))))
    | _ => exact .none
  | sub t =>
    intro args₁ args₂ hargs b want2
    cases t with
    | bits n =>
      have ⟨ha, hb⟩ := trel2 hargs; dsimp only [Op.idiomEmit?]
      refine rel_ite (OptFoldEmitRel G' G b) _ ?_ .none
      have hsb := matchSubbIn_rel hG n ha hb
      generalize matchSubbIn? n args₁.1 args₁.2.1 = sb₁ at hsb ⊢
      generalize matchSubbIn? n args₂.1 args₂.2.1 = sb₂ at hsb ⊢
      cases hsb with
      | some hx hy hbin =>
        exact .some (.mk (.mk (.subb n) (.cons hx (.cons hy (.cons hbin .nil))))
          fun xs₁ xs₂ => FRelG.cons_two_first hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1 IdiomDefRel.none)
      | none =>
        dsimp only; refine rel_ite (OptFoldEmitRel G' G b) want2 ?_ .none
        rw [ha.fkey_eq hG, hb.fkey_eq hG]
        exact .some (.mk (.mk (.subb n) (.cons (ha.fout hG) (.cons (hb.fout hG)
          (.cons (ArgRel.imm (t := .bool) false) .nil))))
          fun xs₁ xs₂ => FRelG.cons_two_first hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1
            (.subbDiff (hw2 (ha.fout hG)) (hw2 (hb.fout hG))
              (.var (List.mem_cons_of_mem _ List.mem_cons_self))))
    | _ => exact .none
  | cmp o t m h =>
    subst h; intro _ _ hargs b want2
    cases t with
    | bits n =>
      have ⟨ha, hb⟩ := trel2 hargs; dsimp only [Op.idiomEmit?]
      refine rel_ite (OptFoldEmitRel G' G b) _ ?_ .none
      cases o with
      | ult =>
        exact .some (.mk (.mk (.subb n) (.cons (ha.fout hG) (.cons (hb.fout hG)
          (.cons (ArgRel.imm (t := .bool) false) .nil))))
          fun xs₁ xs₂ => FRelG.cons_two_second hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1
            ((cmpBitsBoolIdiom_rel hG .ult n ha hb).weaken
              (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
      | ugt =>
        exact .some (.mk (.mk (.subb n) (.cons (hb.fout hG) (.cons (ha.fout hG)
          (.cons (ArgRel.imm (t := .bool) false) .nil))))
          fun xs₁ xs₂ => FRelG.cons_two_second hG xs₁.1 xs₁.2.1 xs₂.1 xs₂.2.1
            ((cmpBitsBoolIdiom_rel hG .ugt n ha hb).weaken
              (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
      | _ => exact .none
    | _ => exact .none
  | _ => intro _ _ _ _ _; exact .none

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
    FKeyRelG (⟨t, dummyFVal (V := V₁) nk, dummyFVal (V := V₂) nk⟩ :: G) :=
  fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hK p)

private theorem FKeyRelG.dummyTup :
    ∀ (ts : List Ty) (nk : Nat) {G : Ctx (FVal V₁) (FVal V₂)}, FKeyRelG G →
      FKeyRelG (Tup.zip (dummyFVals (V := V₁) ts nk) (dummyFVals (V := V₂) ts nk) ++ G)
  | [], _, _, hK => hK
  | _ :: ts, nk, _, hK =>
    fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (FKeyRelG.dummyTup ts (nk + 1) hK p)

private theorem ArgRel.fkey_eq_of_keyRel {G : Ctx (FVal V₁) (FVal V₂)} (hK : FKeyRelG G)
    {t : Ty} {a₁ : Arg (FVal V₁) t} {a₂ : Arg (FVal V₂) t} (h : ArgRel G t a₁ a₂) :
    a₁.fkey = a₂.fkey := by
  cases h with | var h => exact hK _ h | imm _ => rfl

private theorem TRel.fkey_eq_of_keyRel {G : Ctx (FVal V₁) (FVal V₂)} (hK : FKeyRelG G)
    {sig : List Ty} {as₁ : Tup (Arg (FVal V₁)) sig} {as₂ : Tup (Arg (FVal V₂)) sig}
    (h : TRel (ArgRel G) as₁ as₂) :
    tupMapArg (fun _ => Arg.fkey) as₁ = tupMapArg (fun _ => Arg.fkey) as₂ := by
  induction h with
  | nil => rfl
  | cons ha _ ih => dsimp only [tupMapArg]; rw [ha.fkey_eq_of_keyRel hK, ih]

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
      cases hop with | mk _ hargs =>
        dsimp only [peekFlagsExpr]; rw [TRel.fkey_eq_of_keyRel hK hargs,
          peekFlagsExpr_eq stepFlags fuel (nk + _) (hK.dummyTup _ nk) (hwk _ _)]
    | roAddr _ hwk | fnAddr _ hwk =>
      exact peekFlagsExpr_eq stepFlags fuel (nk + 1) (hK.dummyOne i64 nk) (hwk _ _)
    | load t _ hwk => exact peekFlagsExpr_eq stepFlags fuel (nk + 1) (hK.dummyOne t nk) (hwk _ _)
    | store _ _ hwk => exact peekFlagsExpr_eq stepFlags fuel nk hK hwk
    | call _ _ hwk | callTable _ _ _ hwk | callInd _ _ hwk =>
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
  revert args₁ args₂ hargs b k₁ k₂ hwk
  induction code with
  | add t | sub t =>
    intro _ _ hargs b _ _ hwk; cases t with
    | bits n =>
      have ⟨ha, hb⟩ := trel2 hargs; dsimp only [Op.peekWant2]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
      cases isWideBitsWidth n; · rfl
      · rw [peekFlagsExpr_eq _ peekBudget (b + 1) (hK.dummyTup [.bits n] b) (hwk _ _)]
    | _ => rfl
  | cmp o t m h =>
    subst h; intro _ _ hargs b _ _ hwk
    cases t with
    | bits n =>
      have ⟨ha, hb⟩ := trel2 hargs
      cases o with
      | ult | ugt =>
        dsimp only [Op.peekWant2]; rw [ha.fkey_eq hG, hb.fkey_eq hG]
        cases isWideBitsWidth n
        · rfl
        · rw [peekFlagsExpr_eq _ peekBudget (b + 1) (hK.dummyTup [.bool] b) (hwk _ _)]
      | _ => rfl
    | _ => cases o <;> rfl
  | _ => intro _ _ _ _ _ _ _; rfl

end

/-! ## Block projection helper and `Wf.induct` correctness proofs -/

public theorem foldB_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (b : Nat) :
    {sig : List (List Ty)} → {ts : List Ty} → (bs : Blocks (FVal V) L rs sig) →
    (i : Member ts sig) → (xs : Tup V ts) →
    (foldB b bs).get i xs = fold (b + ts.length) (bs.get i (freshFVals ts xs b)) := by
  intro sig ts bs i
  induction i with
  | here => cases bs; intro _; rfl
  | there _ ih => cases bs with | cons _ bs' => exact ih bs'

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

private theorem fold_callTable {V L} {as bs rs : List Ty} (n : Nat) (tbl : CallTable)
    (idx : Arg (FVal V) i32) (args : Tup (Arg (FVal V)) as)
    (k : Tup (FVal V) bs → Expr (FVal V) L rs) :
    fold n (.callTable tbl idx args k) = match idx.fout with
      | .imm c => match tbl.targets[c.toNat]? with
        | some f => .call f (tupMapArg (fun _ => Arg.fout) args) fun xs =>
            fold (n + bs.length) (k (freshFVals bs xs n))
        | none => .hlt
      | .var v => .callTable tbl (.var v) (tupMapArg (fun _ => Arg.fout) args) fun xs =>
          fold (n + bs.length) (k (freshFVals bs xs n)) := by
  delta fold; dsimp only [Expr.brecOn, Expr.rec, fold._f]
  cases idx.fout with | var _ => rfl | imm c => cases tbl.targets[c.toNat]? <;> rfl
private theorem fold_wp_aux {Γ : Env} {rs : List Ty}
    {G : Ctx (FVal Val) Val} {D : Ctx Cont Cont}
    {e₁ : Expr (FVal Val) Cont rs} {e₂ : Expr Val Cont rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost}, (∀ p ∈ D, p.2.1 = p.2.2) →
    ∀ b ρ, FGood ρ b G → ∀ m, wp Γ Q X e₂ m → wp Γ Q X (fold b e₁) m := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro Q X hD b ρ hG m hw; dsimp only [wp] at hw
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
          exact Op.wp_mono (fun xs h => by
            obtain ⟨ys, hys, hG'⟩ := h
            exact ih _ ys hD (b + _) (fupdTup ρ b xs) hG' m hys)
            (OpRel.foldEmitCore_wp hG hargs
              (({ code := code, args := args₁ } : Op (FVal Val) ts).peekWant2 b k₁) hw)
  | roAddr _ _ _ | fnAddr _ _ _ | callInd _ _ _ _ => intro _ _ _ _ _ _ _ hw; exact False.elim hw
  | load t ha _ ih =>
    intro Q X hD b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; rcases hw with ⟨v, hv, hk⟩
    exact ⟨v, ha.fout_val hG ▸ hv,
      ih (FVal.fresh v b) v hD (b + 1) (fupd ρ b v) (hG.freshOne v) m hk⟩
  | store hv ha _ ih =>
    intro Q X hD b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; rw [ha.fout_val hG, hv.fout_val hG]
    exact ⟨hw.1, ih hD b ρ hG _ hw.2⟩
  | call f hargs _ ih =>
    intro Q X hD b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; rcases hw with ⟨P, E, hΓ, hP, hE⟩
    rw [hargs.fout_vals hG]
    exact ⟨P, E, hΓ, fun r m' hp =>
      ih (freshFVals _ r b) r hD (b + _) (fupdTup ρ b r) (hG.freshFVals r) m' (hP r m' hp), hE⟩
  | @callTable G D tbl as bs idx₁ idx₂ args₁ args₂ k₁ k₂ hidx hargs _ ih =>
    intro Q X hD b ρ hG m hw; dsimp only [wp] at hw; rcases hw with ⟨f, hf, P, E, hΓ, hP, hE⟩
    have hidxv := hidx.fout_val hG
    rw [fold_callTable]
    cases hif : idx₁.fout with
    | imm c =>
      rw [hif] at hidxv; change c = idx₂.val at hidxv; dsimp only
      cases hget : tbl.targets[c.toNat]? with
      | some f' =>
        rw [hidxv, hf] at hget; cases hget
        dsimp only [wp]; rw [hargs.fout_vals hG]
        exact ⟨P, E, hΓ, fun r m' hp =>
          ih (freshFVals _ r b) r hD (b + _) (fupdTup ρ b r) (hG.freshFVals r) m' (hP r m' hp), hE⟩
      | none =>
        rw [hidxv, hf] at hget; cases hget
    | var v =>
      rw [hif] at hidxv; dsimp only [wp]; rw [hidxv, hargs.fout_vals hG]
      exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
        ih (freshFVals _ r b) r hD (b + _) (fupdTup ρ b r) (hG.freshFVals r) m' (hP r m' hp), hE⟩
  | @stackalloc _ _ size align ts _ _ _ k₂ _ _ ihb ihk =>
    intro Q X hD b ρ hG m hw
    dsimp only [fold, wp] at hw ⊢
    refine ⟨hw.1, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone₂ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₂ res) m') →
        done res m_out := fun res m_out h => by
      obtain ⟨m', hm', hkr⟩ := h
      exact hdone res m_out ⟨m', hm',
        ihk (freshFVals ts res b) res hD (b + ts.length) (fupdTup ρ b res)
          (hG.freshFVals res) m' hkr⟩
    have hD_done : ∀ q ∈ ([⟨ts, done, done⟩] : Ctx Cont Cont), q.2.1 = q.2.2 := by
      intro q hq; rcases List.mem_singleton.1 hq with rfl; rfl
    exact ihb (FVal.fresh (t := i64) p b) p done done hD_done (b + 1) (fupd (t := i64) ρ b p)
      (hG.freshOne (t := i64) p) m_all (hw.2 p bs hal hlen m_all hm done hdone₂)
  | @jnz G D c₁ c₂ t₁ t₂ e₁ e₂ hc _ _ iht ihe =>
    intro Q X hD b ρ hG m hw; dsimp only [wp] at hw; have hcv := hc.fout_val hG; dsimp only [fold]
    cases hcf : c₁.fout with
    | imm bv =>
      rw [hcf] at hcv; cases bv
      · exact ihe hD b ρ hG m (hw.2 hcv.symm)
      · exact iht hD b ρ hG m (hw.1 hcv.symm)
    | var _ =>
      rw [hcf] at hcv; dsimp only [wp]
      exact ⟨fun h => iht hD b ρ hG m (hw.1 (hcv ▸ h)), fun h => ihe hD b ρ hG m (hw.2 (hcv ▸ h))⟩
  | jump hj hargs =>
    intro Q X hD b ρ hG m hw; have hj' := hD _ hj; dsimp only at hj'
    dsimp only [wp, fold] at hw ⊢; rw [hj', hargs.fout_vals hG]; exact hw
  | ret hvs | exit _ hvs =>
    intro Q X _ b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; rwa [hvs.fout_vals hG]
  | hlt => intro _ _ _ _ _ _ _ hw; exact hw
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro Q X hD b ρ hG m hw; dsimp only [wp, fold] at hw ⊢; intro Js hclosed
    refine ihk Js Js (tup_zip_self_eq hD Js) b ρ hG m (hw Js ?_)
    rw [closed_iff] at hclosed ⊢; intro ts i xs m' hb
    have hfold := ihb Js Js i (freshFVals ts xs b) xs (tup_zip_self_eq hD Js)
      (b + ts.length) (fupdTup ρ b xs) (hG.freshFVals xs) m' hb
    rw [← foldB_get b (b₁ Js) i xs] at hfold; exact hclosed i xs m' hfold

/-- Weakest-precondition preservation for `fold`, proved via `Wf.induct`. -/
public theorem fold_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (FVal Val) Val} {D : Ctx Cont Cont}
    {e₁ : Expr (FVal Val) Cont rs} {e₂ : Expr Val Cont rs} (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ D, p.2.1 = p.2.2) →
    ∀ b ρ, FGood ρ b G → ∀ m, wp Γ Q X e₂ m → wp Γ Q X (fold b e₁) m :=
  fold_wp_aux hwf

/-- Well-formedness preservation for `fold`, proved via `Wf.induct`. -/
public theorem fold_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (FVal V₁) (FVal V₂)} {D : Ctx L₁ L₂}
    {e₁ : Expr (FVal V₁) L₁ rs} {e₂ : Expr (FVal V₂) L₂ rs} (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂}, FRelG G' G → ∀ b, Wf G' D (fold b e₁) (fold b e₂) := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop hwk ih =>
    intro G' hG b; cases hop with | @mk sig _ code args₁ args₂ hargs =>
      rw [fold_let, fold_let, OpRel.simpAct_eq hG hargs (code := code)]
      cases ({ code := code, args := args₂ } : Op (FVal V₂) ts).simpAct with
      | some act => exact ih _ _ (hG.apply_simpAct hargs act) b
      | none =>
        have hpr := OpRel.simpProv?_rel hG hargs (code := code)
        generalize ({ code := code, args := args₁ } : Op (FVal V₁) ts).simpProv? = p₁ at hpr ⊢
        generalize ({ code := code, args := args₂ } : Op (FVal V₂) ts).simpProv? = p₂ at hpr ⊢
        cases p₁ <;> cases p₂
        · dsimp only [Op.foldEmit]; rw [OpRel.peekWant2_eq hG hargs b hwk (code := code)]
          have hstep := OpRel.foldEmitCore_rel hG hargs b
            (({ code := code, args := args₂ } : Op (FVal V₂) ts).peekWant2 b k₂) (code := code)
          generalize ({ code := code, args := args₁ } : Op (FVal V₁) ts).foldEmitCore b _ = s₁
            at hstep ⊢
          generalize ({ code := code, args := args₂ } : Op (FVal V₂) ts).foldEmitCore b _ = s₂
            at hstep ⊢
          cases hstep with | mk hop' hwrap =>
            exact .let_ hop' fun xs₁ xs₂ => ih _ _ (hwrap xs₁ xs₂) (b + _)
        · exact False.elim hpr
        · exact False.elim hpr
        · exact ih _ _ hpr b
  | roAddr sym _ ih =>
    intro _ hG b; exact .roAddr sym fun v₁ v₂ => ih _ _ (hG.freshOne v₁ v₂ b) (b + 1)
  | fnAddr sym _ ih =>
    intro _ hG b; exact .fnAddr sym fun v₁ v₂ => ih _ _ (hG.freshOne v₁ v₂ b) (b + 1)
  | load t ha _ ih =>
    intro _ hG b; exact .load t (ha.fout hG) fun v₁ v₂ => ih _ _ (hG.freshOne v₁ v₂ b) (b + 1)
  | store hv ha _ ih => intro _ hG b; exact .store (hv.fout hG) (ha.fout hG) (ih hG b)
  | call f hargs _ ih =>
    intro _ hG b
    exact .call f (TRel.fout hG hargs) fun xs₁ xs₂ => ih _ _ (hG.freshFVals xs₁ xs₂ b) (b + _)
  | @callTable G D tbl as bs idx₁ idx₂ args₁ args₂ k₁ k₂ hidx hargs _ ih =>
    intro _ hG b; rw [fold_callTable, fold_callTable]
    have h' := hidx.fout hG
    generalize idx₁.fout = o₁ at h' ⊢; generalize idx₂.fout = o₂ at h' ⊢
    cases h' with
    | var hm =>
      exact .callTable tbl (.var hm) (TRel.fout hG hargs) fun xs₁ xs₂ =>
        ih _ _ (hG.freshFVals xs₁ xs₂ b) (b + _)
    | imm c =>
      dsimp only
      cases tbl.targets[c.toNat]? with
      | some f =>
        exact .call f (TRel.fout hG hargs) fun xs₁ xs₂ =>
          ih _ _ (hG.freshFVals xs₁ xs₂ b) (b + _)
      | none => exact .hlt
  | callInd hfn hargs _ ih =>
    intro _ hG b; exact .callInd (hfn.fout hG) (TRel.fout hG hargs) fun xs₁ xs₂ =>
      ih _ _ (hG.freshFVals xs₁ xs₂ b) (b + _)
  | stackalloc size align _ _ ihb ihk =>
    intro _ hG b; dsimp only [fold]
    exact .stackalloc size align
      (fun p₁ p₂ d₁ d₂ => ihb _ _ d₁ d₂ (hG.freshOne p₁ p₂ b) (b + 1))
      (fun xs₁ xs₂ => ihk _ _ (hG.freshFVals xs₁ xs₂ b) (b + _))
  | @jnz G D c₁ c₂ t₁ t₂ e₁ e₂ hc _ _ iht ihe =>
    intro _ hG b; dsimp only [fold]
    have h' := hc.fout hG
    generalize c₁.fout = o₁ at h' ⊢; generalize c₂.fout = o₂ at h' ⊢
    cases h' with
    | var hm => exact .jnz (.var hm) (iht hG b) (ihe hG b)
    | imm bv => cases bv <;> first | exact iht hG b | exact ihe hG b
  | jump hj hargs => intro _ hG _; exact .jump hj (TRel.fout hG hargs)
  | ret hvs => intro _ hG _; exact .ret (TRel.fout hG hvs)
  | exit f hargs => intro _ hG _; exact .exit f (TRel.fout hG hargs)
  | hlt => intro _ _ _; exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro _ hG b
    refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) (fun Js₁ Js₂ => ihk Js₁ Js₂ hG b)
    rw [foldB_get, foldB_get]; exact ihb Js₁ Js₂ i _ _ (hG.freshFVals xs₁ xs₂ b) (b + _)

/-! ## Closed functions -/

public theorem Func.fold_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) : (Func.fold f).Wf := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have h0 := FRelG.freshFVals (G := []) (G' := []) (fun _ hp => nomatch hp) xs₁ xs₂ 0
  rw [List.append_nil, List.append_nil] at h0
  exact LeanQbe.T.fold_wf (hf _ _ L₁ L₂ (freshFVals as xs₁ 0) (freshFVals as xs₂ 0)) h0 as.length

/-- Folding refines function contracts: any source contract holds on `Func.fold f`. -/
public theorem Func.fold_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.fold f) xs m Q X := by
  have h0 := FGood.freshFVals (ρ := fun _ _ => default) (b := 0) (G := [])
    (fun _ hp => nomatch hp) xs
  rw [Nat.zero_add, List.append_nil] at h0
  exact LeanQbe.T.fold_wp (hf _ _ Cont Cont (freshFVals as xs 0) xs)
    (fun _ hp => nomatch hp) as.length _ h0 m h

end LeanQbe.T
