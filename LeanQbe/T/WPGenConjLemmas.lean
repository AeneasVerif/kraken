module

public import LeanQbe.T.WPGen
public import LeanQbe.T.Wf
public import LeanQbe.T.Flat
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Conjunction (`wpGen_conj_prod`), Reification Round-Trip, and Relational Simulation for `WPGen`

Proves:
* `OpCode.wp_conj`: every `OpCode` (including NaN-quantified IEEE floats and `.pair` SIMD floats)
  commutes with conjunction.
* `Func.renorm_wpGen_iff`: `reifyFunc`/`denoteFunc` round-trip preserves `wpGen` for every
  monotone `(W, S)`.
* `Func.wpGen_conj_prod`: separate `wpGen` proofs over `(W₁, S₁, Γ₁)` and `(W₂, S₂, Γ₂)` combine
  into a single product proof over `(W₁ × W₂, S₁.prod S₂, Γ₁.Prod Γ₂)` with `0` extra axioms.
* `ObsSim`, `SpecG.Sim`, `WpEnvG.Sim`, and `ObsSim.refl`: relational world simulation across
  `ObsSem` instances.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## `OpCode.wp_conj` -/

theorem floatResultWp_conj (f : Fmt) (res : Float.Model.UnpackedFloat)
    {p q : BitVec f.width → Prop} (hp : floatResultWp f res p) (hq : floatResultWp f res q) :
    floatResultWp f res (fun r => p r ∧ q r) := by
  unfold floatResultWp at hp hq ⊢
  split at hp <;> rename_i hnan <;> simp only [hnan, ↓reduceIte, Bool.false_eq_true] at hq ⊢
  · exact fun r hr => ⟨hp r hr, hq r hr⟩
  · exact ⟨hp, hq⟩

theorem liftFloatRel1_conj (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a : Val t) (p q : Val t → Prop),
      liftFloatRel1 op t a p → liftFloatRel1 op t a q →
        liftFloatRel1 op t a (fun r => p r ∧ q r)
  | .float f, _, _, _, hp, hq => floatResultWp_conj f _ hp hq
  | .pair s u, a, p, q, hp, hq =>
      liftFloatRel1_conj op s a.1 _ _ hp hq |>
        liftFloatRel1_mono op s a.1 _ _ fun r1 ⟨h1, h2⟩ =>
          liftFloatRel1_conj op u a.2 (fun r2 => p (r1, r2)) (fun r2 => q (r1, r2)) h1 h2
  | .bool, _, _, _, hp, hq => ⟨hp, hq⟩
  | .bits _, _, _, _, hp, hq => ⟨hp, hq⟩

theorem liftFloatRel2_conj (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b : Val t) (p q : Val t → Prop),
      liftFloatRel2 op t a b p → liftFloatRel2 op t a b q →
        liftFloatRel2 op t a b (fun r => p r ∧ q r)
  | .float f, _, _, _, _, hp, hq => floatResultWp_conj f _ hp hq
  | .pair s u, a, b, p, q, hp, hq =>
      liftFloatRel2_conj op s a.1 b.1 _ _ hp hq |>
        liftFloatRel2_mono op s a.1 b.1 _ _ fun r1 ⟨h1, h2⟩ =>
          liftFloatRel2_conj op u a.2 b.2 (fun r2 => p (r1, r2)) (fun r2 => q (r1, r2)) h1 h2
  | .bool, _, _, _, _, hp, hq => ⟨hp, hq⟩
  | .bits _, _, _, _, _, hp, hq => ⟨hp, hq⟩

theorem liftFloatRel3_conj (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b c : Val t) (p q : Val t → Prop),
      liftFloatRel3 op t a b c p → liftFloatRel3 op t a b c q →
        liftFloatRel3 op t a b c (fun r => p r ∧ q r)
  | .float f, _, _, _, _, _, hp, hq => floatResultWp_conj f _ hp hq
  | .pair s u, a, b, c, p, q, hp, hq =>
      liftFloatRel3_conj op s a.1 b.1 c.1 _ _ hp hq |>
        liftFloatRel3_mono op s a.1 b.1 c.1 _ _ fun r1 ⟨h1, h2⟩ =>
          liftFloatRel3_conj op u a.2 b.2 c.2 (fun r2 => p (r1, r2)) (fun r2 => q (r1, r2)) h1 h2
  | .bool, _, _, _, _, _, hp, hq => ⟨hp, hq⟩
  | .bits _, _, _, _, _, _, hp, hq => ⟨hp, hq⟩

theorem convertFloat_conj (src dst : Fmt) (b : BitVec src.width)
    {p q : BitVec dst.width → Prop} (hp : convertFloat src dst b p)
    (hq : convertFloat src dst b q) :
    convertFloat src dst b (fun r => p r ∧ q r) := by
  dsimp only [convertFloat] at hp hq ⊢
  cases h : unpackFloat src b <;> simp only [h] at hp hq ⊢
  · exact ⟨hp, hq⟩
  · exact fun r hr => ⟨hp r hr, hq r hr⟩
  · exact ⟨hp, hq⟩
  · exact ⟨hp, hq⟩

theorem convertFloatTree_conj : ∀ (s d : Ty) (a : Val s) {p q : Val d → Prop},
    convertFloatTree s d a p → convertFloatTree s d a q →
    convertFloatTree s d a (fun r => p r ∧ q r)
  | .float f, .float g, a, _, _, hp, hq => convertFloat_conj f g a hp hq
  | .pair s1 s2, .pair d1 d2, (a1, a2), _, _, hp, hq =>
    convertFloatTree_conj s1 d1 a1 hp hq |>
      convertFloatTree_mono s1 d1 a1 fun _ ⟨h1, h2⟩ =>
        convertFloatTree_conj s2 d2 a2 h1 h2
  | .bool, _, _, _, _, hp, hq | .bits _, _, _, _, _, hp, hq
  | .float _, .bool, _, _, _, hp, hq | .float _, .bits _, _, _, _, hp, hq
  | .float _, .pair _ _, _, _, _, hp, hq
  | .pair _ _, .bool, _, _, _, hp, hq | .pair _ _, .bits _, _, _, _, hp, hq
  | .pair _ _, .float _, _, _, _, hp, hq => ⟨hp, hq⟩

/-- Every `OpCode` satisfies conjunctive weakest preconditions (`wp p ∧ wp q → wp (p ∧ q)`). -/
theorem OpCode.wp_conj {sig rs : List Ty} (code : OpCode sig rs) (args : Tup Val sig)
    {p q : Tup Val rs → Prop} (hp : code.wp args p) (hq : code.wp args q) :
    code.wp args (fun r => p r ∧ q r) := by
  cases code with
  | copy _ | declassify _ | neg _ | not _ | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _
    | zext _ _ | sext _ _ | trunc _ _ | ofBool _ | unpair _ _ | bitcast _ _ _
    | shufd _ _ | vmovemask _ | splat _ _ | extractLane _ _ _
    | fneg _ | fabs _ | uitofp _ _ | sitofp _ _ | prefetch _ =>
    rcases args with ⟨a, ⟨⟩⟩
    exact ⟨hp, hq⟩
  | fsqrt t =>
    rcases args with ⟨a, ⟨⟩⟩
    exact liftFloatRel1_conj _ t a _ _ hp hq
  | fptoui f n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wp] at hp hq ⊢
    cases htr : truncToInt (unpackFloat f a) with
    | none => rw [htr] at hp hq; exact fun v => ⟨hp v, hq v⟩
    | some z =>
      rw [htr] at hp hq; dsimp only at hp hq ⊢
      by_cases hr : 0 ≤ z ∧ z < (2 ^ n : Int)
      · simp only [hr] at hp hq ⊢; exact ⟨hp, hq⟩
      · simp only [hr, ↓reduceIte] at hp hq ⊢; exact fun v => ⟨hp v, hq v⟩
  | fptosi f n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wp] at hp hq ⊢
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte] at hp hq ⊢; exact fun v => ⟨hp v, hq v⟩
    · simp only [hn, ↓reduceIte] at hp hq ⊢
      cases htr : truncToInt (unpackFloat f a) with
      | none => rw [htr] at hp hq; exact fun v => ⟨hp v, hq v⟩
      | some z =>
        rw [htr] at hp hq; dsimp only at hp hq ⊢
        by_cases hr : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int)
        · simp only [hr] at hp hq ⊢; exact ⟨hp, hq⟩
        · simp only [hr, ↓reduceIte] at hp hq ⊢; exact fun v => ⟨hp v, hq v⟩
  | fcvt f g =>
    rcases args with ⟨a, ⟨⟩⟩
    exact convertFloat_conj f g a hp hq
  | vfcvt s d =>
    rcases args with ⟨a, ⟨⟩⟩
    exact convertFloatTree_conj s d a hp hq
  | add _ | sub _ | mul _ | and _ | or _ | xor _ | shl _ | lshr _ | ashr _ | rotl _ | rotr _
    | umulw _ | smulw _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _
    | mkpair _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256msg1 | sha256msg2
    | pcmpMask _ _ | insertLane _ _ _ | perm128 _ _ | permd _ _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact ⟨hp, hq⟩
  | cmp _ _ _ h | fcmp _ _ _ h =>
    subst h
    rcases args with ⟨a, b, ⟨⟩⟩
    exact ⟨hp, hq⟩
  | udiv _ | sdiv _ | urem _ | srem _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact ⟨hp.1, hp.2, hq.2⟩
  | fadd t | fsub t | fmul t | fdiv t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact liftFloatRel2_conj _ t a b _ _ hp hq
  | ternlog _ _ | fshl _ | fshr _ | select _ | addc _ | subb _ | sha256rnds2 =>
    rcases args with ⟨a, b, c, ⟨⟩⟩
    exact ⟨hp, hq⟩
  | blend _ _ h =>
    subst h
    rcases args with ⟨a, b, c, ⟨⟩⟩
    exact ⟨hp, hq⟩
  | ffma t =>
    rcases args with ⟨a, b, c, ⟨⟩⟩
    exact liftFloatRel3_conj _ t a b c _ _ hp hq

/-! ## Reification-denotation round-trip (`Func.renorm_wpGen_iff`) -/

private theorem castTy_self_eq' {V : Ty → Type} : ∀ (t : Ty) (v : V t), castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => by dsimp only [castTy]; simp
  | .float _, _ => by dsimp only [castTy]; simp
  | .pair a b, _ => by
    dsimp only [castTy]
    cases h1 : tyDecEq a a with
    | isFalse hne => exact absurd rfl hne
    | isTrue heq1 =>
      cases h2 : tyDecEq b b with
      | isFalse hne => exact absurd rfl hne
      | isTrue heq2 =>
        have h1' : heq1 = rfl := rfl
        have h2' : heq2 = rfl := rfl
        rw [h1', h2']

private theorem castListTy_self_eq' {L : List Ty → Type} (ts : List Ty) (l : L ts) :
    castListTy ts ts l = some l := by
  dsimp only [castListTy]
  cases h : listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne
  | isTrue heq =>
    have h' : heq = rfl := rfl
    rw [h']

private def LvlMatch {α : Type} {f : α → Type}
    (look : List ((a : α) × f a) → (a : α) → Nat → Option (f a))
    (G : Ctx (fun _ => Nat) f) (vs : List ((a : α) × f a)) : Prop :=
  ∀ p ∈ G, p.2.1 < vs.length ∧ look vs p.1 (vs.length - 1 - p.2.1) = some p.2.2

private theorem lvlMatch_mono {α : Type} {f : α → Type}
    {look : List ((a : α) × f a) → (a : α) → Nat → Option (f a)}
    {G₁ G₂ : Ctx (fun _ => Nat) f} {vs : List ((a : α) × f a)}
    (hsub : ∀ p ∈ G₂, p ∈ G₁) (h : LvlMatch look G₁ vs) : LvlMatch look G₂ vs :=
  fun p hp => h p (hsub p hp)

private theorem lvlMatch_cons {α : Type} {f : α → Type}
    {look : List ((a : α) × f a) → (a : α) → Nat → Option (f a)}
    (hlook_head : ∀ a (x : f a) vs, look (⟨a, x⟩ :: vs) a 0 = some x)
    (hlook_tail : ∀ a (x : f a) vs b idx, look (⟨a, x⟩ :: vs) b (idx + 1) = look vs b idx)
    {G : Ctx (fun _ => Nat) f} {vs : List ((a : α) × f a)}
    (hvs : LvlMatch look G vs) (a : α) (x : f a) :
    LvlMatch look (⟨a, vs.length, x⟩ :: G) (⟨a, x⟩ :: vs) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · refine ⟨Nat.lt_succ_self _, ?_⟩
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self]
    exact hlook_head a x vs
  · obtain ⟨hlt, hl⟩ := hvs p hp
    dsimp only at hlt
    refine ⟨Nat.lt_succ_of_lt hlt, ?_⟩
    have hidx : (⟨a, x⟩ :: vs).length - 1 - p.2.1 = (vs.length - 1 - p.2.1) + 1 := by
      rw [List.length_cons]; omega
    rw [hidx, hlook_tail]
    exact hl

private theorem lvlMatch_pushTup {α : Type} {f : α → Type}
    {look : List ((a : α) × f a) → (a : α) → Nat → Option (f a)}
    (hlook_head : ∀ a (x : f a) vs, look (⟨a, x⟩ :: vs) a 0 = some x)
    (hlook_tail : ∀ a (x : f a) vs b idx, look (⟨a, x⟩ :: vs) b (idx + 1) = look vs b idx) :
    {as : List α} → (xs : Tup f as) → {G : Ctx (fun _ => Nat) f} →
    {vs : List ((a : α) × f a)} → LvlMatch look G vs →
    LvlMatch look (Tup.zip (Tup.levels as vs.length) xs ++ G) (pushTup xs vs)
  | [], (), _, _, hvs => by dsimp only [Tup.zip, pushTup]; simpa [List.nil_append] using hvs
  | a :: _, (x, xs), _, _, hvs => by
    have h1 := lvlMatch_cons hlook_head hlook_tail hvs a x
    have h2 := lvlMatch_pushTup hlook_head hlook_tail xs h1
    simp only [List.length_cons] at h2
    refine lvlMatch_mono (fun p hp => ?_) h2
    dsimp only [Tup.levels, Tup.zip] at hp ⊢
    simp only [List.cons_append, List.mem_append, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp | hp
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hp
    · exact Or.inr (Or.inr hp)

private theorem lvlMatch_pushTupV {V : Ty → Type} {G : Ctx K V} {vs : List ((t : Ty) × V t)}
    (hvs : LvlMatch lookupV G vs) {as : List Ty} (xs : Tup V as) :
    LvlMatch lookupV (Tup.zip (Tup.levels as vs.length) xs ++ G) (pushTup xs vs) :=
  lvlMatch_pushTup (fun t v _ => castTy_self_eq' t v) (fun _ _ _ _ _ => rfl) xs hvs

private theorem lvlMatch_pushTupL {L : List Ty → Type} {D : Ctx KL L}
    {ls : List ((ts : List Ty) × L ts)} (hls : LvlMatch lookupL D ls)
    {sig : List (List Ty)} (Js : Tup L sig) :
    LvlMatch lookupL (Tup.zip (Tup.levels sig ls.length) Js ++ D) (pushTup Js ls) :=
  lvlMatch_pushTup (fun ts l _ => castListTy_self_eq' ts l) (fun _ _ _ _ _ => rfl) Js hls

private theorem denoteArg_idxArg' {V : Ty → Type} {G : Ctx K V} {vs : List ((t : Ty) × V t)}
    (hvs : LvlMatch lookupV G vs) {t : Ty} {a₁ : Arg K t} {a₂ : Arg V t}
    (ha : ArgRel G t a₁ a₂) :
    denoteArg vs (idxArg vs.length a₁) = some a₂ := by
  cases ha with
  | var hm =>
    obtain ⟨hlt, hl⟩ := hvs _ hm
    dsimp only [idxArg]; simp only [hlt, ↓reduceIte]; dsimp only [denoteArg]; rw [hl]
  | imm _ => rfl

private theorem denoteArgs_idxArgs' {V : Ty → Type} {G : Ctx K V} {vs : List ((t : Ty) × V t)}
    (hvs : LvlMatch lookupV G vs) :
    {ts : List Ty} → {as₁ : Tup (Arg K) ts} → {as₂ : Tup (Arg V) ts} →
    TRel (ArgRel G) as₁ as₂ →
    denoteArgs vs (idxArgs vs.length as₁) = some as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs => by
    dsimp only [idxArgs, denoteArgs]; rw [denoteArg_idxArg' hvs h, denoteArgs_idxArgs' hvs hs]

private theorem denote_wpGen_iff_aux {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ : WpEnvG W} {rs : List Ty}
    {G : Ctx K Val} {D : Ctx KL (ContG W)}
    {e₁ : Expr K KL rs} {e₂ : Expr Val (ContG W) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (Q : PostG W rs) (X : XPostG W)
      (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × ContG W ts)),
    LvlMatch lookupV G vs → LvlMatch lookupL D ls → ∀ m w,
    wpGen S Γ Q X (denote Val (ContG W) (toTFlat e₁ vs.length ls.length) vs ls) m w ↔
      wpGen S Γ Q X e₂ m w := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro Q X vs ls hvs hls m w
    cases hop with
    | @mk _ _ code args₁ args₂ hargs =>
      have hda := denoteArgs_idxArgs' hvs hargs
      dsimp only [toTFlat, denote]; rw [hda]; dsimp only [wpGen, Op.wp]
      refine ⟨fun h => OpCode.wp_mono code _ (fun xs hxs => ?_) h,
              fun h => OpCode.wp_mono code _ (fun xs hxs => ?_) h⟩
      · refine hS.let_mono code _ w _ _ (fun w' hw' => ?_) hxs
        have hk := (ih (Tup.levels ts vs.length) xs Q X (pushTup xs vs) ls
          (lvlMatch_pushTupV hvs xs) hls m w').1
        rw [pushTup_length xs vs] at hk
        exact hk hw'
      · refine hS.let_mono code _ w _ _ (fun w' hw' => ?_) hxs
        have hk := (ih (Tup.levels ts vs.length) xs Q X (pushTup xs vs) ls
          (lvlMatch_pushTupV hvs xs) hls m w').2
        rw [pushTup_length xs vs] at hk
        exact hk hw'
  | roAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _
    rfl
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _
    rfl
  | load t ha _ ih =>
    intro Q X vs ls hvs hls m w
    have hda := denoteArg_idxArg' hvs ha
    dsimp only [toTFlat, denote]; rw [hda]; dsimp only [wpGen]
    have h1 := fun v => lvlMatch_cons (fun t v _ => castTy_self_eq' t v)
      (fun _ _ _ _ _ => rfl) hvs t v
    constructor
    · rintro ⟨v, hv, hk⟩
      exact ⟨v, hv, hS.load_mono t _ w _ _ (fun w' hw' =>
        (ih vs.length v Q X (⟨t, v⟩ :: vs) ls (h1 v) hls m w').1 hw') hk⟩
    · rintro ⟨v, hv, hk⟩
      exact ⟨v, hv, hS.load_mono t _ w _ _ (fun w' hw' =>
        (ih vs.length v Q X (⟨t, v⟩ :: vs) ls (h1 v) hls m w').2 hw') hk⟩
  | store hv ha _ ih =>
    intro Q X vs ls hvs hls m w
    have hdv := denoteArg_idxArg' hvs hv
    have hda := denoteArg_idxArg' hvs ha
    dsimp only [toTFlat, denote]; rw [hdv, hda]; dsimp only [wpGen]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · exact hS.store_mono _ _ w _ _ fun w' hw' => (ih Q X vs ls hvs hls _ w').1 hw'
    · exact hS.store_mono _ _ w _ _ fun w' hw' => (ih Q X vs ls hvs hls _ w').2 hw'
  | call f hargs _ ih =>
    intro Q X vs ls hvs hls m w
    have hda := denoteArgs_idxArgs' hvs hargs
    dsimp only [toTFlat, denote]; rw [hda]; dsimp only [wpGen]
    constructor
    · refine hS.call_mono f w _ _ fun w' ⟨P, E, hΓ, hP, hE⟩ => ⟨P, E, hΓ, fun r m' w'' hr => ?_, hE⟩
      have hk := (ih (Tup.levels _ vs.length) r Q X (pushTup r vs) ls
        (lvlMatch_pushTupV hvs r) hls m' w'').1
      rw [pushTup_length r vs] at hk
      exact hk (hP r m' w'' hr)
    · refine hS.call_mono f w _ _ fun w' ⟨P, E, hΓ, hP, hE⟩ => ⟨P, E, hΓ, fun r m' w'' hr => ?_, hE⟩
      have hk := (ih (Tup.levels _ vs.length) r Q X (pushTup r vs) ls
        (lvlMatch_pushTupV hvs r) hls m' w'').2
      rw [pushTup_length r vs] at hk
      exact hk (hP r m' w'' hr)
  | callTable tbl hidx hargs _ ih =>
    intro Q X vs ls hvs hls m w
    have hdi := denoteArg_idxArg' hvs hidx
    have hda := denoteArgs_idxArgs' hvs hargs
    dsimp only [toTFlat, denote]; rw [hdi, hda]; dsimp only [wpGen]
    constructor
    · rintro ⟨f, hf, hcall⟩
      refine ⟨f, hf, hS.callTable_mono tbl _ f w _ _ (fun w' ⟨P, E, hΓ, hP, hE⟩ =>
        ⟨P, E, hΓ, fun r m' w'' hr => ?_, hE⟩) hcall⟩
      have hk := (ih (Tup.levels _ vs.length) r Q X (pushTup r vs) ls
        (lvlMatch_pushTupV hvs r) hls m' w'').1
      rw [pushTup_length r vs] at hk
      exact hk (hP r m' w'' hr)
    · rintro ⟨f, hf, hcall⟩
      refine ⟨f, hf, hS.callTable_mono tbl _ f w _ _ (fun w' ⟨P, E, hΓ, hP, hE⟩ =>
        ⟨P, E, hΓ, fun r m' w'' hr => ?_, hE⟩) hcall⟩
      have hk := (ih (Tup.levels _ vs.length) r Q X (pushTup r vs) ls
        (lvlMatch_pushTupV hvs r) hls m' w'').2
      rw [pushTup_length r vs] at hk
      exact hk (hP r m' w'' hr)
  | callInd hfn hargs _ _ =>
    intro Q X vs ls hvs _ _ _
    have hdf := denoteArg_idxArg' hvs hfn
    have hda := denoteArgs_idxArgs' hvs hargs
    dsimp only [toTFlat, denote]; rw [hdf, hda]; rfl
  | @stackalloc G D size align ts body₁ body₂ k₁ k₂ _ _ ihb ihk =>
    intro Q X vs ls hvs hls m w
    dsimp only [toTFlat, denote, wpGen]
    refine and_congr_right fun _ => forall₂_congr fun p bs =>
      imp_congr_right fun _ => imp_congr_right fun _ => forall₂_congr fun m_all _ => ?_
    have hk_eq : ∀ res m' w'',
        wpGen S Γ Q X (denote Val (ContG W)
          (toTFlat (k₁ (Tup.levels ts vs.length)) (vs.length + ts.length) ls.length)
          (pushTup res vs) ls) m' w'' ↔
        wpGen S Γ Q X (k₂ res) m' w'' := by
      intro res m' w''
      have hk := ihk (Tup.levels ts vs.length) res Q X (pushTup res vs) ls
        (lvlMatch_pushTupV hvs res) hls m' w''
      rwa [pushTup_length res vs] at hk
    have hdone_iff : ∀ done : ContG W ts,
        (∀ res m_out w'', (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wpGen S Γ Q X (denote Val (ContG W) (toTFlat (k₁ (Tup.levels ts vs.length))
            (vs.length + ts.length) ls.length) (pushTup res vs) ls) m' w'') →
          done res m_out w'') ↔
        (∀ res m_out w'', (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wpGen S Γ Q X (k₂ res) m' w'') → done res m_out w'') := fun done =>
      forall₃_congr fun res m_out w'' => imp_congr_left
        (exists_congr fun m' => and_congr_right fun _ => hk_eq res m' w'')
    have hvs_p : LvlMatch lookupV (⟨i64, vs.length, p⟩ :: G) (⟨i64, p⟩ :: vs) :=
      lvlMatch_cons (fun t v _ => castTy_self_eq' t v) (fun _ _ _ _ _ => rfl) hvs i64 p
    have hls_nil : LvlMatch lookupL ([] : Ctx KL (ContG W)) [] := fun _ hp => nomatch hp
    have hls_done : ∀ done : ContG W ts, LvlMatch lookupL [⟨ts, 0, done⟩] [⟨ts, done⟩] :=
      fun done =>
        lvlMatch_cons (fun ts' l _ => castListTy_self_eq' ts' l) (fun _ _ _ _ _ => rfl)
          hls_nil ts done
    constructor
    · refine hS.stackalloc_mono size align p w _ _ fun w' hb done hdone => ?_
      have hbody := ihb vs.length p 0 done
        (fun r m_out w'' =>
          ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m' w'')
        (fun g cs xs m_out w'' =>
          (Std.ExtHashMap.sep (fun m' => X g cs xs m' w'') (region p size)) m_out)
        (⟨i64, p⟩ :: vs) [⟨ts, done⟩] hvs_p (hls_done done) m_all w'
      dsimp only [List.length_cons, List.length_nil] at hbody
      exact hbody.mp (hb done ((hdone_iff done).mpr hdone))
    · refine hS.stackalloc_mono size align p w _ _ fun w' hb done hdone => ?_
      have hbody := ihb vs.length p 0 done
        (fun r m_out w'' =>
          ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m' w'')
        (fun g cs xs m_out w'' =>
          (Std.ExtHashMap.sep (fun m' => X g cs xs m' w'') (region p size)) m_out)
        (⟨i64, p⟩ :: vs) [⟨ts, done⟩] hvs_p (hls_done done) m_all w'
      dsimp only [List.length_cons, List.length_nil] at hbody
      exact hbody.mpr (hb done ((hdone_iff done).mp hdone))
  | jnz hc _ _ iht ihe =>
    intro Q X vs ls hvs hls m w
    have hdc := denoteArg_idxArg' hvs hc
    dsimp only [toTFlat, denote]; rw [hdc]; dsimp only [wpGen]
    constructor
    · exact hS.jnz_mono _ w _ _ fun w' ⟨ht, he⟩ =>
        ⟨fun h1 => (iht Q X vs ls hvs hls m w').1 (ht h1),
         fun h0 => (ihe Q X vs ls hvs hls m w').1 (he h0)⟩
    · exact hS.jnz_mono _ w _ _ fun w' ⟨ht, he⟩ =>
        ⟨fun h1 => (iht Q X vs ls hvs hls m w').2 (ht h1),
         fun h0 => (ihe Q X vs ls hvs hls m w').2 (he h0)⟩
  | @jump G D ts j₁ j₂ args₁ args₂ hj hargs =>
    intro Q X vs ls hvs hls m w
    obtain ⟨hlt, hl⟩ := hls _ hj
    have hda := denoteArgs_idxArgs' hvs hargs
    dsimp only [toTFlat]; simp only [hlt, ↓reduceIte]; dsimp only [denote]; rw [hl, hda]
  | ret hvs' =>
    intro Q X vs _ hvs _ _ _
    have hda := denoteArgs_idxArgs' hvs hvs'
    dsimp only [toTFlat, denote]; rw [hda]
  | exit f hargs =>
    intro Q X vs _ hvs _ _ _
    have hda := denoteArgs_idxArgs' hvs hargs
    dsimp only [toTFlat, denote]; rw [hda]
  | hlt =>
    intro _ _ _ _ _ _ _ _
    rfl
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro Q X vs ls hvs hls m w
    dsimp only [toTFlat, denote, wpGen]
    refine forall_congr' fun Js => ?_
    have hcl : ClosedG S Γ Q X
        (denoteB Val (ContG W)
          (toTBlocks (b₁ (Tup.levels sig ls.length)) vs.length (ls.length + sig.length))
          vs (pushTup Js ls)) Js ↔
        ClosedG S Γ Q X (b₂ Js) Js := by
      rw [closedG_iff, closedG_iff]
      refine forall₂_congr fun ts i => forall₃_congr fun xs m' w' => ?_
      rw [denoteB_toTBlocks_get]
      have hbw := ihb (Tup.levels sig ls.length) Js i (Tup.levels ts vs.length) xs Q X
        (pushTup xs vs) (pushTup Js ls) (lvlMatch_pushTupV hvs xs)
        (lvlMatch_pushTupL hls Js) m' w'
      rw [pushTup_length xs vs, pushTup_length Js ls] at hbw
      exact imp_congr_left hbw
    have hkw := ihk (Tup.levels sig ls.length) Js Q X vs (pushTup Js ls) hvs
      (lvlMatch_pushTupL hls Js) m w
    rw [pushTup_length Js ls] at hkw
    exact imp_congr hcl hkw

private theorem denote_wpGen_iff {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ : WpEnvG W} {rs : List Ty} {Q : PostG W rs} {X : XPostG W}
    {G : Ctx K Val} {D : Ctx KL (ContG W)}
    {e₁ : Expr K KL rs} {e₂ : Expr Val (ContG W) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × ContG W ts)),
    LvlMatch lookupV G vs → LvlMatch lookupL D ls → ∀ m w,
    wpGen S Γ Q X (denote Val (ContG W) (toTFlat e₁ vs.length ls.length) vs ls) m w ↔
      wpGen S Γ Q X e₂ m w :=
  denote_wpGen_iff_aux hS hwf Q X

/-- `Func.renorm` preserves `Func.wpGen` up to logical equivalence for any monotone `ObsSem`. -/
theorem Func.renorm_wpGen_iff {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ : WpEnvG W} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs : Tup Val as} {m : Mem 64} {w : W} {Q : PostG W rs} {X : XPostG W} :
    (Func.renorm f).wpGen S Γ xs m w Q X ↔ f.wpGen S Γ xs m w Q X := by
  have hwf := hf K Val KL (ContG W) (Tup.levels as 0) xs
  have hnilV : LvlMatch lookupV ([] : Ctx K Val) [] := fun _ hp => nomatch hp
  have hnilL : LvlMatch lookupL ([] : Ctx KL (ContG W)) [] := fun _ hp => nomatch hp
  have hvs : LvlMatch lookupV (Tup.zip (Tup.levels as 0) xs) (pushTup xs []) := by
    simpa [List.append_nil] using lvlMatch_pushTupV hnilV xs
  have hd := denote_wpGen_iff hS (Γ := Γ) (Q := Q) (X := X) hwf (pushTup xs []) [] hvs hnilL m w
  simpa [Func.wpGen, Func.renorm, denoteFunc, reifyFunc, pushTup_length] using hd

/-! ## `wpGen_conj_prod` via `TFlat` denotations + Knaster-Tarski `lfpG` -/

private def diagCtxV (vs : List ((t : Ty) × Val t)) : Ctx Val Val :=
  vs.map fun ⟨t, v⟩ => ⟨t, v, v⟩

private theorem diagV_diagCtxV (vs : List ((t : Ty) × Val t)) : DiagV (diagCtxV vs) := by
  intro p hp
  obtain ⟨⟨t, v⟩, _, rfl⟩ := List.mem_map.mp hp
  rfl

private theorem ctxRel_diagCtxV : (vs : List ((t : Ty) × Val t)) → CtxRel (diagCtxV vs) vs vs
  | [] => .nil
  | ⟨_, _⟩ :: vs =>
    .cons List.mem_cons_self
      ((ctxRel_diagCtxV vs).mono fun _ hp => List.mem_cons_of_mem _ hp)

private def diagCtxL {W : Type} (ls : List ((ts : List Ty) × ContG W ts)) :
    Ctx (ContG W) (ContG W) :=
  ls.map fun ⟨ts, l⟩ => ⟨ts, l, l⟩

private theorem monoDG_diagCtxL {W : Type} :
    (ls : List ((ts : List Ty) × ContG W ts)) → MonoDG (diagCtxL ls)
  | [] => MonoDG.nil
  | ⟨ts, l⟩ :: ls =>
    (monoDG_zip_self (sig := [ts]) (l, ())).append (monoDG_diagCtxL ls)

private theorem ctxRel_diagCtxL {W : Type} :
    (ls : List ((ts : List Ty) × ContG W ts)) → CtxRel (diagCtxL ls) ls ls
  | [] => .nil
  | ⟨_, _⟩ :: ls =>
    .cons List.mem_cons_self
      ((ctxRel_diagCtxL ls).mono fun _ hp => List.mem_cons_of_mem _ hp)

/-- Three-way label environment relation for `denote_conj_prod`. -/
private inductive ConjLs {W₁ W₂ : Type} :
    List ((ts : List Ty) × ContG W₁ ts) →
    List ((ts : List Ty) × ContG W₂ ts) →
    List ((ts : List Ty) × ContG (W₁ × W₂) ts) → Prop
  | nil : ConjLs [] [] []
  | cons {ts : List Ty} {j₁ : ContG W₁ ts} {j₂ : ContG W₂ ts} {j₁₂ : ContG (W₁ × W₂) ts}
      {ls₁ ls₂ ls₁₂} :
      (∀ xs m w₁ w₂, j₁ xs m w₁ → j₂ xs m w₂ → j₁₂ xs m (w₁, w₂)) →
      ConjLs ls₁ ls₂ ls₁₂ →
      ConjLs (⟨ts, j₁⟩ :: ls₁) (⟨ts, j₂⟩ :: ls₂) (⟨ts, j₁₂⟩ :: ls₁₂)

private theorem conjLs_pushTup {W₁ W₂ : Type} :
    {sig : List (List Ty)} → (Js₁ : Tup (ContG W₁) sig) → (Js₂ : Tup (ContG W₂) sig) →
    (Js : Tup (ContG (W₁ × W₂)) sig) →
    (∀ ts (i : Member ts sig) xs m w₁ w₂,
      Js₁.get i xs m w₁ → Js₂.get i xs m w₂ → Js.get i xs m (w₁, w₂)) →
    {ls₁ ls₂ ls₁₂ : _} → ConjLs ls₁ ls₂ ls₁₂ →
    ConjLs (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) (pushTup Js ls₁₂)
  | [], (), (), (), _, _, _, _, hls => hls
  | _ :: _, (_, js₁), (_, js₂), (_, js), hJ, _, _, _, hls =>
    conjLs_pushTup js₁ js₂ js (fun ts i => hJ ts (.there i))
      (.cons (hJ _ .here) hls)

private theorem lookupL_conjLs {W₁ W₂ : Type}
    {ls₁ : List ((ts : List Ty) × ContG W₁ ts)}
    {ls₂ : List ((ts : List Ty) × ContG W₂ ts)}
    {ls₁₂ : List ((ts : List Ty) × ContG (W₁ × W₂) ts)}
    (h : ConjLs ls₁ ls₂ ls₁₂) (ts : List Ty) (idx : Nat) :
    match lookupL ls₁ ts idx, lookupL ls₂ ts idx, lookupL ls₁₂ ts idx with
    | some j₁, some j₂, some j₁₂ =>
      ∀ xs m w₁ w₂, j₁ xs m w₁ → j₂ xs m w₂ → j₁₂ xs m (w₁, w₂)
    | none, none, none => True
    | _, _, _ => False := by
  induction h generalizing idx with
  | nil => cases idx <;> trivial
  | @cons us _ _ _ _ _ _ hj _ ih =>
    cases idx with
    | zero =>
      dsimp only [lookupL, listGet?, castListTy]
      cases listTyDecEq us ts with
      | isFalse _ => trivial
      | isTrue heq => subst heq; exact hj
    | succ idx =>
      dsimp only [lookupL, listGet?]
      exact ih idx

mutual

private theorem denote_conj_prod {W₁ W₂ : Type} {S₁ : ObsSem W₁} {S₂ : ObsSem W₂}
    (hS₁ : S₁.Mono) (hS₂ : S₂.Mono) {Γ₁ : WpEnvG W₁} {Γ₂ : WpEnvG W₂} {rs : List Ty} :
    (tf : TFlat rs) →
    {Q₁ : PostG W₁ rs} → {Q₂ : PostG W₂ rs} → {X₁ : XPostG W₁} → {X₂ : XPostG W₂} →
    {Q : PostG (W₁ × W₂) rs} → {X : XPostG (W₁ × W₂)} →
    (∀ vs m w₁ w₂, Q₁ vs m w₁ → Q₂ vs m w₂ → Q vs m (w₁, w₂)) →
    (∀ f cs xs m w₁ w₂, X₁ f cs xs m w₁ → X₂ f cs xs m w₂ → X f cs xs m (w₁, w₂)) →
    (vs : List ((t : Ty) × Val t)) →
    {ls₁ : List ((ts : List Ty) × ContG W₁ ts)} →
    {ls₂ : List ((ts : List Ty) × ContG W₂ ts)} →
    {ls₁₂ : List ((ts : List Ty) × ContG (W₁ × W₂) ts)} →
    ConjLs ls₁ ls₂ ls₁₂ →
    ∀ m w₁ w₂,
      wpGen S₁ Γ₁ Q₁ X₁ (denote Val (ContG W₁) tf vs ls₁) m w₁ →
      wpGen S₂ Γ₂ Q₂ X₂ (denote Val (ContG W₂) tf vs ls₂) m w₂ →
      wpGen (S₁.prod S₂) (Γ₁.Prod Γ₂) Q X (denote Val (ContG (W₁ × W₂)) tf vs ls₁₂) m (w₁, w₂)
  | .let_ op k, _, _, _, _, _, _, hQ, hX, vs, _, _, _, hls, m, w₁, w₂, h₁, h₂ => by
    dsimp only [denote] at h₁ h₂ ⊢
    cases hda : denoteArgs vs op.args <;> simp only [hda] at h₁ h₂ ⊢
    · exact ⟨h₁, h₂⟩
    · dsimp only [wpGen, Op.wp, ObsSem.prod] at h₁ h₂ ⊢
      refine OpCode.wp_mono op.code _ (fun r ⟨hr₁, hr₂⟩ => ?_)
        (OpCode.wp_conj op.code _ h₁ h₂)
      exact hS₁.let_mono op.code _ w₁ _ _ (fun w₁' hw₁' =>
        hS₂.let_mono op.code _ w₂ _ _ (fun w₂' hw₂' =>
          denote_conj_prod hS₁ hS₂ k hQ hX (pushTup r vs) hls m w₁' w₂' hw₁' hw₂') hr₂) hr₁
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | .load t a k, _, _, _, _, _, _, hQ, hX, vs, _, _, _, hls, m, w₁, w₂, h₁, h₂ => by
    dsimp only [denote] at h₁ h₂ ⊢
    cases hda : denoteArg vs a <;> simp only [hda] at h₁ h₂ ⊢
    · exact ⟨h₁, h₂⟩
    · rcases h₁ with ⟨v₁, hv₁, hs₁⟩
      rcases h₂ with ⟨v₂, hv₂, hs₂⟩
      have hv : v₁ = v₂ := Option.some.inj (hv₁.symm.trans hv₂)
      subst hv
      exact ⟨v₁, hv₁, hS₁.load_mono t _ w₁ _ _ (fun w₁' hw₁' =>
        hS₂.load_mono t _ w₂ _ _ (fun w₂' hw₂' =>
          denote_conj_prod hS₁ hS₂ k hQ hX (⟨t, v₁⟩ :: vs) hls m w₁' w₂' hw₁' hw₂') hs₂) hs₁⟩
  | .store v a k, _, _, _, _, _, _, hQ, hX, vs, _, _, _, hls, m, w₁, w₂, h₁, h₂ => by
    dsimp only [denote] at h₁ h₂ ⊢
    cases hdv : denoteArg vs v <;> cases hda : denoteArg vs a <;>
      simp only [hdv, hda] at h₁ h₂ ⊢
    · exact ⟨h₁, h₂⟩
    · exact ⟨h₁, h₂⟩
    · exact ⟨h₁, h₂⟩
    · rcases h₁ with ⟨hok, hs₁⟩
      rcases h₂ with ⟨_, hs₂⟩
      exact ⟨hok, hS₁.store_mono _ _ w₁ _ _ (fun w₁' hw₁' =>
        hS₂.store_mono _ _ w₂ _ _ (fun w₂' hw₂' =>
          denote_conj_prod hS₁ hS₂ k hQ hX vs hls _ w₁' w₂' hw₁' hw₂') hs₂) hs₁⟩
  | .call f bs args k _, _, _, _, _, _, _, hQ, hX, vs, _, _, _, hls, m, w₁, w₂, h₁, h₂ => by
    dsimp only [denote] at h₁ h₂ ⊢
    cases hda : denoteArgs vs args <;> simp only [hda] at h₁ h₂ ⊢
    · exact ⟨h₁, h₂⟩
    · dsimp only [wpGen, ObsSem.prod, WpEnvG.Prod, SpecG.Prod] at h₁ h₂ ⊢
      refine hS₁.call_mono f w₁ _ _ (fun w₁' ⟨P₁, E₁, hsp₁, hk₁, hex₁⟩ => ?_) h₁
      refine hS₂.call_mono f w₂ _ _ (fun w₂' ⟨P₂, E₂, hsp₂, hk₂, hex₂⟩ => ?_) h₂
      refine ⟨PostG.Prod P₁ P₂, XPostG.Prod E₁ E₂,
        ⟨P₁, P₂, E₁, E₂, hsp₁, hsp₂,
          fun _ _ _ _ hp₁ hp₂ => ⟨hp₁, hp₂⟩,
          fun _ _ _ _ _ _ he₁ he₂ => ⟨he₁, he₂⟩⟩,
        fun r m' ⟨w₁'', w₂''⟩ ⟨hp₁, hp₂⟩ =>
          denote_conj_prod hS₁ hS₂ k hQ hX (pushTup r vs) hls m' w₁'' w₂''
            (hk₁ r m' w₁'' hp₁) (hk₂ r m' w₂'' hp₂),
        fun g cs xs m' ⟨w₁'', w₂''⟩ ⟨he₁, he₂⟩ =>
          hX g cs xs m' w₁'' w₂'' (hex₁ g cs xs m' w₁'' he₁) (hex₂ g cs xs m' w₂'' he₂)⟩
  | .callTable tbl bs idx args k, _, _, _, _, _, _, hQ, hX, vs, _, _, _, hls, m, w₁, w₂,
      h₁, h₂ => by
    dsimp only [denote] at h₁ h₂ ⊢
    cases hdi : denoteArg vs idx <;> cases hda : denoteArgs vs args <;>
      simp only [hdi, hda] at h₁ h₂ ⊢
    · exact ⟨h₁, h₂⟩
    · exact ⟨h₁, h₂⟩
    · exact ⟨h₁, h₂⟩
    · dsimp only [wpGen, ObsSem.prod, WpEnvG.Prod, SpecG.Prod] at h₁ h₂ ⊢
      rcases h₁ with ⟨f₁, hf₁, hc₁⟩
      rcases h₂ with ⟨f₂, hf₂, hc₂⟩
      rw [hf₁] at hf₂; cases hf₂
      refine ⟨f₁, hf₁, ?_⟩
      refine hS₁.callTable_mono tbl _ f₁ w₁ _ _ (fun w₁' ⟨P₁, E₁, hsp₁, hk₁, hex₁⟩ => ?_) hc₁
      refine hS₂.callTable_mono tbl _ f₁ w₂ _ _ (fun w₂' ⟨P₂, E₂, hsp₂, hk₂, hex₂⟩ => ?_) hc₂
      refine ⟨PostG.Prod P₁ P₂, XPostG.Prod E₁ E₂,
        ⟨P₁, P₂, E₁, E₂, hsp₁, hsp₂,
          fun _ _ _ _ hp₁ hp₂ => ⟨hp₁, hp₂⟩,
          fun _ _ _ _ _ _ he₁ he₂ => ⟨he₁, he₂⟩⟩,
        fun r m' ⟨w₁'', w₂''⟩ ⟨hp₁, hp₂⟩ =>
          denote_conj_prod hS₁ hS₂ k hQ hX (pushTup r vs) hls m' w₁'' w₂''
            (hk₁ r m' w₁'' hp₁) (hk₂ r m' w₂'' hp₂),
        fun g cs xs m' ⟨w₁'', w₂''⟩ ⟨he₁, he₂⟩ =>
          hX g cs xs m' w₁'' w₂'' (hex₁ g cs xs m' w₁'' he₁) (hex₂ g cs xs m' w₂'' he₂)⟩
  | .callInd fn _ args _, _, _, _, _, _, _, _, _, vs, _, _, _, _, _, _, _, h₁, h₂ => by
    dsimp only [denote] at h₁ h₂ ⊢
    cases hdf : denoteArg vs fn <;> cases hda : denoteArgs vs args <;>
      simp only [hdf, hda] at h₁ h₂ ⊢ <;> exact ⟨h₁, h₂⟩
  | .stackalloc size align ts body k, Q₁, Q₂, X₁, X₂, Q, X, hQ, hX,
      vs, ls₁, ls₂, ls₁₂, hls, m, w₁, w₂, h₁, h₂ => by
    dsimp only [denote, wpGen, ObsSem.prod] at h₁ h₂ ⊢
    refine ⟨h₁.1, fun p bs hal hlen m_all hm => ?_⟩
    refine hS₁.stackalloc_mono size align p w₁ _ _ (fun w₁' hb₁ => ?_)
      (h₁.2 p bs hal hlen m_all hm)
    refine hS₂.stackalloc_mono size align p w₂ _ _ (fun w₂' hb₂ done hdone => ?_)
      (h₂.2 p bs hal hlen m_all hm)
    let done₁ : ContG W₁ ts := fun res m_out w₁'' =>
      ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
        wpGen S₁ Γ₁ Q₁ X₁ (denote Val (ContG W₁) k (pushTup res vs) ls₁) m' w₁''
    let done₂ : ContG W₂ ts := fun res m_out w₂'' =>
      ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
        wpGen S₂ Γ₂ Q₂ X₂ (denote Val (ContG W₂) k (pushTup res vs) ls₂) m' w₂''
    have hdone_rel : ∀ res m_out w₁'' w₂'',
        done₁ res m_out w₁'' → done₂ res m_out w₂'' → done res m_out (w₁'', w₂'') := by
      rintro res m_out w₁'' w₂'' ⟨m₁', hm₁', hkr₁⟩ ⟨m₂', hm₂', hkr₂⟩
      obtain ⟨a, b, hu, hi, ⟨ha₁, ha₂⟩, hreg⟩ := sep_iff.mp (sep_region_unique hm₁' hm₂')
      exact hdone res m_out (w₁'', w₂'') ⟨a, sep_iff.mpr ⟨a, b, hu, hi, rfl, hreg⟩,
        denote_conj_prod hS₁ hS₂ k hQ hX (pushTup res vs) hls a w₁'' w₂''
          (ha₁ ▸ hkr₁) (ha₂ ▸ hkr₂)⟩
    have hQ_rel : ∀ r m_out w₁'' w₂'',
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q₁ r m' w₁'') →
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q₂ r m' w₂'') →
        ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m' (w₁'', w₂'') := by
      rintro r m_out w₁'' w₂'' ⟨m₁', hm₁', hq₁⟩ ⟨m₂', hm₂', hq₂⟩
      obtain ⟨a, b, hu, hi, ⟨ha₁, ha₂⟩, hreg⟩ := sep_iff.mp (sep_region_unique hm₁' hm₂')
      exact ⟨a, sep_iff.mpr ⟨a, b, hu, hi, rfl, hreg⟩,
        hQ r a w₁'' w₂'' (ha₁ ▸ hq₁) (ha₂ ▸ hq₂)⟩
    have hX_rel : ∀ g cs xs m_out w₁'' w₂'',
        (Std.ExtHashMap.sep (fun m' => X₁ g cs xs m' w₁'') (region p size)) m_out →
        (Std.ExtHashMap.sep (fun m' => X₂ g cs xs m' w₂'') (region p size)) m_out →
        (Std.ExtHashMap.sep (fun m' => X g cs xs m' (w₁'', w₂'')) (region p size)) m_out :=
      fun g cs xs _ w₁'' w₂'' hx₁ hx₂ =>
        Std.ExtHashMap.sep_mono (fun m' h12 => hX g cs xs m' w₁'' w₂'' h12.1 h12.2)
          (fun _ hr => hr) (sep_region_unique hx₁ hx₂)
    exact denote_conj_prod hS₁ hS₂ body hQ_rel hX_rel (⟨i64, p⟩ :: vs)
      (.cons hdone_rel .nil) m_all w₁' w₂'
      (hb₁ done₁ fun _ _ _ h => h) (hb₂ done₂ fun _ _ _ h => h)
  | .jnz c t e, _, _, _, _, _, _, hQ, hX, vs, _, _, _, hls, m, w₁, w₂, h₁, h₂ => by
    dsimp only [denote] at h₁ h₂ ⊢
    cases hdc : denoteArg vs c <;> simp only [hdc] at h₁ h₂ ⊢
    · exact ⟨h₁, h₂⟩
    · dsimp only [wpGen, ObsSem.prod] at h₁ h₂ ⊢
      exact hS₁.jnz_mono _ w₁ _ _ (fun w₁' ⟨ht₁, he₁⟩ =>
        hS₂.jnz_mono _ w₂ _ _ (fun w₂' ⟨ht₂, he₂⟩ =>
          ⟨fun hc1 => denote_conj_prod hS₁ hS₂ t hQ hX vs hls m w₁' w₂' (ht₁ hc1) (ht₂ hc1),
           fun hc0 => denote_conj_prod hS₁ hS₂ e hQ hX vs hls m w₁' w₂' (he₁ hc0) (he₂ hc0)⟩) h₂) h₁
  | .jump (ts := ts) j args, _, _, _, _, _, _, _, _, vs, ls₁, ls₂, ls₁₂, hls, m, w₁, w₂,
      h₁, h₂ => by
    have hlk := lookupL_conjLs hls ts j
    dsimp only [denote] at h₁ h₂ ⊢
    cases e₁ : lookupL ls₁ ts j <;> cases e₂ : lookupL ls₂ ts j <;>
      cases e₁₂ : lookupL ls₁₂ ts j <;> rw [e₁, e₂, e₁₂] at hlk <;>
      rw [e₁] at h₁ <;> rw [e₂] at h₂ <;>
      try exact False.elim hlk
    · exact ⟨h₁, h₂⟩
    · cases hda : denoteArgs vs args <;> simp only [hda] at h₁ h₂ ⊢
      · exact ⟨h₁, h₂⟩
      · dsimp only [wpGen, ObsSem.prod] at h₁ h₂ ⊢
        exact hS₁.jump_mono w₁ _ _ (fun w₁' hj₁ =>
          hS₂.jump_mono w₂ _ _ (fun w₂' hj₂ => hlk _ m w₁' w₂' hj₁ hj₂) h₂) h₁
  | .ret vs', _, _, _, _, _, _, hQ, _, vs, _, _, _, _, m, w₁, w₂, h₁, h₂ => by
    dsimp only [denote] at h₁ h₂ ⊢
    cases hda : denoteArgs vs vs' <;> simp only [hda] at h₁ h₂ ⊢
    · exact ⟨h₁, h₂⟩
    · dsimp only [wpGen, ObsSem.prod] at h₁ h₂ ⊢
      exact hS₁.ret_mono w₁ _ _ (fun w₁' hq₁ =>
        hS₂.ret_mono w₂ _ _ (fun w₂' hq₂ => hQ _ m w₁' w₂' hq₁ hq₂) h₂) h₁
  | .exit f args, _, _, _, _, _, _, _, hX, vs, _, _, _, _, m, w₁, w₂, h₁, h₂ => by
    dsimp only [denote] at h₁ h₂ ⊢
    cases hda : denoteArgs vs args <;> simp only [hda] at h₁ h₂ ⊢
    · exact ⟨h₁, h₂⟩
    · dsimp only [wpGen, ObsSem.prod] at h₁ h₂ ⊢
      exact hS₁.exit_mono f w₁ _ _ (fun w₁' hx₁ =>
        hS₂.exit_mono f w₂ _ _ (fun w₂' hx₂ => hX f _ _ m w₁' w₂' hx₁ hx₂) h₂) h₁
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | .group (sig := sig) bodies k, Q₁, Q₂, X₁, X₂, Q, X, hQ, hX,
      vs, ls₁, ls₂, ls₁₂, hls, m, w₁, w₂, h₁, h₂ => by
    dsimp only [denote, wpGen] at h₁ h₂ ⊢
    intro Js hcl
    let bodies₂ : Tup (ContG W₂) sig → Blocks Val (ContG W₂) rs sig :=
      fun Js₂ => denoteB Val (ContG W₂) bodies vs (pushTup Js₂ ls₂)
    have hwfB₂ : ∀ Ja Jb, WfB (diagCtxV vs) (Tup.zip Ja Jb ++ diagCtxL ls₂)
        (bodies₂ Ja) (bodies₂ Jb) := fun Ja Jb =>
      denoteB_wf bodies (ctxRel_diagCtxV vs) (ctxRel_pushTup Ja Jb (ctxRel_diagCtxL ls₂))
    let Js₂ := lfpG S₂ Γ₂ Q₂ X₂ bodies₂
    have hcl₂ : ClosedG S₂ Γ₂ Q₂ X₂ (bodies₂ Js₂) Js₂ :=
      lfpG_closed hS₂ Γ₂ Q₂ X₂ (diagV_diagCtxV vs) (monoDG_diagCtxL ls₂) hwfB₂
    let Js₁ : Tup (ContG W₁) sig :=
      Tup.ofMember sig fun i xs m' w₁' =>
        ∀ w₂', Js₂.get i xs m' w₂' → Js.get i xs m' (w₁', w₂')
    have hJrel : ∀ ts (i : Member ts sig) xs m' w₁' w₂',
        Js₁.get i xs m' w₁' → Js₂.get i xs m' w₂' → Js.get i xs m' (w₁', w₂') := by
      intro ts i xs m' w₁' w₂' hj₁ hj₂
      rw [Tup.get_ofMember] at hj₁
      exact hj₁ w₂' hj₂
    have hls' : ConjLs (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) (pushTup Js ls₁₂) :=
      conjLs_pushTup Js₁ Js₂ Js hJrel hls
    have hcl₁ : ClosedG S₁ Γ₁ Q₁ X₁ (denoteB Val (ContG W₁) bodies vs (pushTup Js₁ ls₁)) Js₁ := by
      rw [closedG_iff]
      intro ts i xs m' w₁' hb₁
      rw [Tup.get_ofMember]
      intro w₂' hj₂
      have hb₂ : wpGen S₂ Γ₂ Q₂ X₂ ((bodies₂ Js₂).get i xs) m' w₂' :=
        lfpG_unfold hS₂ Γ₂ Q₂ X₂ (diagV_diagCtxV vs) (monoDG_diagCtxL ls₂) hwfB₂ i xs m' w₂' hj₂
      have hb₁₂ := denoteB_get_conj_prod hS₁ hS₂ bodies hQ hX i vs hls' xs m' w₁' w₂' hb₁ hb₂
      exact (closedG_iff (S₁.prod S₂) (Γ₁.Prod Γ₂) Q X _ Js).mp hcl ts i xs m' (w₁', w₂') hb₁₂
    exact denote_conj_prod hS₁ hS₂ k hQ hX vs hls' m w₁ w₂ (h₁ Js₁ hcl₁) (h₂ Js₂ hcl₂)

private theorem denoteB_get_conj_prod {W₁ W₂ : Type} {S₁ : ObsSem W₁} {S₂ : ObsSem W₂}
    (hS₁ : S₁.Mono) (hS₂ : S₂.Mono) {Γ₁ : WpEnvG W₁} {Γ₂ : WpEnvG W₂} {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    {Q₁ : PostG W₁ rs} → {Q₂ : PostG W₂ rs} → {X₁ : XPostG W₁} → {X₂ : XPostG W₂} →
    {Q : PostG (W₁ × W₂) rs} → {X : XPostG (W₁ × W₂)} →
    (∀ vs m w₁ w₂, Q₁ vs m w₁ → Q₂ vs m w₂ → Q vs m (w₁, w₂)) →
    (∀ f cs xs m w₁ w₂, X₁ f cs xs m w₁ → X₂ f cs xs m w₂ → X f cs xs m (w₁, w₂)) →
    {ts : List Ty} → (i : Member ts sig) →
    (vs : List ((t : Ty) × Val t)) →
    {ls₁ : List ((ts : List Ty) × ContG W₁ ts)} →
    {ls₂ : List ((ts : List Ty) × ContG W₂ ts)} →
    {ls₁₂ : List ((ts : List Ty) × ContG (W₁ × W₂) ts)} →
    ConjLs ls₁ ls₂ ls₁₂ →
    (xs : Tup Val ts) → ∀ m w₁ w₂,
      wpGen S₁ Γ₁ Q₁ X₁ ((denoteB Val (ContG W₁) tb vs ls₁).get i xs) m w₁ →
      wpGen S₂ Γ₂ Q₂ X₂ ((denoteB Val (ContG W₂) tb vs ls₂).get i xs) m w₂ →
      wpGen (S₁.prod S₂) (Γ₁.Prod Γ₂) Q X
        ((denoteB Val (ContG (W₁ × W₂)) tb vs ls₁₂).get i xs) m (w₁, w₂)
  | _ :: _, .cons b _, _, _, _, _, _, _, hQ, hX, _, .here, vs, _, _, _, hls, xs, m, w₁, w₂,
      h₁, h₂ =>
    denote_conj_prod hS₁ hS₂ b hQ hX (pushTup xs vs) hls m w₁ w₂ h₁ h₂
  | _ :: _, .cons _ bs, _, _, _, _, _, _, hQ, hX, _, .there i, vs, _, _, _, hls, xs, m, w₁, w₂,
      h₁, h₂ =>
    denoteB_get_conj_prod hS₁ hS₂ bs hQ hX i vs hls xs m w₁ w₂ h₁ h₂

end

/-- Modular per-theorem conjunction (`wpGen_conj_prod`): combine two separate `Func.wpGen`
derivations over `(W₁, S₁, Γ₁)` and `(W₂, S₂, Γ₂)` into a single derivation over
`(W₁ × W₂, S₁.prod S₂, Γ₁.Prod Γ₂)`. -/
theorem Func.wpGen_conj_prod {W₁ W₂ : Type} {S₁ : ObsSem W₁} {S₂ : ObsSem W₂}
    (hS₁ : S₁.Mono) (hS₂ : S₂.Mono) {Γ₁ : WpEnvG W₁} {Γ₂ : WpEnvG W₂}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {w₁ : W₁} {w₂ : W₂}
    {Q₁ : PostG W₁ rs} {Q₂ : PostG W₂ rs} {X₁ : XPostG W₁} {X₂ : XPostG W₂}
    (h₁ : f.wpGen S₁ Γ₁ args m w₁ Q₁ X₁)
    (h₂ : f.wpGen S₂ Γ₂ args m w₂ Q₂ X₂) :
    f.wpGen (S₁.prod S₂) (Γ₁.Prod Γ₂) args m (w₁, w₂) (PostG.Prod Q₁ Q₂) (XPostG.Prod X₁ X₂) := by
  have hS₁₂ := ObsSem.prod_mono hS₁ hS₂
  rw [← Func.renorm_wpGen_iff hS₁₂ hf]
  have hr₁ := (Func.renorm_wpGen_iff hS₁ hf).mpr h₁
  have hr₂ := (Func.renorm_wpGen_iff hS₂ hf).mpr h₂
  exact denote_conj_prod hS₁ hS₂ (reifyFunc f)
    (fun _ _ _ _ hp₁ hp₂ => ⟨hp₁, hp₂⟩)
    (fun _ _ _ _ _ _ he₁ he₂ => ⟨he₁, he₂⟩)
    (pushTup args []) .nil m w₁ w₂ hr₁ hr₂

/-! ## Relational simulation `ObsSim` across worlds -/

/-- Hook-by-hook relational simulation between `S₁ : ObsSem W₁` and `S₂ : ObsSem W₂`. -/
structure ObsSim {W₁ W₂ : Type} (S₁ : ObsSem W₁) (S₂ : ObsSem W₂) (γ : W₁ → W₂ → Prop) : Prop where
  mono₁ : S₁.Mono
  mono₂ : S₂.Mono
  sim_let : ∀ {sig rs : List Ty} (c : OpCode sig rs) args w₁ w₂ (k₁ : W₁ → Prop),
    γ w₁ w₂ → S₁.onLet c args w₁ k₁ →
      S₂.onLet c args w₂ fun w₂' => ∃ w₁', k₁ w₁' ∧ γ w₁' w₂'
  sim_load : ∀ t a w₁ w₂ (k₁ : W₁ → Prop),
    γ w₁ w₂ → S₁.onLoad t a w₁ k₁ →
      S₂.onLoad t a w₂ fun w₂' => ∃ w₁', k₁ w₁' ∧ γ w₁' w₂'
  sim_store : ∀ {t : Ty} a (v : Val t) w₁ w₂ (k₁ : W₁ → Prop),
    γ w₁ w₂ → S₁.onStore a v w₁ k₁ →
      S₂.onStore a v w₂ fun w₂' => ∃ w₁', k₁ w₁' ∧ γ w₁' w₂'
  sim_jnz : ∀ b w₁ w₂ (k₁ : W₁ → Prop),
    γ w₁ w₂ → S₁.onJnz b w₁ k₁ →
      S₂.onJnz b w₂ fun w₂' => ∃ w₁', k₁ w₁' ∧ γ w₁' w₂'
  sim_jump : ∀ w₁ w₂ (k₁ : W₁ → Prop),
    γ w₁ w₂ → S₁.onJump w₁ k₁ →
      S₂.onJump w₂ fun w₂' => ∃ w₁', k₁ w₁' ∧ γ w₁' w₂'
  sim_call : ∀ f w₁ w₂ (k₁ : W₁ → Prop),
    γ w₁ w₂ → S₁.onCall f w₁ k₁ →
      S₂.onCall f w₂ fun w₂' => ∃ w₁', k₁ w₁' ∧ γ w₁' w₂'
  sim_callTable : ∀ tbl idx f w₁ w₂ (k₁ : W₁ → Prop),
    γ w₁ w₂ → S₁.onCallTable tbl idx f w₁ k₁ →
      S₂.onCallTable tbl idx f w₂ fun w₂' => ∃ w₁', k₁ w₁' ∧ γ w₁' w₂'
  sim_ret : ∀ w₁ w₂ (k₁ : W₁ → Prop),
    γ w₁ w₂ → S₁.onRet w₁ k₁ →
      S₂.onRet w₂ fun w₂' => ∃ w₁', k₁ w₁' ∧ γ w₁' w₂'
  sim_exit : ∀ f w₁ w₂ (k₁ : W₁ → Prop),
    γ w₁ w₂ → S₁.onExit f w₁ k₁ →
      S₂.onExit f w₂ fun w₂' => ∃ w₁', k₁ w₁' ∧ γ w₁' w₂'
  sim_hlt : ∀ w₁ w₂, γ w₁ w₂ → S₁.onHlt w₁ → S₂.onHlt w₂

/-- Push a postcondition `Q : PostG W₁ rs` forward along relation `γ : W₁ → W₂ → Prop`. -/
def PostG.push {W₁ W₂ : Type} {rs : List Ty} (γ : W₁ → W₂ → Prop) (Q : PostG W₁ rs) :
    PostG W₂ rs :=
  fun vs m w₂ => ∃ w₁, Q vs m w₁ ∧ γ w₁ w₂

/-- Push an exit postcondition `X : XPostG W₁` forward along `γ : W₁ → W₂ → Prop`. -/
def XPostG.push {W₁ W₂ : Type} (γ : W₁ → W₂ → Prop) (X : XPostG W₁) : XPostG W₂ :=
  fun f cs xs m w₂ => ∃ w₁, X f cs xs m w₁ ∧ γ w₁ w₂

/-- Relational simulation between two `SpecG` procedure contracts. -/
def SpecG.Sim {W₁ W₂ : Type} {as bs : List Ty} (γ : W₁ → W₂ → Prop)
    (sp₁ : SpecG W₁ as bs) (sp₂ : SpecG W₂ as bs) : Prop :=
  ∀ args m w₁ w₂ Q X, γ w₁ w₂ → sp₁ args m w₁ Q X → sp₂ args m w₂ (Q.push γ) (X.push γ)

/-- Pointwise relational simulation between two `WpEnvG` environments. -/
def WpEnvG.Sim {W₁ W₂ : Type} (γ : W₁ → W₂ → Prop) (Γ₁ : WpEnvG W₁) (Γ₂ : WpEnvG W₂) : Prop :=
  ∀ f as bs, SpecG.Sim γ (Γ₁.call f as bs) (Γ₂.call f as bs)

theorem ObsSim.refl {W : Type} {S : ObsSem W} (hS : S.Mono) : ObsSim S S Eq where
  mono₁ := hS
  mono₂ := hS
  sim_let c args _ _ _ hγ hk := hγ ▸ hS.let_mono c args _ _ _ (fun w' hw' => ⟨w', hw', rfl⟩) hk
  sim_load t a _ _ _ hγ hk := hγ ▸ hS.load_mono t a _ _ _ (fun w' hw' => ⟨w', hw', rfl⟩) hk
  sim_store a v _ _ _ hγ hk := hγ ▸ hS.store_mono a v _ _ _ (fun w' hw' => ⟨w', hw', rfl⟩) hk
  sim_jnz b _ _ _ hγ hk := hγ ▸ hS.jnz_mono b _ _ _ (fun w' hw' => ⟨w', hw', rfl⟩) hk
  sim_jump _ _ _ hγ hk := hγ ▸ hS.jump_mono _ _ _ (fun w' hw' => ⟨w', hw', rfl⟩) hk
  sim_call f _ _ _ hγ hk := hγ ▸ hS.call_mono f _ _ _ (fun w' hw' => ⟨w', hw', rfl⟩) hk
  sim_callTable tbl idx f _ _ _ hγ hk :=
    hγ ▸ hS.callTable_mono tbl idx f _ _ _ (fun w' hw' => ⟨w', hw', rfl⟩) hk
  sim_ret _ _ _ hγ hk := hγ ▸ hS.ret_mono _ _ _ (fun w' hw' => ⟨w', hw', rfl⟩) hk
  sim_exit f _ _ _ hγ hk := hγ ▸ hS.exit_mono f _ _ _ (fun w' hw' => ⟨w', hw', rfl⟩) hk
  sim_hlt _ _ hγ hh := hγ ▸ hh

end LeanQbe.T
