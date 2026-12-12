module

public import LeanQbe.T.WPGen
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Structural, Monotonicity, Fixed-Point, and Equivalence Lemmas for `WPGen`

Proves:
* `ObsSem.plain_mono`, `ObsSem.prod_mono`, `ObsSem.plain_frameInv`
* `closedG_iff`
* `wpGen_conseq`, `wpGen_label_mono`, `Func.wpGen_conseq`, `Func.wpGen_env_mono`
* `lfpG`, `lfpG_get`, `lfpG_le`, `lfpG_closed`, `wpGen_group_iff`
* `wp_iff_wpGen_of_wf` and `Func.wp_iff_wpGen` (equivalence with 6-arg `WP.wp` under `f.Wf`)
* `wp_lift_frame_of_wf` and `Func.wp_lift_frame` (frame-lifting `WP.wp` into `ObsSem W`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## `ObsSem` monotonicity and frame lemmas -/

theorem ObsSem.plain_mono : ObsSem.plain.Mono where
  let_mono _ _ _ _ _ h hk := h _ hk
  load_mono _ _ _ _ _ h hk := h _ hk
  store_mono _ _ _ _ _ h hk := h _ hk
  jnz_mono _ _ _ _ h hk := h _ hk
  jump_mono _ _ _ h hk := h _ hk
  call_mono _ _ _ _ h hk := h _ hk
  callTable_mono _ _ _ _ _ _ h hk := h _ hk
  fnAddr_mono _ _ _ _ _ h hk := h _ hk
  callInd_mono _ _ _ _ h hk := h _ hk
  stackalloc_mono _ _ _ _ _ _ h hk := h _ hk
  ret_mono _ _ _ h hk := h _ hk
  exit_mono _ _ _ _ h hk := h _ hk

theorem ObsSem.prod_mono {W₁ W₂ : Type} {S₁ : ObsSem W₁} {S₂ : ObsSem W₂}
    (h₁ : S₁.Mono) (h₂ : S₂.Mono) : (S₁.prod S₂).Mono where
  let_mono c args _ _ _ h hk :=
    h₁.let_mono c args _ _ _ (fun _ hw => h₂.let_mono c args _ _ _ (fun _ => h _) hw) hk
  load_mono t a _ _ _ h hk :=
    h₁.load_mono t a _ _ _ (fun _ hw => h₂.load_mono t a _ _ _ (fun _ => h _) hw) hk
  store_mono a v _ _ _ h hk :=
    h₁.store_mono a v _ _ _ (fun _ hw => h₂.store_mono a v _ _ _ (fun _ => h _) hw) hk
  jnz_mono b _ _ _ h hk :=
    h₁.jnz_mono b _ _ _ (fun _ hw => h₂.jnz_mono b _ _ _ (fun _ => h _) hw) hk
  jump_mono _ _ _ h hk :=
    h₁.jump_mono _ _ _ (fun _ hw => h₂.jump_mono _ _ _ (fun _ => h _) hw) hk
  call_mono f _ _ _ h hk :=
    h₁.call_mono f _ _ _ (fun _ hw => h₂.call_mono f _ _ _ (fun _ => h _) hw) hk
  callTable_mono tbl idx f _ _ _ h hk :=
    h₁.callTable_mono tbl idx f _ _ _
      (fun _ hw => h₂.callTable_mono tbl idx f _ _ _ (fun _ => h _) hw) hk
  fnAddr_mono sym p _ _ _ h hk :=
    h₁.fnAddr_mono sym p _ _ _
      (fun _ hw => h₂.fnAddr_mono sym p _ _ _ (fun _ => h _) hw) hk
  callInd_mono target _ _ _ h hk :=
    h₁.callInd_mono target _ _ _
      (fun _ hw => h₂.callInd_mono target _ _ _ (fun _ => h _) hw) hk
  stackalloc_mono sz al p _ _ _ h hk :=
    h₁.stackalloc_mono sz al p _ _ _
      (fun _ hw => h₂.stackalloc_mono sz al p _ _ _ (fun _ => h _) hw) hk
  ret_mono _ _ _ h hk :=
    h₁.ret_mono _ _ _ (fun _ hw => h₂.ret_mono _ _ _ (fun _ => h _) hw) hk
  exit_mono f _ _ _ h hk :=
    h₁.exit_mono f _ _ _ (fun _ hw => h₂.exit_mono f _ _ _ (fun _ => h _) hw) hk

theorem ObsSem.plain_frameInv : ObsSem.plain.FrameInv (fun _ => True) where
  mono := ObsSem.plain_mono
  let_frame _ _ _ h := h
  load_frame _ _ _ h := h
  store_frame _ _ _ h := h
  jnz_frame _ _ h := h
  jump_frame _ h := h
  call_frame _ _ h := h
  callTable_frame _ _ _ _ h := h
  fnAddr_frame _ _ _ h := h
  callInd_frame _ _ h := h
  stackalloc_frame _ _ _ _ h := h
  ret_frame _ h := h
  exit_frame _ _ h := h

/-! ## `ClosedG` indexing & join-point relation helpers -/

theorem closedG_iff {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty}
    (Q : PostG W rs) (X : XPostG W) :
    {sig : List (List Ty)} → (bs : Blocks Val (ContG W) rs sig) → (Js : Tup (ContG W) sig) →
      (ClosedG S Γ Q X bs Js ↔
        ∀ ts (i : Member ts sig) xs m w, wpGen S Γ Q X (bs.get i xs) m w → Js.get i xs m w)
  | [], .nil, () => ⟨(fun _ _ i => nomatch i), fun _ => trivial⟩
  | _ :: _, .cons b bs, (j, js) => by
    constructor
    · rintro ⟨hb, hbs⟩ ts (_ | i) xs m w hw
      · exact hb xs m w hw
      · exact (closedG_iff S Γ Q X bs js).mp hbs ts i xs m w hw
    · intro h
      exact ⟨fun xs m w hw => h _ .here xs m w hw,
        (closedG_iff S Γ Q X bs js).mpr fun ts i xs m w hw => h ts (.there i) xs m w hw⟩

/-- Label implication relation over `ContG W` pairs. -/
def MonoDG {W : Type} (D : Ctx (ContG W) (ContG W)) : Prop :=
  ∀ p ∈ D, ∀ xs m w, p.2.1 xs m w → p.2.2 xs m w

theorem MonoDG.nil {W : Type} : MonoDG (W := W) [] := fun _ h => nomatch h

theorem monoDG_zip {W : Type} : {sig : List (List Ty)} → (A B : Tup (ContG W) sig) →
    (∀ ts (i : Member ts sig) xs m w, A.get i xs m w → B.get i xs m w) → MonoDG (Tup.zip A B)
  | [], (), (), _ => fun _ h => nomatch h
  | _ :: _, (_, as), (_, bs), h => fun p hp => by
    cases hp with
    | head => exact h _ .here
    | tail _ hp => exact monoDG_zip as bs (fun ts i => h ts (.there i)) p hp

theorem monoDG_zip_self {W : Type} {sig : List (List Ty)} (Js : Tup (ContG W) sig) :
    MonoDG (Tup.zip Js Js) :=
  monoDG_zip Js Js fun _ _ _ _ _ h => h

theorem MonoDG.append {W : Type} {D H : Ctx (ContG W) (ContG W)}
    (hH : MonoDG H) (hD : MonoDG D) : MonoDG (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

/-! ## Consequence, environment monotonicity, and label monotonicity -/

private theorem wpGen_mono_aux {W : Type} {S : ObsSem W} (hS : S.Mono) (Γ : WpEnvG W)
    {rs : List Ty} (e : Expr Val (ContG W) rs) :
    ∀ {Q Q' : PostG W rs} {X X' : XPostG W},
      (∀ vs m w, Q vs m w → Q' vs m w) → (∀ f as vs m w, X f as vs m w → X' f as vs m w) →
      ∀ m w, wpGen S Γ Q X e m w → wpGen S Γ Q' X' e m w := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q Q' X X' hQ hX m w hw
    simp only [wpGen, Op.wp] at hw ⊢
    exact OpCode.wp_mono op.code _
      (fun r hr => hS.let_mono op.code _ w _ _ (fun w' => ih r hQ hX m w') hr) hw
  | roAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ hw; exact hw
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ hw; exact hw
  | load t a k ih =>
    intro Q Q' X X' hQ hX m w ⟨v, hv, hs⟩
    exact ⟨v, hv, hS.load_mono t _ w _ _ (fun w' => ih v hQ hX m w') hs⟩
  | store v a k ih =>
    intro Q Q' X X' hQ hX m w ⟨hok, hs⟩
    exact ⟨hok, hS.store_mono _ _ w _ _ (fun w' => ih hQ hX _ w') hs⟩
  | call f args k ih =>
    intro Q Q' X X' hQ hX m w hw
    refine hS.call_mono f w _ _ (fun w' ⟨P, E, hsp, hk, hex⟩ =>
      ⟨P, E, hsp, fun r m' w'' hp => ih r hQ hX m' w'' (hk r m' w'' hp),
        fun g cs xs m' w'' he => hX g cs xs m' w'' (hex g cs xs m' w'' he)⟩) hw
  | callTable tbl idx args k ih =>
    intro Q Q' X X' hQ hX m w ⟨f, hf, hcall⟩
    refine ⟨f, hf, hS.callTable_mono tbl idx.val f w _ _ (fun w' ⟨P, E, hsp, hk, hex⟩ =>
      ⟨P, E, hsp, fun r m' w'' hp => ih r hQ hX m' w'' (hk r m' w'' hp),
        fun g cs xs m' w'' he => hX g cs xs m' w'' (hex g cs xs m' w'' he)⟩) hcall⟩
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ hw; exact hw
  | stackalloc size align body k ihb ihk =>
    intro Q Q' X X' hQ hX m w ⟨hok, hw⟩
    refine ⟨hok, fun p bs hal hlen m_all hm => ?_⟩
    refine hS.stackalloc_mono size align p w _ _ (fun w' hb done hdone => ?_)
      (hw p bs hal hlen m_all hm)
    have hdone0 : ∀ res m_out w'',
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wpGen S Γ Q X (k res) m' w'') → done res m_out w'' :=
      fun res m_out w'' ⟨m', hm', hk⟩ => hdone res m_out w'' ⟨m', hm', ihk res hQ hX m' w'' hk⟩
    exact ihb p done
      (fun r _ w'' ⟨m', hm', hqr⟩ => ⟨m', hm', hQ r m' w'' hqr⟩)
      (fun g cs xs _ w'' hxm =>
        Std.ExtHashMap.sep_mono (fun _ hx => hX g cs xs _ w'' hx) (fun _ hr => hr) hxm)
      m_all w' (hb done hdone0)
  | jnz c t e iht ihe =>
    intro Q Q' X X' hQ hX m w hw
    exact hS.jnz_mono _ w _ _
      (fun w' ⟨ht, he⟩ => ⟨fun h1 => iht hQ hX m w' (ht h1), fun h0 => ihe hQ hX m w' (he h0)⟩) hw
  | jump j args =>
    intro _ _ _ _ _ _ _ _ hw; exact hw
  | ret vs =>
    intro _ _ _ _ hQ _ m w hw
    exact hS.ret_mono w _ _ (fun w' hq => hQ _ m w' hq) hw
  | exit f args =>
    intro _ _ _ _ _ hX m w hw
    exact hS.exit_mono f w _ _ (fun w' hx => hX f _ _ m w' hx) hw
  | hlt =>
    intro _ _ _ _ _ _ _ _ hw; exact hw
  | group bodies k ihb ihk =>
    intro Q Q' X X' hQ hX m w hw Js hCl
    refine ihk Js hQ hX m w (hw Js ?_)
    rw [closedG_iff] at hCl ⊢
    exact fun ts i xs m' w' hb => hCl ts i xs m' w' (ihb Js i xs hQ hX m' w' hb)

theorem wpGen_mono {W : Type} {S : ObsSem W} (hS : S.Mono) (Γ : WpEnvG W)
    {rs : List Ty} {Q Q' : PostG W rs} {X X' : XPostG W}
    (hQ : ∀ vs m w, Q vs m w → Q' vs m w) (hX : ∀ f as vs m w, X f as vs m w → X' f as vs m w)
    (e : Expr Val (ContG W) rs) (m : Mem 64) (w : W) :
    wpGen S Γ Q X e m w → wpGen S Γ Q' X' e m w :=
  wpGen_mono_aux hS Γ e hQ hX m w

private theorem wpGen_conseq_aux {W : Type} {S : ObsSem W} (hS : S.Mono) {Γ Γ' : WpEnvG W}
    (hΓ : Γ.Refines Γ') {rs : List Ty}
    {G : Ctx Val Val} {D : Ctx (ContG W) (ContG W)}
    {e₁ e₂ : Expr Val (ContG W) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q Q' : PostG W rs} {X X' : XPostG W},
      (∀ vs m w, Q vs m w → Q' vs m w) → (∀ f as vs m w, X f as vs m w → X' f as vs m w) →
      DiagV G → MonoDG D → ∀ m w, wpGen S Γ Q X e₁ m w → wpGen S Γ' Q' X' e₂ m w := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q Q' X X' hQ hX hG hD m w hw
    cases hop with | mk code hargs =>
    simp only [wpGen, Op.wp] at hw ⊢
    rw [← trel_vals hG hargs]
    refine OpCode.wp_mono code _ ?_ hw
    intro vs hs
    exact hS.let_mono code _ w _ _ (fun _ => ih vs vs hQ hX (hG.append vs) hD m _) hs
  | roAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ hw; exact hw
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ hw; exact hw
  | load t ha _ ih =>
    intro Q Q' X X' hQ hX hG hD m w ⟨v, hv, hs⟩
    simp only [wpGen]
    rw [← argRel_val hG ha]
    exact ⟨v, hv, hS.load_mono t _ w _ _ (fun _ => ih v v hQ hX (hG.cons v) hD m _) hs⟩
  | store hv ha _ ih =>
    intro Q Q' X X' hQ hX hG hD m w ⟨hok, hs⟩
    simp only [wpGen]
    rw [← argRel_val hG hv, ← argRel_val hG ha]
    exact ⟨hok, hS.store_mono _ _ w _ _ (fun _ => ih hQ hX hG hD _ _) hs⟩
  | call f hargs _ ih =>
    intro Q Q' X X' hQ hX hG hD m w hw
    simp only [wpGen] at hw ⊢
    refine hS.call_mono f w _ _ (fun w' hcall => ?_) hw
    rcases hcall with ⟨P, E, hsp, hk, hex⟩
    refine ⟨P, E, hΓ f _ _ _ m w' P E ?_, ?_, ?_⟩
    · rwa [← trel_vals hG hargs]
    · intro r m' w'' hp
      exact ih r r hQ hX (hG.append r) hD m' w'' (hk r m' w'' hp)
    · intro g cs xs m' w'' he
      exact hX g cs xs m' w'' (hex g cs xs m' w'' he)
  | callTable tbl hidx hargs _ ih =>
    intro Q Q' X X' hQ hX hG hD m w hw
    simp only [wpGen] at hw ⊢
    rw [← argRel_val hG hidx]
    rcases hw with ⟨f, hf, hcall⟩
    refine ⟨f, hf, ?_⟩
    refine hS.callTable_mono tbl _ f w _ _ (fun w' hbody => ?_) hcall
    rcases hbody with ⟨P, E, hsp, hk, hex⟩
    refine ⟨P, E, hΓ f _ _ _ m w' P E ?_, ?_, ?_⟩
    · rwa [← trel_vals hG hargs]
    · intro r m' w'' hp
      exact ih r r hQ hX (hG.append r) hD m' w'' (hk r m' w'' hp)
    · intro g cs xs m' w'' he
      exact hX g cs xs m' w'' (hex g cs xs m' w'' he)
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ hw; exact hw
  | @stackalloc _ _ size align ts _ _ k₁ _ _ _ ihb ihk =>
    intro Q Q' X X' hQ hX hG hD m w ⟨hok, hw⟩
    refine ⟨hok, fun p bs hal hlen m_all hm => ?_⟩
    refine hS.stackalloc_mono size align p w _ _ (fun w' hb done hdone₂ => ?_)
      (hw p bs hal hlen m_all hm)
    have hdone₁ : ∀ res m_out w'',
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wpGen S Γ Q X (k₁ res) m' w'') → done res m_out w'' :=
      fun res m_out w'' ⟨m', hm', hkr⟩ =>
        hdone₂ res m_out w'' ⟨m', hm', ihk res res hQ hX (hG.append res) hD m' w'' hkr⟩
    have hD_done : MonoDG [⟨ts, done, done⟩] := by
      intro q hq _ _ _ h1; rcases List.mem_singleton.1 hq with rfl; exact h1
    exact ihb p p done done
      (fun r _ w'' ⟨m', hm', hqr⟩ => ⟨m', hm', hQ r m' w'' hqr⟩)
      (fun g cs xs _ w'' hxm =>
        Std.ExtHashMap.sep_mono (fun _ hx => hX g cs xs _ w'' hx) (fun _ hr => hr) hxm)
      (hG.cons (t := i64) p) hD_done m_all w' (hb done hdone₁)
  | jnz hc _ _ iht ihe =>
    intro Q Q' X X' hQ hX hG hD m w hw
    simp only [wpGen] at hw ⊢
    rw [← argRel_val hG hc]
    refine hS.jnz_mono _ w _ _ (fun w' ⟨ht, he⟩ => ?_) hw
    exact ⟨fun h1 => iht hQ hX hG hD m w' (ht h1), fun h0 => ihe hQ hX hG hD m w' (he h0)⟩
  | jump hj hargs =>
    intro Q Q' X X' _ _ hG hD m w hw
    simp only [wpGen] at hw ⊢
    refine hS.jump_mono w _ _ (fun w' h => ?_) hw
    rw [← trel_vals hG hargs]
    exact hD _ hj _ m w' h
  | ret hvs =>
    intro Q Q' X X' hQ _ hG _ m w hw
    simp only [wpGen] at hw ⊢
    refine hS.ret_mono w _ _ (fun w' hq => ?_) hw
    rw [← trel_vals hG hvs]
    exact hQ _ m w' hq
  | exit f hargs =>
    intro Q Q' X X' _ hX hG _ m w hw
    simp only [wpGen] at hw ⊢
    refine hS.exit_mono f w _ _ (fun w' hx => ?_) hw
    rw [← trel_vals hG hargs]
    exact hX f _ _ m w' hx
  | hlt =>
    intro _ _ _ _ _ _ _ _ _ _ hw; exact hw
  | group _ _ ihb ihk =>
    intro Q Q' X X' hQ hX hG hD m w hw Js hCl2
    simp only [wpGen] at hw
    have hD' : MonoDG (Tup.zip Js Js ++ _) := (monoDG_zip_self Js).append hD
    refine ihk Js Js hQ hX hG hD' m w (hw Js ?_)
    rw [closedG_iff] at hCl2 ⊢
    intro ts i xs m' w' h1
    exact hCl2 ts i xs m' w' (ihb Js Js i xs xs hQ hX (hG.append xs) hD' m' w' h1)

theorem wpGen_conseq {W : Type} {S : ObsSem W} (hS : S.Mono) {Γ Γ' : WpEnvG W}
    (hΓ : Γ.Refines Γ') {rs : List Ty} {Q Q' : PostG W rs} {X X' : XPostG W}
    (hQ : ∀ vs m w, Q vs m w → Q' vs m w) (hX : ∀ f as vs m w, X f as vs m w → X' f as vs m w)
    {G : Ctx Val Val} {D : Ctx (ContG W) (ContG W)}
    {e₁ e₂ : Expr Val (ContG W) rs} (hwf : Wf G D e₁ e₂) :
    DiagV G → MonoDG D → ∀ m w, wpGen S Γ Q X e₁ m w → wpGen S Γ' Q' X' e₂ m w :=
  wpGen_conseq_aux hS hΓ hwf hQ hX

theorem Func.wpGen_conseq {W : Type} {S : ObsSem W} (hS : S.Mono) {Γ Γ' : WpEnvG W}
    (hΓ : Γ.Refines Γ') {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {w : W} {Q Q' : PostG W rs} {X X' : XPostG W}
    (hQ : ∀ vs m w, Q vs m w → Q' vs m w) (hX : ∀ g cs xs m w, X g cs xs m w → X' g cs xs m w) :
    f.wpGen S Γ args m w Q X → f.wpGen S Γ' args m w Q' X' :=
  _root_.LeanQbe.T.wpGen_conseq hS hΓ hQ hX
    (hwf Val Val (ContG W) (ContG W) args args) (diag_zip args) MonoDG.nil m w

theorem Func.wpGen_env_mono {W : Type} {S : ObsSem W} (hS : S.Mono) {Γ Γ' : WpEnvG W}
    (hΓ : Γ.Refines Γ') {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {w : W} {Q : PostG W rs} {X : XPostG W} :
    f.wpGen S Γ args m w Q X → f.wpGen S Γ' args m w Q X :=
  Func.wpGen_conseq hS hΓ hwf (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)

theorem wpGen_label_mono {W : Type} {S : ObsSem W} (hS : S.Mono) (Γ : WpEnvG W) {rs : List Ty}
    (Q : PostG W rs) (X : XPostG W) {G : Ctx Val Val} {D : Ctx (ContG W) (ContG W)}
    (hG : DiagV G) (hD : MonoDG D) {e₁ e₂ : Expr Val (ContG W) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {m w}, wpGen S Γ Q X e₁ m w → wpGen S Γ Q X e₂ m w :=
  fun {m w} => wpGen_conseq hS (fun _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) hwf hG hD m w

/-! ## Knaster-Tarski least fixed point `lfpG` and `wpGen_group_iff` -/

/-- Least fixed point for block-group invariants under `ObsSem W`. -/
def lfpG {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty} (Q : PostG W rs) (X : XPostG W)
    {sig : List (List Ty)} (bodies : Tup (ContG W) sig → Blocks Val (ContG W) rs sig) :
    Tup (ContG W) sig :=
  Tup.ofMember sig fun i xs m w =>
    ∀ Js, ClosedG S Γ Q X (bodies Js) Js → Js.get i xs m w

theorem lfpG_get {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty} (Q : PostG W rs)
    (X : XPostG W) {sig : List (List Ty)}
    (bodies : Tup (ContG W) sig → Blocks Val (ContG W) rs sig)
    {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64) (w : W) :
    (lfpG S Γ Q X bodies).get i xs m w ↔
      ∀ Js, ClosedG S Γ Q X (bodies Js) Js → Js.get i xs m w := by
  simp only [lfpG, Tup.get_ofMember]

theorem lfpG_le {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty} (Q : PostG W rs)
    (X : XPostG W) {sig : List (List Ty)}
    {bodies : Tup (ContG W) sig → Blocks Val (ContG W) rs sig}
    {Js : Tup (ContG W) sig} (hcl : ClosedG S Γ Q X (bodies Js) Js) :
    ∀ ts (i : Member ts sig) xs m w, (lfpG S Γ Q X bodies).get i xs m w → Js.get i xs m w :=
  fun _ i xs m w h => (lfpG_get S Γ Q X bodies i xs m w).mp h Js hcl

theorem lfpG_closed {W : Type} {S : ObsSem W} (hS : S.Mono) (Γ : WpEnvG W) {rs : List Ty}
    (Q : PostG W rs) (X : XPostG W) {sig : List (List Ty)} {G : Ctx Val Val}
    {D : Ctx (ContG W) (ContG W)} (hG : DiagV G) (hD : MonoDG D)
    {bodies : Tup (ContG W) sig → Blocks Val (ContG W) rs sig}
    (hb : ∀ Js₁ Js₂, WfB G (Tup.zip Js₁ Js₂ ++ D) (bodies Js₁) (bodies Js₂)) :
    ClosedG S Γ Q X (bodies (lfpG S Γ Q X bodies)) (lfpG S Γ Q X bodies) := by
  rw [closedG_iff]
  intro ts i xs m w hw
  rw [lfpG_get]
  intro Js hcl
  have hcl' := (closedG_iff S Γ Q X (bodies Js) Js).mp hcl
  refine hcl' ts i xs m w ?_
  have hmono : MonoDG (Tup.zip (lfpG S Γ Q X bodies) Js ++ D) :=
    (monoDG_zip _ Js (lfpG_le S Γ Q X hcl)).append hD
  exact wpGen_label_mono hS Γ Q X (hG.append xs) hmono ((hb _ Js).get i xs xs) hw

theorem lfpG_unfold {W : Type} {S : ObsSem W} (hS : S.Mono) (Γ : WpEnvG W) {rs : List Ty}
    (Q : PostG W rs) (X : XPostG W) {sig : List (List Ty)} {G : Ctx Val Val}
    {D : Ctx (ContG W) (ContG W)} (hG : DiagV G) (hD : MonoDG D)
    {bodies : Tup (ContG W) sig → Blocks Val (ContG W) rs sig}
    (hb : ∀ Js₁ Js₂, WfB G (Tup.zip Js₁ Js₂ ++ D) (bodies Js₁) (bodies Js₂))
    {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64) (w : W) :
    (lfpG S Γ Q X bodies).get i xs m w →
      wpGen S Γ Q X ((bodies (lfpG S Γ Q X bodies)).get i xs) m w := by
  let J₀ := lfpG S Γ Q X bodies
  let J₁ : Tup (ContG W) sig :=
    Tup.ofMember sig fun j ys m' w' => wpGen S Γ Q X ((bodies J₀).get j ys) m' w'
  have hcl₀ : ClosedG S Γ Q X (bodies J₀) J₀ := lfpG_closed hS Γ Q X hG hD hb
  have h10 : ∀ us (j : Member us sig) ys m' w', J₁.get j ys m' w' → J₀.get j ys m' w' := by
    intro us j ys m' w' hj₁
    rw [Tup.get_ofMember] at hj₁
    exact (closedG_iff S Γ Q X (bodies J₀) J₀).mp hcl₀ us j ys m' w' hj₁
  have hcl₁ : ClosedG S Γ Q X (bodies J₁) J₁ := by
    rw [closedG_iff]
    intro us j ys m' w' hw
    rw [Tup.get_ofMember]
    have hmono : MonoDG (Tup.zip J₁ J₀ ++ D) := (monoDG_zip J₁ J₀ h10).append hD
    exact wpGen_label_mono hS Γ Q X (hG.append ys) hmono ((hb J₁ J₀).get j ys ys) hw
  intro h
  have h01 := lfpG_le S Γ Q X hcl₁ ts i xs m w h
  rwa [Tup.get_ofMember] at h01

theorem wpGen_group_iff {W : Type} {S : ObsSem W} (hS : S.Mono) (Γ : WpEnvG W) {rs : List Ty}
    (Q : PostG W rs) (X : XPostG W) {sig : List (List Ty)} {G : Ctx Val Val}
    {D : Ctx (ContG W) (ContG W)} (hG : DiagV G) (hD : MonoDG D)
    {bodies : Tup (ContG W) sig → Blocks Val (ContG W) rs sig}
    (hb : ∀ Js₁ Js₂, WfB G (Tup.zip Js₁ Js₂ ++ D) (bodies Js₁) (bodies Js₂))
    {k : Tup (ContG W) sig → Expr Val (ContG W) rs}
    (hk : ∀ Js₁ Js₂, Wf G (Tup.zip Js₁ Js₂ ++ D) (k Js₁) (k Js₂))
    (m : Mem 64) (w : W) :
    wpGen S Γ Q X (.group bodies k) m w ↔
      wpGen S Γ Q X (k (lfpG S Γ Q X bodies)) m w := by
  constructor
  · intro h
    exact h _ (lfpG_closed hS Γ Q X hG hD hb)
  · intro h Js hcl
    have hmono : MonoDG (Tup.zip (lfpG S Γ Q X bodies) Js ++ D) :=
      (monoDG_zip _ Js (lfpG_le S Γ Q X hcl)).append hD
    exact wpGen_label_mono hS Γ Q X hG hmono (hk _ Js) h

/-! ## Equivalence with legacy 6-argument `WP.wp` (`WP.lean`) -/

/-- Lift a tuple of `Cont`s into `ContG Unit`. -/
def tupToG : {sig : List (List Ty)} → Tup Cont sig → Tup (ContG Unit) sig
  | [], () => ()
  | _ :: _, (j, js) => (Cont.toG j, tupToG js)

/-- Project a tuple of `ContG Unit`s back to `Cont`. -/
def tupToPlain : {sig : List (List Ty)} → Tup (ContG Unit) sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (j, js) => (ContG.toPlain j, tupToPlain js)

theorem tupToG_get : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    {ts : List Ty} → (i : Member ts sig) → (tupToG Js).get i = Cont.toG (Js.get i)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupToG_get js i

theorem tupToPlain_get : {sig : List (List Ty)} → (Js : Tup (ContG Unit) sig) →
    {ts : List Ty} → (i : Member ts sig) → (tupToPlain Js).get i = ContG.toPlain (Js.get i)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupToPlain_get js i

/-- Label-equivalence relation between `Cont` and `ContG Unit`. -/
def PlainD (D : Ctx Cont (ContG Unit)) : Prop :=
  ∀ p ∈ D, ∀ xs m, p.2.1 xs m ↔ p.2.2 xs m ()

theorem PlainD.nil : PlainD [] := fun _ h => nomatch h

theorem PlainD.append {D H : Ctx Cont (ContG Unit)}
    (hH : PlainD H) (hD : PlainD D) : PlainD (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

theorem plainD_zip_toG : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    PlainD (Tup.zip Js (tupToG Js))
  | [], () => fun _ h => nomatch h
  | _ :: _, (j, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ => Iff.rfl
    | tail _ hp => exact plainD_zip_toG js p hp

theorem plainD_zip_toPlain : {sig : List (List Ty)} → (Js : Tup (ContG Unit) sig) →
    PlainD (Tup.zip (tupToPlain Js) Js)
  | [], () => fun _ h => nomatch h
  | _ :: _, (j, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ => Iff.rfl
    | tail _ hp => exact plainD_zip_toPlain js p hp

private theorem wp_iff_wpGen_of_wf_aux {Γ : Env} {rs : List Ty}
    {G : Ctx Val Val} {D : Ctx Cont (ContG Unit)}
    {e₁ : Expr Val Cont rs} {e₂ : Expr Val (ContG Unit) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost}, DiagV G → PlainD D → ∀ m,
      wp Γ Q X e₁ m ↔ wpGen ObsSem.plain (WpEnvG.ofEnv Γ) Q.toG X.toG e₂ m () := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m
    cases hop with | mk code hargs =>
    simp only [wp, wpGen, Op.wp, ObsSem.plain]
    rw [← trel_vals hG hargs]
    exact ⟨OpCode.wp_mono code _ fun vs hw => (ih vs vs (hG.append vs) hD m).mp hw,
           OpCode.wp_mono code _ fun vs hw => (ih vs vs (hG.append vs) hD m).mpr hw⟩
  | roAddr _ _ _ =>
    intro _ _ _ _ _; exact Iff.rfl
  | fnAddr _ _ _ =>
    intro _ _ _ _ _; exact Iff.rfl
  | load t ha _ ih =>
    intro Q X hG hD m
    simp only [wp, wpGen, ObsSem.plain]
    rw [← argRel_val hG ha]
    constructor
    · rintro ⟨v, hv, hk⟩; exact ⟨v, hv, (ih v v (hG.cons v) hD m).mp hk⟩
    · rintro ⟨v, hv, hk⟩; exact ⟨v, hv, (ih v v (hG.cons v) hD m).mpr hk⟩
  | store hv ha _ ih =>
    intro Q X hG hD m
    simp only [wp, wpGen, ObsSem.plain]
    rw [← argRel_val hG hv, ← argRel_val hG ha]
    exact and_congr_right fun _ => ih hG hD _
  | call f hargs _ ih =>
    intro Q X hG hD m
    simp only [wp, wpGen, ObsSem.plain, WpEnvG.ofEnv, Spec.toG]
    rw [← trel_vals hG hargs]
    constructor
    · rintro ⟨P, E, hcall, hk, hex⟩
      refine ⟨P.toG, E.toG, hcall, fun r m' _ hp => (ih r r (hG.append r) hD m').mp (hk r m' hp),
        fun g cs xs m' _ he => hex g cs xs m' he⟩
    · rintro ⟨P, E, hcall, hk, hex⟩
      refine ⟨P.toPlain, E.toPlain, hcall,
        fun r m' hp => (ih r r (hG.append r) hD m').mpr (hk r m' () hp),
        fun g cs xs m' he => hex g cs xs m' () he⟩
  | callTable tbl hidx hargs _ ih =>
    intro Q X hG hD m
    simp only [wp, wpGen, ObsSem.plain, WpEnvG.ofEnv, Spec.toG]
    rw [← argRel_val hG hidx, ← trel_vals hG hargs]
    constructor
    · rintro ⟨f, hf, P, E, hcall, hk, hex⟩
      refine ⟨f, hf, P.toG, E.toG, hcall,
        fun r m' _ hp => (ih r r (hG.append r) hD m').mp (hk r m' hp),
        fun g cs xs m' _ he => hex g cs xs m' he⟩
    · rintro ⟨f, hf, P, E, hcall, hk, hex⟩
      refine ⟨f, hf, P.toPlain, E.toPlain, hcall,
        fun r m' hp => (ih r r (hG.append r) hD m').mpr (hk r m' () hp),
        fun g cs xs m' he => hex g cs xs m' () he⟩
  | callInd _ _ _ _ =>
    intro _ _ _ _ _; exact Iff.rfl
  | @stackalloc _ _ size align ts _ body₂ k₁ k₂ _ _ ihb ihk =>
    intro Q X hG hD m
    dsimp only [wp, wpGen, ObsSem.plain]
    refine and_congr_right fun _ => forall₂_congr fun p bs =>
      imp_congr_right fun _ => imp_congr_right fun _ => forall₂_congr fun m_all _ => ?_
    constructor
    · intro h done₂ hdone₂
      have hdone₁ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₁ res) m') →
          done₂.toPlain res m_out :=
        fun res m_out ⟨m', hm', hkr⟩ =>
          hdone₂ res m_out () ⟨m', hm', (ihk res res (hG.append res) hD m').mp hkr⟩
      have hRelD : PlainD [⟨ts, done₂.toPlain, done₂⟩] := by
        intro q hq _ _; rcases List.mem_singleton.1 hq with rfl; exact Iff.rfl
      have hb := (ihb p p done₂.toPlain done₂
        (Q := fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
        (X := fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
        (hG.cons (t := i64) p) hRelD m_all).mp (h done₂.toPlain hdone₁)
      exact wpGen_mono ObsSem.plain_mono (WpEnvG.ofEnv Γ)
        (fun _ _ _ hqr => hqr) (fun _ _ _ _ _ hxm => hxm) (body₂ p done₂) m_all () hb
    · intro h done₁ hdone₁
      have hdone₂ : ∀ res m_out (_ : Unit),
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
            wpGen ObsSem.plain (WpEnvG.ofEnv Γ) Q.toG X.toG (k₂ res) m' ()) →
          done₁.toG res m_out () :=
        fun res m_out () ⟨m', hm', hkr⟩ =>
          hdone₁ res m_out ⟨m', hm', (ihk res res (hG.append res) hD m').mpr hkr⟩
      have hRelD : PlainD [⟨ts, done₁, done₁.toG⟩] := by
        intro q hq _ _; rcases List.mem_singleton.1 hq with rfl; exact Iff.rfl
      exact (ihb p p done₁ done₁.toG
        (Q := fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
        (X := fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
        (hG.cons (t := i64) p) hRelD m_all).mpr
        (wpGen_mono ObsSem.plain_mono (WpEnvG.ofEnv Γ)
          (fun _ _ _ hqr => hqr) (fun _ _ _ _ _ hxm => hxm) (body₂ p done₁.toG) m_all ()
          (h done₁.toG hdone₂))
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m
    simp only [wp, wpGen, ObsSem.plain]
    rw [← argRel_val hG hc]
    exact and_congr (imp_congr_right fun _ => iht hG hD m) (imp_congr_right fun _ => ihe hG hD m)
  | jump hj hargs =>
    intro Q X hG hD m
    simp only [wp, wpGen, ObsSem.plain]
    rw [← trel_vals hG hargs]
    exact hD _ hj _ m
  | ret hvs =>
    intro Q X hG _ m
    simp only [wp, wpGen, ObsSem.plain, Post.toG]
    rw [← trel_vals hG hvs]
  | exit f hargs =>
    intro Q X hG _ m
    simp only [wp, wpGen, ObsSem.plain, XPost.toG]
    rw [← trel_vals hG hargs]
  | hlt =>
    intro _ _ _ _ _; exact Iff.rfl
  | group _ _ ihb ihk =>
    intro Q X hG hD m
    simp only [wp, wpGen]
    constructor
    · intro h1 Js₂ hcl2
      have hD' : PlainD (Tup.zip (tupToPlain Js₂) Js₂ ++ _) :=
        (plainD_zip_toPlain Js₂).append hD
      refine (ihk (tupToPlain Js₂) Js₂ hG hD' m).mp (h1 (tupToPlain Js₂) ?_)
      rw [closed_iff]
      rw [closedG_iff] at hcl2
      intro ts i xs m' hw1
      rw [tupToPlain_get]
      exact hcl2 ts i xs m' () ((ihb (tupToPlain Js₂) Js₂ i xs xs (hG.append xs) hD' m').mp hw1)
    · intro h2 Js₁ hcl1
      have hD' : PlainD (Tup.zip Js₁ (tupToG Js₁) ++ _) :=
        (plainD_zip_toG Js₁).append hD
      refine (ihk Js₁ (tupToG Js₁) hG hD' m).mpr (h2 (tupToG Js₁) ?_)
      rw [closedG_iff]
      rw [closed_iff] at hcl1
      intro ts i xs m' _ hw2
      rw [tupToG_get]
      exact hcl1 i xs m' ((ihb Js₁ (tupToG Js₁) i xs xs (hG.append xs) hD' m').mpr hw2)

theorem wp_iff_wpGen_of_wf {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val Val} {D : Ctx Cont (ContG Unit)}
    {e₁ : Expr Val Cont rs} {e₂ : Expr Val (ContG Unit) rs} (hwf : Wf G D e₁ e₂) :
    DiagV G → PlainD D → ∀ m,
      wp Γ Q X e₁ m ↔ wpGen ObsSem.plain (WpEnvG.ofEnv Γ) Q.toG X.toG e₂ m () :=
  wp_iff_wpGen_of_wf_aux hwf

/-- Top-level equivalence between `Func.wp` (`WP.lean`) and `Func.wpGen ObsSem.plain`
for any well-formed PHOAS `Func`. -/
theorem Func.wp_iff_wpGen {Γ : Env} {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} :
    f.wp Γ args m Q X ↔
      f.wpGen ObsSem.plain (WpEnvG.ofEnv Γ) args m () Q.toG X.toG :=
  wp_iff_wpGen_of_wf (hwf Val Val Cont (ContG Unit) args args) (diag_zip args) PlainD.nil m

/-! ## Frame-lifting pure `WP.wp` into an arbitrary `ObsSem W` -/

/-- Drop the frame predicate `R : W → Prop` from a continuation tuple `ContG W`. -/
def tupDropFrame {W : Type} (R : W → Prop) : {sig : List (List Ty)} →
    Tup (ContG W) sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (j, js) => (fun xs m => ∀ w, R w → j xs m w, tupDropFrame R js)

theorem tupDropFrame_get {W : Type} (R : W → Prop) : {sig : List (List Ty)} →
    (Js : Tup (ContG W) sig) → {ts : List Ty} → (i : Member ts sig) →
      (tupDropFrame R Js).get i = fun xs m => ∀ w, R w → (Js.get i) xs m w
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupDropFrame_get R js i

/-- Frame-projection label relation from `Cont` to `ContG W`. -/
def FrameD {W : Type} (R : W → Prop) (D : Ctx Cont (ContG W)) : Prop :=
  ∀ p ∈ D, ∀ xs m w, R w → p.2.1 xs m → p.2.2 xs m w

theorem FrameD.nil {W : Type} (R : W → Prop) : FrameD R [] := fun _ h => nomatch h

theorem FrameD.append {W : Type} {R : W → Prop} {D H : Ctx Cont (ContG W)}
    (hH : FrameD R H) (hD : FrameD R D) : FrameD R (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

theorem frameD_zip_drop {W : Type} (R : W → Prop) : {sig : List (List Ty)} →
    (Js : Tup (ContG W) sig) → FrameD R (Tup.zip (tupDropFrame R Js) Js)
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ _ hw hj => hj _ hw
    | tail _ hp => exact frameD_zip_drop R js p hp

private theorem wp_lift_frame_of_wf_aux {W : Type} {S : ObsSem W} {R : W → Prop}
    (hF : S.FrameInv R) {Γ : Env} {rs : List Ty}
    {G : Ctx Val Val} {D : Ctx Cont (ContG W)}
    {e₁ : Expr Val Cont rs} {e₂ : Expr Val (ContG W) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost}, DiagV G → FrameD R D → ∀ m w, R w → wp Γ Q X e₁ m →
      wpGen S (WpEnvG.liftFrame R Γ) (Q.liftFrame R) (X.liftFrame R) e₂ m w := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m w hwR hw
    cases hop with | mk code hargs =>
    simp only [wp, wpGen, Op.wp] at hw ⊢
    rw [← trel_vals hG hargs]
    refine OpCode.wp_mono code _ (fun vs hvs => ?_) hw
    exact hF.mono.let_mono code _ w _ _ (fun w' hw' => ih vs vs (hG.append vs) hD m w' hw' hvs)
      (hF.let_frame code _ w hwR)
  | roAddr _ _ _ =>
    intro _ _ _ _ _ _ _ hw; exact False.elim hw
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ hw; exact False.elim hw
  | load t ha _ ih =>
    intro Q X hG hD m w hwR ⟨v, hv, hk⟩
    simp only [wpGen]
    rw [← argRel_val hG ha]
    exact ⟨v, hv, hF.mono.load_mono t _ w _ _ (fun w' hw' => ih v v (hG.cons v) hD m w' hw' hk)
      (hF.load_frame t _ w hwR)⟩
  | store hv ha _ ih =>
    intro Q X hG hD m w hwR ⟨hok, hk⟩
    simp only [wpGen]
    rw [← argRel_val hG hv, ← argRel_val hG ha]
    exact ⟨hok, hF.mono.store_mono _ _ w _ _ (fun w' hw' => ih hG hD _ w' hw' hk)
      (hF.store_frame _ _ w hwR)⟩
  | call f hargs _ ih =>
    intro Q X hG hD m w hwR hw
    simp only [wp, wpGen, WpEnvG.liftFrame, Spec.liftFrame, XPost.liftFrame] at hw ⊢
    rcases hw with ⟨P, E, hcall, hk, hex⟩
    refine hF.mono.call_mono f w _ _ (fun w' hw' => ?_) (hF.call_frame f w hwR)
    refine ⟨fun r m'' wr => R wr ∧ P r m'', fun g cs xs m'' wr => R wr ∧ E g cs xs m'',
      ⟨hw', P, E, ?_, fun _ _ _ hr hp => ⟨hr, hp⟩, fun _ _ _ _ _ hr he => ⟨hr, he⟩⟩, ?_, ?_⟩
    · rwa [← trel_vals hG hargs]
    · rintro r m' w'' ⟨hrw, hp⟩
      exact ih r r (hG.append r) hD m' w'' hrw (hk r m' hp)
    · rintro g cs xs m' w'' ⟨hrw, he⟩
      exact ⟨hex g cs xs m' he, hrw⟩
  | callTable tbl hidx hargs _ ih =>
    intro Q X hG hD m w hwR hw
    simp only [wp, wpGen, WpEnvG.liftFrame, Spec.liftFrame, XPost.liftFrame] at hw ⊢
    rw [← argRel_val hG hidx]
    rcases hw with ⟨f, hf, P, E, hcall, hk, hex⟩
    refine ⟨f, hf, ?_⟩
    refine hF.mono.callTable_mono tbl _ f w _ _ (fun w' hw' => ?_)
      (hF.callTable_frame tbl _ f w hwR)
    refine ⟨fun r m'' wr => R wr ∧ P r m'', fun g cs xs m'' wr => R wr ∧ E g cs xs m'',
      ⟨hw', P, E, ?_, fun _ _ _ hr hp => ⟨hr, hp⟩, fun _ _ _ _ _ hr he => ⟨hr, he⟩⟩, ?_, ?_⟩
    · rwa [← trel_vals hG hargs]
    · rintro r m' w'' ⟨hrw, hp⟩
      exact ih r r (hG.append r) hD m' w'' hrw (hk r m' hp)
    · rintro g cs xs m' w'' ⟨hrw, he⟩
      exact ⟨hex g cs xs m' he, hrw⟩
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ hw; exact False.elim hw
  | @stackalloc _ _ size align ts _ body₂ k₁ _ _ _ ihb ihk =>
    intro Q X hG hD m w hwR ⟨hok, hw⟩
    refine ⟨hok, fun p bs hal hlen m_all hm => ?_⟩
    refine hF.mono.stackalloc_mono size align p w _ _ (fun w' hw' done₂ hdone₂ => ?_)
      (hF.stackalloc_frame size align p w hwR)
    let done₁ : Cont ts := fun res m_out => ∀ w'', R w'' → done₂ res m_out w''
    have hdone₁ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₁ res) m') →
        done₁ res m_out := by
      intro res m_out ⟨m', hm', hkr⟩ w'' hw''
      exact hdone₂ res m_out w'' ⟨m', hm', ihk res res (hG.append res) hD m' w'' hw'' hkr⟩
    have hFrameD : FrameD R [⟨ts, done₁, done₂⟩] := by
      intro q hq _ _ w'' hw'' h1; rcases List.mem_singleton.1 hq with rfl; exact h1 w'' hw''
    have hb := ihb p p done₁ done₂
      (Q := fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
      (X := fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
      (hG.cons (t := i64) p) hFrameD m_all w' hw' (hw p bs hal hlen m_all hm done₁ hdone₁)
    refine wpGen_mono hF.mono (WpEnvG.liftFrame R Γ) ?_ ?_ (body₂ p done₂) m_all w' hb
    · rintro r _ w'' ⟨⟨m', hm', hqr⟩, hrw''⟩
      exact ⟨m', hm', hqr, hrw''⟩
    · intro g cs xs _ w'' ⟨hxm, hrw''⟩
      exact Std.ExtHashMap.sep_mono (fun _ hx => ⟨hx, hrw''⟩) (fun _ hr => hr) hxm
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m w hwR hw
    simp only [wp, wpGen] at hw ⊢
    rw [← argRel_val hG hc]
    refine hF.mono.jnz_mono _ w _ _ (fun w' hw' => ?_) (hF.jnz_frame _ w hwR)
    exact ⟨fun h1 => iht hG hD m w' hw' (hw.1 h1), fun h0 => ihe hG hD m w' hw' (hw.2 h0)⟩
  | jump hj hargs =>
    intro Q X hG hD m w hwR hw
    simp only [wp, wpGen] at hw ⊢
    rw [← trel_vals hG hargs]
    exact hF.mono.jump_mono w _ _ (fun w' hw' => hD _ hj _ m w' hw' hw) (hF.jump_frame w hwR)
  | ret hvs =>
    intro Q X hG _ m w hwR hw
    simp only [wp, wpGen, Post.liftFrame] at hw ⊢
    rw [← trel_vals hG hvs]
    exact hF.mono.ret_mono w _ _ (fun w' hw' => ⟨hw, hw'⟩) (hF.ret_frame w hwR)
  | exit f hargs =>
    intro Q X hG _ m w hwR hw
    simp only [wp, wpGen, XPost.liftFrame] at hw ⊢
    rw [← trel_vals hG hargs]
    exact hF.mono.exit_mono f w _ _ (fun w' hw' => ⟨hw, hw'⟩) (hF.exit_frame f w hwR)
  | hlt =>
    intro _ _ _ _ _ _ _ hw; exact False.elim hw
  | group _ _ ihb ihk =>
    intro Q X hG hD m w hwR hw Js₂ hcl2
    simp only [wp] at hw
    have hD' : FrameD R (Tup.zip (tupDropFrame R Js₂) Js₂ ++ _) :=
      (frameD_zip_drop R Js₂).append hD
    refine ihk (tupDropFrame R Js₂) Js₂ hG hD' m w hwR (hw (tupDropFrame R Js₂) ?_)
    rw [closed_iff]
    rw [closedG_iff] at hcl2
    intro ts i xs m' hw1
    rw [tupDropFrame_get]
    intro w' hw'
    exact hcl2 ts i xs m' w' (ihb (tupDropFrame R Js₂) Js₂ i xs xs (hG.append xs) hD' m' w' hw' hw1)

theorem wp_lift_frame_of_wf {W : Type} {S : ObsSem W} {R : W → Prop} (hF : S.FrameInv R)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val Val} {D : Ctx Cont (ContG W)}
    {e₁ : Expr Val Cont rs} {e₂ : Expr Val (ContG W) rs} (hwf : Wf G D e₁ e₂) :
    DiagV G → FrameD R D → ∀ m w, R w → wp Γ Q X e₁ m →
      wpGen S (WpEnvG.liftFrame R Γ) (Q.liftFrame R) (X.liftFrame R) e₂ m w :=
  wp_lift_frame_of_wf_aux hF hwf

open Std.ExtHashMap in
theorem sep_region_unique {P₁ P₂ : Mem 64 → Prop} {p : BitVec 64} {n : Nat} {m : Mem 64}
    (h₁ : (Std.ExtHashMap.sep P₁ (region p n)) m)
    (h₂ : (Std.ExtHashMap.sep P₂ (region p n)) m) :
    (Std.ExtHashMap.sep (fun m' => P₁ m' ∧ P₂ m') (region p n)) m := by
  obtain ⟨m₁, f₁, hu₁, hi₁, hp₁, bs₁, hlen₁, rfl⟩ := sep_iff.mp h₁
  obtain ⟨m₂, f₂, hu₂, hi₂, hp₂, bs₂, hlen₂, rfl⟩ := sep_iff.mp h₂
  have hm_eq : m₁ = m₂ := by
    apply Std.ExtHashMap.ext_getElem?
    intro a
    have hdom : (a ∈ bs₁.At p) ↔ (a ∈ bs₂.At p) := by
      simp only [mem_At_iff, hlen₁, hlen₂]
    have hd₁ := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hi₁ a
    have hd₂ := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hi₂ a
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hd₁ hd₂
    by_cases ha : a ∈ bs₁.At p
    · have ha₂ : a ∈ bs₂.At p := hdom.mp ha
      have hnm₁ : a ∉ m₁ := fun hm => hd₁ ⟨hm, ha⟩
      have hnm₂ : a ∉ m₂ := fun hm => hd₂ ⟨hm, ha₂⟩
      rw [Std.ExtHashMap.getElem?_eq_none hnm₁, Std.ExtHashMap.getElem?_eq_none hnm₂]
    · have ha₂ : a ∉ bs₂.At p := fun h => ha (hdom.mpr h)
      have hu := congrArg (fun x => x[a]?) (hu₁.trans hu₂.symm)
      simp only [Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union_of_not_mem_right ha,
        Std.ExtHashMap.getElem?_union_of_not_mem_right ha₂] at hu
      exact hu
  subst hm_eq
  exact sep_iff.mpr ⟨m₁, bs₁.At p, hu₁, hi₁, ⟨hp₁, hp₂⟩, ⟨bs₁, hlen₁, rfl⟩⟩

/-- Lift a `Func.wp` derivation over a pure `Env` into `(S : ObsSem W)` whenever `S.FrameInv R`
holds. -/
theorem Func.wp_lift_frame {W : Type} {S : ObsSem W} {R : W → Prop} (hF : S.FrameInv R)
    {Γ : Env} {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {w : W} (hR : R w) {Q : Post rs} {X : XPost} :
    f.wp Γ args m Q X →
      f.wpGen S (WpEnvG.liftFrame R Γ) args m w (Q.liftFrame R) (X.liftFrame R) :=
  wp_lift_frame_of_wf hF (hwf Val Val Cont (ContG W) args args) (diag_zip args) (FrameD.nil R)
    m w hR

end LeanQbe.T
