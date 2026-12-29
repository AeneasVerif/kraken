module

public import Kraken.OmniSemantics

@[expose] public section

/-- Partial correctness for a step relation in `Eventually`'s shape: an invariant
holding at `x` where every invariant state either satisfies `post` or admits a
step whose outcomes stay in the invariant. -/
def Safely {State : Type} (trans : State → @Post State → Prop) (post : @Post State)
    (x : State) : Prop :=
  ∃ Inv : State → Prop, Inv x ∧
    ∀ y, Inv y → post y ∨ ∃ R : State → Prop, trans y R ∧ ∀ z, R z → Inv z

namespace Safely

variable {State : Type} {trans : State → @Post State → Prop} {post post' : @Post State}

theorem unfold {x : State} (h : Safely trans post x) :
    post x ∨ ∃ R : State → Prop, trans x R ∧ ∀ z, R z → Safely trans post z :=
  let ⟨Inv, hx, hInv⟩ := h
  (hInv x hx).imp id fun ⟨R, hT, hR⟩ => ⟨R, hT, fun z hz => ⟨Inv, hR z hz, hInv⟩⟩

theorem fold {x : State}
    (h : post x ∨ ∃ R : State → Prop, trans x R ∧ ∀ z, R z → Safely trans post z) :
    Safely trans post x :=
  ⟨fun y => post y ∨ ∃ R, trans y R ∧ ∀ z, R z → Safely trans post z, h,
    fun _ hy => hy.imp id fun ⟨R, hT, hR⟩ => ⟨R, hT, fun z hz => (hR z hz).unfold⟩⟩

theorem mono (hp : ∀ x, post x → post' x) {x : State} (h : Safely trans post x) :
    Safely trans post' x :=
  let ⟨Inv, hx, hInv⟩ := h
  ⟨Inv, hx, fun y hy => (hInv y hy).imp (hp y) id⟩

theorem of_eventually {x : State} (h : Eventually trans post x) : Safely trans post x :=
  ⟨Eventually trans post, h, fun _ hy => by
    cases hy with
    | done _ hp => exact .inl hp
    | step _ mid hT hmid => exact .inr ⟨mid, hT, hmid⟩⟩

theorem of_eventually_safely {x : State} {mid : State → Prop} (h : Eventually trans mid x)
    (hk : ∀ y, mid y → Safely trans post y) : Safely trans post x := by
  induction h with
  | done y hm => exact hk y hm
  | step _ m hT _ ih => exact fold (.inr ⟨m, hT, ih⟩)

theorem post_of_stuck {x : State} (h : Safely trans post x) (hs : ∀ R, ¬ trans x R) : post x :=
  h.unfold.resolve_right fun ⟨R, hT, _⟩ => hs R hT

theorem sim {State₂ : Type} {trans₂ : State₂ → @Post State₂ → Prop} (Rel : State → State₂ → Prop)
    (hsim : ∀ x y R, Rel x y → trans x R → trans₂ y (fun y' => ∃ x', Rel x' y' ∧ R x'))
    {x : State} {y : State₂} (hxy : Rel x y) (h : Safely trans post x) :
    Safely trans₂ (fun y' => ∃ x', Rel x' y' ∧ post x') y :=
  let ⟨Inv, hx, hInv⟩ := h
  ⟨fun y' => ∃ x', Rel x' y' ∧ Inv x', ⟨x, hxy, hx⟩, fun y' ⟨x', hr, hi⟩ =>
    (hInv x' hi).imp (⟨x', hr, ·⟩) fun ⟨R, hT, hR⟩ =>
      ⟨_, hsim x' y' R hr hT, fun _ ⟨x'', hr'', hR''⟩ => ⟨x'', hr'', hR x'' hR''⟩⟩⟩

end Safely

end
