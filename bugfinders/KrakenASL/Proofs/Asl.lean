module

public import KrakenASL.Step

/-! # Lemmas about the ASL runtime and the spec's monad, for evaluating the spec in proofs -/

@[expose] public section

namespace KrakenASL.Asl

namespace Outcome

@[simp] theorem pure_eq {ε α} (a : α) : (pure a : Outcome ε α) = .ok a := rfl

@[simp] theorem ok_bind {ε α β} (a : α) (f : α → Outcome ε β) : (Outcome.ok a >>= f) = f a := rfl

@[simp] theorem bind_ok {ε α β} (a : α) (f : α → Outcome ε β) : (Outcome.ok a).bind f = f a := rfl

@[simp] theorem All_ok {ε α} (P : α → Prop) (Q : ε → Prop) (a : α) :
    (Outcome.ok a : Outcome ε α).All P Q = P a := rfl

theorem bind_assoc' {ε α β γ} (x : Outcome ε α) (f : α → Outcome ε β) (g : β → Outcome ε γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by
  induction x with
  | ok a => rfl
  | exc e => rfl
  | fail m => rfl
  | chooseBits w k ih => simp only [bind]; congr; funext x; exact ih x
  | chooseInt k ih => simp only [bind]; congr; funext x; exact ih x

theorem bind_pure' {ε α} (x : Outcome ε α) : x.bind Outcome.ok = x := by
  induction x with
  | ok a => rfl
  | exc e => rfl
  | fail m => rfl
  | chooseBits w k ih => simp only [bind]; congr; funext x; exact ih x
  | chooseInt k ih => simp only [bind]; congr; funext x; exact ih x

instance {ε} : LawfulMonad (Outcome ε) := LawfulMonad.mk'
  (id_map := fun x => bind_pure' x)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc')

@[simp] theorem fail_bind {ε α β} (m : String) (f : α → Outcome ε β) :
    (Outcome.fail m >>= f) = .fail m := rfl

@[simp] theorem exc_bind {ε α β} (e : ε) (f : α → Outcome ε β) :
    (Outcome.exc e >>= f) = .exc e := rfl

end Outcome

@[simp] theorem get_run {σ ε} (s : σ) : (MonadStateOf.get : M σ ε σ).run s = .ok (s, s) := rfl

@[simp] theorem getThe_run {σ ε} (s : σ) : (getThe σ : M σ ε σ).run s = .ok (s, s) := rfl

@[simp] theorem modifyThe_run {σ ε} (f : σ → σ) (s : σ) :
    (modifyThe σ f : M σ ε Unit).run s = .ok ((), f s) := rfl

@[simp] theorem pure_run {σ ε α} (a : α) (s : σ) : (pure a : M σ ε α).run s = .ok (a, s) := rfl

@[simp] theorem bind_run {σ ε α β} (x : M σ ε α) (f : α → M σ ε β) (s : σ) :
    (x >>= f).run s = (x.run s).bind fun p => (f p.1).run p.2 := rfl

@[simp] theorem ite_run {σ ε α} (c : Prop) [Decidable c] (x y : M σ ε α) (s : σ) :
    (if c then x else y).run s = if c then x.run s else y.run s := by
  split <;> rfl

@[simp] theorem Outcome.ok_bind' {ε α β} (a : α) (f : α → Outcome ε β) :
    (Outcome.ok a).bind f = f a := rfl

@[simp] theorem Outcome.fail_bind' {ε α β} (m : String) (f : α → Outcome ε β) :
    (Outcome.fail m).bind f = .fail m := rfl

@[simp] theorem Outcome.map_ok {ε α β} (f : α → β) (a : α) :
    (f <$> (Outcome.ok a : Outcome ε α)) = .ok (f a) := rfl

@[simp] theorem fail_run {σ ε α} (msg : String) (s : σ) :
    (Asl.fail msg : M σ ε α).run s = .fail msg := rfl

@[simp] theorem arbBitVec_run {σ ε} (w : Nat) (s : σ) :
    (MonadAsl.arbBitVec w : M σ ε (BitVec w)).run s = .chooseBits w (fun x => .ok (x, s)) := rfl

namespace Bits

@[simp] theorem slice_eq {m} [Monad m] [MonadAsl m] (x : Bits) (lo n : Int) :
    (slice x lo n : m Bits) = if 0 ≤ lo ∧ 0 ≤ n ∧ lo + n ≤ x.w then
      pure ⟨n.toNat, (x.v >>> lo.toNat).setWidth n.toNat⟩
    else Asl.fail s!"slice [{lo} +: {n}] of a {x.w}-bit value" := rfl

end Bits

end KrakenASL.Asl
