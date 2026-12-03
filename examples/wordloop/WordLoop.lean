module

@[expose] public section

namespace WordLoop

def lshr64 (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (a.toNat >>> b.toNat)

inductive type : Type
| word : type
deriving Repr, BEq

@[reducible]
def type.Interp (t : type) : Type :=
  match t with
  | .word => BitVec 64

section var
variable (var : type → Type)
variable (label : List type → Type)
variable (fn : List type → type → Type)

def vars (l : List type) : Type :=
  match l with
  | .cons t ts => var t × vars ts
  | .nil => Unit

abbrev FnTy := List type × type

def fns (l : List FnTy) : Type :=
  match l with
  | .cons (argts, t_r) ts => fn argts t_r × fns ts
  | .nil => Unit

def FnWp (argts : List type) (t_r : type) : Type :=
  vars type.Interp argts → (type.Interp t_r → Prop) → Prop

inductive Op: List type → type → Type
  | const: BitVec 64 → Op [] .word
  | add: Op [.word, .word] .word
  | ceq: Op [.word, .word] .word
  | shl: Op [.word, .word] .word
  | lshr: Op [.word, .word] .word
  | cult: Op [.word, .word] .word

section body
variable (t : type)
inductive Body : Type
  | ret : var t → Body
  | call : ∀ {l_d t'}, fn l_d t' → vars var l_d → (var t' → Body) → Body
  | letin : ∀ {t'} (l : List type), vars var l → Op l t' → (var t' → Body) → Body
  | ifnz : var .word → Body → Body → Body
  | goto : ∀ {t'}, vars var t' → label t' → Body -- break/continue
  | loop : ∀ {t_c t_b : List type},
    vars var t_c
    → (label t_c → label t_b → vars var t_c → Body) -- support mutual goto blocks?
    → (vars var t_b → Body)
    → Body
  | unreach -- undefined behavior if executed
  -- load/store?
end body

section mod
variable (sig : List FnTy)
inductive Module : Type
  | letconst : ∀ {t'} (argts : List type), vars var argts → Op argts t' → (var t' → Module) → Module
  | letfn : ∀ {t_r} (argts : List type), (vars var argts → Body var label fn t_r) → (fn argts t_r → Module) → Module
  | export_ : fns fn sig → Module
end mod

def Op.Wp {t : type} : (argts : List type) → (op : Op argts t) → (args : vars type.Interp argts) → (Q : type.Interp t → Prop) → Prop
  | _, .const c, (), Q => Q c
  | _, .add, (a, b, ()), Q => Q (a+b)
  | _, .ceq, (a, b, ()), Q => Q (if a = b then 1 else 0)
  | _, .shl, (a, b, ()), Q => ∀ r, (b.toNat < 64 → r = a <<< b) → Q r
  | _, .lshr, (a, b, ()), Q => ∀ r, (b.toNat < 64 → r = lshr64 a b) → Q r
  | _, .cult, (a, b, ()), Q => Q (if a < b then 1 else 0)

abbrev Pre : List type → Type := fun t => vars type.Interp t → Prop

inductive Body.Wp {t : type} : (b : Body type.Interp Pre FnWp t) →  (Q : type.Interp t → Prop) → Prop
  | ret {Q v} : Q v → Wp (.ret v) Q
  | call {f x k Q Q'} :
    f x Q' →
    (∀ r, Q' r → Wp (k r) Q) →
    Wp (.call f x k) Q
  | letin {t' k Q} {Q' : type.Interp t' → Prop} {argts args op}:
    ((op.Wp argts args Q')) →
    (∀ x, Q' x → Wp (k x) Q) →
    Wp (.letin argts args op k) Q
  | ifnz {c Q} {e_t e_f} :
    (c ≠ 0 → Wp e_t Q) →
    (c = 0 →  Wp e_f Q) →
    Wp (.ifnz c e_t e_f) Q
  | goto {l Q} {arg} :
    l arg →
    Wp (.goto arg l) Q
  | loop {Q} {t_b t_c : List type} {arg body after} (P_c : Pre t_c) (P_b : Pre t_b) :
    Wp ( body P_c P_b arg) Q →
    (∀ arg_c, P_c arg_c → Wp (@Body.loop type.Interp Pre FnWp t t_c t_b arg_c body after) Q) →
    (∀ arg_b, P_b arg_b → Wp (after arg_b) Q) →
    Wp (@Body.loop type.Interp Pre FnWp t t_c t_b arg body after) Q

inductive Forall₂ (R : ∀ (F : FnTy), FnWp F.1 F.2 → FnWp F.1 F.2 → Prop) : ∀ sig, fns FnWp sig → fns FnWp sig → Prop
  | nil : Forall₂ R [] .unit .unit
  | cons {t : FnTy} {ts : List FnTy} {a b : FnWp t.1 t.2} {l_a l_b : fns FnWp ts} :
    R t a b → Forall₂ R ts l_a l_b → Forall₂ R (t::ts) (a, l_a) (b, l_b)

def Module.Wp {sig : List FnTy} (m : Module type.Interp Pre FnWp sig) (specs : fns FnWp sig) : Prop :=
  match m with
  | @letconst type.Interp Pre FnWp sig t' argts args op k =>
    ∃ (Q' : t'.Interp → Prop),
    op.Wp argts args Q' ∧
    (∀ x, (Q' x) → Wp (k x) specs)
  | @letfn type.Interp Pre FnWp sig t_r argts f k =>
    ∃ (F : FnWp argts t_r),
    (∀ args (Q : t_r.Interp → Prop), F args Q → Body.Wp (f args) Q)  ∧
    Wp (k F) specs
  | export_ funcs =>
    Forall₂ (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs funcs

end var

deriving instance DecidableEq for type

section Interpreter

inductive Res (α : Type) : Type
  | ok (v : α)
  | stuck
  | outOfFuel
  deriving DecidableEq, Repr

def Res.bind {α β : Type} (x : Res α) (f : α → Res β) : Res β :=
  match x with
  | .ok v => f v
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel

def Res.Sat {α : Type} (Q : α → Prop) : Res α → Prop
  | .ok v => Q v
  | .stuck => False
  | .outOfFuel => True

theorem Res.Sat.bind {α β : Type} {x : Res α} {f : α → Res β} {P : α → Prop} {Q : β → Prop}
    (hx : x.Sat P) (hf : ∀ v, P v → (f v).Sat Q) : (x.bind f).Sat Q := by
  cases x with
  | ok v => exact hf v hx
  | stuck => exact hx
  | outOfFuel => exact hx

abbrev AnyVal : Type := (t : type) × t.Interp

def AnyVal.get (t : type) (x : AnyVal) : Res t.Interp :=
  if h : x.1 = t then .ok (h ▸ x.2) else .stuck

theorem AnyVal.get_mk (t : type) (v : t.Interp) : AnyVal.get t ⟨t, v⟩ = .ok v :=
  dite_eq_left rfl

abbrev XLabel (ts : List type) : Type := vars type.Interp ts → Res AnyVal

abbrev XFn (argts : List type) (t_r : type) : Type := vars type.Interp argts → Res t_r.Interp

def Op.eval {t : type} : (argts : List type) → Op argts t → vars type.Interp argts → type.Interp t
  | _, .const c, () => c
  | _, .add, (a, b, ()) => a + b
  | _, .ceq, (a, b, ()) => if a = b then 1 else 0
  | _, .cult, (a, b, ()) => if a < b then 1 else 0
  | _, .shl, (a, b, ()) => a <<< b
  | _, .lshr, (a, b, ()) => lshr64 a b

def runLoop {α : Type} (step : (α → Res AnyVal) → α → Res AnyVal) : (fuel : Nat) → α → Res AnyVal
  | 0, _ => .outOfFuel
  | fuel + 1, a => step (runLoop step fuel) a

def Body.run (fuel : Nat) {t : type} : Body type.Interp XLabel XFn t → Res AnyVal
  | .ret v => .ok ⟨t, v⟩
  | .call f x k => (f x).bind fun r => run fuel (k r)
  | .letin argts args op k => run fuel (k (op.eval argts args))
  | .ifnz c e_t e_f => if c = 0 then run fuel e_f else run fuel e_t
  | .goto arg l => l arg
  | .loop init body after =>
    let break_ := fun b => run fuel (after b)
    runLoop (fun continue_ a => run fuel (body continue_ break_ a)) fuel init
  | .unreach => .stuck

def Module.run (fuel : Nat) {sig : List FnTy} : Module type.Interp XLabel XFn sig → fns XFn sig
  | .letconst argts args op k => run fuel (k (op.eval argts args))
  | .letfn (t_r := t_r) _ f k =>
    run fuel (k fun args => (Body.run fuel (f args)).bind (AnyVal.get t_r))
  | .export_ funcs => funcs

end Interpreter

section Simulation
variable {var : type → Type} {L₁ L₂ : List type → Type} {F₁ F₂ : List type → type → Type}

inductive Body.Sim (RL : ∀ ts, L₁ ts → L₂ ts → Prop) (RF : ∀ as t, F₁ as t → F₂ as t → Prop)
    {t : type} : Body var L₁ F₁ t → Body var L₂ F₂ t → Prop
  | ret {v : var t} : Sim RL RF (.ret v) (.ret v)
  | call {l_d : List type} {t' : type} {f₁ : F₁ l_d t'} {f₂ : F₂ l_d t'} {x : vars var l_d}
      {k₁ : var t' → Body var L₁ F₁ t} {k₂ : var t' → Body var L₂ F₂ t} :
      RF l_d t' f₁ f₂ → (∀ r, Sim RL RF (k₁ r) (k₂ r)) → Sim RL RF (.call f₁ x k₁) (.call f₂ x k₂)
  | letin {t' : type} {l : List type} {args : vars var l} {op : Op l t'}
      {k₁ : var t' → Body var L₁ F₁ t} {k₂ : var t' → Body var L₂ F₂ t} :
      (∀ r, Sim RL RF (k₁ r) (k₂ r)) → Sim RL RF (.letin l args op k₁) (.letin l args op k₂)
  | ifnz {c : var .word} {a₁ b₁ : Body var L₁ F₁ t} {a₂ b₂ : Body var L₂ F₂ t} :
      Sim RL RF a₁ a₂ → Sim RL RF b₁ b₂ → Sim RL RF (.ifnz c a₁ b₁) (.ifnz c a₂ b₂)
  | goto {ts : List type} {arg : vars var ts} {l₁ : L₁ ts} {l₂ : L₂ ts} :
      RL ts l₁ l₂ → Sim RL RF (.goto arg l₁) (.goto arg l₂)
  | loop {t_c t_b : List type} {init : vars var t_c}
      {body₁ : L₁ t_c → L₁ t_b → vars var t_c → Body var L₁ F₁ t}
      {body₂ : L₂ t_c → L₂ t_b → vars var t_c → Body var L₂ F₂ t}
      {after₁ : vars var t_b → Body var L₁ F₁ t} {after₂ : vars var t_b → Body var L₂ F₂ t} :
      (∀ c₁ c₂ b₁ b₂, RL t_c c₁ c₂ → RL t_b b₁ b₂ →
        ∀ a, Sim RL RF (body₁ c₁ b₁ a) (body₂ c₂ b₂ a)) →
      (∀ a, Sim RL RF (after₁ a) (after₂ a)) →
      Sim RL RF (.loop init body₁ after₁) (.loop init body₂ after₂)
  | unreach : Sim RL RF .unreach .unreach

inductive FnsRel (RF : ∀ as t, F₁ as t → F₂ as t → Prop) :
    ∀ sig : List FnTy, fns F₁ sig → fns F₂ sig → Prop
  | nil : FnsRel RF [] () ()
  | cons {as : List type} {r : type} {ts : List FnTy} {a : F₁ as r} {b : F₂ as r}
      {la : fns F₁ ts} {lb : fns F₂ ts} :
      RF as r a b → FnsRel RF ts la lb → FnsRel RF ((as, r) :: ts) (a, la) (b, lb)

inductive Module.Sim (RF : ∀ as t, F₁ as t → F₂ as t → Prop) {sig : List FnTy} :
    Module var L₁ F₁ sig → Module var L₂ F₂ sig → Prop
  | letconst {t' : type} {argts : List type} {args : vars var argts} {op : Op argts t'}
      {k₁ : var t' → Module var L₁ F₁ sig} {k₂ : var t' → Module var L₂ F₂ sig} :
      (∀ r, Sim RF (k₁ r) (k₂ r)) →
      Sim RF (.letconst argts args op k₁) (.letconst argts args op k₂)
  | letfn {t_r : type} {argts : List type}
      {f₁ : vars var argts → Body var L₁ F₁ t_r} {f₂ : vars var argts → Body var L₂ F₂ t_r}
      {k₁ : F₁ argts t_r → Module var L₁ F₁ sig} {k₂ : F₂ argts t_r → Module var L₂ F₂ sig} :
      (∀ (RL : ∀ ts, L₁ ts → L₂ ts → Prop) args, Body.Sim RL RF (f₁ args) (f₂ args)) →
      (∀ g₁ g₂, RF argts t_r g₁ g₂ → Sim RF (k₁ g₁) (k₂ g₂)) →
      Sim RF (.letfn argts f₁ k₁) (.letfn argts f₂ k₂)
  | export_ {fs₁ : fns F₁ sig} {fs₂ : fns F₂ sig} :
      FnsRel RF sig fs₁ fs₂ → Sim RF (.export_ fs₁) (.export_ fs₂)

end Simulation

macro "sim_auto" : tactic => `(tactic| repeat (first | assumption | intro _ | constructor))

section Soundness

theorem Op.Wp_eval {t : type} {argts : List type} (op : Op argts t)
    (args : vars type.Interp argts) (Q : type.Interp t → Prop) (h : op.Wp argts args Q) :
    Q (op.eval argts args) := by
  cases op with
  | const | add | ceq | cult => exact h
  | shl | lshr => exact h _ (fun _ => rfl)

def LabelSound {t : type} (Q : t.Interp → Prop) : ∀ ts, Pre ts → XLabel ts → Prop :=
  fun _ P l => ∀ a, P a → (l a).Sat fun r => ∃ v, r = ⟨t, v⟩ ∧ Q v

def FnSound : ∀ as t, FnWp as t → XFn as t → Prop :=
  fun _ _ F f => ∀ args Q, F args Q → (f args).Sat Q

theorem Body.sound (fuel : Nat) {t : type} {Q : t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body type.Interp XLabel XFn t}
    (h : Body.Sim (LabelSound Q) FnSound b₁ b₂) (hw : Body.Wp b₁ Q) :
    (Body.run fuel b₂).Sat fun r => ∃ v, r = ⟨t, v⟩ ∧ Q v := by
  induction h with
  | ret =>
    cases hw with | ret hq =>
    exact ⟨_, rfl, hq⟩
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact (hf _ _ hfx).bind fun v hv => ih v (hk v hv)
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact ih _ (hk _ (Op.Wp_eval _ _ _ hop))
  | @ifnz c _ _ a₂ b₂ _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    by_cases hc : c = 0
    · rw [show Body.run fuel (.ifnz c a₂ b₂) = Body.run fuel b₂ from ite_eq_left hc]
      exact ihb (hf hc)
    · rw [show Body.run fuel (.ifnz c a₂ b₂) = Body.run fuel a₂ from ite_eq_right hc]
      exact iha (ht hc)
  | goto hl =>
    cases hw with | goto hp =>
    exact hl _ hp
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    have hrounds : ∀ n a, Body.Wp (.loop a body₁ after₁) Q →
        (runLoop (fun continue_ a =>
          Body.run fuel (body₂ continue_ (fun b => Body.run fuel (after₂ b)) a)) n a).Sat
          fun r => ∃ v, r = ⟨t, v⟩ ∧ Q v := by
      intro n
      induction n with
      | zero => exact fun _ _ => trivial
      | succ n ihn =>
        intro a hw
        cases hw with | loop P_c P_b hbody hcontinue hafter =>
        exact ihbody _ _ _ _ (fun a' ha' => ihn a' (hcontinue a' ha'))
          (fun b hb => ihafter b (hafter b hb)) a hbody
    exact hrounds fuel init hw
  | unreach => cases hw

theorem FnsRel.of_forall₂ {sig : List FnTy} {specs fs₁ : fns FnWp sig} {fs₂ : fns XFn sig}
    (hw : Forall₂ (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs fs₁)
    (hs : FnsRel FnSound sig fs₁ fs₂) : FnsRel FnSound sig specs fs₂ := by
  induction hs with
  | nil => cases hw; exact .nil
  | cons hf _ ih =>
    cases hw with | cons hab hrest =>
    exact .cons (fun args Q hq => hf args Q (hab args Q hq)) (ih hrest)

theorem Module.sound (fuel : Nat) {sig : List FnTy}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module type.Interp XLabel XFn sig}
    {specs : fns FnWp sig} (h : Module.Sim FnSound m₁ m₂) (hw : Module.Wp m₁ specs) :
    FnsRel FnSound sig specs (Module.run fuel m₂) := by
  induction h with
  | letconst _ ih =>
    obtain ⟨Q', hop, hk⟩ := hw
    exact ih _ (hk _ (Op.Wp_eval _ _ _ hop))
  | letfn hf _ ih =>
    obtain ⟨F, hF, hk⟩ := hw
    refine ih F _ (fun args Q hq => ?_) hk
    refine (Body.sound fuel (hf (LabelSound Q) args) (hF args Q hq)).bind ?_
    intro _ ⟨v, hr, hv⟩
    rw [hr, AnyVal.get_mk]
    exact hv
  | export_ hfs => exact FnsRel.of_forall₂ hw hfs

end Soundness

abbrev Program (as : List type) (r : type) : Type 1 :=
  ∀ (var : type → Type) (label : List type → Type) (fn : List type → type → Type),
    Module var label fn [(as, r)]

namespace Program
variable {as : List type} {r : type}

def Wp (m : Program as r) (spec : FnWp as r) : Prop :=
  Module.Wp (m type.Interp Pre FnWp) (spec, ())

def Parametric (m : Program as r) : Prop :=
  Module.Sim FnSound (m type.Interp Pre FnWp) (m type.Interp XLabel XFn)

def exec (m : Program as r) (args : vars type.Interp as) : Res r.Interp :=
  (Module.run (2 ^ 62) (m type.Interp XLabel XFn)).1 args

theorem exec_sat {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r} (hwp : m.Wp spec)
    {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) :
    (m.exec args).Sat Q := by
  have hs := Module.sound (2 ^ 62) hpar hwp
  unfold exec
  generalize Module.run (2 ^ 62) (m type.Interp XLabel XFn) = fs at hs
  cases hs with | cons hf _ => exact hf args Q hpre

theorem exec_sound {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r} (hwp : m.Wp spec)
    {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) {v : r.Interp}
    (hrun : m.exec args = .ok v) : Q v := by
  have h := exec_sat hpar hwp hpre
  rw [hrun] at h
  exact h

theorem exec_ne_stuck {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r}
    (hwp : m.Wp spec) {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) :
    m.exec args ≠ .stuck := by
  intro hrun
  have h := exec_sat hpar hwp hpre
  rw [hrun] at h
  exact h

end Program

section ProofRules

theorem Body.Wp.letin' {t t' : type} {argts : List type} {args : vars type.Interp argts}
    {op : Op argts t'} {k : type.Interp t' → Body type.Interp Pre FnWp t} {Q : type.Interp t → Prop}
    (h : op.Wp argts args (fun x => Body.Wp (k x) Q)) : Body.Wp (.letin argts args op k) Q :=
  .letin h (fun _ hx => hx)

theorem Body.Wp.loop_measure {t : type} {t_c t_b : List type}
    {body : Pre t_c → Pre t_b → vars type.Interp t_c → Body type.Interp Pre FnWp t}
    {after : vars type.Interp t_b → Body type.Interp Pre FnWp t} {Q : type.Interp t → Prop}
    (I : Nat → Pre t_c) (P_b : Pre t_b) {n : Nat} {arg : vars type.Interp t_c} (hinit : I n arg)
    (hbody : ∀ n a, I n a → Body.Wp (body (fun a' => ∃ m, m < n ∧ I m a') P_b a) Q)
    (hafter : ∀ b, P_b b → Body.Wp (after b) Q) : Body.Wp (.loop arg body after) Q :=
  .loop _ P_b (hbody n arg hinit) (fun _ ⟨_, _, ha⟩ => loop_measure I P_b ha hbody hafter) hafter
termination_by n

theorem Body.Wp.not_diverge {t : type} {after : vars type.Interp [] → Body type.Interp Pre FnWp t}
    {Q : type.Interp t → Prop} :
    ¬ Body.Wp (.loop (t_c := []) (t_b := []) () (fun continue_ _ a => .goto a continue_) after)
      Q := by
  intro h
  generalize hb : Body.loop (t_c := []) (t_b := []) () _ after = b at h
  induction h with
  | loop _ _ hbody _ _ _ ih _ =>
    cases hb
    cases hbody with | goto hp => exact ih _ hp rfl
  | _ => cases hb

macro "wp_let" : tactic => `(tactic| (refine Body.Wp.letin' ?_; dsimp only [Op.Wp]))

theorem flag_ne_zero {p : Prop} [Decidable p] : (if p then (1 : BitVec 64) else 0) ≠ 0 ↔ p := by
  by_cases h : p
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => by decide⟩
  · rw [ite_eq_right h]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

theorem flag_eq_zero {p : Prop} [Decidable p] : (if p then (1 : BitVec 64) else 0) = 0 ↔ ¬ p :=
  ⟨fun h hp => flag_ne_zero.mpr hp h, fun h => Decidable.byContradiction fun h' =>
    h (flag_ne_zero.mp h')⟩

end ProofRules

end WordLoop
