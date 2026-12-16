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

theorem Body.Wp.loop_induction {t : type} {t_c t_b : List type}
    {body : Pre t_c → Pre t_b → vars type.Interp t_c → Body type.Interp Pre FnWp t}
    {after : vars type.Interp t_b → Body type.Interp Pre FnWp t} {Q : type.Interp t → Prop}
    {motive : vars type.Interp t_c → Prop}
    (step : ∀ (P_c : Pre t_c) (P_b : Pre t_b) a, Body.Wp (body P_c P_b a) Q →
      (∀ a', P_c a' → motive a') → (∀ b, P_b b → Body.Wp (after b) Q) → motive a)
    {a : vars type.Interp t_c} (h : Body.Wp (.loop a body after) Q) : motive a := by
  generalize hl : Body.loop a body after = l at h
  induction h generalizing a with
  | loop P_c P_b hbody _ hafter _ ih _ =>
    cases hl
    exact step P_c P_b a hbody (fun a' ha' => ih a' ha' step rfl) hafter
  | _ => cases hl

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

/-- `r.Le r'`: `r'` is `r`, unless `r` ran out of fuel. More fuel only refines `outOfFuel`. -/
def Res.Le {α : Type} (r r' : Res α) : Prop := r = .outOfFuel ∨ r = r'

theorem Res.Le.refl {α : Type} (r : Res α) : r.Le r := .inr rfl

theorem Res.Le.bind {α β : Type} {x x' : Res α} {f f' : α → Res β}
    (hx : x.Le x') (hf : ∀ v, (f v).Le (f' v)) : (x.bind f).Le (x'.bind f') := by
  cases hx with
  | inl h => subst h; exact .inl rfl
  | inr h =>
    subst h
    cases x with
    | ok v => exact hf v
    | stuck => exact .inr rfl
    | outOfFuel => exact .inl rfl

theorem Res.Le.eq_ok {α : Type} {v : α} {r : Res α} (h : (Res.ok v).Le r) : r = .ok v := by
  cases h with
  | inl h => cases h
  | inr h => exact h.symm

def Res.isOk {α : Type} : Res α → Bool
  | .ok _ => true
  | .stuck => false
  | .outOfFuel => false

def Res.getOk {α : Type} : (r : Res α) → r.isOk = true → α
  | .ok v, _ => v

theorem Res.eq_ok_getOk {α : Type} : (r : Res α) → (h : r.isOk = true) → r = .ok (r.getOk h)
  | .ok _, _ => rfl

abbrev AnyVal : Type := (t : type) × t.Interp

def AnyVal.get (t : type) (x : AnyVal) : Res t.Interp :=
  if h : x.1 = t then .ok (h ▸ x.2) else .stuck

theorem AnyVal.get_mk (t : type) (v : t.Interp) : AnyVal.get t ⟨t, v⟩ = .ok v :=
  dite_eq_left rfl

/-- A label: given the remaining fuel and its arguments, the final answer of the function. -/
abbrev XLabel (ts : List type) : Type := Nat → vars type.Interp ts → Res AnyVal

/-- A function: given the fuel and its arguments, its result. -/
abbrev XFn (argts : List type) (t_r : type) : Type :=
  Nat → vars type.Interp argts → Res t_r.Interp

def Op.eval {t : type} : (argts : List type) → Op argts t → vars type.Interp argts → type.Interp t
  | _, .const c, () => c
  | _, .add, (a, b, ()) => a + b
  | _, .ceq, (a, b, ()) => if a = b then 1 else 0
  | _, .cult, (a, b, ()) => if a < b then 1 else 0
  | _, .shl, (a, b, ()) => a <<< b
  | _, .lshr, (a, b, ()) => lshr64 a b

/-- Each round costs one unit of fuel. The `continue` label of a round started with `fuel + 1`
restarts the loop with `fuel`, whatever fuel it is called with. -/
def runLoop {α : Type} (step : (Nat → α → Res AnyVal) → Nat → α → Res AnyVal) :
    Nat → α → Res AnyVal
  | 0, _ => .outOfFuel
  | fuel + 1, a => step (fun _ => runLoop step fuel) fuel a

def Body.run {t : type} : Nat → Body type.Interp XLabel XFn t → Res AnyVal
  | _, .ret v => .ok ⟨t, v⟩
  | fuel, .call f x k => (f fuel x).bind fun r => run fuel (k r)
  | fuel, .letin argts args op k => run fuel (k (op.eval argts args))
  | fuel, .ifnz c e_t e_f => if c = 0 then run fuel e_f else run fuel e_t
  | fuel, .goto arg l => l fuel arg
  | fuel, .loop init body after =>
    runLoop (fun continue_ f a => run f (body continue_ (fun f' b => run f' (after b)) a))
      fuel init
  | _, .unreach => .stuck

def Module.run {sig : List FnTy} : Module type.Interp XLabel XFn sig → fns XFn sig
  | .letconst argts args op k => run (k (op.eval argts args))
  | .letfn (t_r := t_r) _ f k =>
    run (k fun fuel args => (Body.run fuel (f args)).bind (AnyVal.get t_r))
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

/-! ### Inversion of `Sim` -/

section Inversion
variable {L₁ L₂ : List type → Type} {F₁ F₂ : List type → type → Type}
  {RL : ∀ ts, L₁ ts → L₂ ts → Prop} {RF : ∀ as t, F₁ as t → F₂ as t → Prop} {t : type}

theorem Body.Sim.call_k {l_d : List type} {t' : type} {f₁ : F₁ l_d t'} {f₂ : F₂ l_d t'}
    {x : vars type.Interp l_d} {k₁ : type.Interp t' → Body type.Interp L₁ F₁ t}
    {k₂ : type.Interp t' → Body type.Interp L₂ F₂ t}
    (h : Body.Sim RL RF (.call f₁ x k₁) (.call f₂ x k₂)) (r : type.Interp t') :
    Body.Sim RL RF (k₁ r) (k₂ r) := by
  cases h with | call _ hk => exact hk r

theorem Body.Sim.letin_k {t' : type} {l : List type} {args : vars type.Interp l} {op : Op l t'}
    {k₁ : type.Interp t' → Body type.Interp L₁ F₁ t}
    {k₂ : type.Interp t' → Body type.Interp L₂ F₂ t}
    (h : Body.Sim RL RF (.letin l args op k₁) (.letin l args op k₂)) (r : type.Interp t') :
    Body.Sim RL RF (k₁ r) (k₂ r) := by
  cases h with | letin hk => exact hk r

theorem Body.Sim.ifnz_t {c : type.Interp .word} {a₁ b₁ : Body type.Interp L₁ F₁ t}
    {a₂ b₂ : Body type.Interp L₂ F₂ t} (h : Body.Sim RL RF (.ifnz c a₁ b₁) (.ifnz c a₂ b₂)) :
    Body.Sim RL RF a₁ a₂ := by
  cases h with | ifnz ha _ => exact ha

theorem Body.Sim.ifnz_f {c : type.Interp .word} {a₁ b₁ : Body type.Interp L₁ F₁ t}
    {a₂ b₂ : Body type.Interp L₂ F₂ t} (h : Body.Sim RL RF (.ifnz c a₁ b₁) (.ifnz c a₂ b₂)) :
    Body.Sim RL RF b₁ b₂ := by
  cases h with | ifnz _ hb => exact hb

theorem Body.Sim.loop_body {t_c t_b : List type} {init : vars type.Interp t_c}
    {body₁ : L₁ t_c → L₁ t_b → vars type.Interp t_c → Body type.Interp L₁ F₁ t}
    {body₂ : L₂ t_c → L₂ t_b → vars type.Interp t_c → Body type.Interp L₂ F₂ t}
    {after₁ : vars type.Interp t_b → Body type.Interp L₁ F₁ t}
    {after₂ : vars type.Interp t_b → Body type.Interp L₂ F₂ t}
    (h : Body.Sim RL RF (.loop init body₁ after₁) (.loop init body₂ after₂)) :
    ∀ c₁ c₂ b₁ b₂, RL t_c c₁ c₂ → RL t_b b₁ b₂ →
      ∀ a, Body.Sim RL RF (body₁ c₁ b₁ a) (body₂ c₂ b₂ a) := by
  cases h with | loop hb _ => exact hb

theorem Body.Sim.loop_after {t_c t_b : List type} {init : vars type.Interp t_c}
    {body₁ : L₁ t_c → L₁ t_b → vars type.Interp t_c → Body type.Interp L₁ F₁ t}
    {body₂ : L₂ t_c → L₂ t_b → vars type.Interp t_c → Body type.Interp L₂ F₂ t}
    {after₁ : vars type.Interp t_b → Body type.Interp L₁ F₁ t}
    {after₂ : vars type.Interp t_b → Body type.Interp L₂ F₂ t}
    (h : Body.Sim RL RF (.loop init body₁ after₁) (.loop init body₂ after₂)) :
    ∀ b, Body.Sim RL RF (after₁ b) (after₂ b) := by
  cases h with | loop _ ha => exact ha

variable {sig : List FnTy}

theorem Module.Sim.letconst_k {t' : type} {argts : List type} {args : vars type.Interp argts}
    {op : Op argts t'} {k₁ : type.Interp t' → Module type.Interp L₁ F₁ sig}
    {k₂ : type.Interp t' → Module type.Interp L₂ F₂ sig}
    (h : Module.Sim RF (.letconst argts args op k₁) (.letconst argts args op k₂))
    (r : type.Interp t') : Module.Sim RF (k₁ r) (k₂ r) := by
  cases h with | letconst hk => exact hk r

theorem Module.Sim.letfn_body {t_r : type} {argts : List type}
    {f₁ : vars type.Interp argts → Body type.Interp L₁ F₁ t_r}
    {f₂ : vars type.Interp argts → Body type.Interp L₂ F₂ t_r}
    {k₁ : F₁ argts t_r → Module type.Interp L₁ F₁ sig}
    {k₂ : F₂ argts t_r → Module type.Interp L₂ F₂ sig}
    (h : Module.Sim RF (.letfn argts f₁ k₁) (.letfn argts f₂ k₂)) :
    ∀ (RL : ∀ ts, L₁ ts → L₂ ts → Prop) args, Body.Sim RL RF (f₁ args) (f₂ args) := by
  cases h with | letfn hf _ => exact hf

theorem Module.Sim.letfn_k {t_r : type} {argts : List type}
    {f₁ : vars type.Interp argts → Body type.Interp L₁ F₁ t_r}
    {f₂ : vars type.Interp argts → Body type.Interp L₂ F₂ t_r}
    {k₁ : F₁ argts t_r → Module type.Interp L₁ F₁ sig}
    {k₂ : F₂ argts t_r → Module type.Interp L₂ F₂ sig}
    (h : Module.Sim RF (.letfn argts f₁ k₁) (.letfn argts f₂ k₂)) :
    ∀ g₁ g₂, RF argts t_r g₁ g₂ → Module.Sim RF (k₁ g₁) (k₂ g₂) := by
  cases h with | letfn _ hk => exact hk

end Inversion

/-! ### Partial correctness -/

def LabelSound {t : type} (Q : t.Interp → Prop) : ∀ ts, Pre ts → XLabel ts → Prop :=
  fun _ P l => ∀ fuel a, P a → (l fuel a).Sat fun r => ∃ v, r = ⟨t, v⟩ ∧ Q v

def FnSound : ∀ as t, FnWp as t → XFn as t → Prop :=
  fun _ _ F f => ∀ args Q, F args Q → ∀ fuel, (f fuel args).Sat Q

theorem Body.sound (fuel : Nat) {t : type} {Q : t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body type.Interp XLabel XFn t}
    (h : Body.Sim (LabelSound Q) FnSound b₁ b₂) (hw : Body.Wp b₁ Q) :
    (Body.run fuel b₂).Sat fun r => ∃ v, r = ⟨t, v⟩ ∧ Q v := by
  induction h generalizing fuel with
  | ret =>
    cases hw with | ret hq =>
    exact ⟨_, rfl, hq⟩
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact (hf _ _ hfx fuel).bind fun v hv => ih v fuel (hk v hv)
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact ih _ fuel (hk _ (Op.Wp_eval _ _ _ hop))
  | @ifnz c _ _ a₂ b₂ _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    by_cases hc : c = 0
    · rw [show Body.run fuel (.ifnz c a₂ b₂) = Body.run fuel b₂ from ite_eq_left hc]
      exact ihb fuel (hf hc)
    · rw [show Body.run fuel (.ifnz c a₂ b₂) = Body.run fuel a₂ from ite_eq_right hc]
      exact iha fuel (ht hc)
  | goto hl =>
    cases hw with | goto hp =>
    exact hl fuel _ hp
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    have hrounds : ∀ n a, Body.Wp (.loop a body₁ after₁) Q →
        (runLoop (fun continue_ f a =>
          Body.run f (body₂ continue_ (fun f' b => Body.run f' (after₂ b)) a)) n a).Sat
          fun r => ∃ v, r = ⟨t, v⟩ ∧ Q v := by
      intro n
      induction n with
      | zero => exact fun _ _ => trivial
      | succ n ihn =>
        intro a hw
        cases hw with | loop P_c P_b hbody hcontinue hafter =>
        exact ihbody _ _ _ _ (fun _ a' ha' => ihn a' (hcontinue a' ha'))
          (fun f b hb => ihafter b f (hafter b hb)) a n hbody
    exact hrounds fuel init hw
  | unreach => cases hw

theorem FnsRel.of_forall₂ {RF : ∀ as t, FnWp as t → XFn as t → Prop}
    (hRF : ∀ as t (F G : FnWp as t) f, (∀ args Q, F args Q → G args Q) → RF as t G f →
      RF as t F f)
    {sig : List FnTy} {specs fs₁ : fns FnWp sig} {fs₂ : fns XFn sig}
    (hw : Forall₂ (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs fs₁)
    (hs : FnsRel RF sig fs₁ fs₂) : FnsRel RF sig specs fs₂ := by
  induction hs with
  | nil => cases hw; exact .nil
  | cons hf _ ih =>
    cases hw with | cons hab hrest =>
    exact .cons (hRF _ _ _ _ _ hab hf) (ih hrest)

theorem Module.sound {sig : List FnTy}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module type.Interp XLabel XFn sig}
    {specs : fns FnWp sig} (h : Module.Sim FnSound m₁ m₂) (hw : Module.Wp m₁ specs) :
    FnsRel FnSound sig specs (Module.run m₂) := by
  induction h with
  | letconst _ ih =>
    obtain ⟨Q', hop, hk⟩ := hw
    exact ih _ (hk _ (Op.Wp_eval _ _ _ hop))
  | letfn hf _ ih =>
    obtain ⟨F, hF, hk⟩ := hw
    refine ih F _ (fun args Q hq fuel => ?_) hk
    refine (Body.sound fuel (hf (LabelSound Q) args) (hF args Q hq)).bind ?_
    intro _ ⟨v, hr, hv⟩
    rw [hr, AnyVal.get_mk]
    exact hv
  | export_ hfs =>
    exact FnsRel.of_forall₂ (fun _ _ _ _ _ hFG hG args Q hq => hG args Q (hFG args Q hq)) hw hfs

/-! ### Monotonicity in fuel -/

/-- Up to fuel `M`, `l₂` with more fuel refines `l₁`. -/
def LabelMono (M : Nat) : ∀ ts, XLabel ts → XLabel ts → Prop :=
  fun _ l₁ l₂ => ∀ m₁ m₂ a, m₁ ≤ m₂ → m₁ ≤ M → (l₁ m₁ a).Le (l₂ m₂ a)

def FnMono (M : Nat) : ∀ as t, XFn as t → XFn as t → Prop :=
  fun _ _ f₁ f₂ => ∀ m₁ m₂ a, m₁ ≤ m₂ → m₁ ≤ M → (f₁ m₁ a).Le (f₂ m₂ a)

theorem Body.mono (M : Nat) {t : type} {b₁ b₂ : Body type.Interp XLabel XFn t}
    (h : Body.Sim (LabelMono M) (FnMono M) b₁ b₂) :
    ∀ m₁ m₂, m₁ ≤ m₂ → m₁ ≤ M → (Body.run m₁ b₁).Le (Body.run m₂ b₂) := by
  induction h with
  | ret => exact fun _ _ _ _ => .refl _
  | call hf _ ih =>
    exact fun m₁ m₂ h12 h1 => Res.Le.bind (hf m₁ m₂ _ h12 h1) fun r => ih r m₁ m₂ h12 h1
  | letin _ ih => exact fun m₁ m₂ h12 h1 => ih _ m₁ m₂ h12 h1
  | @ifnz c a₁ b₁ a₂ b₂ _ _ iha ihb =>
    intro m₁ m₂ h12 h1
    by_cases hc : c = 0
    · rw [show Body.run m₁ (.ifnz c a₁ b₁) = Body.run m₁ b₁ from ite_eq_left hc,
        show Body.run m₂ (.ifnz c a₂ b₂) = Body.run m₂ b₂ from ite_eq_left hc]
      exact ihb m₁ m₂ h12 h1
    · rw [show Body.run m₁ (.ifnz c a₁ b₁) = Body.run m₁ a₁ from ite_eq_right hc,
        show Body.run m₂ (.ifnz c a₂ b₂) = Body.run m₂ a₂ from ite_eq_right hc]
      exact iha m₁ m₂ h12 h1
  | goto hl => exact fun m₁ m₂ h12 h1 => hl m₁ m₂ _ h12 h1
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    have hrounds : ∀ n₁ n₂ a, n₁ ≤ n₂ → n₁ ≤ M →
        (runLoop (fun continue_ f a =>
          Body.run f (body₁ continue_ (fun f' b => Body.run f' (after₁ b)) a)) n₁ a).Le
        (runLoop (fun continue_ f a =>
          Body.run f (body₂ continue_ (fun f' b => Body.run f' (after₂ b)) a)) n₂ a) := by
      intro n₁
      induction n₁ with
      | zero => exact fun _ _ _ _ => .inl rfl
      | succ k ihk =>
        intro n₂ a h12 h1
        cases n₂ with
        | zero => exact absurd h12 (Nat.not_succ_le_zero k)
        | succ j =>
          have hkj : k ≤ j := Nat.le_of_succ_le_succ h12
          have hkM : k ≤ M := Nat.le_trans (Nat.le_succ k) h1
          exact ihbody _ _ _ _ (fun _ _ a' _ _ => ihk j a' hkj hkM)
            (fun m₁ m₂ b h12' h1' => ihafter b m₁ m₂ h12' h1') a k j hkj hkM
    exact fun m₁ m₂ h12 h1 => hrounds m₁ m₂ init h12 h1
  | unreach => exact fun _ _ _ _ => .refl _

theorem Module.mono (M : Nat) {sig : List FnTy} {m₁ m₂ : Module type.Interp XLabel XFn sig}
    (h : Module.Sim (FnMono M) m₁ m₂) : FnsRel (FnMono M) sig (Module.run m₁) (Module.run m₂) := by
  induction h with
  | letconst _ ih => exact ih _
  | letfn hf _ ih =>
    exact ih _ _ fun m₁ m₂ args h12 h1 =>
      Res.Le.bind (Body.mono M (hf (LabelMono M) args) m₁ m₂ h12 h1) fun _ => .refl _
  | export_ hfs => exact hfs

/-! ### Total correctness -/

def LabelTotal {t : type} (Q : t.Interp → Prop) : ∀ ts, Pre ts → XLabel ts → Prop :=
  fun _ P l => ∀ a, P a → ∃ v, Q v ∧ ∃ N, ∀ fuel, N ≤ fuel → l fuel a = .ok ⟨t, v⟩

def FnTotal : ∀ as t, FnWp as t → XFn as t → Prop :=
  fun _ _ F f => ∀ args Q, F args Q → ∃ v, Q v ∧ ∃ N, ∀ fuel, N ≤ fuel → f fuel args = .ok v

theorem Body.sound_total {t : type} {Q : t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body type.Interp XLabel XFn t}
    (h : Body.Sim (LabelTotal Q) FnTotal b₁ b₂)
    (hm : ∀ M, Body.Sim (LabelMono M) (FnMono M) b₂ b₂) (hw : Body.Wp b₁ Q) :
    ∃ v, Q v ∧ ∃ N, ∀ fuel, N ≤ fuel → Body.run fuel b₂ = .ok ⟨t, v⟩ := by
  induction h with
  | ret =>
    cases hw with | ret hq =>
    exact ⟨_, hq, 0, fun _ _ => rfl⟩
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    obtain ⟨r, hr, N₁, hN₁⟩ := hf _ _ hfx
    obtain ⟨v, hv, N₂, hN₂⟩ := ih r (fun M => (hm M).call_k r) (hk r hr)
    refine ⟨v, hv, N₁ + N₂, fun fuel hfuel => ?_⟩
    show Res.bind _ _ = _
    rw [hN₁ fuel (Nat.le_trans (Nat.le_add_right N₁ N₂) hfuel)]
    exact hN₂ fuel (Nat.le_trans (Nat.le_add_left N₂ N₁) hfuel)
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact ih _ (fun M => (hm M).letin_k _) (hk _ (Op.Wp_eval _ _ _ hop))
  | @ifnz c _ _ a₂ b₂ _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    by_cases hc : c = 0
    · obtain ⟨v, hv, N, hN⟩ := ihb (fun M => (hm M).ifnz_f) (hf hc)
      refine ⟨v, hv, N, fun fuel hfuel => ?_⟩
      rw [show Body.run fuel (.ifnz c a₂ b₂) = Body.run fuel b₂ from ite_eq_left hc]
      exact hN fuel hfuel
    · obtain ⟨v, hv, N, hN⟩ := iha (fun M => (hm M).ifnz_t) (ht hc)
      refine ⟨v, hv, N, fun fuel hfuel => ?_⟩
      rw [show Body.run fuel (.ifnz c a₂ b₂) = Body.run fuel a₂ from ite_eq_right hc]
      exact hN fuel hfuel
  | goto hl =>
    cases hw with | goto hp =>
    exact hl _ hp
  | @loop t_c t_b init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    -- The interpreter's pieces.
    let B : XLabel t_b := fun f' b => Body.run f' (after₂ b)
    let step : XLabel t_c → Nat → vars type.Interp t_c → Res AnyVal :=
      fun continue_ f a => Body.run f (body₂ continue_ B a)
    -- The ideal `continue` label: restart with the fuel it is given.
    let D : XLabel t_c := fun f a => runLoop step f a
    have hmB : ∀ M, LabelMono M t_b B B := fun M m₁ m₂ b h12 h1 =>
      Body.mono M ((hm M).loop_after b) m₁ m₂ h12 h1
    have hmD : ∀ M, LabelMono M t_c D D := fun M m₁ m₂ a h12 h1 =>
      Body.mono M (.loop ((hm M).loop_body) ((hm M).loop_after) (init := a)) m₁ m₂ h12 h1
    refine Body.Wp.loop_induction (motive := fun a =>
      ∃ v, Q v ∧ ∃ N, ∀ fuel, N ≤ fuel → runLoop step fuel a = .ok ⟨t, v⟩) ?_ hw
    intro P_c P_b a hbody hcont hafter
    obtain ⟨v, hv, N, hN⟩ := ihbody P_c D P_b B hcont
      (fun b hb => ihafter b (fun M => (hm M).loop_after b) (hafter b hb)) a
      (fun M => (hm M).loop_body D D B B (hmD M) (hmB M) a) hbody
    refine ⟨v, hv, N + 1, fun fuel hfuel => ?_⟩
    cases fuel with
    | zero => exact absurd hfuel (Nat.not_succ_le_zero N)
    | succ j =>
      -- Round `j + 1` runs the body with the capped label `fun _ => runLoop step j`, which
      -- refines `D` up to fuel `j`.
      have hDC : LabelMono j t_c D (fun _ => runLoop step j) := fun m₁ _ a' _ h1 =>
        hmD j m₁ j a' h1 h1
      have hle := Body.mono j ((hm j).loop_body D (fun _ => runLoop step j) B B hDC (hmB j) a)
        j j (Nat.le_refl j) (Nat.le_refl j)
      rw [hN j (Nat.le_of_succ_le_succ hfuel)] at hle
      exact hle.eq_ok
  | unreach => cases hw

theorem Module.sound_total {sig : List FnTy}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module type.Interp XLabel XFn sig}
    {specs : fns FnWp sig} (h : Module.Sim FnTotal m₁ m₂)
    (hm : ∀ M, Module.Sim (FnMono M) m₂ m₂) (hw : Module.Wp m₁ specs) :
    FnsRel FnTotal sig specs (Module.run m₂) := by
  induction h with
  | letconst _ ih =>
    obtain ⟨Q', hop, hk⟩ := hw
    exact ih _ (fun M => (hm M).letconst_k _) (hk _ (Op.Wp_eval _ _ _ hop))
  | @letfn t_r argts f₁ f₂ k₁ k₂ hf _ ih =>
    obtain ⟨F, hF, hk⟩ := hw
    let g : XFn argts t_r := fun fuel args => (Body.run fuel (f₂ args)).bind (AnyVal.get t_r)
    have hg : FnTotal argts t_r F g := fun args Q hq => by
      obtain ⟨v, hv, N, hN⟩ := Body.sound_total (hf (LabelTotal Q) args)
        (fun M => (hm M).letfn_body (LabelMono M) args) (hF args Q hq)
      refine ⟨v, hv, N, fun fuel hfuel => ?_⟩
      show Res.bind _ _ = _
      rw [hN fuel hfuel]
      exact AnyVal.get_mk t_r v
    have hmg : ∀ M, FnMono M argts t_r g g := fun M m₁ m₂ args h12 h1 =>
      Res.Le.bind (Body.mono M ((hm M).letfn_body (LabelMono M) args) m₁ m₂ h12 h1)
        fun _ => .refl _
    exact ih F g hg (fun M => (hm M).letfn_k g g (hmg M)) hk
  | export_ hfs =>
    exact FnsRel.of_forall₂ (fun _ _ _ _ _ hFG hG args Q hq => hG args Q (hFG args Q hq)) hw hfs

end Soundness

abbrev Program (as : List type) (r : type) : Type 1 :=
  ∀ (var : type → Type) (label : List type → Type) (fn : List type → type → Type),
    Module var label fn [(as, r)]

namespace Program
variable {as : List type} {r : type}

def Wp (m : Program as r) (spec : FnWp as r) : Prop :=
  Module.Wp (m type.Interp Pre FnWp) (spec, ())

/-- Any two readings of `m` are the same syntax tree. `sim_auto` proves it. -/
def Parametric (m : Program as r) : Prop :=
  ∀ {L₁ L₂ : List type → Type} {F₁ F₂ : List type → type → Type}
    (RF : ∀ as t, F₁ as t → F₂ as t → Prop),
    Module.Sim RF (m type.Interp L₁ F₁) (m type.Interp L₂ F₂)

def run (m : Program as r) (fuel : Nat) (args : vars type.Interp as) : Res r.Interp :=
  (Module.run (m type.Interp XLabel XFn)).1 fuel args

def exec (m : Program as r) (args : vars type.Interp as) : Res r.Interp :=
  m.run (2 ^ 62) args

theorem run_sat {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r} (hwp : m.Wp spec)
    {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) (fuel : Nat) :
    (m.run fuel args).Sat Q := by
  have hs := Module.sound (hpar FnSound) hwp
  unfold run
  generalize Module.run (m type.Interp XLabel XFn) = fs at hs
  cases hs with | cons hf _ => exact hf args Q hpre fuel

/-- Total correctness: with enough fuel, the run returns a value satisfying `Q`. -/
theorem run_total {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r} (hwp : m.Wp spec)
    {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) :
    ∃ v, Q v ∧ ∃ fuel₀, ∀ fuel, fuel₀ ≤ fuel → m.run fuel args = .ok v := by
  have hs := Module.sound_total (hpar FnTotal) (fun M => hpar (FnMono M)) hwp
  unfold run
  generalize Module.run (m type.Interp XLabel XFn) = fs at hs
  cases hs with | cons hf _ => exact hf args Q hpre

/-- More fuel only refines `outOfFuel`; no `Wp` needed. -/
theorem run_mono {m : Program as r} (hpar : m.Parametric) (args : vars type.Interp as)
    {fuel₁ fuel₂ : Nat} (h : fuel₁ ≤ fuel₂) : (m.run fuel₁ args).Le (m.run fuel₂ args) := by
  have hs := Module.mono fuel₁ (hpar (FnMono fuel₁))
  unfold run
  generalize Module.run (m type.Interp XLabel XFn) = fs at hs
  cases hs with | cons hf _ => exact hf fuel₁ fuel₂ args h (Nat.le_refl fuel₁)

theorem run_ne_outOfFuel {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r}
    (hwp : m.Wp spec) {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) :
    ∃ fuel₀, ∀ fuel, fuel₀ ≤ fuel → m.run fuel args ≠ .outOfFuel := by
  obtain ⟨v, _, fuel₀, hok⟩ := run_total hpar hwp hpre
  refine ⟨fuel₀, fun fuel hfuel h => ?_⟩
  rw [hok fuel hfuel] at h
  cases h

theorem run_terminates {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r}
    (hwp : m.Wp spec) {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) :
    ∃ fuel₀, ∀ fuel, fuel₀ ≤ fuel → m.run fuel args ≠ .outOfFuel ∧ m.run fuel args ≠ .stuck := by
  obtain ⟨v, _, fuel₀, hok⟩ := run_total hpar hwp hpre
  refine ⟨fuel₀, fun fuel hfuel => ?_⟩
  rw [hok fuel hfuel]
  exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem run_sound {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r} (hwp : m.Wp spec)
    {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) {fuel : Nat}
    {v : r.Interp} (hrun : m.run fuel args = .ok v) : Q v := by
  have h := run_sat hpar hwp hpre fuel
  rw [hrun] at h
  exact h

theorem run_ne_stuck {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r}
    (hwp : m.Wp spec) {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q)
    (fuel : Nat) : m.run fuel args ≠ .stuck := by
  intro hrun
  have h := run_sat hpar hwp hpre fuel
  rw [hrun] at h
  exact h

theorem exec_sat {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r} (hwp : m.Wp spec)
    {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) :
    (m.exec args).Sat Q :=
  run_sat hpar hwp hpre (2 ^ 62)

theorem exec_sound {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r} (hwp : m.Wp spec)
    {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) {v : r.Interp}
    (hrun : m.exec args = .ok v) : Q v :=
  run_sound hpar hwp hpre hrun

theorem exec_ne_stuck {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r}
    (hwp : m.Wp spec) {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) :
    m.exec args ≠ .stuck :=
  run_ne_stuck hpar hwp hpre (2 ^ 62)

def fuelStepRel (P : Nat → Bool) (m n : Nat) : Prop :=
  m = n + 1 ∧ P n = false

theorem fuelAcc_aux (P : Nat → Bool) :
    ∀ k n, P (n + k) = true → Acc (fuelStepRel P) n
  | 0, n, h => Acc.intro n fun _ ⟨_, hfalse⟩ => by
    change P n = true at h
    rw [h] at hfalse
    exact Bool.noConfusion hfalse
  | k + 1, n, h => Acc.intro n fun m ⟨hm, _⟩ => by
    subst hm
    exact fuelAcc_aux P k (n + 1) (by rw [Nat.succ_add]; exact h)

def findFuelAux (P : Nat → Bool) : (n : Nat) → Acc (fuelStepRel P) n → {m : Nat // P m = true} :=
  fun n hacc => WellFounded.fixF (r := fuelStepRel P) (C := fun _ => {m : Nat // P m = true})
    (fun k ih =>
      match h : P k with
      | true => ⟨k, h⟩
      | false => ih (k + 1) ⟨rfl, h⟩)
    n hacc

def findFuel (P : Nat → Bool) (h : ∃ n, P n = true) : {n : Nat // P n = true} :=
  findFuelAux P 0 (by
    obtain ⟨n, hn⟩ := h
    exact fuelAcc_aux P n 0 (by rw [Nat.zero_add]; exact hn))

def eval {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r} (hwp : m.Wp spec)
    {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) : r.Interp :=
  let res := findFuel (fun fuel => (m.run fuel args).isOk) (by
    obtain ⟨_, _, fuel₀, hok⟩ := run_total hpar hwp hpre
    refine ⟨fuel₀, ?_⟩
    rw [hok fuel₀ (Nat.le_refl fuel₀)]
    rfl)
  (m.run res.1 args).getOk res.2

theorem eval_sound {m : Program as r} (hpar : m.Parametric) {spec : FnWp as r} (hwp : m.Wp spec)
    {args : vars type.Interp as} {Q : r.Interp → Prop} (hpre : spec args Q) :
    Q (m.eval hpar hwp hpre) :=
  run_sound hpar hwp hpre (Res.eq_ok_getOk _ _)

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
