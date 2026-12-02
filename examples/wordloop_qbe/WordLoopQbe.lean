module

public import WordLoop
public import LeanQbe.T.Module

/-!
# Translating WordLoop to the typed QBE-level IR `LeanQbe.T`

- `Body.toT` maps a body to a `LeanQbe.T.Expr`, constructor for constructor and parametrically in
  the variable and label instantiation. `Module.toT` collects a module's functions, named by
  position, into a `LeanQbe.T.Module`.
- `Body.toT_wp` transfers a `Body.Wp` proof to `LeanQbe.T.wp` of the translation.
- `Module.toT_ok` transfers a `Module.Wp` proof to `LeanQbe.T.ModuleOk` of the translated module.

See `README.md` in this directory for an overview.
-/

@[expose] public section

namespace WordLoop
open LeanQbe.T (Ty Val Tup Expr Blocks Arg Sym i64 Cont Post XPost Env Fn op1 op2 OpCode vals)

/-! ## Translation -/

/-- The IR type of a WordLoop type. -/
@[reducible] def type.ty : type → Ty
  | .word => i64

@[reducible] def tys (ts : List type) : List Ty := ts.map type.ty

/-- The instantiation of variables, labels and functions at which bodies are translated: IR
variables, IR labels, and symbol names. -/
abbrev TVar (V : Ty → Type) : type → Type := fun t => V t.ty
abbrev TLabel (L : List Ty → Type) : List type → Type := fun ts => L (tys ts)
abbrev TFn : List type → type → Type := fun _ _ => Sym

/-- A tuple of variables as IR operands. -/
def toArgs {V : Ty → Type} : (ts : List type) → vars (TVar V) ts → Tup (Arg V) (tys ts)
  | [], () => ()
  | _ :: ts, (x, xs) => (.var x, toArgs ts xs)

/-- An IR parameter tuple as a tuple of variables. -/
def ofTup {V : Ty → Type} : (ts : List type) → Tup V (tys ts) → vars (TVar V) ts
  | [], () => ()
  | _ :: ts, (x, xs) => (x, ofTup ts xs)

/-- The IR code of one operation, binding its result for `k`. Comparisons produce an IR `bool`,
which is widened back to a word. -/
def Op.toT {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : type} :
    (argts : List type) → Op argts t → vars (TVar V) argts → (TVar V t → Expr V L rs) → Expr V L rs
  | _, .const c, (), k => .let_ (op1 (.copy i64) (.imm c)) fun r => k r.1
  | _, .add, (a, b, ()), k => .let_ (op2 (.add i64) (.var a) (.var b)) fun r => k r.1
  | _, .ceq, (a, b, ()), k =>
    .let_ (op2 (.eq i64) (.var a) (.var b)) fun c =>
    .let_ (op1 (.ofBool 64) (.var c.1)) fun r => k r.1
  | _, .cult, (a, b, ()), k =>
    .let_ (op2 (.ult i64) (.var a) (.var b)) fun c =>
    .let_ (op1 (.ofBool 64) (.var c.1)) fun r => k r.1
  | _, .shl, (a, b, ()), k => .let_ (op2 (.shl i64) (.var a) (.var b)) fun r => k r.1
  | _, .lshr, (a, b, ()), k => .let_ (op2 (.lshr i64) (.var a) (.var b)) fun r => k r.1

/-- Translate a body. A `loop` becomes a group of two join points, the loop body and the code
after the loop, entered by a jump to the first. -/
def Body.toT {V : Ty → Type} {L : List Ty → Type} {t : type} :
    Body (TVar V) (TLabel L) TFn t → Expr V L [t.ty]
  | .ret v => .ret (.var v, ())
  | .call (l_d := l_d) (t' := t') f x k =>
    .call f (as := tys l_d) (bs := [t'.ty]) (toArgs l_d x) fun r => toT (k r.1)
  | .letin argts args op k => op.toT argts args fun r => toT (k r)
  | .ifnz c e_t e_f =>
    .let_ (op2 (.ne i64) (.var c) (.imm (0 : BitVec 64))) fun nz =>
    .jnz (.var nz.1) (toT e_t) (toT e_f)
  | .goto (t' := ts) arg l => .jump l (toArgs ts arg)
  | .loop (t_c := t_c) (t_b := t_b) init body after =>
    .group (sig := [tys t_c, tys t_b])
      (fun Js => .cons (fun xs => toT (body Js.1 Js.2.1 (ofTup t_c xs)))
        (.cons (fun xs => toT (after (ofTup t_b xs))) .nil))
      (fun Js => .jump Js.1 (toArgs t_c init))
  | .unreach => .hlt

/-! ## Modules

`Module.toT` names the functions of a module by position and collects them into a `LeanQbe.T`
module. It is minimal: `letconst` is rejected (the module is cut off there, and a function that
would need the constant is `hlt`). -/

section modules
variable {sig : List FnTy} (names : List Sym)
variable {var : type → Type} {label : List type → Type}

/-- The signatures of the module's functions, in order. -/
def Module.fnSigs : Nat → Module var label TFn sig → List FnTy
  | _, .letconst .. => []
  | j, .letfn (t_r := t_r) argts _ k => (argts, t_r) :: fnSigs (j + 1) (k (names.getD j ""))
  | _, .export_ _ => []

/-- The names of the exported functions. -/
def Module.exportNames : Nat → Module var label TFn sig → Option (fns TFn sig)
  | _, .letconst .. => none
  | j, .letfn _ _ k => exportNames (j + 1) (k (names.getD j ""))
  | _, .export_ fs => some fs

/-- The translated body of function number `i`, expected to have signature `(as, t)`; `j` is the
number of the next `letfn`. -/
def Module.fnBody {V : Ty → Type} {L : List Ty → Type} (as : List type) (t : type)
    (xs : Tup V (tys as)) (i : Nat) : Nat → Module (TVar V) (TLabel L) TFn sig → Expr V L [t.ty]
  | _, .letconst .. => .hlt
  | j, .letfn (t_r := t_r) argts f k =>
    if j = i then
      if h : argts = as ∧ t_r = t then h.2 ▸ (f (ofTup argts (h.1 ▸ xs))).toT else .hlt
    else fnBody as t xs i (j + 1) (k (names.getD j ""))
  | _, .export_ _ => .hlt

/-- Translate a module, given as a program parametric in variables and labels with functions
instantiated by their names. -/
def Module.toT (m : ∀ var label, Module var label TFn sig) : LeanQbe.T.Module where
  fns := (Module.fnSigs names 0 (m (TVar Val) (TLabel Cont))).zipIdx.map fun ((as, t), i) =>
    ⟨names.getD i "", tys as, [t.ty],
      fun V L xs => Module.fnBody names as t xs i 0 (m (TVar V) (TLabel L))⟩

end modules

/-! ## Correctness -/

/-- The IR values of a tuple of words. -/
def toTup (ts : List type) (a : vars type.Interp ts) : Tup Val (tys ts) := vals (toArgs ts a)

theorem ofTup_toTup : ∀ (ts : List type) (a : vars type.Interp ts), ofTup ts (toTup ts a) = a
  | [], () => rfl
  | _ :: ts, (x, xs) => congrArg (Prod.mk x) (ofTup_toTup ts xs)

/-- The IR continuation `J` accepts, in memory `m`, every argument tuple that `P` admits. -/
def LabelOk (m : Mem 64) : ∀ ts, Pre ts → Cont (tys ts) → Prop :=
  fun ts P J => ∀ a, P a → J (toTup ts a) m

/-- The contract of symbol `f` in `Γ` implements the spec `F`: it returns a result in the
postcondition, leaves memory unchanged, and never exits abnormally. -/
def FnOk (Γ : Env) : ∀ as t, FnWp as t → Sym → Prop :=
  fun as t F f => ∀ args (Q : t.Interp → Prop) (m : Mem 64), F args Q →
    Γ f (tys as) [t.ty] (toTup as args) m (fun r m' => Q r.1 ∧ m' = m) (fun _ _ _ _ => False)

/-- `lshr64` is `>>>`. Kept here rather than in `WordLoop`, which is axiom-free. -/
theorem lshr64_eq (a b : BitVec 64) : lshr64 a b = a >>> b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a.isLt)

theorem ofNat_decide (p : Prop) [Decidable p] :
    BitVec.ofNat 64 (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

/-- Induction over the rounds of a loop that has a WP. -/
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

theorem Op.toT_wp {Γ : Env} {X : XPost} {rs : List Ty} {R : Post rs} {m : Mem 64} {t : type}
    {argts : List type} (op : Op argts t) (args : vars type.Interp argts) {Q' : t.Interp → Prop}
    {k : TVar Val t → Expr Val Cont rs} (hop : op.Wp argts args Q')
    (hk : ∀ r, Q' r → LeanQbe.T.wp Γ R X (k r) m) :
    LeanQbe.T.wp Γ R X (op.toT argts args k) m := by
  cases op with
  | const c => exact hk _ hop
  | add => exact hk _ hop
  | ceq =>
    show LeanQbe.T.wp Γ R X (k (BitVec.ofNat 64 (decide (args.1 = args.2.1)).toNat)) m
    rw [ofNat_decide]
    exact hk _ hop
  | cult =>
    show LeanQbe.T.wp Γ R X (k (BitVec.ofNat 64 (args.1.ult args.2.1).toNat)) m
    rw [show args.1.ult args.2.1 = decide (args.1 < args.2.1) from rfl, ofNat_decide]
    exact hk _ hop
  | shl =>
    show LeanQbe.T.wp Γ R X (k (args.1 <<< (args.2.1.toNat % 64))) m
    exact hk _ (hop _ fun hlt => by rw [Nat.mod_eq_of_lt hlt]; rfl)
  | lshr =>
    show LeanQbe.T.wp Γ R X (k (args.1 >>> (args.2.1.toNat % 64))) m
    exact hk _ (hop _ fun hlt => by rw [Nat.mod_eq_of_lt hlt, lshr64_eq]; rfl)

/-- **Correctness of the translation.** A WP proof of a body is a WP proof of its translation, in
any memory `m` (which the translated code never touches) and for any exit postcondition. -/
theorem Body.toT_wp {Γ : Env} {m : Mem 64} {X : XPost} {t : type} {Q : t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body (TVar Val) (TLabel Cont) TFn t}
    (h : Body.Sim (LabelOk m) (FnOk Γ) b₁ b₂) (hw : Body.Wp b₁ Q) :
    LeanQbe.T.wp Γ (fun (r : Tup Val [t.ty]) m' => Q r.1 ∧ m' = m) X b₂.toT m := by
  induction h with
  | ret => cases hw with | ret hq => exact ⟨hq, rfl⟩
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact ⟨_, _, hf _ _ m hfx, fun r m' ⟨hr, hm⟩ => hm ▸ ih r.1 (hk r.1 hr),
      fun _ _ _ _ h => h.elim⟩
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact Op.toT_wp _ _ hop (fun r hr => ih r (hk r hr))
  | ifnz _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    exact ⟨fun hc => iha (ht (of_decide_eq_true hc)),
      fun hc => ihb (hf (Decidable.of_not_not (of_decide_eq_false hc)))⟩
  | goto hl => cases hw with | goto hp => exact hl _ hp
  | @loop t_c t_b init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    intro Js ⟨hc, hb, _⟩
    refine Body.Wp.loop_induction (motive := fun a => Js.1 (toTup t_c a) m) ?_ hw
    intro P_c P_b a hbody ih hafter
    have hbreak : LabelOk m t_b P_b Js.2.1 := fun b hb' => hb _ m (by
      show LeanQbe.T.wp Γ _ X (after₂ (ofTup t_b (toTup t_b b))).toT m
      rw [ofTup_toTup]
      exact ihafter b (hafter b hb'))
    refine hc _ m ?_
    show LeanQbe.T.wp Γ _ X (body₂ Js.1 Js.2.1 (ofTup t_c (toTup t_c a))).toT m
    rw [ofTup_toTup]
    exact ihbody _ _ _ _ ih hbreak a hbody
  | unreach => cases hw

/-! ## Correctness of `Module.toT`

`Module.toT_ok` turns a `Module.Wp` proof into `ModuleOk` of the translated module, for the
contract environment `envOf` built from the function specs. Its side conditions are all checked
per module by evaluation or by `sim_auto`. -/

/-- A function spec together with its signature. -/
structure AnySpec where
  as : List type
  t : type
  F : FnWp as t

/-- `Module.Wp` with the specs of the module's functions listed in order. -/
def Module.WpWith {sig : List FnTy} :
    List AnySpec → Module type.Interp Pre FnWp sig → fns FnWp sig → Prop
  | S :: Fs, .letfn (t_r := t_r) argts f k, specs =>
    ∃ F : FnWp argts t_r, S = ⟨argts, t_r, F⟩ ∧ (∀ args Q, F args Q → Body.Wp (f args) Q) ∧
      WpWith Fs (k F) specs
  | [], .export_ funcs, specs =>
    Forall₂ (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs funcs
  | _, _, _ => False

/-- The contract environment in which function number `i` has exactly its spec `Fs[i]`. -/
def envOf (names : List Sym) (Fs : List AnySpec) : Env :=
  fun f as bs xs m Q _ =>
    ∃ (i : Nat) (S : AnySpec) (args : vars type.Interp S.as) (Q' : S.t.Interp → Prop),
      Fs[i]? = some S ∧ f = names.getD i "" ∧ S.F args Q' ∧
      (⟨as, bs, xs, Q⟩ : (as : List Ty) × (bs : List Ty) × (Tup Val as × Post bs)) =
        ⟨tys S.as, [S.t.ty], toTup S.as args, fun r m' => Q' r.1 ∧ m' = m⟩

theorem envOf_fnOk {names : List Sym} {Fs : List AnySpec} {i : Nat} {as : List type} {t : type}
    {F : FnWp as t} (h : Fs[i]? = some ⟨as, t, F⟩) :
    FnOk (envOf names Fs) as t F (names.getD i "") :=
  fun args Q _ hq => ⟨i, _, args, Q, h, rfl, hq, rfl⟩

theorem FnsRel.of_forall₂_fnOk {Γ : Env} {sig : List FnTy} {specs fs₁ : fns FnWp sig}
    {fs₂ : fns TFn sig}
    (hw : Forall₂ (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs fs₁)
    (hs : FnsRel (FnOk Γ) sig fs₁ fs₂) : FnsRel (FnOk Γ) sig specs fs₂ := by
  induction hs with
  | nil => cases hw; exact .nil
  | cons hf _ ih =>
    cases hw with | cons hab hrest =>
    exact .cons (fun args Q m hq => hf args Q m (hab args Q hq)) (ih hrest)

section
variable {sig : List FnTy} {names : List Sym} {specs : fns FnWp sig}
  {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module (TVar Val) (TLabel Cont) TFn sig}

/-- A module that exports (so has no `letconst`) and has a WP has one with listed specs. -/
theorem Module.Wp.exists_with (h : Module.Sim (fun _ _ _ _ => True) m₁ m₂) :
    ∀ j, (Module.exportNames names j m₂).isSome → Module.Wp m₁ specs →
      ∃ Fs, Module.WpWith Fs m₁ specs := by
  induction h with
  | letconst => intro j hs; cases hs
  | letfn _ _ ih =>
    intro j hs ⟨F, hF, hk⟩
    obtain ⟨Fs, h⟩ := ih F (names.getD j "") trivial (j + 1) hs hk
    exact ⟨⟨_, _, F⟩ :: Fs, F, rfl, hF, h⟩
  | export_ => exact fun _ _ hw => ⟨[], hw⟩

/-- Walking the module from function number `j`, with `Fs` the specs of the remaining functions:
the signatures agree, every remaining function's translated body satisfies its spec, and the
exports meet `specs`. -/
theorem Module.toT_walk {FsAll : List AnySpec}
    (h : Module.Sim (FnOk (envOf names FsAll)) m₁ m₂) :
    ∀ (j : Nat) (Fs : List AnySpec), (∀ k S, Fs[k]? = some S → FsAll[j + k]? = some S) →
      Module.WpWith Fs m₁ specs →
      Module.fnSigs names j m₂ = Fs.map (fun S => (S.as, S.t)) ∧
      (∀ k S, Fs[k]? = some S → ∀ (args : vars type.Interp S.as) (Q : S.t.Interp → Prop)
        (m : Mem 64) (X : XPost), S.F args Q →
        LeanQbe.T.wp (envOf names FsAll) (fun (r : Tup Val [S.t.ty]) m' => Q r.1 ∧ m' = m) X
          (Module.fnBody names S.as S.t (toTup S.as args) (j + k) j m₂) m) ∧
      ∃ exps, Module.exportNames names j m₂ = some exps ∧
        FnsRel (FnOk (envOf names FsAll)) sig specs exps := by
  induction h with
  | letconst => intro j Fs _ hw; cases Fs <;> exact hw.elim
  | @letfn t_r argts f₁ f₂ k₁ k₂ hbody _ ih =>
    intro j Fs hsuf hw
    cases Fs with
    | nil => exact hw.elim
    | cons S Fs =>
      obtain ⟨F, rfl, hF, hw⟩ := hw
      have hok : FnOk (envOf names FsAll) argts t_r F (names.getD j "") :=
        envOf_fnOk (hsuf 0 _ rfl)
      obtain ⟨hs, hb, he⟩ := ih F (names.getD j "") hok (j + 1) Fs
        (fun k S hk => by
          have := hsuf (k + 1) S hk
          rwa [show j + (k + 1) = j + 1 + k by omega] at this)
        hw
      refine ⟨congrArg ((argts, t_r) :: ·) hs, ?_, he⟩
      intro k S hk args Q m X hq
      cases k with
      | zero =>
        cases hk
        have hbody := Body.toT_wp (X := X) (hbody (LabelOk m) args) (hF args Q hq)
        rw [← ofTup_toTup argts args] at hbody
        simpa [Module.fnBody] using hbody
      | succ k =>
        have := hb k S hk args Q m X hq
        rw [show j + 1 + k = j + (k + 1) by omega] at this
        simpa [Module.fnBody, show j ≠ j + (k + 1) by omega] using this
  | export_ hfs =>
    intro j Fs _ hw
    cases Fs with
    | cons => exact hw.elim
    | nil => exact ⟨rfl, fun k S hk => absurd hk (by simp), _, rfl, FnsRel.of_forall₂_fnOk hw hfs⟩

end

theorem nodup_getElem_inj {l : List Sym} (h : l.Nodup) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
  induction l with
  | nil => intro i j hi; cases hi
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    intro i j hi hj e
    cases i <;> cases j <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
    · rfl
    · exact absurd (e.symm ▸ List.getElem_mem _) ha
    · exact absurd (e ▸ List.getElem_mem _) ha
    · exact congrArg (· + 1) (ih hl _ _ e)

/-- **Correctness of `Module.toT`.** A module with a WP, whose function specs are `Fs`, translates
to a verified `LeanQbe.T` module under the contracts `envOf names Fs`, and its exported symbols
meet the module's specs. The hypotheses other than `hw` are checked per module: `hsim` by
`sim_auto`, `hwf` by `t_wf_reify` per function, the rest by evaluation. -/
theorem Module.toT_ok {sig : List FnTy} (names : List Sym) (Fs : List AnySpec)
    (m : ∀ var label fn, Module var label fn sig) {specs : fns FnWp sig}
    (hw : Module.WpWith Fs (m type.Interp Pre FnWp) specs)
    (hsim : ∀ RF : ∀ as t, FnWp as t → TFn as t → Prop,
      Module.Sim RF (m type.Interp Pre FnWp) (m (TVar Val) (TLabel Cont) TFn))
    (hwf : ∀ fn ∈ (Module.toT names fun var label => m var label TFn).fns, fn.Wf)
    (hacyc : (Module.toT names fun var label => m var label TFn).checkAcyclic = true)
    (hnames : names.Nodup) (hlen : Fs.length ≤ names.length) :
    LeanQbe.T.ModuleOk (envOf names Fs) (Module.toT names fun var label => m var label TFn) ∧
      ∃ exps, Module.exportNames names 0 (m (TVar Val) (TLabel Cont) TFn) = some exps ∧
        FnsRel (FnOk (envOf names Fs)) sig specs exps := by
  obtain ⟨hsigs, hbodies, hexps⟩ :=
    Module.toT_walk (hsim _) 0 Fs (fun k S h => by rwa [Nat.zero_add]) hw
  refine ⟨LeanQbe.T.Module.moduleOk_of_checkAcyclic hacyc hwf ?_, hexps⟩
  intro fn hfn xs m Q X hΓ
  simp only [Module.toT, List.mem_map] at hfn
  obtain ⟨⟨⟨as, t⟩, i⟩, hmem, rfl⟩ := hfn
  have hi := List.mem_zipIdx_iff_getElem?.mp hmem
  rw [hsigs, List.getElem?_map] at hi
  obtain ⟨S, hS, hSeq⟩ := Option.map_eq_some_iff.mp hi
  cases hSeq
  obtain ⟨i', S', args, Q', hS', hname, hF, heq⟩ := hΓ
  have hlt : ∀ {k S}, Fs[k]? = some S → k < names.length := fun h =>
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 hlen
  have hii : i' = i := by
    have h1 := hlt hS
    have h2 := hlt hS'
    have e1 : names.getD i "" = names[i] := by simp [h1]
    have e2 : names.getD i' "" = names[i'] := by simp [h2]
    exact (nodup_getElem_inj hnames h1 h2 ((e1.symm.trans hname).trans e2)).symm
  subst hii
  cases Option.some.inj (hS'.symm.trans hS)
  dsimp only at xs Q heq ⊢
  obtain ⟨rfl, rfl⟩ : xs = toTup S.as args ∧ Q = fun r m' => Q' r.1 ∧ m' = m := by
    simpa using heq
  have := hbodies i' S hS args Q' m X hF
  rwa [Nat.zero_add] at this

/-- `Module.toT_ok` from a plain `Module.Wp` proof, for some list of function specs. -/
theorem Module.toT_ok_of_wp {sig : List FnTy} (names : List Sym)
    (m : ∀ var label fn, Module var label fn sig) {specs : fns FnWp sig}
    (hw : Module.Wp (m type.Interp Pre FnWp) specs)
    (hsim : ∀ RF : ∀ as t, FnWp as t → TFn as t → Prop,
      Module.Sim RF (m type.Interp Pre FnWp) (m (TVar Val) (TLabel Cont) TFn))
    (hexp : (Module.exportNames names 0 (m (TVar Val) (TLabel Cont) TFn)).isSome) :
    ∃ Fs, Module.WpWith Fs (m type.Interp Pre FnWp) specs :=
  Module.Wp.exists_with (hsim _) 0 hexp hw

end WordLoop
