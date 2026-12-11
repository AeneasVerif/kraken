module

public import LeanQbe.T.RegaLemmas3a
public import LeanQbe.T.RegaLemmas3c
public import LeanQbe.T.RegaLemmasZero
public import LeanQbe.T.RegaLemmasRemat
public import LeanQbe.T.RegaLabNames

/-!
# Structural Label-Cleanliness & Label-Bounds Proofs (`T.RegaLabClean`)
* `NoLab` lemmas (`*_clean`) for `execMove`, `stepPre`, `shuffle`, `lowerOp`, `lowerLoad`,
  `lowerStore`, and prologue/epilogue helpers.
* Structural label bounds (`LabelClean`, `lowerExpr_labels`/`lowerBlocks_labels`,
  `lowerFn_labelsUnique`, `lowerFn_label_mem`, `lowerExpr_nv_le`, `lowerBlocks_nv_le`).
-/
set_option autoImplicit false
public section

namespace LeanQbe.T
namespace Rega

section Labels
variable {I : Isa}
theorem NoLab.nil : NoLab I [] := fun _ h => nomatch h
theorem NoLab.append {a b : List I.Directive} (ha : NoLab I a) (hb : NoLab I b) :
    NoLab I (a ++ b) := fun l h => (List.mem_append.mp h).elim (ha l) (hb l)

/-! ### Split-free / `simp`-free option & result combinators -/
private theorem none_some_elim {α : Type} {x : α} {P : Prop}
    (h : (none : Option α) = some x) : P := nomatch h
private theorem err_ok_elim {α ε : Type} {e : ε} {x : α} {P : Prop}
    (h : (Except.error e : Except ε α) = .ok x) : P := nomatch h
private theorem ite_none_self {α : Type} {b : Bool} {x : α} {P : Prop}
    (h : (if b then (none : Option α) else none) = some x) : P := by
  cases b <;> exact none_some_elim h
private theorem some_fst_eq {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β}
    (h : (some (a₁, b₁) : Option (α × β)) = some (a₂, b₂)) : a₁ = a₂ :=
  congrArg Prod.fst (Option.some.inj h)
private theorem some_2nd_eq {A B C : Type} {a₁ a₂ : A} {b₁ b₂ : B} {c₁ c₂ : C}
    (h : (some (a₁, b₁, c₁) : Option (A × B × C)) = some (a₂, b₂, c₂)) : b₁ = b₂ :=
  congrArg (fun x => x.2.1) (Option.some.inj h)
private theorem some_3rd_eq {A B C D : Type} {a₁ a₂ : A} {b₁ b₂ : B} {c₁ c₂ : C} {d₁ d₂ : D}
    (h : (some (a₁, b₁, c₁, d₁) : Option (A × B × C × D)) = some (a₂, b₂, c₂, d₂)) : c₁ = c₂ :=
  congrArg (fun x => x.2.2.1) (Option.some.inj h)
private theorem ok_quad_eq {A B C D ε : Type} {a₁ a₂ : A} {b₁ b₂ : B} {c₁ c₂ : C} {d₁ d₂ : D}
    (h : (Except.ok (a₁, b₁, c₁, d₁) : Except ε (A × B × C × D)) = .ok (a₂, b₂, c₂, d₂)) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩
private theorem ite_err_ok {α ε : Type} {b : Bool} {e : ε} {x : Except ε α} {y : α}
    (h : (if b then .error e else x) = .ok y) : x = .ok y := by
  cases b; exact h; exact err_ok_elim h
private theorem ite_ok_err {α ε : Type} {b : Bool} {x : Except ε α} {e : ε} {y : α}
    (h : (if b then x else .error e) = .ok y) : x = .ok y := by
  cases b; exact err_ok_elim h; exact h
private theorem bind_some {α β : Type} {o : Option α} {f : α → Option β} {r : β}
    (h : o.bind f = some r) {P : Prop} (hk : ∀ a, o = some a → f a = some r → P) : P := by
  cases ho : o with
  | none => rw [ho] at h; exact none_some_elim h | some a => rw [ho] at h; exact hk a ho h
private theorem bind_some2 {α₁ α₂ β : Type} {o : Option (α₁ × α₂)}
    {f : α₁ × α₂ → Option β} {r : β} (h : o.bind f = some r) {P : Prop}
    (hk : ∀ a₁ a₂, o = some (a₁, a₂) → f (a₁, a₂) = some r → P) : P :=
  bind_some h fun p h1 h2 => by rcases p with ⟨a₁, a₂⟩; exact hk a₁ a₂ h1 h2
private theorem bind_some3 {α₁ α₂ α₃ β : Type} {o : Option (α₁ × α₂ × α₃)}
    {f : α₁ × α₂ × α₃ → Option β} {r : β} (h : o.bind f = some r) {P : Prop}
    (hk : ∀ a₁ a₂ a₃, o = some (a₁, a₂, a₃) → f (a₁, a₂, a₃) = some r → P) : P :=
  bind_some h fun p h1 h2 => by rcases p with ⟨a₁, a₂, a₃⟩; exact hk a₁ a₂ a₃ h1 h2
private theorem bind_some4 {α₁ α₂ α₃ α₄ β : Type} {o : Option (α₁ × α₂ × α₃ × α₄)}
    {f : α₁ × α₂ × α₃ × α₄ → Option β} {r : β} (h : o.bind f = some r) {P : Prop}
    (hk : ∀ a₁ a₂ a₃ a₄, o = some (a₁, a₂, a₃, a₄) → f (a₁, a₂, a₃, a₄) = some r → P) : P :=
  bind_some h fun p h1 h2 => by rcases p with ⟨a₁, a₂, a₃, a₄⟩; exact hk a₁ a₂ a₃ a₄ h1 h2
private theorem or_some {α : Type} {o₁ o₂ : Option α} {r : α} (h : (o₁ <|> o₂) = some r)
    {P : Prop} (h₁ : o₁ = some r → P) (h₂ : o₂ = some r → P) : P :=
  (orElse_eq_some h).elim h₁ h₂
private theorem or_same_bind {α β : Type} {o₁ o₂ : Option α} {f : α → Option β} {r : β}
    (h : (o₁.bind f <|> o₂.bind f) = some r) {P : Prop} (hk : ∀ a, f a = some r → P) : P :=
  or_some h (fun h1 => bind_some h1 fun a _ => hk a) (fun h2 => bind_some h2 fun a _ => hk a)
private theorem map_clean {α β : Type} {o : Option α} {f : α → List I.Directive × β}
    {c : List I.Directive} {b : β} (h : o.map f = some (c, b))
    (hk : ∀ a, o = some a → NoLab I (f a).1) : NoLab I c := by
  cases ho : o with
  | none => rw [ho] at h; exact none_some_elim h
  | some a => rw [ho] at h; rw [← some_fst_eq h]; exact hk a ho
private theorem map_clean2 {α₁ α₂ β : Type} {o : Option (α₁ × α₂)}
    {f : α₁ × α₂ → List I.Directive × β} {c : List I.Directive} {b : β}
    (h : o.map f = some (c, b))
    (hk : ∀ a₁ a₂, o = some (a₁, a₂) → NoLab I (f (a₁, a₂)).1) : NoLab I c :=
  map_clean h fun p ho => by rcases p with ⟨a₁, a₂⟩; exact hk a₁ a₂ ho
private theorem map_clean3 {α₁ α₂ α₃ β : Type} {o : Option (α₁ × α₂ × α₃)}
    {f : α₁ × α₂ × α₃ → List I.Directive × β} {c : List I.Directive} {b : β}
    (h : o.map f = some (c, b))
    (hk : ∀ a₁ a₂ a₃, o = some (a₁, a₂, a₃) → NoLab I (f (a₁, a₂, a₃)).1) : NoLab I c :=
  map_clean h fun p ho => by rcases p with ⟨a₁, a₂, a₃⟩; exact hk a₁ a₂ a₃ ho
private theorem map1_clean {β γ : Type} {o : Option (List I.Directive × β)}
    {f : List I.Directive × β → List I.Directive × γ} {c : List I.Directive} {g : γ}
    (hf : ∀ p, (f p).1 = p.1) (h : o.map f = some (c, g))
    (hk : ∀ b, o = some (c, b) → NoLab I c) : NoLab I c := by
  cases ho : o with
  | none => rw [ho] at h; exact none_some_elim h
  | some p =>
    rcases p with ⟨c₀, b₀⟩; rw [ho] at h
    have hc : c₀ = c := (hf (c₀, b₀)).symm.trans (some_fst_eq h); subst hc; exact hk b₀ ho
private theorem map2_clean {B1 γ : Type} {o : Option (List I.Directive × B1)}
    {f : List I.Directive × B1 → List I.Directive × γ} {c : List I.Directive} {g : γ}
    (h : o.map f = some (c, g)) (hk : ∀ b, o = some (c, b) → NoLab I c)
    (hf : ∀ d b₁, (f (d, b₁)).1 = d := by intros; rfl) : NoLab I c :=
  map1_clean (fun p => by rcases p with ⟨d, b₁⟩; exact hf d b₁) h hk
private theorem map3_clean {B1 B2 γ : Type} {o : Option (List I.Directive × B1 × B2)}
    {f : List I.Directive × B1 × B2 → List I.Directive × γ} {c : List I.Directive} {g : γ}
    (h : o.map f = some (c, g)) (hk : ∀ b, o = some (c, b) → NoLab I c)
    (hf : ∀ d b₁ b₂, (f (d, b₁, b₂)).1 = d := by intros; rfl) : NoLab I c :=
  map1_clean (fun p => by rcases p with ⟨d, b₁, b₂⟩; exact hf d b₁ b₂) h hk
private theorem map4_clean {B1 B2 B3 γ : Type} {o : Option (List I.Directive × B1 × B2 × B3)}
    {f : List I.Directive × B1 × B2 × B3 → List I.Directive × γ} {c : List I.Directive} {g : γ}
    (h : o.map f = some (c, g)) (hk : ∀ b, o = some (c, b) → NoLab I c)
    (hf : ∀ d b₁ b₂ b₃, (f (d, b₁, b₂, b₃)).1 = d := by intros; rfl) : NoLab I c :=
  map1_clean (fun p => by rcases p with ⟨d, b₁, b₂, b₃⟩; exact hf d b₁ b₂ b₃) h hk
private theorem map5_clean {B1 B2 B3 B4 γ : Type}
    {o : Option (List I.Directive × B1 × B2 × B3 × B4)}
    {f : List I.Directive × B1 × B2 × B3 × B4 → List I.Directive × γ}
    {c : List I.Directive} {g : γ} (h : o.map f = some (c, g))
    (hk : ∀ b, o = some (c, b) → NoLab I c)
    (hf : ∀ d b₁ b₂ b₃ b₄, (f (d, b₁, b₂, b₃, b₄)).1 = d := by intros; rfl) : NoLab I c :=
  map1_clean (fun p => by rcases p with ⟨d, b₁, b₂, b₃, b₄⟩; exact hf d b₁ b₂ b₃ b₄) h hk
private theorem map6_clean {B1 B2 B3 B4 B5 γ : Type}
    {o : Option (List I.Directive × B1 × B2 × B3 × B4 × B5)}
    {f : List I.Directive × B1 × B2 × B3 × B4 × B5 → List I.Directive × γ}
    {c : List I.Directive} {g : γ} (h : o.map f = some (c, g))
    (hk : ∀ b, o = some (c, b) → NoLab I c)
    (hf : ∀ d b₁ b₂ b₃ b₄ b₅, (f (d, b₁, b₂, b₃, b₄, b₅)).1 = d := by intros; rfl) : NoLab I c :=
  map1_clean (fun p => by rcases p with ⟨d, b₁, b₂, b₃, b₄, b₅⟩; exact hf d b₁ b₂ b₃ b₄ b₅) h hk
private theorem map7_clean {B1 B2 B3 B4 B5 B6 γ : Type}
    {o : Option (List I.Directive × B1 × B2 × B3 × B4 × B5 × B6)}
    {f : List I.Directive × B1 × B2 × B3 × B4 × B5 × B6 → List I.Directive × γ}
    {c : List I.Directive} {g : γ} (h : o.map f = some (c, g))
    (hk : ∀ b, o = some (c, b) → NoLab I c)
    (hf : ∀ d b₁ b₂ b₃ b₄ b₅ b₆, (f (d, b₁, b₂, b₃, b₄, b₅, b₆)).1 = d := by intros; rfl) :
    NoLab I c :=
  map1_clean
    (fun p => by rcases p with ⟨d, b₁, b₂, b₃, b₄, b₅, b₆⟩; exact hf d b₁ b₂ b₃ b₄ b₅ b₆) h hk
private theorem map9_clean {B1 B2 B3 B4 B5 B6 B7 B8 γ : Type}
    {o : Option (List I.Directive × B1 × B2 × B3 × B4 × B5 × B6 × B7 × B8)}
    {f : List I.Directive × B1 × B2 × B3 × B4 × B5 × B6 × B7 × B8 → List I.Directive × γ}
    {c : List I.Directive} {g : γ} (h : o.map f = some (c, g))
    (hk : ∀ b, o = some (c, b) → NoLab I c)
    (hf : ∀ d b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈,
      (f (d, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈)).1 = d := by intros; rfl) : NoLab I c :=
  map1_clean (fun p => by
    rcases p with ⟨d, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩
    exact hf d b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈) h hk
private theorem findMemBits {st : SymState I} {x : Nat} {α : Type}
    {f : Nat → Arg VNat i64 → Option α} {r : α}
    (h : (match st.memDefs.find? x with | some (.bits m, addr) => f m addr | _ => none) = some r)
    {P : Prop} (hk : ∀ m addr, f m addr = some r → P) : P := by
  cases hm : st.memDefs.find? x with
  | none => rw [hm] at h; exact none_some_elim h | some p =>
    rcases p with ⟨t, addr⟩; rw [hm] at h
    cases t with | bits m => exact hk m addr h | _ => exact none_some_elim h
variable (hcl : LabelClean I)
include hcl
private theorem execMovi_clean (st : SymState I) (deadHint : Bool) (d : I.Reg) (c : BitVec 64) :
    NoLab I (execMovi I st deadHint d c).1 := by
  dsimp only [execMovi]
  cases hmd : I.gpr.moviDeadFlags? with
  | none => exact hcl.movi d c
  | some fn =>
    dsimp only; cases ((st.flags.isNone && !stHasFlagReg st.regs) || deadHint)
    · exact hcl.movi d c
    · exact hcl.moviDeadFlags fn d c hmd
theorem execMove_clean {nslots : Nat} {saved : List I.Reg} {mv : I.Move} {st st' : SymState I}
    {deadHint : Bool} {c : List I.Directive}
    (h : execMove I nslots saved mv st deadHint = some (c, st')) : NoLab I c := by
  cases mv with
  | mov d s =>
    replace h := (ite_none_eq h).2
    cases hds : (d == s) <;> rw [hds] at h <;> rw [← some_fst_eq h] <;> exact hcl.mov d s
  | movi d imm => rw [← some_fst_eq (ite_none_eq h).2]; exact execMovi_clean hcl st deadHint d imm
  | ld d i => rw [← some_fst_eq (ite_none_eq h).2]; exact hcl.slotLd d i
  | st i s => rw [← some_fst_eq (ite_none_eq h).2]; exact hcl.slotSt i s
  | setcc d cc => rw [← some_fst_eq (ite_none_eq h).2]; exact hcl.setcc d cc
  | vmov w d s => rw [← some_fst_eq (ite_none_eq h).2]; exact hcl.vmov w d s
  | vmovi w d imm =>
    replace h := (ite_none_eq h).2
    cases hv : I.vec.vmovi w d imm with
    | none => rw [hv] at h; exact none_some_elim h
    | some code => rw [hv] at h; rw [← some_fst_eq h]; exact hcl.vmovi w d imm code hv
  | vld w d i => rw [← some_fst_eq (ite_none_eq h).2]; exact hcl.vslotLd w d i
  | vst w i s => rw [← some_fst_eq (ite_none_eq h).2]; exact hcl.vslotSt w i s
theorem execMoves_clean {nslots : Nat} {saved : List I.Reg} {deadHint : Bool} :
    ∀ {mvs : List I.Move} {st st' : SymState I} {c : List I.Directive},
    execMoves I nslots saved mvs st deadHint = some (c, st') → NoLab I c
  | [], _, _, _, h => by rw [← some_fst_eq h]; exact NoLab.nil
  | _ :: _, _, _, _, h => bind_some2 h fun _ _ h1 h2 =>
      map_clean2 h2 fun _ _ h3 => (execMove_clean hcl h1).append (execMoves_clean h3)
theorem stepPre_clean {h : I.Hints} {ip : Nat} {st st' : SymState I} {c : List I.Directive}
    (hs : stepPre I h ip st = some (c, st')) : NoLab I c := by
  dsimp only [stepPre] at hs; cases hp : h.pre.find? ip with
  | none => rw [hp] at hs; rw [← some_fst_eq hs]; exact NoLab.nil | some ps =>
    rw [hp] at hs; refine map_clean2 hs fun _ _ h1 => ?_
    cases ps.clearFlags; exact execMoves_clean hcl h1
    exact (execMoves_clean hcl h1).append hcl.clearFlags
theorem execShufMoves_clean {nslots : Nat} {saved : List I.Reg} {deadHint : Bool} :
    ∀ {mvs : List (ShufMove I.Reg I.VReg I.Cond)} {st st' : SymState I} {c : List I.Directive},
    execShufMoves I nslots saved mvs st deadHint = some (c, st') → NoLab I c
  | [], _, _, _, h => by rw [← some_fst_eq h]; exact NoLab.nil
  | mv :: _, st, _, _, h =>
    bind_some2 h fun c1 _ h1 h2 => map_clean2 h2 fun _ _ h3 => by
      refine NoLab.append ?_ (execShufMoves_clean h3)
      cases mv with
      | base _ => exact execMove_clean hcl h1
      | rematAdd x _ _ _ =>
        dsimp only [execShufMove] at h1; replace h1 := (ite_none_eq h1).2
        cases hd : st.defs.find? x with
        | none => rw [hd] at h1; exact none_some_elim h1
        | some df =>
          rw [hd] at h1
          cases df with
          | addImm64 _ _ =>
            exact bind_some (ite_else_none_eq h1).2 fun _ _ hrm =>
              map_clean hrm fun _ hr => rematAddImm64_clean hcl hr
          | _ => exact none_some_elim h1
theorem shuffle_clean {nslots : Nat} {saved : List I.Reg} {st st' : SymState I}
    {tgts : List (SymArg × I.Loc)} {deadHint : Bool} {c : List I.Directive}
    (hs : shuffle I nslots saved st tgts deadHint = some (c, st')) : NoLab I c := by
  dsimp only [shuffle] at hs
  cases hall : (tgts.all fun p => holdsLoc I st p.1 p.2) with
  | false =>
    rw [hall] at hs
    cases hex : execShufMoves I nslots saved
        (pmoveAux I nslots saved (shuffleFuel tgts.length) st tgts []) st deadHint with
    | none => rw [hex] at hs; exact none_some_elim hs | some p =>
      rcases p with ⟨code, st1⟩; rw [hex] at hs; rw [← some_fst_eq (ite_else_none_eq hs).2]
      exact execShufMoves_clean hcl hex
  | true => rw [hall] at hs; rw [← some_fst_eq hs]; exact NoLab.nil
theorem canonAbiCode_clean : ∀ {ts : List Ty} (locs : Tup (AbiReg I.Reg I.VReg) ts)
    (sk : List Bool), NoLab I (canonAbiCode I locs sk)
  | [], (), _ => NoLab.nil
  | _ :: _, (.gpr _, locs), sk => by
    dsimp only [canonAbiCode]; refine NoLab.append ?_ (canonAbiCode_clean locs sk.tail)
    cases sk.headD false; exact hcl.canonAbi _ _; exact NoLab.nil
  | _ :: _, (.vec _, locs), sk => canonAbiCode_clean locs sk.tail
theorem restoreCsList_clean : ∀ (base : Nat) (rs : List I.Reg), NoLab I (restoreCsList I base rs)
  | _, [] => NoLab.nil | _, _ :: rs => (hcl.slotLd _ _).append (restoreCsList_clean _ rs)
theorem saveCsList_clean : ∀ (base : Nat) (rs : List I.Reg), NoLab I (saveCsList I base rs)
  | _, [] => NoLab.nil | _, _ :: rs => (hcl.slotSt _ _).append (saveCsList_clean _ rs)
theorem restoreCs_clean (base : Nat) (rs : List I.Reg) : NoLab I (restoreCs I base rs) :=
  restoreCsList_clean hcl base rs
theorem saveCs_clean (base : Nat) (rs : List I.Reg) : NoLab I (saveCs I base rs) :=
  saveCsList_clean hcl base rs
omit hcl in
private theorem tryGpr_some {st : SymState I} {α : Type} {sa : SymArg}
    {k : I.Reg → Option α} {res : α} (h : tryGpr I st.regs sa k = some res) :
    ∃ r, k r = some res := by
  obtain ⟨⟨sa', rl⟩, -, hb⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gpr r | gprZ r => exact ⟨r, (ite_else_none_eq hb).2⟩ | _ => exact none_some_elim hb
omit hcl in
private theorem with_tryAddrZext {st : SymState I} {α : Type} {addr : Arg VNat i64}
    {k : I.Reg → I.Reg → AddrScale → Int64 → Option α} {res : α}
    (h : tryAddrZext I st addr k = some res) {P : Prop}
    (hk : ∀ rb ri sc d, k rb ri sc d = some res → P) : P := by
  obtain ⟨rb, ri, sc, d, h1⟩ := tryAddrZext_some h; exact hk rb ri sc d h1
private theorem cmpMemEmit_clean {st : SymState I} {co : CmpOp} {m : Nat} {addr : Arg VNat i64}
    {pb : PArg I.Reg I.VReg I.Cond (.bits m)} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    {saOut : Option (ScrAddr I.Reg)}
    (h : ((I.gpr.cmpMemAddrScr?.bind fun fn =>
        tryAddr I st .default addr (fun aa => fn st.scrConsts st.scrAddr co m aa pb pd)) <|>
      (I.gpr.cmpMemZextIdxAddrScr?.bind fun fn =>
        tryAddrZext I st addr (fun rb ri sc d =>
          fn st.scrConsts st.scrAddr co m rb ri sc d pb pd)) <|>
      ((tryAddr I st .default addr (fun aa => I.gpr.cmpMem co m aa pb pd) <|>
        tryAddrZext I st addr (fun rb ri sc d =>
          I.gpr.cmpMemZextIdx co m rb ri sc d pb pd)).map fun p =>
        (p.1, p.2, [], none))) = some (c, cl, scrOut, saOut)) : NoLab I c :=
  or_some h (fun h1 => bind_some h1 fun _ hfn ha =>
      (tryAddr_some ha).elim fun _ h2 => hcl.cmpMemAddrScr _ _ _ _ _ _ _ _ _ _ _ _ hfn h2)
    fun h => or_some h (fun h1 => bind_some h1 fun _ hfn hz => with_tryAddrZext hz fun _ _ _ _ h2 =>
        hcl.cmpMemZextIdxAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfn h2)
      fun h => map2_clean h fun _ hfb => or_some hfb
        (fun h1 => (tryAddr_some h1).elim fun _ h2 => hcl.cmpMem _ _ _ _ _ _ _ h2)
        (fun h2 => with_tryAddrZext h2 fun _ _ _ _ h3 => hcl.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ h3)
private theorem tryCmpMemVarAddrScr_clean {st : SymState I} {co : CmpOp} {w x : Nat}
    {other : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive}
    {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryCmpMemVarAddrScr I st co w x other pd = some (c, cl, scrOut, saOut)) : NoLab I c :=
  findMemBits h fun _ _ hm =>
    (tryArg_some (ite_else_none_eq hm).2).elim fun _ hk => cmpMemEmit_clean hcl hk
private theorem testOpScrOr_clean {st : SymState I} {m : Nat} {neg : Bool}
    {pa pb : PArg I.Reg I.VReg I.Cond (.bits m)} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    (hh : ((I.gpr.testOpScr?.bind fun fn => fn st.scrConsts m neg pa pb pd) <|>
      (I.gpr.testOp m neg pa pb pd).map fun p => (p.1, p.2, [])) = some (c, cl, scrOut)) :
    NoLab I c :=
  or_some hh
    (fun hs => bind_some hs fun _ hfn h2 => hcl.testOpScr _ _ _ _ _ _ _ _ _ _ hfn h2)
    (fun hf => map2_clean hf fun _ h2 => hcl.testOp _ _ _ _ _ _ _ h2)
omit hcl in
private theorem findDef_ext {o : Option DefFact} {α : Type}
    {ks kz : Nat → Nat → Nat → Option α} {r : α}
    (h : (match o with
      | some (.sextVar m w y) => ks m w y
      | some (.zextVar m w y) => kz m w y
      | _ => none) = some r) {P : Prop}
    (hs : ∀ m w y, ks m w y = some r → P) (hz : ∀ m w y, kz m w y = some r → P) : P := by
  cases hd : o with
  | none => rw [hd] at h; exact none_some_elim h | some df =>
    rw [hd] at h; cases df with
    | sextVar m w y => exact hs m w y h | zextVar m w y => exact hz m w y h
    | _ => exact none_some_elim h
omit hcl in
private theorem findDef_zext_sext {o : Option DefFact} {α : Type}
    {kz ks : Nat → Nat → Nat → Option α} {r : α}
    (h : (match o with
      | some (.zextVar m w y) => kz m w y | some (.sextVar m w y) => ks m w y
      | _ => none) = some r) {P : Prop}
    (hz : ∀ m w y, kz m w y = some r → P) (hs : ∀ m w y, ks m w y = some r → P) : P := by
  cases hd : o with
  | none => rw [hd] at h; exact none_some_elim h | some df =>
    rw [hd] at h; cases df with
    | zextVar m w y => exact hz m w y h | sextVar m w y => exact hs m w y h
    | _ => exact none_some_elim h
omit hcl in
private theorem findDef_ext2 {o₁ o₂ : Option DefFact} {α : Type}
    {ks kz : Nat → Nat → Nat → Nat → Nat → Nat → Option α} {r : α}
    (h : (match o₁, o₂ with
      | some (.sextVar m nx x), some (.sextVar m' ny y) => ks m nx x m' ny y
      | some (.zextVar m nx x), some (.zextVar m' ny y) => kz m nx x m' ny y
      | _, _ => none) = some r) {P : Prop}
    (hs : ∀ m nx x m' ny y, ks m nx x m' ny y = some r → P)
    (hz : ∀ m nx x m' ny y, kz m nx x m' ny y = some r → P) : P := by
  cases h1 : o₁ with | none => rw [h1] at h; exact none_some_elim h | some d1 =>
    rw [h1] at h; cases d1 with
    | sextVar m nx x =>
      cases h2 : o₂ with | none => rw [h2] at h; exact none_some_elim h | some d2 =>
        rw [h2] at h; cases d2 with
        | sextVar m' ny y => exact hs m nx x m' ny y h | _ => exact none_some_elim h
    | zextVar m nx x =>
      cases h2 : o₂ with | none => rw [h2] at h; exact none_some_elim h | some d2 =>
        rw [h2] at h; cases d2 with
        | zextVar m' ny y => exact hz m nx x m' ny y h | _ => exact none_some_elim h
    | _ => exact none_some_elim h
omit hcl in
private theorem findDef_and {defs : Trie DefFact} {x : Nat} {α : Type}
    {ki : Nat → Nat → BitVec 64 → Option α} {kv : Nat → Nat → Nat → Option α} {r : α}
    (h : (match defs.find? x with
      | some (.andVarImm w y c) => ki w y c
      | some (.andVarVar w y z) => kv w y z
      | _ => none) = some r) {P : Prop}
    (hi : ∀ w y c, ki w y c = some r → P) (hv : ∀ w y z, kv w y z = some r → P) : P := by
  cases hd : defs.find? x with
  | none => rw [hd] at h; exact none_some_elim h | some df =>
    rw [hd] at h; cases df with
    | andVarImm w y c => exact hi w y c h | andVarVar w y z => exact hv w y z h
    | _ => exact none_some_elim h
omit hcl in
private theorem findDef_testBit {defs : Trie DefFact} {x : Nat} {α : Type}
    {kt : Bool → Nat → Nat → BitVec 64 → Option α} {r : α}
    (h : (match defs.find? x with
      | some (.testBitVar neg w y c) => kt neg w y c | _ => none) = some r) {P : Prop}
    (ht : ∀ neg w y c, kt neg w y c = some r → P) : P := by
  cases hd : defs.find? x with
  | none => rw [hd] at h; exact none_some_elim h | some df =>
    rw [hd] at h; cases df with
    | testBitVar neg w y c => exact ht neg w y c h | _ => exact none_some_elim h
private theorem tryTestMemVarScr_clean {st : SymState I} {neg : Bool} {w x : Nat}
    {other : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive}
    {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    (h : tryTestMemVarScr I st neg w x other pd = some (c, cl, scrOut)) : NoLab I c := by
  have hemit : ∀ {m : Nat} {addr : Arg VNat i64} {other' : Arg VNat (.bits m)},
      (tryArg I st [] (.bits m) other' fun pb =>
        (I.gpr.testMemScr?.bind fun fn =>
          tryAddr I st .default addr (fun aa => fn st.scrConsts m neg aa pb pd)) <|>
        ((tryAddr I st .default addr (fun aa => I.gpr.testMem m neg aa pb pd) <|>
          (I.gpr.testMemZextIdx?.bind fun fn =>
            tryAddrZext I st addr (fun rb ri sc d => fn m neg rb ri sc d pb pd))).map
          fun p => (p.1, p.2, []))) = some (c, cl, scrOut) → NoLab I c := by
    intro m addr other' hh; obtain ⟨_, h1⟩ := tryArg_some hh
    exact or_some h1
      (fun hs => bind_some hs fun _ hfn h2 =>
        (tryAddr_some h2).elim fun _ h3 => hcl.testMemScr _ _ _ _ _ _ _ _ _ _ hfn h3)
      fun hf => map2_clean hf fun _ h2 => or_some h2
        (fun h3 => (tryAddr_some h3).elim fun _ h4 => hcl.testMem _ _ _ _ _ _ _ h4)
        (fun h3 => bind_some h3 fun _ hfn h4 => with_tryAddrZext h4 fun _ _ _ _ h5 =>
          hcl.testMemZextIdx _ _ _ _ _ _ _ _ _ _ _ hfn h5)
  dsimp only [tryTestMemVarScr] at h
  refine or_some h
    (fun h1 => findMemBits h1 fun _ _ hm => hemit (ite_else_none_eq hm).2) fun h2 => ?_
  refine findDef_zext_sext h2
    (fun _ _ _ hz => findMemBits (ite_else_none_eq hz).2 fun _ _ hm =>
      hemit (ite_else_none_eq hm).2)
    fun _ _ _ hs => ?_
  replace hs := (ite_else_none_eq hs).2
  cases other with | var _ => exact none_some_elim hs | imm _ =>
    exact findMemBits (ite_else_none_eq hs).2 fun _ _ hm => hemit (ite_else_none_eq hm).2
private theorem tryTestGprZextScr_clean {st : SymState I} {neg : Bool} {w x : Nat}
    {other : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive}
    {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    (h : tryTestGprZextScr I st neg w x other pd = some (c, cl, scrOut)) : NoLab I c := by
  dsimp only [tryTestGprZextScr] at h
  refine findDef_zext_sext h (fun _ _ _ hz => ?_) (fun _ _ _ hs => ?_)
  · obtain ⟨_, h1⟩ := tryArg_some (ite_else_none_eq hz).2; obtain ⟨_, h2⟩ := tryArg_some h1
    exact testOpScrOr_clean hcl h2
  · replace hs := (ite_else_none_eq hs).2
    cases other with | var _ => exact none_some_elim hs | imm _ =>
      obtain ⟨_, h1⟩ := tryArg_some (ite_else_none_eq hs).2; exact testOpScrOr_clean hcl h1
private theorem tryTestFuse_clean {st : SymState I} {neg : Bool} {w t : Nat}
    {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    {scrOut : List (I.Reg × BitVec 64)}
    (h : tryTestFuse I st neg w t pd = some (c, cl, scrOut)) : NoLab I c := by
  dsimp only [tryTestFuse] at h
  refine findDef_and h (fun _ _ _ hi => ?_) (fun _ _ _ hv => ?_)
  · refine or_some (ite_none_eq hi).2 (tryTestMemVarScr_clean hcl) fun h =>
      or_some h (tryTestGprZextScr_clean hcl) fun h2 => ?_
    obtain ⟨_, hk⟩ := tryArg_some h2; exact testOpScrOr_clean hcl hk
  · refine or_some (ite_none_eq hv).2 (tryTestMemVarScr_clean hcl) fun h =>
      or_some h (tryTestMemVarScr_clean hcl) fun h =>
      or_some h (tryTestGprZextScr_clean hcl) fun h =>
      or_some h (tryTestGprZextScr_clean hcl) fun h5 => ?_
    obtain ⟨_, hk1⟩ := tryArg_some h5; obtain ⟨_, hk2⟩ := tryArg_some hk1
    exact testOpScrOr_clean hcl hk2
omit hcl in
private theorem cmpMemRes_fst (st : SymState I) (co : CmpOp) (w : Nat)
    (a b : SymArg) (pd : PDst I.Reg I.VReg I.Cond .bool) (d : List I.Directive) (cl : FlagMask) :
    (cmpMemRes I st co w a b pd d cl).1 = d := by
  dsimp only [cmpMemRes]; cases I.gpr.cmpMemFlagsOut? co pd <;> rfl
private theorem cmpOpScr_clean {scr : List (I.Reg × BitVec 64)} {vh : VariantHint} {co : CmpOp}
    {w : Nat} {pa pb : PArg I.Reg I.VReg I.Cond (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    (h : cmpOpScr I scr vh co w pa pb pd = some (c, cl, scrOut)) : NoLab I c := by
  dsimp only [cmpOpScr] at h
  cases hfn : I.gpr.opScr? with
  | some fn => rw [hfn] at h; exact hcl.opScr fn _ _ _ _ _ _ _ _ hfn h
  | none =>
    rw [hfn] at h
    exact map2_clean h fun _ hop => hcl.op _ _ _ _ _ _ hop
private theorem tryWidenZextCmp_clean {st : SymState I} {vh : VariantHint} {co : CmpOp}
    {w : Nat} {a b : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {fl : Option FlagFact} {ex : Option I.Cond}
    {iz : Bool} {scrOut : List (I.Reg × BitVec 64)}
    (h : tryWidenZextCmp I st vh co w a b pd = some (c, cl, fl, ex, iz, scrOut)) :
    NoLab I c :=
  bind_some2 (ite_none_eq h).2 fun _ _ _ hm =>
    map3_clean hm fun _ hop => cmpOpScr_clean hcl hop
private theorem shiftCmpGo_clean {st : SymState I} {co : CmpOp} {w x y : Nat}
    {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask} {ls : Bool}
    (h : shiftCmpGo I st co w x y pd = some (c, cl, ls)) : NoLab I c :=
  or_some h
    (fun h1 => bind_some3 h1 fun _ _ _ _ h2 => bind_some h2 fun _ _ h3 =>
      bind_some h3 fun _ _ h4 =>
        map2_clean h4 fun _ hsc => hcl.shiftCmp _ _ _ _ _ _ _ _ _ _ hsc)
    (fun h1 => bind_some3 h1 fun _ _ _ _ h2 => bind_some h2 fun _ _ h3 =>
      bind_some h3 fun _ _ h4 =>
        map2_clean h4 fun _ hsc => hcl.shiftCmp _ _ _ _ _ _ _ _ _ _ hsc)
private theorem tryExtCmpRun_clean {st : SymState I} {vh : VariantHint} {co : CmpOp}
    {m : Nat} {x : Nat} {cm : BitVec m} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : ((match st.memDefs.find? x with
      | some (.bits m', addr) =>
        if Nat.beq m' m then
          let emit : Option (List I.Directive × FlagMask ×
              List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
            (I.gpr.cmpMemAddrScr?.bind fun fn =>
              tryAddr I st .default addr
                (fun aa => fn st.scrConsts st.scrAddr co m aa (.imm cm) pd)) <|>
            (I.gpr.cmpMemZextIdxAddrScr?.bind fun fn =>
              tryAddrZext I st addr (fun rb ri sc d =>
                fn st.scrConsts st.scrAddr co m rb ri sc d (.imm cm) pd)) <|>
            ((tryAddr I st .default addr (fun aa => I.gpr.cmpMem co m aa (.imm cm) pd) <|>
              tryAddrZext I st addr (fun rb ri sc d =>
                I.gpr.cmpMemZextIdx co m rb ri sc d (.imm cm) pd)).map fun p =>
              (p.1, p.2, [], none))
          emit.map fun p =>
            let r := cmpMemRes I st co m (.var x) (.immBits m (cm.setWidth 64)) pd p.1 p.2.1
            (r.1, r.2.1, r.2.2.1, r.2.2.2,
              I.gpr.zeroExtBoolCmp && (I.gpr.cmpMemFlagsOut? co pd).isNone, p.2.2.1, p.2.2.2)
        else none
      | _ => none) <|>
      if I.supportsTestFuse then
        (tryWidenZextCmp I st vh co m (.var x) (.imm cm) pd).map (fun p =>
          (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, none)) <|>
        tryGpr I st.regs (.var x) fun rx =>
          (cmpOpScr I st.scrConsts vh co m (.gpr rx) (.imm cm) pd).map fun p =>
            let lf? := I.gpr.cmpFlagsOut? co m (.gpr rx) (.imm cm) pd
            let immS : SymArg := .immBits m (cm.setWidth 64)
            let fl := match lf? with
              | some lf =>
                some (.cmp m (if lf then .var x else immS) (if lf then immS else .var x) false)
              | none => killFlags I p.2.1 st.flags
            let ex := match pd with
              | .gpr _ => lf?.bind fun lf => I.gpr.condOfCmp? (if lf then co else co.swap)
              | _ => none
            (p.1, p.2.1, fl, ex, zeroExtCmpEff I co m (.gpr rx) (.imm cm) pd, p.2.2, none)
      else none) = some (c, cl, fl, ex, iz, scrOut, saOut)) : NoLab I c :=
  or_some h
    (fun h1 => findMemBits h1 fun _ _ hm => by
      have hm2 := (ite_else_none_eq hm).2; dsimp only at hm2
      exact map4_clean hm2 (fun _ hk => cmpMemEmit_clean hcl hk)
        (fun d cl0 _ _ => cmpMemRes_fst st co m _ _ pd d cl0))
    fun h2 => or_some (ite_else_none_eq h2).2
      (fun hwz => map6_clean hwz fun _ hwz' => tryWidenZextCmp_clean hcl hwz')
      fun hg => (tryGpr_some hg).elim fun _ hk =>
        map3_clean hk fun _ hop => cmpOpScr_clean hcl hop
private theorem tryExtCmp_clean {st : SymState I} {vh : VariantHint} {co : CmpOp} {w t : Nat}
    {ci : BitVec w} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryExtCmp I st vh co w t ci pd = some (c, cl, fl, ex, iz, scrOut, saOut)) :
    NoLab I c := by
  dsimp only [tryExtCmp] at h
  exact findDef_ext h (fun _ _ _ hs => tryExtCmpRun_clean hcl (ite_none_eq hs).2)
    (fun _ _ _ hz => tryExtCmpRun_clean hcl (ite_none_eq hz).2)
private theorem tryExtCmp2Run_clean {st : SymState I} {vh : VariantHint} {co : CmpOp}
    {m x y : Nat} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (hr : (let cmpGprMem (co' : CmpOp) (a b : Nat) :
          Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
            List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
        (tryCmpMemVarAddrScr I st co' m a (.var b) pd).map fun p =>
          let r := cmpMemRes I st co' m (.var a) (.var b) pd p.1 p.2.1
          (r.1, r.2.1, r.2.2.1, r.2.2.2,
            I.gpr.zeroExtBoolCmp && (I.gpr.cmpMemFlagsOut? co' pd).isNone, p.2.2.1, p.2.2.2)
       cmpGprMem co x y <|> cmpGprMem co.swap y x <|>
        (if I.supportsTestFuse then
          (tryWidenZextCmp I st vh co m (.var x) (.var y) pd).map (fun p =>
            (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, none)) <|>
          tryGpr I st.regs (.var x) fun rx =>
            tryGpr I st.regs (.var y) fun ry =>
              (cmpOpScr I st.scrConsts vh co m (.gpr rx) (.gpr ry) pd).map fun p =>
                let lf? := I.gpr.cmpFlagsOut? co m (.gpr rx) (.gpr ry) pd
                let fl := match lf? with
                  | some lf =>
                    some (.cmp m (if lf then .var x else .var y)
                                  (if lf then .var y else .var x) false)
                  | none => killFlags I p.2.1 st.flags
                let ex := match pd with
                  | .gpr _ => lf?.bind fun lf => I.gpr.condOfCmp? (if lf then co else co.swap)
                  | _ => none
                (p.1, p.2.1, fl, ex, zeroExtCmpEff I co m (.gpr rx) (.gpr ry) pd, p.2.2, none)
         else none)) = some (c, cl, fl, ex, iz, scrOut, saOut)) : NoLab I c := by
  dsimp only at hr
  refine or_some hr
    (fun h1 => map4_clean h1 (fun _ hcmv => tryCmpMemVarAddrScr_clean hcl hcmv)
      (fun d cl0 _ _ => cmpMemRes_fst st co m _ _ pd d cl0)) fun hr => ?_
  refine or_some hr
    (fun h1 => map4_clean h1 (fun _ hcmv => tryCmpMemVarAddrScr_clean hcl hcmv)
      (fun d cl0 _ _ => cmpMemRes_fst st co.swap m _ _ pd d cl0)) fun hr => ?_
  refine or_some (ite_else_none_eq hr).2
    (fun hwz => map6_clean hwz fun _ hwz' => tryWidenZextCmp_clean hcl hwz') fun hg => ?_
  obtain ⟨_, hk1⟩ := tryGpr_some hg; obtain ⟨_, hk2⟩ := tryGpr_some hk1
  exact map3_clean hk2 fun _ hop => cmpOpScr_clean hcl hop
private theorem tryExtCmp2_clean {st : SymState I} {vh : VariantHint} {co : CmpOp}
    {w tx ty : Nat} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryExtCmp2 I st vh co w tx ty pd = some (c, cl, fl, ex, iz, scrOut, saOut)) :
    NoLab I c := by
  dsimp only [tryExtCmp2] at h
  exact findDef_ext2 h (fun _ _ _ _ _ _ hs => tryExtCmp2Run_clean hcl (ite_none_eq hs).2)
    (fun _ _ _ _ _ _ hz => tryExtCmp2Run_clean hcl (ite_none_eq hz).2)
private theorem tryFuseCmp_clean {st : SymState I} {vh : VariantHint} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {c : List I.Directive} {cl : FlagMask} {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryFuseCmp I st vh code args dsts = some (c, cl, fl, ex, iz, scrOut, saOut)) :
    NoLab I c := by
  revert args dsts h
  induction code with
  | cmp co ty mty _ =>
    cases ty with
    | bits n =>
      cases mty with
      | bool =>
        intro args dsts h; rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
        dsimp only [tryFuseCmp] at h; replace h := (ite_none_eq h).2
        refine or_some h (fun ht => ?_) fun h => ?_
        · refine map3_clean (ite_else_none_eq ht).2 fun _ ht' => ?_
          cases a with
          | var _ => cases b with
            | imm _ => exact tryTestFuse_clean hcl (ite_else_none_eq ht').2
            | var _ => exact none_some_elim ht'
          | imm _ => cases b with
            | var _ => exact tryTestFuse_clean hcl (ite_else_none_eq ht').2
            | imm _ => exact none_some_elim ht'
        refine or_some h (fun he => ?_) fun h => ?_
        · cases a <;> cases b <;>
            first | exact tryExtCmp_clean hcl he | exact tryExtCmp2_clean hcl he
                  | exact none_some_elim he
        refine or_some h (fun hm => ?_) fun h => ?_
        · refine or_some hm (fun h1 => ?_) (fun h2 => ?_)
          · cases a with | imm _ => exact none_some_elim h1 | var x =>
              refine map4_clean h1 (fun _ => tryCmpMemVarAddrScr_clean hcl) fun d cl0 _ _ => ?_
              dsimp only; cases toSymArg I (.bits n) b
              · rfl
              · exact cmpMemRes_fst st co n _ _ pd d cl0
          · cases b with | imm _ => exact none_some_elim h2 | var y =>
              refine map4_clean h2 (fun _ => tryCmpMemVarAddrScr_clean hcl) fun d cl0 _ _ => ?_
              dsimp only; cases toSymArg I (.bits n) a
              · rfl
              · exact cmpMemRes_fst st co.swap n _ _ pd d cl0
        refine or_some h (fun hs => ?_) fun h => ?_
        · cases a with | imm _ => exact none_some_elim hs | var _ =>
            cases b with | imm _ => exact none_some_elim hs | var _ =>
              exact map3_clean hs fun _ hgo => shiftCmpGo_clean hcl hgo
        exact or_some h
          (fun hwz => map6_clean hwz fun _ hwz' => tryWidenZextCmp_clean hcl hwz')
          (fun hxf => map3_clean hxf fun _ hxf' => tryExtFuseCmp_clean hcl hxf')
      | _ => intro _ _ h; exact none_some_elim h
    | _ => intro _ _ h; exact none_some_elim h
  | _ => intro _ _ h; exact none_some_elim h
private theorem tryLoadSext_clean {st : SymState I} {vh : VariantHint} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {c : List I.Directive} {cl : FlagMask}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryLoadSext I st vh code args dsts = some (c, cl, scrOut, saOut)) : NoLab I c := by
  revert args dsts h
  induction code with
  | sext m n =>
    intro args dsts h; rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with | imm _ => exact none_some_elim h | var x =>
      cases d0 with | vec _ => exact none_some_elim h | gpr rd =>
        refine findMemBits h fun _ _ hm => or_some (ite_else_none_eq hm).2
          (fun h1 => bind_some h1 fun _ hfn ha =>
            (tryAddr_some ha).elim fun _ h2 => hcl.loadSextAddrScr _ _ _ _ _ _ _ _ _ _ _ hfn h2)
          fun h => or_some h
            (fun h1 => bind_some h1 fun _ hfn hz =>
              with_tryAddrZext hz fun _ _ _ _ h2 =>
                hcl.loadSextZextIdxAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfn h2)
            fun hfb => map2_clean hfb fun _ h1 => or_some h1
              (fun ha => (tryAddr_some ha).elim fun _ h2 => hcl.loadSext _ _ _ _ _ _ h2)
              (fun hz => with_tryAddrZext hz fun _ _ _ _ h2 =>
                hcl.loadSextZextIdx _ _ _ _ _ _ _ _ _ h2)
  | _ => intro _ _ h; exact none_some_elim h
private theorem tryTestSlot_clean {h' : I.Hints} {st : SymState I} {neg : Bool} {n t : Nat}
    {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    (h : tryTestSlot I h' st neg n t pd = some (c, cl)) : NoLab I c := by
  dsimp only [tryTestSlot] at h
  exact findDef_and (ite_none_eq h).2
    (fun _ _ _ hi => bind_some (ite_else_none_eq hi).2 fun _ _ hk => hcl.testMem _ _ _ _ _ _ _ hk)
    (fun _ _ _ hv => or_some (ite_else_none_eq hv).2
      (fun h1 => bind_some h1 fun _ _ hk =>
        (tryArg_some hk).elim fun _ hk' => hcl.testMem _ _ _ _ _ _ _ hk')
      (fun h1 => bind_some h1 fun _ _ hk =>
        (tryArg_some hk).elim fun _ hk' => hcl.testMem _ _ _ _ _ _ _ hk'))
private theorem tryExtSlot_clean {h' : I.Hints} {st : SymState I} {co : CmpOp} {n t : Nat}
    {ci : BitVec n} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    (h : tryExtSlot I h' st co n t ci pd = some (c, cl)) : NoLab I c := by
  dsimp only [tryExtSlot] at h
  exact findDef_ext h
    (fun _ _ _ hs => bind_some (ite_else_none_eq hs).2 fun _ _ hk => hcl.cmpMem _ _ _ _ _ _ _ hk)
    (fun _ _ _ hz => bind_some (ite_else_none_eq hz).2 fun _ _ hk => hcl.cmpMem _ _ _ _ _ _ _ hk)
private theorem tryAluSlot_clean {h' : I.Hints} {st : SymState I} {n : Nat}
    {code : OpCode [.bits n, .bits n] [.bits n]} {a b : Arg VNat (.bits n)} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : tryAluSlot I h' st n code a b rd = some (c, cl, z32)) : NoLab I c :=
  map2_clean (ite_none_eq h).2 fun _ hs =>
    or_some hs
      (fun h1 => by
        cases a with
        | imm _ => exact none_some_elim h1
        | var _ =>
          exact bind_some h1 fun _ _ hk =>
            (tryArg_some hk).elim fun _ hk' => hcl.aluMem _ _ _ _ _ _ _ _ hk')
      (fun h2 => by
        cases b with
        | imm _ => exact none_some_elim h2
        | var _ =>
          exact bind_some h2 fun _ _ hk =>
            (tryArg_some hk).elim fun _ hk' => hcl.aluMem _ _ _ _ _ _ _ _ hk')
private theorem trySlotOp_clean {h' : I.Hints} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {c : List I.Directive} {cl : FlagMask} {iz z : Bool} {fl : Option FlagFact} {ex : Option I.Cond}
    (h : trySlotOp I h' st code args dsts = some (c, cl, iz, z, fl, ex)) : NoLab I c := by
  revert args dsts h
  induction code with
  | cmp co ty mty _ =>
    cases ty with
    | bits n =>
      cases mty with
      | bool =>
        intro args dsts h; rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
        dsimp only [trySlotOp] at h; refine map5_clean (ite_none_eq h).2 fun _ hs => ?_
        refine or_some hs (fun ht => ?_) fun hs => ?_
        · refine map2_clean (ite_else_none_eq ht).2 fun _ ht' => ?_
          cases a with
          | var _ => cases b with
            | imm _ => exact tryTestSlot_clean hcl (ite_else_none_eq ht').2
            | var _ => exact none_some_elim ht'
          | imm _ => cases b with
            | var _ => exact tryTestSlot_clean hcl (ite_else_none_eq ht').2
            | imm _ => exact none_some_elim ht'
        refine or_some hs (fun he => ?_) fun hm => ?_
        · cases a with
          | var _ => cases b with
            | imm _ => exact map2_clean he fun _ h1 => tryExtSlot_clean hcl h1
            | var _ => exact none_some_elim he
          | imm _ => cases b with
            | var _ => exact map2_clean he fun _ h1 => tryExtSlot_clean hcl h1
            | imm _ => exact none_some_elim he
        · refine or_some (ite_none_eq hm).2 (fun h1 => ?_) (fun h2 => ?_)
          · cases a with | imm _ => exact none_some_elim h1 | var x =>
              refine bind_some h1 fun _ _ hk => ?_; obtain ⟨_, hk'⟩ := tryArg_some hk
              refine map2_clean hk' (fun _ hcm => hcl.cmpMem _ _ _ _ _ _ _ hcm) fun d cl0 => ?_
              dsimp only; cases toSymArg I (.bits n) b
              · rfl
              · exact cmpMemRes_fst st co n _ _ pd d cl0
          · cases b with | imm _ => exact none_some_elim h2 | var y =>
              refine bind_some h2 fun _ _ hk => ?_; obtain ⟨_, hk'⟩ := tryArg_some hk
              refine map2_clean hk' (fun _ hcm => hcl.cmpMem _ _ _ _ _ _ _ hcm) fun d cl0 => ?_
              dsimp only; cases toSymArg I (.bits n) a
              · rfl
              · exact cmpMemRes_fst st co.swap n _ _ pd d cl0
      | _ => intro _ _ h; exact none_some_elim h
    | _ => intro _ _ h; exact none_some_elim h
  | add ty | sub ty | mul ty | and ty | or ty | xor ty =>
    cases ty with
    | bits _ =>
      intro args dsts h; rcases args with ⟨_, _, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases d0 with
      | vec _ => exact none_some_elim h
      | gpr _ => exact map3_clean h fun _ hs => tryAluSlot_clean hcl hs
    | _ => intro _ _ h; exact none_some_elim h
  | _ => intro _ _ h; exact none_some_elim h
private theorem tryLeaArithZext_clean {st : SymState I} {sig : List Ty} {w : Nat}
    {code : OpCode sig [.bits w]} {args : Tup (Arg VNat) sig} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z : Bool} {sa : Option (ScrAddr I.Reg)}
    (hz : tryLeaArithZext I st code args (ts := [.bits w]) (.gpr rd, ()) = some (c, cl, z, sa)) :
    NoLab I c := by
  cases Nat.decEq w 64 with
  | isTrue h64 =>
    subst h64; dsimp only [tryLeaArithZext] at hz
    refine bind_some4 hz fun _ _ _ _ _ hz => bind_some hz fun _ _ hz =>
      bind_some hz fun _ _ hz => ?_
    cases hfn : I.gpr.leaArithZextScr? with
    | some fn =>
      rw [hfn] at hz
      exact map3_clean hz fun _ hlea => hcl.leaArithZextScr fn _ _ _ _ _ _ _ _ _ hfn hlea
    | none =>
      rw [hfn] at hz
      exact map2_clean hz fun _ hlea => hcl.leaArithZext _ _ _ _ _ _ _ hlea
  | isFalse hne =>
    have hnone : tryLeaArithZext I st code args (ts := [.bits w]) (.gpr rd, ()) = none := by
      delta tryLeaArithZext; dsimp only
      delta tryLeaArithZext.match_9 tryLeaArithZext._sparseCasesOn_9
        extractLeaZext64._sparseCasesOn_4
      dsimp only
      exact dite_eq_right_of_eq_false (eq_false hne)
    rw [hnone] at hz; exact none_some_elim hz
private theorem tryLeaArith_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {c : List I.Directive} {cl : FlagMask} {z : Bool} {sa : Option (ScrAddr I.Reg)}
    (htl : tryLeaArith I st code args dsts = some (c, cl, z, sa)) : NoLab I c := by
  cases ts with
  | nil => exact none_some_elim htl
  | cons t0 ts' =>
    cases ts' with
    | cons _ _ => cases t0 <;> exact none_some_elim htl
    | nil =>
      cases t0 with
      | bits w =>
        rcases dsts with ⟨d0, ⟨⟩⟩
        cases d0 with | vec _ => exact none_some_elim htl | gpr rd =>
          dsimp only [tryLeaArith] at htl; replace htl := (ite_none_eq htl).2
          refine or_some htl (fun htl => or_some htl (fun htl => ?_) (tryLeaArithZext_clean hcl))
            fun hsa => or_some hsa
              (fun h1 => map3_clean h1 fun _ h2 => tryShiftAlu_clean hcl h2)
              fun hbfi => or_some hbfi
                (fun h1 => map3_clean h1 fun _ h2 => tryBitfieldArith_clean hcl h2)
                (fun h1 => map3_clean h1 fun _ h2 => tryShiftInvAlu_clean hcl h2)
          refine bind_some4 htl fun _ _ _ _ _ htl => bind_some htl fun _ _ htl =>
            bind_some htl fun _ _ htl => ?_
          cases hfn : I.gpr.leaArithScr? with
          | some fn =>
            rw [hfn] at htl
            exact map3_clean htl fun _ hlea => hcl.leaArithScr fn _ _ _ _ _ _ _ _ _ _ hfn hlea
          | none =>
            rw [hfn] at htl
            exact map2_clean htl fun _ hlea => hcl.leaArith _ _ _ _ _ _ _ _ hlea
      | _ => exact none_some_elim htl
omit hcl in
private theorem reuseFlag_match5_elim {α : Type} {fl : Option FlagFact} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {r : α} {k : _}
    (h : tryReuseFlagCmp.match_5 I (fun _ _ _ _ _ _ => Option α) fl sig ts code args dsts
      k (fun _ _ _ _ _ _ => none) = some r) {P : Prop}
    (hk : ∀ w lhs rhs eqNe co n hm a b pd, k w lhs rhs eqNe co n hm a b pd = some r → P) : P := by
  cases fl with | none => exact none_some_elim h | some ff =>
    cases ff; revert args dsts h
    induction code with
    | cmp co ty mty hm =>
      cases ty with
      | bits n => cases mty with
        | bool =>
          intro args dsts h; rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
          exact hk _ _ _ _ co n hm a b pd h
        | _ => intro _ _ h; exact none_some_elim h
      | _ => intro _ _ h; exact none_some_elim h
    | _ => intro _ _ h; exact none_some_elim h
private theorem tryReuseFlagCmp_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool} {scr : List (I.Reg × BitVec 64)}
    {sa : Option (ScrAddr I.Reg)}
    (h : tryReuseFlagCmp I st code args dsts = some (c, cl, fl, ex, iz, scr, sa)) : NoLab I c := by
  dsimp only [tryReuseFlagCmp] at h
  refine reuseFlag_match5_elim h fun _ _ _ _ _ _ _ _ _ pd h => ?_
  refine bind_some3 h fun _ _ _ _ h => bind_some h fun _ _ h =>
    bind_some (ite_none_eq h).2 fun _ _ h => ?_
  cases pd with
  | vec _ => exact none_some_elim h
  | flag _ => rw [← some_fst_eq (ite_else_none_eq h).2]; exact NoLab.nil
  | gpr _ => exact map4_clean h fun _ hop => lowerOpAddrScr_clean hcl hop
omit hcl in
private theorem selExt_match6_elim {α : Type} {o : _} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {r : α} {k : _}
    (h : trySelectExt.match_6 I (fun _ _ _ _ _ _ => Option α) o sig ts code args dsts
      k (fun _ _ _ _ _ _ => none) = some r) {P : Prop}
    (hk : ∀ fn w ca aa ba rd, o = some fn → k fn w ca aa ba rd = some r → P) : P := by
  cases ho : o with | none => rw [ho] at h; exact none_some_elim h | some fn =>
    rw [ho] at h; revert args dsts h
    induction code with
    | select t =>
      cases t with
      | bits w =>
        intro args dsts h; rcases args with ⟨ca, aa, ba, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
        cases d0 with | vec _ => exact none_some_elim h | gpr rd => exact hk fn w ca aa ba rd ho h
      | _ => intro _ _ h; exact none_some_elim h
    | _ => intro _ _ h; exact none_some_elim h
private theorem trySelectExt_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : trySelectExt I st code args dsts = some (c, cl, z32)) : NoLab I c := by
  dsimp only [trySelectExt] at h
  refine selExt_match6_elim h fun fn w ca aa ba rd hfns h => ?_
  have hgo : ∀ (opFirst : Bool) (baseArg opArg : Arg VNat (.bits w)),
      (match baseArg, asIncOrInv? st.defs w opArg with
       | .var xa, some (isInv, yb) =>
         (findGprFor I true st.regs (.var xa)).bind fun ra =>
           (findGprFor I true st.regs (.var yb)).bind fun rb =>
             tryArg I st [] .bool ca fun pc => (fn isInv w pc ra rb opFirst rd).map fun p =>
               (p.1, p.2, Nat.beq w 32 && I.gpr.zeroUpper32SelectExt)
       | _, _ => none) = some (c, cl, z32) → NoLab I c := by
    intro opFirst baseArg opArg hg
    cases baseArg with | imm _ => exact none_some_elim hg | var _ =>
      cases hai : asIncOrInv? st.defs w opArg with
      | none => rw [hai] at hg; exact none_some_elim hg | some p =>
        rcases p with ⟨_, _⟩; rw [hai] at hg
        refine bind_some hg fun _ _ hg => bind_some hg fun _ _ hg => ?_
        obtain ⟨_, hk⟩ := tryArg_some hg
        exact map2_clean hk fun _ hs => hcl.selectExt fn _ _ _ _ _ _ _ _ _ hfns hs
  exact or_some (ite_none_eq h).2 (hgo false aa ba) (hgo true ba aa)
private theorem trySelectNeg_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : trySelectNeg I st code args dsts = some (c, cl, z32)) : NoLab I c := by
  dsimp only [trySelectNeg] at h
  refine or_some h (fun h1 => ?_) (trySelectExt_clean hcl); clear h
  cases hfns : I.gpr.selectNeg? with
  | none => rw [hfns] at h1; exact none_some_elim h1 | some _ =>
    rw [hfns] at h1; revert args dsts h1
    induction code with
    | select t =>
      cases t with
      | bits _ =>
        intro args dsts h1; rcases args with ⟨_, _, _, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
        cases d0 with | vec _ => exact none_some_elim h1 | gpr _ =>
          dsimp only at h1
          refine bind_some2 (ite_none_eq h1).2 fun _ _ _ h1 => bind_some h1 fun _ _ h1 => ?_
          obtain ⟨_, hk⟩ := tryArg_some h1
          exact map2_clean hk fun _ hs => hcl.selectNeg _ _ _ _ _ _ _ _ hfns hs
      | _ => intro _ _ h1; exact none_some_elim h1
    | _ => intro _ _ h1; exact none_some_elim h1
omit hcl in
private theorem selBm_match6_elim {α : Type} {o : _} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {r : α} {k : _}
    (h : trySelectBitMask.match_6 I (fun _ _ _ _ _ _ => Option α) o sig ts code args dsts
      k (fun _ _ _ _ _ _ => none) = some r) {P : Prop}
    (hk : ∀ opScr sw b ca cb rd, o = some opScr → k opScr sw b ca cb rd = some r → P) : P := by
  cases ho : o with | none => rw [ho] at h; exact none_some_elim h | some opScr =>
    rw [ho] at h; revert args dsts h
    induction code with
    | select t =>
      cases t with
      | bits sw =>
        intro args dsts h; rcases args with ⟨ca, aa, ba, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
        cases ca with | imm _ => exact none_some_elim h | var b =>
          cases aa with | var _ => exact none_some_elim h | imm ca =>
            cases ba with | var _ => exact none_some_elim h | imm cb =>
              cases d0 with
              | vec _ => exact none_some_elim h | gpr rd => exact hk opScr sw b ca cb rd ho h
      | _ => intro _ _ h; exact none_some_elim h
    | _ => intro _ _ h; exact none_some_elim h
private theorem trySelectBitMask_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    {scrOut : List (I.Reg × BitVec 64)}
    (h : trySelectBitMask I st code args dsts = some (c, cl, z32, scrOut)) : NoLab I c := by
  dsimp only [trySelectBitMask] at h
  refine or_some h (trySelectBitMaskSbfx_clean hcl) fun h1 => ?_
  refine selBm_match6_elim (ite_none_eq h1).2 fun opScr _ b _ _ _ hop h => ?_
  replace h := (ite_none_eq (ite_none_eq h).2).2
  refine bind_some2 h fun _ orOne _ h => findDef_testBit h fun neg _ _ _ h => ?_
  refine bind_some (ite_none_eq h).2 fun _ _ h => ?_
  refine bind_some3 (ite_none_eq h).2 fun c1 _ _ h1 h => bind_some3 h fun c2 _ _ h2 h => ?_
  have hc1 : NoLab I c1 := hcl.opScr opScr _ _ _ _ _ _ _ _ hop h1
  have hc2 : NoLab I c2 := by
    dsimp only at h2; cases hwn : (_ == neg) <;> rw [hwn] at h2 <;>
      exact hcl.opScr opScr _ _ _ _ _ _ _ _ hop h2
  cases orOne with
  | false => rw [← some_fst_eq h]; exact NoLab.append hc1 hc2
  | true => exact map_clean3 h fun _ _ _ h3 =>
      (hc1.append hc2).append (hcl.opScr opScr _ _ _ _ _ _ _ _ hop h3)
omit hcl in
private theorem addCarry_match3_elim {o : Option DefFact} {α : Type}
    {k : Nat → Option α} {r : α}
    (h : tryAddCarry.match_3 (fun _ => Option α) o k (fun _ => none) = some r) {P : Prop}
    (hk : ∀ b, k b = some r → P) : P := by
  cases hd : o with
  | none => rw [hd] at h; exact none_some_elim h | some df =>
    rw [hd] at h; cases df with
    | ofBoolVar w b =>
      cases Nat.decEq w 64 with
      | isFalse hne =>
        delta tryAddCarry.match_3 abiTargets._sparseCasesOn_3 tryAddCarry._sparseCasesOn_3 at h
        dsimp only at h; rw [dite_eq_right_of_eq_false (eq_false hne)] at h; exact none_some_elim h
      | isTrue hw => subst hw; exact hk b h
    | _ => exact none_some_elim h
private theorem tryAddCarryRun_clean {st : SymState I} {c : List I.Directive} {cl : FlagMask}
    (isSub : Bool) (x u : Nat) (rd : I.Reg)
    (hh : (if (st.regs.any fun p => symArgEq p.1 (.var u)) = true then none
     else tryAddCarry.match_3 (fun _ => Option (List I.Directive × FlagMask)) (st.defs.find? u)
       (fun b =>
         (findGprFor I true st.regs (.var x)).bind fun rx =>
           (I.gpr.condOfCmp? .ult).bind fun cUlt =>
             (I.gpr.condOfCmp? .uge).bind fun cUge =>
               (if (st.regs.any fun p =>
                   symArgEq p.1 (.var b) && regLocEq p.2 (.flag cUlt)) = true
                then some (true, cUlt)
                else if (st.regs.any fun p =>
                    symArgEq p.1 (.var b) && regLocEq p.2 (.flag cUge)) = true
                then some (false, I.gpr.negCond cUge)
                else none).bind fun p =>
                 if (isSub == p.1) = true then
                   I.gpr.op (.subb 64)
                     (.gpr rx, .imm (if p.1 = true then 0#64 else ~~~0#64), .flag p.2, ())
                     (.gpr rd, .flag p.2, ()) .default
                 else
                   I.gpr.op (.addc 64)
                     (.gpr rx, .imm (if p.1 = true then 0#64 else ~~~0#64), .flag p.2, ())
                     (.gpr rd, .flag p.2, ()) .default)
       (fun _ => none)) = some (c, cl)) : NoLab I c := by
  refine addCarry_match3_elim (ite_none_eq hh).2 fun _ hh => ?_
  refine bind_some hh fun _ _ hh => bind_some hh fun _ _ hh =>
    bind_some hh fun _ _ hh => bind_some2 hh fun useCarry _ _ hh => ?_
  dsimp only at hh
  cases hus : (isSub == useCarry) <;> rw [hus] at hh <;> exact hcl.op _ _ _ _ _ _ hh
omit hcl in
private theorem addCarry_match6_elim {α : Type} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {r : α}
    {kAdd kSub : VNat (.bits 64) → VNat (.bits 64) → I.Reg → Option α}
    (h : tryAddCarry.match_6 I (fun _ _ _ _ _ => Option α) sig ts code args dsts
      kAdd kSub (fun _ _ _ _ _ => none) = some r) {P : Prop}
    (ha : ∀ x u rd, kAdd x u rd = some r → P) (hs : ∀ x u rd, kSub x u rd = some r → P) : P := by
  revert args dsts h
  induction code with
  | add t =>
    cases t with
    | bits n =>
      intro args dsts h; rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases Nat.decEq n 64 with
      | isFalse hne =>
        delta tryAddCarry.match_6 tryAddCarry._sparseCasesOn_6 opProducesZ32._sparseCasesOn_4 at h
        dsimp only at h; rw [dite_eq_right_of_eq_false (eq_false hne)] at h; exact none_some_elim h
      | isTrue hn =>
        subst hn; cases a with | imm _ => exact none_some_elim h | var x =>
          cases b with | imm _ => exact none_some_elim h | var u =>
            cases d0 with | vec _ => exact none_some_elim h | gpr rd => exact ha x u rd h
    | _ => intro _ _ h; exact none_some_elim h
  | sub t =>
    cases t with
    | bits n =>
      intro args dsts h; rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases Nat.decEq n 64 with
      | isFalse hne =>
        delta tryAddCarry.match_6 tryAddCarry._sparseCasesOn_6 opProducesZ32._sparseCasesOn_4 at h
        dsimp only at h; rw [dite_eq_right_of_eq_false (eq_false hne)] at h; exact none_some_elim h
      | isTrue hn =>
        subst hn; cases a with | imm _ => exact none_some_elim h | var x =>
          cases b with | imm _ => exact none_some_elim h | var u =>
            cases d0 with | vec _ => exact none_some_elim h | gpr rd => exact hs x u rd h
    | _ => intro _ _ h; exact none_some_elim h
  | _ => intro _ _ h; exact none_some_elim h
private theorem tryAddCarry_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    (h : tryAddCarry I st code args dsts = some (c, cl)) : NoLab I c := by
  delta tryAddCarry at h; dsimp only at h
  exact addCarry_match6_elim (ite_none_eq h).2
    (fun x u rd hh => or_some hh (tryAddCarryRun_clean hcl false x u rd)
      (tryAddCarryRun_clean hcl false u x rd))
    (fun x u rd hh => tryAddCarryRun_clean hcl true x u rd hh)
private theorem emitLea2Mul_clean {w : Nat} {rx : I.Reg} {sc1 sc2 : AddrScale}
    {rb? : Option I.Reg} {disp : Int64} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : emitLea2Mul I w rx sc1 sc2 rb? disp rd = some (c, cl, z32)) : NoLab I c := by
  dsimp only [emitLea2Mul] at h
  refine bind_some2 (ite_none_eq h).2 fun c1 _ hl1 h => ?_
  refine bind_some2 (ite_none_eq h).2 fun c2 _ hl2 h => ?_
  rw [← some_fst_eq (ite_none_eq h).2]
  refine (hcl.leaArith _ _ _ _ _ _ _ _ hl1).append ?_
  cases rb? with
  | some _ => exact hcl.leaArith _ _ _ _ _ _ _ _ hl2
  | none =>
    dsimp only at hl2
    cases hsc : (sc2 == AddrScale.s2) <;> rw [hsc] at hl2 <;>
      exact hcl.leaArith _ _ _ _ _ _ _ _ hl2
omit hcl in
private theorem findDef_mulImm {o : Option DefFact} {α : Type}
    {k : Nat → Nat → BitVec 64 → Option α} {r : α}
    (h : (match o with | some (.mulVarImm w x c) => k w x c | _ => none) = some r) {P : Prop}
    (hk : ∀ w x c, k w x c = some r → P) : P := by
  cases hd : o with
  | none => rw [hd] at h; exact none_some_elim h | some df =>
    rw [hd] at h; cases df with | mulVarImm w x c => exact hk w x c h | _ => exact none_some_elim h
omit hcl in
private theorem findDef_mulVar {o : Option DefFact} {α : Type}
    {k : Nat → Nat → Nat → Option α} {r : α}
    (h : (match o with | some (.mulVarVar w x y) => k w x y | _ => none) = some r) {P : Prop}
    (hk : ∀ w x y, k w x y = some r → P) : P := by
  cases hd : o with
  | none => rw [hd] at h; exact none_some_elim h | some df =>
    rw [hd] at h; cases df with | mulVarVar w x y => exact hk w x y h | _ => exact none_some_elim h
private theorem tryMulLeaVV_clean {st : SymState I} {w mVar yVar : Nat} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (hgo : (match st.defs.find? mVar with
     | some (.mulVarImm w' x c64) =>
       if !Nat.beq w' w then none
       else if (findGprFor I true st.regs (.var mVar)).isSome then none
       else (mulLea2Scales? w c64).bind fun p =>
         (findGprFor I true st.regs (.var x)).bind fun rx =>
           ((findGprFor I true st.regs (.var yVar)).bind fun ry =>
             emitLea2Mul I w rx p.1 p.2 (some ry) 0 rd) <|>
           ((asAddImmDisp? st.defs w yVar).bind fun q =>
             (findGprFor I true st.regs (.var q.1)).bind fun rb =>
               emitLea2Mul I w rx p.1 p.2 (some rb) q.2 rd)
     | _ => none) = some (c, cl, z32)) : NoLab I c :=
  findDef_mulImm hgo fun _ _ _ hgo =>
    bind_some2 (ite_none_eq (ite_none_eq hgo).2).2 fun _ _ _ hgo => bind_some hgo fun _ _ hgo =>
      or_some hgo (fun h1 => bind_some h1 fun _ _ h2 => emitLea2Mul_clean hcl h2)
        (fun h1 => bind_some2 h1 fun _ _ _ h2 => bind_some h2 fun _ _ h3 =>
          emitLea2Mul_clean hcl h3)
private theorem tryMulLeaVI_clean {st : SymState I} {w mVar : Nat} {disp : Int64} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (hgo : (match st.defs.find? mVar with
     | some (.mulVarImm w' x c64) =>
       if !Nat.beq w' w then none
       else if (findGprFor I true st.regs (.var mVar)).isSome then none
       else (findGprFor I true st.regs (.var x)).bind fun rx =>
         (if Nat.beq w 32 then
           (mulLea1Scale32? (c64.setWidth 32)).bind fun sc =>
             (I.gpr.leaArith 32 (some rx) rx sc disp rd).bind fun p =>
               if Nat.beq p.1.length 1 then some (p.1, p.2, I.gpr.zeroUpper32LeaArith) else none
          else none) <|>
         ((mulLea2Scales? w c64).bind fun p => emitLea2Mul I w rx p.1 p.2 none disp rd)
     | _ => none) = some (c, cl, z32)) : NoLab I c :=
  findDef_mulImm hgo fun _ _ _ hgo =>
    bind_some (ite_none_eq (ite_none_eq hgo).2).2 fun _ _ hgo =>
      or_some hgo
        (fun h1 => bind_some (ite_else_none_eq h1).2 fun _ _ h1 =>
          bind_some2 h1 fun _ _ hl h1 => by
            rw [← some_fst_eq (ite_else_none_eq h1).2]; exact hcl.leaArith _ _ _ _ _ _ _ _ hl)
        (fun h2 => bind_some2 h2 fun _ _ _ h3 => emitLea2Mul_clean hcl h3)

private theorem tryMulLea_go {st : SymState I} {sig ts : List Ty}
    (code : OpCode sig ts) {w : Nat} (ht : ts = [Ty.bits w])
    {args : Tup (Arg VNat) sig} {rd : I.Reg} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : tryMulLea I st w (ht ▸ code) args rd = some (c, cl, z32)) : NoLab I c := by
  revert w ht args h
  induction code with
  | add _ =>
    intro w ht args h; cases ht; rcases args with ⟨a, b, ⟨⟩⟩
    cases a with
    | var _ => cases b with
      | var _ => exact or_some h (tryMulLeaVV_clean hcl) (tryMulLeaVV_clean hcl)
      | imm _ => exact tryMulLeaVI_clean hcl h
    | imm _ =>
      cases b with | var _ => exact tryMulLeaVI_clean hcl h | imm _ => exact none_some_elim h
  | sub _ =>
    intro w ht args h; cases ht; rcases args with ⟨a, b, ⟨⟩⟩
    cases a with
    | var _ =>
      cases b with | imm _ => exact tryMulLeaVI_clean hcl h | var _ => exact none_some_elim h
    | imm _ => exact none_some_elim h
  | _ => intro _ ht _ h; cases ht <;> exact none_some_elim h

private theorem tryMulLea_clean {st : SymState I} {w : Nat} {sig : List Ty}
    {code : OpCode sig [Ty.bits w]} {args : Tup (Arg VNat) sig} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : tryMulLea I st w code args rd = some (c, cl, z32)) : NoLab I c :=
  tryMulLea_go hcl code rfl h

private theorem tryMulAdd_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : tryMulAdd I st code args dsts = some (c, cl, z32)) : NoLab I c := by
  have go_clean : ∀ {fn} (hfn : I.gpr.mulAdd? = some fn) {w : Nat} {isSub : Bool}
      {mVar accVar : Nat} {rd : I.Reg},
      (match st.defs.find? mVar with
       | some (.mulVarVar w' x y) =>
         if Nat.beq w' w then
           (findGprFor I true st.regs (.var x)).bind fun rx =>
             (findGprFor I true st.regs (.var y)).bind fun ry =>
               (findGprFor I true st.regs (.var accVar)).bind fun ra =>
                 (fn w isSub rx ry ra rd).map fun p =>
                   (p.1, p.2, Nat.beq w 32 && I.gpr.zeroUpper32MulAdd)
         else none | _ => none) = some (c, cl, z32) → NoLab I c := by
    intro fn hfn w isSub mVar accVar rd hgo
    exact findDef_mulVar hgo fun _ _ _ hgo =>
      bind_some (ite_else_none_eq hgo).2 fun _ _ hgo =>
        bind_some hgo fun _ _ hgo => bind_some hgo fun _ _ hgo =>
          map2_clean hgo fun _ hm => hcl.mulAdd _ _ _ _ _ _ _ _ _ hfn hm
  revert args dsts h
  induction code with
  | add t =>
    cases t with
    | bits _ =>
      intro args dsts h; rcases dsts with ⟨d0, ⟨⟩⟩
      cases d0 with | vec _ => exact none_some_elim h | gpr _ =>
        dsimp only [tryMulAdd] at h
        refine or_some (ite_none_eq h).2 (fun hreg => ?_) (tryMulLea_clean hcl)
        cases hfn : I.gpr.mulAdd? with
        | none => rw [hfn] at hreg; exact none_some_elim hreg | some _ =>
          rw [hfn] at hreg; rcases args with ⟨a, b, ⟨⟩⟩
          cases a with | imm _ => exact none_some_elim hreg | var _ =>
            cases b with | imm _ => exact none_some_elim hreg | var _ =>
              exact or_some hreg (go_clean hfn) (go_clean hfn)
    | _ => intro _ _ h; exact none_some_elim h
  | sub t =>
    cases t with
    | bits _ =>
      intro args dsts h; rcases dsts with ⟨d0, ⟨⟩⟩
      cases d0 with | vec _ => exact none_some_elim h | gpr _ =>
        dsimp only [tryMulAdd] at h
        refine or_some (ite_none_eq h).2 (fun hreg => ?_) (tryMulLea_clean hcl)
        cases hfn : I.gpr.mulAdd? with
        | none => rw [hfn] at hreg; exact none_some_elim hreg | some _ =>
          rw [hfn] at hreg; rcases args with ⟨a, b, ⟨⟩⟩
          cases a with | imm _ => exact none_some_elim hreg | var _ =>
            cases b with | imm _ => exact none_some_elim hreg | var _ => exact go_clean hfn hreg
    | _ => intro _ _ h; exact none_some_elim h
  | _ => intro _ _ h; exact none_some_elim h

private theorem tryMoveZextOp?_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    {isZ z32 : Bool}
    (h : tryMoveZextOp? I st code args dsts = some (c, cl, isZ, z32)) : NoLab I c := by
  revert args dsts h
  induction code with
  | zext _ _ | ofBool _ =>
    intro args dsts h; rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a with | imm _ => exact none_some_elim h | var _ =>
      cases d0 with | vec _ => exact none_some_elim h | gpr _ =>
        exact map_clean (ite_else_none_eq h).2 fun _ _ => hcl.mov _ _
  | copy t =>
    cases t with
    | bool =>
      intro args dsts h; rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a with | imm _ => exact none_some_elim h | var _ =>
        cases d0 with | vec _ | flag _ => exact none_some_elim h | gpr _ =>
          exact map_clean (ite_else_none_eq h).2 fun _ _ => hcl.mov _ _
    | _ => intro _ _ h; exact none_some_elim h
  | _ => intro _ _ h; exact none_some_elim h

private theorem tryAluMemSide_clean {st : SymState I} {w : Nat}
    {code : OpCode [.bits w, .bits w] [.bits w]} {a b : Arg VNat (.bits w)} {rd : I.Reg}
    {allowLhs : Bool} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : tryAluMemSide I st allowLhs w code a b rd = some (c, cl, z32)) : NoLab I c :=
  map2_clean (ite_none_eq h).2 fun _ hs => or_some hs
    (fun h1 => by
      cases allowLhs; exact none_some_elim h1
      cases a with | imm _ => exact none_some_elim h1 | var _ =>
        refine findMemBits h1 fun _ _ hm => ?_
        obtain ⟨_, hk⟩ := tryAddr_some (ite_else_none_eq hm).2; obtain ⟨_, hk'⟩ := tryArg_some hk
        exact hcl.aluMem _ _ _ _ _ _ _ _ hk')
    (fun h2 => by
      cases b with | imm _ => exact none_some_elim h2 | var _ =>
        refine findMemBits h2 fun _ _ hm => ?_
        obtain ⟨_, hk⟩ := tryAddr_some (ite_else_none_eq hm).2; obtain ⟨_, hk'⟩ := tryArg_some hk
        exact hcl.aluMem _ _ _ _ _ _ _ _ hk')

private theorem tryFuseVecFma_clean {st : SymState I} {vh : VariantHint} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    (h : tryFuseVecFma I st vh code args dsts = some (c, cl)) : NoLab I c := by
  dsimp only [tryFuseVecFma] at h
  cases hfn : I.vec.vffmaMem? with
  | none => rw [hfn] at h; exact none_some_elim h
  | some fn =>
    rw [hfn] at h
    cases code with
    | ffma t =>
      rcases args with ⟨a, b, c0, u⟩; cases u; rcases dsts with ⟨d0, u⟩; cases u
      cases b with | imm _ => exact none_some_elim h | var xb =>
        cases d0 with
        | vec vd =>
          dsimp only at h
          cases hm : st.memDefs.find? xb with
          | none => rw [hm] at h; exact none_some_elim h
          | some p =>
            rcases p with ⟨tb, addrArg⟩; rw [hm] at h; dsimp only at h
            by_cases htb : tb = t
            · rw [dite_eq_left htb] at h
              obtain ⟨_, h1⟩ := tryArg_some h; obtain ⟨_, h2⟩ := tryArg_some h1
              obtain ⟨_, h3⟩ := tryAddr_some h2; exact hcl.vffmaMem fn t vd _ _ _ c cl hfn h3
            · rw [dite_eq_right htb] at h; exact none_some_elim h
        | _ => exact none_some_elim h
    | _ => exact none_some_elim h

private theorem tryAluMemVar_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : tryAluMemVar I st code args dsts = some (c, cl, z32)) : NoLab I c := by
  revert args dsts h
  induction code with
  | add t | sub t | mul t | and t | or t | xor t =>
    cases t with
    | bits _ =>
      intro args dsts h; rcases args with ⟨_, _, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases d0 with | vec _ => exact none_some_elim h | gpr _ => exact tryAluMemSide_clean hcl h
    | _ => intro _ _ h; exact none_some_elim h
  | _ => intro _ _ h; exact none_some_elim h

private theorem tryCarryOpZ?_clean {st : SymState I} {vh : VariantHint} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    {rl0 rl1 : RegLoc I.Reg I.VReg I.Cond} {z32? : Option I.Reg}
    (h : tryCarryOpZ? I st vh code args dsts = some (c, cl, rl0, rl1, z32?)) : NoLab I c := by
  have hgo : ∀ (n : Nat) (code' : OpCode [.bits n, .bits n, .bool] [.bits n, .bool])
      (a b : Arg VNat (.bits n)) (cin : Arg VNat .bool)
      (d0 : PDst I.Reg I.VReg I.Cond (.bits n)) (d1 : PDst I.Reg I.VReg I.Cond .bool),
      carryOpZGo I st vh n code' a b cin d0 d1 = some (c, cl, rl0, rl1, z32?) → NoLab I c := by
    intro n code' a b cin d0 d1 hg
    refine bind_some hg fun opZFn hfn hg => ?_
    obtain ⟨⟨_, _, _, ⟨⟩⟩, hk⟩ := pickPArgsCode_some hg
    refine bind_some (ite_none_eq hk).2 fun _ _ hk => bind_some hk fun _ _ hk => ?_
    exact map2_clean hk fun _ hop => hcl.opZ opZFn _ _ _ _ _ _ _ hfn hop
  revert args dsts h
  induction code with
  | addc n =>
    intro args dsts h; rcases args with ⟨a, b, cin, ⟨⟩⟩; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    exact hgo n (.addc n) a b cin d0 d1 h
  | subb n =>
    intro args dsts h; rcases args with ⟨a, b, bin, ⟨⟩⟩; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    exact hgo n (.subb n) a b bin d0 d1 h
  | _ => intro _ _ h; exact none_some_elim h

private theorem lowerOpBody_clean {h : I.Hints} {nv ip : Nat} {st st' : SymState I} {ts : List Ty}
    {op : Op VNat ts} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive}
    (hl : lowerOpBody I h nv ip st op dsts = some (c, st')) : NoLab I c := by
  dsimp only [lowerOpBody] at hl
  cases hel : elideRegOp? I st (decide (h.variant.getD ip .default = .noFlags))
      op.code op.args dsts with
  | some p => rcases p with ⟨_, _, _⟩; rw [hel] at hl; rw [← some_fst_eq hl]; exact NoLab.nil
  | none =>
    rw [hel] at hl
    cases hcz : tryCarryOpZ? I st (h.variant.getD ip .default) op.code op.args dsts with
    | some p =>
      rcases p with ⟨_, _, _, _, _⟩; rw [hcz] at hl
      rw [← some_fst_eq hl]; exact tryCarryOpZ?_clean hcl hcz
    | none =>
      rw [hcz] at hl
      refine map9_clean hl fun _ hp => ?_
      refine or_some hp (fun h1 => map7_clean h1 fun _ hr =>
        or_some hr (tryReuseFlagCmp_clean hcl) (tryReuseFlagCmp_clean hcl)) fun hp => ?_
      refine or_some hp (fun h1 => map7_clean h1 fun _ hr => tryFuseCmp_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map4_clean h1 fun _ hr => tryLoadSext_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map6_clean h1 fun _ hr => tryLoadTrunc_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map4_clean h1 fun _ hr => tryLeaArith_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map3_clean h1 fun _ hr => tryMoviZero_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map3_clean h1 fun _ hr => trySelectNeg_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map4_clean h1 fun _ hr =>
        trySelectBitMask_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map2_clean h1 fun _ hr => tryAddCarry_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map3_clean h1 fun _ hr => tryMulAdd_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map4_clean h1 fun _ hr =>
        tryMoveZextOp?_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map3_clean h1 fun _ hr => tryAluMemVar_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map2_clean h1 fun _ hr =>
        tryFuseVecFma_clean hcl hr) fun hp => ?_
      refine or_some hp
        (fun h1 => by
          obtain ⟨pas, hk⟩ := pickPArgsCode_some h1
          cases hvec : ((tupDstVecs dsts).isEmpty && (tupArgVecs pas).isEmpty) with
          | false => rw [hvec] at hk; exact map2_clean hk fun _ hop => hcl.vop _ _ _ _ _ _ hop
          | true =>
            rw [hvec] at hk
            exact or_some hk
              (fun hg => map4_clean hg fun _ hop => lowerOpAddrScr_clean hcl hop)
              (fun hv => map2_clean hv fun _ hop => hcl.vop _ _ _ _ _ _ hop)) fun hp => ?_
      refine or_some hp (fun h1 => map2_clean h1 fun _ hr =>
        tryRematDirect_clean hcl hr) fun hp => ?_
      refine or_some hp (fun h1 => map2_clean h1 fun _ hr =>
        tryRematCmpEqImm_clean hcl hr) fun hp => ?_
      exact or_some hp
        (fun h1 => map2_clean h1 fun _ hr => tryRematAdd64SameDst_clean hcl hr)
        (fun h1 => map6_clean h1 fun _ hr => trySlotOp_clean hcl hr)

theorem lowerOp_clean {h : I.Hints} {nv ip : Nat} {st st' : SymState I} {ts : List Ty}
    {op : Op VNat ts} {deferFuse mulHiOk : Bool} {c : List I.Directive}
    (hl : lowerOp I h nv ip st op deferFuse mulHiOk = some (c, st')) : NoLab I c := by
  dsimp only [lowerOp] at hl; cases deferFuse
  · cases hel : h.elide.getD ip false with
    | false =>
      rw [hel] at hl
      refine or_some hl
        (fun hmul => map3_clean (ite_else_none_eq hmul).2 fun _ hm => tryMulHi_clean hcl hm)
        fun hl => ?_
      refine or_same_bind hl fun _ hb => or_some hb (lowerOpBody_clean hcl) fun hrem => ?_
      refine bind_some4 hrem fun _ _ _ _ _ hrem => ?_
      obtain ⟨_, -, hrem⟩ := List.exists_of_findSome?_eq_some hrem
      exact bind_some hrem fun _ hrm hrem => map_clean2 hrem fun _ _ hbd =>
        (rematAddImm64_clean hcl hrm).append (lowerOpBody_clean hcl hbd)
    | true =>
      rw [hel] at hl
      refine or_some hl (fun hc => ?_) (fun hv => ?_)
      · cases hd : recordDefC I.gpr.addrCse st.defs op.code op.args with
        | none => rw [hd] at hc; exact none_some_elim hc
        | some _ => rw [hd] at hc; rw [← some_fst_eq hc]; exact NoLab.nil
      · cases hd : recordDefVec I op.code op.args with
        | none => rw [hd] at hv; exact none_some_elim hv
        | some p => rcases p with ⟨_, _⟩; rw [hd] at hv; rw [← some_fst_eq hv]; exact NoLab.nil
  · exact or_some hl (fun h1 => map_clean h1 fun _ _ => NoLab.nil)
      (fun h2 => map_clean h2 fun _ _ => NoLab.nil)

theorem lowerLoad_clean {h : I.Hints} {nv ip : Nat} {st st' : SymState I} {t : Ty}
    {a : Arg VNat i64} {fz : Bool} {c : List I.Directive}
    (hl : lowerLoad I h nv ip st t a fz = some (c, st')) : NoLab I c := by
  dsimp only [lowerLoad] at hl; cases hel : (h.elide.getD ip false || fz) with
  | false =>
    rw [hel] at hl; cases hd : h.dest.find? nv with
    | none => rw [hd] at hl; exact none_some_elim hl | some loc =>
      rw [hd] at hl; cases loc with
      | gpr _ => exact map4_clean (ite_none_eq hl).2 fun _ hls => lowerLoadAddrScr_clean hcl hls
      | vec _ =>
        refine bind_some hl fun _ _ hl => map2_clean (ite_none_eq hl).2 fun _ hta => ?_
        obtain ⟨_, hk⟩ := tryAddr_some hta; exact hcl.vload _ _ _ _ _ hk
      | _ => exact none_some_elim hl
  | true =>
    rw [hel] at hl
    by_cases hg : isGprTy I t = true
    · rw [ite_eq_left hg] at hl; rw [← some_fst_eq hl]; exact NoLab.nil
    · rw [ite_eq_right hg] at hl; rw [← some_fst_eq (ite_else_none_eq hl).2]; exact NoLab.nil

private theorem tryRmwHalf_clean {st : SymState I} {vh : VariantHint} {n x : Nat}
    {op : RmwOp} {other : Arg VNat (.bits n)} {a : Arg VNat i64} {c : List I.Directive}
    {clob : FlagMask} (h : tryRmwHalf I st vh n op x other a = some (c, clob)) : NoLab I c :=
  findMemBits h fun _ _ hm => by
    obtain ⟨_, hk1⟩ := tryAddr_some (ite_else_none_eq hm).2
    obtain ⟨_, hk2⟩ := tryAddr_some hk1
    obtain ⟨_, hk3⟩ := tryArg_some (ite_else_none_eq hk2).2
    exact hcl.rmwMem _ _ _ _ _ _ hk3

private theorem tryRmwStore_clean {st : SymState I} {vh : VariantHint} {t : Ty}
    {v : Arg VNat t} {a : Arg VNat i64} {c : List I.Directive} {clob : FlagMask}
    (h : tryRmwStore I st vh t v a = some (c, clob)) : NoLab I c := by
  cases t with
  | bits n =>
    cases v with | imm _ => exact none_some_elim h | var y =>
      dsimp only [tryRmwStore] at h; replace h := (ite_none_eq h).2
      cases hd : st.defs.find? y with
      | none => rw [hd] at h; exact none_some_elim h | some df0 =>
        rw [hd] at h
        have hfb : ∀ {df},
            ((rmwFact n df).bind fun p => tryRmwHalf I st vh n p.1 p.2.1 p.2.2 a <|>
              if p.1.isComm then match p.2.2 with
                | .var z => tryRmwHalf I st vh n p.1 z (.var p.2.1) a | .imm _ => none
              else none) = some (c, clob) → NoLab I c :=
          fun hh => bind_some3 hh fun _ _ rhs _ hk =>
            or_some hk (tryRmwHalf_clean hcl) fun hk2 => by
              replace hk2 := (ite_else_none_eq hk2).2
              cases rhs with
              | imm _ => exact none_some_elim hk2 | var _ => exact tryRmwHalf_clean hcl hk2
        cases df0 with
        | truncVar wWide _ b =>
          replace h := (ite_none_eq h).2
          cases hda : st.defs.find? b with
          | none => rw [hda] at h; exact none_some_elim h | some _ =>
            rw [hda] at h; refine bind_some3 h fun op _ rhs _ hk => ?_
            have tryZ_clean : ∀ {z : Nat} {other : Arg VNat (.bits wWide)},
                (match st.defs.find? z with
                 | some (.zextVar m w' u) =>
                   if Nat.beq m n && Nat.beq w' wWide then
                     tryRmwHalf I st vh n op u (truncArgBits n other) a
                   else none | _ => none) = some (c, clob) → NoLab I c := by
              intro z _ hz; cases hdz : st.defs.find? z with
              | none => rw [hdz] at hz; exact none_some_elim hz | some dfz =>
                rw [hdz] at hz; cases dfz with
                | zextVar _ _ _ => exact tryRmwHalf_clean hcl (ite_else_none_eq hz).2
                | _ => exact none_some_elim hz
            refine or_some hk tryZ_clean fun hk2 => ?_; replace hk2 := (ite_else_none_eq hk2).2
            cases rhs with | imm _ => exact none_some_elim hk2 | var _ => exact tryZ_clean hk2
        | _ => exact hfb h
  | _ => exact none_some_elim h

theorem lowerStore_clean {st st' : SymState I} {vh : VariantHint} {t : Ty} {v : Arg VNat t}
    {a : Arg VNat i64} {c : List I.Directive} (hl : lowerStore I st vh t v a = some (c, st')) :
    NoLab I c := by
  cases t with
  | pair _ _ | float _ =>
    refine map2_clean hl fun _ hta => ?_
    obtain ⟨pa, hk⟩ := tryArg_some hta
    cases pa with
    | vec _ => obtain ⟨_, hk'⟩ := tryAddr_some hk; exact hcl.vstore _ _ _ _ _ hk'
    | _ => exact none_some_elim hk
  | bool | bits _ =>
    refine map4_clean (ite_none_eq hl).2 fun _ hta => or_some hta
      (fun h1 => (tryArgPref_some h1).elim fun _ hk => lowerStoreAddrScr_clean hcl hk)
      (fun h2 => map2_clean h2 fun _ hr => tryRmwStore_clean hcl hr)

theorem fnPrologue_clean (h : I.Hints) (E : Ext) (tables : List CallTable := []) :
    NoLab I (fnPrologue I h E tables) := by
  dsimp only [fnPrologue]; cases isZeroLeaf I h E tables; exact hcl.prologue _; exact NoLab.nil
theorem fnEpilogue_clean (h : I.Hints) (E : Ext) (tables : List CallTable := []) :
    NoLab I (fnEpilogue I h E tables) := by
  dsimp only [fnEpilogue]; cases isZeroLeaf I h E tables; exact hcl.epilogue _; exact NoLab.nil
theorem fnPrologueSave_clean (h : I.Hints) (E : Ext) (tables : List CallTable := []) :
    NoLab I (fnPrologueSave I h E tables) := by
  dsimp only [fnPrologueSave]; cases isZeroLeaf I h E tables
  · cases hp : I.frame.enterFn? with
    | none => exact (hcl.prologue _).append (saveCs_clean hcl _ _)
    | some pro => cases I.frame.leaveFn? with
      | none => exact (hcl.prologue _).append (saveCs_clean hcl _ _)
      | some _ => exact hcl.enterFn pro h.frameLocalSlots h.saved hp
  · exact NoLab.nil
theorem fnRestoreEpilogue_clean (h : I.Hints) (E : Ext) (tables : List CallTable := []) :
    NoLab I (fnRestoreEpilogue I h E tables) := by
  dsimp only [fnRestoreEpilogue]; cases isZeroLeaf I h E tables
  · cases I.frame.enterFn? with
    | none => exact (restoreCs_clean hcl _ _).append (hcl.epilogue _)
    | some _ => cases he : I.frame.leaveFn? with
      | none => exact (restoreCs_clean hcl _ _).append (hcl.epilogue _)
      | some epi => exact hcl.leaveFn epi h.frameLocalSlots h.saved he
  · exact NoLab.nil

private theorem preCallVzero_clean (doVz : Bool) : NoLab I (I.frame.preCallVzero doVz) := by
  unfold FrameIsa.preCallVzero
  cases doVz with
  | false => exact NoLab.nil
  | true =>
    cases hvz : I.frame.preCallVzero? with
    | none => exact NoLab.nil
    | some vz => exact hcl.preCallVzero vz hvz

private theorem epilogueVzero_clean (doVz : Bool) : NoLab I (I.frame.epilogueVzero doVz) := by
  unfold FrameIsa.epilogueVzero
  cases doVz with
  | false => exact NoLab.nil
  | true =>
    cases hvz : I.frame.epilogueVzero? with
    | none => exact NoLab.nil
    | some vz => exact hcl.epilogueVzero vz hvz

omit hcl in
theorem lowerTail_spec {h : I.Hints} {E : Ext} {tables : List CallTable} {usesYmm : Bool}
    {st : SymState I} {mc tail : List I.Directive}
    {ts : List Ty} {args : Tup (Arg VNat) ts} {locs : Tup (AbiReg I.Reg I.VReg) ts}
    {nv nl ip : Nat} {c : List I.Directive} {nv' nl' ip' : Nat}
    (hl : lowerTail I h E st mc tail args locs nv nl ip tables usesYmm = .ok (c, nv', nl', ip')) :
    nv' = nv ∧ nl' = nl ∧ (LabelClean I → NoLab I mc → NoLab I tail → NoLab I c) := by
  dsimp only [lowerTail] at hl
  cases hat : abiTargets I args locs with
  | none => rw [hat] at hl; exact err_ok_elim hl | some tgts =>
    rw [hat] at hl; dsimp only at hl
    cases hsh : shuffle I h.nslots h.saved st tgts (h.deadFlags.getD ip false) with
    | none => rw [hsh] at hl; exact err_ok_elim hl | some p =>
      rcases p with ⟨sc, st'⟩; rw [hsh] at hl; rcases ok_quad_eq hl with ⟨rfl, rfl, rfl, -⟩
      exact ⟨rfl, rfl, fun hcl hm ht => ((((hm.append (shuffle_clean hcl hsh)).append
        (canonAbiCode_clean hcl _ _)).append (epilogueVzero_clean hcl _)).append
        (fnRestoreEpilogue_clean hcl h E tables)).append ht⟩

end Labels

section Labels2
variable {I : Isa}

/-! ### Structural label bounds for `lowerExpr`/`lowerBlocks` -/

theorem prepend_ok {pre : List I.Directive} {r : Res I} {c : List I.Directive} {nv nl ip : Nat}
    (h : prepend pre r = .ok (c, nv, nl, ip)) : ∃ c0, r = .ok (c0, nv, nl, ip) ∧ c = pre ++ c0 := by
  cases r with | error _ => exact err_ok_elim h | ok q =>
    rcases q with ⟨c0, _, _, _⟩; rcases ok_quad_eq h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨c0, rfl, rfl⟩

theorem ite_cases {α : Type} {p : Prop} [Decidable p] {a b r : α} (h : (if p then a else b) = r) :
    a = r ∨ b = r := by
  dsimp only [ite] at h
  cases ‹Decidable p› with | isTrue _ => exact Or.inl h | isFalse _ => exact Or.inr h

theorem finishJnz_ok {rs : List Ty} {fn : Sym} {nl : Nat} {tgt : Option Nat}
    {b : Expr VNat LNat rs} {br c₁ c₂ : List I.Directive} {nv₂ nl₂ ip₂ : Nat}
    {c : List I.Directive} {nv' nl' ip' : Nat}
    (h : finishJnzBranch I fn nl tgt b br c₁ c₂ nv₂ nl₂ ip₂ = .ok (c, nv', nl', ip')) :
    nv' = nv₂ ∧ nl' = nl₂ ∧
      (c = br ++ c₁ ∨ c = br ++ c₁ ++ [I.frame.label (lname fn nl)] ++ c₂) := by
  cases tgt with
  | none => rcases ok_quad_eq h with ⟨rfl, rfl, rfl, -⟩; exact ⟨rfl, rfl, Or.inr rfl⟩
  | some _ => cases b with
    | jump _ _ =>
      rcases ok_quad_eq (ite_ok_err h) with ⟨rfl, rfl, rfl, -⟩; exact ⟨rfl, rfl, Or.inl rfl⟩
    | _ => exact err_ok_elim h

/-- `jnz` code: `br ++ c₁ ++ [label nl] ++ c₂` with `c₁`, `c₂` in disjoint ranges above `nl`. -/
theorem LabOk.jnz (hcl : LabelClean I) {fn : Sym} {nl a b d : Nat} {br c₁ c₂ : List I.Directive}
    (hbr : NoLab I br) (hab : nl < a ∧ a ≤ b ∧ b ≤ d) (h₁ : LabOk I (lrange fn (nl + 1) b) c₁)
    (h₂ : LabOk I (lrange fn b d) c₂) {c : List I.Directive}
    (hc : c = br ++ c₁ ∨ c = br ++ c₁ ++ [I.frame.label (lname fn nl)] ++ c₂ ∨
      c = br ++ c₂ ∨ c = br ++ c₂ ++ [I.frame.label (lname fn nl)] ++ c₁) :
    LabOk I (lrange fn nl d) c := by
  have hnl1 : nl + 1 ≤ a := hab.1; have h1b : nl + 1 ≤ b := Nat.le_trans hnl1 hab.2.1
  have h1d : nl + 1 ≤ d := Nat.le_trans h1b hab.2.2; have hle1 : nl ≤ nl + 1 := Nat.le_succ nl
  have hl : LabOk I (lrange fn nl (nl + 1)) [I.frame.label (lname fn nl)] :=
    (LabOk.single hcl _).mono fun l hl => ⟨nl, Nat.le_refl _, Nat.lt_succ_self _, hl⟩
  have three : ∀ {x y : List I.Directive} {S T : Sym → Prop}, LabOk I S x → LabOk I T y →
      (∀ l, S l → lrange fn (nl + 1) d l) → (∀ l, T l → lrange fn (nl + 1) d l) →
      (∀ l, S l → T l → False) →
      LabOk I (lrange fn nl d) (br ++ x ++ [I.frame.label (lname fn nl)] ++ y) := by
    intro x y S T hx hy hS hT hST
    refine (((hx.pre hbr).append (S := fun l => S l ∨ lrange fn nl (nl + 1) l) hl
      (fun l h1 h2 => lrange_disj (hS l h1) h2 (Or.inr (Nat.le_refl _))) (fun _ h => h)).append hy
      (fun l h1 h2 => ?_) (fun l h => ?_))
    · exact h1.elim (fun h1 => hST l h1 h2)
        (fun h1 => lrange_disj h1 (hT l h2) (Or.inl (Nat.le_refl _)))
    · rcases h with (h | h) | h
      · exact lrange_mono (hS l h) hle1 (Nat.le_refl _)
      · exact lrange_mono h (Nat.le_refl _) h1d
      · exact lrange_mono (hT l h) hle1 (Nat.le_refl _)
  rcases hc with rfl | rfl | rfl | rfl
  · exact (h₁.pre hbr).mono fun _ h => lrange_mono h hle1 hab.2.2
  · exact three h₁ h₂ (fun _ h => lrange_mono h (Nat.le_refl _) hab.2.2)
      (fun _ h => lrange_mono h h1b (Nat.le_refl _))
      (fun _ x1 x2 => lrange_disj x1 x2 (Or.inl (Nat.le_refl _)))
  · exact (h₂.pre hbr).mono fun _ h => lrange_mono h (Nat.le_trans hle1 h1b) (Nat.le_refl _)
  · exact three h₂ h₁ (fun _ h => lrange_mono h h1b (Nat.le_refl _))
      (fun _ h => lrange_mono h (Nat.le_refl _) hab.2.2)
      (fun _ x1 x2 => lrange_disj x1 x2 (Or.inr (Nat.le_refl _)))

private theorem fuseJnzChoice_clean {I : Isa} {h : I.Hints} {fn : Sym} {nl ipT ipE : Nat}
    {rs : List Ty} {st1 : SymState I} {t e : Expr VNat LNat rs} {ft : Option Nat}
    {emit : Bool → Sym → Option (List I.Directive × FlagMask)} {fwd : Trie Nat}
    (hem : ∀ inv l c cl, emit inv l = some (c, cl) → NoLab I c)
    {inv : Bool} {tgt : Option Nat} {br : List I.Directive} {stBr : SymState I}
    (hf : fuseJnzChoice I h fn nl ipT ipE st1 t e ft emit fwd = some (inv, tgt, br, stBr)) :
    NoLab I br := by
  have hArm : ∀ {inv0 ip0} {arm0 : Expr VNat LNat rs} {j b s},
      threadFusedArm I h fn ip0 st1 (emit inv0) arm0 fwd = some (j, b, s) → NoLab I b := by
    intro inv0 ip0 arm0 j b s ha; cases arm0 with
    | jump _ _ =>
      refine bind_some2 ha fun b' _ h1 h2 => ?_
      have heq := Option.some.inj (ite_else_none_eq h2).2
      have hb : b' = b := congrArg (fun x => x.2.1) heq; subst hb; exact hem _ _ _ _ h1
    | _ => exact none_some_elim ha
  dsimp only [fuseJnzChoice] at hf
  cases heNl : emit (h.invertJnz.getD (ipE - 1) false) (lname fn nl) with
  | none => rw [heNl] at hf; exact none_some_elim hf | some pNl =>
    rcases pNl with ⟨brNl, clNl⟩; rw [heNl] at hf
    have hm := congrArg (fun x => x.2.2.1) (Option.some.inj hf); dsimp only at hm
    cases hfwd : threadFusedArm I h fn ipT st1 (emit false) t fwd <;>
      cases hinv : threadFusedArm I h fn ipE st1 (emit true) e fwd <;>
      rw [hfwd, hinv] at hm
    · dsimp only at hm; rw [← hm]; exact hem _ _ _ _ heNl
    · rcases ‹_ × _ × _› with ⟨_, _, _⟩; dsimp only at hm; rw [← hm]; exact hArm hinv
    · rcases ‹_ × _ × _› with ⟨_, _, _⟩; dsimp only at hm; rw [← hm]; exact hArm hfwd
    · rename_i pf pi; rcases pf with ⟨jt, _, _⟩; rcases pi with ⟨_, _, _⟩
      dsimp only at hm
      cases hft : (ft == some (tgtLab fwd jt)) <;> rw [hft] at hm <;>
        dsimp only [ite] at hm <;> rw [← hm]
      · exact hArm hfwd
      · exact hArm hinv

private theorem jnzSetup_clean (hcl : LabelClean I) {h : I.Hints} {fn : Sym} {nl ipT ipE : Nat}
    {rs : List Ty} {st1 : SymState I} {t e : Expr VNat LNat rs} {ft : Option Nat} {cond : JnzCond I}
    {fwd : Trie Nat} {inv : Bool} {tgt : Option Nat} {br : List I.Directive} {stBr : SymState I}
    (hj : jnzSetup I h fn nl ipT ipE st1 t e ft cond fwd = some (inv, tgt, br, stBr)) :
    NoLab I br := by
  cases cond with
  | flag _ => rw [← some_3rd_eq hj]; exact hcl.jcc _ _
  | gpr r =>
    dsimp only [jnzSetup] at hj
    cases hfn : I.gpr.jnzGprInv? with
    | none => rw [hfn] at hj; rw [← some_3rd_eq hj]; exact hcl.jnzGpr _ _ | some _ =>
      rw [hfn] at hj; exact fuseJnzChoice_clean (fun _ _ _ _ he => by
        rw [← some_fst_eq he]; exact hcl.jnzGprInv _ _ _ _ hfn) hj
  | slot _ =>
    refine bind_some2 hj fun _ _ hjbr hc => ?_
    rw [← some_3rd_eq (ite_else_none_eq hc).2]; exact hcl.jnzMem _ _ _ _ _ hjbr
  | cmpZero _ _ _ =>
    dsimp only [jnzSetup] at hj
    exact fuseJnzChoice_clean (fun _ _ _ _ he => hcl.cmpZeroJcc _ _ _ _ _ _ he) hj
  | cmpZeroMem _ _ _ _ _ =>
    dsimp only [jnzSetup] at hj
    refine or_some hj
      (fuseJnzChoice_clean fun _ _ _ _ he =>
        bind_some he fun _ hf he' => hcl.cmpZeroMemJcc _ _ _ _ _ _ _ hf he') fun hj2 => ?_
    cases hcm : I.gpr.cmpMem _ _ _ _ _ with
    | none => rw [hcm] at hj2; exact none_some_elim hj2 | some p =>
      rcases p with ⟨_, _⟩; rw [hcm] at hj2; rw [← some_3rd_eq hj2]
      exact (hcl.cmpMem _ _ _ _ _ _ _ hcm).append (hcl.jcc _ _)
  | cmpZeroMemZext _ _ _ _ _ _ _ _ =>
    dsimp only [jnzSetup] at hj
    refine or_some hj
      (fuseJnzChoice_clean fun _ _ _ _ he =>
        bind_some he fun _ hf he' => hcl.cmpZeroMemZextIdxJcc _ _ _ _ _ _ _ _ _ _ hf he')
      fun hj2 => ?_
    cases hcm : I.gpr.cmpMemZextIdx _ _ _ _ _ _ _ _ with
    | none => rw [hcm] at hj2; exact none_some_elim hj2 | some p =>
      rcases p with ⟨_, _⟩; rw [hcm] at hj2; rw [← some_3rd_eq hj2]
      exact (hcl.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ hcm).append (hcl.jcc _ _)
  | cmpZeroFlag _ _ _ _ _ =>
    dsimp only [jnzSetup] at hj
    cases hop : I.gpr.op _ _ _ _ with
    | none => rw [hop] at hj; exact none_some_elim hj | some p =>
      rcases p with ⟨_, _⟩; rw [hop] at hj; rw [← some_3rd_eq hj]
      exact (hcl.op _ _ _ _ _ _ hop).append (hcl.jcc _ _)
  | testImm _ _ _ _ =>
    dsimp only [jnzSetup] at hj
    exact fuseJnzChoice_clean (fun _ _ _ _ he => hcl.testJcc _ _ _ _ _ _ _ he) hj

private theorem ccmpStartCond_clean (hcl : LabelClean I) {cond : JnzCond I}
    {cc0 : I.Cond} {c0 : List I.Directive} {cl0 : FlagMask} {reqNonCb : Bool}
    (h : ccmpStartCond? I cond = some (cc0, c0, cl0, reqNonCb)) : NoLab I c0 := by
  cases cond with
  | flag _ => rw [← some_2nd_eq h]; exact NoLab.nil
  | cmpZero _ _ _ | cmpZeroFlag _ _ _ _ _ =>
    refine bind_some h fun _ _ h => ?_
    cases hop : I.gpr.op _ _ _ _ with
    | none => rw [hop] at h; exact none_some_elim h | some p =>
      rcases p with ⟨_, _⟩; rw [hop] at h; rw [← some_2nd_eq h]; exact hcl.op _ _ _ _ _ _ hop
  | _ => exact none_some_elim h

private theorem ccmpStepArm_clean (hcl : LabelClean I) {rs : List Ty} {h : I.Hints}
    {ipJump : Nat} {st st1 : SymState I} {targetJ : Nat} {brCond dstCond : I.Cond}
    {coStep : CmpOp} {w : Nat} {a b : Arg VNat (.bits w)} {jumpArm : Expr VNat LNat rs}
    {c : List I.Directive} {isNonCb : Bool}
    (hs : ccmpStepArm? I h ipJump st targetJ brCond coStep a b jumpArm =
      some (c, st1, dstCond, isNonCb)) : NoLab I c := by
  refine bind_some4 (ite_none_eq hs).2 fun _ c0 cl0 _ hp hs => ?_; dsimp only at hs
  cases hzm : zeroMoveJump? I h ipJump (ccmpKillState I st cl0) jumpArm with
  | none => rw [hzm] at hs; exact none_some_elim hs | some _ =>
    rw [hzm] at hs; rw [← some_fst_eq (ite_else_none_eq hs).2]
    refine bind_some hp fun ccmpFn hccmp hp => ?_
    cases hbw : (Nat.beq w 32 || Nat.beq w 64) with
    | false =>
      rw [hbw] at hp; dsimp only at hp
      refine bind_some (ite_else_none_eq hp).2 fun _ _ hp => bind_some hp fun _ _ hp => ?_
      cases hc : ccmpFn brCond true coStep 32 _ _ with
      | none => rw [hc] at hp; exact none_some_elim hp | some p =>
        rcases p with ⟨_, _, _⟩; rw [hc] at hp; rw [← some_2nd_eq hp]
        exact hcl.ccmp _ _ _ _ _ _ _ _ _ _ hccmp hc
    | true =>
      rw [hbw] at hp; dsimp only at hp
      obtain ⟨_, hp⟩ := tryArg_some hp; obtain ⟨_, hp⟩ := tryArg_some hp
      cases hc : ccmpFn brCond true coStep w _ _ with
      | none => rw [hc] at hp; exact none_some_elim hp | some p =>
        rcases p with ⟨_, _, _⟩; rw [hc] at hp; rw [← some_2nd_eq hp]
        exact hcl.ccmp _ _ _ _ _ _ _ _ _ _ hccmp hc

private theorem ccmpPickArms_clean (hcl : LabelClean I) {rs : List Ty} {h : I.Hints}
    {nv nl ipJnz : Nat} {st st1 : SymState I} {targetJ : Nat} {brCond dstCond : I.Cond}
    {co : CmpOp} {w : Nat} {a b : Arg VNat (.bits w)} {t e : Expr VNat LNat rs}
    {c : List I.Directive} {isNonCb wantTrue : Bool} {ipRest ipEx1 : Nat}
    (hs : ccmpPickArms? I h nv nl ipJnz st targetJ brCond co a b t e =
      some (c, st1, dstCond, isNonCb, wantTrue, ipRest, ipEx1)) : NoLab I c :=
  or_some hs
    (fun h1 => map4_clean h1 fun _ ha => ccmpStepArm_clean hcl ha)
    (fun h2 => map4_clean h2 fun _ ha => ccmpStepArm_clean hcl ha)

private theorem ccmpStart_clean (hcl : LabelClean I) {rs : List Ty} {h : I.Hints}
    {nv nl ip : Nat} {st1 st0 : SymState I} {cond : JnzCond I} {t e : Expr VNat LNat rs}
    {c0 : List I.Directive} {br0 : I.Cond} {targetJ : Nat} {wantTrue : Bool}
    {ipRest ipEx0 : Nat}
    (hs : ccmpStart? I h nv nl ip st1 cond t e =
      some (c0, st0, br0, targetJ, wantTrue, ipRest, ipEx0)) : NoLab I c0 := by
  refine bind_some4 (ite_none_eq hs).2 fun cc0 c0' cl0 reqNonCb hsc hs => ?_
  have hdir : ∀ (wt : Bool) (jArm rArm : Expr VNat LNat rs) (ipJ ipR ipE0 : Nat),
      (if !preEmpty h ipJ then none
       else match zeroMoveJump? I h ipJ (ccmpKillState I st1 cl0) jArm with
         | some tj =>
           if !ccmpTargetNoFlag I h tj then none
           else
             let b0 := if wt then cc0 else I.gpr.negCond cc0
             if ccmpCanStep? I h nv (nl + 1) ipR (ccmpKillState I st1 cl0) tj b0 reqNonCb rArm then
               some (c0', ccmpKillState I st1 cl0, b0, tj, wt, ipR, ipE0)
             else none
         | none => none) = some (c0, st0, br0, targetJ, wantTrue, ipRest, ipEx0) → NoLab I c0 := by
    intro _ jArm _ ipJ _ _ hd
    replace hd := (ite_none_eq hd).2
    cases hzm : zeroMoveJump? I h ipJ (ccmpKillState I st1 cl0) jArm with
    | none => rw [hzm] at hd; exact none_some_elim hd
    | some _ =>
      rw [hzm] at hd
      rw [← some_fst_eq (ite_else_none_eq (ite_none_eq hd).2).2]
      exact ccmpStartCond_clean hcl hsc
  exact or_some hs (hdir true t e _ _ _) (hdir false e t _ _ _)

private theorem ccmpArm_wrap {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {spCur : Nat} {fn : Sym} {rs : List Ty}
    {nv nl ipRest ipEx' : Nat} {st1 : SymState I} {br1 : I.Cond} {targetJ : Nat}
    {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool}
    {arm : Expr VNat LNat rs} {code c0 : List I.Directive} {nv' nl' ip' : Nat}
    (hcode : LabelClean I → NoLab I code)
    (hr : (if ccmpCanStep? I h nv (nl + 1) ipRest st1 targetJ br1 false arm then
        lowerCcmpChain I h E fn arm nv (nl + 1) ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
          tables usesYmm spCur
      else match ccmpTailJcc? I h fn nv (nl + 1) ipRest ipEx' st1 br1 targetJ ft fwd arm with
        | some res => .ok res
        | none => finishCcmpTail I fn br1 targetJ fwd ipEx'
            (lowerExpr I h E fn arm nv (nl + 1) ipRest st1 ft fwd fwdTgts tables usesYmm spCur)) =
      .ok (c0, nv', nl', ip'))
    (ihChain : ∀ c1 nv1 nl1 ip1,
      lowerCcmpChain I h E fn arm nv (nl + 1) ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
        tables usesYmm spCur =
        .ok (c1, nv1, nl1, ip1) →
      nv ≤ nv1 ∧ nl + 1 ≤ nl1 ∧ (LabelClean I → LabOk I (lrange fn (nl + 1) nl1) c1))
    (ihExpr : ∀ c1 nv1 nl1 ip1,
      lowerExpr I h E fn arm nv (nl + 1) ipRest st1 ft fwd fwdTgts tables usesYmm spCur =
        .ok (c1, nv1, nl1, ip1) →
      nv ≤ nv1 ∧ nl + 1 ≤ nl1 ∧ (LabelClean I → LabOk I (lrange fn (nl + 1) nl1) c1)) :
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') (code ++ c0)) := by
  have hle1 : nl ≤ nl + 1 := Nat.le_succ nl
  cases hcs : ccmpCanStep? I h nv (nl + 1) ipRest st1 targetJ br1 false arm with
  | false =>
    rw [hcs] at hr
    cases htj : ccmpTailJcc? I h fn nv (nl + 1) ipRest ipEx' st1 br1 targetJ ft fwd arm with
    | some res =>
      rw [htj] at hr; dsimp only [ccmpTailJcc?] at htj; replace htj := (ite_else_none_eq htj).2
      cases hzm : zeroMoveJump? I h ipRest st1 arm with
      | none => rw [hzm] at htj; exact none_some_elim htj | some _ =>
        rw [hzm] at htj; rw [← Option.some.inj htj] at hr
        rcases ok_quad_eq hr with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨Nat.le_refl _, hle1, fun hcl => LabOk.clean ((hcode hcl).append (hcl.jcc _ _))⟩
    | none =>
      rw [htj] at hr
      cases hre :
          lowerExpr I h E fn arm nv (nl + 1) ipRest st1 ft fwd fwdTgts tables usesYmm spCur with
      | error _ => rw [hre] at hr; exact err_ok_elim hr | ok pR =>
        rcases pR with ⟨cR, nvR, nlR, ipR⟩; rw [hre] at hr
        rcases ok_quad_eq hr with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨h1, h2, h3⟩ := ihExpr cR nvR nlR ipR hre
        exact ⟨h1, Nat.le_trans hle1 h2, fun hcl =>
          (((h3 hcl).pre (hcl.jcc _ _)).mono fun _ hl => lrange_mono hl hle1 (Nat.le_refl _)).pre
            (hcode hcl)⟩
  | true =>
    rw [hcs] at hr; obtain ⟨h1, h2, h3⟩ := ihChain c0 nv' nl' ip' hr
    exact ⟨h1, Nat.le_trans hle1 h2, fun hcl =>
      ((h3 hcl).mono fun _ hl => lrange_mono hl hle1 (Nat.le_refl _)).pre (hcode hcl)⟩

private theorem lowerExpr_let_eq {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {spCur : Nat} {fn : Sym} {rs ts : List Ty}
    (op : Op VNat ts) (k : Tup VNat ts → Expr VNat LNat rs) (nv nl ip : Nat)
    (st : SymState I) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool) :
    lowerExpr I h E fn (.let_ op k) nv nl ip st ft fwd fwdTgts tables usesYmm spCur =
      (match stepPre I h ip st with
       | none => .error "let: pre"
       | some (mc, st1) =>
         let k' := k (Tup.levels ts nv)
         let df := deferJnzNext I h fn nv nl ip st1 op k' || deferLeaNext I h nv ip st1 op k' ||
           deferExtraNext I h fn nv nl ip st1 op k'
         match lowerOp I h nv ip st1 op df (h.mulHiIps.getD ip false) with
         | none => .error "let: op"
         | some (c1, st2) => prepend (mc ++ c1)
             (lowerExpr I h E fn k' (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts
               tables usesYmm spCur)) := by
  delta lowerExpr lowerExpr._f; rfl

theorem lowerRoAddr_clean (hcl : LabelClean I) {h : I.Hints} {nv : Nat}
    {st st' : SymState I} {sym : Sym} {c : List I.Directive}
    (hl : lowerRoAddr I h nv st sym = some (c, st')) : NoLab I c := by
  delta lowerRoAddr at hl
  cases hro : I.frame.roAddr? with
  | none => rw [hro] at hl; exact none_some_elim hl
  | some emit =>
    rw [hro] at hl; dsimp only at hl
    cases hd : h.dest.find? nv with
    | none => rw [hd] at hl; exact none_some_elim hl
    | some loc =>
      rw [hd] at hl; cases loc with
      | gpr d =>
        rw [← some_fst_eq (ite_none_eq hl).2]
        exact hcl.roAddr emit d sym hro
      | _ => exact none_some_elim hl

mutual
private theorem lowerExpr_labels_aux {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (ft : Option Nat)
      (fwd : Trie Nat) (fwdTgts : Trie Bool) (spCur : Nat)
      (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerExpr I h E fn e nv nl ip st ft fwd fwdTgts tables usesYmm spCur = .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c)
  | .let_ (ts := ts) op k, nv, nl, ip, st, ft, fwd, fwdTgts, spCur, c, nv', nl', ip', he => by
    rw [lowerExpr_let_eq] at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he; dsimp only at he
      cases hop : lowerOp I h nv ip st1 op _ (h.mulHiIps.getD ip false) with
      | none => rw [hop] at he; exact err_ok_elim he | some q =>
        rcases q with ⟨c1, st2⟩; rw [hop] at he; obtain ⟨c0, hr, rfl⟩ := prepend_ok he
        obtain ⟨h1, h2, h3⟩ :=
          lowerExpr_labels_aux (k (Tup.levels ts nv)) _ _ _ _ _ _ _ _ _ _ _ _ hr
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2, fun hcl =>
          (h3 hcl).pre ((stepPre_clean hcl hpre).append (lowerOp_clean hcl hop))⟩
  | .roAddr sym k, nv, nl, ip, st, ft, fwd, fwdTgts, spCur, c, nv', nl', ip', he => by
    change (match stepPre I h ip st with
      | none => Except.error "roAddr: pre" | some (mc, st1) =>
        match lowerRoAddr I h nv st1 sym with
        | none => Except.error "roAddr: target/dst" | some (c1, st2) => prepend (mc ++ c1)
            (lowerExpr I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts tables
              usesYmm spCur)) =
      Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he; dsimp only at he
      cases hro : lowerRoAddr I h nv st1 sym with
      | none => rw [hro] at he; exact err_ok_elim he | some q =>
        rcases q with ⟨c1, st2⟩; rw [hro] at he; obtain ⟨c0, hr, rfl⟩ := prepend_ok he
        obtain ⟨h1, h2, h3⟩ := lowerExpr_labels_aux (k nv) _ _ _ _ _ _ _ _ _ _ _ _ hr
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2, fun hcl =>
          (h3 hcl).pre ((stepPre_clean hcl hpre).append (lowerRoAddr_clean hcl hro))⟩
  | .load t a k, nv, nl, ip, st, ft, fwd, fwdTgts, spCur, c, nv', nl', ip', he => by
    change (match stepPre I h ip st with
      | none => Except.error "load: pre" | some (mc, st1) =>
        match lowerLoad I h nv ip st1 t a (loadSextNext I h nv ip st1 t a (k nv)) with
        | none => Except.error "load: dst/addr" | some (c1, st2) => prepend (mc ++ c1)
            (lowerExpr I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts tables
              usesYmm spCur)) =
      Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he; dsimp only at he
      cases hld : lowerLoad I h nv ip st1 t a (loadSextNext I h nv ip st1 t a (k nv)) with
      | none => rw [hld] at he; exact err_ok_elim he | some q =>
        rcases q with ⟨c1, st2⟩; rw [hld] at he; obtain ⟨c0, hr, rfl⟩ := prepend_ok he
        obtain ⟨h1, h2, h3⟩ := lowerExpr_labels_aux (k nv) _ _ _ _ _ _ _ _ _ _ _ _ hr
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2, fun hcl =>
          (h3 hcl).pre ((stepPre_clean hcl hpre).append (lowerLoad_clean hcl hld))⟩
  | .store (t := t) v a k, nv, nl, ip, st, ft, fwd, fwdTgts, spCur, c, nv', nl', ip', he => by
    change (match stepPre I h ip st with
      | none => Except.error "store: pre" | some (mc, st1) =>
        match lowerStore I st1 (h.variant.getD ip .default) t v a with
        | none => Except.error "store: op/addr" | some (c1, st2) => prepend (mc ++ c1)
            (lowerExpr I h E fn k nv nl (ip + 1) st2 ft fwd fwdTgts tables usesYmm spCur)) =
      Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he; dsimp only at he
      cases hst : lowerStore I st1 (h.variant.getD ip .default) t v a with
      | none => rw [hst] at he; exact err_ok_elim he | some q =>
        rcases q with ⟨c1, st2⟩; rw [hst] at he; obtain ⟨c0, hr, rfl⟩ := prepend_ok he
        obtain ⟨h1, h2, h3⟩ := lowerExpr_labels_aux k _ _ _ _ _ _ _ _ _ _ _ _ hr
        exact ⟨h1, h2, fun hcl =>
          (h3 hcl).pre ((stepPre_clean hcl hpre).append (lowerStore_clean hcl hst))⟩
  | .call (as := as) (bs := bs) f args k _, nv, nl, ip, st, ft, fwd, fwdTgts, spCur,
      c, nv', nl', ip', he => by
    change (match stepPre I h ip st with
      | none => Except.error "call: pre" | some (mc, st1) =>
        if !calleeAllowed E f as bs then Except.error "call: callee"
        else match I.assignArgs as, I.assignRets bs with
          | some argLocs, some retLocs => match abiTargets I args argLocs with
            | none => Except.error "call: imm" | some tgts =>
              match shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
              | none => Except.error "call: shuffle" | some (sc, st2) =>
                match bindAbiParams I retLocs nv (afterCallState I h.saved st2) with
                | none => Except.error "call: ret bind" | some st4 => prepend (mc ++ sc ++
                    canonAbiCode I argLocs (abiSkips I st2.regs st2.zeroExt32 args argLocs) ++
                    I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++ I.frame.call f)
                    (lowerExpr I h E fn (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) st4 ft
                      fwd fwdTgts tables usesYmm spCur)
          | _, _ => Except.error "call: abi") = Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he; dsimp only at he; replace he := ite_err_ok he
      cases ha : I.assignArgs as with | none => rw [ha] at he; exact err_ok_elim he | some aL =>
        rw [ha] at he
        cases hr0 : I.assignRets bs with | none => rw [hr0] at he; exact err_ok_elim he | some rL =>
          rw [hr0] at he; dsimp only at he
          cases hat : abiTargets I args aL with
          | none => rw [hat] at he; exact err_ok_elim he | some tgts =>
            rw [hat] at he; dsimp only at he
            cases hsh : shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
            | none => rw [hsh] at he; exact err_ok_elim he | some q =>
              rcases q with ⟨sc, st2⟩; rw [hsh] at he; dsimp only at he
              cases hb : bindAbiParams I rL nv (afterCallState I h.saved st2) with
              | none => rw [hb] at he; exact err_ok_elim he | some st4 =>
                rw [hb] at he; obtain ⟨c0, hr, rfl⟩ := prepend_ok he
                obtain ⟨h1, h2, h3⟩ :=
                  lowerExpr_labels_aux (k (Tup.levels bs nv)) _ _ _ _ _ _ _ _ _ _ _ _ hr
                exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2, fun hcl =>
                  (h3 hcl).pre (((((stepPre_clean hcl hpre).append (shuffle_clean hcl hsh)).append
                    (canonAbiCode_clean hcl _ _)).append (preCallVzero_clean hcl _)).append
                      (hcl.call _))⟩
  | .callTable (as := as) (bs := bs) tbl idx args k, nv, nl, ip, st, ft, fwd, fwdTgts, spCur,
      c, nv', nl', ip', he => by
    change (match stepPre I h ip st with
      | none => Except.error "callTable: pre" | some (mc, st1) =>
        match I.frame.callIdxReg? with
        | none => Except.error "callTable: target" | some idxReg =>
          if !(I.isLegalTy i32 && tables.any (CallTable.beq tbl) &&
              tbl.targets.all (fun f => calleeAllowed E f as bs)) then
            Except.error "callTable: table"
          else match I.assignArgs as, I.assignRets bs, toSymArg I i32 idx with
            | some argLocs, some retLocs, some idxSa => match abiTargets I args argLocs with
              | none => Except.error "callTable: imm" | some tgts =>
                match shuffle I h.nslots h.saved st1 ((idxSa, .gpr idxReg) :: tgts)
                    (h.deadFlags.getD ip false) with
                | none => Except.error "callTable: shuffle" | some (sc, st2) =>
                  match bindAbiParams I retLocs nv (afterCallState I h.saved st2) with
                  | none => Except.error "callTable: ret bind" | some st4 =>
                    let idxCanon :=
                      if abiHeld I st2.regs st2.zeroExt32 i32 idxReg idxSa then []
                      else (I.frame.canonAbi i32 idxReg).1
                    prepend (mc ++ sc ++
                        canonAbiCode I argLocs (abiSkips I st2.regs st2.zeroExt32 args argLocs) ++
                        idxCanon ++ I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                        I.frame.callTable tbl.name idxReg)
                      (lowerExpr I h E fn (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) st4 ft
                        fwd fwdTgts tables usesYmm spCur)
            | _, _, _ => Except.error "callTable: abi") = Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he; dsimp only at he
      cases hidxR : I.frame.callIdxReg? with
      | none => rw [hidxR] at he; exact err_ok_elim he | some idxReg =>
        rw [hidxR] at he; dsimp only at he; replace he := ite_err_ok he
        cases ha : I.assignArgs as with | none => rw [ha] at he; exact err_ok_elim he | some aL =>
          rw [ha] at he
          cases hr0 : I.assignRets bs with
          | none => rw [hr0] at he; exact err_ok_elim he | some rL =>
            rw [hr0] at he
            cases htsa : toSymArg I i32 idx with
            | none => rw [htsa] at he; exact err_ok_elim he | some idxSa =>
              rw [htsa] at he; dsimp only at he
              cases hat : abiTargets I args aL with
              | none => rw [hat] at he; exact err_ok_elim he | some tgts =>
                rw [hat] at he; dsimp only at he
                cases hsh : shuffle I h.nslots h.saved st1 ((idxSa, .gpr idxReg) :: tgts)
                    (h.deadFlags.getD ip false) with
                | none => rw [hsh] at he; exact err_ok_elim he | some q =>
                  rcases q with ⟨sc, st2⟩; rw [hsh] at he; dsimp only at he
                  cases hb : bindAbiParams I rL nv (afterCallState I h.saved st2) with
                  | none => rw [hb] at he; exact err_ok_elim he | some st4 =>
                    rw [hb] at he; obtain ⟨c0, hr, rfl⟩ := prepend_ok he
                    obtain ⟨h1, h2, h3⟩ :=
                      lowerExpr_labels_aux (k (Tup.levels bs nv)) _ _ _ _ _ _ _ _ _ _ _ _ hr
                    refine ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2, fun hcl =>
                      (h3 hcl).pre ((((((stepPre_clean hcl hpre).append
                        (shuffle_clean hcl hsh)).append (canonAbiCode_clean hcl _ _)).append
                          ?_).append (preCallVzero_clean hcl _)).append
                            (hcl.callTable idxReg tbl.name hidxR))⟩
                    cases abiHeld I st2.regs st2.zeroExt32 i32 idxReg idxSa
                    · exact hcl.canonAbi i32 idxReg
                    · exact NoLab.nil
  | .stackalloc size align (ts := ts) body k, nv, nl, ip, st, ft, fwd, fwdTgts, spCur,
      c, nv', nl', ip', he => by
    unfold lowerExpr at he; dsimp only at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he; dsimp only at he
      cases hsp : I.frame.spOff? with
      | none => rw [hsp] at he; exact err_ok_elim he | some spOffFn =>
        rw [hsp] at he; dsimp only at he; replace he := ite_err_ok (ite_err_ok he)
        cases hdst : h.dest.find? nv with
        | none => rw [hdst] at he; exact err_ok_elim he | some loc =>
          rw [hdst] at he
          cases loc with
          | gpr rd =>
            dsimp only at he; replace he := ite_err_ok he
            cases hen : h.entry.find? nl with
            | none => rw [hen] at he; exact err_ok_elim he | some en =>
              rw [hen] at he; dsimp only at he; replace he := ite_err_ok he
              cases hb : lowerExpr I h E fn (body nv nl) (nv + 1) (nl + 1) (ip + 1) _
                  (some nl) .empty .empty tables usesYmm (stackAlignUp spCur align + size) with
              | error _ => rw [hb] at he; exact err_ok_elim he | ok r1 =>
                rcases r1 with ⟨cb, nv1, nl1, ip1⟩; rw [hb] at he; dsimp only at he
                cases hbb : buildEntryBaseZ I h.nslots st1.vecWidths en.live en.liveZ
                    { regs := [], slots := .empty, defs := st1.defs,
                      vecWidths := st1.vecWidths } with
                | none => rw [hbb] at he; exact err_ok_elim he | some baseSt =>
                  rw [hbb] at he; dsimp only at he
                  cases hbp : bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv1 baseSt with
                  | none => rw [hbp] at he; exact err_ok_elim he | some initSt =>
                    rw [hbp] at he; obtain ⟨c0, hr, rfl⟩ := prepend_ok he
                    obtain ⟨a1, a2, a3⟩ :=
                      lowerExpr_labels_aux (body nv nl) _ _ _ _ _ _ _ _ _ _ _ _ hb
                    obtain ⟨b1, b2, b3⟩ :=
                      lowerExpr_labels_aux (k (Tup.levels ts nv1)) _ _ _ _ _ _ _ _ _ _ _ _ hr
                    have hnv : nv ≤ nv' :=
                      Nat.le_trans (Nat.le_succ nv)
                        (Nat.le_trans a1 (Nat.le_trans (Nat.le_add_right _ _) b1))
                    have hnl : nl ≤ nl' :=
                      Nat.le_trans (Nat.le_succ nl) (Nat.le_trans a2 b2)
                    refine ⟨hnv, hnl, fun hcl => ?_⟩
                    let ptrOff :=
                      if h.allocBytes == 0 then 0 else 8 * h.slabBaseSlot + stackAlignUp spCur align
                    have hpre' : NoLab I (mc ++ spOffFn rd ptrOff) :=
                      (stepPre_clean hcl hpre).append (hcl.spOff spOffFn rd ptrOff hsp)
                    have hcb : LabOk I (lrange fn (nl + 1) nl1) (mc ++ spOffFn rd ptrOff ++ cb) :=
                      (a3 hcl).pre hpre'
                    have hlab : LabOk I (lrange fn nl (nl + 1)) [I.frame.label (lname fn nl)] :=
                      (LabOk.single hcl _).mono fun _ hl =>
                        ⟨nl, Nat.le_refl _, Nat.lt_succ_self _, hl⟩
                    have h1 : LabOk I (lrange fn nl nl1)
                        (mc ++ spOffFn rd ptrOff ++ cb ++ [I.frame.label (lname fn nl)]) :=
                      hcb.append hlab
                        (fun _ ha hb' => lrange_disj ha hb' (Or.inr (Nat.le_refl _)))
                        (fun _ h' => h'.elim
                          (fun ha => lrange_mono ha (Nat.le_succ nl) (Nat.le_refl _))
                          (fun hb' => lrange_mono hb' (Nat.le_refl _) a2))
                    exact h1.append (b3 hcl)
                      (fun _ ha hb' => lrange_disj ha hb' (Or.inl (Nat.le_refl _)))
                      (fun _ h' => h'.elim
                        (fun ha => lrange_mono ha (Nat.le_refl _) b2)
                        (fun hb' => lrange_mono hb' (Nat.le_trans (Nat.le_succ nl) a2)
                          (Nat.le_refl _)))
          | _ => exact err_ok_elim he
  | .jnz (.imm b) t e, nv, nl, ip, st, ft, fwd, fwdTgts, spCur, c, nv', nl', ip', he => by
    change (match stepPre I h ip st with
      | none => Except.error "jnz: pre"
      | some (mc, st1) => prepend mc (if b then
          lowerExpr I h E fn t nv nl (ip + 1) st1 ft fwd fwdTgts tables usesYmm spCur
        else lowerExpr I h E fn e nv nl (ip + 1) st1 ft fwd fwdTgts tables usesYmm spCur)) =
      Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he; obtain ⟨c0, hr, rfl⟩ := prepend_ok he
      cases b with
      | false =>
        dsimp only [ite, dite] at hr
        obtain ⟨h1, h2, h3⟩ := lowerExpr_labels_aux e _ _ _ _ _ _ _ _ _ _ _ _ hr
        exact ⟨h1, h2, fun hcl => (h3 hcl).pre (stepPre_clean hcl hpre)⟩
      | true =>
        dsimp only [ite, dite] at hr
        obtain ⟨h1, h2, h3⟩ := lowerExpr_labels_aux t _ _ _ _ _ _ _ _ _ _ _ _ hr
        exact ⟨h1, h2, fun hcl => (h3 hcl).pre (stepPre_clean hcl hpre)⟩
  | .jnz (.var cx) t e, nv, nl, ip, st, ft, fwd, fwdTgts, spCur, c, nv', nl', ip', he => by
    change (match stepPre I h ip st with
      | none => Except.error "jnz: pre"
      | some (mc, st1) => match findJnzCond I h.nslots st1 cx with
        | none => Except.error "jnz: cond"
        | some cond => match ccmpStart? I h nv nl ip st1 cond t e with
          | some (c0, st0, br0, targetJ, wantTrue, ipRest, ipEx0) =>
            prepend (mc ++ c0) (if wantTrue then
              lowerCcmpChain I h E fn e nv (nl + 1) ipRest st0 br0 targetJ ipEx0 ft fwd fwdTgts
                tables usesYmm spCur
             else lowerCcmpChain I h E fn t nv (nl + 1) ipRest st0 br0 targetJ ipEx0 ft fwd fwdTgts
                tables usesYmm spCur)
          | none => match jnzSetup I h fn nl (jnzIpT nv nl ip t e) (ip + 1) st1 t e ft cond fwd with
            | none => Except.error "jnz: setup"
            | some (inv, tgt?, br, stBr) =>
              let ftT := match tgt? with | some j => some (tgtLab fwd j) | none => ft
              let ftF := match tgt? with | some _ => ft | none => none
              match lowerExpr I h E fn e nv (nl + 1) (ip + 1) stBr
                  (if inv then ftT else ftF) fwd fwdTgts tables usesYmm spCur with
              | Except.error err => Except.error err
              | Except.ok (ce, nv1, nl1, ip1) =>
                match lowerExpr I h E fn t nv1 nl1 ip1 stBr
                    (if inv then ftF else ftT) fwd fwdTgts tables usesYmm spCur with
                | Except.error err => Except.error err
                | Except.ok (ct, nv2, nl2, ip2) => prepend mc
                    (if inv then finishJnzBranch I fn nl tgt? e br ct ce nv2 nl2 ip2
                     else finishJnzBranch I fn nl tgt? t br ce ct nv2 nl2 ip2)) =
      Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he; dsimp only at he
      cases hcd : findJnzCond I h.nslots st1 cx with
      | none => rw [hcd] at he; exact err_ok_elim he | some cond =>
        rw [hcd] at he; dsimp only at he
        cases hstC : ccmpStart? I h nv nl ip st1 cond t e with
        | some q =>
          rcases q with ⟨_, _, _, _, wantTrue, _, _⟩; rw [hstC] at he
          obtain ⟨_, hr, rfl⟩ := prepend_ok he
          cases wantTrue with
          | false =>
            dsimp only [ite, dite] at hr
            obtain ⟨h1, h2, h3⟩ := lowerCcmpChain_labels_aux t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
            exact ⟨h1, Nat.le_trans (Nat.le_succ nl) h2, fun hcl =>
              ((h3 hcl).mono fun _ hl => lrange_mono hl (Nat.le_succ nl) (Nat.le_refl _)).pre
                ((stepPre_clean hcl hpre).append (ccmpStart_clean hcl hstC))⟩
          | true =>
            dsimp only [ite, dite] at hr
            obtain ⟨h1, h2, h3⟩ := lowerCcmpChain_labels_aux e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
            exact ⟨h1, Nat.le_trans (Nat.le_succ nl) h2, fun hcl =>
              ((h3 hcl).mono fun _ hl => lrange_mono hl (Nat.le_succ nl) (Nat.le_refl _)).pre
                ((stepPre_clean hcl hpre).append (ccmpStart_clean hcl hstC))⟩
        | none =>
          rw [hstC] at he; dsimp only at he
          cases hs : jnzSetup I h fn nl (jnzIpT nv nl ip t e) (ip + 1) st1 t e ft cond fwd with
          | none => rw [hs] at he; exact err_ok_elim he | some q =>
            rcases q with ⟨inv, tgt?, br, stBr⟩; rw [hs] at he; dsimp only at he
            cases he₁ : lowerExpr I h E fn e nv (nl + 1) (ip + 1) stBr _ fwd fwdTgts
              tables usesYmm spCur with
            | error _ => rw [he₁] at he; exact err_ok_elim he | ok r1 =>
              rcases r1 with ⟨ce, nv1, nl1, ip1⟩; rw [he₁] at he; dsimp only at he
              cases he₂ :
                  lowerExpr I h E fn t nv1 nl1 ip1 stBr _ fwd fwdTgts tables usesYmm spCur with
              | error _ => rw [he₂] at he; exact err_ok_elim he | ok r2 =>
                rcases r2 with ⟨ct, nv2, nl2, ip2⟩; rw [he₂] at he
                obtain ⟨_, hr, rfl⟩ := prepend_ok he
                obtain ⟨a1, a2, a3⟩ := lowerExpr_labels_aux e _ _ _ _ _ _ _ _ _ _ _ _ he₁
                obtain ⟨b1, b2, b3⟩ := lowerExpr_labels_aux t _ _ _ _ _ _ _ _ _ _ _ _ he₂
                have hnv : nv ≤ _ := Nat.le_trans a1 b1
                have hnl : nl ≤ _ := Nat.le_trans (Nat.le_succ nl) (Nat.le_trans a2 b2)
                cases inv
                · obtain ⟨rfl, rfl, hc⟩ := finishJnz_ok hr
                  exact ⟨hnv, hnl, fun hcl => (LabOk.jnz hcl (jnzSetup_clean hcl hs)
                    ⟨Nat.lt_succ_self _, a2, b2⟩ (a3 hcl) (b3 hcl)
                    (hc.elim Or.inl fun h => Or.inr (Or.inl h))).pre (stepPre_clean hcl hpre)⟩
                · obtain ⟨rfl, rfl, hc⟩ := finishJnz_ok hr
                  exact ⟨hnv, hnl, fun hcl => (LabOk.jnz hcl (jnzSetup_clean hcl hs)
                    ⟨Nat.lt_succ_self _, a2, b2⟩ (a3 hcl) (b3 hcl)
                    (hc.elim (fun h => Or.inr (Or.inr (Or.inl h)))
                      fun h => Or.inr (Or.inr (Or.inr h)))).pre (stepPre_clean hcl hpre)⟩
  | .jump j args, nv, nl, ip, st, ft, fwd, _, _, c, nv', nl', ip', he => by
    change (match stepPre I h ip st, h.entry.find? j with
      | some (mc, st1), some en => match jumpTargets I args en.ploc with
        | none => Except.error "jump: arity" | some argTgts =>
          let tgts := en.live ++ argTgts
          if !(tgts.all fun (_, loc) => jumpLocOk I h.nslots loc) then Except.error "jump: loc"
          else match shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
            | none => Except.error "jump: shuffle" | some (sc, st2) =>
              if !entryZOk I st2 en argTgts then Except.error "jump: zext"
              else let jt := tgtLab fwd j
                Except.ok (mc ++ sc ++ (if ft == some jt then [] else I.gpr.jmp (lname fn jt)),
                  nv, nl, ip + 1)
      | _, _ => Except.error "jump: pre/entry") = Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨mc, st1⟩; rw [hpre] at he
      cases hen : h.entry.find? j with | none => rw [hen] at he; exact err_ok_elim he | some en =>
        rw [hen] at he; dsimp only at he
        cases hjt : jumpTargets I args en.ploc with
        | none => rw [hjt] at he; exact err_ok_elim he | some argTgts =>
          rw [hjt] at he; dsimp only at he; replace he := ite_err_ok he
          cases hsh : shuffle I h.nslots h.saved st1 (en.live ++ argTgts)
              (h.deadFlags.getD ip false) with
          | none => rw [hsh] at he; exact err_ok_elim he | some q =>
            rcases q with ⟨sc, st2⟩; rw [hsh] at he; dsimp only at he
            rcases ok_quad_eq (ite_err_ok he) with ⟨rfl, rfl, rfl, -⟩
            refine ⟨Nat.le_refl _, Nat.le_refl _, fun hcl =>
              LabOk.clean (((stepPre_clean hcl hpre).append (shuffle_clean hcl hsh)).append ?_)⟩
            cases (ft == some (tgtLab fwd j)); exact hcl.jmp _; exact NoLab.nil
  | .ret vs, nv, nl, ip, st, _, _, _, _, c, nv', nl', ip', he => by
    change (match stepPre I h ip st, I.assignRets rs with
      | some (mc, st1), some rL => lowerTail I h E st1 mc I.frame.ret vs rL nv nl ip tables usesYmm
      | _, _ => Except.error "ret: pre/abi") = Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨_, _⟩; rw [hpre] at he
      cases har : I.assignRets rs with | none => rw [har] at he; exact err_ok_elim he | some _ =>
        rw [har] at he; obtain ⟨rfl, rfl, h3⟩ := lowerTail_spec he
        exact ⟨Nat.le_refl _, Nat.le_refl _,
          fun hcl => LabOk.clean (h3 hcl (stepPre_clean hcl hpre) hcl.ret)⟩
  | .exit (as := as) f args, nv, nl, ip, st, _, _, _, _, c, nv', nl', ip', he => by
    change (match stepPre I h ip st, I.assignArgs as with
      | some (mc, st1), some argLocs =>
        if !E.exits.contains f then Except.error "exit: target"
        else lowerTail I h E st1 mc (I.frame.exitJmp f) args argLocs nv nl ip tables usesYmm
      | _, _ => Except.error "exit: pre/abi") = Except.ok (c, nv', nl', ip') at he
    cases hpre : stepPre I h ip st with | none => rw [hpre] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨_, _⟩; rw [hpre] at he
      cases haa : I.assignArgs as with | none => rw [haa] at he; exact err_ok_elim he | some _ =>
        rw [haa] at he; dsimp only at he; obtain ⟨rfl, rfl, h3⟩ := lowerTail_spec (ite_err_ok he)
        exact ⟨Nat.le_refl _, Nat.le_refl _,
          fun hcl => LabOk.clean (h3 hcl (stepPre_clean hcl hpre) (hcl.exitJmp _))⟩
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, he => by
    rcases ok_quad_eq he with ⟨rfl, rfl, rfl, -⟩
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => LabOk.clean NoLab.nil⟩
  | .group (sig := sig) bodies k, nv, nl, ip, st, ft, fwd, fwdTgts, spCur, c, nv', nl', ip',
      he => by
    change (let ls := Tup.levels sig nl
      let (fwd', tgts') := findGroupFwds I h st (bodies ls) (k ls) nv nl ip fwd fwdTgts
      let ftK := firstNonFwd fwd' (bodies ls) nl ft
      match lowerExpr I h E fn (k ls) nv (nl + sig.length) ip st ftK fwd' tgts' tables
          usesYmm spCur with
      | Except.error err => Except.error err | Except.ok (ck, nv1, nl1, ip1) =>
        prepend ck (lowerBlocks I h E fn (bodies ls) nl nv1 nl1 ip1 st.defs st.vecWidths ft
          fwd' tgts' tables usesYmm spCur)) = Except.ok (c, nv', nl', ip') at he
    dsimp only at he
    cases he₁ :
        lowerExpr I h E fn (k (Tup.levels sig nl)) nv (nl + sig.length) ip st _ _ _
          tables usesYmm spCur with
    | error _ => rw [he₁] at he; exact err_ok_elim he | ok r1 =>
      rcases r1 with ⟨ck, nv1, nl1, ip1⟩; rw [he₁] at he; obtain ⟨_, hr, rfl⟩ := prepend_ok he
      obtain ⟨a1, a2, a3⟩ :=
        lowerExpr_labels_aux (k (Tup.levels sig nl)) _ _ _ _ _ _ _ _ _ _ _ _ he₁
      obtain ⟨b1, b2, b3⟩ :=
        lowerBlocks_labels_aux (bodies (Tup.levels sig nl)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
      have hnl0 : nl ≤ nl + sig.length := Nat.le_add_right _ _
      refine ⟨Nat.le_trans a1 b1, Nat.le_trans hnl0 (Nat.le_trans a2 b2),
        fun hcl => (a3 hcl).append (b3 hcl a2) (fun _ h1 h2 => ?_) (fun _ h => ?_)⟩
      · exact h2.elim (fun h2 => lrange_disj h1 h2 (Or.inr (Nat.le_refl _)))
          (fun h2 => lrange_disj h1 h2 (Or.inl (Nat.le_refl _)))
      · rcases h with h | h | h
        · exact lrange_mono h hnl0 b2
        · exact lrange_mono h (Nat.le_refl _) (Nat.le_trans a2 b2)
        · exact lrange_mono h (Nat.le_trans hnl0 a2) (Nat.le_refl _)
termination_by structural e _ _ _ _ _ _ _ _ _ _ _ _ _ => e

private theorem lowerBlocks_labels_aux {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {fn : Sym} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig) (lid nv nl ip : Nat)
      (defs : Trie DefFact) (vw : Trie SlotWidth) (ft : Option Nat)
      (fwd : Trie Nat) (fwdTgts : Trie Bool) (spCur : Nat)
      (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerBlocks I h E fn bs lid nv nl ip defs vw ft fwd fwdTgts tables usesYmm spCur =
      .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → lid + sig.length ≤ nl →
      LabOk I (fun l => lrange fn lid (lid + sig.length) l ∨ lrange fn nl nl' l) c)
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he => by
    rcases ok_quad_eq he with ⟨rfl, rfl, rfl, -⟩
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => LabOk.clean NoLab.nil⟩
  | _, .cons (ts := ts) (sig := sig) b bs, lid, nv, nl, ip, defs, vw, ft, fwd, fwdTgts, spCur,
      c, nv', nl', ip', he => by
    change (match fwd.find? lid with
      | some fwdTgt => match blockTrampoline? I h defs vw lid nv ip b with
        | some j' =>
          if !(Nat.beq (tgtLab fwd j') fwdTgt && (fwd.find? fwdTgt).isNone) then
            Except.error "block: fwd"
          else lowerBlocks I h E fn bs (lid + 1) (nv + ts.length) nl (ip + 1) defs vw ft fwd
            fwdTgts tables usesYmm spCur
        | none => Except.error "block: fwd"
      | none => match h.entry.find? lid with
        | none => Except.error "block: entry" | some en =>
          if !entryScopeOk nv en then Except.error "block: scope"
          else match buildEntryBaseZ I h.nslots vw en.live en.liveZ
              { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
            | none => Except.error "block: live" | some baseSt =>
              match bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
              | none => Except.error "block: plocs" | some initSt =>
                let ftB := firstNonFwd fwd bs (lid + 1) ft
                match lowerExpr I h E fn (b (Tup.levels ts nv)) (nv + ts.length) nl ip initSt ftB
                    fwd fwdTgts tables usesYmm spCur with
                | Except.error err => Except.error err | Except.ok (cb, nv1, nl1, ip1) =>
                  prepend (I.frame.label (lname fn lid) :: cb)
                    (lowerBlocks I h E fn bs (lid + 1) nv1 nl1 ip1 defs vw ft fwd fwdTgts
                      tables usesYmm spCur)) =
      Except.ok (c, nv', nl', ip') at he
    have hlen : lid + (ts :: sig).length = (lid + 1) + sig.length := by
      change lid + (sig.length + 1) = (lid + 1) + sig.length
      rw [← Nat.add_assoc, Nat.add_right_comm]
    cases hfw : fwd.find? lid with
    | some _ =>
      rw [hfw] at he; dsimp only at he
      cases hbt : blockTrampoline? I h defs vw lid nv ip b with
      | none => rw [hbt] at he; exact err_ok_elim he | some _ =>
        rw [hbt] at he; dsimp only at he
        obtain ⟨b1, b2, b3⟩ :=
          lowerBlocks_labels_aux bs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ite_err_ok he)
        refine ⟨Nat.le_trans (Nat.le_add_right _ _) b1, b2, fun hcl hlid => ?_⟩
        rw [hlen] at hlid ⊢
        exact (b3 hcl hlid).mono fun _ hl =>
          hl.imp (fun h => lrange_mono h (Nat.le_succ lid) (Nat.le_refl _)) id
    | none =>
      rw [hfw] at he; dsimp only at he
      cases hen : h.entry.find? lid with | none => rw [hen] at he; exact err_ok_elim he | some en =>
        rw [hen] at he; dsimp only at he; replace he := ite_err_ok he
        cases hbb : buildEntryBaseZ I h.nslots vw en.live en.liveZ
            { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
        | none => rw [hbb] at he; exact err_ok_elim he | some baseSt =>
          rw [hbb] at he; dsimp only at he
          cases hbp : bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
          | none => rw [hbp] at he; exact err_ok_elim he | some initSt =>
            rw [hbp] at he; dsimp only at he
            cases he₁ : lowerExpr I h E fn (b (Tup.levels ts nv)) (nv + ts.length) nl ip initSt
                (firstNonFwd fwd bs (lid + 1) ft) fwd fwdTgts tables usesYmm spCur with
            | error _ => rw [he₁] at he; exact err_ok_elim he | ok r1 =>
              rcases r1 with ⟨cb, nv1, nl1, ip1⟩; rw [he₁] at he
              obtain ⟨_, hr, rfl⟩ := prepend_ok he
              obtain ⟨a1, a2, a3⟩ :=
                lowerExpr_labels_aux (b (Tup.levels ts nv)) _ _ _ _ _ _ _ _ _ _ _ _ he₁
              obtain ⟨b1, b2, b3⟩ := lowerBlocks_labels_aux bs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
              refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans a1 b1), Nat.le_trans a2 b2,
                fun hcl hlid => ?_⟩
              rw [hlen] at hlid ⊢
              have hl : LabOk I (lrange fn lid (lid + 1)) [I.frame.label (lname fn lid)] :=
                (LabOk.single hcl _).mono fun _ hl => ⟨lid, Nat.le_refl _, Nat.lt_succ_self _, hl⟩
              refine (hl.append ((a3 hcl).append (b3 hcl (Nat.le_trans hlid a2))
                (fun _ h1 h2 => ?_) (fun _ h => h)) (fun _ h1 h2 => ?_) (fun _ h => ?_))
              · exact h2.elim (fun h2 => lrange_disj h1 h2 (Or.inr hlid))
                  (fun h2 => lrange_disj h1 h2 (Or.inl (Nat.le_refl _)))
              · rcases h2 with h2 | h2 | h2
                · exact lrange_disj h1 h2 (Or.inl (Nat.le_trans (Nat.le_add_right _ _) hlid))
                · exact lrange_disj h1 h2 (Or.inl (Nat.le_refl _))
                · exact lrange_disj h1 h2 (Or.inl (Nat.le_trans (Nat.le_add_right _ _)
                    (Nat.le_trans hlid a2)))
              · rcases h with h | h | h | h
                · exact Or.inl (lrange_mono h (Nat.le_refl _) (Nat.le_add_right _ _))
                · exact Or.inr (lrange_mono h (Nat.le_refl _) b2)
                · exact Or.inl (lrange_mono h (Nat.le_succ lid) (Nat.le_refl _))
                · exact Or.inr (lrange_mono h a2 (Nat.le_refl _))
termination_by structural _ bs _ _ _ _ _ _ _ _ _ _ _ _ _ _ => bs

private theorem lowerCcmpChain_labels_aux {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool}
    {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (brCond : I.Cond)
      (targetJ ipExtra : Nat) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
      (spCur : Nat) (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerCcmpChain I h E fn e nv nl ip st brCond targetJ ipExtra ft fwd fwdTgts tables
        usesYmm spCur =
      .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c)
  | .let_ (ts := [.bool]) op k, nv, nl, ip, st, brCond, targetJ, ipExtra, ft, fwd, fwdTgts,
      spCur, c, nv', nl', ip', he => by
    change (match ccmpAsCmp? op.code op.args with
      | some ⟨_, co, a, b⟩ =>
        if !(h.deferJnz.getD ip false && preEmpty h ip) then Except.error "ccmp: step"
        else lowerCcmpJnz I h E fn (k (Tup.levels [.bool] nv)) (nv + 1) nl (ip + 1) st
          brCond targetJ ipExtra ft fwd fwdTgts nv co a b tables usesYmm spCur
      | none => Except.error "ccmp: step") = Except.ok (c, nv', nl', ip') at he
    cases hc : ccmpAsCmp? op.code op.args with
    | none => rw [hc] at he; exact err_ok_elim he | some p =>
      rcases p with ⟨_, _, _, _⟩; rw [hc] at he; dsimp only at he
      obtain ⟨h1, h2, h3⟩ := lowerCcmpJnz_labels_aux (k (Tup.levels [.bool] nv))
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ite_err_ok he)
      exact ⟨Nat.le_trans (Nat.le_succ nv) h1, h2, h3⟩
  | .jnz (.var cx) t eArm, nv, nl, ip, st, brCond, targetJ, ipExtra, ft, fwd, fwdTgts,
      spCur, c, nv', nl', ip', he => by
    change (if !preEmpty h ip then Except.error "ccmp: step"
      else match st.defs.find? cx with
        | some (.cmpZeroVar co w y) =>
          match ccmpPickArms? I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w) t eArm with
          | none => Except.error "ccmp: step"
          | some (code, st1, br1, _, wantTrue, ipRest, ipEx1) =>
            let nl1 := nl + 1; let ipEx' := ipExtra + ipEx1
            prepend code (if wantTrue then
              if ccmpCanStep? I h nv nl1 ipRest st1 targetJ br1 false eArm then
                lowerCcmpChain I h E fn eArm nv nl1 ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
                  tables usesYmm spCur
              else match ccmpTailJcc? I h fn nv nl1 ipRest ipEx' st1 br1 targetJ ft fwd eArm with
                | some res => Except.ok res | none => finishCcmpTail I fn br1 targetJ fwd ipEx'
                    (lowerExpr I h E fn eArm nv nl1 ipRest st1 ft fwd fwdTgts tables usesYmm spCur)
            else if ccmpCanStep? I h nv nl1 ipRest st1 targetJ br1 false t then
                lowerCcmpChain I h E fn t nv nl1 ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
                  tables usesYmm spCur
              else match ccmpTailJcc? I h fn nv nl1 ipRest ipEx' st1 br1 targetJ ft fwd t with
                | some res => Except.ok res | none => finishCcmpTail I fn br1 targetJ fwd ipEx'
                    (lowerExpr I h E fn t nv nl1 ipRest st1 ft fwd fwdTgts tables usesYmm spCur))
        | _ => Except.error "ccmp: step") = Except.ok (c, nv', nl', ip') at he
    replace he := ite_err_ok he
    cases hd : st.defs.find? cx with | none => rw [hd] at he; exact err_ok_elim he | some df =>
      rw [hd] at he
      cases df with
      | cmpZeroVar co w y =>
        dsimp only at he
        cases hpk : ccmpPickArms? I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w) t eArm with
        | none => rw [hpk] at he; exact err_ok_elim he | some q =>
          rcases q with ⟨code, st1, br1, _, wantTrue, ipRest, ipEx1⟩; rw [hpk] at he
          obtain ⟨c0, hr, rfl⟩ := prepend_ok he
          cases wantTrue with
          | false =>
            dsimp only [ite, dite] at hr
            exact ccmpArm_wrap (arm := t) (fun hcl => ccmpPickArms_clean hcl hpk) hr
              (fun _ _ _ _ h1 => lowerCcmpChain_labels_aux t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1)
              (fun _ _ _ _ h1 => lowerExpr_labels_aux t _ _ _ _ _ _ _ _ _ _ _ _ h1)
          | true =>
            dsimp only [ite, dite] at hr
            exact ccmpArm_wrap (arm := eArm) (fun hcl => ccmpPickArms_clean hcl hpk) hr
              (fun _ _ _ _ h1 => lowerCcmpChain_labels_aux eArm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1)
              (fun _ _ _ _ h1 => lowerExpr_labels_aux eArm _ _ _ _ _ _ _ _ _ _ _ _ h1)
      | _ => exact err_ok_elim he
  | .let_ (ts := []) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .let_ (ts := .bits _ :: _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .let_ (ts := .float _ :: _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .let_ (ts := .pair _ _ :: _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .let_ (ts := .bool :: _ :: _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .jnz (.imm _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .callTable _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .stackalloc _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he => err_ok_elim he
termination_by structural e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => e

private theorem lowerCcmpJnz_labels_aux {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool}
    {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) (nv nl ipJnz : Nat) (st : SymState I) (brCond : I.Cond)
      (targetJ ipExtra : Nat) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
      (reqCx : Nat) (co : CmpOp) {w : Nat} (a b : Arg VNat (.bits w)) (spCur : Nat)
      (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerCcmpJnz I h E fn e nv nl ipJnz st brCond targetJ ipExtra ft fwd fwdTgts reqCx co a b
        tables usesYmm spCur =
      .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c)
  | .jnz (.var cx) t eArm, nv, nl, ipJnz, st, brCond, targetJ, ipExtra, ft, fwd, fwdTgts,
      reqCx, co, _, a, b, spCur, c, nv', nl', ip', he => by
    change (if !(Nat.beq cx reqCx && preEmpty h ipJnz) then Except.error "ccmp: step"
      else match ccmpPickArms? I h nv nl ipJnz st targetJ brCond co a b t eArm with
        | none => Except.error "ccmp: step"
        | some (code, st1, br1, _, wantTrue, ipRest, ipEx1) =>
          let nl1 := nl + 1; let ipEx' := ipExtra + ipEx1
          prepend code (if wantTrue then
            if ccmpCanStep? I h nv nl1 ipRest st1 targetJ br1 false eArm then
              lowerCcmpChain I h E fn eArm nv nl1 ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
                tables usesYmm spCur
            else match ccmpTailJcc? I h fn nv nl1 ipRest ipEx' st1 br1 targetJ ft fwd eArm with
              | some res => Except.ok res | none => finishCcmpTail I fn br1 targetJ fwd ipEx'
                  (lowerExpr I h E fn eArm nv nl1 ipRest st1 ft fwd fwdTgts tables usesYmm spCur)
          else if ccmpCanStep? I h nv nl1 ipRest st1 targetJ br1 false t then
              lowerCcmpChain I h E fn t nv nl1 ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
                tables usesYmm spCur
            else match ccmpTailJcc? I h fn nv nl1 ipRest ipEx' st1 br1 targetJ ft fwd t with
              | some res => Except.ok res | none => finishCcmpTail I fn br1 targetJ fwd ipEx'
                  (lowerExpr I h E fn t nv nl1 ipRest st1 ft fwd fwdTgts tables usesYmm spCur))) =
      Except.ok (c, nv', nl', ip') at he
    replace he := ite_err_ok he
    cases hpk : ccmpPickArms? I h nv nl ipJnz st targetJ brCond co a b t eArm with
    | none => rw [hpk] at he; exact err_ok_elim he | some q =>
      rcases q with ⟨code, st1, br1, _, wantTrue, ipRest, ipEx1⟩; rw [hpk] at he
      obtain ⟨c0, hr, rfl⟩ := prepend_ok he
      cases wantTrue with
      | false =>
        dsimp only [ite, dite] at hr
        exact ccmpArm_wrap (arm := t) (fun hcl => ccmpPickArms_clean hcl hpk) hr
          (fun _ _ _ _ h1 => lowerCcmpChain_labels_aux t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1)
          (fun _ _ _ _ h1 => lowerExpr_labels_aux t _ _ _ _ _ _ _ _ _ _ _ _ h1)
      | true =>
        dsimp only [ite, dite] at hr
        exact ccmpArm_wrap (arm := eArm) (fun hcl => ccmpPickArms_clean hcl hpk) hr
          (fun _ _ _ _ h1 => lowerCcmpChain_labels_aux eArm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1)
          (fun _ _ _ _ h1 => lowerExpr_labels_aux eArm _ _ _ _ _ _ _ _ _ _ _ _ h1)
  | .jnz (.imm _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .let_ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .call _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .callTable _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .stackalloc _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he => err_ok_elim he
termination_by structural e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => e
end

/-- `lowerExpr` is monotone in `nv`/`nl`, and (for a `LabelClean` ISA) its labels are distinct
`lname fn j` with `nl ≤ j < nl'`. -/
theorem lowerExpr_labels {h : I.Hints} {E : Ext} {tables : List CallTable} {usesYmm : Bool}
    {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (ft : Option Nat)
      (fwd : Trie Nat) (fwdTgts : Trie Bool) (spCur : Nat)
      (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerExpr I h E fn e nv nl ip st ft fwd fwdTgts tables usesYmm spCur = .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c) := lowerExpr_labels_aux
/-- `lowerBlocks` analogue: block labels `lname fn j` for `lid ≤ j < lid + sig.length`, plus body
labels in `[nl, nl')`. -/
theorem lowerBlocks_labels {h : I.Hints} {E : Ext} {tables : List CallTable} {usesYmm : Bool}
    {fn : Sym} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig) (lid nv nl ip : Nat)
      (defs : Trie DefFact) (vw : Trie SlotWidth) (ft : Option Nat)
      (fwd : Trie Nat) (fwdTgts : Trie Bool) (spCur : Nat)
      (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerBlocks I h E fn bs lid nv nl ip defs vw ft fwd fwdTgts tables usesYmm spCur =
      .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → lid + sig.length ≤ nl →
      LabOk I (fun l => lrange fn lid (lid + sig.length) l ∨ lrange fn nl nl' l) c) :=
  lowerBlocks_labels_aux
theorem lowerCcmpChain_labels {h : I.Hints} {E : Ext} {tables : List CallTable} {usesYmm : Bool}
    {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (brCond : I.Cond)
      (targetJ ipExtra : Nat) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
      (spCur : Nat) (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerCcmpChain I h E fn e nv nl ip st brCond targetJ ipExtra ft fwd fwdTgts tables
        usesYmm spCur =
      .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c) := lowerCcmpChain_labels_aux
theorem lowerCcmpJnz_labels {h : I.Hints} {E : Ext} {tables : List CallTable} {usesYmm : Bool}
    {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) (nv nl ipJnz : Nat) (st : SymState I) (brCond : I.Cond)
      (targetJ ipExtra : Nat) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
      (reqCx : Nat) (co : CmpOp) {w : Nat} (a b : Arg VNat (.bits w)) (spCur : Nat)
      (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerCcmpJnz I h E fn e nv nl ipJnz st brCond targetJ ipExtra ft fwd fwdTgts reqCx co a b
        tables usesYmm spCur = .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c) := lowerCcmpJnz_labels_aux
theorem lowerExpr_nv_le {h : I.Hints} {E : Ext} {tables : List CallTable} {usesYmm : Bool}
    {fn : Sym} {rs : List Ty} {e : Expr VNat LNat rs}
    {nv nl ip : Nat} {st : SymState I} {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool}
    {spCur : Nat} {c : List I.Directive} {nv' nl' ip' : Nat}
    (he : lowerExpr I h E fn e nv nl ip st ft fwd fwdTgts tables usesYmm spCur =
      .ok (c, nv', nl', ip')) :
    nv ≤ nv' ∧ nl ≤ nl' :=
  have hl := lowerExpr_labels e nv nl ip st ft fwd fwdTgts spCur c nv' nl' ip' he; ⟨hl.1, hl.2.1⟩
theorem lowerBlocks_nv_le {h : I.Hints} {E : Ext} {tables : List CallTable} {usesYmm : Bool}
    {fn : Sym} {rs : List Ty} {sig : List (List Ty)}
    {bs : Blocks VNat LNat rs sig} {lid nv nl ip : Nat} {defs : Trie DefFact} {vw : Trie SlotWidth}
    {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool} {spCur : Nat} {c : List I.Directive}
    {nv' nl' ip' : Nat}
    (he : lowerBlocks I h E fn bs lid nv nl ip defs vw ft fwd fwdTgts tables usesYmm spCur =
      .ok (c, nv', nl', ip')) : nv ≤ nv' ∧ nl ≤ nl' :=
  have hl := lowerBlocks_labels bs lid nv nl ip defs vw ft fwd fwdTgts spCur c nv' nl' ip' he
  ⟨hl.1, hl.2.1⟩
theorem lowerFn_labOk {hints : I.Hints} {E : Ext} {tables : List CallTable} {f : Fn}
    {code : List I.Directive} (hcl : LabelClean I) (hf : lowerFn I hints E f tables = .ok code) :
    LabOk I (fun l => l = f.name ∨ ∃ j, l = lname f.name j) code := by
  dsimp only [lowerFn] at hf; replace hf := ite_err_ok hf
  cases haa : I.assignArgs f.as with | none => rw [haa] at hf; exact err_ok_elim hf | some argL =>
    rw [haa] at hf
    cases har : I.assignRets f.rs with | none => rw [har] at hf; exact err_ok_elim hf | some _ =>
      rw [har] at hf; dsimp only at hf
      cases hb : bindAbiParams I argL 0
          { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } with
      | none => rw [hb] at hf; exact err_ok_elim hf | some st0 =>
        rw [hb] at hf; dsimp only at hf
        cases hle : lowerExpr I hints E f.name (f.body VNat LNat (Tup.levels f.as 0))
            f.as.length 0 0 st0 none .empty .empty tables (fnUsesYmm hints f) with
        | error _ => rw [hle] at hf; exact err_ok_elim hf | ok p =>
          rcases p with ⟨c, _, _, _⟩; rw [hle] at hf; cases hf
          have h3 := (lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ _ hle).2.2 hcl
          exact (LabOk.single hcl f.name).append (h3.pre (fnPrologueSave_clean hcl hints E tables))
            (fun _ h1 ⟨_, _, _, e⟩ => lname_ne (e ▸ h1))
            (fun _ h => h.imp id fun ⟨j, _, _, e⟩ => ⟨j, e⟩)

/-- Labels of a lowered function are pairwise distinct (proved structurally, without `decide`). -/
theorem lowerFn_labelsUnique {hints : I.Hints} {E : Ext} {tables : List CallTable} {f : Fn}
    {code : List I.Directive} (hcl : LabelClean I) (h : lowerFn I hints E f tables = .ok code) :
    ∀ (i j : Nat) l, code[i]? = some (I.frame.label l) →
      code[j]? = some (I.frame.label l) → i = j := (lowerFn_labOk hcl h).1
theorem lowerFn_label_mem {hints : I.Hints} {E : Ext} {tables : List CallTable} {f : Fn}
    {code : List I.Directive} (hcl : LabelClean I) (h : lowerFn I hints E f tables = .ok code)
    {i : Nat} {l : Sym} (hi : code[i]? = some (I.frame.label l)) :
    l = f.name ∨ ∃ j, l = lname f.name j := (lowerFn_labOk hcl h).2 l (List.mem_of_getElem? hi)
end Labels2
end Rega
end LeanQbe.T
