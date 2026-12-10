module

public import LeanQbe.T.RegaLemmas3a
public import LeanQbe.T.RegaLemmas3c
public import LeanQbe.T.RegaLemmasZero
public import LeanQbe.T.RegaLemmasRemat

/-!
# Structural Label-Cleanliness & Label-Bounds Proofs (`T.RegaLabClean`)

* `NoLab` lemmas (`*_clean`) for `execMove`, `stepPre`, `shuffle`, `lowerOp`, `lowerLoad`,
  `lowerStore`, and prologue/epilogue helpers.
* Structural label bounds (`LabelClean`, `lname_inj`, `lowerExpr_labels`/`lowerBlocks_labels`,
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

/-! ### Label names -/

private def digF (a : Nat) (c : Char) : Nat := a * 10 + (c.toNat - 48)

private theorem natDigits_fold : ∀ (fuel n : Nat) (acc : List Char), n < fuel →
    (natDigits fuel n acc).foldl digF 0 = acc.foldl digF n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, acc, h => by
    have hc : ∀ d < 10, (Char.ofNat (48 + d)).toNat - 48 = d := by decide
    simp only [natDigits]
    split
    · next h10 =>
      rw [natDigits_fold fuel (n / 10) _ (by have := Nat.le_of_ble_eq_true h10; omega)]
      simp only [List.foldl, digF, hc _ (Nat.mod_lt _ (by decide))]
      rw [Nat.div_add_mod' n 10]
    · next h10 =>
      have : n < 10 := by simpa [Nat.ble_eq] using h10
      simp only [List.foldl, digF, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt this, hc n this]

theorem lname_inj {fn : Sym} {a b : Nat} (h : lname fn a = lname fn b) : a = b := by
  have h' := congrArg String.toList h
  simp only [lname, String.toList_append, String.toList_ofList, List.append_assoc] at h'
  have h'' := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h'))
  have := congrArg (List.foldl digF 0) h''
  rwa [natDigits_fold _ _ _ (Nat.lt_succ_self a),
    natDigits_fold _ _ _ (Nat.lt_succ_self b)] at this

theorem lname_ne {fn : Sym} {a : Nat} : lname fn a ≠ fn := fun h => by
  have := congrArg String.length h
  simp only [lname, String.length_append] at this
  have : ".L".length = 2 := rfl
  omega

/-- Labels `lname fn j` with `a ≤ j < b`. -/
def lrange (fn : Sym) (a b : Nat) (l : Sym) : Prop := ∃ j, a ≤ j ∧ j < b ∧ l = lname fn j

theorem lrange_disj {fn : Sym} {a b a' b' : Nat} {l : Sym} (h : lrange fn a b l)
    (h' : lrange fn a' b' l) (hd : b ≤ a' ∨ b' ≤ a) : False := by
  obtain ⟨j, h1, h2, rfl⟩ := h; obtain ⟨j', h1', h2', he⟩ := h'
  have := lname_inj he; omega

theorem lrange_mono {fn : Sym} {a b a' b' : Nat} {l : Sym} (h : lrange fn a b l) (ha : a' ≤ a)
    (hb : b ≤ b') : lrange fn a' b' l := by
  obtain ⟨j, h1, h2, rfl⟩ := h; exact ⟨j, by omega, by omega, rfl⟩

/-! ### Label-range invariant -/

/-- Equal labels of `c` sit at equal positions, and all labels satisfy `S`. -/
def LabOk (I : Isa) (S : Sym → Prop) (c : List I.Directive) : Prop :=
  (∀ (i j : Nat) l, c[i]? = some (I.frame.label l) → c[j]? = some (I.frame.label l) → i = j) ∧
  ∀ l, I.frame.label l ∈ c → S l

theorem LabOk.clean {S : Sym → Prop} {c : List I.Directive} (h : NoLab I c) : LabOk I S c :=
  ⟨fun _ _ l hi _ => absurd (List.mem_of_getElem? hi) (h l), fun l hl => absurd hl (h l)⟩

theorem LabOk.mono {S S' : Sym → Prop} {c : List I.Directive} (h : LabOk I S c)
    (hs : ∀ l, S l → S' l) : LabOk I S' c := ⟨h.1, fun l hl => hs l (h.2 l hl)⟩

theorem LabOk.single (hcl : LabelClean I) (l : Sym) : LabOk I (· = l) [I.frame.label l] := by
  refine ⟨fun i j l' hi hj => ?_, fun l' hl => hcl.label_inj _ _ (List.mem_singleton.mp hl)⟩
  cases i <;> cases j <;> simp_all

theorem LabOk.append {S₁ S₂ S : Sym → Prop} {c₁ c₂ : List I.Directive} (h₁ : LabOk I S₁ c₁)
    (h₂ : LabOk I S₂ c₂) (hd : ∀ l, S₁ l → S₂ l → False) (hs : ∀ l, S₁ l ∨ S₂ l → S l) :
    LabOk I S (c₁ ++ c₂) := by
  refine ⟨fun i j l hi hj => ?_, fun l hl => hs l ((List.mem_append.mp hl).imp (h₁.2 l) (h₂.2 l))⟩
  rw [List.getElem?_append] at hi hj
  split at hi <;> split at hj
  · exact h₁.1 i j l hi hj
  · exact (hd l (h₁.2 l (List.mem_of_getElem? hi)) (h₂.2 l (List.mem_of_getElem? hj))).elim
  · exact (hd l (h₁.2 l (List.mem_of_getElem? hj)) (h₂.2 l (List.mem_of_getElem? hi))).elim
  · have := h₂.1 _ _ l hi hj; omega

theorem LabOk.pre {S : Sym → Prop} {a c : List I.Directive} (ha : NoLab I a) (h : LabOk I S c) :
    LabOk I S (a ++ c) :=
  (LabOk.clean (S := fun _ => False) ha).append h
    (fun _ h _ => h) (fun _ h => h.elim False.elim id)

variable (hcl : LabelClean I)
include hcl

private theorem execMovi_clean (st : SymState I) (deadHint : Bool) (d : I.Reg) (c : BitVec 64) :
    NoLab I (execMovi I st deadHint d c).1 := by
  unfold execMovi
  split
  · rename_i fn hmd
    split
    · exact hcl.moviDeadFlags fn d c hmd
    · exact hcl.movi d c
  · exact hcl.movi d c

theorem execMove_clean {nslots : Nat} {saved : List I.Reg} {mv : I.Move} {st st' : SymState I}
    {deadHint : Bool} {c : List I.Directive}
    (h : execMove I nslots saved mv st deadHint = some (c, st')) : NoLab I c := by
  cases mv <;> simp only [execMove] at h <;> (repeat' split at h) <;>
    first | (simp at h; done) | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl,
      -⟩ := h)
  all_goals first
    | exact hcl.mov _ _
    | exact execMovi_clean hcl _ _ _ _
    | exact hcl.slotLd _ _
    | exact hcl.slotSt _ _
    | exact hcl.setcc _ _
    | exact hcl.vmov _ _ _
    | exact hcl.vslotLd _ _ _
    | exact hcl.vslotSt _ _ _
    | exact hcl.vmovi _ _ _ _ ‹_›

theorem execMoves_clean {nslots : Nat} {saved : List I.Reg} {deadHint : Bool} :
    ∀ {mvs : List I.Move} {st st' : SymState I} {c : List I.Directive},
    execMoves I nslots saved mvs st deadHint = some (c, st') → NoLab I c
  | [], _, _, _, h => by
    simp only [execMoves, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact NoLab.nil
  | _ :: _, _, _, _, h => by
    simp only [execMoves, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨c1, st1⟩, h1, ⟨c2, st2⟩, h2, he⟩ := h
    simp only [Prod.mk.injEq] at he; rw [← he.1]
    exact (execMove_clean hcl h1).append (execMoves_clean h2)

theorem stepPre_clean {h : I.Hints} {ip : Nat} {st st' : SymState I} {c : List I.Directive}
    (hs : stepPre I h ip st = some (c, st')) : NoLab I c := by
  simp only [stepPre] at hs
  split at hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs; rw [← hs.1]; exact NoLab.nil
  · obtain ⟨⟨mc, st1⟩, h1, he⟩ := Option.map_eq_some_iff.mp hs
    split at he <;> simp only [Prod.mk.injEq] at he <;> rw [← he.1]
    · exact (execMoves_clean hcl h1).append hcl.clearFlags
    · exact execMoves_clean hcl h1

theorem execShufMoves_clean {nslots : Nat} {saved : List I.Reg} {deadHint : Bool} :
    ∀ {mvs : List (ShufMove I.Reg I.VReg I.Cond)} {st st' : SymState I} {c : List I.Directive},
    execShufMoves I nslots saved mvs st deadHint = some (c, st') → NoLab I c
  | [], _, _, _, h => by
    simp only [execShufMoves, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact NoLab.nil
  | mv :: _, _, _, _, h => by
    simp only [execShufMoves, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨c1, st1⟩, h1, ⟨c2, st2⟩, h2, he⟩ := h
    simp only [Prod.mk.injEq] at he; rw [← he.1]
    refine NoLab.append ?_ (execShufMoves_clean h2)
    cases mv with
    | base _ => exact execMove_clean hcl h1
    | rematAdd _ _ _ _ =>
      simp only [execShufMove] at h1
      repeat' (split at h1 <;> try (simp at h1; done))
      obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨_, hrm, hp⟩ := Option.map_eq_some_iff.mp h1
      simp only [Prod.mk.injEq] at hp; rw [← hp.1]; exact rematAddImm64_clean hcl hrm

theorem shuffle_clean {nslots : Nat} {saved : List I.Reg} {st st' : SymState I}
    {tgts : List (SymArg × I.Loc)} {deadHint : Bool} {c : List I.Directive}
    (hs : shuffle I nslots saved st tgts deadHint = some (c, st')) : NoLab I c := by
  simp only [shuffle] at hs
  split at hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs; rw [← hs.1]; exact NoLab.nil
  · split at hs
    · simp at hs
    · split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rw [← hs.1]; exact execShufMoves_clean hcl ‹_›
      · simp at hs

theorem canonAbiCode_clean : ∀ {ts : List Ty} (locs : Tup (AbiReg I.Reg I.VReg) ts)
    (sk : List Bool), NoLab I (canonAbiCode I locs sk)
  | [], (), _ => NoLab.nil
  | _ :: _, (.gpr _, locs), sk => by
    refine NoLab.append ?_ (canonAbiCode_clean locs sk.tail)
    split
    · exact NoLab.nil
    · exact hcl.canonAbi _ _
  | _ :: _, (.vec _, locs), sk => canonAbiCode_clean locs sk.tail

theorem restoreCsList_clean : ∀ (base : Nat) (rs : List I.Reg), NoLab I (restoreCsList I base rs)
  | _, [] => NoLab.nil
  | _, _ :: rs => (hcl.slotLd _ _).append (restoreCsList_clean _ rs)

theorem saveCsList_clean : ∀ (base : Nat) (rs : List I.Reg), NoLab I (saveCsList I base rs)
  | _, [] => NoLab.nil
  | _, _ :: rs => (hcl.slotSt _ _).append (saveCsList_clean _ rs)

theorem restoreCs_clean (base : Nat) (rs : List I.Reg) : NoLab I (restoreCs I base rs) :=
  restoreCsList_clean hcl base rs

theorem saveCs_clean (base : Nat) (rs : List I.Reg) : NoLab I (saveCs I base rs) :=
  saveCsList_clean hcl base rs

omit hcl in
private theorem tryGpr_some {st : SymState I} {α : Type} {sa : SymArg}
    {k : I.Reg → Option α} {res : α} (h : tryGpr I st.regs sa k = some res) :
    ∃ r, k r = some res := by
  obtain ⟨⟨_, rl⟩, -, hb⟩ := List.exists_of_findSome?_eq_some h
  cases rl <;> simp only at hb <;> (try split at hb) <;> first | exact ⟨_, hb⟩ | simp at hb

private theorem tryTestMemVar_clean {st : SymState I} {neg : Bool} {w x : Nat}
    {other : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive}
    {cl : FlagMask} (h : tryTestMemVar I st neg w x other pd = some (c, cl)) : NoLab I c := by
  unfold tryTestMemVar at h
  rcases orElse_eq_some h with h | h
  · cases hmd : st.memDefs.find? x with
    | none => simp [hmd] at h
    | some p =>
      rcases p with ⟨tm, addr⟩; cases tm with
      | bits _ =>
        simp only [hmd] at h; split at h <;> try (simp at h; done)
        obtain ⟨_, h1⟩ := tryArg_some h
        rcases orElse_eq_some h1 with h2 | h2
        · obtain ⟨_, h3⟩ := tryAddr_some h2; exact hcl.testMem _ _ _ _ _ _ _ h3
        · rcases Option.bind_eq_some_iff.mp h2 with ⟨fn, hfn, hz⟩
          obtain ⟨_, _, _, _, h3⟩ := tryAddrZext_some hz
          exact hcl.testMemZextIdx fn _ _ _ _ _ _ _ _ _ _ hfn h3
      | _ => simp [hmd] at h
  · cases hdef : st.defs.find? x with
    | none => simp [hdef] at h
    | some df =>
      cases df with
      | zextVar m n' u =>
        simp only [hdef] at h; split at h <;> try (simp at h; done)
        cases hmd : st.memDefs.find? u with
        | none => simp [hmd] at h
        | some p =>
          rcases p with ⟨tm, addr⟩; cases tm with
          | bits _ =>
            simp only [hmd] at h; split at h <;> try (simp at h; done)
            obtain ⟨_, h1⟩ := tryArg_some h
            rcases orElse_eq_some h1 with h2 | h2
            · obtain ⟨_, h3⟩ := tryAddr_some h2; exact hcl.testMem _ _ _ _ _ _ _ h3
            · rcases Option.bind_eq_some_iff.mp h2 with ⟨fn, hfn, hz⟩
              obtain ⟨_, _, _, _, h3⟩ := tryAddrZext_some hz
              exact hcl.testMemZextIdx fn _ _ _ _ _ _ _ _ _ _ hfn h3
          | _ => simp [hmd] at h
      | sextVar m n' u =>
        simp only [hdef] at h; split at h <;> try (simp at h; done)
        cases other with
        | var _ => simp at h
        | imm _ =>
          dsimp only at h; split at h <;> try (simp at h; done)
          cases hmd : st.memDefs.find? u with
          | none => simp [hmd] at h
          | some p =>
            rcases p with ⟨tm, addr⟩; cases tm with
            | bits _ =>
              simp only [hmd] at h; split at h <;> try (simp at h; done)
              rcases orElse_eq_some h with h2 | h2
              · obtain ⟨_, h3⟩ := tryAddr_some h2; exact hcl.testMem _ _ _ _ _ _ _ h3
              · rcases Option.bind_eq_some_iff.mp h2 with ⟨fn, hfn, hz⟩
                obtain ⟨_, _, _, _, h3⟩ := tryAddrZext_some hz
                exact hcl.testMemZextIdx fn _ _ _ _ _ _ _ _ _ _ hfn h3
            | _ => simp [hmd] at h
      | _ => simp [hdef] at h

private theorem tryTestGprZext_clean {st : SymState I} {neg : Bool} {w x : Nat}
    {other : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive}
    {cl : FlagMask} (h : tryTestGprZext I st neg w x other pd = some (c, cl)) : NoLab I c := by
  unfold tryTestGprZext at h
  cases hdef : st.defs.find? x with
  | none => simp [hdef] at h
  | some df =>
    cases df with
    | zextVar _ _ _ =>
      simp only [hdef] at h; split at h <;> try (simp at h; done)
      obtain ⟨_, h1⟩ := tryArg_some h; obtain ⟨_, h2⟩ := tryArg_some h1
      exact hcl.testOp _ _ _ _ _ _ _ h2
    | sextVar _ _ _ =>
      simp only [hdef] at h; split at h <;> try (simp at h; done)
      cases other with
      | var _ => simp at h
      | imm _ =>
        dsimp only at h; split at h <;> try (simp at h; done)
        obtain ⟨_, h1⟩ := tryArg_some h
        exact hcl.testOp _ _ _ _ _ _ _ h1
    | _ => simp [hdef] at h

private theorem tryCmpMemVar_clean {st : SymState I} {co : CmpOp} {w x : Nat}
    {other : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive}
    {cl : FlagMask} (h : tryCmpMemVar I st co w x other pd = some (c, cl)) : NoLab I c := by
  unfold tryCmpMemVar at h
  cases hmd : st.memDefs.find? x with
  | none => simp [hmd] at h
  | some p =>
    rcases p with ⟨tm, addr⟩; cases tm with
    | bits _ =>
      simp only [hmd] at h; split at h <;> try (simp at h; done)
      obtain ⟨pb, h⟩ := tryArg_some h
      rcases orElse_eq_some h with h1 | h2
      · obtain ⟨_, h2⟩ := tryAddr_some h1
        exact hcl.cmpMem _ _ _ _ _ _ _ h2
      · obtain ⟨_, _, _, _, h2⟩ := tryAddrZext_some h2
        exact hcl.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ h2
    | _ => simp [hmd] at h

private theorem tryCmpMemVarAddrScr_clean {st : SymState I} {co : CmpOp} {w x : Nat}
    {other : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive}
    {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryCmpMemVarAddrScr I st co w x other pd = some (c, cl, scrOut, saOut)) : NoLab I c := by
  unfold tryCmpMemVarAddrScr at h
  cases hmd : st.memDefs.find? x with
  | none => simp [hmd] at h
  | some p =>
    rcases p with ⟨tm, addr⟩; cases tm with
    | bits _ =>
      simp only [hmd] at h; split at h <;> try (simp at h; done)
      obtain ⟨pb, h⟩ := tryArg_some h
      rcases orElse_eq_some h with h1 | h
      · obtain ⟨fn, hfn, h1⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨_, h2⟩ := tryAddr_some h1
        exact hcl.cmpMemAddrScr _ _ _ _ _ _ _ _ _ _ _ _ hfn h2
      rcases orElse_eq_some h with h1 | h
      · obtain ⟨fn, hfn, h1⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨_, _, _, _, h2⟩ := tryAddrZext_some h1
        exact hcl.cmpMemZextIdxAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfn h2
      obtain ⟨⟨_, _⟩, hfb, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases orElse_eq_some hfb with h1 | h2
      · obtain ⟨_, h2⟩ := tryAddr_some h1
        exact hcl.cmpMem _ _ _ _ _ _ _ h2
      · obtain ⟨_, _, _, _, h2⟩ := tryAddrZext_some h2
        exact hcl.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ h2
    | _ => simp [hmd] at h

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
          fun (c, cl) => (c, cl, []))) = some (c, cl, scrOut) → NoLab I c := by
    intro m addr other' hh
    obtain ⟨pb, h1⟩ := tryArg_some hh
    rcases orElse_eq_some h1 with hs | hf
    · obtain ⟨fn, hfn, h2⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨_, h3⟩ := tryAddr_some h2
      exact hcl.testMemScr _ _ _ _ _ _ _ _ _ _ hfn h3
    · obtain ⟨⟨_, _⟩, h2, hmk⟩ := Option.map_eq_some_iff.mp hf
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      rcases orElse_eq_some h2 with h3 | h3
      · obtain ⟨_, h4⟩ := tryAddr_some h3; exact hcl.testMem _ _ _ _ _ _ _ h4
      · obtain ⟨fn, hfn, h4⟩ := Option.bind_eq_some_iff.mp h3
        obtain ⟨_, _, _, _, h5⟩ := tryAddrZext_some h4
        exact hcl.testMemZextIdx _ _ _ _ _ _ _ _ _ _ _ hfn h5
  unfold tryTestMemVarScr at h
  rcases orElse_eq_some h with h1 | h2
  · cases hmd : st.memDefs.find? x with
    | none => simp [hmd] at h1
    | some p =>
      rcases p with ⟨tm, addr⟩; cases tm with
      | bits _ =>
        simp only [hmd] at h1; split at h1 <;> try (simp at h1; done)
        exact hemit h1
      | _ => simp [hmd] at h1
  · cases hdef : st.defs.find? x with
    | none => simp [hdef] at h2
    | some df =>
      cases df with
      | zextVar _ _ u =>
        simp only [hdef] at h2; split at h2 <;> try (simp at h2; done)
        cases hmd : st.memDefs.find? u with
        | none => simp [hmd] at h2
        | some p =>
          rcases p with ⟨tm, addr⟩; cases tm with
          | bits _ =>
            simp only [hmd] at h2; split at h2 <;> try (simp at h2; done)
            exact hemit h2
          | _ => simp [hmd] at h2
      | sextVar _ _ u =>
        simp only [hdef] at h2; split at h2 <;> try (simp at h2; done)
        cases other with
        | var _ => simp at h2
        | imm _ =>
          dsimp only at h2; split at h2 <;> try (simp at h2; done)
          cases hmd : st.memDefs.find? u with
          | none => simp [hmd] at h2
          | some p =>
            rcases p with ⟨tm, addr⟩; cases tm with
            | bits _ =>
              simp only [hmd] at h2; split at h2 <;> try (simp at h2; done)
              exact hemit h2
            | _ => simp [hmd] at h2
      | _ => simp [hdef] at h2

private theorem tryTestGprZextScr_clean {st : SymState I} {neg : Bool} {w x : Nat}
    {other : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive}
    {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    (h : tryTestGprZextScr I st neg w x other pd = some (c, cl, scrOut)) : NoLab I c := by
  have hemit : ∀ {m : Nat} {pa pb : PArg I.Reg I.VReg I.Cond (.bits m)},
      ((I.gpr.testOpScr?.bind fun fn => fn st.scrConsts m neg pa pb pd) <|>
        (I.gpr.testOp m neg pa pb pd).map fun (c, cl) => (c, cl, [])) = some (c, cl, scrOut) →
      NoLab I c := by
    intro m pa pb hh
    rcases orElse_eq_some hh with hs | hf
    · obtain ⟨fn, hfn, h2⟩ := Option.bind_eq_some_iff.mp hs
      exact hcl.testOpScr _ _ _ _ _ _ _ _ _ _ hfn h2
    · obtain ⟨⟨_, _⟩, h2, hmk⟩ := Option.map_eq_some_iff.mp hf
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      exact hcl.testOp _ _ _ _ _ _ _ h2
  unfold tryTestGprZextScr at h
  cases hdef : st.defs.find? x with
  | none => simp [hdef] at h
  | some df =>
    cases df with
    | zextVar _ _ _ =>
      simp only [hdef] at h; split at h <;> try (simp at h; done)
      obtain ⟨_, h1⟩ := tryArg_some h; obtain ⟨_, h2⟩ := tryArg_some h1
      exact hemit h2
    | sextVar _ _ _ =>
      simp only [hdef] at h; split at h <;> try (simp at h; done)
      cases other with
      | var _ => simp at h
      | imm _ =>
        dsimp only at h; split at h <;> try (simp at h; done)
        obtain ⟨_, h1⟩ := tryArg_some h
        exact hemit h1
    | _ => simp [hdef] at h

private theorem tryTestFuse_clean {st : SymState I} {neg : Bool} {w t : Nat}
    {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    {scrOut : List (I.Reg × BitVec 64)}
    (h : tryTestFuse I st neg w t pd = some (c, cl, scrOut)) : NoLab I c := by
  have hemit : ∀ {pa pb : PArg I.Reg I.VReg I.Cond (.bits w)},
      ((I.gpr.testOpScr?.bind fun fn => fn st.scrConsts w neg pa pb pd) <|>
        (I.gpr.testOp w neg pa pb pd).map fun (c, cl) => (c, cl, [])) = some (c, cl, scrOut) →
      NoLab I c := by
    intro pa pb hh
    rcases orElse_eq_some hh with hs | hf
    · obtain ⟨fn, hfn, h2⟩ := Option.bind_eq_some_iff.mp hs
      exact hcl.testOpScr _ _ _ _ _ _ _ _ _ _ hfn h2
    · obtain ⟨⟨_, _⟩, h2, hmk⟩ := Option.map_eq_some_iff.mp hf
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      exact hcl.testOp _ _ _ _ _ _ _ h2
  unfold tryTestFuse at h
  cases hdef : st.defs.find? t with
  | none => simp [hdef] at h
  | some df =>
    cases df with
    | andVarImm _ _ _ =>
      simp only [hdef] at h; split at h; · simp at h
      rcases orElse_eq_some h with h1 | h
      · exact tryTestMemVarScr_clean hcl h1
      rcases orElse_eq_some h with h1b | h2
      · exact tryTestGprZextScr_clean hcl h1b
      · obtain ⟨_, hk⟩ := tryArg_some h2; exact hemit hk
    | andVarVar _ _ _ =>
      simp only [hdef] at h; split at h; · simp at h
      rcases orElse_eq_some h with h1 | h
      · exact tryTestMemVarScr_clean hcl h1
      rcases orElse_eq_some h with h2 | h
      · exact tryTestMemVarScr_clean hcl h2
      rcases orElse_eq_some h with h3 | h
      · exact tryTestGprZextScr_clean hcl h3
      rcases orElse_eq_some h with h4 | h5
      · exact tryTestGprZextScr_clean hcl h4
      · obtain ⟨_, hk1⟩ := tryArg_some h5
        obtain ⟨_, hk2⟩ := tryArg_some hk1
        exact hemit hk2
    | _ => simp [hdef] at h

omit hcl in
private theorem cmpMemRes_fst {st : SymState I} {co : CmpOp} {w : Nat}
    {a b : SymArg} {pd : PDst I.Reg I.VReg I.Cond .bool} {d c : List I.Directive}
    {cl cl' : FlagMask} {fl : Option FlagFact} {ex : Option I.Cond}
    (h : cmpMemRes I st co w a b pd d cl = (c, cl', fl, ex)) : d = c := by
  unfold cmpMemRes at h; split at h <;> (simp only [Prod.mk.injEq] at h; exact h.1)

private theorem cmpOpScr_clean {scr : List (I.Reg × BitVec 64)} {vh : VariantHint} {co : CmpOp}
    {w : Nat} {pa pb : PArg I.Reg I.VReg I.Cond (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    (h : cmpOpScr I scr vh co w pa pb pd = some (c, cl, scrOut)) : NoLab I c := by
  unfold cmpOpScr at h
  cases hfn : I.gpr.opScr? with
  | some fn =>
    rw [hfn] at h; exact hcl.opScr fn _ _ _ _ _ _ _ _ hfn h
  | none =>
    rw [hfn] at h; dsimp only at h
    obtain ⟨⟨_, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp h
    cases he; exact hcl.op _ _ _ _ _ _ hop

private theorem tryWidenZextCmp_clean {st : SymState I} {vh : VariantHint} {co : CmpOp}
    {w : Nat} {a b : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {fl : Option FlagFact} {ex : Option I.Cond}
    {iz : Bool} {scrOut : List (I.Reg × BitVec 64)}
    (h : tryWidenZextCmp I st vh co w a b pd = some (c, cl, fl, ex, iz, scrOut)) :
    NoLab I c := by
  unfold tryWidenZextCmp at h; split at h; · simp at h
  obtain ⟨⟨_, _⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he; rw [← he.1]; exact cmpOpScr_clean hcl hop

private theorem shiftCmpGo_clean {st : SymState I} {co : CmpOp} {w x y : Nat}
    {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask} {ls : Bool}
    (h : shiftCmpGo I st co w x y pd = some (c, cl, ls)) : NoLab I c := by
  unfold shiftCmpGo at h
  rcases orElse_eq_some h with h' | h' <;>
  · obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨⟨_, _⟩, hsc, he⟩ := Option.map_eq_some_iff.mp h'
    rcases he with ⟨rfl, rfl, rfl⟩; exact hcl.shiftCmp _ _ _ _ _ _ _ _ _ _ hsc

private theorem tryExtCmp_clean {st : SymState I} {vh : VariantHint} {co : CmpOp} {w t : Nat}
    {ci : BitVec w} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryExtCmp I st vh co w t ci pd = some (c, cl, fl, ex, iz, scrOut, saOut)) :
    NoLab I c := by
  unfold tryExtCmp at h
  cases hdef : st.defs.find? t with
  | none => simp [hdef] at h
  | some df =>
    cases df with
    | sextVar mw _ x | zextVar mw _ x =>
      simp only [hdef] at h; split at h; · simp at h
      rcases orElse_eq_some h with h1 | h2
      · cases hmd : st.memDefs.find? x with
        | none => simp [hmd] at h1
        | some p =>
          rcases p with ⟨tm, addr⟩
          cases tm with
          | bits _ =>
            simp only [hmd] at h1; split at h1 <;> try (simp at h1; done)
            obtain ⟨⟨c0, cl0, _, _⟩, hk, he⟩ := Option.map_eq_some_iff.mp h1
            simp only [Prod.mk.injEq] at he
            have hce : c0 = c := by rw [← he.1]; exact cmpMemRes_fst rfl
            rw [← hce]
            rcases orElse_eq_some hk with h1' | hk
            · obtain ⟨fn, hfn, ha⟩ := Option.bind_eq_some_iff.mp h1'
              obtain ⟨_, hcm⟩ := tryAddr_some ha
              exact hcl.cmpMemAddrScr _ _ _ _ _ _ _ _ _ _ _ _ hfn hcm
            rcases orElse_eq_some hk with h1' | hk
            · obtain ⟨fn, hfn, hz⟩ := Option.bind_eq_some_iff.mp h1'
              obtain ⟨_, _, _, _, hcm⟩ := tryAddrZext_some hz
              exact hcl.cmpMemZextIdxAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfn hcm
            obtain ⟨⟨_, _⟩, hfb, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hk
            rcases orElse_eq_some hfb with ha | hz
            · obtain ⟨_, hcm⟩ := tryAddr_some ha; exact hcl.cmpMem _ _ _ _ _ _ _ hcm
            · obtain ⟨_, _, _, _, hcm⟩ := tryAddrZext_some hz
              exact hcl.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ hcm
          | _ => simp [hmd] at h1
      · split at h2 <;> try (simp at h2; done)
        rcases orElse_eq_some h2 with hwz | h2
        · obtain ⟨⟨_, _, _, _, _, _⟩, hwz', he⟩ := Option.map_eq_some_iff.mp hwz
          simp only [Prod.mk.injEq] at he; rw [← he.1]; exact tryWidenZextCmp_clean hcl hwz'
        · obtain ⟨_, hk⟩ := tryGpr_some h2
          obtain ⟨⟨_, _, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp hk
          simp only [Prod.mk.injEq] at he; rw [← he.1]; exact cmpOpScr_clean hcl hop
    | _ => simp [hdef] at h

private theorem tryExtCmp2_clean {st : SymState I} {vh : VariantHint} {co : CmpOp}
    {w tx ty : Nat} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryExtCmp2 I st vh co w tx ty pd = some (c, cl, fl, ex, iz, scrOut, saOut)) :
    NoLab I c := by
  unfold tryExtCmp2 at h
  cases hdx : st.defs.find? tx with
  | none => simp [hdx] at h
  | some dfx =>
    cases hdy : st.defs.find? ty with
    | none => simp [hdx, hdy] at h
    | some dfy =>
      rw [hdx, hdy] at h
      cases dfx <;> cases dfy <;>
        first
        | (simp at h; done)
        | (dsimp only at h; split at h; · simp at h
           rcases orElse_eq_some h with h1 | h2
           · obtain ⟨⟨c0, _, _, _⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp h1
             simp only [Prod.mk.injEq] at hmap
             have hce : c0 = c := by rw [← hmap.1]; exact cmpMemRes_fst rfl
             subst hce; exact tryCmpMemVarAddrScr_clean hcl hcmv
           rcases orElse_eq_some h2 with h1 | h2
           · obtain ⟨⟨c0, _, _, _⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp h1
             simp only [Prod.mk.injEq] at hmap
             have hce : c0 = c := by rw [← hmap.1]; exact cmpMemRes_fst rfl
             subst hce; exact tryCmpMemVarAddrScr_clean hcl hcmv
           split at h2
           · rcases orElse_eq_some h2 with hwz | h2
             · obtain ⟨⟨_, _, _, _, _, _⟩, hwz', he⟩ := Option.map_eq_some_iff.mp hwz
               simp only [Prod.mk.injEq] at he; rw [← he.1]; exact tryWidenZextCmp_clean hcl hwz'
             · obtain ⟨_, hk⟩ := tryGpr_some h2
               obtain ⟨_, hk2⟩ := tryGpr_some hk
               obtain ⟨⟨_, _, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp hk2
               simp only [Prod.mk.injEq] at he; rw [← he.1]; exact cmpOpScr_clean hcl hop
           · simp at h2)

private theorem tryFuseCmp_clean {st : SymState I} {vh : VariantHint} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {c : List I.Directive} {cl : FlagMask} {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryFuseCmp I st vh code args dsts = some (c, cl, fl, ex, iz, scrOut, saOut)) :
    NoLab I c := by
  cases code with
  | cmp _ ty mty _ =>
    cases ty with
    | bits _ =>
      cases mty with
      | bool =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
        unfold tryFuseCmp at h; dsimp only at h
        split at h; · simp at h
        rcases orElse_eq_some h with ht | h
        · split at ht
          · obtain ⟨⟨_, _, _⟩, ht', he⟩ := Option.map_eq_some_iff.mp ht
            simp only [Prod.mk.injEq] at he; rw [← he.1]
            cases a with
            | var _ =>
              cases b with
              | imm _ =>
                dsimp only at ht'
                split at ht' <;> first | exact tryTestFuse_clean hcl ht' | simp at ht'
              | var _ => simp at ht'
            | imm _ =>
              cases b with
              | var _ =>
                dsimp only at ht'
                split at ht' <;> first | exact tryTestFuse_clean hcl ht' | simp at ht'
              | imm _ => simp at ht'
          · simp at ht
        rcases orElse_eq_some h with he | hm
        · cases a <;> cases b <;>
            first | exact tryExtCmp_clean hcl he | exact tryExtCmp2_clean hcl he | simp at he
        · rcases orElse_eq_some hm with hm | hsw
          · rcases orElse_eq_some hm with hm' | hm' <;>
            · cases a <;> cases b <;> try (simp at hm'; done)
              all_goals
                obtain ⟨⟨c0, _, _, _⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp hm'
                simp only [Prod.mk.injEq] at hmap
                have hce : c0 = c := by
                  rw [← hmap.1]; split <;> first | exact cmpMemRes_fst rfl | rfl
                subst hce; exact tryCmpMemVarAddrScr_clean hcl hcmv
          · rcases orElse_eq_some hsw with hs | hwz
            · cases a <;> cases b <;> try (simp at hs; done)
              obtain ⟨⟨_, _, _⟩, hgo, he⟩ := Option.map_eq_some_iff.mp hs
              simp only [Prod.mk.injEq] at he; rw [← he.1]
              exact shiftCmpGo_clean hcl hgo
            · rcases orElse_eq_some hwz with hwz | hxf
              · obtain ⟨⟨_, _, _, _, _, _⟩, hwz', he⟩ := Option.map_eq_some_iff.mp hwz
                simp only [Prod.mk.injEq] at he; rw [← he.1]
                exact tryWidenZextCmp_clean hcl hwz'
              · obtain ⟨⟨_, _, _⟩, hxf', he⟩ := Option.map_eq_some_iff.mp hxf
                simp only [Prod.mk.injEq] at he; rw [← he.1]
                exact tryExtFuseCmp_clean hcl hxf'
      | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem tryLoadSext_clean {st : SymState I} {vh : VariantHint} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {c : List I.Directive} {cl : FlagMask}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryLoadSext I st vh code args dsts = some (c, cl, scrOut, saOut)) : NoLab I c := by
  cases code <;> try (cases h; done)
  rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
  cases a with
  | imm _ => cases h
  | var x =>
    cases d0 with
    | vec _ => cases h
    | gpr rd =>
      dsimp only [tryLoadSext] at h
      cases hmd : st.memDefs.find? x with
      | none => simp [hmd] at h
      | some p =>
        rcases p with ⟨tm, addr⟩
        cases tm with
        | bits w' =>
          simp only [hmd] at h
          split at h
          · rcases orElse_eq_some h with h1 | h
            · obtain ⟨fn, hfn, ha⟩ := Option.bind_eq_some_iff.mp h1
              obtain ⟨_, h2⟩ := tryAddr_some ha
              exact hcl.loadSextAddrScr _ _ _ _ _ _ _ _ _ _ _ hfn h2
            rcases orElse_eq_some h with h1 | hfb
            · obtain ⟨fn, hfn, hz⟩ := Option.bind_eq_some_iff.mp h1
              obtain ⟨_, _, _, _, h2⟩ := tryAddrZext_some hz
              exact hcl.loadSextZextIdxAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfn h2
            · obtain ⟨⟨_, _⟩, h1, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hfb
              rcases orElse_eq_some h1 with h1 | h1
              · obtain ⟨_, h2⟩ := tryAddr_some h1; exact hcl.loadSext _ _ _ _ _ _ h2
              · obtain ⟨_, _, _, _, h2⟩ := tryAddrZext_some h1
                exact hcl.loadSextZextIdx _ _ _ _ _ _ _ _ _ h2
          · simp at h
        | _ => simp [hmd] at h

private theorem tryTestSlot_clean {h' : I.Hints} {st : SymState I} {neg : Bool} {n t : Nat}
    {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    (h : tryTestSlot I h' st neg n t pd = some (c, cl)) : NoLab I c := by
  unfold tryTestSlot at h
  split at h; · simp at h
  cases hdef : st.defs.find? t with
  | none => simp [hdef] at h
  | some df =>
    cases df with
    | andVarImm _ _ _ =>
      simp only [hdef] at h
      split at h
      · obtain ⟨_, _, hk⟩ := Option.bind_eq_some_iff.mp h
        exact hcl.testMem _ _ _ _ _ _ _ hk
      · simp at h
    | andVarVar _ _ _ =>
      simp only [hdef] at h
      split at h
      · rcases orElse_eq_some h with h1 | h1 <;>
          (obtain ⟨_, _, hk⟩ := Option.bind_eq_some_iff.mp h1;
           obtain ⟨_, hk'⟩ := tryArg_some hk; exact hcl.testMem _ _ _ _ _ _ _ hk')
      · simp at h
    | _ => simp [hdef] at h

private theorem tryExtSlot_clean {h' : I.Hints} {st : SymState I} {co : CmpOp} {n t : Nat}
    {ci : BitVec n} {pd : PDst I.Reg I.VReg I.Cond .bool} {c : List I.Directive} {cl : FlagMask}
    (h : tryExtSlot I h' st co n t ci pd = some (c, cl)) : NoLab I c := by
  unfold tryExtSlot at h
  cases hdef : st.defs.find? t with
  | none => simp [hdef] at h
  | some df =>
    cases df with
    | sextVar _ _ _ | zextVar _ _ _ =>
      simp only [hdef] at h
      split at h
      · obtain ⟨_, _, hk⟩ := Option.bind_eq_some_iff.mp h
        exact hcl.cmpMem _ _ _ _ _ _ _ hk
      · simp at h
    | _ => simp [hdef] at h

private theorem trySlotOp_clean {h' : I.Hints} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {c : List I.Directive} {cl : FlagMask} {iz z : Bool} {fl : Option FlagFact} {ex : Option I.Cond}
    (h : trySlotOp I h' st code args dsts = some (c, cl, iz, z, fl, ex)) : NoLab I c := by
  cases code with
  | cmp _ ty mty _ =>
    cases ty with
    | bits _ =>
      cases mty with
      | bool =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
        unfold trySlotOp at h; dsimp only at h
        split at h; · simp at h
        obtain ⟨⟨c1, cl1, fl1, ex1, iz1⟩, hs, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rcases orElse_eq_some hs with ht | hs
        · split at ht
          · obtain ⟨⟨_, _, _⟩, ht', he⟩ := Option.map_eq_some_iff.mp ht
            simp only [Prod.mk.injEq] at he; rw [← he.1]
            cases a with
            | var _ =>
              cases b with
              | imm _ =>
                dsimp only at ht'
                split at ht' <;> first | exact tryTestSlot_clean hcl ht' | simp at ht'
              | var _ => simp at ht'
            | imm _ =>
              cases b with
              | var _ =>
                dsimp only at ht'
                split at ht' <;> first | exact tryTestSlot_clean hcl ht' | simp at ht'
              | imm _ => simp at ht'
          · simp at ht
        rcases orElse_eq_some hs with he' | hm
        · cases a <;> cases b <;> try (simp at he'; done)
          all_goals
            obtain ⟨⟨_, _⟩, he'', hmap⟩ := Option.map_eq_some_iff.mp he'
            simp only [extCmpMemRes, Prod.mk.injEq] at hmap; rw [← hmap.1]
            exact tryExtSlot_clean hcl he''
        · split at hm; · simp at hm
          rcases orElse_eq_some hm with h' | h' <;>
          · cases a <;> cases b <;> try (simp at h'; done)
            all_goals
              obtain ⟨_, _, hk⟩ := Option.bind_eq_some_iff.mp h'
              obtain ⟨_, hk'⟩ := tryArg_some hk
              obtain ⟨⟨c0, _⟩, hcm, hmap⟩ := Option.map_eq_some_iff.mp hk'
              simp only [Prod.mk.injEq] at hmap
              have hce : c0 = c1 := by
                rw [← hmap.1]; split <;> first | exact cmpMemRes_fst rfl | rfl
              subst hce; exact hcl.cmpMem _ _ _ _ _ _ _ hcm
      | _ => cases h
    | _ => cases h
  | add ty | sub ty | mul ty | and ty | or ty | xor ty =>
    cases ty with
    | bits _ =>
      rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases d0 with
      | vec _ => cases h
      | gpr _ =>
        unfold trySlotOp tryAluSlot at h; dsimp only at h
        split at h; · simp at h
        obtain ⟨⟨_, _, _⟩, hs, he⟩ := Option.map_eq_some_iff.mp h; cases he
        obtain ⟨⟨_, _⟩, hs', he0⟩ := Option.map_eq_some_iff.mp hs; cases he0
        rcases orElse_eq_some hs' with h1 | h2
        · cases a <;> try simp at h1
          obtain ⟨_, _, hk⟩ := Option.bind_eq_some_iff.mp h1
          obtain ⟨_, hk'⟩ := tryArg_some hk; exact hcl.aluMem _ _ _ _ _ _ _ _ hk'
        · cases b <;> try simp at h2
          obtain ⟨_, _, hk⟩ := Option.bind_eq_some_iff.mp h2
          obtain ⟨_, hk'⟩ := tryArg_some hk; exact hcl.aluMem _ _ _ _ _ _ _ _ hk'
    | _ => cases h
  | _ => cases h

private theorem tryLeaArith_clean {st : SymState I} {sig : List Ty}
    {args : Tup (Arg VNat) sig} {c : List I.Directive} {cl : FlagMask} {z : Bool}
    {sa : Option (ScrAddr I.Reg)} :
    ∀ {ts : List Ty} {code : OpCode sig ts} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts},
    tryLeaArith I st code args dsts = some (c, cl, z, sa) → NoLab I c
  | [.bits w], _, (.gpr _, ()), htl => by
    unfold tryLeaArith at htl; dsimp only at htl
    generalize (Nat.beq w 64 && I.gpr.addrCse && _) = skip at htl
    cases skip
    case true => simp at htl
    case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at htl
    rcases orElse_eq_some htl with htl | hsa
    case inr =>
      rcases orElse_eq_some hsa with hsa | hbfi
      · obtain ⟨⟨_, _, _⟩, hsa', heq⟩ := Option.map_eq_some_iff.mp hsa; cases heq
        exact tryShiftAlu_clean hcl hsa'
      rcases orElse_eq_some hbfi with hbf | hsi
      · obtain ⟨⟨_, _, _⟩, hbf', heq⟩ := Option.map_eq_some_iff.mp hbf; cases heq
        exact tryBitfieldArith_clean hcl hbf'
      · obtain ⟨⟨_, _, _⟩, hsi', heq⟩ := Option.map_eq_some_iff.mp hsi; cases heq
        exact tryShiftInvAlu_clean hcl hsi'
    rcases orElse_eq_some htl with htl | hzext
    · obtain ⟨_, -, htl⟩ := Option.bind_eq_some_iff.mp htl
      obtain ⟨_, -, htl⟩ := Option.bind_eq_some_iff.mp htl
      obtain ⟨_, -, htl⟩ := Option.bind_eq_some_iff.mp htl
      cases hfn : I.gpr.leaArithScr? with
      | some fn =>
        rw [hfn] at htl; dsimp only at htl
        obtain ⟨⟨_, _, _⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp htl; cases heq
        exact hcl.leaArithScr fn _ _ _ _ _ _ _ _ _ _ hfn hlea
      | none =>
        rw [hfn] at htl; dsimp only at htl
        obtain ⟨⟨_, _⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp htl; cases heq
        exact hcl.leaArith _ _ _ _ _ _ _ _ hlea
    · by_cases h64 : w = 64
      · subst h64; dsimp only [tryLeaArithZext] at hzext
        obtain ⟨_, -, hzext⟩ := Option.bind_eq_some_iff.mp hzext
        obtain ⟨_, -, hzext⟩ := Option.bind_eq_some_iff.mp hzext
        obtain ⟨_, -, hzext⟩ := Option.bind_eq_some_iff.mp hzext
        cases hfn : I.gpr.leaArithZextScr? with
        | some fn =>
          rw [hfn] at hzext; dsimp only at hzext
          obtain ⟨⟨_, _, _⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hzext; cases heq
          exact hcl.leaArithZextScr fn _ _ _ _ _ _ _ _ _ hfn hlea
        | none =>
          rw [hfn] at hzext; dsimp only at hzext
          obtain ⟨⟨_, _⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hzext; cases heq
          exact hcl.leaArithZext _ _ _ _ _ _ _ hlea
      · simp only [tryLeaArithZext] at hzext; split at hzext <;> simp_all
  | [], _, _, htl | .bool :: [], _, _, htl | .float _ :: [], _, _, htl
  | .pair _ _ :: [], _, _, htl | .bits _ :: [], _, (.vec _, ()), htl => by
    dsimp only [tryLeaArith] at htl; cases htl
  | t0 :: _ :: _, _, _, htl => by
    cases t0 <;> (dsimp only [tryLeaArith] at htl; cases htl)

private theorem tryReuseFlagCmp_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    {fl : Option FlagFact} {ex : Option I.Cond} {iz : Bool} {scr : List (I.Reg × BitVec 64)}
    {sa : Option (ScrAddr I.Reg)}
    (h : tryReuseFlagCmp I st code args dsts = some (c, cl, fl, ex, iz, scr, sa)) : NoLab I c := by
  dsimp only [tryReuseFlagCmp] at h
  cases hstf : st.flags with
  | none => rw [hstf] at h; cases h
  | some ff =>
    rw [hstf] at h
    cases ff; cases code <;> try (cases h; done)
    rename_i co ty mty hm
    cases ty <;> cases mty <;> try (cases h; done)
    rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    dsimp only at h
    obtain ⟨⟨_, _, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h; · simp at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases pd with
    | vec _ => simp at h
    | flag _ =>
      simp only at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact NoLab.nil
      · simp at h
    | gpr _ =>
      obtain ⟨⟨_, _, _, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he; rw [← he.1]; exact lowerOpAddrScr_clean hcl hop

private theorem trySelectExt_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : trySelectExt I st code args dsts = some (c, cl, z32)) : NoLab I c := by
  unfold trySelectExt at h
  cases hfns : I.gpr.selectExt? with
  | none => simp [hfns] at h
  | some fn =>
    rw [hfns] at h
    cases code <;> try (dsimp only at h; cases h; done)
    rename_i t
    rcases args with ⟨ca, aa, ba, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases t <;> try (dsimp only at h; cases h; done)
    cases d0 <;> try (dsimp only at h; cases h; done)
    rename_i w rd
    dsimp only at h; split at h; · simp at h
    have hgo : ∀ (opFirst : Bool) (baseArg opArg : Arg VNat (.bits w)),
        (match baseArg, asIncOrInv? st.defs w opArg with
         | .var xa, some (isInv, yb) =>
           (findGprFor I true st.regs (.var xa)).bind fun ra =>
             (findGprFor I true st.regs (.var yb)).bind fun rb =>
               tryArg I st [] .bool ca fun pc =>
                 (fn isInv w pc ra rb opFirst rd).map fun (dirs, cl0) =>
                   (dirs, cl0, Nat.beq w 32 && I.gpr.zeroUpper32SelectExt)
         | _, _ => none) = some (c, cl, z32) → NoLab I c := by
      intro opFirst baseArg opArg hg
      cases baseArg with
      | imm _ => simp at hg
      | var xa =>
        cases hai : asIncOrInv? st.defs w opArg with
        | none => simp [hai] at hg
        | some p =>
          rcases p with ⟨isInv, yb⟩; simp only [hai] at hg
          obtain ⟨_, -, hg⟩ := Option.bind_eq_some_iff.mp hg
          obtain ⟨_, -, hg⟩ := Option.bind_eq_some_iff.mp hg
          obtain ⟨_, hk⟩ := tryArg_some hg
          obtain ⟨⟨_, _⟩, hs, he⟩ := Option.map_eq_some_iff.mp hk; cases he
          exact hcl.selectExt fn _ _ _ _ _ _ _ _ _ hfns hs
    rcases orElse_eq_some h with h1 | h2
    · exact hgo false aa ba h1
    · exact hgo true ba aa h2

private theorem trySelectNeg_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : trySelectNeg I st code args dsts = some (c, cl, z32)) : NoLab I c := by
  unfold trySelectNeg at h
  have h' := orElse_eq_some h; clear h
  rcases h' with h | hext
  case inr => exact trySelectExt_clean hcl hext
  cases hfns : I.gpr.selectNeg? with
  | none => simp [hfns] at h
  | some fn =>
    rw [hfns] at h
    cases code <;> try (dsimp only at h; cases h; done)
    rename_i t
    rcases args with ⟨ca, aa, ba, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases t <;> try (dsimp only at h; cases h; done)
    cases d0 <;> try (dsimp only at h; cases h; done)
    dsimp only at h; split at h; · simp at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hk⟩ := tryArg_some h
    obtain ⟨⟨_, _⟩, hs, he'⟩ := Option.map_eq_some_iff.mp hk; cases he'
    exact hcl.selectNeg _ _ _ _ _ _ _ _ hfns hs

private theorem trySelectBitMask_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    {scrOut : List (I.Reg × BitVec 64)}
    (h : trySelectBitMask I st code args dsts = some (c, cl, z32, scrOut)) : NoLab I c := by
  unfold trySelectBitMask at h
  have h' := orElse_eq_some h; clear h
  rcases h' with hsbfx | h
  case inl => exact trySelectBitMaskSbfx_clean hcl hsbfx
  split at h; · simp at h
  cases hop : I.gpr.opScr? with
  | none => simp [hop] at h
  | some opScr =>
    rw [hop] at h
    cases code <;> try (dsimp only at h; cases h; done)
    rename_i t; cases t <;> try (dsimp only at h; cases h; done)
    rcases args with ⟨ca, aa, ba, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases ca <;> try (dsimp only at h; cases h; done)
    cases aa <;> try (dsimp only at h; cases h; done)
    cases ba <;> try (dsimp only at h; cases h; done)
    cases d0 <;> try (dsimp only at h; cases h; done)
    rename_i b _ _ _
    dsimp only at h; split at h; · simp at h
    split at h; · simp at h
    obtain ⟨⟨_, orOne⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases hdef : st.defs.find? b with
    | none => simp [hdef] at h
    | some df =>
      cases df <;> try (simp [hdef] at h; done)
      simp only [hdef] at h; split at h; · simp at h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
      split at h; · simp at h
      obtain ⟨⟨c1, _, _⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨c2, _, _⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
      have hc1 : NoLab I c1 := hcl.opScr opScr _ _ _ _ _ _ _ _ hop h1
      have hc2 : NoLab I c2 := by
        split at h2 <;> exact hcl.opScr opScr _ _ _ _ _ _ _ _ hop h2
      cases orOne with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, _, _⟩
        exact NoLab.append hc1 hc2
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨c3, _, _⟩, h3, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, _, _, _⟩
        exact NoLab.append (NoLab.append hc1 hc2) (hcl.opScr opScr _ _ _ _ _ _ _ _ hop h3)

private theorem tryAddCarry_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    (h : tryAddCarry I st code args dsts = some (c, cl)) : NoLab I c := by
  have hrun : ∀ (isSub : Bool) (x u : Nat) (rd : I.Reg),
      (if st.regs.any (fun (sa, _) => symArgEq sa (.var u)) then none
       else match st.defs.find? u with
         | some (.ofBoolVar 64 b) =>
           (findGprFor I true st.regs (.var x)).bind fun rx =>
             (I.gpr.condOfCmp? .ult).bind fun cUlt =>
               (I.gpr.condOfCmp? .uge).bind fun cUge =>
                 let cf? : Option (Bool × I.Cond) :=
                   if st.regs.any (fun (sa, rl) => symArgEq sa (.var b) && regLocEq rl (.flag cUlt))
                   then some (true, cUlt)
                   else if st.regs.any
                       (fun (sa, rl) => symArgEq sa (.var b) && regLocEq rl (.flag cUge))
                   then some (false, I.gpr.negCond cUge)
                   else none
                 cf?.bind fun (useCarry, cFlag) =>
                   let useSubb : Bool := isSub == useCarry
                   let immVal : BitVec 64 := if useCarry then 0#64 else ~~~0#64
                   if useSubb then
                     I.gpr.op (.subb 64) (.gpr rx, .imm immVal, .flag cFlag, ())
                       (.gpr rd, .flag cFlag, ()) .default
                   else
                     I.gpr.op (.addc 64) (.gpr rx, .imm immVal, .flag cFlag, ())
                       (.gpr rd, .flag cFlag, ()) .default
         | _ => none) = some (c, cl) → NoLab I c := by
    intro isSub x u rd hh
    split at hh; · simp at hh
    cases hdef : st.defs.find? u with
    | none => simp [hdef] at hh
    | some df =>
      cases df <;> try (simp [hdef] at hh; done)
      rename_i w b
      by_cases hw : w = 64
      · subst hw; simp only [hdef] at hh
        obtain ⟨_, -, hh⟩ := Option.bind_eq_some_iff.mp hh
        obtain ⟨_, -, hh⟩ := Option.bind_eq_some_iff.mp hh
        obtain ⟨_, -, hh⟩ := Option.bind_eq_some_iff.mp hh
        obtain ⟨⟨_, _⟩, -, hh⟩ := Option.bind_eq_some_iff.mp hh
        dsimp only at hh; split at hh <;> exact hcl.op _ _ _ _ _ _ hh
      · cases w <;> simp [hdef, hw] at hh
  unfold tryAddCarry at h
  split at h; · simp at h
  cases code <;> try (dsimp only at h; cases h; done)
  · rename_i t; cases t <;> try (dsimp only at h; cases h; done)
    rename_i n; by_cases hn : n = 64
    · subst hn; rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a <;> cases b <;> cases d0 <;> try (dsimp only at h; cases h; done)
      rcases orElse_eq_some h with h1 | h2
      · exact hrun false _ _ _ h1
      · exact hrun false _ _ _ h2
    · cases n <;> simp [hn] at h
  · rename_i t; cases t <;> try (dsimp only at h; cases h; done)
    rename_i n; by_cases hn : n = 64
    · subst hn; rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a <;> cases b <;> cases d0 <;> try (dsimp only at h; cases h; done)
      exact hrun true _ _ _ h
    · cases n <;> simp [hn] at h

private theorem emitLea2Mul_clean {w : Nat} {rx : I.Reg} {sc1 sc2 : AddrScale}
    {rb? : Option I.Reg} {disp : Int64} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : emitLea2Mul I w rx sc1 sc2 rb? disp rd = some (c, cl, z32)) : NoLab I c := by
  have hite : ∀ {b : Bool} {α : Type} {x : Option α} {y : α},
      (if b then none else x) = some y → x = some y := by
    intro b _ _ _ hh; cases b <;> simp_all
  unfold emitLea2Mul at h
  dsimp only at h
  replace h := hite h
  obtain ⟨⟨c1, cl1⟩, hl1, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  replace h := hite h
  obtain ⟨⟨c2, cl2⟩, hl2, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  replace h := hite h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  have hn1 : NoLab I c1 := hcl.leaArith _ _ _ _ _ _ _ _ hl1
  have hn2 : NoLab I c2 := by
    cases rb? with
    | some _ => exact hcl.leaArith _ _ _ _ _ _ _ _ hl2
    | none =>
      dsimp only at hl2
      by_cases hs2 : (sc2 == AddrScale.s2) = true <;>
        simp only [hs2, ↓reduceIte] at hl2 <;>
        exact hcl.leaArith _ _ _ _ _ _ _ _ hl2
  intro l hl
  exact (List.mem_append.mp hl).elim (hn1 l) (hn2 l)

private theorem tryMulLea_clean {st : SymState I} {w : Nat} {sig : List Ty}
    {code : OpCode sig [Ty.bits w]} {args : Tup (Arg VNat) sig} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : tryMulLea I st w code args rd = some (c, cl, z32)) : NoLab I c := by
  have goVV_clean : ∀ {mVar yVar : Nat},
      (match st.defs.find? mVar with
       | some (.mulVarImm w' x c64) =>
         if !Nat.beq w' w then none
         else if (findGprFor I true st.regs (.var mVar)).isSome then none
         else
           (mulLea2Scales? w c64).bind fun (sc1, sc2) =>
             (findGprFor I true st.regs (.var x)).bind fun rx =>
               ((findGprFor I true st.regs (.var yVar)).bind fun ry =>
                 emitLea2Mul I w rx sc1 sc2 (some ry) 0 rd) <|>
               ((asAddImmDisp? st.defs w yVar).bind fun (bVar, disp) =>
                 (findGprFor I true st.regs (.var bVar)).bind fun rb =>
                   emitLea2Mul I w rx sc1 sc2 (some rb) disp rd)
       | _ => none) = some (c, cl, z32) → NoLab I c := by
    intro mVar yVar hgo
    cases hdef : st.defs.find? mVar with
    | none => simp [hdef] at hgo
    | some df =>
      cases df with
      | mulVarImm _ _ _ =>
        simp only [hdef] at hgo
        split at hgo; · simp at hgo
        split at hgo; · simp at hgo
        obtain ⟨⟨_, _⟩, -, hgo⟩ := Option.bind_eq_some_iff.mp hgo
        obtain ⟨_, -, hgo⟩ := Option.bind_eq_some_iff.mp hgo
        rcases orElse_eq_some hgo with h1 | h2
        · obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
          exact emitLea2Mul_clean hcl h1
        · obtain ⟨⟨_, _⟩, -, h2⟩ := Option.bind_eq_some_iff.mp h2
          obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.mp h2
          exact emitLea2Mul_clean hcl h2
      | _ => simp [hdef] at hgo
  have goVI_clean : ∀ {mVar : Nat} {disp : Int64},
      (match st.defs.find? mVar with
       | some (.mulVarImm w' x c64) =>
         if !Nat.beq w' w then none
         else if (findGprFor I true st.regs (.var mVar)).isSome then none
         else
           (findGprFor I true st.regs (.var x)).bind fun rx =>
             (if Nat.beq w 32 then
               (mulLea1Scale32? (c64.setWidth 32)).bind fun sc =>
                 (I.gpr.leaArith 32 (some rx) rx sc disp rd).bind fun (c, cl) =>
                   if Nat.beq c.length 1 then some (c, cl, I.gpr.zeroUpper32LeaArith) else none
              else none) <|>
             ((mulLea2Scales? w c64).bind fun (sc1, sc2) =>
               emitLea2Mul I w rx sc1 sc2 none disp rd)
       | _ => none) = some (c, cl, z32) → NoLab I c := by
    intro mVar disp hgo
    cases hdef : st.defs.find? mVar with
    | none => simp [hdef] at hgo
    | some df =>
      cases df with
      | mulVarImm _ _ _ =>
        simp only [hdef] at hgo
        split at hgo; · simp at hgo
        split at hgo; · simp at hgo
        obtain ⟨_, -, hgo⟩ := Option.bind_eq_some_iff.mp hgo
        rcases orElse_eq_some hgo with h1 | h2
        · by_cases hw32 : Nat.beq w 32 = true
          · simp only [hw32, ↓reduceIte] at h1
            obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
            obtain ⟨⟨c0, cl0⟩, hl, h1⟩ := Option.bind_eq_some_iff.mp h1
            dsimp only at h1
            by_cases hl1 : Nat.beq c0.length 1 = true
            · simp only [hl1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl⟩
              exact hcl.leaArith _ _ _ _ _ _ _ _ hl
            · simp [hl1] at h1
          · simp [hw32] at h1
        · obtain ⟨⟨_, _⟩, -, h2⟩ := Option.bind_eq_some_iff.mp h2
          exact emitLea2Mul_clean hcl h2
      | _ => simp [hdef] at hgo
  unfold tryMulLea at h
  cases code with
  | add _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases a with
    | var va =>
      cases b with
      | var vb => rcases orElse_eq_some h with h1 | h2; exact goVV_clean h1; exact goVV_clean h2
      | imm _ => exact goVI_clean h
    | imm _ =>
      cases b with
      | var _ => exact goVI_clean h
      | imm _ => dsimp only at h; cases h
  | sub _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases a with
    | var _ =>
      cases b with
      | imm _ => exact goVI_clean h
      | var _ => dsimp only at h; cases h
    | imm _ => dsimp only at h; cases h
  | _ => dsimp only at h; cases h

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
                 (fn w isSub rx ry ra rd).map fun (c, cl) =>
                   (c, cl, Nat.beq w 32 && I.gpr.zeroUpper32MulAdd)
         else none
       | _ => none) = some (c, cl, z32) → NoLab I c := by
    intro fn hfn w isSub mVar accVar rd hgo
    cases hdef : st.defs.find? mVar with
    | none => simp [hdef] at hgo
    | some df =>
      cases df with
      | mulVarVar _ _ _ =>
        simp only [hdef] at hgo; split at hgo <;> try (simp at hgo; done)
        obtain ⟨_, -, hgo⟩ := Option.bind_eq_some_iff.mp hgo
        obtain ⟨_, -, hgo⟩ := Option.bind_eq_some_iff.mp hgo
        obtain ⟨_, -, hgo⟩ := Option.bind_eq_some_iff.mp hgo
        obtain ⟨⟨_, _⟩, hm, he'⟩ := Option.map_eq_some_iff.mp hgo; cases he'
        exact hcl.mulAdd _ _ _ _ _ _ _ _ _ hfn hm
      | _ => simp [hdef] at hgo
  unfold tryMulAdd at h
  cases code with
  | add t =>
    cases t <;> try (dsimp only at h; cases h; done)
    rcases dsts with ⟨d0, ⟨⟩⟩
    cases d0 <;> try (dsimp only at h; cases h; done)
    dsimp only at h; split at h; · simp at h
    rcases orElse_eq_some h with hreg | hlea
    · cases hfn : I.gpr.mulAdd? with
      | none => simp [hfn] at hreg
      | some fn =>
        rw [hfn] at hreg
        rcases args with ⟨a, b, ⟨⟩⟩
        cases a <;> try (dsimp only at hreg; cases hreg; done)
        cases b <;> try (dsimp only at hreg; cases hreg; done)
        rcases orElse_eq_some hreg with h1 | h2
        · exact go_clean hfn h1
        · exact go_clean hfn h2
    · exact tryMulLea_clean hcl hlea
  | sub t =>
    cases t <;> try (dsimp only at h; cases h; done)
    rcases dsts with ⟨d0, ⟨⟩⟩
    cases d0 <;> try (dsimp only at h; cases h; done)
    dsimp only at h; split at h; · simp at h
    rcases orElse_eq_some h with hreg | hlea
    · cases hfn : I.gpr.mulAdd? with
      | none => simp [hfn] at hreg
      | some fn =>
        rw [hfn] at hreg
        rcases args with ⟨a, b, ⟨⟩⟩
        cases a <;> try (dsimp only at hreg; cases hreg; done)
        cases b <;> try (dsimp only at hreg; cases hreg; done)
        exact go_clean hfn hreg
    · exact tryMulLea_clean hcl hlea
  | _ => dsimp only at h; cases h

private theorem tryMoveZextOp?_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    {isZ z32 : Bool}
    (h : tryMoveZextOp? I st code args dsts = some (c, cl, isZ, z32)) : NoLab I c := by
  cases code with
  | zext _ _ | ofBool _ =>
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a <;> try (cases h; done)
    cases d0 <;> try (cases h; done)
    dsimp only [tryMoveZextOp?] at h; split at h <;> try (simp at h; done)
    obtain ⟨_, -, he'⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he'; rcases he' with ⟨rfl, -⟩
    exact hcl.mov _ _
  | copy t =>
    cases t <;> try (cases h; done)
    rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases a <;> try (cases h; done)
    cases d0 <;> try (cases h; done)
    dsimp only [tryMoveZextOp?] at h; split at h <;> try (simp at h; done)
    obtain ⟨_, -, he'⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he'; rcases he' with ⟨rfl, -⟩
    exact hcl.mov _ _
  | _ => cases h

private theorem tryAluMemSide_clean {st : SymState I} {w : Nat}
    {code : OpCode [.bits w, .bits w] [.bits w]} {a b : Arg VNat (.bits w)} {rd : I.Reg}
    {allowLhs : Bool} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : tryAluMemSide I st allowLhs w code a b rd = some (c, cl, z32)) : NoLab I c := by
  unfold tryAluMemSide at h
  split at h; · simp at h
  obtain ⟨⟨_, _⟩, hs, he1⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he1; rcases he1 with ⟨rfl, rfl, _⟩
  rcases orElse_eq_some hs with h1 | h2
  · cases allowLhs
    · simp at h1
    · cases a with
      | imm _ => simp at h1
      | var x =>
        cases hmd : st.memDefs.find? x with
        | none => simp [hmd] at h1
        | some p =>
          rcases p with ⟨pt, addr⟩; cases pt <;> simp [hmd] at h1
          obtain ⟨_, hk⟩ := tryAddr_some h1.2; obtain ⟨_, hk'⟩ := tryArg_some hk
          exact hcl.aluMem _ _ _ _ _ _ _ _ hk'
  · cases b with
    | imm _ => simp at h2
    | var y =>
      cases hmd : st.memDefs.find? y with
      | none => simp [hmd] at h2
      | some p =>
        rcases p with ⟨pt, addr⟩; cases pt <;> simp [hmd] at h2
        obtain ⟨_, hk⟩ := tryAddr_some h2.2; obtain ⟨_, hk'⟩ := tryArg_some hk
        exact hcl.aluMem _ _ _ _ _ _ _ _ hk'

private theorem tryAluMemVar_clean {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask} {z32 : Bool}
    (h : tryAluMemVar I st code args dsts = some (c, cl, z32)) : NoLab I c := by
  cases code <;> try (cases h; done)
  all_goals
    rename_i t; cases t <;> try (cases h; done)
    rcases args with ⟨a, b, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases d0 <;> try (cases h; done)
    exact tryAluMemSide_clean hcl h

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
    unfold carryOpZGo at hg
    obtain ⟨opZFn, hfn, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨pas, hk⟩ := pickPArgsCode_some hg
    rcases pas with ⟨pa, pb, pcin, ⟨⟩⟩; dsimp only at hk
    split at hk; · simp at hk
    obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨⟨_, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp hk; cases he
    exact hcl.opZ opZFn _ _ _ _ _ _ _ hfn hop
  cases code <;> try (dsimp only [tryCarryOpZ?] at h; cases h; done)
  · rcases args with ⟨a, b, cin, ⟨⟩⟩; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    exact hgo _ _ a b cin d0 d1 h
  · rcases args with ⟨a, b, bin, ⟨⟩⟩; rcases dsts with ⟨d0, d1, ⟨⟩⟩
    exact hgo _ _ a b bin d0 d1 h

private theorem lowerOpBody_clean {h : I.Hints} {nv ip : Nat} {st st' : SymState I} {ts : List Ty}
    {op : Op VNat ts} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive}
    (hl : lowerOpBody I h nv ip st op dsts = some (c, st')) :
    NoLab I c := by
  unfold lowerOpBody at hl
  dsimp only at hl
  split at hl
  · simp only [Option.some.injEq, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, -⟩; exact NoLab.nil
  cases hcz : tryCarryOpZ? I st (h.variant.getD ip .default) op.code op.args dsts with
  | some p =>
    rcases p with ⟨c0, cl0, rl0, rl1, z32?⟩
    rw [hcz] at hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, -⟩
    exact tryCarryOpZ?_clean hcl hcz
  | none =>
  rw [hcz] at hl; dsimp only at hl
  obtain ⟨⟨c', cl, iv, _iz, _z, _fl, _ex, _scr, _sa⟩, hp, he⟩ := Option.map_eq_some_iff.mp hl
  simp only [Prod.mk.injEq] at he
  have hce : c' = c := he.1; subst c'
  rcases orElse_eq_some hp with hreuse | hp
  · obtain ⟨⟨_, _, _, _, _, _, _⟩, hr, he⟩ := Option.map_eq_some_iff.mp hreuse; cases he
    rcases orElse_eq_some hr with hr | hr <;> exact tryReuseFlagCmp_clean hcl hr
  rcases orElse_eq_some hp with hfuse | hp
  · obtain ⟨⟨_, _, _, _, _, _, _⟩, hfc, he⟩ := Option.map_eq_some_iff.mp hfuse; cases he
    exact tryFuseCmp_clean hcl hfc
  rcases orElse_eq_some hp with hlx | hp
  · obtain ⟨⟨_, _, _, _⟩, hls, he⟩ := Option.map_eq_some_iff.mp hlx; cases he
    exact tryLoadSext_clean hcl hls
  rcases orElse_eq_some hp with hlt | hp
  · obtain ⟨⟨_, _, _, _, _, _⟩, hlt', he⟩ := Option.map_eq_some_iff.mp hlt; cases he
    exact tryLoadTrunc_clean hcl hlt'
  rcases orElse_eq_some hp with hlea | hp
  · obtain ⟨⟨_, _, _, _⟩, htl, he⟩ := Option.map_eq_some_iff.mp hlea; cases he
    exact tryLeaArith_clean hcl htl
  rcases orElse_eq_some hp with hzero | hp
  · obtain ⟨⟨_, _, _⟩, htz, he⟩ := Option.map_eq_some_iff.mp hzero; cases he
    exact tryMoviZero_clean hcl htz
  rcases orElse_eq_some hp with hsneg | hp
  · obtain ⟨⟨_, _, _⟩, hsn, he⟩ := Option.map_eq_some_iff.mp hsneg; cases he
    exact trySelectNeg_clean hcl hsn
  rcases orElse_eq_some hp with hsbm | hp
  · obtain ⟨⟨_, _, _, _⟩, hsb, he⟩ := Option.map_eq_some_iff.mp hsbm; cases he
    exact trySelectBitMask_clean hcl hsb
  rcases orElse_eq_some hp with hac | hp
  · obtain ⟨⟨_, _⟩, hac', he⟩ := Option.map_eq_some_iff.mp hac; cases he
    exact tryAddCarry_clean hcl hac'
  rcases orElse_eq_some hp with hmulA | hp
  · obtain ⟨⟨_, _, _⟩, hma, he⟩ := Option.map_eq_some_iff.mp hmulA; cases he
    exact tryMulAdd_clean hcl hma
  rcases orElse_eq_some hp with hmz | hp
  · obtain ⟨⟨_, _, _, _⟩, hmz', he⟩ := Option.map_eq_some_iff.mp hmz; cases he
    exact tryMoveZextOp?_clean hcl hmz'
  rcases orElse_eq_some hp with ham | hp
  · obtain ⟨⟨_, _, _⟩, ham', he⟩ := Option.map_eq_some_iff.mp ham; cases he
    exact tryAluMemVar_clean hcl ham'
  rcases orElse_eq_some hp with hp | hp
  · obtain ⟨pas, hk⟩ := pickPArgsCode_some hp
    have hv : ((I.vec.vop (normCmpOp op dsts).code pas dsts (h.variant.getD ip .default)).map
        fun x => (x.1, x.2, true, false, false, killFlags I x.2 st.flags, none, [], none)) =
        some (c, cl, iv, _iz, _z, _fl, _ex, _scr, _sa) → NoLab I c := fun hk => by
      obtain ⟨⟨_, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp hk; cases he
      exact hcl.vop _ _ _ _ _ _ hop
    split at hk
    · rcases orElse_eq_some hk with hk | hk
      · obtain ⟨⟨_, _, _, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp hk; cases he
        exact lowerOpAddrScr_clean hcl hop
      · exact hv hk
    · exact hv hk
  rcases orElse_eq_some hp with hrd | hp
  · obtain ⟨⟨_, _⟩, hrd', he⟩ := Option.map_eq_some_iff.mp hrd; cases he
    exact tryRematDirect_clean hcl hrd'
  rcases orElse_eq_some hp with hrc | hp
  · obtain ⟨⟨_, _⟩, hrc', he⟩ := Option.map_eq_some_iff.mp hrc; cases he
    exact tryRematCmpEqImm_clean hcl hrc'
  rcases orElse_eq_some hp with hra | hslot
  · obtain ⟨⟨_, _⟩, hra', he⟩ := Option.map_eq_some_iff.mp hra; cases he
    exact tryRematAdd64SameDst_clean hcl hra'
  · obtain ⟨⟨_, _, _, _, _, _⟩, hsl, he⟩ := Option.map_eq_some_iff.mp hslot; cases he
    exact trySlotOp_clean hcl hsl

theorem lowerOp_clean {h : I.Hints} {nv ip : Nat} {st st' : SymState I} {ts : List Ty}
    {op : Op VNat ts} {deferFuse mulHiOk : Bool} {c : List I.Directive}
    (hl : lowerOp I h nv ip st op deferFuse mulHiOk = some (c, st')) :
    NoLab I c := by
  unfold lowerOp at hl
  split at hl
  · rcases orElse_eq_some hl with h | h <;>
    · obtain ⟨df, -, rfl, -⟩ := Option.map_eq_some_iff.mp h; exact NoLab.nil
  split at hl
  · cases hd : recordDefC I.gpr.addrCse st.defs op.code op.args <;> simp [hd] at hl
    rcases hl with ⟨rfl, -⟩; exact NoLab.nil
  rcases orElse_eq_some hl with hmul | hl
  · split at hmul
    · obtain ⟨⟨_, _, _⟩, hm, rfl, -⟩ := Option.map_eq_some_iff.mp hmul
      exact tryMulHi_clean hcl hm
    · simp at hmul
  rcases orElse_eq_some hl with hl | hl <;>
  · obtain ⟨dsts, -, hl⟩ := Option.bind_eq_some_iff.mp hl
    rcases orElse_eq_some hl with hbody | hrem
    · exact lowerOpBody_clean hcl hbody
    · obtain ⟨_, -, hrem⟩ := Option.bind_eq_some_iff.mp hrem
      obtain ⟨_, -, hrem⟩ := List.exists_of_findSome?_eq_some hrem
      obtain ⟨cPre, hrm, hrem⟩ := Option.bind_eq_some_iff.mp hrem
      obtain ⟨⟨cOp, _⟩, hbody, he⟩ := Option.map_eq_some_iff.mp hrem
      simp only [Prod.mk.injEq] at he; rw [← he.1]
      exact (rematAddImm64_clean hcl hrm).append (lowerOpBody_clean hcl hbody)

theorem lowerLoad_clean {h : I.Hints} {nv ip : Nat} {st st' : SymState I} {t : Ty}
    {a : Arg VNat i64} {fz : Bool} {c : List I.Directive}
    (hl : lowerLoad I h nv ip st t a fz = some (c, st')) :
    NoLab I c := by
  unfold lowerLoad at hl
  split at hl
  · split at hl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, -⟩; exact NoLab.nil
    · simp at hl
  split at hl
  · split at hl; · simp at hl
    obtain ⟨⟨_, _, _, _⟩, hls, he⟩ := Option.map_eq_some_iff.mp hl; cases he
    exact lowerLoadAddrScr_clean hcl hls
  · obtain ⟨_, -, hl⟩ := Option.bind_eq_some_iff.mp hl
    split at hl; · simp at hl
    obtain ⟨⟨_, _⟩, hta, he⟩ := Option.map_eq_some_iff.mp hl; cases he
    obtain ⟨_, hk⟩ := tryAddr_some hta; exact hcl.vload _ _ _ _ _ hk
  · simp at hl

private theorem tryRmwHalf_clean {st : SymState I} {vh : VariantHint} {n x : Nat}
    {op : RmwOp} {other : Arg VNat (.bits n)} {a : Arg VNat i64} {c : List I.Directive}
    {clob : FlagMask} (h : tryRmwHalf I st vh n op x other a = some (c, clob)) : NoLab I c := by
  unfold tryRmwHalf at h
  cases hmd : st.memDefs.find? x with
  | none => simp [hmd] at h
  | some p =>
    rcases p with ⟨tm, loadAddr⟩
    cases tm with
    | bits m' =>
      simp only [hmd] at h
      split at h
      · obtain ⟨_, hk1⟩ := tryAddr_some h
        obtain ⟨_, hk2⟩ := tryAddr_some hk1
        split at hk2
        · obtain ⟨_, hk3⟩ := tryArg_some hk2
          exact hcl.rmwMem _ _ _ _ _ _ hk3
        · simp at hk2
      · simp at h
    | _ => simp [hmd] at h

private theorem tryRmwStore_clean {st : SymState I} {vh : VariantHint} {t : Ty}
    {v : Arg VNat t} {a : Arg VNat i64} {c : List I.Directive} {clob : FlagMask}
    (h : tryRmwStore I st vh t v a = some (c, clob)) : NoLab I c := by
  cases t <;> cases v <;> try (cases h; done)
  rename_i n y
  dsimp only [tryRmwStore] at h
  split at h; · simp at h
  cases hd : st.defs.find? y with
  | none => simp [hd] at h
  | some df0 =>
    cases df0 with
    | truncVar wWide n' b =>
      simp only [hd] at h
      split at h; · simp at h
      cases hda : st.defs.find? b with
      | none => simp [hda] at h
      | some dfa =>
        simp only [hda] at h
        obtain ⟨⟨op, x, rhs⟩, -, hk⟩ := Option.bind_eq_some_iff.mp h
        have tryZ_clean : ∀ {z : Nat} {other : Arg VNat (.bits wWide)},
            (match st.defs.find? z with
             | some (.zextVar m w' u) =>
               if Nat.beq m n && Nat.beq w' wWide then
                 tryRmwHalf I st vh n op u (truncArgBits n other) a
               else none
             | _ => none) = some (c, clob) → NoLab I c := by
          intro z other hz
          cases hdz : st.defs.find? z with
          | none => simp [hdz] at hz
          | some dfz => cases dfz with
            | zextVar _ _ _ =>
              simp only [hdz] at hz; split at hz <;> try (simp at hz; done)
              exact tryRmwHalf_clean hcl hz
            | _ => simp [hdz] at hz
        rcases orElse_eq_some hk with hk1 | hk2
        · exact tryZ_clean hk1
        · split at hk2
          · cases rhs with
            | imm _ => simp at hk2
            | var z2 => exact tryZ_clean hk2
          · simp at hk2
    | _ =>
      simp only [hd] at h
      obtain ⟨⟨op, x, rhs⟩, -, hk⟩ := Option.bind_eq_some_iff.mp h
      rcases orElse_eq_some hk with hk1 | hk2
      · exact tryRmwHalf_clean hcl hk1
      · split at hk2
        · cases rhs with
          | imm _ => simp at hk2
          | var z => exact tryRmwHalf_clean hcl hk2
        · simp at hk2

theorem lowerStore_clean {st st' : SymState I} {vh : VariantHint} {t : Ty} {v : Arg VNat t}
    {a : Arg VNat i64} {c : List I.Directive} (hl : lowerStore I st vh t v a = some (c, st')) :
    NoLab I c := by
  cases t with
  | pair x y | float _ =>
    simp only [lowerStore] at hl
    obtain ⟨⟨_, _⟩, hta, he⟩ := Option.map_eq_some_iff.mp hl; cases he
    obtain ⟨pa, hk⟩ := tryArg_some hta
    cases pa with
    | vec vs => obtain ⟨_, hk⟩ := tryAddr_some hk; exact hcl.vstore _ _ _ _ _ hk
    | gpr _ | imm _ => simp at hk
  | bool | bits _ =>
    simp only [lowerStore] at hl; split at hl; · simp at hl
    obtain ⟨⟨_, _, _⟩, hta, he⟩ := Option.map_eq_some_iff.mp hl; cases he
    rcases orElse_eq_some hta with hta | hrmw
    · obtain ⟨_, hk⟩ := tryArgPref_some hta
      exact lowerStoreAddrScr_clean hcl hk
    · obtain ⟨⟨_, _⟩, hr, he'⟩ := Option.map_eq_some_iff.mp hrmw; cases he'
      exact tryRmwStore_clean hcl hr

theorem fnPrologue_clean (h : I.Hints) (E : Ext) : NoLab I (fnPrologue I h E) := by
  unfold fnPrologue; split
  · exact NoLab.nil
  · exact hcl.prologue _

theorem fnEpilogue_clean (h : I.Hints) (E : Ext) : NoLab I (fnEpilogue I h E) := by
  unfold fnEpilogue; split
  · exact NoLab.nil
  · exact hcl.epilogue _

theorem fnPrologueSave_clean (h : I.Hints) (E : Ext) : NoLab I (fnPrologueSave I h E) := by
  unfold fnPrologueSave; split
  · exact NoLab.nil
  · cases hp : I.frame.enterFn? with
    | none => exact (hcl.prologue _).append (saveCs_clean hcl _ _)
    | some pro =>
      cases he : I.frame.leaveFn? with
      | none => exact (hcl.prologue _).append (saveCs_clean hcl _ _)
      | some _ => exact hcl.enterFn pro h.nslots h.saved hp

theorem fnRestoreEpilogue_clean (h : I.Hints) (E : Ext) : NoLab I (fnRestoreEpilogue I h E) := by
  unfold fnRestoreEpilogue; split
  · exact NoLab.nil
  · cases hp : I.frame.enterFn? with
    | none => exact (restoreCs_clean hcl _ _).append (hcl.epilogue _)
    | some _ =>
      cases he : I.frame.leaveFn? with
      | none => exact (restoreCs_clean hcl _ _).append (hcl.epilogue _)
      | some epi => exact hcl.leaveFn epi h.nslots h.saved he

omit hcl in
theorem lowerTail_spec {h : I.Hints} {E : Ext} {st : SymState I} {mc tail : List I.Directive}
    {ts : List Ty} {args : Tup (Arg VNat) ts} {locs : Tup (AbiReg I.Reg I.VReg) ts}
    {nv nl ip : Nat} {c : List I.Directive} {nv' nl' ip' : Nat}
    (hl : lowerTail I h E st mc tail args locs nv nl ip = .ok (c, nv', nl', ip')) :
    nv' = nv ∧ nl' = nl ∧ (LabelClean I → NoLab I mc → NoLab I tail → NoLab I c) := by
  unfold lowerTail at hl; repeat' (split at hl <;> try (simp at hl; done))
  simp only [Except.ok.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl, rfl, -⟩ := hl
  exact ⟨rfl, rfl, fun hcl hm ht => (((hm.append (shuffle_clean hcl ‹_›)).append
    (canonAbiCode_clean hcl _ _)).append (fnRestoreEpilogue_clean hcl h E)).append ht⟩

end Labels

section Labels2
variable {I : Isa}

/-! ### Structural label bounds for `lowerExpr`/`lowerBlocks` -/

theorem prepend_ok {pre : List I.Directive} {r : Res I} {c : List I.Directive} {nv nl ip : Nat}
    (h : prepend pre r = .ok (c, nv, nl, ip)) : ∃ c0, r = .ok (c0, nv, nl, ip) ∧ c = pre ++ c0 := by
  cases r with
  | error e => simp [prepend] at h
  | ok q =>
    obtain ⟨c0, a, b, d⟩ := q; simp only [prepend, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨c0, rfl, rfl⟩

theorem ite_cases {α : Type} {p : Prop} [Decidable p] {a b r : α} (h : (if p then a else b) = r) :
    a = r ∨ b = r := by
  by_cases hp : p <;> simp_all

theorem finishJnz_ok {rs : List Ty} {fn : Sym} {nl : Nat} {tgt : Option Nat}
    {b : Expr VNat LNat rs} {br c₁ c₂ : List I.Directive} {nv₂ nl₂ ip₂ : Nat}
    {c : List I.Directive} {nv' nl' ip' : Nat}
    (h : finishJnzBranch I fn nl tgt b br c₁ c₂ nv₂ nl₂ ip₂ = .ok (c, nv', nl', ip')) :
    nv' = nv₂ ∧ nl' = nl₂ ∧
      (c = br ++ c₁ ∨ c = br ++ c₁ ++ [I.frame.label (lname fn nl)] ++ c₂) := by
  unfold finishJnzBranch at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, -⟩ := h; simp)

/-- `jnz` code: `br ++ c₁ ++ [label nl] ++ c₂` with `c₁`, `c₂` in disjoint ranges above `nl`. -/
theorem LabOk.jnz (hcl : LabelClean I) {fn : Sym} {nl a b d : Nat} {br c₁ c₂ : List I.Directive}
    (hbr : NoLab I br) (hab : nl < a ∧ a ≤ b ∧ b ≤ d) (h₁ : LabOk I (lrange fn (nl + 1) b) c₁)
    (h₂ : LabOk I (lrange fn b d) c₂) {c : List I.Directive}
    (hc : c = br ++ c₁ ∨ c = br ++ c₁ ++ [I.frame.label (lname fn nl)] ++ c₂ ∨
      c = br ++ c₂ ∨ c = br ++ c₂ ++ [I.frame.label (lname fn nl)] ++ c₁) :
    LabOk I (lrange fn nl d) c := by
  have hl : LabOk I (lrange fn nl (nl + 1)) [I.frame.label (lname fn nl)] :=
    (LabOk.single hcl _).mono fun l hl => ⟨nl, Nat.le_refl _, Nat.lt_succ_self _, hl⟩
  have m : ∀ {x y l}, lrange fn x y l → nl ≤ x → y ≤ d → lrange fn nl d l :=
    fun h hx hy => lrange_mono h hx hy
  have three : ∀ {x y : List I.Directive} {S T : Sym → Prop}, LabOk I S x → LabOk I T y →
      (∀ l, S l → lrange fn (nl + 1) d l) → (∀ l, T l → lrange fn (nl + 1) d l) →
      (∀ l, S l → T l → False) → LabOk I (lrange fn nl d)
          (br ++ x ++ [I.frame.label (lname fn nl)] ++ y) := by
      intro x y S T hx hy hS hT hST
      refine (((hx.pre hbr).append (S := fun l => S l ∨ lrange fn nl (nl + 1) l) hl
        (fun l h1 h2 => lrange_disj (hS l h1) h2 (by omega)) (fun l h => h)).append hy
        (fun l h1 h2 => ?_) (fun l h => ?_))
      · exact h1.elim (fun h1 => hST l h1 h2) (fun h1 => lrange_disj h1 (hT l h2) (by omega))
      · rcases h with (h | h) | h
        · exact m (hS l h) (by omega) (Nat.le_refl _)
        · exact m h (Nat.le_refl _) (by omega)
        · exact m (hT l h) (by omega) (Nat.le_refl _)
  rcases hc with rfl | rfl | rfl | rfl
  · exact (h₁.pre hbr).mono fun l h => m h (by omega) (by omega)
  · exact three h₁ h₂ (fun l h => lrange_mono h (Nat.le_refl _) (by omega))
      (fun l h => lrange_mono h (by omega) (Nat.le_refl _)) (fun l h1 h2 =>
        lrange_disj h1 h2 (by omega))
  · exact (h₂.pre hbr).mono fun l h => m h (by omega) (by omega)
  · exact three h₂ h₁ (fun l h => lrange_mono h (by omega) (Nat.le_refl _))
      (fun l h => lrange_mono h (Nat.le_refl _) (by omega)) (fun l h1 h2 =>
        lrange_disj h1 h2 (by omega))

private theorem fuseJnzChoice_clean {I : Isa} {h : I.Hints} {fn : Sym} {nl ipT ipE : Nat}
    {rs : List Ty} {st1 : SymState I} {t e : Expr VNat LNat rs} {ft : Option Nat}
    {emit : Bool → Sym → Option (List I.Directive × FlagMask)} {fwd : Trie Nat}
    (hem : ∀ inv l c cl, emit inv l = some (c, cl) → NoLab I c)
    {inv : Bool} {tgt : Option Nat} {br : List I.Directive} {stBr : SymState I}
    (hf : fuseJnzChoice I h fn nl ipT ipE st1 t e ft emit fwd = some (inv, tgt, br, stBr)) :
    NoLab I br := by
  unfold fuseJnzChoice at hf
  obtain ⟨⟨brNl, clNl⟩, heNl, hm⟩ := Option.map_eq_some_iff.mp hf
  have hArm : ∀ {inv0 ip0} {arm0 : Expr VNat LNat rs} {j b s},
      threadFusedArm I h fn ip0 st1 (emit inv0) arm0 fwd = some (j, b, s) → NoLab I b := by
    intro inv0 ip0 arm0 j b s ha
    unfold threadFusedArm at ha
    split at ha
    · simp only [Option.bind_eq_some_iff] at ha
      obtain ⟨⟨b', c'⟩, h1, h2⟩ := ha
      split at h2
      · simp only [Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨-, rfl, -⟩ := h2; exact hem _ _ _ _ h1
      · simp at h2
    · simp at ha
  cases hfwd : threadFusedArm I h fn ipT st1 (emit false) t fwd <;>
    cases hinv : threadFusedArm I h fn ipE st1 (emit true) e fwd
  · rw [hfwd, hinv] at hm; cases hm; exact hem _ _ _ _ heNl
  · rw [hfwd, hinv] at hm; cases hm; exact hArm hinv
  · rw [hfwd, hinv] at hm; cases hm; exact hArm hfwd
  · rw [hfwd, hinv] at hm; dsimp only at hm
    split at hm <;> cases hm
    · exact hArm hinv
    · exact hArm hfwd

private theorem jnzSetup_clean (hcl : LabelClean I) {h : I.Hints} {fn : Sym} {nl ipT ipE : Nat}
    {rs : List Ty} {st1 : SymState I} {t e : Expr VNat LNat rs} {ft : Option Nat} {cond : JnzCond I}
    {fwd : Trie Nat} {inv : Bool} {tgt : Option Nat} {br : List I.Directive} {stBr : SymState I}
    (hj : jnzSetup I h fn nl ipT ipE st1 t e ft cond fwd = some (inv, tgt, br, stBr)) :
    NoLab I br := by
  cases cond with
  | flag cc =>
    simp only [jnzSetup, Option.some.injEq, Prod.mk.injEq] at hj
    cases hj.2.2.1; exact hcl.jcc _ _
  | gpr r =>
    dsimp only [jnzSetup] at hj
    cases hfn : I.gpr.jnzGprInv? with
    | none =>
      rw [hfn] at hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      cases hj.2.2.1; exact hcl.jnzGpr _ _
    | some jnzFn =>
      rw [hfn] at hj
      exact fuseJnzChoice_clean (fun inv l c cl he => by
        simp only [Option.some.injEq] at he
        have hc : c = (jnzFn r inv l).1 := (congrArg Prod.fst he).symm
        rw [hc]; exact hcl.jnzGprInv _ _ _ _ hfn) hj
  | slot idx =>
    simp only [jnzSetup, Option.bind_eq_some_iff] at hj
    obtain ⟨⟨_, _⟩, hjbr, hc⟩ := hj
    split at hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨-, -, rfl, -⟩ := hc; exact hcl.jnzMem _ _ _ _ _ hjbr
    · simp at hc
  | cmpZero co w r =>
    dsimp only [jnzSetup] at hj
    exact fuseJnzChoice_clean (fun _ _ _ _ he => hcl.cmpZeroJcc _ _ _ _ _ _ he) hj
  | cmpZeroMem co w x aa cc =>
    simp only [jnzSetup, Option.orElse_eq_orElse, Option.orElse_eq_or] at hj
    rcases Option.or_eq_some_iff.mp hj with hj | ⟨-, hj⟩
    · refine fuseJnzChoice_clean (fun _ _ _ _ he => ?_) hj
      obtain ⟨f, hf, he⟩ := Option.bind_eq_some_iff.mp he
      exact hcl.cmpZeroMemJcc _ _ _ _ _ _ _ hf he
    obtain ⟨⟨c0, cl0⟩, hcm, he⟩ := Option.map_eq_some_iff.mp hj
    simp only [finishCmpJnz, Prod.mk.injEq] at he; rw [← he.2.2.1]
    exact fun l hl => (List.mem_append.mp hl).elim
      (hcl.cmpMem _ _ _ _ _ _ _ hcm l) (hcl.jcc _ _ l)
  | cmpZeroMemZext co w x rb ri sc d cc =>
    simp only [jnzSetup, Option.orElse_eq_orElse, Option.orElse_eq_or] at hj
    rcases Option.or_eq_some_iff.mp hj with hj | ⟨-, hj⟩
    · refine fuseJnzChoice_clean (fun _ _ _ _ he => ?_) hj
      obtain ⟨f, hf, he⟩ := Option.bind_eq_some_iff.mp he
      exact hcl.cmpZeroMemZextIdxJcc _ _ _ _ _ _ _ _ _ _ hf he
    obtain ⟨⟨c0, cl0⟩, hcm, he⟩ := Option.map_eq_some_iff.mp hj
    simp only [finishCmpJnz, Prod.mk.injEq] at he; rw [← he.2.2.1]
    exact fun l hl => (List.mem_append.mp hl).elim
      (hcl.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ hcm l) (hcl.jcc _ _ l)
  | cmpZeroFlag co w x r cc =>
    simp only [jnzSetup] at hj
    obtain ⟨⟨c0, cl0⟩, hop, he⟩ := Option.map_eq_some_iff.mp hj
    simp only [finishCmpJnz, Prod.mk.injEq] at he; rw [← he.2.2.1]
    exact fun l hl => (List.mem_append.mp hl).elim
      (hcl.op _ _ _ _ _ _ hop l) (hcl.jcc _ _ l)
  | testImm neg w r mask =>
    dsimp only [jnzSetup] at hj
    exact fuseJnzChoice_clean (fun _ _ _ _ he => hcl.testJcc _ _ _ _ _ _ _ he) hj

private theorem ccmpStartCond_clean (hcl : LabelClean I) {cond : JnzCond I}
    {cc0 : I.Cond} {c0 : List I.Directive} {cl0 : FlagMask} {reqNonCb : Bool}
    (h : ccmpStartCond? I cond = some (cc0, c0, cl0, reqNonCb)) : NoLab I c0 := by
  cases cond <;> simp only [ccmpStartCond?] at h <;> try (cases h; done)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact NoLab.nil
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp h; cases he
    exact hcl.op _ _ _ _ _ _ hop
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp h; cases he
    exact hcl.op _ _ _ _ _ _ hop

private theorem ccmpStepArm_clean (hcl : LabelClean I) {rs : List Ty} {h : I.Hints}
    {ipJump : Nat} {st st1 : SymState I} {targetJ : Nat} {brCond dstCond : I.Cond}
    {coStep : CmpOp} {w : Nat} {a b : Arg VNat (.bits w)} {jumpArm : Expr VNat LNat rs}
    {c : List I.Directive} {isNonCb : Bool}
    (hs : ccmpStepArm? I h ipJump st targetJ brCond coStep a b jumpArm =
      some (c, st1, dstCond, isNonCb)) : NoLab I c := by
  unfold ccmpStepArm? at hs
  split at hs; · simp at hs
  obtain ⟨⟨d0, c0, cl0, ncb0⟩, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
  dsimp only at hs; split at hs <;> simp at hs
  rcases hs with ⟨_, rfl, _, rfl, rfl⟩
  unfold ccmpPickStep at hp
  obtain ⟨ccmpFn, hccmp, hp⟩ := Option.bind_eq_some_iff.mp hp
  split at hp
  · obtain ⟨_, hp⟩ := tryArg_some hp
    obtain ⟨_, hp⟩ := tryArg_some hp
    obtain ⟨⟨_, _, _⟩, hc, he⟩ := Option.map_eq_some_iff.mp hp; cases he
    exact hcl.ccmp _ _ _ _ _ _ _ _ _ _ hccmp hc
  · split at hp
    · obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨⟨_, _, _⟩, hc, he⟩ := Option.map_eq_some_iff.mp hp; cases he
      exact hcl.ccmp _ _ _ _ _ _ _ _ _ _ hccmp hc
    · simp at hp

private theorem ccmpPickArms_clean (hcl : LabelClean I) {rs : List Ty} {h : I.Hints}
    {nv nl ipJnz : Nat} {st st1 : SymState I} {targetJ : Nat} {brCond dstCond : I.Cond}
    {co : CmpOp} {w : Nat} {a b : Arg VNat (.bits w)} {t e : Expr VNat LNat rs}
    {c : List I.Directive} {isNonCb wantTrue : Bool} {ipRest ipEx1 : Nat}
    (hs : ccmpPickArms? I h nv nl ipJnz st targetJ brCond co a b t e =
      some (c, st1, dstCond, isNonCb, wantTrue, ipRest, ipEx1)) : NoLab I c := by
  unfold ccmpPickArms? at hs
  rcases orElse_eq_some hs with h1 | h2
  · obtain ⟨⟨_, _, _, _⟩, ha, he⟩ := Option.map_eq_some_iff.mp h1
    cases he; exact ccmpStepArm_clean hcl ha
  · obtain ⟨⟨_, _, _, _⟩, ha, he⟩ := Option.map_eq_some_iff.mp h2
    cases he; exact ccmpStepArm_clean hcl ha

private theorem ccmpStart_clean (hcl : LabelClean I) {rs : List Ty} {h : I.Hints}
    {nv nl ip : Nat} {st1 st0 : SymState I} {cond : JnzCond I} {t e : Expr VNat LNat rs}
    {c0 : List I.Directive} {br0 : I.Cond} {targetJ : Nat} {wantTrue : Bool}
    {ipRest ipEx0 : Nat}
    (hs : ccmpStart? I h nv nl ip st1 cond t e =
      some (c0, st0, br0, targetJ, wantTrue, ipRest, ipEx0)) : NoLab I c0 := by
  unfold ccmpStart? at hs
  split at hs; · simp at hs
  obtain ⟨⟨cc0, c0', cl0, reqNonCb⟩, hsc, hs⟩ := Option.bind_eq_some_iff.mp hs
  rcases orElse_eq_some hs with h1 | h2
  · dsimp only at h1; split at h1; · simp at h1
    cases hzm : zeroMoveJump? I h (jnzIpT nv nl ip t e) (ccmpKillState I st1 cl0) t with
    | none => simp [hzm] at h1
    | some targetJ =>
      simp only [hzm] at h1
      cases hnt : ccmpTargetNoFlag I h targetJ <;> simp [hnt] at h1
      cases hcs : ccmpCanStep? I h nv (nl + 1) (ip + 1) (ccmpKillState I st1 cl0) targetJ
          cc0 reqNonCb e <;> simp [hcs] at h1
      rcases h1 with ⟨rfl, -⟩; exact ccmpStartCond_clean hcl hsc
  · dsimp only at h2; split at h2; · simp at h2
    cases hzm : zeroMoveJump? I h (ip + 1) (ccmpKillState I st1 cl0) e with
    | none => simp [hzm] at h2
    | some targetJ =>
      simp only [hzm] at h2
      cases hnt : ccmpTargetNoFlag I h targetJ <;> simp [hnt] at h2
      cases hcs : ccmpCanStep? I h nv (nl + 1) (ip + 2) (ccmpKillState I st1 cl0) targetJ
          (I.gpr.negCond cc0) reqNonCb t <;> simp [hcs] at h2
      rcases h2 with ⟨rfl, -⟩; exact ccmpStartCond_clean hcl hsc

mutual
/-- `lowerExpr` is monotone in `nv`/`nl`, and (for a `LabelClean` ISA) its labels are distinct
`lname fn j` with `nl ≤ j < nl'`. -/
theorem lowerExpr_labels {h : I.Hints} {E : Ext} {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (ft : Option Nat)
      (fwd : Trie Nat) (fwdTgts : Trie Bool) (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerExpr I h E fn e nv nl ip st ft fwd fwdTgts = .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c)
  | .let_ op k, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he; repeat' (split at he <;> try (simp at he; done))
    obtain ⟨c0, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ :=
        lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ hr
    exact ⟨by omega, h2, fun hcl =>
      (h3 hcl).pre ((stepPre_clean hcl ‹_›).append (lowerOp_clean hcl ‹_›))⟩
  | .load t a k, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he; repeat' (split at he <;> try (simp at he; done))
    obtain ⟨c0, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ :=
        lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ hr
    exact ⟨by omega, h2, fun hcl =>
      (h3 hcl).pre ((stepPre_clean hcl ‹_›).append (lowerLoad_clean hcl ‹_›))⟩
  | .store v a k, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he; repeat' (split at he <;> try (simp at he; done))
    obtain ⟨c0, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ :=
        lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ hr
    exact ⟨h1, h2, fun hcl =>
      (h3 hcl).pre ((stepPre_clean hcl ‹_›).append (lowerStore_clean hcl ‹_›))⟩
  | .call f args k, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he; repeat' (split at he <;> try (simp at he; done))
    obtain ⟨c0, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ :=
        lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ hr
    exact ⟨by omega, h2, fun hcl => (h3 hcl).pre ((((stepPre_clean hcl ‹_›).append
      (shuffle_clean hcl ‹_›)).append (canonAbiCode_clean hcl _ _)).append (hcl.call _))⟩
  | .jnz (.imm b) t e, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he; split at he <;> try (simp at he; done)
    obtain ⟨c0, hr, rfl⟩ := prepend_ok he
    rcases ite_cases hr with hr | hr <;> obtain ⟨h1, h2, h3⟩ :=
        lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ hr <;>
      exact ⟨h1, h2, fun hcl => (h3 hcl).pre (stepPre_clean hcl ‹_›)⟩
  | .jnz (.var cx) t e, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he
    split at he <;> try (simp at he; done)
    rename_i mc st1 hpre
    split at he <;> try (simp at he; done)
    rename_i cond hfc
    cases hstC : ccmpStart? I h nv nl ip st1 cond t e with
    | some q =>
      rcases q with ⟨c0, st0, br0, targetJ, wantTrue, ipRest, ipEx0⟩
      rw [hstC] at he; dsimp only at he
      obtain ⟨cR, hr, rfl⟩ := prepend_ok he
      cases wantTrue with
      | true =>
        simp only [ite_true] at hr
        obtain ⟨h1, h2, h3⟩ := lowerCcmpChain_labels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
        exact ⟨h1, by omega, fun hcl =>
          ((h3 hcl).mono fun l hl => lrange_mono hl (by omega) (Nat.le_refl _)).pre
            ((stepPre_clean hcl hpre).append (ccmpStart_clean hcl hstC))⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hr
        obtain ⟨h1, h2, h3⟩ := lowerCcmpChain_labels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
        exact ⟨h1, by omega, fun hcl =>
          ((h3 hcl).mono fun l hl => lrange_mono hl (by omega) (Nat.le_refl _)).pre
            ((stepPre_clean hcl hpre).append (ccmpStart_clean hcl hstC))⟩
    | none =>
      rw [hstC] at he; dsimp only at he
      split at he <;> try (simp at he; done)
      rename_i inv tgt br stBr hs
      split at he <;> try (simp at he; done)
      rename_i ce nv₁ nl₁ ip₁ he₁
      split at he <;> try (simp at he; done)
      rename_i ct nv₂ nl₂ ip₂ he₂
      obtain ⟨c0, hr, rfl⟩ := prepend_ok he
      obtain ⟨a1, a2, a3⟩ := lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ he₁
      obtain ⟨b1, b2, b3⟩ := lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ he₂
      rcases ite_cases hr with hr | hr <;> obtain ⟨rfl, rfl, hc⟩ := finishJnz_ok hr
      · refine ⟨by omega, by omega, fun hcl => (LabOk.jnz hcl (jnzSetup_clean hcl hs)
          ⟨Nat.lt_succ_self _, a2, b2⟩ (a3 hcl) (b3 hcl)
          (hc.elim (fun h => Or.inr (Or.inr (Or.inl h)))
            fun h => Or.inr (Or.inr (Or.inr h)))).pre (stepPre_clean hcl hpre)⟩
      · refine ⟨by omega, by omega, fun hcl => (LabOk.jnz hcl (jnzSetup_clean hcl hs)
          ⟨Nat.lt_succ_self _, a2, b2⟩ (a3 hcl) (b3 hcl)
          (hc.elim Or.inl fun h => Or.inr (Or.inl h))).pre (stepPre_clean hcl hpre)⟩
  | .jump j args, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he
    repeat' (split at he <;> try (simp at he; done))
    all_goals
      simp only [Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, -⟩ := he
      refine ⟨Nat.le_refl _, Nat.le_refl _, fun hcl => LabOk.clean ((((stepPre_clean hcl ‹_›).append
        (shuffle_clean hcl ‹_›))).append ?_)⟩
      first | exact NoLab.nil | exact hcl.jmp _
  | .ret vs, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he; split at he <;> try (simp at he; done)
    obtain ⟨rfl, rfl, h3⟩ := lowerTail_spec he
    exact ⟨Nat.le_refl _, Nat.le_refl _,
      fun hcl => LabOk.clean (h3 hcl (stepPre_clean hcl ‹_›) hcl.ret)⟩
  | .exit f args, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he; repeat' (split at he <;> try (simp at he; done))
    obtain ⟨rfl, rfl, h3⟩ := lowerTail_spec he
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun hcl =>
      LabOk.clean (h3 hcl (stepPre_clean hcl ‹_›) (hcl.exitJmp _))⟩
  | .hlt, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr, Except.ok.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, -⟩ := he
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => LabOk.clean NoLab.nil⟩
  | .group (sig := sig) bodies k, nv, nl, ip, st, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerExpr] at he
    split at he <;> try (simp at he; done)
    rename_i ck nv₁ nl₁ ip₁ he₁
    obtain ⟨c0, hr, rfl⟩ := prepend_ok he
    obtain ⟨a1, a2, a3⟩ := lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ he₁
    obtain ⟨b1, b2, b3⟩ := lowerBlocks_labels _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
    refine ⟨by omega, by omega, fun hcl => (a3 hcl).append (b3 hcl a2) (fun l h1 h2 =>
      ?_) (fun l h => ?_)⟩
    · rcases h2 with h2 | h2 <;> exact lrange_disj h1 h2 (by omega)
    · rcases h with h | h | h <;> exact lrange_mono h (by omega) (by omega)
termination_by structural e _ _ _ _ _ _ _ _ _ _ _ _ => e

/-- `lowerBlocks` analogue: block labels `lname fn j` for `lid ≤ j < lid + sig.length`, plus body
labels in `[nl, nl')`. -/
theorem lowerBlocks_labels {h : I.Hints} {E : Ext} {fn : Sym} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig) (lid nv nl ip : Nat)
      (defs : Trie DefFact) (vw : Trie SlotWidth) (ft : Option Nat)
      (fwd : Trie Nat) (fwdTgts : Trie Bool) (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerBlocks I h E fn bs lid nv nl ip defs vw ft fwd fwdTgts = .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → lid + sig.length ≤ nl →
      LabOk I (fun l => lrange fn lid (lid + sig.length) l ∨ lrange fn nl nl' l) c)
  | _, .nil, lid, nv, nl, ip, defs, vw, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerBlocks, Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, -⟩ := he
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => LabOk.clean NoLab.nil⟩
  | _, .cons (sig :=
      sig) b bs, lid, nv, nl, ip, defs, vw, ft, fwd, fwdTgts, c, nv', nl', ip', he => by
    simp only [lowerBlocks] at he
    cases hfw : fwd.find? lid with
    | some fwdTgt =>
      rw [hfw] at he; dsimp only at he
      split at he <;> try (simp at he; done)
      split at he <;> try (simp at he; done)
      obtain ⟨b1, b2, b3⟩ := lowerBlocks_labels _ _ _ _ _ _ _ _ _ _ _ _ _ _ he
      refine ⟨by omega, b2, fun hcl hlid => ?_⟩
      simp only [List.length_cons] at hlid ⊢
      exact (b3 hcl (by omega)).mono fun l hl =>
        hl.imp (fun h => lrange_mono h (by omega) (by omega)) id
    | none =>
      rw [hfw] at he; dsimp only at he
      repeat' (split at he <;> try (simp at he; done))
      rename_i cb nv₁ nl₁ ip₁ he₁
      obtain ⟨c0, hr, rfl⟩ := prepend_ok he
      obtain ⟨a1, a2, a3⟩ := lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ he₁
      obtain ⟨b1, b2, b3⟩ := lowerBlocks_labels _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
      refine ⟨by omega, by omega, fun hcl hlid => ?_⟩
      simp only [List.length_cons] at hlid ⊢
      have hl : LabOk I (lrange fn lid (lid + 1)) [I.frame.label (lname fn lid)] :=
        (LabOk.single hcl _).mono fun l hl => ⟨lid, Nat.le_refl _, Nat.lt_succ_self _, hl⟩
      refine (hl.append ((a3 hcl).append (b3 hcl (by omega)) (fun l h1 h2 => ?_) (fun l h => h))
        (fun l h1 h2 => ?_) (fun l h => ?_))
      · rcases h2 with h2 | h2 <;> exact lrange_disj h1 h2 (by omega)
      · rcases h2 with h2 | h2 | h2 <;> exact lrange_disj h1 h2 (by omega)
      · rcases h with h | h | h | h <;> first
          | exact Or.inl (lrange_mono h (by omega) (by omega))
          | exact Or.inr (lrange_mono h (by omega) (by omega))
termination_by structural _ bs _ _ _ _ _ _ _ _ _ _ _ _ _ => bs

theorem lowerCcmpChain_labels {h : I.Hints} {E : Ext} {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (brCond : I.Cond)
      (targetJ ipExtra : Nat) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
      (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerCcmpChain I h E fn e nv nl ip st brCond targetJ ipExtra ft fwd fwdTgts =
      .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c)
  | .let_ (ts := [.bool]) op k, nv, nl, ip, st, brCond, targetJ, ipExtra, ft, fwd, fwdTgts,
      c, nv', nl', ip', he => by
    dsimp only [lowerCcmpChain] at he
    cases hc : ccmpAsCmp? op.code op.args with
    | none => rw [hc] at he; cases he
    | some p =>
      rw [hc] at he; dsimp only at he
      cases hres : lowerCcmpJnz I h E fn (k (Tup.levels [.bool] nv)) (nv + 1) nl (ip + 1) st
          brCond targetJ ipExtra ft fwd fwdTgts nv p.2.1 p.2.2.1 p.2.2.2 with
      | error _ => rw [hres] at he; split at he <;> cases he
      | ok res =>
        rcases res with ⟨cR, nvR, nlR, ipR⟩
        have heq : (cR, nvR, nlR, ipR) = (c, nv', nl', ip') := by
          rw [hres] at he; split at he; · cases he
          simpa using he
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨h1, h2, h3⟩ := lowerCcmpJnz_labels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres
        exact ⟨by omega, h2, h3⟩
  | .let_ (ts := []) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .let_ (ts := .bits _ :: _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .let_ (ts := .float _ :: _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .let_ (ts := .pair _ _ :: _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .let_ (ts := .bool :: _ :: _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he => by
    dsimp only [lowerCcmpChain] at he; cases he
  | .jnz (.var cx) t eArm, nv, nl, ip, st, brCond, targetJ, ipExtra, ft, fwd, fwdTgts,
      c, nv', nl', ip', he => by
    dsimp only [lowerCcmpChain] at he
    split at he; · cases he
    cases hd : st.defs.find? cx with
    | none => rw [hd] at he; cases he
    | some df =>
      rw [hd] at he
      cases df <;> try (dsimp only at he; cases he; done)
      rename_i co w y
      dsimp only at he
      cases hpk : ccmpPickArms? I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w) t eArm with
      | none => rw [hpk] at he; cases he
      | some p =>
        rw [hpk] at he
        rcases p with ⟨code, st1, br1, ncb, wantTrue, ipRest, ipEx1⟩
        obtain ⟨c0, hr, rfl⟩ := prepend_ok he
        have tailWrap : ∀ {cR nvR nlR ipR},
            finishCcmpTail I fn br1 targetJ fwd (ipExtra + ipEx1)
              (.ok (cR, nvR, nlR, ipR)) = .ok (c0, nv', nl', ip') →
            (nv ≤ nvR ∧ nl + 1 ≤ nlR ∧ (LabelClean I → LabOk I (lrange fn (nl + 1) nlR) cR)) →
            nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') (code ++ c0)) := by
          intro cR nvR nlR ipR hfin hres
          simp only [finishCcmpTail, Except.ok.injEq, Prod.mk.injEq] at hfin
          rcases hfin with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨hres.1, by omega, fun hcl =>
            (((hres.2.2 hcl).pre (hcl.jcc _ _)).mono
              fun l hl => lrange_mono hl (by omega) (Nat.le_refl _)).pre
              (ccmpPickArms_clean hcl hpk)⟩
        cases wantTrue <;>
          simp only [ite_true, Bool.false_eq_true, ite_false] at hr <;>
          · split at hr
            · obtain ⟨h1, h2, h3⟩ := lowerCcmpChain_labels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
              exact ⟨h1, by omega, fun hcl =>
                ((h3 hcl).mono fun l hl => lrange_mono hl (by omega) (Nat.le_refl _)).pre
                  (ccmpPickArms_clean hcl hpk)⟩
            · split at hr
              · rename_i res heq
                unfold ccmpTailJcc? at heq; split at heq
                · obtain ⟨j', -, hmeq⟩ := Option.map_eq_some_iff.mp heq
                  rw [← hmeq] at hr; simp only [Except.ok.injEq, Prod.mk.injEq] at hr
                  rcases hr with ⟨rfl, rfl, rfl, rfl⟩
                  exact ⟨Nat.le_refl _, by omega,
                    fun hcl => LabOk.clean ((ccmpPickArms_clean hcl hpk).append (hcl.jcc _ _))⟩
                · cases heq
              · first
                | (cases hre : lowerExpr I h E fn eArm nv (nl + 1) ipRest st1 ft fwd fwdTgts
                     with
                   | error _ => rw [hre] at hr; simp [finishCcmpTail] at hr
                   | ok pR =>
                     rcases pR with ⟨cR, nvR, nlR, ipR⟩; rw [hre] at hr
                     exact tailWrap hr (lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ hre))
                | (cases hre : lowerExpr I h E fn t nv (nl + 1) ipRest st1 ft fwd fwdTgts with
                   | error _ => rw [hre] at hr; simp [finishCcmpTail] at hr
                   | ok pR =>
                     rcases pR with ⟨cR, nvR, nlR, ipR⟩; rw [hre] at hr
                     exact tailWrap hr (lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ hre))
  | .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .call _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .jnz (.imm _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he => by
    dsimp only [lowerCcmpChain] at he; cases he
termination_by structural e _ _ _ _ _ _ _ _ _ _ _ _ _ _ => e

theorem lowerCcmpJnz_labels {h : I.Hints} {E : Ext} {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) (nv nl ipJnz : Nat) (st : SymState I) (brCond : I.Cond)
      (targetJ ipExtra : Nat) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
      (reqCx : Nat) (co : CmpOp) {w : Nat} (a b : Arg VNat (.bits w))
      (c : List I.Directive) (nv' nl' ip' : Nat),
    lowerCcmpJnz I h E fn e nv nl ipJnz st brCond targetJ ipExtra ft fwd fwdTgts reqCx co a b =
      .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c)
  | .jnz (.var cx) t eArm, nv, nl, ipJnz, st, brCond, targetJ, ipExtra, ft, fwd, fwdTgts,
      reqCx, co, w, a, b, c, nv', nl', ip', he => by
    dsimp only [lowerCcmpJnz] at he
    split at he; · cases he
    cases hpk : ccmpPickArms? I h nv nl ipJnz st targetJ brCond co a b t eArm with
    | none => rw [hpk] at he; cases he
    | some p =>
      rw [hpk] at he
      rcases p with ⟨code, st1, br1, ncb, wantTrue, ipRest, ipEx1⟩
      obtain ⟨c0, hr, rfl⟩ := prepend_ok he
      have tailWrap : ∀ {cR nvR nlR ipR},
          finishCcmpTail I fn br1 targetJ fwd (ipExtra + ipEx1)
            (.ok (cR, nvR, nlR, ipR)) = .ok (c0, nv', nl', ip') →
          (nv ≤ nvR ∧ nl + 1 ≤ nlR ∧ (LabelClean I → LabOk I (lrange fn (nl + 1) nlR) cR)) →
          nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') (code ++ c0)) := by
        intro cR nvR nlR ipR hfin hres
        simp only [finishCcmpTail, Except.ok.injEq, Prod.mk.injEq] at hfin
        rcases hfin with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hres.1, by omega, fun hcl =>
          (((hres.2.2 hcl).pre (hcl.jcc _ _)).mono
            fun l hl => lrange_mono hl (by omega) (Nat.le_refl _)).pre
            (ccmpPickArms_clean hcl hpk)⟩
      cases wantTrue <;>
        simp only [ite_true, Bool.false_eq_true, ite_false] at hr <;>
        · split at hr
          · obtain ⟨h1, h2, h3⟩ := lowerCcmpChain_labels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
            exact ⟨h1, by omega, fun hcl =>
              ((h3 hcl).mono fun l hl => lrange_mono hl (by omega) (Nat.le_refl _)).pre
                (ccmpPickArms_clean hcl hpk)⟩
          · split at hr
            · rename_i res heq
              unfold ccmpTailJcc? at heq; split at heq
              · obtain ⟨j', -, hmeq⟩ := Option.map_eq_some_iff.mp heq
                rw [← hmeq] at hr; simp only [Except.ok.injEq, Prod.mk.injEq] at hr
                rcases hr with ⟨rfl, rfl, rfl, rfl⟩
                exact ⟨Nat.le_refl _, by omega,
                  fun hcl => LabOk.clean ((ccmpPickArms_clean hcl hpk).append (hcl.jcc _ _))⟩
              · cases heq
            · first
              | (cases hre : lowerExpr I h E fn eArm nv (nl + 1) ipRest st1 ft fwd fwdTgts
                   with
                 | error _ => rw [hre] at hr; simp [finishCcmpTail] at hr
                 | ok pR =>
                   rcases pR with ⟨cR, nvR, nlR, ipR⟩; rw [hre] at hr
                   exact tailWrap hr (lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ hre))
              | (cases hre : lowerExpr I h E fn t nv (nl + 1) ipRest st1 ft fwd fwdTgts with
                 | error _ => rw [hre] at hr; simp [finishCcmpTail] at hr
                 | ok pR =>
                   rcases pR with ⟨cR, nvR, nlR, ipR⟩; rw [hre] at hr
                   exact tailWrap hr (lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ hre))
  | .let_ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .call _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .jnz (.imm _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .jump _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .group _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he => by
    dsimp only [lowerCcmpJnz] at he; cases he
termination_by structural e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => e
end

theorem lowerExpr_nv_le {h : I.Hints} {E : Ext} {fn : Sym} {rs : List Ty} {e : Expr VNat LNat rs}
    {nv nl ip : Nat} {st : SymState I} {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool}
    {c : List I.Directive} {nv' nl' ip' : Nat}
    (he : lowerExpr I h E fn e nv nl ip st ft fwd fwdTgts = .ok (c, nv', nl', ip')) :
    nv ≤ nv' ∧ nl ≤ nl' :=
  have hl := lowerExpr_labels e nv nl ip st ft fwd fwdTgts c nv' nl' ip' he; ⟨hl.1, hl.2.1⟩

theorem lowerBlocks_nv_le {h : I.Hints} {E : Ext} {fn : Sym} {rs : List Ty} {sig : List (List Ty)}
    {bs : Blocks VNat LNat rs sig} {lid nv nl ip : Nat} {defs : Trie DefFact} {vw : Trie SlotWidth}
    {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool} {c : List I.Directive}
    {nv' nl' ip' : Nat}
    (he : lowerBlocks I h E fn bs lid nv nl ip defs vw ft fwd fwdTgts = .ok (c, nv', nl', ip')) :
    nv ≤ nv' ∧ nl ≤ nl' :=
  have hl := lowerBlocks_labels bs lid nv nl ip defs vw ft fwd fwdTgts c nv' nl' ip' he
  ⟨hl.1, hl.2.1⟩

theorem lowerFn_labOk {hints : I.Hints} {E : Ext} {f : Fn} {code : List I.Directive}
    (hcl : LabelClean I) (hf : lowerFn I hints E f = .ok code) :
    LabOk I (fun l => l = f.name ∨ ∃ j, l = lname f.name j) code := by
  unfold lowerFn at hf
  repeat' (split at hf <;> try (simp at hf; done))
  rename_i c _ _ _ he
  simp only [Except.ok.injEq] at hf; subst hf
  have h3 := (lowerExpr_labels _ _ _ _ _ _ _ _ _ _ _ _ he).2.2 hcl
  refine (LabOk.single hcl f.name).append
    (h3.pre (fnPrologueSave_clean hcl hints E))
    (fun l h1 h2 => ?_) (fun l h => ?_)
  · obtain ⟨j, -, -, rfl⟩ := h2; exact lname_ne h1
  · exact h.imp id fun ⟨j, _, _, e⟩ => ⟨j, e⟩

/-- Labels of a lowered function are pairwise distinct (proved structurally, without `decide`). -/
theorem lowerFn_labelsUnique {hints : I.Hints} {E : Ext} {f : Fn} {code : List I.Directive}
    (hcl : LabelClean I) (h : lowerFn I hints E f = .ok code) :
    ∀ (i j : Nat) l, code[i]? = some (I.frame.label l) →
      code[j]? = some (I.frame.label l) → i = j := (lowerFn_labOk hcl h).1

theorem lowerFn_label_mem {hints : I.Hints} {E : Ext} {f : Fn} {code : List I.Directive}
    (hcl : LabelClean I) (h : lowerFn I hints E f = .ok code) {i : Nat} {l : Sym}
    (hi : code[i]? = some (I.frame.label l)) : l = f.name ∨ ∃ j, l = lname f.name j :=
  (lowerFn_labOk hcl h).2 l (List.mem_of_getElem? hi)

end Labels2

end Rega
end LeanQbe.T
