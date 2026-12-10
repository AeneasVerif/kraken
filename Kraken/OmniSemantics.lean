module

import Kraken.Attribute
public import Kraken.Effects
public import Kraken.Layout

public section

/-
Common Kraken Temporal Logic and OmniSemantics.
-/

abbrev Post {State : Type} := State → Prop

-- NOTE: 'initial' cannot be moved to the left of the colon as a parameter
-- because it varies in the recursive call in the 'step' constructor (it becomes 'mid').
inductive Eventually {State : Type} (trans : State → Post → Prop) (post : Post) : Post
  | done (initial: State):
      post initial →
      Eventually trans post initial
  | step (initial: State):
      (mid_p: Post) →
      trans initial mid_p →
      (forall (mid: State), mid_p mid → Eventually trans post mid) →
      Eventually trans post initial

theorem eventually_trans {State : Type} (trans : State → Post → Prop) (p q : Post) (initial : State)
  (e : Eventually trans p initial)
  (h : ∀ s, p s → Eventually trans q s) :
    Eventually trans q initial
  := by
    induction e with
    | done initial hp => exact h initial hp
    | step initial mid_p ht _ ih => exact .step initial mid_p ht ih

theorem eventually_weaken {State : Type} (trans : State → Post → Prop) (p q : Post) (initial : State)
  (h : ∀ s, p s → q s) :
    Eventually trans p initial → Eventually trans q initial
  := by
    exact fun hp => eventually_trans trans p q initial hp fun s hs => .done s (h s hs)

-- Loop body postcondition for `tailrec_loop`: either exit the loop (`break`),
-- or re-enter (`loop`) with a strictly smaller ghost state and an exit-postcondition update.
inductive LoopPost {State : Type} {Ghost : Sort _}
    (onLoop onExit : Ghost → Post)
    (lt : Ghost → Ghost → Prop) (g : Ghost) (mid_s : State) : Prop where
  | break (exit : onExit g mid_s)
  | loop (g' : Ghost) (inv : onLoop g' mid_s)
      (dec : lt g' g) (upd : ∀ t_s, onExit g' t_s → onExit g t_s)

-- Tailrec-style loop rule
theorem tailrec_loop {State : Type} {Ghost : Sort _}
    {trans : State → Post → Prop} {post : Post} {initial : State}
    (onLoop onExit : Ghost → Post)
    (lt : Ghost → Ghost → Prop)
    (Hwf : WellFounded lt)
    (g0 : Ghost) :
    onLoop g0 initial →
    (∀ g state, onLoop g state →
      Eventually trans (LoopPost onLoop onExit lt g) state) →
    (∀ state, onExit g0 state → post state) →
    Eventually trans post initial := by
  intro hP hbody hpost
  induction g0 using Hwf.induction generalizing initial with
  | h g ih =>
    refine eventually_trans trans _ post initial (hbody g initial hP) ?_
    rintro mid_s (⟨hQ⟩ | ⟨g', hP', hlt, hQ'⟩)
    · exact .done mid_s (hpost mid_s hQ)
    · exact ih g' hlt hP' (fun t h => hpost t (hQ' t h))

namespace Kraken

@[expose, kstep] def Effects.All {Data : Type} (post : MachineState Data → Prop) :
    Effects Data → Prop
  | .done a => post a
  | .unimplemented _ => False
  | .gp_unaligned .. => False
  | .divide_error => False
  | .unaligned_sp .. => False
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | .nonmem_rmw .. => False
  | @Effects.undefined _ α _ cont => ∀ v : α, (cont v).All post
  | .require_read_access _ cont => (cont ()).All post
  | .require_write_access _ cont => (cont ()).All post
  | .require_exec_access _ cont => (cont ()).All post

@[ksimp] theorem Effects.All_require_read_access {Data : Type} (addr : BitVec 64) (bytes : UInt64)
    (ok : Unit → Effects Data) (post : MachineState Data → Prop) :
    (require_access .require_read_access addr bytes ok).All post = (ok ()).All post := by
  dsimp only [require_access]
  split <;> rfl

@[ksimp] theorem Effects.All_require_write_access {Data : Type} (addr : BitVec 64) (bytes : UInt64)
    (ok : Unit → Effects Data) (post : MachineState Data → Prop) :
    (require_access .require_write_access addr bytes ok).All post = (ok ()).All post := by
  dsimp only [require_access]
  split <;> rfl

@[ksimp] theorem Effects.All_ite_require_exec_access {Data : Type} (c : Prop) [Decidable c]
    (p : Std.Rco Int64) (e : Effects Data) (post : MachineState Data → Prop) :
    (if c then e else .require_exec_access p (fun _ => e)).All post = e.All post := by
  split <;> rfl

namespace CallSpec

scoped macro "solve_side" : tactic =>
  `(tactic| first | with_reducible assumption | decide +kernel | exact of_decide_eq_true rfl)

scoped macro "solve_entry" : tactic =>
  `(tactic| first | exact True.intro | solve_side | simp +zetaDelta [Kraken.Program.labels])

end CallSpec

section
open scoped Kraken.CallSpec

variable {Instr Const Data : Type}
  (step : Executable Instr Const → MachineState Data → @Post (MachineState Data) → Prop)

local notation "Prog" => Program Instr Const

@[expose] def CallSpec
    (p : Prog) [layout : WellFormedLayout p]
    (ra : Int64)
    (Pre : Data → Prop) (Post : Data → Data → Prop)
    (entry : Option Label := none)
    (h : match entry with | none => True | some e => e ∈ p.labels := by solve_entry) : Prop :=
  ∀ s : Data, Pre s →
    Eventually (step p.toExecutable)
      (fun st => st.pc = ra ∧ Post s st.data)
      ⟨s, match entry, h with
        | none, _ => layout.start
        | some e, h => (p.toExecutable.labels.label? e).get (label?_isSome_of_mem h)⟩

abbrev FragmentSpec
    (p : Prog) [WellFormedLayout p]
    (Pre : Data → Prop) (Post : Data → Data → Prop) : Prop :=
  CallSpec step p (p.toExecutable.addrOf p.length) Pre Post

theorem CallSpec.eq_of_findIdx?
    {step : Executable Instr Const → MachineState Data → @Post (MachineState Data) → Prop}
    {p : Prog} [WellFormedLayout p] {entry : Label} {k : Nat}
    (hk : p.findIdx? (·.isLabel entry) = some k) {ra : Int64}
    {Pre : Data → Prop} {Post : Data → Data → Prop}
    {h : entry ∈ p.labels} :
    CallSpec step p ra Pre Post (some entry) h =
      ∀ s : Data, Pre s →
        Eventually (step p.toExecutable)
          (fun st => st.pc = ra ∧ Post s st.data)
          ⟨s, p.toExecutable.addrOf k⟩ := by
  simp [CallSpec, label?_eq_some_addrOf hk]

theorem CallSpec.with_entry
    {step : Executable Instr Const → MachineState Data → @Post (MachineState Data) → Prop}
    {p : Prog} [layout : WellFormedLayout p] {entry : Label} {ra : Int64}
    {Pre : Data → Prop} {Post : Data → Data → Prop}
    (hs : CallSpec step p ra Pre Post)
    {h : entry ∈ p.labels}
    (hsz : p.toExecutable.sizeBefore (p.findIdx (·.isLabel entry)) = 0 := by
      rw [Kraken.Program.sizeBefore_toExecutable]
      first
      | rfl
      | simp +zetaDelta [Kraken.Layout.size, List.findIdx_cons, Kraken.Directive.isLabel]) :
    CallSpec step p ra Pre Post (some entry) h := by
  rw [CallSpec.eq_of_findIdx? (k := p.findIdx (·.isLabel entry))
        (by grind [Program.labels, List.findIdx?_eq_guard_findIdx_lt, List.findIdx_lt_length,
          Directive.isLabel]),
      Executable.addrOf, hsz]
  simpa [CallSpec, Layout.apply] using hs

theorem CallSpec.of_label?
    {step : Executable Instr Const → MachineState Data → @Post (MachineState Data) → Prop}
    {p : Prog} [WellFormedLayout p] {entry : Label} {k : Nat} {ra : Int64}
    {Pre : Data → Prop} {Post : Data → Data → Prop}
    {h : entry ∈ p.labels}
    (hlbl : p.toExecutable.labels.label? entry = some (p.toExecutable.addrOf k))
    (hspec : ∀ s : Data, Pre s →
      Eventually (step p.toExecutable) (fun st => st.pc = ra ∧ Post s st.data)
        ⟨s, p.toExecutable.addrOf k⟩) :
    CallSpec step p ra Pre Post (some entry) h := by
  intro s hs
  have hget : (p.toExecutable.labels.label? entry).get (label?_isSome_of_mem h) =
      p.toExecutable.addrOf k := by
    simp [hlbl]
  dsimp only [CallSpec]
  rw [hget]
  exact hspec s hs

theorem CallSpec.of_infix
    {step : Executable Instr Const → MachineState Data → @Post (MachineState Data) → Prop}
    {p sub : Prog} [WellFormedLayout p]
    {k : Nat} {entry : Label} {ra : Int64}
    {Pre : Data → Prop} {Post : Data → Data → Prop}
    (hk : sub.IsInfixAt p k) (h0 : 0 < sub.length) (hd : sub[0] = .label entry)
    (hspec : ∀ s : Data, Pre s →
      Eventually (step p.toExecutable) (fun st => st.pc = ra ∧ Post s st.data)
        ⟨s, p.toExecutable.addrOf k⟩) :
    CallSpec step p ra Pre Post (some entry) (Program.mem_labels_of_infix hk h0 hd) := by
  have hlbl := label?_of_infix hk h0 hd
  rw [Nat.add_zero] at hlbl
  exact CallSpec.of_label? hlbl hspec

end

end Kraken
