module

import Kraken.Attribute
public import Kraken.Semantics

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

abbrev Step (Instr Const Data : Type) : Type :=
  Executable Instr Const → MachineState Data → @Post (MachineState Data) → Prop

section
variable {Instr Const Data : Type} (step : Step Instr Const Data)

class StepMono where
  usedLabels : Program Instr Const → List Label
  mono_of_zeroSizePrefix {p q : Program Instr Const} [Layout p] [Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : usedLabels p ⊆ p.labels)
    (hdirs : ∀ pc, Program.ContainsAddr p pc →
      ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {post : MachineState Data → Prop} {init : MachineState Data}
    (h : Eventually (step p.toExecutable) post init) :
    Eventually (step q.toExecutable) post init

abbrev StepMono.LabelClosed [StepMono step] (p : Program Instr Const) : Prop :=
  StepMono.usedLabels step p ⊆ p.labels

section
variable {step} [StepMono step]

theorem _root_.Eventually.append_left
    (p₁ p₂ : Program Instr Const) [layout : WellFormedLayout (p₁ ++ p₂)]
    (hbound : StepMono.LabelClosed step p₁)
    {post : MachineState Data → Prop} {init : MachineState Data}
    (h : letI := layout.take p₁
         Eventually (step p₁.toExecutable) post init) :
    Eventually (step (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.take p₁
  StepMono.mono_of_zeroSizePrefix (labels_append_left_subset p₁ p₂) hbound
    (fun pc hpc => ⟨[], by rw [Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl,
      by simp⟩) h

theorem _root_.Eventually.append_right
    (p₁ p₂ : Program Instr Const) [layout : WellFormedLayout (p₁ ++ p₂)]
    (hbound : StepMono.LabelClosed step p₂)
    {post : MachineState Data → Prop} {init : MachineState Data}
    (h : letI := layout.drop p₁
         Eventually (step p₂.toExecutable) post init) :
    Eventually (step (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.drop p₁
  StepMono.mono_of_zeroSizePrefix (labels_append_right_subset p₁ p₂) hbound
    (Program.directivesAtAddress_append_right p₁ p₂) h

end
end

section
variable {Instr Const Data : Type} (interpInstr : InstrInterp Instr Data)

@[expose] def step1 (e : Executable Instr Const) (s : MachineState Data)
    (post : @Post (MachineState Data)) : Prop :=
  (Executable.step interpInstr e s .done).All post

section
variable {interpInstr}

theorem step_at
    {p : Program Instr Const} [l : WellFormedLayout p]
    {k : Nat} {d : Directive Instr Const} (hd : p[k]? = some d)
    {post : @Post (MachineState Data)} {s : Data}
    (h : letI := p.toExecutable.labels
      (Directive.interp interpInstr d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All
          (Eventually (step1 interpInstr p.toExecutable) post)) :
    Eventually (step1 interpInstr p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    simpa [hsucc, hsize, inert_of_size_zero hd hsize, Effects.All] using h
  | _ + 1 =>
    refine .step _ _ ?_ fun _ => id
    show (Directives.interp interpInstr _ _ _ _).All _
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
      (Program.directivesAtAddress_addrOf p hd (by omega))]
    simpa [Directives.interp, hsucc, hsize] using h

theorem _root_.Eventually.mono_of_zeroSizePrefix
    (instrUsedLabels : Instr → List Label)
    (hInstr : ∀ {L₁ L₂ : Labels}, L₁ ⊆ L₂ →
      ∀ i, (∀ l ∈ instrUsedLabels i, (L₁.label? l).isSome) →
        ∀ s p next jmp, @interpInstr L₁ i s p next jmp = @interpInstr L₂ i s p next jmp)
    {p q : Program Instr Const} [Layout p] [Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : ∀ i, Directive.instr i ∈ p → ∀ l ∈ instrUsedLabels i, l ∈ p.labels)
    (hdirs : ∀ pc, Program.ContainsAddr p pc →
      ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {post : MachineState Data → Prop} {init : MachineState Data}
    (h : Eventually (step1 interpInstr p.toExecutable) post init) :
    Eventually (step1 interpInstr q.toExecutable) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    by_cases hpc : Program.ContainsAddr p s.pc
    · refine .step s mid_p ?_ ih
      dsimp only [step1, Executable.step] at hstep ⊢
      letI := q.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (hdirs s.pc hpc),
        ← Directives.interp_mono instrUsedLabels (hInstr hlabels) _
          fun c hc i hci l hl => ?_]
      · exact hstep
      · obtain ⟨idx, rfl, -⟩ := Program.mem_directivesAtAddress p hc
        exact label?_isSome_of_mem (hbound i (hci ▸ List.getElem_mem _) l hl)
    · have hall0 : ZeroSizePrefix (p.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
      dsimp only [step1, Executable.step] at hstep
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0,
        Directives.interp, Effects.All] at hstep
      exact ih ⟨s.data, s.pc⟩ hstep

end
end

@[expose] def FragmentSpec {Instr Const Data : Type}
    (step : Step Instr Const Data)
    (p : Program Instr Const) [layout : WellFormedLayout p]
    (Pre : Data → Prop) (Post : Data → Data → Prop) : Prop :=
  ∀ s : Data, Pre s →
    Eventually (step p.toExecutable)
      (fun st => st.pc = p.toExecutable.addrOf p.length ∧ Post s st.data)
      ⟨s, layout.start⟩

@[expose] def CallSpec {Instr Const Data : Type}
    (step : Step Instr Const Data)
    (p : Program Instr Const) [WellFormedLayout p]
    (entry : Label) (ra : Int64)
    (Pre : Data → Prop) (Post : Data → Data → Prop)
    (h : entry ∈ p.labels := by decide) : Prop :=
  ∀ s : Data, Pre s →
    Eventually (step p.toExecutable)
      (fun st => st.pc = ra ∧ Post s st.data)
      ⟨s, (p.toExecutable.labels.label? entry).get (label?_isSome_of_mem h)⟩

theorem CallSpec.eq_of_findIdx? {Instr Const Data : Type}
    {step : Step Instr Const Data}
    {p : Program Instr Const} [WellFormedLayout p] {entry : Label} {k : Nat}
    (hk : p.findIdx? (·.isLabel entry) = some k) {ra : Int64}
    {Pre : Data → Prop} {Post : Data → Data → Prop}
    {h : entry ∈ p.labels} :
    CallSpec step p entry ra Pre Post h =
      ∀ s : Data, Pre s →
        Eventually (step p.toExecutable)
          (fun st => st.pc = ra ∧ Post s st.data)
          ⟨s, p.toExecutable.addrOf k⟩ := by
  simp [CallSpec, label?_eq_some_addrOf hk]

end Kraken
