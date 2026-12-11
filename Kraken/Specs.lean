module

public import Kraken.Layout
public import Kraken.OmniSemantics

public section

namespace Kraken

abbrev Step (Instr Const Data : Type) : Type :=
  Executable Instr Const → MachineState Data → @Post (MachineState Data) → Prop

section
variable {Instr Const Data : Type} (step : Step Instr Const Data)

@[expose] def CallSpec
    (p : Program Instr Const) [layout : WellFormedLayout p]
    (entry : Option Label) (ra : Int64)
    (Pre : Data → Prop) (Post : Data → Data → Prop)
    (h : match entry with | none => True | some e => e ∈ p.labels := by first | trivial | decide) :
    Prop :=
  ∀ s : Data, Pre s →
    Eventually (step p.toExecutable)
      (fun st => st.pc = ra ∧ Post s st.data)
      ⟨s, match entry, h with
        | none, _ => layout.start
        | some e, h => (p.toExecutable.labels.label? e).get (label?_isSome_of_mem h)⟩

abbrev FragmentSpec
    (p : Program Instr Const) [WellFormedLayout p]
    (Pre : Data → Prop) (Post : Data → Data → Prop) : Prop :=
  CallSpec step p none (p.toExecutable.addrOf p.length) Pre Post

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
variable {step}

theorem CallSpec.eq_of_findIdx?
    {p : Program Instr Const} [WellFormedLayout p] {entry : Label} {k : Nat}
    (hk : p.findIdx? (·.isLabel entry) = some k) {ra : Int64}
    {Pre : Data → Prop} {Post : Data → Data → Prop}
    {h : entry ∈ p.labels} :
    CallSpec step p (some entry) ra Pre Post h =
      ∀ s : Data, Pre s →
        Eventually (step p.toExecutable)
          (fun st => st.pc = ra ∧ Post s st.data)
          ⟨s, p.toExecutable.addrOf k⟩ := by
  simp [CallSpec, label?_eq_some_addrOf hk]

section
variable [StepMono step]

private theorem append_left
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

private theorem append_right
    (p₁ p₂ : Program Instr Const) [layout : WellFormedLayout (p₁ ++ p₂)]
    (hbound : StepMono.LabelClosed step p₂)
    {post : MachineState Data → Prop} {init : MachineState Data}
    (h : letI := layout.drop p₁
         Eventually (step p₂.toExecutable) post init) :
    Eventually (step (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.drop p₁
  StepMono.mono_of_zeroSizePrefix (labels_append_right_subset p₁ p₂) hbound
    (Program.directivesAtAddress_append_right p₁ p₂) h

theorem CallSpec.append
    {p₁ p₂ : Program Instr Const} [layout : WellFormedLayout (p₁ ++ p₂)]
    {ra : Int64} {Pre Pre₁ Pre₂ : Data → Prop}
    {Post₁ Post₂ Post : Data → Data → Prop}
    (hs₁ : ∀ [WellFormedLayout p₁], FragmentSpec step p₁ Pre₁ Post₁)
    (hs₂ : ∀ [WellFormedLayout p₂], CallSpec step p₂ none ra Pre₂ Post₂)
    (hpre : ∀ s₀, Pre s₀ → Pre₁ s₀ := by first | exact fun _ h => h | grind)
    (hmid : ∀ s₀ s₁, Pre s₀ → Post₁ s₀ s₁ → Pre₂ s₁ := by grind)
    (hpost : ∀ s₀ s₁ s₂, Pre s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂ := by grind)
    (h₁ : StepMono.LabelClosed step p₁ := by decide)
    (h₂ : StepMono.LabelClosed step p₂ := by decide) :
    CallSpec step (p₁ ++ p₂) none ra Pre Post := by
  intro s₀ hp
  refine eventually_trans _ _ _ _
    (append_left p₁ p₂ h₁ (@hs₁ (layout.take p₁) s₀ (hpre s₀ hp))) ?_
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  have hpc₁ : pc₁ = (layout.drop p₁).start :=
    hpc₁.trans (Program.addrOf_take_length p₁ p₂ (l := layout.toLayout))
  subst hpc₁
  refine eventually_weaken _ _ _ _ ?_
    (append_right p₁ p₂ h₂ (@hs₂ (layout.drop p₁) s₁ (hmid s₀ s₁ hp hp₁)))
  rintro ⟨s₂, pc₂⟩ ⟨hpc₂, hp₂⟩
  exact ⟨hpc₂, hpost s₀ s₁ s₂ hp hp₁ hp₂⟩

theorem CallSpec.of_label_cons
    {entry : Label} {body : Program Instr Const}
    [layout : WellFormedLayout (.label entry :: body)] {ra : Int64}
    {Pre : Data → Prop} {Post : Data → Data → Prop}
    (h : ∀ [WellFormedLayout body], CallSpec step body none ra Pre Post)
    (hbound : StepMono.LabelClosed step body := by decide) :
    CallSpec step (.label entry :: body) (some entry) ra Pre Post
      (by simp [Program.labels]) := by
  have hentry : (.label entry :: body).findIdx? (·.isLabel entry) = some 0 := by
    simp [List.findIdx?_cons, Directive.isLabel]
  rw [CallSpec.eq_of_findIdx? hentry]
  intro s₀ hp
  letI : WellFormedLayout ([.label entry] ++ body) := layout
  have h0 : (.label entry :: body).toExecutable.addrOf 0 =
      (layout.drop [.label entry]).start := by
    rw [Executable.addrOf_zero,
      ← Program.addrOf_take_length [.label entry] body (l := layout.toLayout),
      Program.addrOf_length]
    simp [Program.size, Layout.size, Layout.apply, Layout.start]
  rw [h0]
  exact append_right [.label entry] body hbound (@h (layout.drop [.label entry]) s₀ hp)

theorem CallSpec.of_slice
    {p sub : Program Instr Const} [layout : WellFormedLayout p]
    (k : Nat) {entry : Option Label} {ra : Int64}
    {Pre : Data → Prop} {Post : Data → Data → Prop}
    {hsub : match (generalizing := false) entry with | none => True | some e => e ∈ sub.labels}
    {hp : match (generalizing := false) entry with | none => True | some e => e ∈ p.labels}
    (hs : ∀ [WellFormedLayout sub], CallSpec step sub entry ra Pre Post hsub)
    (hdrop : (p.drop k).take sub.length = sub := by rfl)
    (hk : entry = none → k = 0 := by decide)
    (hbound : StepMono.LabelClosed step sub := by decide) :
    CallSpec step p entry ra Pre Post hp := by
  have hsplit : p = (p.take k ++ sub) ++ p.drop (k + sub.length) := by
    have h1 : sub ++ p.drop (k + sub.length) = p.drop k := by
      rw [← List.drop_drop]
      exact congrArg (· ++ _) hdrop.symm |>.trans (List.take_append_drop sub.length (p.drop k))
    rw [List.append_assoc, h1, List.take_append_drop]
  generalize hpre_eq : p.take k = pre at hsplit
  generalize p.drop (k + sub.length) = post at hsplit
  cases entry with
  | none =>
    have hk0 : k = 0 := hk rfl
    subst hk0
    have hpre_nil : pre = [] := by simp [← hpre_eq]
    subst hpre_nil
    simp only [List.nil_append] at hsplit
    subst hsplit
    intro s₀ hpre
    exact append_left sub post hbound (@hs (layout.take sub) s₀ hpre)
  | some e =>
    subst hsplit
    letI l_pm : WellFormedLayout (pre ++ sub) := layout.take (pre ++ sub)
    letI l_sub : WellFormedLayout sub := l_pm.drop pre
    have hsub_labels : sub.toExecutable.labels ⊆ ((pre ++ sub) ++ post).toExecutable.labels :=
      fun lbl addr ha =>
        labels_append_left_subset (pre ++ sub) post lbl addr
          (labels_append_right_subset pre sub lbl addr ha)
    intro s₀ hpre
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (label?_isSome_of_mem hsub)
    have ha' := hsub_labels e a ha
    have hs' := @hs l_sub s₀ hpre
    dsimp only [CallSpec] at hs' ⊢
    simp only [ha', Option.get_some]
    simp only [ha, Option.get_some] at hs'
    refine StepMono.mono_of_zeroSizePrefix hsub_labels hbound (fun pc hpc => ?_) hs'
    rw [Program.directivesAtAddress_append_left (pre ++ sub) post pc
      (Program.containsAddr_append_right pre sub pc hpc)]
    exact Program.directivesAtAddress_append_right pre sub pc hpc

end
end
end

end Kraken
