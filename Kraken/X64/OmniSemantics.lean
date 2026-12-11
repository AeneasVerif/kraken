module

/-
Omnisemantics for x64.
-/

import Kraken.Attribute
public import Kraken.OmniSemantics
public import Kraken.X64.Monotonicity
public import Kraken.X64.Semantics

@[expose] public section

open Kraken (Layout WellFormedLayout Labels label?_isSome_of_mem
  labels_append_left_subset labels_append_right_subset)
open scoped Kraken.CallSpec

theorem Effects.All_storeAvx {s : MachineData} {addr : BitVec 64} {w : AvxWidth}
    {v : w.type} {i : Int} {ret : MachineData → Effects} {post : MachineState → Prop}
    {checkAlign : Bool} (ha : checkAlign → isAligned w.bytes addr)
    (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (hk : (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post) :
    (s.storeAvx addr v ret checkAlign).All post := by
  unfold MachineData.storeAvx
  split
  · cases checkAlign <;> simp_all
  rw [Kraken.Effects.All_require_write_access]
  simp only [h]
  exact hk

theorem Effects.All_loadAvx {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {i : Int}
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop} {checkAlign : Bool}
    (ha : checkAlign → isAligned w.bytes addr)
    (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (hk : (ret (.ofInt _ i) s).All post) :
    (s.loadAvx addr w ret checkAlign).All post := by
  unfold MachineData.loadAvx
  split
  · cases checkAlign <;> simp_all
  rw [Kraken.Effects.All_require_read_access]
  simp only [h]
  exact hk

def step1 (e : Executable) (L : Labels := e.labels)
    (s : MachineState) (post : @Post MachineState) : Prop :=
  (Executable.step e s .done L).All post

abbrev FragmentSpec (p : Program) [WellFormedLayout p]
    (Pre : MachineData → Prop) (Post : MachineData → MachineData → Prop)
    (L : Labels := p.toExecutable.labels) : Prop :=
  Kraken.FragmentSpec (fun e => step1 e L) p Pre Post

abbrev CallSpec (p : Program) [WellFormedLayout p]
    (ra : Int64) (Pre : MachineData → Prop) (Post : MachineData → MachineData → Prop)
    (entry : Option Label := none)
    (h : match (generalizing := false) entry with
      | none => True | some e => e ∈ Kraken.Program.labels p := by solve_entry)
    (L : Labels := p.toExecutable.labels) : Prop :=
  Kraken.CallSpec (fun e => step1 e L) p ra Pre Post entry h

theorem Directives.interp_directivesAtAddress_of_zeroSizePrefix {_ : Labels}
    {p : Program} [l : Layout p] {pc : Int64} {rest : List (Kraken.Sized Directive)}
    (h : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) rest)
    (s : MachineData) (ret : Int64 → MachineData → Effects) :
    Directives.interp (p.toExecutable.directivesAtAddress pc) s pc ret =
      Directives.interp rest s pc ret := by
  obtain ⟨pre, hpre, hz⟩ := h
  rw [hpre]
  have hmem := fun c (hc : c ∈ pre) => Kraken.Program.mem_of_zeroSizePrefix hpre hz hc
  clear hpre hz
  induction pre generalizing s with
  | nil => rfl
  | cons c pre ih =>
    obtain ⟨m, d', hd', rfl, hz0⟩ := hmem c List.mem_cons_self
    simp only [List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero]
    rw [inert_of_size_zero hd' hz0 _ _ rfl]
    exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

theorem eventually_of_interp {p : Program} [l : WellFormedLayout p] {L : Labels}
    {k : Nat} {d : Directive} (hd : p[k]? = some d) {post : @Post MachineState} {s : MachineData}
    (h : letI := L
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (step1 p.toExecutable L) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := L
  match hsize : l.size k with
  | 0 =>
    apply Eventually.done
    have haddr : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
      simpa [hsize] using hsucc
    simpa [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, Kraken.Effects.All] using h
  | _ + 1 =>
    refine .step _ post ?_ fun _ => .done _
    unfold step1 Executable.step
    dsimp only
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
      (Kraken.Program.directivesAtAddress_addrOf p hd (by grind only))]
    simpa [Directives.interp, hsucc, hsize] using h

@[ksimp] theorem int64_add_sub_cancel_left (a b : Int64) : a + (b - a) = b := by grind
attribute [ksimp] Int64.ofBitVec_toBitVec

theorem step_at {p : Program} [WellFormedLayout p] {L : Labels} {k : Nat} {d : Directive}
    (hd : p[k]? = some d) {post : @Post MachineState} {s : MachineData}
    (h : letI := L
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (Eventually (step1 p.toExecutable L) post)) :
    Eventually (step1 p.toExecutable L) post ⟨s, p.toExecutable.addrOf k⟩ :=
  eventually_trans _ _ _ _ (eventually_of_interp hd h) fun _ => id

theorem Eventually.mono_labels {p : Program} [Kraken.Layout p] {L : Labels}
    (hlabels : p.toExecutable.labels ⊆ L) (hbound : p.LabelClosed)
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 p.toExecutable) post init) :
    Eventually (step1 p.toExecutable L) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · refine .step s mid_p ?_ ih
      dsimp only [step1, Executable.step] at hstep ⊢
      rw [← Directives.interp_mono hlabels _ fun c hc l hl => ?_]
      · exact hstep
      · obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
        exact label?_isSome_of_mem
          (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
    · have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
      dsimp only [step1, Executable.step] at hstep
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0,
          Directives.interp, Kraken.Effects.All] at hstep
      exact ih ⟨s.data, s.pc⟩ hstep

theorem Eventually.mono_of_zeroSizePrefix {L : Labels} {p q : Program}
    [Kraken.Layout p] [Kraken.Layout q]
    (hdirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 p.toExecutable L) post init) :
    Eventually (step1 q.toExecutable L) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · refine .step s mid_p ?_ ih
      dsimp only [step1, Executable.step] at hstep ⊢
      letI := L
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (hdirs s.pc hpc)]
      exact hstep
    · have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
      dsimp only [step1, Executable.step] at hstep
      letI := L
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0,
          Directives.interp, Kraken.Effects.All] at hstep
      exact ih ⟨s.data, s.pc⟩ hstep

theorem Eventually.append_left (p₁ p₂ : Program) [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    {L : Labels} (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.take p₁
         Eventually (step1 p₁.toExecutable L) post init) :
    Eventually (step1 (p₁ ++ p₂).toExecutable L) post init :=
  letI := layout.take p₁
  Eventually.mono_of_zeroSizePrefix
    (fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl, by simp⟩) h

theorem Eventually.append_right (p₁ p₂ : Program) [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    {L : Labels} (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.drop p₁
         Eventually (step1 p₂.toExecutable L) post init) :
    Eventually (step1 (p₁ ++ p₂).toExecutable L) post init :=
  letI := layout.drop p₁
  Eventually.mono_of_zeroSizePrefix (Kraken.Program.directivesAtAddress_append_right p₁ p₂) h

theorem FragmentSpec.of_addrOf_zero {p : Program} [WellFormedLayout p] {L : Labels}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (h : ∀ s, Pre s →
      Eventually (step1 p.toExecutable L)
        (fun st => st.pc = p.toExecutable.addrOf p.length ∧ Post s st.data)
        ⟨s, p.toExecutable.addrOf 0⟩) :
    FragmentSpec p Pre Post L := fun s hp => by
  have h0 := h s hp
  rw [Kraken.Executable.addrOf_zero] at h0
  exact h0

theorem CallSpec.of_addrOf_zero {p : Program} [WellFormedLayout p] {L : Labels} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (h : ∀ s, Pre s →
      Eventually (step1 p.toExecutable L)
        (fun st => st.pc = ra ∧ Post s st.data)
        ⟨s, p.toExecutable.addrOf 0⟩) :
    CallSpec p ra Pre Post (L := L) := fun s hp => by
  have h0 := h s hp
  rw [Kraken.Executable.addrOf_zero] at h0
  exact h0

theorem CallSpec.cast {p q : Program} [WellFormedLayout q] {L : Labels}
    {entry : Option Label} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {hq : match entry with | none => True | some e => e ∈ Kraken.Program.labels q}
    (heq : p = q)
    (hs : ∀ [WellFormedLayout p], CallSpec p ra Pre Post entry (heq.symm ▸ hq) L) :
    CallSpec q ra Pre Post entry hq L := by
  subst heq; exact hs

theorem FragmentSpec.append {p₁ p₂ : Program} [layout : WellFormedLayout (p₁ ++ p₂)] {L : Labels}
    {Pre₁ Pre₂ : MachineData → Prop} {Post₁ Post₂ Post : MachineData → MachineData → Prop}
    (hs₁ : ∀ [WellFormedLayout p₁], FragmentSpec p₁ Pre₁ Post₁ L)
    (hs₂ : ∀ [WellFormedLayout p₂], FragmentSpec p₂ Pre₂ Post₂ L)
    (hmid : ∀ s₀ s₁, Pre₁ s₀ → Post₁ s₀ s₁ → Pre₂ s₁ := by grind)
    (hpost : ∀ s₀ s₁ s₂, Pre₁ s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂ := by grind) :
    FragmentSpec (p₁ ++ p₂) Pre₁ Post L := by
  intro s₀ hp
  refine eventually_trans _ _ _ _
    (Eventually.append_left p₁ p₂ _ _ (@hs₁ (layout.take p₁) s₀ hp)) ?_
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  have hpc₁ : pc₁ = (layout.drop p₁).start :=
    hpc₁.trans (Kraken.Program.addrOf_take_length p₁ p₂ (l := layout.toLayout))
  subst hpc₁
  refine eventually_weaken _ _ _ _ ?_
    (Eventually.append_right p₁ p₂ _ _ (@hs₂ (layout.drop p₁) s₁ (hmid s₀ s₁ hp hp₁)))
  rintro ⟨s₂, pc₂⟩ ⟨hpc₂, hp₂⟩
  exact ⟨hpc₂.trans ((Kraken.Program.addrOf_drop p₁ p₂ p₂.length (l := layout.toLayout)).trans
      (by rw [List.length_append])),
    hpost s₀ s₁ s₂ hp hp₁ hp₂⟩

theorem CallSpec.cons_label {lbl : Kraken.Label} {body : Program}
    [layout : WellFormedLayout (.label lbl :: body)] {L : Labels} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (h : ∀ [WellFormedLayout body], CallSpec body ra Pre Post (L := L)) :
    CallSpec (.label lbl :: body) ra Pre Post (L := L) := by
  intro s₀ hp
  letI l : WellFormedLayout ([.label lbl] ++ body) := layout
  simpa [CallSpec, Kraken.CallSpec, Kraken.Layout.size, Kraken.Layout.start, l] using
    Eventually.append_right [.label lbl] body _ _ (@h (l.drop [.label lbl]) s₀ hp)

theorem CallSpec.append {p₁ p₂ : Program} [layout : WellFormedLayout (p₁ ++ p₂)] {L : Labels}
    {ra : Int64} {Pre₁ Pre₂ : MachineData → Prop}
    {Post₁ Post₂ Post : MachineData → MachineData → Prop}
    (hs₁ : ∀ [WellFormedLayout p₁], FragmentSpec p₁ Pre₁ Post₁ L)
    (hs₂ : ∀ [WellFormedLayout p₂], CallSpec p₂ ra Pre₂ Post₂ (L := L))
    (hmid : ∀ s₀ s₁, Pre₁ s₀ → Post₁ s₀ s₁ → Pre₂ s₁ := by grind)
    (hpost : ∀ s₀ s₁ s₂, Pre₁ s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂ := by grind) :
    CallSpec (p₁ ++ p₂) ra Pre₁ Post (L := L) := by
  intro s₀ hp
  refine eventually_trans _ _ _ _
    (Eventually.append_left p₁ p₂ _ _ (@hs₁ (layout.take p₁) s₀ hp)) ?_
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  have hpc₁ : pc₁ = (layout.drop p₁).start :=
    hpc₁.trans (Kraken.Program.addrOf_take_length p₁ p₂ (l := layout.toLayout))
  subst hpc₁
  refine eventually_weaken _ _ _ _ ?_
    (Eventually.append_right p₁ p₂ _ _ (@hs₂ (layout.drop p₁) s₁ (hmid s₀ s₁ hp hp₁)))
  rintro ⟨s₂, pc₂⟩ ⟨hpc₂, hp₂⟩
  exact ⟨hpc₂, hpost s₀ s₁ s₂ hp hp₁ hp₂⟩

theorem CallSpec.of_label_cons {entry : Label} {body : Program}
    [layout : WellFormedLayout (.label entry :: body)] {L : Labels} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (h : ∀ [WellFormedLayout body], CallSpec body ra Pre Post (L := L)) :
    CallSpec (.label entry :: body) ra Pre Post (some entry)
      (Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  have hentry : (.label entry :: body).findIdx? (·.isLabel entry) = some 0 := by
    simp [List.findIdx?_cons, Kraken.Directive.isLabel]
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? hentry]
  intro s₀ hp
  rw [Kraken.Executable.addrOf_zero]
  exact CallSpec.append (layout := layout) (p₁ := [.label entry]) (p₂ := body)
    (Post₁ := fun s s' => s' = s)
    (FragmentSpec.of_addrOf_zero fun _ _ =>
      step_at (p := [.label entry]) (k := 0) (d := .label entry) rfl
        (Eventually.done _ ⟨rfl, rfl⟩))
    h (fun _ _ hp heq => heq ▸ hp) (fun _ _ _ _ heq hp => heq ▸ hp) s₀ hp

private theorem prog_split_of_slice {p sub : Program} {k : Nat}
    (hdrop : (p.drop k).take sub.length = sub) :
    p = (p.take k ++ sub) ++ p.drop (k + sub.length) := by
  have h1 : sub ++ p.drop (k + sub.length) = p.drop k := by
    rw [← List.drop_drop]
    exact congrArg (· ++ _) hdrop.symm |>.trans (List.take_append_drop sub.length (p.drop k))
  rw [List.append_assoc, h1, List.take_append_drop]

theorem CallSpec.of_slice {p sub : Program} [layout : WellFormedLayout p] {L : Labels}
    {k : Nat} {entry : Label} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {h : entry ∈ Kraken.Program.labels sub}
    (hdrop : (p.drop k).take sub.length = sub)
    (hs : ∀ [WellFormedLayout sub],
      sub.toExecutable.labels ⊆ p.toExecutable.labels →
      CallSpec sub ra Pre Post (some entry) h L) :
    CallSpec p ra Pre Post (some entry)
      (by
        rw [prog_split_of_slice hdrop]
        simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
        exact Or.inl (Or.inr h)) L := by
  have hsplit := prog_split_of_slice hdrop
  generalize hpre : p.take k = pre at hsplit
  generalize hpost : p.drop (k + sub.length) = post at hsplit
  subst hsplit
  letI l_pm : WellFormedLayout (pre ++ sub) := layout.take (pre ++ sub)
  letI l_sub : WellFormedLayout sub := l_pm.drop pre
  have hsub : sub.toExecutable.labels ⊆ ((pre ++ sub) ++ post).toExecutable.labels :=
    fun lbl addr ha =>
      labels_append_left_subset (pre ++ sub) post lbl addr
        (labels_append_right_subset pre sub lbl addr ha)
  intro s₀ hp
  have hmem_sub := label?_isSome_of_mem h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hmem_sub
  have ha' := hsub entry a ha
  have hget : (((pre ++ sub) ++ post).toExecutable.labels.label? entry).get
      (label?_isSome_of_mem (by
        simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
        exact Or.inl (Or.inr h))) = a := by simp [ha']
  dsimp only
  rw [hget]
  have hs' := @hs l_sub hsub s₀ hp
  have hget_sub : (sub.toExecutable.labels.label? entry).get hmem_sub = a := by simp [ha]
  dsimp only at hs'
  rw [hget_sub] at hs'
  exact Eventually.append_left (pre ++ sub) post _ _ (Eventually.append_right pre sub _ _ hs')

private theorem append_core_closed {p₁ p₂ : Program} [layout : WellFormedLayout (p₁ ++ p₂)]
    {ra : Int64} {Pre Pre₁ Pre₂ : MachineData → Prop}
    {Post₁ Post₂ Post : MachineData → MachineData → Prop}
    (hs₁ : letI := layout.take p₁; FragmentSpec p₁ Pre₁ Post₁)
    (hs₂ : letI := layout.drop p₁; CallSpec p₂ ra Pre₂ Post₂)
    (hpre : ∀ s₀, Pre s₀ → Pre₁ s₀)
    (hmid : ∀ s₀ s₁, Pre s₀ → Post₁ s₀ s₁ → Pre₂ s₁)
    (hpost : ∀ s₀ s₁ s₂, Pre s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂)
    (h₁ : p₁.LabelClosed) (h₂ : p₂.LabelClosed) :
    CallSpec (p₁ ++ p₂) ra Pre Post := by
  intro s₀ hp
  have hev₁ : Eventually (step1 (p₁ ++ p₂).toExecutable)
      (fun st => st.pc = (letI := layout.take p₁; p₁.toExecutable.addrOf p₁.length) ∧ Post₁ s₀ st.data)
      ⟨s₀, (layout.take p₁).start⟩ :=
    letI := layout.take p₁
    Eventually.append_left p₁ p₂ _ _
      (Eventually.mono_labels (labels_append_left_subset p₁ p₂) h₁ (hs₁ s₀ (hpre s₀ hp)))
  refine eventually_trans _ _ _ _ hev₁ ?_
  rintro ⟨s₁, pc₁⟩ ⟨rfl, hp₁⟩
  exact Kraken.Program.addrOf_take_length p₁ p₂ (l := layout.toLayout) ▸
    eventually_weaken _ _ _ _
      (fun _ ⟨hpc₂, hp₂⟩ => ⟨hpc₂, hpost s₀ s₁ _ hp hp₁ hp₂⟩)
      (letI := layout.drop p₁
       Eventually.append_right p₁ p₂ _ _
         (Eventually.mono_labels (labels_append_right_subset p₁ p₂) h₂
           (hs₂ s₁ (hmid s₀ s₁ hp hp₁))))

theorem CallSpec.append_closed {p₁ p₂ : Program} [layout : WellFormedLayout (p₁ ++ p₂)]
    {ra : Int64} {Pre Pre₁ Pre₂ : MachineData → Prop}
    {Post₁ Post₂ Post : MachineData → MachineData → Prop}
    (hs₁ : ∀ [WellFormedLayout p₁], FragmentSpec p₁ Pre₁ Post₁)
    (hs₂ : ∀ [WellFormedLayout p₂], CallSpec p₂ ra Pre₂ Post₂)
    (hpre : ∀ s₀, Pre s₀ → Pre₁ s₀ := by first | exact fun _ h => h | grind)
    (hmid : ∀ s₀ s₁, Pre s₀ → Post₁ s₀ s₁ → Pre₂ s₁ := by grind)
    (hpost : ∀ s₀ s₁ s₂, Pre s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂ := by
      first | exact fun _ s₁ _ _ h₁ h₂ => Exists.intro s₁ (And.intro h₁ h₂) | grind)
    (h₁ : p₁.LabelClosed := by solve_side) (h₂ : p₂.LabelClosed := by solve_side) :
    CallSpec (p₁ ++ p₂) ra Pre Post :=
  append_core_closed (@hs₁ (layout.take p₁)) (@hs₂ (layout.drop p₁)) hpre hmid hpost h₁ h₂

theorem FragmentSpec.append_closed {p₁ p₂ : Program} [layout : WellFormedLayout (p₁ ++ p₂)]
    {Pre Pre₁ Pre₂ : MachineData → Prop} {Post₁ Post₂ Post : MachineData → MachineData → Prop}
    (hs₁ : ∀ [WellFormedLayout p₁], FragmentSpec p₁ Pre₁ Post₁)
    (hs₂ : ∀ [WellFormedLayout p₂], FragmentSpec p₂ Pre₂ Post₂)
    (hpre : ∀ s₀, Pre s₀ → Pre₁ s₀ := by first | exact fun _ h => h | grind)
    (hmid : ∀ s₀ s₁, Pre s₀ → Post₁ s₀ s₁ → Pre₂ s₁ := by grind)
    (hpost : ∀ s₀ s₁ s₂, Pre s₀ → Post₁ s₀ s₁ → Post₂ s₁ s₂ → Post s₀ s₂ := by
      first | exact fun _ s₁ _ _ h₁ h₂ => Exists.intro s₁ (And.intro h₁ h₂) | grind)
    (h₁ : p₁.LabelClosed := by solve_side) (h₂ : p₂.LabelClosed := by solve_side) :
    FragmentSpec (p₁ ++ p₂) Pre Post := by
  rw [FragmentSpec, Kraken.FragmentSpec, List.length_append,
    ← Kraken.Program.addrOf_drop p₁ p₂ p₂.length (l := layout.toLayout)]
  exact append_core_closed (@hs₁ (layout.take p₁)) (@hs₂ (layout.drop p₁)) hpre hmid hpost h₁ h₂

theorem CallSpec.cons_label_closed {lbl : Kraken.Label} {body : Program}
    [layout : WellFormedLayout (.label lbl :: body)] {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (h : ∀ [WellFormedLayout body], CallSpec body ra Pre Post)
    (hbound : body.LabelClosed := by solve_side) :
    CallSpec (.label lbl :: body) ra Pre Post := by
  intro s₀ hp
  letI l : WellFormedLayout ([.label lbl] ++ body) := layout
  simpa [CallSpec, Kraken.CallSpec, Kraken.Layout.size, Kraken.Layout.start, l] using
    Eventually.append_right [.label lbl] body _ _
      (letI := l.drop [.label lbl]
       Eventually.mono_labels (labels_append_right_subset [.label lbl] body) hbound (@h _ s₀ hp))

theorem CallSpec.of_slice_closed {p sub : Program} [layout : WellFormedLayout p]
    {entry : Option Kraken.Label} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {hsub : match (generalizing := false) entry with
      | none => True | some e => e ∈ Kraken.Program.labels sub}
    (hs : ∀ [WellFormedLayout sub], CallSpec sub ra Pre Post entry hsub)
    (k : Nat := entry.elim 0 fun e => p.findIdx (·.isLabel e) - sub.findIdx (·.isLabel e))
    (hdrop : (p.drop k).take sub.length = sub := by first | decide +kernel | rfl)
    (hk : entry = none → k = 0 := by
      intro h; first | exact (Option.some_ne_none _ h).elim | rfl | (rw [h] <;> rfl))
    (hbound : sub.LabelClosed := by solve_side) :
    CallSpec p ra Pre Post entry (by
      cases entry with
      | none => trivial
      | some e => grind [Kraken.Program.labels, List.mem_of_mem_drop, List.mem_of_mem_take]) := by
  cases entry with
  | none =>
    have hsplit : p = sub ++ p.drop sub.length := by grind [List.take_append_drop]
    generalize p.drop sub.length = post at hsplit
    subst hsplit
    exact fun s₀ hpre =>
      Eventually.append_left sub post _ _
        (letI := layout.take sub
         Eventually.mono_labels (labels_append_left_subset sub post) hbound (@hs _ s₀ hpre))
  | some e =>
    have hsplit : p = (p.take k ++ sub) ++ p.drop (k + sub.length) := by
      grind [List.take_append_drop, List.drop_drop]
    generalize p.take k = pre at hsplit
    generalize p.drop (k + sub.length) = post at hsplit
    subst hsplit
    letI l_pm : WellFormedLayout (pre ++ sub) := layout.take (pre ++ sub)
    letI l_sub : WellFormedLayout sub := l_pm.drop pre
    have hsub_labels : sub.toExecutable.labels ⊆ ((pre ++ sub) ++ post).toExecutable.labels :=
      fun lbl addr ha =>
        labels_append_left_subset (pre ++ sub) post lbl addr
          (labels_append_right_subset pre sub lbl addr ha)
    intro s₀ hpre
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (label?_isSome_of_mem hsub)
    simpa [ha, hsub_labels e a ha] using
      Eventually.mono_of_zeroSizePrefix
        (fun pc hpc => by
          rw [Kraken.Program.directivesAtAddress_append_left (pre ++ sub) post pc
            (Kraken.Program.containsAddr_append_right pre sub pc hpc)]
          exact Kraken.Program.directivesAtAddress_append_right pre sub pc hpc)
        (Eventually.mono_labels hsub_labels hbound (@hs l_sub s₀ hpre))

@[simp, ksimp] theorem bv64_drop0_take64 (x : BitVec 64) :
    (x.drop 0).take 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, BitVec.drop, hi]

@[ksimp] theorem bv64_ofNat_toNat_shr0 (x : BitVec 64) :
    BitVec.ofNat 64 (x.toNat >>> 0) = x := by
  simp

@[ksimp] theorem bv64_ofInt_ofBytes_toBytes (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toInt)) = x :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl x

@[ksimp] theorem bv64_ofInt_zero :
    BitVec.ofInt 64 0 = 0#64 := rfl

@[ksimp] theorem bv64_ofInt_int64_toInt (x : Int64) :
    BitVec.ofInt 64 x.toInt = x.toBitVec := by
  grind

@[ksimp] theorem bv64_rip_addr_ksimp (X Y off : Int64) :
    X.toBitVec + (Y + off - X).toBitVec = Y.toBitVec + off.toBitVec := by
  grind

@[ksimp] theorem bv64_add_int64_zero (x : BitVec 64) :
    x + (0 : Int64).toBitVec = x := by
  simp

@[ksimp] theorem int64_toBitVec_ofNat_ksimp (n : Nat) :
    (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl

@[simp, ksimp] theorem bv64_toAddressSize64 (x : BitVec 64) :
    letI : AddressSize := ⟨.W64⟩
    x.toAddressSize = x := by
  dsimp [BitVec.toAddressSize]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, hi]

@[ksimp] theorem get_low64 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W64) = regs.get64 r := by
  simp only [Reg64s.get, Reg.base, Reg.offset, Width.bits, bv64_drop0_take64]

@[ksimp] theorem set_low64 (regs : Reg64s) (r : Reg64) (v : BitVec 64) :
    regs.set (.low r .W64) v = regs.set64 r v := rfl

@[ksimp] theorem bv64_ofInt_add_disp (base : BitVec 64) (d : Int64) :
    BitVec.ofInt 64 (base.toInt + 0 + d.toInt) = base + d.toBitVec := by
  rw [Int.add_zero]
  apply BitVec.eq_of_toInt_eq
  change (BitVec.ofInt 64 (base.toInt + d.toBitVec.toInt)).toInt = (base + d.toBitVec).toInt
  simp [BitVec.toInt_ofInt, BitVec.toInt_add]

@[ksimp] theorem bv64_ofInt_add_zero (base : BitVec 64) :
    BitVec.ofInt 64 (base.toInt + 0 + (0 : Int64).toInt) = base := by
  rw [bv64_ofInt_add_disp]; simp

@[ksimp] theorem bv64_ofInt_rip_rel (upper lbl off : Int64) :
    BitVec.ofInt 64 (upper.toInt + 0 + (lbl + off - upper).toInt) = lbl.toBitVec + off.toBitVec := by
  change BitVec.ofInt 64 (upper.toBitVec.toInt + 0 + (lbl + off - upper).toInt) = _
  rw [bv64_ofInt_add_disp]
  simp only [Int64.toBitVec_sub, Int64.toBitVec_add]
  bv_omega

@[ksimp] theorem bv64_ofInt_rip_rel0 (upper lbl : Int64) :
    BitVec.ofInt 64 (upper.toInt + 0 + (lbl + 0 - upper).toInt) = lbl.toBitVec := by
  rw [bv64_ofInt_rip_rel]; simp

theorem rip_addr_interp {_ : Kraken.Labels} {lbl : Label} {laddr off : Int64}
    (hlbl : Kraken.label? lbl = some laddr)
    (regs : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp _ ⟨.W64⟩
      ⟨some .rip, none, .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩
      regs p = laddr.toBitVec + off.toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, Kraken.Labels.label!_of_label? hlbl]
  exact bv64_ofInt_rip_rel p.upper laddr off

theorem reg_addr_interp {_ : Kraken.Labels} (base : Reg64) (off : Int64)
    (regs : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp _ ⟨.W64⟩
      { base := some (.reg base), idx := none, disp := .int64 off }
      regs p = regs.get64 base + off.toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, bv64_toAddressSize64, BitVec.signed]
  exact bv64_ofInt_add_disp (regs.get64 base) off
