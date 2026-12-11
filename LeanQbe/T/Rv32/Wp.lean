module

public import Kraken.RISCV.OmniSemantics

/-!
# Ambient Host Program and Weakest Preconditions for RISC-V

Provides `Kraken.RISCV.WP.IsInfixAt`, `Kraken.RISCV.Host`, and `Kraken.RISCV.Program.wp`
directly over `Kraken.RISCV.OmniSemantics` (zero edits to `Kraken/*`).
-/

set_option autoImplicit false

public section

namespace Kraken.RISCV.WP

/-! ## Self-contained `IsInfixAt` for contiguous list slices -/

universe u

/-- `IsInfixAt l₁ l₂ k` means `l₁` occurs contiguously inside `l₂` starting at index `k`. -/
@[expose] def IsInfixAt {α : Type u} (l₁ l₂ : List α) (k : Nat) : Prop :=
  l₁.IsPrefix (l₂.drop k)

variable {α : Type u} {l₁ l₂ a b : List α} {d : α} {k : Nat}

theorem isInfixAt_iff_getElem? :
    IsInfixAt l₁ l₂ k ↔ ∀ i (h : i < l₁.length), l₂[k + i]? = some l₁[i] := by
  simp [IsInfixAt, List.prefix_iff_getElem?, List.getElem?_drop]

theorem IsInfixAt.isInfix (h : IsInfixAt l₁ l₂ k) : l₁ <:+: l₂ :=
  List.IsInfix.trans (List.IsPrefix.isInfix (show l₁ <+: l₂.drop k from h))
    (List.drop_suffix k l₂).isInfix

theorem isInfix_iff_exists_isInfixAt : l₁ <:+: l₂ ↔ ∃ k, IsInfixAt l₁ l₂ k := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.isInfix⟩
  obtain ⟨k, -, h⟩ := List.infix_iff_getElem?.mp h
  exact ⟨k, isInfixAt_iff_getElem?.mpr fun i hi => by rw [Nat.add_comm]; exact h i hi⟩

theorem IsInfixAt.cons (h : IsInfixAt (d :: l₁) l₂ k) :
    l₂[k]? = some d ∧ IsInfixAt l₁ l₂ (k + 1) := by
  have hk : k < l₂.length := by
    have := h.length_le; grind
  unfold IsInfixAt at h ⊢
  rw [List.drop_eq_getElem_cons hk, List.cons_prefix_iff] at h
  grind

theorem IsInfixAt.append (h : IsInfixAt (a ++ b) l₂ k) :
    IsInfixAt a l₂ k ∧ IsInfixAt b l₂ (k + a.length) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨b ++ t, by rw [← ht, List.append_assoc]⟩, ⟨t, ?_⟩⟩
  rw [← List.drop_drop, ← ht, List.append_assoc, List.drop_left]

theorem exists_isPrefixOf_drop [DecidableEq α] (h : l₁ <:+: l₂) :
    ∃ k, k ∈ List.range (l₂.length + 1) ∧ l₁.isPrefixOf (l₂.drop k) := by
  obtain ⟨k, hk⟩ := isInfix_iff_exists_isInfixAt.mp h
  replace hk : l₁ <+: l₂.drop k := hk
  refine ⟨min k l₂.length, List.mem_range.mpr (by omega), List.isPrefixOf_iff_prefix.mpr ?_⟩
  by_cases hkl : k ≤ l₂.length
  · rw [Nat.min_eq_left hkl]
    exact hk
  · have hnil : l₁ = [] :=
      List.prefix_nil.mp (by rwa [List.drop_eq_nil_of_le (by omega)] at hk)
    rw [hnil]
    exact List.nil_prefix

@[expose] def infixIdx [DecidableEq α] (l₁ l₂ : List α) (h : l₁ <:+: l₂) : Nat :=
  ((List.range (l₂.length + 1)).find? fun k => l₁.isPrefixOf (l₂.drop k)).get
    (List.find?_isSome.mpr (exists_isPrefixOf_drop h))

theorem isInfixAt_infixIdx [DecidableEq α] (h : l₁ <:+: l₂) :
    IsInfixAt l₁ l₂ (infixIdx l₁ l₂ h) := by
  have hp := List.find?_some (p := fun k => l₁.isPrefixOf (l₂.drop k))
    (Option.some_get (List.find?_isSome.mpr (exists_isPrefixOf_drop h))).symm
  exact List.isPrefixOf_iff_prefix.mp hp

end Kraken.RISCV.WP

namespace Kraken.RISCV

/-! ## Ambient laid-out host program -/

open Kraken (Layout WellFormedLayout Labels)

class Host where
  prog : Program
  layout : WellFormedLayout prog

instance [Host] : WellFormedLayout Host.prog := Host.layout

@[expose] def Host.exe [Host] : Executable := Host.prog.toExecutable

@[expose] def Host.addrOf [Host] (k : Nat) : Int64 := Host.exe.addrOf k

abbrev Host.size [Host] (i : Nat) : Nat := Host.layout.size i

instance [Host] : Labels := Kraken.Executable.labels Host.exe

theorem Host.sizeBefore_eq_of_addrOf_eq [Host] {j k : Nat} (h : Host.addrOf j = Host.addrOf k) :
    Host.exe.sizeBefore j = Host.exe.sizeBefore k :=
  Kraken.Program.sizeBefore_eq_of_addrOf_eq Host.prog h

@[expose] def Host.startAddr [Host] {p : Program} (h : p <:+: Host.prog) : Int64 :=
  Host.addrOf (WP.infixIdx p Host.prog h)

@[expose] def Host.endAddr [Host] {p : Program} (h : p <:+: Host.prog) : Int64 :=
  Host.addrOf (WP.infixIdx p Host.prog h + p.length)

export Host (startAddr endAddr)

theorem Host.exe_getElem? [Host] (i : Nat) :
    Host.exe.program[i]? =
      Host.prog[i]?.map (fun d => { directive := d, size := Host.layout.size i }) :=
  Kraken.Layout.apply_getElem? Host.prog i

theorem Host.addrOf_succ [Host] {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d) :
    Host.addrOf (k + 1) = Host.addrOf k + .ofNat (Host.layout.size k) :=
  Kraken.Executable.addrOf_succ _
    (c := { directive := d, size := Host.layout.size k }) (by rw [Host.exe_getElem?, hd]; rfl)

theorem Host.directivesAtAddress_addrOf [Host] {k : Nat} {d : Directive}
    (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k) :
    Kraken.ZeroSizePrefix (Host.exe.directivesAtAddress (Host.addrOf k))
      [{ directive := d, size := Host.layout.size k }] :=
  Kraken.Program.directivesAtAddress_addrOf Host.prog hd hz

/-! ## Label resolution -/

/-- No label is defined twice in the host program (guaranteed by `WellFormedLayout`). -/
@[expose] def Host.LabelsUnique [Host] : Prop :=
  ∀ (i j : Nat) (l : Label),
    Host.prog[i]? = some (.label l) → Host.prog[j]? = some (.label l) → i = j

private theorem eq_of_nodup_labels {p : Program} (h : (Kraken.Program.labels p).Nodup) :
    ∀ (i j : Nat) (l : Label),
      p[i]? = some (.label l) → p[j]? = some (.label l) → i = j := by
  induction p with
  | nil => simp
  | cons d p ih =>
    have hmem : ∀ {j : Nat} {l : Label}, p[j]? = some (.label l : Directive) →
        l ∈ Kraken.Program.labels p := fun hj =>
      List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hj, rfl⟩
    have htail : (Kraken.Program.labels p).Nodup := by
      cases d <;> simp_all [Kraken.Program.labels]
    intro i j l hi hj
    cases i <;> cases j
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
      subst hi
      simp only [Kraken.Program.labels, List.filterMap_cons, List.nodup_cons] at h
      exact absurd (hmem hj) h.1
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
      subst hj
      simp only [Kraken.Program.labels, List.filterMap_cons, List.nodup_cons] at h
      exact absurd (hmem hi) h.1
    · simp only [List.getElem?_cons_succ] at hi hj
      rw [ih htail _ _ _ hi hj]

theorem Host.labelsUnique [Host] : Host.LabelsUnique :=
  eq_of_nodup_labels Host.layout.unique_labels

theorem Host.label?_eq_some_of_addrOf [Host] {l : Label} {k : Nat}
    (hk : Host.prog[k]? = some (.label l)) :
    Labels.label? l = some (Host.addrOf k) := by
  apply Kraken.label?_eq_some_addrOf
  obtain ⟨hk_lt, hk_eq⟩ := List.getElem?_eq_some_iff.mp hk
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hk_lt, by simp [hk_eq], ?_⟩
  intro j hj
  cases hdj : (Host.prog[j]).isLabel l with
  | false => exact Bool.false_ne_true
  | true =>
    have hj' : Host.prog[j]? = some (.label l) := by
      rw [List.getElem?_eq_getElem (by omega), Kraken.Directive.isLabel_iff.mp hdj]
    exact absurd (Host.labelsUnique j k l hj' hk) (Nat.ne_of_lt hj)

theorem Host.label!_eq_addrOf [Host] {l : Label} {k : Nat}
    (hk : Host.prog[k]? = some (.label l)) :
    Labels.label! l = Host.addrOf k :=
  Labels.label!_of_label? (Host.label?_eq_some_of_addrOf hk)

/-- A label that the host program does not define is unresolved (`label? l = none`). -/
theorem Host.label?_eq_none [Host] {l : Label}
    (h : ∀ i : Nat, Host.prog[i]? ≠ some (.label l)) : Labels.label? l = none := by
  show Host.exe.withAddresses.findSome? _ = none
  rw [List.findSome?_eq_none_iff]
  intro x hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?] at hi
  cases hd : Host.prog[i]? with
  | none => simp [hd] at hi
  | some d =>
    simp only [hd, Option.map_some, Option.some.injEq] at hi
    subst hi
    have hne : d ≠ .label l := fun e => h i (by rw [hd, e])
    have hfalse : d.isLabel l = false := by
      cases hbl : d.isLabel l
      · rfl
      · exact absurd (Kraken.Directive.isLabel_iff.mp hbl) hne
    simp [hfalse]

/-! ## Weakest precondition of a RISC-V program fragment -/

/-- Weakest precondition of a `Program` fragment embedded in a host program. -/
@[expose] def Program.wp (cfg : Config) [Host] (p : Program) (Q : MachineData cfg.bits → Prop)
    (E : Int64 → MachineData cfg.bits → Prop) (s : MachineData cfg.bits) : Prop :=
  ∀ k, WP.IsInfixAt p Host.prog k →
    Eventually (step1 cfg Host.exe)
      (fun st => (st.pc = Host.addrOf (k + p.length) ∧ Q st.data) ∨ E st.pc st.data)
      ⟨s, Host.addrOf k⟩

theorem Program.wp_mono {cfg : Config} [Host] {p : Program}
    {Q₁ Q₂ : MachineData cfg.bits → Prop} {E₁ E₂ : Int64 → MachineData cfg.bits → Prop}
    (hQ : ∀ s, Q₁ s → Q₂ s) (hE : ∀ a s, E₁ a s → E₂ a s)
    {s : MachineData cfg.bits} (h : Program.wp cfg p Q₁ E₁ s) :
    Program.wp cfg p Q₂ E₂ s :=
  fun k hk => eventually_trans _ _ _ _ (h k hk) fun _ hb => Eventually.done _ <|
    hb.imp (fun ⟨ha, hq⟩ => ⟨ha, hQ _ hq⟩) (hE _ _)

theorem Program.wp_cons {cfg : Config} [Host] {d : Directive} {p : Program}
    {Q : MachineData cfg.bits → Prop} {E : Int64 → MachineData cfg.bits → Prop}
    {s : MachineData cfg.bits}
    (h : Program.wp cfg [d] (fun s' => Program.wp cfg p Q E s') E s) :
    Program.wp cfg (d :: p) Q E s := by
  intro k hk
  obtain ⟨hd, hp⟩ := WP.IsInfixAt.append (a := [d]) hk
  refine eventually_trans _ _ _ _ (h k hd) ?_
  rintro ⟨s', a⟩ (⟨ha, hrun⟩ | hE)
  · dsimp only at ha hrun
    subst ha
    refine eventually_trans _ _ _ _ (hrun (k + 1) hp) fun _ hb => Eventually.done _ ?_
    rcases hb with ⟨hend, hq⟩ | hE
    · exact Or.inl ⟨by rw [hend, List.length_cons]; congr 1; omega, hq⟩
    · exact Or.inr hE
  · exact Eventually.done _ (Or.inr hE)

section
variable [Host]

theorem Host.eventually_of_interp (cfg : Config) {k : Nat} {d : Directive} {p : Program}
    (hdp : WP.IsInfixAt (d :: p) Host.prog k)
    {post : @Post (MachineState cfg.bits)} {s : MachineData cfg.bits}
    (h : (d.interp cfg s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (step1 cfg Host.exe) post ⟨s, Host.addrOf k⟩ :=
  Kraken.RISCV.eventually_of_interp cfg hdp.cons.1 h

end

/-- Soundness of `Program.wp` at a specific infix position `k` of `Host.prog`. -/
theorem Program.step1_of_wp_at {cfg : Config} [Host] {p : Program}
    {Q : MachineData cfg.bits → Prop} {E : Int64 → MachineData cfg.bits → Prop}
    {s : MachineData cfg.bits} {post : @Post (MachineState cfg.bits)} {k : Nat}
    (hk : WP.IsInfixAt p Host.prog k) (hwp : p.wp cfg Q E s)
    (hQ : ∀ s', Q s' → post ⟨s', Host.addrOf (k + p.length)⟩)
    (hE : ∀ a s', E a s' → post ⟨s', a⟩) :
    Eventually (step1 cfg Host.exe) post ⟨s, Host.addrOf k⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (hwp k hk)
  rintro ⟨s', a⟩ (⟨ha, hq⟩ | he)
  · dsimp only at ha
    rw [ha]
    exact hQ s' hq
  · exact hE a s' he

/-- Soundness of `Program.wp` at the first occurrence of `p` in `Host.prog`. -/
theorem Program.step1_of_wp {cfg : Config} [Host] {p : Program}
    {Q : MachineData cfg.bits → Prop} {E : Int64 → MachineData cfg.bits → Prop}
    {s : MachineData cfg.bits} {post : @Post (MachineState cfg.bits)}
    (h : p <:+: Host.prog) (hwp : p.wp cfg Q E s)
    (hQ : ∀ s', Q s' → post ⟨s', endAddr h⟩) (hE : ∀ a s', E a s' → post ⟨s', a⟩) :
    Eventually (step1 cfg Host.exe) post ⟨s, startAddr h⟩ :=
  Program.step1_of_wp_at (WP.isInfixAt_infixIdx h) hwp hQ hE

/-! ## Step lemmas indexed by a position of the host program -/

section
variable [Host]

/-- Continuation-passing form of `Host.eventually_of_interp`. -/
theorem Host.eventually_of_interp_cps (cfg : Config) {i : Nat} {d : Directive}
    {post : @Post (MachineState cfg.bits)} {s : MachineData cfg.bits}
    (hi : Host.prog[i]? = some d)
    (h : (d.interp cfg s ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All
        (fun st => Eventually (step1 cfg Host.exe) post st)) :
    Eventually (step1 cfg Host.exe) post ⟨s, Host.addrOf i⟩ :=
  step_at cfg hi h

/-- One step at a directive of positive size is equivalent to interpreting that directive. -/
theorem Host.step1_iff_interp (cfg : Config) {k : Nat} {d : Directive}
    (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k)
    {post : @Post (MachineState cfg.bits)} {s : MachineData cfg.bits} :
    step1 cfg Host.exe ⟨s, Host.addrOf k⟩ post ↔
      (d.interp cfg s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post := by
  have hpre := Host.directivesAtAddress_addrOf hd hz
  rw [Host.addrOf_succ hd]
  unfold step1 Executable.step
  change (Directives.interp cfg (Host.prog.toExecutable.directivesAtAddress (Host.addrOf k)) s
    (Host.addrOf k) _).All post ↔ _
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hpre]
  rfl

/-- Labels are skipped in `Eventually`. -/
theorem Host.eventually_label (cfg : Config) {i : Nat} {l : Label}
    {post : @Post (MachineState cfg.bits)} {s : MachineData cfg.bits}
    (hi : Host.prog[i]? = some (.label l))
    (h : Eventually (step1 cfg Host.exe) post ⟨s, Host.addrOf (i + 1)⟩) :
    Eventually (step1 cfg Host.exe) post ⟨s, Host.addrOf i⟩ :=
  Host.eventually_of_interp_cps cfg hi h

end

/-! ## Sequencing rules for `Program.wp` -/

theorem Program.wp_nil {cfg : Config} [Host] {Q : MachineData cfg.bits → Prop}
    {E : Int64 → MachineData cfg.bits → Prop} {s : MachineData cfg.bits}
    (h : Q s) : Program.wp cfg [] Q E s :=
  fun _ _ => .done _ (Or.inl ⟨rfl, h⟩)

/-- `Program.wp` of a single directive, by interpreting it at every position where it occurs. -/
theorem Program.wp_singleton {cfg : Config} [Host] {d : Directive}
    {Q : MachineData cfg.bits → Prop} {E : Int64 → MachineData cfg.bits → Prop}
    {s : MachineData cfg.bits}
    (h : ∀ k, Host.prog[k]? = some d →
      (d.interp cfg s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All
          (fun st => (st.pc = Host.addrOf (k + 1) ∧ Q st.data) ∨ E st.pc st.data)) :
    Program.wp cfg [d] Q E s :=
  fun k hk => Host.eventually_of_interp cfg hk (h k hk.cons.1)

theorem Program.wp_label {cfg : Config} [Host] {l : Label}
    {Q : MachineData cfg.bits → Prop} {E : Int64 → MachineData cfg.bits → Prop}
    {s : MachineData cfg.bits} (h : Q s) : Program.wp cfg [.label l] Q E s :=
  fun _ hk => Host.eventually_label cfg hk.cons.1 (.done _ (Or.inl ⟨rfl, h⟩))

theorem Program.wp_append {cfg : Config} [Host] {p q : Program}
    {Q : MachineData cfg.bits → Prop} {E : Int64 → MachineData cfg.bits → Prop}
    {s : MachineData cfg.bits}
    (h : Program.wp cfg p (fun s' => Program.wp cfg q Q E s') E s) :
    Program.wp cfg (p ++ q) Q E s := by
  intro k hk
  obtain ⟨hp, hq⟩ := WP.IsInfixAt.append hk
  refine eventually_trans _ _ _ _ (h k hp) ?_
  rintro ⟨s', a⟩ (⟨ha, hrun⟩ | hE)
  · dsimp only at ha hrun
    subst ha
    refine eventually_trans _ _ _ _ (hrun (k + p.length) hq) fun _ hb => Eventually.done _ ?_
    rcases hb with ⟨hend, hq'⟩ | hE
    · exact Or.inl ⟨by rw [hend, List.length_append, Nat.add_assoc], hq'⟩
    · exact Or.inr hE
  · exact Eventually.done _ (Or.inr hE)

end Kraken.RISCV
