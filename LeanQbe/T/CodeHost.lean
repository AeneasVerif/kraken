module

public import LeanQbe.T.CodeLayout
public import LeanQbe.T.Slice

/-!
# Arch-Parametric Ambient Laid-Out Host Program (`CodeHost`)

Replaces the duplicated `Kraken/{X64,AArch64}/WP/Host.lean` modules with a single
architecture-independent `CodeHost Instr Const` class built directly over `Kraken.Layout`,
`Kraken.WellFormedLayout`, and `Kraken.LayoutSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Kraken (Label Directive Sized Program Executable Layout WellFormedLayout LayoutSpec)

private theorem takeWhile_eq_take_of {α : Type _} {p : α → Bool} {l : List α} {n : Nat}
    (hprior : ∀ k, k < n → ∀ c, l[k]? = some c → p c = true)
    (hhead : ∀ c, l[n]? = some c → p c = false) :
    l.takeWhile p = l.take n := by
  rw [List.takeWhile_eq_take_findIdx_not]
  by_cases hn : n < l.length
  · rw [(List.findIdx_eq hn).mpr ⟨by simp [hhead _ (List.getElem?_eq_getElem hn)],
      fun k hk => by simp [hprior k hk _ (List.getElem?_eq_getElem (by omega))]⟩]
  · rw [(List.take_of_length_le (Nat.le_of_not_lt hn) : l.take n = l), List.take_of_length_le]
    refine Nat.le_of_eq (List.findIdx_eq_length.mpr fun x hx => ?_).symm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp [hprior i (by omega) _ (List.getElem?_eq_getElem hi)]

private theorem exists_least_le {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ j, j ≤ n ∧ P j ∧ ∀ k, k < j → ¬P k := by
  induction n using Nat.strongRecOn with
  | ind n ih => grind

private theorem findSome?_eq_of_getElem? {α β : Type _} {f : α → Option β} {l : List α} {k : Nat}
    {a : α} {b : β} (hk : l[k]? = some a) (hf : f a = some b)
    (hprior : ∀ j, j < k → ∀ c, l[j]? = some c → f c = none) :
    l.findSome? f = some b := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [hf]
    | succ k =>
      rw [List.findSome?_cons, hprior 0 (Nat.succ_pos k) x (by simp)]
      exact ih (by simpa using hk)
        (fun j hj c hc => hprior (j + 1) (by omega) c (by simpa using hc))

@[expose] public section

/-- Arch-parametric ambient host program with a layout whose addresses determine byte offsets. -/
class CodeHost (Instr Const : Type) where
  prog : Program Instr Const
  layout : Layout prog
  /-- Two directives at the same address have the same offset in the executable. -/
  addr_determines_offset : ∀ j k,
    (@Layout.apply Instr Const prog layout).addrOf j =
      (@Layout.apply Instr Const prog layout).addrOf k →
    (@Layout.apply Instr Const prog layout).sizeBefore j =
      (@Layout.apply Instr Const prog layout).sizeBefore k

variable {Instr Const : Type}

instance [h : CodeHost Instr Const] : Layout h.prog := h.layout

/-- Laid-out executable for the ambient `CodeHost`. -/
abbrev CodeHost.exe [h : CodeHost Instr Const] : Executable Instr Const :=
  h.prog.toExecutable

/-- Address of the `k`-th directive in the ambient `CodeHost`. -/
abbrev CodeHost.addrOf [h : CodeHost Instr Const] (k : Nat) : Int64 :=
  h.exe.addrOf k

/-- Byte size of the `i`-th directive in the ambient `CodeHost`. -/
abbrev CodeHost.size [h : CodeHost Instr Const] (i : Nat) : Nat :=
  h.layout.size i

/-- Concrete `CodeHost` from a program and `LayoutSpec` keeping total size `< 2 ^ 64` bytes. -/
abbrev CodeHost.ofLayout (prog : Program Instr Const) (layout : LayoutSpec Instr Const)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) : CodeHost Instr Const where
  prog := prog
  layout := layout.toLayout prog
  addr_determines_offset _ _ h :=
    Kraken.Executable.sizeBefore_eq_of_addrOf_eq _
      (by simpa [LayoutSpec.apply, Layout.apply] using hsmall) h

/-- Lift an upstream `Kraken.WellFormedLayout` directly into a `CodeHost`. -/
abbrev CodeHost.ofWellFormedLayout (prog : Program Instr Const)
    [l : WellFormedLayout prog] : CodeHost Instr Const where
  prog := prog
  layout := l.toLayout
  addr_determines_offset _ _ h :=
    Kraken.Program.sizeBefore_eq_of_addrOf_eq prog h

/-- Address lookup map for the ambient `CodeHost` matching `Executable.labels`. -/
def CodeHost.labels [DecidableEq Instr] [DecidableEq Const] [h : CodeHost Instr Const]
    (l : Label) : Option Int64 :=
  h.exe.withAddresses.findSome?
    (fun { directive, addr, .. } => if directive = .label l then .some addr else .none)

/-- No label is defined twice in the host program. `CodeHost` does not provide this. -/
abbrev CodeHost.LabelsUnique [h : CodeHost Instr Const] : Prop :=
  ∀ (i j : Nat) (l : Label),
    h.prog[i]? = some (.label l) → h.prog[j]? = some (.label l) → i = j

/-- Labels defined by `p`, in order. `LabelsUnique` holds if this list has no duplicates. -/
abbrev definedLabels (p : Program Instr Const) : List Label :=
  p.filterMap fun | .label l => some l | _ => none

end

public section

variable {Instr Const : Type}

theorem CodeHost.sizeBefore_eq_of_addrOf_eq [h : CodeHost Instr Const] {j k : Nat}
    (heq : h.addrOf j = h.addrOf k) :
    h.exe.sizeBefore j = h.exe.sizeBefore k :=
  h.addr_determines_offset j k heq

theorem CodeHost.exe_getElem? [h : CodeHost Instr Const] (i : Nat) :
    h.exe.program[i]? =
      h.prog[i]?.map (fun d => { directive := d, size := h.layout.size i }) :=
  Layout.apply_getElem? h.prog i

theorem CodeHost.addrOf_succ [h : CodeHost Instr Const] {k : Nat}
    {d : Directive Instr Const} (hd : h.prog[k]? = some d) :
    h.addrOf (k + 1) = h.addrOf k + .ofNat (h.layout.size k) :=
  Kraken.Executable.addrOf_succ _
    (c := { directive := d, size := h.layout.size k }) (by rw [h.exe_getElem?, hd]; rfl)

theorem CodeHost.directivesAtAddress_addrOf [h : CodeHost Instr Const] {k : Nat}
    {c : Sized (Directive Instr Const)} (hc : h.exe.program[k]? = some c) (hz : 0 < c.size) :
    ∃ pre : List (Sized (Directive Instr Const)),
      h.exe.directivesAtAddress (h.addrOf k) = pre ++ [c] ∧
      ∀ c ∈ pre, c.size = 0 := by
  obtain ⟨j, hjk, hj, hmin⟩ :=
    exists_least_le (P := fun i => h.exe.addrOf i = h.exe.addrOf k) rfl
  have hsize := h.sizeBefore_eq_of_addrOf_eq hj
  have hpre : ∀ c ∈ (h.exe.program.drop j).take (k - j), c.size = 0 := by
    have := h.exe.sizeBefore_add j (k - j)
    rw [Nat.add_sub_cancel' hjk] at this
    have hsum : (((h.exe.program.drop j).take (k - j)).map (·.size)).sum = 0 := by omega
    exact fun c hc => List.sum_eq_zero_iff_forall_eq_nat.mp hsum _ (List.mem_map_of_mem hc)
  have haddr : ∀ m, j ≤ m → m ≤ k → h.exe.addrOf m = h.exe.addrOf k := fun m hjm hmk => by
    grind [Kraken.Executable.addrOf, h.exe.sizeBefore_mono hjm, h.exe.sizeBefore_mono hmk]
  have hnext : h.exe.addrOf (k + 1) ≠ h.exe.addrOf k := fun heq => by
    grind [h.sizeBefore_eq_of_addrOf_eq heq]
  refine ⟨(h.exe.program.drop j).take (k - j), ?_, hpre⟩
  show ((h.exe.withAddresses.dropWhile
    (·.addr ≠ h.exe.addrOf k)).takeWhile (·.addr = h.exe.addrOf k)).map (·.toSized) = _
  rw [Kraken.Executable.withAddresses_dropWhile_addrOf _ j k hj hmin,
    takeWhile_eq_take_of (n := k - j + 1)]
  · rw [List.map_take, List.map_drop, Kraken.Executable.withAddresses_map_snd, List.take_add_one,
      List.getElem?_drop, Nat.add_sub_cancel' hjk, hc]
    rfl
  · intro m hm c hc
    have := haddr (j + m) (by omega) (by omega)
    grind [Kraken.Executable.getElem?_withAddresses_eq]
  · intro c hc
    grind [Kraken.Executable.getElem?_withAddresses_eq]

theorem CodeHost.label?_eq_some_of_addrOf [DecidableEq Instr] [DecidableEq Const]
    [h : CodeHost Instr Const] {l : Label} {k : Nat}
    (hk : h.prog[k]? = some (.label l))
    (hfirst : ∀ j, j < k → h.prog[j]? ≠ some (.label l)) :
    h.labels l = some (h.addrOf k) := by
  show h.exe.withAddresses.findSome? _ = some (h.addrOf k)
  rw [findSome?_eq_of_getElem? (k := k)
    (a := { directive := .label l, size := h.layout.size k, addr := h.exe.addrOf k })
    (b := h.exe.addrOf k)]
  · rw [Kraken.Executable.getElem?_withAddresses_eq, h.exe_getElem?, hk]
    rfl
  · simp
  · intro j hj c hc
    rw [Kraken.Executable.getElem?_withAddresses_eq, h.exe_getElem?] at hc
    cases hd : h.prog[j]? with
    | none => simp [hd] at hc
    | some d =>
      simp only [hd, Option.map_some, Option.some.injEq] at hc
      subst hc
      have hne : d ≠ .label l := fun e => hfirst j hj (by rw [hd, e])
      simp [hne]

theorem CodeHost.label!_eq_addrOf [DecidableEq Instr] [DecidableEq Const]
    [h : CodeHost Instr Const] {label! : Label → Int64}
    (hOf : ∀ {l a}, h.labels l = some a → label! l = a)
    {l : Label} {k : Nat} (hk : h.prog[k]? = some (.label l))
    (hfirst : ∀ j, j < k → h.prog[j]? ≠ some (.label l)) :
    label! l = h.addrOf k :=
  hOf (h.label?_eq_some_of_addrOf hk hfirst)

theorem CodeHost.label?_eq_none [DecidableEq Instr] [DecidableEq Const]
    [h : CodeHost Instr Const] {l : Label}
    (hnone : ∀ i : Nat, h.prog[i]? ≠ some (.label l)) :
    h.labels l = none := by
  show h.exe.withAddresses.findSome? _ = none
  rw [List.findSome?_eq_none_iff]
  intro x hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  rw [Kraken.Executable.getElem?_withAddresses_eq, h.exe_getElem?] at hi
  cases hd : h.prog[i]? with
  | none => simp [hd] at hi
  | some d =>
    simp only [hd, Option.map_some, Option.some.injEq] at hi
    subst hi
    have hne : d ≠ .label l := fun e => hnone i (by rw [hd, e])
    simp [hne]

theorem CodeHost.LabelsUnique.first [h : CodeHost Instr Const] (hu : h.LabelsUnique)
    {l : Label} {k : Nat} (hk : h.prog[k]? = some (.label l)) :
    ∀ j, j < k → h.prog[j]? ≠ some (.label l) :=
  fun j hj h' => Nat.ne_of_lt hj (hu j k l h' hk)

theorem CodeHost.label!_eq_addrOf_of_unique [DecidableEq Instr] [DecidableEq Const]
    [h : CodeHost Instr Const] {label! : Label → Int64}
    (hOf : ∀ {l a}, h.labels l = some a → label! l = a)
    (hu : h.LabelsUnique) {l : Label} {k : Nat} (hk : h.prog[k]? = some (.label l)) :
    label! l = h.addrOf k :=
  h.label!_eq_addrOf hOf hk (hu.first hk)

private theorem eq_of_nodup_definedLabels {p : Program Instr Const}
    (h : (definedLabels p).Nodup) :
    ∀ (i j : Nat) (l : Label), p[i]? = some (.label l) → p[j]? = some (.label l) → i = j := by
  induction p with
  | nil => simp
  | cons d p ih =>
    have hmem : ∀ {j : Nat} {l : Label},
        p[j]? = some (.label l : Directive Instr Const) → l ∈ definedLabels p := fun hj =>
      List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hj, rfl⟩
    have htail : (definedLabels p).Nodup := by
      cases d <;> simp_all [definedLabels]
    intro i j l hi hj
    cases i <;> cases j
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
      subst hi
      simp only [definedLabels, List.filterMap_cons, List.nodup_cons] at h
      exact absurd (hmem hj) h.1
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
      subst hj
      simp only [definedLabels, List.filterMap_cons, List.nodup_cons] at h
      exact absurd (hmem hi) h.1
    · simp only [List.getElem?_cons_succ] at hi hj
      rw [ih htail _ _ _ hi hj]

theorem CodeHost.labelsUnique_of_nodup [h : CodeHost Instr Const]
    (hnd : (definedLabels h.prog).Nodup) : h.LabelsUnique :=
  eq_of_nodup_definedLabels hnd

end

end LeanQbe.T
