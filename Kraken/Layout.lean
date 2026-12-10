module

import Kraken.ForLean
public import Kraken.Data.List.Infix
public import Lean.ToExpr

@[expose] public section

/-
Common Kraken executable layout.
-/

namespace Kraken

abbrev Label := String

class Labels where label? : Label → Option Int64
export Labels (label?)

/-- `L₁ ⊆ L₂` means every label resolved by `L₁` resolves to the same address in `L₂`. -/
instance : HasSubset Labels where
  Subset L₁ L₂ := ∀ l a, L₁.label? l = some a → L₂.label? l = some a

-- This prevents proofs from reasoning about the concrete value of
-- unresolvedLabel -- see
-- https://leanprover.zulipchat.com/#narrow/channel/639556-Kraken/topic/non-existing.20labels.20resolve.20to.20address.20.28-1.29/near/630167467
-- for a rationale.
opaque unresolvedLabel (l : Label) : Int64 :=
  panic! s!"unresolved label: {l}"

def Labels.label! [Labels] (l : Label) : Int64 :=
  match label? l with
  | .some a => a
  | .none => unresolvedLabel l

export Labels (label!)

@[simp]
theorem Labels.label!_of_label? {_ : Labels} {l : Label} {a : Int64} (h : label? l = some a) :
    label! l = a := by
  simp [label!, h]

theorem Labels.label!_mono {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂) {l : Label}
    (h : (L₁.label? l).isSome) :
    @Labels.label! L₁ l = @Labels.label! L₂ l := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  rw [Labels.label!_of_label? ha, Labels.label!_of_label? (hL l a ha)]

instance : Repr ByteArray where reprPrec _ _ := "<opaque byte array>"

deriving instance Lean.ToExpr for ByteArray

inductive Directive (Instr Const : Type) where
  | instr (_ : Instr)
  | label (_ : Label)
  | byteArray (arr : ByteArray)
  /-- A data word of `bytes` bytes whose value is a symbolic constant, e.g. a label or a
  difference of labels (a relocation). It is never executed. Jump tables (`.long .Lcase - .Ltable`)
  and pointer tables (`.quad fn`) are the typical uses. -/
  | word (bytes : Nat) (e : Const)
  -- TODO: optional third argument, with the caveat that `.align 16,,0` is valid syntax
  | align (alignment : Nat) (pad : Option Nat)
  | nop (size : Option Nat)
  | nops (bytes : Nat)
  deriving DecidableEq, Repr, Hashable, BEq, Lean.ToExpr

structure Sized Directive where
  directive : Directive
  size : Nat

/-- `ds₁` is `ds₂` preceded by zero-size directives. -/
def ZeroSizePrefix {D : Type} (ds₁ ds₂ : List (Sized D)) : Prop :=
  ∃ pre, ds₁ = pre ++ ds₂ ∧ ∀ c ∈ pre, c.size = 0

abbrev Program Instr Const := List (Directive Instr Const)

structure Executable (Instr Const : Type) where
  startAddr : Int64
  program : List (Sized (Directive Instr Const))

structure MachineState (Data : Type) where
  data : Data
  pc : Int64

variable {Instr Const : Type}

/-- A placement of a program in memory. We have `instrSize` implemented as a `Nat → Nat` because on X64 the same directive might be encoded in different ways in different parts of the program. -/
class Layout (p : Program Instr Const) where
  start : Int64 -- NOTE: Why is `start` a `Int64`?
  instrSize : Nat → Nat
  instrSize_pos : ∀ i, 0 < instrSize i
  alignSize : Nat → Nat

def Layout.size {p : Program Instr Const} [l : Layout p] (i : Nat) : Nat :=
  match p[i]? with
  | some <| .instr _ => l.instrSize i
  | some <| .label _ => 0
  | some <| .byteArray arr => arr.size
  | some <| .word bytes _ => bytes
  | some <| .align _ _ => l.alignSize i
  | some <| .nop _ => l.instrSize i
  | some <| .nops bytes => bytes
  | none => 0

def Program.size (p : Program Instr Const) [layout : Layout p] := p.mapIdx (fun idx _ => layout.size idx) |>.sum

def Program.labels (p : Program Instr Const) : List Label := p.filterMap fun
  | .label l => l
  | _ => none

-- NOTE: Maybe this should not be a property on `Layout`, but on `Program`...
class WellFormedLayout (p : Program Instr Const) extends Layout p where
  no_overflow : p.size < 2^64
  unique_labels : p.labels.Nodup

def Layout.apply (prog : Program Instr Const) (l : Layout prog) : Executable Instr Const :=
  {startAddr := l.start, program := prog.mapIdx (fun i directive => {directive, size := l.size i})}

abbrev Program.toExecutable (prog : Program Instr Const) [l : Layout prog] := l.apply prog

abbrev _root_.List.toExecutable (prog : Program Instr Const) [l : Layout prog] := l.apply prog

@[instance_reducible]
def Layout.drop (p₁ : Program Instr Const) {p₂} [l : Layout (p₁ ++ p₂)] : Layout p₂ where
  start := l.start + .ofNat (p₁.mapIdx (fun i _ => l.size i) |>.sum)
  instrSize i := l.instrSize (i + p₁.length)
  instrSize_pos i := l.instrSize_pos (i + p₁.length)
  alignSize i := l.alignSize (i + p₁.length)

@[instance_reducible]
def Layout.take (p₁ : Program Instr Const) {p₂} [l : Layout (p₁ ++ p₂)] : Layout p₁ where
  start := l.start
  instrSize i := l.instrSize i
  instrSize_pos := l.instrSize_pos
  alignSize i := l.alignSize i

@[simp]
theorem Layout.size_drop (p₁ : Program Instr Const) {p₂} [l : Layout (p₁ ++ p₂)]
    (i : Nat) :
    (l.drop p₁).size i = l.size (i + p₁.length) := by
  dsimp only [Layout.size, Layout.drop]
  rw [List.getElem?_append_right (Nat.le_add_left p₁.length i), Nat.add_sub_cancel]
  rfl

theorem Layout.size_take (p₁ : Program Instr Const) {p₂} [l : Layout (p₁ ++ p₂)]
    {i : Nat} (hi : i < p₁.length) :
    (l.take p₁).size i = l.size i := by
  dsimp only [Layout.size, Layout.take]
  rw [List.getElem?_append_left hi]
  rfl

@[local simp]
private theorem Layout.mapIdx_size_take (p₁ : Program Instr Const) {p₂} [l : Layout (p₁ ++ p₂)]
    {α : Type _} (f : Nat → Directive Instr Const → Nat → α) :
    (p₁.mapIdx fun i d => f i d ((l.take p₁).size i)) =
      p₁.mapIdx fun i d => f i d (l.size i) :=
  List.ext_getElem? fun i => by
    by_cases hi : i < p₁.length
    · simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Layout.size_take p₁ hi]
    · simp [List.getElem?_mapIdx, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

@[local simp]
private theorem Layout.mapIdx_size_take_const (p₁ : Program Instr Const) {p₂} [l : Layout (p₁ ++ p₂)] :
    (p₁.mapIdx fun i _ => (l.take p₁).size i) = p₁.mapIdx fun i _ => l.size i :=
  Layout.mapIdx_size_take p₁ (fun _ _ sz => sz)

theorem Program.size_append (p₁ p₂ : Program Instr Const) [layout : Layout (p₁ ++ p₂)] :
    (p₁ ++ p₂).size (layout := layout) = p₁.size (layout := layout.take p₁) + p₂.size (layout := layout.drop p₁)
    := by
  simp only [size, Layout.mapIdx_size_take_const, Layout.size_drop, List.mapIdx_append, List.sum_append]

@[instance_reducible]
nonrec def WellFormedLayout.drop (p₁ : Program Instr Const) {p₂} [l : WellFormedLayout (p₁ ++ p₂)] :
    WellFormedLayout p₂ := {l.toLayout.drop p₁ with
    no_overflow := by grind only [Program.size_append, WellFormedLayout]
    unique_labels := by grind [Program.labels, l.unique_labels]
  }

@[instance_reducible]
nonrec def WellFormedLayout.take (p₁ : Program Instr Const) {p₂} [l : WellFormedLayout (p₁ ++ p₂)] :
    WellFormedLayout p₁ := {l.toLayout.take p₁ with
    no_overflow := by grind only [Program.size_append, WellFormedLayout]
    unique_labels := by grind [Program.labels, l.unique_labels]
  }

structure Addressable (Directive : Type) extends Sized Directive where (addr : Int64)

variable (e : Executable Instr Const) (program : List (Sized (Directive Instr Const))) {c : Sized (Directive Instr Const)}

-- Returns each directive paired with its start address and size.
-- TODO: tail-recursive version for efficiency?
def Executable.withAddresses (e : Executable Instr Const) : List (Addressable (Directive Instr Const)) :=
  let {startAddr, program} := e
  match program with
  | [] => []
  | instr :: program =>
    {instr with addr := startAddr} :: Executable.withAddresses {startAddr := startAddr + .ofNat instr.size, program}
termination_by e.2

def Executable.directivesAtAddress (a : Int64) : List (Sized (Directive Instr Const)) :=
  let starts_at_a := e.withAddresses.dropWhile (·.addr ≠ a)
  (starts_at_a.takeWhile (·.addr = a)).map (·.toSized)

theorem Executable.withAddresses_map_snd (startAddr : Int64) :
    (Executable.withAddresses {startAddr, program}).map (·.toSized) = program := by
  induction program generalizing startAddr <;> grind [Executable.withAddresses]

@[grind hom] theorem Int64.toBitVec_ofNat_grind (a : Nat) :
    (Int64.ofNat a).toBitVec = OfNat.ofNat a := by
  rw [Int64.toBitVec_ofNat']; rfl

/-- The sum of sizes of the first `n` directives of `e`. -/
def Executable.sizeBefore (n : Nat) : Nat :=
  ((e.program.take n).map (·.size)).sum

/--
The address of the `n`-th directive of `e`: the start address of `e` plus the sum of sizes of the
first `n` directives.
-/
def Executable.addrOf (n : Nat) : Int64 :=
  e.startAddr + .ofNat (e.sizeBefore n)

@[simp] theorem Executable.addrOf_zero : e.addrOf 0 = e.startAddr := by
  grind [sizeBefore, addrOf]

@[grind →] theorem Executable.sizeBefore_succ {n : Nat}
    (hc : e.program[n]? = some c) : e.sizeBefore (n + 1) = e.sizeBefore n + c.size := by
  simp [sizeBefore, List.take_add_one, hc]

theorem Executable.sizeBefore_add (j i : Nat) :
    e.sizeBefore (j + i) = e.sizeBefore j + (((e.program.drop j).take i).map (·.size)).sum := by
  simp [sizeBefore, List.take_add]

theorem Executable.sizeBefore_mono {j k : Nat}
    (h : j ≤ k) : e.sizeBefore j ≤ e.sizeBefore k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [sizeBefore_add]

theorem Executable.addrOf_succ {n : Nat}
    (hc : e.program[n]? = some c) : e.addrOf (n + 1) = e.addrOf n + .ofNat c.size := by
  grind [addrOf]

theorem Executable.getElem?_withAddresses_mk :
    ∀ (program : List (Sized (Directive Instr Const))) (startAddr : Int64) (k : Nat),
      (Executable.withAddresses {startAddr, program})[k]?
        = program[k]?.map (fun c => {c with addr := Executable.addrOf {startAddr, program} k})
  | [], a, k => by rw [Executable.withAddresses]; simp
  | c :: program, a, 0 => by
    rw [Executable.withAddresses]
    simp
  | c :: program, a, k + 1 => by
    rw [Executable.withAddresses]
    simp only [List.getElem?_cons_succ, getElem?_withAddresses_mk program _ k]
    congr 2
    funext c'
    simp only [addrOf, sizeBefore, List.take_succ_cons, List.map_cons, List.sum_cons]
    grind

theorem Executable.getElem?_withAddresses_eq (k : Nat) :
    e.withAddresses[k]? = e.program[k]?.map (fun c => {c with addr := e.addrOf k}) :=
  getElem?_withAddresses_mk e.program e.startAddr k


private theorem dropWhile_eq_drop_of {α : Type _} {p : α → Bool} {l : List α} {j : Nat}
    (hprior : ∀ k, k < j → ∀ c, l[k]? = some c → p c = true)
    (hhead : ∀ c, l[j]? = some c → p c = false) :
    l.dropWhile p = l.drop j := by
  rw [List.dropWhile_eq_drop_findIdx_not]
  by_cases hj : j < l.length
  · rw [(List.findIdx_eq hj).mpr ⟨by simp [hhead _ (List.getElem?_eq_getElem hj)],
      fun k hk => by simp [hprior k hk _ (List.getElem?_eq_getElem (by omega))]⟩]
  · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hj), List.drop_eq_nil_iff]
    refine Nat.le_of_eq (List.findIdx_eq_length.mpr fun x hx => ?_).symm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp [hprior i (by omega) _ (List.getElem?_eq_getElem hi)]

theorem Executable.withAddresses_dropWhile_addrOf (j n : Nat)
    (hj : e.addrOf j = e.addrOf n)
    (hfresh : ∀ k, k < j → e.addrOf k ≠ e.addrOf n) :
    e.withAddresses.dropWhile (·.addr ≠ e.addrOf n)
      = e.withAddresses.drop j := by
  apply dropWhile_eq_drop_of
  · intro k hk c hc
    rw [Executable.getElem?_withAddresses_eq] at hc
    obtain ⟨dz, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    simpa using hfresh k hk
  · intro c hc
    rw [Executable.getElem?_withAddresses_eq] at hc
    obtain ⟨dz, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    simpa using hj

theorem Layout.apply_getElem? (prog : Program Instr Const) [l : Layout prog]
    (i : Nat) :
    prog.toExecutable.program[i]? = prog[i]?.map fun d => {directive := d, size := l.size i} := by
  simp [Layout.apply, List.getElem?_mapIdx]

private theorem takeWhile_eq_take_of {α : Type _} {p : α → Bool} {l : List α} {n : Nat}
    (hprior : ∀ k, k < n → ∀ c, l[k]? = some c → p c = true)
    (hhead : ∀ c, l[n]? = some c → p c = false) :
    l.takeWhile p = l.take n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp [hhead a rfl]
    | succ n =>
      simp [hprior 0 (Nat.zero_lt_succ n) a rfl,
        ih (fun k hk => hprior (k + 1) (Nat.succ_lt_succ hk)) hhead]

private theorem exists_least_le {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ j, j ≤ n ∧ P j ∧ ∀ k, k < j → ¬P k := by
  induction n using Nat.strongRecOn
  grind

theorem Program.map_size_toExecutable_eq (p : Program Instr Const) [l : Layout p] :
    (p.toExecutable.program.map (·.size)).sum = p.size := by
  dsimp [Program.toExecutable, Layout.apply, Program.size]
  congr 1
  generalize (l.size) = sz
  induction p generalizing sz <;> simp [List.mapIdx_cons, *]

theorem Program.sizeBefore_toExecutable (p : Program Instr Const) [l : Layout p] (n : Nat) :
    p.toExecutable.sizeBefore n = ((p.take n).mapIdx fun i _ => l.size i).sum := by
  simp only [Executable.sizeBefore, Layout.apply]
  congr 1
  exact List.ext_getElem? fun i => by grind

theorem Program.addrOf_length (p : Program Instr Const) [l : Layout p] :
    p.toExecutable.addrOf p.length = l.start + .ofNat p.size := by
  rw [Executable.addrOf, Executable.sizeBefore, ← Program.map_size_toExecutable_eq p]
  simp [Layout.apply, List.take_of_length_le]

theorem Program.addrOf_take_length (p₁ p₂ : Program Instr Const) [l : Layout (p₁ ++ p₂)] :
    (letI := l.take p₁; p₁.toExecutable.addrOf p₁.length) = (l.drop p₁).start := by
  letI := l.take p₁
  rw [Program.addrOf_length p₁, Program.size, Layout.mapIdx_size_take_const]
  rfl

theorem Program.addrOf_take (p₁ p₂ : Program Instr Const) [l : Layout (p₁ ++ p₂)]
    (i : Nat) (hi : i ≤ p₁.length) :
    (letI := l.take p₁; p₁.toExecutable.addrOf i) =
      (p₁ ++ p₂).toExecutable.addrOf i := by
  letI := l.take p₁; letI := l.drop p₁
  have hprog : (p₁ ++ p₂).toExecutable.program =
      p₁.toExecutable.program ++ p₂.toExecutable.program := by
    simp only [Layout.apply, List.mapIdx_append]
    congr 1 <;> simp
  have hlen : p₁.toExecutable.program.length = p₁.length := by simp [Layout.apply]
  rw [Executable.addrOf, Executable.addrOf, Executable.sizeBefore, Executable.sizeBefore,
      hprog, List.take_append_of_le_length (by omega)]
  rfl

theorem Program.addrOf_drop (p₁ p₂ : Program Instr Const) [l : Layout (p₁ ++ p₂)] (i : Nat) :
    (letI := l.drop p₁; p₂.toExecutable.addrOf i) =
      (p₁ ++ p₂).toExecutable.addrOf (p₁.length + i) := by
  letI := l.take p₁; letI := l.drop p₁
  have hprog : (p₁ ++ p₂).toExecutable.program =
      p₁.toExecutable.program ++ p₂.toExecutable.program := by
    simp only [Layout.apply, List.mapIdx_append]
    congr 1 <;> simp
  have hlen : p₁.toExecutable.program.length = p₁.length := by simp [Layout.apply]
  rw [Executable.addrOf, Executable.addrOf, Executable.sizeBefore_add,
      Executable.sizeBefore, Executable.sizeBefore,
      hprog, List.take_left' hlen, List.drop_left' hlen,
      Program.map_size_toExecutable_eq p₁,
      Int64.ofNat_add, ← Int64.add_assoc]
  simp only [Layout.apply]
  rw [← Program.addrOf_take_length p₁ p₂, Program.addrOf_length p₁]
  rfl

theorem Executable.sizeBefore_le (n : Nat) :
    e.sizeBefore n ≤ (e.program.map (·.size)).sum := by
  simpa [sizeBefore, List.take_of_length_le (Nat.le_max_right n e.program.length)] using
    e.sizeBefore_mono (Nat.le_max_left n e.program.length)

theorem Program.sizeBefore_lt (prog : Program Instr Const) [WellFormedLayout prog] (n : Nat) :
    prog.toExecutable.sizeBefore n < 2^64 :=
  Nat.lt_of_le_of_lt (prog.toExecutable.sizeBefore_le n)
    (Program.map_size_toExecutable_eq prog ▸ WellFormedLayout.no_overflow)

theorem Program.sizeBefore_eq_of_addrOf_eq (prog : Program Instr Const) [WellFormedLayout prog]
    {j k : Nat} (h : prog.toExecutable.addrOf j = prog.toExecutable.addrOf k) :
    prog.toExecutable.sizeBefore j = prog.toExecutable.sizeBefore k := by
  have hj := Program.sizeBefore_lt prog j
  have hk := Program.sizeBefore_lt prog k
  grind [Executable.addrOf]

/-- If the `k`-th directive `d` of `prog` has positive size (`0 < Layout.size k`), then
`prog.toExecutable.directivesAtAddress (prog.toExecutable.addrOf k)` consists of a prefix of
zero-size directives at `prog.toExecutable.addrOf k` followed by `[{directive := d, size := Layout.size k}]`. -/
theorem Program.directivesAtAddress_addrOf (prog : Program Instr Const) [l : WellFormedLayout prog]
    {k : Nat} {d : Directive Instr Const} (hd : prog[k]? = some d) (hz : 0 < l.size k) :
    ZeroSizePrefix (prog.toExecutable.directivesAtAddress (prog.toExecutable.addrOf k))
      [{directive := d, size := l.size k}] := by
  let e := prog.toExecutable
  have hc : e.program[k]? = some {directive := d, size := l.size k} := by
    simp [e, Layout.apply_getElem?, hd]
  obtain ⟨j, hjk, hj, hmin⟩ := exists_least_le (P := fun i => e.addrOf i = e.addrOf k) rfl
  have hsize : e.sizeBefore j = e.sizeBefore k := Program.sizeBefore_eq_of_addrOf_eq prog hj
  have hpre (c') (hc' : c' ∈ (e.program.drop j).take (k - j)) : c'.size = 0 := by
    have := e.sizeBefore_add j (k - j)
    rw [Nat.add_sub_cancel' hjk] at this
    have hsum : (((e.program.drop j).take (k - j)).map (·.size)).sum = 0 := by omega
    exact List.sum_eq_zero_iff_forall_eq_nat.mp hsum _ (List.mem_map_of_mem hc')
  have haddr (m : Nat) (hjm : j ≤ m) (hmk : m ≤ k) : e.addrOf m = e.addrOf k := by
    grind [Executable.addrOf, e.sizeBefore_mono hjm, e.sizeBefore_mono hmk]
  have hnext : e.addrOf (k + 1) ≠ e.addrOf k := fun h => by
    have : e.sizeBefore (k + 1) = e.sizeBefore k := Program.sizeBefore_eq_of_addrOf_eq prog h
    grind
  refine ⟨(e.program.drop j).take (k - j), ?_, hpre⟩
  rw [Executable.directivesAtAddress, Executable.withAddresses_dropWhile_addrOf _ j k hj hmin]
  dsimp only
  rw [takeWhile_eq_take_of (n := k - j + 1)]
  · rw [List.map_take, List.map_drop, Executable.withAddresses_map_snd, List.take_add_one,
      List.getElem?_drop, Nat.add_sub_cancel' hjk, hc, Option.toList]
  · grind [Executable.getElem?_withAddresses_eq, Executable.sizeBefore_mono]
  · grind [Executable.getElem?_withAddresses_eq]

def Directive.isLabel (lbl : Label) : Directive Instr Const → Bool
  | .label l => l == lbl
  | _ => false

@[simp] theorem Directive.isLabel_iff {lbl : Label} {d : Directive Instr Const} :
    d.isLabel lbl = true ↔ d = .label lbl := by
  cases d <;> simp [Directive.isLabel]

@[instance_reducible]
def Executable.labels (e : Executable Instr Const) : Labels :=
  { label? l := e.withAddresses.findSome?
      fun {directive, addr, ..} => if directive.isLabel l then .some addr else .none }

theorem Executable.withAddresses_findSome?_label_mk :
    ∀ (program : List (Sized (Directive Instr Const))) (startAddr : Int64) (lbl : Label) (k : Nat),
      program.findIdx? (·.directive.isLabel lbl) = some k →
      (Executable.withAddresses {startAddr, program}).findSome?
        (fun {directive, addr, ..} => if directive.isLabel lbl then .some addr else .none) =
        some (Executable.addrOf {startAddr, program} k)
  | [], _, _, _, hk => by simp at hk
  | c :: program, startAddr, lbl, k, hk => by
    rw [Executable.withAddresses, List.findSome?_cons]
    rw [List.findIdx?_cons] at hk
    cases his : c.directive.isLabel lbl
    · simp only [his, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hk
      rw [withAddresses_findSome?_label_mk program _ lbl k' hk']
      simp only [addrOf, sizeBefore, List.take_succ_cons, List.map_cons, List.sum_cons]
      grind
    · simp [his] at hk
      subst hk
      simp [his]

theorem Layout.map_directive_apply (prog : Program Instr Const) [l : Layout prog] :
    prog.toExecutable.program.map (·.directive) = prog := by
  apply List.ext_getElem?
  simp [Layout.apply, Function.comp_def]

/-- If `k` is the index of the first `.label lbl` directive in `p`, looking up `lbl` in
`p.toExecutable.labels` yields `some (p.toExecutable.addrOf k)`. -/
theorem label?_eq_some_addrOf {p : Program Instr Const} [l : Layout p] {lbl : Label} {k : Nat}
    (hk : p.findIdx? (·.isLabel lbl) = some k) :
    @Labels.label? (Executable.labels p.toExecutable) lbl = some (p.toExecutable.addrOf k) := by
  apply Executable.withAddresses_findSome?_label_mk
  rw [← l.map_directive_apply p, List.findIdx?_map] at hk
  exact hk

theorem Executable.withAddresses_eq_mapIdx (e : Executable Instr Const) :
    e.withAddresses = e.program.mapIdx fun idx c => {c with addr := e.addrOf idx} :=
  List.ext_getElem? fun k => by
    simpa [List.getElem?_mapIdx] using e.getElem?_withAddresses_eq k

theorem Program.withAddresses_toExecutable (p : Program Instr Const) [layout : Layout p] :
    p.toExecutable.withAddresses =
      p.mapIdx fun idx directive =>
        {directive, size := layout.size idx, addr := p.toExecutable.addrOf idx} :=
  List.ext_getElem? fun k => by
    simp [Executable.withAddresses_eq_mapIdx, Program.toExecutable, Layout.apply,
      List.getElem?_mapIdx, Function.comp_def]

@[simp] theorem Program.map_directive_withAddresses (p : Program Instr Const) [Layout p] :
    p.toExecutable.withAddresses.map (·.directive) = p :=
  List.ext_getElem? fun k => by
    simp [Program.withAddresses_toExecutable, List.getElem?_mapIdx, Function.comp_def]

private theorem mem_withAddresses_toExecutable (p : Program Instr Const) [layout : Layout p]
    {x : Addressable (Directive Instr Const)} (hx : x ∈ p.toExecutable.withAddresses) :
    ∃ i : Fin p.length,
      x = {directive := p[i], size := layout.size i, addr := p.toExecutable.addrOf i} ∧
      p.toExecutable.sizeBefore i + x.size ≤ p.size := by
  rw [Program.withAddresses_toExecutable] at hx
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_mapIdx, List.getElem_mapIdx] at hi heq
  have hc : p.toExecutable.program[i]? = some {directive := p[i], size := layout.size i} := by
    simp [Program.toExecutable, Layout.apply, List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
  refine ⟨⟨i, hi⟩, heq.symm, ?_⟩
  have hle := p.toExecutable.sizeBefore_succ hc ▸ p.toExecutable.sizeBefore_le (i + 1)
  rw [Program.map_size_toExecutable_eq] at hle
  simpa [← heq] using hle

theorem Program.mem_directivesAtAddress (p : Program Instr Const) [layout : Layout p]
    {a : Int64} {c : Sized (Directive Instr Const)} (h : c ∈ p.toExecutable.directivesAtAddress a) :
    ∃ i : Fin p.length,
      c = {directive := p[i], size := layout.size i} ∧ p.toExecutable.addrOf i = a := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  have haddr : x.addr = a := by simpa using List.mem_takeWhile hx
  obtain ⟨i, rfl, -⟩ := mem_withAddresses_toExecutable p
    ((List.dropWhile_sublist _).subset ((List.takeWhile_sublist _).subset hx))
  exact ⟨i, rfl, haddr⟩

theorem Program.mem_of_zeroSizePrefix {p : Program Instr Const} [l : Layout p]
    {pc : Int64} {pre rest : List (Sized (Directive Instr Const))}
    (hpre : p.toExecutable.directivesAtAddress pc = pre ++ rest) (hz : ∀ c ∈ pre, c.size = 0)
    {c : Sized (Directive Instr Const)} (hc : c ∈ pre) :
    ∃ m d, p[m]? = some d ∧ c = {directive := d, size := 0} ∧ l.size m = 0 := by
  obtain ⟨i, rfl, -⟩ := Program.mem_directivesAtAddress p (hpre ▸ List.mem_append_left _ hc)
  have hcz : l.size i = 0 := hz _ hc
  exact ⟨i, p[i], List.getElem?_eq_getElem i.isLt, by congr, hcz⟩

theorem Program.toExecutable_append_withAddresses (p₁ p₂ : Program Instr Const)
    [l : Layout (p₁ ++ p₂)] :
    letI := l.take p₁; letI := l.drop p₁
    (p₁ ++ p₂).toExecutable.withAddresses =
      p₁.toExecutable.withAddresses ++ p₂.toExecutable.withAddresses := by
  letI := l.take p₁; letI := l.drop p₁
  have hprog : (p₁ ++ p₂).toExecutable.program =
      p₁.toExecutable.program ++ p₂.toExecutable.program := by
    simp only [Layout.apply, List.mapIdx_append]
    congr 1 <;> simp
  have hlen : p₁.toExecutable.program.length = p₁.length := by simp [Layout.apply]
  rw [Program.withAddresses_toExecutable (p₁ ++ p₂), Program.withAddresses_toExecutable p₁,
      Program.withAddresses_toExecutable p₂, List.mapIdx_append]
  congr 1
  · refine List.ext_getElem? fun i => ?_
    by_cases hi : i < p₁.length
    · have hadr : (p₁ ++ p₂).toExecutable.addrOf i = p₁.toExecutable.addrOf i := by
        rw [Executable.addrOf, Executable.addrOf, Executable.sizeBefore, Executable.sizeBefore,
            hprog, List.take_append_of_le_length (by omega)]; rfl
      simp only [List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Option.map_some, hadr, Layout.size_take p₁ hi]
    · simp [List.getElem?_mapIdx, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  · refine List.ext_getElem? fun i => ?_
    have hadr : (p₁ ++ p₂).toExecutable.addrOf (i + p₁.length) = p₂.toExecutable.addrOf i := by
      rw [Nat.add_comm, ← Program.addrOf_drop p₁ p₂ i]
    simp only [List.getElem?_mapIdx, hadr, Layout.size_drop]

theorem label?_eq_some_mem {p : Program Instr Const} [Layout p] {l : Label} {a : Int64}
    (h : (Executable.labels p.toExecutable).label? l = some a) : l ∈ Program.labels p := by
  obtain ⟨x, hx, hfx⟩ := List.exists_of_findSome?_eq_some h
  have hd : x.directive = .label l := by
    rcases x with ⟨d, _, _⟩; dsimp only at hfx; split at hfx <;> simp_all
  have hmem : Directive.label l ∈ p :=
    Program.map_directive_withAddresses p ▸ hd ▸ List.mem_map_of_mem (f := (·.directive)) hx
  exact List.mem_filterMap.mpr ⟨.label l, hmem, rfl⟩

theorem label?_isSome_of_mem {p : Program Instr Const} [Layout p] {l : Label}
    (h : l ∈ Program.labels p) : ((Executable.labels p.toExecutable).label? l).isSome := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (show (p.findIdx? (·.isLabel l)).isSome by
    obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp h
    cases d <;> simp_all [List.findIdx?_isSome])
  rw [label?_eq_some_addrOf hk]
  rfl

theorem labels_append_left_subset (p₁ p₂ : Program Instr Const) [layout : Layout (p₁ ++ p₂)] :
    letI := layout.take p₁
    Executable.labels p₁.toExecutable ⊆ Executable.labels (p₁ ++ p₂).toExecutable := by
  intro lbl a ha
  change List.findSome? _ _ = some a at ha ⊢
  rw [Program.toExecutable_append_withAddresses p₁ p₂ (l := layout), List.findSome?_append, ha]
  rfl

theorem labels_append_right_subset (p₁ p₂ : Program Instr Const)
    [layout : WellFormedLayout (p₁ ++ p₂)] :
    letI := layout.drop p₁
    Executable.labels p₂.toExecutable ⊆ Executable.labels (p₁ ++ p₂).toExecutable := by
  intro lbl a ha
  change List.findSome? _ _ = some a at ha ⊢
  rw [Program.toExecutable_append_withAddresses p₁ p₂ (l := layout.toLayout),
    List.findSome?_append]
  cases h₁ : List.findSome? _ (letI := layout.toLayout.take p₁; p₁.toExecutable).withAddresses with
  | none => exact ha
  | some _ =>
    have hmem₁ : lbl ∈ Program.labels p₁ := by
      letI := layout.toLayout.take p₁; exact label?_eq_some_mem h₁
    have hmem₂ : lbl ∈ Program.labels p₂ := by
      letI := layout.toLayout.drop p₁; exact label?_eq_some_mem ha
    have hnodup : (Program.labels p₁ ++ Program.labels p₂).Nodup := by
      simpa [Program.labels, List.filterMap_append] using layout.unique_labels
    exact absurd rfl ((List.nodup_append.mp hnodup).2.2 lbl hmem₁ lbl hmem₂)

/-- `p` covers address `pc`, i.e. `pc` lies in `[l.start, l.start + p.size)` (modulo 2⁶⁴). -/
def Program.ContainsAddr (p : Program Instr Const) [l : Layout p] (pc : Int64) : Prop :=
  ∃ off < p.size, pc = l.start + .ofNat off

/-- If `p` has a positive-size directive at `pc`, then `p` contains `pc`. -/
theorem Program.containsAddr_of_mem_directivesAtAddress (p : Program Instr Const) [l : Layout p]
    {pc : Int64} {c : Sized (Directive Instr Const)}
    (hc : c ∈ p.toExecutable.directivesAtAddress pc) (hsz : 0 < c.size) :
    p.ContainsAddr pc := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, hi_eq, hi_le⟩ := mem_withAddresses_toExecutable p
    ((List.dropWhile_sublist _).subset ((List.takeWhile_sublist _).subset hx))
  have hx_addr : x.addr = pc := by simpa using List.mem_takeWhile hx
  exact ⟨p.toExecutable.sizeBefore i, by omega, hx_addr.symm.trans (congrArg Addressable.addr hi_eq)⟩

theorem Program.directivesAtAddress_append_left (p₁ p₂ : Program Instr Const)
    [layout : WellFormedLayout (p₁ ++ p₂)] (pc : Int64)
    (hpc : letI := layout.take p₁; p₁.ContainsAddr pc) :
    letI := layout.take p₁
    (p₁ ++ p₂).toExecutable.directivesAtAddress pc = p₁.toExecutable.directivesAtAddress pc := by
  letI l₁ : Layout p₁ := layout.toLayout.take p₁
  letI l₂ : Layout p₂ := layout.toLayout.drop p₁
  change (p₁ ++ p₂).toExecutable.directivesAtAddress pc = p₁.toExecutable.directivesAtAddress pc
  have hno₂ : ∀ y ∈ p₂.toExecutable.withAddresses, y.addr ≠ pc := by
    intro y hy hy_addr
    obtain ⟨i₂, rfl, hi₂⟩ := mem_withAddresses_toExecutable p₂ hy
    obtain ⟨off, hoff_lt, hpc_eq⟩ := hpc
    have hsum : p₁.size + p₂.size < 2 ^ 64 := by
      have := Program.size_append p₁ p₂ (layout := layout.toLayout)
      have := layout.no_overflow
      omega
    have hstart₂ : p₂.toExecutable.startAddr = l₁.start + .ofNat p₁.size := by
      change layout.start + .ofNat (p₁.mapIdx (fun i _ => layout.size i) |>.sum) = _
      rw [← Layout.mapIdx_size_take_const p₁ (l := layout.toLayout)]; rfl
    grind [Executable.addrOf]
  dsimp only [Executable.directivesAtAddress]
  rw [Program.toExecutable_append_withAddresses p₁ p₂ (l := layout.toLayout), List.dropWhile_append]
  cases h₁ : (p₁.toExecutable.withAddresses.dropWhile (·.addr ≠ pc)).isEmpty with
  | true =>
    simp only [↓reduceIte, List.isEmpty_iff.mp h₁]
    rw [List.dropWhile_eq_drop_findIdx_not,
      List.drop_eq_nil_of_le (Nat.le_of_eq (List.findIdx_eq_length.mpr fun y hy => by simpa using hno₂ y hy).symm)]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.takeWhile_append]
    split
    · rename_i hlen
      have htw₂ : p₂.toExecutable.withAddresses.takeWhile (·.addr = pc) = [] := by
        cases h : p₂.toExecutable.withAddresses with
        | nil => rfl
        | cons y _ => simp [hno₂ y (h ▸ List.mem_cons_self)]
      rw [htw₂, List.append_nil, (List.takeWhile_sublist _).eq_of_length hlen]
    · rfl

theorem Program.directivesAtAddress_append_right (p₁ p₂ : Program Instr Const)
    [layout : WellFormedLayout (p₁ ++ p₂)] (pc : Int64)
    (hpc : letI := layout.drop p₁; p₂.ContainsAddr pc) :
    letI := layout.drop p₁
    ZeroSizePrefix ((p₁ ++ p₂).toExecutable.directivesAtAddress pc)
      (p₂.toExecutable.directivesAtAddress pc) := by
  letI l₁ : Layout p₁ := layout.toLayout.take p₁
  letI l₂ : Layout p₂ := layout.toLayout.drop p₁
  change ZeroSizePrefix ((p₁ ++ p₂).toExecutable.directivesAtAddress pc)
    (p₂.toExecutable.directivesAtAddress pc)
  let w₁' := p₁.toExecutable.withAddresses.dropWhile (·.addr ≠ pc)
  cases h_emp : w₁'.isEmpty with
  | true =>
    refine ⟨[], ?_, by simp⟩
    dsimp only [Executable.directivesAtAddress, w₁', l₁, l₂] at h_emp ⊢
    rw [Program.toExecutable_append_withAddresses p₁ p₂ (l := layout.toLayout),
      List.dropWhile_append, h_emp]
    rfl
  | false =>
    obtain ⟨off, hoff_lt, hpc_eq⟩ := hpc
    have hsum : p₁.size + p₂.size < 2 ^ 64 := by
      have := Program.size_append p₁ p₂ (layout := layout.toLayout)
      have := layout.no_overflow
      omega
    have hstart₂ : l₂.start = layout.start + .ofNat p₁.size := by
      change layout.start + .ofNat (p₁.mapIdx (fun i _ => layout.size i) |>.sum) = _
      rw [← Layout.mapIdx_size_take_const p₁ (l := layout.toLayout)]; rfl
    let j := p₁.toExecutable.withAddresses.findIdx (fun a => !decide (a.addr ≠ pc))
    have hw₁' : w₁' = p₁.toExecutable.withAddresses.drop j := List.dropWhile_eq_drop_findIdx_not
    have hj_lt : j < p₁.toExecutable.withAddresses.length :=
      Classical.byContradiction fun hge => by
        simp [hw₁', List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at h_emp
    have hj_addr : p₁.toExecutable.addrOf j = pc := by
      have hhead := List.findIdx_getElem (w := hj_lt)
      have hget := Executable.getElem?_withAddresses_eq p₁.toExecutable j
      rw [List.getElem?_eq_getElem hj_lt] at hget
      obtain ⟨_, -, heq⟩ := Option.map_eq_some_iff.mp hget.symm
      grind
    have hoff_eq : p₁.toExecutable.sizeBefore j = p₁.size ∧ off = 0 := by
      have := Program.map_size_toExecutable_eq p₁ ▸ p₁.toExecutable.sizeBefore_le j
      have hstart₁ : p₁.toExecutable.startAddr = layout.start := rfl
      grind [Executable.addrOf]
    have hw₁'_prop : ∀ x ∈ w₁', x.addr = pc ∧ x.size = 0 := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hw₁' ▸ hx)
      have hget := Executable.getElem?_withAddresses_eq p₁.toExecutable (j + k)
      rw [List.getElem?_eq_getElem (by rw [List.length_drop] at hk; omega)] at hget
      obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hget.symm
      have := p₁.toExecutable.sizeBefore_mono (Nat.le_add_right j k)
      have := Program.map_size_toExecutable_eq p₁ ▸
        (p₁.toExecutable.sizeBefore_succ hc ▸ p₁.toExecutable.sizeBefore_le (j + k + 1))
      simp only [List.getElem_drop, ← heq]
      grind [Executable.addrOf]
    have hdrop₂ : p₂.toExecutable.withAddresses.dropWhile (·.addr ≠ pc) = p₂.toExecutable.withAddresses := by
      have hpc₂ : p₂.toExecutable.startAddr = pc := by
        change l₂.start = pc; grind
      simpa only [← hpc₂, Executable.addrOf_zero, List.drop_zero] using
        p₂.toExecutable.withAddresses_dropWhile_addrOf 0 0 rfl (by omega)
    refine ⟨w₁'.map (·.toSized), ?_, fun c hc => ?_⟩
    · dsimp only [Executable.directivesAtAddress, w₁', l₁, l₂] at h_emp ⊢
      rw [Program.toExecutable_append_withAddresses p₁ p₂ (l := layout.toLayout),
        List.dropWhile_append, h_emp]
      simp only [Bool.false_eq_true, ↓reduceIte, hdrop₂]
      rw [List.takeWhile_append_of_pos (fun x hx => decide_eq_true (hw₁'_prop x hx).1),
        List.map_append]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact (hw₁'_prop x hx).2

theorem Program.containsAddr_append_right (p₁ p₂ : Program Instr Const) [l : Layout (p₁ ++ p₂)]
    (pc : Int64) (hpc : letI := l.drop p₁; p₂.ContainsAddr pc) :
    (p₁ ++ p₂).ContainsAddr pc := by
  letI := l.take p₁; letI := l.drop p₁
  obtain ⟨off, hoff, rfl⟩ := hpc
  exact ⟨p₁.size + off, by grind [Program.size_append], by
    simp [Int64.ofNat_add, ← Int64.add_assoc, Layout.start, Program.size,
      Layout.mapIdx_size_take_const]⟩

theorem Program.mem_labels_of_getElem? {p : Program Instr Const} {j : Nat} {l : Label}
    (hd : p[j]? = some (.label l)) : l ∈ p.labels :=
  List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hd, rfl⟩

theorem Program.mem_labels_of_infix {p sub : Program Instr Const} {k : Nat} {l : Label}
    (hk : sub.IsInfixAt p k) (h0 : 0 < sub.length) (hd : sub[0] = .label l) :
    l ∈ p.labels :=
  Program.mem_labels_of_getElem? (hk.getElem?_eq h0 hd)

private theorem findIdx?_eq_of_unique_label {p : Program Instr Const}
    (hnodup : p.labels.Nodup) {j : Nat} {l : Label} (hd : p[j]? = some (.label l)) :
    p.findIdx? (·.isLabel l) = some j := by
  rw [List.findIdx?_eq_some_iff_getElem]
  have hj : j < p.length :=
    Classical.byContradiction fun h => by
      simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hd
  have hdj : p[j] = .label l := by
    rwa [List.getElem?_eq_getElem hj, Option.some.injEq] at hd
  refine ⟨hj, by simp [hdj, Directive.isLabel], fun i hi hbi => ?_⟩
  have hdi : p[i] = .label l := by
    cases h : p[i] <;> simp_all [Directive.isLabel]
  have hsplit : p = p.take (i + 1) ++ p.drop (i + 1) := (List.take_append_drop _ _).symm
  have hmem1 : l ∈ Program.labels (p.take (i + 1)) := by
    refine List.mem_filterMap.mpr ⟨.label l, ?_, rfl⟩
    rw [← hdi]
    have : (p.take (i + 1))[i]? = some p[i] := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)]
    exact List.mem_of_getElem? this
  have hmem2 : l ∈ Program.labels (p.drop (i + 1)) := by
    refine List.mem_filterMap.mpr ⟨.label l, ?_, rfl⟩
    rw [← hdj]
    have : (p.drop (i + 1))[j - (i + 1)]? = some p[j] := by
      rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, List.getElem?_eq_getElem hj]
    exact List.mem_of_getElem? this
  rw [hsplit, Program.labels, List.filterMap_append] at hnodup
  exact (List.nodup_append.mp hnodup).2.2 l hmem1 l hmem2 rfl

theorem label?_of_getElem? {p : Program Instr Const} [layout : WellFormedLayout p]
    {j : Nat} {l : Label} (hd : p[j]? = some (.label l)) :
    p.toExecutable.labels.label? l = some (p.toExecutable.addrOf j) :=
  label?_eq_some_addrOf (findIdx?_eq_of_unique_label layout.unique_labels hd)

theorem label?_of_infix {p sub : Program Instr Const} [WellFormedLayout p]
    {k i : Nat} {l : Label} (hk : sub.IsInfixAt p k) (hi : i < sub.length)
    (hd : sub[i] = .label l) :
    p.toExecutable.labels.label? l = some (p.toExecutable.addrOf (k + i)) :=
  label?_of_getElem? (hk.getElem?_eq hi hd)

end Kraken
