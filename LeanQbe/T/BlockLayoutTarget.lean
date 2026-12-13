/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BlockLayoutIndex
public import LeanQbe.T.Rega
public import LeanQbe.T.Wf
import LeanQbe.T.RegaLemmas4

/-!
# Target-Generic `LayoutTarget` Lifting & `layoutDirs_lowerFn_correct`

Lifts any `T : Target` to a virtual `layoutTarget T ops padDir` whose machine states, addresses,
labels, and step relation are identical to `T.mach`, while `prog` presents the pre-layout
`origCode` (plus an unreachable padded tail of external labels so `Defined` is an exact iff).
Proves `layoutDirs_lowerFn_correct`: whenever `Rega.lowerFn` succeeds with `origCode` and
`layoutDirs ops origCode` is placed at `k₀` in `host`, `host` satisfies `T.FnSpec`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace BlockLayout

/-! ## 1. `LayoutHost`, `origProg`, `layoutAddrOf`, and `layoutMach` -/

/-- Witness that `layoutDirs ops origCode` was actively transformed (not the identity fallback)
and is embedded at index `k0` in `base`. -/
structure LayoutHost (T : Target) {C : Type} (ops : LayoutOps T.Directive C) where
  base : T.mach.Host
  origCode : List T.Directive
  k0 : Nat
  hInfix : (layoutDirs ops origCode).IsInfixAt (T.mach.prog base) k0
  hu : T.LabelsUnique base
  hactive : layoutDirs ops origCode ≠ origCode
  mapIdx : Nat → Nat
  hmapLe : ∀ i ≤ origCode.length, mapIdx i ≤ (layoutDirs ops origCode).length
  hmapEnd : mapIdx origCode.length = (layoutDirs ops origCode).length
  hp1 : ∀ i l, origCode[i]? = some (ops.mkLabel l) →
    (layoutDirs ops origCode)[mapIdx i]? = some (ops.mkLabel l) ∧
    SameAddrByLabels ops (layoutDirs ops origCode) (mapIdx i) (mapIdx (i + 1))
  hp2 : ∀ i d, origCode[i]? = some d →
    ops.labelOf? d = none →
    (∀ l, ops.jmpOf? d = some l → ops.mkLabel l ∉ origCode) →
    (∀ c l, ops.condOf? d = some (c, l) → ops.mkLabel l ∉ origCode) →
    (layoutDirs ops origCode)[mapIdx i]? = some d ∧
    (ops.isNoFall d = true ∨
      ReachesByLabelsOrJmp ops (layoutDirs ops origCode) (mapIdx i + 1) (mapIdx (i + 1))) ∧
    (ops.isCall d = true →
      SameAddrByLabels ops (layoutDirs ops origCode) (mapIdx i + 1) (mapIdx (i + 1)))
  hp3 : ∀ i l, origCode[i]? = some (ops.mkJmp l) →
    ops.mkLabel l ∈ origCode →
    (∃ jl, (layoutDirs ops origCode)[jl]? = some (ops.mkLabel l) ∧
      SameAddrByLabels ops (layoutDirs ops origCode) (mapIdx i) jl) ∨
    (layoutDirs ops origCode)[mapIdx i]? = some (ops.mkJmp l)
  hp4 : ∀ i c l1, origCode[i]? = some (ops.mkCond c l1) →
    ops.mkLabel l1 ∈ origCode →
    ((layoutDirs ops origCode)[mapIdx i]? = some (ops.mkCond c l1) ∧
      ReachesByLabelsOrJmp ops (layoutDirs ops origCode) (mapIdx i + 1) (mapIdx (i + 1))) ∨
    (∃ l2 jl2,
      (layoutDirs ops origCode)[mapIdx i]? = some (ops.mkCond (ops.negCond c) l2) ∧
      (layoutDirs ops origCode)[jl2]? = some (ops.mkLabel l2) ∧
      SameAddrByLabels ops (layoutDirs ops origCode) jl2 (mapIdx (i + 1)) ∧
      ((∃ jl1, (layoutDirs ops origCode)[jl1]? = some (ops.mkLabel l1) ∧
          SameAddrByLabels ops (layoutDirs ops origCode) (mapIdx i + 1) jl1) ∨
       (layoutDirs ops origCode)[mapIdx i + 1]? = some (ops.mkJmp l1)))
  hrel : ∀ d ∈ origCode, ops.isRelocatable d = true
  hlen : origCode.length < 2 ^ 30

/-- Labels defined in `hl.base` that do not appear in `hl.origCode`. -/
def extLabels {T : Target} {C : Type} {ops : LayoutOps T.Directive C}
    (hl : LayoutHost T ops) : List Sym :=
  let origLbls := collectLabels ops hl.origCode
  (collectLabels ops (T.mach.prog hl.base)).filter (fun l => !origLbls.contains l)

/-- Virtual program presented by `layoutMach`: `origCode` at index `0`, followed by `padDir` and
the external labels of `hl.base` separated by `padDir` so no `NoLab` snippet can cross into or
span external labels. -/
def origProg {T : Target} {C : Type} {ops : LayoutOps T.Directive C} (padDir : T.Directive)
    (hl : LayoutHost T ops) : List T.Directive :=
  hl.origCode ++ [padDir] ++ (extLabels hl).flatMap (fun l => [ops.mkLabel l, padDir])

/-- Virtual address mapping for `origProg padDir hl`. -/
def layoutAddrOf {T : Target} {C : Type} {ops : LayoutOps T.Directive C}
    (hl : LayoutHost T ops) (i : Nat) : T.mach.Addr :=
  if i ≤ hl.origCode.length then
    T.mach.addrOf hl.base (hl.k0 + hl.mapIdx i)
  else
    let u := i - (hl.origCode.length + 1)
    let t := u / 2
    let exts := extLabels hl
    if h : t < exts.length then
      T.mach.labelAddr hl.base exts[t]
    else
      T.mach.addrOf hl.base (hl.k0 + (layoutDirs ops hl.origCode).length)

/-- Virtual machine reusing `T.mach`'s exact data, addresses, states, label map, and step
relation, with `prog := origProg padDir` and `addrOf := layoutAddrOf`. -/
@[reducible] def layoutMach (T : Target) {C : Type} (ops : LayoutOps T.Directive C)
    (padDir : T.Directive) : Machine T.Reg T.VReg T.Cond T.Directive where
  MData := T.mach.MData
  Addr := T.mach.Addr
  State := T.mach.State
  Host := LayoutHost T ops
  getGpr := T.mach.getGpr
  getVec := T.mach.getVec
  evalCond := T.mach.evalCond
  mem := T.mach.mem
  mkState := T.mach.mkState
  pc := T.mach.pc
  data := T.mach.data
  pc_mk := T.mach.pc_mk
  data_mk := T.mach.data_mk
  mk_eta := T.mach.mk_eta
  prog := origProg padDir
  addrOf := layoutAddrOf
  labelAddr hl l := T.mach.labelAddr hl.base l
  addrBits := T.mach.addrBits
  ofBits := T.mach.ofBits
  addrValid := T.mach.addrValid
  addrBits_ofBits := T.mach.addrBits_ofBits
  ofBits_addrBits := T.mach.ofBits_addrBits
  addrValid_ofBits := T.mach.addrValid_ofBits
  addrValid_labelAddr hl l := T.mach.addrValid_labelAddr hl.base l
  step hl := T.mach.step hl.base

/-! ## 2. Target-Side Lifting Interface (`LayoutHostSpec`) -/

/-- Minimal architecture-specific obligations required to lift a `Target` through `layoutDirs`. -/
structure LayoutHostSpec (T : Target) {C : Type} (ops : LayoutOps T.Directive C) where
  opsLaw : LayoutOpsLaw ops
  labelClean : Rega.LabelClean T.toIsa
  opZ_none : T.gpr.opZ? = T.gpr.opZ? := rfl
  mkLabel_eq : ∀ l, ops.mkLabel l = T.frame.label l
  padDir : T.Directive
  padDir_noLab : ops.labelOf? padDir = none
  label_addr_succ : ∀ (h : T.mach.Host) (j : Nat) (l : Sym),
    (T.mach.prog h)[j]? = some (T.frame.label l) →
    T.mach.addrOf h (j + 1) = T.mach.addrOf h j
  lift_fallsTo : ∀ {hl : LayoutHost T ops} {k : Nat} {c : List T.Directive}
      {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
      {s : T.mach.MData} {Q : T.mach.MData → Prop} {post : T.mach.State → Prop},
    Rega.NoLab T.toIsa c →
    (∀ (h : T.mach.Host) (k' : Nat) (post' : T.mach.State → Prop),
      T.mach.FallsTo T.gpr.condReads h k' c gClob vClob fClob s Q post') →
    (layoutMach T ops padDir).FallsTo T.gpr.condReads hl k c gClob vClob fClob s Q post
  lift_branch : ∀ {hl : LayoutHost T ops} {k j : Nat} {l : Sym} {c : List T.Directive}
      {fClob : FlagMask} (vb : Bool) {s : T.mach.MData} {post : T.mach.State → Prop},
    Rega.NoLab T.toIsa c →
    c.IsInfixAt (origProg padDir hl) k →
    T.mach.labelAddr hl.base l = layoutAddrOf hl j →
    (∀ s', T.mach.Frame T.gpr.condReads s s' T.frame.scratch [] fClob →
      T.mach.mem s' = T.mach.mem s →
      (vb = true → (layoutMach T ops padDir).Run hl j s' post) ∧
      (vb = false → (layoutMach T ops padDir).Run hl (k + c.length) s' post)) →
    (∀ (h : T.mach.Host) (k' j' : Nat) (post' : T.mach.State → Prop),
      c.IsInfixAt (T.mach.prog h) k' →
      T.mach.labelAddr h l = T.mach.addrOf h j' →
      (∀ s', T.mach.Frame T.gpr.condReads s s' T.frame.scratch [] fClob →
        T.mach.mem s' = T.mach.mem s →
        (vb = true → T.mach.Run h j' s' post') ∧
        (vb = false → T.mach.Run h (k' + c.length) s' post')) →
      T.mach.Run h k' s post') →
    (layoutMach T ops padDir).Run hl k s post
  call_single : ∀ sym, ∃ d,
    T.frame.call sym = [d] ∧ ops.isCall d = true ∧
    ops.labelOf? d = none ∧ ops.jmpOf? d = none ∧ ops.condOf? d = none ∧ d ≠ padDir
  ret_single : ∃ d,
    T.frame.ret = [d] ∧
    ops.labelOf? d = none ∧ ops.jmpOf? d = none ∧ ops.condOf? d = none ∧ d ≠ padDir
  exitJmp_single : ∀ sym,
    T.frame.exitJmp sym = [ops.mkJmp sym] ∧ ops.mkJmp sym ≠ padDir
  callTable_not_reloc : ∀ {r}, T.frame.callIdxReg? = some r →
    ∀ tblName, ∃ d ∈ T.frame.callTable tblName r,
      ops.isRelocatable d = false ∧ ops.labelOf? d = none ∧ d ≠ padDir :=
    by intros; contradiction
  roAddr_not_reloc : ∀ {fn}, T.frame.roAddr? = some fn →
    ∀ rd sym, rd ∉ T.frame.scratch → rd ≠ T.frame.sp →
      ∃ d ∈ fn rd sym,
        ops.isRelocatable d = false ∧ ops.labelOf? d = none ∧ d ≠ padDir :=
    by intros; contradiction
  callInd_not_reloc : ∀ {r fn}, T.frame.callIndReg? = some r → T.frame.callInd? = some fn →
    ∃ d ∈ fn r, ops.isRelocatable d = false ∧ ops.labelOf? d = none ∧ d ≠ padDir :=
    by intros; contradiction
  fnAddr_not_reloc : ∀ {fn}, T.frame.fnAddr? = some fn →
    ∀ rd sym, rd ∉ T.frame.scratch → rd ≠ T.frame.sp →
      ∃ d ∈ fn rd sym,
        ops.isRelocatable d = false ∧ ops.labelOf? d = none ∧ d ≠ padDir :=
    by intros; contradiction

/-! ## 3. Generic Structural & Address Lemmas -/

section Generic
variable {T : Target} {C : Type} {ops : LayoutOps T.Directive C}

private theorem base_getElem?_of_newCode (hl : LayoutHost T ops) {idx : Nat} {d : T.Directive}
    (hget : (layoutDirs ops hl.origCode)[idx]? = some d) :
    (T.mach.prog hl.base)[hl.k0 + idx]? = some d := by
  have hlt : idx < (layoutDirs ops hl.origCode).length := (List.getElem?_eq_some_iff.mp hget).1
  have h1 := List.isInfixAt_iff_getElem?.mp hl.hInfix idx hlt
  rw [List.getElem?_eq_getElem hlt] at hget
  rw [h1, hget]

private theorem singleton_isInfixAt {α : Type} {xs : List α} {k : Nat} {d : α}
    (h : xs[k]? = some d) : [d].IsInfixAt xs k :=
  List.isInfixAt_iff_getElem?.mpr fun i hi => by
    cases i with
    | zero => simpa using h
    | succ _ => simp at hi

/-- `AllLabelsBetween` in `newCode` implies exact address equality in `hl.base`. -/
theorem addrOf_eq_of_allLabelsBetween (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {a b : Nat} (h : AllLabelsBetween ops (layoutDirs ops hl.origCode) a b) :
    T.mach.addrOf hl.base (hl.k0 + a) = T.mach.addrOf hl.base (hl.k0 + b) := by
  obtain ⟨hab, hall⟩ := h
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b' ih =>
    by_cases hEq : a = b' + 1
    · subst hEq; rfl
    · have hab' : a ≤ b' := by omega
      have hprev := ih hab' (fun j hj1 hj2 => hall j hj1 (by omega))
      obtain ⟨l, hl_get⟩ := hall b' hab' (Nat.lt_succ_self b')
      have hbase_get : (T.mach.prog hl.base)[hl.k0 + b']? = some (T.frame.label l) := by
        rw [← S.mkLabel_eq l]; exact base_getElem?_of_newCode hl hl_get
      have hsucc := S.label_addr_succ hl.base (hl.k0 + b') l hbase_get
      rw [hprev, show hl.k0 + (b' + 1) = (hl.k0 + b') + 1 from by omega, hsucc]

/-- `SameAddrByLabels` in `newCode` implies exact address equality in `hl.base`. -/
theorem addrOf_eq_of_sameAddr (S : LayoutHostSpec T ops) (hl : LayoutHost T ops) {a b : Nat}
    (h : SameAddrByLabels ops (layoutDirs ops hl.origCode) a b) :
    T.mach.addrOf hl.base (hl.k0 + a) = T.mach.addrOf hl.base (hl.k0 + b) := by
  rcases h with h1 | h2
  · exact addrOf_eq_of_allLabelsBetween S hl h1
  · exact (addrOf_eq_of_allLabelsBetween S hl h2).symm

/-- From `hl.hactive`, `origCode` has `Nodup` collected labels. -/
theorem origCode_labels_nodup (hl : LayoutHost T ops) :
    (collectLabels ops hl.origCode).Nodup := by
  have hact := hl.hactive
  unfold layoutDirs at hact
  by_cases hlen : hl.origCode.length ≥ 2 ^ 30
  · simp [hlen] at hact
  simp only [hlen, ↓reduceIte] at hact
  cases hor : hl.origCode with
  | nil => simp [hor] at hact
  | cons d0 rest =>
    rw [hor] at hact
    dsimp only at hact
    cases h0 : ops.labelOf? d0 with
    | none => simp [h0] at hact
    | some fn =>
      simp only [h0] at hact
      by_cases hrel : (!(d0 :: rest).all ops.isRelocatable) = true
      · simp only [hrel, ↓reduceIte, ne_eq, not_true_eq_false] at hact
      simp only [Bool.eq_false_iff.mpr hrel, Bool.false_eq_true, ↓reduceIte] at hact
      by_cases hnd : (!symsNodup (collectLabels ops (d0 :: rest))) = true
      · simp only [hnd, ↓reduceIte, ne_eq, not_true_eq_false] at hact
      have hnd_t : symsNodup (collectLabels ops (d0 :: rest)) = true := by
        cases h : symsNodup (collectLabels ops (d0 :: rest))
        · simp [h] at hnd
        · rfl
      exact (symsNodup_iff_nodup _).mp hnd_t

/-- Indexing into the padded external-label tail. -/
theorem flatMap_pair_getElem? {D : Type} (f : Sym → D) (pad : D) (xs : List Sym) (u : Nat) :
    (xs.flatMap (fun l => [f l, pad]))[u]? =
      if h : u / 2 < xs.length then
        if u % 2 = 0 then some (f xs[u / 2]) else some pad
      else none := by
  induction xs generalizing u with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    match u with
    | 0 => simp
    | 1 => simp
    | u' + 2 =>
      simp only [List.getElem?_cons_succ]
      rw [ih u']
      have hdiv : (u' + 2) / 2 = u' / 2 + 1 := by omega
      have hmod : (u' + 2) % 2 = u' % 2 := by omega
      simp only [hdiv, hmod, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

/-- Every index of `origProg padDir hl` is in `origCode`, is `padDir`, or is an external label. -/
theorem origProg_getElem? (padDir : T.Directive) (hl : LayoutHost T ops) (k : Nat) :
    (origProg padDir hl)[k]? =
      if k < hl.origCode.length then hl.origCode[k]?
      else if k = hl.origCode.length then some padDir
      else
        let u := k - (hl.origCode.length + 1)
        if h : u / 2 < (extLabels hl).length then
          if u % 2 = 0 then some (ops.mkLabel (extLabels hl)[u / 2]) else some padDir
        else none := by
  unfold origProg
  by_cases h1 : k < hl.origCode.length
  · simp only [h1, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left h1]
  · simp only [h1, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt h1)]
    by_cases h2 : k = hl.origCode.length
    · subst h2; simp
    · simp only [h2, ↓reduceIte]
      have hgt : k - hl.origCode.length = (k - (hl.origCode.length + 1)) + 1 := by omega
      rw [hgt, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      exact flatMap_pair_getElem? ops.mkLabel padDir (extLabels hl) _

/-- If `d` is neither a label nor `S.padDir`, then `(origProg S.padDir hl)[k]? = some d` forces
`k < hl.origCode.length` and `hl.origCode[k]? = some d`. -/
theorem origProg_getElem?_in_orig (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {k : Nat} {d : T.Directive}
    (hget : (origProg S.padDir hl)[k]? = some d)
    (hnl : ops.labelOf? d = none) (hnp : d ≠ S.padDir) :
    k < hl.origCode.length ∧ hl.origCode[k]? = some d := by
  rw [origProg_getElem? S.padDir hl k] at hget
  by_cases h1 : k < hl.origCode.length
  · simp only [h1, ↓reduceIte] at hget; exact ⟨h1, hget⟩
  · simp only [h1, ↓reduceIte] at hget
    by_cases h2 : k = hl.origCode.length
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hget; exact absurd hget.symm hnp
    · simp only [h2, ↓reduceIte] at hget
      split at hget
      · split at hget
        · simp only [Option.some.injEq] at hget
          rw [← hget, S.opsLaw.labelOf_mkLabel] at hnl; cases hnl
        · simp only [Option.some.injEq] at hget; exact absurd hget.symm hnp
      · cases hget

/-- Any `NoLab` infix `c` of `origProg S.padDir hl` has `c.length ≤ hl.origCode.length + 1`, and
either starts in `origCode` (`k < origCode.length`, `k + c.length ≤ origCode.length + 1`) or is
empty / `[S.padDir]`. -/
theorem noLab_infix_origProg (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {k : Nat} {c : List T.Directive}
    (hnl : Rega.NoLab T.toIsa c) (hc : c.IsInfixAt (origProg S.padDir hl) k) :
    c = [] ∨
    (k < hl.origCode.length ∧ k + c.length ≤ hl.origCode.length + 1) ∨
    c = [S.padDir] := by
  cases c with
  | nil => exact Or.inl rfl
  | cons d0 rest =>
    have hget0 : (origProg S.padDir hl)[k]? = some d0 := by
      simpa using List.isInfixAt_iff_getElem?.mp hc 0 (Nat.zero_lt_succ _)
    have hnl_of : ∀ x ∈ d0 :: rest, ops.labelOf? x = none := by
      intro x hx
      cases h : ops.labelOf? x with
      | none => rfl
      | some l =>
        have hx_eq := S.opsLaw.eq_mkLabel_of_labelOf x l h
        rw [hx_eq, S.mkLabel_eq] at hx
        exact False.elim (hnl l hx)
    by_cases hk : k < hl.origCode.length
    · right; left; refine ⟨hk, ?_⟩
      by_cases hle : k + (d0 :: rest).length ≤ hl.origCode.length + 1
      · exact hle
      · have hi : hl.origCode.length + 1 - k < (d0 :: rest).length := by omega
        have hget1 : (origProg S.padDir hl)[hl.origCode.length + 1]? =
            some ((d0 :: rest)[hl.origCode.length + 1 - k]) := by
          have h1 := List.isInfixAt_iff_getElem?.mp hc (hl.origCode.length + 1 - k) hi
          rwa [show k + (hl.origCode.length + 1 - k) = hl.origCode.length + 1 from by omega] at h1
        rw [origProg_getElem? S.padDir hl (hl.origCode.length + 1)] at hget1
        simp only [show ¬(hl.origCode.length + 1 < hl.origCode.length) by omega,
          show ¬(hl.origCode.length + 1 = hl.origCode.length) by omega,
          Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte] at hget1
        split at hget1
        · simp only [Option.some.injEq] at hget1
          have := hnl_of _ (List.getElem_mem hi)
          rw [← hget1, S.opsLaw.labelOf_mkLabel] at this; cases this
        · cases hget1
    · right; right
      have hd0_pad : d0 = S.padDir := by
        rw [origProg_getElem? S.padDir hl k] at hget0
        simp only [hk, ↓reduceIte] at hget0
        by_cases h2 : k = hl.origCode.length
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hget0; exact hget0.symm
        · simp only [h2, ↓reduceIte] at hget0
          split at hget0
          · split at hget0
            · simp only [Option.some.injEq] at hget0
              have := hnl_of d0 (List.mem_cons_self ..)
              rw [← hget0, S.opsLaw.labelOf_mkLabel] at this; cases this
            · simp only [Option.some.injEq] at hget0; exact hget0.symm
          · cases hget0
      cases rest with
      | nil => simp [hd0_pad]
      | cons d1 rest' =>
        exfalso
        have hget1 : (origProg S.padDir hl)[k + 1]? = some d1 := by
          have h1 := List.isInfixAt_iff_getElem?.mp hc 1 (by simp)
          simpa [List.getElem_cons_succ] using h1
        rw [origProg_getElem? S.padDir hl k] at hget0
        rw [origProg_getElem? S.padDir hl (k + 1)] at hget1
        simp only [hk, show ¬(k + 1 < hl.origCode.length) by omega,
          show ¬(k + 1 = hl.origCode.length) by omega, ↓reduceIte] at hget0 hget1
        by_cases h2 : k = hl.origCode.length
        · subst h2
          simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte] at hget1
          split at hget1
          · simp only [Option.some.injEq] at hget1
            have := hnl_of d1 (by simp)
            rw [← hget1, S.opsLaw.labelOf_mkLabel] at this; cases this
          · cases hget1
        · simp only [h2, ↓reduceIte] at hget0
          split at hget0
          · by_cases hmod : (k - (hl.origCode.length + 1)) % 2 = 0
            · simp only [hmod, ↓reduceIte, Option.some.injEq] at hget0
              have := hnl_of d0 (List.mem_cons_self ..)
              rw [← hget0, S.opsLaw.labelOf_mkLabel] at this; cases this
            · have hmod1 : (k + 1 - (hl.origCode.length + 1)) % 2 = 0 := by omega
              simp only [hmod1, ↓reduceIte] at hget1
              split at hget1
              · simp only [Option.some.injEq] at hget1
                have := hnl_of d1 (by simp)
                rw [← hget1, S.opsLaw.labelOf_mkLabel] at this; cases this
              · cases hget1
          · cases hget0

private theorem layout_labelAddr_eq (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {k : Nat} {l : Sym}
    (hk : (origProg S.padDir hl)[k]? = some (T.frame.label l))
    (_hprior : ∀ j < k, (origProg S.padDir hl)[j]? ≠ some (T.frame.label l)) :
    T.mach.labelAddr hl.base l = layoutAddrOf hl k := by
  rw [origProg_getElem? S.padDir hl k] at hk
  by_cases h1 : k < hl.origCode.length
  · simp only [h1, ↓reduceIte] at hk
    rw [← S.mkLabel_eq l] at hk
    have hnew := (hl.hp1 k l hk).1
    have hbase_get : (T.mach.prog hl.base)[hl.k0 + hl.mapIdx k]? = some (T.frame.label l) := by
      rw [← S.mkLabel_eq l]; exact base_getElem?_of_newCode hl hnew
    have hlab := T.frameSpec.spec.labelAddr_eq hbase_get fun j hj hjl =>
      Nat.ne_of_lt hj (hl.hu j (hl.k0 + hl.mapIdx k) l hjl hbase_get)
    simpa [layoutAddrOf, Nat.le_of_lt h1] using hlab
  · simp only [h1, ↓reduceIte] at hk
    by_cases h2 : k = hl.origCode.length
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hk
      have := congrArg ops.labelOf? hk
      rw [S.padDir_noLab, ← S.mkLabel_eq l, S.opsLaw.labelOf_mkLabel] at this; cases this
    · simp only [h2, ↓reduceIte] at hk
      split at hk
      · rename_i hlt
        split at hk
        · simp only [Option.some.injEq] at hk
          rw [← S.mkLabel_eq l] at hk
          have heq := S.opsLaw.mkLabel_inj hk
          have hnotle : ¬(k ≤ hl.origCode.length) := by omega
          simp only [layoutAddrOf, hnotle, ↓reduceIte, hlt, ↓reduceDIte, heq]
        · simp only [Option.some.injEq] at hk
          have := congrArg ops.labelOf? hk
          rw [S.padDir_noLab, ← S.mkLabel_eq l, S.opsLaw.labelOf_mkLabel] at this; cases this
      · cases hk

private theorem layout_label_spec (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {k : Nat} {l : Sym} {s : T.mach.MData} {post : T.mach.State → Prop}
    (hk : (origProg S.padDir hl)[k]? = some (T.frame.label l))
    (hnext : (layoutMach T ops S.padDir).Run hl (k + 1) s post) :
    (layoutMach T ops S.padDir).Run hl k s post := by
  dsimp only [Machine.Run, layoutMach] at hnext ⊢
  suffices haddr : layoutAddrOf hl k = layoutAddrOf hl (k + 1) by rwa [haddr]
  rw [origProg_getElem? S.padDir hl k] at hk
  by_cases h1 : k < hl.origCode.length
  · simp only [h1, ↓reduceIte] at hk
    rw [← S.mkLabel_eq l] at hk
    have hsame := (hl.hp1 k l hk).2
    have hle1 : k + 1 ≤ hl.origCode.length := h1
    simp only [layoutAddrOf, Nat.le_of_lt h1, hle1, ↓reduceIte]
    exact addrOf_eq_of_sameAddr S hl hsame
  · simp only [h1, ↓reduceIte] at hk
    by_cases h2 : k = hl.origCode.length
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hk
      have := congrArg ops.labelOf? hk
      rw [S.padDir_noLab, ← S.mkLabel_eq l, S.opsLaw.labelOf_mkLabel] at this; cases this
    · simp only [h2, ↓reduceIte] at hk
      split at hk
      · rename_i hlt
        split at hk
        · rename_i heven
          have hnotle : ¬(k ≤ hl.origCode.length) := by omega
          have hnotle1 : ¬(k + 1 ≤ hl.origCode.length) := by omega
          have hdiv1 : (k + 1 - (hl.origCode.length + 1)) / 2 =
              (k - (hl.origCode.length + 1)) / 2 := by omega
          simp only [layoutAddrOf, hnotle, hnotle1, ↓reduceIte, hdiv1, hlt, ↓reduceDIte]
        · simp only [Option.some.injEq] at hk
          have := congrArg ops.labelOf? hk
          rw [S.padDir_noLab, ← S.mkLabel_eq l, S.opsLaw.labelOf_mkLabel] at this; cases this
      · cases hk

/-! ## 4. Lifting `FrameSpec`, `VecTarget`, `GprTarget`, `GprTargetExt` to `layoutTarget` -/

@[reducible] private def layoutFramePreds (S : LayoutHostSpec T ops) :
    FramePreds (layoutMach T ops S.padDir) where
  RetAddr := T.frameSpec.RetAddr
  raReg := T.frameSpec.raReg
  spEntry := T.frameSpec.spEntry
  spOk := T.frameSpec.spOk
  Saved := T.frameSpec.Saved
  CsFrame := T.frameSpec.CsFrame

private theorem layoutFrameSpec (S : LayoutHostSpec T ops) :
    FrameSpec (layoutMach T ops S.padDir) T.frame T.gpr.condReads (layoutFramePreds S) where
  sp_disj := T.frameSpec.spec.sp_disj
  scratch_disj := T.frameSpec.spec.scratch_disj
  cs_disj := T.frameSpec.spec.cs_disj
  ra_disj := T.frameSpec.spec.ra_disj
  argRegs_nodup := T.frameSpec.spec.argRegs_nodup
  retRegs_nodup := T.frameSpec.spec.retRegs_nodup
  retAddr_region := T.frameSpec.spec.retAddr_region
  raReg_of_raRegs := T.frameSpec.spec.raReg_of_raRegs
  slots_le_frameSize := T.frameSpec.spec.slots_le_frameSize
  spOk_frame := T.frameSpec.spec.spOk_frame
  spEntry_call := T.frameSpec.spec.spEntry_call
  labelAddr_eq := fun {hl} => layout_labelAddr_eq S hl
  label_spec := fun {hl} => layout_label_spec S hl
  prologue_spec hra hsp hbd hmem :=
    S.lift_fallsTo (S.labelClean.prologue _)
      (fun _ _ _ => T.frameSpec.spec.prologue_spec hra hsp hbd hmem)
  epilogue_spec hsp hbd hmem :=
    S.lift_fallsTo (S.labelClean.epilogue _)
      (fun _ _ _ => T.frameSpec.spec.epilogue_spec hsp hbd hmem)
  slotSt_spec hns hsp hmem :=
    S.lift_fallsTo (S.labelClean.slotSt _ _)
      (fun _ _ _ => T.frameSpec.spec.slotSt_spec hns hsp hmem)
  slotLd_spec hns hsp hmem :=
    S.lift_fallsTo (S.labelClean.slotLd _ _)
      (fun _ _ _ => T.frameSpec.spec.slotLd_spec hns hsp hmem)
  canonAbi_spec ht hr hgr :=
    S.lift_fallsTo (S.labelClean.canonAbi _ _)
      (fun _ _ _ => T.frameSpec.spec.canonAbi_spec ht hr hgr)
  call_spec {hl k sym s G post} hc hmem hcont := by
    obtain ⟨d, hcall, hisCall, hnl, hnj, hnc, hnp⟩ := S.call_single sym
    rw [hcall] at hc
    have hget_o : (origProg S.padDir hl)[k]? = some d := by
      simpa using List.isInfixAt_iff_getElem?.mp hc 0 Nat.zero_lt_one
    obtain ⟨hk, hget_c⟩ := origProg_getElem?_in_orig S hl hget_o hnl hnp
    obtain ⟨hnew_d, _, hsame_fn⟩ := hl.hp2 k d hget_c hnl
      (fun _ h => by rw [hnj] at h; cases h)
      (fun _ _ h => by rw [hnc] at h; cases h)
    have hsame := hsame_fn hisCall
    have hbase_get := base_getElem?_of_newCode hl hnew_d
    have hc_base : (T.frame.call sym).IsInfixAt (T.mach.prog hl.base) (hl.k0 + hl.mapIdx k) := by
      rw [hcall]; exact singleton_isInfixAt hbase_get
    have haddr_k : layoutAddrOf hl k = T.mach.addrOf hl.base (hl.k0 + hl.mapIdx k) := by
      simp [layoutAddrOf, Nat.le_of_lt hk]
    have hle1 : k + 1 ≤ hl.origCode.length := hk
    have haddr_k1 : layoutAddrOf hl (k + (T.frame.call sym).length) =
        T.mach.addrOf hl.base ((hl.k0 + hl.mapIdx k) + (T.frame.call sym).length) := by
      rw [hcall]; simp only [List.length_singleton, layoutAddrOf, hle1, ↓reduceIte]
      rw [show hl.k0 + hl.mapIdx k + 1 = hl.k0 + (hl.mapIdx k + 1) from by omega]
      exact (addrOf_eq_of_sameAddr S hl hsame).symm
    dsimp only [Machine.Run, layoutMach] at hcont ⊢
    rw [haddr_k]
    refine T.frameSpec.spec.call_spec hc_base hmem fun s' hsp hfr hra hm => ?_
    rw [← haddr_k1] at hra hm
    exact hcont s' hsp hfr hra hm
  exitJmp_spec {hl k sym s post} hc hcont := by
    obtain ⟨hexit, hnp⟩ := S.exitJmp_single sym
    rw [hexit] at hc
    have hget_o : (origProg S.padDir hl)[k]? = some (ops.mkJmp sym) := by
      simpa using List.isInfixAt_iff_getElem?.mp hc 0 Nat.zero_lt_one
    obtain ⟨hk, hget_c⟩ :=
      origProg_getElem?_in_orig S hl hget_o (S.opsLaw.labelOf_mkJmp sym) hnp
    have haddr_k : layoutAddrOf hl k = T.mach.addrOf hl.base (hl.k0 + hl.mapIdx k) := by
      simp [layoutAddrOf, Nat.le_of_lt hk]
    dsimp only [Machine.Run, layoutMach] at hcont ⊢
    rw [haddr_k]
    by_cases hmem : ops.mkLabel sym ∈ hl.origCode
    · rcases hl.hp3 k sym hget_c hmem with ⟨jl, hjl_get, hsame⟩ | hnew_jmp
      · have hbase_jl : (T.mach.prog hl.base)[hl.k0 + jl]? = some (T.frame.label sym) := by
          rw [← S.mkLabel_eq sym]; exact base_getElem?_of_newCode hl hjl_get
        have hlab := T.frameSpec.spec.labelAddr_eq hbase_jl fun j hj hjl =>
          Nat.ne_of_lt hj (hl.hu j (hl.k0 + jl) sym hjl hbase_jl)
        rw [addrOf_eq_of_sameAddr S hl hsame, ← hlab]
        exact hcont s ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ rfl
      · have hbase_get := base_getElem?_of_newCode hl hnew_jmp
        have hc_base :
            (T.frame.exitJmp sym).IsInfixAt (T.mach.prog hl.base) (hl.k0 + hl.mapIdx k) := by
          rw [hexit]; exact singleton_isInfixAt hbase_get
        exact T.frameSpec.spec.exitJmp_spec hc_base hcont
    · obtain ⟨hnew_jmp, _, _⟩ := hl.hp2 k (ops.mkJmp sym) hget_c (S.opsLaw.labelOf_mkJmp sym)
        (fun l hl' => by
          rw [S.opsLaw.jmpOf_mkJmp] at hl'; cases hl'; exact hmem)
        (fun _ _ hc' => by rw [S.opsLaw.condOf_mkJmp] at hc'; cases hc')
      have hbase_get := base_getElem?_of_newCode hl hnew_jmp
      have hc_base :
          (T.frame.exitJmp sym).IsInfixAt (T.mach.prog hl.base) (hl.k0 + hl.mapIdx k) := by
        rw [hexit]; exact singleton_isInfixAt hbase_get
      exact T.frameSpec.spec.exitJmp_spec hc_base hcont
  ret_spec {hl k s ra R post} hc hra hmem hcont := by
    obtain ⟨d, hret, hnl, hnj, hnc, hnp⟩ := S.ret_single
    rw [hret] at hc
    have hget_o : (origProg S.padDir hl)[k]? = some d := by
      simpa using List.isInfixAt_iff_getElem?.mp hc 0 Nat.zero_lt_one
    obtain ⟨hk, hget_c⟩ := origProg_getElem?_in_orig S hl hget_o hnl hnp
    obtain ⟨hnew_d, _, _⟩ := hl.hp2 k d hget_c hnl
      (fun _ h => by rw [hnj] at h; cases h)
      (fun _ _ h => by rw [hnc] at h; cases h)
    have hbase_get := base_getElem?_of_newCode hl hnew_d
    have hc_base : T.frame.ret.IsInfixAt (T.mach.prog hl.base) (hl.k0 + hl.mapIdx k) := by
      rw [hret]; exact singleton_isInfixAt hbase_get
    have haddr_k : layoutAddrOf hl k = T.mach.addrOf hl.base (hl.k0 + hl.mapIdx k) := by
      simp [layoutAddrOf, Nat.le_of_lt hk]
    dsimp only [Machine.Run, layoutMach] at hcont ⊢
    rw [haddr_k]
    exact T.frameSpec.spec.ret_spec hc_base hra hmem hcont
  enterFn_spec hfn hra hsp hnd hcs hbd hmem :=
    S.lift_fallsTo (S.labelClean.enterFn _ _ _ hfn)
      (fun _ _ _ => T.frameSpec.spec.enterFn_spec hfn hra hsp hnd hcs hbd hmem)
  leaveFn_spec hfn hnd hcs hsp hbd hmem :=
    S.lift_fallsTo (S.labelClean.leaveFn _ _ _ hfn)
      (fun _ _ _ => T.frameSpec.spec.leaveFn_spec hfn hnd hcs hsp hbd hmem)
  callIdxReg_disj := T.frameSpec.spec.callIdxReg_disj
  callTable_spec {hl k tblName r _ _ _ _} hr hc _ _ _ := by
    obtain ⟨d, hd_mem, hnot_rel, hnl, hnp⟩ := S.callTable_not_reloc hr tblName
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd_mem
    have hget_o : (origProg S.padDir hl)[k + i]? = some (T.frame.callTable tblName r)[i] :=
      List.isInfixAt_iff_getElem?.mp hc i hi
    obtain ⟨_, hget_c⟩ := origProg_getElem?_in_orig S hl hget_o hnl hnp
    have hrel_true := hl.hrel _ (List.mem_of_getElem? hget_c)
    rw [hnot_rel] at hrel_true
    cases hrel_true
  preCallVzero_spec hvz :=
    let ⟨vClob, hft⟩ := T.frameSpec.spec.preCallVzero_spec hvz
    ⟨vClob, fun {_ _ _ _} =>
      S.lift_fallsTo (S.labelClean.preCallVzero _ hvz) (fun _ _ _ => hft)⟩
  epilogueVzero_spec hvz :=
    let ⟨vClob, hft⟩ := T.frameSpec.spec.epilogueVzero_spec hvz
    ⟨vClob, fun {_ _ _ _} =>
      S.lift_fallsTo (S.labelClean.epilogueVzero _ hvz) (fun _ _ _ => hft)⟩
  roAddr_spec {fn hl k rd sym _ _} hfn hns hnsp hc _ := by
    obtain ⟨d, hd_mem, hnot_rel, hnl, hnp⟩ := S.roAddr_not_reloc hfn rd sym hns hnsp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd_mem
    have hget_o : (origProg S.padDir hl)[k + i]? = some (fn rd sym)[i] :=
      List.isInfixAt_iff_getElem?.mp hc i hi
    obtain ⟨_, hget_c⟩ := origProg_getElem?_in_orig S hl hget_o hnl hnp
    have hrel_true := hl.hrel _ (List.mem_of_getElem? hget_c)
    rw [hnot_rel] at hrel_true
    cases hrel_true
  spOff_spec hfn h1 h2 :=
    S.lift_fallsTo (S.labelClean.spOff _ _ _ hfn)
      (fun _ _ _ => T.frameSpec.spec.spOff_spec hfn h1 h2)
  spFrame_aligned := T.frameSpec.spec.spFrame_aligned
  callIndReg_disj := T.frameSpec.spec.callIndReg_disj
  callInd_spec {fn hl k r _ _ _} hr hfn hc _ _ := by
    obtain ⟨d, hd_mem, hnot_rel, hnl, hnp⟩ := S.callInd_not_reloc hr hfn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd_mem
    have hget_o : (origProg S.padDir hl)[k + i]? = some (fn r)[i] :=
      List.isInfixAt_iff_getElem?.mp hc i hi
    obtain ⟨_, hget_c⟩ := origProg_getElem?_in_orig S hl hget_o hnl hnp
    have hrel_true := hl.hrel _ (List.mem_of_getElem? hget_c)
    rw [hnot_rel] at hrel_true
    cases hrel_true
  fnAddr_spec {fn hl k rd sym _ _} hfn hns hnsp hc _ := by
    obtain ⟨d, hd_mem, hnot_rel, hnl, hnp⟩ := S.fnAddr_not_reloc hfn rd sym hns hnsp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd_mem
    have hget_o : (origProg S.padDir hl)[k + i]? = some (fn rd sym)[i] :=
      List.isInfixAt_iff_getElem?.mp hc i hi
    obtain ⟨_, hget_c⟩ := origProg_getElem?_in_orig S hl hget_o hnl hnp
    have hrel_true := hl.hrel _ (List.mem_of_getElem? hget_c)
    rw [hnot_rel] at hrel_true
    cases hrel_true

@[reducible] private def layoutFrameTarget (S : LayoutHostSpec T ops) :
    FrameTarget (layoutMach T ops S.padDir) T.frame T.gpr.condReads where
  toFramePreds := layoutFramePreds S
  spec := layoutFrameSpec S

private theorem layoutVecSpec (S : LayoutHostSpec T ops) :
    VecTarget (layoutMach T ops S.padDir) T.vec T.gpr.condReads T.frame.sp T.frame.scratch
      (layoutFrameTarget S).spOk where
  vecScratch_disj := T.vecSpec.vecScratch_disj
  vecArgRegs_nodup := T.vecSpec.vecArgRegs_nodup
  vecRetRegs_nodup := T.vecSpec.vecRetRegs_nodup
  abiVec_slot := T.vecSpec.abiVec_slot
  vmov_spec := S.lift_fallsTo (S.labelClean.vmov _ _ _) (fun _ _ _ => T.vecSpec.vmov_spec)
  vmovi_spec hv hns :=
    S.lift_fallsTo (S.labelClean.vmovi _ _ _ _ hv) (fun _ _ _ => T.vecSpec.vmovi_spec hv hns)
  vslotSt_spec hns hsp hmem :=
    S.lift_fallsTo (S.labelClean.vslotSt _ _ _) (fun _ _ _ => T.vecSpec.vslotSt_spec hns hsp hmem)
  vslotLd_spec hns hsp hmem :=
    S.lift_fallsTo (S.labelClean.vslotLd _ _ _) (fun _ _ _ => T.vecSpec.vslotLd_spec hns hsp hmem)
  vop_spec hop h1 h2 h3 h4 h5 h6 :=
    S.lift_fallsTo (S.labelClean.vop _ _ _ _ _ _ hop)
      (fun _ _ _ => T.vecSpec.vop_spec hop h1 h2 h3 h4 h5 h6)
  vload_spec hld h1 h2 h3 :=
    S.lift_fallsTo (S.labelClean.vload _ _ _ _ _ hld)
      (fun _ _ _ => T.vecSpec.vload_spec hld h1 h2 h3)
  vstore_spec hst h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.vstore _ _ _ _ _ hst)
      (fun _ _ _ => T.vecSpec.vstore_spec hst h1 h2 h3 h4)
  vffmaMem_spec hfn hc h1 h2 h3 h4 h5 h6 h7 h8 :=
    S.lift_fallsTo (S.labelClean.vffmaMem _ _ _ _ _ _ _ _ hfn hc)
      (fun _ _ _ => T.vecSpec.vffmaMem_spec hfn hc h1 h2 h3 h4 h5 h6 h7 h8)
  vfcvtMem_spec hfn hc h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.vfcvtMem _ _ _ _ _ _ _ hfn hc)
      (fun _ _ _ => T.vecSpec.vfcvtMem_spec hfn hc h1 h2 h3 h4)

private theorem layoutGprSpec (S : LayoutHostSpec T ops) :
    GprTarget (layoutMach T ops S.padDir) T.gpr T.frame.scratch where
  negCond_reads := T.gprSpec.negCond_reads
  negCond_eval := T.gprSpec.negCond_eval
  clearFlags_spec :=
    S.lift_fallsTo S.labelClean.clearFlags (fun _ _ _ => T.gprSpec.clearFlags_spec)
  mov_spec :=
    S.lift_fallsTo (S.labelClean.mov _ _) (fun _ _ _ => T.gprSpec.mov_spec)
  movi_spec :=
    S.lift_fallsTo (S.labelClean.movi _ _) (fun _ _ _ => T.gprSpec.movi_spec)
  setcc_spec hr :=
    S.lift_fallsTo (S.labelClean.setcc _ _) (fun _ _ _ => T.gprSpec.setcc_spec hr)
  jmp_spec hc hlab hcont :=
    S.lift_branch true (S.labelClean.jmp _) hc hlab
      (fun s' hfr hm => ⟨fun _ => hcont s' hfr hm, fun h => nomatch h⟩)
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.jmp_spec hc' hlab'
        (fun s' hfr hm => (hcont' s' hfr hm).1 rfl))
  jcc_spec hc hlab hcont :=
    S.lift_branch (T.mach.evalCond _ _) (S.labelClean.jcc _ _) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.jcc_spec hc' hlab' hcont')
  jnzGpr_spec hc hlab hr hg hcont :=
    S.lift_branch _ (S.labelClean.jnzGpr _ _) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.jnzGpr_spec hc' hlab' hr hg hcont')
  op_spec hop h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
      (fun _ _ _ => T.gprSpec.op_spec hop h1 h2 h3 h4)
  load_spec hld h1 h2 h3 :=
    S.lift_fallsTo (S.labelClean.load _ _ _ _ _ hld)
      (fun _ _ _ => T.gprSpec.load_spec hld h1 h2 h3)
  store_spec hst h1 h2 h3 :=
    S.lift_fallsTo (S.labelClean.store _ _ _ _ _ hst)
      (fun _ _ _ => T.gprSpec.store_spec hst h1 h2 h3)
  opZ_spec hfn hop h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.opZ _ _ _ _ _ _ _ _ hfn hop)
      (fun _ _ _ => T.gprSpec.opZ_spec hfn hop h1 h2 h3 h4)
  load_zero32 hz := fun hld h1 h2 h3 =>
    S.lift_fallsTo (S.labelClean.load _ _ _ _ _ hld)
      (fun _ _ _ => T.gprSpec.load_zero32 hz hld h1 h2 h3)
  load_zext hz := fun hld h1 h2 h3 =>
    S.lift_fallsTo (S.labelClean.load _ _ _ _ _ hld)
      (fun _ _ _ => T.gprSpec.load_zext hz hld h1 h2 h3)
  op_zero32 hz hop h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
      (fun _ _ _ => T.gprSpec.op_zero32 hz hop h1 h2 h3 h4 h5)
  testOp_spec ht h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.testOp _ _ _ _ _ _ _ ht)
      (fun _ _ _ => T.gprSpec.testOp_spec ht h1 h2 h3 h4)
  cmpMem_spec hcm h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.cmpMem _ _ _ _ _ _ _ hcm)
      (fun _ _ _ => T.gprSpec.cmpMem_spec hcm h1 h2 h3 h4)
  testMem_spec htm h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.testMem _ _ _ _ _ _ _ htm)
      (fun _ _ _ => T.gprSpec.testMem_spec htm h1 h2 h3 h4)
  loadSext_spec hls h1 h2 h3 :=
    S.lift_fallsTo (S.labelClean.loadSext _ _ _ _ _ _ hls)
      (fun _ _ _ => T.gprSpec.loadSext_spec hls h1 h2 h3)
  cmpZeroJcc_spec hcz hc hlab hr hg hcont :=
    S.lift_branch _ (S.labelClean.cmpZeroJcc _ _ _ _ _ _ hcz) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.cmpZeroJcc_spec hcz hc' hlab' hr hg hcont')
  testJcc_spec htj hc hlab hr hg hcont :=
    S.lift_branch _ (S.labelClean.testJcc _ _ _ _ _ _ _ htj) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.testJcc_spec htj hc' hlab' hr hg hcont')
  aluMem_spec ham h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.aluMem _ _ _ _ _ _ _ _ ham)
      (fun _ _ _ => T.gprSpec.aluMem_spec ham h1 h2 h3 h4 h5)
  aluMem_zero32 hz := fun ham h1 h2 h3 h4 h5 =>
    S.lift_fallsTo (S.labelClean.aluMem _ _ _ _ _ _ _ _ ham)
      (fun _ _ _ => T.gprSpec.aluMem_zero32 hz ham h1 h2 h3 h4 h5)
  jnzMem_spec hjm hc hlab h1 h2 h3 hcont :=
    S.lift_branch _ (S.labelClean.jnzMem _ _ _ _ _ hjm) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.jnzMem_spec hjm hc' hlab' h1 h2 h3 hcont')
  rmwMem_spec hrm h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.rmwMem _ _ _ _ _ _ hrm)
      (fun _ _ _ => T.gprSpec.rmwMem_spec hrm h1 h2 h3 h4 h5)
  leaArith_spec hla h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.leaArith _ _ _ _ _ _ _ _ hla)
      (fun _ _ _ => T.gprSpec.leaArith_spec hla h1 h2 h3 h4 h5)
  leaArith_zero32 hz := fun hla h1 h2 h3 h4 h5 =>
    S.lift_fallsTo (S.labelClean.leaArith _ _ _ _ _ _ _ _ hla)
      (fun _ _ _ => T.gprSpec.leaArith_zero32 hz hla h1 h2 h3 h4 h5)
  jnzGprInv_spec hfn hc hlab hr hg hcont :=
    S.lift_branch _ (S.labelClean.jnzGprInv _ _ _ _ hfn) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.jnzGprInv_spec hfn hc' hlab' hr hg hcont')
  op_boolFlag_spec hbf hop h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
      (fun _ _ _ => T.gprSpec.op_boolFlag_spec hbf hop h1 h2 h3 h4)
  op_cmpFlags_spec hcf hop h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
      (fun _ _ _ => T.gprSpec.op_cmpFlags_spec hcf hop h1 h2 h3 h4)
  op_aluZero_spec haz hcl hop h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
      (fun _ _ _ => T.gprSpec.op_aluZero_spec haz hcl hop h1 h2 h3 h4)
  testOp_boolFlag_spec htf := fun hcl hco ht h1 h2 h3 h4 =>
    S.lift_fallsTo (S.labelClean.testOp _ _ _ _ _ _ _ ht)
      (fun _ _ _ => T.gprSpec.testOp_boolFlag_spec htf hcl hco ht h1 h2 h3 h4)
  testMem_boolFlag_spec htf := fun hcl hco htm h1 h2 h3 h4 =>
    S.lift_fallsTo (S.labelClean.testMem _ _ _ _ _ _ _ htm)
      (fun _ _ _ => T.gprSpec.testMem_boolFlag_spec htf hcl hco htm h1 h2 h3 h4)
  cmpMem_flags_spec hcf hcm h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.cmpMem _ _ _ _ _ _ _ hcm)
      (fun _ _ _ => T.gprSpec.cmpMem_flags_spec hcf hcm h1 h2 h3 h4)
  loadZextIdx_spec hld h1 h2 h3 h4 h5 h6 :=
    S.lift_fallsTo (S.labelClean.loadZextIdx _ _ _ _ _ _ _ _ hld)
      (fun _ _ _ => T.gprSpec.loadZextIdx_spec hld h1 h2 h3 h4 h5 h6)
  loadZextIdx_zero32 hz := fun hld h1 h2 h3 h4 h5 h6 =>
    S.lift_fallsTo (S.labelClean.loadZextIdx _ _ _ _ _ _ _ _ hld)
      (fun _ _ _ => T.gprSpec.loadZextIdx_zero32 hz hld h1 h2 h3 h4 h5 h6)
  loadZextIdx_zext hz := fun hld h1 h2 h3 h4 h5 h6 =>
    S.lift_fallsTo (S.labelClean.loadZextIdx _ _ _ _ _ _ _ _ hld)
      (fun _ _ _ => T.gprSpec.loadZextIdx_zext hz hld h1 h2 h3 h4 h5 h6)
  loadSextZextIdx_spec hls h1 h2 h3 h4 h5 h6 :=
    S.lift_fallsTo (S.labelClean.loadSextZextIdx _ _ _ _ _ _ _ _ _ hls)
      (fun _ _ _ => T.gprSpec.loadSextZextIdx_spec hls h1 h2 h3 h4 h5 h6)
  storeZextIdx_spec hst h1 h2 h3 h4 h5 h6 h7 :=
    S.lift_fallsTo (S.labelClean.storeZextIdx _ _ _ _ _ _ _ _ hst)
      (fun _ _ _ => T.gprSpec.storeZextIdx_spec hst h1 h2 h3 h4 h5 h6 h7)
  leaArithZext_spec hla h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.leaArithZext _ _ _ _ _ _ _ hla)
      (fun _ _ _ => T.gprSpec.leaArithZext_spec hla h1 h2 h3 h4 h5)
  moviDeadFlags?_spec hfn :=
    S.lift_fallsTo (S.labelClean.moviDeadFlags _ _ _ hfn)
      (fun _ _ _ => T.gprSpec.moviDeadFlags?_spec hfn)
  shiftAlu_spec hsa h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.shiftAlu _ _ _ _ _ _ _ _ _ hsa)
      (fun _ _ _ => T.gprSpec.shiftAlu_spec hsa h1 h2 h3 h4 h5)
  shiftAlu_zero32 hz := fun hsa h1 h2 h3 h4 h5 =>
    S.lift_fallsTo (S.labelClean.shiftAlu _ _ _ _ _ _ _ _ _ hsa)
      (fun _ _ _ => T.gprSpec.shiftAlu_zero32 hz hsa h1 h2 h3 h4 h5)
  shiftCmp_spec hsc h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.shiftCmp _ _ _ _ _ _ _ _ _ _ hsc)
      (fun _ _ _ => T.gprSpec.shiftCmp_spec hsc h1 h2 h3 h4 h5)
  shiftCmp_flags_spec hsf hsc h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.shiftCmp _ _ _ _ _ _ _ _ _ _ hsc)
      (fun _ _ _ => T.gprSpec.shiftCmp_flags_spec hsf hsc h1 h2 h3 h4 h5)
  setcc_zext hz := fun hr =>
    S.lift_fallsTo (S.labelClean.setcc _ _) (fun _ _ _ => T.gprSpec.setcc_zext hz hr)
  op_zext hz hop h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
      (fun _ _ _ => T.gprSpec.op_zext hz hop h1 h2 h3 h4)
  testOp_zext hz := fun ht h1 h2 h3 h4 =>
    S.lift_fallsTo (S.labelClean.testOp _ _ _ _ _ _ _ ht)
      (fun _ _ _ => T.gprSpec.testOp_zext hz ht h1 h2 h3 h4)
  cmpMem_zext hz := fun hcm h1 h2 h3 h4 =>
    S.lift_fallsTo (S.labelClean.cmpMem _ _ _ _ _ _ _ hcm)
      (fun _ _ _ => T.gprSpec.cmpMem_zext hz hcm h1 h2 h3 h4)
  testMem_zext hz := fun htm h1 h2 h3 h4 =>
    S.lift_fallsTo (S.labelClean.testMem _ _ _ _ _ _ _ htm)
      (fun _ _ _ => T.gprSpec.testMem_zext hz htm h1 h2 h3 h4)
  shiftCmp_zext hz := fun hsc h1 h2 h3 h4 h5 =>
    S.lift_fallsTo (S.labelClean.shiftCmp _ _ _ _ _ _ _ _ _ _ hsc)
      (fun _ _ _ => T.gprSpec.shiftCmp_zext hz hsc h1 h2 h3 h4 h5)
  mulHi_spec hfn hmh h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.mulHi _ _ _ _ _ _ _ _ hfn hmh)
      (fun _ _ _ => T.gprSpec.mulHi_spec hfn hmh h1 h2 h3 h4)
  storeScr_spec hfn hst h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.storeScr _ _ _ _ _ _ _ _ hfn hst)
      (fun _ _ _ => T.gprSpec.storeScr_spec hfn hst h1 h2 h3 h4)
  storeZextIdxScr_spec hfn hst h1 h2 h3 h4 h5 h6 h7 h8 :=
    S.lift_fallsTo (S.labelClean.storeZextIdxScr _ _ _ _ _ _ _ _ _ _ _ hfn hst)
      (fun _ _ _ => T.gprSpec.storeZextIdxScr_spec hfn hst h1 h2 h3 h4 h5 h6 h7 h8)
  loadScr_spec hfn hld h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.loadScr _ _ _ _ _ _ _ _ hfn hld)
      (fun _ _ _ => T.gprSpec.loadScr_spec hfn hld h1 h2 h3 h4)
  loadZextIdxScr_spec hfn hld h1 h2 h3 h4 h5 h6 h7 :=
    S.lift_fallsTo (S.labelClean.loadZextIdxScr _ _ _ _ _ _ _ _ _ _ _ hfn hld)
      (fun _ _ _ => T.gprSpec.loadZextIdxScr_spec hfn hld h1 h2 h3 h4 h5 h6 h7)
  opScr_spec hfn hop h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.opScr _ _ _ _ _ _ _ _ _ hfn hop)
      (fun _ _ _ => T.gprSpec.opScr_spec hfn hop h1 h2 h3 h4 h5)
  ccmp_spec hfn hcc h1 h2 h3 :=
    S.lift_fallsTo (S.labelClean.ccmp _ _ _ _ _ _ _ _ _ _ hfn hcc)
      (fun _ _ _ => T.gprSpec.ccmp_spec hfn hcc h1 h2 h3)
  selectNeg_spec hfn hsn h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.selectNeg _ _ _ _ _ _ _ _ hfn hsn)
      (fun _ _ _ => T.gprSpec.selectNeg_spec hfn hsn h1 h2 h3 h4 h5)
  cmpZeroMemJcc_spec hfn hcz hc hlab h1 h2 hcont :=
    S.lift_branch _ (S.labelClean.cmpZeroMemJcc _ _ _ _ _ _ _ hfn hcz) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' =>
        T.gprSpec.cmpZeroMemJcc_spec hfn hcz hc' hlab' h1 h2 hcont')
  cmpZeroMemZextIdxJcc_spec hfn hcz hc hlab h1 h2 h3 h4 h5 hcont :=
    S.lift_branch _ (S.labelClean.cmpZeroMemZextIdxJcc _ _ _ _ _ _ _ _ _ _ hfn hcz) hc hlab
      hcont (fun _ _ _ _ hc' hlab' hcont' =>
        T.gprSpec.cmpZeroMemZextIdxJcc_spec hfn hcz hc' hlab' h1 h2 h3 h4 h5 hcont')
  opZ_zext hz hfn hop h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.opZ _ _ _ _ _ _ _ _ hfn hop)
      (fun _ _ _ => T.gprSpec.opZ_zext hz hfn hop h1 h2 h3 h4)
  bitfield_spec hfn hbf h1 h2 h3 :=
    S.lift_fallsTo (S.labelClean.bitfield _ _ _ _ _ _ _ _ _ hfn hbf)
      (fun _ _ _ => T.gprSpec.bitfield_spec hfn hbf h1 h2 h3)
  selectExt_spec hfn hse h1 h2 h3 h4 h5 h6 h7 :=
    S.lift_fallsTo (S.labelClean.selectExt _ _ _ _ _ _ _ _ _ _ hfn hse)
      (fun _ _ _ => T.gprSpec.selectExt_spec hfn hse h1 h2 h3 h4 h5 h6 h7)
  shiftInvAlu_spec hfn hsi h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.shiftInvAlu _ _ _ _ _ _ _ _ _ _ hfn hsi)
      (fun _ _ _ => T.gprSpec.shiftInvAlu_spec hfn hsi h1 h2 h3 h4 h5)
  shiftTest_spec hfn hst h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.shiftTest _ _ _ _ _ _ _ _ _ _ _ hfn hst)
      (fun _ _ _ => T.gprSpec.shiftTest_spec hfn hst h1 h2 h3 h4 h5)
  shiftCmnZero_spec hfn hcm h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.shiftCmnZero _ _ _ _ _ _ _ _ _ _ _ hfn hcm)
      (fun _ _ _ => T.gprSpec.shiftCmnZero_spec hfn hcm h1 h2 h3 h4 h5)
  cmnImmZero_spec hfn hcm h1 h2 h3 :=
    S.lift_fallsTo (S.labelClean.cmnImmZero _ _ _ _ _ _ _ _ hfn hcm)
      (fun _ _ _ => T.gprSpec.cmnImmZero_spec hfn hcm h1 h2 h3)
  shiftCmnNegEqNe_spec ho hfn hcm h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.shiftCmnNegEqNe _ _ _ _ _ _ _ _ _ _ _ hfn hcm)
      (fun _ _ _ => T.gprSpec.shiftCmnNegEqNe_spec ho hfn hcm h1 h2 h3 h4 h5)

private theorem layoutGprSpecExt (S : LayoutHostSpec T ops) :
    GprTargetExt (layoutMach T ops S.padDir) T.gpr T.frame.scratch where
  cmpMemZextIdx_spec hcm h1 h2 h3 h4 h5 h6 h7 h8 :=
    S.lift_fallsTo (S.labelClean.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ hcm)
      (fun _ _ _ => T.gprSpecExt.cmpMemZextIdx_spec hcm h1 h2 h3 h4 h5 h6 h7 h8)
  cmpMemZextIdx_flags_spec hcf hcm h1 h2 h3 h4 h5 h6 h7 h8 :=
    S.lift_fallsTo (S.labelClean.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ hcm)
      (fun _ _ _ => T.gprSpecExt.cmpMemZextIdx_flags_spec hcf hcm h1 h2 h3 h4 h5 h6 h7 h8)
  cmpMemZextIdx_zext hz := fun hcm h1 h2 h3 h4 h5 h6 h7 h8 =>
    S.lift_fallsTo (S.labelClean.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ hcm)
      (fun _ _ _ => T.gprSpecExt.cmpMemZextIdx_zext hz hcm h1 h2 h3 h4 h5 h6 h7 h8)
  widenZextCmp_aluMem_none := T.gprSpecExt.widenZextCmp_aluMem_none
  op_sub_zext32 hw := fun h1 h2 h3 h4 hop h5 =>
    S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
      (fun _ _ _ => T.gprSpecExt.op_sub_zext32 hw h1 h2 h3 h4 hop h5)
  opScr_sub_zext32 hw := fun hfn h1 h2 h3 h4 hop h5 h6 =>
    S.lift_fallsTo (S.labelClean.opScr _ _ _ _ _ _ _ _ _ hfn hop)
      (fun _ _ _ => T.gprSpecExt.opScr_sub_zext32 hw hfn h1 h2 h3 h4 hop h5 h6)
  opAddrScr_sub_zext32 hw := fun hfn h1 h2 h3 h4 hop h5 h6 h7 =>
    S.lift_fallsTo (S.labelClean.opAddrScr _ _ _ _ _ _ _ _ _ _ _ hfn hop)
      (fun _ _ _ => T.gprSpecExt.opAddrScr_sub_zext32 hw hfn h1 h2 h3 h4 hop h5 h6 h7)
  storeAddrScr_spec hfn hst h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.storeAddrScr _ _ _ _ _ _ _ _ _ _ hfn hst)
      (fun _ _ _ => T.gprSpecExt.storeAddrScr_spec hfn hst h1 h2 h3 h4 h5)
  storeZextIdxAddrScr_spec hfn hst h1 h2 h3 h4 h5 h6 h7 h8 h9 :=
    S.lift_fallsTo (S.labelClean.storeZextIdxAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ hfn hst)
      (fun _ _ _ => T.gprSpecExt.storeZextIdxAddrScr_spec hfn hst h1 h2 h3 h4 h5 h6 h7 h8 h9)
  loadAddrScr_spec hfn hld h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.loadAddrScr _ _ _ _ _ _ _ _ _ _ hfn hld)
      (fun _ _ _ => T.gprSpecExt.loadAddrScr_spec hfn hld h1 h2 h3 h4 h5)
  loadZextIdxAddrScr_spec hfn hld h1 h2 h3 h4 h5 h6 h7 h8 :=
    S.lift_fallsTo (S.labelClean.loadZextIdxAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ hfn hld)
      (fun _ _ _ => T.gprSpecExt.loadZextIdxAddrScr_spec hfn hld h1 h2 h3 h4 h5 h6 h7 h8)
  opAddrScr_spec hfn hop h1 h2 h3 h4 h5 h6 :=
    S.lift_fallsTo (S.labelClean.opAddrScr _ _ _ _ _ _ _ _ _ _ _ hfn hop)
      (fun _ _ _ => T.gprSpecExt.opAddrScr_spec hfn hop h1 h2 h3 h4 h5 h6)
  leaArithScr_spec hfn hla h1 h2 h3 h4 h5 h6 :=
    S.lift_fallsTo (S.labelClean.leaArithScr _ _ _ _ _ _ _ _ _ _ _ hfn hla)
      (fun _ _ _ => T.gprSpecExt.leaArithScr_spec hfn hla h1 h2 h3 h4 h5 h6)
  leaArithZextScr_spec hfn hla h1 h2 h3 h4 h5 h6 :=
    S.lift_fallsTo (S.labelClean.leaArithZextScr _ _ _ _ _ _ _ _ _ _ hfn hla)
      (fun _ _ _ => T.gprSpecExt.leaArithZextScr_spec hfn hla h1 h2 h3 h4 h5 h6)
  shiftAlu_scrReg_spec hsr hsa h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.shiftAlu _ _ _ _ _ _ _ _ _ hsa)
      (fun _ _ _ => T.gprSpecExt.shiftAlu_scrReg_spec hsr hsa h1 h2 h3 h4 h5)
  opAddrScr_aluZero_spec hfn haz hcl hop h1 h2 h3 h4 h5 h6 :=
    S.lift_fallsTo (S.labelClean.opAddrScr _ _ _ _ _ _ _ _ _ _ _ hfn hop)
      (fun _ _ _ => T.gprSpecExt.opAddrScr_aluZero_spec hfn haz hcl hop h1 h2 h3 h4 h5 h6)
  cmpMemAddrScr_spec hfn hcm h1 h2 h3 h4 h5 h6 :=
    S.lift_fallsTo (S.labelClean.cmpMemAddrScr _ _ _ _ _ _ _ _ _ _ _ _ hfn hcm)
      (fun _ _ _ => T.gprSpecExt.cmpMemAddrScr_spec hfn hcm h1 h2 h3 h4 h5 h6)
  cmpMemZextIdxAddrScr_spec hfn hcm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 :=
    S.lift_fallsTo (S.labelClean.cmpMemZextIdxAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfn hcm)
      (fun _ _ _ => T.gprSpecExt.cmpMemZextIdxAddrScr_spec hfn hcm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
  loadSextAddrScr_spec hfn hls h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.loadSextAddrScr _ _ _ _ _ _ _ _ _ _ _ hfn hls)
      (fun _ _ _ => T.gprSpecExt.loadSextAddrScr_spec hfn hls h1 h2 h3 h4 h5)
  loadSextZextIdxAddrScr_spec hfn hls h1 h2 h3 h4 h5 h6 h7 h8 :=
    S.lift_fallsTo (S.labelClean.loadSextZextIdxAddrScr _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfn hls)
      (fun _ _ _ => T.gprSpecExt.loadSextZextIdxAddrScr_spec hfn hls h1 h2 h3 h4 h5 h6 h7 h8)
  mulAdd_spec hfn hma h1 h2 h3 h4 h5 h6 h7 :=
    S.lift_fallsTo (S.labelClean.mulAdd _ _ _ _ _ _ _ _ _ hfn hma)
      (fun _ _ _ => T.gprSpecExt.mulAdd_spec hfn hma h1 h2 h3 h4 h5 h6 h7)
  testMemZextIdx_spec hfn htm h1 h2 h3 h4 h5 h6 h7 h8 :=
    S.lift_fallsTo (S.labelClean.testMemZextIdx _ _ _ _ _ _ _ _ _ _ _ hfn htm)
      (fun _ _ _ => T.gprSpecExt.testMemZextIdx_spec hfn htm h1 h2 h3 h4 h5 h6 h7 h8)
  testMemZextIdx_boolFlag_spec htf := fun hfn hcl hco htm h1 h2 h3 h4 h5 h6 h7 h8 =>
    S.lift_fallsTo (S.labelClean.testMemZextIdx _ _ _ _ _ _ _ _ _ _ _ hfn htm)
      (fun _ _ _ =>
        T.gprSpecExt.testMemZextIdx_boolFlag_spec htf hfn hcl hco htm h1 h2 h3 h4 h5 h6 h7 h8)
  testMemZextIdx_zext hz := fun hfn htm h1 h2 h3 h4 h5 h6 h7 h8 =>
    S.lift_fallsTo (S.labelClean.testMemZextIdx _ _ _ _ _ _ _ _ _ _ _ hfn htm)
      (fun _ _ _ => T.gprSpecExt.testMemZextIdx_zext hz hfn htm h1 h2 h3 h4 h5 h6 h7 h8)
  testOpScr_spec hfn hto h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.testOpScr _ _ _ _ _ _ _ _ _ _ hfn hto)
      (fun _ _ _ => T.gprSpecExt.testOpScr_spec hfn hto h1 h2 h3 h4 h5)
  testMemScr_spec hfn htm h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.testMemScr _ _ _ _ _ _ _ _ _ _ hfn htm)
      (fun _ _ _ => T.gprSpecExt.testMemScr_spec hfn htm h1 h2 h3 h4 h5)

@[reducible] private def layoutTarget (S : LayoutHostSpec T ops) : Target where
  toIsa := T.toIsa
  mach := layoutMach T ops S.padDir
  gprSpec := layoutGprSpec S
  frameSpec := layoutFrameTarget S
  vecSpec := layoutVecSpec S
  gprSpecExt := layoutGprSpecExt S

/-! ## 5. `LabelsUnique`, `Defined` Iff, `FnSpec` Equivalence, and Main Theorem -/

private theorem nodup_filter_aux {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
    · exact ih h.2

private theorem nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnd.1
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnd.1
    · exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem layout_labelsUnique (S : LayoutHostSpec T ops) (hl : LayoutHost T ops) :
    (layoutTarget S).LabelsUnique hl := by
  have hnd_orig := origCode_labels_nodup hl
  have hu_orig := (nodup_collectLabels_iff_unique S.opsLaw hl.origCode).mp hnd_orig
  have hnd_base : (collectLabels ops (T.mach.prog hl.base)).Nodup :=
    (nodup_collectLabels_iff_unique S.opsLaw (T.mach.prog hl.base)).mpr fun i j l hi hj =>
      hl.hu i j l (by simpa [S.mkLabel_eq] using hi) (by simpa [S.mkLabel_eq] using hj)
  have hnd_ext : (extLabels hl).Nodup := nodup_filter_aux _ hnd_base
  intro i j l hi hj
  change (origProg S.padDir hl)[i]? = some (T.frame.label l) at hi
  change (origProg S.padDir hl)[j]? = some (T.frame.label l) at hj
  rw [origProg_getElem? S.padDir hl i] at hi
  rw [origProg_getElem? S.padDir hl j] at hj
  have hno_pad : ∀ x, S.padDir ≠ T.frame.label x := fun x h => by
    have := congrArg ops.labelOf? h
    rw [S.padDir_noLab, ← S.mkLabel_eq x, S.opsLaw.labelOf_mkLabel] at this; cases this
  have hparse : ∀ idx,
      (if idx < hl.origCode.length then hl.origCode[idx]?
       else if idx = hl.origCode.length then some S.padDir
       else if h : (idx - (hl.origCode.length + 1)) / 2 < (extLabels hl).length then
         if (idx - (hl.origCode.length + 1)) % 2 = 0 then
           some (ops.mkLabel (extLabels hl)[(idx - (hl.origCode.length + 1)) / 2])
         else some S.padDir
       else none) = some (T.frame.label l) →
      (idx < hl.origCode.length ∧ hl.origCode[idx]? = some (ops.mkLabel l)) ∨
      (hl.origCode.length < idx ∧ (idx - (hl.origCode.length + 1)) % 2 = 0 ∧
        ∃ h : (idx - (hl.origCode.length + 1)) / 2 < (extLabels hl).length,
          (extLabels hl)[(idx - (hl.origCode.length + 1)) / 2] = l) := by
    intro idx h
    by_cases h1 : idx < hl.origCode.length
    · simp only [h1, ↓reduceIte] at h
      exact Or.inl ⟨h1, by simpa [S.mkLabel_eq] using h⟩
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : idx = hl.origCode.length
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h
        exact absurd h (hno_pad l)
      · simp only [h2, ↓reduceIte] at h
        split at h
        · rename_i hlt
          by_cases hmod : (idx - (hl.origCode.length + 1)) % 2 = 0
          · simp only [hmod, ↓reduceIte, Option.some.injEq] at h
            rw [← S.mkLabel_eq l] at h
            exact Or.inr ⟨by omega, hmod, hlt, S.opsLaw.mkLabel_inj h⟩
          · simp only [hmod, ↓reduceIte, Option.some.injEq] at h
            exact absurd h (hno_pad l)
        · cases h
  rcases hparse i hi with ⟨hi1, hi_o⟩ | ⟨hi1, him, hilt, hi_e⟩ <;>
  rcases hparse j hj with ⟨hj1, hj_o⟩ | ⟨hj1, hjm, hjlt, hj_e⟩
  · exact hu_orig i j l hi_o hj_o
  · exfalso
    have hmem_e : l ∈ extLabels hl := by rw [← hj_e]; exact List.getElem_mem hjlt
    have hnot : l ∉ collectLabels ops hl.origCode := by
      simp only [extLabels, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hmem_e
      exact hmem_e.2
    exact hnot ((collectLabels_mem_iff S.opsLaw hl.origCode l).mpr (List.mem_of_getElem? hi_o))
  · exfalso
    have hmem_e : l ∈ extLabels hl := by rw [← hi_e]; exact List.getElem_mem hilt
    have hnot : l ∉ collectLabels ops hl.origCode := by
      simp only [extLabels, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hmem_e
      exact hmem_e.2
    exact hnot ((collectLabels_mem_iff S.opsLaw hl.origCode l).mpr (List.mem_of_getElem? hj_o))
  · have hdiv_eq : (i - (hl.origCode.length + 1)) / 2 = (j - (hl.origCode.length + 1)) / 2 :=
      nodup_getElem_inj hnd_ext hilt hjlt (hi_e.trans hj_e.symm)
    omega

private theorem layout_defined_iff (S : LayoutHostSpec T ops) (hl : LayoutHost T ops) (l : Sym) :
    (layoutTarget S).Defined hl l ↔ T.Defined hl.base l := by
  constructor
  · rintro ⟨k, hk⟩
    change (origProg S.padDir hl)[k]? = some (T.frame.label l) at hk
    rw [origProg_getElem? S.padDir hl k] at hk
    by_cases h1 : k < hl.origCode.length
    · simp only [h1, ↓reduceIte] at hk
      rw [← S.mkLabel_eq l] at hk
      have hnew := (hl.hp1 k l hk).1
      refine ⟨hl.k0 + hl.mapIdx k, ?_⟩
      rw [← S.mkLabel_eq l]; exact base_getElem?_of_newCode hl hnew
    · simp only [h1, ↓reduceIte] at hk
      by_cases h2 : k = hl.origCode.length
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hk
        have := congrArg ops.labelOf? hk
        rw [S.padDir_noLab, ← S.mkLabel_eq l, S.opsLaw.labelOf_mkLabel] at this; cases this
      · simp only [h2, ↓reduceIte] at hk
        split at hk
        · rename_i hlt
          split at hk
          · simp only [Option.some.injEq] at hk
            rw [← S.mkLabel_eq l] at hk
            have heq := S.opsLaw.mkLabel_inj hk
            have hmem_e : l ∈ extLabels hl := by rw [← heq]; exact List.getElem_mem hlt
            have hmem_b : l ∈ collectLabels ops (T.mach.prog hl.base) := by
              simp only [extLabels, List.mem_filter] at hmem_e; exact hmem_e.1
            have hm := (collectLabels_mem_iff S.opsLaw _ l).mp hmem_b
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
            exact ⟨idx, by rw [List.getElem?_eq_getElem hidx, hget, S.mkLabel_eq]⟩
          · simp only [Option.some.injEq] at hk
            have := congrArg ops.labelOf? hk
            rw [S.padDir_noLab, ← S.mkLabel_eq l, S.opsLaw.labelOf_mkLabel] at this; cases this
        · cases hk
  · rintro ⟨kb, hkb⟩
    by_cases hmem_o : l ∈ collectLabels ops hl.origCode
    · have hm := (collectLabels_mem_iff S.opsLaw hl.origCode l).mp hmem_o
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
      refine ⟨i, ?_⟩
      change (origProg S.padDir hl)[i]? = some (T.frame.label l)
      rw [origProg_getElem? S.padDir hl i]
      simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, hget, S.mkLabel_eq]
    · have hmem_b : l ∈ collectLabels ops (T.mach.prog hl.base) :=
        (collectLabels_mem_iff S.opsLaw _ l).mpr (by
          rw [S.mkLabel_eq]; exact List.mem_of_getElem? hkb)
      have hmem_e : l ∈ extLabels hl := by
        simp only [extLabels, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not]
        exact ⟨hmem_b, hmem_o⟩
      obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hmem_e
      refine ⟨hl.origCode.length + 1 + 2 * t, ?_⟩
      change (origProg S.padDir hl)[hl.origCode.length + 1 + 2 * t]? = some (T.frame.label l)
      rw [origProg_getElem? S.padDir hl (hl.origCode.length + 1 + 2 * t)]
      simp only [show ¬(hl.origCode.length + 1 + 2 * t < hl.origCode.length) by omega,
        show ¬(hl.origCode.length + 1 + 2 * t = hl.origCode.length) by omega,
        show hl.origCode.length + 1 + 2 * t - (hl.origCode.length + 1) = 2 * t by omega,
        show 2 * t / 2 = t by omega, show 2 * t % 2 = 0 by omega,
        ht, ↓reduceDIte, ↓reduceIte, hget, S.mkLabel_eq]

private theorem eventually_mono {State : Type} {trans : State → _root_.Post → Prop}
    {P Q : State → Prop} {s : State}
    (h1 : Eventually trans P s) (h2 : ∀ st, P st → Q st) : Eventually trans Q s :=
  Eventually.rec (fun st hp => Eventually.done st (h2 st hp))
    (fun initial mid_p htr _ ih => Eventually.step initial mid_p htr ih) h1

private theorem layout_fnSpec_iff (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {g : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    (layoutTarget S).FnSpec hl g spec n nX ↔ T.FnSpec hl.base g spec n nX := by
  constructor <;> intro h args m Q X hsp s ra R hargs hra hspE hmem
  · exact eventually_mono (h args m Q X hsp s ra R hargs hra hspE hmem) fun st hst => by
      rcases hst with hret | ⟨sym', cs', xs', m', hX, hdef, hrest⟩
      · exact Or.inl hret
      · exact Or.inr ⟨sym', cs', xs', m', hX, (layout_defined_iff S hl sym').mp hdef, hrest⟩
  · exact eventually_mono (h args m Q X hsp s ra R hargs hra hspE hmem) fun st hst => by
      rcases hst with hret | ⟨sym', cs', xs', m', hX, hdef, hrest⟩
      · exact Or.inl hret
      · exact Or.inr ⟨sym', cs', xs', m', hX, (layout_defined_iff S hl sym').mpr hdef, hrest⟩

private theorem layout_fnSpecGen_iff (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {ro : RoState} {addr : T.mach.Addr} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    (layoutTarget S).FnSpecGen hl (some ro) addr spec n nX ↔
      T.FnSpecGen hl.base (some ro) addr spec n nX := by
  constructor <;> intro h args m Q X hsp s ra R hargs hra hspE hmem
  · exact eventually_mono (h args m Q X hsp s ra R hargs hra hspE hmem) fun st hst => by
      rcases hst with hret | ⟨sym', cs', xs', m', hX, hdef, hrest⟩
      · exact Or.inl hret
      · exact Or.inr ⟨sym', cs', xs', m', hX, (layout_defined_iff S hl sym').mp hdef, hrest⟩
  · exact eventually_mono (h args m Q X hsp s ra R hargs hra hspE hmem) fun st hst => by
      rcases hst with hret | ⟨sym', cs', xs', m', hX, hdef, hrest⟩
      · exact Or.inl hret
      · exact Or.inr ⟨sym', cs', xs', m', hX, (layout_defined_iff S hl sym').mpr hdef, hrest⟩

private theorem layout_fnSpecRo_iff (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {ro : RoState} {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    (layoutTarget S).FnSpecRo hl ro sym spec n nX ↔ T.FnSpecRo hl.base ro sym spec n nX :=
  layout_fnSpecGen_iff S hl

/-- **Master generic layout soundness theorem:** lifts `Rega.lowerFn_gen_correct` (`.roAddr`,
`.fnAddr`, `.callTable`, `.callInd`, `.stackalloc`) across `layoutDirs ops origCode`. -/
theorem layoutDirs_lowerFn_gen_correct (S : LayoutHostSpec T ops)
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext) (tables : List CallTable)
    (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv) (n nX indBound : Nat) (bound : Sym → Nat)
    {origCode : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl_fn : Rega.lowerFn T.toIsa hints E f tables = .ok origCode)
    (hc : (layoutDirs ops origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) (hfr : Rega.effFrame T.toIsa hints E tables ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      T.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) (hro : T.RoAddrOk host ro)
    (hca : T.CodeAddrOk host ro)
    (hcs : E.hasCallInd = true →
      T.CodeSpecOk host ro Ψ indBound nX ∧
        Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + indBound ≤ n) :
    T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
      (Func.specRoInd ro Γ Ψ f.body) n nX := by
  by_cases hact : layoutDirs ops origCode = origCode
  · rw [hact] at hc
    exact Rega.lowerFn_gen_correct T host hints E tables ro f Γ Ψ n nX indBound bound hwf hl_fn
      hc hu hfr hn hcal hex htables hro hca hcs
  · obtain ⟨him⟩ := layoutDirs_indexMap S.opsLaw origCode
    rcases him with heq | ⟨mapIdx, hmapLe, hmapEnd, hp1, hp2, hp3, hp4, hrel, hlen⟩
    · exact absurd heq hact
    · let hl : LayoutHost T ops :=
        { base := host, origCode := origCode, k0 := k₀, hInfix := hc, hu := hu,
          hactive := hact, mapIdx := mapIdx, hmapLe := hmapLe, hmapEnd := hmapEnd,
          hp1 := hp1, hp2 := hp2, hp3 := hp3, hp4 := hp4, hrel := hrel, hlen := hlen }
      have hc_orig : origCode.IsInfixAt ((layoutTarget S).mach.prog hl) 0 := by
        show origCode.IsInfixAt (origProg S.padDir hl) 0
        exact ⟨[S.padDir] ++ (extLabels hl).flatMap (fun l => [ops.mkLabel l, S.padDir]), by
          simp [origProg, List.append_assoc, hl]⟩
      have hspec_l :=
        Rega.lowerFn_gen_correct (layoutTarget S) hl hints E tables ro f Γ Ψ n nX indBound bound
          hwf hl_fn hc_orig (layout_labelsUnique S hl) hfr hn
          (fun g as bs hmem =>
            let ⟨hfs, hbd⟩ := hcal g as bs hmem
            ⟨(layout_fnSpecRo_iff S hl).mpr hfs, hbd⟩)
          (fun g hmem =>
            let ⟨hdef, hle⟩ := hex g hmem
            ⟨(layout_defined_iff S hl g).mpr hdef, hle⟩)
          htables hro hca
          (fun hci =>
            let ⟨hcok, hbd⟩ := hcs hci
            ⟨fun p as bs => (layout_fnSpecGen_iff S hl).mpr (hcok p as bs), hbd⟩)
      exact (layout_fnSpecGen_iff S hl).mp hspec_l

/-- **Main generic soundness theorem (with call tables & SLRO `.rodata`):** if `Rega.lowerFn`
emits `origCode` with `tables` and `layoutDirs ops origCode` appears at `k₀` inside `host`, then
`host` satisfies `T.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX`. -/
theorem layoutDirs_lowerFn_tables_ro_correct (S : LayoutHostSpec T ops)
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext) (tables : List CallTable)
    (ro : RoState) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl_fn : Rega.lowerFn T.toIsa hints E f tables = .ok origCode)
    (hc : (layoutDirs ops origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) (hfr : Rega.effFrame T.toIsa hints E tables ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      T.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) (hro : T.RoAddrOk host ro) :
    T.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX := by
  by_cases hact : layoutDirs ops origCode = origCode
  · rw [hact] at hc
    exact Rega.lowerFn_tables_ro_correct T host hints E tables ro f Γ n nX bound hwf hl_fn hc hu
      hfr hn hcal hex htables hro
  · obtain ⟨him⟩ := layoutDirs_indexMap S.opsLaw origCode
    rcases him with heq | ⟨mapIdx, hmapLe, hmapEnd, hp1, hp2, hp3, hp4, hrel, hlen⟩
    · exact absurd heq hact
    · let hl : LayoutHost T ops :=
        { base := host, origCode := origCode, k0 := k₀, hInfix := hc, hu := hu,
          hactive := hact, mapIdx := mapIdx, hmapLe := hmapLe, hmapEnd := hmapEnd,
          hp1 := hp1, hp2 := hp2, hp3 := hp3, hp4 := hp4, hrel := hrel, hlen := hlen }
      have hc_orig : origCode.IsInfixAt ((layoutTarget S).mach.prog hl) 0 := by
        show origCode.IsInfixAt (origProg S.padDir hl) 0
        exact ⟨[S.padDir] ++ (extLabels hl).flatMap (fun l => [ops.mkLabel l, S.padDir]), by
          simp [origProg, List.append_assoc, hl]⟩
      have hspec_l :=
        Rega.lowerFn_tables_ro_correct (layoutTarget S) hl hints E tables ro f Γ n nX bound
          hwf hl_fn hc_orig (layout_labelsUnique S hl) hfr hn
          (fun g as bs hmem =>
            let ⟨hfs, hbd⟩ := hcal g as bs hmem
            ⟨(layout_fnSpecRo_iff S hl).mpr hfs, hbd⟩)
          (fun g hmem =>
            let ⟨hdef, hle⟩ := hex g hmem
            ⟨(layout_defined_iff S hl g).mpr hdef, hle⟩)
          htables hro
      exact (layout_fnSpecRo_iff S hl).mp hspec_l

/-- **Main generic soundness theorem (with call tables):** if `Rega.lowerFn` emits `origCode`
with `tables` and `layoutDirs ops origCode` appears at `k₀` inside `host`, then `host` satisfies
`T.FnSpec host f.name (Func.spec Γ f.body) n nX`. -/
theorem layoutDirs_lowerFn_tables_correct (S : LayoutHostSpec T ops)
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext) (tables : List CallTable) (f : Fn)
    (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl_fn : Rega.lowerFn T.toIsa hints E f tables = .ok origCode)
    (hc : (layoutDirs ops origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) (hfr : Rega.effFrame T.toIsa hints E tables ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) :
    T.FnSpec host f.name (Func.spec Γ f.body) n nX := by
  by_cases hact : layoutDirs ops origCode = origCode
  · rw [hact] at hc
    exact Rega.lowerFn_tables_correct T host hints E tables f Γ n nX bound hwf hl_fn hc hu hfr hn
      hcal hex htables
  · obtain ⟨him⟩ := layoutDirs_indexMap S.opsLaw origCode
    rcases him with heq | ⟨mapIdx, hmapLe, hmapEnd, hp1, hp2, hp3, hp4, hrel, hlen⟩
    · exact absurd heq hact
    · let hl : LayoutHost T ops :=
        { base := host, origCode := origCode, k0 := k₀, hInfix := hc, hu := hu,
          hactive := hact, mapIdx := mapIdx, hmapLe := hmapLe, hmapEnd := hmapEnd,
          hp1 := hp1, hp2 := hp2, hp3 := hp3, hp4 := hp4, hrel := hrel, hlen := hlen }
      have hc_orig : origCode.IsInfixAt ((layoutTarget S).mach.prog hl) 0 := by
        show origCode.IsInfixAt (origProg S.padDir hl) 0
        exact ⟨[S.padDir] ++ (extLabels hl).flatMap (fun l => [ops.mkLabel l, S.padDir]), by
          simp [origProg, List.append_assoc, hl]⟩
      have hspec_l :=
        Rega.lowerFn_tables_correct (layoutTarget S) hl hints E tables f Γ n nX bound hwf hl_fn
          hc_orig (layout_labelsUnique S hl) hfr hn
          (fun g as bs hmem =>
            let ⟨hfs, hbd⟩ := hcal g as bs hmem
            ⟨(layout_fnSpec_iff S hl).mpr hfs, hbd⟩)
          (fun g hmem =>
            let ⟨hdef, hle⟩ := hex g hmem
            ⟨(layout_defined_iff S hl g).mpr hdef, hle⟩)
          htables
      exact (layout_fnSpec_iff S hl).mp hspec_l

/-- **Main generic soundness theorem:** if `Rega.lowerFn` emits `origCode` and
`layoutDirs ops origCode` appears at `k₀` inside `host`, then `host` satisfies
`T.FnSpec host f.name (Func.spec Γ f.body) n nX`. -/
theorem layoutDirs_lowerFn_correct (S : LayoutHostSpec T ops)
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext) (f : Fn)
    (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl_fn : Rega.lowerFn T.toIsa hints E f = .ok origCode)
    (hc : (layoutDirs ops origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) (hfr : Rega.effFrame T.toIsa hints E ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  layoutDirs_lowerFn_tables_correct S host hints E [] f Γ n nX bound hwf hl_fn hc hu hfr hn
    hcal hex (T.TablesOk_nil host)

end Generic

end BlockLayout
end LeanQbe.T
