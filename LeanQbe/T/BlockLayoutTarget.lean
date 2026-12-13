/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BlockLayoutIndex
public import LeanQbe.T.CodeWp
public import LeanQbe.T.Rega
public import LeanQbe.T.Wf
import LeanQbe.T.RegaLemmas4

/-! # Target-Generic `LayoutTarget`, `CodeHost` Dual-Start Simulation, & `layoutDirs_lowerFn_*` -/

set_option autoImplicit false

namespace LeanQbe.T
namespace BlockLayout

/-! ## 1. `LayoutHost`, `origProg`, `layoutAddrOf`, and `layoutMach` -/

/-- Witness that `layoutDirs ops origCode` was actively transformed (not the identity fallback)
and is embedded at index `k0` in `base`. -/
public structure LayoutHost (T : Target) {C : Type} (ops : LayoutOps T.Directive C) where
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
private def extLabels {T : Target} {C : Type} {ops : LayoutOps T.Directive C}
    (hl : LayoutHost T ops) : List Sym :=
  let origLbls := collectLabels ops hl.origCode
  (collectLabels ops (T.mach.prog hl.base)).filter (fun l => !origLbls.contains l)

/-- Virtual program presented by `layoutMach`: `origCode` at index `0`, followed by `padDir` and
the external labels of `hl.base` separated by `padDir` so no `NoLab` snippet can cross into or
span external labels. -/
public def origProg {T : Target} {C : Type} {ops : LayoutOps T.Directive C}
    (padDir : T.Directive) (hl : LayoutHost T ops) : List T.Directive :=
  hl.origCode ++ [padDir] ++ (extLabels hl).flatMap (fun l => [ops.mkLabel l, padDir])

/-- Virtual address mapping for `origProg padDir hl`. -/
public def layoutAddrOf {T : Target} {C : Type} {ops : LayoutOps T.Directive C}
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

public theorem layoutAddrOf_of_le {T : Target} {C : Type} {ops : LayoutOps T.Directive C}
    (hl : LayoutHost T ops) {i : Nat} (hi : i ≤ hl.origCode.length) :
    layoutAddrOf hl i = T.mach.addrOf hl.base (hl.k0 + hl.mapIdx i) := by
  simp [layoutAddrOf, hi]

@[expose, reducible] public def layoutMach (T : Target) {C : Type} (ops : LayoutOps T.Directive C)
    (padDir : T.Directive) : Machine T.Reg T.VReg T.Cond T.Directive where
  MData := T.mach.MData; Addr := T.mach.Addr; State := T.mach.State; Host := LayoutHost T ops
  getGpr := T.mach.getGpr; getVec := T.mach.getVec; evalCond := T.mach.evalCond; mem := T.mach.mem
  mkState := T.mach.mkState; pc := T.mach.pc; data := T.mach.data
  pc_mk := T.mach.pc_mk; data_mk := T.mach.data_mk; mk_eta := T.mach.mk_eta
  prog := origProg padDir; addrOf := layoutAddrOf; labelAddr hl l := T.mach.labelAddr hl.base l
  addrBits := T.mach.addrBits; ofBits := T.mach.ofBits; addrValid := T.mach.addrValid
  addrBits_ofBits := T.mach.addrBits_ofBits; ofBits_addrBits := T.mach.ofBits_addrBits
  addrValid_ofBits := T.mach.addrValid_ofBits
  addrValid_labelAddr hl l := T.mach.addrValid_labelAddr hl.base l; step hl := T.mach.step hl.base

/-! ## 2. Target-Side Lifting Interface (`LayoutHostSpec`) -/

public structure LayoutHostSpec (T : Target) {C : Type} (ops : LayoutOps T.Directive C) where
  opsLaw : LayoutOpsLaw ops
  labelClean : Rega.LabelClean T.toIsa
  opZ_none : T.gpr.opZ? = T.gpr.opZ? := rfl
  mkLabel_eq : ∀ l, ops.mkLabel l = T.frame.label l
  padDir : T.Directive
  padDir_noLab : ops.labelOf? padDir = none
  label_addr_succ : ∀ h j l, (T.mach.prog h)[j]? = some (T.frame.label l) →
    T.mach.addrOf h (j + 1) = T.mach.addrOf h j
  lift_fallsTo : ∀ {hl k c gClob vClob fClob s Q post}, Rega.NoLab T.toIsa c →
    (∀ h k' post', T.mach.FallsTo T.gpr.condReads h k' c gClob vClob fClob s Q post') →
    (layoutMach T ops padDir).FallsTo T.gpr.condReads hl k c gClob vClob fClob s Q post
  lift_branch : ∀ {hl k j l c fClob} (vb : Bool) {s post}, Rega.NoLab T.toIsa c →
    c.IsInfixAt (origProg padDir hl) k → T.mach.labelAddr hl.base l = layoutAddrOf hl j →
    (∀ s', T.mach.Frame T.gpr.condReads s s' T.frame.scratch [] fClob →
      T.mach.mem s' = T.mach.mem s →
      (vb = true → (layoutMach T ops padDir).Run hl j s' post) ∧
      (vb = false → (layoutMach T ops padDir).Run hl (k + c.length) s' post)) →
    (∀ h k' j' post', c.IsInfixAt (T.mach.prog h) k' →
      T.mach.labelAddr h l = T.mach.addrOf h j' →
      (∀ s', T.mach.Frame T.gpr.condReads s s' T.frame.scratch [] fClob →
        T.mach.mem s' = T.mach.mem s →
        (vb = true → T.mach.Run h j' s' post') ∧
        (vb = false → T.mach.Run h (k' + c.length) s' post')) → T.mach.Run h k' s post') →
    (layoutMach T ops padDir).Run hl k s post
  call_single : ∀ sym, ∃ d, T.frame.call sym = [d] ∧ ops.isCall d = true ∧
    ops.labelOf? d = none ∧ ops.jmpOf? d = none ∧ ops.condOf? d = none ∧ d ≠ padDir
  ret_single : ∃ d, T.frame.ret = [d] ∧
    ops.labelOf? d = none ∧ ops.jmpOf? d = none ∧ ops.condOf? d = none ∧ d ≠ padDir
  exitJmp_single : ∀ sym, T.frame.exitJmp sym = [ops.mkJmp sym] ∧ ops.mkJmp sym ≠ padDir
  callTable_not_reloc : ∀ {r}, T.frame.callIdxReg? = some r → ∀ tblName,
    ∃ d ∈ T.frame.callTable tblName r,
      ops.isRelocatable d = false ∧ ops.labelOf? d = none ∧ d ≠ padDir := by intros; contradiction
  roAddr_not_reloc : ∀ {fn}, T.frame.roAddr? = some fn → ∀ rd sym,
    rd ∉ T.frame.scratch → rd ≠ T.frame.sp → ∃ d ∈ fn rd sym,
      ops.isRelocatable d = false ∧ ops.labelOf? d = none ∧ d ≠ padDir := by intros; contradiction
  callInd_not_reloc : ∀ {r fn}, T.frame.callIndReg? = some r → T.frame.callInd? = some fn →
    ∃ d ∈ fn r, ops.isRelocatable d = false ∧ ops.labelOf? d = none ∧ d ≠ padDir :=
    by intros; contradiction
  fnAddr_not_reloc : ∀ {fn}, T.frame.fnAddr? = some fn → ∀ rd sym,
    rd ∉ T.frame.scratch → rd ≠ T.frame.sp → ∃ d ∈ fn rd sym,
      ops.isRelocatable d = false ∧ ops.labelOf? d = none ∧ d ≠ padDir := by intros; contradiction
  lift_branch_vec : ∀ {fn}, T.vec.fcmpJcc? = some fn →
    ∀ {hl : LayoutHost T ops} {k j : Nat} {l : Sym} {c : List T.Directive}
      {fClob : FlagMask} (vb : Bool) {s : T.mach.MData} {post : T.mach.State → Prop},
    Rega.NoLab T.toIsa c →
    c.IsInfixAt (origProg padDir hl) k →
    T.mach.labelAddr hl.base l = layoutAddrOf hl j →
    (∀ s', T.mach.Frame T.gpr.condReads s s' T.frame.scratch T.vec.vecScratch fClob →
      T.mach.mem s' = T.mach.mem s →
      (vb = true → (layoutMach T ops padDir).Run hl j s' post) ∧
      (vb = false → (layoutMach T ops padDir).Run hl (k + c.length) s' post)) →
    (∀ (h : T.mach.Host) (k' j' : Nat) (post' : T.mach.State → Prop),
      c.IsInfixAt (T.mach.prog h) k' →
      T.mach.labelAddr h l = T.mach.addrOf h j' →
      (∀ s', T.mach.Frame T.gpr.condReads s s' T.frame.scratch T.vec.vecScratch fClob →
        T.mach.mem s' = T.mach.mem s →
        (vb = true → T.mach.Run h j' s' post') ∧
        (vb = false → T.mach.Run h (k' + c.length) s' post')) →
      T.mach.Run h k' s post') →
    (layoutMach T ops padDir).Run hl k s post := by intros; contradiction

/-! ## 3. Generic Structural & Address Lemmas -/

public theorem eventually_bind {State : Type} {trans : State → _root_.Post → Prop}
    {P Q : State → Prop} {s : State}
    (h1 : Eventually trans P s) (h2 : ∀ st, P st → Eventually trans Q st) :
    Eventually trans Q s :=
  Eventually.rec h2 (fun initial mid_p htr _ ih => Eventually.step initial mid_p htr ih) h1

section Generic
variable {T : Target} {C : Type} {ops : LayoutOps T.Directive C}

public theorem base_getElem?_of_newCode (hl : LayoutHost T ops) {idx : Nat} {d : T.Directive}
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

private theorem addrOf_eq_of_allLabelsBetween_of (hl : LayoutHost T ops)
    (hmk : ∀ l, ops.mkLabel l = T.frame.label l)
    (hsucc : ∀ (h : T.mach.Host) (j : Nat) (l : Sym),
      (T.mach.prog h)[j]? = some (T.frame.label l) →
      T.mach.addrOf h (j + 1) = T.mach.addrOf h j)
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
        rw [← hmk l]; exact base_getElem?_of_newCode hl hl_get
      rw [hprev, show hl.k0 + (b' + 1) = (hl.k0 + b') + 1 from by omega,
        hsucc hl.base (hl.k0 + b') l hbase_get]

private theorem addrOf_eq_of_sameAddr_of (hl : LayoutHost T ops)
    (hmk : ∀ l, ops.mkLabel l = T.frame.label l)
    (hsucc : ∀ (h : T.mach.Host) (j : Nat) (l : Sym),
      (T.mach.prog h)[j]? = some (T.frame.label l) →
      T.mach.addrOf h (j + 1) = T.mach.addrOf h j)
    {a b : Nat} (h : SameAddrByLabels ops (layoutDirs ops hl.origCode) a b) :
    T.mach.addrOf hl.base (hl.k0 + a) = T.mach.addrOf hl.base (hl.k0 + b) := by
  rcases h with h1 | h2
  · exact addrOf_eq_of_allLabelsBetween_of hl hmk hsucc h1
  · exact (addrOf_eq_of_allLabelsBetween_of hl hmk hsucc h2).symm

private theorem addrOf_eq_of_sameAddr (S : LayoutHostSpec T ops) (hl : LayoutHost T ops) {a b : Nat}
    (h : SameAddrByLabels ops (layoutDirs ops hl.origCode) a b) :
    T.mach.addrOf hl.base (hl.k0 + a) = T.mach.addrOf hl.base (hl.k0 + b) :=
  addrOf_eq_of_sameAddr_of hl S.mkLabel_eq S.label_addr_succ h

public theorem labelAddr_of_newCode (hl : LayoutHost T ops)
    (hmk : ∀ l, ops.mkLabel l = T.frame.label l) {jl : Nat} {l : Sym}
    (hjl : (layoutDirs ops hl.origCode)[jl]? = some (ops.mkLabel l)) :
    T.mach.labelAddr hl.base l = T.mach.addrOf hl.base (hl.k0 + jl) := by
  have hbase_get : (T.mach.prog hl.base)[hl.k0 + jl]? = some (T.frame.label l) := by
    rw [← hmk l]; exact base_getElem?_of_newCode hl hjl
  exact T.frameSpec.spec.labelAddr_eq hbase_get fun j hj hjl' =>
    Nat.ne_of_lt hj (hl.hu j (hl.k0 + jl) l hjl' hbase_get)

public theorem reaches_base_of (hl : LayoutHost T ops)
    (hmk : ∀ l, ops.mkLabel l = T.frame.label l)
    (hsucc : ∀ (h : T.mach.Host) (j : Nat) (l : Sym),
      (T.mach.prog h)[j]? = some (T.frame.label l) →
      T.mach.addrOf h (j + 1) = T.mach.addrOf h j)
    (hjmp : ∀ {idx : Nat} {l : Sym}, (T.mach.prog hl.base)[idx]? = some (ops.mkJmp l) →
      ∀ {s : T.mach.MData} {post : T.mach.State → Prop},
        Eventually (T.mach.step hl.base) post (T.mach.mkState s (T.mach.labelAddr hl.base l)) →
        Eventually (T.mach.step hl.base) post (T.mach.mkState s (T.mach.addrOf hl.base idx)))
    {j1 j2 : Nat} (hr : ReachesByLabelsOrJmp ops (layoutDirs ops hl.origCode) j1 j2)
    {s : T.mach.MData} {post : T.mach.State → Prop}
    (hcont : Eventually (T.mach.step hl.base) post
      (T.mach.mkState s (T.mach.addrOf hl.base (hl.k0 + j2)))) :
    Eventually (T.mach.step hl.base) post
      (T.mach.mkState s (T.mach.addrOf hl.base (hl.k0 + j1))) := by
  rcases hr with hsame | ⟨a', l, hsame1, hgetJmp, jl, hgetLbl, hsame2⟩
  · rw [addrOf_eq_of_sameAddr_of hl hmk hsucc hsame]; exact hcont
  · rw [addrOf_eq_of_sameAddr_of hl hmk hsucc hsame1]
    refine hjmp (base_getElem?_of_newCode hl hgetJmp) ?_
    rw [labelAddr_of_newCode hl hmk hgetLbl, addrOf_eq_of_sameAddr_of hl hmk hsucc hsame2]
    exact hcont

private theorem origCode_labels_nodup (hl : LayoutHost T ops) :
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

private theorem flatMap_pair_getElem? {D : Type} (f : Sym → D) (pad : D) (xs : List Sym) (u : Nat) :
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
private theorem origProg_getElem? (padDir : T.Directive) (hl : LayoutHost T ops) (k : Nat) :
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

/-- Every element of a bounded infix of `origProg padDir hl` matches `origCode` or `padDir`. -/
public theorem origProg_infix_at (padDir : T.Directive) (hl : LayoutHost T ops)
    {k : Nat} {c : List T.Directive} (hkle : k + c.length ≤ hl.origCode.length + 1)
    (hc : c.IsInfixAt (origProg padDir hl) k) :
    ∀ i (hi : i < c.length),
      if k + i < hl.origCode.length then hl.origCode[k + i]? = some c[i] else c[i] = padDir :=
  fun i hi => by
    have hget := List.isInfixAt_iff_getElem?.mp hc i hi
    rw [origProg_getElem? padDir hl (k + i)] at hget
    by_cases hlt : k + i < hl.origCode.length
    · simp only [hlt, ↓reduceIte] at hget ⊢; exact hget
    · have heq : k + i = hl.origCode.length := by omega
      simp only [hlt, ↓reduceIte] at hget ⊢
      simp only [heq, ↓reduceIte, Option.some.injEq] at hget
      exact hget.symm

private theorem origProg_getElem?_in_orig (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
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

/-- Any `NoLab` infix `c` of `origProg padDir hl` is empty, starts in `origCode` with
`k + c.length ≤ origCode.length + 1`, or is `[padDir]`. -/
public theorem noLab_infix_origProg_of (opsLaw : LayoutOpsLaw ops)
    (hmk : ∀ l, ops.mkLabel l = T.frame.label l) (padDir : T.Directive)
    (hl : LayoutHost T ops) {k : Nat} {c : List T.Directive}
    (hnl : Rega.NoLab T.toIsa c) (hc : c.IsInfixAt (origProg padDir hl) k) :
    c = [] ∨
    (k < hl.origCode.length ∧ k + c.length ≤ hl.origCode.length + 1) ∨
    c = [padDir] := by
  cases c with
  | nil => exact Or.inl rfl
  | cons d0 rest =>
    have hget0 : (origProg padDir hl)[k]? = some d0 := by
      simpa using List.isInfixAt_iff_getElem?.mp hc 0 (Nat.zero_lt_succ _)
    have hnl_of : ∀ x ∈ d0 :: rest, ops.labelOf? x = none := by
      intro x hx
      cases h : ops.labelOf? x with
      | none => rfl
      | some l =>
        have hx_eq := opsLaw.eq_mkLabel_of_labelOf x l h
        rw [hx_eq, hmk] at hx
        exact False.elim (hnl l hx)
    by_cases hk : k < hl.origCode.length
    · right; left; refine ⟨hk, ?_⟩
      by_cases hle : k + (d0 :: rest).length ≤ hl.origCode.length + 1
      · exact hle
      · have hi : hl.origCode.length + 1 - k < (d0 :: rest).length := by omega
        have hget1 : (origProg padDir hl)[hl.origCode.length + 1]? =
            some ((d0 :: rest)[hl.origCode.length + 1 - k]) := by
          have h1 := List.isInfixAt_iff_getElem?.mp hc (hl.origCode.length + 1 - k) hi
          rwa [show k + (hl.origCode.length + 1 - k) = hl.origCode.length + 1 from by omega] at h1
        rw [origProg_getElem? padDir hl (hl.origCode.length + 1)] at hget1
        simp only [show ¬(hl.origCode.length + 1 < hl.origCode.length) by omega,
          show ¬(hl.origCode.length + 1 = hl.origCode.length) by omega,
          Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte] at hget1
        split at hget1
        · simp only [Option.some.injEq] at hget1
          have := hnl_of _ (List.getElem_mem hi)
          rw [← hget1, opsLaw.labelOf_mkLabel] at this; cases this
        · cases hget1
    · right; right
      have hd0_pad : d0 = padDir := by
        rw [origProg_getElem? padDir hl k] at hget0
        simp only [hk, ↓reduceIte] at hget0
        by_cases h2 : k = hl.origCode.length
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hget0; exact hget0.symm
        · simp only [h2, ↓reduceIte] at hget0
          split at hget0
          · split at hget0
            · simp only [Option.some.injEq] at hget0
              have := hnl_of d0 (List.mem_cons_self ..)
              rw [← hget0, opsLaw.labelOf_mkLabel] at this; cases this
            · simp only [Option.some.injEq] at hget0; exact hget0.symm
          · cases hget0
      cases rest with
      | nil => simp [hd0_pad]
      | cons d1 rest' =>
        exfalso
        have hget1 : (origProg padDir hl)[k + 1]? = some d1 := by
          have h1 := List.isInfixAt_iff_getElem?.mp hc 1 (by simp)
          simpa [List.getElem_cons_succ] using h1
        rw [origProg_getElem? padDir hl k] at hget0
        rw [origProg_getElem? padDir hl (k + 1)] at hget1
        simp only [hk, show ¬(k + 1 < hl.origCode.length) by omega,
          show ¬(k + 1 = hl.origCode.length) by omega, ↓reduceIte] at hget0 hget1
        by_cases h2 : k = hl.origCode.length
        · subst h2
          simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte] at hget1
          split at hget1
          · simp only [Option.some.injEq] at hget1
            have := hnl_of d1 (by simp)
            rw [← hget1, opsLaw.labelOf_mkLabel] at this; cases this
          · cases hget1
        · simp only [h2, ↓reduceIte] at hget0
          split at hget0
          · by_cases hmod : (k - (hl.origCode.length + 1)) % 2 = 0
            · simp only [hmod, ↓reduceIte, Option.some.injEq] at hget0
              have := hnl_of d0 (List.mem_cons_self ..)
              rw [← hget0, opsLaw.labelOf_mkLabel] at this; cases this
            · have hmod1 : (k + 1 - (hl.origCode.length + 1)) % 2 = 0 := by omega
              simp only [hmod1, ↓reduceIte] at hget1
              split at hget1
              · simp only [Option.some.injEq] at hget1
                have := hnl_of d1 (by simp)
                rw [← hget1, opsLaw.labelOf_mkLabel] at this; cases this
              · cases hget1
          · cases hget0

private theorem origProg_label_cases (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {k : Nat} {l : Sym} (hk : (origProg S.padDir hl)[k]? = some (T.frame.label l)) :
    (k < hl.origCode.length ∧ hl.origCode[k]? = some (ops.mkLabel l)) ∨
    (hl.origCode.length < k ∧ (k - (hl.origCode.length + 1)) % 2 = 0 ∧
      ∃ h : (k - (hl.origCode.length + 1)) / 2 < (extLabels hl).length,
        (extLabels hl)[(k - (hl.origCode.length + 1)) / 2] = l) := by
  have hno_pad : S.padDir ≠ T.frame.label l := fun h => by
    have := congrArg ops.labelOf? h
    rw [S.padDir_noLab, ← S.mkLabel_eq l, S.opsLaw.labelOf_mkLabel] at this; cases this
  rw [origProg_getElem? S.padDir hl k] at hk
  by_cases h1 : k < hl.origCode.length
  · simp only [h1, ↓reduceIte] at hk
    exact Or.inl ⟨h1, by simpa [S.mkLabel_eq] using hk⟩
  · simp only [h1, ↓reduceIte] at hk
    by_cases h2 : k = hl.origCode.length
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hk
      exact absurd hk hno_pad
    · simp only [h2, ↓reduceIte] at hk
      split at hk
      · rename_i hlt
        by_cases hmod : (k - (hl.origCode.length + 1)) % 2 = 0
        · simp only [hmod, ↓reduceIte, Option.some.injEq] at hk
          rw [← S.mkLabel_eq l] at hk
          exact Or.inr ⟨by omega, hmod, hlt, S.opsLaw.mkLabel_inj hk⟩
        · simp only [hmod, ↓reduceIte, Option.some.injEq] at hk
          exact absurd hk hno_pad
      · cases hk

private theorem layout_labelAddr_eq (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {k : Nat} {l : Sym} (hk : (origProg S.padDir hl)[k]? = some (T.frame.label l))
    (_hprior : ∀ j < k, (origProg S.padDir hl)[j]? ≠ some (T.frame.label l)) :
    T.mach.labelAddr hl.base l = layoutAddrOf hl k := by
  rcases origProg_label_cases S hl hk with ⟨h1, hk'⟩ | ⟨hgt, _, hlt, heq⟩
  · simpa [layoutAddrOf, Nat.le_of_lt h1] using
      labelAddr_of_newCode hl S.mkLabel_eq (hl.hp1 k l hk').1
  · simp only [layoutAddrOf, show ¬(k ≤ hl.origCode.length) by omega, ↓reduceIte, hlt,
      ↓reduceDIte, heq]

private theorem layout_label_spec (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {k : Nat} {l : Sym} {s : T.mach.MData} {post : T.mach.State → Prop}
    (hk : (origProg S.padDir hl)[k]? = some (T.frame.label l))
    (hnext : (layoutMach T ops S.padDir).Run hl (k + 1) s post) :
    (layoutMach T ops S.padDir).Run hl k s post := by
  dsimp only [Machine.Run, layoutMach] at hnext ⊢
  suffices haddr : layoutAddrOf hl k = layoutAddrOf hl (k + 1) by rwa [haddr]
  rcases origProg_label_cases S hl hk with ⟨h1, hk'⟩ | ⟨hgt, hmod, hlt, _⟩
  · have hle1 : k + 1 ≤ hl.origCode.length := h1
    simp only [layoutAddrOf, Nat.le_of_lt h1, hle1, ↓reduceIte]
    exact addrOf_eq_of_sameAddr S hl (hl.hp1 k l hk').2
  · have hdiv1 : (k + 1 - (hl.origCode.length + 1)) / 2 =
        (k - (hl.origCode.length + 1)) / 2 := by omega
    simp only [layoutAddrOf, show ¬(k ≤ hl.origCode.length) by omega,
      show ¬(k + 1 ≤ hl.origCode.length) by omega, ↓reduceIte, hdiv1, hlt, ↓reduceDIte]

/-! ## 4. Lifting `FrameSpec`, `VecTarget`, `GprTarget`, `GprTargetExt` to `layoutTarget` -/

@[reducible] private def layoutFramePreds (S : LayoutHostSpec T ops) :
    FramePreds (layoutMach T ops S.padDir) where
  RetAddr := T.frameSpec.RetAddr
  raReg := T.frameSpec.raReg
  spEntry := T.frameSpec.spEntry
  spOk := T.frameSpec.spOk
  Saved := T.frameSpec.Saved
  CsFrame := T.frameSpec.CsFrame

private theorem not_reloc_contradiction (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {k : Nat} {ds : List T.Directive} (hc : ds.IsInfixAt (origProg S.padDir hl) k)
    (hex : ∃ d ∈ ds, ops.isRelocatable d = false ∧ ops.labelOf? d = none ∧ d ≠ S.padDir) : False :=
  let ⟨d, hd_mem, hnot_rel, hnl, hnp⟩ := hex
  let ⟨i, hi, heq⟩ := List.getElem_of_mem hd_mem
  let ⟨_, hget_c⟩ := origProg_getElem?_in_orig S hl
    (heq ▸ List.isInfixAt_iff_getElem?.mp hc i hi) hnl hnp
  Bool.false_ne_true (hnot_rel.symm.trans (hl.hrel d (List.mem_of_getElem? hget_c)))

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
        (fun l hl' => by rw [S.opsLaw.jmpOf_mkJmp] at hl'; cases hl'; exact hmem)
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
  callTable_spec {hl _ tblName _ _ _ _ _} hr hc _ _ _ :=
    False.elim (not_reloc_contradiction S hl hc (S.callTable_not_reloc hr tblName))
  preCallVzero_spec hvz :=
    let ⟨vClob, hft⟩ := T.frameSpec.spec.preCallVzero_spec hvz
    ⟨vClob, fun {_ _ _ _} =>
      S.lift_fallsTo (S.labelClean.preCallVzero _ hvz) (fun _ _ _ => hft)⟩
  epilogueVzero_spec hvz :=
    let ⟨vClob, hft⟩ := T.frameSpec.spec.epilogueVzero_spec hvz
    ⟨vClob, fun {_ _ _ _} =>
      S.lift_fallsTo (S.labelClean.epilogueVzero _ hvz) (fun _ _ _ => hft)⟩
  roAddr_spec {_ hl _ rd sym _ _} hfn hns hnsp hc _ :=
    False.elim (not_reloc_contradiction S hl hc (S.roAddr_not_reloc hfn rd sym hns hnsp))
  spOff_spec hfn h1 h2 :=
    S.lift_fallsTo (S.labelClean.spOff _ _ _ hfn)
      (fun _ _ _ => T.frameSpec.spec.spOff_spec hfn h1 h2)
  spFrame_aligned := T.frameSpec.spec.spFrame_aligned
  callIndReg_disj := T.frameSpec.spec.callIndReg_disj
  callInd_spec {_ hl _ _ _ _ _} hr hfn hc _ _ :=
    False.elim (not_reloc_contradiction S hl hc (S.callInd_not_reloc hr hfn))
  fnAddr_spec {_ hl _ rd sym _ _} hfn hns hnsp hc _ :=
    False.elim (not_reloc_contradiction S hl hc (S.fnAddr_not_reloc hfn rd sym hns hnsp))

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
  fcmpJcc_spec hfn hfj hc hlab h1 h2 h3 h4 hcont :=
    S.lift_branch_vec hfn _ (S.labelClean.fcmpJcc _ _ _ _ _ _ _ _ _ hfn hfj) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' =>
        T.vecSpec.fcmpJcc_spec hfn hfj hc' hlab' h1 h2 h3 h4 hcont')

private theorem layoutGprSpec (S : LayoutHostSpec T ops) :
    GprTarget (layoutMach T ops S.padDir) T.gpr T.frame.scratch where
  negCond_reads := T.gprSpec.negCond_reads
  negCond_eval := T.gprSpec.negCond_eval
  clearFlags_spec := S.lift_fallsTo S.labelClean.clearFlags (fun _ _ _ => T.gprSpec.clearFlags_spec)
  mov_spec := S.lift_fallsTo (S.labelClean.mov _ _) (fun _ _ _ => T.gprSpec.mov_spec)
  movi_spec := S.lift_fallsTo (S.labelClean.movi _ _) (fun _ _ _ => T.gprSpec.movi_spec)
  setcc_spec hr := S.lift_fallsTo (S.labelClean.setcc _ _) (fun _ _ _ => T.gprSpec.setcc_spec hr)
  jmp_spec hc hlab hcont := S.lift_branch true (S.labelClean.jmp _) hc hlab
    (fun s' hfr hm => ⟨fun _ => hcont s' hfr hm, fun h => nomatch h⟩)
    (fun _ _ _ _ hc' hlab' hcont' =>
      T.gprSpec.jmp_spec hc' hlab' (fun s' hfr hm => (hcont' s' hfr hm).1 rfl))
  jcc_spec hc hlab hcont :=
    S.lift_branch (T.mach.evalCond _ _) (S.labelClean.jcc _ _) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.jcc_spec hc' hlab' hcont')
  jnzGpr_spec hc hlab hr hg hcont :=
    S.lift_branch _ (S.labelClean.jnzGpr _ _) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.jnzGpr_spec hc' hlab' hr hg hcont')
  op_spec hop h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
    (fun _ _ _ => T.gprSpec.op_spec hop h1 h2 h3 h4)
  load_spec hld h1 h2 h3 := S.lift_fallsTo (S.labelClean.load _ _ _ _ _ hld)
    (fun _ _ _ => T.gprSpec.load_spec hld h1 h2 h3)
  store_spec hst h1 h2 h3 := S.lift_fallsTo (S.labelClean.store _ _ _ _ _ hst)
    (fun _ _ _ => T.gprSpec.store_spec hst h1 h2 h3)
  opZ_spec hfn hop h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.opZ _ _ _ _ _ _ _ _ hfn hop)
    (fun _ _ _ => T.gprSpec.opZ_spec hfn hop h1 h2 h3 h4)
  load_zero32 hz := fun hld h1 h2 h3 => S.lift_fallsTo (S.labelClean.load _ _ _ _ _ hld)
    (fun _ _ _ => T.gprSpec.load_zero32 hz hld h1 h2 h3)
  load_zext hz := fun hld h1 h2 h3 => S.lift_fallsTo (S.labelClean.load _ _ _ _ _ hld)
    (fun _ _ _ => T.gprSpec.load_zext hz hld h1 h2 h3)
  op_zero32 hz hop h1 h2 h3 h4 h5 := S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
    (fun _ _ _ => T.gprSpec.op_zero32 hz hop h1 h2 h3 h4 h5)
  testOp_spec ht h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.testOp _ _ _ _ _ _ _ ht)
    (fun _ _ _ => T.gprSpec.testOp_spec ht h1 h2 h3 h4)
  cmpMem_spec hcm h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.cmpMem _ _ _ _ _ _ _ hcm)
    (fun _ _ _ => T.gprSpec.cmpMem_spec hcm h1 h2 h3 h4)
  testMem_spec htm h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.testMem _ _ _ _ _ _ _ htm)
    (fun _ _ _ => T.gprSpec.testMem_spec htm h1 h2 h3 h4)
  loadSext_spec hls h1 h2 h3 := S.lift_fallsTo (S.labelClean.loadSext _ _ _ _ _ _ hls)
    (fun _ _ _ => T.gprSpec.loadSext_spec hls h1 h2 h3)
  cmpZeroJcc_spec hcz hc hlab hr hg hcont :=
    S.lift_branch _ (S.labelClean.cmpZeroJcc _ _ _ _ _ _ hcz) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.cmpZeroJcc_spec hcz hc' hlab' hr hg hcont')
  testJcc_spec htj hc hlab hr hg hcont :=
    S.lift_branch _ (S.labelClean.testJcc _ _ _ _ _ _ _ htj) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.testJcc_spec htj hc' hlab' hr hg hcont')
  aluMem_spec ham h1 h2 h3 h4 h5 := S.lift_fallsTo (S.labelClean.aluMem _ _ _ _ _ _ _ _ ham)
    (fun _ _ _ => T.gprSpec.aluMem_spec ham h1 h2 h3 h4 h5)
  aluMem_zero32 hz := fun ham h1 h2 h3 h4 h5 =>
    S.lift_fallsTo (S.labelClean.aluMem _ _ _ _ _ _ _ _ ham)
      (fun _ _ _ => T.gprSpec.aluMem_zero32 hz ham h1 h2 h3 h4 h5)
  jnzMem_spec hjm hc hlab h1 h2 h3 hcont :=
    S.lift_branch _ (S.labelClean.jnzMem _ _ _ _ _ hjm) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.jnzMem_spec hjm hc' hlab' h1 h2 h3 hcont')
  rmwMem_spec hrm h1 h2 h3 h4 h5 := S.lift_fallsTo (S.labelClean.rmwMem _ _ _ _ _ _ hrm)
    (fun _ _ _ => T.gprSpec.rmwMem_spec hrm h1 h2 h3 h4 h5)
  leaArith_spec hla h1 h2 h3 h4 h5 := S.lift_fallsTo (S.labelClean.leaArith _ _ _ _ _ _ _ _ hla)
    (fun _ _ _ => T.gprSpec.leaArith_spec hla h1 h2 h3 h4 h5)
  leaArith_zero32 hz := fun hla h1 h2 h3 h4 h5 =>
    S.lift_fallsTo (S.labelClean.leaArith _ _ _ _ _ _ _ _ hla)
      (fun _ _ _ => T.gprSpec.leaArith_zero32 hz hla h1 h2 h3 h4 h5)
  jnzGprInv_spec hfn hc hlab hr hg hcont :=
    S.lift_branch _ (S.labelClean.jnzGprInv _ _ _ _ hfn) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' => T.gprSpec.jnzGprInv_spec hfn hc' hlab' hr hg hcont')
  op_boolFlag_spec hbf hop h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
    (fun _ _ _ => T.gprSpec.op_boolFlag_spec hbf hop h1 h2 h3 h4)
  op_cmpFlags_spec hcf hop h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
    (fun _ _ _ => T.gprSpec.op_cmpFlags_spec hcf hop h1 h2 h3 h4)
  op_aluZero_spec haz hcl hop h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
    (fun _ _ _ => T.gprSpec.op_aluZero_spec haz hcl hop h1 h2 h3 h4)
  testOp_boolFlag_spec htf := fun hcl hco ht h1 h2 h3 h4 =>
    S.lift_fallsTo (S.labelClean.testOp _ _ _ _ _ _ _ ht)
      (fun _ _ _ => T.gprSpec.testOp_boolFlag_spec htf hcl hco ht h1 h2 h3 h4)
  testMem_boolFlag_spec htf := fun hcl hco htm h1 h2 h3 h4 =>
    S.lift_fallsTo (S.labelClean.testMem _ _ _ _ _ _ _ htm)
      (fun _ _ _ => T.gprSpec.testMem_boolFlag_spec htf hcl hco htm h1 h2 h3 h4)
  cmpMem_flags_spec hcf hcm h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.cmpMem _ _ _ _ _ _ _ hcm)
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
  moviDeadFlags?_spec hfn := S.lift_fallsTo (S.labelClean.moviDeadFlags _ _ _ hfn)
    (fun _ _ _ => T.gprSpec.moviDeadFlags?_spec hfn)
  shiftAlu_spec hsa h1 h2 h3 h4 h5 := S.lift_fallsTo (S.labelClean.shiftAlu _ _ _ _ _ _ _ _ _ hsa)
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
  op_zext hz hop h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
    (fun _ _ _ => T.gprSpec.op_zext hz hop h1 h2 h3 h4)
  testOp_zext hz := fun ht h1 h2 h3 h4 => S.lift_fallsTo (S.labelClean.testOp _ _ _ _ _ _ _ ht)
    (fun _ _ _ => T.gprSpec.testOp_zext hz ht h1 h2 h3 h4)
  cmpMem_zext hz := fun hcm h1 h2 h3 h4 => S.lift_fallsTo (S.labelClean.cmpMem _ _ _ _ _ _ _ hcm)
    (fun _ _ _ => T.gprSpec.cmpMem_zext hz hcm h1 h2 h3 h4)
  testMem_zext hz := fun htm h1 h2 h3 h4 => S.lift_fallsTo (S.labelClean.testMem _ _ _ _ _ _ _ htm)
    (fun _ _ _ => T.gprSpec.testMem_zext hz htm h1 h2 h3 h4)
  shiftCmp_zext hz := fun hsc h1 h2 h3 h4 h5 =>
    S.lift_fallsTo (S.labelClean.shiftCmp _ _ _ _ _ _ _ _ _ _ hsc)
      (fun _ _ _ => T.gprSpec.shiftCmp_zext hz hsc h1 h2 h3 h4 h5)
  mulHi_spec hfn hmh h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.mulHi _ _ _ _ _ _ _ _ hfn hmh)
    (fun _ _ _ => T.gprSpec.mulHi_spec hfn hmh h1 h2 h3 h4)
  storeScr_spec hfn hst h1 h2 h3 h4 :=
    S.lift_fallsTo (S.labelClean.storeScr _ _ _ _ _ _ _ _ hfn hst)
      (fun _ _ _ => T.gprSpec.storeScr_spec hfn hst h1 h2 h3 h4)
  storeZextIdxScr_spec hfn hst h1 h2 h3 h4 h5 h6 h7 h8 :=
    S.lift_fallsTo (S.labelClean.storeZextIdxScr _ _ _ _ _ _ _ _ _ _ _ hfn hst)
      (fun _ _ _ => T.gprSpec.storeZextIdxScr_spec hfn hst h1 h2 h3 h4 h5 h6 h7 h8)
  loadScr_spec hfn hld h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.loadScr _ _ _ _ _ _ _ _ hfn hld)
    (fun _ _ _ => T.gprSpec.loadScr_spec hfn hld h1 h2 h3 h4)
  loadZextIdxScr_spec hfn hld h1 h2 h3 h4 h5 h6 h7 :=
    S.lift_fallsTo (S.labelClean.loadZextIdxScr _ _ _ _ _ _ _ _ _ _ _ hfn hld)
      (fun _ _ _ => T.gprSpec.loadZextIdxScr_spec hfn hld h1 h2 h3 h4 h5 h6 h7)
  opScr_spec hfn hop h1 h2 h3 h4 h5 := S.lift_fallsTo (S.labelClean.opScr _ _ _ _ _ _ _ _ _ hfn hop)
    (fun _ _ _ => T.gprSpec.opScr_spec hfn hop h1 h2 h3 h4 h5)
  ccmp_spec hfn hcc h1 h2 h3 := S.lift_fallsTo (S.labelClean.ccmp _ _ _ _ _ _ _ _ _ _ hfn hcc)
    (fun _ _ _ => T.gprSpec.ccmp_spec hfn hcc h1 h2 h3)
  selectNeg_spec hfn hsn h1 h2 h3 h4 h5 :=
    S.lift_fallsTo (S.labelClean.selectNeg _ _ _ _ _ _ _ _ hfn hsn)
      (fun _ _ _ => T.gprSpec.selectNeg_spec hfn hsn h1 h2 h3 h4 h5)
  cmpZeroMemJcc_spec hfn hcz hc hlab h1 h2 hcont :=
    S.lift_branch _ (S.labelClean.cmpZeroMemJcc _ _ _ _ _ _ _ hfn hcz) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' =>
        T.gprSpec.cmpZeroMemJcc_spec hfn hcz hc' hlab' h1 h2 hcont')
  cmpZeroMemZextIdxJcc_spec hfn hcz hc hlab h1 h2 h3 h4 h5 hcont :=
    S.lift_branch _ (S.labelClean.cmpZeroMemZextIdxJcc _ _ _ _ _ _ _ _ _ _ hfn hcz) hc hlab hcont
      (fun _ _ _ _ hc' hlab' hcont' =>
        T.gprSpec.cmpZeroMemZextIdxJcc_spec hfn hcz hc' hlab' h1 h2 h3 h4 h5 hcont')
  opZ_zext hz hfn hop h1 h2 h3 h4 := S.lift_fallsTo (S.labelClean.opZ _ _ _ _ _ _ _ _ hfn hop)
    (fun _ _ _ => T.gprSpec.opZ_zext hz hfn hop h1 h2 h3 h4)
  bitfield_spec hfn hbf h1 h2 h3 := S.lift_fallsTo (S.labelClean.bitfield _ _ _ _ _ _ _ _ _ hfn hbf)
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
  op_sub_zext32 hw := fun h1 h2 h3 h4 hop h5 => S.lift_fallsTo (S.labelClean.op _ _ _ _ _ _ hop)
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

/-! ## 5. `LabelsUnique`, `Defined` Iff, `FnSpec` Equivalence, and Main Theorems -/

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
  have hu_orig :=
    (nodup_collectLabels_iff_unique S.opsLaw hl.origCode).mp (origCode_labels_nodup hl)
  have hnd_base : (collectLabels ops (T.mach.prog hl.base)).Nodup :=
    (nodup_collectLabels_iff_unique S.opsLaw (T.mach.prog hl.base)).mpr fun i j l hi hj =>
      hl.hu i j l (by simpa [S.mkLabel_eq] using hi) (by simpa [S.mkLabel_eq] using hj)
  have hnd_ext : (extLabels hl).Nodup := nodup_filter_aux _ hnd_base
  intro i j l hi hj
  have hdisj : ∀ {a b : Nat}, hl.origCode[a]? = some (ops.mkLabel l) →
      ∀ (hlt : (b - (hl.origCode.length + 1)) / 2 < (extLabels hl).length),
      (extLabels hl)[(b - (hl.origCode.length + 1)) / 2] = l → False := fun ho hlt he => by
    have hmem_e : l ∈ extLabels hl := he ▸ List.getElem_mem hlt
    simp only [extLabels, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hmem_e
    exact hmem_e.2 ((collectLabels_mem_iff S.opsLaw hl.origCode l).mpr (List.mem_of_getElem? ho))
  rcases origProg_label_cases S hl hi with ⟨_, hi_o⟩ | ⟨hi1, him, hilt, hi_e⟩ <;>
  rcases origProg_label_cases S hl hj with ⟨_, hj_o⟩ | ⟨hj1, hjm, hjlt, hj_e⟩
  · exact hu_orig i j l hi_o hj_o
  · exact False.elim (hdisj hi_o hjlt hj_e)
  · exact False.elim (hdisj hj_o hilt hi_e)
  · have := nodup_getElem_inj hnd_ext hilt hjlt (hi_e.trans hj_e.symm); omega

private theorem layout_defined_iff (S : LayoutHostSpec T ops) (hl : LayoutHost T ops) (l : Sym) :
    (layoutTarget S).Defined hl l ↔ T.Defined hl.base l := by
  constructor
  · rintro ⟨k, hk⟩
    rcases origProg_label_cases S hl hk with ⟨_, hk'⟩ | ⟨_, _, hlt, heq⟩
    · exact ⟨hl.k0 + hl.mapIdx k, S.mkLabel_eq l ▸ base_getElem?_of_newCode hl (hl.hp1 k l hk').1⟩
    · have hmem_e : l ∈ extLabels hl := heq ▸ List.getElem_mem hlt
      have hm := (collectLabels_mem_iff S.opsLaw _ l).mp
        (by simp only [extLabels, List.mem_filter] at hmem_e; exact hmem_e.1)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
      exact ⟨idx, by rw [List.getElem?_eq_getElem hidx, hget, S.mkLabel_eq]⟩
  · rintro ⟨kb, hkb⟩
    by_cases hmem_o : l ∈ collectLabels ops hl.origCode
    · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem
        ((collectLabels_mem_iff S.opsLaw hl.origCode l).mp hmem_o)
      refine ⟨i, ?_⟩
      change (origProg S.padDir hl)[i]? = some (T.frame.label l)
      rw [origProg_getElem? S.padDir hl i]
      simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, hget, S.mkLabel_eq]
    · have hmem_b : l ∈ collectLabels ops (T.mach.prog hl.base) :=
        (collectLabels_mem_iff S.opsLaw _ l).mpr (S.mkLabel_eq l ▸ List.mem_of_getElem? hkb)
      have hmem_e : l ∈ extLabels hl := by
        simp only [extLabels, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not]; exact ⟨hmem_b, hmem_o⟩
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

private theorem layout_fnSpecGen_any_iff (S : LayoutHostSpec T ops) (hl : LayoutHost T ops)
    {ro? : Option RoState} {addr : T.mach.Addr} {as bs : List Ty} {spec : Spec as bs}
    {n nX : Nat} :
    (layoutTarget S).FnSpecGen hl ro? addr spec n nX ↔
      T.FnSpecGen hl.base ro? addr spec n nX := by
  cases ro? <;> (
    constructor <;> intro h args m Q X hsp s ra R hargs hra hspE hmem
    · exact eventually_mono (h args m Q X hsp s ra R hargs hra hspE hmem) fun st hst => by
        rcases hst with hret | ⟨sym', cs', xs', m', hX, hdef, hrest⟩
        · exact Or.inl hret
        · exact Or.inr ⟨sym', cs', xs', m', hX, (layout_defined_iff S hl sym').mp hdef, hrest⟩
    · exact eventually_mono (h args m Q X hsp s ra R hargs hra hspE hmem) fun st hst => by
        rcases hst with hret | ⟨sym', cs', xs', m', hX, hdef, hrest⟩
        · exact Or.inl hret
        · exact Or.inr ⟨sym', cs', xs', m', hX, (layout_defined_iff S hl sym').mpr hdef, hrest⟩)

private theorem with_layoutHost (S : LayoutHostSpec T ops) (host : T.mach.Host)
    {origCode : List T.Directive} {k₀ : Nat}
    (hc : (layoutDirs ops origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) {P : Prop}
    (hid : origCode.IsInfixAt (T.mach.prog host) k₀ → P)
    (hact : ∀ (hl : LayoutHost T ops), hl.base = host →
      origCode.IsInfixAt ((layoutTarget S).mach.prog hl) 0 →
      (layoutTarget S).LabelsUnique hl → P) : P := by
  by_cases heq0 : layoutDirs ops origCode = origCode
  · rw [heq0] at hc; exact hid hc
  · obtain ⟨him⟩ := layoutDirs_indexMap S.opsLaw origCode
    rcases him with heq | ⟨mapIdx, hmapLe, hmapEnd, hp1, hp2, hp3, hp4, hrel, hlen⟩
    · exact absurd heq heq0
    · let hl : LayoutHost T ops :=
        { base := host, origCode := origCode, k0 := k₀, hInfix := hc, hu := hu,
          hactive := heq0, mapIdx := mapIdx, hmapLe := hmapLe, hmapEnd := hmapEnd,
          hp1 := hp1, hp2 := hp2, hp3 := hp3, hp4 := hp4, hrel := hrel, hlen := hlen }
      have hc_orig : origCode.IsInfixAt ((layoutTarget S).mach.prog hl) 0 :=
        ⟨[S.padDir] ++ (extLabels hl).flatMap (fun l => [ops.mkLabel l, S.padDir]), by
          show origCode ++ ([S.padDir] ++ (extLabels hl).flatMap _) =
            List.drop 0 (origProg S.padDir hl)
          rw [List.drop_zero, origProg, List.append_assoc]⟩
      exact hact hl rfl hc_orig (layout_labelsUnique S hl)

/-- **Master generic layout soundness theorem:** lifts `Rega.lowerFn_gen_correct` across
`layoutDirs ops origCode`. -/
public theorem layoutDirs_lowerFn_gen_correct (S : LayoutHostSpec T ops)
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
    (htables : T.TablesOk host tables) (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcs : E.hasCallInd = true → T.CodeSpecOk host ro Ψ indBound nX ∧
      Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + indBound ≤ n) :
    T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
      (Func.specRoInd ro Γ Ψ f.body) n nX :=
  with_layoutHost S host hc hu
    (fun hc0 => Rega.lowerFn_gen_correct T host hints E tables ro f Γ Ψ n nX indBound bound
      hwf hl_fn hc0 hu hfr hn hcal hex htables hro hca hcs)
    fun hl hbase hc_orig hlu => by
      subst hbase
      exact (layout_fnSpecGen_any_iff S hl).mp <|
        Rega.lowerFn_gen_correct (layoutTarget S) hl hints E tables ro f Γ Ψ n nX indBound bound
          hwf hl_fn hc_orig hlu hfr hn
          (fun g as bs hm => ⟨(layout_fnSpecGen_any_iff S hl).mpr (hcal g as bs hm).1,
            (hcal g as bs hm).2⟩)
          (fun g hm => ⟨(layout_defined_iff S hl g).mpr (hex g hm).1, (hex g hm).2⟩)
          htables hro hca
          (fun hci => ⟨fun p as bs => (layout_fnSpecGen_any_iff S hl).mpr ((hcs hci).1 p as bs),
            (hcs hci).2⟩)

/-- **Main generic soundness theorem (with call tables & SLRO `.rodata`).** -/
public theorem layoutDirs_lowerFn_tables_ro_correct (S : LayoutHostSpec T ops)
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
    T.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX :=
  with_layoutHost S host hc hu
    (fun hc0 => Rega.lowerFn_tables_ro_correct T host hints E tables ro f Γ n nX bound
      hwf hl_fn hc0 hu hfr hn hcal hex htables hro)
    fun hl hbase hc_orig hlu => by
      subst hbase
      exact (layout_fnSpecGen_any_iff S hl).mp <|
        Rega.lowerFn_tables_ro_correct (layoutTarget S) hl hints E tables ro f Γ n nX bound
          hwf hl_fn hc_orig hlu hfr hn
          (fun g as bs hm => ⟨(layout_fnSpecGen_any_iff S hl).mpr (hcal g as bs hm).1,
            (hcal g as bs hm).2⟩)
          (fun g hm => ⟨(layout_defined_iff S hl g).mpr (hex g hm).1, (hex g hm).2⟩) htables hro

/-- **Main generic soundness theorem (with call tables).** -/
public theorem layoutDirs_lowerFn_tables_correct (S : LayoutHostSpec T ops)
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext) (tables : List CallTable) (f : Fn)
    (Γ : Env) (n nX : Nat) (bound : Sym → Nat) {origCode : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl_fn : Rega.lowerFn T.toIsa hints E f tables = .ok origCode)
    (hc : (layoutDirs ops origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) (hfr : Rega.effFrame T.toIsa hints E tables ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) :
    T.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  with_layoutHost S host hc hu
    (fun hc0 => Rega.lowerFn_tables_correct T host hints E tables f Γ n nX bound
      hwf hl_fn hc0 hu hfr hn hcal hex htables)
    fun hl hbase hc_orig hlu => by
      subst hbase
      exact (layout_fnSpecGen_any_iff S hl).mp <|
        Rega.lowerFn_tables_correct (layoutTarget S) hl hints E tables f Γ n nX bound
          hwf hl_fn hc_orig hlu hfr hn
          (fun g as bs hm => ⟨(layout_fnSpecGen_any_iff S hl).mpr (hcal g as bs hm).1,
            (hcal g as bs hm).2⟩)
          (fun g hm => ⟨(layout_defined_iff S hl g).mpr (hex g hm).1, (hex g hm).2⟩) htables

/-- **Main generic soundness theorem.** -/
public theorem layoutDirs_lowerFn_correct (S : LayoutHostSpec T ops)
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext) (f : Fn) (Γ : Env) (n nX : Nat)
    (bound : Sym → Nat) {origCode : List T.Directive} {k₀ : Nat}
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

/-! ## 6. Shared ISA-Free Dual-Start (`0x10000000` / `0x90000000`) `CodeHost` Simulation Engine -/

section CodeHostSim
universe u
variable {Instr Const Data C : Type} {Effects : Type u}

/-- Non-executable 1-byte trap directive separating `origCode` from external labels in `origProg`
and terminating synthetic `CodeHost` snippets. -/
@[expose] public def trapPadDir : Kraken.Directive Instr Const :=
  .byteArray (ByteArray.mk #[0])

private theorem trapPadDir_size (L : Kraken.LayoutSpec Instr Const) (i : Nat) :
    L.size trapPadDir i = 1 := rfl

@[expose] public def branchProg (c : List (Kraken.Directive Instr Const)) (l? : Option Sym) :
    Kraken.Program Instr Const :=
  c ++ match l? with
    | none => [trapPadDir]
    | some l => [trapPadDir, .label l, trapPadDir]

@[instance_reducible] private def branchLayout (start : Int64) :
    Kraken.LayoutSpec Instr Const where
  start := start
  instrSize _ := 1
  instrSize_pos _ := Nat.zero_lt_one

private theorem dir_size_one_of_reloc_or_pad {ops : LayoutOps (Kraken.Directive Instr Const) C}
    (hrefuseData : ∀ d : Kraken.Directive Instr Const,
      ops.isRelocatable d = true → (∀ bs, d ≠ .byteArray bs) ∧ (∀ n e, d ≠ .word n e))
    (L : Kraken.LayoutSpec Instr Const) (hsz : ∀ i, L.instrSize i = 1)
    {d : Kraken.Directive Instr Const} (hnl : ∀ l, d ≠ .label l)
    (hrel : ops.isRelocatable d = true ∨ d = trapPadDir) (i : Nat) :
    L.size d i = 1 := by
  rcases hrel with hr | rfl
  · cases d with
    | instr _ => exact hsz i
    | label l => exact absurd rfl (hnl l)
    | byteArray bs => exact absurd rfl ((hrefuseData _ hr).1 bs)
    | word n e => exact absurd rfl ((hrefuseData _ hr).2 n e)
  · rfl

private theorem sizeBefore_branchProg (c : List (Kraken.Directive Instr Const)) (l? : Option Sym)
    (start : Int64) (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1) :
    let exe := (branchLayout start).apply (branchProg c l?)
    (∀ i ≤ c.length + 1, exe.sizeBefore i = i) ∧
    (∀ i, exe.sizeBefore i ≤ c.length + 2) := by
  have hall1 : ∀ i (hi : i < c.length),
      (branchLayout start).size c[i] i = 1 := fun i hi => by
    have h0 := hsz1 c[i] (List.getElem_mem hi)
    cases hc : c[i] with
    | instr _ => rfl
    | label _ => rw [hc] at h0; simp [Kraken.LayoutSpec.size] at h0
    | byteArray bs => rw [hc] at h0; simpa [Kraken.LayoutSpec.size] using h0
    | word n _ => rw [hc] at h0; simpa [Kraken.LayoutSpec.size] using h0
  have hsb_le : ∀ i ≤ c.length + 1,
      ((branchLayout start).apply (branchProg c l?)).sizeBefore i = i := by
    intro i hi
    induction i with
    | zero => simp [Kraken.Executable.sizeBefore]
    | succ i' ih =>
      have hget : (branchProg c l?)[i']? =
          some (if h : i' < c.length then c[i'] else trapPadDir) := by
        unfold branchProg
        by_cases hlt : i' < c.length
        · simp only [hlt, ↓reduceDIte]
          rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
        · have heq : i' = c.length := by omega
          subst heq
          simp only [hlt, ↓reduceDIte, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          cases l? <;> rfl
      have hsz_i' : (branchLayout start).size
          (if h : i' < c.length then c[i'] else trapPadDir) i' = 1 := by
        split
        · exact hall1 i' ‹_›
        · rfl
      have hex_get : ((branchLayout start).apply (branchProg c l?)).program[i']? =
          some { directive := (if h : i' < c.length then c[i'] else trapPadDir), size := 1 } := by
        rw [Kraken.LayoutSpec.apply_getElem?, hget]; simp [hsz_i']
      rw [Kraken.Executable.sizeBefore_succ _ hex_get, ih (by omega)]
  refine ⟨hsb_le, fun i => ?_⟩
  have hle_tot :=
    Kraken.Executable.sizeBefore_le_total ((branchLayout start).apply (branchProg c l?)) i
  cases l? with
  | none =>
    have hlen : ((branchLayout start).apply (branchProg c none)).program.length = c.length + 1 := by
      simp [Kraken.LayoutSpec.apply_eq, branchProg]
    rw [hlen, hsb_le _ (Nat.le_refl _)] at hle_tot
    omega
  | some l =>
      have hex_at (j : Nat) (d : Kraken.Directive Instr Const)
          (hg : (branchProg c (some l))[j]? = some d) :
          ((branchLayout start).apply (branchProg c (some l))).program[j]? =
            some { directive := d, size := (branchLayout start).size d j } := by
        rw [Kraken.LayoutSpec.apply_getElem?, hg]; rfl
      have hsb2 : ((branchLayout start).apply (branchProg c (some l))).sizeBefore (c.length + 2) =
          c.length + 1 := by
        rw [Kraken.Executable.sizeBefore_succ _ (hex_at _ (.label l) (by simp [branchProg])),
          hsb_le _ (Nat.le_refl _)]; rfl
      have hsb3 : ((branchLayout start).apply (branchProg c (some l))).sizeBefore (c.length + 3) =
          c.length + 2 := by
        rw [Kraken.Executable.sizeBefore_succ _ (hex_at _ trapPadDir (by simp [branchProg])),
          hsb2]; rfl
      have hlen : ((branchLayout start).apply (branchProg c (some l))).program.length =
          c.length + 3 := by simp [Kraken.LayoutSpec.apply_eq, branchProg]
      rwa [hlen, hsb3] at hle_tot

public theorem int64_ofNat_toNat {m : Nat} (hm : m < 2 ^ 64) :
    (Int64.ofNat m).toBitVec.toNat = m := by
  change (BitVec.ofNat 64 m).toNat = m
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

private theorem int64_add_ofNat_inj {start : Int64} {a b : Nat}
    (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (heq : start + Int64.ofNat a = start + Int64.ofNat b) : a = b := by
  have h1 : start.toBitVec + (Int64.ofNat a).toBitVec =
      start.toBitVec + (Int64.ofNat b).toBitVec := by
    have := congrArg Int64.toBitVec heq
    simpa [Int64.toBitVec_add] using this
  have h2 : (Int64.ofNat a).toBitVec = (Int64.ofNat b).toBitVec := by
    have := congrArg (fun x => x - start.toBitVec) h1
    simpa [BitVec.add_comm start.toBitVec, BitVec.add_sub_cancel] using this
  have h3 := congrArg BitVec.toNat h2
  rw [int64_ofNat_toNat (by omega), int64_ofNat_toNat (by omega)] at h3
  exact h3

public theorem dual_start_addr_ne {i : Nat} (hi : i < 2 ^ 30 + 2) :
    ((0x10000000 : Int64) + Int64.ofNat (i + 1)).toBitVec ≠
    ((0x90000000 : Int64) + Int64.ofNat (i + 1)).toBitVec := fun heq => by
  have hmi : (Int64.ofNat (i + 1)).toBitVec.toNat = i + 1 := int64_ofNat_toNat (by omega)
  have hbv (s : Int64) (hs : s.toBitVec.toNat < 2 ^ 32) :
      (s + Int64.ofNat (i + 1)).toBitVec.toNat = s.toBitVec.toNat + (i + 1) := by
    rw [Int64.toBitVec_add, BitVec.toNat_add, hmi, Nat.mod_eq_of_lt (by omega)]
  have hnat := congrArg BitVec.toNat heq
  rw [hbv 0x10000000 (by decide), hbv 0x90000000 (by decide)] at hnat
  change 0x10000000 + (i + 1) = 0x90000000 + (i + 1) at hnat; omega

@[instance_reducible] private def mkBranchHost (c : List (Kraken.Directive Instr Const))
    (l? : Option Sym) (start : Int64) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1) : CodeHost Instr Const where
  prog := branchProg c l?
  layout := (branchLayout start).toLayout _
  addr_determines_offset j k heq := by
    have hbd := (sizeBefore_branchProg c l? start hsz1).2
    dsimp only [Kraken.LayoutSpec.apply] at hbd
    exact int64_add_ofNat_inj (by have := hbd j; omega) (by have := hbd k; omega) heq

private theorem branchHost_addrOf_le (c : List (Kraken.Directive Instr Const)) (l? : Option Sym)
    (start : Int64) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {i : Nat} (hi : i ≤ c.length + 1) :
    (mkBranchHost c l? start hlen hsz1).addrOf i = start + Int64.ofNat i := by
  show start + Int64.ofNat (((branchLayout start).apply (branchProg c l?)).sizeBefore i) =
    start + Int64.ofNat i
  rw [(sizeBefore_branchProg c l? start hsz1).1 i hi]

@[expose, reducible] public def codeHostLabelAddr (h : CodeHost Instr Const) (s : Sym) : Int64 :=
  @Kraken.Labels.label! (Kraken.Executable.labels h.exe) s

private theorem branchHost_labelAddr_none (c : List (Kraken.Directive Instr Const)) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    (hnl : ∀ s : Sym, Kraken.Directive.label s ∉ c) (s : Sym) :
    codeHostLabelAddr (mkBranchHost c none start hlen hsz1) s = Kraken.unresolvedLabel s := by
  let h := mkBranchHost c none start hlen hsz1
  have hnone : h.labels s = none :=
    h.label?_eq_none fun i hi => by
      have hmem : Kraken.Directive.label s ∈ branchProg c none := List.mem_of_getElem? hi
      simp only [branchProg, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hc | hpad
      · exact hnl s hc
      · cases hpad
  show @Kraken.Labels.label! (Kraken.Executable.labels h.exe) s = Kraken.unresolvedLabel s
  unfold Kraken.Labels.label!
  change (match h.labels s with | some a => a | none => Kraken.unresolvedLabel s) = _
  rw [hnone]

private theorem branchHost_labelAddr_some (c : List (Kraken.Directive Instr Const)) (l : Sym)
    (start : Int64) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    (hnl : ∀ s : Sym, Kraken.Directive.label s ∉ c) (s : Sym) :
    codeHostLabelAddr (mkBranchHost c (some l) start hlen hsz1) s =
      if s = l then start + Int64.ofNat (c.length + 1) else Kraken.unresolvedLabel s := by
  let h := mkBranchHost c (some l) start hlen hsz1
  by_cases hsl : s = l
  · subst hsl
    simp only [↓reduceIte]
    rw [← branchHost_addrOf_le c (some s) start hlen hsz1 (Nat.le_refl _)]
    have hget : h.prog[c.length + 1]? = some (.label s) := by
      show (branchProg c (some s))[c.length + 1]? = some (.label s); simp [branchProg]
    have hsome : h.labels s = some (h.addrOf (c.length + 1)) :=
      h.label?_eq_some_of_addrOf hget fun j hj hjl => by
        change (branchProg c (some s))[j]? = some (.label s) at hjl
        unfold branchProg at hjl
        by_cases hjc : j < c.length
        · rw [List.getElem?_append_left hjc] at hjl
          exact hnl s (List.mem_of_getElem? hjl)
        · have hjEq : j = c.length := by omega
          subst hjEq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hjl
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hjl
          cases hjl
    unfold codeHostLabelAddr Kraken.Labels.label!
    change (match h.labels s with | some a => a | none => Kraken.unresolvedLabel s) = _
    rw [hsome]
  · simp only [hsl, ↓reduceIte]
    have hnone : h.labels s = none :=
      h.label?_eq_none fun i hi => by
        have hmem : Kraken.Directive.label s ∈ branchProg c (some l) := List.mem_of_getElem? hi
        simp only [branchProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hc | hpad | hlbl | hpad
        · exact hnl s hc
        · cases hpad
        · exact hsl (Kraken.Directive.label.inj hlbl)
        · cases hpad
    unfold codeHostLabelAddr Kraken.Labels.label!
    change (match h.labels s with | some a => a | none => Kraken.unresolvedLabel s) = _
    rw [hnone]

private theorem dropWhile_eq_nil_of_all {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true) : xs.dropWhile p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.dropWhile_cons, h x List.mem_cons_self, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem branchHost_directivesAtAddress_nil (c : List (Kraken.Directive Instr Const))
    (l? : Option Sym) (start : Int64) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {a : Int64} (hout : ∀ m ≤ c.length + 2, a ≠ start + Int64.ofNat m) :
    (mkBranchHost c l? start hlen hsz1).exe.directivesAtAddress a = [] := by
  let h := mkBranchHost c l? start hlen hsz1
  have hnone : ∀ x ∈ h.exe.withAddresses, x.addr ≠ a := by
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have haddr : (h.exe.withAddresses[idx]).addr = h.exe.addrOf idx := by
      have hg := Kraken.Executable.getElem?_withAddresses_eq h.exe idx
      rw [List.getElem?_eq_getElem hidx] at hg
      cases hpe : h.exe.program[idx]? with
      | none => rw [hpe] at hg; simp at hg
      | some sd =>
        rw [hpe] at hg; simp only [Option.map_some, Option.some.injEq] at hg
        exact congrArg (fun y => y.addr) hg
    rw [haddr]
    exact (hout _ ((sizeBefore_branchProg c l? start hsz1).2 idx)).symm
  unfold Kraken.Executable.directivesAtAddress
  have hdw : h.exe.withAddresses.dropWhile (fun x => !decide (x.addr = a)) = [] :=
    dropWhile_eq_nil_of_all _ _ fun x hx => by simp [hnone x hx]
  simp only [ne_eq]
  rw [show (fun x : Kraken.Addressable (Kraken.Directive Instr Const) => decide (¬x.addr = a)) =
      (fun x : Kraken.Addressable (Kraken.Directive Instr Const) => !decide (x.addr = a))
      from by funext x; simp]
  rw [hdw]; rfl

private theorem int64_disjoint_ranges {a : Int64} {n : Nat} (hn : n < 2 ^ 30 + 4) :
    (∀ m ≤ n, a ≠ (0x10000000 : Int64) + Int64.ofNat m) ∨
    (∀ m ≤ n, a ≠ (0x90000000 : Int64) + Int64.ofNat m) := by
  by_cases h1 : ∃ m ≤ n, a = (0x10000000 : Int64) + Int64.ofNat m
  · right
    obtain ⟨m1, hm1, rfl⟩ := h1
    intro m2 hm2 heq
    have hbv := congrArg Int64.toBitVec heq
    simp only [Int64.toBitVec_add] at hbv
    have hnat := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_add] at hnat
    have h10 : (0x10000000 : Int64).toBitVec.toNat = 0x10000000 := rfl
    have h90 : (0x90000000 : Int64).toBitVec.toNat = 0x90000000 := rfl
    rw [h10, h90, int64_ofNat_toNat (by omega), int64_ofNat_toNat (by omega)] at hnat
    omega
  · left; intro m hm heq; exact h1 ⟨m, hm, heq⟩

/-- Every successful `Rega.lowerFn` output contains the entry label `I.frame.label f.name`. -/
public theorem lowerFn_entry_label_mem {I : Isa} {hints : I.Hints} {E : Rega.Ext}
    {tables : List CallTable} {f : Fn} {origCode : List I.Directive}
    (hl : Rega.lowerFn I hints E f tables = .ok origCode) :
    I.frame.label f.name ∈ origCode := by
  dsimp only [Rega.lowerFn] at hl
  split at hl
  · cases hl
  · cases h1 : I.assignArgs f.as <;> cases h2 : I.assignRets f.rs <;>
      rw [h1, h2] at hl <;> dsimp only at hl
    all_goals try cases hl
    cases h3 : Rega.bindAbiParams _ _ _ _ <;> rw [h3] at hl <;> dsimp only at hl
    · cases hl
    · split at hl
      · obtain rfl := Except.ok.inj hl; exact List.mem_cons_self
      · cases hl

public structure SimBaseOps (ops : LayoutOps (Kraken.Directive Instr Const) C)
    (sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects)
    (isStraight : Instr → Bool) (evalBrCond : Data → C → Bool)
    (BaseIdxRun : Nat → Data → Prop) (BaseLblRun : Sym → Data → Prop)
    (origCode : List (Kraken.Directive Instr Const)) (mapIdx : Nat → Nat) : Prop where
  hp2 : ∀ i d, origCode[i]? = some d → ops.labelOf? d = none →
    (∀ l, ops.jmpOf? d = some l → ops.mkLabel l ∉ origCode) →
    (∀ c l, ops.condOf? d = some (c, l) → ops.mkLabel l ∉ origCode) →
    (layoutDirs ops origCode)[mapIdx i]? = some d ∧
    (ops.isNoFall d = true ∨
      ReachesByLabelsOrJmp ops (layoutDirs ops origCode) (mapIdx i + 1) (mapIdx (i + 1))) ∧
    (ops.isCall d = true →
      SameAddrByLabels ops (layoutDirs ops origCode) (mapIdx i + 1) (mapIdx (i + 1)))
  hp3 : ∀ i l, origCode[i]? = some (ops.mkJmp l) → ops.mkLabel l ∈ origCode →
    (∃ jl, (layoutDirs ops origCode)[jl]? = some (ops.mkLabel l) ∧
      SameAddrByLabels ops (layoutDirs ops origCode) (mapIdx i) jl) ∨
    (layoutDirs ops origCode)[mapIdx i]? = some (ops.mkJmp l)
  hp4 : ∀ i c l1, origCode[i]? = some (ops.mkCond c l1) → ops.mkLabel l1 ∈ origCode →
    ((layoutDirs ops origCode)[mapIdx i]? = some (ops.mkCond c l1) ∧
      ReachesByLabelsOrJmp ops (layoutDirs ops origCode) (mapIdx i + 1) (mapIdx (i + 1))) ∨
    (∃ l2 jl2, (layoutDirs ops origCode)[mapIdx i]? = some (ops.mkCond (ops.negCond c) l2) ∧
      (layoutDirs ops origCode)[jl2]? = some (ops.mkLabel l2) ∧
      SameAddrByLabels ops (layoutDirs ops origCode) jl2 (mapIdx (i + 1)) ∧
      ((∃ jl1, (layoutDirs ops origCode)[jl1]? = some (ops.mkLabel l1) ∧
          SameAddrByLabels ops (layoutDirs ops origCode) (mapIdx i + 1) jl1) ∨
       (layoutDirs ops origCode)[mapIdx i + 1]? = some (ops.mkJmp l1)))
  reaches : ∀ {j1 j2}, ReachesByLabelsOrJmp ops (layoutDirs ops origCode) j1 j2 →
    ∀ {s}, BaseIdxRun j2 s → BaseIdxRun j1 s
  jmpBase : ∀ {j l}, (layoutDirs ops origCode)[j]? = some (ops.mkJmp l) →
    ∀ {s}, BaseLblRun l s → BaseIdxRun j s
  condBase : ∀ {j cc l}, (layoutDirs ops origCode)[j]? = some (ops.mkCond cc l) →
    ∀ {s}, (evalBrCond s cc = true → BaseLblRun l s) →
      (evalBrCond s cc = false → BaseIdxRun (j + 1) s) → BaseIdxRun j s
  lblIff : ∀ {jl l}, (layoutDirs ops origCode)[jl]? = some (ops.mkLabel l) →
    ∀ {s}, BaseLblRun l s ↔ BaseIdxRun jl s
  straightBase : ∀ {j ins}, (layoutDirs ops origCode)[j]? = some (.instr ins) →
    isStraight ins = true → ∀ {h1 h2 : CodeHost Instr Const} {i s} {mid1 mid2},
      sem.all mid1 (sem.dirInterp h1.exe (.instr ins) s ⟨h1.addrOf i, h1.addrOf (i + 1)⟩
        (fun s' => sem.done ⟨s', h1.addrOf (i + 1)⟩) (fun a s' => sem.done ⟨s', a⟩)) →
      sem.all mid2 (sem.dirInterp h2.exe (.instr ins) s ⟨h2.addrOf i, h2.addrOf (i + 1)⟩
        (fun s' => sem.done ⟨s', h2.addrOf (i + 1)⟩) (fun a s' => sem.done ⟨s', a⟩)) →
      (∀ s', mid1 ⟨s', h1.addrOf (i + 1)⟩ → mid2 ⟨s', h2.addrOf (i + 1)⟩ → BaseIdxRun (j + 1) s') →
      BaseIdxRun j s

public structure CodeHostSimEnv (ops : LayoutOps (Kraken.Directive Instr Const) C)
    (sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects)
    (isStraight : Instr → Bool) (evalBrCond : Data → C → Bool) (CalInv : Data → Data → Prop) :
    Prop where
  reloc_is_instr : ∀ d,
    ops.isRelocatable d = true → (∀ bs, d ≠ .byteArray bs) ∧ ∀ n e, d ≠ .word n e
  mkState_eq : ∀ s a, sem.mkState s a = ⟨s, a⟩
  pad_interp_false : ∀ (e : Kraken.Executable Instr Const) s r next jmp P,
    sem.all P (sem.dirInterp e trapPadDir s r next jmp) → False
  step1_nil_directives : ∀ (e : Kraken.Executable Instr Const) {a},
    e.directivesAtAddress a = [] → ∀ {s P}, sem.step1 e ⟨s, a⟩ P → P ⟨s, a⟩
  evalBrCond_neg : ∀ s cc, evalBrCond s (ops.negCond cc) = !evalBrCond s cc
  step_dispatch : ∀ {BaseIdxRun BaseLblRun origCode mapIdx},
    SimBaseOps ops sem isStraight evalBrCond BaseIdxRun BaseLblRun origCode mapIdx →
    ∀ {ki i}, i < 2 ^ 30 + 2 → ∀ {ins}, origCode[ki]? = some (.instr ins) →
    ops.isRelocatable (.instr ins) = true → ∀ {h1 h2 : CodeHost Instr Const},
    h1.addrOf (i + 1) = (0x10000000 : Int64) + Int64.ofNat (i + 1) →
    h2.addrOf (i + 1) = (0x90000000 : Int64) + Int64.ofNat (i + 1) → ∀ {s mid1 mid2},
    sem.all mid1 (sem.dirInterp h1.exe (.instr ins) s ⟨h1.addrOf i, h1.addrOf (i + 1)⟩
      (fun s' => sem.done ⟨s', h1.addrOf (i + 1)⟩) (fun a s' => sem.done ⟨s', a⟩)) →
    sem.all mid2 (sem.dirInterp h2.exe (.instr ins) s ⟨h2.addrOf i, h2.addrOf (i + 1)⟩
      (fun s' => sem.done ⟨s', h2.addrOf (i + 1)⟩) (fun a s' => sem.done ⟨s', a⟩)) →
    (∀ s', mid1 ⟨s', h1.addrOf (i + 1)⟩ → mid2 ⟨s', h2.addrOf (i + 1)⟩ →
      BaseIdxRun (mapIdx (ki + 1)) s') →
    (∀ tgtSym, mid1 ⟨s, codeHostLabelAddr h1 tgtSym⟩ → mid2 ⟨s, codeHostLabelAddr h2 tgtSym⟩ →
      BaseLblRun tgtSym s) →
    (∀ s' ra, mid1 ⟨s', ra⟩ → mid2 ⟨s', ra⟩ → False) →
    (∀ (calSym : Sym) (mkCal : Int64 → Data),
      ¬CalInv (mkCal ((0x10000000 : Int64) + Int64.ofNat (i + 1)))
        (mkCal ((0x90000000 : Int64) + Int64.ofNat (i + 1))) →
      mid1 ⟨mkCal (h1.addrOf (i + 1)), codeHostLabelAddr h1 calSym⟩ →
      mid2 ⟨mkCal (h2.addrOf (i + 1)), codeHostLabelAddr h2 calSym⟩ → False) →
    BaseIdxRun (mapIdx ki) s

private theorem branchHost_step1_pad_false {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool} {CalInv : Data → Data → Prop}
    (E : CodeHostSimEnv ops sem isStraight evalBrCond CalInv)
    (c : List (Kraken.Directive Instr Const)) (l? : Option Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2) (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {k : Nat} (hk : (branchProg c l?)[k]? = some trapPadDir) (s : Data)
    (P : Kraken.MachineState Data → Prop) :
    ¬sem.step1 (mkBranchHost c l? start hlen hsz1).exe
      ⟨s, (mkBranchHost c l? start hlen hsz1).addrOf k⟩ P := fun hst => by
  letI : CodeHost Instr Const := mkBranchHost c l? start hlen hsz1
  have hpos : 0 < (mkBranchHost c l? start hlen hsz1).layout.size k := by
    rw [Kraken.LayoutSpec.toLayout_size (branchLayout start) hk]; exact Nat.zero_lt_one
  rw [← E.mkState_eq s _] at hst
  exact E.pad_interp_false _ s _ _ _ P
    ((CodeHost.step1_iff_interp (sem := sem) (k := k) (d := trapPadDir) hk hpos).mp hst)

private theorem branchHost_step1_label_end_false {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool} {CalInv : Data → Data → Prop}
    (E : CodeHostSimEnv ops sem isStraight evalBrCond CalInv)
    (c : List (Kraken.Directive Instr Const)) (l : Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2) (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    (s : Data) (P : Kraken.MachineState Data → Prop) :
    ¬sem.step1 (mkBranchHost c (some l) start hlen hsz1).exe
      ⟨s, (mkBranchHost c (some l) start hlen hsz1).addrOf (c.length + 1)⟩ P := by
  let h := mkBranchHost c (some l) start hlen hsz1
  have hget1 : h.prog[c.length + 1]? = some (.label l) := by
    show (branchProg c (some l))[c.length + 1]? = some (.label l); simp [branchProg]
  have hsucc := h.addrOf_succ hget1
  rw [show h.layout.size (c.length + 1) = 0 by
    rw [Kraken.LayoutSpec.toLayout_size (branchLayout start) hget1]; rfl,
    show Int64.ofNat 0 = 0 from rfl, Int64.add_zero] at hsucc
  rw [← hsucc]
  exact branchHost_step1_pad_false E c (some l) start hlen hsz1 (k := c.length + 2)
    (by simp [branchProg]) s P

private theorem eventually_of_directivesAtAddress_nil
    {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool} {CalInv : Data → Data → Prop}
    (E : CodeHostSimEnv ops sem isStraight evalBrCond CalInv)
    (e : Kraken.Executable Instr Const) {a : Int64} (hnil : e.directivesAtAddress a = [])
    {s : Data} {P : Kraken.MachineState Data → Prop}
    (hev : Eventually (sem.step1 e) P ⟨s, a⟩) : P ⟨s, a⟩ := by
  suffices H : ∀ st, Eventually (sem.step1 e) P st → st.pc = a → P st from H ⟨s, a⟩ hev rfl
  intro st h1 hpc; induction h1 with
  | done _ hp => exact hp
  | step st _ htr _ ih =>
    rcases st with ⟨sd, pc⟩; dsimp only at hpc; subst hpc
    exact ih ⟨sd, pc⟩ (E.step1_nil_directives e hnil htr) rfl

/-- Generic `hp3`/`hp2` unconditional jump dispatcher in `origCode`. -/
public theorem sim_dispatch_jmp {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool}
    (opsLaw : LayoutOpsLaw ops) {BaseIdxRun : Nat → Data → Prop} {BaseLblRun : Sym → Data → Prop}
    {origCode : List (Kraken.Directive Instr Const)} {mapIdx : Nat → Nat}
    (B : SimBaseOps ops sem isStraight evalBrCond BaseIdxRun BaseLblRun origCode mapIdx)
    {ki : Nat} {tgtSym : Sym} {s : Data}
    (horig : origCode[ki]? = some (ops.mkJmp tgtSym))
    (hcont : BaseLblRun tgtSym s) : BaseIdxRun (mapIdx ki) s := by
  by_cases hmem : ops.mkLabel tgtSym ∈ origCode
  · rcases B.hp3 ki tgtSym horig hmem with ⟨jl, hjl, hsame⟩ | hnew_jmp
    · exact B.reaches (Or.inl hsame) ((B.lblIff hjl).mp hcont)
    · exact B.jmpBase hnew_jmp hcont
  · obtain ⟨hnew_jmp, _, _⟩ := B.hp2 ki (ops.mkJmp tgtSym) horig (opsLaw.labelOf_mkJmp tgtSym)
      (fun l' hl' => by
        rw [opsLaw.jmpOf_mkJmp] at hl'
        obtain rfl := Option.some.inj hl'
        exact hmem)
      (fun _ _ hc' => by rw [opsLaw.condOf_mkJmp] at hc'; cases hc')
    exact B.jmpBase hnew_jmp hcont

/-- Generic `hp4`/`hp2` conditional branch dispatcher in `origCode`. -/
public theorem sim_dispatch_cond {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool}
    (opsLaw : LayoutOpsLaw ops) (evalBrCond : Data → C → Bool)
    (evalBrCond_neg : ∀ s cc, evalBrCond s (ops.negCond cc) = !evalBrCond s cc)
    {BaseIdxRun : Nat → Data → Prop} {BaseLblRun : Sym → Data → Prop}
    {origCode : List (Kraken.Directive Instr Const)} {mapIdx : Nat → Nat}
    (B : SimBaseOps ops sem isStraight evalBrCond BaseIdxRun BaseLblRun origCode mapIdx)
    {ki : Nat} {cc : C} {tgtSym : Sym} {s : Data}
    (horig : origCode[ki]? = some (ops.mkCond cc tgtSym))
    (htrue : evalBrCond s cc = true → BaseLblRun tgtSym s)
    (hfalse : evalBrCond s cc = false → BaseIdxRun (mapIdx (ki + 1)) s) :
    BaseIdxRun (mapIdx ki) s := by
  by_cases hmem : ops.mkLabel tgtSym ∈ origCode
  · rcases B.hp4 ki cc tgtSym horig hmem with
      ⟨hnew_jcc, hreach⟩ | ⟨l2, jl2, hnew_neg, hjl2, hsame2, hfall1⟩
    · exact B.condBase hnew_jcc htrue (fun hf => B.reaches hreach (hfalse hf))
    · refine B.condBase hnew_neg (fun hneg => ?_) (fun hneg => ?_)
      · rw [evalBrCond_neg, Bool.not_eq_true'] at hneg
        exact (B.lblIff hjl2).mpr (B.reaches (Or.inl hsame2) (hfalse hneg))
      · rw [evalBrCond_neg, Bool.not_eq_false'] at hneg
        rcases hfall1 with ⟨jl1, hjl1, hsame1⟩ | hnew_jmp1
        · exact B.reaches (Or.inl hsame1) ((B.lblIff hjl1).mp (htrue hneg))
        · exact B.jmpBase hnew_jmp1 (htrue hneg)
  · obtain ⟨hnew_jcc, hnf_or_reach, _⟩ :=
      B.hp2 ki (ops.mkCond cc tgtSym) horig (opsLaw.labelOf_mkCond cc tgtSym)
        (fun _ hj' => by rw [opsLaw.jmpOf_mkCond] at hj'; cases hj')
        (fun _ l' hc' => by
          rw [opsLaw.condOf_mkCond] at hc'
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hc')
          exact hmem)
    have hreach : ReachesByLabelsOrJmp ops (layoutDirs ops origCode)
        (mapIdx ki + 1) (mapIdx (ki + 1)) := by
      rcases hnf_or_reach with hnf | hr
      · rw [opsLaw.isNoFall_mkCond] at hnf; cases hnf
      · exact hr
    exact B.condBase hnew_jcc htrue (fun hf => B.reaches hreach (hfalse hf))

/-- Generic `hp2` straight-line pure instruction dispatcher in `origCode`. -/
public theorem sim_dispatch_straight {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool}
    {BaseIdxRun : Nat → Data → Prop} {BaseLblRun : Sym → Data → Prop}
    {origCode : List (Kraken.Directive Instr Const)} {mapIdx : Nat → Nat}
    (B : SimBaseOps ops sem isStraight evalBrCond BaseIdxRun BaseLblRun origCode mapIdx)
    {ki i : Nat} {ins : Instr}
    (horig : origCode[ki]? = some (.instr ins))
    (hstr : isStraight ins = true)
    (hnl : ops.labelOf? (.instr ins) = none)
    (hnj : ops.jmpOf? (.instr ins) = none)
    (hnc : ops.condOf? (.instr ins) = none)
    (hnf : ops.isNoFall (.instr ins) = false)
    {h1 h2 : CodeHost Instr Const} {s : Data} {mid1 mid2 : Kraken.MachineState Data → Prop}
    (hi1 : sem.all mid1 (sem.dirInterp h1.exe (.instr ins) s ⟨h1.addrOf i, h1.addrOf (i + 1)⟩
      (fun s' => sem.done ⟨s', h1.addrOf (i + 1)⟩) (fun a s' => sem.done ⟨s', a⟩)))
    (hi2 : sem.all mid2 (sem.dirInterp h2.exe (.instr ins) s ⟨h2.addrOf i, h2.addrOf (i + 1)⟩
      (fun s' => sem.done ⟨s', h2.addrOf (i + 1)⟩) (fun a s' => sem.done ⟨s', a⟩)))
    (hnext : ∀ s', mid1 ⟨s', h1.addrOf (i + 1)⟩ → mid2 ⟨s', h2.addrOf (i + 1)⟩ →
      BaseIdxRun (mapIdx (ki + 1)) s') :
    BaseIdxRun (mapIdx ki) s := by
  obtain ⟨hnew_d, hnf_or_reach, _⟩ := B.hp2 ki (.instr ins) horig hnl
    (fun _ h => by rw [hnj] at h; cases h)
    (fun _ _ h => by rw [hnc] at h; cases h)
  have hreach : ReachesByLabelsOrJmp ops (layoutDirs ops origCode)
      (mapIdx ki + 1) (mapIdx (ki + 1)) := by
    rcases hnf_or_reach with hnf' | hr
    · rw [hnf] at hnf'; cases hnf'
    · exact hr
  exact B.straightBase hnew_d hstr hi1 hi2 fun s' hm1 hm2 =>
    B.reaches hreach (hnext s' hm1 hm2)

/-- Master dual-start simulation over `CodeHost Instr Const` and `CodeSem`: independent of `Target`,
so architectures with `T.Directive = Kraken.Directive Instr Const` apply it with zero casts! -/
public theorem sim_codeHost
    {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool} {CalInv : Data → Data → Prop}
    (E : CodeHostSimEnv ops sem isStraight evalBrCond CalInv)
    {BaseIdxRun : Nat → Data → Prop} {BaseLblRun : Sym → Data → Prop}
    {LayoutRun : Nat → Data → Prop}
    {origCode : List (Kraken.Directive Instr Const)} {mapIdx : Nat → Nat}
    (B : SimBaseOps ops sem isStraight evalBrCond BaseIdxRun BaseLblRun origCode mapIdx)
    (horigLen : origCode.length < 2 ^ 30)
    (horigRel : ∀ d ∈ origCode, ops.isRelocatable d = true)
    (hlayout_of_base : ∀ {idx : Nat}, idx < origCode.length → ∀ {s : Data},
      BaseIdxRun (mapIdx idx) s → LayoutRun idx s)
    (hbase_of_layout : ∀ {idx : Nat}, idx ≤ origCode.length → ∀ {s : Data},
      LayoutRun idx s → BaseIdxRun (mapIdx idx) s)
    {k : Nat} {c : List (Kraken.Directive Instr Const)} (l? : Option Sym)
    (hkle : k + c.length ≤ origCode.length + 1)
    (hc_at : ∀ i (hi : i < c.length),
      if k + i < origCode.length then origCode[k + i]? = some c[i] else c[i] = trapPadDir)
    (hnl : ∀ s : Sym, Kraken.Directive.label s ∉ c)
    (Qfall Qjmp : Data → Prop)
    (hQfall : ∀ s', Qfall s' → k + c.length ≤ origCode.length → LayoutRun (k + c.length) s')
    (hQjmp : ∀ l s', l? = some l → Qjmp s' → BaseLblRun l s')
    (hQjmp_inv : ∀ s1 s2, Qjmp s1 → Qjmp s2 → CalInv s1 s2)
    (s0 : Data)
    (hrun : ∀ (h : CodeHost Instr Const),
      h.prog = branchProg c l? →
      (∀ m ≤ c.length + 1, h.addrOf m = h.layout.start + Int64.ofNat m) →
      (∀ l, l? = some l → codeHostLabelAddr h l = h.addrOf (c.length + 1)) →
      Eventually (sem.step1 h.exe)
        (fun st =>
          (st.pc = h.addrOf c.length ∧ Qfall st.data) ∨
          (l?.isSome = true ∧ st.pc = h.addrOf (c.length + 1) ∧ Qjmp st.data))
        ⟨s0, h.addrOf 0⟩)
    (hzero_ok : 0 = c.length → k + c.length ≤ origCode.length) :
    LayoutRun k s0 := by
  have hlen : c.length < 2 ^ 30 + 2 := by omega
  have hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1 := fun start d hd => by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
    have hci := hc_at idx hidx
    refine dir_size_one_of_reloc_or_pad E.reloc_is_instr (branchLayout start) (fun _ => rfl)
      (fun l heq => hnl l (by rw [← heq]; exact List.getElem_mem hidx)) ?_ 0
    by_cases hlt : k + idx < origCode.length
    · simp only [hlt, ↓reduceIte] at hci
      exact Or.inl (horigRel _ (List.mem_of_getElem? hci))
    · simp only [hlt, ↓reduceIte] at hci
      exact Or.inr hci
  let mkH (start : Int64) := mkBranchHost c l? start hlen (hsz1 start)
  let h1 := mkH 0x10000000
  let h2 := mkH 0x90000000
  let mkPost (h : CodeHost Instr Const) : Kraken.MachineState Data → Prop := fun st =>
    (st.pc = h.addrOf c.length ∧ Qfall st.data) ∨
    (l?.isSome = true ∧ st.pc = h.addrOf (c.length + 1) ∧ Qjmp st.data)
  have hev_of : ∀ start, Eventually (sem.step1 (mkH start).exe) (mkPost (mkH start))
      ⟨s0, (mkH start).addrOf 0⟩ := fun start =>
    hrun (mkH start) rfl (fun _ hm => branchHost_addrOf_le c l? start hlen _ hm)
      (fun l hlq => by
        subst hlq
        rw [branchHost_labelAddr_some c l start hlen _ hnl l,
            branchHost_addrOf_le c (some l) start hlen _ (Nat.le_refl _)]; simp)
  have hout_false : ∀ (start a : Int64) (d : Data),
      (∀ m ≤ c.length + 2, a ≠ start + Int64.ofNat m) →
      Eventually (sem.step1 (mkH start).exe) (mkPost (mkH start)) ⟨d, a⟩ → False :=
    fun start a d hout he => by
      have hnil := branchHost_directivesAtAddress_nil c l? start hlen (hsz1 start) hout
      rcases eventually_of_directivesAtAddress_nil E (mkH start).exe hnil he with
        ⟨heq, _⟩ | ⟨_, heq, _⟩ <;> dsimp only at heq <;>
        rw [branchHost_addrOf_le c l? start hlen _ (by omega)] at heq
      · exact hout c.length (by omega) heq
      · exact hout (c.length + 1) (by omega) heq
  have hunres_ev : ∀ (a : Int64) (d1 d2 : Data),
      Eventually (sem.step1 h1.exe) (mkPost h1) ⟨d1, a⟩ →
      Eventually (sem.step1 h2.exe) (mkPost h2) ⟨d2, a⟩ → False := fun a d1 d2 he1 he2 => by
    rcases int64_disjoint_ranges (a := a) (n := c.length + 2) (by omega) with hout1 | hout2
    · exact hout_false 0x10000000 a d1 hout1 he1
    · exact hout_false 0x90000000 a d2 hout2 he2
  suffices H : ∀ (st1 : Kraken.MachineState Data), Eventually (sem.step1 h1.exe) (mkPost h1) st1 →
      ∀ (i : Nat), i ≤ c.length → st1.pc = h1.addrOf i →
      Eventually (sem.step1 h2.exe) (mkPost h2) ⟨st1.data, h2.addrOf i⟩ →
      (i = c.length → k + c.length ≤ origCode.length) →
      LayoutRun (k + i) st1.data by
    simpa using H ⟨s0, h1.addrOf 0⟩ (hev_of 0x10000000) 0 (Nat.zero_le _) rfl
      (hev_of 0x90000000) hzero_ok
  intro st1 hev1'
  induction hev1' with
  | done st1 hp1 =>
    intro i hi hpc1 _ hlast_ok
    rcases hp1 with ⟨heq, hqf⟩ | ⟨_, heq, _⟩ <;>
      rw [hpc1, branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega),
        branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq <;>
      have hiEq := int64_add_ofNat_inj (by omega) (by omega) heq
    · subst hiEq; exact hQfall st1.data hqf (hlast_ok rfl)
    · omega
  | step st1 mid1 htr1 hnext1 ih =>
    intro i hi hpc1 hev2' hlast_ok
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hpad : (branchProg c l?)[c.length]? = some trapPadDir := by
        unfold branchProg; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        cases l? <;> rfl
      rw [show st1 = ⟨st1.data, h1.addrOf c.length⟩ from by cases st1; simp_all] at htr1
      exact False.elim
        (branchHost_step1_pad_false E c l? 0x10000000 hlen _ hpad st1.data mid1 htr1)
    · obtain ⟨mid2, htr2, hnext2⟩ : ∃ mid2, sem.step1 h2.exe ⟨st1.data, h2.addrOf i⟩ mid2 ∧
          (∀ st2, mid2 st2 → Eventually (sem.step1 h2.exe) (mkPost h2) st2) := by
        cases hev2' with
        | done _ hp2' =>
          rcases hp2' with ⟨heq, _⟩ | ⟨_, heq, _⟩ <;> dsimp only at heq <;>
            rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega),
              branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq <;>
            (have := int64_add_ofNat_inj (by omega) (by omega) heq; omega)
        | step _ mid2 htr2 hnext2 => exact ⟨mid2, htr2, hnext2⟩
      have hget_c : (branchProg c l?)[i]? = some c[i] := by
        simp [branchProg, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      have hci := hc_at i hlt
      by_cases hki : k + i < origCode.length
      · simp only [hki, ↓reduceIte] at hci
        have hrel_ci : ops.isRelocatable c[i] = true := horigRel c[i] (List.mem_of_getElem? hci)
        cases hd_eq : c[i] with
        | label l =>
          exact absurd (by rw [← hd_eq]; exact List.getElem_mem hlt) (hnl l)
        | byteArray bs =>
          exact absurd hd_eq ((E.reloc_is_instr c[i] hrel_ci).1 bs)
        | word n e =>
          exact absurd hd_eq ((E.reloc_is_instr c[i] hrel_ci).2 n e)
        | instr ins =>
          rw [hd_eq] at hci hrel_ci hget_c
          have hpos1 : 0 < h1.layout.size i := by
            rw [Kraken.LayoutSpec.toLayout_size (branchLayout 0x10000000) hget_c]
            exact Nat.zero_lt_one
          have hpos2 : 0 < h2.layout.size i := by
            rw [Kraken.LayoutSpec.toLayout_size (branchLayout 0x90000000) hget_c]
            exact Nat.zero_lt_one
          rw [show st1 = sem.mkState st1.data (h1.addrOf i) from by
            rw [E.mkState_eq]; cases st1; simp_all] at htr1
          rw [← E.mkState_eq st1.data (h2.addrOf i)] at htr2
          have hi1 := (@CodeHost.step1_iff_interp _ _ _ _ _ sem h1 i (.instr ins)
            hget_c hpos1 mid1 st1.data).mp htr1
          have hi2 := (@CodeHost.step1_iff_interp _ _ _ _ _ sem h2 i (.instr ins)
            hget_c hpos2 mid2 st1.data).mp htr2
          simp only [E.mkState_eq] at hi1 hi2
          have hextract_qjmp : ∀ (start : Int64) (l : Sym) (d : Data), l? = some l →
              Eventually (sem.step1 (mkH start).exe) (mkPost (mkH start))
                ⟨d, (mkH start).addrOf (c.length + 1)⟩ → Qjmp d := fun start l d hlq hev_t => by
            cases hev_t with
            | done _ hp =>
              rcases hp with ⟨heq, _⟩ | ⟨_, _, hqj⟩
              · dsimp only at heq
                rw [branchHost_addrOf_le c l? start hlen _ (by omega),
                    branchHost_addrOf_le c l? start hlen _ (by omega)] at heq
                have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
              · exact hqj
            | step _ mid_t htr_t _ =>
              subst hlq
              exact False.elim (branchHost_step1_label_end_false E c l start hlen _ d mid_t htr_t)
          have hresolve_sym : ∀ (sym : Sym) (d1 d2 : Data),
              mid1 ⟨d1, codeHostLabelAddr h1 sym⟩ →
              mid2 ⟨d2, codeHostLabelAddr h2 sym⟩ →
              l? = some sym ∧ Qjmp d1 ∧ Qjmp d2 := fun sym d1 d2 hm1 hm2 => by
            cases hlq : l? with
            | none =>
              have hz : ∀ start, codeHostLabelAddr (mkH start) sym = Kraken.unresolvedLabel sym :=
                fun start => by
                  simp only [mkH, hlq]
                  exact branchHost_labelAddr_none c start hlen (hsz1 start) hnl _
              rw [hz 0x10000000] at hm1; rw [hz 0x90000000] at hm2
              exact False.elim (hunres_ev _ _ _ (hnext1 _ hm1) (hnext2 _ hm2))
            | some l =>
              have hlab : ∀ start, codeHostLabelAddr (mkH start) sym =
                  if sym = l then start + Int64.ofNat (c.length + 1)
                  else Kraken.unresolvedLabel sym := fun start => by
                simp only [mkH, hlq]
                exact branchHost_labelAddr_some c l start hlen (hsz1 start) hnl _
              rw [hlab 0x10000000] at hm1; rw [hlab 0x90000000] at hm2
              by_cases htl : sym = l
              · subst htl
                simp only [↓reduceIte] at hm1 hm2
                rw [← branchHost_addrOf_le c l? 0x10000000 hlen (hsz1 0x10000000)
                      (Nat.le_refl _)] at hm1
                rw [← branchHost_addrOf_le c l? 0x90000000 hlen (hsz1 0x90000000)
                      (Nat.le_refl _)] at hm2
                exact ⟨rfl, hextract_qjmp 0x10000000 sym d1 hlq (hnext1 _ hm1),
                  hextract_qjmp 0x90000000 sym d2 hlq (hnext2 _ hm2)⟩
              · simp only [htl, ↓reduceIte] at hm1 hm2
                exact False.elim (hunres_ev _ _ _ (hnext1 _ hm1) (hnext2 _ hm2))
          refine hlayout_of_base hki <|
            E.step_dispatch B (by omega) hci hrel_ci
              (branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega))
              (branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega))
              hi1 hi2
              (fun s' hm1 hm2 => by
                rw [show k + i + 1 = k + (i + 1) from by omega]
                exact hbase_of_layout (by omega)
                  (ih ⟨s', h1.addrOf (i + 1)⟩ hm1 (i + 1) hlt rfl
                    (hnext2 ⟨s', h2.addrOf (i + 1)⟩ hm2) (fun _ => by omega)))
              (fun tgtSym hm1 hm2 => by
                obtain ⟨hlq, hqj1, _⟩ := hresolve_sym tgtSym st1.data st1.data hm1 hm2
                exact hQjmp tgtSym st1.data hlq hqj1)
              (fun s' ra hm1 hm2 => hunres_ev ra s' s' (hnext1 _ hm1) (hnext2 _ hm2))
              (fun calSym mkCal hnotInv hm1 hm2 => by
                obtain ⟨_, hqj1, hqj2⟩ := hresolve_sym calSym _ _ hm1 hm2
                rw [branchHost_addrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega)] at hqj1
                rw [branchHost_addrOf_le c l? 0x90000000 hlen (hsz1 0x90000000) (by omega)] at hqj2
                exact hnotInv (hQjmp_inv _ _ hqj1 hqj2))
      · have heq_ki : k + i = origCode.length := by omega
        simp only [hki, ↓reduceIte] at hci
        have hpad_i : (branchProg c l?)[i]? = some trapPadDir := by rw [hget_c, hci]
        rw [show st1 = ⟨st1.data, h1.addrOf i⟩ from by cases st1; simp_all] at htr1
        exact False.elim
          (branchHost_step1_pad_false E c l? 0x10000000 hlen _ hpad_i st1.data mid1 htr1)

/-- Generic empty-snippet (`c = []`) and `[trapPadDir]` boundary handler for `lift_fallsTo` over
any `CodeSem`. -/
private theorem sim_codeHost_fallsTo_empty
    {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool} {CalInv : Data → Data → Prop}
    (E : CodeHostSimEnv ops sem isStraight evalBrCond CalInv) {s : Data} {P : Data → Prop}
    {Goal : Prop}
    (hdone : P s → Goal)
    (hspec : ∀ (h : CodeHost Instr Const),
      ([] : List (Kraken.Directive Instr Const)).IsInfixAt h.prog 0 →
      Eventually (sem.step1 h.exe) (fun st => st.pc = h.addrOf 0 ∧ P st.data) ⟨s, h.addrOf 0⟩) :
    Goal := by
  have hlen0 : ([] : List (Kraken.Directive Instr Const)).length < 2 ^ 30 + 2 := by simp
  let h0 := mkBranchHost ([] : List (Kraken.Directive Instr Const)) none 0x10000000 hlen0
    (fun _ h => nomatch h)
  cases hspec h0 ⟨h0.prog, by simp⟩ with
  | done _ hp => exact hdone hp.2
  | step _ mid htr _ =>
    exact False.elim
      (branchHost_step1_pad_false E [] none 0x10000000 hlen0 _ (k := 0) rfl s mid htr)

private theorem sim_codeHost_pad_false
    {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool} {CalInv : Data → Data → Prop}
    (E : CodeHostSimEnv ops sem isStraight evalBrCond CalInv) (l? : Option Sym) {s : Data}
    (hspec : ∀ (h : CodeHost Instr Const),
      [trapPadDir].IsInfixAt h.prog 0 →
      (∀ l, l? = some l → codeHostLabelAddr h l = h.addrOf 2) →
      Eventually (sem.step1 h.exe)
        (fun st => st.pc = h.addrOf 1 ∨ (l?.isSome = true ∧ st.pc = h.addrOf 2))
        ⟨s, h.addrOf 0⟩) : False := by
  have hlen1 : ([trapPadDir] : List (Kraken.Directive Instr Const)).length < 2 ^ 30 + 2 := by simp
  have hsz1 : ∀ d ∈ ([trapPadDir] : List (Kraken.Directive Instr Const)),
      (branchLayout 0x10000000).size d 0 = 1 := fun d hd => by simp at hd; subst hd; rfl
  let h0 := mkBranchHost ([trapPadDir] : List (Kraken.Directive Instr Const)) l? 0x10000000 hlen1
    hsz1
  have hc0 : [trapPadDir].IsInfixAt h0.prog 0 := by
    show [trapPadDir].IsInfixAt (branchProg [trapPadDir] l?) 0
    cases l?
    · exact ⟨[trapPadDir], rfl⟩
    · rename_i l; exact ⟨[trapPadDir, .label l, trapPadDir], rfl⟩
  have hlab0 : ∀ l, l? = some l → codeHostLabelAddr h0 l = h0.addrOf 2 := fun l hlq => by
    subst hlq
    rw [branchHost_labelAddr_some [trapPadDir] l 0x10000000 hlen1 hsz1
          (fun _ hm => by simp [trapPadDir] at hm) l,
        branchHost_addrOf_le [trapPadDir] (some l) 0x10000000 hlen1 hsz1 (by simp)]
    simp
  cases hspec h0 hc0 hlab0 with
  | done _ hp =>
    rcases hp with heq | ⟨_, heq⟩ <;> dsimp only at heq
    · rw [branchHost_addrOf_le [trapPadDir] l? 0x10000000 hlen1 hsz1 (by simp),
          branchHost_addrOf_le [trapPadDir] l? 0x10000000 hlen1 hsz1 (by simp)] at heq
      have := int64_add_ofNat_inj (by decide) (by decide) heq; cases this
    · rw [branchHost_addrOf_le [trapPadDir] l? 0x10000000 hlen1 hsz1 (by simp),
          branchHost_addrOf_le [trapPadDir] l? 0x10000000 hlen1 hsz1 (by simp)] at heq
      have := int64_add_ofNat_inj (by decide) (by decide) heq; cases this
  | step _ mid htr _ =>
    exact branchHost_step1_pad_false E [trapPadDir] l? 0x10000000 hlen1 hsz1 (k := 0) rfl s mid htr

private theorem sim_codeHost_branch_empty
    {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool} {CalInv : Data → Data → Prop}
    (E : CodeHostSimEnv ops sem isStraight evalBrCond CalInv) (l : Sym) {s : Data}
    {P : Bool → Data → Prop}
    {Goal : Prop}
    (hdone : P false s → Goal)
    (hspec : ∀ (h : CodeHost Instr Const),
      ([] : List (Kraken.Directive Instr Const)).IsInfixAt h.prog 0 →
      codeHostLabelAddr h l = h.addrOf 1 →
      Eventually (sem.step1 h.exe)
        (fun st => (st.pc = h.addrOf 1 ∧ P true st.data) ∨ (st.pc = h.addrOf 0 ∧ P false st.data))
        ⟨s, h.addrOf 0⟩) : Goal := by
  have hlen0 : ([] : List (Kraken.Directive Instr Const)).length < 2 ^ 30 + 2 := by simp
  have hsz0 : ∀ d ∈ ([] : List (Kraken.Directive Instr Const)),
      (branchLayout 0x10000000).size d 0 = 1 := fun _ h => nomatch h
  let h0 := mkBranchHost ([] : List (Kraken.Directive Instr Const)) (some l) 0x10000000 hlen0 hsz0
  have hlab0 : codeHostLabelAddr h0 l = h0.addrOf 1 := by
    rw [branchHost_labelAddr_some [] l 0x10000000 hlen0 hsz0 (fun _ hm => nomatch hm) l,
        branchHost_addrOf_le [] (some l) 0x10000000 hlen0 hsz0 (by simp)]
    simp
  cases hspec h0 ⟨h0.prog, by simp⟩ hlab0 with
  | done _ hp =>
    rcases hp with ⟨heq, _⟩ | ⟨_, hpf⟩
    · dsimp only at heq
      rw [branchHost_addrOf_le [] (some l) 0x10000000 hlen0 hsz0 (by simp),
          branchHost_addrOf_le [] (some l) 0x10000000 hlen0 hsz0 (by simp)] at heq
      have := int64_add_ofNat_inj (by decide) (by decide) heq; cases this
    · exact hdone hpf
  | step _ mid htr _ =>
    exact False.elim
      (branchHost_step1_pad_false E [] (some l) 0x10000000 hlen0 hsz0 (k := 0) rfl s mid htr)

public theorem sim_lift_fallsTo
    {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool} {CalInv : Data → Data → Prop}
    (E : CodeHostSimEnv ops sem isStraight evalBrCond CalInv)
    {BaseIdxRun : Nat → Data → Prop} {BaseLblRun : Sym → Data → Prop}
    {LayoutRun : Nat → Data → Prop}
    {origCode : List (Kraken.Directive Instr Const)} {mapIdx : Nat → Nat}
    (B : SimBaseOps ops sem isStraight evalBrCond BaseIdxRun BaseLblRun origCode mapIdx)
    (horigLen : origCode.length < 2 ^ 30)
    (horigRel : ∀ d ∈ origCode, ops.isRelocatable d = true)
    (hlayout_of_base : ∀ {idx : Nat}, idx < origCode.length → ∀ {s : Data},
      BaseIdxRun (mapIdx idx) s → LayoutRun idx s)
    (hbase_of_layout : ∀ {idx : Nat}, idx ≤ origCode.length → ∀ {s : Data},
      LayoutRun idx s → BaseIdxRun (mapIdx idx) s)
    {k : Nat} {c : List (Kraken.Directive Instr Const)}
    (hnl : ∀ l : Sym, Kraken.Directive.label l ∉ c)
    (hcases : c = [] ∨ (k < origCode.length ∧ k + c.length ≤ origCode.length + 1) ∨
      c = [trapPadDir])
    (hc_at : k + c.length ≤ origCode.length + 1 → ∀ i (hi : i < c.length),
      if k + i < origCode.length then origCode[k + i]? = some c[i] else c[i] = trapPadDir)
    {s : Data} {P : Data → Prop}
    (hcont : ∀ s', P s' → LayoutRun (k + c.length) s')
    (hspec : ∀ (h : CodeHost Instr Const) (post' : Kraken.MachineState Data → Prop),
      c.IsInfixAt h.prog 0 →
      (∀ s', P s' → Eventually (sem.step1 h.exe) post' ⟨s', h.addrOf (0 + c.length)⟩) →
      Eventually (sem.step1 h.exe) post' ⟨s, h.addrOf 0⟩) :
    LayoutRun k s := by
  rcases hcases with rfl | ⟨hk, hkle⟩ | rfl
  · exact sim_codeHost_fallsTo_empty E (P := P) (fun hp => by simpa using hcont s hp)
      (fun h hc0 => hspec h _ hc0 fun s' hp => Eventually.done _ ⟨rfl, hp⟩)
  · exact sim_codeHost E B horigLen horigRel hlayout_of_base hbase_of_layout none hkle
      (hc_at hkle) hnl P (fun _ => False) (fun s' hp _ => hcont s' hp)
      (fun _ _ h => nomatch h) (fun _ _ h => False.elim h) s
      (fun h hprog _ _ =>
        hspec h _ ⟨[trapPadDir], by simp [hprog, branchProg]⟩ fun s' hp =>
          Eventually.done _ (Or.inl ⟨by rw [Nat.zero_add], hp⟩))
      (fun h0 => by rw [← h0]; omega)
  · exact False.elim <| sim_codeHost_pad_false E none fun h hc0 _ =>
      hspec h _ hc0 fun _ _ => Eventually.done _ (Or.inl rfl)

public theorem sim_lift_branch
    {ops : LayoutOps (Kraken.Directive Instr Const) C}
    {sem : CodeSem Instr Const Data (Kraken.MachineState Data) Effects}
    {isStraight : Instr → Bool} {evalBrCond : Data → C → Bool} {CalInv : Data → Data → Prop}
    (E : CodeHostSimEnv ops sem isStraight evalBrCond CalInv)
    {BaseIdxRun : Nat → Data → Prop} {BaseLblRun : Sym → Data → Prop}
    {LayoutRun : Nat → Data → Prop}
    {origCode : List (Kraken.Directive Instr Const)} {mapIdx : Nat → Nat}
    (B : SimBaseOps ops sem isStraight evalBrCond BaseIdxRun BaseLblRun origCode mapIdx)
    (horigLen : origCode.length < 2 ^ 30)
    (horigRel : ∀ d ∈ origCode, ops.isRelocatable d = true)
    (hlayout_of_base : ∀ {idx : Nat}, idx < origCode.length → ∀ {s : Data},
      BaseIdxRun (mapIdx idx) s → LayoutRun idx s)
    (hbase_of_layout : ∀ {idx : Nat}, idx ≤ origCode.length → ∀ {s : Data},
      LayoutRun idx s → BaseIdxRun (mapIdx idx) s)
    {k : Nat} {l : Sym} {c : List (Kraken.Directive Instr Const)} (vb : Bool)
    (hnl : ∀ l' : Sym, Kraken.Directive.label l' ∉ c)
    (hcases : c = [] ∨ (k < origCode.length ∧ k + c.length ≤ origCode.length + 1) ∨
      c = [trapPadDir])
    (hc_at : k + c.length ≤ origCode.length + 1 → ∀ i (hi : i < c.length),
      if k + i < origCode.length then origCode[k + i]? = some c[i] else c[i] = trapPadDir)
    {s : Data} {Fr : Data → Prop}
    (hcal_inv : ∀ s1 s2, Fr s1 → Fr s2 → CalInv s1 s2)
    (hcont_t : ∀ s', Fr s' → vb = true → BaseLblRun l s')
    (hcont_f : ∀ s', Fr s' → vb = false → LayoutRun (k + c.length) s')
    (hspec : ∀ (h : CodeHost Instr Const) (j' : Nat) (post' : Kraken.MachineState Data → Prop),
      c.IsInfixAt h.prog 0 →
      codeHostLabelAddr h l = h.addrOf j' →
      (∀ s', Fr s' →
        (vb = true → Eventually (sem.step1 h.exe) post' ⟨s', h.addrOf j'⟩) ∧
        (vb = false → Eventually (sem.step1 h.exe) post' ⟨s', h.addrOf (0 + c.length)⟩)) →
      Eventually (sem.step1 h.exe) post' ⟨s, h.addrOf 0⟩) :
    LayoutRun k s := by
  rcases hcases with rfl | ⟨hk, hkle⟩ | rfl
  · exact sim_codeHost_branch_empty E l (P := fun b s' => vb = b ∧ Fr s')
      (fun ⟨hf, hfr⟩ => by simpa using hcont_f s hfr hf)
      (fun h hc0 hlab0 => hspec h 1 _ hc0 hlab0 fun s' hfr =>
        ⟨fun ht => Eventually.done _ (Or.inl ⟨rfl, ht, hfr⟩),
         fun hf => Eventually.done _ (Or.inr ⟨rfl, hf, hfr⟩)⟩)
  · exact sim_codeHost E B horigLen horigRel hlayout_of_base hbase_of_layout (some l) hkle
      (hc_at hkle) hnl (fun s' => vb = false ∧ Fr s') (fun s' => vb = true ∧ Fr s')
      (fun s' hqf _ => hcont_f s' hqf.2 hqf.1)
      (fun _ s' hlq hqj => Option.some.inj hlq ▸ hcont_t s' hqj.2 hqj.1)
      (fun _ _ hq1 hq2 => hcal_inv _ _ hq1.2 hq2.2) s
      (fun h hprog _ hlab_fn =>
        hspec h (c.length + 1) _ ⟨[trapPadDir, .label l, trapPadDir], by simp [hprog, branchProg]⟩
          (hlab_fn l rfl) fun s' hfr =>
            ⟨fun ht => Eventually.done _ (Or.inr ⟨rfl, rfl, ht, hfr⟩),
             fun hf => Eventually.done _ (Or.inl ⟨by rw [Nat.zero_add], hf, hfr⟩)⟩)
      (fun h0 => by rw [← h0]; omega)
  · exact False.elim <| sim_codeHost_pad_false E (some l) fun h hc0 hlab0 =>
      hspec h 2 _ hc0 (hlab0 l rfl) fun _ _ =>
        ⟨fun _ => Eventually.done _ (Or.inr ⟨rfl, rfl⟩),
         fun _ => Eventually.done _ (Or.inl rfl)⟩

end CodeHostSim

end BlockLayout
end LeanQbe.T
