/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Seq.Compose
public import LeanQbe.T.Examples.Cec.Seq.SelfCompCore
public import LeanQbe.T.Examples.Cec.Seq.SelfCompAig

/-!
# Self-Composition Noninterference & Compositional Security (`Cec.Seq.SelfComp`)

Public entry point re-exporting `SelfCompCore` (`SecPartition`, `TraceNonInterference`,
`SelfCompStepHolds`, `SelfCompLeak`) and `SelfCompAig` (`SeqAig`, `InvAig`,
`selfCompMiter`, `selfCompMiterWithInv`, `selfCompMiter_implies_traceNonInterference`,
`selfCompMiter_with_invariant`, `selfCompMiter_cex_implies_leak`), together with
hierarchical compositional preservation:
- `GlueSecPartition`, `composeSecPartition`, `GlueStepNonInterf`, `SubAssumeMergeOk`.
- `nonInterference_compose_step`, `nonInterference_compose`: composing noninterfering
  modules with acyclic port dependencies yields unbounded `TraceNonInterferenceWithInv`
  on the closed hierarchical system.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## Compositional Noninterference Preservation (`nonInterference_compose`) -/

/-- Security partition on a top-level `GlueCircuit k ifaces`. -/
structure GlueSecPartition {k : Nat} {ifaces : Fin k → BlackboxIface}
    (glue : GlueCircuit k ifaces) where
  pubPI : Fin glue.nIn → Bool
  obsPO : Fin glue.nOut → Bool
  pubReg : Fin glue.nReg → Bool
  pubAssume : Bits glue.nIn → Bits glue.nReg → Prop := fun _ _ => True

/-- Lift glue and per-submodule security partitions to a `SecPartition` on
`composeCircuit sys`. -/
def composeSecPartition {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sys : HierSystem k ifaces)
    (gluePart : GlueSecPartition sys.glue)
    (subPart : (s : Fin k) → SecPartition (sys.subs s)) :
    SecPartition (composeCircuit sys) where
  pubPI := gluePart.pubPI
  obsPO := gluePart.obsPO
  pubReg := packState (fun s => (sys.subs s).nReg) sys.glue.nReg
    gluePart.pubReg (fun s => (subPart s).pubReg)
  pubAssume := fun inp st =>
    let f := fun s => (sys.subs s).nReg
    let gSt := unpackGlue f sys.glue.nReg st
    let sSt := unpackSub f sys.glue.nReg st
    gluePart.pubAssume inp gSt ∧
      ∀ s, (subPart s).pubAssume
        (Bits.cast (sys.subInOk s).symm (sysSubIn sys inp gSt sSt s)) (sSt s)

/-- 1-step noninterference obligation on the top-level glue circuit: treating submodule
outputs as partitioned inputs (`ifaceObsOut`), the glue preserves observable outputs,
public glue state, `Inv_glue`, and public submodule inputs (`ifacePubIn`). -/
def GlueStepNonInterf {k : Nat} {ifaces : Fin k → BlackboxIface}
    (glue : GlueCircuit k ifaces)
    (gluePart : GlueSecPartition glue)
    (ifacePubIn : (s : Fin k) → Fin (ifaces s).nIn → Bool)
    (ifaceObsOut : (s : Fin k) → Fin (ifaces s).nOut → Bool)
    (Inv_glue : Bits glue.nReg → Bits glue.nReg → Prop := fun _ _ => True) : Prop :=
  ∀ (inp0 inp1 : Bits glue.nIn) (gSt0 gSt1 : Bits glue.nReg)
    (subOut0 subOut1 : (s : Fin k) → Bits (ifaces s).nOut),
    AgreeOn gluePart.pubPI inp0 inp1 →
    AgreeOn gluePart.pubReg gSt0 gSt1 →
    (∀ s, AgreeOn (ifaceObsOut s) (subOut0 s) (subOut1 s)) →
    glue.assume inp0 gSt0 →
    glue.assume inp1 gSt1 →
    gluePart.pubAssume inp0 gSt0 →
    gluePart.pubAssume inp1 gSt1 →
    Inv_glue gSt0 gSt1 →
    AgreeOn gluePart.obsPO (glue.outFn inp0 gSt0 subOut0) (glue.outFn inp1 gSt1 subOut1) ∧
    AgreeOn gluePart.pubReg (glue.nextState inp0 gSt0 subOut0)
      (glue.nextState inp1 gSt1 subOut1) ∧
    Inv_glue (glue.nextState inp0 gSt0 subOut0) (glue.nextState inp1 gSt1 subOut1) ∧
    (∀ s : Fin k, AgreeOn (ifacePubIn s) (glue.subInFn inp0 gSt0 subOut0 s)
      (glue.subInFn inp1 gSt1 subOut1 s))

/-- Assumption-merge compatibility for submodules: merging public input bits between two
valid executions preserves `(sys.subs s).assume` and `(subPart s).pubAssume` (holds
automatically for `True`, state-only, or constant pin assumptions). -/
def SubAssumeMergeOk {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sys : HierSystem k ifaces)
    (subPart : (s : Fin k) → SecPartition (sys.subs s)) : Prop :=
  ∀ (s : Fin k) (inp0 inp1 : Bits (ifaces s).nIn)
    (st0 st1 : Bits (sys.subs s).nReg) (mask : Fin (ifaces s).nIn → Bool),
    (sys.subs s).assume (Bits.cast (sys.subInOk s).symm inp0) st0 →
    (sys.subs s).assume (Bits.cast (sys.subInOk s).symm inp1) st1 →
    (subPart s).pubAssume (Bits.cast (sys.subInOk s).symm inp0) st0 →
    (subPart s).pubAssume (Bits.cast (sys.subInOk s).symm inp1) st1 →
    (∀ i, (subPart s).pubPI (i.cast (sys.subInOk s).symm) = false → mask i = false) →
    (sys.subs s).assume (Bits.cast (sys.subInOk s).symm (maskMerge mask inp0 inp1)) st1 ∧
    (subPart s).pubAssume (Bits.cast (sys.subInOk s).symm (maskMerge mask inp0 inp1)) st1

private theorem readPacked_glue' {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : Bits gN)
    (sSt : (s : Fin k) → Bits (f s)) (m : Nat) (hm : m ≤ k)
    (i : Fin gN) (hi : i.val < gN + prefixSum f m) :
    readPacked f gN gSt sSt m hm i.val hi = gSt i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold readPacked
    have hlt : i.val < gN + prefixSum f m := by omega
    rw [dite_eq_left hlt]
    exact ih (Nat.le_of_lt hm) hlt

private theorem bits_fin_congr {n : Nat} {f : Fin n → Nat} (v : (s : Fin n) → Bits (f s))
    {s1 s2 : Fin n} (hs : s1 = s2) (i1 : Fin (f s1)) (i2 : Fin (f s2))
    (hi : i1.val = i2.val) : v s1 i1 = v s2 i2 := by
  subst hs; exact congrArg (v s1) (Fin.ext hi)

private theorem readPacked_sub' {k : Nat} (f : Fin k → Nat) (gN : Nat) (gSt : Bits gN)
    (sSt : (s : Fin k) → Bits (f s)) (m : Nat) (hm : m ≤ k)
    (s : Fin k) (hs : s.val < m) (j : Fin (f s))
    (hj : gN + prefixSum f s.val + j.val < gN + prefixSum f m) :
    readPacked f gN gSt sSt m hm (gN + prefixSum f s.val + j.val) hj = sSt s j := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold readPacked
    by_cases hsm : s.val < m
    · have h1 : prefixSum f s.val + j.val < prefixSum f (s.val + 1) := by
        rw [prefixSum_succ_lt f s.isLt]; simp only [Fin.eta]; exact Nat.add_lt_add_left j.isLt _
      have h2 : prefixSum f (s.val + 1) ≤ prefixSum f m := prefixSum_mono f hsm
      have hlt : gN + prefixSum f s.val + j.val < gN + prefixSum f m := by omega
      rw [dite_eq_left hlt]
      exact ih (Nat.le_of_lt hm) hsm hlt
    · have hEq : s.val = m := by omega
      have hge : ¬ (gN + prefixSum f s.val + j.val < gN + prefixSum f m) := by
        rw [hEq]; omega
      rw [dite_eq_right hge]
      exact bits_fin_congr sSt (Fin.ext hEq.symm) _ j (by dsimp; rw [hEq]; omega)

theorem agreeOn_packState_iff {k : Nat} (f : Fin k → Nat) (gN : Nat)
    (gMask : Fin gN → Bool) (sMask : (s : Fin k) → Fin (f s) → Bool)
    (st0 st1 : Bits (gN + prefixSum f k)) :
    AgreeOn (packState f gN gMask sMask) st0 st1 ↔
      AgreeOn gMask (unpackGlue f gN st0) (unpackGlue f gN st1) ∧
      ∀ s : Fin k, AgreeOn (sMask s) (unpackSub f gN st0 s) (unpackSub f gN st1 s) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun s j hj => ?_⟩
    · have hp := h ⟨i.val, by omega⟩
      dsimp only [packState] at hp
      rw [readPacked_glue'] at hp
      exact hp hi
    · have hlt := prefixSum_slot_lt f s j.isLt
      have hp := h ⟨gN + prefixSum f s.val + j.val, by omega⟩
      dsimp only [packState] at hp
      rw [readPacked_sub' f gN gMask sMask k (Nat.le_refl k) s s.isLt j] at hp
      exact hp hj
  · rintro ⟨hg, hs⟩ idx hIdx
    have hMain : ∀ m (hm : m ≤ k) (hBound : idx.val < gN + prefixSum f m),
        readPacked f gN gMask sMask m hm idx.val hBound = true → st0 idx = st1 idx := by
      intro m
      induction m with
      | zero =>
        intro hm hBound hRd
        have hgIdx : gMask ⟨idx.val, by simpa [prefixSum] using hBound⟩ = true := hRd
        exact hg ⟨idx.val, by simpa [prefixSum] using hBound⟩ hgIdx
      | succ m ih =>
        intro hm hBound hRd
        unfold readPacked at hRd
        by_cases hlt : idx.val < gN + prefixSum f m
        · rw [dite_eq_left hlt] at hRd
          exact ih (Nat.le_of_lt hm) hlt hRd
        · rw [dite_eq_right hlt] at hRd
          have hSub := hs ⟨m, hm⟩ ⟨idx.val - (gN + prefixSum f m), by
            have hps := prefixSum_succ_lt f hm; omega⟩ hRd
          dsimp only [unpackSub] at hSub
          have hFin : (⟨gN + prefixSum f m + (idx.val - (gN + prefixSum f m)),
              by have hps := prefixSum_succ_lt f hm; omega⟩ : Fin (gN + prefixSum f k)) = idx :=
            Fin.ext (by dsimp; omega)
          rw [← hFin]; exact hSub
    exact hMain k (Nat.le_refl k) idx.isLt hIdx

private theorem strong_nat_ind' (P : Nat → Prop)
    (h : ∀ n, (∀ m < n, P m) → P n) (n : Nat) : P n := by
  have hall : ∀ k m, m ≤ k → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact h m (fun _ hlt => by omega)
    | succ k ih => intro m hm; exact h m (fun j hj => ih j (by omega))
  exact hall n n (Nat.le_refl n)

private theorem hier_ports_nonInterf {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sys : HierSystem k ifaces)
    (gluePart : GlueSecPartition sys.glue)
    (subPart : (s : Fin k) → SecPartition (sys.subs s))
    (ifacePubIn : (s : Fin k) → Fin (ifaces s).nIn → Bool)
    (ifaceObsOut : (s : Fin k) → Fin (ifaces s).nOut → Bool)
    (hSubPubIn : ∀ s i, (subPart s).pubPI i = ifacePubIn s (i.cast (sys.subInOk s)))
    (hSubObsOut : ∀ s j, (subPart s).obsPO j = ifaceObsOut s (j.cast (sys.subOutOk s)))
    (Inv_glue : Bits sys.glue.nReg → Bits sys.glue.nReg → Prop)
    (subInv : (s : Fin k) → Bits (sys.subs s).nReg → Bits (sys.subs s).nReg → Prop)
    (hGlue : GlueStepNonInterf sys.glue gluePart ifacePubIn ifaceObsOut Inv_glue)
    (hSubs : ∀ s, SelfCompStepHolds (sys.subs s) (subPart s) (subInv s))
    (hMerge : SubAssumeMergeOk sys subPart)
    (inp0 inp1 : Bits sys.glue.nIn)
    (gSt0 gSt1 : Bits sys.glue.nReg)
    (sSt0 sSt1 : (s : Fin k) → Bits (sys.subs s).nReg)
    (hPI : AgreeOn gluePart.pubPI inp0 inp1)
    (hGReg : AgreeOn gluePart.pubReg gSt0 gSt1)
    (hSReg : ∀ s, AgreeOn (subPart s).pubReg (sSt0 s) (sSt1 s))
    (hGA0 : sys.glue.assume inp0 gSt0) (hGA1 : sys.glue.assume inp1 gSt1)
    (hGP0 : gluePart.pubAssume inp0 gSt0) (hGP1 : gluePart.pubAssume inp1 gSt1)
    (hSA0 : ∀ s, (sys.subs s).assume (Bits.cast (sys.subInOk s).symm
      (sysSubIn sys inp0 gSt0 sSt0 s)) (sSt0 s))
    (hSA1 : ∀ s, (sys.subs s).assume (Bits.cast (sys.subInOk s).symm
      (sysSubIn sys inp1 gSt1 sSt1 s)) (sSt1 s))
    (hSP0 : ∀ s, (subPart s).pubAssume (Bits.cast (sys.subInOk s).symm
      (sysSubIn sys inp0 gSt0 sSt0 s)) (sSt0 s))
    (hSP1 : ∀ s, (subPart s).pubAssume (Bits.cast (sys.subInOk s).symm
      (sysSubIn sys inp1 gSt1 sSt1 s)) (sSt1 s))
    (hGInv : Inv_glue gSt0 gSt1) (hSInv : ∀ s, subInv s (sSt0 s) (sSt1 s)) :
    (∀ s, AgreeOn (ifacePubIn s) (sysSubIn sys inp0 gSt0 sSt0 s)
      (sysSubIn sys inp1 gSt1 sSt1 s)) ∧
    (∀ s, AgreeOn (ifaceObsOut s) (sysSubOut sys inp0 gSt0 sSt0 s)
      (sysSubOut sys inp1 gSt1 sSt1 s)) := by
  have hMain : ∀ n : Nat, ∀ p : Port k ifaces, sys.rank p ≤ n →
      match p with
      | .subIn s i => ifacePubIn s i = true →
          sysSubIn sys inp0 gSt0 sSt0 s i = sysSubIn sys inp1 gSt1 sSt1 s i
      | .subOut s j => ifaceObsOut s j = true →
          sysSubOut sys inp0 gSt0 sSt0 s j = sysSubOut sys inp1 gSt1 sSt1 s j := by
    intro n
    induction n using strong_nat_ind' with
    | h n ih =>
      intro p hp
      cases p with
      | subIn s' i =>
        intro hiPub
        rw [sysSubIn_eq, sysSubIn_eq]
        let out0 := fun s j => if sys.glueDep s' i s j then
          sysSubOut sys inp0 gSt0 sSt0 s j else false
        let out1 := fun s j => if sys.glueDep s' i s j then
          sysSubOut sys inp1 gSt1 sSt1 s j else false
        have hG0 : sys.glue.subInFn inp0 gSt0 (sysSubOut sys inp0 gSt0 sSt0) s' i =
            sys.glue.subInFn inp0 gSt0 out0 s' i := by
          apply sys.glueRespects; intro s j hj; simp [out0, hj]
        have hG1 : sys.glue.subInFn inp1 gSt1 (sysSubOut sys inp1 gSt1 sSt1) s' i =
            sys.glue.subInFn inp1 gSt1 out1 s' i := by
          apply sys.glueRespects; intro s j hj; simp [out1, hj]
        have hOutAgree : ∀ s, AgreeOn (ifaceObsOut s) (out0 s) (out1 s) := by
          intro s j hjObs
          dsimp only [out0, out1]
          by_cases hjDep : sys.glueDep s' i s j = true
          · rw [ite_eq_left hjDep, ite_eq_left hjDep]
            have hr := sys.acyclic (.subOut s j) (.subIn s' i) (.glue hjDep)
            exact ih (sys.rank (.subOut s j)) (by omega) (.subOut s j) (Nat.le_refl _) hjObs
          · rw [ite_eq_right hjDep, ite_eq_right hjDep]
        rw [hG0, hG1]
        exact (hGlue inp0 inp1 gSt0 gSt1 out0 out1 hPI hGReg hOutAgree
          hGA0 hGA1 hGP0 hGP1 hGInv).2.2.2 s' i hiPub
      | subOut s j =>
        intro hjObs
        rw [sysSubOut_eq, sysSubOut_eq]
        let in0s := sysSubIn sys inp0 gSt0 sSt0 s
        let in1s := sysSubIn sys inp1 gSt1 sSt1 s
        let mask : Fin (ifaces s).nIn → Bool := fun i => ifacePubIn s i && !(sys.subDep s j i)
        let in1' := maskMerge mask in0s in1s
        have hResp1 : (sys.subs s).outFn (Bits.cast (sys.subInOk s).symm in1s) (sSt1 s)
              (j.cast (sys.subOutOk s).symm) =
            (sys.subs s).outFn (Bits.cast (sys.subInOk s).symm in1') (sSt1 s)
              (j.cast (sys.subOutOk s).symm) := by
          apply sys.subRespects; intro i hiDep
          simp [in1', maskMerge, mask, hiDep]
        have hAgreeIn : AgreeOn (subPart s).pubPI
            (Bits.cast (sys.subInOk s).symm in0s)
            (Bits.cast (sys.subInOk s).symm in1') := by
          intro i' hiPub'
          have hiPub : ifacePubIn s (i'.cast (sys.subInOk s)) = true := by
            rw [← hSubPubIn s i']; exact hiPub'
          dsimp only [Bits.cast, in1', maskMerge, mask]
          by_cases hiDep : sys.subDep s j (i'.cast (sys.subInOk s)) = true
          · simp only [hiPub, hiDep, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            have hr := sys.acyclic (.subIn s (i'.cast (sys.subInOk s))) (.subOut s j)
              (.sub hiDep)
            exact ih (sys.rank (.subIn s (i'.cast (sys.subInOk s)))) (by omega)
              (.subIn s (i'.cast (sys.subInOk s))) (Nat.le_refl _) hiPub
          · simp [hiPub, hiDep]
        have hMaskOk : ∀ i, (subPart s).pubPI (i.cast (sys.subInOk s).symm) = false →
            mask i = false := by
          intro i hiPriv
          have : ifacePubIn s i = false := by
            have := hSubPubIn s (i.cast (sys.subInOk s).symm)
            simpa [hiPriv] using this.symm
          simp [mask, this]
        have hM := hMerge s in0s in1s (sSt0 s) (sSt1 s) mask
          (hSA0 s) (hSA1 s) (hSP0 s) (hSP1 s) hMaskOk
        have hStep := hSubs s (Bits.cast (sys.subInOk s).symm in0s)
          (Bits.cast (sys.subInOk s).symm in1') (sSt0 s) (sSt1 s)
          hAgreeIn (hSReg s) (hSA0 s) hM.1 (hSP0 s) hM.2 (hSInv s)
        have hjSub : (subPart s).obsPO (j.cast (sys.subOutOk s).symm) = true := by
          rw [hSubObsOut]; simpa using hjObs
        rw [hResp1]
        exact hStep.1 (j.cast (sys.subOutOk s).symm) hjSub
  exact ⟨fun s i hi => hMain (sys.rank (.subIn s i)) (.subIn s i) (Nat.le_refl _) hi,
         fun s j hj => hMain (sys.rank (.subOut s j)) (.subOut s j) (Nat.le_refl _) hj⟩

/-- 1-step compositional noninterference theorem on `composeCircuit sys`. -/
theorem nonInterference_compose_step {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sys : HierSystem k ifaces)
    (gluePart : GlueSecPartition sys.glue)
    (subPart : (s : Fin k) → SecPartition (sys.subs s))
    (ifacePubIn : (s : Fin k) → Fin (ifaces s).nIn → Bool)
    (ifaceObsOut : (s : Fin k) → Fin (ifaces s).nOut → Bool)
    (hSubPubIn : ∀ s i, (subPart s).pubPI i = ifacePubIn s (i.cast (sys.subInOk s)))
    (hSubObsOut : ∀ s j, (subPart s).obsPO j = ifaceObsOut s (j.cast (sys.subOutOk s)))
    (Inv_glue : Bits sys.glue.nReg → Bits sys.glue.nReg → Prop)
    (subInv : (s : Fin k) → Bits (sys.subs s).nReg → Bits (sys.subs s).nReg → Prop)
    (hGlue : GlueStepNonInterf sys.glue gluePart ifacePubIn ifaceObsOut Inv_glue)
    (hSubs : ∀ s, SelfCompStepHolds (sys.subs s) (subPart s) (subInv s))
    (hMerge : SubAssumeMergeOk sys subPart) :
    SelfCompStepHolds (composeCircuit sys) (composeSecPartition sys gluePart subPart)
      (ProdStateRel sys sys Inv_glue subInv) := by
  intro inp0 inp1 st0 st1 hPI hReg hA0 hA1 hP0 hP1 hInv
  dsimp only [composeCircuit, composeSecPartition] at hA0 hA1 hP0 hP1 ⊢
  let f := fun s => (sys.subs s).nReg
  let gSt0 := unpackGlue f sys.glue.nReg st0
  let sSt0 := unpackSub f sys.glue.nReg st0
  let gSt1 := unpackGlue f sys.glue.nReg st1
  let sSt1 := unpackSub f sys.glue.nReg st1
  have hRegUn := (agreeOn_packState_iff f sys.glue.nReg gluePart.pubReg
    (fun s => (subPart s).pubReg) st0 st1).mp hReg
  have hPorts := hier_ports_nonInterf sys gluePart subPart ifacePubIn ifaceObsOut
    hSubPubIn hSubObsOut Inv_glue subInv hGlue hSubs hMerge inp0 inp1 gSt0 gSt1 sSt0 sSt1
    hPI hRegUn.1 hRegUn.2 hA0.1 hA1.1 hP0.1 hP1.1 hA0.2 hA1.2 hP0.2 hP1.2 hInv.1 hInv.2
  have hg := hGlue inp0 inp1 gSt0 gSt1 (sysSubOut sys inp0 gSt0 sSt0)
    (sysSubOut sys inp1 gSt1 sSt1) hPI hRegUn.1 hPorts.2 hA0.1 hA1.1 hP0.1 hP1.1 hInv.1
  have hSubSteps : ∀ s : Fin k,
      AgreeOn (subPart s).pubReg
        ((sys.subs s).nextState (Bits.cast (sys.subInOk s).symm
          (sysSubIn sys inp0 gSt0 sSt0 s)) (sSt0 s))
        ((sys.subs s).nextState (Bits.cast (sys.subInOk s).symm
          (sysSubIn sys inp1 gSt1 sSt1 s)) (sSt1 s)) ∧
      subInv s
        ((sys.subs s).nextState (Bits.cast (sys.subInOk s).symm
          (sysSubIn sys inp0 gSt0 sSt0 s)) (sSt0 s))
        ((sys.subs s).nextState (Bits.cast (sys.subInOk s).symm
          (sysSubIn sys inp1 gSt1 sSt1 s)) (sSt1 s)) := by
    intro s
    have hInAgree : AgreeOn (subPart s).pubPI
        (Bits.cast (sys.subInOk s).symm (sysSubIn sys inp0 gSt0 sSt0 s))
        (Bits.cast (sys.subInOk s).symm (sysSubIn sys inp1 gSt1 sSt1 s)) := by
      intro i hi
      rw [hSubPubIn] at hi
      exact hPorts.1 s (i.cast (sys.subInOk s)) hi
    have hs := hSubs s _ _ (sSt0 s) (sSt1 s) hInAgree (hRegUn.2 s)
      (hA0.2 s) (hA1.2 s) (hP0.2 s) (hP1.2 s) (hInv.2 s)
    exact ⟨hs.2.1, hs.2.2⟩
  refine ⟨hg.1, ?_, ?_⟩
  · rw [agreeOn_packState_iff]
    simp only [unpackGlue_packState, unpackSub_packState]
    exact ⟨hg.2.1, fun s => (hSubSteps s).1⟩
  · refine ⟨?_, fun s => ?_⟩
    · simp only [unpackGlue_packState]
      exact hg.2.2.1
    · simp only [unpackSub_packState]
      exact (hSubSteps s).2

/-- Compositional noninterference preservation theorem: if each submodule is noninterfering,
the glue circuit is noninterfering treating observable submodule outputs as public inputs,
and the port dependency graph is acyclic, then the composed `HierSystem` satisfies
unbounded `TraceNonInterferenceWithInv`. -/
theorem nonInterference_compose {k : Nat} {ifaces : Fin k → BlackboxIface}
    (sys : HierSystem k ifaces)
    (gluePart : GlueSecPartition sys.glue)
    (subPart : (s : Fin k) → SecPartition (sys.subs s))
    (ifacePubIn : (s : Fin k) → Fin (ifaces s).nIn → Bool)
    (ifaceObsOut : (s : Fin k) → Fin (ifaces s).nOut → Bool)
    (hSubPubIn : ∀ s i, (subPart s).pubPI i = ifacePubIn s (i.cast (sys.subInOk s)))
    (hSubObsOut : ∀ s j, (subPart s).obsPO j = ifaceObsOut s (j.cast (sys.subOutOk s)))
    (Inv_glue : Bits sys.glue.nReg → Bits sys.glue.nReg → Prop)
    (subInv : (s : Fin k) → Bits (sys.subs s).nReg → Bits (sys.subs s).nReg → Prop)
    (hGlue : GlueStepNonInterf sys.glue gluePart ifacePubIn ifaceObsOut Inv_glue)
    (hSubs : ∀ s, SelfCompStepHolds (sys.subs s) (subPart s) (subInv s))
    (hMerge : SubAssumeMergeOk sys subPart) :
    TraceNonInterferenceWithInv (composeCircuit sys)
      (composeSecPartition sys gluePart subPart)
      (ProdStateRel sys sys Inv_glue subInv) :=
  selfCompStep_with_invariant (ProdStateRel sys sys Inv_glue subInv)
    (nonInterference_compose_step sys gluePart subPart ifacePubIn ifaceObsOut
      hSubPubIn hSubObsOut Inv_glue subInv hGlue hSubs hMerge)

end

end LeanQbe.T.Examples.Cec.Seq
