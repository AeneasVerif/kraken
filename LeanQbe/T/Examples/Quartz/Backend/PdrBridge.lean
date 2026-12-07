/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.SelfComp
public import LeanQbe.T.Examples.Cec.IndInv.Model
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.BitblastLemmas
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge

/-!
# Unbounded Safety (`Cec.IndInv`) & Self-Composition Noninterference (`Cec.Seq.SelfComp`) Bridge
  (`Quartz.Backend.PdrBridge`)

Pure `<= std3` (`0` Kissat / C0-proof / arch imports, `0` custom axioms) theorem bridges
connecting `WordModule` directly to:
1. **Unbounded IC3/PDR Inductive-Invariant Safety (`Cec.IndInv.Model`):**
   - `wordSeq_badReachableAt_iff`, `wordSeq_safe_of_aig19Safe`: exact reachability & safety
     correspondence between `Aiger19` and `WordModule` on `badSlots`.
   - `wordSeq_safe_of_indInv_sem`, `wordSeq_safe_of_indInv_miterEquiv`, `wordSeq_safe_of_indInv`,
     `wordSeq_safe_of_indInv_cecAccept`: lifting `indInv_implies_forall_trace_safe` and
     `indInvProb_miterEquiv_implies_safe` directly to `WordModule.Safe` (`∀ k s0 tr, ...`).
2. **2-Copy Self-Composition Hardware Noninterference (`Cec.Seq.SelfComp`):**
   - `wordToSeqAig`: canonical `SeqAig (m.toSeqCircuit []) p` built from `compileWordToAigSeq`.
   - `wordSeq_nonInterference_of_miterEquiv`, `wordSeq_nonInterference_of_fraig`,
     `wordSeq_nonInterference_with_inv`: lifting `selfCompMiter_implies_traceNonInterference` and
     `selfCompMiter_with_invariant` directly to `WordModule`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv

@[expose] public section

/-! ## 1. Decidable `IndInv.Wf` & `CecProb` Well-Formedness Checkers -/

/-- Decidable check for `IndInv.Wf L inv` (every literal names a latch `< L`). -/
def checkIndInvWf (L : Nat) (inv : IndInv) : Bool :=
  inv.clauses.all fun cl => cl.all fun l => decide ((l >>> 1).toNat < L)

/-- Package a `CecMiter` as a `CecProb` for `verifyCecFraig` / `CEC2` checking. -/
def cecProbOfMiter (cm : CecMiter) : CecProb where
  orig := cm.orig
  outs := cm.outs

/-- Decidable `ProbWf` checker for an arbitrary `CecProb`. -/
def checkCecProbWf (p : CecProb) : Bool :=
  checkAigWf p.orig &&
  decide (p.orig.A + 1 + p.orig.nodes.size < cecMaxNodes) &&
  decide (1 ≤ p.outs.length) && decide (p.outs.length ≤ cecMaxOut) &&
  p.outs.all fun q =>
    decide ((q.1 >>> 1).toNat < p.orig.A + 1 + p.orig.nodes.size) &&
    decide ((q.2 >>> 1).toNat < p.orig.A + 1 + p.orig.nodes.size)

end

public section

/-! ## 2. `WordModule` ↔ `Aiger19` Safety & `Cec.IndInv.Model` Bridges -/

theorem checkIndInvWf_sound {L : Nat} {inv : IndInv} (h : checkIndInvWf L inv = true) :
    inv.Wf L := by
  unfold checkIndInvWf IndInv.Wf at *
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem probWf_of_checkCecProbWf {p : CecProb} (h : checkCecProbWf p = true) : ProbWf p := by
  simp only [checkCecProbWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hwf, hbd⟩, hne⟩, hle⟩, houts⟩
  exact ⟨aigWf_of_checkAigWf hwf, hbd, hne, hle, houts⟩

private theorem stateAt_eq_of_circuit_eq {c1 c2 : SeqCircuit} (hc : c1 = c2)
    (s0 : Bits c1.nReg) (tr : Nat → Bits c1.nIn) (k : Nat) :
    Cec.Seq.stateAt c1 s0 tr k =
      Bits.cast (congrArg SeqCircuit.nReg hc).symm
        (Cec.Seq.stateAt c2 (Bits.cast (congrArg SeqCircuit.nReg hc) s0)
          (fun t => Bits.cast (congrArg SeqCircuit.nIn hc) (tr t)) k) := by
  subst hc
  simp [Bits.cast_rfl]

/-- Exact reachability correspondence between `h.BadReachableAt prop k` on compiled `Aiger19` and
`m.BadReachableAt prop k` on `WordModule` for any `prop < m.badSlots.size`. -/
theorem wordSeq_badReachableAt_iff {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {h : Aiger19} (hc : compileWordToAig19 m = some h)
    {prop : Nat} (hprop : prop < m.badSlots.size) (k : Nat) :
    h.BadReachableAt prop k ↔ m.BadReachableAt prop k := by
  obtain ⟨_, hcons0, hbadSz, hI, hL, _, hcirc, _, hbadEv⟩ := compileWordToAig19_sound m hwf hc
  have hlr : h.base.latchReset = m.latchReset :=
    (compileWordToAigSeq_sound m hwf (compileWordToAig19_base m hc)).2.2.2.2.1
  have hbadNe : h.bad.size ≠ 0 := by omega
  have hbadLitsEq : h.badLits = h.bad := by simp [Aiger19.badLits, hbadNe]
  have hpropH : prop < h.badLits.size := by rw [hbadLitsEq, hbadSz]; exact hprop
  have hcirc0 := hcirc []
  constructor
  · rintro ⟨_, s0, tr, hInit0, _, hEvBad⟩
    let s0Bv : BitVecs Reg := unpackBits (Bits.cast hL s0)
    let trBv : Nat → BitVecs In := fun t => unpackBits (Bits.cast hI (tr t))
    have hs0Pack : packBits s0Bv = Bits.cast hL s0 := packBits_unpackBits _
    have htrPack : ∀ t, packBits (trBv t) = Bits.cast hI (tr t) :=
      fun _ => packBits_unpackBits _
    have hInitBv : m.initOk s0Bv := by
      intro i
      have hi := hInit0 (i.cast hL.symm)
      dsimp only [AigerSeq.toSeqCircuit, WordModule.initOk, latchResetsMatch, Fin.val_cast] at hi ⊢
      rw [hlr] at hi
      rw [hs0Pack]
      cases hr : m.latchReset.getD i.val .undef
      · rw [hr] at hi; simpa only [Bits.cast] using hi
      · rw [hr] at hi; simpa only [Bits.cast] using hi
      · trivial
    have hStEq : Cec.Seq.stateAt h.base.toSeqCircuit s0 tr k =
        Bits.cast hL.symm (packBits (m.stateAt s0Bv trBv k)) := by
      rw [stateAt_eq_of_circuit_eq hcirc0 s0 tr k]
      have htrFn : (fun t => Bits.cast (congrArg SeqCircuit.nIn hcirc0) (tr t)) =
          (fun t => packBits (trBv t)) := by
        funext t; rw [htrPack t]; rfl
      have hs0Fn : Bits.cast (congrArg SeqCircuit.nReg hcirc0) s0 = packBits s0Bv := by
        rw [hs0Pack]; rfl
      rw [htrFn, hs0Fn, m.toSeqCircuit_stateAt]
      rfl
    have hInEq : tr k = Bits.cast hI.symm (packBits (trBv k)) := by
      rw [htrPack k]; funext _; rfl
    refine ⟨hprop, s0Bv, trBv, hInitBv, ?_⟩
    unfold WordModule.badAt
    rw [← hbadEv prop hprop (trBv k) (m.stateAt s0Bv trBv k), ← hInEq, ← hStEq]
    simpa [hbadLitsEq] using hEvBad
  · rintro ⟨_, s0Bv, trBv, hInitBv, hBadAt⟩
    let s0 : Bits h.base.L := Bits.cast hL.symm (packBits s0Bv)
    let tr : Nat → Bits h.base.I := fun t => Bits.cast hI.symm (packBits (trBv t))
    have hInit0 : (h.base.toSeqCircuit []).initOk s0 := by
      intro i
      have hi := hInitBv (i.cast hL)
      dsimp only [AigerSeq.toSeqCircuit, WordModule.initOk, latchResetsMatch, Fin.val_cast] at hi ⊢
      rw [hlr]
      cases hr : m.latchReset.getD i.val .undef
      · rw [hr] at hi; simpa only [s0, Bits.cast] using hi
      · rw [hr] at hi; simpa only [s0, Bits.cast] using hi
      · trivial
    have hConsTr : ∀ t ≤ k, ∀ c ∈ h.cons.toList,
        h.base.evalLit (tr t) (Cec.Seq.stateAt h.base.toSeqCircuit s0 tr t) c = true := by
      intro _ _ c hcMem
      have hlen : h.cons.toList.length = 0 := by simp [hcons0]
      rw [List.eq_nil_of_length_eq_zero hlen] at hcMem
      cases hcMem
    have hStEq : Cec.Seq.stateAt h.base.toSeqCircuit s0 tr k =
        Bits.cast hL.symm (packBits (m.stateAt s0Bv trBv k)) := by
      rw [stateAt_eq_of_circuit_eq hcirc0 s0 tr k]
      have htrFn : (fun t => Bits.cast (congrArg SeqCircuit.nIn hcirc0) (tr t)) =
          (fun t => packBits (trBv t)) := by
        funext _; funext _; rfl
      have hs0Fn : Bits.cast (congrArg SeqCircuit.nReg hcirc0) s0 = packBits s0Bv := by
        funext _; rfl
      rw [htrFn, hs0Fn, m.toSeqCircuit_stateAt]
      rfl
    refine ⟨hpropH, s0, tr, hInit0, hConsTr, ?_⟩
    rw [hStEq]
    have hev := hbadEv prop hprop (trBv k) (m.stateAt s0Bv trBv k)
    simpa [hbadLitsEq, tr, WordModule.badAt, hev] using hBadAt

/-- Lift `Aiger19.Safe prop` on `compileWordToAig19 m` directly to `WordModule.Safe m prop`. -/
theorem wordSeq_safe_of_aig19Safe {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {h : Aiger19} (hc : compileWordToAig19 m = some h)
    {prop : Nat} (hprop : prop < m.badSlots.size)
    (hsafe : h.Safe prop) :
    m.Safe prop := by
  intro k s0 tr hInit
  cases hbad : m.badAt prop s0 tr k
  · rfl
  · exfalso
    have hReachM : m.BadReachableAt prop k := ⟨hprop, s0, tr, hInit, hbad⟩
    have hReachH := (wordSeq_badReachableAt_iff m hwf hc hprop k).mpr hReachM
    exact hsafe k hReachH

/-- Semantic inductive-invariant safety bridge (`indInv_implies_forall_trace_safe` → `m.Safe`). -/
theorem wordSeq_safe_of_indInv_sem {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {h : Aiger19} (hc : compileWordToAig19 m = some h)
    {inv : IndInv} (hprop : inv.prop < m.badSlots.size)
    (hInit : IndInvInit h inv) (hCons : IndInvConsec h inv) (hSafe : IndInvSafety h inv) :
    m.Safe inv.prop := by
  have hForall := indInv_implies_forall_trace_safe hInit hCons hSafe
  refine wordSeq_safe_of_aig19Safe m hwf hc hprop fun k hReach => ?_
  rcases hReach with ⟨hPropH, s0, tr, hInit0, hConsTr, hBad⟩
  have hFalse := hForall k hPropH s0 tr hInit0 hConsTr
  rw [hBad] at hFalse
  cases hFalse

/-- `MiterEquiv` inductive-invariant safety bridge (`indInvProb_miterEquiv_implies_safe` →
`m.Safe`). -/
theorem wordSeq_safe_of_indInv_miterEquiv {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {h : Aiger19} (hc : compileWordToAig19 m = some h)
    {inv : IndInv} (hInvWf : inv.Wf h.base.L) (hprop : inv.prop < m.badSlots.size)
    {p : CecProb} (hp : indInvProb h inv = some p) (hmeq : MiterEquiv p.toMiter) :
    m.Safe inv.prop := by
  have h19Wf := (compileWordToAig19_sound m hwf hc).1
  have hSafe19 := IndInv.indInvProb_miterEquiv_implies_safe h19Wf hInvWf hp hmeq
  exact wordSeq_safe_of_aig19Safe m hwf hc hprop hSafe19

/-- Zero-axiom (`<= std3`) unbounded sequential safety theorem for `WordModule`:
verifying `indInvProb h inv = some p` with `BvFraigVerify.verifyCecFraig` proves `m.Safe inv.prop`
(`∀ k s0 tr, m.initOk s0 → m.badAt inv.prop s0 tr k = false`). -/
theorem wordSeq_safe_of_indInv {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {h : Aiger19} (hc : compileWordToAig19 m = some h)
    {inv : IndInv} (hInvChk : checkIndInvWf h.base.L inv = true)
    (hprop : inv.prop < m.badSlots.size)
    {p : CecProb} (hp : indInvProb h inv = some p)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel p steps = true) :
    m.Safe inv.prop := by
  have h19Wf := (compileWordToAig19_sound m hwf hc).1
  have hInvWf := checkIndInvWf_sound hInvChk
  have hpWf := IndInv.indInvProb_wf h19Wf hInvWf hp
  have hmeq := verifyCecFraig_sound hpWf hver
  exact wordSeq_safe_of_indInv_miterEquiv m hwf hc hInvWf hprop hp hmeq

/-- `CEC2` / `INV1` wire-certificate safety bridge: eliminates `parseIndInv` and `parseCecProb` to
deliver `m.Safe inv.prop` from any verified `CEC2` checker acceptance. -/
theorem wordSeq_safe_of_indInv_cecAccept {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {h : Aiger19} (hc : compileWordToAig19 m = some h)
    {invBs : List UInt8} {inv : IndInv}
    (hparseInv : parseIndInv invBs h.base.L = some inv)
    (hprop : inv.prop < m.badSlots.size)
    {p : CecProb} (hp : indInvProb h inv = some p)
    {probBs : List UInt8} (henc : probBs = encodeCecProbOf p)
    (hcec : ∃ p' : CecProb, parseCecProb probBs = some p' ∧ MiterEquiv p'.toMiter) :
    m.Safe inv.prop := by
  have h19Wf := (compileWordToAig19_sound m hwf hc).1
  have hInvWf := parseIndInv_wf hparseInv
  have hpWf := IndInv.indInvProb_wf h19Wf hInvWf hp
  obtain ⟨p', hp', hmeq⟩ := hcec
  rw [henc, parseCecProb_encodeCecProbOf hpWf, Option.some.injEq] at hp'
  subst hp'
  exact wordSeq_safe_of_indInv_miterEquiv m hwf hc hInvWf hprop hp hmeq

/-! ## 3. Helper Lemmas for `Cec.Seq.SelfComp` `SeqAig` Realization -/

theorem wordSeqAig_wf {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g) :
    g.toAig.Wf :=
  AigerSeq.toAig_wf (compileWordToAigSeq_sound m hwf hc).1

theorem wordSeqAig_atoms_ok {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g) :
    g.toAig.A = (m.toSeqCircuit []).nIn + (m.toSeqCircuit []).nReg := by
  obtain ⟨_, hI, hL, _, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  simp [AigerSeq.toAig, WordModule.toSeqCircuit, hI, hL]

theorem wordSeqAig_outLits_wf {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (j : Fin (m.toSeqCircuit []).nOut) :
    (g.outs.getD j.val 0 >>> 1).toNat < g.toAig.A + 1 + g.toAig.nodes.size := by
  obtain ⟨hgWf, _, _, hO, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  have hj : j.val < g.outs.size := by
    rw [hgWf.outs_sz, hO]; exact j.isLt
  have hbd := hgWf.outs_bd j.val hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some, u32_lsr1_toNat]
  simp only [AigerSeq.toAig, hgWf.ands_sz]
  unfold AigerSeq.M at hbd
  omega

theorem wordSeqAig_nextLits_wf {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (i : Fin (m.toSeqCircuit []).nReg) :
    (g.latchNext.getD i.val 0 >>> 1).toNat < g.toAig.A + 1 + g.toAig.nodes.size := by
  obtain ⟨hgWf, _, hL, _, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  have hi : i.val < g.latchNext.size := by
    rw [hgWf.latchNext_sz, hL]; exact i.isLt
  have hbd := hgWf.latchNext_bd i.val hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, u32_lsr1_toNat]
  simp only [AigerSeq.toAig, hgWf.ands_sz]
  unfold AigerSeq.M at hbd
  omega

theorem wordSeqAig_one_wf (g : AigerSeq) :
    ((1 : UInt32) >>> 1).toNat < g.toAig.A + 1 + g.toAig.nodes.size := by
  rw [u32_lsr1_toNat]
  simp only [show (1 : UInt32).toNat / 2 = 0 from rfl]
  omega

private theorem seqEnv_eq_aigEnv_word {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {g : AigerSeq}
    (hI : g.I = In.sum) (hL : g.L = Reg.sum)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg) :
    seqEnv (c := m.toSeqCircuit []) inp st =
      AigerSeq.aigEnv (Bits.cast hI.symm inp) (Bits.cast hL.symm st) := by
  funext n
  unfold seqEnv AigerSeq.aigEnv
  dsimp only [WordModule.toSeqCircuit] at inp st ⊢
  by_cases h1 : 1 ≤ n ∧ n ≤ In.sum
  · have h1' : 1 ≤ n ∧ n ≤ g.I := by omega
    simp only [h1.1, h1.2, h1'.2, and_self, ↓reduceDIte, Bits.cast]
    congr 1
  · have h1' : ¬ (1 ≤ n ∧ n ≤ g.I) := by omega
    simp only [h1, h1', ↓reduceDIte]
    by_cases h2 : In.sum + 1 ≤ n ∧ n ≤ In.sum + Reg.sum
    · have h2' : g.I + 1 ≤ n ∧ n ≤ g.I + g.L := by omega
      simp only [h2.1, h2.2, h2'.1, h2'.2, and_self, ↓reduceDIte, Bits.cast]
      congr 1; ext; dsimp only [Fin.val_cast]; omega
    · have h2' : ¬ (g.I + 1 ≤ n ∧ n ≤ g.I + g.L) := by omega
      simp only [h2, h2', ↓reduceDIte]

theorem wordSeqAig_out_ok {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg)
    (j : Fin (m.toSeqCircuit []).nOut) :
    g.toAig.evalLit (seqEnv (c := m.toSeqCircuit []) inp st) (g.outs.getD j.val 0) =
      (m.toSeqCircuit []).outFn inp st j := by
  obtain ⟨_, hI, hL, _, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  obtain ⟨hI', hL', hO', hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  rw [seqEnv_eq_aigEnv_word m hI hL inp st]
  have hstep := (hev (unpackBits inp) (unpackBits st)).2
  have hj := congrFun hstep (j.cast hO'.symm)
  dsimp only [WordModule.toSeqCircuit] at inp st j ⊢
  rw [packBits_unpackBits, packBits_unpackBits] at hj
  dsimp only [AigerSeq.evalLit, Bits.cast, WordModule.step] at hj ⊢
  have hfin : (j.cast hO'.symm).cast hO' = j := rfl
  rw [hfin] at hj
  simpa only [Fin.val_cast] using hj

theorem wordSeqAig_next_ok {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg)
    (i : Fin (m.toSeqCircuit []).nReg) :
    g.toAig.evalLit (seqEnv (c := m.toSeqCircuit []) inp st) (g.latchNext.getD i.val 0) =
      (m.toSeqCircuit []).nextState inp st i := by
  obtain ⟨_, hI, hL, _, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  obtain ⟨_, hL', _, hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  rw [seqEnv_eq_aigEnv_word m hI hL inp st]
  have hstep := (hev (unpackBits inp) (unpackBits st)).1
  have hi := congrFun hstep (i.cast hL'.symm)
  dsimp only [WordModule.toSeqCircuit] at inp st i ⊢
  rw [packBits_unpackBits, packBits_unpackBits] at hi
  dsimp only [AigerSeq.evalLit, Bits.cast, WordModule.step] at hi ⊢
  have hfin : (i.cast hL'.symm).cast hL' = i := rfl
  rw [hfin] at hi
  simpa only [Fin.val_cast] using hi

theorem wordSeqAig_assume_ok {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (g : AigerSeq)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg) :
    g.toAig.evalLit (seqEnv (c := m.toSeqCircuit []) inp st) 1 = true ↔
      (m.toSeqCircuit []).assume inp st := by
  rw [Aig.evalLit_one]
  exact ⟨(fun _ _ hc => nomatch hc), fun _ => rfl⟩

theorem wordSeqAig_pubAssume_ok {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (g : AigerSeq)
    (p : SecPartition (m.toSeqCircuit []))
    (hpub : ∀ inp st, p.pubAssume inp st)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg) :
    g.toAig.evalLit (seqEnv (c := m.toSeqCircuit []) inp st) 1 = true ↔
      p.pubAssume inp st := by
  rw [Aig.evalLit_one]
  exact ⟨fun _ => hpub inp st, fun _ => rfl⟩

end

@[expose] public section

/-! ## 4. Canonical `SeqAig` Builder (`wordToSeqAig`) -/

/-- Build a `Cec.Seq.SeqAig (m.toSeqCircuit []) p` directly from
`compileWordToAigSeq m = some g`. -/
def wordToSeqAig {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (p : SecPartition (m.toSeqCircuit []))
    (hpub : ∀ inp st, p.pubAssume inp st) :
    SeqAig (m.toSeqCircuit []) p where
  aig := g.toAig
  wf := wordSeqAig_wf m hwf hc
  atoms_ok := wordSeqAig_atoms_ok m hwf hc
  outLits j := g.outs.getD j.val 0
  nextLits i := g.latchNext.getD i.val 0
  assumeLit := 1
  pubAssumeLit := 1
  outLits_wf := wordSeqAig_outLits_wf m hwf hc
  nextLits_wf := wordSeqAig_nextLits_wf m hwf hc
  assumeLit_wf := wordSeqAig_one_wf g
  pubAssumeLit_wf := wordSeqAig_one_wf g
  out_ok inp st j _ _ := wordSeqAig_out_ok m hwf hc inp st j
  next_ok inp st i _ _ := wordSeqAig_next_ok m hwf hc inp st i
  assume_ok := wordSeqAig_assume_ok m g
  pubAssume_ok := wordSeqAig_pubAssume_ok m g p hpub

end

public section

/-! ## 5. Hardware Noninterference Bridges (`Cec.Seq.SelfComp`) -/

/-- Lift `MiterEquiv` on `selfCompMiter (wordToSeqAig ...)` to unbounded `TraceNonInterference`
on `m.toSeqCircuit []` (`selfCompMiter_implies_traceNonInterference`). -/
theorem wordSeq_nonInterference_of_miterEquiv {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (p : SecPartition (m.toSeqCircuit []))
    (hpub : ∀ inp st, p.pubAssume inp st)
    (hBound : 2 * scNodeBound (wordToSeqAig m hwf hc p hpub) 0 < 4294967296)
    (hm : MiterEquiv (selfCompMiter (wordToSeqAig m hwf hc p hpub))) :
    TraceNonInterference (m.toSeqCircuit []) p :=
  selfCompMiter_implies_traceNonInterference (wordToSeqAig m hwf hc p hpub) hBound hm

/-- Zero-axiom (`<= std3`) unbounded hardware noninterference theorem for `WordModule`:
closing `cecProbOfMiter (selfCompMiter (wordToSeqAig ...))` with `BvFraigVerify.verifyCecFraig`
proves `TraceNonInterference (m.toSeqCircuit []) p`! -/
theorem wordSeq_nonInterference_of_fraig {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (p : SecPartition (m.toSeqCircuit []))
    (hpub : ∀ inp st, p.pubAssume inp st)
    (hBound : 2 * scNodeBound (wordToSeqAig m hwf hc p hpub) 0 < 4294967296)
    (hpWf : checkCecProbWf
      (cecProbOfMiter (selfCompMiter (wordToSeqAig m hwf hc p hpub))) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (cecProbOfMiter (selfCompMiter (wordToSeqAig m hwf hc p hpub))) steps = true) :
    TraceNonInterference (m.toSeqCircuit []) p := by
  have hm := verifyCecFraig_sound (probWf_of_checkCecProbWf hpWf) hver
  exact wordSeq_nonInterference_of_miterEquiv m hwf hc p hpub hBound hm

/-- Lift `MiterEquiv` on `selfCompMiterWithInv (wordToSeqAig ...) inv` with a 2-copy `InvAig`
state invariant directly to `TraceNonInterferenceWithInv (m.toSeqCircuit []) p Inv`. -/
theorem wordSeq_nonInterference_with_inv {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (p : SecPartition (m.toSeqCircuit []))
    (hpub : ∀ inp st, p.pubAssume inp st)
    {Inv : Bits (m.toSeqCircuit []).nReg → Bits (m.toSeqCircuit []).nReg → Prop}
    (inv : InvAig (m.toSeqCircuit []) Inv)
    (hBound : 2 * scNodeBound (wordToSeqAig m hwf hc p hpub) inv.aig.nodes.size < 4294967296)
    (hm : MiterEquiv (selfCompMiterWithInv (wordToSeqAig m hwf hc p hpub) inv)) :
    TraceNonInterferenceWithInv (m.toSeqCircuit []) p Inv :=
  selfCompMiter_with_invariant (wordToSeqAig m hwf hc p hpub) inv hBound hm

end

end LeanQbe.T.Examples.Quartz.Backend
