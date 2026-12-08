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
import LeanQbe.T.Examples.Cec.Seq.AigGrind
import LeanQbe.T.Examples.Quartz.Grind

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
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind LeanQbe.T.Examples.Quartz.Grind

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
  simpa [checkIndInvWf, IndInv.Wf] using h

theorem probWf_of_checkCecProbWf {p : CecProb} (h : checkCecProbWf p = true) : ProbWf p := by
  simp only [checkCecProbWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hwf, hbd⟩, hne⟩, hle⟩, houts⟩
  exact ⟨aigWf_of_checkAigWf hwf, hbd, hne, hle, houts⟩

private theorem stateAt_eq_of_circuit_eq {c1 c2 : SeqCircuit} (hc : c1 = c2)
    (s0 : Bits c1.nReg) (tr : Nat → Bits c1.nIn) (k : Nat) :
    Cec.Seq.stateAt c1 s0 tr k =
      Bits.cast (congrArg SeqCircuit.nReg hc).symm
        (Cec.Seq.stateAt c2 (Bits.cast (congrArg SeqCircuit.nReg hc) s0)
          (fun t => Bits.cast (congrArg SeqCircuit.nIn hc) (tr t)) k) := by subst hc; rfl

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
  have hbadLitsEq : h.badLits = h.bad := by simp [Aiger19.badLits, show h.bad.size ≠ 0 by omega]
  have hcirc0 := hcirc []
  have initOk_iff : ∀ s0 : Bits h.base.L,
      (h.base.toSeqCircuit []).initOk s0 ↔ m.initOk (unpackBits (Bits.cast hL s0)) := fun s0 =>
    ⟨fun h0 i => by
      have := h0 (i.cast hL.symm); cases hr : m.latchReset.getD i.val .undef <;>
        simp_all [packBits_unpackBits],
     fun h0 i => by
      have := h0 (i.cast hL); cases hr : m.latchReset.getD i.val .undef <;>
        simp_all [packBits_unpackBits]⟩
  have stateAt_aig_eq : ∀ (s0 : Bits h.base.L) (tr : Nat → Bits h.base.I),
      Cec.Seq.stateAt (h.base.toSeqCircuit []) s0 tr k =
      Bits.cast hL.symm (packBits (m.stateAt (unpackBits (Bits.cast hL s0))
        (fun t => unpackBits (Bits.cast hI (tr t))) k)) := fun s0 tr => by
    rw [stateAt_eq_of_circuit_eq hcirc0 s0 tr k, ← m.toSeqCircuit_stateAt]
    congr 1; congr 1
    · exact (packBits_unpackBits _).symm
    · funext _; exact (packBits_unpackBits _).symm
  constructor
  · rintro ⟨_, s0, tr, hInit0, _, hEvBad⟩
    refine ⟨hprop, _, fun t => unpackBits (Bits.cast hI (tr t)), (initOk_iff s0).mp hInit0, ?_⟩
    rw [WordModule.badAt, ← hbadEv prop hprop, ← stateAt_aig_eq s0 tr]
    have htrK : Bits.cast hI.symm (packBits (unpackBits (Bits.cast hI (tr k)))) = tr k := by
      rw [packBits_unpackBits]; funext _; rfl
    simpa only [htrK, hbadLitsEq] using hEvBad
  · rintro ⟨_, s0Bv, trBv, hInitBv, hBadAt⟩
    let s0 : Bits h.base.L := Bits.cast hL.symm (packBits s0Bv)
    let tr : Nat → Bits h.base.I := fun t => Bits.cast hI.symm (packBits (trBv t))
    have hs0 : unpackBits (Bits.cast hL s0) = s0Bv := by simp [s0, unpackBits_packBits]
    have htr : (fun t => unpackBits (Bits.cast hI (tr t))) = trBv := by
      funext _; simp [tr, unpackBits_packBits]
    refine ⟨by rw [hbadLitsEq, hbadSz]; exact hprop, s0, tr,
      (initOk_iff s0).mpr (hs0.symm ▸ hInitBv), ?_, ?_⟩
    · intro _ _ _ hcMem
      rw [List.eq_nil_of_length_eq_zero (l := h.cons.toList) (by simp [hcons0])] at hcMem
      cases hcMem
    · have hSt := stateAt_aig_eq s0 tr
      rw [hs0, htr] at hSt
      simpa [hSt, hbadLitsEq, tr, WordModule.badAt,
        hbadEv prop hprop (trBv k) (m.stateAt s0Bv trBv k)] using hBadAt

/-- Lift `Aiger19.Safe prop` on `compileWordToAig19 m` directly to `WordModule.Safe m prop`. -/
theorem wordSeq_safe_of_aig19Safe {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {h : Aiger19} (hc : compileWordToAig19 m = some h)
    {prop : Nat} (hprop : prop < m.badSlots.size)
    (hsafe : h.Safe prop) :
    m.Safe prop := fun k s0 tr hInit => by
  cases hbad : m.badAt prop s0 tr k
  · rfl
  · exact False.elim (hsafe k ((wordSeq_badReachableAt_iff m hwf hc hprop k).mpr
      ⟨hprop, s0, tr, hInit, hbad⟩))

/-- Semantic inductive-invariant safety bridge (`indInv_implies_forall_trace_safe` → `m.Safe`). -/
theorem wordSeq_safe_of_indInv_sem {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {h : Aiger19} (hc : compileWordToAig19 m = some h)
    {inv : IndInv} (hprop : inv.prop < m.badSlots.size)
    (hInit : IndInvInit h inv) (hCons : IndInvConsec h inv) (hSafe : IndInvSafety h inv) :
    m.Safe inv.prop :=
  wordSeq_safe_of_aig19Safe m hwf hc hprop fun k ⟨hP, s0, tr, hI0, hC, hB⟩ => by
    rw [indInv_implies_forall_trace_safe hInit hCons hSafe k hP s0 tr hI0 hC] at hB
    cases hB

/-- `MiterEquiv` inductive-invariant safety bridge (`indInvProb_miterEquiv_implies_safe` →
`m.Safe`). -/
theorem wordSeq_safe_of_indInv_miterEquiv {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {h : Aiger19} (hc : compileWordToAig19 m = some h)
    {inv : IndInv} (hInvWf : inv.Wf h.base.L) (hprop : inv.prop < m.badSlots.size)
    {p : CecProb} (hp : indInvProb h inv = some p) (hmeq : MiterEquiv p.toMiter) :
    m.Safe inv.prop :=
  wordSeq_safe_of_aig19Safe m hwf hc hprop
    (IndInv.indInvProb_miterEquiv_implies_safe (compileWordToAig19_sound m hwf hc).1 hInvWf hp hmeq)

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
    m.Safe inv.prop :=
  wordSeq_safe_of_indInv_miterEquiv m hwf hc (checkIndInvWf_sound hInvChk) hprop hp
    (verifyCecFraig_sound (IndInv.indInvProb_wf (compileWordToAig19_sound m hwf hc).1
      (checkIndInvWf_sound hInvChk) hp) hver)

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
  obtain ⟨p', hp', hmeq⟩ := hcec
  have hInvWf := parseIndInv_wf hparseInv
  rw [henc, parseCecProb_encodeCecProbOf
    (IndInv.indInvProb_wf (compileWordToAig19_sound m hwf hc).1 hInvWf hp),
    Option.some.injEq] at hp'
  exact wordSeq_safe_of_indInv_miterEquiv m hwf hc hInvWf hprop hp (hp' ▸ hmeq)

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
  have hj : j.val < g.outs.size := by rw [hgWf.outs_sz, hO]; exact j.isLt
  have := hgWf.outs_bd j.val hj; have := hgWf.ands_sz
  simp [hj, AigerSeq.toAig]; aig_step_grind [AigerSeq.M]

theorem wordSeqAig_nextLits_wf {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (i : Fin (m.toSeqCircuit []).nReg) :
    (g.latchNext.getD i.val 0 >>> 1).toNat < g.toAig.A + 1 + g.toAig.nodes.size := by
  obtain ⟨hgWf, _, hL, _, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  have hi : i.val < g.latchNext.size := by rw [hgWf.latchNext_sz, hL]; exact i.isLt
  have := hgWf.latchNext_bd i.val hi; have := hgWf.ands_sz
  simp [hi, AigerSeq.toAig]; aig_step_grind [AigerSeq.M]

theorem wordSeqAig_one_wf (g : AigerSeq) :
    ((1 : UInt32) >>> 1).toNat < g.toAig.A + 1 + g.toAig.nodes.size := by aig_step_grind

private theorem aigEnv_cast_pdr {I1 L1 I2 L2 : Nat}
    (hI : I1 = I2) (hL : L1 = L2) (inp : Bits I2) (st : Bits L2) :
    AigerSeq.aigEnv (Bits.cast hI.symm inp) (Bits.cast hL.symm st) = AigerSeq.aigEnv inp st := by
  subst hI hL; rfl

private theorem seqEnv_eq_aigEnv_word {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {g : AigerSeq}
    (hI : g.I = In.sum) (hL : g.L = Reg.sum)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg) :
    seqEnv (c := m.toSeqCircuit []) inp st =
      AigerSeq.aigEnv (Bits.cast hI.symm inp) (Bits.cast hL.symm st) := by
  dsimp only [WordModule.toSeqCircuit] at inp st ⊢
  rw [aigEnv_cast_pdr hI hL]
  funext n; unfold seqEnv AigerSeq.aigEnv; dsimp only [WordModule.toSeqCircuit]; grind

theorem wordSeqAig_out_ok {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg)
    (j : Fin (m.toSeqCircuit []).nOut) :
    g.toAig.evalLit (seqEnv (c := m.toSeqCircuit []) inp st) (g.outs.getD j.val 0) =
      (m.toSeqCircuit []).outFn inp st j := by
  obtain ⟨hI, hL, hO, hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  rw [seqEnv_eq_aigEnv_word m hI hL inp st]
  dsimp only [WordModule.toSeqCircuit] at inp st j ⊢
  have hj := congrFun (hev (unpackBits inp) (unpackBits st)).2 (j.cast hO.symm)
  rw [packBits_unpackBits, packBits_unpackBits] at hj
  dsimp only [AigerSeq.evalLit, WordModule.step] at hj ⊢
  simpa using hj

theorem wordSeqAig_next_ok {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg)
    (i : Fin (m.toSeqCircuit []).nReg) :
    g.toAig.evalLit (seqEnv (c := m.toSeqCircuit []) inp st) (g.latchNext.getD i.val 0) =
      (m.toSeqCircuit []).nextState inp st i := by
  obtain ⟨hI, hL, _, hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  rw [seqEnv_eq_aigEnv_word m hI hL inp st]
  dsimp only [WordModule.toSeqCircuit] at inp st i ⊢
  have hi := congrFun (hev (unpackBits inp) (unpackBits st)).1 (i.cast hL.symm)
  rw [packBits_unpackBits, packBits_unpackBits] at hi
  dsimp only [AigerSeq.evalLit, WordModule.step] at hi ⊢
  simpa using hi

theorem wordSeqAig_assume_ok {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (g : AigerSeq)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg) :
    g.toAig.evalLit (seqEnv (c := m.toSeqCircuit []) inp st) 1 = true ↔
      (m.toSeqCircuit []).assume inp st := by
  rw [Aig.evalLit_one]; exact ⟨(fun _ _ hc => nomatch hc), fun _ => rfl⟩

theorem wordSeqAig_pubAssume_ok {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (g : AigerSeq)
    (p : SecPartition (m.toSeqCircuit []))
    (hpub : ∀ inp st, p.pubAssume inp st)
    (inp : Bits (m.toSeqCircuit []).nIn) (st : Bits (m.toSeqCircuit []).nReg) :
    g.toAig.evalLit (seqEnv (c := m.toSeqCircuit []) inp st) 1 = true ↔
      p.pubAssume inp st := by
  rw [Aig.evalLit_one]; exact ⟨fun _ => hpub inp st, fun _ => rfl⟩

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
    TraceNonInterference (m.toSeqCircuit []) p :=
  wordSeq_nonInterference_of_miterEquiv m hwf hc p hpub hBound
    (verifyCecFraig_sound (probWf_of_checkCecProbWf hpWf) hver)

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
