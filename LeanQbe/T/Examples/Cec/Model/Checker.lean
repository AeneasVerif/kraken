/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Sat.CNF
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Model.WireFast
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Model.ConeTseitin

/-!
# End-to-End Pure `CEC2`/`CEH2` Miter Composition & CEX Soundness (`Cec.Model.Checker`)

Pure mathematical composition of `Wire`, `Strash`, and `ConeTseitin` (`0` LRAT,
`0` C0/WP/Proof imports):
- `parseCecProb_wf`: structural well-formedness of parsed `CEC2` problems.
- `checkConeEquivSat_sound` / `checkConeOutputSat_sound`: Tier-0 + local-cone UNSAT refutation
  soundness (including `ref ∈ {0, 1}` specialization).
- `execCeh2Op_ok` / `cecCheckWith`: full `CEH2` guidance execution + empty-hints fallback.
- `cecCheckWith_accept_sound` (`ret = 20 → MiterEquiv`) and `cecCheckWith_sat_sound`
  (`ret = 10 → MiterNonEquiv`, verified simulation on `prob.orig`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Model

open Std.Sat
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

/-! ## 1. Pure Oracles, CEX Simulation, & `CEC2`/`CEH2` Execution Model -/

section Defs
@[expose] public section

/-- Abstract local-CNF unsatisfiability oracle (`true` certifies `cnf.Unsat`). -/
abbrev SatOracle : Type := CNF Nat → Bool

/-- Soundness predicate for a local-CNF unsatisfiability oracle. -/
def SatOracleSound (satUnsat : SatOracle) : Prop :=
  ∀ cnf : CNF Nat, satUnsat cnf = true → cnf.Unsat

/-- Abstract certificate-opaque cut-cone ARiSCA equivalence oracle (`SPEC_MITER`). -/
abbrev CutArtOracle : Type := Aig → List UInt32 → List UInt32 → Bool

/-- Soundness predicate for a certificate-opaque cut-cone ARiSCA equivalence oracle. -/
def CutArtOracleSound (art : CutArtOracle) : Prop :=
  ∀ (g : Aig), g.Wf → ∀ (lhs rhs : List UInt32),
    1 ≤ lhs.length → (hlr : lhs.length = rhs.length) → lhs.length ≤ cecMaxArtWidth →
    (∀ l ∈ lhs, (l >>> 1).toNat < g.A + 1 + g.nodes.size) →
    (∀ r ∈ rhs, (r >>> 1).toNat < g.A + 1 + g.nodes.size) →
    art g lhs rhs = true →
    ∀ j (hj : j < lhs.length) (ρ : Nat → Bool),
      g.evalLit ρ lhs[j] = g.evalLit ρ (rhs[j]'(hlr ▸ hj))

/-- Unpack primary-input assignment `ρ` (`1 .. nPi`) from little-endian 32-bit `piBits` words. -/
def assignOfPiBits (nPi : Nat) (piBits : Array UInt32) : Nat → Bool :=
  fun n =>
    if 1 ≤ n ∧ n ≤ nPi then
      let k := n - 1
      let w := piBits.getD (k / 32) 0
      ((w >>> UInt32.ofNat (k % 32)) &&& 1) != 0
    else
      false

/-- Deterministic `O(|orig|)` counterexample verification on `orig` under assignment `ρ`. -/
def checkCexAssign (orig : Aig) (outs : List (UInt32 × UInt32)) (ρ : Nat → Bool) : Bool :=
  let vals := orig.evalNodes ρ
  outs.any fun p => Aig.evalLitIn vals p.1 != Aig.evalLitIn vals p.2

/-- Executable state of the pure two-buffer `CEC2`/`CEH2` checker. -/
structure CecState where
  newAig : Aig
  subst : Array UInt32
  cur : Nat
  outOk : Bool
  cexFound : Bool
  dirtyMap : Array Nat

/-- Initial `CecState` for problem `prob`, allocating unzeroed `dirtyMap` of size
`origLen + 4 * outs.length + 1`. -/
def initCecState (prob : CecProb) : CecState :=
  let origLen := prob.orig.A + 1 + prob.orig.nodes.size
  let newCap := origLen + 4 * prob.outs.length + 1
  let (newAig, subst, cur) := initSubst prob.orig
  { newAig := newAig
    subst := subst
    cur := cur
    outOk := false
    cexFound := false
    dirtyMap := Array.replicate newCap 0 }

/-- Check `t ≡ ref` in `g` via Tier-0 syntactic rules or local-cone `satUnsat`, threading
`dirtyMap` without zeroing. -/
def checkConeEquivSat (satUnsat : SatOracle) (g : Aig) (dirtyMap : Array Nat)
    (cone : List Nat) (t ref : UInt32) : Option (Array Nat) :=
  let newLen := g.A + 1 + g.nodes.size
  if (t >>> 1).toNat < newLen && (ref >>> 1).toNat < newLen && newLen ≤ dirtyMap.size then
    if t == ref then some dirtyMap
    else if t == (ref ^^^ 1) then none
    else if coneValid g cone then
      if ref == 0 then
        let st := mapOutputCone g dirtyMap cone t
        if satUnsat (miterLocalCnf0 g st.nodeToLocal cone t) then some st.nodeToLocal else none
      else if ref == 1 then
        let st := mapOutputCone g dirtyMap cone (t ^^^ 1)
        if satUnsat (miterLocalCnf0 g st.nodeToLocal cone (t ^^^ 1)) then
          some st.nodeToLocal
        else none
      else
        let st := mapEquivCone g dirtyMap cone t ref
        if satUnsat (equivLocalCnf0 g st.nodeToLocal cone t ref) then
          some st.nodeToLocal
        else none
    else none
  else none

/-- Check `root ≡ false` in `g` via Tier-0 syntactic rules or local-cone `satUnsat`, threading
`dirtyMap` without zeroing. -/
def checkConeOutputSat (satUnsat : SatOracle) (g : Aig) (dirtyMap : Array Nat)
    (cone : List Nat) (root : UInt32) : Option (Array Nat) :=
  let newLen := g.A + 1 + g.nodes.size
  if (root >>> 1).toNat < newLen && newLen ≤ dirtyMap.size then
    if root == 0 then some dirtyMap
    else if root == 1 then none
    else if coneValid g cone then
      let st := mapOutputCone g dirtyMap cone root
      if satUnsat (miterLocalCnf0 g st.nodeToLocal cone root) then some st.nodeToLocal else none
    else none
  else none

/-- Check pairwise distinctness of a `Nat` list (`Nodup` witness). -/
def listNodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupBool xs

/-- Check pairwise `subst[targets[j]] == lhs[j]` equality across parallel lists. -/
def substMatchesList (subst : Array UInt32) : List Nat → List UInt32 → Bool
  | [], [] => true
  | t :: ts, l :: ls => subst.getD t 0 == l && substMatchesList subst ts ls
  | _, _ => false

/-- Execute one `CEH2` guidance operation on `st`. -/
def execCeh2Op (prob : CecProb) (satUnsat : SatOracle) (art : CutArtOracle)
    (st : CecState) (op : Ceh2Op) : Option CecState :=
  let origLen := prob.orig.A + 1 + prob.orig.nodes.size
  if st.outOk || st.cexFound then
    none
  else
    match op with
    | .strash stopNode =>
      if st.cur ≤ stopNode && stopNode ≤ origLen then
        let (na', sub', cur') := strashRange prob.orig stopNode st.newAig st.subst st.cur
        some { st with newAig := na', subst := sub', cur := cur' }
      else none
    | .equivSat target refLit flags cone =>
      let newLen := st.newAig.A + 1 + st.newAig.nodes.size
      if prob.orig.A < target && target < st.cur then
        let rOpt : Option UInt32 :=
          if flags == 0 then
            if (refLit >>> 1).toNat < newLen then some refLit else none
          else if flags == 1 then
            if (refLit >>> 1).toNat < st.cur then some (substLit st.subst refLit) else none
          else none
        match rOpt with
        | none => none
        | some r_w =>
          let t_w := st.subst.getD target 0
          match checkConeEquivSat satUnsat st.newAig st.dirtyMap cone t_w r_w with
          | none => none
          | some dm' =>
            some { st with subst := st.subst.set! target r_w, dirtyMap := dm' }
      else none
    | .equivArtCut lhs rhs _cutNodes _cone origTargets =>
      let newLen := st.newAig.A + 1 + st.newAig.nodes.size
      let w := lhs.length
      if 1 ≤ w && w ≤ cecMaxArtWidth && rhs.length == w && origTargets.length == w &&
          listNodupBool origTargets &&
          origTargets.all (fun t => prob.orig.A < t && t < st.cur) &&
          lhs.all (fun l => (l >>> 1).toNat < newLen) &&
          rhs.all (fun r => (r >>> 1).toNat < newLen) &&
          substMatchesList st.subst origTargets lhs &&
          art st.newAig lhs rhs then
        some { st with subst := substUpdateList st.subst origTargets rhs }
      else none
    | .outputSat cone =>
      if st.cur == origLen then
        let (miterAig, root) := foldMiterXor st.newAig st.subst 0 prob.outs
        match checkConeOutputSat satUnsat miterAig st.dirtyMap cone root with
        | none => none
        | some dm' =>
          some { st with newAig := miterAig, outOk := true, dirtyMap := dm' }
      else none
    | .cexPi piBits =>
      let ρ := assignOfPiBits prob.orig.A piBits
      if checkCexAssign prob.orig prob.outs ρ then
        some { st with cexFound := true }
      else none
    | .equivSim _ _ _ _ _ => none
    | .reStrash _ => none
    | .equivArtCutAux _ _ _ _ _ _ _ _ => none

/-- Execute a list of decoded `CEH2` records sequentially, stopping early if `cexFound`. -/
def execCeh2Ops (prob : CecProb) (satUnsat : SatOracle) (art : CutArtOracle)
    (st : CecState) : List Ceh2Op → Option CecState
  | [] => some st
  | op :: rest =>
    match execCeh2Op prob satUnsat art st op with
    | none => none
    | some st' =>
      if st'.cexFound then some st'
      else execCeh2Ops prob satUnsat art st' rest

/-- Empty-hints fallback: full forward strashing + full-cone SAT refutation of miter root. -/
def cecCheckEmptyHints (prob : CecProb) (satUnsat : SatOracle) : UInt64 :=
  let st0 := initCecState prob
  let origLen := prob.orig.A + 1 + prob.orig.nodes.size
  let (na1, sub1, _cur1) := strashRange prob.orig origLen st0.newAig st0.subst st0.cur
  let (miterAig, root) := foldMiterXor na1 sub1 0 prob.outs
  let fullCone := (List.range miterAig.nodes.size).map (fun i => miterAig.A + 1 + i)
  match checkConeOutputSat satUnsat miterAig st0.dirtyMap fullCone root with
  | some _ => cecAccept
  | none => cecReject

/-- Full pure two-buffer `CEC2` / `CEH2` checker (`0` LRAT), returning `20` (`cecAccept`),
`10` (`cecSat`), or `0` (`cecReject`). -/
def cecCheckWith (satUnsat : SatOracle) (art : CutArtOracle)
    (probBytes hintsBytes : List UInt8) : UInt64 :=
  match parseCecProb probBytes with
  | none => cecReject
  | some prob =>
    if hintsBytes.isEmpty then
      cecCheckEmptyHints prob satUnsat
    else
      match parseCecHints hintsBytes with
      | none => cecReject
      | some ops =>
        match execCeh2Ops prob satUnsat art (initCecState prob) ops with
        | none => cecReject
        | some st' =>
          if st'.cexFound then cecSat
          else if st'.outOk then cecAccept
          else cecReject

end
end Defs

public section

/-! ## 2. `parseCecProb` Well-Formedness (`parseCecProb_wf`) -/

private theorem parseGates_wf_aux (bs : List UInt8) (nPi total pos idx : Nat)
    (acc gates : Array (UInt32 × UInt32)) (pos' : Nat)
    (hidx : idx ≤ total) (hsz : acc.size = idx)
    (hacc : ∀ j (hj : j < acc.size),
      ((acc[j]'hj).1 >>> 1).toNat < nPi + 1 + j ∧
      ((acc[j]'hj).2 >>> 1).toNat < nPi + 1 + j)
    (hp : parseGates bs nPi total pos idx acc = some (gates, pos')) :
    gates.size = total ∧
    ∀ j (hj : j < gates.size),
      ((gates[j]'hj).1 >>> 1).toNat < nPi + 1 + j ∧
      ((gates[j]'hj).2 >>> 1).toNat < nPi + 1 + j := by
  unfold parseGates at hp
  split at hp
  · next hlt =>
    match h1 : rd32LE bs pos with
    | none => simp [h1] at hp
    | some (lhs, pos1) =>
      rw [h1] at hp; dsimp only at hp
      match h2 : rd32LE bs pos1 with
      | none => simp [h2] at hp
      | some (rhs, pos2) =>
        rw [h2] at hp; dsimp only at hp
        split at hp
        · next hok =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          refine parseGates_wf_aux bs nPi total pos2 (idx + 1) (acc.push (lhs, rhs)) gates pos'
            (by omega) (by simp [hsz]) ?_ hp
          intro j hj
          rw [Array.size_push, hsz] at hj
          by_cases hltj : j < idx
          · rw [Array.getElem_push_lt (by omega)]
            exact hacc j (by omega)
          · have hjeq : j = idx := by omega
            subst hjeq
            have hpe : (acc.push (lhs, rhs))[j]'(by simp [hsz]) = (lhs, rhs) := by
              have := Array.getElem_push_eq (xs := acc) (x := (lhs, rhs))
              simpa [hsz] using this
            simpa [hpe] using hok
        · simp at hp
  · next hge =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩
    exact ⟨by omega, hacc⟩
termination_by total - idx

private theorem parseOutPairs_prop (bs : List UInt8) (origLen k pos : Nat)
    (acc outs : List (UInt32 × UInt32)) (pos' : Nat)
    (hacc : ∀ q ∈ acc, (q.1 >>> 1).toNat < origLen ∧ (q.2 >>> 1).toNat < origLen)
    (hp : parseOutPairs bs origLen k pos acc = some (outs, pos')) :
    outs.length = acc.length + k ∧
    ∀ q ∈ outs, (q.1 >>> 1).toNat < origLen ∧ (q.2 >>> 1).toNat < origLen := by
  induction k generalizing pos acc with
  | zero =>
    simp only [parseOutPairs, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩
    exact ⟨by simp, fun q hq => hacc q (by simpa using hq)⟩
  | succ k ih =>
    unfold parseOutPairs at hp
    match h1 : rd32LE bs pos with
    | none => simp [h1] at hp
    | some (lhs, pos1) =>
      rw [h1] at hp; dsimp only at hp
      match h2 : rd32LE bs pos1 with
      | none => simp [h2] at hp
      | some (rhs, pos2) =>
        rw [h2] at hp; dsimp only at hp
        split at hp
        · next hok =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have h := ih pos2 ((lhs, rhs) :: acc) (fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hok
            · exact hacc q hq) hp
          exact ⟨by simp [h.1]; omega, h.2⟩
        · simp at hp

/-- Every problem accepted by `parseCecProb` satisfies `ProbWf`. -/
theorem parseCecProb_wf {bs : List UInt8} {p : CecProb} (hp : parseCecProb bs = some p) :
    ProbWf p := by
  unfold parseCecProb at hp
  match hr : rd32List bs 5 0 #[] with
  | none => simp [hr] at hp
  | some (hdr, pos0) =>
    rw [hr] at hp; dsimp only at hp
    split at hp
    · next hhdr =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhdr
      match hg : parseGates bs (hdr.getD 2 0).toNat (hdr.getD 3 0).toNat pos0 0 #[] with
      | none => rw [hg] at hp; simp at hp
      | some (gates, pos1) =>
        rw [hg] at hp; dsimp only at hp
        match ho : parseOutPairs bs ((hdr.getD 2 0).toNat + 1 + (hdr.getD 3 0).toNat)
            (hdr.getD 4 0).toNat pos1 [] with
        | none => rw [ho] at hp; simp at hp
        | some (outs, pos2) =>
          rw [ho] at hp; dsimp only at hp
          split at hp
          · simp only [Option.some.injEq] at hp
            subst hp
            have hgwf := parseGates_wf_aux bs (hdr.getD 2 0).toNat (hdr.getD 3 0).toNat pos0 0
              #[] gates pos1 (Nat.zero_le _) rfl (fun j hj => by simp at hj) hg
            have hop := parseOutPairs_prop bs ((hdr.getD 2 0).toNat + 1 + (hdr.getD 3 0).toNat)
              (hdr.getD 4 0).toNat pos1 [] outs pos2 (fun _ h => by cases h) ho
            have hcm : cecMaxNodes = 0x04000000 := rfl
            have hco : cecMaxOut = 1048576 := rfl
            have hbd1 : (hdr.getD 2 0).toNat + 1 + (hdr.getD 3 0).toNat < 0x04000000 := by
              rw [← hcm]; exact hhdr.1.1.2
            have hbd2 : 1 ≤ (hdr.getD 4 0).toNat := hhdr.1.2
            have hbd3 : (hdr.getD 4 0).toNat ≤ 1048576 := by rw [← hco]; exact hhdr.2
            refine ⟨fun i hi => hgwf.2 i hi, ?_, ?_, ?_, ?_⟩
            · change (hdr.getD 2 0).toNat + 1 + gates.size < cecMaxNodes
              rw [hgwf.1, hcm]; exact hbd1
            · change 1 ≤ outs.length
              rw [hop.1]; simp only [List.length_nil, Nat.zero_add]; exact hbd2
            · change outs.length ≤ cecMaxOut
              rw [hop.1, hco]; simp only [List.length_nil, Nat.zero_add]; exact hbd3
            · intro q hq
              dsimp only; rw [hgwf.1]
              exact hop.2 q hq
          · simp at hp
    · simp at hp

/-- Project `ProbWf p` into `p.toMiter.Wf`. -/
theorem ProbWf.toMiterWf {p : CecProb} (hp : ProbWf p) : p.toMiter.Wf := by
  refine ⟨hp.orig_wf, ?_, hp.outs_bd⟩
  have hne := hp.outs_ne
  cases hp_outs : p.outs with
  | nil => simp [hp_outs] at hne
  | cons _ _ => simp [CecProb.toMiter, hp_outs]

/-! ## 3. Local-Cone Check Soundness & Verified CEX Simulation -/

theorem checkCexAssign_sound {orig : Aig} {outs : List (UInt32 × UInt32)} {ρ : Nat → Bool}
    (h : checkCexAssign orig outs ρ = true) :
    MiterCounterexample ⟨orig, outs⟩ ρ := by
  unfold checkCexAssign at h
  obtain ⟨p, hp, hne⟩ := List.any_eq_true.mp h
  refine ⟨p, hp, ?_⟩
  have hdef : Aig.evalLitIn (orig.evalNodes ρ) p.1 = orig.evalLit ρ p.1 ∧
      Aig.evalLitIn (orig.evalNodes ρ) p.2 = orig.evalLit ρ p.2 := ⟨rfl, rfl⟩
  rw [hdef.1, hdef.2, bne_iff_ne] at hne
  exact hne

theorem checkConeEquivSat_sound {satUnsat : SatOracle} (hsat : SatOracleSound satUnsat)
    {g : Aig} (hwf : g.Wf) {dirtyMap dm' : Array Nat} {cone : List Nat} {t ref : UInt32}
    (h : checkConeEquivSat satUnsat g dirtyMap cone t ref = some dm') :
    dm'.size = dirtyMap.size ∧ ∀ ρ : Nat → Bool, g.evalLit ρ t = g.evalLit ρ ref := by
  unfold checkConeEquivSat at h
  dsimp only at h
  split at h
  · next hbd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
    by_cases hteq : (t == ref) = true
    · simp only [hteq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun ρ => by rw [beq_iff_eq.mp hteq]⟩
    · simp only [hteq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases htne : (t == (ref ^^^ 1)) = true
      · simp [htne] at h
      · simp only [htne, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hc : coneValid g cone = true
        · simp only [hc, ↓reduceIte] at h
          have hcv := coneValid_props hc
          by_cases hr0 : (ref == 0) = true
          · simp only [hr0, ↓reduceIte] at h
            split at h
            · next hok =>
              simp only [Option.some.injEq] at h
              subst h
              have hm := mapOutputCone_ok hwf dirtyMap hbd.2 cone hcv.1 hbd.1.1
              dsimp only at hm
              have hsnd := miterLocalCnf0_unsat_sound hwf cone t hm.2.2.1 hm.2.2.2 (hsat _ hok)
              refine ⟨mapOutputCone_ntl_size g dirtyMap cone t, fun ρ => ?_⟩
              rw [beq_iff_eq.mp hr0, Aig.evalLit_zero, hsnd ρ]
            · cases h
          · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hr1 : (ref == 1) = true
            · simp only [hr1, ↓reduceIte] at h
              split at h
              · next hok =>
                simp only [Option.some.injEq] at h
                subst h
                have htx : ((t ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by
                  rw [u32_lsr1_xor1]; exact hbd.1.1
                have hm := mapOutputCone_ok hwf dirtyMap hbd.2 cone hcv.1 htx
                dsimp only at hm
                have hsnd := miterLocalCnf0_unsat_sound hwf cone (t ^^^ 1)
                  hm.2.2.1 hm.2.2.2 (hsat _ hok)
                refine ⟨mapOutputCone_ntl_size g dirtyMap cone (t ^^^ 1), fun ρ => ?_⟩
                rw [beq_iff_eq.mp hr1, Aig.evalLit_one]
                have ht1 := hsnd ρ
                rw [Aig.evalLit_xor_one] at ht1
                cases htv : g.evalLit ρ t <;> simp_all
              · cases h
            · simp only [hr1, Bool.false_eq_true, ↓reduceIte] at h
              split at h
              · next hok =>
                simp only [Option.some.injEq] at h
                subst h
                have hm := mapEquivCone_ok hwf dirtyMap hbd.2 cone hcv.1 hbd.1.1 hbd.1.2
                dsimp only at hm
                have hsnd := equivLocalCnf0_unsat_sound hwf cone t ref
                  hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 (hsat _ hok)
                exact ⟨mapEquivCone_ntl_size g dirtyMap cone t ref, hsnd⟩
              · cases h
        · simp [hc] at h
  · cases h

theorem checkConeOutputSat_sound {satUnsat : SatOracle} (hsat : SatOracleSound satUnsat)
    {g : Aig} (hwf : g.Wf) {dirtyMap dm' : Array Nat} {cone : List Nat} {root : UInt32}
    (h : checkConeOutputSat satUnsat g dirtyMap cone root = some dm') :
    dm'.size = dirtyMap.size ∧ ∀ ρ : Nat → Bool, g.evalLit ρ root = false := by
  unfold checkConeOutputSat at h
  dsimp only at h
  split at h
  · next hbd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
    by_cases hr0 : (root == 0) = true
    · simp only [hr0, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun ρ => by rw [beq_iff_eq.mp hr0, Aig.evalLit_zero]⟩
    · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hr1 : (root == 1) = true
      · simp [hr1] at h
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hc : coneValid g cone = true
        · simp only [hc, ↓reduceIte] at h
          have hcv := coneValid_props hc
          split at h
          · next hok =>
            simp only [Option.some.injEq] at h
            subst h
            have hm := mapOutputCone_ok hwf dirtyMap hbd.2 cone hcv.1 hbd.1
            dsimp only at hm
            exact ⟨mapOutputCone_ntl_size g dirtyMap cone root,
              miterLocalCnf0_unsat_sound hwf cone root hm.2.2.1 hm.2.2.2 (hsat _ hok)⟩
          · cases h
        · simp [hc] at h
  · cases h

/-! ## 4. `CecState` Invariant, `execCeh2Op` Preservation, & End-to-End Composition -/

private structure StateInv (prob : CecProb) (st : CecState) : Prop where
  sub_ok : SubstOk prob.orig st.newAig st.subst st.cur
  nodes_le : st.outOk = false → st.newAig.nodes.size ≤ st.cur - (prob.orig.A + 1)
  dm_sz : st.outOk = false →
    prob.orig.A + 1 + prob.orig.nodes.size + 4 * prob.outs.length + 1 ≤ st.dirtyMap.size
  out_cur : st.outOk = true → st.cur = prob.orig.A + 1 + prob.orig.nodes.size
  out_sound : st.outOk = true → MiterEquiv prob.toMiter
  cex_sound : st.cexFound = true → MiterNonEquiv prob.toMiter

private theorem listNodupBool_sound {xs : List Nat} (h : listNodupBool xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold listNodupBool at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnin : x ∉ xs := by simpa using h.1
    exact List.nodup_cons.mpr ⟨hnin, ih h.2⟩

private theorem substMatchesList_sound (subst : Array UInt32) (targets : List Nat)
    (lhs : List UInt32) (hlen : targets.length = lhs.length)
    (h : substMatchesList subst targets lhs = true) :
    ∀ j (hj : j < targets.length), subst.getD targets[j] 0 = lhs[j]'(hlen ▸ hj) := by
  induction targets generalizing lhs with
  | nil => intro j hj; cases hj
  | cons t ts ih =>
    cases lhs with
    | nil => simp at hlen
    | cons l ls =>
      unfold substMatchesList at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro j hj
      cases j with
      | zero => exact h.1
      | succ k => exact ih ls hlen h.2 k (Nat.lt_of_succ_lt_succ hj)

private theorem initCecState_ok {prob : CecProb} (hp : ProbWf prob) :
    StateInv prob (initCecState prob) := by
  have hi := initSubst_ok hp.orig_wf hp.orig_bd
  unfold initCecState
  dsimp only at hi ⊢
  refine ⟨hi.1, fun _ => hi.2, fun _ => ?_, fun h => by simp at h, fun h => by simp at h,
    fun h => by simp at h⟩
  simp

private theorem execCeh2Op_ok {prob : CecProb} (hp : ProbWf prob)
    {satUnsat : SatOracle} (hsat : SatOracleSound satUnsat)
    {art : CutArtOracle} (hart : CutArtOracleSound art)
    {st st' : CecState} (hst : StateInv prob st) {op : Ceh2Op}
    (hop : execCeh2Op prob satUnsat art st op = some st') :
    StateInv prob st' := by
  unfold execCeh2Op at hop
  split at hop
  · simp at hop
  · next hrun =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hrun
    rcases hrun with ⟨houtF, hcexF⟩
    have hok := hst.sub_ok
    have hnl := hst.nodes_le houtF
    have hdm := hst.dm_sz houtF
    have horig_bd := hp.orig_bd
    have hcm : cecMaxNodes = 0x04000000 := rfl
    cases op with
    | strash stopNode =>
      dsimp only at hop
      split at hop
      · next hle =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
        simp only [Option.some.injEq] at hop
        subst hop
        have hr := strashRange_ok stopNode hle.2 horig_bd st.newAig st.subst st.cur hok hnl
        dsimp only at hr
        exact ⟨hr.1, fun _ => hr.2.2.1, fun _ => hdm,
          fun ht => by simp [houtF] at ht, fun ht => by simp [houtF] at ht,
          fun ht => by simp [hcexF] at ht⟩
      · simp at hop
    | equivSat target refLit flags cone =>
      dsimp only at hop
      split at hop
      · next ht =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        have hrOpt_bound : ∀ r_w,
            (if flags == 0 then
              if (refLit >>> 1).toNat < st.newAig.A + 1 + st.newAig.nodes.size then
                some refLit else none
            else if flags == 1 then
              if (refLit >>> 1).toNat < st.cur then some (substLit st.subst refLit) else none
            else none) = some r_w →
            (r_w >>> 1).toNat < st.newAig.A + 1 + st.newAig.nodes.size := by
          intro r_w hrw
          split at hrw
          · split at hrw
            · next hrb => cases hrw; exact hrb
            · cases hrw
          · split at hrw
            · split at hrw
              · next hrb => cases hrw; exact substLit_bound hok refLit hrb
              · cases hrw
            · cases hrw
        split at hop
        · simp at hop
        · next r_w hrOpt =>
          have hrb := hrOpt_bound r_w hrOpt
          split at hop
          · simp at hop
          · next dm' hchk =>
            simp only [Option.some.injEq] at hop
            subst hop
            have hsnd := checkConeEquivSat_sound hsat hok.new_wf hchk
            refine ⟨substUpdate_ok hok ht.2 hrb hsnd.2, fun _ => hnl,
              fun _ => by rw [hsnd.1]; exact hdm,
              fun h => by simp [houtF] at h, fun h => by simp [houtF] at h,
              fun h => by simp [hcexF] at h⟩
      · simp at hop
    | equivArtCut lhs rhs cutNodes cone origTargets =>
      dsimp only at hop
      split at hop
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hcond
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw1, hw2⟩, hrl⟩, hotl⟩, hnd⟩, hts⟩, hls⟩, hrs⟩, hmatch⟩ := hcond.1
        have hart_ok := hcond.2
        have hnodup := listNodupBool_sound hnd
        have hmatch_eq := substMatchesList_sound st.subst origTargets lhs (by omega) hmatch
        have hart_ev := hart st.newAig hok.new_wf lhs rhs hw1 hrl.symm hw2
          (fun l hl => hls l hl) (fun r hr => hrs r hr) hart_ok
        have heq_pairs : ∀ j (hj : j < origTargets.length) (ρ : Nat → Bool),
            st.newAig.evalLit ρ (st.subst.getD origTargets[j] 0) =
              st.newAig.evalLit ρ (rhs[j]'(by omega)) := by
          intro j hj ρ
          rw [hmatch_eq j hj]
          exact hart_ev j (by omega) ρ
        have hok' := substUpdateList_ok st.subst hok origTargets rhs (by omega)
          (fun t ht => (hts t ht).2) (fun r hr => hrs r hr) heq_pairs hnodup
        simp only [Option.some.injEq] at hop
        subst hop
        exact ⟨hok', fun _ => hnl, fun _ => hdm,
          fun h => by simp [houtF] at h, fun h => by simp [houtF] at h,
          fun h => by simp [hcexF] at h⟩
      · simp at hop
    | outputSat cone =>
      dsimp only at hop
      split at hop
      · next hcur =>
        simp only [beq_iff_eq] at hcur
        have hdm_new : st.newAig.A + 1 + st.newAig.nodes.size + 4 * prob.outs.length + 1 ≤
            st.dirtyMap.size := by
          have := hok.atoms_eq; omega
        have hm_bd : 2 * (st.newAig.A + 1 + st.newAig.nodes.size + 4 * prob.outs.length) <
            2 ^ 32 := by
          have := hok.atoms_eq; have := hp.outs_le; unfold cecMaxOut at *; omega
        have hcur_bd : 2 * (prob.orig.A + 1 + prob.orig.nodes.size) < 2 ^ 32 := by omega
        have hok_full : SubstOk prob.orig st.newAig st.subst
            (prob.orig.A + 1 + prob.orig.nodes.size) := hcur ▸ hok
        have hfold_wf : (foldMiterXor st.newAig st.subst 0 prob.outs).1.Wf :=
          (foldMiterXor_ok hok.new_wf (fun _ => false) hok_full prob.outs 0 hp.outs_bd
            (by simp; omega) hm_bd hcur_bd).2.1
        cases hchk : checkConeOutputSat satUnsat
            (foldMiterXor st.newAig st.subst 0 prob.outs).1 st.dirtyMap cone
            (foldMiterXor st.newAig st.subst 0 prob.outs).2 with
        | none => simp [hchk] at hop
        | some dm' =>
          rw [hchk] at hop
          simp only [Option.some.injEq] at hop
          subst hop
          have hsnd := checkConeOutputSat_sound hsat hfold_wf hchk
          have hext : st.newAig ≤ (foldMiterXor st.newAig st.subst 0 prob.outs).1 :=
            (foldMiterXor_ok hok.new_wf (fun _ => false) hok_full prob.outs 0 hp.outs_bd
              (by simp; omega) hm_bd hcur_bd).1
          refine ⟨substOk_extend hok hext hfold_wf, fun ht => by simp at ht,
            fun ht => by simp at ht, fun _ => hcur, fun _ ρ p hp_mem => ?_,
            fun ht => by simp [hcexF] at ht⟩
          have hfm := foldMiterXor_ok hok.new_wf ρ hok_full prob.outs 0 hp.outs_bd
            (by simp; omega) hm_bd hcur_bd
          dsimp only at hfm
          have hroot0 := hsnd.2 ρ
          rw [hfm.2.2.2.2, Aig.evalLit_zero, Bool.false_or] at hroot0
          have hp_false := List.any_eq_false.mp hroot0 p hp_mem
          simpa [CecProb.toMiter, bne] using hp_false
      · simp at hop
    | cexPi piBits =>
      dsimp only at hop
      split at hop
      · next hcex =>
        simp only [Option.some.injEq] at hop
        subst hop
        exact ⟨hok, fun _ => hnl, fun _ => hdm,
          fun ht => by simp [houtF] at ht, fun ht => by simp [houtF] at ht,
          fun _ => ⟨assignOfPiBits prob.orig.A piBits, checkCexAssign_sound hcex⟩⟩
      · simp at hop
    | equivSim _ _ _ _ _ => simp at hop
    | reStrash _ => simp at hop
    | equivArtCutAux _ _ _ _ _ _ _ _ => simp at hop

private theorem execCeh2Ops_ok {prob : CecProb} (hp : ProbWf prob)
    {satUnsat : SatOracle} (hsat : SatOracleSound satUnsat)
    {art : CutArtOracle} (hart : CutArtOracleSound art)
    (ops : List Ceh2Op) (st : CecState) (hst : StateInv prob st) {st' : CecState}
    (hops : execCeh2Ops prob satUnsat art st ops = some st') :
    StateInv prob st' := by
  induction ops generalizing st with
  | nil =>
    simp only [execCeh2Ops, Option.some.injEq] at hops
    subst hops
    exact hst
  | cons op rest ih =>
    unfold execCeh2Ops at hops
    match h1 : execCeh2Op prob satUnsat art st op with
    | none => simp [h1] at hops
    | some st1 =>
      rw [h1] at hops
      dsimp only at hops
      have hst1 := execCeh2Op_ok hp hsat hart hst h1
      split at hops
      · simp only [Option.some.injEq] at hops
        subst hops
        exact hst1
      · exact ih st1 hst1 hops

private theorem cecCheckEmptyHints_sound {prob : CecProb} (hp : ProbWf prob)
    {satUnsat : SatOracle} (hsat : SatOracleSound satUnsat)
    (h : cecCheckEmptyHints prob satUnsat = cecAccept) :
    MiterEquiv prob.toMiter := by
  unfold cecCheckEmptyHints at h
  dsimp only at h
  have hi := initCecState_ok hp
  have horig_bd := hp.orig_bd
  have hcm : cecMaxNodes = 0x04000000 := rfl
  have hco : cecMaxOut = 1048576 := rfl
  let st0 := initCecState prob
  let origLen := prob.orig.A + 1 + prob.orig.nodes.size
  have hr := strashRange_ok origLen (Nat.le_refl _) horig_bd st0.newAig st0.subst st0.cur
    hi.sub_ok (hi.nodes_le rfl)
  dsimp only at hr
  have hcur_eq : (strashRange prob.orig origLen st0.newAig st0.subst st0.cur).2.2 = origLen :=
    hr.2.2.2 (hi.sub_ok.cur_le)
  have hok_full : SubstOk prob.orig
      (strashRange prob.orig origLen st0.newAig st0.subst st0.cur).1
      (strashRange prob.orig origLen st0.newAig st0.subst st0.cur).2.1
      origLen := by
    have hr1 := hr.1
    rwa [hcur_eq] at hr1
  have hsz_full :
      (strashRange prob.orig origLen st0.newAig st0.subst st0.cur).1.nodes.size ≤
        origLen - (prob.orig.A + 1) := by
    have := hr.2.2.1; rw [hcur_eq] at this; exact this
  have hm_bd : 2 * ((strashRange prob.orig origLen st0.newAig st0.subst st0.cur).1.A + 1 +
      (strashRange prob.orig origLen st0.newAig st0.subst st0.cur).1.nodes.size +
      4 * prob.outs.length) < 2 ^ 32 := by
    have := hok_full.atoms_eq; have := hp.outs_le; omega
  have hcur_bd : 2 * origLen < 2 ^ 32 := by omega
  have hfold_wf : (foldMiterXor
      (strashRange prob.orig origLen st0.newAig st0.subst st0.cur).1
      (strashRange prob.orig origLen st0.newAig st0.subst st0.cur).2.1 0 prob.outs).1.Wf :=
    (foldMiterXor_ok hok_full.new_wf (fun _ => false) hok_full prob.outs 0 hp.outs_bd
      (by simp; omega) hm_bd hcur_bd).2.1
  split at h
  · next dm' hchk =>
    have hsnd := checkConeOutputSat_sound hsat hfold_wf hchk
    intro ρ p hp_mem
    have hfm := foldMiterXor_ok hok_full.new_wf ρ hok_full prob.outs 0 hp.outs_bd
      (by simp; omega) hm_bd hcur_bd
    dsimp only at hfm
    have hroot0 := hsnd.2 ρ
    rw [hfm.2.2.2.2, Aig.evalLit_zero, Bool.false_or] at hroot0
    have hp_false := List.any_eq_false.mp hroot0 p hp_mem
    simpa [CecProb.toMiter, bne] using hp_false
  · simp [cecReject, cecAccept] at h

private theorem cecCheckEmptyHints_domain (prob : CecProb) (satUnsat : SatOracle) :
    cecCheckEmptyHints prob satUnsat = cecAccept ∨
      cecCheckEmptyHints prob satUnsat = cecReject := by
  unfold cecCheckEmptyHints
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Return code domain for `cecCheckWith`: always one of `{0, 10, 20}`. -/
theorem cecCheckWith_domain (satUnsat : SatOracle) (art : CutArtOracle)
    (probBytes hintsBytes : List UInt8) :
    let r := cecCheckWith satUnsat art probBytes hintsBytes
    r = cecReject ∨ r = cecSat ∨ r = cecAccept := by
  unfold cecCheckWith
  cases parseCecProb probBytes with
  | none => exact Or.inl rfl
  | some prob =>
    dsimp only
    split
    · rcases cecCheckEmptyHints_domain prob satUnsat with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · cases parseCecHints hintsBytes with
      | none => exact Or.inl rfl
      | some ops =>
        dsimp only
        cases execCeh2Ops prob satUnsat art (initCecState prob) ops with
        | none => exact Or.inl rfl
        | some st' =>
          dsimp only
          split
          · exact Or.inr (Or.inl rfl)
          · split
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl

/-- End-to-end pure mathematical equivalence soundness (`ret = 20`): acceptance implies
`probBytes` parses into a valid `CEC2` miter problem whose combinational equivalence holds. -/
theorem cecCheckWith_accept_sound {satUnsat : SatOracle} {art : CutArtOracle}
    (hsat : SatOracleSound satUnsat) (hart : CutArtOracleSound art)
    {probBytes hintsBytes : List UInt8}
    (h : cecCheckWith satUnsat art probBytes hintsBytes = cecAccept) :
    ∃ prob : CecProb, parseCecProb probBytes = some prob ∧
      ProbWf prob ∧ MiterEquiv prob.toMiter := by
  unfold cecCheckWith at h
  match hp : parseCecProb probBytes with
  | none => rw [hp] at h; simp [cecReject, cecAccept] at h
  | some prob =>
    rw [hp] at h; dsimp only at h
    have hwf := parseCecProb_wf hp
    split at h
    · exact ⟨prob, rfl, hwf, cecCheckEmptyHints_sound hwf hsat h⟩
    · match hh : parseCecHints hintsBytes with
      | none => rw [hh] at h; simp [cecReject, cecAccept] at h
      | some ops =>
        rw [hh] at h; dsimp only at h
        match hops : execCeh2Ops prob satUnsat art (initCecState prob) ops with
        | none => rw [hops] at h; simp [cecReject, cecAccept] at h
        | some st' =>
          rw [hops] at h; dsimp only at h
          have hst' := execCeh2Ops_ok hwf hsat hart ops (initCecState prob)
            (initCecState_ok hwf) hops
          split at h
          · simp [cecSat, cecAccept] at h
          · split at h
            · next hout => exact ⟨prob, rfl, hwf, hst'.out_sound hout⟩
            · simp [cecReject, cecAccept] at h

private theorem execCeh2Op_cex_sound {prob : CecProb} {satUnsat : SatOracle} {art : CutArtOracle}
    {st st' : CecState} {op : Ceh2Op}
    (hprev : st.cexFound = true → MiterNonEquiv prob.toMiter)
    (hop : execCeh2Op prob satUnsat art st op = some st') :
    st'.cexFound = true → MiterNonEquiv prob.toMiter := by
  unfold execCeh2Op at hop
  split at hop
  · simp at hop
  · cases op with
    | strash _ =>
      dsimp only at hop
      split at hop
      · simp only [Option.some.injEq] at hop; subst hop; exact hprev
      · simp at hop
    | equivSat _ _ _ _ =>
      dsimp only at hop
      split at hop
      · split at hop
        · simp at hop
        · split at hop
          · simp at hop
          · simp only [Option.some.injEq] at hop; subst hop; exact hprev
      · simp at hop
    | equivArtCut _ _ _ _ _ =>
      dsimp only at hop
      split at hop
      · simp only [Option.some.injEq] at hop; subst hop; exact hprev
      · simp at hop
    | outputSat _ =>
      dsimp only at hop
      split at hop
      · split at hop
        · simp at hop
        · simp only [Option.some.injEq] at hop; subst hop; exact hprev
      · simp at hop
    | cexPi piBits =>
      dsimp only at hop
      split at hop
      · next hc =>
        simp only [Option.some.injEq] at hop
        subst hop
        exact fun _ => ⟨assignOfPiBits prob.orig.A piBits, checkCexAssign_sound hc⟩
      · simp at hop
    | equivSim _ _ _ _ _ => simp at hop
    | reStrash _ => simp at hop
    | equivArtCutAux _ _ _ _ _ _ _ _ => simp at hop

private theorem execCeh2Ops_cex_sound {prob : CecProb} {satUnsat : SatOracle} {art : CutArtOracle}
    (ops : List Ceh2Op) (st st' : CecState)
    (hprev : st.cexFound = true → MiterNonEquiv prob.toMiter)
    (hops : execCeh2Ops prob satUnsat art st ops = some st') :
    st'.cexFound = true → MiterNonEquiv prob.toMiter := by
  induction ops generalizing st with
  | nil =>
    simp only [execCeh2Ops, Option.some.injEq] at hops
    subst hops; exact hprev
  | cons op rest ih =>
    unfold execCeh2Ops at hops
    match hop : execCeh2Op prob satUnsat art st op with
    | none => rw [hop] at hops; simp at hops
    | some st1 =>
      rw [hop] at hops; dsimp only at hops
      have h1 := execCeh2Op_cex_sound hprev hop
      split at hops
      · simp only [Option.some.injEq] at hops
        subst hops; exact h1
      · exact ih st1 h1 hops

/-- End-to-end pure counterexample soundness (`ret = 10`): `cecSat` implies `probBytes` parses
into a valid `CEC2` miter problem that is combinationally non-equivalent via verified `orig`
simulation (independent of SAT/ART oracles). -/
theorem cecCheckWith_sat_sound {satUnsat : SatOracle} {art : CutArtOracle}
    {probBytes hintsBytes : List UInt8}
    (h : cecCheckWith satUnsat art probBytes hintsBytes = cecSat) :
    ∃ prob : CecProb, parseCecProb probBytes = some prob ∧
      ProbWf prob ∧ MiterNonEquiv prob.toMiter := by
  unfold cecCheckWith at h
  match hp : parseCecProb probBytes with
  | none => rw [hp] at h; simp [cecReject, cecSat] at h
  | some prob =>
    rw [hp] at h; dsimp only at h
    have hwf := parseCecProb_wf hp
    split at h
    · rcases cecCheckEmptyHints_domain prob satUnsat with heq | heq <;>
        rw [heq] at h <;> simp [cecAccept, cecReject, cecSat] at h
    · match hh : parseCecHints hintsBytes with
      | none => rw [hh] at h; simp [cecReject, cecSat] at h
      | some ops =>
        rw [hh] at h; dsimp only at h
        match hops : execCeh2Ops prob satUnsat art (initCecState prob) ops with
        | none => rw [hops] at h; simp [cecReject, cecSat] at h
        | some st' =>
          rw [hops] at h; dsimp only at h
          have hcex := execCeh2Ops_cex_sound ops (initCecState prob) st'
            (fun hf => by simp [initCecState] at hf) hops
          split at h
          · next hcf => exact ⟨prob, rfl, hwf, hcex hcf⟩
          · split at h <;> simp [cecAccept, cecReject, cecSat] at h

end

end LeanQbe.T.Examples.Cec.Model
