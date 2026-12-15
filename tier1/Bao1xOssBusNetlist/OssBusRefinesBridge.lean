/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusChanCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.DaricOssBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.PxbarCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesAmbaBus
public meta import Lean
public meta import LeanQbeAttest
public meta import Tier1.PostKit
public meta import Bao1xOssBusNetlist.OssBusChanCommon
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.DaricOssBridge
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.PxbarCore
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesAmbaBus

/-!
# Pure `<= std3` Netlist → `OssBusNetlistStepEquiv` Bridges & Shared `Pxbar` Helpers
(`OssBusRefinesBridge`)

Host-image-free helper layer connecting verified `cecProc` miters directly into
`OssBus.RefinesAmbaBus.{OssBusNetlistStepEquiv, ossBusNetlist_path1_refines_ambaBus,
ossBusNetlist_path2_refines_ambaBus}`:
1. `quartzSeq_singleStepEquiv_elabNetlist_of_cecPost`: full kernel-checked zero-gap
   `SingleStepEquiv` for bijective small netlists (`oss_ahb_to_apb`, `oss_ahb_to_apb_bio_mux`,
   `oss_ahb_to_ahb_sync_b{0,1}`).
2. `ossBusNetlistStepEquiv_bijective_of_probSb`: lifts any bijective `SizedBytes` miter `MiterEquiv`
   (`oss_pxbar_2x15_full`, `oss_pxbar_1x9_bio`, `oss_pxbar_2x9_bio`) directly to
   `OssBusNetlistStepEquiv` (`stateInv := fun _ => True`).
3. `ossBusNetlistStepEquiv_projected_of_probSb`: lifts any non-bijective / dead-bit-projected
   `SizedBytes` miter `MiterEquiv` (`oss_bio_chan_gl.v` `2,607` FF vs `2,842`-FF `qBioChannel`)
   directly to `OssBusNetlistStepEquiv` over `elabNetStep nl`.
4. Shared `MetaM` zero-gap bijective driver (`certifyBijectiveDaricX64`) and `Pxbar` alignment
   helpers (`pxbarMapPi`, `pxbarMapPo`, `buildPxbarRMap`).
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusRefinesBridge

open Lean Lean.Meta
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open CecCore
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open Bao1xOssBusNetlist.OssBusChanCommon

/-! ## 1. Pure `<= std3` `cecPost` / `probSb` → `OssBusNetlistStepEquiv` Bridges -/

@[expose] public section

private theorem seqCircuit_eq_next_out {c1 c2 : SeqCircuit} (h : c1 = c2)
    (hI : c1.nIn = c2.nIn) (hL : c1.nReg = c2.nReg) (hO : c1.nOut = c2.nOut)
    (inp : Bits c1.nIn) (st : Bits c1.nReg) :
    (∀ i : Fin c1.nReg, c1.nextState inp st i =
      c2.nextState (Bits.cast hI inp) (Bits.cast hL st) (i.cast hL)) ∧
    (∀ j : Fin c1.nOut, c1.outFn inp st j =
      c2.outFn (Bits.cast hI inp) (Bits.cast hL st) (j.cast hO)) := by
  subst h; exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Width-polymorphic bit-vector step function of an `ElabNetlist` (supports both bijective
and Yosys-projected flop counts `regW = nl.flops.size`). -/
def elabNetStepW (nl : ElabNetlist) {inW regW outW : Nat}
    (_hIn : nl.piIds.size = inW) (hReg : nl.flops.size = regW) (hOut : nl.poSigs.size = outW)
    (aSt : BitVec regW) (aIn : BitVec inW) : BitVec regW × BitVec outW :=
  let c := elabToSeqCircuit nl []
  let sI : Bits nl.flops.size := fun i => aSt.getLsbD i.val
  let iI : Bits nl.piIds.size := fun i => aIn.getLsbD i.val
  (bvOfFn fun i : Fin regW => c.nextState iI sI ⟨i.val, hReg.symm ▸ i.isLt⟩,
   bvOfFn fun j : Fin outW => c.outFn iI sI ⟨j.val, hOut.symm ▸ j.isLt⟩)

/-- Width-polymorphic bit-vector step function of an `AigerSeq`. -/
def aigerNetStepW (g : AigerSeq) {inW regW outW : Nat}
    (_hIn : g.I = inW) (hReg : g.L = regW) (hOut : g.O = outW)
    (aSt : BitVec regW) (aIn : BitVec inW) : BitVec regW × BitVec outW :=
  let c := g.toSeqCircuit []
  let sI : Bits g.L := fun i => aSt.getLsbD i.val
  let iI : Bits g.I := fun i => aIn.getLsbD i.val
  (bvOfFn fun i : Fin regW => c.nextState iI sI ⟨i.val, hReg.symm ▸ i.isLt⟩,
   bvOfFn fun j : Fin outW => c.outFn iI sI ⟨j.val, hOut.symm ▸ j.isLt⟩)

private theorem aigerNetStepW_eq_elabNetStepW {nl : ElabNetlist} {g1 : AigerSeq}
    {inW regW outW : Nat}
    (hnlWf : Backend.fastCheckElabWf nl = true)
    (hg1 : fastElabToAigerSeq nl = some g1)
    (hIn : nl.piIds.size = inW) (hReg : nl.flops.size = regW) (hOut : nl.poSigs.size = outW) :
    ∃ (_hWf1 : g1.Wf) (hIn1 : g1.I = inW) (hReg1 : g1.L = regW) (hOut1 : g1.O = outW),
      aigerNetStepW g1 hIn1 hReg1 hOut1 = elabNetStepW nl hIn hReg hOut := by
  obtain ⟨hWf1, hI1, hL1, hO1, hCirc1⟩ := fastElabToAigerSeq_toSeqCircuit_eq hnlWf hg1
  refine ⟨hWf1, hI1.trans hIn, hL1.trans hReg, hO1.trans hOut, ?_⟩
  funext aSt aIn
  obtain ⟨hNxt, hOut'⟩ := seqCircuit_eq_next_out (hCirc1 []) hI1 hL1 hO1
    (fun i : Fin g1.I => aIn.getLsbD i.val) (fun i : Fin g1.L => aSt.getLsbD i.val)
  dsimp only [aigerNetStepW, elabNetStepW]
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_bvOfFn _ _ hi]
    exact hNxt (Fin.cast (hL1.trans hReg).symm ⟨i, hi⟩)
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [getLsbD_bvOfFn _ _ hj]
    exact hOut' (Fin.cast (hO1.trans hOut).symm ⟨j, hj⟩)

/-- Full kernel-checked `SingleStepEquiv` from a verified `cecProc` postcondition (`<= std3`),
for direct plugging into `ossBusNetlistStepEquiv_of_singleStepEquiv`. -/
theorem quartzSeq_singleStepEquiv_elabNetlist_of_cecPost {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {nl : ElabNetlist} (hnlWf : Backend.fastCheckElabWf nl = true)
    {g1 : AigerSeq} (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = State.size)
    (hOut : nl.poSigs.size = Out.size)
    {fwd inv : PackedPerm16k}
    (hPerm : PackedPerm16k.checkPermBijective State.size fwd inv = true)
    (invMask : Nat)
    {p : CecProb}
    (hp : checkOptCecProbEq
      (Backend.fastBuildStepMiterProb g0 g1 (rmapOfPackedPerm State.size fwd invMask)) p = true)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hsb0 : sb0 = encodeCecProbSized p)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, outs⟩) :
    SingleStepEquiv m (elabNetStep nl hIn hReg hOut)
      (PackedPerm16k.permFn hPerm) (fun i => invMask.testBit i.val) := by
  have hc : compileWordToAigSeq (flattenQSeq m) = some g0 :=
    fastCompileQSeqToAigSeq_eq m (checkAigSeqEq_sound hg0)
  obtain ⟨hWf0, _, hL0, _, _, _⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  obtain ⟨hWf1, hI1, hL1, hO1, hCirc1⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hnlWf (checkAigSeqEq_sound hg1)
  have hIn1 : g1.I = In.size := hI1.trans hIn
  have hReg1 : g1.L = State.size := hL1.trans hReg
  have hOut1 : g1.O = Out.size := hO1.trans hOut
  have hL0' : g0.L = State.size := by simpa using hL0
  have hrmWf : (rmapOfPackedPerm State.size fwd invMask).Wf g0.I g0.L g1.L :=
    rmapOfPackedPerm_wf hPerm invMask hL0' hReg1
  have hpStd : buildStepMiterProb g0 g1 (rmapOfPackedPerm State.size fwd invMask) = some p :=
    (Backend.fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  have hProbWf : ProbWf p := buildStepMiterProb_wf hWf0 hWf1 hrmWf hpStd
  have hSbList : sb0.toList = encodeCecProbOf p := by
    rw [hsb0, toList_encodeCecProbSized hProbWf]
  have hMiter : MiterEquiv p.toMiter := miterEquiv_of_cecPost_sized hProbWf hSbList hpost
  have hStepEq : aigerNetStep g1 hIn1 hReg1 hOut1 = elabNetStep nl hIn hReg hOut := by
    funext aSt aIn
    obtain ⟨hNxt, hOut'⟩ := seqCircuit_eq_next_out (hCirc1 []) hI1 hL1 hO1
      (fun i : Fin g1.I => aIn.getLsbD i.val) (fun i : Fin g1.L => aSt.getLsbD i.val)
    dsimp only [aigerNetStep, elabNetStep]
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [getLsbD_bvOfFn _ _ hi]
      exact hNxt (Fin.cast hReg1.symm ⟨i, hi⟩)
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [getLsbD_bvOfFn _ _ hj]
      exact hOut' (Fin.cast hOut1.symm ⟨j, hj⟩)
  rw [← hStepEq]
  exact singleStepEquiv_aiger_of_miterEquiv m hwf hc hWf1 hIn1 hReg1 hOut1
    (rmapOfPackedPerm_matches hPerm invMask) hpStd hMiter

/-- Projected bit-vector extractor for a non-bijective `RMap` (`gImpl` → `gGold`) given a
right-inverse map `invIdx : Fin nFF → Fin State.size` selecting one live Gold bit per Impl FF. -/
def rmProjSt {State : QType} {nFF : Nat} (invIdx : Fin nFF → Fin State.size)
    (qSt : State.interp) : BitVec nFF :=
  bvOfFn fun u => (State.pack qSt).getLsbD (invIdx u).val

/-- Inductive state invariant induced by a non-bijective `RMap` (`gImpl` → `gGold`):
`State.pack qSt` satisfies `rm.Rel` relative to its projected `nFF`-bit state `rmProjSt invIdx qSt`.
For bijective `rm` with `piConsts = []` and `inv = false`, this holds for ALL `qSt`. -/
def rmStateInv {In State : QType} {nFF : Nat} (rm : RMap)
    (hrm : rm.Wf In.size nFF State.size) (invIdx : Fin nFF → Fin State.size)
    (qSt : State.interp) : Prop :=
  (rm.toRegCorr nFF State.size hrm).Rel
    (fun u : Fin nFF => (rmProjSt invIdx qSt).getLsbD u.val)
    (fun i : Fin State.size => (State.pack qSt).getLsbD i.val)

private theorem aig_toSeq_next_out_of_gold {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf) {gGold : AigerSeq}
    (hgGold : fastCompileQSeqToAigSeq m = some gGold) :
    gGold.Wf ∧ gGold.I = In.size ∧ gGold.L = State.size ∧ gGold.O = Out.size ∧
    (∀ (qSt : State.interp) (inp : In.interp),
      let (qNext, qOut) := m.stepFn qSt inp
      let gIn : Bits gGold.I := fun i => (In.pack inp).getLsbD i.val
      let gSt : Bits gGold.L := fun i => (State.pack qSt).getLsbD i.val
      (∀ i : Fin gGold.L, (gGold.toSeqCircuit []).nextState gIn gSt i =
        (State.pack qNext).getLsbD i.val) ∧
      (∀ j : Fin gGold.O, (gGold.toSeqCircuit []).outFn gIn gSt j =
        (Out.pack qOut).getLsbD j.val)) := by
  have hc : compileWordToAigSeq (flattenQSeq m) = some gGold :=
    fastCompileQSeqToAigSeq_eq m hgGold
  obtain ⟨hWfG, hIG, hLG, hOG, _, hCircG⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  have hI : gGold.I = In.size := by simpa using hIG
  have hL : gGold.L = State.size := by simpa using hLG
  have hO : gGold.O = Out.size := by simpa using hOG
  refine ⟨hWfG, hI, hL, hO, fun qSt inp => ?_⟩
  let gIn : Bits gGold.I := fun i => (In.pack inp).getLsbD i.val
  let gSt : Bits gGold.L := fun i => (State.pack qSt).getLsbD i.val
  have hFlatStep := flattenQSeq_sound m hwf qSt inp
  rcases hStepEq : m.stepFn qSt inp with ⟨st', out'⟩
  rw [hStepEq] at hFlatStep
  dsimp only at hFlatStep
  have hpackIn : packBits (ws := [In.size]) (In.pack inp, ()) = Bits.cast hIG gIn := by
    funext i
    have hi : i.val < In.size := Nat.lt_of_lt_of_eq i.isLt (by simp)
    simp only [packBits, Bits.cast, gIn, Fin.val_cast, hi, ↓reduceDIte]
  have hpackSt : packBits (ws := [State.size]) (State.pack qSt, ()) = Bits.cast hLG gSt := by
    funext i
    have hi : i.val < State.size := Nat.lt_of_lt_of_eq i.isLt (by simp)
    simp only [packBits, Bits.cast, gSt, Fin.val_cast, hi, ↓reduceDIte]
  obtain ⟨hNxt, hOut⟩ := seqCircuit_eq_next_out (hCircG []) hIG hLG hOG gIn gSt
  constructor
  · intro i
    have hi : i.val < State.size := Nat.lt_of_lt_of_eq i.isLt hL
    rw [hNxt i]
    change (packBits ((flattenQSeq m).step (unpackBits (Bits.cast hIG gIn))
      (unpackBits (Bits.cast hLG gSt))).1) (i.cast hLG) = _
    rw [← hpackIn, ← hpackSt, unpackBits_packBits, unpackBits_packBits, hFlatStep]
    simp only [packBits, Fin.val_cast, hi, ↓reduceDIte]
  · intro j
    have hj : j.val < Out.size := Nat.lt_of_lt_of_eq j.isLt hO
    rw [hOut j]
    change (packBits ((flattenQSeq m).step (unpackBits (Bits.cast hIG gIn))
      (unpackBits (Bits.cast hLG gSt))).2) (j.cast hOG) = _
    rw [← hpackIn, ← hpackSt, unpackBits_packBits, unpackBits_packBits, hFlatStep]
    simp only [packBits, Fin.val_cast, hj, ↓reduceDIte]

private theorem regCorr_rel_cast {nI nL1 nL2 nI' nL1' nL2' : Nat}
    {rm : RMap} (hrm : rm.Wf nI nL1 nL2) (hrm' : rm.Wf nI' nL1' nL2')
    (hI : nI = nI') (h1 : nL1 = nL1') (h2 : nL2 = nL2')
    {s1 : Bits nL1} {s2 : Bits nL2} {s1' : Bits nL1'} {s2' : Bits nL2'}
    (hs1 : ∀ u : Fin nL1, s1 u = s1' ⟨u.val, h1 ▸ u.isLt⟩)
    (hs2 : ∀ i : Fin nL2, s2 i = s2' ⟨i.val, h2 ▸ i.isLt⟩)
    (hRel : (rm.toRegCorr nL1' nL2' hrm').Rel s1' s2') :
    (rm.toRegCorr nL1 nL2 hrm).Rel s1 s2 := by
  subst hI h1 h2
  have hEq1 : s1 = s1' := funext hs1
  have hEq2 : s2 = s2' := funext hs2
  subst hEq1 hEq2
  exact hRel

/-- **General `probSb` → `OssBusNetlistStepEquiv` Bridge (`<= std3`):**
Lifts ANY attested `SizedBytes` miter `∃ p, parseCecProb probSb.toList = some p ∧ MiterEquiv
p.toMiter` (for BOTH bijective `4,892`-FF `qOssPxbar2x15Full` AND `2,607`-FF Yosys-projected
`oss_bio_chan_gl.v`) directly into `OssBus.OssBusNetlistStepEquiv` over `elabNetStep nl`! -/
theorem ossBusNetlistStepEquiv_of_probSb {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (probSb : SizedBytes)
    (hEquiv : ∃ p : CecProb, parseCecProb probSb.toList = some p ∧ MiterEquiv p.toMiter)
    {nl : ElabNetlist} {gImpl gGold : AigerSeq} {rm : RMap} {p : CecProb}
    (hnlWf : Backend.fastCheckElabWf nl = true)
    (hgImpl : fastElabToAigerSeq nl = some gImpl)
    (hgGold : fastCompileQSeqToAigSeq m = some gGold)
    (hrm : rm.Wf gImpl.I gImpl.L gGold.L)
    (hPiNil : rm.piConsts = [])
    (hp : buildStepMiterProb gImpl gGold rm = some p)
    (hParse : parseCecProb probSb.toList = some p)
    (hIn : nl.piIds.size = In.size) (hOut : nl.poSigs.size = Out.size)
    (invIdx : Fin nl.flops.size → Fin State.size)
    (hInvOk : ∀ u : Fin nl.flops.size,
      rm.entries.getD (invIdx u).val .free = .goldBit u.val false) :
    ∃ hrm' : rm.Wf In.size nl.flops.size State.size,
      OssBusNetlistStepEquiv m
        (rmStateInv rm hrm' invIdx) (fun _ => True)
        (rmProjSt invIdx) Out.pack
        (elabNetStepW nl hIn rfl hOut) (fun i => i) (fun _ => false) := by
  obtain ⟨p', hParse', hMiter'⟩ := hEquiv
  rw [hParse] at hParse'; cases hParse'
  obtain ⟨hWfI, hInI, hRegI, hOutI, hStepI⟩ :=
    aigerNetStepW_eq_elabNetStepW hnlWf hgImpl hIn rfl hOut
  obtain ⟨hWfG, hInG, hRegG, hOutG, hGoldStep⟩ := aig_toSeq_next_out_of_gold m hwf hgGold
  obtain ⟨hIM, hOM⟩ := buildStepMiterProb_io hp
  have hrm' : rm.Wf In.size nl.flops.size State.size := by
    rwa [hInI, hRegI, hRegG] at hrm
  refine ⟨hrm', ?_⟩
  have hStepMiter := aig_stepMiter_sound
    (buildStepMiterWitness hWfI hWfG hrm hp hIM.symm hOM.symm) hMiter'
  intro qSt aSt inp hInv _ hRel
  have haEq : aSt = rmProjSt invIdx qSt := by
    rw [hRel]; apply BitVec.eq_of_getLsbD_eq; intro u hu
    simp only [applyRMap, getLsbD_bvOfFn _ _ hu, Bool.xor_false]
  subst haEq
  rw [← hStepI]
  let inpI : Bits gImpl.I := fun k => (In.pack inp).getLsbD k.val
  let sI : Bits gImpl.L := fun u => (rmProjSt invIdx qSt).getLsbD u.val
  let sG : Bits gGold.L := fun i => (State.pack qSt).getLsbD i.val
  have hAssI : (gImpl.toSeqCircuit rm.piConsts).assume inpI sI := by
    intro c hc; rw [hPiNil] at hc; cases hc
  have hRelSG : (rm.toRegCorr gImpl.L gGold.L hrm).Rel sI sG :=
    regCorr_rel_cast hrm hrm' hInI hRegI hRegG (fun _ => rfl) (fun _ => rfl) hInv
  have hRes := hStepMiter inpI sI sG hAssI
    (by intro c hc; rw [hPiNil] at hc; cases hc) hRelSG trivial
  obtain ⟨hGoldN, hGoldO⟩ := hGoldStep qSt inp
  have hCastIn : ∀ h : (gImpl.toSeqCircuit rm.piConsts).nIn = (gGold.toSeqCircuit rm.piConsts).nIn,
      Bits.cast h inpI =
        (fun k : Fin (gGold.toSeqCircuit rm.piConsts).nIn => (In.pack inp).getLsbD k.val) :=
    fun _ => funext fun _ => rfl
  have hNextI : ∀ u : Fin nl.flops.size,
      (aigerNetStepW gImpl hInI hRegI hOutI (rmProjSt invIdx qSt) (In.pack inp)).1.getLsbD u.val =
        (gImpl.toSeqCircuit rm.piConsts).nextState inpI sI
          ⟨u.val, show u.val < gImpl.L by omega⟩ := by
    intro u
    simp only [aigerNetStepW, getLsbD_bvOfFn _ _ u.isLt, AigerSeq.toSeqCircuit, inpI, sI]
  have hOutEq : Out.pack (m.stepFn qSt inp).2 =
      (aigerNetStepW gImpl hInI hRegI hOutI (rmProjSt invIdx qSt) (In.pack inp)).2 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hjI : j < gImpl.O := hOutI.symm ▸ hj
    have hOJ := congrFun hRes.1 ⟨j, hjI⟩
    have hGO := hGoldO ⟨j, hOutG.symm ▸ hj⟩
    rw [hCastIn] at hOJ
    simp only [aigerNetStepW, getLsbD_bvOfFn _ _ hj, AigerSeq.toSeqCircuit, inpI, sI, Bits.cast]
      at hOJ hGO ⊢
    exact hGO.symm.trans hOJ
  have hNextRel' : (rm.toRegCorr nl.flops.size State.size hrm').Rel
      (fun u : Fin nl.flops.size =>
        (aigerNetStepW gImpl hInI hRegI hOutI (rmProjSt invIdx qSt) (In.pack inp)).1.getLsbD u.val)
      (fun i : Fin State.size => (State.pack (m.stepFn qSt inp).1).getLsbD i.val) := by
    refine regCorr_rel_cast hrm' hrm hInI.symm hRegI.symm hRegG.symm ?_ ?_ hRes.2.1
    · intro u; exact hNextI u
    · intro i
      have hiG : i.val < gGold.L := by omega
      have hGN := hGoldN ⟨i.val, hiG⟩
      rw [hCastIn]
      dsimp only [AigerSeq.toSeqCircuit] at hGN ⊢
      exact hGN.symm
  have hNextProj :
      (aigerNetStepW gImpl hInI hRegI hOutI (rmProjSt invIdx qSt) (In.pack inp)).1 =
        rmProjSt invIdx (m.stepFn qSt inp).1 := by
    apply BitVec.eq_of_getLsbD_eq; intro u hu
    change _ = (bvOfFn fun v : Fin nl.flops.size =>
      (State.pack (m.stepFn qSt inp).1).getLsbD (invIdx v).val).getLsbD u
    rw [getLsbD_bvOfFn _ _ hu]
    let i := invIdx ⟨u, hu⟩
    have hHi := hNextRel'.1 i
    have hEntSz : i.val < rm.entries.size := by rw [hrm'.entries_sz]; exact i.isLt
    have hGet : rm.entries[i.val]'hEntSz = .goldBit u false := by
      have hD := hInvOk ⟨u, hu⟩
      simpa [i, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hEntSz] using hD
    have hBm : (rm.toRegCorr nl.flops.size State.size hrm').bitMap i =
        .goldBit ⟨u, hu⟩ false := by
      simp only [RMap.toRegCorr]
      split
      · next idx inv heq => rw [hGet] at heq; cases heq; rfl
      · next val heq => rw [hGet] at heq; cases heq
      · next heq => rw [hGet] at heq; cases heq
    rw [hBm] at hHi
    simpa [Bool.xor_false] using hHi.symm
  have hInvNext : rmStateInv rm hrm' invIdx (m.stepFn qSt inp).1 := by
    dsimp only [rmStateInv]
    rwa [← hNextProj]
  have hNextRmap :
      (aigerNetStepW gImpl hInI hRegI hOutI (rmProjSt invIdx qSt) (In.pack inp)).1 =
        applyRMap (fun i => i) (fun _ => false) (rmProjSt invIdx (m.stepFn qSt inp).1) := by
    rw [hNextProj]; apply BitVec.eq_of_getLsbD_eq; intro u hu
    simp only [applyRMap, getLsbD_bvOfFn _ _ hu, Bool.xor_false]
  exact ⟨hInvNext, hNextRmap, hOutEq⟩

/-- For any bijective `rm` with `inv = false`, `rmStateInv` holds unconditionally on ALL states! -/
theorem rmStateInv_of_bijective {In State : QType} {nFF : Nat}
    {rm : RMap} (hrm : rm.Wf In.size nFF State.size)
    (invIdx : Fin nFF → Fin State.size)
    (hBij : ∀ i : Fin State.size, ∃ u : Fin nFF,
      rm.entries.getD i.val .free = .goldBit u.val false ∧ invIdx u = i)
    (qSt : State.interp) :
    rmStateInv rm hrm invIdx qSt := by
  refine ⟨fun i => ?_, trivial⟩
  obtain ⟨u, hGet, hInv⟩ := hBij i
  have hEntSz : i.val < rm.entries.size := by rw [hrm.entries_sz]; exact i.isLt
  have hAt : rm.entries[i.val]'hEntSz = .goldBit u.val false := by
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hEntSz] using hGet
  have hBm : (rm.toRegCorr nFF State.size hrm).bitMap i = .goldBit u false := by
    simp only [RMap.toRegCorr]
    split
    · next idx inv heq => rw [hAt] at heq; cases heq; rfl
    · next val heq => rw [hAt] at heq; cases heq
    · next heq => rw [hAt] at heq; cases heq
  rw [hBm]
  simp only [rmProjSt, getLsbD_bvOfFn _ _ u.isLt, hInv, Bool.xor_false]

end

/-! ## 2. Reusable `MetaM` Helpers for Path 2 Daric & Path 1 Pxbar Netlists -/

public meta section

/-- Full kernel-checked zero-gap `SingleStepEquiv` + `TraceEquiv` + `OssBusNetlistStepEquiv`
live certification for small bijective single-clock netlists (`<= 91` FF), plus optional
negative-control mutant (`rc = 10` SAT). -/
def certifyBijectiveZeroGapX64 {In State Out : QType}
    (ns : Name) (pfx fileName top : String)
    (inE stE outE modE modWfE : Lean.Expr) (qMod : QSeqModule In State Out)
    (mapPi : String → Nat → Except String (Option (List String × Nat)))
    (mapPo : List String → Nat → Except String (String × Nat))
    (buildBijectiveRMap : ClockTraceReport → Except String RMap)
    (withMutant : Bool := true) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let (bytes, _) ← readAndAttestSha256 ns pfx fileName
  let d ← IO.ofExcept <| parseDesign (String.fromUTF8! bytes)
  let some m := d.modules.find? (·.name == top) | throwError "missing module {top}"
  let (piKeys, poKeys) ← IO.ofExcept <| collectPortBitKeys m
  let (nlRaw, rpt) ← IO.ofExcept <| elaborateModule m genericCellLib
  let nl ← IO.ofExcept <| reorderElabGeneric In Out nlRaw piKeys poKeys #[] false
    (fun _ _ => .error "no ticks") mapPi mapPo
  let some gGold := fastCompileQSeqToAigSeq qMod | throwError "{pfx}: gGold failed"
  let some gImpl := fastElabToAigerSeq nl | throwError "{pfx}: gImpl failed"
  let rm ← IO.ofExcept <| buildBijectiveRMap rpt
  let (fwd, inv, _) ← IO.ofExcept <| PackedPerm16k.rmapToCheckedSignedPerm rm State.size
  let rmPacked := rmapOfPackedPerm State.size fwd 0
  let (prob, _, _) ← IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gGold gImpl rmPacked
  let nlE ← IO.ofExcept <| mkElabNetlistE nl
  let nlC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_elab") (mkConst ``ElabNetlist) nlE
  let g0C ← addDefC (ns ++ Name.mkSimple s!"{pfx}_gold") (mkConst ``AigerSeq) (mkAigerSeqE gGold)
  let g1C ← addDefC (ns ++ Name.mkSimple s!"{pfx}_impl") (mkConst ``AigerSeq) (mkAigerSeqE gImpl)
  let fwdC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_fwd") (mkConst ``PackedPerm16k)
    (mkPackedPermE fwd)
  let invC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_inv") (mkConst ``PackedPerm16k)
    (mkPackedPermE inv)
  let probC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_prob") (mkConst ``CecProb) (mkCecProbE prob)
  let stSzE := mkApp (mkConst ``QType.size) stE
  let hg0C ← addThmC (ns ++ Name.mkSimple s!"{pfx}_gold_eq")
    (← mkEq (mkApp2 (mkConst ``checkAigSeqEq)
      (mkAppN (mkConst ``fastCompileQSeqToAigSeq) #[inE, stE, outE, modE]) g0C)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp2 (mkConst ``checkAigSeqEq)
      (mkAppN (mkConst ``fastCompileQSeqToAigSeq) #[inE, stE, outE, modE]) g0C))
  let hnlWfC ← addThmC (ns ++ Name.mkSimple s!"{pfx}_elab_wf")
    (← mkEq (mkApp (mkConst ``Backend.fastCheckElabWf) nlC) (mkConst ``Bool.true))
    (mkBoolRefl (mkApp (mkConst ``Backend.fastCheckElabWf) nlC))
  let hg1C ← addThmC (ns ++ Name.mkSimple s!"{pfx}_impl_eq")
    (← mkEq (mkApp2 (mkConst ``checkAigSeqEq) (mkApp (mkConst ``fastElabToAigerSeq) nlC) g1C)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp2 (mkConst ``checkAigSeqEq) (mkApp (mkConst ``fastElabToAigerSeq) nlC) g1C))
  let hPermC ← addThmC (ns ++ Name.mkSimple s!"{pfx}_perm_ok")
    (← mkEq (mkApp3 (mkConst ``PackedPerm16k.checkPermBijective) stSzE fwdC invC)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp3 (mkConst ``PackedPerm16k.checkPermBijective) stSzE fwdC invC))
  let rmE := mkApp3 (mkConst ``rmapOfPackedPerm) stSzE fwdC (mkRawNatLit 0)
  let hpC ← addThmC (ns ++ Name.mkSimple s!"{pfx}_prob_eq")
    (← mkEq (mkApp2 (mkConst ``checkOptCecProbEq)
      (mkApp3 (mkConst ``Backend.fastBuildStepMiterProb) g0C g1C rmE) probC) (mkConst ``Bool.true))
    (mkBoolRefl (mkApp2 (mkConst ``checkOptCecProbEq)
      (mkApp3 (mkConst ``Backend.fastBuildStepMiterProb) g0C g1C rmE) probC))
  let hIn := mkNatRefl (mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``Nat)
    (mkApp (mkConst ``ElabNetlist.piIds) nlC)) (mkApp (mkConst ``QType.size) inE)
  let hReg := mkNatRefl (mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``ElabFlop)
    (mkApp (mkConst ``ElabNetlist.flops) nlC)) stSzE
  let hOut := mkNatRefl (mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``NetSig)
    (mkApp (mkConst ``ElabNetlist.poSigs) nlC)) (mkApp (mkConst ``QType.size) outE)
  let (hintsBA, nMerges, maxCone) := buildOutputFraigHintsBA prob
  let tPrep ← IO.monoMsNow
  let procE := mkApp (mkConst ``cecProc) (mkNatLit cecWorkCapOss)
  let (res, hPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec procE #[encodeCecProbBA prob, hintsBA] {}
  unless res.rc == 20 do throwError "{pfx}: cecProc returned rc={res.rc}"
  let tCec ← IO.monoMsNow
  let parts ← Tier1.PostKit.destructNativePost hPost 2
  let sb0E := parts.inSbs[0]!; let sb1E := parts.inSbs[1]!; let outsE := parts.outsE
  let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0E
    (mkApp (mkConst ``encodeCecProbSized) probC)
  let stepPrf := mkAppN (mkConst ``quartzSeq_singleStepEquiv_elabNetlist_of_cecPost)
    #[inE, stE, outE, modE, modWfE, g0C, hg0C, nlC, hnlWfC, g1C, hg1C,
      hIn, hReg, hOut, fwdC, invC, hPermC, mkRawNatLit 0, probC, hpC,
      sb0E, sb1E, outsE, hsb0, hPost]
  let stepTy ← Core.withCurrHeartbeats <| inferType stepPrf
  let stepC ← addThmC (ns ++ Name.mkSimple s!"{pfx}_singleStep_equiv") stepTy stepPrf
  let busEqPrf := mkAppN (mkConst ``ossBusNetlistStepEquiv_of_singleStepEquiv)
    #[inE, stE, outE, modE,
      mkAppN (mkConst ``elabNetStep) #[inE, stE, outE, nlC, hIn, hReg, hOut],
      mkAppN (mkConst ``PackedPerm16k.permFn) #[stSzE, fwdC, invC, hPermC],
      mkLambda `i .default (mkApp (mkConst ``Fin) stSzE)
        (mkApp2 (mkConst ``Nat.testBit) (mkRawNatLit 0) (mkApp (mkConst ``Fin.val) (mkBVar 0))),
      stepC]
  let busEqTy ← Core.withCurrHeartbeats <| inferType busEqPrf
  let _ ← addThmC (ns ++ Name.mkSimple s!"{pfx}_step_equiv") busEqTy busEqPrf
  let trPrf := mkAppN (mkConst ``quartzSeq_bvTraceEquiv_elabNetlist_of_cecPost)
    #[inE, stE, outE, modE, modWfE, g0C, hg0C, nlC, hnlWfC, g1C, hg1C,
      hIn, hReg, hOut, fwdC, invC, hPermC, mkRawNatLit 0, probC, hpC,
      sb0E, sb1E, outsE, hsb0, hPost]
  let trTy ← Core.withCurrHeartbeats <| inferType trPrf
  let _ ← addThmC (ns ++ Name.mkSimple s!"{pfx}_netlist_equiv") trTy trPrf
  let mut mutMsg := ""
  if withMutant then
    let gMut := { gGold with outs := gGold.outs.set! 0 (gGold.outs[0]! ^^^ 1) }
    let (probMut, _, _) ← IO.ofExcept <|
      NativeWitnessEmit.fastBuildStepMiterProb gMut gImpl rmPacked
    let (resMut, hMutPost) ← Core.withCurrHeartbeats <|
      LeanQbe.Attest.runExec procE #[encodeCecProbBA probMut, findCexHints64BA probMut] {}
    unless resMut.rc == 10 do throwError "{pfx} mutant: expected rc=10, got {resMut.rc}"
    let mParts ← Tier1.PostKit.destructNativePost hMutPost 2
    let mSbC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_mut_prob_sb") (mkConst ``SizedBytes)
      mParts.inSbs[0]!
    let mPrf := mkAppN (mkConst ``miterNonEquiv_exists_of_cecPost)
      #[mSbC, mParts.inSbs[1]!, mParts.outsE, hMutPost]
    let mTy ← Core.withCurrHeartbeats <| inferType mPrf
    let _ ← addThmC (ns ++ Name.mkSimple s!"{pfx}_mutant_nonequiv") mTy mPrf
    mutMsg := " + MUTANT SAT rc=10"
  let tEnd ← IO.monoMsNow
  IO.println s!"OssBusLiveDaric [{pfx}]: PASS ZERO-GAP UNSAT rc=20{mutMsg} | \
{gImpl.L} FF, miter(G={prob.orig.nodes.size},O={prob.outs.length},merges={nMerges},\
maxCone={maxCone}) | prep={tPrep - t0}ms cec={tCec - tPrep}ms mut={tEnd - tCec}ms"

/-- Map Migen `AXILiteCrossbar` PI port names to Quartz `Pxbar*In` paths. -/
def pxbarMapPi (sNames mNames : Array String) (pNm : String) (b : Nat) :
    Except String (Option (List String × Nat)) := do
  if pNm == "sys_clk" then return none
  if pNm == "sys_rst" then return some (["rst"], 0)
  let matchSlave (pfx : String) (sPath : List String) : Option (List String × Nat) :=
    if pNm == pfx ++ "_valid" then some (sPath ++ ["aw", "valid"], 0)
    else if pNm == pfx ++ "_payload_addr" then some (sPath ++ ["aw", "addr"], b)
    else if pNm == pfx ++ "_valid_1" then some (sPath ++ ["w", "valid"], 0)
    else if pNm == pfx ++ "_payload_data" then some (sPath ++ ["w", "data"], b)
    else if pNm == pfx ++ "_payload_strb" then some (sPath ++ ["w", "strb"], b)
    else if pNm == pfx ++ "_ready_2" then some (sPath ++ ["bready"], 0)
    else if pNm == pfx ++ "_valid_3" then some (sPath ++ ["ar", "valid"], 0)
    else if pNm == pfx ++ "_payload_addr_1" then some (sPath ++ ["ar", "addr"], b)
    else if pNm == pfx ++ "_ready_4" then some (sPath ++ ["rready"], 0)
    else none
  if sNames.size == 1 then
    if let some r := matchSlave sNames[0]! ["s"] then return some r
  else
    if let some r := matchSlave sNames[0]! ["s0"] then return some r
    if let some r := matchSlave sNames[1]! ["s1"] then return some r
  for idx in [0:mNames.size] do
    let pfx := mNames[idx]!
    let mp := ["m", toString idx]
    if pNm == pfx ++ "_ready" then return some (mp ++ ["awready"], 0)
    else if pNm == pfx ++ "_ready_1" then return some (mp ++ ["wready"], 0)
    else if pNm == pfx ++ "_valid_2" then return some (mp ++ ["b", "valid"], 0)
    else if pNm == pfx ++ "_payload_resp" then return some (mp ++ ["b", "resp"], b)
    else if pNm == pfx ++ "_ready_3" then return some (mp ++ ["arready"], 0)
    else if pNm == pfx ++ "_valid_4" then return some (mp ++ ["r", "valid"], 0)
    else if pNm == pfx ++ "_payload_data_1" then return some (mp ++ ["r", "data"], b)
    else if pNm == pfx ++ "_payload_resp_1" then return some (mp ++ ["r", "resp"], b)
  return none

/-- Map Quartz `Pxbar*Out` paths to Migen `AXILiteCrossbar` PO port names. -/
def pxbarMapPo (sNames mNames : Array String) (gp : List String) (gb : Nat) :
    Except String (String × Nat) := do
  let slaveRsp (pfx : String) : List String → Except String (String × Nat)
    | ["awready"] => .ok (pfx ++ "_ready", 0)
    | ["wready"] => .ok (pfx ++ "_ready_1", 0)
    | ["b", "valid"] => .ok (pfx ++ "_valid_2", 0)
    | ["b", "resp"] => .ok (pfx ++ "_payload_resp", gb)
    | ["arready"] => .ok (pfx ++ "_ready_3", 0)
    | ["r", "valid"] => .ok (pfx ++ "_valid_4", 0)
    | ["r", "data"] => .ok (pfx ++ "_payload_data_1", gb)
    | ["r", "resp"] => .ok (pfx ++ "_payload_resp_1", gb)
    | other => .error s!"slaveRsp {other}"
  let masterReq (pfx : String) : List String → Except String (String × Nat)
    | ["aw", "valid"] => .ok (pfx ++ "_valid", 0)
    | ["aw", "addr"] => .ok (pfx ++ "_payload_addr", gb)
    | ["w", "valid"] => .ok (pfx ++ "_valid_1", 0)
    | ["w", "data"] => .ok (pfx ++ "_payload_data", gb)
    | ["w", "strb"] => .ok (pfx ++ "_payload_strb", gb)
    | ["bready"] => .ok (pfx ++ "_ready_2", 0)
    | ["ar", "valid"] => .ok (pfx ++ "_valid_3", 0)
    | ["ar", "addr"] => .ok (pfx ++ "_payload_addr_1", gb)
    | ["rready"] => .ok (pfx ++ "_ready_4", 0)
    | other => .error s!"masterReq {other}"
  match gp with
  | "s" :: sub => slaveRsp sNames[0]! sub
  | "s0" :: sub => slaveRsp sNames[0]! sub
  | "s1" :: sub => slaveRsp sNames[1]! sub
  | "m" :: idxStr :: sub =>
    let some idx := idxStr.toNat? | .error s!"bad m idx {idxStr}"
    masterReq mNames[idx]! sub
  | other => .error s!"pxbar po {other}"

private def mapPxbarSlaveFlop (qMap : Std.HashMap (String × Nat) Nat)
    (isWr : Bool) (nS : Nat) (sIdx : Nat) (sPfx : String) (sub : List String) (gb : Nat) :
    Except String RMapEntry := do
  let inst :=
    if isWr then "axil_crossbar.axil_crossbar_wr_inst"
    else "axil_crossbar.axil_crossbar_rd_inst"
  let sif := s!"{inst}.s_ifaces[{sIdx}]"
  match sub with
  | ["sFifo", "fifo_wr_ptr_reg"] => lookupFlop qMap (s!"{sif}.fifo_wr_ptr_reg", gb)
  | ["sFifo", "fifo_rd_ptr_reg"] => lookupFlop qMap (s!"{sif}.fifo_rd_ptr_reg", gb)
  | ["sFifo", "fifo_select", kStr] => lookupFlop qMap (s!"{sif}.fifo_select[{kStr}]", gb)
  | ["sFifo", "fifo_decerr", kStr] => lookupFlop qMap (s!"{sif}.fifo_decerr[{kStr}]", 0)
  | ["sFifo", "fifo_rd_select_reg"] =>
    if isWr then lookupFlop qMap (s!"{sif}.b_select", gb)
    else lookupFlop qMap (s!"{sif}.fifo_rd_select_reg", gb)
  | ["sFifo", "fifo_rd_decerr_reg"] =>
    if isWr then lookupFlop qMap (s!"{sif}.b_decerr", 0)
    else lookupFlop qMap (s!"{sif}.fifo_rd_decerr_reg", 0)
  | ["sFifo", "fifo_rd_valid_reg"] =>
    if isWr then lookupFlop qMap (s!"{sif}.b_valid", 0)
    else lookupFlop qMap (s!"{sif}.fifo_rd_valid_reg", 0)
  | ["sFifo", "fifo_half_full_reg"] => lookupFlop qMap (s!"{sif}.fifo_half_full_reg", 0)
  | ["sAddr", "state_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.state_reg", 0)
  | ["sAddr", "s_axil_aready_reg"] =>
    if nS == 1 then
      lookupFlop qMap
        (if isWr then s!"{inst}.int_s_axil_awready" else s!"{inst}.int_s_axil_arready", 0)
    else lookupFlop qMap (s!"{sif}.addr_inst.s_axil_aready", 0)
  | ["sAddr", "m_select_reg"] => lookupFlop qMap (s!"{sif}.a_select", gb)
  | ["sAddr", "m_axil_avalid_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.m_axil_avalid", 0)
  | ["sAddr", "m_decerr_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.m_decerr_reg", 0)
  | ["sAddr", "m_wc_valid_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.m_wc_valid", 0)
  | ["sAddr", "m_rc_valid_reg"] => lookupFlop qMap (s!"{sif}.addr_inst.m_rc_valid", 0)
  | ["sWCtl", "w_select_reg"] => lookupFlop qMap (s!"{sif}.w_select_reg", gb)
  | ["sWCtl", "w_drop_reg"] => lookupFlop qMap (s!"{sif}.w_drop_reg", 0)
  | ["sWCtl", "w_select_valid_reg"] => lookupFlop qMap (s!"{sif}.w_select_valid_reg", 0)
  | ["sReg", "aw", "s_axil_aready_reg"] => lookupFlop qMap (s!"{sPfx}_ready", 0)
  | ["sReg", "aw", "m_axil_aaddr_reg"] =>
    lookupFlop qMap (s!"{inst}.int_s_axil_awaddr", sIdx * 32 + gb)
  | ["sReg", "aw", "m_axil_avalid_reg"] =>
    if nS == 1 then lookupFlop qMap (s!"{inst}.int_s_axil_awvalid", 0)
    else lookupFlop qMap (s!"{sif}.addr_inst.s_axil_avalid", 0)
  | ["sReg", "w", "s_axil_wready_reg"] => lookupFlop qMap (s!"{sPfx}_ready_1", 0)
  | ["sReg", "w", "m_axil_wdata_reg"] =>
    lookupFlop qMap (s!"{inst}.int_s_axil_wdata", sIdx * 32 + gb)
  | ["sReg", "w", "m_axil_wstrb_reg"] =>
    lookupFlop qMap (s!"{inst}.int_s_axil_wstrb", sIdx * 4 + gb)
  | ["sReg", "w", "m_axil_wvalid_reg"] =>
    if nS == 1 then lookupFlop qMap (s!"{inst}.int_s_axil_wvalid", 0)
    else lookupFlop qMap (s!"{sif}.reg_inst.genblk2.m_axil_wvalid_reg", 0)
  | ["sReg", "w", "temp_m_axil_wdata_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_m_axil_wdata_reg", gb)
  | ["sReg", "w", "temp_m_axil_wstrb_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_m_axil_wstrb_reg", gb)
  | ["sReg", "w", "temp_m_axil_wvalid_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_m_axil_wvalid_reg", 0)
  | ["sReg", "b", "m_axil_bready_reg"] => lookupFlop qMap (s!"{sif}.m_axil_bready_mux", 0)
  | ["sReg", "b", "s_axil_bresp_reg"] => lookupFlop qMap (s!"{sPfx}_payload_resp", gb)
  | ["sReg", "b", "s_axil_bvalid_reg"] => lookupFlop qMap (s!"{sPfx}_valid_2", 0)
  | ["sReg", "ar", "s_axil_aready_reg"] => lookupFlop qMap (s!"{sPfx}_ready_3", 0)
  | ["sReg", "ar", "m_axil_aaddr_reg"] =>
    lookupFlop qMap (s!"{inst}.int_s_axil_araddr", sIdx * 32 + gb)
  | ["sReg", "ar", "m_axil_avalid_reg"] =>
    if nS == 1 then lookupFlop qMap (s!"{inst}.int_s_axil_arvalid", 0)
    else lookupFlop qMap (s!"{sif}.addr_inst.s_axil_avalid", 0)
  | ["sReg", "r", "m_axil_rready_reg"] => lookupFlop qMap (s!"{sif}.m_axil_rready_mux", 0)
  | ["sReg", "r", "s_axil_rdata_reg"] => lookupFlop qMap (s!"{sPfx}_payload_data_1", gb)
  | ["sReg", "r", "s_axil_rresp_reg"] => lookupFlop qMap (s!"{sPfx}_payload_resp_1", gb)
  | ["sReg", "r", "s_axil_rvalid_reg"] => lookupFlop qMap (s!"{sPfx}_valid_4", 0)
  | ["sReg", "r", "temp_s_axil_rdata_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_s_axil_rdata_reg", gb)
  | ["sReg", "r", "temp_s_axil_rresp_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_s_axil_rresp_reg", gb)
  | ["sReg", "r", "temp_s_axil_rvalid_reg"] =>
    lookupFlop qMap (s!"{sif}.reg_inst.genblk2.temp_s_axil_rvalid_reg", 0)
  | other => .error s!"slave flop {other}"

private def mapPxbarMasterFlop (qMap : Std.HashMap (String × Nat) Nat)
    (isWr : Bool) (mIdx : Nat) (mPfx : String) (sub : List String) (gb : Nat) :
    Except String RMapEntry := do
  let inst :=
    if isWr then "axil_crossbar.axil_crossbar_wr_inst"
    else "axil_crossbar.axil_crossbar_rd_inst"
  let mif := s!"{inst}.m_ifaces[{mIdx}]"
  match sub with
  | ["fifo", "fifo_wr_ptr_reg"] => lookupFlop qMap (s!"{mif}.fifo_wr_ptr_reg", gb)
  | ["fifo", "fifo_rd_ptr_reg"] => lookupFlop qMap (s!"{mif}.fifo_rd_ptr_reg", gb)
  | ["fifo", "fifo_half_full_reg"] => lookupFlop qMap (s!"{mif}.fifo_half_full_reg", 0)
  | ["fifo", "fifo_select", kStr] => lookupFlop qMap (s!"{mif}.fifo_select[{kStr}]", 0)
  | ["wCtl", "w_select_reg"] => lookupFlop qMap (s!"{mif}.w_select_reg", 0)
  | ["wCtl", "w_select_valid_reg"] => lookupFlop qMap (s!"{mif}.w_select_valid_reg", 0)
  | ["wCtl", "w_select_new_reg"] => lookupFlop qMap (s!"{mif}.w_select_new_reg", 0)
  | ["arb", "grant_reg"] => lookupFlop qMap (s!"{mif}.a_arb_inst.grant", 0)
  | ["arb", "grant0"] => lookupFlop qMap (s!"{mif}.a_arb_inst.grant", 0)
  | ["arb", "grant_encoded"] => lookupFlop qMap (s!"{mif}.a_arb_inst.grant_encoded", 0)
  | ["arb", "grant_valid"] => lookupFlop qMap (s!"{mif}.a_arb_inst.grant_valid", 0)
  | ["arb", "mask_reg"] => lookupFlop qMap (s!"{mif}.a_arb_inst.mask_reg", gb)
  | ["reg", "s_axil_aready_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk1.genblk1.s_axil_arready_reg", 0)
  | ["reg", "m_axil_aaddr_reg"] => lookupFlop qMap (s!"{mPfx}_payload_addr_1", gb)
  | ["reg", "m_axil_avalid_reg"] => lookupFlop qMap (s!"{mPfx}_valid_3", 0)
  | ["reg", "aw", "s_axil_aready_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk1.genblk1.s_axil_awready_reg", 0)
  | ["reg", "aw", "m_axil_aaddr_reg"] => lookupFlop qMap (s!"{mPfx}_payload_addr", gb)
  | ["reg", "aw", "m_axil_avalid_reg"] => lookupFlop qMap (s!"{mPfx}_valid", 0)
  | ["reg", "w", "s_axil_wready_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk2.s_axil_wready_reg", 0)
  | ["reg", "w", "m_axil_wdata_reg"] => lookupFlop qMap (s!"{mPfx}_payload_data", gb)
  | ["reg", "w", "m_axil_wstrb_reg"] => lookupFlop qMap (s!"{mPfx}_payload_strb", gb)
  | ["reg", "w", "m_axil_wvalid_reg"] => lookupFlop qMap (s!"{mPfx}_valid_1", 0)
  | ["reg", "w", "temp_m_axil_wdata_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk2.temp_m_axil_wdata_reg", gb)
  | ["reg", "w", "temp_m_axil_wstrb_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk2.temp_m_axil_wstrb_reg", gb)
  | ["reg", "w", "temp_m_axil_wvalid_reg"] =>
    lookupFlop qMap (s!"{mif}.reg_inst.genblk2.temp_m_axil_wvalid_reg", 0)
  | other => .error s!"master flop {other}"

/-- Build the exact 1:1 `RMap` (`impl → gold`) for any `oss_pxbar_*_gl.v` crossbar netlist. -/
def buildPxbarRMap (sNames mNames : Array String)
    (qMap : Std.HashMap (String × Nat) Nat) (stPaths : Array (List String × Nat)) :
    Except String RMap := do
  let nS := sNames.size
  let mut es : Array RMapEntry := Array.mkEmpty stPaths.size
  for (gp, gb) in stPaths do
    let e ← match gp with
      | "wr" :: "s" :: sub => mapPxbarSlaveFlop qMap true nS 0 sNames[0]! sub gb
      | "wr" :: "s0" :: sub => mapPxbarSlaveFlop qMap true nS 0 sNames[0]! sub gb
      | "wr" :: "s1" :: sub => mapPxbarSlaveFlop qMap true nS 1 sNames[1]! sub gb
      | "rd" :: "s" :: sub => mapPxbarSlaveFlop qMap false nS 0 sNames[0]! sub gb
      | "rd" :: "s0" :: sub => mapPxbarSlaveFlop qMap false nS 0 sNames[0]! sub gb
      | "rd" :: "s1" :: sub => mapPxbarSlaveFlop qMap false nS 1 sNames[1]! sub gb
      | "wr" :: "m" :: idxStr :: sub =>
        let some idx := idxStr.toNat? | .error "bad m idx"
        mapPxbarMasterFlop qMap true idx mNames[idx]! sub gb
      | "rd" :: "m" :: idxStr :: sub =>
        let some idx := idxStr.toNat? | .error "bad m idx"
        mapPxbarMasterFlop qMap false idx mNames[idx]! sub gb
      | other => .error s!"pxbar flop {other}"
    es := es.push e
  .ok { entries := es, piConsts := [] }

end

end Bao1xOssBusNetlist.OssBusRefinesBridge
