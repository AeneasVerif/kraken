/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShiftImg
public import LeanQbe.T.Examples.NumOpt.Proc.VarProShift
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import Init.Data.Rat.Lemmas
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization & E2E Chaining for `SHF1` (`21` fns, `1` export)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenVarProShiftReal : Realization byteSem bwenVarProShiftUnit` (`@[native_realization]`).
- `bwenVarProShiftX64_spec`: closed host-free x86-64 `CodeImage.Spec` under `byteSem`.
- `bwenVarProShiftX64_sound`: closed x86-64 byte-level witness extraction
  (`BwenVarProShiftWitness`).
- `bwenVarProShiftX64_wp`: unfolded machine-level omnisemantic `Eventually (byteStep1 ...)` `Wp`
  under `X64ConformingCall ... maxNativeStack` preserving `st.pc = ra ∧ calleeSavedOk ∧ spRestored
  ∧ (rax = 0#64 ∨ rax = 1#64)` with standalone `∃ P, decodeProbWords pws = some P`!
- `varpro_shift_x64_empty_prob_impossible` & `varpro_shift_x64_empty_out_impossible`: negative
  non-vacuity checks directly on closed x86-64 `bwenVarProShiftImg.Returns`.
- `varpro_shift_dual_shard_e2e_archimedean`: end-to-end closed x86-64 chaining
  `bwenVarProShiftImg` → `bwenDualShardImg` certifying `(tol + 2 * δ_shift)`-optimality on
  `varProShiftedConvexObjR` over **every `[ArchimedeanField R]`**.
- `varpro_shift_l0c1_e2e_archimedean`: end-to-end closed x86-64 chaining
  `bwenVarProShiftImg` → `bwenL0CardCheckerImg` certifying `(tol + 2 * δ_shift)`-Top-`M` Rashomon
  optimality on `varProShiftedL0ObjR` (plus certified strict improvement over `δ = 0` via
  `varpro_shift_strict_improvement_R`!) over **every `[ArchimedeanField R]`**.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open Kraken.X64
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ArchimedeanLift
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
open LeanQbe.T.Examples.NumOpt.Amd64.DualShard
open LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Closed `byteSem` Realization & `CodeImage.Spec` -/

public theorem bwenVarProShiftImg_ok :
    ImageOk bwenVarProShiftImg ["bwen_varpro_shift_apply_bytes"] :=
  ImageOk.of_checkValidNat bwenVarProShiftImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenVarProShiftUnit` (`21` fns,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenVarProShiftReal :
    Realization byteSem bwenVarProShiftUnit :=
  realizeLinked_inlinePlan bwenVarProShiftUnit varProShiftInlPlan
    bwenVarProShiftCert (by decide)
    bwenVarProShiftImg ["bwen_varpro_shift_apply_bytes"]
    bwenVarProShiftImg_ok
    bwenVarProShiftImg.hostOf bwenVarProShiftImg.loaded
    bwenVarProShift_abiClean bwenVarProShift_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_varpro_shift_apply_bytes`. -/
public theorem bwenVarProShiftX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVarProShiftImg.Spec byteSem (bwenVarProShiftDom workLen outLen)
      "bwen_varpro_shift_apply_bytes"
      (bwenVarProShiftAbi workLen outLen) (bwenVarProShiftPost outLen) :=
  bwenVarProShiftReal.lift List.mem_cons_self
    (bwenVarProShift_callSpec workLen outLen hout)

/-- Closed x86-64 byte-level soundness for `bwen_varpro_shift_apply_bytes` (`<= std3`). -/
public theorem bwenVarProShiftX64_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    (houtFit : shf1OutHdrBytes + ins[0].length ≤ outLen)
    (hdom : bwenVarProShiftDom workLen outLen ins = true)
    (hret : bwenVarProShiftImg.Returns byteSem "bwen_varpro_shift_apply_bytes"
      (bwenVarProShiftAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ outBs : List UInt8, obs.outs = #[outBs] ∧ BwenVarProShiftWitness ins[0] ins[1] outBs :=
  bwen_varpro_shift_sound workLen outLen hout hi houtFit
    (bwenVarProShiftReal.returns (P := bwenVarProShiftProc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-! ## 2. Unfolded Machine-Level Omnisemantic `Wp` (`Eventually byteStep1`) -/

/-- **Unfolded Machine-Level Omnisemantic `Wp` (`Eventually (byteStep1 bwenVarProShiftImg)`):**
For EVERY SysV-conforming initial x86-64 machine state `s` and EVERY execution trace of the linked
21-function x86-64 bytes `bwenVarProShiftImg` at `"bwen_varpro_shift_apply_bytes"`, execution halts
cleanly at `st.pc = ra`, restores callee-saved registers & `rsp`, returns `rax ∈ {0, 1}`, and
whenever `rax = 1`, the output arena bytes `outBs` satisfy the full standalone
`BwenVarProShiftWitness ins[0] ins[1] outBs` (`∃ P`, `∃ Psh`, `Psh.X = P.X`, `SameRegAndBox P Psh`,
exact shift perturbation bounds `‖y_out - T_{-δ} y‖₂² ≤ err2_hi` and
`‖y_out - T_{-δ} y‖_∞ ≤ max_err_hi`, all `SHF1` header bindings, all decoded `f64` values finite,
`<= std3`). -/
public theorem bwenVarProShiftX64_wp (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    (houtFit : shf1OutHdrBytes + ins[0].length ≤ outLen)
    (hdom : bwenVarProShiftDom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenVarProShiftImg.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenVarProShiftImg.entry? "bwen_varpro_shift_apply_bytes" = some off)
    (hoff : off < bwenVarProShiftImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenVarProShiftImg baseAddr
      (bwenVarProShiftAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenVarProShiftImg baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∃ outBs : List UInt8,
            ArenaReadsOuts st.data.dmem scrBufs
              (bwenVarProShiftAbi workLen outLen).outs #[outBs] ∧
            BwenVarProShiftWitness ins[0] ins[1] outBs))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenVarProShiftX64_spec workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨outBs, hO, hW⟩ :=
          bwen_varpro_shift_witness_of_post outLen hi houtFit hq hrc
        dsimp only at hO; rw [hO] at houts
        exact ⟨outBs, houts, hW⟩⟩)
    hev

/-! ## 3. Negative Non-Vacuity Theorems on Closed x86-64 `bwenVarProShiftImg` -/

/-- Negative non-vacuity check 1 (x86-64): empty `prob_buf` can NEVER cause `bwenVarProShiftImg`
to return `obs.rc = 1#64`. -/
public theorem varpro_shift_x64_empty_prob_impossible (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    (hempty : ins[0] = [])
    (houtFit : shf1OutHdrBytes ≤ outLen)
    (hdom : bwenVarProShiftDom workLen outLen ins = true)
    (hret : bwenVarProShiftImg.Returns byteSem "bwen_varpro_shift_apply_bytes"
      (bwenVarProShiftAbi workLen outLen) ins obs) :
    obs.rc ≠ 1#64 := by
  intro hrc
  have hfit' : shf1OutHdrBytes + ins[0].length ≤ outLen := by rw [hempty]; simpa using houtFit
  obtain ⟨outBs, _, hW⟩ := bwenVarProShiftX64_sound workLen outLen hout hi hfit' hdom hret hrc
  rw [hempty] at hW
  exact varpro_shift_empty_prob_impossible ins[1] outBs hW

/-- Negative non-vacuity check 2 (x86-64): empty output slice (`outLen = 0`) can NEVER hold a
`BwenVarProShiftWitness`. -/
public theorem varpro_shift_x64_empty_out_impossible (pb sb : List UInt8) :
    ¬ BwenVarProShiftWitness pb sb [] :=
  varpro_shift_empty_out_impossible pb sb

/-! ## 4. E2E Compositional Perturbation Transfer (`DualShard` & `L0C1`, `[ArchimedeanField R]`) -/

private theorem finSum_castV_rat {n1 n2 : Nat} (h : n1 = n2) (f : Fin n2 → Rat) :
    finSum (fun i : Fin n1 => f ⟨i.val, by omega⟩) = finSum f := by
  subst h; rfl

private theorem sameRegAndBox_curv {P Psh : UnifiedProb}
    (hN : Psh.n = P.n) (hsame : SameRegAndBox P Psh)
    (hX : ∀ (i : Fin P.n) (j : Fin P.p),
      Psh.X ⟨i.val, by omega⟩ ⟨j.val, by have := hsame.hp; omega⟩ = P.X i j)
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) :
    ∀ j : Fin Psh.p, 0 < finSum (fun i => ratSq (Psh.X i j)) + Psh.rho j := fun j => by
  have hjP : j.val < P.p := by have := hsame.hp; omega
  let jP : Fin P.p := ⟨j.val, hjP⟩
  have hsum : finSum (fun i : Fin Psh.n => ratSq (Psh.X i j)) =
      finSum (fun i : Fin P.n => ratSq (P.X i jP)) := by
    rw [← finSum_castV_rat hN (fun i : Fin P.n => ratSq (P.X i jP))]
    have hfn : (fun i : Fin Psh.n => ratSq (Psh.X i j)) =
        (fun i : Fin Psh.n => ratSq (P.X ⟨i.val, by omega⟩ jP)) := by
      funext i
      have hxi := hX ⟨i.val, by omega⟩ jP
      have hcast : Psh.X ⟨i.val, by omega⟩ ⟨jP.val, by have := hsame.hp; omega⟩ = Psh.X i j := rfl
      rw [← hcast, hxi]
    rw [hfn]
  have hrho : Psh.rho j = P.rho jP := hsame.hrho jP
  rw [hsum, hrho]
  exact hcurv jP

private theorem sameRegAndBox_l0c1Valid {P Psh : UnifiedProb}
    (hsame : SameRegAndBox P Psh)
    {lam0 : RVec P.p} {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat}
    (hValSh : L0C1ValidProb Psh
      (fun j => lam0 ⟨j.val, by have := hsame.hp; omega⟩)
      flags nComps (fun j => compId ⟨j.val, by have := hsame.hp; omega⟩)) :
    L0C1ValidProb P lam0 flags nComps compId := by
  obtain ⟨hng, hgk, hpLe, hjOk, hcomp⟩ := hValSh
  refine ⟨by rw [← hsame.hng]; exact hng, ?_, by rw [← hsame.hp]; exact hpLe, ?_, ?_⟩
  · intro g
    have hgSh : g.val < Psh.effNg := by
      dsimp only [UnifiedProb.effNg] at g ⊢; rw [hsame.hng]; exact g.isLt
    have h1 := hsame.hgKind g
    rw [← h1]; exact hgk ⟨g.val, hgSh⟩
  · intro j
    have hjSh : j.val < Psh.p := by have := hsame.hp; omega
    have h1 := hjOk ⟨j.val, hjSh⟩
    rw [hsame.hlo j, hsame.hhi j] at h1
    exact h1
  · by_cases hcd : l0c1HasCompDist flags = true
    · simp only [hcd, ↓reduceIte] at hcomp ⊢
      obtain ⟨h1, h2, h3⟩ := hcomp
      refine ⟨h1, by rw [← hsame.hp]; exact h2, fun j => h3 ⟨j.val, by have := hsame.hp; omega⟩⟩
    · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hcomp ⊢
      exact hcomp

private theorem toL0C1BwenProb_objR_eq {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) {flags : BitVec 64} {nComps : Nat}
    {compId : Fin P.p → Nat} (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (β : Fin P.p → R) :
    (toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv).objR β =
      varProUnshiftedL0ObjR P lam0 β := by
  unfold L0BwenProb.objR L0BwenProb.primalL0CoordR BwenProblem.resR BwenProblem.matVecR
    BwenProblem.penCoordR toL0C1BwenProb UnifiedProb.toBwenProblem
    varProUnshiftedL0ObjR UnifiedProb.resR UnifiedProb.matVecR UnifiedProb.penCoordR
  rfl

private theorem supportSizeR_castV {R : Type u} [ArchimedeanField R] {p1 p2 : Nat}
    (hp : p1 = p2) (β : Fin p2 → R) :
    supportSizeR (fun j : Fin p1 => β ⟨j.val, by omega⟩) = supportSizeR β := by
  subst hp; rfl

private theorem sameRegAndBox_l0c1FeasR {R : Type u} [ArchimedeanField R]
    {P Psh : UnifiedProb} (hN : Psh.n = P.n) (hsame : SameRegAndBox P Psh)
    (hX : ∀ (i : Fin P.n) (j : Fin P.p),
      Psh.X ⟨i.val, by omega⟩ ⟨j.val, by have := hsame.hp; omega⟩ = P.X i j)
    {lam0 : RVec P.p} {flags : BitVec 64} {nComps K : Nat} {dmin : Rat}
    {compId : Fin P.p → Nat}
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hValSh : L0C1ValidProb Psh
      (fun j => lam0 ⟨j.val, by have := hsame.hp; omega⟩)
      flags nComps (fun j => compId ⟨j.val, by have := hsame.hp; omega⟩))
    (β : Fin P.p → R) :
    L0C1FeasR (sameRegAndBox_l0c1Valid hsame hValSh) loVal hiVal hlo hhi hcurv K dmin β ↔
      L0C1FeasR hValSh
        (fun j => loVal ⟨j.val, by have := hsame.hp; omega⟩)
        (fun j => hiVal ⟨j.val, by have := hsame.hp; omega⟩)
        (fun j => by
          have hj : j.val < P.p := by have := hsame.hp; omega
          rw [hsame.hlo ⟨j.val, hj⟩]; exact hlo ⟨j.val, hj⟩)
        (fun j => by
          have hj : j.val < P.p := by have := hsame.hp; omega
          rw [hsame.hhi ⟨j.val, hj⟩]; exact hhi ⟨j.val, hj⟩)
        (sameRegAndBox_curv hN hsame hX hcurv) K dmin
        (fun j => β ⟨j.val, by have := hsame.hp; omega⟩) := by
  unfold L0C1FeasR BwenProblem.BoxFeasR toL0C1BwenProb UnifiedProb.toBwenProblem
    CardFeasR MinEffectFeasR CompDisjointFeasR
  dsimp only
  have hp := hsame.hp
  rw [supportSizeR_castV hp β]
  constructor
  · rintro ⟨hbox, hcard, hme, hcd⟩
    refine ⟨fun j => hbox ⟨j.val, by omega⟩, hcard,
      fun h j => hme h ⟨j.val, by omega⟩,
      fun h j1 j2 hne hc => hcd h ⟨j1.val, by omega⟩ ⟨j2.val, by omega⟩
        (fun heq => hne (Fin.ext (by have h1 := congrArg Fin.val heq; exact h1))) hc⟩
  · rintro ⟨hbox, hcard, hme, hcd⟩
    refine ⟨fun j => hbox ⟨j.val, by omega⟩, hcard,
      fun h j => hme h ⟨j.val, by omega⟩,
      fun h j1 j2 hne hc => hcd h ⟨j1.val, by omega⟩ ⟨j2.val, by omega⟩
        (fun heq => hne (Fin.ext (by have h1 := congrArg Fin.val heq; exact h1))) hc⟩

private theorem arch_sub_le_of_sub_le {R : Type u} [ArchimedeanField R] {a b c : R}
    (h : a - c ≤ b) : a - b ≤ c := by
  have h1 := add_le_add_right h (c + -b)
  rw [sub_eq_add_neg, add_assoc, ← add_assoc (-c) c (-b), neg_add_cancel, zero_add] at h1
  rw [← add_assoc, add_comm b c, add_assoc, add_neg_cancel, add_zero] at h1
  rwa [sub_eq_add_neg]

/-- **End-to-End Closed x86-64 Chaining — `bwenVarProShiftImg` → `bwenDualShardImg`
(`<= std3`, `[ArchimedeanField R]`):**
Chains a certified x86-64 shift-applier run (`rc = 1#64`, producing `P_shifted` with `‖y_out -
T_{-δ} y‖₂² ≤ err2_hi`) directly into a certified x86-64 `DualShard` single-call convex check
(`rc = 1#64` on `P_shifted`), certifying `(tol + 2 * (ε_y * R_r + ½ ε_y²))`-optimality on the
**exact shifted-spectrum convex objective** `varProShiftedConvexObjR P mode δ` over **EVERY
`[ArchimedeanField R]`** (`ℝ^p`)! -/
public theorem varpro_shift_dual_shard_e2e_archimedean {R : Type u} [ArchimedeanField R]
    (wLenSh outLenSh wLenDs outLenDs : Nat)
    (houtSh : outLenSh ≤ wLenSh := by omega) (houtDs : outLenDs ≤ wLenDs := by omega)
    {insSh insDs : Array (List UInt8)} {obsSh obsDs : NativeObs}
    (hiSh : 1 < insSh.size) (hiDs : 1 < insDs.size)
    (houtFitSh : shf1OutHdrBytes + insSh[0].length ≤ outLenSh)
    (hdomSh : bwenVarProShiftDom wLenSh outLenSh insSh = true)
    (hretSh : bwenVarProShiftImg.Returns byteSem "bwen_varpro_shift_apply_bytes"
      (bwenVarProShiftAbi wLenSh outLenSh) insSh obsSh)
    (hrcSh : obsSh.rc = 1#64)
    {cwsDs : List (BitVec 64)} (hcDs : bytes64 cwsDs = insDs[1])
    (hchain : ∀ outBsSh : List UInt8, obsSh.outs = #[outBsSh] →
      insDs[0] = (outBsSh.drop shf1OutHdrBytes).take insSh[0].length)
    (hdomDs : bwenDualShardDom wLenDs outLenDs insDs = true)
    (hretDs : bwenDualShardImg.Returns byteSem "bwen_dual_shard_check_single_bytes"
      (bwenDualShardAbi wLenDs outLenDs) insDs obsDs)
    (hrcDs : obsDs.rc = 1#64) :
    ∃ (outBsSh : List UInt8) (pws sws ows outPws : List (BitVec 64)) (P Psh : UnifiedProb)
      (mode : ShiftMode) (deltaHatBit err2HiBit maxErrHiBit : BitVec 64),
      obsSh.outs = #[outBsSh] ∧
      bytes64 pws = insSh[0] ∧ bytes64 sws = insSh[1] ∧
      bytes64 ows = outBsSh.take shf1OutHdrBytes ∧
      bytes64 outPws = (outBsSh.drop shf1OutHdrBytes).take insSh[0].length ∧
      decodeProbWords pws = some P ∧ decodeProbWords outPws = some Psh ∧
      sws.getD 2 0#64 = deltaHatBit ∧
      ows.getD 1 0#64 = err2HiBit ∧ ows.getD 2 0#64 = maxErrHiBit ∧
      f64IsFinite deltaHatBit = true ∧
      f64IsFinite err2HiBit = true ∧ 0 ≤ f64ValRat err2HiBit ∧
      f64IsFinite maxErrHiBit = true ∧ 0 ≤ f64ValRat maxErrHiBit ∧
      let tolRat := f64ValRat (cwsDs.getD 0 0#64)
      let βHat : Fin P.p → R := fun j =>
        ofRat (f64ValRat (((cwsDs.drop 2).take P.p).getD j.val 0#64))
      ∃ sHat : Fin P.effNg → R, P.BoxFeasR βHat ∧ P.NormBoundsR βHat sHat ∧
        ∀ {εY Rr : R}, 0 ≤ εY → 0 ≤ Rr →
          ofRat (R := R) (f64ValRat err2HiBit) ≤ sqR εY →
          (∀ β : Fin P.p → R, P.BoxFeasR β →
            normSqR (varProShiftedResR P mode (f64ValRat deltaHatBit) β) ≤ sqR Rr) →
          let δShift : R := εY * Rr + ofRat (1 / 2) * sqR εY
          ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
            P.BoxFeasR β' → P.NormBoundsR β' s' →
            varProShiftedConvexObjR P mode (f64ValRat deltaHatBit) βHat sHat -
              varProShiftedConvexObjR P mode (f64ValRat deltaHatBit) β' s' ≤
              ofRat tolRat + ofRat 2 * δShift := by
  obtain ⟨outBsSh, houtsSh, hW⟩ :=
    bwenVarProShiftX64_sound wLenSh outLenSh houtSh hiSh houtFitSh hdomSh hretSh hrcSh
  obtain ⟨pws, sws, ows, outPws, P, Psh, hN, hsame, mode, deltaHatBit, deltaMaxBit, err2HiBit,
    maxErrHiBit, hpB, hsB, howsB, houtPwsB, _, hdecP, hdecPsh, _, hXeq, _, _, _, _,
    hdHatW, _, hdHatF, _, _, _, _, _, _, herr2W, hmaxErrW, _, _, _, _, _,
    herr2F, herr2NN, hmaxF, hmaxNN, hErrY, _⟩ := hW
  have hpDs : bytes64 outPws = insDs[0] := houtPwsB.trans (hchain outBsSh houtsSh).symm
  have hDsRet : (bwenDualShardSingleProc wLenDs outLenDs houtDs).Returns insDs obsDs :=
    bwenDualShardReal.returns (P := bwenDualShardSingleProc wLenDs outLenDs houtDs)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdomDs hretDs
  have hDsSound := (bwen_dual_shard_single_sound hDsRet hrcDs hiDs hpDs hdecPsh hcDs).1
  obtain ⟨sβSh, hβSh, hsβSh, hgapSh⟩ := hDsSound
  let tolRat := f64ValRat (cwsDs.getD 0 0#64)
  let βShRat : RVec Psh.p := fun j => f64ValRat (((cwsDs.drop 2).take Psh.p).getD j.val 0#64)
  let βHat : Fin P.p → R := fun j => ofRat (f64ValRat (((cwsDs.drop 2).take P.p).getD j.val 0#64))
  let sHat : Fin P.effNg → R := fun g =>
    ofRat (sβSh ⟨g.val, by dsimp only [UnifiedProb.effNg] at g ⊢; rw [hsame.hng]; exact g.isLt⟩)
  have hβCast : (fun j : Fin Psh.p => βHat ⟨j.val, by have := hsame.hp; omega⟩) =
      (fun j : Fin Psh.p => ofRat (R := R) (βShRat j)) := by
    funext j; dsimp only [βHat, βShRat]
    have htake : List.take P.p (List.drop 2 cwsDs) = List.take Psh.p (List.drop 2 cwsDs) := by
      congr 1; exact hsame.hp.symm
    rw [htake]
  have hsCast : (fun g : Fin Psh.effNg =>
      sHat ⟨g.val, by dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩) =
      (fun g : Fin Psh.effNg => ofRat (R := R) (sβSh g)) := by
    funext g; dsimp only [sHat]
  have hβHatFeas : P.BoxFeasR βHat := by
    refine (sameRegAndBox_boxFeasR hsame βHat).mp ?_
    rw [hβCast]; exact (Psh.boxFeasR_ofRat_iff βShRat).mpr hβSh
  have hsHatNb : P.NormBoundsR βHat sHat := by
    refine (sameRegAndBox_normBoundsR hsame βHat sHat).mp ?_
    rw [hβCast, hsCast]; exact (Psh.normBoundsR_ofRat_iff βShRat sβSh).mpr hsβSh
  have hoptR : ∀ (β' : Fin Psh.p → R) (s' : Fin Psh.effNg → R),
      Psh.BoxFeasR β' → Psh.NormBoundsR β' s' →
      Psh.objR (fun j => βHat ⟨j.val, by have := hsame.hp; omega⟩)
        (fun g => sHat ⟨g.val, by
          dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩) -
        Psh.objR β' s' ≤ ofRat tolRat := by
    intro β' s' hβ' hs'
    rw [hβCast, hsCast]
    have hlift := Psh.lift_rat_opt_to_archimedean (R := R)
      (bound := Psh.unifiedObj βShRat sβSh - tolRat)
      (fun γ sg hγ hsg => by have := hgapSh γ sg hγ hsg; grind) β' s' hβ' hs'
    rw [ofRat_sub, ← Psh.objR_ofRat] at hlift
    exact arch_sub_le_of_sub_le hlift
  refine ⟨outBsSh, pws, sws, ows, outPws, P, Psh, mode, deltaHatBit, err2HiBit, maxErrHiBit,
    houtsSh, hpB, hsB, howsB, houtPwsB, hdecP, hdecPsh, hdHatW, herr2W, hmaxErrW,
    hdHatF, herr2F, herr2NN, hmaxF, hmaxNN, sHat, hβHatFeas, hsHatNb, ?_⟩
  intro εY Rr hεY hRr hεSq hRrBd
  have hErrYR : ofRat (R := R) (normSq (vecSub (fun i : Fin P.n => Psh.y ⟨i.val, by omega⟩)
      (shiftOpVec mode P.n (-f64ValRat deltaHatBit) P.y))) ≤ sqR εY :=
    le_trans (ofRat_le hErrY) hεSq
  exact varpro_shift_convex_transferR P Psh mode (f64ValRat deltaHatBit) hsame hoptR
    (fun β hβ => varpro_shift_fit_err_boundR P Psh mode (f64ValRat deltaHatBit) hN hsame.hp hXeq
      hεY hRr hErrYR β (hRrBd β hβ))
    hβHatFeas

/-- Certified `L0C1` shifted-spectrum Top-`M` Rashomon optimality + strict improvement over `δ = 0`
over an arbitrary `[ArchimedeanField R]`. -/
@[expose] public def VarProShiftL0C1Cert {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (mode : ShiftMode) (deltaHatBit err2HiBit : BitVec 64)
    (cwsL0 : List (BitVec 64)) (poolM : Nat) (obsL0 : NativeObs)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) : Prop :=
  ∃ (outBsL0 : List UInt8) (owsL0 pHiWs pBetaWs : List (BitVec 64))
    (tolBit flagsBit kBit dminBit nCompsBit _nEventsBit : BitVec 64) (poolLen : Nat)
    (hValP : L0C1ValidProb P
      (fun j => f64ValRat (cwsL0.getD (l0c1HdrWords + j.val) 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if l0c1HasCompDist flagsBit then
        (cwsL0.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0)),
    obsL0.outs = #[outBsL0] ∧
    bytes64 owsL0 = outBsL0.take bwenOutHdrBytes ∧
    bytes64 pHiWs = (outBsL0.drop bwenOutHdrBytes).take (8 * poolM) ∧
    bytes64 pBetaWs =
      (outBsL0.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
    cwsL0.getD 2 0#64 = tolBit ∧ cwsL0.getD 3 0#64 = flagsBit ∧
    cwsL0.getD 4 0#64 = kBit ∧ cwsL0.getD 5 0#64 = dminBit ∧
    1 ≤ poolLen ∧ poolLen ≤ poolM ∧
    let lam0 : RVec P.p := fun j => f64ValRat (cwsL0.getD (l0c1HdrWords + j.val) 0#64)
    let pool := decodePool P.p pHiWs pBetaWs poolLen
    let Feas := L0C1FeasR (R := R) hValP loVal hiVal hlo hhi hcurv
      kBit.toNat (f64ValRat dminBit)
    (∀ a : Nat, a < pool.len → Feas (fun j => ofRat (pool.beta a j))) ∧
    ∀ {εY Rr : R}, 0 ≤ εY → 0 ≤ Rr →
      ofRat (R := R) (f64ValRat err2HiBit) ≤ sqR εY →
      (∀ β : Fin P.p → R, Feas β →
        normSqR (varProShiftedResR P mode (f64ValRat deltaHatBit) β) ≤ sqR Rr) →
      let δShift : R := εY * Rr + ofRat (1 / 2) * sqR εY
      (∀ β : Fin P.p → R, Feas β →
        (∀ a : Nat, a < pool.len →
          ¬ suppEqR β (fun j => ofRat (pool.beta a j))) →
        pool.len = poolM ∧ 0 < poolM ∧
          varProShiftedL0ObjR P lam0 mode (f64ValRat deltaHatBit)
              (fun j => ofRat (pool.beta (poolM - 1) j)) -
            varProShiftedL0ObjR P lam0 mode (f64ValRat deltaHatBit) β ≤
            ofRat (f64ValRat tolBit) + ofRat 2 * δShift) ∧
      (∀ a : Nat, a < pool.len → ∀ β : Fin P.p → R, Feas β →
        suppEqR β (fun j => ofRat (pool.beta a j)) →
        varProShiftedL0ObjR P lam0 mode (f64ValRat deltaHatBit)
            (fun j => ofRat (pool.beta a j)) -
          varProShiftedL0ObjR P lam0 mode (f64ValRat deltaHatBit) β ≤
          ofRat (f64ValRat tolBit) + ofRat 2 * δShift) ∧
      (∀ {P_lo0 : R},
        (∀ β : Fin P.p → R, Feas β → P_lo0 ≤ varProUnshiftedL0ObjR P lam0 β) →
        ofRat (R := R) (pool.pHi 0) + δShift < P_lo0 →
        ∀ β : Fin P.p → R, Feas β →
          varProShiftedL0ObjR P lam0 mode (f64ValRat deltaHatBit)
              (fun j => ofRat (pool.beta 0 j)) <
            varProUnshiftedL0ObjR P lam0 β)

private theorem l0c1_pure_shift_transfer {R : Type u} [ArchimedeanField R]
    {P Psh : UnifiedProb} {mode : ShiftMode} {δ err2 tol dmin : Rat}
    {lam0 : RVec P.p} {flags : BitVec 64} {nComps K poolM : Nat}
    {compId : Fin P.p → Nat}
    (hN : Psh.n = P.n) (hsame : SameRegAndBox P Psh)
    (hXeq : ∀ (i : Fin P.n) (j : Fin P.p),
      Psh.X ⟨i.val, hN.symm ▸ i.isLt⟩ ⟨j.val, hsame.hp.symm ▸ j.isLt⟩ = P.X i j)
    (hErrY : normSq (vecSub (fun i : Fin P.n => Psh.y ⟨i.val, hN.symm ▸ i.isLt⟩)
      (shiftOpVec mode P.n (-δ) P.y)) ≤ err2)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hValSh : L0C1ValidProb Psh
      (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
      flags nComps (fun j => compId ⟨j.val, hsame.hp ▸ j.isLt⟩))
    (poolP : TopMPool P.p) (poolSh : TopMPool Psh.p)
    (hpoolLen : poolP.len = poolSh.len) (hpl1 : 1 ≤ poolP.len)
    (hpoolPHi : poolP.pHi 0 = poolSh.pHi 0)
    (hpoolBeta : ∀ a (j : Fin Psh.p),
      poolP.beta a ⟨j.val, hsame.hp ▸ j.isLt⟩ = poolSh.beta a j)
    (hArch :
      let loSh : RVec Psh.p := fun j => loVal ⟨j.val, hsame.hp ▸ j.isLt⟩
      let hiSh : RVec Psh.p := fun j => hiVal ⟨j.val, hsame.hp ▸ j.isLt⟩
      let hloSh : ∀ j : Fin Psh.p, Psh.lo j = some (loSh j) := fun j => by
        rw [hsame.hlo ⟨j.val, hsame.hp ▸ j.isLt⟩]; exact hlo _
      let hhiSh : ∀ j : Fin Psh.p, Psh.hi j = some (hiSh j) := fun j => by
        rw [hsame.hhi ⟨j.val, hsame.hp ▸ j.isLt⟩]; exact hhi _
      let hcurvSh := sameRegAndBox_curv hN hsame hXeq hcurv
      let L := toL0C1BwenProb Psh (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
        hValSh loSh hiSh hloSh hhiSh hcurvSh
      let FeasSh := L0C1FeasR (R := R) hValSh loSh hiSh hloSh hhiSh hcurvSh K dmin
      (∀ a : Nat, a < poolSh.len →
        FeasSh (fun j => ofRat (poolSh.beta a j)) ∧
        L.objR (R := R) (fun j => ofRat (poolSh.beta a j)) ≤ ofRat (R := R) (poolSh.pHi a)) ∧
      (∀ β' : Fin Psh.p → R, FeasSh β' →
        (∀ a : Nat, a < poolSh.len → ¬ suppEqR β' (fun j => ofRat (poolSh.beta a j))) →
        poolSh.len = poolM ∧ 0 < poolM ∧
          ofRat (R := R) (poolSh.pHi (poolM - 1)) - L.objR β' ≤ ofRat tol ∧
          L.objR (fun j => ofRat (poolSh.beta (poolM - 1) j)) - L.objR β' ≤ ofRat tol) ∧
      (∀ a : Nat, a < poolSh.len → ∀ β' : Fin Psh.p → R, FeasSh β' →
        suppEqR β' (fun j => ofRat (poolSh.beta a j)) →
        ofRat (R := R) (poolSh.pHi a) - L.objR β' ≤ ofRat tol ∧
        L.objR (fun j => ofRat (poolSh.beta a j)) - L.objR β' ≤ ofRat tol)) :
    let hValP := sameRegAndBox_l0c1Valid hsame hValSh
    let Feas := L0C1FeasR (R := R) hValP loVal hiVal hlo hhi hcurv K dmin
    (∀ a : Nat, a < poolP.len → Feas (fun j => ofRat (poolP.beta a j))) ∧
    ∀ {εY Rr : R}, 0 ≤ εY → 0 ≤ Rr →
      ofRat (R := R) err2 ≤ sqR εY →
      (∀ β : Fin P.p → R, Feas β →
        normSqR (varProShiftedResR P mode δ β) ≤ sqR Rr) →
      let δShift : R := εY * Rr + ofRat (1 / 2) * sqR εY
      (∀ β : Fin P.p → R, Feas β →
        (∀ a : Nat, a < poolP.len →
          ¬ suppEqR β (fun j => ofRat (poolP.beta a j))) →
        poolP.len = poolM ∧ 0 < poolM ∧
          varProShiftedL0ObjR P lam0 mode δ (fun j => ofRat (poolP.beta (poolM - 1) j)) -
            varProShiftedL0ObjR P lam0 mode δ β ≤
            ofRat tol + ofRat 2 * δShift) ∧
      (∀ a : Nat, a < poolP.len → ∀ β : Fin P.p → R, Feas β →
        suppEqR β (fun j => ofRat (poolP.beta a j)) →
        varProShiftedL0ObjR P lam0 mode δ (fun j => ofRat (poolP.beta a j)) -
          varProShiftedL0ObjR P lam0 mode δ β ≤
          ofRat tol + ofRat 2 * δShift) ∧
      (∀ {P_lo0 : R},
        (∀ β : Fin P.p → R, Feas β → P_lo0 ≤ varProUnshiftedL0ObjR P lam0 β) →
        ofRat (R := R) (poolP.pHi 0) + δShift < P_lo0 →
        ∀ β : Fin P.p → R, Feas β →
          varProShiftedL0ObjR P lam0 mode δ (fun j => ofRat (poolP.beta 0 j)) <
            varProUnshiftedL0ObjR P lam0 β) := by
  dsimp only
  obtain ⟨hEntrySh, hDomShR, hPerShR⟩ := hArch
  have hpEq := hsame.hp
  have hPoolBetaCast : ∀ a,
      (fun j : Fin Psh.p => ofRat (R := R) (poolP.beta a ⟨j.val, hpEq ▸ j.isLt⟩)) =
        (fun j : Fin Psh.p => ofRat (R := R) (poolSh.beta a j)) := fun a =>
    funext fun j => congrArg ofRat (hpoolBeta a j)
  have hPoolFeas : ∀ a : Nat, a < poolP.len →
      L0C1FeasR (R := R) (sameRegAndBox_l0c1Valid hsame hValSh) loVal hiVal hlo hhi hcurv K dmin
        (fun j => ofRat (poolP.beta a j)) := fun a ha => by
    have h1 := (hEntrySh a (hpoolLen ▸ ha)).1
    refine (sameRegAndBox_l0c1FeasR (R := R) hN hsame hXeq loVal hiVal hlo hhi hcurv
      hValSh _).mpr ?_
    rw [hPoolBetaCast a]; exact h1
  refine ⟨hPoolFeas, fun {εY Rr} hεY hRr hεSq hRrBd => ?_⟩
  have hErrYR : ofRat (R := R) (normSq (vecSub (fun i : Fin P.n => Psh.y ⟨i.val, hN.symm ▸ i.isLt⟩)
      (shiftOpVec mode P.n (-δ) P.y))) ≤ sqR εY :=
    le_trans (ofRat_le hErrY) hεSq
  have hFeasCast : ∀ β : Fin P.p → R,
      L0C1FeasR (R := R) (sameRegAndBox_l0c1Valid hsame hValSh) loVal hiVal hlo hhi hcurv K dmin β →
      L0C1FeasR (R := R) hValSh (fun j => loVal ⟨j.val, hpEq ▸ j.isLt⟩)
        (fun j => hiVal ⟨j.val, hpEq ▸ j.isLt⟩)
        (fun j => by rw [hsame.hlo ⟨j.val, hpEq ▸ j.isLt⟩]; exact hlo _)
        (fun j => by rw [hsame.hhi ⟨j.val, hpEq ▸ j.isLt⟩]; exact hhi _)
        (sameRegAndBox_curv hN hsame hXeq hcurv) K dmin
        (fun j => β ⟨j.val, hpEq ▸ j.isLt⟩) := fun β hβ =>
    (sameRegAndBox_l0c1FeasR (R := R) hN hsame hXeq loVal hiVal hlo hhi hcurv hValSh β).mp hβ
  have hFitErr : ∀ β : Fin P.p → R,
      L0C1FeasR (R := R) (sameRegAndBox_l0c1Valid hsame hValSh) loVal hiVal hlo hhi hcurv K dmin β →
      absR (ofRat (1 / 2) * normSqR (Psh.resR (fun j => β ⟨j.val, hpEq ▸ j.isLt⟩)) -
        ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ β)) ≤
      εY * Rr + ofRat (1 / 2) * sqR εY := fun β hβ =>
    varpro_shift_fit_err_boundR P Psh mode δ hN hpEq hXeq hεY hRr hErrYR β (hRrBd β hβ)
  have hObjEq := toL0C1BwenProb_objR_eq (R := R) Psh
    (fun j => lam0 ⟨j.val, hpEq ▸ j.isLt⟩) hValSh
    (fun j => loVal ⟨j.val, hpEq ▸ j.isLt⟩) (fun j => hiVal ⟨j.val, hpEq ▸ j.isLt⟩)
    (fun j => by rw [hsame.hlo ⟨j.val, hpEq ▸ j.isLt⟩]; exact hlo _)
    (fun j => by rw [hsame.hhi ⟨j.val, hpEq ▸ j.isLt⟩]; exact hhi _)
    (sameRegAndBox_curv hN hsame hXeq hcurv)
  have hTrans := varpro_shift_l0_topm_transferR (R := R) P Psh lam0 mode δ hsame
    (L0C1FeasR (R := R) (sameRegAndBox_l0c1Valid hsame hValSh) loVal hiVal hlo hhi hcurv K dmin)
    poolP.len poolM (fun a j => ofRat (poolP.beta a j))
    (tol := ofRat tol) (δHalf := εY * Rr + ofRat (1 / 2) * sqR εY)
    hPoolFeas
    (fun β hβ hnot => by
      have hnotSh : ∀ a < poolSh.len,
          ¬ suppEqR (fun j : Fin Psh.p => β ⟨j.val, hpEq ▸ j.isLt⟩)
            (fun j => ofRat (poolSh.beta a j)) := fun a ha hsq =>
        hnot a (hpoolLen.symm ▸ ha) fun j => by
          have := hsq ⟨j.val, hpEq.symm ▸ j.isLt⟩
          rw [← hPoolBetaCast a] at this; exact this
      obtain ⟨h1, h2, _, h4⟩ := hDomShR _ (hFeasCast β hβ) hnotSh
      rw [hObjEq, hObjEq, ← hPoolBetaCast (poolM - 1)] at h4
      exact ⟨hpoolLen.trans h1, h2, h4⟩)
    (fun a ha β hβ hsupp => by
      have hsuppSh : suppEqR (fun j : Fin Psh.p => β ⟨j.val, hpEq ▸ j.isLt⟩)
          (fun j => ofRat (poolSh.beta a j)) := fun j => by
        rw [← hPoolBetaCast a]; exact hsupp ⟨j.val, hpEq ▸ j.isLt⟩
      have h2 := (hPerShR a (hpoolLen ▸ ha) _ (hFeasCast β hβ) hsuppSh).2
      rw [hObjEq, hObjEq, ← hPoolBetaCast a] at h2
      exact h2)
    hFitErr
  refine ⟨hTrans.1, hTrans.2, fun {P_lo0} hUnshLb hStrict => ?_⟩
  have hUb0 : varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, hpEq ▸ j.isLt⟩)
      (fun j => ofRat (R := R) (poolP.beta 0 ⟨j.val, hpEq ▸ j.isLt⟩)) ≤ ofRat (poolP.pHi 0) := by
    have h0 := (hEntrySh 0 (hpoolLen ▸ hpl1)).2
    rw [hObjEq, ← hPoolBetaCast 0, ← hpoolPHi] at h0
    exact h0
  have hFE0 := varpro_shift_fit_err_boundR P Psh mode δ hN hpEq hXeq hεY hRr hErrYR
    (fun j => ofRat (poolP.beta 0 j)) (hRrBd _ (hPoolFeas 0 hpl1))
  exact varpro_shift_strict_improvement_R P Psh lam0 mode δ hsame
    (L0C1FeasR (R := R) (sameRegAndBox_l0c1Valid hsame hValSh) loVal hiVal hlo hhi hcurv K dmin)
    (fun j => ofRat (poolP.beta 0 j)) hUb0 hFE0 hUnshLb hStrict

private theorem varpro_shift_l0c1_transfer_helper {R : Type u} [ArchimedeanField R]
    (wLenL0 outLenL0 : Nat) (houtL0 : outLenL0 ≤ wLenL0)
    {insL0 : Array (List UInt8)} {obsL0 : NativeObs} (hiL0 : 1 < insL0.size)
    {outPws cwsL0 : List (BitVec 64)} {P Psh : UnifiedProb} {poolM : Nat}
    {mode : ShiftMode} {deltaHatBit err2HiBit : BitVec 64}
    (hN : Psh.n = P.n) (hsame : SameRegAndBox P Psh)
    (hXeq : ∀ (i : Fin P.n) (j : Fin P.p),
      Psh.X ⟨i.val, hN.symm ▸ i.isLt⟩ ⟨j.val, hsame.hp.symm ▸ j.isLt⟩ = P.X i j)
    (hErrY : normSq (vecSub (fun i : Fin P.n => Psh.y ⟨i.val, hN.symm ▸ i.isLt⟩)
      (shiftOpVec mode P.n (-f64ValRat deltaHatBit) P.y)) ≤ f64ValRat err2HiBit)
    (hpL0 : bytes64 outPws = insL0[0]) (hdecPsh : decodeProbWords outPws = some Psh)
    (hcL0 : bytes64 cwsL0 = insL0[1]) (hpoolM : poolM = l0c1PoolM (cwsL0.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cwsL0.getD 3 0#64) = false)
    (hdomL0 : bwenL0CardCheckerDom wLenL0 outLenL0 insL0 = true)
    (hretL0 : bwenL0CardCheckerImg.Returns byteSem "bwen_l0_card_check_bytes"
      (bwenL0CardCheckerAbi wLenL0 outLenL0) insL0 obsL0)
    (hrcL0 : obsL0.rc = 1#64)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFitL0 : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLenL0) :
    VarProShiftL0C1Cert (R := R) P mode deltaHatBit err2HiBit cwsL0 poolM obsL0
      loVal hiVal hlo hhi hcurv := by
  have hpEq := hsame.hp
  have houtFitShL0 : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * Psh.p) ≤ outLenL0 := by
    rw [hpEq]; exact houtFitL0
  obtain ⟨outBsL0, owsL0, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, _, houtsL0, howsL0, hpHiB, hpBetaB, _, _, _, hTolW, hFlagsW, hKW, hDmW, hNcW, _,
    _, _, _, _, _, _, _, _, _, _, hDmOk, _, _, _, _, _, _, _, _, _, _, _, hpl1, hplM, _,
    hValSh, _, hPV, hDom, hPerS, _⟩ :=
    bwenL0CardCheckerX64_rashomon_sound wLenL0 outLenL0 houtL0 hiL0 hpL0 hdecPsh hcL0 hpoolM
      hNoShard houtFitShL0 hdomL0 hretL0 hrcL0
  have hcompEq :
      (fun j : Fin Psh.p => if l0c1HasCompDist flagsBit then
        (cwsL0.getD (l0c1HdrWords + Psh.p + j.val) 0#64).toNat else 0) =
      (fun j : Fin Psh.p => if l0c1HasCompDist flagsBit then
        (cwsL0.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0) :=
    funext fun j => by
      have hidx : l0c1HdrWords + Psh.p + j.val = l0c1HdrWords + P.p + j.val := by
        exact congrArg (fun x => l0c1HdrWords + x + j.val) hpEq
      simp only [hidx]
  rw [hcompEq] at hValSh hPV hDom hPerS
  have hloSh : ∀ j : Fin Psh.p, Psh.lo j = some (loVal ⟨j.val, hpEq ▸ j.isLt⟩) := fun j => by
    rw [hsame.hlo ⟨j.val, hpEq ▸ j.isLt⟩]; exact hlo _
  have hhiSh : ∀ j : Fin Psh.p, Psh.hi j = some (hiVal ⟨j.val, hpEq ▸ j.isLt⟩) := fun j => by
    rw [hsame.hhi ⟨j.val, hpEq ▸ j.isLt⟩]; exact hhi _
  have hcurvSh := sameRegAndBox_curv hN hsame hXeq hcurv
  have hdminNN : l0c1HasMinEff flagsBit = true → 0 ≤ f64ValRat dminBit := fun hme => by
    rw [ite_eq_left hme] at hDmOk; exact Rat.le_of_lt hDmOk.2
  have hArch := l0c1_rashomon_lift_to_archimedean (R := R) hValSh
    (fun j => loVal ⟨j.val, hpEq ▸ j.isLt⟩) (fun j => hiVal ⟨j.val, hpEq ▸ j.isLt⟩)
    hloSh hhiSh hcurvSh hdminNN hPV hDom hPerS
  have hpoolLenEq : (decodePool P.p pHiWs pBetaWs poolLen).len =
      (decodePool Psh.p pHiWs pBetaWs poolLen).len := by
    simp [decodePool, TopMPool.len]
  have hpoolPHiEq : (decodePool P.p pHiWs pBetaWs poolLen).pHi 0 =
      (decodePool Psh.p pHiWs pBetaWs poolLen).pHi 0 := by
    unfold decodePool TopMPool.pHi decodePoolEntry
    dsimp only
    have h0 : 0 < poolLen := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h0,
      Option.map_some, Option.getD_some]
  let lam0P : RVec P.p := fun j => f64ValRat (cwsL0.getD (l0c1HdrWords + j.val) 0#64)
  let compIdP : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist flagsBit then (cwsL0.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
  have hTrans := l0c1_pure_shift_transfer (R := R) (lam0 := lam0P) (compId := compIdP)
    (δ := f64ValRat deltaHatBit) (err2 := f64ValRat err2HiBit)
    (tol := f64ValRat tolBit) (dmin := f64ValRat dminBit)
    (flags := flagsBit) (nComps := nCompsBit.toNat) (K := kBit.toNat) (poolM := poolM)
    hN hsame hXeq hErrY loVal hiVal hlo hhi hcurv
    hValSh (decodePool P.p pHiWs pBetaWs poolLen) (decodePool Psh.p pHiWs pBetaWs poolLen)
    hpoolLenEq (by simp [decodePool, TopMPool.len]; exact hpl1) hpoolPHiEq
    (fun a j => by
      unfold decodePool TopMPool.beta decodePoolEntry
      dsimp only
      by_cases ha : a < poolLen
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
          Option.map_some, Option.getD_some]
        have hidx : a * P.p + j.val = a * Psh.p + j.val :=
          congrArg (fun x => a * x + j.val) hpEq.symm
        simp only [hidx]
      · have hnone : (List.range poolLen)[a]? = none :=
          List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt ha)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hnone,
          Option.map_none, Option.getD_none]
        rfl)
    hArch
  have hpBetaB' : bytes64 pBetaWs =
      (outBsL0.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) := by
    rw [← hpEq]; exact hpBetaB
  exact ⟨outBsL0, owsL0, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, sameRegAndBox_l0c1Valid hsame hValSh, houtsL0, howsL0, hpHiB, hpBetaB',
    hTolW, hFlagsW, hKW, hDmW, hpl1, hplM, hTrans.1, hTrans.2⟩

/-- **End-to-End Closed x86-64 Chaining — `bwenVarProShiftImg` → `bwenL0CardCheckerImg`
(`<= std3`, `[ArchimedeanField R]`):**
Chains a certified x86-64 shift-applier run (`rc = 1#64`, emitting `P_shifted` with `‖y_out -
T_{-δ} y‖₂² ≤ err2_hi`) directly into a certified x86-64 `L0C1` Best-`M` Rashomon proof-tree check
(`rc = 1#64` on `P_shifted`), certifying `(tol + 2 * (ε_y * R_r + ½ ε_y²))`-Top-`M` Rashomon
optimality on the **exact shifted-spectrum `L0` objective** `varProShiftedL0ObjR P lam0 mode δ`
over **EVERY `[ArchimedeanField R]`** (`ℝ^p`), PLUS certified strict improvement over `δ = 0`
whenever an unshifted lower bound `P_lo0` satisfies `ofRat (pool.pHi 0) + δ_shift < P_lo0`! -/
public theorem varpro_shift_l0c1_e2e_archimedean {R : Type u} [ArchimedeanField R]
    (wLenSh outLenSh wLenL0 outLenL0 : Nat)
    (houtSh : outLenSh ≤ wLenSh := by omega) (houtL0 : outLenL0 ≤ wLenL0 := by omega)
    {insSh insL0 : Array (List UInt8)} {obsSh obsL0 : NativeObs}
    (hiSh : 1 < insSh.size) (hiL0 : 1 < insL0.size)
    (houtFitSh : shf1OutHdrBytes + insSh[0].length ≤ outLenSh)
    (hdomSh : bwenVarProShiftDom wLenSh outLenSh insSh = true)
    (hretSh : bwenVarProShiftImg.Returns byteSem "bwen_varpro_shift_apply_bytes"
      (bwenVarProShiftAbi wLenSh outLenSh) insSh obsSh)
    (hrcSh : obsSh.rc = 1#64)
    {cwsL0 : List (BitVec 64)} {poolM : Nat}
    (hcL0 : bytes64 cwsL0 = insL0[1])
    (hpoolM : poolM = l0c1PoolM (cwsL0.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cwsL0.getD 3 0#64) = false)
    (hchain : ∀ outBsSh : List UInt8, obsSh.outs = #[outBsSh] →
      insL0[0] = (outBsSh.drop shf1OutHdrBytes).take insSh[0].length)
    (hdomL0 : bwenL0CardCheckerDom wLenL0 outLenL0 insL0 = true)
    (hretL0 : bwenL0CardCheckerImg.Returns byteSem "bwen_l0_card_check_bytes"
      (bwenL0CardCheckerAbi wLenL0 outLenL0) insL0 obsL0)
    (hrcL0 : obsL0.rc = 1#64) :
    ∃ (outBsSh : List UInt8) (pws sws ows outPws : List (BitVec 64)) (P Psh : UnifiedProb)
      (mode : ShiftMode) (deltaHatBit err2HiBit maxErrHiBit : BitVec 64),
      obsSh.outs = #[outBsSh] ∧
      bytes64 pws = insSh[0] ∧ bytes64 sws = insSh[1] ∧
      bytes64 ows = outBsSh.take shf1OutHdrBytes ∧
      bytes64 outPws = (outBsSh.drop shf1OutHdrBytes).take insSh[0].length ∧
      decodeProbWords pws = some P ∧ decodeProbWords outPws = some Psh ∧
      sws.getD 2 0#64 = deltaHatBit ∧
      ows.getD 1 0#64 = err2HiBit ∧ ows.getD 2 0#64 = maxErrHiBit ∧
      f64IsFinite deltaHatBit = true ∧
      f64IsFinite err2HiBit = true ∧ 0 ≤ f64ValRat err2HiBit ∧
      f64IsFinite maxErrHiBit = true ∧ 0 ≤ f64ValRat maxErrHiBit ∧
      ∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
        (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
        (_houtFitL0 : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLenL0),
        VarProShiftL0C1Cert (R := R) P mode deltaHatBit err2HiBit cwsL0 poolM obsL0
          loVal hiVal hlo hhi hcurv := by
  obtain ⟨outBsSh, houtsSh, hW⟩ :=
    bwenVarProShiftX64_sound wLenSh outLenSh houtSh hiSh houtFitSh hdomSh hretSh hrcSh
  obtain ⟨pws, sws, ows, outPws, P, Psh, hN, hsame, mode, deltaHatBit, deltaMaxBit, err2HiBit,
    maxErrHiBit, hpB, hsB, howsB, houtPwsB, _, hdecP, hdecPsh, _, hXeq, _, _, _, _,
    hdHatW, _, hdHatF, _, _, _, _, _, _, herr2W, hmaxErrW, _, _, _, _, _,
    herr2F, herr2NN, hmaxF, hmaxNN, hErrY, _⟩ := hW
  have hpL0 : bytes64 outPws = insL0[0] := houtPwsB.trans (hchain outBsSh houtsSh).symm
  exact ⟨outBsSh, pws, sws, ows, outPws, P, Psh, mode, deltaHatBit, err2HiBit, maxErrHiBit,
    houtsSh, hpB, hsB, howsB, houtPwsB, hdecP, hdecPsh, hdHatW, herr2W, hmaxErrW,
    hdHatF, herr2F, herr2NN, hmaxF, hmaxNN,
    fun loVal hiVal hlo hhi hcurv houtFitL0 =>
      varpro_shift_l0c1_transfer_helper wLenL0 outLenL0 houtL0 hiL0 hN hsame hXeq hErrY
        hpL0 hdecPsh hcL0 hpoolM hNoShard hdomL0 hretL0 hrcL0 loVal hiVal hlo hhi hcurv
        houtFitL0⟩

#assert_std3 bwenVarProShiftImg_ok
#assert_std3 bwenVarProShiftReal
#assert_std3 bwenVarProShiftX64_spec
#assert_std3 bwenVarProShiftX64_sound
#assert_std3 bwenVarProShiftX64_wp
#assert_std3 varpro_shift_x64_empty_prob_impossible
#assert_std3 varpro_shift_x64_empty_out_impossible
#assert_std3 varpro_shift_dual_shard_e2e_archimedean
#assert_std3 varpro_shift_l0c1_e2e_archimedean

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
