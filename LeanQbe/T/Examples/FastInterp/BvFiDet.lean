/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.SolverInstances
public import LeanQbe.T.Examples.FastInterp.KitDetLemmas
public import LeanQbe.T.Examples.FastInterp.KissatFiDet
public import LeanQbe.T.Examples.FastInterp.BvFiDetReloc
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Det.TargetLift
import LeanQbe.T.Det.Frame
import LeanQbe.T.FastInterp.DetBridgeLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# Theorem B Agreement Bridge for Bitblast (`FastInterp.BvFiDet`)

Proofs only (`0` definitions, `<= std3` axioms, `0` ISA imports), instantiating
`FastInterp.KitDetLemmas` (`wrap5Fuel_runFastInterpWith_inner_bytes`,
`det_zero_work_eventually_of_fnSpec`, `wrap5Fuel_native_eventually_of_fnSpec`) for Bitblast:
1. `bvFiWorkMagicBA_toBitVec` & `bvFiObs_eq_list`.
2. `bvFi_runFastInterpWith_eq_inner`, `bvFi_run_eq_pureDet`, `bvFi_runFastInterp_obs_eq_inner`.
3. `bv_solve_bytes_zero_work_det_of_cert` & `bvFi_eq_native_zero_work`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.DetReloc

/-! ## 1. `ByteArray` ↔ `List UInt8` Bridges & Inner Pre/Post Helpers -/

public theorem bvFiWorkMagicBA_toBitVec (len1 len2 : Nat) (out : ByteArray) :
    (bvFiWorkMagicBA len1 len2 out).toBitVec = bvFiWorkMagic len1 len2 out.data.toList := by
  unfold bvFiWorkMagicBA bvFiWorkMagic kissatFiInnerWork
  rw [fiReadU64LEBA_toBitVec]
  unfold readU64LE
  simp only [List.getElem?_drop, Nat.add_zero]

public theorem bvFiObs_eq_list (len1 len2 : Nat) (rc : UInt64) (out : ByteArray) :
    (bvFiObs len1 len2 rc out).rc = rc ∧
    (bvFiObs len1 len2 rc out).magic.toBitVec =
      (bvFiObsList len1 len2 rc.toBitVec out.data.toList).2.1 ∧
    (bvFiObs len1 len2 rc out).model.data.toList =
      (bvFiObsList len1 len2 rc.toBitVec out.data.toList).2.2 := by
  unfold bvFiObs bvFiObsList
  have hbeq_rc : (rc == 10) = (rc.toBitVec == 10#64) := by
    cases h : (rc == 10)
    · symm; rw [beq_eq_false_iff_ne]; intro heq
      have hr : rc = 10 := UInt64.toBitVec_inj.mp heq
      rw [hr] at h; cases h
    · symm; rw [beq_iff_eq]; exact congrArg UInt64.toBitVec (beq_iff_eq.mp h)
  rw [hbeq_rc]
  have hem : ByteArray.empty.data.toList = [] := by decide
  by_cases h10 : (rc.toBitVec == 10#64) = true
  · simp only [h10, ↓reduceIte]
    have hmag := bvFiWorkMagicBA_toBitVec len1 len2 out
    have hbeq_m : (bvFiWorkMagicBA len1 len2 out == UInt64.ofBitVec bvTrivialSatMagic) =
        (bvFiWorkMagic len1 len2 out.data.toList == bvTrivialSatMagic) := by
      rw [← hmag]
      cases h : (bvFiWorkMagicBA len1 len2 out == UInt64.ofBitVec bvTrivialSatMagic)
      · symm; rw [beq_eq_false_iff_ne]; intro heq
        have hm : bvFiWorkMagicBA len1 len2 out = UInt64.ofBitVec bvTrivialSatMagic :=
          UInt64.toBitVec_inj.mp heq
        rw [hm] at h; cases h
      · symm; rw [beq_iff_eq]; exact congrArg UInt64.toBitVec (beq_iff_eq.mp h)
    rw [hbeq_m]
    by_cases htr : (bvFiWorkMagic len1 len2 out.data.toList == bvTrivialSatMagic) = true
    · simp only [htr, ↓reduceIte]; exact ⟨trivial, hmag, hem⟩
    · simp only [htr, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hmag, kissatFiExtractModelBA_toList len1 len2 out⟩
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, rfl, hem⟩

private theorem bv_solve_fi_not_mem_kbPlanLinked :
    "bv_solve_fi" ∉ (kbPlanLinkedMod kissatUnsatPkg).names := by
  have hnd : (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)).namesNodup := kbFiMod_moduleOk.nodup
  have hext : (kbPlanLinkedMod kissatUnsatPkg).externs = [] := rfl
  have hfns : (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)).fns =
      (kbPlanLinkedMod kissatUnsatPkg).fns ++ [bv_solve_fi] := rfl
  intro hm
  have hmem_fn : "bv_solve_fi" ∈ (kbPlanLinkedMod kissatUnsatPkg).fns.map Fn.name := by
    simpa [Module.names, hext] using hm
  have hfn_nd : ((bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)).fns.map Fn.name).Nodup :=
    (List.nodup_append.mp hnd).1
  rw [hfns, List.map_append, List.map_cons, List.map_nil, List.nodup_append] at hfn_nd
  exact hfn_nd.2.2 "bv_solve_fi" hmem_fn "bv_solve_fi" List.mem_cons_self rfl

private theorem bvSolveBytes_sig_mem_kbPlanLinked :
    bvSolveBytesExtern.sig ∈ (kbPlanLinkedMod kissatUnsatPkg).sigs :=
  List.mem_append_left _
    (List.mem_map.mpr ⟨Driver.bv_solve_bytes, driver_bvSolveBytes_mem_kbPlanLinked, rfl⟩)

private theorem bvFi_inner_pre {pbs : List UInt8} {len1 len2 n : Nat} {fuel : BitVec 64}
    (h16 : 16 ≤ len1) (hpad : fiInnerWorkPad len1 len2 ≤ n)
    (h56 : len1 + len2 + n < 2 ^ 56) (hpbs : pbs.length = len1 - 16) :
    kbPlanLinkedEnv kissatUnsatPkg "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (fiInnerInPtr, BitVec.ofNat 64 pbs.length, fiInnerWorkPtr len1 len2,
        BitVec.ofNat 64 (fiInnerWorkCap len1 len2 n), fuel, ())
      ((pbs.At fiInnerInPtr).union
        ((List.replicate (fiInnerWorkCap len1 len2 n) 0).At (fiInnerWorkPtr len1 len2)))
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  let w := fiInnerWorkPtr len1 len2
  let cap := fiInnerWorkCap len1 len2 n
  have hbuf : DetBuffersOk fiInnerInPtr w pbs.length cap := by
    rw [hpbs]; exact kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj : DisjointBytes fiInnerInPtr pbs.length w cap := by
    rw [hpbs]; exact kissatFi_inner_disjointBytes h16 h56
  have hm_sep : (bytes fiInnerInPtr pbs ⋆
      region w (BitVec.ofNat 64 cap).toNat ⋆ (emp : Mem 64 → Prop))
      ((pbs.At fiInnerInPtr).union ((List.replicate cap 0).At w)) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega), sep_assoc, sep_emp]
    have hd_m := bytes_At_inter_empty (bs₁ := pbs) (bs₂ := List.replicate cap (0 : UInt8))
      hbuf.in_fit (by rw [List.length_replicate]; exact hbuf.work_fit)
      (by rw [List.length_replicate]; exact hdj)
    exact sep_iff.mpr ⟨_, _, rfl, hd_m, rfl, ⟨List.replicate cap 0, List.length_replicate, rfl⟩⟩
  exact bitblastLinked_bvSolveBytesSpec kissatUnsatPkg
    ⟨pbs, emp, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.in_fit; omega)],
      hm_sep, fun _ _ _ _ _ => trivial⟩

private theorem bvFi_inner_post_bytes {bs1 bs2 : ByteArray} {n : Nat}
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56) :
    let prog := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let m_sub := (prog.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (fiInnerInPtr, BitVec.ofNat 64 prog.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    ∃ wOut : List UInt8,
      wOut.length = cap ∧
      (bytes fiInnerInPtr prog ⋆ bytes w wOut) inner.2 ∧
      (Mem.loadBytes inner.2 w cap).getD [] = wOut := by
  intro prog w cap fuel m_sub inner
  have hprog_len : prog.length = bs1.size - 16 := by
    simp [prog, FiHdr.payload, fiHdrSize, Array.length_toList]
  have hbuf := kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj := kissatFi_inner_disjointBytes h16 h56
  have hbuf' : DetBuffersOk fiInnerInPtr w prog.length (List.replicate cap (0 : UInt8)).length := by
    rw [hprog_len, List.length_replicate]; exact hbuf
  have hdj' : DisjointBytes fiInnerInPtr prog.length w (List.replicate cap (0 : UInt8)).length := by
    rw [hprog_len, List.length_replicate]; exact hdj
  have hw_fit2 : w.toNat + 2 * (List.replicate cap (0 : UInt8)).length + relocSlack < 2 ^ 64 := by
    rw [List.length_replicate]; exact fiInnerWorkPtr_twice_cap_fit h56
  obtain ⟨_, wOut, _, hw_len, _, hm_cw, _, _, _⟩ :=
    bv_solve_bytes_reloc (fuel := fuel) hbuf' hdj' hbuf' hdj' hw_fit2 hw_fit2
      (by rw [hprog_len, List.length_replicate]; dsimp only [cap, fiInnerWorkCap]; omega)
  rw [List.length_replicate] at hw_len hm_cw
  have hload : (Mem.loadBytes inner.2 w cap).getD [] = wOut := by
    have hl := loadBytes_sep_At (by rw [hw_len]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_cw)
    rw [← hw_len, hl]; rfl
  exact ⟨wOut, hw_len, hm_cw, hload⟩

/-! ## 2. Composition with `bvFi_verified6` & `bv_solve_bytes_pure_det` via `KitDetLemmas` -/

public theorem bvFi_runFastInterpWith_eq_inner {α : Type} {prog : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let V := bvFi_verified6 hc
    let pbs := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let inner := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (fiInnerInPtr, BitVec.ofNat 64 pbs.length, w, BitVec.ofNat 64 cap, fuel, ())
      ((pbs.At fiInnerInPtr).union ((List.replicate cap 0).At w))
    let wInner := (Mem.loadBytes inner.2 w cap).getD []
    let magicInner := if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64
    let modelInner := if inner.1.1 == 10#64 then
        if magicInner == bvTrivialSatMagic then [] else extractSolverModel w wInner
      else []
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      wOut = wInner ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = inner.1.1 ∧
      (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        inner.1.1 ∧
      (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).magic.toBitVec =
        magicInner ∧
      (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).model.data.toList =
        modelInner := by
  intro V pbs pad w wNat cap fuel inner wInner magicInner modelInner
  have hMin := kbPlanLinked_moduleOk kissatUnsatPkg rfl rfl
  haveI : ModuleNoStackAlloc (kbPlanLinkedMod kissatUnsatPkg) :=
    ModuleNoStackAlloc.of_opsDet (kbPlanLinkedMod_opsDet kissatUnsatPkg rfl)
  obtain ⟨wOut, hw_len, hm_cw, hload⟩ := bvFi_inner_post_bytes (bs2 := bs2) h16 hpad h56
  obtain ⟨rc, mem', hrun, hsz, hrc_eq, hex_w, hex_out, hdrop⟩ :=
    wrap5Fuel_runFastInterpWith_inner_bytes hMin rfl driver_bvSolveBytes_mem_kbPlanLinked
      rfl rfl rfl (hMin.orRun (kbPlanLinkedMod_opsDet kissatUnsatPkg rfl)) rfl rfl
      bv_solve_fi_not_mem_kbPlanLinked bvSolveBytes_sig_mem_kbPlanLinked
      bv_solve_fi_callsOk (by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
      V rfl rfl bs1 bs2 n trivial h16 hpad h56 hFit k
      (bvFi_inner_pre h16 hpad h56 (by simp [FiHdr.payload, fiHdrSize, Array.length_toList]))
      hw_len hm_cw
  change rc.toBitVec = inner.1.1 at hrc_eq
  have hdrop_wOut : kissatFiInnerWork bs1.size bs2.size
      (extractOut bs1.size bs2.size n mem').data.toList = wOut := hdrop
  have hobs_l := bvFiObs_eq_list bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')
  have hobs_rc : (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
      inner.1.1 := by rw [hobs_l.1, hrc_eq]
  have hobs_mag : (bvFiObs bs1.size bs2.size rc
      (extractOut bs1.size bs2.size n mem')).magic.toBitVec = magicInner := by
    rw [hobs_l.2.1]; dsimp only [bvFiObsList, bvFiWorkMagic, magicInner]
    change (if rc.toBitVec == 10#64 then
        if readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0 == bvTrivialSatMagic then
          (rc.toBitVec, readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0, [])
        else
          (rc.toBitVec, readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0,
            kissatFiExtractModel bs1.size bs2.size
              (extractOut bs1.size bs2.size n mem').data.toList)
      else (rc.toBitVec, 0#64, [])).2.1 =
      if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64
    rw [hrc_eq, hdrop_wOut, show wInner = wOut from hload]
    by_cases h10 : (inner.1.1 == 10#64) = true
    · simp only [h10, ↓reduceIte]
      by_cases htr : (readU64LE wOut 0 == bvTrivialSatMagic) = true <;>
        simp only [htr, ↓reduceIte, Bool.false_eq_true]
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
  have hobs_mod : (bvFiObs bs1.size bs2.size rc
      (extractOut bs1.size bs2.size n mem')).model.data.toList = modelInner := by
    rw [hobs_l.2.2]
    dsimp only [bvFiObsList, bvFiWorkMagic, kissatFiExtractModel, modelInner, magicInner]
    change (if rc.toBitVec == 10#64 then
        if readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0 == bvTrivialSatMagic then
          (rc.toBitVec, readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0, [])
        else
          (rc.toBitVec, readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0,
            extractSolverModel (fiInnerWorkPtr bs1.size bs2.size)
              (kissatFiInnerWork bs1.size bs2.size
                (extractOut bs1.size bs2.size n mem').data.toList))
      else (rc.toBitVec, 0#64, [])).2.2 =
      if inner.1.1 == 10#64 then
        if (if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64) == bvTrivialSatMagic then []
        else extractSolverModel w wInner
      else []
    rw [hrc_eq, hdrop_wOut, show wInner = wOut from hload]
    by_cases h10 : (inner.1.1 == 10#64) = true
    · simp only [h10, ↓reduceIte]
      by_cases htr : (readU64LE wOut 0 == bvTrivialSatMagic) = true <;>
        simp only [htr, ↓reduceIte, Bool.false_eq_true, w]
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rc, mem', wOut, hrun, hsz, hw_len, hload.symm, hex_w, hex_out, hrc_eq, hobs_rc,
    hobs_mag, hobs_mod⟩

public theorem bvFi_run_eq_pureDet :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 // x.1.length + x.2.1.length < 2 ^ 56 } →
        BitVec 64 × BitVec 64 × List UInt8,
      (∀ (progBytes wInit : List UInt8) (fuel progPtr workPtr : BitVec 64)
          (hfit : progBytes.length + wInit.length < 2 ^ 56),
          DetBuffersOk progPtr workPtr progBytes.length wInit.length →
          DisjointBytes progPtr progBytes.length workPtr wInit.length →
          workPtr.toNat + 2 * wInit.length + relocSlack < 2 ^ 64 →
          (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
              (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
                BitVec.ofNat 64 wInit.length, fuel, ())
              ((progBytes.At progPtr).union (wInit.At workPtr))
           let wOut := (Mem.loadBytes res.2 workPtr wInit.length).getD []
           let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
           let model := if res.1.1 == 10#64 then
               if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
             else []
           (res.1.1, magic, model)) = F ⟨(progBytes, wInit, fuel), hfit⟩) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
          (bs1 bs2 : ByteArray) (n : Nat)
          (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
          (h56 : bs1.size + bs2.size + n < 2 ^ 56)
          (hFit : bs1.size + bs2.size + n < USize.size)
          (k : UInt64 → ByteArray → α),
          let V := bvFi_verified6 hc
          let pbs := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F ⟨(pbs, List.replicate cap 0, fuel), by
            have hpl : pbs.length = bs1.size - 16 := by
              simp [pbs, FiHdr.payload, fiHdrSize, Array.length_toList]
            have hcap_le : cap ≤ n := Nat.sub_le _ _
            rw [List.length_replicate, hpl]; omega⟩
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
              obs.1 ∧
            (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).magic.toBitVec =
              obs.2.1 ∧
            (bvFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2) := by
  obtain ⟨F, hF⟩ := bv_solve_bytes_pure_det
  refine ⟨F, hF, fun {α} {prog} hc bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  obtain ⟨rc, mem', wOut, hrun, hsz, hw_len, _, hex_w, hex_out, hrc, hobs_rc, hobs_mag,
      hobs_mod⟩ := bvFi_runFastInterpWith_eq_inner hc bs1 bs2 n h16 hpad h56 hFit k
  have hpl : (FiHdr.payload bs1.data.toList).length = bs1.size - 16 := by
    simp [FiHdr.payload, fiHdrSize, Array.length_toList]
  let pbs0 := FiHdr.payload bs1.data.toList
  let cap0 := fiInnerWorkCap bs1.size bs2.size n
  let w0 := fiInnerWorkPtr bs1.size bs2.size
  let fuel0 := readU64LE bs1.data.toList 0
  have hobs_F :
      (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
          (fiInnerInPtr, BitVec.ofNat 64 pbs0.length, w0, BitVec.ofNat 64 cap0, fuel0, ())
          ((pbs0.At fiInnerInPtr).union ((List.replicate cap0 0).At w0))
       let wOut := (Mem.loadBytes res.2 w0 cap0).getD []
       let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
       let model := if res.1.1 == 10#64 then
           if magic == bvTrivialSatMagic then [] else extractSolverModel w0 wOut
         else []
       (res.1.1, magic, model)) =
      F ⟨(pbs0, List.replicate cap0 0, fuel0), by
        rw [List.length_replicate, hpl]; unfold cap0 fiInnerWorkCap; omega⟩ := by
    have h0 := hF pbs0 (List.replicate cap0 0) fuel0 fiInnerInPtr w0
      (by rw [hpl, List.length_replicate]; unfold cap0 fiInnerWorkCap; omega)
      (by rw [hpl, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56)
      (by rw [hpl, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56)
      (by rw [List.length_replicate]; exact fiInnerWorkPtr_twice_cap_fit h56)
    have hlhs :
        (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
            (fiInnerInPtr, BitVec.ofNat 64 pbs0.length, w0, BitVec.ofNat 64 cap0, fuel0, ())
            ((pbs0.At fiInnerInPtr).union ((List.replicate cap0 0).At w0))
         let wOut := (Mem.loadBytes res.2 w0 cap0).getD []
         let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
         let model := if res.1.1 == 10#64 then
             if magic == bvTrivialSatMagic then [] else extractSolverModel w0 wOut
           else []
         (res.1.1, magic, model)) =
        (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
            (fiInnerInPtr, BitVec.ofNat 64 pbs0.length, w0,
              BitVec.ofNat 64 (List.replicate cap0 (0 : UInt8)).length, fuel0, ())
            ((pbs0.At fiInnerInPtr).union ((List.replicate cap0 0).At w0))
         let wOut := (Mem.loadBytes res.2 w0 (List.replicate cap0 (0 : UInt8)).length).getD []
         let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
         let model := if res.1.1 == 10#64 then
             if magic == bvTrivialSatMagic then [] else extractSolverModel w0 wOut
           else []
         (res.1.1, magic, model)) := by
      rw [List.length_replicate]
    exact hlhs.trans h0
  exact ⟨rc, mem', wOut, hrun, hsz, hw_len, hex_w, hex_out,
    hrc.trans (congrArg Prod.fst hobs_F),
    hobs_rc.trans (congrArg Prod.fst hobs_F),
    hobs_mag.trans (congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.1) hobs_F),
    hobs_mod.trans (congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.2) hobs_F)⟩

public theorem bvFi_runFastInterp_obs_eq_inner {prog : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let res := runFastInterp (bvFi_verified6 hc) bs1 bs2 n trivial hFit
    let obs := bvFiObs bs1.size bs2.size res.1 res.2
    let pbs := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let inner := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (fiInnerInPtr, BitVec.ofNat 64 pbs.length, w, BitVec.ofNat 64 cap, fuel, ())
      ((pbs.At fiInnerInPtr).union ((List.replicate cap 0).At w))
    let wInner := (Mem.loadBytes inner.2 w cap).getD []
    let magicInner := if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64
    let modelInner := if inner.1.1 == 10#64 then
        if magicInner == bvTrivialSatMagic then [] else extractSolverModel w wInner
      else []
    res.1.toBitVec = inner.1.1 ∧
    (obs.rc.toBitVec, obs.magic.toBitVec, obs.model.data.toList) =
      (inner.1.1, magicInner, modelInner) := by
  intro res obs pbs w cap fuel inner wInner magicInner modelInner
  obtain ⟨rc, mem', _, hrun, _, _, _, _, _, hrc, hobs_rc, hobs_mag, hobs_mod⟩ :=
    bvFi_runFastInterpWith_eq_inner hc bs1 bs2 n h16 hpad h56 hFit
      (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have hres_eq : res = (rc, extractOut bs1.size bs2.size n mem') := hrun
  have h1 : res.1 = rc := congrArg Prod.fst hres_eq
  have h2 : res.2 = extractOut bs1.size bs2.size n mem' := congrArg Prod.snd hres_eq
  refine ⟨h1 ▸ hrc, ?_⟩
  dsimp only [obs]; rw [h1, h2, hobs_rc, hobs_mag, hobs_mod]

/-! ## 3. Arch-Free Native Agreement (`Target` & `ArchKissatAbi`) via `KitDetLemmas` -/

private theorem bv_nat_pre {progPtr workPtr fuel : BitVec 64} {progBytes : List UInt8} {wlen : Nat}
    (hbuf : DetBuffersOk progPtr workPtr progBytes.length wlen)
    (hdj : DisjointBytes progPtr progBytes.length workPtr wlen) :
    kbPlanLinkedEnv kissatUnsatPkg "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      ((progBytes.At progPtr).union ((List.replicate wlen 0).At workPtr))
      (fun r m' =>
        (r.1 = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
        (bytes progPtr progBytes ⋆ region workPtr wlen) m')
      (fun _ _ _ _ => False) := by
  have hdj_m := bytes_At_inter_empty (bs₁ := progBytes) (bs₂ := List.replicate wlen (0 : UInt8))
    hbuf.in_fit (by rw [List.length_replicate]; exact hbuf.work_fit)
    (by rw [List.length_replicate]; exact hdj)
  have hm_sep : (bytes progPtr progBytes ⋆
      region workPtr (BitVec.ofNat 64 wlen).toNat ⋆ (emp : Mem 64 → Prop))
      ((progBytes.At progPtr).union ((List.replicate wlen 0).At workPtr)) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega), sep_assoc, sep_emp]
    exact sep_iff.mpr ⟨_, _, rfl, hdj_m, rfl, ⟨List.replicate wlen 0, List.length_replicate, rfl⟩⟩
  exact bitblastLinked_bvSolveBytesSpec kissatUnsatPkg
    ⟨progBytes, emp,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.in_fit; omega)],
      hm_sep, fun _ _ hm' hunsat _ =>
        ⟨hunsat, by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega),
            sep_assoc, sep_emp] at hm'
          exact hm'⟩⟩

public theorem bv_solve_bytes_zero_work_det_of_cert
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl (kbPlanLinkedMod kissatUnsatPkg) [] [] nX maxBound)
    (hleg : LegalSigAll lt (kbPlanLinkedMod kissatUnsatPkg).fns) :
    ∃ solveDet : { x : List UInt8 × Nat × BitVec 64 // x.1.length + x.2.1 < 2 ^ 56 } →
        BitVec 64 × BitVec 64 × List UInt8,
      ∀ (h : T.mach.Host) (k₀ : Nat),
        cert.code.IsInfixAt (T.mach.prog h) k₀ → T.LabelsUnique h →
        ∀ (progBytes : List UInt8) (wlen : Nat) (fuel progPtr workPtr : BitVec 64)
          (hfit : progBytes.length + wlen < 2 ^ 56),
          DetBuffersOk progPtr workPtr progBytes.length wlen →
          DisjointBytes progPtr progBytes.length workPtr wlen →
          workPtr.toNat + 2 * wlen + relocSlack < 2 ^ 64 →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn (as := [i64, i64, i64, i64, i64])
              (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
                BitVec.ofNat 64 wlen, fuel, ()) s →
            T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆
              Eq ((progBytes.At progPtr).union ((List.replicate wlen 0).At workPtr)) ⋆
              T.Entry (T.mach.getGpr s T.frame.sp) ra (cert.bound "bv_solve_bytes") ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                T.mach.pc st = ra ∧
                T.RetsIn (bs := [i64]) ((solveDet ⟨(progBytes, wlen, fuel), hfit⟩).1, ())
                  (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                ((solveDet ⟨(progBytes, wlen, fuel), hfit⟩).1 = 20#64 →
                  ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
                ∃ wOut : List UInt8, wOut.length = wlen ∧
                  ((solveDet ⟨(progBytes, wlen, fuel), hfit⟩).1 = 10#64 →
                    readU64LE wOut 0 = (solveDet ⟨(progBytes, wlen, fuel), hfit⟩).2.1) ∧
                  ((solveDet ⟨(progBytes, wlen, fuel), hfit⟩).1 = 10#64 →
                    readU64LE wOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr wOut =
                      (solveDet ⟨(progBytes, wlen, fuel), hfit⟩).2.2) ∧
                  (T.mach.mem (T.mach.data st) =⋆
                    bytes progPtr progBytes ⋆ bytes workPtr wOut ⋆
                    T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound "bv_solve_bytes") ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h "bv_solve_bytes")) := by
  obtain ⟨F, hF⟩ := bv_solve_bytes_pure_det
  refine ⟨fun ⟨⟨p, w, fl⟩, hf⟩ => F ⟨(p, List.replicate w 0, fl), by
    rw [List.length_replicate]; exact hf⟩, fun h k₀ hcode hu progBytes wlen fuel progPtr workPtr
      hfit hbuf hdj hwfit2 s ra R hargs hra hsp hmem => ?_⟩
  have hM := kbPlanLinked_moduleOk kissatUnsatPkg rfl rfl
  have hfnSpec : T.FnSpec h "bv_solve_bytes"
      ((kbPlanLinkedEnv kissatUnsatPkg).orRun (kbPlanLinkedMod kissatUnsatPkg)
        "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (cert.bound "bv_solve_bytes") nX :=
    (cert.fnSpec_orRun h (kbPlanLinkedEnv kissatUnsatPkg) k₀ hcode hu hM rfl
      (kbPlanLinkedMod_opsDet kissatUnsatPkg rfl) hleg driver_bvSolveBytes_mem_kbPlanLinked
      (fun _ _ _ _ _ h1 => bitblastLinkedEnv_noExit kissatUnsatPkg _ _ _ _ _ _ _ _ h1)).2
  have hobs_F :
      (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
          (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
          ((progBytes.At progPtr).union ((List.replicate wlen 0).At workPtr))
       let wOut := (Mem.loadBytes res.2 workPtr wlen).getD []
       let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
       let model := if res.1.1 == 10#64 then
           if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
         else []
       (res.1.1, magic, model)) =
      F ⟨(progBytes, List.replicate wlen 0, fuel),
        by rw [List.length_replicate]; exact hfit⟩ := by
    have h0 := hF progBytes (List.replicate wlen 0) fuel progPtr workPtr
      (by rw [List.length_replicate]; exact hfit)
      (by rw [List.length_replicate]; exact hbuf)
      (by rw [List.length_replicate]; exact hdj)
      (by rw [List.length_replicate]; exact hwfit2)
    have hlhs :
        (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
            (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
            ((progBytes.At progPtr).union ((List.replicate wlen 0).At workPtr))
         let wOut := (Mem.loadBytes res.2 workPtr wlen).getD []
         let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
         let model := if res.1.1 == 10#64 then
             if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
           else []
         (res.1.1, magic, model)) =
        (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
            (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
              BitVec.ofNat 64 (List.replicate wlen (0 : UInt8)).length, fuel, ())
            ((progBytes.At progPtr).union ((List.replicate wlen 0).At workPtr))
         let wOut := (Mem.loadBytes res.2 workPtr (List.replicate wlen (0 : UInt8)).length).getD []
         let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
         let model := if res.1.1 == 10#64 then
             if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
           else []
         (res.1.1, magic, model)) := by
      rw [List.length_replicate]
    exact hlhs.trans h0
  haveI : ModuleNoStackAlloc (kbPlanLinkedMod kissatUnsatPkg) :=
    ModuleNoStackAlloc.of_opsDet (kbPlanLinkedMod_opsDet kissatUnsatPkg rfl)
  refine det_zero_work_eventually_of_fnSpec (callee := "bv_solve_bytes")
    (NatPost := fun rc => rc = 20#64 →
      ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat)
    hM rfl driver_bvSolveBytes_mem_kbPlanLinked rfl rfl rfl h hfnSpec (fun _ _ _ _ h => h)
    hbuf.work_fit (bv_nat_pre (fuel := fuel) hbuf hdj) s ra R hargs hra hsp hmem
    fun st wOut hpc hrets hrest hunsat hw_len _ hload hmem_out => ?_
  have hrc_eq := congrArg Prod.fst hobs_F
  have hret_eq : (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      ((progBytes.At progPtr).union ((List.replicate wlen 0).At workPtr))).1 =
      ((F ⟨(progBytes, List.replicate wlen 0, fuel),
        by rw [List.length_replicate]; exact hfit⟩).1, ()) := Prod.ext hrc_eq rfl
  refine ⟨hpc, hret_eq ▸ hrets, hrest, fun h20 => hunsat (hrc_eq.trans h20), wOut, hw_len,
    ?_, ?_, hmem_out⟩
  · intro h10
    have h10' := hrc_eq.trans h10
    have h2 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.1) hobs_F
    dsimp only at h2; rw [hload, h10'] at h2; simpa using h2
  · intro h10 hnm
    have h10' := hrc_eq.trans h10
    have h2 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.2) hobs_F
    have hbeq : (readU64LE wOut 0 == bvTrivialSatMagic) = false := beq_eq_false_iff_ne.mpr hnm
    dsimp only at h2; rw [hload, h10'] at h2
    simpa only [beq_self_eq_true, ↓reduceIte, hbeq, Bool.false_eq_true] using h2

public theorem bvFi_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {nX maxBound : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (kbPlanLinkedMod kissatUnsatPkg) [] [] nX maxBound)
    (hleg : LegalSigAll A.lt (kbPlanLinkedMod kissatUnsatPkg).fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hcode : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    {prog : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (progPtr workPtr : BitVec 64)
    (hbuf : DetBuffersOk progPtr workPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkCap bs1.size bs2.size n))
    (hdj : DisjointBytes progPtr (FiHdr.payload bs1.data.toList).length
      workPtr (fiInnerWorkCap bs1.size bs2.size n))
    (hw_fit2 : workPtr.toNat + 2 * fiInnerWorkCap bs1.size bs2.size n + relocSlack < 2 ^ 64)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s progPtr (BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length)
      workPtr (BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n))
      (readU64LE bs1.data.toList 0))
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At progPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (cert.bound "bv_solve_bytes") ⋆ R)) :
    let V := bvFi_verified6 hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiObs := bvFiObs bs1.size bs2.size fiRes.1 fiRes.2
    let pbs := FiHdr.payload bs1.data.toList
    let cap := fiInnerWorkCap bs1.size bs2.size n
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∀ p : BVLogicalExpr, BVProg.parse pbs = some p → p.Unsat) ∧
        ∃ wOut : List UInt8, wOut.length = cap ∧
          (fiRes.1 = 10 → readU64LE wOut 0 = fiObs.magic.toBitVec) ∧
          (fiRes.1 = 10 → fiObs.magic ≠ UInt64.ofBitVec bvTrivialSatMagic →
            extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes progPtr pbs ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (cert.bound "bv_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "bv_solve_bytes")) := by
  intro V fiRes fiObs pbs cap
  obtain ⟨_, hfi_obs⟩ := bvFi_runFastInterp_obs_eq_inner hc bs1 bs2 n h16 hpad h56 hFit
  have hpl : pbs.length = bs1.size - 16 := by
    simp [pbs, FiHdr.payload, fiHdrSize, Array.length_toList]
  have hfit_in : pbs.length + cap < 2 ^ 56 := by rw [hpl]; dsimp only [cap, fiInnerWorkCap]; omega
  obtain ⟨F_pure, hF_pure⟩ := bv_solve_bytes_pure_det
  have hobs_nat_eq_fi :=
    (by
      have h1 := hF_pure pbs (List.replicate cap 0) (readU64LE bs1.data.toList 0)
        progPtr workPtr (by rw [List.length_replicate]; exact hfit_in)
        (by rw [List.length_replicate]; exact hbuf)
        (by rw [List.length_replicate]; exact hdj)
        (by rw [List.length_replicate]; exact hw_fit2)
      have h2 := hF_pure pbs (List.replicate cap 0) (readU64LE bs1.data.toList 0)
        fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
        (by rw [List.length_replicate]; exact hfit_in)
        (by rw [hpl, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56)
        (by rw [hpl, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56)
        (by rw [List.length_replicate]; exact fiInnerWorkPtr_twice_cap_fit h56)
      have h12 := h1.trans h2.symm
      rw [List.length_replicate] at h12
      exact h12.trans hfi_obs.symm)
  have hM := kbPlanLinked_moduleOk kissatUnsatPkg rfl rfl
  have hfnSpec : A.T.FnSpec hh "bv_solve_bytes"
      ((kbPlanLinkedEnv kissatUnsatPkg).orRun (kbPlanLinkedMod kissatUnsatPkg)
        "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (cert.bound "bv_solve_bytes") nX :=
    (cert.fnSpec_orRun hh (kbPlanLinkedEnv kissatUnsatPkg) k₀ hcode hu hM rfl
      (kbPlanLinkedMod_opsDet kissatUnsatPkg rfl) hleg driver_bvSolveBytes_mem_kbPlanLinked
      (fun _ _ _ _ _ h1 => bitblastLinkedEnv_noExit kissatUnsatPkg _ _ _ _ _ _ _ _ h1)).2
  haveI : ModuleNoStackAlloc (kbPlanLinkedMod kissatUnsatPkg) :=
    ModuleNoStackAlloc.of_opsDet (kbPlanLinkedMod_opsDet kissatUnsatPkg rfl)
  refine wrap5Fuel_native_eventually_of_fnSpec (callee := "bv_solve_bytes")
    (NatPost := fun rc => rc = 20#64 →
      ∀ prog : BVLogicalExpr, BVProg.parse pbs = some prog → prog.Unsat)
    A hM rfl driver_bvSolveBytes_mem_kbPlanLinked rfl rfl rfl hh hfnSpec (fun _ _ _ _ h => h)
    hbuf.work_fit (bv_nat_pre (fuel := readU64LE bs1.data.toList 0) hbuf hdj) s ra R hargs hsp hmem
    fun st wOut hpc hcallee hret_gpr hunsat hw_len _ hload hmem_out => ?_
  have hfi_obs_rc : fiObs.rc = fiRes.1 := (bvFiObs_eq_list bs1.size bs2.size fiRes.1 fiRes.2).1
  have hr_eq := (congrArg Prod.fst hobs_nat_eq_fi).trans (congrArg UInt64.toBitVec hfi_obs_rc)
  have hret_eq := hret_gpr.trans hr_eq
  refine ⟨hpc, hcallee, hret_eq, fun h20 => hunsat (hr_eq.trans (hret_eq.symm.trans h20)),
    wOut, hw_len, ?_, ?_, hmem_out⟩
  · intro h10
    have h10_bv : fiRes.1.toBitVec = 10#64 := by rw [h10]; rfl
    have h10_nat := hr_eq.trans h10_bv
    have h2 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.1) hobs_nat_eq_fi
    dsimp only at h2; rw [hload, h10_nat] at h2; simpa using h2
  · intro h10 hnm
    have h10_bv : fiRes.1.toBitVec = 10#64 := by rw [h10]; rfl
    have h10_nat := hr_eq.trans h10_bv
    have hmag_eq : readU64LE wOut 0 = fiObs.magic.toBitVec := by
      have h2 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.1) hobs_nat_eq_fi
      dsimp only at h2; rw [hload, h10_nat] at h2; simpa using h2
    have hnm_bv : readU64LE wOut 0 ≠ bvTrivialSatMagic := by
      rw [hmag_eq]; intro hbv; exact hnm (UInt64.toBitVec_inj.mp hbv)
    have hbeq : (readU64LE wOut 0 == bvTrivialSatMagic) = false := beq_eq_false_iff_ne.mpr hnm_bv
    have h3 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.2) hobs_nat_eq_fi
    dsimp only at h3; rw [hload, h10_nat] at h3
    simpa only [beq_self_eq_true, ↓reduceIte, hbeq, Bool.false_eq_true] using h3

/-! ## 4. Unified `Pack64` Theorem B Determinism Corollaries -/

/-- `Pack64` `runFastInterpPackedWith` version of `bvFi_run_eq_pureDet`. -/
public theorem bvFi_runPacked_eq_pureDet :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 //
        x.1.length + x.2.1.length < 2 ^ 56 } → BitVec 64 × BitVec 64 × List UInt8,
      (∀ (progBytes wInit : List UInt8) (fuel progPtr workPtr : BitVec 64)
          (hfit : progBytes.length + wInit.length < 2 ^ 56),
          DetBuffersOk progPtr workPtr progBytes.length wInit.length →
          DisjointBytes progPtr progBytes.length workPtr wInit.length →
          workPtr.toNat + 2 * wInit.length + relocSlack < 2 ^ 64 →
          (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
              (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
                BitVec.ofNat 64 wInit.length, fuel, ())
              ((progBytes.At progPtr).union (wInit.At workPtr))
           let wOut := (Mem.loadBytes res.2 workPtr wInit.length).getD []
           let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
           let model := if res.1.1 == 10#64 then
               if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
             else []
           (res.1.1, magic, model)) = F ⟨(progBytes, wInit, fuel), hfit⟩) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
          (pp : PackedProg := (bvFi_verified6 hc).pack64)
          (bs1 bs2 : ByteArray) (n : Nat)
          (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
          (h56 : bs1.size + bs2.size + n < 2 ^ 56)
          (hFit : bs1.size + bs2.size + n < USize.size)
          (k : UInt64 → ByteArray → α),
          let V := bvFi_verified6 hc
          let pbs := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F ⟨(pbs, List.replicate cap 0, fuel), by
            have hpl : pbs.length = bs1.size - 16 := by
              simp [pbs, FiHdr.payload, fiHdrSize, Array.length_toList]
            have hcap_le : cap ≤ n := Nat.sub_le _ _
            rw [List.length_replicate, hpl]; omega⟩
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpPackedWith V pp bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
              obs.1 ∧
            (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).magic.toBitVec =
              obs.2.1 ∧
            (bvFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2) := by
  obtain ⟨F, hF, hRun⟩ := bvFi_run_eq_pureDet
  refine ⟨F, hF, fun {α} {prog} hc pp bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  have heq := runFastInterpPackedWith_eq (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit k
  dsimp only
  rw [heq]
  exact hRun hc bs1 bs2 n h16 hpad h56 hFit k

/-- `Pack64` `runFastInterpPacked` specialization of `bvFi_runFastInterp_obs_eq_inner`. -/
public theorem bvFi_runFastInterpPacked_obs_eq_inner {prog : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
    (pp : PackedProg := (bvFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let res := runFastInterpPacked (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit
    let obs := bvFiObs bs1.size bs2.size res.1 res.2
    let pbs := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let inner := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (fiInnerInPtr, BitVec.ofNat 64 pbs.length, w, BitVec.ofNat 64 cap, fuel, ())
      ((pbs.At fiInnerInPtr).union ((List.replicate cap 0).At w))
    let wInner := (Mem.loadBytes inner.2 w cap).getD []
    let magicInner := if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64
    let modelInner := if inner.1.1 == 10#64 then
        if magicInner == bvTrivialSatMagic then [] else extractSolverModel w wInner
      else []
    res.1.toBitVec = inner.1.1 ∧
    (obs.rc.toBitVec, obs.magic.toBitVec, obs.model.data.toList) =
      (inner.1.1, magicInner, modelInner) := by
  have heq := runFastInterpPacked_eq (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit
  dsimp only
  rw [heq]
  exact bvFi_runFastInterp_obs_eq_inner hc bs1 bs2 n h16 hpad h56 hFit

end LeanQbe.T.Examples.FastInterp
