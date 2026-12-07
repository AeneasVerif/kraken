/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.SolverInstances
public import LeanQbe.T.Examples.FastInterp.KitDetLemmas
public import LeanQbe.T.Examples.Kissat.DetReloc.Target
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Det.Frame
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.C0StepRules

/-!
# Theorem B Agreement Bridge for Kissat FastInterp (`FastInterp.KissatFiDet`)

Proofs only (`0` definitions, `<= std3`, `0` `Amd64`/`Arm64` imports, `0` native edits),
instantiating `FastInterp.KitDetLemmas` for Kissat (`kissat_solve_fi` → `kissat_solve_bytes`):
1. `kissatFi_inner_detBuffersOk`, `kissatFi_inner_disjointBytes`, `kissatFi_inner_frame_split`.
2. `kissatFiExtractModelBA_toList` & `kissatFiObs_eq_list`.
3. `kissatFi_detOutcome_eq_inner`, `kissatFi_runFastInterpWith_eq_kissatSolveObs`,
   `kissatFi_run_eq_pureDet`, `kissatFiDual_run_eq_pureDet`, and
   `kissatFi_runFastInterp_obs_eq_kissatSolveObs` via `wrap5Fuel_detOutcome_eq_inner` and
   `wrap5Fuel_runFastInterpWith_inner_bytes`.
4. `kissatFi_eq_native_zero_work` & `kissatFiDual_eq_native_zero_work` via
   `wrap5Fuel_native_eventually_of_fnSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Kissat.KissatCertCommon

/-! ## 1. Inner Base-0 Placement Validity & Outer-Frame Heap Split -/

public theorem kissatFi_inner_detBuffersOk {len1 len2 n : Nat}
    (h16 : 16 ≤ len1) (hpad : fiInnerWorkPad len1 len2 ≤ n)
    (h56 : len1 + len2 + n < 2 ^ 56) :
    DetBuffersOk fiInnerInPtr (fiInnerWorkPtr len1 len2)
      (len1 - 16) (fiInnerWorkCap len1 len2 n) :=
  fiInnerPlacement_detBuffersOk h16 hpad h56

public theorem kissatFi_inner_disjointBytes {len1 len2 n : Nat}
    (h16 : 16 ≤ len1) (h56 : len1 + len2 + n < 2 ^ 56) :
    DisjointBytes fiInnerInPtr (len1 - 16) (fiInnerWorkPtr len1 len2)
      (fiInnerWorkCap len1 len2 n) :=
  .inr (.inr (.inl (fiInnerPlacement_disjoint h16 h56)))

public theorem kissatFi_inner_frame_split {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    (Eq m_sub ⋆ F_outer) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
  fiInnerPlacement_twoBuf_frame_split h16 hpad h56

/-! ## 2. `ByteArray` ↔ `List UInt8` Observation & Extraction Bridges -/

public theorem kissatFiExtractModelBA_toList (len1 len2 : Nat) (out : ByteArray) :
    (kissatFiExtractModelBA len1 len2 out).data.toList =
      kissatFiExtractModel len1 len2 out.data.toList := by
  unfold kissatFiExtractModelBA kissatFiExtractModel kissatFiInnerWork extractSolverModel
  dsimp only
  have hmv : (fiReadU64LEBA out (fiInnerWorkPad len1 len2 + 2304)).toNat =
      (readU64LE (out.data.toList.drop (fiInnerWorkPad len1 len2)) 2304).toNat := by
    rw [readU64LE_drop_eq, ← fiReadU64LEBA_toBitVec]; rfl
  have hvals : (fiReadU64LEBA out (fiInnerWorkPad len1 len2 + 2368) -
        fiAlign64 (UInt64.ofNat (len1 + len2))).toNat =
      (readU64LE (out.data.toList.drop (fiInnerWorkPad len1 len2)) 2368 -
        fiInnerWorkPtr len1 len2).toNat := by
    have hwp : (fiAlign64 (UInt64.ofNat (len1 + len2))).toBitVec = fiInnerWorkPtr len1 len2 := rfl
    rw [readU64LE_drop_eq, ← fiReadU64LEBA_toBitVec, ← hwp]; rfl
  rw [hmv, hvals, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.extract_eq_take_drop, List.drop_drop]
  congr 1; omega

public theorem kissatFiObs_eq_list (len1 len2 : Nat) (rc : UInt64) (out : ByteArray) :
    (kissatFiObs len1 len2 rc out).rc = rc ∧
    (kissatFiObs len1 len2 rc out).model.data.toList =
      (kissatFiObsList len1 len2 rc.toBitVec out.data.toList).2 := by
  unfold kissatFiObs kissatFiObsList
  have hbeq : (rc == 10) = (rc.toBitVec == 10#64) := by
    cases h : (rc == 10)
    · symm; rw [beq_eq_false_iff_ne]; intro heq
      have hr : rc = 10 := UInt64.toBitVec_inj.mp heq
      rw [hr] at h; cases h
    · symm; rw [beq_iff_eq]; exact congrArg UInt64.toBitVec (beq_iff_eq.mp h)
  rw [hbeq]
  by_cases h10 : (rc.toBitVec == 10#64) = true
  · simp only [h10, ↓reduceIte]; exact ⟨trivial, kissatFiExtractModelBA_toList len1 len2 out⟩
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, rfl⟩

/-! ## 3. Lifting `kissat_solve_bytes` Across `kissat_solve_fi` via `KitDetLemmas` -/

private theorem not_mem_kissat_fi_bool :
    !(fullSpecs.map SpecEntry.name).elem "kissat_solve_fi" = true := by
  t_kernel_rfl

public theorem kissat_solve_fi_not_mem_kissat :
    "kissat_solve_fi" ∉ kissatModule.names := by
  intro hm
  have hnm : kissatModule.names = fullSpecs.map SpecEntry.name := by
    have hext : kissatModule.externs = [] := rfl
    simp [Module.names, hext, fullSpecs_names]
  rw [hnm] at hm
  exact not_mem_of_elem_eq_false not_mem_kissat_fi_bool hm

private theorem kissatSolveBytes_sig_mem_kissat :
    kissatSolveBytesExtern.sig ∈ kissatModule.sigs :=
  List.mem_append_left _ (List.mem_map.mpr ⟨fullSolveBytesFn, fullSolveBytesFn_mem, rfl⟩)

private theorem kissatFi_inner_pre {cnf : List UInt8} {len1 len2 n : Nat} {fuel : BitVec 64}
    (h16 : 16 ≤ len1) (hpad : fiInnerWorkPad len1 len2 ≤ n)
    (h56 : len1 + len2 + n < 2 ^ 56) (hcnf : cnf.length = len1 - 16) :
    fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, fiInnerWorkPtr len1 len2,
        BitVec.ofNat 64 (fiInnerWorkCap len1 len2 n), fuel, ())
      ((cnf.At fiInnerInPtr).union
        ((List.replicate (fiInnerWorkCap len1 len2 n) 0).At (fiInnerWorkPtr len1 len2)))
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  have hbuf : DetBuffersOk fiInnerInPtr (fiInnerWorkPtr len1 len2) cnf.length
      (List.replicate (fiInnerWorkCap len1 len2 n) (0 : UInt8)).length := by
    rw [hcnf, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj : DisjointBytes fiInnerInPtr cnf.length (fiInnerWorkPtr len1 len2)
      (List.replicate (fiInnerWorkCap len1 len2 n) (0 : UInt8)).length := by
    rw [hcnf, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56
  have hm_sep : (bytes fiInnerInPtr cnf ⋆
      region (fiInnerWorkPtr len1 len2) (fiInnerWorkCap len1 len2 n) ⋆ emp)
      ((cnf.At fiInnerInPtr).union
        ((List.replicate (fiInnerWorkCap len1 len2 n) 0).At (fiInnerWorkPtr len1 len2))) :=
    solveBytesSpec_mem List.length_replicate hbuf.in_fit (by simpa using hbuf.work_fit)
      (by simpa using hdj)
  exact fullEnv_solve_bytes_of ⟨(cnf, fiInnerWorkCap len1 len2 n), emp,
    ⟨rfl, rfl, hbuf.in_fit, by simpa using hbuf.work_fit⟩, hm_sep, fun _ _ _ _ _ => trivial⟩

public theorem kissatFi_detOutcome_eq_inner {M : Module}
    (hM : ModuleOk (fullEnv.orRun kissatModule) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "kissat_solve_fi" ∉ M.names)
    (hSig : kissatSolveBytesExtern.sig ∈ M.sigs)
    (bs1 bs2 : List UInt8) (n : Nat)
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome kissatModule fnSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    let outer := detOutcome (kissatFiModOfMod M) kissat_solve_fi
      (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    outer.1 = inner.1 ∧ (Eq inner.2 ⋆ F_outer) outer.2 :=
  wrap5Fuel_detOutcome_eq_inner full_moduleOk rfl fnSolveBytes_mem rfl rfl rfl
    hM hExt hEx hFresh hSig kissat_solve_fi_callsOk
    (by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
    bs1 bs2 n h16 hpad h56
    (kissatFi_inner_pre h16 hpad h56 (by simp [FiHdr.payload, fiHdrSize]))

/-! ## 4. Composition with `Verified6` & `kissat_solve_bytes_pure_det` -/

private theorem kissatFi_inner_post_bytes {bs1 bs2 : ByteArray} {n : Nat}
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome kissatModule fnSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    ∃ wOut : List UInt8,
      wOut.length = cap ∧
      (bytes fiInnerInPtr cnf ⋆ bytes w wOut) inner.2 ∧
      kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w =
        (inner.1.1, maskKissatScalars wOut,
          if inner.1.1 == 10#64 then extractSolverModel w wOut else []) := by
  intro cnf w cap fuel m_sub inner
  have hcnf_len : cnf.length = bs1.size - 16 := by
    simp [cnf, FiHdr.payload, fiHdrSize, Array.length_toList]
  have hbuf := kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj := kissatFi_inner_disjointBytes h16 h56
  have hbuf' : DetBuffersOk fiInnerInPtr w cnf.length (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hbuf
  have hdj' : DisjointBytes fiInnerInPtr cnf.length w (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hdj
  obtain ⟨_, wOut, _, hw_len, _, hm_cw, _, _, _⟩ :=
    kissat_solve_bytes_reloc (wInit₁ := List.replicate cap (0 : UInt8))
      (wInit₂ := List.replicate cap (0 : UInt8)) (fuel := fuel)
      hbuf' hdj' hbuf' hdj' rfl (kissatScalarBytesEq_refl _)
  rw [List.length_replicate] at hw_len hm_cw
  have hload : (Mem.loadBytes inner.2 w cap).getD [] = wOut := by
    have hl := loadBytes_sep_At (by rw [hw_len]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_cw)
    rw [← hw_len, hl]; rfl
  refine ⟨wOut, hw_len, hm_cw, ?_⟩
  unfold kissatSolveObs; dsimp only; rw [List.length_replicate]
  exact congrArg (fun bs => (inner.1.1, maskKissatScalars bs,
    if inner.1.1 == 10#64 then extractSolverModel w bs else [])) hload

public theorem kissatFi_runFastInterpWith_eq_kissatSolveObs {α : Type} {M : Module}
    (hM : ModuleOk (fullEnv.orRun kissatModule) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "kissat_solve_fi" ∉ M.names)
    (hSig : kissatSolveBytesExtern.sig ∈ M.sigs)
    (V : Verified6) (hVM : V.M = kissatFiModOfMod M) (hVfn : V.fn = kissat_solve_fi)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let cnf := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let obs := kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpWith V bs1 bs2 n hPre hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = obs.1 ∧
      maskKissatScalars wOut = obs.2.1 ∧
      (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        obs.1 ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).model.data.toList =
        obs.2.2 := by
  intro cnf pad w wNat cap fuel obs
  obtain ⟨wOut, hw_len, hm_cw, hobs_eq⟩ := kissatFi_inner_post_bytes (bs2 := bs2) h16 hpad h56
  obtain ⟨rc, mem', hrun, hsz, hrc_in, hex_w, hex_out, hdrop⟩ :=
    wrap5Fuel_runFastInterpWith_inner_bytes full_moduleOk rfl fnSolveBytes_mem rfl rfl rfl
      hM hExt hEx hFresh hSig kissat_solve_fi_callsOk
      (by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
      V hVM hVfn bs1 bs2 n hPre h16 hpad h56 hFit k
      (kissatFi_inner_pre h16 hpad h56 (by simp [FiHdr.payload, fiHdrSize, Array.length_toList]))
      hw_len hm_cw
  have hrc_eq : rc.toBitVec = obs.1 := hrc_in.trans (congrArg Prod.fst hobs_eq).symm
  have hmask_eq : maskKissatScalars wOut = obs.2.1 :=
    (congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.1) hobs_eq).symm
  have hmod_eq : (if rc.toBitVec == 10#64 then extractSolverModel w wOut else []) = obs.2.2 := by
    have h2 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.2) hobs_eq
    rw [← hrc_in] at h2; exact h2.symm
  have hobs_list := kissatFiObs_eq_list bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')
  have hobs_mod : (kissatFiObs bs1.size bs2.size rc
      (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2 := by
    rw [hobs_list.2]; unfold kissatFiObsList kissatFiExtractModel
    change (if rc.toBitVec == 10#64 then
        (rc.toBitVec,
          extractSolverModel w ((extractOut bs1.size bs2.size n mem').data.toList.drop pad))
      else (rc.toBitVec, [])).2 = obs.2.2
    rw [hdrop]
    by_cases h10 : (rc.toBitVec == 10#64) = true <;>
      simp only [h10, ↓reduceIte, Bool.false_eq_true] at hmod_eq ⊢ <;> exact hmod_eq
  refine ⟨rc, mem', wOut, hrun, hsz, hw_len, hex_w, hex_out, hrc_eq, hmask_eq, ?_, ?_, hobs_mod⟩
  · intro h10
    have h10_bv : (rc.toBitVec == 10#64) = true := by
      rw [beq_iff_eq]; exact congrArg UInt64.toBitVec (beq_iff_eq.mp h10)
    simpa [h10_bv] using hmod_eq
  · rw [hobs_list.1]; exact hrc_eq

public theorem kissatFi_run_eq_pureDet :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 //
        x.1.length + x.2.1.length < 2 ^ 56 } → BitVec 64 × List UInt8 × List UInt8,
      (∀ (cnfBytes wInit : List UInt8) (fuel inPtr workPtr : BitVec 64)
          (hfit : cnfBytes.length + wInit.length < 2 ^ 56),
          DetBuffersOk inPtr workPtr cnfBytes.length wInit.length →
          DisjointBytes inPtr cnfBytes.length workPtr wInit.length →
          kissatSolveObs cnfBytes wInit fuel inPtr workPtr =
            F ⟨(cnfBytes, maskKissatScalars wInit, fuel),
              by rw [maskKissatScalars_length]; exact hfit⟩) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
          (bs1 bs2 : ByteArray) (n : Nat)
          (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
          (h56 : bs1.size + bs2.size + n < 2 ^ 56)
          (hFit : bs1.size + bs2.size + n < USize.size)
          (k : UInt64 → ByteArray → α),
          let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
          let cnf := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let w := fiInnerWorkPtr bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F ⟨(cnf, maskKissatScalars (List.replicate cap 0), fuel), by
            have hcl : cnf.length = bs1.size - 16 := by
              simp [cnf, FiHdr.payload, fiHdrSize, Array.length_toList]
            have hcap_le : cap ≤ n := Nat.sub_le _ _
            rw [maskKissatScalars_length, List.length_replicate, hcl]; omega⟩
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            maskKissatScalars wOut = obs.2.1 ∧
            (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
            (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
              obs.1 ∧
            (kissatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2) := by
  obtain ⟨F, hF⟩ := kissat_solve_bytes_pure_det
  refine ⟨F, hF, fun {α} {prog} hc bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  have hres := kissatFi_runFastInterpWith_eq_kissatSolveObs
    (full_moduleOk.orRun kissatModule_opsDet) rfl rfl
    kissat_solve_fi_not_mem_kissat kissatSolveBytes_sig_mem_kissat
    (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    rfl rfl bs1 bs2 n trivial h16 hpad h56 hFit k
  have hcnf_len : (FiHdr.payload bs1.data.toList).length = bs1.size - 16 := by
    simp [FiHdr.payload, fiHdrSize, Array.length_toList]
  have hobs_F := hF (FiHdr.payload bs1.data.toList)
    (List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0)
    (readU64LE bs1.data.toList 0) fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
    (by rw [hcnf_len, List.length_replicate]; unfold fiInnerWorkCap; omega)
    (by rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56)
    (by rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56)
  dsimp only at hres ⊢; rw [← hobs_F]; exact hres

public theorem kissatFiDual_run_eq_pureDet {α : Type} {prog : Prog}
    (hc : FastInterp.compile (kissatFiModOfDual kissatDualPkg) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let V := kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let cnf := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let obs := kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = obs.1 ∧
      maskKissatScalars wOut = obs.2.1 ∧
      (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        obs.1 ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).model.data.toList =
        obs.2.2 :=
  kissatFi_runFastInterpWith_eq_kissatSolveObs (full_moduleOk.orRun kissatModule_opsDet) rfl rfl
    kissat_solve_fi_not_mem_kissat kissatSolveBytes_sig_mem_kissat
    (kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    rfl rfl bs1 bs2 n trivial h16 hpad h56 hFit k

public theorem kissatFi_runFastInterp_obs_eq_kissatSolveObs {prog : Prog}
    (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let res := runFastInterp V bs1 bs2 n trivial hFit
    let fiObs := kissatFiObs bs1.size bs2.size res.1 res.2
    let cnf := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    (fiObs.rc.toBitVec,
      maskKissatScalars (kissatFiInnerWork bs1.size bs2.size res.2.data.toList),
      fiObs.model.data.toList) =
      kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w := by
  intro V res fiObs cnf w cap fuel
  obtain ⟨rc, mem', wOut, hrun, _, _, _, hex_out, _, hmask, _, hobs_rc, hobs_mod⟩ :=
    kissatFi_runFastInterpWith_eq_kissatSolveObs (full_moduleOk.orRun kissatModule_opsDet) rfl rfl
      kissat_solve_fi_not_mem_kissat kissatSolveBytes_sig_mem_kissat
      V rfl rfl bs1 bs2 n trivial h16 hpad h56 hFit
      (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have hres : res = (rc, extractOut bs1.size bs2.size n mem') := hrun
  have hdrop : kissatFiInnerWork bs1.size bs2.size
      (extractOut bs1.size bs2.size n mem').data.toList = wOut := by
    unfold kissatFiInnerWork
    rw [hex_out, List.drop_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl _)]
    simp
  dsimp only [fiObs]; rw [hres, hdrop]
  exact Prod.ext hobs_rc (Prod.ext hmask hobs_mod)

/-! ## 5. Arch-Free Native Agreement (`ArchKissatAbi`) via `KitDetLemmas` -/

public theorem kissatFi_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {nX maxBound : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (kissatModule.inlinePlan fullPlan) [] [] nX maxBound)
    (hleg : LegalSigAll A.lt kissatModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hcode : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (inPtr workPtr : BitVec 64)
    (hbuf : DetBuffersOk inPtr workPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkCap bs1.size bs2.size n))
    (hdj : DisjointBytes inPtr (FiHdr.payload bs1.data.toList).length
      workPtr (fiInnerWorkCap bs1.size bs2.size n))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s inPtr (BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length)
      workPtr (BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n))
      (readU64LE bs1.data.toList 0))
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At inPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (cert.bound "kissat_solve_bytes") ⋆ R)) :
    let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiWork := kissatFiInnerWork bs1.size bs2.size fiRes.2.data.toList
    let fiObs := kissatFiObs bs1.size bs2.size fiRes.1 fiRes.2
    let cnf := FiHdr.payload bs1.data.toList
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec ∧
        Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap fiRes.1.toBitVec ∧
        ∃ wOut : List UInt8, wOut.length = cap ∧
          maskKissatScalars wOut = maskKissatScalars fiWork ∧
          kissatScalarBytesEq wOut fiWork ∧
          (fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes inPtr cnf ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (cert.bound "kissat_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "kissat_solve_bytes")) := by
  intro V fiRes fiWork fiObs cnf cap fuel
  have hcnf_len : cnf.length = bs1.size - 16 := by
    simp [cnf, FiHdr.payload, fiHdrSize, Array.length_toList]
  have hfit_inner : cnf.length + cap < 2 ^ 56 := by
    rw [hcnf_len]; unfold cap fiInnerWorkCap; omega
  have hfi_obs := kissatFi_runFastInterp_obs_eq_kissatSolveObs hc bs1 bs2 n h16 hpad h56 hFit
  obtain ⟨F_pure, hF_pure⟩ := kissat_solve_bytes_pure_det
  have hrel_fi_nat : kissatSolveObs cnf (List.replicate cap 0) fuel inPtr workPtr =
      kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr
        (fiInnerWorkPtr bs1.size bs2.size) :=
    (hF_pure cnf (List.replicate cap 0) fuel inPtr workPtr
      (by rw [List.length_replicate]; exact hfit_inner)
      (by rw [List.length_replicate]; exact hbuf)
      (by rw [List.length_replicate]; exact hdj)).trans
    (hF_pure cnf (List.replicate cap 0) fuel fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
      (by rw [List.length_replicate]; exact hfit_inner)
      (by rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56)
      (by rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56)).symm
  have hfnSpec := (cert.fnSpec_orRun_inlinePlan hh fullEnv k₀ hcode hu full_moduleOk
    kissatModule_noExit kissatModule_opsDet hleg fullSolveBytesFn_mem
    (fullEnv_noExit _ fullSolveBytesFn_mem)).2
  have hm_sep_nat : Solver.solveBytesMem inPtr workPtr cnf cap
      ((cnf.At inPtr).union ((List.replicate cap 0).At workPtr)) :=
    sep_iff.mpr ⟨_, _, rfl,
      bytes_At_inter_empty hbuf.in_fit (by simpa using hbuf.work_fit)
        (by simpa using hdj),
      rfl, ⟨List.replicate cap 0, List.length_replicate, rfl⟩⟩
  have hQ_nat : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 cnf.length, workPtr, BitVec.ofNat 64 cap, fuel, ())
      ((cnf.At inPtr).union ((List.replicate cap 0).At workPtr))
      (fun r m' =>
        Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap r.1 ∧
        (bytes inPtr cnf ⋆ region workPtr cap) m')
      (fun _ _ _ _ => False) :=
    fullEnv_solve_bytes_dual_of
      ⟨(cnf, cap), emp, ⟨rfl, rfl, hbuf.in_fit, hbuf.work_fit⟩,
        by rw [sep_emp]; exact hm_sep_nat,
        fun r _ m' hpost hm' => ⟨hpost, by rw [sep_emp] at hm'; exact hm'⟩⟩
  refine wrap5Fuel_native_eventually_of_fnSpec A full_moduleOk rfl fullSolveBytesFn_mem
    rfl rfl rfl hh hfnSpec (fun _ _ _ _ h => h) hbuf.work_fit hQ_nat s ra R hargs hsp hmem
    fun st wOut hpc hcallee hret_gpr hpost_nat hw_len hm_cw hload hmem_out => ?_
  let res_nat := detOutcome kissatModule fullSolveBytesFn
    (inPtr, BitVec.ofNat 64 cnf.length, workPtr, BitVec.ofNat 64 cap, fuel, ())
    ((cnf.At inPtr).union ((List.replicate cap 0).At workPtr))
  have hobs_nat : (res_nat.1.1, maskKissatScalars wOut,
      if res_nat.1.1 == 10#64 then extractSolverModel workPtr wOut else []) =
      (fiObs.rc.toBitVec, maskKissatScalars fiWork, fiObs.model.data.toList) := by
    have h0 : kissatSolveObs cnf (List.replicate cap 0) fuel inPtr workPtr =
        (res_nat.1.1, maskKissatScalars wOut,
          if res_nat.1.1 == 10#64 then extractSolverModel workPtr wOut else []) := by
      unfold kissatSolveObs; dsimp only; rw [List.length_replicate]
      exact congrArg (fun bs => (res_nat.1.1, maskKissatScalars bs,
        if res_nat.1.1 == 10#64 then extractSolverModel workPtr bs else [])) hload
    exact h0.symm.trans (hrel_fi_nat.trans hfi_obs.symm)
  have hfi_obs_rc : fiObs.rc = fiRes.1 := (kissatFiObs_eq_list bs1.size bs2.size fiRes.1 fiRes.2).1
  have hr_eq := (congrArg Prod.fst hobs_nat).trans (congrArg UInt64.toBitVec hfi_obs_rc)
  have hmask_eq := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.1) hobs_nat
  refine ⟨hpc, hcallee, hret_gpr.trans hr_eq, hr_eq ▸ hpost_nat, wOut, hw_len, hmask_eq,
    kissatScalarBytesEq_iff_mask.mpr hmask_eq, fun h10 => ?_, hmem_out⟩
  have h10_nat : (res_nat.1.1 == 10#64) = true := by
    rw [beq_iff_eq, hr_eq, h10]; rfl
  have h2 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.2) hobs_nat
  dsimp only at h2
  rw [h10_nat] at h2
  exact h2

public theorem kissatFiDual_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {nX maxBound : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (kissatModule.inlinePlan fullPlan) [] [] nX maxBound)
    (hleg : LegalSigAll A.lt kissatModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hcode : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOfDual kissatDualPkg) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (inPtr workPtr : BitVec 64)
    (hbuf : DetBuffersOk inPtr workPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkCap bs1.size bs2.size n))
    (hdj : DisjointBytes inPtr (FiHdr.payload bs1.data.toList).length
      workPtr (fiInnerWorkCap bs1.size bs2.size n))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s inPtr (BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length)
      workPtr (BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n))
      (readU64LE bs1.data.toList 0))
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At inPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (cert.bound "kissat_solve_bytes") ⋆ R)) :
    let V := kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiWork := kissatFiInnerWork bs1.size bs2.size fiRes.2.data.toList
    let fiObs := kissatFiObs bs1.size bs2.size fiRes.1 fiRes.2
    let cnf := FiHdr.payload bs1.data.toList
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec ∧
        Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap fiRes.1.toBitVec ∧
        ∃ wOut : List UInt8, wOut.length = cap ∧
          maskKissatScalars wOut = maskKissatScalars fiWork ∧
          kissatScalarBytesEq wOut fiWork ∧
          (fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes inPtr cnf ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (cert.bound "kissat_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "kissat_solve_bytes")) := by
  have heq : runFastInterp
      (kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
      bs1 bs2 n trivial hFit =
      runFastInterp
        (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
        bs1 bs2 n trivial hFit := rfl
  simpa only [heq] using
    kissatFi_eq_native_zero_work A cert hleg hh k₀ hcode hu hc bs1 bs2 n h16 hpad h56 hFit
      inPtr workPtr hbuf hdj s ra R hargs hsp hmem

/-! ## 4. Unified `Pack64` Theorem B Determinism Corollaries -/

/-- `Pack64` `runFastInterpPackedWith` version of `kissatFi_run_eq_pureDet`. -/
public theorem kissatFi_runPacked_eq_pureDet :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 //
        x.1.length + x.2.1.length < 2 ^ 56 } → BitVec 64 × List UInt8 × List UInt8,
      (∀ (cnfBytes wInit : List UInt8) (fuel inPtr workPtr : BitVec 64)
          (hfit : cnfBytes.length + wInit.length < 2 ^ 56),
          DetBuffersOk inPtr workPtr cnfBytes.length wInit.length →
          DisjointBytes inPtr cnfBytes.length workPtr wInit.length →
          kissatSolveObs cnfBytes wInit fuel inPtr workPtr =
            F ⟨(cnfBytes, maskKissatScalars wInit, fuel),
              by rw [maskKissatScalars_length]; exact hfit⟩) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
          (pp : PackedProg :=
            (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl
              kissat_solve_fi_not_mem_kissat hc).pack64)
          (bs1 bs2 : ByteArray) (n : Nat)
          (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
          (h56 : bs1.size + bs2.size + n < 2 ^ 56)
          (hFit : bs1.size + bs2.size + n < USize.size)
          (k : UInt64 → ByteArray → α),
          let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
          let cnf := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let w := fiInnerWorkPtr bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F ⟨(cnf, maskKissatScalars (List.replicate cap 0), fuel), by
            have hcl : cnf.length = bs1.size - 16 := by
              simp [cnf, FiHdr.payload, fiHdrSize, Array.length_toList]
            have hcap_le : cap ≤ n := Nat.sub_le _ _
            rw [maskKissatScalars_length, List.length_replicate, hcl]
            omega⟩
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpPackedWith V pp bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            maskKissatScalars wOut = obs.2.1 ∧
            (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
            (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
              obs.1 ∧
            (kissatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2) := by
  obtain ⟨F, hF, hRun⟩ := kissatFi_run_eq_pureDet
  refine ⟨F, hF, fun {α} {prog} hc pp bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  have heq := runFastInterpPackedWith_eq
    (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    pp bs1 bs2 n trivial hFit k
  dsimp only
  rw [heq]
  exact hRun hc bs1 bs2 n h16 hpad h56 hFit k

/-- `Pack64` dual SAT+UNSAT specialization of `kissatFi_runPacked_eq_pureDet`. -/
public theorem kissatFiDual_runPacked_eq_pureDet {α : Type} {prog : Prog}
    (hc : FastInterp.compile (kissatFiModOfDual kissatDualPkg) = .ok prog)
    (pp : PackedProg :=
      (kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let V := kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let cnf := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let obs := kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpPackedWith V pp bs1 bs2 n trivial hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = obs.1 ∧
      maskKissatScalars wOut = obs.2.1 ∧
      (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        obs.1 ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).model.data.toList =
        obs.2.2 := by
  have heq := runFastInterpPackedWith_eq
    (kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    pp bs1 bs2 n trivial hFit k
  dsimp only
  rw [heq]
  exact kissatFiDual_run_eq_pureDet hc bs1 bs2 n h16 hpad h56 hFit k

/-- `Pack64` `(rc, maskKissatScalars innerWork, model)` agreement for `runFastInterpPacked`. -/
public theorem kissatFi_runFastInterpPacked_obs_eq_kissatSolveObs {prog : Prog}
    (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
    (pp : PackedProg :=
      (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let res := runFastInterpPacked V pp bs1 bs2 n trivial hFit
    let fiObs := kissatFiObs bs1.size bs2.size res.1 res.2
    let cnf := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    (fiObs.rc.toBitVec,
      maskKissatScalars (kissatFiInnerWork bs1.size bs2.size res.2.data.toList),
      fiObs.model.data.toList) =
      kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w := by
  have heq := runFastInterpPacked_eq
    (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    pp bs1 bs2 n trivial hFit
  dsimp only
  rw [heq]
  exact kissatFi_runFastInterp_obs_eq_kissatSolveObs hc bs1 bs2 n h16 hpad h56 hFit

end LeanQbe.T.Examples.FastInterp
