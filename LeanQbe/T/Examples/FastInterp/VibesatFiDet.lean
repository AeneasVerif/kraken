/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.VibesatFiLemmas
public import LeanQbe.T.Examples.FastInterp.VibesatFiDetOrRun
public import LeanQbe.T.Examples.FastInterp.KitDetLemmas
public import LeanQbe.T.Examples.FastInterp.KissatFiDet
public import LeanQbe.T.Examples.Vibesat.DetReloc.Target
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Det.Frame
import LeanQbe.T.FastInterp.DetBridgeLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Theorem B Agreement Bridge for Vibesat FastInterp (`FastInterp.VibesatFiDet`)

Proofs only (`0` definitions, `<= std3` axioms, `0` unsafe, `0` `Amd64`/`Arm64` imports),
instantiating `FastInterp.KitDetLemmas` (`wrap5Fuel_detOutcome_eq_inner`,
`wrap5Fuel_runFastInterpWith_inner_bytes`, `wrap5Fuel_native_eventually_of_fnSpec`) for Vibesat:
1. `hdisj_host_of_inl` & `vibesatFi_detOutcome_eq_inner`.
2. `vibesatFi_runFastInterpWith_eq_inner` & `vibesatFi_run_eq_irDet`.
3. `vibesatFi_eq_native_zero_work` & `vibesatFiLinkedModOf_eq_native_zero_work`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.DetReloc

/-! ## 1. Helper Conversions & Wrapper `orRun` Framing via `KitDetLemmas` -/

public theorem hdisj_host_of_inl {topoMod : Module}
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name) :
    ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ Full.vibesatHostFns.map Fn.name := by
  intro nm hmg hmh
  have hm' : nm ∈ vibesatHostInlMod.fns.map Fn.name := by
    rw [vibesatHostInlMod_names_eq]; exact hmh
  exact hdisj nm hmg hm'

private theorem vibesatFi_inner_pre (topoMod : Module) {cnf : List UInt8} {len1 len2 n : Nat}
    {fuel : BitVec 64}
    (h16 : 16 ≤ len1) (hpad : fiInnerWorkPad len1 len2 ≤ n)
    (h56 : len1 + len2 + n < 2 ^ 56) (hcnf : cnf.length = len1 - 16) :
    vibesatFullEnv topoMod "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, fiInnerWorkPtr len1 len2,
        BitVec.ofNat 64 (fiInnerWorkCap len1 len2 n), fuel, ())
      ((cnf.At fiInnerInPtr).union
        ((List.replicate (fiInnerWorkCap len1 len2 n) 0).At (fiInnerWorkPtr len1 len2)))
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  let w := fiInnerWorkPtr len1 len2
  let cap := fiInnerWorkCap len1 len2 n
  have hbuf : DetBuffersOk fiInnerInPtr w cnf.length (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj : DisjointBytes fiInnerInPtr cnf.length w (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56
  have hm_sep : Solver.solveBytesMem fiInnerInPtr w cnf cap
      ((cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)) :=
    sep_iff.mpr ⟨_, _, rfl,
      bytes_At_inter_empty hbuf.in_fit (by simpa using hbuf.work_fit) (by simpa using hdj),
      rfl, ⟨List.replicate cap 0, List.length_replicate, rfl⟩⟩
  exact Or.inr (vibesat_solve_bytes_dual_intro hbuf.in_fit (by simpa using hbuf.work_fit)
    (by rw [sep_emp]; exact hm_sep) (fun _ _ _ _ _ _ _ => trivial))

private theorem vibesatLinkedMod_noStackAlloc {topoMod : Module}
    [hnoG : ModuleNoStackAlloc topoMod] :
    ModuleNoStackAlloc (vibesatLinkedMod topoMod) := by
  have hdet : Full.vibesatHostModule.opsDet = true := vibesatHostFns_opsDet
  have hHost : ModuleNoStackAlloc Full.vibesatHostModule := ModuleNoStackAlloc.of_opsDet hdet
  refine ⟨?_⟩
  simp only [vibesatLinkedMod, Module.noStackAlloc, List.all_append, Bool.and_eq_true]
  exact ⟨hnoG.noStackAlloc, hHost.noStackAlloc⟩

public theorem vibesatFi_detOutcome_eq_inner {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} [ModuleNoStackAlloc topoMod]
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ Full.vibesatHostFns.map Fn.name)
    {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk ((vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod)) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "vibesat_solve_fi" ∉ M.names)
    (hSig : vibesatSolveBytesExtern.sig ∈ M.sigs)
    (bs1 bs2 : List UInt8) (n : Nat)
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    let outer := detOutcome (vibesatFiModOf M) vibesat_solve_fi
      (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    outer.1 = inner.1 ∧ (Eq inner.2 ⋆ F_outer) outer.2 := by
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) := vibesatLinkedMod_noStackAlloc
  exact wrap5Fuel_detOutcome_eq_inner
    (vibesatLinkedMod_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj) rfl
    (fnVibesatSolveBytes_mem (topoMod := topoMod)) rfl rfl rfl
    hM hExt hEx hFresh hSig vibesat_solve_fi_callsOk
    (by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
    bs1 bs2 n h16 hpad h56
    (vibesatFi_inner_pre topoMod h16 hpad h56 (by simp [FiHdr.payload, fiHdrSize]))

/-! ## 2. Composition with `Verified6` & `vibesat_solve_bytes_ir_det` -/

private theorem vibesatFi_inner_post_bytes {topoMod : Module}
    {F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8}
    (hF_ir : ∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
      DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
      (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
      let obs := F cnfBytes workInit fuel
      let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
          fuel, ()) m
      res.1 = (obs.1, ()) ∧
      ∃ workOut : List UInt8, workOut.length = workInit.length ∧
        (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
        vibesatScalarBytesEq workOut obs.2.2 ∧
        (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1))
    {bs1 bs2 : ByteArray} {n : Nat}
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    let obs := F cnf (List.replicate cap 0) fuel
    inner.1 = (obs.1, ()) ∧
    ∃ wOut : List UInt8,
      wOut.length = cap ∧
      (bytes fiInnerInPtr cnf ⋆ bytes w wOut) inner.2 ∧
      vibesatScalarBytesEq wOut obs.2.2 ∧
      maskVibesatScalars wOut = maskVibesatScalars obs.2.2 ∧
      (obs.1 = 10#64 → extractSolverModel w wOut = obs.2.1) := by
  intro cnf w cap fuel m_sub inner obs
  have hcnf_len : cnf.length = bs1.size - 16 := by
    simp [cnf, FiHdr.payload, fiHdrSize, Array.length_toList]
  have hbuf' : DetBuffersOk fiInnerInPtr w cnf.length (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj' : DisjointBytes fiInnerInPtr cnf.length w (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56
  have hm_sub_sep : (bytes fiInnerInPtr cnf ⋆ bytes w (List.replicate cap (0 : UInt8))) m_sub :=
    sep_iff.mpr ⟨_, _, rfl,
      bytes_At_inter_empty hbuf'.in_fit (by simpa using hbuf'.work_fit) hdj', rfl, rfl⟩
  have hr := hF_ir fiInnerInPtr w fuel cnf (List.replicate cap (0 : UInt8)) m_sub hbuf' hm_sub_sep
  dsimp only at hr; rw [List.length_replicate] at hr
  rcases hr with ⟨hr1, wOut, hwl, hm_cw, hsc, hmod⟩
  exact ⟨hr1, wOut, hwl, hm_cw, hsc, vibesatScalarBytesEq_iff_mask.mp hsc, hmod⟩

public theorem vibesatFi_runFastInterpWith_eq_inner {α : Type} {wm : WModule}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    {topoMod : Module} [ModuleNoStackAlloc topoMod]
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ Full.vibesatHostFns.map Fn.name)
    {M : Module}
    (hM : ModuleOk ((vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod)) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "vibesat_solve_fi" ∉ M.names)
    (hSig : vibesatSolveBytesExtern.sig ∈ M.sigs)
    {F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8}
    (hF_ir : ∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
      DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
      (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
      let obs := F cnfBytes workInit fuel
      let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
          fuel, ()) m
      res.1 = (obs.1, ()) ∧
      ∃ workOut : List UInt8, workOut.length = workInit.length ∧
        (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
        vibesatScalarBytesEq workOut obs.2.2 ∧
        (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1))
    (V : Verified6) (hVM : V.M = vibesatFiModOf M) (hVfn : V.fn = vibesat_solve_fi)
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
    let obs := F cnf (List.replicate cap 0) fuel
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpWith V bs1 bs2 n hPre hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = obs.1 ∧
      vibesatScalarBytesEq wOut obs.2.2 ∧
      maskVibesatScalars wOut = maskVibesatScalars obs.2.2 ∧
      (obs.1 = 10#64 → extractSolverModel w wOut = obs.2.1) ∧
      (vibesatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        obs.1 ∧
      (vibesatFiObs bs1.size bs2.size rc
        (extractOut bs1.size bs2.size n mem')).model.data.toList =
        (if obs.1 == 10#64 then obs.2.1 else []) := by
  intro cnf pad w wNat cap fuel obs
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) := vibesatLinkedMod_noStackAlloc
  obtain ⟨hr1, wOut, hw_len, hm_cw, hsc, hmask, hmod⟩ :=
    vibesatFi_inner_post_bytes (bs2 := bs2) hF_ir h16 hpad h56
  obtain ⟨rc, mem', hrun, hsz, hrc_in, hex_w, hex_out, hdrop⟩ :=
    wrap5Fuel_runFastInterpWith_inner_bytes
      (vibesatLinkedMod_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj) rfl
      (fnVibesatSolveBytes_mem (topoMod := topoMod)) rfl rfl rfl
      hM hExt hEx hFresh hSig vibesat_solve_fi_callsOk
      (by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
      V hVM hVfn bs1 bs2 n hPre h16 hpad h56 hFit k
      (vibesatFi_inner_pre topoMod h16 hpad h56
        (by simp [FiHdr.payload, fiHdrSize, Array.length_toList]))
      hw_len hm_cw
  have hrc_eq : rc.toBitVec = obs.1 := hrc_in.trans (congrArg Prod.fst hr1)
  have hobs_list := kissatFiObs_eq_list bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')
  have hobs_mod : (vibesatFiObs bs1.size bs2.size rc
      (extractOut bs1.size bs2.size n mem')).model.data.toList =
      (if obs.1 == 10#64 then obs.2.1 else []) := by
    change (kissatFiObs bs1.size bs2.size rc
        (extractOut bs1.size bs2.size n mem')).model.data.toList = _
    rw [hobs_list.2]
    change (kissatFiObsList bs1.size bs2.size rc.toBitVec
      (extractOut bs1.size bs2.size n mem').data.toList).2 = _
    unfold kissatFiObsList kissatFiExtractModel
    rw [show kissatFiInnerWork bs1.size bs2.size
        (extractOut bs1.size bs2.size n mem').data.toList = wOut from hdrop, hrc_eq]
    by_cases h10 : (obs.1 == 10#64) = true
    · simp only [h10, ↓reduceIte]; exact hmod (beq_iff_eq.mp h10)
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rc, mem', wOut, hrun, hsz, hw_len, hex_w, hex_out, hrc_eq, hsc, hmask, hmod, ?_, hobs_mod⟩
  rw [show (vibesatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc =
    (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc from rfl,
    hobs_list.1]
  exact hrc_eq

public theorem vibesatFi_run_eq_irDet {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      (∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
        DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
        (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
        let obs := F cnfBytes workInit fuel
        let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
            fuel, ()) m
        res.1 = (obs.1, ()) ∧
        ∃ workOut : List UInt8, workOut.length = workInit.length ∧
          (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
          vibesatScalarBytesEq workOut obs.2.2 ∧
          (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1)) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog)
          (bs1 bs2 : ByteArray) (n : Nat),
          16 ≤ bs1.size → fiInnerWorkPad bs1.size bs2.size ≤ n →
          bs1.size + bs2.size + n < 2 ^ 56 →
          ∀ (hFit : bs1.size + bs2.size + n < USize.size)
            (k : UInt64 → ByteArray → α),
          let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
          let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
          let hdisj_h := hdisj_host_of_inl hdisj
          let V := vibesatFi_verified6 hv haux (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
            hwf hnm hmem hty hfEntry hdisj_h hFresh hc
          let cnf := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let w := fiInnerWorkPtr bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F cnf (List.replicate cap 0) fuel
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            vibesatScalarBytesEq wOut obs.2.2 ∧
            maskVibesatScalars wOut = maskVibesatScalars obs.2.2 ∧
            (obs.1 = 10#64 → extractSolverModel w wOut = obs.2.1) ∧
            (vibesatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).rc.toBitVec = obs.1 ∧
            (vibesatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList =
              (if obs.1 == 10#64 then obs.2.1 else [])) := by
  have ⟨F, hF⟩ := vibesat_solve_bytes_ir_det hdec haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry hdisj hGuestEntrySig hGuestReloc
  have ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hsub' : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns := fun f hf => hqm ▸ hsub f hf
  have hdisj_h := hdisj_host_of_inl hdisj
  have hnd_clean : (topoModClean topoMod).namesNodup := by
    have := Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
    simpa [Module.namesNodup, Module.names, topoModClean, hext] using this
  have hAcycClean : (topoModClean topoMod).checkAcyclic = true := by
    rw [Module.checkAcyclic, Bool.and_eq_true]
    exact ⟨listNodup_iff.mpr hnd_clean,
      by simpa [topoModClean, hext, hexits] using (Bool.and_eq_true_iff.mp hacyc).2⟩
  have hwf_clean : ∀ f ∈ topoMod.fns, f.Wf := fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hGuestChk' := fnsRelocChecked_filterGuestTbl hAcycClean hwf_clean hGuestReloc
  have hops_g : topoMod.opsDet = true := Module.opsDet_of_relocCheck hGuestChk'
  haveI : ModuleNoStackAlloc topoMod := ModuleNoStackAlloc.of_opsDet hops_g
  have hFull :=
    vibesatLinkedMod_moduleOk hv haux hsub' hacyc hext hexits hwf hnm hmem hty hfEntry hdisj_h
  have hM := hFull.orRun (vibesatLinkedMod_opsDet hops_g)
  refine ⟨F, hF, fun {α} {prog} hc bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  exact vibesatFi_runFastInterpWith_eq_inner hv haux hsub' hacyc hext hexits hwf hnm hmem hty
    hfEntry hdisj_h hM rfl rfl (vibesatLinkedMod_fresh_fi hFresh)
    (vibesatSolveBytesExtern_sig_mem_linked topoMod) hF
    (vibesatFi_verified6 hv haux hsub' hacyc hext hexits hwf hnm hmem hty hfEntry hdisj_h hFresh
      hc)
    rfl rfl bs1 bs2 n trivial h16 hpad h56 hFit k

/-! ## 3. Arch-Free Machine Agreement Over `ArchKissatAbi` via `KitDetLemmas` -/

public theorem vibesatFi_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h32 : A.lt.legalTys i32 = [i32]) (h64 : A.lt.legalTys i64 = [i64])
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    {prog : Prog}
    (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod (topoModClean topoMod))) =
      .ok prog)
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
    (hmemPre : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At inPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (hostCert.bound "vibesat_solve_bytes") ⋆ R)) :
    let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
    let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
    let hAcycClean := topoModClean_checkAcyclic_of_certScc guestCert hacyc
    let hdisj_h := hdisj_host_of_inl hdisj
    let V := vibesatFi_verified6 (topoMod := topoModClean topoMod)
      hv haux (fun f hf => hqm ▸ hsub f hf) hAcycClean rfl rfl
      hwf hnm hmem hty hfEntry hdisj_h hFresh hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiWork := vibesatFiInnerWork bs1.size bs2.size fiRes.2.data.toList
    let fiObs := vibesatFiObs bs1.size bs2.size fiRes.1 fiRes.2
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
          vibesatScalarBytesEq wOut fiWork ∧
          maskVibesatScalars wOut = maskVibesatScalars fiWork ∧
          (fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes inPtr cnf ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (hostCert.bound "vibesat_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "vibesat_solve_bytes")) := by
  intro hv hqm hAcycClean hdisj_h V fiRes fiWork fiObs cnf cap fuel
  have hsub' : ∀ f ∈ (topoModClean topoMod).fns, f ∈ (lowerModule wm).fns :=
    fun f hf => hqm ▸ hsub f hf
  have hwf_clean : ∀ f ∈ topoMod.fns, f.Wf := fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hops_g : topoMod.opsDet = true :=
    Module.opsDet_of_relocCheck (fnsRelocChecked_filterGuestTbl hAcycClean hwf_clean hGuestReloc)
  haveI : ModuleNoStackAlloc (vibesatLinkedMod (topoModClean topoMod)) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet (topoMod := topoModClean topoMod) hops_g)
  obtain ⟨F, hF_ir, hF_fi⟩ := vibesatFi_run_eq_irDet (topoMod := topoModClean topoMod)
    hdec haux hsub hAcycClean rfl rfl hwf hnm hmem hty hfEntry hdisj hGuestEntrySig hGuestReloc
    hFresh
  obtain ⟨rc_fi, mem_fi, wOut_fi, hrun_fi, _, _, _, hex_out_fi, hrc_fi, hsc_fi, _, _,
    _, hobs_mod_fi⟩ := hF_fi hc bs1 bs2 n h16 hpad h56 hFit
    (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have hfiRes_eq : fiRes = (rc_fi, extractOut bs1.size bs2.size n mem_fi) := hrun_fi
  have hfiWork_eq : fiWork = wOut_fi := by
    dsimp only [fiWork, vibesatFiInnerWork, kissatFiInnerWork]; rw [hfiRes_eq]; dsimp only
    rw [hex_out_fi,
      List.drop_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl _)]
    simp
  let m_nat := (cnf.At inPtr).union ((List.replicate cap (0 : UInt8)).At workPtr)
  have hm_nat_sep : (bytes inPtr cnf ⋆ bytes workPtr (List.replicate cap (0 : UInt8))) m_nat :=
    sep_iff.mpr ⟨_, _, rfl,
      bytes_At_inter_empty hbuf.in_fit (by simpa using hbuf.work_fit)
        (by rw [List.length_replicate]; exact hdj), rfl, rfl⟩
  have hnat_ir := hF_ir inPtr workPtr fuel cnf (List.replicate cap (0 : UInt8)) m_nat
    (by rw [List.length_replicate]; exact hbuf) hm_nat_sep
  dsimp only at hnat_ir; rw [List.length_replicate] at hnat_ir
  obtain ⟨hr_nat, wOut_nat, hwl_nat, hm_cw_nat, hsc_nat, hmod_nat⟩ := hnat_ir
  have hFull := vibesatLinkedMod_moduleOk hv haux hsub' hAcycClean rfl rfl hwf hnm hmem hty
    hfEntry hdisj_h
  have hfnSpec := (vibesat_linked_solve_bytes_fnSpec_orRun hdec haux hsub hwf hnm hmem hty hfEntry
    hdisj hops_g guestCert hacyc hble hmax hostCert h32 h64 hh k_g k_h hc_g hc_h hu).2
  have hm_sep_nat : Solver.solveBytesMem inPtr workPtr cnf cap m_nat :=
    sep_iff.mpr ⟨_, _, rfl,
      bytes_At_inter_empty hbuf.in_fit (by simpa using hbuf.work_fit)
        (by rw [List.length_replicate]; exact hdj),
      rfl, ⟨List.replicate cap 0, List.length_replicate, rfl⟩⟩
  have hQ_nat : vibesatHostEnv "vibesat_solve_bytes"
      [i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 cnf.length, workPtr, BitVec.ofNat 64 cap, fuel, ()) m_nat
      (fun r m' => Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap r.1 ∧
        (bytes inPtr cnf ⋆ region workPtr cap) m')
      (fun _ _ _ _ => False) :=
    vibesat_solve_bytes_dual_intro hbuf.in_fit hbuf.work_fit
      (by rw [sep_emp]; exact hm_sep_nat)
      (fun r m' hdom h20 h10 hunit hm' =>
        ⟨⟨⟨hdom, h20, fun ⟨mv, nc, i0, hc0, hw0, hfl, hbd, hi0, hph, hut⟩ =>
            hunit mv nc i0 hc0 hw0 hfl hbd hi0 hph hut⟩,
          h10⟩, by rw [sep_emp] at hm'; exact hm'⟩)
  refine wrap5Fuel_native_eventually_of_fnSpec A hFull rfl
    (fnVibesatSolveBytes_mem (topoMod := topoModClean topoMod)) rfl rfl rfl hh hfnSpec
    (fun _ _ _ _ h => Or.inr h) hbuf.work_fit hQ_nat s ra R hargs hsp hmemPre
    fun st wOut hpc hcallee hret_gpr hpost_nat hw_len hm_cw hload hmem_out => ?_
  have hwOut_eq : wOut = wOut_nat := by
    have hl_nat : (Mem.loadBytes
        (detOutcome (vibesatLinkedMod (topoModClean topoMod)) fnVibesatSolveBytes
          (inPtr, BitVec.ofNat 64 cnf.length, workPtr, BitVec.ofNat 64 cap, fuel, ()) m_nat).2
        workPtr cap).getD [] = wOut_nat := by
      have hl := loadBytes_sep_At (by rw [hwl_nat]; have := hbuf.work_fit; omega)
        (by rw [sep_comm]; exact hm_cw_nat)
      rw [hwl_nat] at hl; rw [hl]; rfl
    exact hload.symm.trans hl_nat
  subst hwOut_eq
  have hr_eq : (detOutcome (vibesatLinkedMod (topoModClean topoMod)) fnVibesatSolveBytes
      (inPtr, BitVec.ofNat 64 cnf.length, workPtr, BitVec.ofNat 64 cap, fuel, ()) m_nat).1.1 =
      fiRes.1.toBitVec := by
    have h1 := congrArg Prod.fst hr_nat
    have h2 : fiRes.1 = rc_fi := congrArg Prod.fst hfiRes_eq
    exact h1.trans (hrc_fi.symm.trans (congrArg UInt64.toBitVec h2.symm))
  have hscal_eq : vibesatScalarBytesEq wOut fiWork := by
    rw [hfiWork_eq]; exact vibesatScalarBytesEq_trans hsc_nat (vibesatScalarBytesEq_symm hsc_fi)
  refine ⟨hpc, hcallee, hret_gpr.trans hr_eq, hr_eq ▸ hpost_nat, wOut, hw_len, hscal_eq,
    vibesatScalarBytesEq_iff_mask.mp hscal_eq, fun h10 => ?_, hmem_out⟩
  have hfi1 : fiRes.1 = rc_fi := congrArg Prod.fst hfiRes_eq
  have hobs_10 : (F cnf (List.replicate cap 0) fuel).1 = 10#64 := by
    rw [← hrc_fi, ← hfi1, h10]; rfl
  have hbeq : ((F cnf (List.replicate cap 0) fuel).1 == 10#64) = true := beq_iff_eq.mpr hobs_10
  have h2 : fiObs.model.data.toList = (F cnf (List.replicate cap 0) fuel).2.1 := by
    dsimp only [fiObs]; rw [hfiRes_eq]
    dsimp only [cnf, cap, fuel] at hbeq ⊢
    simpa only [hbeq, ↓reduceIte] using hobs_mod_fi
  exact (hmod_nat hobs_10).trans h2.symm

public theorem vibesatFiLinkedModOf_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints
      (vibesatTopoGuestMod qm.fns).fns = true)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl (vibesatTopoGuestMod qm.fns) [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h32 : A.lt.legalTys i32 = [i32]) (h64 : A.lt.legalTys i64 = [i64])
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog)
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
    (hmemPre : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At inPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (hostCert.bound "vibesat_solve_bytes") ⋆ R)) :
    let hAcyc := topoModClean_checkAcyclic_of_certScc guestCert hacyc
    let V := vibesatFiLinkedModOf_verified6 hdec haux hAcyc hwf hnm hmem hty hfEntry
      (hdisj_host_of_inl hdisj) hFresh hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiWork := vibesatFiInnerWork bs1.size bs2.size fiRes.2.data.toList
    let fiObs := vibesatFiObs bs1.size bs2.size fiRes.1 fiRes.2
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
          vibesatScalarBytesEq wOut fiWork ∧
          maskVibesatScalars wOut = maskVibesatScalars fiWork ∧
          (fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes inPtr cnf ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (hostCert.bound "vibesat_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "vibesat_solve_bytes")) :=
  vibesatFi_eq_native_zero_work A hdec haux (fun _ hf => topoSortFns_mem hf)
    hwf hnm hmem hty hfEntry hdisj hGuestEntrySig hGuestReloc guestCert hacyc hble hmax
    hostCert h32 h64 hFresh hh k_g k_h hc_g hc_h hu hc bs1 bs2 n h16 hpad h56 hFit
    inPtr workPtr hbuf hdj s ra R hargs hsp hmemPre

/-! ## 4. Unified `Pack64` Theorem B Determinism Corollary -/

/-- `Pack64` `runFastInterpPackedWith` version of `vibesatFi_run_eq_irDet`. -/
public theorem vibesatFi_runPacked_eq_irDet
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      (∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
          DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
          (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
          let obs := F cnfBytes workInit fuel
          let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
            (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
              fuel, ()) m
          res.1 = (obs.1, ()) ∧
          ∃ workOut : List UInt8, workOut.length = workInit.length ∧
            (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
            vibesatScalarBytesEq workOut obs.2.2 ∧
            (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1)) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog)
          (bs1 bs2 : ByteArray) (n : Nat),
          16 ≤ bs1.size → fiInnerWorkPad bs1.size bs2.size ≤ n →
          bs1.size + bs2.size + n < 2 ^ 56 →
          ∀ (hFit : bs1.size + bs2.size + n < USize.size)
            (pp : PackedProg :=
              let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
              let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
              (vibesatFi_verified6 hv haux (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
                hwf hnm hmem hty hfEntry (hdisj_host_of_inl hdisj) hFresh hc).pack64)
            (k : UInt64 → ByteArray → α),
          let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
          let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
          let hdisj_h := hdisj_host_of_inl hdisj
          let V := vibesatFi_verified6 hv haux (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
            hwf hnm hmem hty hfEntry hdisj_h hFresh hc
          let cnf := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let w := fiInnerWorkPtr bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F cnf (List.replicate cap 0) fuel
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpPackedWith V pp bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            vibesatScalarBytesEq wOut obs.2.2 ∧
            maskVibesatScalars wOut = maskVibesatScalars obs.2.2 ∧
            (obs.1 = 10#64 → extractSolverModel w wOut = obs.2.1) ∧
            (vibesatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).rc.toBitVec = obs.1 ∧
            (vibesatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList =
              (if obs.1 == 10#64 then obs.2.1 else [])) := by
  obtain ⟨F, hF, hRun⟩ := vibesatFi_run_eq_irDet hdec haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry hdisj hGuestEntrySig hGuestReloc hFresh
  refine ⟨F, hF, fun {α} {prog} hc bs1 bs2 n h16 hpad h56 hFit pp k => ?_⟩
  let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
  let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
  have heq := runFastInterpPackedWith_eq
    (vibesatFi_verified6 hv haux (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
      hwf hnm hmem hty hfEntry (hdisj_host_of_inl hdisj) hFresh hc)
    pp bs1 bs2 n trivial hFit k
  dsimp only
  rw [heq]
  exact hRun hc bs1 bs2 n h16 hpad h56 hFit k

end LeanQbe.T.Examples.FastInterp
