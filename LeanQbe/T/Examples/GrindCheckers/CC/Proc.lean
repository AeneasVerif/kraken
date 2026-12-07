/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Proofs3
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas

/-!
# `GrindCheckers.CC.Proc`: `NativeProc`, `FastInterp` `Verified6`, & Soundness Theorems

Packages the verified 14-function C0 multi-sorted congruence-closure solver `cc_module`
(`<= std3`, `0` arch imports, `<= 6` args, zero unverified certificate `cert_len = 0`) as:
1. **`ccUnit` & `ccInterpReal`**: verified `QbeUnit` and `InterpRealization`.
2. **`ccProc (workLen)`**: arch-free `NativeProc` (`outs = #[]`, zero output copy) for W^X native
   JIT (`Realization byteSem ccUnit`), verified interpreter, or kernel execution.
3. **`ccVerified6`**: verified fuel-free base-0 `FastInterp` bundle with bytecode slot allocation
   (`Verified6.slotAlloc`), superinstruction fusion (`Verified6.fuse`), and 64-bit word packing
   (`Verified6.pack64` / `runFastInterpPackedRc`).
4. **Top-level universe-polymorphic soundness theorems**:
   - `cc_eq_sound` / `cc_diseq_sound`: `NativeProc` soundness for `goal_lhs = goal_rhs` and
     disequality conjunction refutation.
   - `cc_fastinterp_eq_sound` / `cc_fastinterp_diseq_unsat_sound`: pure-Lean `FastInterp` (`Pack64`)
     soundness with empty `certBA`.
5. **Pure `CC01` wire encoders** (`CcNode`, `encodeCcProbBA`, `encodeCcEqProbBA`,
   `encodeCcDiseqProbBA`) for tests and benchmarks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CC

universe u

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open scoped LeanQbe.T.FC

/-! ## 1. Verified `QbeUnit` & `InterpRealization` -/

/-- The verified QBE unit of the `CC1` direct congruence-closure solver. -/
@[expose] public def ccUnit : QbeUnit :=
  ⟨cc_module, ccEnv, ccModule_ok⟩

/-- Certified interpreter realization of `ccUnit`. -/
@[expose, interp_realization] public def ccInterpReal : InterpRealization ccUnit :=
  InterpRealization.ofUnit ccUnit rfl

public theorem cc_module_externs : cc_module.externs = [] := rfl

public theorem cc_solve_bytes_mem : cc_solve_bytes ∈ cc_module.fns := by
  simp [cc_module, cc_fns]

/-! ## 2. Arch-Free `NativeProc` (`outs = #[]`, Zero Output Copy) -/

/-- Byte-buffer C ABI for `cc_solve_bytes(prob, prob_len, cert, cert_len, work, work_len)`
with one zero-initialized scratch buffer of `workLen` bytes and zero output reads (`outs = #[]`). -/
@[expose] public def ccAbi (workLen : Nat := 4096) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Decidable length-only arena domain (`prob_len + cert_len + workLen ≤ 2^40`). -/
@[expose] public def ccDom (workLen : Nat := 4096) : NativeDom :=
  nativeArenaDom (ccAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition: returns `0` or `1`, and `1` certifies `CcCheckValid` on `ins[0]`. -/
@[expose] public def ccPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 0 < ins.size) (ps : List (BitVec 32)),
      bytesOf (t := i32) ps = ins[0] ∧ CcCheckValid ps)

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Arch-free `QbeCallSpec` contract for `cc_solve_bytes` at any scratch size `workLen`. -/
public theorem cc_callSpec (workLen : Nat := 4096) :
    QbeCallSpec ccUnit "cc_solve_bytes" (ccAbi workLen) (ccDom workLen) ccPost := by
  refine ⟨cc_solve_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [ccUnit, cc_module, cc_fns, cc_solve_bytes, nativeSig, ccAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : (ccAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (ccAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [ccAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, ccAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [ccAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [ccAbi, NativeAbi.ofArgs])
      simp [ccAbi, NativeAbi.ofArgs] at this
      rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    have hm' : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 b2 ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm
      rw [Std.ExtHashMap.sep_emp] at hm
      simp only [bytes]
      framecalc
    refine cc_solve_bytes_wp ccEnv (fun _ _ _ _ h => h) _ m _ _
      ⟨b0, b1, b2, arenaMem inRest, hm',
        toNat_ofNat_len (n := b0.length) (by omega),
        toNat_ofNat_len (n := b1.length) (by omega),
        toNat_ofNat_len (n := b2.length) (by omega),
        by omega, by omega, by omega,
        fun r _ _ _ hr01 _ hok =>
          ⟨#[], ArenaReadsOuts.empty, hr01, fun h1 => ?_⟩⟩
    obtain ⟨ps, hps, hv⟩ := hok h1
    rw [hb0] at hps
    exact ⟨by omega, ps, hps, hv⟩
  · simp at hscrLen1

/-- Arch-free verified `NativeProc` for `cc_solve_bytes` with scratch size `workLen` bytes. -/
@[expose] public def ccProc (workLen : Nat := 4096) : NativeProc where
  unit := ccUnit
  fn := "cc_solve_bytes"
  abi := ccAbi workLen
  dom := ccDom workLen
  post := ccPost
  spec := cc_callSpec workLen

/-- Sufficient arithmetic condition for `ccDom workLen #[a, b] = true`. -/
public theorem ccDom_of_len_le {workLen : Nat} {a b : List UInt8}
    (h : a.length + b.length + workLen ≤ maxNativeArenaBytes) :
    ccDom workLen #[a, b] = true := by
  simp only [ccDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, ccAbi, NativeAbi.ofArgs], ?_⟩
  simp only [ccAbi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Empty inputs are in `ccDom` for every valid scratch length `workLen ≤ maxNativeArenaBytes`. -/
public theorem ccDom_empty {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ccDom workLen #[ [], [] ] = true :=
  ccDom_of_len_le (by simpa using hw)

/-! ## 3. Verified `FastInterp` (`Verified6` + `SlotAlloc` + `Fuse` + `Pack64`) -/

/-- Base-0 `FastInterp` precondition (`prob`, `cert`, `work` each `< 2^60` bytes). -/
@[expose] public def CcFiPre (prob cert : List UInt8) (workLen : Nat) : Prop :=
  prob.length < 2 ^ 60 ∧ cert.length < 2 ^ 60 ∧ workLen < 2 ^ 60

/-- Base-0 `FastInterp` postcondition certifying `CcCheckValid` whenever `rc = 1`. -/
@[expose] public def CcFiPost (prob _cert : List UInt8) (_workLen : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 → ∃ ps : List (BitVec 32), bytesOf (t := i32) ps = prob ∧ CcCheckValid ps)

/-- `Spec6At` contract for `cc_solve_bytes` at base-0 `(0, len1, len1, len2, len1+len2, n)`. -/
public theorem cc_spec6At : Spec6At ccEnv cc_module cc_solve_bytes CcFiPre CcFiPost := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m ⟨h1, h2, h3⟩ _ hp1 hp2 hpo hm
  have hreg : (region po' n ⋆ (bytes p1' bs1 ⋆ bytes p2' bs2)) m := by
    framecalc using hm
  obtain ⟨wb, hwbl, hmWb⟩ := region_sep_elim hreg
  have hm3 : (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ bytes po' wb ⋆ emp) m := by
    change (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ Eq (wb.At po') ⋆ emp) m
    framecalc using hmWb
  exact ccModule_ok.ofModule.wp_mem cc_solve_bytes_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem cc_solve_bytes_mem),
      bs1, bs2, wb, emp, hm3,
      toNat_ofNat_len (by omega), toNat_ofNat_len (by omega),
      (toNat_ofNat_len (by omega)).trans hwbl.symm,
      h1, h2, hwbl ▸ h3,
      fun r _ _ _ hr01 _ hok => ⟨hr01, hok⟩⟩

/-- Unoptimized runtime-compiled `Verified6` bundle for `cc_module`. -/
@[expose] public def ccVerified6Raw {P : Prog}
    (hc : FastInterp.compile cc_module = .ok P) : Verified6 :=
  Verified6.ofSpec ccModule_ok cc_module_externs cc_solve_bytes_mem cc_spec6At hc

/-- Slot-allocated and superinstruction-fused `Verified6` bundle for `cc_module` (`<= std3`). -/
@[expose] public def ccVerified6 {P : Prog}
    (hc : FastInterp.compile cc_module = .ok P) : Verified6 :=
  (ccVerified6Raw hc).slotAlloc.fuse

/-- Word-level certificate extracted from `runFastInterpPackedRc (ccVerified6 hc) ... = 1`. -/
public theorem cc_fastinterp_rc_valid {P : Prog}
    (hc : FastInterp.compile cc_module = .ok P)
    (pp : PackedProg := (ccVerified6 hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : CcFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (ccVerified6 hc) pp probBA certBA workLen hPre hFit = 1) :
    ∃ ps : List (BitVec 32), bytesOf (t := i32) ps = probBA.data.toList ∧ CcCheckValid ps := by
  obtain ⟨_, _, _, _, _, hok⟩ :=
    runFastInterpPackedRc_post (ccVerified6 hc) pp probBA certBA workLen hPre hFit
  exact hok (congrArg UInt64.toBitVec h1)

/-! ## 4. Top-Level Multi-Sorted Congruence-Closure Soundness (`<= std3`) -/

private theorem word3_eq_probNDiseqsK (ps : List (BitVec 32)) (extra : Nat)
    (h6 : 6 ≤ ps.length) :
    (ps.getD 3 0#32).toNat = probNDiseqsK (stream32 ps + 2 ^ (32 * ps.length) * extra) := by
  have hw := w32_shiftRight_stream32 ps extra 3 (by omega)
  have hp3 : ps[3]'(by omega) = ps.getD 3 0#32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 3 < ps.length by omega),
      Option.getD_some]
  change (ps.getD 3 0#32).toNat =
    w32 (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * 3))
  rw [hw, hp3]

private theorem sound_eq_of_valid {Sorts : Nat → Type u} {ctx : Context Sorts}
    {prob : SizedBytes} {ps : List (BitVec 32)}
    (hps : bytesOf (t := i32) ps = prob.toList) (hv : CcCheckValid ps)
    (hnd : probNDiseqsK prob.n = 0) (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n := by
  have hstr := sizedBytes_eq_stream32_add prob ps hps
  let extra := prob.n / 2 ^ (8 * prob.len)
  change prob.n = stream32 ps + 2 ^ (32 * ps.length) * extra at hstr
  have hnd3 : (ps.getD 3 0#32).toNat = 0 := by
    rw [word3_eq_probNDiseqsK ps extra hv.1, ← hstr]
    exact hnd
  rw [hstr] at hhyps ⊢
  exact hv.sound_eq ctx extra hnd3 hhyps

private theorem sound_diseq_of_valid {Sorts : Nat → Type u} {ctx : Context Sorts}
    {prob : SizedBytes} {ps : List (BitVec 32)}
    (hps : bytesOf (t := i32) ps = prob.toList) (hv : CcCheckValid ps)
    (hnd : 0 < probNDiseqsK prob.n)
    (hhyps : hypsHoldK ctx prob.n) (hdiseqs : diseqsHoldK ctx prob.n) : False := by
  have hstr := sizedBytes_eq_stream32_add prob ps hps
  let extra := prob.n / 2 ^ (8 * prob.len)
  change prob.n = stream32 ps + 2 ^ (32 * ps.length) * extra at hstr
  have hnd3 : 0 < (ps.getD 3 0#32).toNat := by
    rw [word3_eq_probNDiseqsK ps extra hv.1, ← hstr]
    exact hnd
  rw [hstr] at hhyps hdiseqs
  exact hv.sound_diseq ctx extra hnd3 hhyps hdiseqs

/-- **Direct `NativeProc` Congruence-Closure Soundness (`<= std3`)**:
when `probNDiseqsK prob.n = 0` and `ccProc` returns `rc = 1` (with empty `cert`), the kernel-fast
goal denotations `denoteGoalLhsK ctx prob.n` and `denoteGoalRhsK ctx prob.n` are equal in any
universe `u`. -/
public theorem cc_eq_sound {Sorts : Nat → Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (ccProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context Sorts)
    (hnd : probNDiseqsK prob.n = 0)
    (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n := by
  obtain ⟨_, ps, hps, hv⟩ := h.2 rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hps
  exact sound_eq_of_valid hps hv hnd hhyps

/-- Typed equality projection of `cc_eq_sound`: extracts `lhs = rhs` at sort `s` directly from
`denoteGoalLhsK ctx prob.n = some ⟨s, lhs⟩` and `denoteGoalRhsK ctx prob.n = some ⟨s, rhs⟩`. -/
public theorem cc_eq_typed_sound {Sorts : Nat → Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (ccProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context Sorts)
    (hnd : probNDiseqsK prob.n = 0)
    (hhyps : hypsHoldK ctx prob.n)
    {s : Nat} {lhs rhs : Sorts s}
    (hl : denoteGoalLhsK ctx prob.n = some ⟨s, lhs⟩)
    (hr : denoteGoalRhsK ctx prob.n = some ⟨s, rhs⟩) :
    lhs = rhs := by
  have heq := cc_eq_sound h ctx hnd hhyps
  rw [hl, hr] at heq
  exact option_sigma_snd_eq heq

/-- Shared single-pass `evalNodesK` variant of `cc_eq_typed_sound`: evaluates `evalNodesK`
once for both goal projections and all input hypotheses. -/
public theorem cc_eq_typed_shared_sound {Sorts : Nat → Type u} {workLen : Nat}
    {prob cert : SizedBytes}
    (h : (ccProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context Sorts)
    (hnd : probNDiseqsK prob.n = 0)
    {s : Nat} {lhs rhs : Sorts s}
    (hconj :
      let vals := evalNodesK ctx prob.n
      vals.getK none (probGoalLhsK prob.n) = some ⟨s, lhs⟩ ∧
      vals.getK none (probGoalRhsK prob.n) = some ⟨s, rhs⟩ ∧
      hypsHoldAtK vals prob.n) :
    lhs = rhs := by
  obtain ⟨_, ps, hps, hv⟩ := h.2 rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hps
  have hstr := sizedBytes_eq_stream32_add prob ps hps
  let extra := prob.n / 2 ^ (8 * prob.len)
  change prob.n = stream32 ps + 2 ^ (32 * ps.length) * extra at hstr
  have hnd3 : (ps.getD 3 0#32).toNat = 0 := by
    rw [word3_eq_probNDiseqsK ps extra hv.1, ← hstr]
    exact hnd
  rw [hstr] at hconj
  exact hv.sound_eq_shared ctx extra hnd3 hconj

/-- **Direct `NativeProc` Disequality Refutation Soundness (`<= std3`)**:
when `0 < probNDiseqsK prob.n` and `ccProc` returns `rc = 1`, `hypsHoldK` and `diseqsHoldK`
derive `False`. -/
public theorem cc_diseq_sound {Sorts : Nat → Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (ccProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context Sorts)
    (hnd : 0 < probNDiseqsK prob.n)
    (hhyps : hypsHoldK ctx prob.n)
    (hdiseqs : diseqsHoldK ctx prob.n) : False := by
  obtain ⟨_, ps, hps, hv⟩ := h.2 rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hps
  exact sound_diseq_of_valid hps hv hnd hhyps hdiseqs

/-- **Pure-Lean `FastInterp` (`Pack64` + `SlotAlloc` + `Fuse`) Equality Soundness (`<= std3`)**:
running `runFastInterpPackedRc (ccVerified6 hc)` with `ByteArray.empty` certificate and getting
`1` proves `denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n` in every universe `u`. -/
public theorem cc_fastinterp_eq_sound {Sorts : Nat → Type u} {P : Prog}
    (hc : FastInterp.compile cc_module = .ok P)
    (pp : PackedProg := (ccVerified6 hc).pack64)
    (prob : SizedBytes) (workLen : Nat)
    (hPre : CcFiPre prob.toByteArray.data.toList ByteArray.empty.data.toList workLen)
    (hFit : prob.toByteArray.size + ByteArray.empty.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (ccVerified6 hc) pp prob.toByteArray ByteArray.empty workLen
      hPre hFit = 1)
    (ctx : Context Sorts)
    (hnd : probNDiseqsK prob.n = 0)
    (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n := by
  obtain ⟨ps, hps, hv⟩ :=
    cc_fastinterp_rc_valid hc pp prob.toByteArray ByteArray.empty workLen hPre hFit h1
  rw [SizedBytes.toByteArray_data_toList] at hps
  exact sound_eq_of_valid hps hv hnd hhyps

/-- Typed equality projection of `cc_fastinterp_eq_sound`. -/
public theorem cc_fastinterp_eq_typed_sound {Sorts : Nat → Type u} {P : Prog}
    (hc : FastInterp.compile cc_module = .ok P)
    (pp : PackedProg := (ccVerified6 hc).pack64)
    (prob : SizedBytes) (workLen : Nat)
    (hPre : CcFiPre prob.toByteArray.data.toList ByteArray.empty.data.toList workLen)
    (hFit : prob.toByteArray.size + ByteArray.empty.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (ccVerified6 hc) pp prob.toByteArray ByteArray.empty workLen
      hPre hFit = 1)
    (ctx : Context Sorts)
    (hnd : probNDiseqsK prob.n = 0)
    (hhyps : hypsHoldK ctx prob.n)
    {s : Nat} {lhs rhs : Sorts s}
    (hl : denoteGoalLhsK ctx prob.n = some ⟨s, lhs⟩)
    (hr : denoteGoalRhsK ctx prob.n = some ⟨s, rhs⟩) :
    lhs = rhs := by
  have heq := cc_fastinterp_eq_sound hc pp prob workLen hPre hFit h1 ctx hnd hhyps
  rw [hl, hr] at heq
  exact option_sigma_snd_eq heq

/-- **Pure-Lean `FastInterp` Disequality Refutation Soundness (`<= std3`)**:
with `0 < probNDiseqsK prob.n` and `hypsHoldK` / `diseqsHoldK`, `rc = 1` derives `False`. -/
public theorem cc_fastinterp_diseq_unsat_sound {Sorts : Nat → Type u} {P : Prog}
    (hc : FastInterp.compile cc_module = .ok P)
    (pp : PackedProg := (ccVerified6 hc).pack64)
    (prob : SizedBytes) (workLen : Nat)
    (hPre : CcFiPre prob.toByteArray.data.toList ByteArray.empty.data.toList workLen)
    (hFit : prob.toByteArray.size + ByteArray.empty.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (ccVerified6 hc) pp prob.toByteArray ByteArray.empty workLen
      hPre hFit = 1)
    (ctx : Context Sorts)
    (hnd : 0 < probNDiseqsK prob.n)
    (hhyps : hypsHoldK ctx prob.n)
    (hdiseqs : diseqsHoldK ctx prob.n) : False := by
  obtain ⟨ps, hps, hv⟩ :=
    cc_fastinterp_rc_valid hc pp prob.toByteArray ByteArray.empty workLen hPre hFit h1
  rw [SizedBytes.toByteArray_data_toList] at hps
  exact sound_diseq_of_valid hps hv hnd hhyps hdiseqs

/-! ## 5. Pure `CC01` Wire Encoders (`ByteArray`) -/

/-- Append one 32-bit little-endian word to `ba`. -/
@[expose] public def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  ba.push w.toUInt8
    |>.push (w >>> 8).toUInt8
    |>.push (w >>> 16).toUInt8
    |>.push (w >>> 24).toUInt8

/-- Flat `CC01` term-table entry (`tag ∈ {0, 1, 2}`). -/
public structure CcNode where
  tag : UInt32
  sym : UInt32
  a0  : UInt32 := 0
  a1  : UInt32 := 0
  deriving Repr, Inhabited, BEq

/-- Construct an atom node (`tag = 0`). -/
@[expose] public def CcNode.atom (sym : UInt32) : CcNode :=
  { tag := 0, sym := sym }

/-- Construct a unary function application node (`tag = 1`). -/
@[expose] public def CcNode.app1 (sym a0 : UInt32) : CcNode :=
  { tag := 1, sym := sym, a0 := a0 }

/-- Construct a binary function application node (`tag = 2`). -/
@[expose] public def CcNode.app2 (sym a0 a1 : UInt32) : CcNode :=
  { tag := 2, sym := sym, a0 := a0, a1 := a1 }

/-- Smallest power of two `≥ max 2 (2 * nNodes)`, plus `10 * nNodes` scratch words in bytes. -/
@[expose] public def ccMinWorkBytes (nNodes : Nat) : Nat :=
  let target := 2 * max 1 nNodes
  let rec powLoop : Nat → Nat → Nat
    | 0, c => c
    | fuel + 1, c => if c < target then powLoop fuel (2 * c) else c
  let cap := powLoop 64 2
  4 * (10 * max 1 nNodes + cap)

/-- Encode a complete `CC01` problem buffer (`ByteArray`) with `certBA = ByteArray.empty`. -/
@[expose] public def encodeCcProbBA (nodes : Array CcNode)
    (eqs : Array (UInt32 × UInt32)) (diseqs : Array (UInt32 × UInt32))
    (goalLhs goalRhs : UInt32) : ByteArray := Id.run do
  let nWords := 6 + 4 * nodes.size + 2 * eqs.size + 2 * diseqs.size
  let mut b := ByteArray.emptyWithCapacity (4 * nWords)
  b := pushU32LE b (UInt32.ofNat ccMagic)
  b := pushU32LE b (UInt32.ofNat nodes.size)
  b := pushU32LE b (UInt32.ofNat eqs.size)
  b := pushU32LE b (UInt32.ofNat diseqs.size)
  b := pushU32LE b goalLhs
  b := pushU32LE b goalRhs
  for nd in nodes do
    b := pushU32LE b nd.tag
    b := pushU32LE b nd.sym
    b := pushU32LE b nd.a0
    b := pushU32LE b nd.a1
  for (u, v) in eqs do
    b := pushU32LE b u
    b := pushU32LE b v
  for (u, v) in diseqs do
    b := pushU32LE b u
    b := pushU32LE b v
  return b

/-- Encode an equality-goal `CC01` problem buffer (`n_diseqs = 0`). -/
@[expose] public def encodeCcEqProbBA (nodes : Array CcNode)
    (eqs : Array (UInt32 × UInt32)) (goalLhs goalRhs : UInt32) : ByteArray :=
  encodeCcProbBA nodes eqs #[] goalLhs goalRhs

/-- Encode a disequality-refutation `CC01` problem buffer (`n_diseqs > 0`). -/
@[expose] public def encodeCcDiseqProbBA (nodes : Array CcNode)
    (eqs : Array (UInt32 × UInt32)) (diseqs : Array (UInt32 × UInt32)) : ByteArray :=
  encodeCcProbBA nodes eqs diseqs 0 0

end LeanQbe.T.Examples.GrindCheckers.CC
