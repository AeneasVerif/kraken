/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Proofs3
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
# `GrindCheckers.AC.Proc`: `NativeProc`, `FastInterp` `Verified6`, & `Init.Grind.AC` Bridges

Packages the verified 15-function C0 solver/checker `ac_module` (`<= std3`, `0` arch imports) as:
1. **`acUnit` & `acInterpReal`**: verified `QbeUnit` and `InterpRealization`.
2. **`acProc (workLen)`**: arch-free `NativeProc` (`outs = #[]`, zero output copy) for W^X native
   JIT (`Realization byteSem acUnit`), verified interpreter, or kernel execution.
3. **`acVerified6`**: verified fuel-free base-0 `FastInterp` bundle with bytecode slot allocation
   (`Verified6.slotAlloc`), superinstruction fusion (`Verified6.fuse`), and 64-bit word packing
   (`Verified6.pack64` / `runFastInterpPackedRc`).
4. **Top-level soundness theorems** bridging directly to `Init.Grind.AC`:
   - Mode 0 (`ac_norm_eq_sound`, `ac_norm_a_sound`, `ac_norm_ac_sound`, `ac_norm_acd_sound`,
     `ac_norm_aci_sound`, `ac_norm_acdi_sound`, `ac_fastinterp_norm_eq_sound`): direct `O(n log n)`
     normalization solver requiring ZERO certificate (`cert` empty, `hypsHoldK` eliminated).
   - Mode 1 (`ac_chain_sound`, `ac_chain_unsat_sound`, `ac_fastinterp_chain_sound`): multi-step
     rewrite/superposition chain checker where `cert` is NEVER denoted by the Lean kernel.
5. **Pure `AC01` wire encoders** (`encodeAcNormProbBA`, `encodeAcChainProbBA`,
   `encodeAcChainCertBA`) for tactics and benchmarks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

universe u

open Std.ExtHashMap Lean.Grind.AC
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open scoped LeanQbe.T.FC

/-! ## 1. Verified `QbeUnit` & `InterpRealization` -/

/-- The verified QBE unit of the `AC` direct solver & rewrite-chain checker. -/
@[expose] public def acUnit : QbeUnit :=
  ⟨ac_module, acEnv, acModule_ok⟩

/-- Certified interpreter realization of `acUnit`. -/
@[expose, interp_realization] public def acInterpReal : InterpRealization acUnit :=
  InterpRealization.ofUnit acUnit rfl

public theorem ac_module_externs : ac_module.externs = [] := rfl

public theorem ac_check_bytes_mem : ac_check_bytes ∈ ac_module.fns := by
  simp [ac_module, ac_fns]

/-! ## 2. Arch-Free `NativeProc` (`outs = #[]`, Zero Output Copy) -/

/-- Byte-buffer C ABI for `ac_check_bytes(prob, prob_len, cert, cert_len, work, work_len)`
with one zero-initialized scratch buffer of `workLen` bytes and zero output reads (`outs = #[]`). -/
@[expose] public def acAbi (workLen : Nat := 4096) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Decidable length-only arena domain (`prob_len + cert_len + workLen ≤ 2^40`). -/
@[expose] public def acDom (workLen : Nat := 4096) : NativeDom :=
  nativeArenaDom (acAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition: returns `0` or `1`, and `1` certifies `AcCheckValid` on `ins[0]`. -/
@[expose] public def acPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 0 < ins.size) (ps : List (BitVec 32)),
      bytesOf (t := i32) ps = ins[0] ∧ AcCheckValid ps)

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Arch-free `QbeCallSpec` contract for `ac_check_bytes` at any scratch size `workLen`. -/
public theorem ac_callSpec (workLen : Nat := 4096) :
    QbeCallSpec acUnit "ac_check_bytes" (acAbi workLen) (acDom workLen) acPost := by
  refine ⟨ac_check_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [acUnit, ac_module, ac_fns, ac_check_bytes, nativeSig, acAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : (acAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (acAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [acAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, acAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [acAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [acAbi, NativeAbi.ofArgs])
      simp [acAbi, NativeAbi.ofArgs] at this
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
    refine ac_check_bytes_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _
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

/-- Arch-free verified `NativeProc` for `ac_check_bytes` with scratch size `workLen` bytes. -/
@[expose] public def acProc (workLen : Nat := 4096) : NativeProc where
  unit := acUnit
  fn := "ac_check_bytes"
  abi := acAbi workLen
  dom := acDom workLen
  post := acPost
  spec := ac_callSpec workLen

/-- Sufficient arithmetic condition for `acDom workLen #[a, b] = true`. -/
public theorem acDom_of_len_le {workLen : Nat} {a b : List UInt8}
    (h : a.length + b.length + workLen ≤ maxNativeArenaBytes) :
    acDom workLen #[a, b] = true := by
  simp only [acDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, acAbi, NativeAbi.ofArgs], ?_⟩
  simp only [acAbi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Empty inputs are in `acDom` for every valid scratch length `workLen ≤ maxNativeArenaBytes`. -/
public theorem acDom_empty {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    acDom workLen #[ [], [] ] = true :=
  acDom_of_len_le (by simpa using hw)

/-! ## 3. Verified `FastInterp` (`Verified6` + `SlotAlloc` + `Fuse` + `Pack64`) -/

/-- Base-0 `FastInterp` precondition (`prob`, `cert`, `work` each `< 2^60` bytes). -/
@[expose] public def AcFiPre (prob cert : List UInt8) (workLen : Nat) : Prop :=
  prob.length < 2 ^ 60 ∧ cert.length < 2 ^ 60 ∧ workLen < 2 ^ 60

/-- Base-0 `FastInterp` postcondition certifying `AcCheckValid` whenever `rc = 1`. -/
@[expose] public def AcFiPost (prob _cert : List UInt8) (_workLen : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 → ∃ ps : List (BitVec 32), bytesOf (t := i32) ps = prob ∧ AcCheckValid ps)

/-- `Spec6At` contract for `ac_check_bytes` at base-0 `(0, len1, len1, len2, len1+len2, n)`. -/
public theorem ac_spec6At : Spec6At acEnv ac_module ac_check_bytes AcFiPre AcFiPost := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m ⟨h1, h2, h3⟩ _ hp1 hp2 hpo hm
  have hreg : (region po' n ⋆ (bytes p1' bs1 ⋆ bytes p2' bs2)) m := by
    framecalc using hm
  obtain ⟨wb, hwbl, hmWb⟩ := region_sep_elim hreg
  have hm3 : (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ bytes po' wb ⋆ emp) m := by
    change (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ Eq (wb.At po') ⋆ emp) m
    framecalc using hmWb
  exact acModule_ok.ofModule.wp_mem ac_check_bytes_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem ac_check_bytes_mem),
      bs1, bs2, wb, emp, hm3,
      toNat_ofNat_len (by omega), toNat_ofNat_len (by omega),
      (toNat_ofNat_len (by omega)).trans hwbl.symm,
      h1, h2, hwbl ▸ h3,
      fun r _ _ _ hr01 _ hok => ⟨hr01, hok⟩⟩

/-- Unoptimized runtime-compiled `Verified6` bundle for `ac_module`. -/
@[expose] public def acVerified6Raw {P : Prog}
    (hc : FastInterp.compile ac_module = .ok P) : Verified6 :=
  Verified6.ofSpec acModule_ok ac_module_externs ac_check_bytes_mem ac_spec6At hc

/-- Slot-allocated and superinstruction-fused `Verified6` bundle for `ac_module` (`<= std3`). -/
@[expose] public def acVerified6 {P : Prog}
    (hc : FastInterp.compile ac_module = .ok P) : Verified6 :=
  (acVerified6Raw hc).slotAlloc.fuse

/-- Word-level certificate extracted from `runFastInterpPackedRc (acVerified6 hc) ... = 1`. -/
public theorem ac_fastinterp_rc_valid {P : Prog}
    (hc : FastInterp.compile ac_module = .ok P)
    (pp : PackedProg := (acVerified6 hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : AcFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (acVerified6 hc) pp probBA certBA workLen hPre hFit = 1) :
    ∃ ps : List (BitVec 32), bytesOf (t := i32) ps = probBA.data.toList ∧ AcCheckValid ps := by
  obtain ⟨_, _, _, _, _, hok⟩ :=
    runFastInterpPackedRc_post (acVerified6 hc) pp probBA certBA workLen hPre hFit
  exact hok (congrArg UInt64.toBitVec h1)

/-! ## 4. Top-Level Soundness Bridging Directly to `Init.Grind.AC` -/

private theorem sound_of_valid {α : Type u} {ctx : Context α} {prob : SizedBytes}
    {ps : List (BitVec 32)} (hps : bytesOf (t := i32) ps = prob.toList) (hv : AcCheckValid ps)
    (halg : AcAlgOk ctx (probFlagsK prob.n)) (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n := by
  have hstr := sizedBytes_eq_stream32_add prob ps hps
  let extra := prob.n / 2 ^ (8 * prob.len)
  change prob.n = stream32 ps + 2 ^ (32 * ps.length) * extra at hstr
  rw [hstr] at halg hhyps ⊢
  exact hv.sound extra halg hhyps

/-- **Unified `NativeProc` soundness (`<= std3`)**: if `acProc` returned `rc = 1` on `(prob, cert)`,
then under the algebraic instances specified by `probFlagsK prob.n` and the input hypotheses
`hypsHoldK ctx prob.n`, the kernel-fast LHS and RHS denotations are equal. -/
public theorem ac_check_sound {α : Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context α)
    (halg : AcAlgOk ctx (probFlagsK prob.n))
    (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n := by
  obtain ⟨_, ps, hps, hv⟩ := h.2 rfl
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hps
  exact sound_of_valid hps hv halg hhyps

/-- **Mode 0 Direct Verified Solver Soundness (`ac_norm_eq_sound`, `<= std3`)**:
when `probNHypsK prob.n = 0` (no input hypotheses, empty `cert`), `rc = 1` directly proves
`denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n` with ZERO certificate and ZERO hypothesis
obligations. -/
public theorem ac_norm_eq_sound {α : Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context α)
    (halg : AcAlgOk ctx (probFlagsK prob.n))
    (hzero : probNHypsK prob.n = 0) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_check_sound h ctx halg (by unfold hypsHoldK; rw [hzero]; trivial)

/-- Mode 0 specialization for `Std.Associative` (`flags = 0`). -/
public theorem ac_norm_a_sound {α : Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context α) [instA : Std.Associative ctx.op]
    (hflags : probFlagsK prob.n = 0) (hzero : probNHypsK prob.n = 0) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_norm_eq_sound h ctx
    (by rw [hflags]; exact ⟨instA, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
    hzero

/-- Mode 0 specialization for `Std.Associative` + `Std.Commutative` (`flags = 1`). -/
public theorem ac_norm_ac_sound {α : Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context α) [instA : Std.Associative ctx.op] [instC : Std.Commutative ctx.op]
    (hflags : probFlagsK prob.n = 1) (hzero : probNHypsK prob.n = 0) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_norm_eq_sound h ctx
    (by rw [hflags]; exact ⟨instA, fun _ => instC,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
    hzero

/-- Mode 0 specialization for `Assoc` + `Comm` + `IdempotentOp` (`flags = 3`). -/
public theorem ac_norm_acd_sound {α : Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context α) [instA : Std.Associative ctx.op] [instC : Std.Commutative ctx.op]
    [instD : Std.IdempotentOp ctx.op]
    (hflags : probFlagsK prob.n = 3) (hzero : probNHypsK prob.n = 0) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_norm_eq_sound h ctx
    (by rw [hflags]; exact ⟨instA, fun _ => instC, fun _ => instD,
      fun h => absurd h (by decide)⟩)
    hzero

/-- Mode 0 specialization for `Assoc` + `Comm` + `LawfulIdentity` (`flags = 5`). -/
public theorem ac_norm_aci_sound {α : Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context α) [instA : Std.Associative ctx.op] [instC : Std.Commutative ctx.op]
    [instI : Std.LawfulIdentity ctx.op (Var.denote ctx 0)]
    (hflags : probFlagsK prob.n = 5) (hzero : probNHypsK prob.n = 0) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_norm_eq_sound h ctx
    (by rw [hflags]; exact ⟨instA, fun _ => instC,
      fun h => absurd h (by decide), fun _ => instI⟩)
    hzero

/-- Mode 0 specialization for `Assoc` + `Comm` + `IdempotentOp` + `LawfulIdentity` (`flags = 7`). -/
public theorem ac_norm_acdi_sound {α : Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context α) [instA : Std.Associative ctx.op] [instC : Std.Commutative ctx.op]
    [instD : Std.IdempotentOp ctx.op] [instI : Std.LawfulIdentity ctx.op (Var.denote ctx 0)]
    (hflags : probFlagsK prob.n = 7) (hzero : probNHypsK prob.n = 0) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_norm_eq_sound h ctx
    (by rw [hflags]; exact ⟨instA, fun _ => instC, fun _ => instD, fun _ => instI⟩)
    hzero

/-- **Mode 1 Opaque Certificate Soundness (`ac_chain_sound`, `<= std3`)**:
`cert` is verified by `acProc` and NEVER denoted by the Lean kernel! -/
public theorem ac_chain_sound {α : Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context α)
    (halg : AcAlgOk ctx (probFlagsK prob.n))
    (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_check_sound h ctx halg hhyps

/-- **Mode 1 Disequality Refutation (`ac_chain_unsat_sound`, `<= std3`)**:
given `denoteGoalLhsK ctx prob.n ≠ denoteGoalRhsK ctx prob.n` and `hypsHoldK ctx prob.n`,
`rc = 1` derives `False` (matching `grind`'s AC disequality refutation). -/
public theorem ac_chain_unsat_sound {α : Type u} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Context α)
    (halg : AcAlgOk ctx (probFlagsK prob.n))
    (hhyps : hypsHoldK ctx prob.n)
    (hne : denoteGoalLhsK ctx prob.n ≠ denoteGoalRhsK ctx prob.n) : False :=
  hne (ac_chain_sound h ctx halg hhyps)

/-- **Pure-Lean `FastInterp` (`Pack64` + `SlotAlloc` + `Fuse`) Soundness (`<= std3`, 0 axioms)**:
running `runFastInterpPackedRc (acVerified6 hc)` on `prob.toByteArray` and returning `1` proves
`denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n` in every universe `u`. -/
public theorem ac_fastinterp_sound {α : Type u} {P : Prog}
    (hc : FastInterp.compile ac_module = .ok P)
    (pp : PackedProg := (acVerified6 hc).pack64)
    (prob : SizedBytes) (certBA : ByteArray) (workLen : Nat)
    (hPre : AcFiPre prob.toByteArray.data.toList certBA.data.toList workLen)
    (hFit : prob.toByteArray.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (acVerified6 hc) pp prob.toByteArray certBA workLen hPre hFit = 1)
    (ctx : Context α)
    (halg : AcAlgOk ctx (probFlagsK prob.n))
    (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n := by
  obtain ⟨ps, hps, hv⟩ := ac_fastinterp_rc_valid hc pp prob.toByteArray certBA workLen hPre hFit h1
  rw [SizedBytes.toByteArray_data_toList] at hps
  exact sound_of_valid hps hv halg hhyps

/-- **Mode 0 `FastInterp` Direct Solver Soundness (`<= std3`, 0 axioms)**. -/
public theorem ac_fastinterp_norm_eq_sound {α : Type u} {P : Prog}
    (hc : FastInterp.compile ac_module = .ok P)
    (pp : PackedProg := (acVerified6 hc).pack64)
    (prob : SizedBytes) (workLen : Nat)
    (hPre : AcFiPre prob.toByteArray.data.toList ByteArray.empty.data.toList workLen)
    (hFit : prob.toByteArray.size + ByteArray.empty.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (acVerified6 hc) pp prob.toByteArray ByteArray.empty workLen
      hPre hFit = 1)
    (ctx : Context α)
    (halg : AcAlgOk ctx (probFlagsK prob.n))
    (hzero : probNHypsK prob.n = 0) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_fastinterp_sound hc pp prob ByteArray.empty workLen hPre hFit h1 ctx halg
    (by unfold hypsHoldK; rw [hzero]; trivial)

/-- **Mode 1 `FastInterp` Chain Soundness (`<= std3`, 0 axioms)**. -/
public theorem ac_fastinterp_chain_sound {α : Type u} {P : Prog}
    (hc : FastInterp.compile ac_module = .ok P)
    (pp : PackedProg := (acVerified6 hc).pack64)
    (prob : SizedBytes) (certBA : ByteArray) (workLen : Nat)
    (hPre : AcFiPre prob.toByteArray.data.toList certBA.data.toList workLen)
    (hFit : prob.toByteArray.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (acVerified6 hc) pp prob.toByteArray certBA workLen hPre hFit = 1)
    (ctx : Context α)
    (halg : AcAlgOk ctx (probFlagsK prob.n))
    (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_fastinterp_sound hc pp prob certBA workLen hPre hFit h1 ctx halg hhyps

/-! ## 5. Pure `AC01` Wire Encoders (`ByteArray` & `SizedBytes`) -/

/-- Append one 32-bit little-endian word to `ba`. -/
@[expose] public def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  ba.push w.toUInt8
    |>.push (w >>> 8).toUInt8
    |>.push (w >>> 16).toUInt8
    |>.push (w >>> 24).toUInt8

@[expose] public def pushAcExprRpnAux (ba : ByteArray) : Lean.Grind.AC.Expr → ByteArray
  | .var x => pushU32LE ba (UInt32.ofNat (x % 2 ^ 31))
  | .op l r => pushU32LE (pushAcExprRpnAux (pushAcExprRpnAux ba l) r) 0x80000000

@[expose] public def acExprRpnLen : Lean.Grind.AC.Expr → Nat
  | .var _ => 1
  | .op l r => acExprRpnLen l + acExprRpnLen r + 1

/-- Append length-prefixed RPN encoding `[n_toks : u32, toks...]` of `e : AC.Expr` to `ba`. -/
@[expose] public def pushAcExprBlock (ba : ByteArray) (e : Lean.Grind.AC.Expr) : ByteArray :=
  pushAcExprRpnAux (pushU32LE ba (UInt32.ofNat (acExprRpnLen e))) e

/-- Encode a Mode 0 (`AC_NORM_EQ`) `probBA` buffer (`certBA = ByteArray.empty`). -/
@[expose] public def encodeAcNormProbBA (flags : UInt32)
    (lhs rhs : Lean.Grind.AC.Expr) : ByteArray :=
  let b0 := ByteArray.emptyWithCapacity (28 + 4 * (acExprRpnLen lhs + acExprRpnLen rhs))
  let b1 := pushU32LE b0 0x31304341
  let b2 := pushU32LE b1 0
  let b3 := pushU32LE b2 flags
  let b4 := pushU32LE b3 0
  let b5 := pushAcExprBlock b4 lhs
  pushAcExprBlock b5 rhs

/-- Encode a Mode 1 (`AC_CHAIN_CERT`) `probBA` buffer with `hyps` input equations. -/
@[expose] public def encodeAcChainProbBA (flags : UInt32)
    (lhs rhs : Lean.Grind.AC.Expr)
    (hyps : Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr)) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  b := pushU32LE b 0x31304341
  b := pushU32LE b 1
  b := pushU32LE b flags
  b := pushU32LE b (UInt32.ofNat hyps.size)
  b := pushAcExprBlock b lhs
  b := pushAcExprBlock b rhs
  for (hl, hr) in hyps do
    b := pushAcExprBlock b hl
    b := pushAcExprBlock b hr
  return b

/-- One framed rewrite step in a Mode 1 certificate. -/
public structure AcStepCert where
  hypIdx : UInt32
  dir    : UInt32
  pre    : Array UInt32
  suf    : Array UInt32
  deriving Repr, Inhabited

/-- Encode a Mode 1 (`AC_CHAIN_CERT`) `certBA` buffer from an array of `AcStepCert` steps. -/
@[expose] public def encodeAcChainCertBA (steps : Array AcStepCert) : ByteArray := Id.run do
  let mut b := pushU32LE ByteArray.empty (UInt32.ofNat steps.size)
  for st in steps do
    b := pushU32LE b st.hypIdx
    b := pushU32LE b st.dir
    b := pushU32LE b (UInt32.ofNat st.pre.size)
    b := pushU32LE b (UInt32.ofNat st.suf.size)
    for x in st.pre do
      b := pushU32LE b x
    for x in st.suf do
      b := pushU32LE b x
  return b

end LeanQbe.T.Examples.GrindCheckers.AC
