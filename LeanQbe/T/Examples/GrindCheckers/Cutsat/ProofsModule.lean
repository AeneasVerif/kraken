/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Program
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastAcc
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastLoad
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastFarkas
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastDvdComb
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastDiv
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastTight
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastBranch
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastCheck
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnPrim
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnLoad
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnFarkas
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnDiv
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnDvdComb
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnDvdTight
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnBranch
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnCheck
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.DetBridgeLemmas
public import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_one
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas

/-!
# Closed-Module Soundness, Portable Native Proc & FastInterp Wiring
(`GrindCheckers.Cutsat.ProofsModule`)

Assembles all `36` formally verified FrameCalc WP proofs (`10` `LcnfC0BigNum` primitives + `11` Mode
0
fast-path functions + `15` Mode 1 BigNum and top-level dispatch functions) into:
1. `liaModule_ok : ModuleOk liaEnv liaModule` (`<= std3`, `0` sorry, `0` externs, `0` exits).
2. `liaUnit : QbeUnit`, `liaInterpReal : InterpRealization liaUnit`, and arch-free
   `liaCheckProc (workBytes : Nat) : NativeProc` (`QbeCallSpec`) for `LeanQbe.Attest.runExec`
   and native x86-64 / AArch64 JIT execution.
3. Kernel-fast `SizedBytes` reflection soundness (`lia_unsat_sound`, `liaCheck_unsat_impK`,
   `liaCheck_unsat_holdK`): `probBA` is linearly denoted via `probHypsImpK` / `probHypsHoldK`
   while `certBA` remains completely opaque (`O(1)` `SizedBytes` sentinel) to the Lean kernel!
4. Base-0 `FastInterp` `Spec6At` + `Verified6.ofSpec` bundle (`liaCheck_verified6`,
   `liaCheck_runFastInterpRc_unsat`, `liaCheck_runFastInterpRc_impK`,
   `liaCheck_runFastInterpRc_eq_detOutcome`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp LeanQbe.T.Examples.FastInterp
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open scoped LeanQbe.T.FC

/-! ## 1. Closed `36`-Function Module Soundness (`liaModule_ok`) -/

/-- Every function of the closed `36`-function `liaModule` is well-formed and satisfies its
contract in `liaEnv`. -/
public theorem liaModule_ok : ModuleOk liaEnv liaModule := by
  refine Module.moduleOk_of_checkAcyclic liaModule_acyclic liaModule_wf (fun fn hfn => ?_)
  simp only [liaModule, liaFns, List.mem_append] at hfn
  rcases hfn with (hprim | hfast) | hbn
  · simp only [liaBnPrims, List.mem_cons, List.not_mem_nil, or_false] at hprim
    rcases hprim with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim_wp liaEnv
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy_wp liaEnv
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero_wp liaEnv
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed_wp liaEnv
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_wp liaEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_wp liaEnv (fun _ _ _ _ h => h)
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_one_wp liaEnv (fun _ _ _ _ h => h)
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub_wp liaEnv (fun _ _ _ _ h => h)
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul_wp liaEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod_wp liaEnv
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · simp only [liaFast_fns, List.mem_cons, List.not_mem_nil, or_false] at hfast
    rcases hfast with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lia_acc128_mul_add_wp liaEnv
    · exact lia_acc128_finish_wp liaEnv
    · exact lia_acc128_finish_mod_wp liaEnv
    · exact lia_load_prob_fast_wp liaEnv
    · exact lia_farkas_fast_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lia_ceildiv_fast_wp liaEnv
    · exact lia_dvdcomb_fast_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    · exact lia_dvdtight_fast_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    · exact lia_branch_fast_wp liaEnv
    · exact lia_unsat_fast_wp liaEnv
    · exact lia_check_fast_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · simp only [liaBn_fns, List.mem_cons, List.not_mem_nil, or_false] at hbn
    rcases hbn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact sbn_read_wp liaEnv (fun _ _ _ _ h => h)
    · exact sbn_from_i64_wp liaEnv
    · exact sbn_add_signed_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact sbn_mul_acc_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact sbn_finish_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact sbn_finish_mod_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lia_load_prob_bn_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    · exact lia_farkas_bn_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lia_ceildiv_bn_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lia_dvdcomb_bn_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lia_dvdtight_bn_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lia_branch_bn_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lia_unsat_bn_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lia_check_bn_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lia_check_bytes_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- The verified QBE unit of the `LIA1` Cutsat checker. -/
@[expose] public def liaUnit : QbeUnit := ⟨liaModule, liaEnv, liaModule_ok⟩

/-- Certified interpreter realization of `liaUnit`, for `runExec` without native code. -/
@[expose, interp_realization] public def liaInterpReal : InterpRealization liaUnit :=
  InterpRealization.ofUnit liaUnit rfl

/-! ## 2. Portable `NativeAbi` / `QbeCallSpec` / `NativeProc` -/

/-- `lia_check_bytes(prob_ptr, prob_len, cert_ptr, cert_len, work_ptr, work_len)` with one
zeroed scratch buffer of `workBytes` bytes and zero read-back outputs (`rc = 1` certifies UNSAT). -/
@[expose] public def liaAbi (workBytes : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    #[workBytes] #[]

/-- Default length-only arena domain for `lia_check_bytes`. -/
@[expose] public def liaDom (workBytes : Nat) : NativeDom :=
  nativeArenaDom (liaAbi workBytes) maxNativeArenaBytes

/-- Portable postcondition: if `lia_check_bytes` returns `1`, then `ins[0]` is the `bytes64`
encoding of a valid `LIA1` problem whose hypotheses are unsatisfiable under every `Int` context. -/
@[expose] public def liaPost : NativePost := fun ins obs =>
  obs.rc = 1#64 →
    ∃ (_ : 1 < ins.size) (ws : List (BitVec 64)) (nVars : Nat) (hyps : List LiaHyp),
      bytes64 ws = ins[0] ∧ parseProbW ws = some (nVars, hyps) ∧
      ∀ (ctx : Context), ¬ (∀ h ∈ hyps, h.holds ctx)

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Arch-free contract of `lia_check_bytes` for every scratch budget `workBytes`. -/
public theorem lia_callSpec (workBytes : Nat) :
    QbeCallSpec liaUnit "lia_check_bytes" (liaAbi workBytes) (liaDom workBytes) liaPost := by
  refine ⟨lia_check_bytes_body, ?_, ?_, fun _ h => h, ?_⟩
  · simp [liaUnit, liaModule, liaFns, liaBn_fns, lia_check_bytes, nativeSig, liaAbi,
      NativeAbi.ofArgs]
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, liaAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (liaAbi workBytes).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (liaAbi workBytes).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workBytes ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [liaAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, liaAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [liaAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workBytes := by
      have := hscrEq 0 (by simp [liaAbi, NativeAbi.ofArgs])
      simp [liaAbi, NativeAbi.ofArgs] at this
      rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    have hreg : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ region p2 workBytes ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm
      rw [Std.ExtHashMap.sep_emp] at hm
      have hsub : ∀ m', bytes p2 b2 m' → region p2 workBytes m' := fun _ hm' => ⟨b2, hb2, hm'.symm⟩
      have hm1 : (bytes p2 b2 ⋆ (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest)) m := by
        simp only [bytes]; framecalc
      exact sep_cast (sep_mono hsub hm1) (by ac_rfl)
    refine lia_check_bytes_wp liaEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _
      ⟨b0, b1, arenaMem inRest,
        toNat_ofNat_len (n := b0.length) (by omega),
        toNat_ofNat_len (n := b1.length) (by omega),
        by omega, by omega,
        by change (BitVec.ofNat 64 b2.length).toNat < 2 ^ 60
           rw [hb2, toNat_ofNat_len (by omega)]; omega,
        by change (bytes p0 b0 ⋆ bytes p1 b1 ⋆ region p2 (BitVec.ofNat 64 b2.length).toNat ⋆
             arenaMem inRest) m
           rw [hb2, toNat_ofNat_len (by omega)]; exact hreg,
        fun r m' _ _ h1 => ?_⟩
    refine ⟨#[], by simpa [liaAbi, NativeAbi.ofArgs] using ArenaReadsOuts.empty, fun hr1 => ?_⟩
    obtain ⟨ws, nVars, hyps, hbytes, hparse, hunsat⟩ := h1 hr1
    exact ⟨by omega, ws, nVars, hyps, hb0 ▸ hbytes, hparse, hunsat⟩
  · simp at hscrLen1

/-- The `LIA1` Cutsat checker packaged as a verified arch-free `NativeProc`. -/
@[expose] public def liaCheckProc (workBytes : Nat) : NativeProc where
  unit := liaUnit
  fn := "lia_check_bytes"
  abi := liaAbi workBytes
  dom := liaDom workBytes
  post := liaPost
  spec := lia_callSpec workBytes

/-! ## 3. Kernel-Fast `SizedBytes` Reflection Soundness (`lia_unsat_sound`) -/

private theorem ofBytes_eq_littleEndian (bs : List UInt8) :
    Int.ofBytes bs = (littleEndian bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [Int.ofBytes, List.foldr_cons, littleEndian] at ih ⊢
    rw [ih]
    omega

private theorem littleEndian_toBytes8 (v : BitVec 64) :
    littleEndian (Int.toBytes 8 v.toInt) = v.toNat := by
  have h1 : (littleEndian (Int.toBytes 8 v.toInt) : Int) = Int.ofBytes (Int.toBytes 8 v.toInt) :=
    (ofBytes_eq_littleEndian _).symm
  have h2 : Int.ofBytes (Int.toBytes 8 v.toInt) = v.toInt % (2 : Int) ^ (8 * 8) :=
    ofBytes_toBytes 8 v.toInt
  have h3 : v.toInt % (2 : Int) ^ (8 * 8) = (v.toNat : Int) := by
    have hlt := v.isLt
    rw [BitVec.toInt_eq_msb_cond]
    split
    · omega
    · omega
  exact Int.ofNat.inj (h1.trans (h2.trans h3))

/-- Exact little-endian identity bridging `bytes64 ws` to `limbsVal ws`. -/
public theorem littleEndian_bytes64 (ws : List (BitVec 64)) :
    littleEndian (bytes64 ws) = limbsVal ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [bytes64, List.flatMap_cons, littleEndian_append, Int.toBytes_length,
      littleEndian_toBytes8, limbsVal]
    change w.toNat + 2 ^ 64 * littleEndian (bytes64 rest) = w.toNat + 2 ^ 64 * limbsVal rest
    rw [ih]

private theorem sizedBytes_mod_limbsVal {P : SizedBytes} {ws : List (BitVec 64)}
    (h : bytes64 ws = P.toList) :
    P.n % 2 ^ (64 * ws.length) = limbsVal ws := by
  have hlen : P.len = 8 * ws.length := by
    have h1 := congrArg List.length h
    rw [bytes64_length, SizedBytes.toList_length] at h1
    exact h1.symm
  have hmod : P.toNat = P.n % 2 ^ (64 * ws.length) := by
    rw [SizedBytes.toNat, hlen, show 8 * (8 * ws.length) = 64 * ws.length by omega]
  rw [← hmod, ← SizedBytes.littleEndian_toList, ← h, littleEndian_bytes64]

/-- **Kernel-fast `SizedBytes` implication soundness.** If `lia_check_bytes` returns `1` on
problem literal `P` and opaque certificate literal `C`, then for every `Int` variable context
`ctx` and any `goal : Prop`, the linearly denoted implication `probHypsImpK ctx P.n goal` holds!
The certificate `C` is never inspected or denoted by the Lean kernel. -/
public theorem liaCheck_unsat_impK {workBytes : Nat} {P C : SizedBytes} {rc : BitVec 64}
    (h : (liaCheckProc workBytes).post (sizedInputs #[P, C]) ⟨rc, sizedOutputs #[]⟩)
    (hrc : rc = 1#64) (ctx : Context) (goal : Prop) :
    probHypsImpK ctx P.n goal := by
  obtain ⟨_, ws, nVars, hyps, hbytes, hparse, hunsat⟩ := h hrc
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hbytes
  rw [probHypsImpK_of_parseProbW_mod ctx ws nVars hyps goal P.n hparse
    (sizedBytes_mod_limbsVal hbytes)]
  intro hall
  exact False.elim (hunsat ctx hall)

/-- **Kernel-fast `SizedBytes` refutation soundness (`lia_unsat_sound`).** If `lia_check_bytes`
returns `1` on `(P, C)`, then `probHypsHoldK ctx P.n` is false in every `Int` context `ctx`. -/
public theorem lia_unsat_sound {workBytes : Nat} {P C : SizedBytes} {rc : BitVec 64}
    (h : (liaCheckProc workBytes).post (sizedInputs #[P, C]) ⟨rc, sizedOutputs #[]⟩)
    (hrc : rc = 1#64) (ctx : Context) :
    ¬ probHypsHoldK ctx P.n := by
  obtain ⟨_, ws, nVars, hyps, hbytes, hparse, hunsat⟩ := h hrc
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hbytes
  rw [probHypsHoldK_of_parseProbW_mod ctx ws nVars hyps P.n hparse
    (sizedBytes_mod_limbsVal hbytes)]
  exact hunsat ctx

/-! ## 4. Base-0 `FastInterp` (`Spec6At` / `Verified6`) Bundle -/

/-- Precondition for base-0 `FastInterp` execution of `lia_check_bytes`. -/
@[expose] public def LiaFiPre (pb cb : List UInt8) (n : Nat) : Prop :=
  pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ n < 2 ^ 60

/-- Canonical base-0 postcondition for `lia_check_bytes`. -/
@[expose] public def LiaFiBase0Post (pb cb : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  (r = 0#64 ∨ r = 1#64) ∧
  (r = 1#64 →
    ∃ ws nVars hyps, bytes64 ws = pb ∧ parseProbW ws = some (nVars, hyps) ∧
      ∀ (ctx : Context), ¬ (∀ h ∈ hyps, h.holds ctx)) ∧
  (bytes 0#64 pb ⋆ bytes (fiPtr2 pb.length) cb ⋆
    region (fiPtrOut pb.length cb.length) n) m'

/-- `Spec6At` contract for `liaModule` at base-0 `(0, len1, len1, len2, len1+len2, n)`. -/
public theorem liaCheck_spec6At :
    Spec6At liaEnv liaModule lia_check_bytes LiaFiPre LiaFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun pb cb n hpre hfit => ?_⟩
  rcases hpre with ⟨hpbLt, hcbLt, hnLt⟩
  have hm0 := fiInitMem_to_regions (bs1 := pb) (bs2 := cb) (n := n) (by omega)
  have hm : (bytes 0#64 pb ⋆ bytes (fiPtr2 pb.length) cb ⋆
      region (fiPtrOut pb.length cb.length) n ⋆ emp) ((fiInitBytes pb cb n).At 0#64) := by
    rw [Std.ExtHashMap.sep_emp]
    exact sep_cast hm0 (by ac_rfl)
  refine liaModule_ok.ofModule.wp_mem liaCheckBytes_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem liaCheckBytes_mem),
     ⟨pb, cb, emp,
      toNat_ofNat_len (by omega), toNat_ofNat_len (by omega),
      hpbLt, hcbLt,
      by rw [toNat_ofNat_len (by omega)]; exact hnLt,
      by rw [toNat_ofNat_len (by omega)]; exact hm,
      fun r m' hr01 hm' h1 => ?_⟩⟩
  rw [toNat_ofNat_len (by omega), Std.ExtHashMap.sep_emp] at hm'
  exact ⟨hr01, h1, hm'⟩

/-- Runtime-compiled `Verified6` bundle for `liaModule` (`FastInterp`). -/
@[expose] public def liaCheck_verified6 {P : Prog}
    (hc : FastInterp.compile liaModule = .ok P) : Verified6 :=
  Verified6.ofSpec liaModule_ok liaModule_externs liaCheckBytes_mem liaCheck_spec6At hc

/-- End-to-end `FastInterp` UNSAT soundness: if `runFastInterpRc` returns `1`, the encoded
`LIA1` problem in `prob` is unsatisfiable under every `Int` context. -/
public theorem liaCheck_runFastInterpRc_unsat {P : Prog}
    (hc : FastInterp.compile liaModule = .ok P)
    (prob cert : ByteArray) (n : Nat)
    (hPre : LiaFiPre prob.data.toList cert.data.toList n)
    (hFit : prob.size + cert.size + n < USize.size)
    (h1 : runFastInterpRc (liaCheck_verified6 hc) prob cert n hPre hFit = 1) :
    ∃ ws nVars hyps, bytes64 ws = prob.data.toList ∧ parseProbW ws = some (nVars, hyps) ∧
      ∀ (ctx : Context), ¬ (∀ h ∈ hyps, h.holds ctx) := by
  obtain ⟨_, _, _, _, _, hunsat, _⟩ :=
    runFastInterpRc_post (liaCheck_verified6 hc) prob cert n hPre hFit
  exact hunsat (congrArg UInt64.toBitVec h1)

/-- Kernel-fast `FastInterp` reflection corollary on `SizedBytes`: `prob` is linearly denoted
via `probHypsImpK` while `cert` stays completely opaque! -/
public theorem liaCheck_runFastInterpRc_impK {P : Prog}
    (hc : FastInterp.compile liaModule = .ok P)
    (probBA certBA : ByteArray) (n : Nat) (probSB : SizedBytes)
    (hProb : probBA.data.toList = probSB.toList)
    (hPre : LiaFiPre probBA.data.toList certBA.data.toList n)
    (hFit : probBA.size + certBA.size + n < USize.size)
    (h1 : runFastInterpRc (liaCheck_verified6 hc) probBA certBA n hPre hFit = 1)
    (ctx : Context) (goal : Prop) :
    probHypsImpK ctx probSB.n goal := by
  obtain ⟨ws, nVars, hyps, hbytes, hparse, hunsat⟩ :=
    liaCheck_runFastInterpRc_unsat hc probBA certBA n hPre hFit h1
  rw [hProb] at hbytes
  rw [probHypsImpK_of_parseProbW_mod ctx ws nVars hyps goal probSB.n hparse
    (sizedBytes_mod_limbsVal hbytes)]
  intro hall
  exact False.elim (hunsat ctx hall)

/-- Exact return-code agreement with `detOutcome` for `liaModule`. -/
public theorem liaCheck_runFastInterpRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile liaModule = .ok P)
    (prob cert : ByteArray) (n : Nat)
    (hPre : LiaFiPre prob.data.toList cert.data.toList n)
    (hFit : prob.size + cert.size + n < USize.size) :
    (runFastInterpRc (liaCheck_verified6 hc) prob cert n hPre hFit).toBitVec =
      (detOutcome liaModule lia_check_bytes
        (canonArgs prob.size cert.size n)
        ((prob.data.toList ++ cert.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec liaModule_ok liaModule_externs
    liaCheckBytes_mem liaCheck_spec6At hc prob cert n hPre hFit

end LeanQbe.T.Examples.GrindCheckers.Cutsat
