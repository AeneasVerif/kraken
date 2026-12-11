/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagBridges
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.AcCrpLia
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.ProjectElab
import Init.Omega

/-!
# Unified `CheckCoreExt` Sundance `NativeProc` Bridge (`SundanceProcBridge`)

Packages the unified `292`-function `checkCoreExtUnit` entrypoint
`cpc_check_sundance_core_bytes` (`CPC_MODE_SUNDANCE`, `SubBridges.lean`) as an arch-free
verified `NativeProc` (`checkCoreExtSundanceProc`, `<= std3`) with the exact same 6-argument
zero-copyback ABI as `Sundance.Proofs.sundanceProc`:

1. `checkCoreExtSundanceAbi` / `checkCoreExtSundanceDom` / `checkCoreExtSundancePost`.
2. `checkCoreExtSundance_callSpec`: `QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"`.
3. `checkCoreExtSundanceProc (workLen)`: arch-free verified `NativeProc` (`<= std3`).
4. `checkCoreExtSundanceProc_consistent` & `checkCoreExtSundanceProc_exists_returns`.
5. `checkCoreExt_sundance_post_unsatDt_sound` & `checkCoreExt_sundance_unsatDt_sound` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

@[expose] public section

/-- Zero-copyback 6-arg C ABI for
`cpc_check_sundance_core_bytes(in0, in0Len, cert, certLen, work, workLen)`. -/
def checkCoreExtSundanceAbi (workLen : Nat := 65536) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Decidable length-only arena domain (`in0_len + cert_len + workLen ≤ maxNativeArenaBytes`). -/
def checkCoreExtSundanceDom (workLen : Nat := 65536) : NativeDom :=
  nativeArenaDom (checkCoreExtSundanceAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition for `cpc_check_sundance_core_bytes`: returns `0` or `1`, and `1`
certifies that `ins[0]` and `ins[1]` decode to `(p, rom, c)` with `Wire.DtDeclsWf p` and
`p.UnsatDt`. -/
def checkCoreExtSundancePost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 0 < ins.size) (_ : 1 < ins.size) (p : Prob) (rom : List UInt8) (c : Cert),
      splitIn0 ins[0] = some (p, rom) ∧ decodeCert ins[1] = some c ∧
      Wire.DtDeclsWf p ∧ p.UnsatDt)

end -- @[expose] public section

public section

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Arch-free `QbeCallSpec` contract for `cpc_check_sundance_core_bytes` on `checkCoreExtUnit`. -/
theorem checkCoreExtSundance_callSpec (workLen : Nat := 65536) :
    QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi workLen) (checkCoreExtSundanceDom workLen)
      checkCoreExtSundancePost := by
  refine ⟨Entry.cpc_check_sundance_core_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [checkCoreExtUnit, checkCoreExtMod, checkCoreExtFns, Entry.cpc_core_entry_fns,
      Entry.cpc_check_sundance_core_bytes, nativeSig, checkCoreExtSundanceAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : (checkCoreExtSundanceAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        (checkCoreExtSundanceAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [checkCoreExtSundanceAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, checkCoreExtSundanceAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    simpa [checkCoreExtSundanceAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [checkCoreExtSundanceAbi, NativeAbi.ofArgs])
      simp [checkCoreExtSundanceAbi, NativeAbi.ofArgs] at this
      rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    have hmBytes : (bytes p2 b2 ⋆ (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest)) m := by
      dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
      simp only [bytes]; framecalc
    have hmReg0 : (region p2 workLen ⋆ (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest)) m :=
      sep_mono (fun _ h => hb2 ▸ bytes_to_region h) hmBytes
    have hwLenEq : (BitVec.ofNat 64 b2.length).toNat = workLen := by
      rw [hb2, toNat_ofNat_len (by omega)]
    have hmReg : (bytes p0 b0 ⋆ bytes p1 b1 ⋆
        region p2 (BitVec.ofNat 64 b2.length).toNat ⋆ arenaMem inRest) m := by
      rw [hwLenEq]; exact sep_cast hmReg0 (by ac_rfl)
    simp only [nativeArgs, checkCoreExtSundanceAbi, NativeAbi.ofArgs, evalNativeArg,
      List.toList_toArray, List.getD_cons_zero, List.getD_cons_succ]
    refine wp_mono
      (fun ⟨r, ()⟩ m' ⟨hr01, _, hok⟩ =>
        ⟨#[], ArenaReadsOuts.empty, hr01, fun h1 => by
          obtain ⟨p, rom, c, hsp, hdc, hdtWf, hunsat⟩ := hok h1
          rw [hb0] at hsp; rw [hb1] at hdc
          exact ⟨by omega, by omega, p, rom, c, hsp, hdc, hdtWf, hunsat⟩⟩)
      (fun _ _ _ _ h => h) _ _
      (cpc_check_sundance_core_bytes_unsatDt
        (in0Ptr := p0) (in0Len := BitVec.ofNat 64 b0.length)
        (certPtr := p1) (certLen := BitVec.ofNat 64 b1.length)
        (workPtr := p2) (workLen := BitVec.ofNat 64 b2.length)
        (toNat_ofNat_len (by omega)) (toNat_ofNat_len (by omega)) hmReg)
  · simp at hscrLen1

end -- public section

@[expose] public section

/-- Arch-free verified `NativeProc` for `cpc_check_sundance_core_bytes` on the unified
`292`-function `checkCoreExtUnit` (`<= std3`). -/
noncomputable def checkCoreExtSundanceProc (workLen : Nat := 65536) : NativeProc where
  unit := checkCoreExtUnit
  fn := "cpc_check_sundance_core_bytes"
  abi := checkCoreExtSundanceAbi workLen
  dom := checkCoreExtSundanceDom workLen
  post := checkCoreExtSundancePost
  spec := checkCoreExtSundance_callSpec workLen

end -- @[expose] public section

public section

/-- Sufficient arithmetic condition for `checkCoreExtSundanceDom workLen #[a, b] = true`. -/
theorem checkCoreExtSundanceDom_of_len_le {workLen : Nat} {a b : List UInt8}
    (h : a.length + b.length + workLen ≤ maxNativeArenaBytes) :
    checkCoreExtSundanceDom workLen #[a, b] = true := by
  simp only [checkCoreExtSundanceDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed,
    checkCoreExtSundanceAbi, NativeAbi.ofArgs], ?_⟩
  simp only [checkCoreExtSundanceAbi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Empty inputs are in `checkCoreExtSundanceDom` for every `workLen ≤ maxNativeArenaBytes`. -/
theorem checkCoreExtSundanceDom_empty {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    checkCoreExtSundanceDom workLen #[ [], [] ] = true :=
  checkCoreExtSundanceDom_of_len_le (by simpa using hw)

private theorem list_all_split_at (k : Nat) {α : Type _} (p : α → Bool) (L : List α)
    (h1 : (L.take k).all p = true) (h2 : (L.drop k).all p = true) : L.all p = true := by
  rw [← List.take_append_drop k L, List.all_append, h1, h2]; rfl

private abbrev cceNoSa0 : List Fn := checkCoreExtMod.fns
private abbrev cceNoSa1 : List Fn := cceNoSa0.drop 80
private abbrev cceNoSa2 : List Fn := cceNoSa1.drop 80
private abbrev cceNoSa3 : List Fn := cceNoSa2.drop 80
private abbrev cceNoSa4 : List Fn := cceNoSa3.drop 80

open LeanQbe.T.Frontend.C0 in
private theorem checkCoreExtMod_noStackAlloc_0 :
    (cceNoSa0.take 80).all Fn.noStackAlloc = true := by c0_kernel_rfl

open LeanQbe.T.Frontend.C0 in
private theorem checkCoreExtMod_noStackAlloc_1 :
    (cceNoSa1.take 80).all Fn.noStackAlloc = true := by c0_kernel_rfl

open LeanQbe.T.Frontend.C0 in
private theorem checkCoreExtMod_noStackAlloc_2 :
    (cceNoSa2.take 80).all Fn.noStackAlloc = true := by c0_kernel_rfl

open LeanQbe.T.Frontend.C0 in
private theorem checkCoreExtMod_noStackAlloc_3 :
    (cceNoSa3.take 80).all Fn.noStackAlloc = true := by c0_kernel_rfl

open LeanQbe.T.Frontend.C0 in
private theorem checkCoreExtMod_noStackAlloc_4 :
    cceNoSa4.all Fn.noStackAlloc = true := by c0_kernel_rfl

private theorem checkCoreExtMod_noStackAlloc : checkCoreExtMod.noStackAlloc = true :=
  list_all_split_at 80 Fn.noStackAlloc cceNoSa0 checkCoreExtMod_noStackAlloc_0
    (list_all_split_at 80 Fn.noStackAlloc cceNoSa1 checkCoreExtMod_noStackAlloc_1
      (list_all_split_at 80 Fn.noStackAlloc cceNoSa2 checkCoreExtMod_noStackAlloc_2
        (list_all_split_at 80 Fn.noStackAlloc cceNoSa3 checkCoreExtMod_noStackAlloc_3
          checkCoreExtMod_noStackAlloc_4)))

/-- Consistency: `checkCoreExtSundance_callSpec` is non-vacuous at every valid `workLen`. -/
theorem checkCoreExtSundanceProc_consistent {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi workLen) (checkCoreExtSundanceDom workLen)
        (fun _ _ => False) := by
  haveI : ModuleNoStackAlloc (checkCoreExtSundanceProc workLen).unit.mod :=
    ⟨checkCoreExtMod_noStackAlloc⟩
  exact (nativeProc_consistent_closed (P := checkCoreExtSundanceProc workLen) (ins := #[ [], [] ])
    checkCoreExtMod_externs (checkCoreExtSundanceDom_empty hw)).1

/-- Totality: every valid `workLen` has a verified `checkCoreExtSundanceProc` run satisfying
`checkCoreExtSundancePost`. -/
theorem checkCoreExtSundanceProc_exists_returns {workLen : Nat}
    (hw : workLen ≤ maxNativeArenaBytes) :
    ∃ obs, (checkCoreExtSundanceProc workLen).Returns #[ [], [] ] obs ∧
      checkCoreExtSundancePost #[ [], [] ] obs := by
  haveI : ModuleNoStackAlloc (checkCoreExtSundanceProc workLen).unit.mod :=
    ⟨checkCoreExtMod_noStackAlloc⟩
  obtain ⟨obs, hret, hpost⟩ :=
    interpModule_exists_returns (P := checkCoreExtSundanceProc workLen) (ins := #[ [], [] ])
      checkCoreExtMod_externs (checkCoreExtSundanceDom_empty hw)
  exact ⟨obs, hret, hpost⟩

/-- Postcondition-level `Prob.UnsatDt` soundness (`<= std3`). -/
theorem checkCoreExt_sundance_post_unsatDt_sound {ins : Array (List UInt8)}
    {p : Prob} {rom : List UInt8}
    (hpost : checkCoreExtSundancePost ins ⟨1#64, #[]⟩) (h0 : 0 < ins.size)
    (hsp : splitIn0 ins[0] = some (p, rom)) :
    Wire.DtDeclsWf p ∧ p.UnsatDt := by
  obtain ⟨_, _, p', rom', _, hsp', _, hdtWf, hunsat⟩ := hpost.2 rfl
  rw [hsp, Option.some.injEq, Prod.mk.injEq] at hsp'
  rcases hsp' with ⟨rfl, rfl⟩
  exact ⟨hdtWf, hunsat⟩

/-- End-to-end `NativeProc.Returns` `Prob.UnsatDt` soundness for the unified `292`-function
`checkCoreExtSundanceProc` (`<= std3`). -/
theorem checkCoreExt_sundance_unsatDt_sound {workLen : Nat} {ins : Array (List UInt8)}
    {p : Prob} {rom : List UInt8} {obs : NativeObs}
    (hret : (checkCoreExtSundanceProc workLen).Returns ins obs) (hrc : obs.rc = 1#64)
    (h0 : 0 < ins.size) (hsp : splitIn0 ins[0] = some (p, rom)) :
    Wire.DtDeclsWf p ∧ p.UnsatDt := by
  have hp := NativeProc.post_of_returns hret
  exact checkCoreExt_sundance_post_unsatDt_sound ⟨Or.inr rfl, fun _ => hp.2 hrc⟩ h0 hsp

#assert_std3 checkCoreExtSundance_callSpec
#assert_std3 checkCoreExtSundanceProc
#assert_std3 checkCoreExtSundanceProc_consistent
#assert_std3 checkCoreExtSundanceProc_exists_returns
#assert_std3 checkCoreExt_sundance_post_unsatDt_sound
#assert_std3 checkCoreExt_sundance_unsatDt_sound

end -- public section

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
