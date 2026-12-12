/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagBridges
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.AcCrpLia
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Unified `CheckCoreExt` Sundance `NativeProc` Bridge (`SundanceProcBridge`)

Packages the unified `401`-function `checkCoreExtUnit` entrypoint
`cpc_check_sundance_core_bytes` (`CPC_MODE_SUNDANCE`, `SubBridges.lean`) as an arch-free
verified `NativeProc` (`checkCoreExtSundanceProc`, `<= std3`) with the exact 6-argument
zero-copyback ABI:

1. `checkCoreExtSundanceAbi` / `checkCoreExtSundanceDom` / `checkCoreExtSundancePost`.
2. `checkCoreExtSundance_callSpec`: `QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"`.
3. `checkCoreExtSundanceProc (workLen)`: arch-free verified `NativeProc` (`<= std3`).
4. `checkCoreExtSundanceProc_consistent` & `checkCoreExtSundanceProc_exists_returns`.
5. `checkCoreExt_sundance_post_unsatDt_sound` & `checkCoreExt_sundance_unsatDt_sound` (`<= std3`).
6. Minimal concrete accept (`1#64`) & reject (`0#64`) `CPC1`/`CPCP` fixtures (`nvAcceptProbBytes`,
   `nvAcceptCertBytes`, `nvRejectProbBytes`, `nvRejectCertBytes`) and arch-agnostic `BenchAbi`
   arbitrary-host `Eventually` witnesses (`checkCoreExt_sundance_nv_accept_of_host`,
   `checkCoreExt_sundance_nv_reject_of_host`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit LeanQbe.T.NvKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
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
`401`-function `checkCoreExtUnit` (`<= std3`). -/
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

private theorem list_all_split {α : Type _} (p : α → Bool) (k : Nat) (L : List α)
    (h1 : (L.take k).all p = true) (h2 : (L.drop k).all p = true) : L.all p = true := by
  rw [← List.take_append_drop k L, List.all_append, h1, h2]; rfl

private theorem cce_noStackAlloc0 :
    (checkCoreExtMod.fns.take 80).all Fn.noStackAlloc = true := by t_kernel_rfl

private theorem cce_noStackAlloc1 :
    ((checkCoreExtMod.fns.drop 80).take 70).all Fn.noStackAlloc = true := by t_kernel_rfl

private theorem cce_noStackAlloc2 :
    ((checkCoreExtMod.fns.drop 150).take 60).all Fn.noStackAlloc = true := by t_kernel_rfl

private theorem cce_noStackAlloc3 :
    ((checkCoreExtMod.fns.drop 210).take 90).all Fn.noStackAlloc = true := by t_kernel_rfl

private theorem cce_noStackAlloc4 :
    (checkCoreExtMod.fns.drop 300).all Fn.noStackAlloc = true := by t_kernel_rfl

instance checkCoreExtMod_noStackAlloc : ModuleNoStackAlloc checkCoreExtMod :=
  ⟨list_all_split Fn.noStackAlloc 80 checkCoreExtMod.fns cce_noStackAlloc0
    (list_all_split Fn.noStackAlloc 70 (checkCoreExtMod.fns.drop 80) cce_noStackAlloc1 (by
      rw [List.drop_drop]
      exact list_all_split Fn.noStackAlloc 60 (checkCoreExtMod.fns.drop 150) cce_noStackAlloc2 (by
        rw [List.drop_drop]
        exact list_all_split Fn.noStackAlloc 90 (checkCoreExtMod.fns.drop 210) cce_noStackAlloc3
          (by rw [List.drop_drop]; exact cce_noStackAlloc4))))⟩

/-- Consistency: `checkCoreExtSundance_callSpec` is non-vacuous at every valid `workLen`. -/
theorem checkCoreExtSundanceProc_consistent {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi workLen) (checkCoreExtSundanceDom workLen)
        (fun _ _ => False) := by
  haveI : ModuleNoStackAlloc (checkCoreExtSundanceProc workLen).unit.mod :=
    checkCoreExtMod_noStackAlloc
  exact (nativeProc_consistent_closed (P := checkCoreExtSundanceProc workLen) (ins := #[ [], [] ])
    checkCoreExtMod_externs (checkCoreExtSundanceDom_empty hw)).1

/-- Totality: every valid `workLen` has a verified `checkCoreExtSundanceProc` run satisfying
`checkCoreExtSundancePost`. -/
theorem checkCoreExtSundanceProc_exists_returns {workLen : Nat}
    (hw : workLen ≤ maxNativeArenaBytes) :
    ∃ obs, (checkCoreExtSundanceProc workLen).Returns #[ [], [] ] obs ∧
      checkCoreExtSundancePost #[ [], [] ] obs := by
  haveI : ModuleNoStackAlloc (checkCoreExtSundanceProc workLen).unit.mod :=
    checkCoreExtMod_noStackAlloc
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

/-- End-to-end `NativeProc.Returns` `Prob.UnsatDt` soundness for the unified `401`-function
`checkCoreExtSundanceProc` (`<= std3`). -/
theorem checkCoreExt_sundance_unsatDt_sound {workLen : Nat} {ins : Array (List UInt8)}
    {p : Prob} {rom : List UInt8} {obs : NativeObs}
    (hret : (checkCoreExtSundanceProc workLen).Returns ins obs) (hrc : obs.rc = 1#64)
    (h0 : 0 < ins.size) (hsp : splitIn0 ins[0] = some (p, rom)) :
    Wire.DtDeclsWf p ∧ p.UnsatDt := by
  have hp := NativeProc.post_of_returns hret
  exact checkCoreExt_sundance_post_unsatDt_sound ⟨Or.inr rfl, fun _ => hp.2 hrc⟩ h0 hsp

end -- public section

/-! ## Concrete Accept (`1#64`) & Reject (`0#64`) Fixtures & `BenchAbi` Host Lifts -/

@[expose] public section

/-- Scratch workspace size (`256` B ≥ `144` B carved state/fact/mark) for concrete `byteSem`
`Returns` witnesses. -/
def nvWorkLen : Nat := 256

/-- Base data-memory address for the concrete `NV` slabs (`0x1000`). -/
def nvWorkPtr : BitVec 64 := 0x1000#64

/-- Scratch capacity register value (`256`). -/
def nvWorkCap : BitVec 64 := 256#64

/-- Minimal UNSAT `CPC1` `Prob`: `(assert false)` (`1` `Bool` sort, `1` `boolFalse` node). -/
def nvAcceptProb : Prob :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := 1, nSyms := 0, nNodes := 1, nPool := 0,
      nLit := 0, nAsserts := 1, nLemmas := 0, nDt := 0,
      probBytes := 0, romBytes := 0 }
  { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
    sorts := #[{ self := 0, kind := .bool, a := 0, b := 0 }],
    syms := #[],
    nodes := #[{ a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }],
    pool := #[], lits := #[], asserts := #[0], lemmas := #[], dt := #[] }

/-- Minimal 1-step accepting `CPCP` `Cert`: `StepOp.assume` deriving node `0` (`false`) from
assertion slot `0`. -/
def nvAcceptCert : Cert :=
  let step0 : StepRec :=
    { header := { opc := StepOp.assume.toUInt16, flags := stepFlagNone, concl := 0,
                  nPrem := 0, nArg := 1 },
      prems := #[], args := #[0] }
  { header := { magic := certMagic, version := formatVersion,
                nSortsX := 0, nSymsX := 0, nNodesX := 0, nPoolX := 0, nLitX := 0,
                nSteps := 1, stepWords := 5, maxDepth := 0, scratchBytes := 0, auxBytes := 0 },
    sortsX := #[], symsX := #[], nodesX := #[], poolX := #[], litsX := #[],
    steps := #[step0], aux := [] }

/-- Encoded `CPC1` `PROB` bytes for `nvAcceptProb` (`104` bytes). -/
def nvAcceptProbBytes : List UInt8 := nvAcceptProb.toBytes

/-- Encoded `CPCP` `CERT` bytes for `nvAcceptCert` (`88` bytes). -/
def nvAcceptCertBytes : List UInt8 := nvAcceptCert.toBytes

/-- Malformed 4-byte `PROB` payload (`[0, 0, 0, 0]`, invalid magic) rejected with `rc = 0#64`. -/
def nvRejectProbBytes : List UInt8 := [0, 0, 0, 0]

/-- Empty `CERT` payload for the concrete rejection witness. -/
def nvRejectCertBytes : List UInt8 := []

/-- Zero-filled `256`-byte scratch buffer for concrete `NV` witnesses. -/
def nvWorkBs : List UInt8 := List.replicate nvWorkLen (0 : UInt8)

/-- Address of `in0` inside the concrete slabs (`0x1000 + 256 = 0x1100`). -/
def nvProbPtr : BitVec 64 := 0x1100#64

/-- Address of `cert` inside the accept slab (`0x1100 + 104 = 0x1168`). -/
def nvAcceptCertPtr : BitVec 64 := 0x1168#64

/-- Address of `cert` inside the reject slab (`0x1100 + 4 = 0x1104`). -/
def nvRejectCertPtr : BitVec 64 := 0x1104#64

/-- Contiguous `448`-byte accept slab (`work ++ in0 ++ cert`). -/
def nvAcceptSlabBytes : List UInt8 := (nvWorkBs ++ nvAcceptProbBytes) ++ nvAcceptCertBytes

/-- Contiguous `260`-byte reject slab (`work ++ bad_in0`). -/
def nvRejectSlabBytes : List UInt8 := nvWorkBs ++ nvRejectProbBytes

/-- Concrete `Mem 64` image for the accept witness (`448` bytes at `0x1000`). -/
def nvAcceptMem : Mem 64 := nvAcceptSlabBytes.At nvWorkPtr

/-- Concrete `Mem 64` image for the reject witness (`260` bytes at `0x1000`). -/
def nvRejectMem : Mem 64 := nvRejectSlabBytes.At nvWorkPtr

end -- @[expose] public section

public section

theorem nvAcceptProbBytes_length : nvAcceptProbBytes.length = 104 := rfl

theorem nvAcceptCertBytes_length : nvAcceptCertBytes.length = 88 := rfl

theorem nvRejectProbBytes_length : nvRejectProbBytes.length = 4 := rfl

theorem nvWorkBs_length : nvWorkBs.length = 256 := List.length_replicate

theorem nvAcceptProbBytes_splitIn0 :
    splitIn0 nvAcceptProbBytes = some (nvAcceptProb, []) := by
  t_kernel_rfl

theorem nvAcceptDom :
    checkCoreExtSundanceDom nvWorkLen #[nvAcceptProbBytes, nvAcceptCertBytes] = true :=
  checkCoreExtSundanceDom_of_len_le (by
    rw [nvAcceptProbBytes_length, nvAcceptCertBytes_length]
    unfold nvWorkLen maxNativeArenaBytes
    decide)

theorem nvRejectDom :
    checkCoreExtSundanceDom nvWorkLen #[nvRejectProbBytes, nvRejectCertBytes] = true :=
  checkCoreExtSundanceDom_of_len_le (by
    rw [nvRejectProbBytes_length]
    unfold nvWorkLen nvRejectCertBytes maxNativeArenaBytes
    decide)

private def checkCoreExtNvTbl : List TFlatFn :=
  reifyFns (Entry.cpc_core_entry_fns ++ cpc_sub_ac_crp_lia_fns ++ [cpc_is_false_node] ++
    cpcValidateExtFns)

private def nvAcceptSlab : SlabMem :=
  { base := nvWorkPtr
  , depth := 9
  , len := 448
  , tree := BTree.setBytesAux 9
      (BTree.setBytesAux 9 (BTree.zero 9) 256 nvAcceptProbBytes) 360 nvAcceptCertBytes }

private def nvRejectSlab : SlabMem :=
  { base := nvWorkPtr
  , depth := 9
  , len := 260
  , tree := BTree.setBytesAux 9 (BTree.zero 9) 256 nvRejectProbBytes }

private theorem nvAcceptSlab_rel : nvAcceptSlab.Rel nvAcceptMem := by
  refine ⟨by decide, by decide, ?_, fun p => ?_⟩
  · dsimp only [nvAcceptSlab]
    exact BTree.setBytesAux_wf
      (BTree.setBytesAux_wf (BTree.zero_wf 9) 256 nvAcceptProbBytes)
      360 nvAcceptCertBytes
  have hl_w : nvWorkBs.length = 256 := nvWorkBs_length
  have hl_p : nvAcceptProbBytes.length = 104 := nvAcceptProbBytes_length
  have hl_c : nvAcceptCertBytes.length = 88 := nvAcceptCertBytes_length
  have hl_wp : (nvWorkBs ++ nvAcceptProbBytes).length = 360 := by
    rw [List.length_append, hl_w, hl_p]
  have hlen : nvAcceptSlabBytes.length = 448 := by
    rw [nvAcceptSlabBytes, List.length_append, hl_wp, hl_c]
  dsimp only [nvAcceptMem]
  rw [get?_At nvAcceptSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  dsimp only [nvAcceptSlab]
  suffices h : ∀ idx : Nat,
      nvAcceptSlabBytes[idx]? =
        if idx < 448 then
          some (BTree.get 9
            (BTree.setBytesAux 9
              (BTree.setBytesAux 9 (BTree.zero 9) 256 nvAcceptProbBytes)
              360 nvAcceptCertBytes) idx)
        else none from h _
  intro idx
  have hwf1 := BTree.setBytesAux_wf (BTree.zero_wf 9) 256 nvAcceptProbBytes
  by_cases hlt : idx < 448
  · simp only [hlt, ↓reduceIte]
    rw [nvAcceptSlabBytes]
    by_cases hwp : idx < 360
    · rw [List.getElem?_append_left (by omega)]
      rw [BTree.get_setBytesAux_out hwf1 (by rw [hl_c]; decide) (by omega) (Or.inl hwp)]
      by_cases hw : idx < 256
      · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
        simp only [nvWorkLen, hw, ↓reduceIte]
        rw [BTree.get_setBytesAux_out (BTree.zero_wf 9) (by rw [hl_p]; decide) (by omega)
          (Or.inl hw), BTree.get_zero]
      · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
        have hB := BTree.get_setBytesAux_in (BTree.zero_wf 9) (off := 256) (k := idx - 256)
          (bs := nvAcceptProbBytes) (by rw [hl_p]; decide) (by omega)
        rw [show 256 + (idx - 256) = idx by omega] at hB
        rw [hB]
    · rw [List.getElem?_append_right (by omega), hl_wp, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in hwf1 (off := 360) (k := idx - 360)
        (bs := nvAcceptCertBytes) (by rw [hl_c]; decide) (by omega)
      rw [show 360 + (idx - 360) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem nvRejectSlab_rel : nvRejectSlab.Rel nvRejectMem := by
  refine ⟨by decide, by decide,
    BTree.setBytesAux_wf (BTree.zero_wf 9) 256 nvRejectProbBytes, fun p => ?_⟩
  have hl_w : nvWorkBs.length = 256 := nvWorkBs_length
  have hl_p : nvRejectProbBytes.length = 4 := nvRejectProbBytes_length
  have hlen : nvRejectSlabBytes.length = 260 := by
    rw [nvRejectSlabBytes, List.length_append, hl_w, hl_p]
  dsimp only [nvRejectMem]
  rw [get?_At nvRejectSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  dsimp only [nvRejectSlab]
  suffices h : ∀ idx : Nat,
      nvRejectSlabBytes[idx]? =
        if idx < 260 then
          some (BTree.get 9 (BTree.setBytesAux 9 (BTree.zero 9) 256 nvRejectProbBytes) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 260
  · simp only [hlt, ↓reduceIte]
    rw [nvRejectSlabBytes]
    by_cases hw : idx < 256
    · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
      simp only [nvWorkLen, hw, ↓reduceIte]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 9) (by rw [hl_p]; decide) (by omega)
        (Or.inl hw), BTree.get_zero]
    · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 9) (off := 256) (k := idx - 256)
        (bs := nvRejectProbBytes) (by rw [hl_p]; decide) (by omega)
      rw [show 256 + (idx - 256) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private def runSlabAccept : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, 104#64, nvAcceptCertPtr, 88#64, nvWorkPtr, nvWorkCap, ())
  (runCall (bs := [i64]) checkCoreExtNvTbl 500 "cpc_check_sundance_core_bytes" args
    nvAcceptSlab).map (·.1.1)

private def runSlabReject : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, 4#64, nvRejectCertPtr, 0#64, nvWorkPtr, nvWorkCap, ())
  (runCall (bs := [i64]) checkCoreExtNvTbl 500 "cpc_check_sundance_core_bytes" args
    nvRejectSlab).map (·.1.1)

private theorem runSlabAccept_eq : runSlabAccept = some 1#64 := by
  t_kernel_rfl

private theorem runSlabReject_eq : runSlabReject = some 0#64 := by
  t_kernel_rfl

private theorem runCall_accept_exists :
    ∃ s', runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        checkCoreExtNvTbl 500 "cpc_check_sundance_core_bytes"
        (nvProbPtr, 104#64, nvAcceptCertPtr, 88#64, nvWorkPtr, nvWorkCap, ()) nvAcceptSlab =
      some ((1#64, ()), s') := by
  have h := runSlabAccept_eq
  dsimp only [runSlabAccept] at h
  cases hr : runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      checkCoreExtNvTbl 500 "cpc_check_sundance_core_bytes"
      (nvProbPtr, 104#64, nvAcceptCertPtr, 88#64, nvWorkPtr, nvWorkCap, ()) nvAcceptSlab with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨s', rfl⟩

private theorem runCall_reject_exists :
    ∃ s', runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        checkCoreExtNvTbl 500 "cpc_check_sundance_core_bytes"
        (nvProbPtr, 4#64, nvRejectCertPtr, 0#64, nvWorkPtr, nvWorkCap, ()) nvRejectSlab =
      some ((0#64, ()), s') := by
  have h := runSlabReject_eq
  dsimp only [runSlabReject] at h
  cases hr : runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      checkCoreExtNvTbl 500 "cpc_check_sundance_core_bytes"
      (nvProbPtr, 4#64, nvRejectCertPtr, 0#64, nvWorkPtr, nvWorkCap, ()) nvRejectSlab with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨s', rfl⟩

private theorem checkCoreExtNvTbl_in_mod :
    ∀ e ∈ checkCoreExtNvTbl, e.toFn ∈ checkCoreExtMod.fns :=
  reifyFns_in checkCoreExtModule_ok (fun f hf => by
    change f ∈ checkCoreExtFns
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((he | ha) | rfl) | hv <;> simp [checkCoreExtFns, *])

private theorem cpc_check_sundance_core_bytes_mem :
    Entry.cpc_check_sundance_core_bytes ∈ checkCoreExtMod.fns := by
  change Entry.cpc_check_sundance_core_bytes ∈ checkCoreExtFns
  simp [checkCoreExtFns, Entry.cpc_core_entry_fns]

private theorem checkCoreExt_sundance_nv_of_host_core (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl checkCoreExtMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (a0 a1 a2 a3 a4 a5 retVal : BitVec 64)
    (m0 : Mem 64) (slab0 : SlabMem) (hrel : slab0.Rel m0)
    (hrun : ∃ s', runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        checkCoreExtNvTbl 500 "cpc_check_sundance_core_bytes"
        (a0, a1, a2, a3, a4, a5, ()) slab0 =
      some ((retVal, ()), s'))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = a0) (h1 : A.argAt 1 s = a1)
    (h2 : A.argAt 2 s = a2) (h3 : A.argAt 3 s = a3)
    (h4 : A.argAt 4 s = a4) (h5 : A.argAt 5 s = a5)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆
      Eq m0 ⋆ A.entryFrame s ra (cert.bound "cpc_check_sundance_core_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st => A.T.mach.pc st = ra ∧ A.retGpr (A.T.mach.data st) = retVal)
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cpc_check_sundance_core_bytes")) := by
  have hlegAs : A.lt.legalSig [i64, i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64, i64] :=
    legalSig_six_i64 A.legalSig_i64
  have hnd : (checkCoreExtMod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp checkCoreExtModule_ok.nodup).1
  have hfn :=
    (cert.fnSpec_noExit_id hh (slabEnv checkCoreExtNvTbl) k₀ hc hu
      checkCoreExtMod_checkAcyclic
      (fun _ hf => checkCoreExtModule_ok.wf_mem hf)
      (slabEnv_wp_of_mem hnd checkCoreExtNvTbl_in_mod (fun _ _ _ _ _ _ _ h => h))
      cpc_check_sundance_core_bytes_mem hlegAs A.legalSig_i64
      (fun _ _ _ _ _ ⟨tf, fuel, sl, sl', res, hl, hr, hru, hQ⟩ =>
        ⟨tf, fuel, sl, sl', res, hl, hr, hru, hQ⟩)).2
  obtain ⟨_, hrc⟩ := hrun
  have hwit : slabEnv checkCoreExtNvTbl
      "cpc_check_sundance_core_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (a0, a1, a2, a3, a4, a5, ()) m0
      (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) :=
    slabEnv_of_runCall hrel hrc _
  have hargs : A.T.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
      (a0, a1, a2, a3, a4, a5, ()) s :=
    A.argsIn_6 h0 h1 h2 h3 h4 h5
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmem' : (A.T.mach.mem s =⋆ Eq m0 ⋆
      A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra
        (cert.bound "cpc_check_sundance_core_bytes") ⋆ R) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn (a0, a1, a2, a3, a4, a5, ()) m0 (fun rets _ => rets = (retVal, ()))
      (fun _ _ _ _ => False) hwit s ra R hargs hra hspE hmem')
  rintro st (⟨hpc, _, _, hret, hrets, _, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · subst hret
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets⟩
  · exact hx.elim

/-- Arch-agnostic arbitrary-host accepting (`1#64`) `Eventually` witness for
`cpc_check_sundance_core_bytes` on `nvAcceptMem` (`nvAcceptProbBytes`, `nvAcceptCertBytes`). -/
theorem checkCoreExt_sundance_nv_accept_of_host (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl checkCoreExtMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = nvProbPtr) (h1 : A.argAt 1 s = 104#64)
    (h2 : A.argAt 2 s = nvAcceptCertPtr) (h3 : A.argAt 3 s = 88#64)
    (h4 : A.argAt 4 s = nvWorkPtr) (h5 : A.argAt 5 s = nvWorkCap)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆
      Eq nvAcceptMem ⋆ A.entryFrame s ra (cert.bound "cpc_check_sundance_core_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st => A.T.mach.pc st = ra ∧ A.retGpr (A.T.mach.data st) = 1#64)
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cpc_check_sundance_core_bytes")) :=
  checkCoreExt_sundance_nv_of_host_core A cert hh k₀ hc hu
    nvProbPtr 104#64 nvAcceptCertPtr 88#64 nvWorkPtr nvWorkCap 1#64
    nvAcceptMem nvAcceptSlab nvAcceptSlab_rel runCall_accept_exists
    s ra R h0 h1 h2 h3 h4 h5 hsp hmem

/-- Arch-agnostic arbitrary-host rejecting (`0#64`) `Eventually` witness for
`cpc_check_sundance_core_bytes` on `nvRejectMem` (`nvRejectProbBytes`, `nvRejectCertBytes`). -/
theorem checkCoreExt_sundance_nv_reject_of_host (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl checkCoreExtMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = nvProbPtr) (h1 : A.argAt 1 s = 4#64)
    (h2 : A.argAt 2 s = nvRejectCertPtr) (h3 : A.argAt 3 s = 0#64)
    (h4 : A.argAt 4 s = nvWorkPtr) (h5 : A.argAt 5 s = nvWorkCap)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆
      Eq nvRejectMem ⋆ A.entryFrame s ra (cert.bound "cpc_check_sundance_core_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st => A.T.mach.pc st = ra ∧ A.retGpr (A.T.mach.data st) = 0#64)
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cpc_check_sundance_core_bytes")) :=
  checkCoreExt_sundance_nv_of_host_core A cert hh k₀ hc hu
    nvProbPtr 4#64 nvRejectCertPtr 0#64 nvWorkPtr nvWorkCap 0#64
    nvRejectMem nvRejectSlab nvRejectSlab_rel runCall_reject_exists
    s ra R h0 h1 h2 h3 h4 h5 hsp hmem

#assert_std3 checkCoreExtSundance_callSpec
#assert_std3 checkCoreExtSundanceProc
#assert_std3 checkCoreExtSundanceProc_consistent
#assert_std3 checkCoreExtSundanceProc_exists_returns
#assert_std3 checkCoreExt_sundance_post_unsatDt_sound
#assert_std3 checkCoreExt_sundance_unsatDt_sound
#assert_std3 nvAcceptProbBytes_splitIn0
#assert_std3 nvAcceptDom
#assert_std3 nvRejectDom
#assert_std3 checkCoreExt_sundance_nv_accept_of_host
#assert_std3 checkCoreExt_sundance_nv_reject_of_host

end -- public section

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
