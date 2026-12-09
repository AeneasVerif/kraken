/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.MiterLinkProofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free Verified `ElabNetlist → AigerSeq` & `ELAG → CEC2` Checkers (`Cert.lean`)

Packages `elabAigMod` (`17` functions, zero mutable scratch memory, `0` ISA imports, `<= std3`)
as a single portable `QbeUnit` serving TWO verified `NativeProc` entry points in the same image:
1. **`elabAigCheckProc`** (`"elab_aig_check_bytes"`, `2` args `(buf, len)`): verifies an `ELAG` v1
   wire buffer (`checkElabAigWire ins[0] = true` + `w.toAig.Wf`).
2. **`elabToMiterCheckProc`** (`"elab_to_miter_check"`, `6` args `(elab, orig, map)`): verifies
   an `EMAP` v1 structural witness linking `ELAG` v1 (`ins[0]`) directly to the RIGHT half of a
   `CEC2` full 1-step miter (`ins[1]`), certifying
   `checkElabToMiterWire ins[0] ins[1] ins[2] = true`
   (which feeds `elabWire_eq_origProb_right` directly).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native

/-- Verified QBE unit for `ELAG` v1 (`elab_aig_check_bytes`) and `EMAP` v1
(`elab_to_miter_check`). -/
@[expose] public def elabAigUnit : QbeUnit :=
  ⟨elabAigMod, elabAigEnv, elabAigMod_ok⟩

/-! ## 1. `elab_aig_check_bytes` (`ELAG` v1 Lowering Checker) -/

/-- Read-only C ABI for `elab_aig_check_bytes(buf_ptr, buf_len)` with zero scratch buffers. -/
@[expose] public def elabAigAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0]

/-- Decidable input domain for `elab_aig_check_bytes` (`≥ 1` input buffer, total arena
`≤ maxNativeArenaBytes`). -/
@[expose] public def elabAigDom : NativeDom :=
  nativeArenaDom elabAigAbi maxNativeArenaBytes

/-- Soundness postcondition: `rc = 1` certifies `checkElabAigWire ins[0] = true` and that `ins[0]`
parses to a well-formed `ElabAigWire` witness whose `AigerSeq` is `Wf`. -/
@[expose] public def elabAigPost : NativePost := fun ins obs =>
  obs.rc = 1#64 → (h : 0 < ins.size) →
    checkElabAigWire ins[0] = true ∧
    ∃ w : ElabAigWire, parseElabAigWire ins[0] = some w ∧ w.toAig.Wf

/-- Any single byte buffer of length `≤ maxNativeArenaBytes` is admitted by `elabAigDom`. -/
public theorem elabAigDom_singleton (bs : List UInt8) (hlen : bs.length ≤ maxNativeArenaBytes) :
    elabAigDom #[bs] = true := by
  simp only [elabAigDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, elabAigAbi,
    NativeAbi.ofArgs], ?_⟩
  simp only [elabAigAbi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Arch-free `QbeCallSpec` proof for `elab_aig_check_bytes` (`<= std3`). -/
public theorem elabAig_callSpec :
    QbeCallSpec elabAigUnit "elab_aig_check_bytes" elabAigAbi elabAigDom elabAigPost := by
  refine ⟨elabAigCheckBytesFn.body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [elabAigUnit, elabAigMod, elabAigBaseFns, elabAigCheckBytesFn, nativeSig,
          elabAigAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi _hnws m hm
  have hdom' : elabAigAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + elabAigAbi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : elabAigAbi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, elabAigAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen1 : 1 ≤ inBufs.length := by omega
  have hscrLen0 : scrBufs.length = 0 := by simpa [elabAigAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen1
  · rcases scrBufs with _ | ⟨_, _⟩
    · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
      have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hLenBv : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hm' : (Eq (b0.At p0) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm; exact hm
      have hspec := (elabAigMod_ok.fnsOk
        [elabAigRd32Fn, elabAigCheckAndFn, elabAigCheckAndsFn, elabAigCheckNetsFn,
         elabAigCheckPisFn, elabAigCheckFlopsFn, elabAigCheckPosFn, elabAigCheckOpsFn]
        elabAigCheckBytesFn
        [cec2CheckAndFoldFn, cec2CheckAndFn, emapRemapLitFn, emapCheckPisFn,
         emapCheckGatesFn, emapCheckPosFn, emapCheckNextsFn, elabToMiterCheckFn] rfl).2.2
        (nativeArgs ((p0, b0) :: inRest) [] elabAigAbi.args.toList)
        m (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' [] elabAigAbi.outs outs ∧ elabAigPost ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False)
      dsimp only [elabAigUnit, elabAigAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
        List.getD, List.getElem?_cons_zero, Option.getD_some, elabAigCheckBytesFn] at hspec ⊢
      refine hspec ⟨b0, arenaMem inRest, hLenBv, hnw0, hm', fun rc hrc => ?_⟩
      refine ⟨#[], ArenaReadsOuts.empty, fun h1 hpos => ?_⟩
      have hchk : checkElabAigWire b0 = true := hrc h1
      have hchk0 : checkElabAigWire ins[0] = true := by rwa [← hb0]
      obtain ⟨w, hparse, hwf, _⟩ := checkElabAigWire_sound hchk0
      exact ⟨hchk0, w, hparse, hwf⟩
    · simp at hscrLen0

/-- Arch-free `NativeProc` for `elab_aig_check_bytes` (`<= std3`). -/
@[expose] public def elabAigCheckProc : NativeProc where
  unit := elabAigUnit
  fn := "elab_aig_check_bytes"
  abi := elabAigAbi
  dom := elabAigDom
  post := elabAigPost
  spec := elabAig_callSpec

/-- Corollary: a `NativeProc.Returns` observation with `obs.rc = 1#64` directly certifies
`checkElabAigWire bs = true` (`<= std3`). -/
public theorem elabAigCheckProc_returns_check {bs : List UInt8} {obs : NativeObs}
    (hret : elabAigCheckProc.Returns #[bs] obs) (hrc : obs.rc = 1#64) :
    checkElabAigWire bs = true :=
  (NativeProc.post_of_returns hret hrc Nat.zero_lt_one).1

/-! ## 2. `elab_to_miter_check` (`ELAG → CEC2` Right-Half Linkage Checker) -/

/-- Read-only 6-register C ABI for `elab_to_miter_check(elab, elabLen, orig, origLen, map, mapLen)`
with zero scratch buffers. -/
@[expose] public def elabToMiterAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]

/-- Decidable input domain for `elab_to_miter_check` (`≥ 3` input buffers, total arena
`≤ maxNativeArenaBytes`). -/
@[expose] public def elabToMiterDom : NativeDom :=
  nativeArenaDom elabToMiterAbi maxNativeArenaBytes

/-- Soundness postcondition: `rc = 1` certifies `checkElabToMiterWire ins[0] ins[1] ins[2] = true`
(feeding `elabWire_eq_origProb_right` directly). -/
@[expose] public def elabToMiterPost : NativePost := fun ins obs =>
  obs.rc = 1#64 → (h : 2 < ins.size) →
    checkElabToMiterWire ins[0] ins[1] ins[2] = true

/-- Arch-free `QbeCallSpec` proof for `elab_to_miter_check` (`<= std3`). -/
public theorem elabToMiter_callSpec :
    QbeCallSpec elabAigUnit "elab_to_miter_check"
      elabToMiterAbi elabToMiterDom elabToMiterPost := by
  refine ⟨elabToMiterCheckFn.body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [elabAigUnit, elabAigMod, elabAigBaseFns, elabToMiterCheckFn, nativeSig,
          elabToMiterAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi _hnws m hm
  have hdom' : elabToMiterAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + elabToMiterAbi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : elabToMiterAbi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 3 ≤ ins.size := by
    simp [NativeAbi.wellFormed, elabToMiterAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen3 : 3 ≤ inBufs.length := by omega
  have hscrLen0 : scrBufs.length = 0 := by simpa [elabToMiterAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hinLen3
  · simp at hinLen3
  · simp at hinLen3
  · rcases scrBufs with _ | ⟨_, _⟩
    · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
      have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
      have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnwi (p2, b2) (by simp)
      have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
      have hb2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
      have hLen0 : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hLen1 : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hLen2 : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
        exact sep_cast hm (by ac_rfl)
      have hspec := (elabAigMod_ok.fnsOk
        (elabAigBaseFns ++
          [cec2CheckAndFoldFn, cec2CheckAndFn, emapRemapLitFn, emapCheckPisFn,
           emapCheckGatesFn, emapCheckPosFn, emapCheckNextsFn])
        elabToMiterCheckFn [] rfl).2.2
        (nativeArgs ((p0, b0) :: (p1, b1) :: (p2, b2) :: inRest) [] elabToMiterAbi.args.toList)
        m (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' [] elabToMiterAbi.outs outs ∧ elabToMiterPost ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False)
      dsimp only [elabAigUnit, elabToMiterAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        elabToMiterCheckFn] at hspec ⊢
      refine hspec ⟨b0, b1, b2, arenaMem inRest, hLen0, hLen1, hLen2, hnw0, hnw1, hnw2, hm',
        fun rc hrc => ?_⟩
      refine ⟨#[], ArenaReadsOuts.empty, fun h1 _ => ?_⟩
      have hchk : checkElabToMiterWire b0 b1 b2 = true := hrc h1
      rwa [← hb0, ← hb1, ← hb2]
    · simp at hscrLen0

/-- Arch-free `NativeProc` for `elab_to_miter_check` (`<= std3`). -/
@[expose] public def elabToMiterCheckProc : NativeProc where
  unit := elabAigUnit
  fn := "elab_to_miter_check"
  abi := elabToMiterAbi
  dom := elabToMiterDom
  post := elabToMiterPost
  spec := elabToMiter_callSpec

/-- Corollary: a `NativeProc.Returns` observation with `obs.rc = 1#64` directly certifies
`checkElabToMiterWire elabBs origBs mapBs = true` (`<= std3`). -/
public theorem elabToMiterCheckProc_returns_check
    {elabBs origBs mapBs : List UInt8} {obs : NativeObs}
    (hret : elabToMiterCheckProc.Returns #[elabBs, origBs, mapBs] obs) (hrc : obs.rc = 1#64) :
    checkElabToMiterWire elabBs origBs mapBs = true :=
  NativeProc.post_of_returns hret hrc (by simp)

#assert_std3 checkElabAigWire_sound
#assert_std3 checkElabAigWire_elabNetlist_sound
#assert_std3 checkCec2AndEqWords_sound
#assert_std3 elabWire_eq_origProb_right
#assert_std3 elabAigMod_ok
#assert_std3 elabAigUnit
#assert_std3 elabAig_callSpec
#assert_std3 elabAigCheckProc
#assert_std3 elabAigCheckProc_returns_check
#assert_std3 elabToMiter_callSpec
#assert_std3 elabToMiterCheckProc
#assert_std3 elabToMiterCheckProc_returns_check

end LeanQbe.T.Examples.Cec.ElabAigNative
