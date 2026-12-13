/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.MiterLinkProofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cec.NativeWpProofKit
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
open LeanQbe.T.Examples.Cec.NativeWpProofKit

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
    elabAigDom #[bs] = true :=
  nativeArenaDom_ro1 bs hlen

/-- Arch-free `QbeCallSpec` proof for `elab_aig_check_bytes` (`<= std3`). -/
public theorem elabAig_callSpec :
    QbeCallSpec elabAigUnit "elab_aig_check_bytes" elabAigAbi elabAigDom elabAigPost :=
  qbeCallSpec_ro1 (body := elabAigCheckBytesFn.body)
    (by simp [elabAigUnit, elabAigMod, elabAigBaseFns, elabAigCheckBytesFn])
    fun ins p0 b0 inRest m Q _ hb0 _ hnw0 hLen0 hm' hQ => by
      change elabAigEnv "elab_aig_check_bytes" _ _ _ _ _ _
      rw [elabAigEnv_checkBytes]
      exact ⟨b0, arenaMem inRest, hLen0, hnw0, hm', fun rc hrc => hQ rc m fun h1 _ => by
        have hchk0 : checkElabAigWire ins[0] = true := by rw [← hb0]; exact hrc h1
        obtain ⟨w, hparse, hwf, _⟩ := checkElabAigWire_sound hchk0
        exact ⟨hchk0, w, hparse, hwf⟩⟩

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
      elabToMiterAbi elabToMiterDom elabToMiterPost :=
  qbeCallSpec_ro3 (body := elabToMiterCheckFn.body)
    (by simp [elabAigUnit, elabAigMod, elabAigBaseFns, elabToMiterCheckFn])
    fun ins p0 p1 p2 b0 b1 b2 inRest m Q _ hb0 hb1 hb2 _ hnw0 hnw1 hnw2 hLen0 hLen1 hLen2 hm' hQ =>
      by
        change elabAigEnv "elab_to_miter_check" _ _ _ _ _ _
        rw [elabAigEnv_toMiter]
        exact ⟨b0, b1, b2, arenaMem inRest, hLen0, hLen1, hLen2, hnw0, hnw1, hnw2, hm',
          fun rc hrc => hQ rc m fun h1 _ => by rw [← hb0, ← hb1, ← hb2]; exact hrc h1⟩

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
