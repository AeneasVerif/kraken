/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free Verified `ElabNetlist → AigerSeq` Lowering Checker (`Cert.lean`)

Packages `elabAigMod` (`9` functions, zero mutable scratch memory, `0` ISA imports, `<= std3`)
as a portable `QbeUnit` and `NativeProc`:
- `elabAigUnit : QbeUnit` (`elabAigMod`, `elabAigEnv`, `elabAigMod_ok`).
- `elabAigAbi : NativeAbi := NativeAbi.ofArgs #[.ptr 0, .len 0]` (single read-only `ELAG` v1
  byte buffer, zero scratch).
- `elabAigDom : NativeDom := nativeArenaDom elabAigAbi maxNativeArenaBytes`.
- `elabAigPost : NativePost`: when `obs.rc = 1#64`, `checkElabAigWire ins[0] = true` and there
  exists a parsed `ElabAigWire` witness `w` whose lowered `AigerSeq` is `Wf` (and matches every
  combinational gate, PI, flop, and PO via `checkElabAigWire_sound` /
  `checkElabAigWire_elabNetlist_sound`).
- `elabAig_callSpec`, `elabAigCheckProc`: proved once at QBE-IR level, shared across all
  backends (x86-64, AArch64).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native

/-- Verified QBE unit for the `ElabNetlist → AigerSeq` `ELAG` v1 linear-pass checker. -/
@[expose] public def elabAigUnit : QbeUnit :=
  ⟨elabAigMod, elabAigEnv, elabAigMod_ok⟩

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
  · simp [elabAigUnit, elabAigMod, elabAigCheckBytesFn, nativeSig, elabAigAbi, NativeAbi.ofArgs]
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
        elabAigCheckBytesFn [] rfl).2.2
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

#assert_std3 checkElabAigWire_sound
#assert_std3 checkElabAigWire_elabNetlist_sound
#assert_std3 elabAigMod_ok
#assert_std3 elabAigUnit
#assert_std3 elabAig_callSpec
#assert_std3 elabAigCheckProc
#assert_std3 elabAigCheckProc_returns_check

end LeanQbe.T.Examples.Cec.ElabAigNative
