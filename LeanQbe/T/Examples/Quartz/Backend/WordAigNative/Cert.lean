/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModProofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free `NativeProc` & `QbeCallSpec` Certificates (`Quartz.Backend.WordAigNative.Cert`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, strictly `<= std3`) `NativeProc` definition
served from the 24-function `wordAigAllUnit`:
- `modWordToMiterCheckProc`:
  `check_mod_word_miter(pkg, pkgLen, cec, cecLen, wit, witLen) -> {0, 1}` (`0` scratch bytes,
  `6` register args). Returning `1#64` certifies `ModWordMiterRawOk ins[0] ins[1] ins[2]`,
  composing via `modWordPkg_eq_origProb_left_of_post` to exact `QSeqModule` vs `origProb`
  left-half equivalence (`evalLit` on all POs and `rmap`-inverted flop next-states) with zero
  new TCB!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native

public section

/-! ## Modular `ModWordPkg → CEC2` Miter Left-Half Checker (`check_mod_word_miter`) -/

/-- Byte-buffer C ABI for `check_mod_word_miter(pkg, pkgLen, cec, cecLen, wit, witLen)`
(`0` scratch bytes). -/
@[expose] def modWordToMiterAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2] #[]

/-- Decidable input domain for `check_mod_word_miter` (`3` buffers, total arena `≤ 2^40` B). -/
@[expose] def modWordToMiterDom : NativeDom :=
  nativeArenaDom modWordToMiterAbi maxNativeArenaBytes

/-- Soundness postcondition for `check_mod_word_miter`: returns `0`/`1`, and `1` certifies
`ModWordMiterRawOk ins[0] ins[1] ins[2]` (lifted to `ModWordMiterOk` & `QSeqModule.stepFn` in
`WordAigNative.ModSound`). -/
@[expose] def modWordToMiterPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 → (h : 3 ≤ ins.size) →
    ModWordMiterRawOk (ins[0]'(by omega)) (ins[1]'(by omega)) (ins[2]'(by omega)))

/-- Arch-free `QbeCallSpec` proof for `check_mod_word_miter` inside `wordAigAllUnit` (`<= std3`). -/
public theorem modWordToMiter_callSpec :
    QbeCallSpec wordAigAllUnit "check_mod_word_miter"
      modWordToMiterAbi modWordToMiterDom modWordToMiterPost := by
  refine ⟨checkModWordMiterBody, ?_, rfl, fun _ h => h, ?_⟩
  · simp [wordAigAllUnit, wordAigAllMod, wordAigAllFns, wordAigFns, modWordFns, nativeSig,
      modWordToMiterAbi, NativeAbi.ofArgs, checkModWordMiterFn]
  intro ins hdom inBufs scrBufs hin hscr hnwi _ m hm
  have hdom' : modWordToMiterAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + modWordToMiterAbi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : modWordToMiterAbi.wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 3 ≤ ins.size := by
    simp [NativeAbi.wellFormed, modWordToMiterAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen3 : 3 ≤ inBufs.length := by omega
  have hscrLen0 : scrBufs.length = 0 := by
    simpa [modWordToMiterAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hinLen3
  · simp at hinLen3
  · simp at hinLen3
  · rcases scrBufs with _ | ⟨_, _⟩
    · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
      have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
      have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnwi (p2, b2) (by simp)
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
        have h1 : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ (Eq (b2.At p2) ⋆ arenaMem inRest)))) =
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) := by
          simp only [sep_assoc]
        exact sep_cast hm h1
      exact checkModWordMiter_wp wordAigAllEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (nativeArgs ((p0, b0) :: (p1, b1) :: (p2, b2) :: inRest) [] modWordToMiterAbi.args.toList)
        m (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' [] modWordToMiterAbi.outs outs ∧ modWordToMiterPost ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False)
        ⟨b0, b1, b2, arenaMem inRest, rfl, rfl, rfl,
          by omega, by omega, by omega, hm',
          fun r hr => ⟨#[], ArenaReadsOuts.empty,
            by rcases hr with rfl | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl,
            fun hr1 h3 => by
              rcases hr with rfl | ⟨_, hok⟩
              · exact absurd hr1 (by decide)
              · have e0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
                have e1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
                have e2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
                rw [← e0, ← e1, ← e2]; exact hok⟩⟩
    · simp at hscrLen0

/-- Arch-free `NativeProc` for `check_mod_word_miter`. -/
@[expose] def modWordToMiterCheckProc : NativeProc where
  unit := wordAigAllUnit
  fn   := "check_mod_word_miter"
  abi  := modWordToMiterAbi
  dom  := modWordToMiterDom
  post := modWordToMiterPost
  spec := modWordToMiter_callSpec

/-- Extract `ModWordMiterRawOk` directly from a passing `modWordToMiterPost` (`obs.rc = 1#64`). -/
public theorem modWordMiterRawOk_of_post {pkgBs cecBs witBs : List UInt8} {obs : NativeObs}
    (hPost : modWordToMiterPost #[pkgBs, cecBs, witBs] obs) (hrc : obs.rc = 1#64) :
    ModWordMiterRawOk pkgBs cecBs witBs :=
  hPost.2 hrc (by simp)

/-! ## Self-Checks & `<= std3` Guards -/

example : modWordToMiterAbi.wellFormed 3 = true := by decide
example : modWordToMiterDom #[[], [], []] = true := by decide

#assert_std3 wordAigAllUnit
#assert_std3 wordAigAllMod_ok
#assert_std3 modWordToMiter_callSpec
#assert_std3 modWordToMiterCheckProc
#assert_std3 modWordMiterRawOk_of_post

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
