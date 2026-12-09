/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free `NativeProc` & `QbeCallSpec` Certificates (`Quartz.Backend.WordAigNative.Cert`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, strictly `<= std3`) `NativeProc` definition
for native `WordModule → AigerSeq` lowering witness verification:
- `wordAigCheckProc`: `check_word_aig(aig, aigLen, word, wordLen, wit, witLen) -> {0, 1}`
  (`0` scratch bytes, `6` register args). Returning `1#64` certifies
  `WordAigOk ins[0] ins[1] ins[2]`.
- `wordAigOk_of_post`: extracts `WordAigOk` directly from a passing `LeanQbe.Attest.runExec` /
  `runExecBatch` postcondition, giving `g.Wf` and bit-exact `nextState` / `outFn` equivalence
  between `g.toSeqCircuit []` and `m.toSeqCircuit []` with zero new TCB!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native

public section

/-- Byte-buffer C ABI for `check_word_aig(aig, aigLen, word, wordLen, wit, witLen)`
(`0` scratch bytes). -/
@[expose] def wordAigAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2] #[]

/-- Decidable input domain for `check_word_aig` (`3` buffers, total arena `≤ 2^40` B). -/
@[expose] def wordAigDom : NativeDom :=
  nativeArenaDom wordAigAbi maxNativeArenaBytes

/-- Soundness postcondition for `check_word_aig`: returns `0`/`1`, and `1` certifies
`WordAigOk ins[0] ins[1] ins[2]`. -/
@[expose] def wordAigPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 → (h : 3 ≤ ins.size) →
    WordAigOk (ins[0]'(by omega)) (ins[1]'(by omega)) (ins[2]'(by omega)))

/-- Arch-free `QbeCallSpec` proof for `check_word_aig` (`<= std3`). -/
public theorem wordAig_callSpec :
    QbeCallSpec wordAigUnit "check_word_aig" wordAigAbi wordAigDom wordAigPost := by
  refine ⟨checkWordAigBody, ?_, rfl, fun _ h => h, ?_⟩
  · simp [wordAigUnit, wordAigMod, wordAigFns, nativeSig,
      wordAigAbi, NativeAbi.ofArgs, checkWordAigFn]
  intro ins hdom inBufs scrBufs hin hscr hnwi _ m hm
  have hdom' : wordAigAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + wordAigAbi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : wordAigAbi.wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 3 ≤ ins.size := by
    simp [NativeAbi.wellFormed, wordAigAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen3 : 3 ≤ inBufs.length := by omega
  have hscrLen0 : scrBufs.length = 0 := by simpa [wordAigAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hinLen3
  · simp at hinLen3
  · simp at hinLen3
  · rcases scrBufs with _ | ⟨_, _⟩
    · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
      have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
      have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnwi (p2, b2) (by simp)
      have hb0Len : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hb1Len : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hb2Len : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
        have h1 : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ (Eq (b2.At p2) ⋆ arenaMem inRest)))) =
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) := by
          simp only [sep_assoc]
        exact sep_cast hm h1
      exact checkWordAig_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (nativeArgs ((p0, b0) :: (p1, b1) :: (p2, b2) :: inRest) [] wordAigAbi.args.toList)
        m (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' [] wordAigAbi.outs outs ∧ wordAigPost ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False)
        ⟨b0, b1, b2, arenaMem inRest, hb0Len, hb1Len, hb2Len,
          by omega, by omega, by omega, hm',
          fun r hr hok => ⟨#[], ArenaReadsOuts.empty, hr, fun hr1 h3 => by
            have e0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
            have e1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
            have e2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
            rw [← e0, ← e1, ← e2]; intro In Reg Out; exact hok hr1⟩⟩
    · simp at hscrLen0

/-- Arch-free `NativeProc` for `check_word_aig`. -/
@[expose] def wordAigCheckProc : NativeProc where
  unit := wordAigUnit
  fn   := "check_word_aig"
  abi  := wordAigAbi
  dom  := wordAigDom
  post := wordAigPost
  spec := wordAig_callSpec

/-- Extract `WordAigOk` directly from a passing `wordAigPost` (`obs.rc = 1#64`). -/
public theorem wordAigOk_of_post {aigBs wordBs witBs : List UInt8} {obs : NativeObs}
    (hPost : wordAigPost #[aigBs, wordBs, witBs] obs) (hrc : obs.rc = 1#64) :
    WordAigOk aigBs wordBs witBs :=
  hPost.2 hrc (by simp)

/-! ## Self-Checks & `<= std3` Guards -/

example : wordAigAbi.wellFormed 3 = true := by decide
example : wordAigDom #[[], [], []] = true := by decide

#assert_std3 wordAigUnit
#assert_std3 wordAigMod_ok
#assert_std3 wordAig_callSpec
#assert_std3 wordAigCheckProc
#assert_std3 wordAigOk_of_post
#assert_std3 wordAigRaw_sound

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
