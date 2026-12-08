/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Arisca.ArtCore
import LeanQbe.T.Examples.Arisca.ArtSound
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.StepMiter
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cec.Seq.Model
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.AigerMiter
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca

set_option autoImplicit false

namespace LeanQbeTest.T.Aiger19Test

open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Arisca

private def ascii (s : String) : List UInt8 := s.toUTF8.toList

/-! ## 1. AIGER 1.9 Byte Fixtures (5-field vs 9-field) -/

private def seq5Bytes : List UInt8 :=
  ascii "aig 2 1 1 1 0\n" ++
  ascii "2 0\n" ++
  ascii "4\n"

#guard (parseAiger19 seq5Bytes).isSome
#guard parseAiger19 seq5Bytes == (parseAigerSeq seq5Bytes).map Aiger19.ofSeq
#guard (parseAiger19 seq5Bytes).map (·.nFields) == some 5
#guard (parseAiger19 seq5Bytes).map (·.badLits) == some #[4]

private def seq9Bytes : List UInt8 :=
  ascii "aig 3 1 1 0 1 1 1 1 1\n" ++
  ascii "6 0\n" ++
  ascii "7\n" ++
  ascii "2\n" ++
  ascii "2\n4\n6\n" ++
  ascii "3\n" ++
  [2, 2]

#guard parseAigerSeq seq9Bytes == none
#guard (parseAiger19 seq9Bytes).map (·.nFields) == some 9
#guard (parseAiger19 seq9Bytes).map (·.bad) == some #[7]
#guard (parseAiger19 seq9Bytes).map (·.badLits) == some #[7]
#guard (parseAiger19 seq9Bytes).map (·.cons) == some #[2]
#guard (parseAiger19 seq9Bytes).map (·.justice) == some #[#[4, 6]]
#guard (parseAiger19 seq9Bytes).map (·.fair) == some #[3]
#guard (parseAiger19 seq9Bytes).map (·.base.ands) == some #[(2, 4)]

private def bad10Bytes : List UInt8 :=
  ascii "aig 1 1 0 0 0 0 0 0 0 0\n"

#guard parseAiger19 bad10Bytes == none

/-! ## 2. Reset-Compatibility & `TraceEquiv` from Reset -/

private def gGold : AigerSeq where
  I := 1
  L := 1
  O := 1
  A := 0
  latchNext := #[2]
  latchReset := #[.zero]
  outs := #[4]
  ands := #[]

private def gImpl : AigerSeq where
  I := 1
  L := 1
  O := 1
  A := 0
  latchNext := #[3]
  latchReset := #[.one]
  outs := #[5]
  ands := #[]

private def gUndef : AigerSeq := { gGold with latchReset := #[.undef] }

private def rmInv : RMap := { piConsts := [], entries := #[.goldBit 0 true] }
private def rmPos : RMap := { piConsts := [], entries := #[.goldBit 0 false] }
private def rmConst1 : RMap := { piConsts := [], entries := #[.constVal true] }
private def rmConst0 : RMap := { piConsts := [], entries := #[.constVal false] }
private def rmFree : RMap := { piConsts := [], entries := #[.free] }

#guard checkResetCompat gGold gImpl rmInv == true
#guard checkResetCompat gGold gImpl rmPos == false
#guard checkResetCompat gUndef gImpl rmInv == false
#guard checkResetCompat gGold gImpl rmConst1 == true
#guard checkResetCompat gGold gImpl rmConst0 == false
#guard checkResetCompat gUndef gGold rmFree == true

private theorem gGold_wf : gGold.Wf := by
  refine ⟨by decide, by rfl, by rfl, by rfl, by rfl, ?_, ?_, ?_⟩ <;> decide

private theorem gImpl_wf : gImpl.Wf := by
  refine ⟨by decide, by rfl, by rfl, by rfl, by rfl, ?_, ?_, ?_⟩ <;> decide

private theorem rmInv_wf : rmInv.Wf gGold.I gGold.L gImpl.L := by
  refine ⟨rfl, ?_, by simp [rmInv], by simp [rmInv]⟩
  intro i hi
  simp only [rmInv, List.size_toArray, List.length_singleton] at hi
  have : i = 0 := by omega
  subst this
  simp [rmInv, gGold]

#guard (buildStepMiterProb gGold gImpl rmInv).isSome

private theorem rmInv_compat : ResetCompat gGold gImpl rmInv :=
  (checkResetCompat_eq_true_iff gGold gImpl rmInv).mp (by decide)

example {p : CecProb} (hp : buildStepMiterProb gGold gImpl rmInv = some p)
    (hm : MiterEquiv p.toMiter) :
    TraceEquiv (gGold.toSeqCircuit rmInv.piConsts) (gImpl.toSeqCircuit rmInv.piConsts)
      rfl rfl (fun _ _ => True) :=
  aigPair_stepMiter_implies_traceEquiv_from_reset
    gGold_wf gImpl_wf rmInv_wf rmInv_compat hp rfl rfl hm

/-! ## 3. ARiSCA Bridge Test -/

private def comb5Bytes : List UInt8 :=
  ascii "aig 3 2 0 1 1\n" ++
  ascii "6\n" ++
  [2, 2]

private def comb5Seq : AigerSeq where
  I := 2
  L := 0
  O := 1
  A := 1
  latchNext := #[]
  latchReset := #[]
  outs := #[6]
  ands := #[(2, 4)]

#guard parseAiger19 comb5Bytes == some (Aiger19.ofSeq comb5Seq)

private theorem comb5Seq_wf : comb5Seq.Wf := by
  refine ⟨by decide, by rfl, by rfl, by rfl, by rfl, ?_, ?_, ?_⟩ <;> decide

#guard comb5Seq.evalComb (fun i => i == 0 || i == 1) == [true]
#guard comb5Seq.evalComb (fun i => i == 0) == [false]

example {bs : List UInt8} {g : Aiger19}
    (hp : parseAiger19 bs = some g) (hL : g.base.L = 0) (h5 : g.nFields = 5) :
    parseAig (bs.map UInt8.toNat) = some g.base.toArisca :=
  parseAig_of_parseAiger19 hp hL h5

example (iv : Nat → Bool) :
    outWord comb5Seq.toArisca iv = boolListToNat (comb5Seq.evalComb iv) :=
  toArisca_outWord comb5Seq comb5Seq_wf rfl iv

/-! ## 4. Axiom Footprint Verification -/

#assert_std3 parseAigerHdr19_of_hdr
#assert_std3 parseAigerHdr_of_hdr19
#assert_std3 parseAiger19_of_parseAigerSeq
#assert_std3 parseAigerSeq_of_parseAiger19
#assert_std3 parseAiger19_wf
#assert_std3 parseAiger19_nFields
#assert_std3 badReachableAt_mono_cons
#assert_std3 safeUpTo_mono_cons
#assert_std3 safe_mono_cons
#assert_std3 checkResetCompat_eq_true_iff
#assert_std3 resetCompat_initRel
#assert_std3 traceEquiv_from_reset
#assert_std3 aigPair_stepMiter_implies_traceEquiv_from_reset
#assert_std3 parseAig_of_parseAigerSeq
#assert_std3 parseAig_of_parseAiger19
#assert_std3 toArisca_nodeVal
#assert_std3 toArisca_litVal
#assert_std3 toArisca_evalComb
#assert_std3 toArisca_outBit_getD
#assert_std3 toArisca_outSlice
#assert_std3 toArisca_outWord

end LeanQbeTest.T.Aiger19Test
