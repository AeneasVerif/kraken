/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
import LeanQbe.T.Examples.Cec.FrontDoor.Spec.StepMiter
import LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.StepMiter
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
import LeanQbe.T.Examples.Cec.FrontDoor19.Link
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Examples.Bitblast.Src.Aig
meta import LeanQbe.T.Examples.Bitblast.Src.Tseitin
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Cec.Ref.Wire
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Seq.AigerMiter
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

/-!
# Verified AIGER 1.9 Front-Door Runtime & Regression Tests (`CecFrontDoor19Test`)

Tests `cecFd19ReducerModule` (`externs := []`, zero Kissat/Kitten deps) and
`cecFd19PairModule` linked with `cecCoreFns` via `interpModule`:
1. Linked module acyclicity, `<= 6` args, and `Fn.Wf` checks.
2. Backward compatibility on 5-field AIGER 1.0 headers + support for 6..9 field AIGER 1.9
   headers (`B / C / J / F`), rejecting `C > 0` and skipping `B / J / F`.
3. `ResetCompat` enforcement across `RMAP1` `goldBit` (non-inverted & inverted), `constVal`,
   `free`, and `undef` resets, plus CEX hints (`10#64`) and malformed input rejection (`0#64`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecFrontDoor19Test

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
open LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

/-! ## 1. Linked Module & Reducer Isolation Checks -/

private def linkedFd19Module : Module where
  fns := kissatModule.fns ++ Aig.fns ++ Tseitin.fns ++ cecCoreFns ++ cecFd19PairFns
  externs := []
  exits := []

#guard cecFd19ReducerModule.externs.isEmpty
#guard cecFd19ReducerModule.checkAcyclic == true
#guard cecFd19ReducerModule.fns.all (fun f => f.as.length <= 6)
#guard linkedFd19Module.checkAcyclic == true
#guard linkedFd19Module.exits.isEmpty
#guard (linkedFd19Module.fns.map Fn.name).eraseDups.length == linkedFd19Module.fns.length

private theorem reducer19WfCheck : ∀ f ∈ cecFd19ReducerModule.fns, Fn.Wf f :=
  cecFd19ReducerFns_wf

/-! ## 2. Pure AIGER 1.9 / `RMAP1` / `CEH2` Builders & Harness -/

private def u32BytesLE (w : Nat) : List UInt8 :=
  [ UInt8.ofNat (w % 256)
  , UInt8.ofNat ((w / 256) % 256)
  , UInt8.ofNat ((w / 65536) % 256)
  , UInt8.ofNat ((w / 16777216) % 256) ]

private def u64BytesLE (w : Nat) : List UInt8 :=
  u32BytesLE (w % 2 ^ 32) ++ u32BytesLE (w / 2 ^ 32)

private def encWords (ws : List Nat) : List UInt8 :=
  ws.flatMap u32BytesLE

private def ascii (cs : List Char) : List UInt8 :=
  cs.map fun c => UInt8.ofNat c.toNat

private def strBytes (s : String) : List UInt8 :=
  s.toUTF8.toList

private def varintLE (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else [UInt8.ofNat ((n % 128) + 128), UInt8.ofNat (n / 128)]

private def mkRMap1 (entries : List Nat) (piConsts : List (Nat × Nat)) : List UInt8 :=
  encWords ([0x31504D52, 1, entries.length, piConsts.length] ++ entries ++
    piConsts.flatMap (fun c => [c.1, c.2]))

private def mkCeh2Hints (ops : List (Nat × List Nat)) : List UInt8 :=
  encWords [0x32484543, ops.length] ++
    ops.flatMap (fun op => encWords ([op.1, 4 * op.2.length] ++ op.2))

private def readRange (m : Mem 64) (p : BitVec 64) (len : Nat) : List UInt8 :=
  (List.range len).map fun i => m.getD (p + BitVec.ofNat 64 i) 0

private def setupFd19Mem (aig0Bs aig1Bs rmapBs hintsBs : List UInt8)
    (workCap : Nat) (workPtr : BitVec 64 := 0x10000#64) :
    Mem 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let descPtr : BitVec 64 := 0x1000#64
  let aig0Ptr : BitVec 64 := 0x2000#64
  let aig1Ptr : BitVec 64 := 0x4000#64
  let rmapPtr : BitVec 64 := 0x6000#64
  let hintsPtr : BitVec 64 := 0x8000#64
  let rPtrArg : BitVec 64 := if rmapBs.isEmpty then 0#64 else rmapPtr
  let hPtrArg : BitVec 64 := if hintsBs.isEmpty then 0#64 else hintsPtr
  let descBytes : List UInt8 :=
    [ aig0Ptr.toNat, aig0Bs.length, aig1Ptr.toNat, aig1Bs.length
    , rPtrArg.toNat, rmapBs.length, workPtr.toNat, workCap ].flatMap u64BytesLE
  let g0 := aig0Ptr.toNat - (descPtr.toNat + descBytes.length)
  let g1 := aig1Ptr.toNat - (aig0Ptr.toNat + aig0Bs.length)
  let g2 := rmapPtr.toNat - (aig1Ptr.toNat + aig1Bs.length)
  let g3 := hintsPtr.toNat - (rmapPtr.toNat + rmapBs.length)
  let g4 := workPtr.toNat - (hintsPtr.toNat + hintsBs.length)
  let img := descBytes ++ List.replicate g0 0 ++ aig0Bs ++
    List.replicate g1 0 ++ aig1Bs ++ List.replicate g2 0 ++ rmapBs ++
    List.replicate g3 0 ++ hintsBs ++ List.replicate g4 0 ++ List.replicate workCap 0
  (img.At descPtr, descPtr, hPtrArg, workPtr)

private def runReducer19 (aig0Bs aig1Bs rmapBs : List UInt8) (workCap : Nat := 16384)
    (workPtr : BitVec 64 := 0x10000#64) (fuel : Nat := 500000) :
    Option (BitVec 64 × List UInt8) :=
  let (m0, descPtr, _, _) := setupFd19Mem aig0Bs aig1Bs rmapBs [] workCap workPtr
  match interpModule cecFd19ReducerModule fuel "cec_build_aiger19_step_miter"
      [i64] [i64] (descPtr, ()) m0 with
  | .ok (len, ()) m1 => some (len, readRange m1 workPtr len.toNat)
  | _ => none

private def runPairCheck19 (aig0Bs aig1Bs rmapBs hintsBs : List UInt8)
    (workCap : Nat := 16384) (workPtr : BitVec 64 := 0x10000#64)
    (fuel : Nat := 2000000) : Option (BitVec 64) :=
  let (m0, descPtr, hPtrArg, _) := setupFd19Mem aig0Bs aig1Bs rmapBs hintsBs workCap workPtr
  match interpModule linkedFd19Module fuel "cec_check_aiger19_pair"
      [i64, i64, i64] [i64] (descPtr, hPtrArg, BitVec.ofNat 64 hintsBs.length, ()) m0 with
  | .ok (r, ()) _ => some r
  | _ => none

private def expected19Cec2 (aig0Bs aig1Bs rmapBs : List UInt8) : Option (List UInt8) := do
  let h0 ← parseAiger19 aig0Bs
  let h1 ← parseAiger19 aig1Bs
  let rm ← parseRMap rmapBs h0.base.I h0.base.L h1.base.L
  let p ← buildStepMiterProb h0.base h1.base rm
  some (encodeCecProbOf p)

/-! ## 3. AIGER 1.0/1.9 Header & Property Skip Tests (`5..9` Fields, `B/C/J/F`) -/

-- 5-field AIGER 1.0 backward compat
private def comb10Gold : List UInt8 :=
  strBytes "aig 2 1 0 1 1\n4\n" ++ varintLE 2 ++ varintLE 0
private def comb10Impl : List UInt8 :=
  strBytes "aig 1 1 0 1 0\n2\n"

#guard
  match runReducer19 comb10Gold comb10Impl [], expected19Cec2 comb10Gold comb10Impl [] with
  | some (len, bs), some exp => len.toNat == exp.length && bs == exp
  | _, _ => false

#guard runPairCheck19 comb10Gold comb10Impl [] [] == some 20#64

-- 6-field (B=1)
private def seq6Gold : List UInt8 :=
  strBytes "aig 3 1 1 1 1 1\n6 0\n6\n6\n" ++ varintLE 2 ++ varintLE 2
private def seq6Impl : List UInt8 :=
  strBytes "aig 4 1 1 1 2 1\n8 0\n8\n8\n" ++ varintLE 2 ++ varintLE 2 ++ varintLE 2 ++ varintLE 0
private def seq1Rmap : List UInt8 := mkRMap1 [0] []

#guard
  match runReducer19 seq6Gold seq6Impl seq1Rmap, expected19Cec2 seq6Gold seq6Impl seq1Rmap with
  | some (len, bs), some exp => len.toNat == exp.length && bs == exp
  | _, _ => false

#guard runPairCheck19 seq6Gold seq6Impl seq1Rmap [] == some 20#64

-- 7-field (B=1, C=0 vs C=1 reject)
private def seq7C0Gold : List UInt8 :=
  strBytes "aig 3 1 1 1 1 1 0\n6 0\n6\n6\n" ++ varintLE 2 ++ varintLE 2
private def seq7C1Gold : List UInt8 :=
  strBytes "aig 3 1 1 1 1 1 1\n6 0\n6\n6\n6\n" ++ varintLE 2 ++ varintLE 2

#guard runPairCheck19 seq7C0Gold seq6Impl seq1Rmap [] == some 20#64
#guard runPairCheck19 seq7C1Gold seq6Impl seq1Rmap [] == some 0#64
#guard runPairCheck19 seq6Gold seq7C1Gold seq1Rmap [] == some 0#64

-- 8-field (B=1, C=0, J=2 with justice sizes [1, 2])
private def seq8J2Gold : List UInt8 :=
  strBytes "aig 3 1 1 1 1 1 0 2\n6 0\n6\n6\n1\n2\n6\n2\n6\n" ++ varintLE 2 ++ varintLE 2

#guard
  match runReducer19 seq8J2Gold seq6Impl seq1Rmap,
      expected19Cec2 seq8J2Gold seq6Impl seq1Rmap with
  | some (len, bs), some exp => len.toNat == exp.length && bs == exp
  | _, _ => false

#guard runPairCheck19 seq8J2Gold seq6Impl seq1Rmap [] == some 20#64

-- 9-field (0 0 0 0, B/J/F != 0 accept, C=1 reject) + 10-field reject
private def hdr9ZeroGold : List UInt8 :=
  strBytes "aig 2 1 0 1 1 0 0 0 0\n4\n" ++ varintLE 2 ++ varintLE 0
private def hdr9ZeroImpl : List UInt8 :=
  strBytes "aig 1 1 0 1 0 0 0 0 0\n2\n"
private def seq9C1Gold : List UInt8 :=
  strBytes "aig 3 1 1 1 1 0 1 0 0\n6 0\n6\n6\n" ++ varintLE 2 ++ varintLE 2
private def hdr10Bad : List UInt8 :=
  strBytes "aig 2 1 0 1 1 0 0 0 0 0\n4\n" ++ varintLE 2 ++ varintLE 0

#guard runPairCheck19 hdr9ZeroGold hdr9ZeroImpl [] [] == some 20#64
#guard runPairCheck19 bjfGoldBs bjfImplBs seq19RmapBs [] == some 20#64
#guard runPairCheck19 seq9C1Gold bjfImplBs seq19RmapBs [] == some 0#64
#guard runPairCheck19 hdr10Bad hdr9ZeroImpl [] [] == some 0#64

-- 9-field non-equivalent pair with CEX hints -> 10#64
private def ne9Gold : List UInt8 :=
  strBytes "aig 3 2 0 1 1 0 0 0 0\n6\n" ++ varintLE 2 ++ varintLE 2
private def ne9Impl : List UInt8 :=
  strBytes "aig 3 2 0 1 1 0 0 0 0\n7\n" ++ varintLE 2 ++ varintLE 2
private def neCexHints : List UInt8 := mkCeh2Hints [(5, [1, 0])]

#guard runPairCheck19 ne9Gold ne9Impl [] neCexHints == some 10#64

/-! ## 4. `ResetCompat` Positive & Negative Tests -/

private def rst0Gold : List UInt8 :=
  strBytes "aig 2 1 1 1 0 0 0 0 0\n4 0\n4\n"
private def rst1Impl : List UInt8 :=
  strBytes "aig 2 1 1 1 0 0 0 0 0\n4 1\n5\n"
private def rstUndefGold : List UInt8 :=
  strBytes "aig 2 1 1 1 0 0 0 0 0\n4 4\n4\n"
private def rstUndefImpl : List UInt8 :=
  strBytes "aig 2 1 1 1 0 0 0 0 0\n4 4\n5\n"

private def invRmap1 : List UInt8 := mkRMap1 [1] []

-- Gold rst=0 vs Impl rst=1 with inv=true -> 20#64; with inv=false -> 0#64
#guard runPairCheck19 rst0Gold rst1Impl invRmap1 [] == some 20#64
#guard runPairCheck19 rstGoldBs rstImplBs seq19RmapBs [] == some 0#64
-- Gold rst=undef with goldBit -> 0#64
#guard runPairCheck19 rstUndefGold rst0Gold seq1Rmap [] == some 0#64

-- constVal(0) vs impl rst=0 -> 20#64; impl rst=1 -> 0#64; impl rst=undef -> 0#64
private def const0Gold : List UInt8 :=
  strBytes "aig 1 1 0 1 0 0 0 0 0\n0\n"
private def const0ImplR0 : List UInt8 :=
  strBytes "aig 2 1 1 1 0 0 0 0 0\n0 0\n0\n"
private def const0ImplR1 : List UInt8 :=
  strBytes "aig 2 1 1 1 0 0 0 0 0\n0 1\n0\n"
private def const0ImplRU : List UInt8 :=
  strBytes "aig 2 1 1 1 0 0 0 0 0\n0 4\n0\n"
private def rmapConst0 : List UInt8 := mkRMap1 [0xFFFFFFFE] []
private def rmapFree : List UInt8 := mkRMap1 [0xFFFFFFFF] []

#guard runPairCheck19 const0Gold const0ImplR0 rmapConst0 [] == some 20#64
#guard runPairCheck19 const0Gold const0ImplR1 rmapConst0 [] == some 0#64
#guard runPairCheck19 const0Gold const0ImplRU rmapConst0 [] == some 0#64

-- free entry accepts arbitrary impl reset (1 or undef) when combinational outputs agree
#guard runPairCheck19 const0Gold const0ImplR1 rmapFree [] == some 20#64
#guard runPairCheck19 const0Gold const0ImplRU rmapFree [] == some 20#64
#guard runPairCheck19 rst0Gold rstUndefImpl rmapFree [] == some 0#64

/-! ## 5. Instantiated `TraceEquiv` Witness & Axiom Hygiene -/

private theorem eval_bjf_6_10 (ρ : Nat → Bool) :
    ({ A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] } : Aig).evalLit ρ 6 =
    ({ A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] } : Aig).evalLit ρ 10 := by
  dsimp only [Aig.evalLit, Aig.evalNode, Aig.evalNodes, Aig.initVals]
  rw [show (Array.ofFn (n := 2 + 1) fun (i : Fin (2 + 1)) =>
      if i.val == 0 then false else ρ i.val) = #[false, ρ 1, ρ 2] by
    ext i _ _
    · rfl
    · rcases i with _ | _ | _ | i <;> first | rfl | omega]
  cases ρ 1 <;> cases ρ 2 <;> decide

private theorem bjf_miter_equiv :
    MiterEquiv
      ({ orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }
       , outs := [(6, 10), (6, 10)] } : CecProb).toMiter := by
  intro ρ q hq
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact eval_bjf_6_10 ρ

/-- Non-vacuous AIGER 1.9 (`B/J/F ≠ 0`, `ResetCompat`) sequential `TraceEquiv` theorem
instantiated via `fd19_stepMiter_buf_implies_traceEquiv`. -/
private theorem bjf19_te :
    TraceEquiv (bjfGold19.base.toSeqCircuit seq19Rmap.piConsts)
      (bjfImpl19.base.toSeqCircuit seq19Rmap.piConsts) rfl rfl
      (seq19Rmap.toRegCorr 1 1 (parseRMap_wf seq19Rmap_parse)).Rel := by
  have hProb :
      buildStepMiterProb bjfGold19.base bjfImpl19.base seq19Rmap =
        some { orig := { A := 2, nodes := #[(2, 4), (2, 4), (8, 8)] }
             , outs := [(6, 10), (6, 10)] } := by
    t_kernel_rfl
  have hProbWf :=
    buildStepMiterProb_wf (parseAiger19_wf bjfGold_parse).base_wf
      (parseAiger19_wf bjfImpl_parse).base_wf (parseRMap_wf seq19Rmap_parse) hProb
  exact fd19_stepMiter_buf_implies_traceEquiv bjfGold_parse bjfImpl_parse seq19Rmap_parse hProb
    rfl (parseCecProb_encodeCecProbOf hProbWf) bjf_miter_equiv rfl rfl

/-- info:
'_private.LeanQbeTest.T.CecFrontDoor19Test.0.LeanQbeTest.T.CecFrontDoor19Test.bjf19_te'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bjf19_te
/-- info:
'LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full.cecFd19Reducer_moduleOk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cecFd19Reducer_moduleOk
/-- info: 'LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full.cecFd19Pair_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cecFd19Pair_moduleOk
/-- info:
'LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full.cec_build_aiger19_step_miter_implies_traceEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cec_build_aiger19_step_miter_implies_traceEquiv
/-- info:
'LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full.cec_check_aiger19_pair_implies_traceEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cec_check_aiger19_pair_implies_traceEquiv
/-- info: 'LeanQbe.T.Examples.Cec.FrontDoor19.Link.cecFd19Linked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cecFd19Linked_moduleOk
/-- info:
'LeanQbe.T.Examples.Cec.FrontDoor19.Link.cec_check_aiger19_pair_linked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cec_check_aiger19_pair_linked_sound
/-- info:
'LeanQbe.T.Examples.Cec.FrontDoor19.Link.cec_check_aiger19_pair_comb_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cec_check_aiger19_pair_comb_sound
/-- info:
'LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv.cec_fd19_hdr9_accept_nv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cec_fd19_hdr9_accept_nv
/-- info:
'LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv.cec_fd19_bjf_accept_nv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cec_fd19_bjf_accept_nv
/-- info:
'LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv.cec_fd19_rst_mismatch_reject_nv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cec_fd19_rst_mismatch_reject_nv

end LeanQbeTest.T.CecFrontDoor19Test
