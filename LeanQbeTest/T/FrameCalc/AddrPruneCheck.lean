module

import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.Examples.Kissat.Proofs.Heap
import LeanQbe.T.Examples.Kissat.Proofs.Arena
import LeanQbe.T.Examples.Cec.Proofs.ConeSat
import LeanQbe.T.Examples.Arisca.Proofs.Driver
import LeanQbe.T.Native.Std3Guard

/-!
# `framecalc.addr.pruneCheck` Corpus Sweep Gate (`LeanQbeTest.T.FrameCalc.AddrPruneCheck`)

Exercises `framecalc.addr.prune true` with `framecalc.addr.pruneCheck true` across multi-atom
spatial framing problems modeled on Kissat `Heap`/`Arena`, Cec `ConeSat`, and Arisca `Driver`
(including record-update aliases, mixed `array`/`bytes`/`cell` heaps, and `bytesMerge`),
asserting `0` false prunes.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.addr.prune true
set_option framecalc.addr.pruneCheck true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCAddrPruneCheck

#eval show Lean.Elab.Command.CommandElabM Unit from do
  FC.resetAddrStats

section KissatHeapArena

open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Arena

theorem kissat_heap_prune_check (p : BitVec 64) (h : FullHdr)
    (hp ps sc : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (i : BitVec 32) (hi : i.toNat < hp.length)
    (hm : (HeapMem p h hp ps (sc.map (·.setWidth 64)) ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (h.heap + BitVec.ofNat 64 (4 * i.toNat)) v ⋆ F) m := by
  unfold HeapMem at hm
  framecalc using hm

theorem kissat_arena_prune_check (h : FullHdr) (ar : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (cref : BitVec 64)
    (h1 : cref.toNat + 2 < ar.length)
    (hm : (array (t := i32) h.arena ar ⋆ cell64 (h.arena + 16#64) 0#64 ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (h.arena + BitVec.ofNat 64 (4 * (cref.toNat + 2))) v ⋆ F) m := by
  framecalc using hm

end KissatHeapArena

section CecConeSat

open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat

theorem cec_conesat_prune_check (s s1 : CecCtxState) (newW : List (BitVec 32))
    (n2l l2n cone lits : List (BitVec 32)) (dimBs hintsBs : List UInt8)
    (sub : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hs1 : s1 = { s with hints_pos := s1.hints_pos })
    (hi : 3 < lits.length)
    (hm : (array (t := i32) s.work_base newW ⋆
      array (t := i32) s.new_aig n2l ⋆
      array (t := i32) s.node_to_local l2n ⋆
      array (t := i32) s.local_to_node cone ⋆
      array (t := i32) s.lits_buf lits ⋆
      bytes s.dimacs_buf dimBs ⋆
      array (t := i32) s.subst sub ⋆
      bytes s.hints_ptr hintsBs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (s1.lits_buf + 12#64) v ⋆ F) m := by
  framecalc using hm

theorem cec_bytes_merge_prune_check (a b c : BitVec 64) (bs1 bs2 bs3 : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h1 : bs1.length = 4) (h2 : bs2.length = 4) (_h3 : bs3.length = 8)
    (hm : (bytes a bs1 ⋆ bytes (a + 4#64) bs2 ⋆ bytes b bs3 ⋆ bytes c bs3 ⋆ R) m) :
    ∃ (ys : List UInt8) (F : Mem 64 → Prop), (bytes a ys ⋆ F) m ∧ ys.length = 8 := by
  framecalc using hm

end CecConeSat

section AriscaDriver

open LeanQbe.T.Examples.Arisca.Spec

theorem arisca_driver_prune_check (s s1 : ArCtxState)
    (ro rn pa rm rp : List (BitVec 32)) (rl rh : List (BitVec 64))
    (artBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hs1 : s1 = { s with pos := s1.pos })
    (hi : 5 < rn.length)
    (hm : (bytes s.art artBs ⋆
      array (t := i32) s.rule_off ro ⋆
      array (t := i32) s.rule_n rn ⋆
      array (t := i32) s.partner pa ⋆
      array (t := i32) s.rs_m rm ⋆
      array64 s.rs_l rl ⋆
      array64 s.rs_h rh ⋆
      array (t := i32) s.rs_pool rp ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (s1.rule_n + 20#64) v ⋆ F) m := by
  framecalc using hm

end AriscaDriver

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let st ← FC.getAddrStats
  Lean.logInfo m!"AddrPruneCheck summary: cands={st.candidates} pruned={st.candidatesPruned} \
    solver={st.totalSolverCalls} falsePrunes={st.pruneFalsePrunes}"
  if st.pruneFalsePrunes != 0 then
    throwError "AddrPruneCheck FAILED: {st.pruneFalsePrunes} false prune(s) detected!"


#assert_std3 kissat_heap_prune_check
#assert_std3 kissat_arena_prune_check
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``cec_conesat_prune_check, ``cec_bytes_merge_prune_check, ``arisca_driver_prune_check]

end FCAddrPruneCheck
