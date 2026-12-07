/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_equiv_art_cut_aux
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_pairs
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_build_cone
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_aux
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_aux_olits
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_targets
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_commit
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP Proof of `cec_check_equiv_art_cut_aux`
(`Proofs.ArtBridge.cec_check_equiv_art_cut_aux`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Module
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver

/-- Untouched arena & caller frame slices carried verbatim across
`cec_check_equiv_art_cut_aux`. -/
private def artAuxConstMem (s : CecCtxState) (b : CecBufs) (probBs : List UInt8)
    (tgtsPad dimTail : List UInt8) (wLo wHi nCut nCone nAux : Nat) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  let tgtsBytes := ((wHi + 1) / 2) * 8
  let need := 32 + 8 * wHi + 8 * (wLo + wHi) + tgtsBytes + 8 * (1 + nCut + nCone + nAux)
  let tgtsPtr :=
    s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) + BitVec.ofNat 64 (8 * (wLo + wHi))
  array64 s.orig_aig b.origW ⋆
  bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
  array (t := i32) s.ht b.ht ⋆
  array64 s.out_pairs b.outW ⋆
  array (t := i32) s.lits_buf b.lits ⋆
  bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * wHi)) tgtsPad ⋆
  bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) dimTail ⋆
  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
  bytesMem s.prob_ptr probBs ⋆ R

/-- Working heap invariant carried across the helper calls in `cec_check_equiv_art_cut_aux`. -/
private def artAuxWorkMem (s s' : CecCtxState) (b : CecBufs) (d : CecHybDescState)
    (probBs hintsBs : List UInt8) (hdPtr memBase memCap aigP olitP : BitVec 64)
    (M I A O : BitVec 32) (sub n2l l2n cone pairs olit tgts : List (BitVec 32))
    (aig : List (BitVec 64)) (tgtsPad dimTail : List UInt8)
    (wLo wHi nCut nCone nAux : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cecCtxMem s.work_base s' ⋆ array64 s.new_aig b.newW ⋆
  array (t := i32) s.subst sub ⋆
  array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
  array (t := i32) s.cone_buf cone ⋆
  arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
  array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
  array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi)) olit ⋆
  array (t := i32)
    (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
      BitVec.ofNat 64 (8 * (wLo + wHi))) tgts ⋆
  array64
    (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
      BitVec.ofNat 64 (8 * (wLo + wHi)) + BitVec.ofNat 64 (((wHi + 1) / 2) * 8)) aig ⋆
  bytesMem s.hints_ptr hintsBs ⋆
  cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
  artAuxConstMem s b probBs tgtsPad dimTail wLo wHi nCut nCone nAux R

private theorem wp_hint_u32_aux {Γ : Env}
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {E R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (K : Tup Val [.bool, i32] → Expr Val Cont [.bool])
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ E ⋆ R) m)
    (hFail : (cecFullMem s b probBs hintsBs ⋆ E ⋆ R) m →
      wp Γ Q X (K (false, 0#32, ())) m)
    (hOk : ∀ v s' m',
      { s with hints_pos := s'.hints_pos } = s' →
      CecExecInv s' b probBs hintsBs orig ng outs →
      (cecFullMem s' b probBs hintsBs ⋆ E ⋆ R) m' →
      wp Γ Q X (K (true, v, ())) m') :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
        "cec_hint_u32" (Arg.var cxPtr, ()) K) m := by
  have hhints := hex.2.2.2.2.1
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints
  apply wp_call_of_spec
  apply hHint
  simp only [vals, Arg.val]
  refine ⟨s, hintsBs,
    array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
      array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
      array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
      bytesMem s.dimacs_buf b.dimBs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
      bytesMem s.prob_ptr probBs ⋆ E ⋆ R,
    hhints.1, hhints.2.2, ?_, ?_⟩
  · unfold cecFullMem at hm
    rw [cecArenaMem_eq_initTables, ← hcx] at hm
    framecalc using hm
  · by_cases hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧
        4 ≤ s.hints_end.toNat - s.hints_pos.toNat
    · simp only [hrem]
      intro m' hm'
      let s' : CecCtxState := { s with hints_pos := s.hints_pos + 4#64 }
      have hstr' : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs :=
        streamReadable_advance hhints hrem.2
      have hex' := cecExecInv_after_hintsPos hex rfl (fun _ => hstr')
      have hmFull' : (cecFullMem s' b probBs hintsBs ⋆ E ⋆ R) m' := by
        unfold cecFullMem
        rw [cecArenaMem_eq_initTables]
        have hw' : s'.work_base = cxPtr := hcx.symm
        rw [hw']
        framecalc using hm'
      exact hOk _ s' m' rfl hex' hmFull'
    · simp only [hrem, ↓reduceIte]
      exact hFail hm

private theorem art_aux_exit_clean
    {s s' : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {hdPtr memBase memCap aigP olitP : BitVec 64} {M I A O : BitVec 32}
    {sub' n2l' l2n' cone' pairs olit tgts : List (BitVec 32)}
    {tgtsPad dimTail : List UInt8} {aig : List (BitVec 64)}
    {wLo wHi nCut nCone nAux : Nat} {R : Mem 64 → Prop}
    {Q : Tup Val [.bool] → Mem 64 → Prop} {m' : Mem 64}
    (ok : Bool)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hs' : s' = { s with hints_pos := s'.hints_pos })
    (hSub : SubstInv s' sub')
    (hOk : SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat)
    (hN2l : LocalClearInv s.new_cap.toNat n2l')
    (hl2nL : l2n'.length = s.new_cap.toNat)
    (hconeL : cone'.length = s.new_cap.toNat)
    (hStr : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs)
    (hne : ¬ hintsBs.isEmpty)
    (hpL : pairs.length = 2 * wHi) (hoL : olit.length = 2 * (wLo + wHi))
    (htL : tgts.length = wHi)
    (hpadL : tgtsPad.length = ((wHi + 1) / 2) * 8 - 4 * wHi)
    (haL : aig.length = 1 + nCut + nCone + nAux)
    (htailL : dimTail.length =
      s.dimacs_cap.toNat -
        (32 + 8 * wHi + 8 * (wLo + wHi) + ((wHi + 1) / 2) * 8 +
          8 * (1 + nCut + nCone + nAux)))
    (hneed : 32 + 8 * wHi + 8 * (wLo + wHi) + ((wHi + 1) / 2) * 8 +
        8 * (1 + nCut + nCone + nAux) ≤ s.dimacs_cap.toNat)
    (hm' : artAuxWorkMem s s' b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub' n2l' l2n' cone' pairs olit tgts aig tgtsPad dimTail wLo wHi nCut nCone nAux R m')
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) m',
      CecExecInv s' b' probBs hintsBs orig ng outs →
      s' = { s with hints_pos := s'.hints_pos } →
      (cecFullMem s' b' probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
      Q (ok, ()) m') :
    Q (ok, ()) m' := by
  unfold artAuxWorkMem artAuxConstMem at hm'
  dsimp only at hm'
  obtain ⟨dimBs', hdimL, hmJoin⟩ := dimBs_join_art_gen (descPtr := s.dimacs_buf)
    (aigP := aigP) (olitP := olitP) (M := M) (I := I) (A := A) (O := O) (m := m')
    (wPairs := wHi) (wOlit := wLo + wHi) (nAig := 1 + nCut + nCone + nAux)
    hpL hoL htL hpadL haL htailL hneed
    (R := cecCtxMem s.work_base s' ⋆ array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆
      array (t := i32) s.subst sub' ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
      array (t := i32) s.node_to_local n2l' ⋆ array (t := i32) s.local_to_node l2n' ⋆
      array (t := i32) s.cone_buf cone' ⋆ array (t := i32) s.lits_buf b.lits ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
      bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R)
    (by dsimp only; framecalc using hm')
  have hex' := cecExecInv_after_art_cut hex hs' hSub hOk hN2l hl2nL hconeL hdimL hStr hne
  refine hQ ok s' { b with sub := sub', n2l := n2l', l2n := l2n', cone := cone', dimBs := dimBs' }
    m' hex' hs' ?_
  unfold cecFullMem cecArenaMem
  rw [hs']
  framecalc using hmJoin

private theorem wp_aux_read_pairs_step {Γ : Env}
    (hReadPairs : Γ.Has "cec_art_read_pairs" cecArtReadPairsSpec)
    {cxPtr pairsArg : BitVec 64} {wHi : BitVec 32} {wLo nCut nCone nAux : Nat}
    {s s5 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs0 olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs50 : s5 = { s with hints_pos := s5.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (hstr5 : StreamReadable s5.hints_ptr s5.hints_pos s5.hints_end hintsBs)
    (hp0L : pairs0.length = 2 * wHi.toNat)
    (hm : artAuxWorkMem s s5 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs0 olit tgts aig tgtsPad dimTail wLo wHi.toNat nCut nCone nAux R m)
    (hCont : ∀ okP cnt s6 pairs1 m6,
      s6 = { s with hints_pos := s6.hints_pos } →
      StreamReadable s6.hints_ptr s6.hints_pos s6.hints_end hintsBs →
      pairs1.length = 2 * wHi.toNat →
      (okP = true →
        ∀ j, j < 2 * wHi.toNat → ∃ l, pairs1[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat) →
      artAuxWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs1 olit tgts aig tgtsPad dimTail wLo wHi.toNat nCut nCone nAux R m6 →
      wp Γ Q X (K (okP, cnt, ())) m6) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i32]) (bs := [.bool, i32])
        "cec_art_read_pairs" (Arg.var cxPtr, Arg.var pairsArg, Arg.var wHi, ()) K) m := by
  apply wp_call_of_spec; apply hReadPairs; simp only [vals, Arg.val]
  refine ⟨s5, pairs0, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
          BitVec.ofNat 64 (8 * (wLo + wHi.toNat))) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
          BitVec.ofNat 64 (8 * (wLo + wHi.toNat)) +
          BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artAuxConstMem s b probBs tgtsPad dimTail wLo wHi.toNat nCut nCone nAux R,
    hstr5, hp0L, ?_, ?_⟩
  · unfold artAuxWorkMem at hm
    rw [hcx, hpArg, show s5.hints_ptr = s.hints_ptr by rw [hs50]]
    framecalc using hm
  · intro okP cnt s6 pairs1 m6 hs6 hstr6 hp1L hokP hm6
    have hs60 : s6 = { s with hints_pos := s6.hints_pos } := by rw [hs6, hs50]
    refine hCont okP cnt s6 pairs1 m6 hs60 hstr6 (by rw [hp1L, hp0L]) ?_ ?_
    · intro hok j hj
      obtain ⟨_, _, _, hbd⟩ := hokP hok
      obtain ⟨l, hpl, hlt⟩ := hbd j hj
      exact ⟨l, hpl, by rw [show s5.new_len = s.new_len by rw [hs50]] at hlt; exact hlt⟩
    · unfold artAuxWorkMem
      rw [hcx, hpArg, show s5.hints_ptr = s.hints_ptr by rw [hs50]] at hm6
      framecalc using hm6

private theorem wp_aux_map_cut_step {Γ : Env}
    (hMapCut : Γ.Has "cec_art_map_cut" cecArtMapCutSpec)
    {cxPtr : BitVec 64} {nCut : BitVec 32} {wLo wHi nCone nAux : Nat}
    {s s6 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs60 : s6 = { s with hints_pos := s6.hints_pos })
    (hnew1 : 1 ≤ s.new_len.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hn2lClr : LocalClearInv s.new_cap.toNat n2l) (hl2nL : l2n.length = s.new_cap.toNat)
    (hstr6 : StreamReadable s6.hints_ptr s6.hints_pos s6.hints_end hintsBs)
    (hm : artAuxWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail wLo wHi nCut.toNat nCone nAux R m)
    (hCont : ∀ okM nv1 s7 n2l1 l2n1 m7,
      s7 = { s with hints_pos := s7.hints_pos } →
      StreamReadable s7.hints_ptr s7.hints_pos s7.hints_end hintsBs →
      l2n1.length = s.new_cap.toNat →
      (okM = true → CutMapInv s.new_len.toNat s.new_cap.toNat nCut.toNat nv1.toNat n2l1 l2n1) →
      (okM = false → LocalClearInv s.new_cap.toNat n2l1) →
      artAuxWorkMem s s7 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l1 l2n1 cone pairs olit tgts aig tgtsPad dimTail wLo wHi nCut.toNat nCone nAux R m7 →
      wp Γ Q X (K (okM, nv1, ())) m7) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [.bool, i32])
        "cec_art_map_cut" (Arg.var cxPtr, Arg.var nCut, ()) K) m := by
  have hnl6 : s6.new_len = s.new_len := by rw [hs60]
  have hnc6 : s6.new_cap = s.new_cap := by rw [hs60]
  apply wp_call_of_spec; apply hMapCut; simp only [vals, Arg.val]
  refine ⟨s6, n2l, l2n, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
          BitVec.ofNat 64 (8 * (wLo + wHi))) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
          BitVec.ofNat 64 (8 * (wLo + wHi)) + BitVec.ofNat 64 (((wHi + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artAuxConstMem s b probBs tgtsPad dimTail wLo wHi nCut.toNat nCone nAux R,
    by rw [hnl6]; exact hnew1, by rw [hnl6, hnc6]; exact hnewLeCap,
    by rw [hnc6]; exact hn2lClr, by rw [hnc6]; exact hl2nL, hstr6, ?_, ?_⟩
  · unfold artAuxWorkMem at hm
    rw [hcx, show s6.node_to_local = s.node_to_local by rw [hs60],
      show s6.local_to_node = s.local_to_node by rw [hs60],
      show s6.hints_ptr = s.hints_ptr by rw [hs60]]
    framecalc using hm
  · intro okM nv1 s7 n2l1 l2n1 m7 hs7 hstr7 hl2n1L hokM hfailM hm7
    have hs70 : s7 = { s with hints_pos := s7.hints_pos } := by rw [hs7, hs60]
    rw [hnc6] at hl2n1L
    refine hCont okM nv1 s7 n2l1 l2n1 m7 hs70 hstr7 hl2n1L
      (fun h => by have := hokM h; rwa [hnl6, hnc6] at this)
      (fun h => by have := hfailM h; rwa [hnc6] at this) ?_
    unfold artAuxWorkMem
    rw [hcx, show s6.node_to_local = s.node_to_local by rw [hs60],
      show s6.local_to_node = s.local_to_node by rw [hs60],
      show s6.hints_ptr = s.hints_ptr by rw [hs60]] at hm7
    framecalc using hm7

private theorem wp_aux_read_cone_step {Γ : Env}
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    {cxPtr : BitVec 64} {nCone : BitVec 32} {wLo wHi nCut nAux : Nat}
    {s s7 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs70 : s7 = { s with hints_pos := s7.hints_pos })
    (hstr7 : StreamReadable s7.hints_ptr s7.hints_pos s7.hints_end hintsBs)
    (hconeL : cone.length = s.new_cap.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hm : artAuxWorkMem s s7 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail wLo wHi nCut nCone.toNat nAux R m)
    (hCont : ∀ okR s8 cone1 m8,
      s8 = { s with hints_pos := s8.hints_pos } →
      StreamReadable s8.hints_ptr s8.hints_pos s8.hints_end hintsBs →
      cone1.length = s.new_cap.toNat →
      (okR = true → ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone1) →
      artAuxWorkMem s s8 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone1 pairs olit tgts aig tgtsPad dimTail wLo wHi nCut nCone.toNat nAux R m8 →
      wp Γ Q X (K (okR, ())) m8) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [.bool])
        "cec_read_cone" (Arg.var cxPtr, Arg.var nCone, ()) K) m := by
  apply wp_call_of_spec; apply hReadCone; simp only [vals, Arg.val]
  refine ⟨s7, hintsBs, cone,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
          BitVec.ofNat 64 (8 * (wLo + wHi))) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
          BitVec.ofNat 64 (8 * (wLo + wHi)) + BitVec.ofNat 64 (((wHi + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artAuxConstMem s b probBs tgtsPad dimTail wLo wHi nCut nCone.toNat nAux R,
    hstr7, by rw [show s7.new_len = s.new_len by rw [hs70], hconeL]; exact hnewLeCap, ?_, ?_⟩
  · unfold artAuxWorkMem at hm
    rw [hcx, show s7.cone_buf = s.cone_buf by rw [hs70],
      show s7.hints_ptr = s.hints_ptr by rw [hs70]]
    framecalc using hm
  · intro okR s8 cone1 m8 hm8 hcone1L hokR hfailR
    have hcases : s8 = { s with hints_pos := s8.hints_pos } ∧
        StreamReadable s8.hints_ptr s8.hints_pos s8.hints_end hintsBs := by
      cases okR
      · obtain ⟨hs8, hge, hle⟩ := hfailR rfl
        exact ⟨by rw [← hs8, hs70], by rw [← hs8]; exact ⟨hge, hle, hstr7.2.2⟩⟩
      · obtain ⟨hpos8, hs8, hrcOk⟩ := hokR rfl
        refine ⟨by rw [← hs8, hs70], ?_⟩
        rw [← hs8]; dsimp only
        have h4nc : 4 * nCone.toNat ≤ s7.hints_end.toNat - s7.hints_pos.toNat := by
          have := hrcOk.2.1; have := hstr7.1; have := hstr7.2.2; omega
        rw [hpos8]; exact streamReadable_advance hstr7 h4nc
    refine hCont okR s8 cone1 m8 hcases.1 hcases.2 (hcone1L.trans hconeL) ?_ ?_
    · intro hok
      obtain ⟨_, _, hrcOk⟩ := hokR hok
      have hcb := hrcOk.2.2.1
      rwa [show s7.n_pi = s.n_pi by rw [hs70], show s7.new_len = s.new_len by rw [hs70]] at hcb
    · unfold artAuxWorkMem
      rw [hcx, show s7.cone_buf = s.cone_buf by rw [hs70],
        show s7.hints_ptr = s.hints_ptr by rw [hs70]] at hm8
      framecalc using hm8

private theorem wp_aux_clear_local_step {Γ : Env}
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    {cxPtr : BitVec 64} {nv : BitVec 32} {wLo wHi nCut nCone nAux : Nat}
    {s s' : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs' : s' = { s with hints_pos := s'.hints_pos })
    (hpm : ConePartialMap s.new_len.toNat s.new_cap.toNat nv.toNat n2l l2n)
    (hm : artAuxWorkMem s s' b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail wLo wHi nCut nCone nAux R m)
    (hCont : ∀ n2l' m',
      LocalClearInv s.new_cap.toNat n2l' →
      artAuxWorkMem s s' b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l' l2n cone pairs olit tgts aig tgtsPad dimTail wLo wHi nCut nCone nAux R m' →
      wp Γ Q X (K ()) m') :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [])
        "cec_clear_local" (Arg.var cxPtr, Arg.var nv, ()) K) m := by
  apply wp_call_of_spec; apply hClear; simp only [vals, Arg.val]
  refine ⟨s', n2l, l2n,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
          BitVec.ofNat 64 (8 * (wLo + wHi))) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
          BitVec.ofNat 64 (8 * (wLo + wHi)) + BitVec.ofNat 64 (((wHi + 1) / 2) * 8)) aig ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artAuxConstMem s b probBs tgtsPad dimTail wLo wHi nCut nCone nAux R,
    by rw [show s'.new_len = s.new_len by rw [hs'],
      show s'.new_cap = s.new_cap by rw [hs']]; exact hpm, ?_, ?_⟩
  · unfold artAuxWorkMem at hm
    rw [hcx, show s'.node_to_local = s.node_to_local by rw [hs'],
      show s'.local_to_node = s.local_to_node by rw [hs']]
    framecalc using hm
  · intro n2l' m' hclr hm'
    rw [show s'.new_cap = s.new_cap by rw [hs']] at hclr
    refine hCont n2l' m' hclr ?_
    unfold artAuxWorkMem
    rw [hcx, show s'.node_to_local = s.node_to_local by rw [hs'],
      show s'.local_to_node = s.local_to_node by rw [hs']] at hm'
    framecalc using hm'

private theorem wp_aux_build_cone_step {Γ : Env}
    (hBuildCone : Γ.Has "cec_art_build_cone" cecArtBuildConeSpec)
    {cxPtr aigArg : BitVec 64} {nCone nv1 : BitVec 32} {wLo wHi nCut nAux : Nat}
    {s s8 : CecCtxState} {b : CecBufs} {d : CecHybDescState} {ng : Aig}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig0 : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs80 : s8 = { s with hints_pos := s8.hints_pos })
    (haigArg : aigArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
        BitVec.ofNat 64 (8 * (wLo + wHi)) + BitVec.ofNat 64 (((wHi + 1) / 2) * 8))
    (hnew : NewAigInv s b.newW ng)
    (hconeOk : ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone)
    (hcm : CutMapInv s.new_len.toNat s.new_cap.toNat nCut nv1.toNat n2l l2n)
    (ha0L : aig0.length = 1 + nCut + nCone.toNat + nAux)
    (hm : artAuxWorkMem s s8 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig0 tgtsPad dimTail wLo wHi nCut nCone.toNat nAux R m)
    (hCont : ∀ okB nv2 n2l2 l2n2 aig1 m9,
      l2n2.length = s.new_cap.toNat → aig1.length = 1 + nCut + nCone.toNat + nAux →
      (okB = true →
        CutConeInv s ng nCut nCone.toNat nv2.toNat n2l2 l2n2
          (aig1.take (1 + nCut + nCone.toNat))) →
      (okB = false → LocalClearInv s.new_cap.toNat n2l2) →
      artAuxWorkMem s s8 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l2 l2n2 cone pairs olit tgts aig1 tgtsPad dimTail
        wLo wHi nCut nCone.toNat nAux R m9 →
      wp Γ Q X (K (okB, nv2, ())) m9) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i32, i32]) (bs := [.bool, i32])
        "cec_art_build_cone" (Arg.var cxPtr, Arg.var aigArg, Arg.var nCone, Arg.var nv1, ()) K)
      m := by
  have hnl8 : s8.new_len = s.new_len := by rw [hs80]
  have hnc8 : s8.new_cap = s.new_cap := by rw [hs80]
  let aigPre := aig0.take (1 + nCut + nCone.toNat)
  let aigSuf := aig0.drop (1 + nCut + nCone.toNat)
  have haigPreL : aigPre.length = 1 + nCut + nCone.toNat := by simp [aigPre, ha0L]
  have haigSufL : aigSuf.length = nAux := by simp [aigSuf, ha0L]
  have haigSufPtr : aigArg + BitVec.ofNat 64 (8 * (1 + nCut + nCone.toNat)) =
      aigArg + BitVec.ofNat 64 (8 * aigPre.length) := by
    rw [haigPreL]
  have hsp : array64 aigArg aig0 =
      (array64 aigArg aigPre ⋆
        array64 (aigArg + BitVec.ofNat 64 (8 * aigPre.length)) aigSuf) := by
    rw [← array64_append]
    simp [aigPre, aigSuf]
  apply wp_call_of_spec; apply hBuildCone; simp only [vals, Arg.val]
  refine ⟨s8, b.newW, aigPre, n2l, l2n, cone, ng, nCut,
    array64 (aigArg + BitVec.ofNat 64 (8 * aigPre.length)) aigSuf ⋆
      array (t := i32) s.subst sub ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
          BitVec.ofNat 64 (8 * (wLo + wHi))) tgts ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artAuxConstMem s b probBs tgtsPad dimTail wLo wHi nCut nCone.toNat nAux R,
    by rw [hs80]; exact hnew,
    by rw [show s8.n_pi = s.n_pi by rw [hs80], hnl8]; exact hconeOk,
    by rw [hnl8, hnc8]; exact hcm, by rw [haigPreL, hcm.1], ?_, ?_⟩
  · unfold artAuxWorkMem at hm
    rw [hcx, show s8.new_aig = s.new_aig by rw [hs80],
      show s8.node_to_local = s.node_to_local by rw [hs80],
      show s8.local_to_node = s.local_to_node by rw [hs80],
      show s8.cone_buf = s.cone_buf by rw [hs80]]
    rw [← haigArg, hsp] at hm
    framecalc using hm
  · intro okB nv2 n2l2 l2n2 aigPre' m9 hl2n2L haigPre'L hokB hfailB hm9
    rw [hnc8] at hl2n2L
    let aig1 := aigPre' ++ aigSuf
    have haig1L : aig1.length = 1 + nCut + nCone.toNat + nAux := by
      simp [aig1, haigPre'L, haigPreL, haigSufL]
    have htake1 : aig1.take (1 + nCut + nCone.toNat) = aigPre' := by
      simp [aig1, List.take_left', haigPre'L, haigPreL]
    have hjoin : (array64 aigArg aigPre' ⋆
        array64 (aigArg + BitVec.ofNat 64 (8 * aigPre.length)) aigSuf) =
        array64 aigArg aig1 := by
      rw [← haigPre'L, ← array64_append]
    refine hCont okB nv2 n2l2 l2n2 aig1 m9 hl2n2L haig1L
      (fun h => by rw [htake1]; have := hokB h; rw [hs80] at this; exact this)
      (fun h => by have := hfailB h; rwa [hnc8] at this) ?_
    unfold artAuxWorkMem
    rw [hcx, show s8.new_aig = s.new_aig by rw [hs80],
      show s8.node_to_local = s.node_to_local by rw [hs80],
      show s8.local_to_node = s.local_to_node by rw [hs80],
      show s8.cone_buf = s.cone_buf by rw [hs80]] at hm9
    rw [← haigArg, ← hjoin]
    framecalc using hm9

private theorem wp_aux_read_aux_step {Γ : Env}
    (hReadAux : Γ.Has "cec_art_read_aux" cecArtReadAuxSpec)
    {cxPtr aigArg : BitVec 64} {nAux nv2 : BitVec 32} {wLo wHi nCut nCone : Nat}
    {s s8 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig1 : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs80 : s8 = { s with hints_pos := s8.hints_pos })
    (haigArg : aigArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
        BitVec.ofNat 64 (8 * (wLo + wHi)) + BitVec.ofNat 64 (((wHi + 1) / 2) * 8))
    (hstr8 : StreamReadable s8.hints_ptr s8.hints_pos s8.hints_end hintsBs)
    (_hnv2 : nv2.toNat = 1 + nCut + nCone)
    (ha1L : aig1.length = nv2.toNat + nAux.toNat)
    (hbd31 : nv2.toNat + nAux.toNat < 2 ^ 31)
    (hm : artAuxWorkMem s s8 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig1 tgtsPad dimTail
      wLo wHi nCut nCone nAux.toNat R m)
    (hCont : ∀ okA nvTot s9 aig2 m10,
      s9 = { s with hints_pos := s9.hints_pos } →
      StreamReadable s9.hints_ptr s9.hints_pos s9.hints_end hintsBs →
      aig2.length = nv2.toNat + nAux.toNat →
      (okA = true →
        nvTot.toNat = nv2.toNat + nAux.toNat ∧
        aig2.take nv2.toNat = aig1.take nv2.toNat ∧
        ∀ j, j < nAux.toNat →
          let g := decodeGate64 (aig2[nv2.toNat + j]?.getD 0#64)
          (g.1 >>> 1).toNat < nv2.toNat + j ∧
          (g.2 >>> 1).toNat < nv2.toNat + j) →
      artAuxWorkMem s s9 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs olit tgts aig2 tgtsPad dimTail
        wLo wHi nCut nCone nAux.toNat R m10 →
      wp Γ Q X (K (okA, nvTot, ())) m10) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i32, i32]) (bs := [.bool, i32])
        "cec_art_read_aux" (Arg.var cxPtr, Arg.var aigArg, Arg.var nAux, Arg.var nv2, ()) K)
      m := by
  apply wp_call_of_spec; apply hReadAux; simp only [vals, Arg.val]
  refine ⟨s8, aig1, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
          BitVec.ofNat 64 (8 * (wLo + wHi))) tgts ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artAuxConstMem s b probBs tgtsPad dimTail wLo wHi nCut nCone nAux.toNat R,
    hstr8, ha1L, hbd31, ?_, ?_⟩
  · unfold artAuxWorkMem at hm
    rw [hcx, show s8.hints_ptr = s.hints_ptr by rw [hs80], haigArg]
    framecalc using hm
  · intro okA nvTot s9 aig2 m10 hs9 hstr9 ha2L hokA hm10
    have hs90 : s9 = { s with hints_pos := s9.hints_pos } := by rw [hs9, hs80]
    refine hCont okA nvTot s9 aig2 m10 hs90 hstr9 (ha2L.trans ha1L) hokA ?_
    unfold artAuxWorkMem
    rw [hcx, show s8.hints_ptr = s.hints_ptr by rw [hs80], haigArg] at hm10
    framecalc using hm10

private theorem wp_aux_read_aux_olits_step {Γ : Env}
    (hReadOlits : Γ.Has "cec_art_read_aux_olits" cecArtReadAuxOlitsSpec)
    {cxPtr pairsArg olitArg : BitVec 64} {wLo wHi nvTot : BitVec 32} {nCut nCone nAux : Nat}
    {s s9 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit0 tgts : List (BitVec 32)}
    {aig2 : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs90 : s9 = { s with hints_pos := s9.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (hoArg : olitArg = s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat))
    (hwTot : wLo.toNat + wHi.toNat ≤ 128) (hwHi1 : 1 ≤ wHi.toNat)
    (hpL : pairs.length = 2 * wHi.toNat)
    (ho0L : olit0.length = 2 * (wLo.toNat + wHi.toNat))
    (hn2lL : n2l.length = s.new_cap.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hnewCapBd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (hpairsBd : ∀ j, j < 2 * wHi.toNat → ∃ l, pairs[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat)
    (hn2lBd : ∀ nd v, nd < s.new_cap.toNat → n2l[nd]? = some v → v ≠ cecNone32 →
      v.toNat < s.new_len.toNat)
    (hstr9 : StreamReadable s9.hints_ptr s9.hints_pos s9.hints_end hintsBs)
    (hm : artAuxWorkMem s s9 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit0 tgts aig2 tgtsPad dimTail
      wLo.toNat wHi.toNat nCut nCone nAux R m)
    (hCont : ∀ okOl s10 olit1 m11,
      s10 = { s with hints_pos := s10.hints_pos } →
      StreamReadable s10.hints_ptr s10.hints_pos s10.hints_end hintsBs →
      olit1.length = 2 * (wLo.toNat + wHi.toNat) →
      (okOl = true →
        (∀ j, j < wHi.toNat →
          ∃ l ol, pairs[j]? = some l ∧ olit1[wLo.toNat + j]? = some ol ∧
            CutLitMapped (n2lFun n2l) (UInt32.ofBitVec l) (UInt32.ofBitVec ol)) ∧
        (∀ j, j < wHi.toNat →
          ∃ r ol, pairs[wHi.toNat + j]? = some r ∧
            olit1[2 * wLo.toNat + wHi.toNat + j]? = some ol ∧
            CutLitMapped (n2lFun n2l) (UInt32.ofBitVec r) (UInt32.ofBitVec ol))) →
      artAuxWorkMem s s10 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs olit1 tgts aig2 tgtsPad dimTail
        wLo.toNat wHi.toNat nCut nCone nAux R m11 →
      wp Γ Q X (K (okOl, ())) m11) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32, i32, i32]) (bs := [.bool])
        "cec_art_read_aux_olits"
        (Arg.var cxPtr, Arg.var pairsArg, Arg.var olitArg,
          Arg.var wLo, Arg.var wHi, Arg.var nvTot, ()) K)
      m := by
  have hnl9 : s9.new_len = s.new_len := by rw [hs90]
  have hnc9 : s9.new_cap = s.new_cap := by rw [hs90]
  apply wp_call_of_spec; apply hReadOlits; simp only [vals, Arg.val]
  refine ⟨s9, n2l, pairs, olit0, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
          BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat))) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
          BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat)) +
          BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8)) aig2 ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artAuxConstMem s b probBs tgtsPad dimTail wLo.toNat wHi.toNat nCut nCone nAux R,
    hwTot, hwHi1, hpL, ho0L, by rw [hnc9]; exact hn2lL,
    by rw [hnl9, hnc9]; exact hnewLeCap, by rw [hnc9]; exact hnewCapBd,
    by rw [hnl9]; exact hpairsBd, by rw [hnl9, hnc9]; exact hn2lBd, hstr9, ?_, ?_⟩
  · unfold artAuxWorkMem at hm
    rw [hcx, show s9.node_to_local = s.node_to_local by rw [hs90],
      show s9.hints_ptr = s.hints_ptr by rw [hs90], hpArg, hoArg]
    framecalc using hm
  · intro okOl s10 olit1 m11 hs10 hstr10 ho1L hokOl hm11
    have hs100 : s10 = { s with hints_pos := s10.hints_pos } := by rw [hs10, hs90]
    refine hCont okOl s10 olit1 m11 hs100 hstr10 ho1L hokOl ?_
    unfold artAuxWorkMem
    rw [hcx, show s9.node_to_local = s.node_to_local by rw [hs90],
      show s9.hints_ptr = s.hints_ptr by rw [hs90], hpArg, hoArg] at hm11
    framecalc using hm11

private theorem wp_aux_read_targets_step {Γ : Env}
    (hReadTgts : Γ.Has "cec_art_read_targets" cecArtReadTargetsSpec)
    {cxPtr pairsArg tgtsArg : BitVec 64} {wHi : BitVec 32} {wLo nCut nCone nAux : Nat}
    {s s10 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts0 : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs100 : s10 = { s with hints_pos := s10.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (htArg : tgtsArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
        BitVec.ofNat 64 (8 * (wLo + wHi.toNat)))
    (hw128 : wHi.toNat ≤ 128) (hSub : SubstInv s sub)
    (hstr10 : StreamReadable s10.hints_ptr s10.hints_pos s10.hints_end hintsBs)
    (hpL : pairs.length = 2 * wHi.toNat) (ht0L : tgts0.length = wHi.toNat)
    (hm : artAuxWorkMem s s10 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts0 aig tgtsPad dimTail wLo wHi.toNat nCut nCone nAux R m)
    (hCont : ∀ okT s11 tgts1 m12,
      s11 = { s with hints_pos := s11.hints_pos } →
      StreamReadable s11.hints_ptr s11.hints_pos s11.hints_end hintsBs →
      tgts1.length = wHi.toNat →
      (okT = true → CutTargetsOk s sub pairs tgts1 wHi.toNat) →
      artAuxWorkMem s s11 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs olit tgts1 aig tgtsPad dimTail wLo wHi.toNat nCut nCone nAux R m12 →
      wp Γ Q X (K (okT, ())) m12) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32]) (bs := [.bool])
        "cec_art_read_targets"
        (Arg.var cxPtr, Arg.var pairsArg, Arg.var tgtsArg, Arg.var wHi, ()) K)
      m := by
  apply wp_call_of_spec; apply hReadTgts; simp only [vals, Arg.val]
  refine ⟨s10, sub, pairs, tgts0, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.node_to_local n2l ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat)) olit ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
          BitVec.ofNat 64 (8 * (wLo + wHi.toNat)) +
          BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artAuxConstMem s b probBs tgtsPad dimTail wLo wHi.toNat nCut nCone nAux R,
    hw128, by rw [hs100]; exact hSub, hstr10, hpL, ht0L, ?_, ?_⟩
  · unfold artAuxWorkMem at hm
    rw [hcx, show s10.subst = s.subst by rw [hs100],
      show s10.hints_ptr = s.hints_ptr by rw [hs100], hpArg, htArg]
    framecalc using hm
  · intro okT s11 tgts1 m12 hs11 hstr11 ht1L hokT hm12
    have hs110 : s11 = { s with hints_pos := s11.hints_pos } := by rw [hs11, hs100]
    refine hCont okT s11 tgts1 m12 hs110 hstr11 ht1L
      (fun h => by have := hokT h; rw [hs100] at this; exact this) ?_
    unfold artAuxWorkMem
    rw [hcx, show s10.subst = s.subst by rw [hs100],
      show s10.hints_ptr = s.hints_ptr by rw [hs100], hpArg, htArg] at hm12
    framecalc using hm12

private theorem wp_jnz_bool {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {b : Bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hf : b = false → wp Γ Q X f m) (ht : b = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.jnz (Arg.var b) t f) m :=
  ⟨ht, hf⟩

private theorem wp_ret_imm {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {v : Bool} {m : Mem 64} (h : Q (v, ()) m) :
    wp Γ Q X (Expr.ret (Arg.imm v, ())) m := by
  simpa only [wp, vals, Arg.val] using h

private theorem wp_aux_arisca_step {Γ : Env}
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec)
    {descArg vmArg fuelArg wpArg wcArg aigVal olitVal : BitVec 64} {modeArg : Arg Val i64}
    {wLo wHi nCut nCone nAux : BitVec 32} {s s11 : CecCtxState} {b : CecBufs}
    {d : CecHybDescState} {probBs hintsBs : List UInt8} {hdPtr memBase memCap : BitVec 64}
    {sub n2l l2n cone pairs olit tgts : List (BitVec 32)} {aig2 : List (BitVec 64)}
    {tgtsPad dimTail : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [i64] → Expr Val Cont [.bool]}
    (hdescArg : descArg = s.dimacs_buf) (hmodeArg : modeArg.val = 2#64)
    (hvmArg : vmArg = s.vm_ctx) (hfuelArg : fuelArg = s11.wasm_fuel)
    (hwpArg : wpArg = d.ar_work_ptr) (hwcArg : wcArg = d.ar_work_cap)
    (haigVal : aigVal =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
        BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat)) +
        BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8))
    (holitVal : olitVal = s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat))
    (hwTot : wLo.toNat + wHi.toNat ≤ 128)
    (ha2Bd : 1 + nCut.toNat + nCone.toNat + nAux.toNat < 2 ^ 31)
    (ha2L : aig2.length = 1 + nCut.toNat + nCone.toNat + nAux.toNat)
    (hoL : olit.length = 2 * (wLo.toNat + wHi.toNat))
    (hm : artAuxWorkMem s s11 b d probBs hintsBs hdPtr memBase memCap aigVal olitVal
      (nCut + nCone + nAux) nCut (nCone + nAux) (2#32 * (wLo + wHi))
      sub n2l l2n cone pairs olit tgts aig2 tgtsPad dimTail
      wLo.toNat wHi.toNat nCut.toNat nCone.toNat nAux.toNat R m)
    (hCont : ∀ ret m13,
      (ret = 20#64 → ariscaCircuitProp 2#32
        (ariscaAigOfBitblast
          (cutAigOfWords nCut.toNat (nCone.toNat + nAux.toNat) aig2)
          (olit.map UInt32.ofBitVec))) →
      artAuxWorkMem s s11 b d probBs hintsBs hdPtr memBase memCap
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
          BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat)) +
          BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8))
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat))
        (nCut + nCone + nAux) nCut (nCone + nAux) (2#32 * (wLo + wHi))
        sub n2l l2n cone pairs olit tgts aig2 tgtsPad dimTail
        wLo.toNat wHi.toNat nCut.toNat nCone.toNat nAux.toNat R m13 →
      wp Γ Q X (K (ret, ())) m13) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        "arisca_full_solve_and_check_aig"
        (Arg.var descArg, modeArg, Arg.var vmArg, Arg.var fuelArg,
          Arg.var wpArg, Arg.var wcArg, ()) K) m := by
  let olitPtr := s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat)
  let aigPtr :=
    olitPtr + BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat)) +
      BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8)
  let gExt := cutAigOfWords nCut.toNat (nCone.toNat + nAux.toNat) aig2
  let gAr := ariscaAigOfBitblast gExt (olit.map UInt32.ofBitVec)
  have hrep := cut_aux_aig_arraysRep (olit := olit) ha2L
  have hM : (nCut + nCone + nAux).toNat = gAr.M := by
    have : (nCut + nCone + nAux).toNat = nCut.toNat + nCone.toNat + nAux.toNat := by bv_omega
    simp [gAr, gExt, ariscaAigOfBitblast, cutAigOfWords, this, Nat.add_assoc]
  have hA : (nCone + nAux).toNat = gAr.ands.length := by
    have : (nCone + nAux).toNat = nCone.toNat + nAux.toNat := by bv_omega
    simp [gAr, gExt, ariscaAigOfBitblast, cutAigOfWords, this]
  have hO : (2#32 * (wLo + wHi)).toNat = gAr.outs.length := by
    have h2w : (2#32 * (wLo + wHi)).toNat = 2 * (wLo.toNat + wHi.toNat) := by bv_omega
    simp [gAr, ariscaAigOfBitblast, hoL, h2w]
  let RafterAr :=
    cecCtxMem s.work_base s11 ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
    array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
    array (t := i32) s.cone_buf cone ⋆ array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
    array (t := i32) (olitPtr + BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat))) tgts ⋆
    bytesMem s.hints_ptr hintsBs ⋆ cecHybDescMem hdPtr d ⋆
    artAuxConstMem s b probBs tgtsPad dimTail
      wLo.toNat wHi.toNat nCut.toNat nCone.toNat nAux.toNat R
  have hmWasm :
      (cecWasmMem s.vm_ctx memBase memCap ⋆
        (arAigDescMem s.dimacs_buf aigPtr olitPtr
          (nCut + nCone + nAux) nCut (nCone + nAux) (2#32 * (wLo + wHi)) ⋆
          array64 aigPtr aig2 ⋆ array (t := i32) olitPtr olit ⋆
          region d.ar_work_ptr d.ar_work_cap.toNat ⋆ RafterAr)) m := by
    rw [haigVal, holitVal] at hm
    unfold artAuxWorkMem cecHybExtraMem at hm
    dsimp only [RafterAr, aigPtr, olitPtr]
    framecalc using hm
  obtain ⟨memLen, hWasmPre⟩ := (cecWasmMem_sep_iff _ _ _ _ _).mp hmWasm
  apply wp_call_of_spec; apply hArisca; simp only [vals]
  rw [hmodeArg]; simp only [Arg.val]
  rw [hdescArg, hvmArg, hfuelArg, hwpArg, hwcArg]
  refine ⟨gAr, aig2, olit, aigPtr, olitPtr, memBase, memLen, memCap,
    nCut + nCone + nAux, nCut, nCone + nAux, 2#32 * (wLo + wHi), RafterAr,
    hrep, hM, rfl, hA, hO, hWasmPre, ?_⟩
  intro ret m13 hret hWasmPost
  obtain ⟨memLen', _, hWasmPost'⟩ := hWasmPost
  have hm13Back := (cecWasmMem_sep_iff _ _ _ _ _).mpr ⟨memLen', hWasmPost'⟩
  refine hCont ret m13 (fun h => (hret h).2) ?_
  unfold artAuxWorkMem cecHybExtraMem
  dsimp only [RafterAr, aigPtr, olitPtr] at hm13Back
  framecalc using hm13Back

private theorem wp_aux_commit_step {Γ : Env}
    (hCommit : Γ.Has "cec_art_commit" cecArtCommitSpec)
    {cxPtr pairsArg tgtsArg : BitVec 64} {wHi : BitVec 32} {wLo nCut nCone nAux : Nat}
    {s s11 : CecCtxState} {b : CecBufs} {d : CecHybDescState} {orig ng : Aig}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs110 : s11 = { s with hints_pos := s11.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (htArg : tgtsArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
        BitVec.ofNat 64 (8 * (wLo + wHi.toNat)))
    (hw128 : wHi.toNat ≤ 128) (hngLen : s.new_len.toNat = ng.A + 1 + ng.nodes.size)
    (hSub : SubstInv s sub)
    (hOk : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (hTgts : CutTargetsOk s sub pairs tgts wHi.toNat)
    (hpL : pairs.length = 2 * wHi.toNat)
    (hequiv : ∀ j, j < wHi.toNat → ∃ l r,
      pairs[j]? = some l ∧ pairs[wHi.toNat + j]? = some r ∧
      r.toNat / 2 < s.new_len.toNat ∧
      ∀ ρ : Nat → Bool, ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r))
    (hm : artAuxWorkMem s s11 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail wLo wHi.toNat nCut nCone nAux R m)
    (hCont : ∀ sub1 m14,
      SubstInv s11 sub1 →
      SubstOk orig ng (sub1.map UInt32.ofBitVec).toArray s11.cur.toNat →
      artAuxWorkMem s s11 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub1 n2l l2n cone pairs olit tgts aig tgtsPad dimTail wLo wHi.toNat nCut nCone nAux R m14 →
      wp Γ Q X (K ()) m14) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32]) (bs := [])
        "cec_art_commit" (Arg.var cxPtr, Arg.var pairsArg, Arg.var tgtsArg, Arg.var wHi, ()) K)
      m := by
  apply wp_call_of_spec; apply hCommit; simp only [vals, Arg.val]
  refine ⟨s11, sub, pairs, tgts, orig, ng,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.node_to_local n2l ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat)) olit ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
          BitVec.ofNat 64 (8 * (wLo + wHi.toNat)) +
          BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8)) aig ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artAuxConstMem s b probBs tgtsPad dimTail wLo wHi.toNat nCut nCone nAux R,
    hw128, by rw [hs110]; exact hngLen, by rw [hs110]; exact hSub, by rw [hs110]; exact hOk,
    by rw [hs110]; exact hTgts, hpL,
    by rw [show s11.new_len = s.new_len by rw [hs110]]; exact hequiv,
    ?_, ?_⟩
  · unfold artAuxWorkMem at hm
    rw [hcx, show s11.subst = s.subst by rw [hs110], hpArg, htArg]
    framecalc using hm
  · intro sub1 m14 hsub1 hsok1 hm14
    refine hCont sub1 m14 hsub1 hsok1 ?_
    unfold artAuxWorkMem
    rw [hcx, show s11.subst = s.subst by rw [hs110], hpArg, htArg] at hm14
    framecalc using hm14

private theorem bv64_aux_tgts_bytes_eq (wHi : BitVec 32) (hw : wHi.toNat ≤ 128) :
    ((wHi.setWidth 64 + (1 : BitVec 64)) >>> (1 : BitVec 64)) * (8 : BitVec 64) =
      BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (((wHi.toNat % 2 ^ 64 + 1) % 2 ^ 64) >>> 1) * 8 % 2 ^ 64 = _
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : wHi.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : wHi.toNat + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (wHi.toNat + 1) / 2 * 8 < 2 ^ 64)]

private theorem bv64_aux_8_mul_eq (w : BitVec 32) (hw : w.toNat ≤ 128) :
    (8 : BitVec 64) * w.setWidth 64 = BitVec.ofNat 64 (8 * w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change 8 * (w.toNat % 2 ^ 64) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * w.toNat < 2 ^ 64)]

private theorem bv64_aux_pairs_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2) :
    b1 + (32 : BitVec 64) = b2 + 32#64 := by rw [hb]; rfl

private theorem bv64_aux_olit_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2) {wHi : BitVec 32}
    (hw : wHi.toNat ≤ 128) :
    b1 + (32 : BitVec 64) + (8 : BitVec 64) * wHi.setWidth 64 =
      b2 + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) := by
  rw [bv64_aux_pairs_ptr_eq hb, bv64_aux_8_mul_eq wHi hw]

private theorem bv64_aux_tgts_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2)
    {wLo wHi : BitVec 32} (hwHi : wHi.toNat ≤ 128) (hwTot : wLo.toNat + wHi.toNat ≤ 128) :
    b1 + (32 : BitVec 64) + (8 : BitVec 64) * wHi.setWidth 64 +
      (8 : BitVec 64) * (wLo + wHi).setWidth 64 =
      b2 + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
        BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat)) := by
  have hsum : (wLo + wHi).toNat = wLo.toNat + wHi.toNat := by bv_omega
  rw [bv64_aux_olit_ptr_eq hb hwHi, bv64_aux_8_mul_eq (wLo + wHi) (by omega), hsum]

private theorem bv64_aux_aig_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2)
    {wLo wHi : BitVec 32} (hwHi : wHi.toNat ≤ 128) (hwTot : wLo.toNat + wHi.toNat ≤ 128) :
    b1 + (32 : BitVec 64) + (8 : BitVec 64) * wHi.setWidth 64 +
      (8 : BitVec 64) * (wLo + wHi).setWidth 64 +
      ((wHi.setWidth 64 + (1 : BitVec 64)) >>> (1 : BitVec 64)) * (8 : BitVec 64) =
      b2 + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
        BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat)) +
        BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8) := by
  rw [bv64_aux_tgts_ptr_eq hb hwHi hwTot, bv64_aux_tgts_bytes_eq wHi hwHi]

private theorem cecFullMem_split_art_aux {s s5 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap : BitVec 64}
    {wLo wHi nCut nCone nAux : Nat} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hs50 : s5 = { s with hints_pos := s5.hints_pos })
    (hdimLen : b.dimBs.length = s.dimacs_cap.toNat)
    (hneedLe : 32 + 8 * wHi + 8 * (wLo + wHi) + ((wHi + 1) / 2) * 8 +
      8 * (1 + nCut + nCone + nAux) ≤ s.dimacs_cap.toNat)
    (hm5 : (cecFullMem s5 b probBs hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m5) :
    ∃ aigP0 olitP0 M0 I0 A0 O0 pairs0 olit0 tgts0 tgtsPad aig0 dimTail,
      pairs0.length = 2 * wHi ∧
      olit0.length = 2 * (wLo + wHi) ∧
      tgts0.length = wHi ∧
      tgtsPad.length = ((wHi + 1) / 2) * 8 - 4 * wHi ∧
      aig0.length = 1 + nCut + nCone + nAux ∧
      dimTail.length = s.dimacs_cap.toNat -
        (32 + 8 * wHi + 8 * (wLo + wHi) + ((wHi + 1) / 2) * 8 +
          8 * (1 + nCut + nCone + nAux)) ∧
      artAuxWorkMem s s5 b d probBs hintsBs hdPtr memBase memCap aigP0 olitP0
        M0 I0 A0 O0 b.sub b.n2l b.l2n b.cone pairs0 olit0 tgts0 aig0 tgtsPad dimTail
        wLo wHi nCut nCone nAux R m5 := by
  have hm5SplitPrep :
      (bytesMem s.dimacs_buf b.dimBs ⋆
        (cecCtxMem s.work_base s5 ⋆ array64 s.orig_aig b.origW ⋆
          array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
          array (t := i32) s.node_to_local b.n2l ⋆
          array (t := i32) s.local_to_node b.l2n ⋆
          array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
          bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R)) m5 := by
    unfold cecFullMem cecArenaMem at hm5
    rw [hs50] at hm5
    dsimp only at hm5
    framecalc using hm5
  obtain ⟨aigP0, olitP0, M0, I0, A0, O0, pairs0, olit0, tgts0, tgtsPad,
    aig0, dimTail, hp0L, ho0L, ht0L, hpadL, ha0L, htailL, hmSplit⟩ :=
    dimBs_split_art_gen (wPairs := wHi) (wOlit := wLo + wHi)
      (nAig := 1 + nCut + nCone + nAux)
      (hdimLen ▸ hneedLe) (by have := s.dimacs_cap.isLt; omega) hm5SplitPrep
  rw [hdimLen] at htailL
  refine ⟨aigP0, olitP0, M0, I0, A0, O0, pairs0, olit0, tgts0, tgtsPad, aig0, dimTail,
    hp0L, ho0L, ht0L, hpadL, ha0L, htailL, ?_⟩
  unfold artAuxWorkMem artAuxConstMem
  dsimp only
  framecalc using hmSplit

private theorem aux_unpack_bounds
    {wLo wHi nCut nCone nAux : BitVec 32} {newLen newCap dimCap : Nat}
    (hnewCapBd : newCap ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (hnewLeCap : newLen ≤ newCap)
    (hnew1 : 1 ≤ newLen)
    (h0 : ¬ wHi = 0#32)
    (h1 : ¬ (128#32).toNat < wLo.toNat)
    (h2 : ¬ (128#32).toNat < wHi.toNat)
    (h3 : ¬ (128#32).toNat < (wLo.toNat + wHi.toNat) % 2 ^ 32)
    (h4 : ¬ newLen ≤ (nCut.toNat + nCone.toNat) % 2 ^ 64)
    (h5 : ¬ dimCap <
      ((32#64).toNat + (8#64).toNat * wHi.toNat +
        (8#64).toNat * ((wLo.toNat + wHi.toNat) % 2 ^ 32) +
        (wHi.toNat + (1#64).toNat) % 2 ^ 64 / 2 ^ (1 : Nat) * (8#64).toNat +
        (8#64).toNat * (((1#64).toNat + nCut.toNat + nCone.toNat + nAux.toNat) % 2 ^ 64)) %
        2 ^ 64) :
    1 ≤ wHi.toNat ∧ wLo.toNat ≤ 128 ∧ wHi.toNat ≤ 128 ∧ wLo.toNat + wHi.toNat ≤ 128 ∧
    nCut.toNat + nCone.toNat < newLen ∧
    32 + 8 * wHi.toNat + 8 * (wLo.toNat + wHi.toNat) + ((wHi.toNat + 1) / 2) * 8 +
      8 * (1 + nCut.toNat + nCone.toNat + nAux.toNat) ≤ dimCap := by
  have hwHi1 : 1 ≤ wHi.toNat := Nat.pos_of_ne_zero (fun hz => h0 (BitVec.eq_of_toNat_eq hz))
  have hwLo128 : wLo.toNat ≤ 128 := by simp only [BitVec.toNat_ofNat] at h1; omega
  have hwHi128 : wHi.toNat ≤ 128 := by simp only [BitVec.toNat_ofNat] at h2; omega
  have hwTot128 : wLo.toNat + wHi.toNat ≤ 128 := by
    simp only [BitVec.toNat_ofNat] at h3
    rw [Nat.mod_eq_of_lt (by omega)] at h3
    omega
  have hcutConeLt : nCut.toNat + nCone.toNat < newLen := by
    have := nCut.isLt; have := nCone.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at h4
    omega
  have h1nc : 1 + nCut.toNat + nCone.toNat + nAux.toNat < 2 ^ 64 := by
    have := nAux.isLt
    unfold cecMaxNodesNat cecMaxOutNat at hnewCapBd
    omega
  have htot64 :
      32 + 8 * wHi.toNat + 8 * (wLo.toNat + wHi.toNat) + ((wHi.toNat + 1) / 2) * 8 +
        8 * (1 + nCut.toNat + nCone.toNat + nAux.toNat) < 2 ^ 64 := by
    have := nAux.isLt
    omega
  simp only [BitVec.toNat_ofNat] at h5
  rw [Nat.mod_eq_of_lt (by omega : wLo.toNat + wHi.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : wHi.toNat + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt h1nc, Nat.mod_eq_of_lt htot64] at h5
  exact ⟨hwHi1, hwLo128, hwHi128, hwTot128, hcutConeLt, by omega⟩

/-- WP soundness proof for `cec_check_equiv_art_cut_aux` against `cecCheckEquivArtCutAuxSpec`. -/
public theorem cec_check_equiv_art_cut_aux_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (hReadPairs : Γ.Has "cec_art_read_pairs" cecArtReadPairsSpec)
    (hMapCut : Γ.Has "cec_art_map_cut" cecArtMapCutSpec)
    (hBuildCone : Γ.Has "cec_art_build_cone" cecArtBuildConeSpec)
    (hReadAux : Γ.Has "cec_art_read_aux" cecArtReadAuxSpec)
    (hReadOlits : Γ.Has "cec_art_read_aux_olits" cecArtReadAuxOlitsSpec)
    (hReadTgts : Γ.Has "cec_art_read_targets" cecArtReadTargetsSpec)
    (hCommit : Γ.Has "cec_art_commit" cecArtCommitSpec)
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec) :
    ∀ xs m Q X, cecCheckEquivArtCutAuxSpec xs m Q X →
      Func.wp Γ cec_check_equiv_art_cut_aux_body xs m Q X := by
  rintro ⟨cxPtr, hdPtr, opLen, ⟨⟩⟩ m Q X
    ⟨s, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R, hcx, hex, hne, hm, hQ⟩
  have hmAt := hm
  unfold cecFullMem cecArenaMem at hmAt
  rw [← hcx, cecCtxMem_eq_At] at hmAt
  unfold Func.wp cec_check_equiv_art_cut_aux_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ false s b m hex rfl hm
    · ftactic => exact hQ false s b m hex rfl hm
    · ftactic =>
      clear hmAt
      apply wp_hint_u32_aux hHint _ hcx hne hex hm
      · intro hmF
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s b m hex rfl hmF)) (fun h => by cases h)
      intro wLo s1 m1 hs1 hex1 hm1
      clear hm
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hcx1 : cxPtr = s1.work_base := by rw [← hs1]; exact hcx
      apply wp_hint_u32_aux hHint _ hcx1 hne hex1 hm1
      · intro hmF1
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s1 b m1 hex1 hs1.symm hmF1))
          (fun h => by cases h)
      intro wHi s2 m2 hs2 hex2 hm2
      clear hm1
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs20 : { s with hints_pos := s2.hints_pos } = s2 := by rw [← hs2, ← hs1]
      have hcx2 : cxPtr = s2.work_base := by rw [← hs20]; exact hcx
      apply wp_hint_u32_aux hHint _ hcx2 hne hex2 hm2
      · intro hmF2
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s2 b m2 hex2 hs20.symm hmF2))
          (fun h => by cases h)
      intro nCut s3 m3 hs3 hex3 hm3
      clear hm2
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs30 : { s with hints_pos := s3.hints_pos } = s3 := by rw [← hs3, ← hs20]
      have hcx3 : cxPtr = s3.work_base := by rw [← hs30]; exact hcx
      apply wp_hint_u32_aux hHint _ hcx3 hne hex3 hm3
      · intro hmF3
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s3 b m3 hex3 hs30.symm hmF3))
          (fun h => by cases h)
      intro nCone s4 m4 hs4 hex4 hm4
      clear hm3
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs40 : { s with hints_pos := s4.hints_pos } = s4 := by rw [← hs4, ← hs30]
      have hcx4 : cxPtr = s4.work_base := by rw [← hs40]; exact hcx
      apply wp_hint_u32_aux hHint _ hcx4 hne hex4 hm4
      · intro hmF4
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s4 b m4 hex4 hs40.symm hmF4))
          (fun h => by cases h)
      intro nAux s5 m5 hs5 hex5 hm5
      clear hm4
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs50 : s5 = { s with hints_pos := s5.hints_pos } := by rw [← hs5, ← hs40]
      have hcx5 : cxPtr = s5.work_base := by rw [hs50]; exact hcx
      have hm5At := hm5
      unfold cecFullMem cecArenaMem at hm5At
      rw [← hcx5, cecCtxMem_eq_At] at hm5At
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic =>
          clear hm5At
          have hnewCapBd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat :=
            hex.1.2.2.1.2.2.2.2.1
          have hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat := hex.1.2.2.1.2.2.2.1
          have hnew1 : 1 ≤ s.new_len.toNat := by have := hex.1.2.2.1.2.2.1; omega
          have hnl5 : s5.new_len = s.new_len := by rw [hs50]
          have hdimCapEq : s5.dimacs_cap = s.dimacs_cap := by rw [hs50]
          have hdimBufEq : s5.dimacs_buf = s.dimacs_buf := by rw [hs50]
          have h5raw : ¬ s.dimacs_cap.toNat <
              ((32#64).toNat + (8#64).toNat * wHi.toNat +
                (8#64).toNat * ((wLo.toNat + wHi.toNat) % 2 ^ 32) +
                (wHi.toNat + (1#64).toNat) % 2 ^ 64 / 2 ^ (1 : Nat) * (8#64).toNat +
                (8#64).toNat *
                  (((1#64).toNat + nCut.toNat + nCone.toNat + nAux.toNat) % 2 ^ 64)) % 2 ^ 64 := by
            have h := hc
            rw [hdimCapEq] at h
            have hwHi64 : wHi.toNat < 2 ^ 64 := Nat.lt_trans wHi.isLt (by decide)
            have hdc64 : s.dimacs_cap.toNat < 2 ^ 64 := Nat.lt_trans s.dimacs_cap.isLt (by decide)
            have hsum64 : (wLo.toNat + wHi.toNat) % 2 ^ 32 < 2 ^ 64 :=
              Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
            simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
              BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
              Nat.mod_eq_of_lt hwHi64, Nat.mod_eq_of_lt hdc64,
              Nat.mod_eq_of_lt hsum64] at h ⊢
            bv_omega
          have h4raw : ¬ s.new_len.toNat ≤ (nCut.toNat + nCone.toNat) % 2 ^ 64 := by
            rw [← hnl5]
            bv_omega
          obtain ⟨hwHi1, hwLo128, hwHi128, hwTot128, hcutConeLt, hneedLe⟩ :=
            aux_unpack_bounds (wLo := wLo) (wHi := wHi) (nCut := nCut) (nCone := nCone)
              (nAux := nAux) hnewCapBd hnewLeCap hnew1 (by assumption) (by assumption)
              (by assumption) (by assumption) h4raw h5raw
          have haigTotBd : 1 + nCut.toNat + nCone.toNat + nAux.toNat < 2 ^ 31 := by
            have := s.dimacs_cap.isLt; omega
          have hdimLen5 : b.dimBs.length = s.dimacs_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hlayL2n : b.l2n.length = s.new_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hlayCone : b.cone.length = s.new_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨aigP0, olitP0, M0, I0, A0, O0, pairs0, olit0, tgts0, tgtsPad,
            aig0, dimTail, hp0L, ho0L, ht0L, hpadL, ha0L, htailL, hmS⟩ :=
            cecFullMem_split_art_aux hs50 hdimLen5 hneedLe hm5
          have hstr5 : StreamReadable s5.hints_ptr s5.hints_pos s5.hints_end hintsBs := by
            have := hex5.2.2.2.2.1; simp only [hne, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          clear hm5 hex1 hex2 hex3 hex4 hex5
            hs1 hs2 hs3 hs4 hs5 hs20 hs30 hs40 hcx1 hcx2 hcx3 hcx4 hcx5 hdimCapEq
          -- Step 1: cec_art_read_pairs
          apply wp_aux_read_pairs_step hReadPairs hcx hs50 (bv64_aux_pairs_ptr_eq hdimBufEq) hstr5
            hp0L hmS
          intro okP _cnt s6 pairs1 m6 hs60 hstr6 hp1L hokP hm6
          clear hmS
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_aux_exit_clean false hex hs60
              (by rw [hs60]; exact hex.1.2.2.2.2.1) (by rw [hs60]; exact hex.2.1)
              hex.1.2.2.2.2.2.2 hlayL2n hlayCone hstr6 hne hp1L ho0L ht0L hpadL
              ha0L htailL hneedLe hm6 hQ)
          intro hokPt
          have hpairsBd := hokP hokPt
          -- Step 2: cec_art_map_cut
          apply wp_aux_map_cut_step hMapCut hcx hs60 hnew1 hnewLeCap
            hex.1.2.2.2.2.2.2 hlayL2n hstr6 hm6
          intro okM nv1 s7 n2l1 l2n1 m7 hs70 hstr7 hl2n1L hokM hfailM hm7
          clear hm6
          apply wp_jnz_bool
          · intro hokMf
            exact wp_ret_imm (art_aux_exit_clean false hex hs70
              (by rw [hs70]; exact hex.1.2.2.2.2.1) (by rw [hs70]; exact hex.2.1)
              (hfailM hokMf) hl2n1L hlayCone hstr7 hne hp1L ho0L ht0L hpadL
              ha0L htailL hneedLe hm7 hQ)
          intro hokMt
          have hcm1 := hokM hokMt
          -- Step 3: cec_read_cone
          apply wp_aux_read_cone_step hReadCone hcx hs70 hstr7 hlayCone hnewLeCap hm7
          intro okR s8 cone1 m8 hs80 hstr8 hcone1L hokR hm8
          clear hm7
          apply wp_jnz_bool
          · intro _
            apply wp_aux_clear_local_step hClear hcx hs80 hcm1.2.1 hm8
            intro n2lC m9 hclrC hm9
            exact wp_ret_imm (art_aux_exit_clean false hex hs80
              (by rw [hs80]; exact hex.1.2.2.2.2.1) (by rw [hs80]; exact hex.2.1)
              hclrC hl2n1L hcone1L hstr8 hne hp1L ho0L ht0L hpadL ha0L htailL
              hneedLe hm9 hQ)
          intro hokRt
          have hrcOk := hokR hokRt
          -- Step 4: cec_art_build_cone
          apply wp_aux_build_cone_step hBuildCone hcx hs80
            (bv64_aux_aig_ptr_eq hdimBufEq hwHi128 hwTot128) hex.1.2.2.1 hrcOk hcm1 ha0L hm8
          intro okB nv2 n2l2 l2n2 aig1 m9 hl2n2L haig1L hokB hfailB hm9
          clear hm8
          apply wp_jnz_bool
          · intro hokBf
            exact wp_ret_imm (art_aux_exit_clean false hex hs80
              (by rw [hs80]; exact hex.1.2.2.2.2.1) (by rw [hs80]; exact hex.2.1)
              (hfailB hokBf) hl2n2L hcone1L hstr8 hne hp1L ho0L ht0L
              hpadL haig1L htailL hneedLe hm9 hQ)
          intro hokBt
          have hconeInv := hokB hokBt
          have hnv2Eq : nv2.toNat = 1 + nCut.toNat + nCone.toNat := hconeInv.1
          have hn2l2Bd : ∀ nd v, nd < s.new_cap.toNat → n2l2[nd]? = some v →
              v ≠ cecNone32 → v.toNat < s.new_len.toNat := by
            intro nd v hnd hv hneV
            have hlt := conePartialMap_lookup_v_lt hconeInv.2.2.1 s.new_cap.isLt hnd hv hneV
            have := hconeInv.2.2.1.2.2.1; omega
          -- Step 5: cec_art_read_aux
          apply wp_aux_read_aux_step hReadAux hcx hs80
            (bv64_aux_aig_ptr_eq hdimBufEq hwHi128 hwTot128) hstr8 hnv2Eq
            (by rw [haig1L, hnv2Eq]) (by omega) hm9
          intro okA nvTot s9 aig2 m10 hs90 hstr9 haig2L hokA hm10
          clear hm9
          apply wp_jnz_bool
          · intro _
            apply wp_aux_clear_local_step hClear hcx hs90 hconeInv.2.2.1 hm10
            intro n2lC m11 hclrC hm11
            exact wp_ret_imm (art_aux_exit_clean false hex hs90
              (by rw [hs90]; exact hex.1.2.2.2.2.1) (by rw [hs90]; exact hex.2.1)
              hclrC hl2n2L hcone1L hstr9 hne hp1L ho0L ht0L hpadL
              (by rw [haig2L, hnv2Eq]) htailL hneedLe hm11 hQ)
          intro hokAt
          have hauxOk := hokA hokAt
          -- Step 6: cec_art_read_aux_olits
          apply wp_aux_read_aux_olits_step hReadOlits hcx hs90
            (bv64_aux_pairs_ptr_eq hdimBufEq) (bv64_aux_olit_ptr_eq hdimBufEq hwHi128)
            hwTot128 hwHi1 hp1L ho0L hconeInv.2.2.1.1 hnewLeCap hnewCapBd hpairsBd hn2l2Bd
            hstr9 hm10
          intro okOl s10 olit1 m11 hs100 hstr10 ho1L hokOl hm11
          clear hm10
          -- Step 7: cec_clear_local
          apply wp_aux_clear_local_step hClear hcx hs100 hconeInv.2.2.1 hm11
          intro n2l3 m12 hclr3 hm12
          clear hm11
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_aux_exit_clean false hex hs100
              (by rw [hs100]; exact hex.1.2.2.2.2.1) (by rw [hs100]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr10 hne hp1L ho1L ht0L hpadL
              (by rw [haig2L, hnv2Eq]) htailL hneedLe hm12 hQ)
          intro hokOlt
          have holitMap := hokOl hokOlt
          -- Step 8: cec_art_read_targets
          apply wp_aux_read_targets_step hReadTgts hcx hs100
            (bv64_aux_pairs_ptr_eq hdimBufEq)
            (bv64_aux_tgts_ptr_eq hdimBufEq hwHi128 hwTot128)
            hwHi128 hex.1.2.2.2.2.1 hstr10 hp1L ht0L hm12
          intro okT s11 tgts1 m13 hs110 hstr11 ht1L hokT hm13
          clear hm12
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_aux_exit_clean false hex hs110
              (by rw [hs110]; exact hex.1.2.2.2.2.1) (by rw [hs110]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr11 hne hp1L ho1L ht1L hpadL
              (by rw [haig2L, hnv2Eq]) htailL hneedLe hm13 hQ)
          intro hokTt
          have htgtsOk := hokT hokTt
          have hm13Unf :
              (Eq ((toCecCtx s11).toBytes.At cxPtr) ⋆
                cell64 s5.dimacs_buf aigP0 ⋆ cell64 (s5.dimacs_buf + 8#64) olitP0 ⋆
                cell (t := i32) (s5.dimacs_buf + 16#64) M0 ⋆
                cell (t := i32) (s5.dimacs_buf + 20#64) I0 ⋆
                cell (t := i32) (s5.dimacs_buf + 24#64) A0 ⋆
                cell (t := i32) (s5.dimacs_buf + 28#64) O0 ⋆
                cell64 hdPtr d.work_ptr ⋆ cell64 (hdPtr + 8#64) d.work_cap ⋆
                cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆ cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
                cell64 (hdPtr + 32#64) d.wasm_fuel ⋆ cell64 (hdPtr + 40#64) d.reserved ⋆
                region d.ar_work_ptr d.ar_work_cap.toNat ⋆
                cecWasmMem s.vm_ctx memBase memCap ⋆
                array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
                array (t := i32) s.node_to_local n2l3 ⋆ array (t := i32) s.local_to_node l2n2 ⋆
                array (t := i32) s.cone_buf cone1 ⋆
                array (t := i32) (s.dimacs_buf + 32#64) pairs1 ⋆
                array (t := i32)
                  (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat)) olit1 ⋆
                array (t := i32)
                  (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
                    BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat))) tgts1 ⋆
                array64
                  (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
                    BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat)) +
                    BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8)) aig2 ⋆
                bytesMem s.hints_ptr hintsBs ⋆
                artAuxConstMem s b probBs tgtsPad dimTail
                  wLo.toNat wHi.toNat nCut.toNat nCone.toNat nAux.toNat R) m13 := by
            unfold artAuxWorkMem arAigDescMem cecHybExtraMem cecHybDescMem at hm13
            rw [← hcx, cecCtxMem_eq_At, ← hdimBufEq] at hm13
            framecalc using hm13
          clear hm13
          sym =>
            fsteps_nogrp
            ftactic =>
              -- Step 9: arisca_full_solve_and_check_aig
              apply wp_aux_arisca_step hArisca hdimBufEq rfl (by rw [hs110]) rfl rfl rfl
                (aigVal := s5.dimacs_buf + 32#64 + 8#64 * wHi.setWidth 64 +
                  8#64 * (wLo + wHi).setWidth 64 +
                  ((wHi.setWidth 64 + 1#64) >>> 1) * 8#64)
                (olitVal := s5.dimacs_buf + 32#64 + 8#64 * wHi.setWidth 64)
                (by rw [hdimBufEq]; exact bv64_aux_aig_ptr_eq rfl hwHi128 hwTot128)
                (by rw [hdimBufEq]; exact bv64_aux_olit_ptr_eq rfl hwHi128)
                hwTot128 haigTotBd (by rw [haig2L, hnv2Eq]) ho1L
              · unfold artAuxWorkMem arAigDescMem cecHybExtraMem cecHybDescMem
                rw [← hcx, cecCtxMem_eq_At, ← hdimBufEq]
                framecalc
              intro ret m14 hret hm14
              sym =>
                fsteps_nogrp
                · ftactic =>
                  exact art_aux_exit_clean false hex hs110
                    (by rw [hs110]; exact hex.1.2.2.2.2.1) (by rw [hs110]; exact hex.2.1)
                    hclr3 hl2n2L hcone1L hstr11 hne hp1L ho1L ht1L hpadL
                    (by rw [haig2L, hnv2Eq]) htailL hneedLe hm14 hQ
                · ftactic =>
                  have haig2Pre :
                      aig2.take (1 + nCut.toNat + nCone.toNat) =
                        (aig1.take (1 + nCut.toNat + nCone.toNat)).take
                          (1 + nCut.toNat + nCone.toNat) := by
                    have h1 := hauxOk.2.1
                    rw [hnv2Eq] at h1
                    rw [h1, List.take_take, Nat.min_self]
                  have hauxGates : ∀ j, j < nAux.toNat →
                      let g := decodeGate64 (aig2[1 + nCut.toNat + nCone.toNat + j]?.getD 0#64)
                      (g.1 >>> 1).toNat < 1 + nCut.toNat + nCone.toNat + j ∧
                      (g.2 >>> 1).toNat < 1 + nCut.toNat + nCone.toNat + j := by
                    intro j hj
                    have h1 := hauxOk.2.2 j hj
                    rwa [hnv2Eq] at h1
                  have hmiter := cut_aux_miter_sound hconeInv (by rw [haig2L, hnv2Eq])
                    haig2Pre hauxGates hp1L ho1L holitMap.1 holitMap.2 (hret (by assumption))
                  have hequiv : ∀ j, j < wHi.toNat → ∃ l r,
                      pairs1[j]? = some l ∧ pairs1[wHi.toNat + j]? = some r ∧
                      r.toNat / 2 < s.new_len.toNat ∧
                      ∀ ρ : Nat → Bool,
                        ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r) := by
                    intro j hj
                    obtain ⟨l, r, hpl, hpr, hev⟩ := hmiter j hj
                    obtain ⟨r', hpr', hrBd⟩ := hpairsBd (wHi.toNat + j) (by omega)
                    rw [Option.some.inj (hpr'.symm.trans hpr)] at hrBd
                    exact ⟨l, r, hpl, hpr, hrBd, hev⟩
                  -- Step 10: cec_art_commit
                  apply wp_aux_commit_step hCommit hcx hs110
                    (bv64_aux_pairs_ptr_eq hdimBufEq)
                    (bv64_aux_tgts_ptr_eq hdimBufEq hwHi128 hwTot128) hwHi128
                    hex.1.2.2.1.2.2.1 hex.1.2.2.2.2.1 hex.2.1 htgtsOk hp1L hequiv hm14
                  intro sub1 m15 hsub1 hsok1 hm15
                  exact wp_ret_imm (art_aux_exit_clean true hex hs110 hsub1 hsok1
                    hclr3 hl2n2L hcone1L hstr11 hne hp1L ho1L ht1L
                    hpadL (by rw [haig2L, hnv2Eq]) htailL hneedLe hm15 hQ)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
