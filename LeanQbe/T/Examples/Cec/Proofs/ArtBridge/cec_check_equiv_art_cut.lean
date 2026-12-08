/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_equiv_art_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_pairs
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_build_cone
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_olit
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
# FrameCalc WP Proof of `cec_check_equiv_art_cut` (`Proofs.ArtBridge.cec_check_equiv_art_cut`)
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

/-- Untouched arena & caller frame slices carried verbatim across `cec_check_equiv_art_cut`. -/
private def artCutConstMem (s : CecCtxState) (b : CecBufs) (probBs : List UInt8)
    (tgtsPad dimTail : List UInt8) (w nCut nCone : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let tgtsBytes := ((w + 1) / 2) * 8
  let need := 32 + 16 * w + tgtsBytes + 8 * (1 + nCut + nCone)
  let tgtsPtr := s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w)
  array64 s.orig_aig b.origW ⋆
  bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
  array (t := i32) s.ht b.ht ⋆
  array64 s.out_pairs b.outW ⋆
  array (t := i32) s.lits_buf b.lits ⋆
  bytesMem (tgtsPtr + BitVec.ofNat 64 (4 * w)) tgtsPad ⋆
  bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) dimTail ⋆
  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
  bytesMem s.prob_ptr probBs ⋆ R

/-- Full working heap invariant carried across the 9 helper calls in `cec_check_equiv_art_cut`. -/
private def artCutWorkMem (s s' : CecCtxState) (b : CecBufs) (d : CecHybDescState)
    (probBs hintsBs : List UInt8) (hdPtr memBase memCap aigP olitP : BitVec 64)
    (M I A O : BitVec 32) (sub n2l l2n cone pairs olit tgts : List (BitVec 32))
    (aig : List (BitVec 64)) (tgtsPad dimTail : List UInt8) (w nCut nCone : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cecCtxMem s.work_base s' ⋆ array64 s.new_aig b.newW ⋆
  array (t := i32) s.subst sub ⋆
  array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
  array (t := i32) s.cone_buf cone ⋆
  arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
  array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
  array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w)) olit ⋆
  array (t := i32)
    (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w)) tgts ⋆
  array64
    (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w) +
      BitVec.ofNat 64 (((w + 1) / 2) * 8)) aig ⋆
  bytesMem s.hints_ptr hintsBs ⋆
  cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
  artCutConstMem s b probBs tgtsPad dimTail w nCut nCone R

private theorem wp_hint_u32_art {Γ : Env}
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

private theorem art_cut_exit_clean
    {s s' : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {hdPtr memBase memCap aigP olitP : BitVec 64} {M I A O : BitVec 32}
    {sub' n2l' l2n' cone' pairs olit tgts : List (BitVec 32)}
    {tgtsPad dimTail : List UInt8} {aig : List (BitVec 64)}
    {w nCut nCone : Nat} {R : Mem 64 → Prop} {Q : Tup Val [.bool] → Mem 64 → Prop} {m' : Mem 64}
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
    (hpL : pairs.length = 2 * w) (hoL : olit.length = 2 * w) (htL : tgts.length = w)
    (hpadL : tgtsPad.length = ((w + 1) / 2) * 8 - 4 * w)
    (haL : aig.length = 1 + nCut + nCone)
    (htailL : dimTail.length =
      s.dimacs_cap.toNat - (32 + 16 * w + ((w + 1) / 2) * 8 + 8 * (1 + nCut + nCone)))
    (hneed : 32 + 16 * w + ((w + 1) / 2) * 8 + 8 * (1 + nCut + nCone) ≤ s.dimacs_cap.toNat)
    (hm' : artCutWorkMem s s' b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub' n2l' l2n' cone' pairs olit tgts aig tgtsPad dimTail w nCut nCone R m')
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) m',
      CecExecInv s' b' probBs hintsBs orig ng outs →
      s' = { s with hints_pos := s'.hints_pos } →
      (cecFullMem s' b' probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
      Q (ok, ()) m') :
    Q (ok, ()) m' := by
  unfold artCutWorkMem artCutConstMem at hm'
  dsimp only at hm'
  obtain ⟨dimBs', hdimL, hmJoin⟩ := dimBs_join_art (descPtr := s.dimacs_buf)
    (aigP := aigP) (olitP := olitP) (M := M) (I := I) (A := A) (O := O) (m := m')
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

private theorem wp_art_read_pairs_step {Γ : Env}
    (hReadPairs : Γ.Has "cec_art_read_pairs" cecArtReadPairsSpec)
    {cxPtr pairsArg : BitVec 64} {w : BitVec 32} {nCut nCone : Nat}
    {s s3 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs0 olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs30 : s3 = { s with hints_pos := s3.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (hstr3 : StreamReadable s3.hints_ptr s3.hints_pos s3.hints_end hintsBs)
    (hp0L : pairs0.length = 2 * w.toNat)
    (hm : artCutWorkMem s s3 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs0 olit tgts aig tgtsPad dimTail w.toNat nCut nCone R m)
    (hCont : ∀ okP cnt s4 pairs1 m4,
      s4 = { s with hints_pos := s4.hints_pos } →
      StreamReadable s4.hints_ptr s4.hints_pos s4.hints_end hintsBs →
      pairs1.length = 2 * w.toNat →
      (okP = true →
        ∀ j, j < 2 * w.toNat → ∃ l, pairs1[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat) →
      artCutWorkMem s s4 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs1 olit tgts aig tgtsPad dimTail w.toNat nCut nCone R m4 →
      wp Γ Q X (K (okP, cnt, ())) m4) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i32]) (bs := [.bool, i32])
        "cec_art_read_pairs" (Arg.var cxPtr, Arg.var pairsArg, Arg.var w, ()) K) m := by
  apply wp_call_of_spec; apply hReadPairs; simp only [vals, Arg.val]
  refine ⟨s3, pairs0, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
          BitVec.ofNat 64 (8 * w.toNat)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
          BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artCutConstMem s b probBs tgtsPad dimTail w.toNat nCut nCone R,
    hstr3, hp0L, ?_, ?_⟩
  · unfold artCutWorkMem at hm
    rw [hcx, hpArg, show s3.hints_ptr = s.hints_ptr by rw [hs30]]
    framecalc using hm
  · intro okP cnt s4 pairs1 m4 hs4 hstr4 hp1L hokP hm4
    have hs40 : s4 = { s with hints_pos := s4.hints_pos } := by rw [hs4, hs30]
    refine hCont okP cnt s4 pairs1 m4 hs40 hstr4 (by rw [hp1L, hp0L]) ?_ ?_
    · intro hok j hj
      obtain ⟨_, _, _, hbd⟩ := hokP hok
      obtain ⟨l, hpl, hlt⟩ := hbd j hj
      exact ⟨l, hpl, by rw [show s3.new_len = s.new_len by rw [hs30]] at hlt; exact hlt⟩
    · unfold artCutWorkMem
      rw [hcx, hpArg, show s3.hints_ptr = s.hints_ptr by rw [hs30]] at hm4
      framecalc using hm4

private theorem wp_art_map_cut_step {Γ : Env}
    (hMapCut : Γ.Has "cec_art_map_cut" cecArtMapCutSpec)
    {cxPtr : BitVec 64} {nCut : BitVec 32} {w nCone : Nat}
    {s s4 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs40 : s4 = { s with hints_pos := s4.hints_pos })
    (hnew1 : 1 ≤ s.new_len.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hn2lClr : LocalClearInv s.new_cap.toNat n2l) (hl2nL : l2n.length = s.new_cap.toNat)
    (hstr4 : StreamReadable s4.hints_ptr s4.hints_pos s4.hints_end hintsBs)
    (hm : artCutWorkMem s s4 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail w nCut.toNat nCone R m)
    (hCont : ∀ okM nv1 s5 n2l1 l2n1 m5,
      s5 = { s with hints_pos := s5.hints_pos } →
      StreamReadable s5.hints_ptr s5.hints_pos s5.hints_end hintsBs →
      l2n1.length = s.new_cap.toNat →
      (okM = true → CutMapInv s.new_len.toNat s.new_cap.toNat nCut.toNat nv1.toNat n2l1 l2n1) →
      (okM = false → LocalClearInv s.new_cap.toNat n2l1) →
      artCutWorkMem s s5 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l1 l2n1 cone pairs olit tgts aig tgtsPad dimTail w nCut.toNat nCone R m5 →
      wp Γ Q X (K (okM, nv1, ())) m5) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [.bool, i32])
        "cec_art_map_cut" (Arg.var cxPtr, Arg.var nCut, ()) K) m := by
  have hnl4 : s4.new_len = s.new_len := by rw [hs40]
  have hnc4 : s4.new_cap = s.new_cap := by rw [hs40]
  apply wp_call_of_spec; apply hMapCut; simp only [vals, Arg.val]
  refine ⟨s4, n2l, l2n, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w) +
          BitVec.ofNat 64 (((w + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artCutConstMem s b probBs tgtsPad dimTail w nCut.toNat nCone R,
    by rw [hnl4]; exact hnew1, by rw [hnl4, hnc4]; exact hnewLeCap,
    by rw [hnc4]; exact hn2lClr, by rw [hnc4]; exact hl2nL, hstr4, ?_, ?_⟩
  · unfold artCutWorkMem at hm
    rw [hcx, show s4.node_to_local = s.node_to_local by rw [hs40],
      show s4.local_to_node = s.local_to_node by rw [hs40],
      show s4.hints_ptr = s.hints_ptr by rw [hs40]]
    framecalc using hm
  · intro okM nv1 s5 n2l1 l2n1 m5 hs5 hstr5 hl2n1L hokM hfailM hm5
    have hs50 : s5 = { s with hints_pos := s5.hints_pos } := by rw [hs5, hs40]
    rw [hnc4] at hl2n1L
    refine hCont okM nv1 s5 n2l1 l2n1 m5 hs50 hstr5 hl2n1L
      (fun h => by have := hokM h; rwa [hnl4, hnc4] at this)
      (fun h => by have := hfailM h; rwa [hnc4] at this) ?_
    unfold artCutWorkMem
    rw [hcx, show s4.node_to_local = s.node_to_local by rw [hs40],
      show s4.local_to_node = s.local_to_node by rw [hs40],
      show s4.hints_ptr = s.hints_ptr by rw [hs40]] at hm5
    framecalc using hm5

private theorem wp_art_read_cone_step {Γ : Env}
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    {cxPtr : BitVec 64} {nCone : BitVec 32} {w nCut : Nat}
    {s s5 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs50 : s5 = { s with hints_pos := s5.hints_pos })
    (hstr5 : StreamReadable s5.hints_ptr s5.hints_pos s5.hints_end hintsBs)
    (hconeL : cone.length = s.new_cap.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hm : artCutWorkMem s s5 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail w nCut nCone.toNat R m)
    (hCont : ∀ okR s6 cone1 m6,
      s6 = { s with hints_pos := s6.hints_pos } →
      StreamReadable s6.hints_ptr s6.hints_pos s6.hints_end hintsBs →
      cone1.length = s.new_cap.toNat →
      (okR = true → ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone1) →
      artCutWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone1 pairs olit tgts aig tgtsPad dimTail w nCut nCone.toNat R m6 →
      wp Γ Q X (K (okR, ())) m6) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [.bool])
        "cec_read_cone" (Arg.var cxPtr, Arg.var nCone, ()) K) m := by
  apply wp_call_of_spec; apply hReadCone; simp only [vals, Arg.val]
  refine ⟨s5, hintsBs, cone,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w) +
          BitVec.ofNat 64 (((w + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artCutConstMem s b probBs tgtsPad dimTail w nCut nCone.toNat R,
    hstr5, by rw [show s5.new_len = s.new_len by rw [hs50], hconeL]; exact hnewLeCap, ?_, ?_⟩
  · unfold artCutWorkMem at hm
    rw [hcx, show s5.cone_buf = s.cone_buf by rw [hs50],
      show s5.hints_ptr = s.hints_ptr by rw [hs50]]
    framecalc using hm
  · intro okR s6 cone1 m6 hm6 hcone1L hokR hfailR
    have hcases : s6 = { s with hints_pos := s6.hints_pos } ∧
        StreamReadable s6.hints_ptr s6.hints_pos s6.hints_end hintsBs := by
      cases okR
      · obtain ⟨hs6, hge, hle⟩ := hfailR rfl
        exact ⟨by rw [← hs6, hs50], by rw [← hs6]; exact ⟨hge, hle, hstr5.2.2⟩⟩
      · obtain ⟨hpos6, hs6, hrcOk⟩ := hokR rfl
        refine ⟨by rw [← hs6, hs50], ?_⟩
        rw [← hs6]; dsimp only
        have h4nc : 4 * nCone.toNat ≤ s5.hints_end.toNat - s5.hints_pos.toNat := by
          have := hrcOk.2.1; have := hstr5.1; have := hstr5.2.2; omega
        rw [hpos6]; exact streamReadable_advance hstr5 h4nc
    refine hCont okR s6 cone1 m6 hcases.1 hcases.2 (hcone1L.trans hconeL) ?_ ?_
    · intro hok
      obtain ⟨_, _, hrcOk⟩ := hokR hok
      have hcb := hrcOk.2.2.1
      rwa [show s5.n_pi = s.n_pi by rw [hs50], show s5.new_len = s.new_len by rw [hs50]] at hcb
    · unfold artCutWorkMem
      rw [hcx, show s5.cone_buf = s.cone_buf by rw [hs50],
        show s5.hints_ptr = s.hints_ptr by rw [hs50]] at hm6
      framecalc using hm6

private theorem wp_art_clear_local_step {Γ : Env}
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    {cxPtr : BitVec 64} {nv : BitVec 32} {w nCut nCone : Nat}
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
    (hm : artCutWorkMem s s' b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail w nCut nCone R m)
    (hCont : ∀ n2l' m',
      LocalClearInv s.new_cap.toNat n2l' →
      artCutWorkMem s s' b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l' l2n cone pairs olit tgts aig tgtsPad dimTail w nCut nCone R m' →
      wp Γ Q X (K ()) m') :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [])
        "cec_clear_local" (Arg.var cxPtr, Arg.var nv, ()) K) m := by
  apply wp_call_of_spec; apply hClear; simp only [vals, Arg.val]
  refine ⟨s', n2l, l2n,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w) +
          BitVec.ofNat 64 (((w + 1) / 2) * 8)) aig ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artCutConstMem s b probBs tgtsPad dimTail w nCut nCone R,
    by rw [show s'.new_len = s.new_len by rw [hs'],
      show s'.new_cap = s.new_cap by rw [hs']]; exact hpm, ?_, ?_⟩
  · unfold artCutWorkMem at hm
    rw [hcx, show s'.node_to_local = s.node_to_local by rw [hs'],
      show s'.local_to_node = s.local_to_node by rw [hs']]
    framecalc using hm
  · intro n2l' m' hclr hm'
    rw [show s'.new_cap = s.new_cap by rw [hs']] at hclr
    refine hCont n2l' m' hclr ?_
    unfold artCutWorkMem
    rw [hcx, show s'.node_to_local = s.node_to_local by rw [hs'],
      show s'.local_to_node = s.local_to_node by rw [hs']] at hm'
    framecalc using hm'

private theorem wp_art_build_cone_step {Γ : Env}
    (hBuildCone : Γ.Has "cec_art_build_cone" cecArtBuildConeSpec)
    {cxPtr aigArg : BitVec 64} {nCone nv1 : BitVec 32} {w nCut : Nat}
    {s s6 : CecCtxState} {b : CecBufs} {d : CecHybDescState} {ng : Aig}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig0 : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs60 : s6 = { s with hints_pos := s6.hints_pos })
    (haigArg : aigArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w) +
        BitVec.ofNat 64 (((w + 1) / 2) * 8))
    (hnew : NewAigInv s b.newW ng)
    (hconeOk : ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone)
    (hcm : CutMapInv s.new_len.toNat s.new_cap.toNat nCut nv1.toNat n2l l2n)
    (ha0L : aig0.length = 1 + nCut + nCone.toNat)
    (hm : artCutWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig0 tgtsPad dimTail w nCut nCone.toNat R m)
    (hCont : ∀ okB nv2 n2l2 l2n2 aig1 m7,
      l2n2.length = s.new_cap.toNat → aig1.length = 1 + nCut + nCone.toNat →
      (okB = true → CutConeInv s ng nCut nCone.toNat nv2.toNat n2l2 l2n2 aig1) →
      (okB = false → LocalClearInv s.new_cap.toNat n2l2) →
      artCutWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l2 l2n2 cone pairs olit tgts aig1 tgtsPad dimTail w nCut nCone.toNat R m7 →
      wp Γ Q X (K (okB, nv2, ())) m7) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i32, i32]) (bs := [.bool, i32])
        "cec_art_build_cone" (Arg.var cxPtr, Arg.var aigArg, Arg.var nCone, Arg.var nv1, ()) K)
      m := by
  have hnl6 : s6.new_len = s.new_len := by rw [hs60]
  have hnc6 : s6.new_cap = s.new_cap := by rw [hs60]
  apply wp_call_of_spec; apply hBuildCone; simp only [vals, Arg.val]
  refine ⟨s6, b.newW, aig0, n2l, l2n, cone, ng, nCut,
    array (t := i32) s.subst sub ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * w)) tgts ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artCutConstMem s b probBs tgtsPad dimTail w nCut nCone.toNat R,
    by rw [hs60]; exact hnew,
    by rw [show s6.n_pi = s.n_pi by rw [hs60], hnl6]; exact hconeOk,
    by rw [hnl6, hnc6]; exact hcm, by rw [ha0L, hcm.1], ?_, ?_⟩
  · unfold artCutWorkMem at hm
    rw [hcx, show s6.new_aig = s.new_aig by rw [hs60],
      show s6.node_to_local = s.node_to_local by rw [hs60],
      show s6.local_to_node = s.local_to_node by rw [hs60],
      show s6.cone_buf = s.cone_buf by rw [hs60], haigArg]
    framecalc using hm
  · intro okB nv2 n2l2 l2n2 aig1 m7 hl2n2L haig1L hokB hfailB hm7
    rw [hnc6] at hl2n2L
    refine hCont okB nv2 n2l2 l2n2 aig1 m7 hl2n2L (by rw [haig1L, ha0L])
      (fun h => by have := hokB h; rw [hs60] at this; exact this)
      (fun h => by have := hfailB h; rwa [hnc6] at this) ?_
    unfold artCutWorkMem
    rw [hcx, show s6.new_aig = s.new_aig by rw [hs60],
      show s6.node_to_local = s.node_to_local by rw [hs60],
      show s6.local_to_node = s.local_to_node by rw [hs60],
      show s6.cone_buf = s.cone_buf by rw [hs60], haigArg] at hm7
    framecalc using hm7

private theorem wp_art_map_olit_step {Γ : Env}
    (hMapOlit : Γ.Has "cec_art_map_olit" cecArtMapOlitSpec)
    {cxPtr pairsArg olitArg : BitVec 64} {w : BitVec 32} {nCut nCone : Nat}
    {s s6 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit0 tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs60 : s6 = { s with hints_pos := s6.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (hoArg : olitArg = s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat))
    (hw128 : w.toNat ≤ 128) (hpL : pairs.length = 2 * w.toNat) (ho0L : olit0.length = 2 * w.toNat)
    (hn2lL : n2l.length = s.new_cap.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hnewCapBd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (hpairsBd : ∀ j, j < 2 * w.toNat → ∃ l, pairs[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat)
    (hn2lBd : ∀ nd v, nd < s.new_cap.toNat → n2l[nd]? = some v → v ≠ cecNone32 →
      v.toNat < s.new_len.toNat)
    (hm : artCutWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit0 tgts aig tgtsPad dimTail w.toNat nCut nCone R m)
    (hCont : ∀ okOl olit1 m8,
      olit1.length = 2 * w.toNat →
      (okOl = true → CutOlitMapped n2l pairs olit1 (2 * w.toNat)) →
      artCutWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs olit1 tgts aig tgtsPad dimTail w.toNat nCut nCone R m8 →
      wp Γ Q X (K (okOl, ())) m8) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32]) (bs := [.bool])
        "cec_art_map_olit" (Arg.var cxPtr, Arg.var pairsArg, Arg.var olitArg, Arg.var w, ()) K)
      m := by
  have hnl6 : s6.new_len = s.new_len := by rw [hs60]
  have hnc6 : s6.new_cap = s.new_cap := by rw [hs60]
  apply wp_call_of_spec; apply hMapOlit; simp only [vals, Arg.val]
  refine ⟨s6, n2l, pairs, olit0,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
          BitVec.ofNat 64 (8 * w.toNat)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
          BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8)) aig ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artCutConstMem s b probBs tgtsPad dimTail w.toNat nCut nCone R,
    hw128, hpL, ho0L, by rw [hnc6]; exact hn2lL, by rw [hnl6, hnc6]; exact hnewLeCap,
    by rw [hnc6]; exact hnewCapBd, by rw [hnl6]; exact hpairsBd,
    by rw [hnl6, hnc6]; exact hn2lBd, ?_, ?_⟩
  · unfold artCutWorkMem at hm
    rw [hcx, show s6.node_to_local = s.node_to_local by rw [hs60], hpArg, hoArg]
    framecalc using hm
  · intro okOl olit1 m8 ho1L hokOl hm8
    refine hCont okOl olit1 m8 ho1L hokOl ?_
    unfold artCutWorkMem
    rw [hcx, show s6.node_to_local = s.node_to_local by rw [hs60], hpArg, hoArg] at hm8
    framecalc using hm8

private theorem wp_art_read_targets_step {Γ : Env}
    (hReadTgts : Γ.Has "cec_art_read_targets" cecArtReadTargetsSpec)
    {cxPtr pairsArg tgtsArg : BitVec 64} {w : BitVec 32} {nCut nCone : Nat}
    {s s6 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts0 : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs60 : s6 = { s with hints_pos := s6.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (htArg : tgtsArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (8 * w.toNat))
    (hw128 : w.toNat ≤ 128) (hSub : SubstInv s sub)
    (hstr6 : StreamReadable s6.hints_ptr s6.hints_pos s6.hints_end hintsBs)
    (hpL : pairs.length = 2 * w.toNat) (ht0L : tgts0.length = w.toNat)
    (hm : artCutWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts0 aig tgtsPad dimTail w.toNat nCut nCone R m)
    (hCont : ∀ okT s7 tgts1 m10,
      s7 = { s with hints_pos := s7.hints_pos } →
      StreamReadable s7.hints_ptr s7.hints_pos s7.hints_end hintsBs →
      tgts1.length = w.toNat →
      (okT = true → CutTargetsOk s sub pairs tgts1 w.toNat) →
      artCutWorkMem s s7 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs olit tgts1 aig tgtsPad dimTail w.toNat nCut nCone R m10 →
      wp Γ Q X (K (okT, ())) m10) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32]) (bs := [.bool])
        "cec_art_read_targets" (Arg.var cxPtr, Arg.var pairsArg, Arg.var tgtsArg, Arg.var w, ()) K)
      m := by
  apply wp_call_of_spec; apply hReadTgts; simp only [vals, Arg.val]
  refine ⟨s6, sub, pairs, tgts0, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.node_to_local n2l ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat)) olit ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
          BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8)) aig ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artCutConstMem s b probBs tgtsPad dimTail w.toNat nCut nCone R,
    hw128, by rw [hs60]; exact hSub, hstr6, hpL, ht0L, ?_, ?_⟩
  · unfold artCutWorkMem at hm
    rw [hcx, show s6.subst = s.subst by rw [hs60],
      show s6.hints_ptr = s.hints_ptr by rw [hs60], hpArg, htArg]
    framecalc using hm
  · intro okT s7 tgts1 m10 hs7 hstr7 ht1L hokT hm10
    have hs70 : s7 = { s with hints_pos := s7.hints_pos } := by rw [hs7, hs60]
    refine hCont okT s7 tgts1 m10 hs70 hstr7 ht1L
      (fun h => by have := hokT h; rw [hs60] at this; exact this) ?_
    unfold artCutWorkMem
    rw [hcx, show s6.subst = s.subst by rw [hs60],
      show s6.hints_ptr = s.hints_ptr by rw [hs60], hpArg, htArg] at hm10
    framecalc using hm10

private theorem wp_jnz_bool {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {b : Bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hf : b = false → wp Γ Q X f m) (ht : b = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.jnz (Arg.var b) t f) m :=
  ⟨ht, hf⟩

private theorem wp_ret_imm {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {v : Bool} {m : Mem 64} (h : Q (v, ()) m) :
    wp Γ Q X (Expr.ret (Arg.imm v, ())) m := by
  simpa only [wp, vals, Arg.val] using h

private theorem wp_art_arisca_step {Γ : Env}
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec)
    {descArg vmArg fuelArg wpArg wcArg aigVal olitVal : BitVec 64} {modeArg : Arg Val i64}
    {w nCut nCone nv2 : BitVec 32} {s s7 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {ng : Aig} {probBs hintsBs : List UInt8} {hdPtr memBase memCap : BitVec 64}
    {sub n2l n2lCone l2n cone pairs olit tgts : List (BitVec 32)} {aig : List (BitVec 64)}
    {tgtsPad dimTail : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [i64] → Expr Val Cont [.bool]}
    (hdescArg : descArg = s.dimacs_buf) (hmodeArg : modeArg.val = 2#64)
    (hvmArg : vmArg = s.vm_ctx) (hfuelArg : fuelArg = s7.wasm_fuel)
    (hwpArg : wpArg = d.ar_work_ptr) (hwcArg : wcArg = d.ar_work_cap)
    (haigVal : aigVal =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (8 * w.toNat) +
        BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8))
    (holitVal : olitVal = s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat))
    (hw128 : w.toNat ≤ 128) (hcutConeLt : nCut.toNat + nCone.toNat < s.new_len.toNat)
    (hconeInv : CutConeInv s ng nCut.toNat nCone.toNat nv2.toNat n2lCone l2n aig)
    (hoL : olit.length = 2 * w.toNat)
    (hm : artCutWorkMem s s7 b d probBs hintsBs hdPtr memBase memCap aigVal olitVal
      (nCut + nCone) nCut nCone (2#32 * w)
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail w.toNat nCut.toNat nCone.toNat R m)
    (hCont : ∀ ret m11,
      (ret = 20#64 → ariscaCircuitProp 2#32
        (ariscaAigOfBitblast (cutAigOfWords nCut.toNat nCone.toNat aig)
          (olit.map UInt32.ofBitVec))) →
      artCutWorkMem s s7 b d probBs hintsBs hdPtr memBase memCap
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (8 * w.toNat) +
          BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8))
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat))
        (nCut + nCone) nCut nCone (2#32 * w)
        sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail w.toNat nCut.toNat nCone.toNat R m11 →
      wp Γ Q X (K (ret, ())) m11) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        "arisca_full_solve_and_check_aig"
        (Arg.var descArg, modeArg, Arg.var vmArg, Arg.var fuelArg,
          Arg.var wpArg, Arg.var wcArg, ()) K) m := by
  let olitPtr := s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat)
  let aigPtr := olitPtr + BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8)
  let gCut := cutAigOfWords nCut.toNat nCone.toNat aig
  let gAr := ariscaAigOfBitblast gCut (olit.map UInt32.ofBitVec)
  have hrep := cut_aig_arraysRep (olit := olit) hconeInv
  have hM : (nCut + nCone).toNat = gAr.M := by
    have : (nCut + nCone).toNat = nCut.toNat + nCone.toNat := by
      have := s.new_len.isLt; bv_omega
    simp [gAr, gCut, ariscaAigOfBitblast, cutAigOfWords, this]
  have hA : nCone.toNat = gAr.ands.length := by
    simp [gAr, gCut, ariscaAigOfBitblast, cutAigOfWords]
  have hO : (2#32 * w).toNat = gAr.outs.length := by
    have h2w : (2#32 * w).toNat = 2 * w.toNat := by bv_omega
    simp [gAr, ariscaAigOfBitblast, hoL, h2w]
  let RafterAr :=
    cecCtxMem s.work_base s7 ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
    array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
    array (t := i32) s.cone_buf cone ⋆ array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
    array (t := i32) (olitPtr + BitVec.ofNat 64 (8 * w.toNat)) tgts ⋆
    bytesMem s.hints_ptr hintsBs ⋆ cecHybDescMem hdPtr d ⋆
    artCutConstMem s b probBs tgtsPad dimTail w.toNat nCut.toNat nCone.toNat R
  have hmWasm :
      (cecWasmMem s.vm_ctx memBase memCap ⋆
        (arAigDescMem s.dimacs_buf aigPtr olitPtr (nCut + nCone) nCut nCone (2#32 * w) ⋆
          array64 aigPtr aig ⋆ array (t := i32) olitPtr olit ⋆
          region d.ar_work_ptr d.ar_work_cap.toNat ⋆ RafterAr)) m := by
    rw [haigVal, holitVal] at hm
    unfold artCutWorkMem cecHybExtraMem at hm
    dsimp only [RafterAr, aigPtr, olitPtr]
    framecalc using hm
  obtain ⟨memLen, hWasmPre⟩ := (cecWasmMem_sep_iff _ _ _ _ _).mp hmWasm
  apply wp_call_of_spec; apply hArisca; simp only [vals]
  rw [hmodeArg]; simp only [Arg.val]
  rw [hdescArg, hvmArg, hfuelArg, hwpArg, hwcArg]
  refine ⟨gAr, aig, olit, aigPtr, olitPtr, memBase, memLen, memCap,
    nCut + nCone, nCut, nCone, 2#32 * w, RafterAr, hrep, hM, rfl, hA, hO, hWasmPre, ?_⟩
  intro ret m11 hret hWasmPost
  obtain ⟨memLen', _, hWasmPost'⟩ := hWasmPost
  have hm11Back := (cecWasmMem_sep_iff _ _ _ _ _).mpr ⟨memLen', hWasmPost'⟩
  refine hCont ret m11 (fun h => (hret h).2) ?_
  unfold artCutWorkMem cecHybExtraMem
  dsimp only [RafterAr, aigPtr, olitPtr] at hm11Back
  framecalc using hm11Back

private theorem wp_art_commit_step {Γ : Env}
    (hCommit : Γ.Has "cec_art_commit" cecArtCommitSpec)
    {cxPtr pairsArg tgtsArg : BitVec 64} {w : BitVec 32} {nCut nCone : Nat}
    {s s7 : CecCtxState} {b : CecBufs} {d : CecHybDescState} {orig ng : Aig}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs70 : s7 = { s with hints_pos := s7.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (htArg : tgtsArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (8 * w.toNat))
    (hw128 : w.toNat ≤ 128) (hngLen : s.new_len.toNat = ng.A + 1 + ng.nodes.size)
    (hSub : SubstInv s sub)
    (hOk : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (hTgts : CutTargetsOk s sub pairs tgts w.toNat)
    (hpL : pairs.length = 2 * w.toNat)
    (hequiv : ∀ j, j < w.toNat → ∃ l r,
      pairs[j]? = some l ∧ pairs[w.toNat + j]? = some r ∧
      r.toNat / 2 < s.new_len.toNat ∧
      ∀ ρ : Nat → Bool, ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r))
    (hm : artCutWorkMem s s7 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig tgtsPad dimTail w.toNat nCut nCone R m)
    (hCont : ∀ sub1 m12,
      SubstInv s7 sub1 →
      SubstOk orig ng (sub1.map UInt32.ofBitVec).toArray s7.cur.toNat →
      artCutWorkMem s s7 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub1 n2l l2n cone pairs olit tgts aig tgtsPad dimTail w.toNat nCut nCone R m12 →
      wp Γ Q X (K ()) m12) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32]) (bs := [])
        "cec_art_commit" (Arg.var cxPtr, Arg.var pairsArg, Arg.var tgtsArg, Arg.var w, ()) K)
      m := by
  apply wp_call_of_spec; apply hCommit; simp only [vals, Arg.val]
  refine ⟨s7, sub, pairs, tgts, orig, ng,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.node_to_local n2l ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat)) olit ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
          BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8)) aig ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artCutConstMem s b probBs tgtsPad dimTail w.toNat nCut nCone R,
    hw128, by rw [hs70]; exact hngLen, by rw [hs70]; exact hSub, by rw [hs70]; exact hOk,
    by rw [hs70]; exact hTgts, hpL, by rw [show s7.new_len = s.new_len by rw [hs70]]; exact hequiv,
    ?_, ?_⟩
  · unfold artCutWorkMem at hm
    rw [hcx, show s7.subst = s.subst by rw [hs70], hpArg, htArg]
    framecalc using hm
  · intro sub1 m12 hsub1 hsok1 hm12
    refine hCont sub1 m12 hsub1 hsok1 ?_
    unfold artCutWorkMem
    rw [hcx, show s7.subst = s.subst by rw [hs70], hpArg, htArg] at hm12
    framecalc using hm12

private theorem bv64_tgts_bytes_eq (w : BitVec 32) (hw : w.toNat ≤ 128) :
    ((w.setWidth 64 + (1 : BitVec 64)) >>> (1 : BitVec 64)) * (8 : BitVec 64) =
      BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (((w.toNat % 2 ^ 64 + 1) % 2 ^ 64) >>> 1) * 8 % 2 ^ 64 = _
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : w.toNat + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (w.toNat + 1) / 2 * 8 < 2 ^ 64)]

private theorem bv64_8_mul_w_eq (w : BitVec 32) (hw : w.toNat ≤ 128) :
    (8 : BitVec 64) * w.setWidth 64 = BitVec.ofNat 64 (8 * w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change 8 * (w.toNat % 2 ^ 64) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * w.toNat < 2 ^ 64)]

private theorem bv64_pairs_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2) :
    b1 + (32 : BitVec 64) = b2 + 32#64 := by rw [hb]; rfl

private theorem bv64_olit_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2) {w : BitVec 32}
    (hw : w.toNat ≤ 128) :
    b1 + (32 : BitVec 64) + (8 : BitVec 64) * w.setWidth 64 =
      b2 + 32#64 + BitVec.ofNat 64 (8 * w.toNat) := by
  rw [bv64_pairs_ptr_eq hb, bv64_8_mul_w_eq w hw]

private theorem bv64_tgts_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2) {w : BitVec 32}
    (hw : w.toNat ≤ 128) :
    b1 + (32 : BitVec 64) + (8 : BitVec 64) * w.setWidth 64 + (8 : BitVec 64) * w.setWidth 64 =
      b2 + 32#64 + BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (8 * w.toNat) := by
  rw [bv64_olit_ptr_eq hb hw, bv64_8_mul_w_eq w hw]

private theorem bv64_aig_ptr_eq {b1 b2 : BitVec 64} (hb : b1 = b2) {w : BitVec 32}
    (hw : w.toNat ≤ 128) :
    b1 + (32 : BitVec 64) + (8 : BitVec 64) * w.setWidth 64 + (8 : BitVec 64) * w.setWidth 64 +
      ((w.setWidth 64 + (1 : BitVec 64)) >>> (1 : BitVec 64)) * (8 : BitVec 64) =
      b2 + 32#64 + BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (8 * w.toNat) +
        BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8) := by
  rw [bv64_tgts_ptr_eq hb hw, bv64_tgts_bytes_eq w hw]

/-- WP soundness proof for `cec_check_equiv_art_cut` against `cecCheckEquivArtCutSpec`. -/
public theorem cec_check_equiv_art_cut_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (hReadPairs : Γ.Has "cec_art_read_pairs" cecArtReadPairsSpec)
    (hMapCut : Γ.Has "cec_art_map_cut" cecArtMapCutSpec)
    (hBuildCone : Γ.Has "cec_art_build_cone" cecArtBuildConeSpec)
    (hMapOlit : Γ.Has "cec_art_map_olit" cecArtMapOlitSpec)
    (hReadTgts : Γ.Has "cec_art_read_targets" cecArtReadTargetsSpec)
    (hCommit : Γ.Has "cec_art_commit" cecArtCommitSpec)
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec) :
    ∀ xs m Q X, cecCheckEquivArtCutSpec xs m Q X →
      Func.wp Γ cec_check_equiv_art_cut_body xs m Q X := by
  rintro ⟨cxPtr, hdPtr, opLen, ⟨⟩⟩ m Q X
    ⟨s, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R, hcx, hex, hne, hm, hQ⟩
  have hmAt := hm
  unfold cecFullMem cecArenaMem at hmAt
  rw [← hcx, cecCtxMem_eq_At] at hmAt
  unfold Func.wp cec_check_equiv_art_cut_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ false s b m hex rfl hm
    · ftactic => exact hQ false s b m hex rfl hm
    · ftactic =>
      clear hmAt
      apply wp_hint_u32_art hHint _ hcx hne hex hm
      · intro hmF
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s b m hex rfl hmF)) (fun h => by cases h)
      intro w s1 m1 hs1 hex1 hm1
      clear hm
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hcx1 : cxPtr = s1.work_base := by rw [← hs1]; exact hcx
      apply wp_hint_u32_art hHint _ hcx1 hne hex1 hm1
      · intro hmF1
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s1 b m1 hex1 hs1.symm hmF1))
          (fun h => by cases h)
      intro nCut s2 m2 hs2 hex2 hm2
      clear hm1
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs20 : { s with hints_pos := s2.hints_pos } = s2 := by rw [← hs2, ← hs1]
      have hcx2 : cxPtr = s2.work_base := by rw [← hs20]; exact hcx
      apply wp_hint_u32_art hHint _ hcx2 hne hex2 hm2
      · intro hmF2
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s2 b m2 hex2 hs20.symm hmF2))
          (fun h => by cases h)
      intro nCone s3 m3 hs3 hex3 hm3
      clear hm2
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs30 : s3 = { s with hints_pos := s3.hints_pos } := by rw [← hs3, ← hs20]
      have hcx3 : cxPtr = s3.work_base := by rw [hs30]; exact hcx
      have hm3At := hm3
      unfold cecFullMem cecArenaMem at hm3At
      rw [← hcx3, cecCtxMem_eq_At] at hm3At
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic =>
          clear hm3At
          have hw128 : w.toNat ≤ 128 := by bv_omega
          have hnewCapBd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat :=
            hex.1.2.2.1.2.2.2.2.1
          have hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat := hex.1.2.2.1.2.2.2.1
          have hnew1 : 1 ≤ s.new_len.toNat := by have := hex.1.2.2.1.2.2.1; omega
          have hcutConeLt : nCut.toNat + nCone.toNat < s.new_len.toNat := by
            have hnl3 : s3.new_len = s.new_len := by rw [hs30]
            rw [← hnl3]; bv_omega
          have hdimCapEq : s3.dimacs_cap = s.dimacs_cap := by rw [hs30]
          have hdimBufEq : s3.dimacs_buf = s.dimacs_buf := by rw [hs30]
          have hneedLe :
              32 + 16 * w.toNat + ((w.toNat + 1) / 2) * 8 +
                8 * (1 + nCut.toNat + nCone.toNat) ≤ s.dimacs_cap.toNat := by
            have hcapBd : s.new_cap.toNat ≤ 71303168 := by
              unfold cecMaxNodesNat cecMaxOutNat at hnewCapBd; omega
            have hneedRaw := hc
            rw [hdimCapEq] at hneedRaw
            have hw64 : w.toNat < 2 ^ 64 := Nat.lt_trans w.isLt (by decide)
            have hdc64 : s.dimacs_cap.toNat < 2 ^ 64 := Nat.lt_trans s.dimacs_cap.isLt (by decide)
            have hw1_64 : w.toNat + 1 < 2 ^ 64 := by omega
            simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
              BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
              Nat.mod_eq_of_lt hw64, Nat.mod_eq_of_lt hdc64,
              show (32 : BitVec 64).toNat = 32 from rfl,
              show (16 : BitVec 64).toNat = 16 from rfl,
              show (8 : BitVec 64).toNat = 8 from rfl,
              show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt hw1_64] at hneedRaw
            have htot64 : 1 + nCut.toNat + nCone.toNat < 2 ^ 64 := by omega
            have hall64 : 32 + 16 * w.toNat + (w.toNat + 1) / 2 * 8 +
                8 * (1 + nCut.toNat + nCone.toNat) < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt htot64, Nat.mod_eq_of_lt hall64] at hneedRaw
            omega
          have hdimLen3 : b.dimBs.length = s.dimacs_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hlayL2n : b.l2n.length = s.new_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hlayCone : b.cone.length = s.new_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hm3SplitPrep :
              (bytesMem s.dimacs_buf b.dimBs ⋆
                (cecCtxMem s.work_base s3 ⋆ array64 s.orig_aig b.origW ⋆
                  array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
                  bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
                  array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
                  array (t := i32) s.node_to_local b.n2l ⋆
                  array (t := i32) s.local_to_node b.l2n ⋆
                  array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
                  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
                  bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆
                  cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R)) m3 := by
            unfold cecFullMem cecArenaMem at hm3; rw [hs30] at hm3; framecalc using hm3
          obtain ⟨aigP0, olitP0, M0, I0, A0, O0, pairs0, olit0, tgts0, tgtsPad,
            aig0, dimTail, hp0L, ho0L, ht0L, hpadL, ha0L, htailL, hmSplit⟩ :=
            dimBs_split_art (w := w.toNat) (nCut := nCut.toNat) (nCone := nCone.toNat)
              (by omega) (by have := s.dimacs_cap.isLt; omega) hm3SplitPrep
          rw [hdimLen3] at htailL
          have hstr3 : StreamReadable s3.hints_ptr s3.hints_pos s3.hints_end hintsBs := by
            have := hex3.2.2.2.2.1; simp only [hne, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          have hmS : artCutWorkMem s s3 b d probBs hintsBs hdPtr memBase memCap aigP0 olitP0
              M0 I0 A0 O0 b.sub b.n2l b.l2n b.cone pairs0 olit0 tgts0 aig0 tgtsPad dimTail
              w.toNat nCut.toNat nCone.toNat R m3 := by
            unfold artCutWorkMem artCutConstMem; dsimp only; framecalc using hmSplit
          clear hm3 hm3SplitPrep hmSplit hex1 hex2 hex3 hs1 hs2 hs3 hs20 hcx1 hcx2 hcx3 hdimCapEq
          -- Step 1: cec_art_read_pairs
          apply wp_art_read_pairs_step hReadPairs hcx hs30 (bv64_pairs_ptr_eq hdimBufEq) hstr3
            hp0L hmS
          intro okP _cnt s4 pairs1 m4 hs40 hstr4 hp1L hokP hm4
          clear hmS
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_cut_exit_clean false hex hs40
              (by rw [hs40]; exact hex.1.2.2.2.2.1) (by rw [hs40]; exact hex.2.1)
              hex.1.2.2.2.2.2.2 hlayL2n hlayCone hstr4 hne hp1L ho0L ht0L hpadL
              ha0L htailL hneedLe hm4 hQ)
          intro hokPt
          have hpairsBd := hokP hokPt
          -- Step 2: cec_art_map_cut
          apply wp_art_map_cut_step hMapCut hcx hs40 hnew1 hnewLeCap
            hex.1.2.2.2.2.2.2 hlayL2n hstr4 hm4
          intro okM nv1 s5 n2l1 l2n1 m5 hs50 hstr5 hl2n1L hokM hfailM hm5
          clear hm4
          apply wp_jnz_bool
          · intro hokMf
            exact wp_ret_imm (art_cut_exit_clean false hex hs50
              (by rw [hs50]; exact hex.1.2.2.2.2.1) (by rw [hs50]; exact hex.2.1)
              (hfailM hokMf) hl2n1L hlayCone hstr5 hne hp1L ho0L ht0L hpadL
              ha0L htailL hneedLe hm5 hQ)
          intro hokMt
          have hcm1 := hokM hokMt
          -- Step 3: cec_read_cone
          apply wp_art_read_cone_step hReadCone hcx hs50 hstr5 hlayCone hnewLeCap hm5
          intro okR s6 cone1 m6 hs60 hstr6 hcone1L hokR hm6
          clear hm5
          apply wp_jnz_bool
          · intro _
            apply wp_art_clear_local_step hClear hcx hs60 hcm1.2.1 hm6
            intro n2lC m7 hclrC hm7
            exact wp_ret_imm (art_cut_exit_clean false hex hs60
              (by rw [hs60]; exact hex.1.2.2.2.2.1) (by rw [hs60]; exact hex.2.1)
              hclrC hl2n1L hcone1L hstr6 hne hp1L ho0L ht0L hpadL ha0L htailL
              hneedLe hm7 hQ)
          intro hokRt
          have hrcOk := hokR hokRt
          -- Step 4: cec_art_build_cone
          apply wp_art_build_cone_step hBuildCone hcx hs60
            (bv64_aig_ptr_eq hdimBufEq hw128) hex.1.2.2.1 hrcOk hcm1 ha0L hm6
          intro okB nv2 n2l2 l2n2 aig1 m7 hl2n2L haig1L hokB hfailB hm7
          clear hm6
          apply wp_jnz_bool
          · intro hokBf
            exact wp_ret_imm (art_cut_exit_clean false hex hs60
              (by rw [hs60]; exact hex.1.2.2.2.2.1) (by rw [hs60]; exact hex.2.1)
              (hfailB hokBf) hl2n2L hcone1L hstr6 hne hp1L ho0L ht0L
              hpadL haig1L htailL hneedLe hm7 hQ)
          intro hokBt
          have hconeInv := hokB hokBt
          have hn2l2Bd : ∀ nd v, nd < s.new_cap.toNat → n2l2[nd]? = some v →
              v ≠ cecNone32 → v.toNat < s.new_len.toNat := by
            intro nd v hnd hv hneV
            have hlt := conePartialMap_lookup_v_lt hconeInv.2.2.1 s.new_cap.isLt hnd hv hneV
            have := hconeInv.2.2.1.2.2.1; omega
          -- Step 5: cec_art_map_olit
          apply wp_art_map_olit_step hMapOlit hcx hs60
            (bv64_pairs_ptr_eq hdimBufEq) (bv64_olit_ptr_eq hdimBufEq hw128)
            hw128 hp1L ho0L hconeInv.2.2.1.1 hnewLeCap hnewCapBd hpairsBd hn2l2Bd hm7
          intro okOl olit1 m8 ho1L hokOl hm8
          clear hm7
          -- Step 6: cec_clear_local
          apply wp_art_clear_local_step hClear hcx hs60 hconeInv.2.2.1 hm8
          intro n2l3 m9 hclr3 hm9
          clear hm8
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_cut_exit_clean false hex hs60
              (by rw [hs60]; exact hex.1.2.2.2.2.1) (by rw [hs60]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr6 hne hp1L ho1L ht0L hpadL haig1L htailL
              hneedLe hm9 hQ)
          intro hokOlt
          have holitMap := hokOl hokOlt
          -- Step 7: cec_art_read_targets
          apply wp_art_read_targets_step hReadTgts hcx hs60
            (bv64_pairs_ptr_eq hdimBufEq) (bv64_tgts_ptr_eq hdimBufEq hw128)
            hw128 hex.1.2.2.2.2.1 hstr6 hp1L ht0L hm9
          intro okT s7 tgts1 m10 hs70 hstr7 ht1L hokT hm10
          clear hm9
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_cut_exit_clean false hex hs70
              (by rw [hs70]; exact hex.1.2.2.2.2.1) (by rw [hs70]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr7 hne hp1L ho1L ht1L hpadL haig1L
              htailL hneedLe hm10 hQ)
          intro hokTt
          have htgtsOk := hokT hokTt
          have hm10Unf :
              (Eq ((toCecCtx s7).toBytes.At cxPtr) ⋆
                cell64 s3.dimacs_buf aigP0 ⋆ cell64 (s3.dimacs_buf + 8#64) olitP0 ⋆
                cell (t := i32) (s3.dimacs_buf + 16#64) M0 ⋆
                cell (t := i32) (s3.dimacs_buf + 20#64) I0 ⋆
                cell (t := i32) (s3.dimacs_buf + 24#64) A0 ⋆
                cell (t := i32) (s3.dimacs_buf + 28#64) O0 ⋆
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
                  (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat)) olit1 ⋆
                array (t := i32)
                  (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
                    BitVec.ofNat 64 (8 * w.toNat)) tgts1 ⋆
                array64
                  (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
                    BitVec.ofNat 64 (8 * w.toNat) +
                    BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8)) aig1 ⋆
                bytesMem s.hints_ptr hintsBs ⋆
                artCutConstMem s b probBs tgtsPad dimTail
                  w.toNat nCut.toNat nCone.toNat R) m10 := by
            unfold artCutWorkMem arAigDescMem cecHybExtraMem cecHybDescMem at hm10
            rw [← hcx, cecCtxMem_eq_At, ← hdimBufEq] at hm10
            framecalc using hm10
          clear hm10
          sym =>
            fsteps_nogrp
            ftactic =>
              -- Step 8: arisca_full_solve_and_check_aig
              apply wp_art_arisca_step hArisca hdimBufEq rfl (by rw [hs70]) rfl rfl rfl
                (aigVal := s3.dimacs_buf + 32#64 + 8#64 * w.setWidth 64 +
                  8#64 * w.setWidth 64 + ((w.setWidth 64 + 1#64) >>> 1) * 8#64)
                (olitVal := s3.dimacs_buf + 32#64 + 8#64 * w.setWidth 64)
                (by rw [hdimBufEq]
                    have h8w : 8#64 * w.setWidth 64 = BitVec.ofNat 64 (8 * w.toNat) := by
                      apply BitVec.eq_of_toNat_eq
                      simp [BitVec.toNat_mul, BitVec.toNat_setWidth]
                    have hpad : ((w.setWidth 64 + 1#64) >>> 1) * 8#64 =
                        BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8) := by
                      apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_add,
                        BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, Nat.pow_one,
                        BitVec.toNat_ofNat]
                      have := w.isLt
                      rw [Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : w.toNat + 1 < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64)]
                    rw [h8w, hpad])
                (by rw [hdimBufEq]; apply BitVec.eq_of_toNat_eq
                    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth])
                hw128 hcutConeLt hconeInv ho1L
              · unfold artCutWorkMem arAigDescMem cecHybExtraMem cecHybDescMem
                rw [← hcx, cecCtxMem_eq_At, ← hdimBufEq]
                framecalc
              intro ret m11 hret hm11
              sym =>
                fsteps_nogrp
                · ftactic =>
                  exact art_cut_exit_clean false hex hs70
                    (by rw [hs70]; exact hex.1.2.2.2.2.1) (by rw [hs70]; exact hex.2.1)
                    hclr3 hl2n2L hcone1L hstr7 hne hp1L ho1L ht1L hpadL
                    haig1L htailL hneedLe hm11 hQ
                · ftactic =>
                  have hmiter := cut_miter_sound hconeInv holitMap (hret (by assumption))
                  have hequiv : ∀ j, j < w.toNat → ∃ l r,
                      pairs1[j]? = some l ∧ pairs1[w.toNat + j]? = some r ∧
                      r.toNat / 2 < s.new_len.toNat ∧
                      ∀ ρ : Nat → Bool,
                        ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r) := by
                    intro j hj
                    obtain ⟨l, r, hpl, hpr, hev⟩ := hmiter j hj
                    obtain ⟨r', hpr', hrBd⟩ := hpairsBd (w.toNat + j) (by omega)
                    rw [Option.some.inj (hpr'.symm.trans hpr)] at hrBd
                    exact ⟨l, r, hpl, hpr, hrBd, hev⟩
                  -- Step 9: cec_art_commit
                  apply wp_art_commit_step hCommit hcx hs70
                    (bv64_pairs_ptr_eq hdimBufEq) (bv64_tgts_ptr_eq hdimBufEq hw128) hw128
                    hex.1.2.2.1.2.2.1 hex.1.2.2.2.2.1 hex.2.1 htgtsOk hp1L hequiv hm11
                  intro sub1 m12 hsub1 hsok1 hm12
                  exact wp_ret_imm (art_cut_exit_clean true hex hs70 hsub1 hsok1
                    hclr3 hl2n2L hcone1L hstr7 hne hp1L ho1L ht1L
                    hpadL haig1L htailL hneedLe hm12 hQ)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
