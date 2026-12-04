/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_exec_hint_op
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_strash_step
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_check_equiv_sat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_check_output_sat
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_check_equiv_sim
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_cex_pi
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_exec_hint_op` (`Proofs.Driver.cec_exec_hint_op`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Bitblast.Ref

private theorem wp_hint_u32_exec {Γ : Env}
    (hHint : ∀ xs m Q X, cecHintU32Spec xs m Q X →
      Γ "cec_hint_u32" [i64] [.bool, i32] xs m Q X)
    {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (K : Tup Val [.bool, i32] → Expr Val Cont [.bool])
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m)
    (hFail : (cecFullMem s b probBs hintsBs ⋆ R) m →
      wp Γ Q X (K (false, 0#32, ())) m)
    (hOk : ∀ v s' m',
      { s with hints_pos := s'.hints_pos } = s' →
      CecExecInv s' b probBs hintsBs orig ng outs →
      (cecFullMem s' b probBs hintsBs ⋆ R) m' →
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
      bytesMem s.prob_ptr probBs ⋆ R,
    hhints.1, hhints.2.2, ?_, ?_⟩
  · unfold cecFullMem at hm
    rw [cecArenaMem_eq_initTables, ← hcx] at hm
    framecalc using hm
  · by_cases hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧
        4 ≤ s.hints_end.toNat - s.hints_pos.toNat
    · simp only [hrem]
      intro m' hm'
      let s' : CecCtxState := { s with hints_pos := s.hints_pos + 4#64 }
      have hp4Lt : s.hints_pos.toNat + 4 < 2 ^ 64 := by have := s.hints_end.isLt; omega
      have hstr' : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs := by
        dsimp only [s']
        have hadd : (s.hints_pos + 4#64).toNat = s.hints_pos.toNat + 4 := by
          rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt hp4Lt]
        exact ⟨by rw [hadd]; have := hhints.1; omega, by rw [hadd]; omega, hhints.2.2⟩
      have hex' := cecExecInv_after_hintsPos hex rfl (fun _ => hstr')
      have hmFull' : (cecFullMem s' b probBs hintsBs ⋆ R) m' := by
        unfold cecFullMem
        rw [cecArenaMem_eq_initTables]
        have hw' : s'.work_base = cxPtr := hcx.symm
        rw [hw']
        framecalc using hm'
      exact hOk _ s' m' rfl hex' hmFull'
    · simp only [hrem, ↓reduceIte]
      exact hFail hm

private theorem cecExecInv_after_strash {s s' : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng ng' : Aig} {outs : List (UInt32 × UInt32)}
    {newW' : List (BitVec 64)} {sub' ht' : List (BitVec 32)}
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hStr : StrashInv s' newW' ht' ng') (hSub : SubstInv s' sub')
    (hs' : { s with cur := s'.cur, new_len := s'.new_len } = s')
    (hOk : SubstOk orig ng' (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat) :
    CecExecInv s' { b with newW := newW', sub := sub', ht := ht' } probBs hintsBs orig ng'
      outs := by
  rcases hex with ⟨⟨hlay, horig, _, _, _, hout, hn2l⟩, _, hparse, hpend, hhints, houtS, hcexS,
    hleCap⟩
  have heq := hs'.symm
  have hw := congrArg CecCtxState.work_base heq
  have hwe := congrArg CecCtxState.work_end heq
  have hol := congrArg CecCtxState.orig_len heq
  have hnc := congrArg CecCtxState.new_cap heq
  have hhc := congrArg CecCtxState.ht_cap heq
  have hdc := congrArg CecCtxState.dimacs_cap heq
  have hno := congrArg CecCtxState.n_out heq
  have hoa := congrArg CecCtxState.orig_aig heq
  have hna := congrArg CecCtxState.new_aig heq
  have hsu := congrArg CecCtxState.subst heq
  have hh := congrArg CecCtxState.ht heq
  have hou := congrArg CecCtxState.out_pairs heq
  have hn2 := congrArg CecCtxState.node_to_local heq
  have hl2 := congrArg CecCtxState.local_to_node heq
  have hcb := congrArg CecCtxState.cone_buf heq
  have hlb := congrArg CecCtxState.lits_buf heq
  have hdb := congrArg CecCtxState.dimacs_buf heq
  have hsw := congrArg CecCtxState.sub_work heq
  have hpi : s'.n_pi = s.n_pi := by simpa using congrArg CecCtxState.n_pi heq
  have hpp : s'.prob_ptr = s.prob_ptr := by rw [heq]
  have hpe : s'.prob_end = s.prob_end := by rw [heq]
  have hhp : s'.hints_ptr = s.hints_ptr := by rw [heq]
  have hpos : s'.hints_pos = s.hints_pos := by rw [heq]
  have hhe : s'.hints_end = s.hints_end := by rw [heq]
  have hoo : s'.out_ok = s.out_ok := by simpa using congrArg CecCtxState.out_ok heq
  have hcf : s'.cex_found = s.cex_found := by simpa using congrArg CecCtxState.cex_found heq
  have hlayC := hlay
  rcases hlayC with ⟨_, _, _, _, hspL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hOrigL, _, _, _, hOutL, hN2lL, hL2nL, hConeL, hLitsL, hDimL⟩
  refine ⟨⟨?_, ?_, hStr.1, hStr.2, hSub, ?_, ?_⟩, hOk, hparse, ?_, ?_, ?_, ?_, ?_⟩
  · exact cecLayoutInv_of_eq hlay hw hwe hol hnc hhc hdc hno hoa hna hsu hh hou hn2 hl2 hcb hlb
      hdb hsw (by rw [hol]; exact hOrigL) hStr.1.2.2.2.2.2.1
      hSub.1 (by rw [hol]; exact hspL)
      hStr.2.1 (by rw [hno]; exact hOutL)
      (by rw [hnc]; exact hN2lL) (by rw [hnc]; exact hL2nL)
      (by rw [hnc]; exact hConeL) hLitsL (by rw [hdc]; exact hDimL)
  · rcases horig with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, by rw [hpi]; exact h2, by rw [hol]; exact h3, by rw [hol]; exact h4,
      by rw [hol]; exact h5, fun i hi1 hi2 => by rw [hol] at hi2; exact h6 i hi1 hi2⟩
  · rcases hout with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by rw [hno]; exact h1, by rw [hno]; exact h2, by rw [hno]; exact h3,
      by rw [hno]; exact h4, fun j hj => by
        rw [hno] at hj
        obtain ⟨p, hp1, hp2, hp3, hp4⟩ := h5 j hj
        exact ⟨p, hp1, hp2, by rw [hol]; exact hp3, by rw [hol]; exact hp4⟩⟩
  · rw [hnc]; exact hn2l
  · rw [hpp, hpe]; exact hpend
  · rw [hhp, hpos, hhe]; exact hhints
  · rw [hoo]; exact houtS
  · rw [hcf]; exact hcexS
  · rw [hol, hnc]; exact hleCap

private theorem cecExecInv_after_equiv {s s' : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {sub' n2l' l2n' cone' lits' : List (BitVec 32)} {dimBs' : List UInt8}
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hs' :
      s' =
        { s with
          hints_pos := s'.hints_pos
          kissat_hdr := s'.kissat_hdr
          kitten_ok := s'.kitten_ok
          kitten_max_v := s'.kitten_max_v })
    (hSub : SubstInv s' sub')
    (hOk : SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat)
    (hN2l : LocalClearInv s.new_cap.toNat n2l')
    (hBufs : ConeSatBufsOk s' l2n' cone' lits' dimBs')
    (hStr : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs)
    (hne : ¬ hintsBs.isEmpty) :
    CecExecInv s'
      { b with
        sub := sub'
        n2l := n2l'
        l2n := l2n'
        cone := cone'
        lits := lits'
        dimBs := dimBs' }
      probBs hintsBs orig ng outs := by
  rcases hex with ⟨⟨hlay, horig, hnew, hht, _, hout, _⟩, _, hparse, hpend, _, houtS, hcexS,
    hleCap⟩
  have heq := hs'
  have hw := congrArg CecCtxState.work_base heq
  have hwe := congrArg CecCtxState.work_end heq
  have hol := congrArg CecCtxState.orig_len heq
  have hnc := congrArg CecCtxState.new_cap heq
  have hhc := congrArg CecCtxState.ht_cap heq
  have hdc := congrArg CecCtxState.dimacs_cap heq
  have hno := congrArg CecCtxState.n_out heq
  have hoa := congrArg CecCtxState.orig_aig heq
  have hna := congrArg CecCtxState.new_aig heq
  have hsu := congrArg CecCtxState.subst heq
  have hh := congrArg CecCtxState.ht heq
  have hou := congrArg CecCtxState.out_pairs heq
  have hn2 := congrArg CecCtxState.node_to_local heq
  have hl2 := congrArg CecCtxState.local_to_node heq
  have hcb := congrArg CecCtxState.cone_buf heq
  have hlb := congrArg CecCtxState.lits_buf heq
  have hdb := congrArg CecCtxState.dimacs_buf heq
  have hsw := congrArg CecCtxState.sub_work heq
  have hpi : s'.n_pi = s.n_pi := by simpa using congrArg CecCtxState.n_pi heq
  have hnl : s'.new_len = s.new_len := by simpa using congrArg CecCtxState.new_len heq
  have hpp : s'.prob_ptr = s.prob_ptr := by rw [heq]
  have hpe : s'.prob_end = s.prob_end := by rw [heq]
  have hoo : s'.out_ok = s.out_ok := by simpa using congrArg CecCtxState.out_ok heq
  have hcf : s'.cex_found = s.cex_found := by simpa using congrArg CecCtxState.cex_found heq
  have hlayC := hlay
  rcases hlayC with ⟨_, _, _, _, hspL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hOrigL, hNewL, _, hHtL, hOutL, _⟩
  rcases hBufs with ⟨hl2nL, hconeL, hlitsL, _, _, hdimL, _⟩
  refine ⟨⟨?_, ?_, ?_, ?_, hSub, ?_, ?_⟩, hOk, hparse, ?_, ?_, ?_, ?_, ?_⟩
  · exact cecLayoutInv_of_eq hlay hw hwe hol hnc hhc hdc hno hoa hna hsu hh hou hn2 hl2 hcb hlb
      hdb hsw (by rw [hol]; exact hOrigL) (by rw [hnc]; exact hNewL)
      hSub.1 (by rw [hol]; exact hspL)
      (by rw [hhc]; exact hHtL) (by rw [hno]; exact hOutL)
      (by rw [hnc]; exact hN2l.1) hl2nL hconeL hlitsL hdimL
  · rcases horig with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, by rw [hpi]; exact h2, by rw [hol]; exact h3, by rw [hol]; exact h4,
      by rw [hol]; exact h5, fun i hi1 hi2 => by rw [hol] at hi2; exact h6 i hi1 hi2⟩
  · rcases hnew with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, by rw [hpi]; exact h2, by rw [hnl]; exact h3, by rw [hnl, hnc]; exact h4,
      by rw [hnc]; exact h5, by rw [hnc]; exact h6, fun i hi1 hi2 => by
        rw [hnl] at hi2; exact h7 i hi1 hi2⟩
  · rcases hht with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨by rw [hhc]; exact h1, by rw [hhc]; exact h2, by rw [hhc]; exact h3,
      by rw [hhc]; exact h4, by rw [hhc, hnc]; exact h5,
      fun sl hsl => by rw [hhc] at hsl; rw [hpi, hnl]; exact h6 sl hsl,
      fun i j hi hj => by rw [hhc] at hi hj; exact h7 i j hi hj,
      fun nid hn1 hn2 => by
        rw [hpi] at hn1; rw [hnl] at hn2; rw [hhc]; exact h8 nid hn1 hn2,
      fun sl idx hsl => by rw [hhc] at hsl; rw [hhc]; exact h9 sl idx hsl⟩
  · rcases hout with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by rw [hno]; exact h1, by rw [hno]; exact h2, by rw [hno]; exact h3,
      by rw [hno]; exact h4, fun j hj => by
        rw [hno] at hj
        obtain ⟨p, hp1, hp2, hp3, hp4⟩ := h5 j hj
        exact ⟨p, hp1, hp2, by rw [hol]; exact hp3, by rw [hol]; exact hp4⟩⟩
  · rw [hnc]; exact hN2l
  · rw [hpp, hpe]; exact hpend
  · simpa [hne] using hStr
  · rw [hoo]; exact houtS
  · rw [hcf]; exact hcexS
  · rw [hol, hnc]; exact hleCap

private theorem wp_exec_strash {Γ : Env}
    (hStr : ∀ xs m Q X, cecStrashStepSpec xs m Q X →
      Γ "cec_strash_step" [i64, i32] [.bool] xs m Q X)
    {cxPtr : BitVec 64} {s0 s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
      CecExecInv s' b' probBs hintsBs orig ng' outs →
      s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
      s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
      s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
      s'.n_ops = s0.n_ops →
      (cecFullMem s' b' probBs hintsBs ⋆ R) m' → Q (ok, ()) m')
    (hcx : cxPtr = s.work_base) (_hne : ¬ hintsBs.isEmpty)
    (hinv : s.work_base = s0.work_base ∧ s.work_end = s0.work_end ∧
      s.prob_ptr = s0.prob_ptr ∧ s.prob_end = s0.prob_end ∧
      s.hints_ptr = s0.hints_ptr ∧ s.hints_end = s0.hints_end ∧ s.n_ops = s0.n_ops)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m)
    (okStop : Bool) (stopNode : BitVec 32) :
    wp Γ Q X
      (Expr.group (sig := [[.bool]])
        (fun _ => Blocks.cons (fun (p : Tup Val [.bool]) => Expr.ret (Arg.var p.fst, ()))
          Blocks.nil)
        fun Js =>
          Expr.jnz (Arg.var okStop)
            (Expr.call (as := [i64, i32]) (bs := [.bool]) "cec_strash_step"
              (Arg.var cxPtr, Arg.var stopNode, ())
              fun (p : Tup Val [.bool]) =>
                Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
                  (Expr.jump Js.fst (Arg.imm false, ())))
            (Expr.jump Js.fst (Arg.imm false, ()))) m := by
  refine wp_join_state1 (fun st : (Bool × CecCtxState × CecBufs × Aig) => st.1)
    (fun st m' =>
      CecExecInv st.2.1 st.2.2.1 probBs hintsBs orig st.2.2.2 outs ∧
      (st.2.1.work_base = s0.work_base ∧ st.2.1.work_end = s0.work_end ∧
       st.2.1.prob_ptr = s0.prob_ptr ∧ st.2.1.prob_end = s0.prob_end ∧
       st.2.1.hints_ptr = s0.hints_ptr ∧ st.2.1.hints_end = s0.hints_end ∧
       st.2.1.n_ops = s0.n_ops) ∧
      (cecFullMem st.2.1 st.2.2.1 probBs hintsBs ⋆ R) m') ?_ ?_
  · rintro J ⟨ok, s', b', ng'⟩ m' ⟨hex', hinv', hm'⟩
    sym =>
      fsteps
      ftactic => exact hQ ok s' b' ng' m' hex' hinv' hm'
  · intro J hJ
    by_cases hokS : okStop
    · subst hokS
      sym =>
        fsteps
        ftactic =>
          rcases hex with ⟨⟨hlay, horig, hnew, hht, hsub, hout, hn2l⟩, hsok, hparse, hpend,
            hhints, houtS, hcexS, hleCap⟩
          apply wp_call_of_spec
          apply hStr
          simp only [vals, Arg.val]
          refine ⟨s, b.origW, b.newW, b.sub, b.ht, orig, ng,
            bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
              array64 s.out_pairs b.outW ⋆ array (t := i32) s.node_to_local b.n2l ⋆
              array (t := i32) s.local_to_node b.l2n ⋆ array (t := i32) s.cone_buf b.cone ⋆
              array (t := i32) s.lits_buf b.lits ⋆ bytesMem s.dimacs_buf b.dimBs ⋆
              cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
              bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R,
            horig, ⟨hnew, hht⟩, hsub, hsok, ?_, ?_⟩
          · unfold cecFullMem at hm
            rw [cecArenaMem_eq_strashStepMem, ← hcx] at hm
            framecalc using hm
          · intro ok2 s' newW' sub' ht' ng' m' hStr' hSub' hs' hOk' hExt hm' _
            let b' : CecBufs := { b with newW := newW', sub := sub', ht := ht' }
            have hex' := cecExecInv_after_strash
              ⟨⟨hlay, horig, hnew, hht, hsub, hout, hn2l⟩, hsok, hparse, hpend,
                hhints, houtS, hcexS, hleCap⟩ hStr' hSub' hs' hOk'
            have hinv' : s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
                s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
                s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
                s'.n_ops = s0.n_ops := by
              have h1 := hinv.1; have h2 := hinv.2.1; have h3 := hinv.2.2.1
              have h4 := hinv.2.2.2.1; have h5 := hinv.2.2.2.2.1
              have h6 := hinv.2.2.2.2.2.1; have h7 := hinv.2.2.2.2.2.2
              rw [← hs']
              exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
            have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆ R) m' := by
              unfold cecFullMem
              rw [cecArenaMem_eq_strashStepMem]
              rw [show s'.work_base = cxPtr by rw [← hs', hcx],
                show s'.subst = s.subst by rw [← hs'],
                show s'.orig_len = s.orig_len by rw [← hs'],
                show s'.out_pairs = s.out_pairs by rw [← hs'],
                show s'.node_to_local = s.node_to_local by rw [← hs'],
                show s'.local_to_node = s.local_to_node by rw [← hs'],
                show s'.cone_buf = s.cone_buf by rw [← hs'],
                show s'.lits_buf = s.lits_buf by rw [← hs'],
                show s'.dimacs_buf = s.dimacs_buf by rw [← hs'],
                show s'.sub_work = s.sub_work by rw [← hs'],
                show s'.work_end = s.work_end by rw [← hs'],
                show s'.kitten_ok = s.kitten_ok by rw [← hs'],
                show s'.kitten_max_v = s.kitten_max_v by rw [← hs'],
                show s'.kissat_hdr = s.kissat_hdr by rw [← hs'],
                show s'.prob_ptr = s.prob_ptr by rw [← hs'],
                show s'.hints_ptr = s.hints_ptr by rw [← hs']]
              framecalc using hm'
            by_cases hok2' : ok2
            · subst hok2'
              sym =>
                fsteps
                ftactic => exact hJ ⟨true, s', b', ng'⟩ m' ⟨hex', hinv', hmFull'⟩
            · have hf : ok2 = false := Bool.eq_false_iff.mpr hok2'
              subst hf
              sym =>
                fsteps
                ftactic => exact hJ ⟨false, s', b', ng'⟩ m' ⟨hex', hinv', hmFull'⟩
    · have hf : okStop = false := Bool.eq_false_iff.mpr hokS
      subst hf
      sym =>
        fsteps
        ftactic => exact hJ ⟨false, s, b, ng⟩ m ⟨hex, hinv, hm⟩

private theorem wp_exec_equiv {Γ : Env}
    (hEq : ∀ xs m Q X, cecCheckEquivSatSpec xs m Q X →
      Γ "cec_check_equiv_sat" [i64, i32, i32, i32, i32] [.bool] xs m Q X)
    {cxPtr : BitVec 64} {s0 s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
      CecExecInv s' b' probBs hintsBs orig ng' outs →
      s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
      s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
      s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
      s'.n_ops = s0.n_ops →
      (cecFullMem s' b' probBs hintsBs ⋆ R) m' → Q (ok, ()) m')
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hinv : s.work_base = s0.work_base ∧ s.work_end = s0.work_end ∧
      s.prob_ptr = s0.prob_ptr ∧ s.prob_end = s0.prob_end ∧
      s.hints_ptr = s0.hints_ptr ∧ s.hints_end = s0.hints_end ∧ s.n_ops = s0.n_ops)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m)
    (target refLit flags nCone : BitVec 32) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
        "cec_check_equiv_sat"
        (Arg.var cxPtr, Arg.var target, Arg.var refLit, Arg.var flags, Arg.var nCone, ())
        fun (p : Tup Val [.bool]) => Expr.ret (Arg.var p.fst, ())) m := by
  have hexC := hex
  rcases hexC with ⟨⟨hlay, horig, hnew, hht, hsub, hout, hn2l⟩, hsok, hparse, hpend,
    hhints, houtS, hcexS⟩
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints
  have hBufs := cecModelInv_to_coneSatBufsOk hlay
  apply wp_call_of_spec
  apply hEq
  simp only [vals, Arg.val]
  refine ⟨s, b.newW, b.sub, b.n2l, b.l2n, b.cone, b.lits, b.dimBs, hintsBs, orig, ng,
    array64 s.orig_aig b.origW ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆ bytesMem s.prob_ptr probBs ⋆ R,
    hcx, hnew, hsub, hsok, hn2l, hBufs, hhints, ?_, ?_⟩
  · unfold cecFullMem at hm
    rw [cecArenaMem_eq_coneSatMem] at hm
    framecalc using hm
  · intro ok s' sub' n2l' l2n' cone' lits' dimBs' m' hs' hSub' hOk' hN2l' hBufs' hStr' hm' _
    let b' : CecBufs :=
      { b with sub := sub', n2l := n2l', l2n := l2n',
               cone := cone', lits := lits', dimBs := dimBs' }
    have hex' := cecExecInv_after_equiv hex hs' hSub' hOk' hN2l' hBufs' hStr' hne
    have hinv' : s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
        s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
        s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
        s'.n_ops = s0.n_ops := by
      have h1 := hinv.1; have h2 := hinv.2.1; have h3 := hinv.2.2.1
      have h4 := hinv.2.2.2.1; have h5 := hinv.2.2.2.2.1
      have h6 := hinv.2.2.2.2.2.1; have h7 := hinv.2.2.2.2.2.2
      rw [hs']
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆ R) m' := by
      unfold cecFullMem
      rw [cecArenaMem_eq_coneSatMem]
      rw [show s'.orig_aig = s.orig_aig by rw [hs'],
        show s'.subst = s.subst by rw [hs'],
        show s'.orig_len = s.orig_len by rw [hs'],
        show s'.ht = s.ht by rw [hs'],
        show s'.out_pairs = s.out_pairs by rw [hs'],
        show s'.prob_ptr = s.prob_ptr by rw [hs'],
        show s'.hints_ptr = s.hints_ptr by rw [hs']]
      framecalc using hm'
    sym =>
      fsteps
      ftactic => exact hQ ok s' b' ng m' hex' hinv' hmFull'

private theorem wp_exec_equiv_sim {Γ : Env}
    (hEqSim : ∀ xs m Q X, cecCheckEquivSimSpec xs m Q X →
      Γ "cec_check_equiv_sim" [i64, i32, i32, i32, i32, i32] [.bool] xs m Q X)
    {cxPtr : BitVec 64} {s0 s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
      CecExecInv s' b' probBs hintsBs orig ng' outs →
      s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
      s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
      s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
      s'.n_ops = s0.n_ops →
      (cecFullMem s' b' probBs hintsBs ⋆ R) m' → Q (ok, ()) m')
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hinv : s.work_base = s0.work_base ∧ s.work_end = s0.work_end ∧
      s.prob_ptr = s0.prob_ptr ∧ s.prob_end = s0.prob_end ∧
      s.hints_ptr = s0.hints_ptr ∧ s.hints_end = s0.hints_end ∧ s.n_ops = s0.n_ops)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m)
    (target refLit flags nCut nCone : BitVec 32) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool])
        "cec_check_equiv_sim"
        (Arg.var cxPtr, Arg.var target, Arg.var refLit, Arg.var flags,
          Arg.var nCut, Arg.var nCone, ())
        fun (p : Tup Val [.bool]) => Expr.ret (Arg.var p.fst, ())) m := by
  have hexC := hex
  rcases hexC with ⟨⟨hlay, horig, hnew, hht, hsub, hout, hn2l⟩, hsok, hparse, hpend,
    hhints, houtS, hcexS⟩
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints
  have hBufs := cecModelInv_to_coneSatBufsOk hlay
  apply wp_call_of_spec
  apply hEqSim
  simp only [vals, Arg.val]
  refine ⟨s, b.newW, b.sub, b.n2l, b.l2n, b.cone, b.lits, b.dimBs, hintsBs, orig, ng,
    array64 s.orig_aig b.origW ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆ bytesMem s.prob_ptr probBs ⋆ R,
    hcx, hnew, hsub, hsok, hn2l, hBufs, hhints, ?_, ?_⟩
  · unfold cecFullMem at hm
    rw [cecArenaMem_eq_coneSatMem] at hm
    framecalc using hm
  · intro ok s' sub' n2l' l2n' cone' dimBs' m' hs' hSub' hOk' hN2l' hBufs' hStr' hm' _
    let b' : CecBufs :=
      { b with sub := sub', n2l := n2l', l2n := l2n', cone := cone', dimBs := dimBs' }
    have hsEq' : s' = { s with hints_pos := s'.hints_pos, kissat_hdr := s'.kissat_hdr,
                               kitten_ok := s'.kitten_ok, kitten_max_v := s'.kitten_max_v } := by
      rw [hs']
    have hex' := cecExecInv_after_equiv hex hsEq' hSub' hOk' hN2l' hBufs' hStr' hne
    have hinv' : s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
        s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
        s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
        s'.n_ops = s0.n_ops := by
      have h1 := hinv.1; have h2 := hinv.2.1; have h3 := hinv.2.2.1
      have h4 := hinv.2.2.2.1; have h5 := hinv.2.2.2.2.1
      have h6 := hinv.2.2.2.2.2.1; have h7 := hinv.2.2.2.2.2.2
      rw [hs']
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆ R) m' := by
      unfold cecFullMem
      rw [cecArenaMem_eq_coneSatMem]
      rw [show s'.orig_aig = s.orig_aig by rw [hs'],
        show s'.subst = s.subst by rw [hs'],
        show s'.orig_len = s.orig_len by rw [hs'],
        show s'.ht = s.ht by rw [hs'],
        show s'.out_pairs = s.out_pairs by rw [hs'],
        show s'.prob_ptr = s.prob_ptr by rw [hs'],
        show s'.hints_ptr = s.hints_ptr by rw [hs']]
      framecalc using hm'
    sym =>
      fsteps
      ftactic => exact hQ ok s' b' ng m' hex' hinv' hmFull'

private theorem wp_exec_output {Γ : Env}
    (hOut : ∀ xs m Q X, cecCheckOutputSatSpec xs m Q X →
      Γ "cec_check_output_sat" [i64, i32] [.bool] xs m Q X)
    {cxPtr : BitVec 64} {s0 s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
      CecExecInv s' b' probBs hintsBs orig ng' outs →
      s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
      s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
      s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
      s'.n_ops = s0.n_ops →
      (cecFullMem s' b' probBs hintsBs ⋆ R) m' → Q (ok, ()) m')
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hinv : s.work_base = s0.work_base ∧ s.work_end = s0.work_end ∧
      s.prob_ptr = s0.prob_ptr ∧ s.prob_end = s0.prob_end ∧
      s.hints_ptr = s0.hints_ptr ∧ s.hints_end = s0.hints_end ∧ s.n_ops = s0.n_ops)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m)
    (nCone : BitVec 32) :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [.bool])
        "cec_check_output_sat" (Arg.var cxPtr, Arg.var nCone, ())
        fun (p : Tup Val [.bool]) => Expr.ret (Arg.var p.fst, ())) m := by
  have hexC := hex
  rcases hexC with ⟨hmod, hsok, hparse, hpend, hhints, houtS, hcexS, hleCap⟩
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints
  apply wp_call_of_spec
  apply hOut
  simp only [vals, Arg.val]
  refine ⟨s, b, orig, ng, outs, hintsBs, bytesMem s.prob_ptr probBs ⋆ R,
    hcx, hmod, hsok, hhints, ?_, ?_⟩
  · unfold cecFullMem at hm
    framecalc using hm
  · intro ok s' b' ng' m' hmod' hsok' hstr' hs' hm' hTrue hFalse
    have houtS' : s'.out_ok ≠ 0#32 → MiterEquiv ⟨orig, outs⟩ := by
      by_cases hok : ok
      · intro _; exact (hTrue hok).2.2.2.2.2
      · have hf : ok = false := Bool.eq_false_iff.mpr hok
        rw [hFalse hf]; exact houtS
    have hcexS' : s'.cex_found ≠ 0#32 → MiterNonEquiv ⟨orig, outs⟩ := by
      have : s'.cex_found = s.cex_found := by simpa using congrArg CecCtxState.cex_found hs'
      rw [this]; exact hcexS
    have hex' : CecExecInv s' b' probBs hintsBs orig ng' outs := by
      have hpp : s'.prob_ptr = s.prob_ptr := by rw [hs']
      have hpe : s'.prob_end = s.prob_end := by rw [hs']
      refine ⟨hmod', hsok', hparse, by rw [hpp, hpe]; exact hpend, ?_, houtS', hcexS',
        by rw [show s'.orig_len = s.orig_len by rw [hs'],
               show s'.new_cap = s.new_cap by rw [hs']]; exact hleCap⟩
      simpa [hne] using hstr'
    have hinv' : s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
        s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
        s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
        s'.n_ops = s0.n_ops := by
      have h1 := hinv.1; have h2 := hinv.2.1; have h3 := hinv.2.2.1
      have h4 := hinv.2.2.2.1; have h5 := hinv.2.2.2.2.1
      have h6 := hinv.2.2.2.2.2.1; have h7 := hinv.2.2.2.2.2.2
      rw [hs']
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆ R) m' := by
      unfold cecFullMem
      rw [show s'.prob_ptr = s.prob_ptr by rw [hs'],
        show s'.hints_ptr = s.hints_ptr by rw [hs']]
      framecalc using hm'
    sym =>
      fsteps
      ftactic => exact hQ ok s' b' ng' m' hex' hinv' hmFull'

private theorem wp_exec_cex {Γ : Env}
    (hCex : ∀ xs m Q X, cecCheckCexPiSpec xs m Q X →
      Γ "cec_check_cex_pi" [i64, i32] [.bool] xs m Q X)
    {cxPtr : BitVec 64} {s0 s : CecCtxState} {b : CecBufs} {probBs hintsBs : List UInt8}
    {orig ng : Aig} {outs : List (UInt32 × UInt32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
      CecExecInv s' b' probBs hintsBs orig ng' outs →
      s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
      s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
      s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
      s'.n_ops = s0.n_ops →
      (cecFullMem s' b' probBs hintsBs ⋆ R) m' → Q (ok, ()) m')
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hinv : s.work_base = s0.work_base ∧ s.work_end = s0.work_end ∧
      s.prob_ptr = s0.prob_ptr ∧ s.prob_end = s0.prob_end ∧
      s.hints_ptr = s0.hints_ptr ∧ s.hints_end = s0.hints_end ∧ s.n_ops = s0.n_ops)
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m)
    (opLen : BitVec 32) :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [.bool])
        "cec_check_cex_pi" (Arg.var cxPtr, Arg.var opLen, ())
        fun (p : Tup Val [.bool]) => Expr.ret (Arg.var p.fst, ())) m := by
  have hexC := hex
  rcases hexC with ⟨⟨hlay, horig, hnew, hht, hsub, hout, hn2l⟩, hsok, hparse, hpend,
    hhints, houtS, hcexS, hleCap⟩
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints
  have hl2nLen : s.orig_len.toNat ≤ b.l2n.length := by
    have hlayC := hlay
    rcases hlayC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hL2n, _⟩
    rw [hL2n]; exact hleCap
  apply wp_call_of_spec
  apply hCex
  simp only [vals, Arg.val]
  refine ⟨s, b.origW, b.outW, b.l2n, hintsBs, orig, outs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array (t := i32) s.ht b.ht ⋆ array (t := i32) s.node_to_local b.n2l ⋆
      array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
      bytesMem s.dimacs_buf b.dimBs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
      bytesMem s.prob_ptr probBs ⋆ R,
    horig, hout, hl2nLen, hhints, ?_, ?_⟩
  · unfold cecFullMem at hm
    rw [cecArenaMem_to_checkCexPi, ← hcx] at hm
    framecalc using hm
  · intro ok s' l2n' m' hl2n' hs' hstr' hm' hTrue hFalse
    let b' : CecBufs := { b with l2n := l2n' }
    have heq := hs'.symm
    have hlayC := hlay
    rcases hlayC with ⟨_, _, _, _, hspL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hOrigL, hNewL, hSubL, hHtL, hOutL, hN2lL, hL2nL, hConeL, hLitsL, hDimL⟩
    have hw : s'.work_base = s.work_base := by rw [heq]
    have hwe : s'.work_end = s.work_end := by rw [heq]
    have hol : s'.orig_len = s.orig_len := by rw [heq]
    have hnc : s'.new_cap = s.new_cap := by rw [heq]
    have hhc : s'.ht_cap = s.ht_cap := by rw [heq]
    have hdc : s'.dimacs_cap = s.dimacs_cap := by rw [heq]
    have hno : s'.n_out = s.n_out := by rw [heq]
    have hoa : s'.orig_aig = s.orig_aig := by rw [heq]
    have hna : s'.new_aig = s.new_aig := by rw [heq]
    have hsu : s'.subst = s.subst := by rw [heq]
    have hh : s'.ht = s.ht := by rw [heq]
    have hou : s'.out_pairs = s.out_pairs := by rw [heq]
    have hn2 : s'.node_to_local = s.node_to_local := by rw [heq]
    have hl2 : s'.local_to_node = s.local_to_node := by rw [heq]
    have hcb : s'.cone_buf = s.cone_buf := by rw [heq]
    have hlb : s'.lits_buf = s.lits_buf := by rw [heq]
    have hdb : s'.dimacs_buf = s.dimacs_buf := by rw [heq]
    have hsw : s'.sub_work = s.sub_work := by rw [heq]
    have hpi : s'.n_pi = s.n_pi := by simpa using congrArg CecCtxState.n_pi heq
    have hnl : s'.new_len = s.new_len := by simpa using congrArg CecCtxState.new_len heq
    have hcu : s'.cur = s.cur := by simpa using congrArg CecCtxState.cur heq
    have hoo : s'.out_ok = s.out_ok := by simpa using congrArg CecCtxState.out_ok heq
    have hlay' : CecLayoutInv s' b' := cecLayoutInv_of_eq hlay hw hwe hol hnc hhc hdc hno hoa hna
      hsu hh hou hn2 hl2 hcb hlb hdb hsw (by rw [hol]; exact hOrigL) (by rw [hnc]; exact hNewL)
      (by rw [hol]; exact hSubL) (by rw [hol]; exact hspL) (by rw [hhc]; exact hHtL)
      (by rw [hno]; exact hOutL) (by rw [hnc]; exact hN2lL)
      (by dsimp only [b']; rw [hnc, hl2n']; exact hL2nL) (by rw [hnc]; exact hConeL) hLitsL
      (by rw [hdc]; exact hDimL)
    have horig' : OrigAigInv s' b.origW orig := by
      rcases horig with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, by rw [hpi]; exact h2, by rw [hol]; exact h3, by rw [hol]; exact h4,
        by rw [hol]; exact h5, fun i hi1 hi2 => by rw [hol] at hi2; exact h6 i hi1 hi2⟩
    have hnew' : NewAigInv s' b.newW ng := by
      rcases hnew with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, by rw [hpi]; exact h2, by rw [hnl]; exact h3, by rw [hnl, hnc]; exact h4,
        by rw [hnc]; exact h5, by rw [hnc]; exact h6, fun i hi1 hi2 => by
          rw [hnl] at hi2; exact h7 i hi1 hi2⟩
    have hht' : HtInv s' b.newW b.ht := by
      rcases hht with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨by rw [hhc]; exact h1, by rw [hhc]; exact h2, by rw [hhc]; exact h3,
        by rw [hhc]; exact h4, by rw [hhc, hnc]; exact h5,
        fun sl hsl => by rw [hhc] at hsl; rw [hpi, hnl]; exact h6 sl hsl,
        fun i j hi hj => by rw [hhc] at hi hj; exact h7 i j hi hj,
        fun nid hn1 hn2 => by
          rw [hpi] at hn1; rw [hnl] at hn2; rw [hhc]; exact h8 nid hn1 hn2,
        fun sl idx hsl => by rw [hhc] at hsl; rw [hhc]; exact h9 sl idx hsl⟩
    have hsub' : SubstInv s' b.sub := by
      rcases hsub with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨by rw [hol]; exact h1, by rw [hpi, hcu]; exact h2, by rw [hcu, hol]; exact h3, h4,
        fun i hi1 hi2 => by rw [hpi] at hi2; exact h5 i hi1 hi2,
        fun i hi => by
          rw [hcu] at hi; obtain ⟨v, hv, hlt⟩ := h6 i hi
          exact ⟨v, hv, by rw [hnl]; exact hlt⟩⟩
    have hout' : OutPairsInv s' b.outW outs := by
      rcases hout with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by rw [hno]; exact h1, by rw [hno]; exact h2, by rw [hno]; exact h3,
        by rw [hno]; exact h4, fun j hj => by
          rw [hno] at hj
          obtain ⟨p, hp1, hp2, hp3, hp4⟩ := h5 j hj
          exact ⟨p, hp1, hp2, by rw [hol]; exact hp3, by rw [hol]; exact hp4⟩⟩
    have hn2l' : LocalClearInv s'.new_cap.toNat b.n2l := by rw [hnc]; exact hn2l
    have hsok' : SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s'.cur.toNat := by
      rw [hcu]; exact hsok
    have hcexS' : s'.cex_found ≠ 0#32 → MiterNonEquiv ⟨orig, outs⟩ := by
      by_cases hok : ok
      · intro _; exact (hTrue hok).2.2
      · have hf : ok = false := Bool.eq_false_iff.mpr hok
        rw [hFalse hf]; exact hcexS
    have hex' : CecExecInv s' b' probBs hintsBs orig ng outs := by
      have hpp : s'.prob_ptr = s.prob_ptr := by rw [heq]
      have hpe : s'.prob_end = s.prob_end := by rw [heq]
      refine ⟨⟨hlay', horig', hnew', hht', hsub', hout', hn2l'⟩, hsok', hparse,
        by rw [hpp, hpe]; exact hpend, ?_, by rw [hoo]; exact houtS, hcexS',
        by rw [hol, hnc]; exact hleCap⟩
      simpa [hne] using hstr'
    have hinv' : s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
        s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
        s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
        s'.n_ops = s0.n_ops := by
      have h1 := hinv.1; have h2 := hinv.2.1; have h3 := hinv.2.2.1
      have h4 := hinv.2.2.2.1; have h5 := hinv.2.2.2.2.1
      have h6 := hinv.2.2.2.2.2.1; have h7 := hinv.2.2.2.2.2.2
      rw [heq]
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆ R) m' := by
      unfold cecFullMem
      rw [cecArenaMem_to_checkCexPi]
      dsimp only [b']
      rw [show s'.work_base = cxPtr by rw [heq, hcx],
        hoa, hna, hsu, hol, hh, hou, hn2, hl2, hcb, hlb, hdb, hsw, hwe,
        show s'.kitten_ok = s.kitten_ok by rw [heq],
        show s'.kitten_max_v = s.kitten_max_v by rw [heq],
        show s'.kissat_hdr = s.kissat_hdr by rw [heq],
        show s'.prob_ptr = s.prob_ptr by rw [heq],
        show s'.hints_ptr = s.hints_ptr by rw [heq]]
      rw [show (cecCtxMem cxPtr s' ⋆ array64 s.orig_aig b.origW ⋆
            array64 s.out_pairs b.outW ⋆ array (t := i32) s.local_to_node l2n' ⋆
            (array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
              bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
              array (t := i32) s.ht b.ht ⋆ array (t := i32) s.node_to_local b.n2l ⋆
              array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
              bytesMem s.dimacs_buf b.dimBs ⋆
              cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat) ⋆
            bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) =
          (cecCtxMem cxPtr s' ⋆ array64 s.orig_aig b.origW ⋆ array64 s.out_pairs b.outW ⋆
            array (t := i32) s.local_to_node l2n' ⋆ bytesMem s.hints_ptr hintsBs ⋆
            (array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
              bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
              array (t := i32) s.ht b.ht ⋆ array (t := i32) s.node_to_local b.n2l ⋆
              array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
              bytesMem s.dimacs_buf b.dimBs ⋆
              cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
              bytesMem s.prob_ptr probBs ⋆ R)) by ac_rfl]
      exact hm'
    sym =>
      fsteps
      ftactic => exact hQ ok s' b' ng m' hex' hinv' hmFull'

/-- WP soundness proof for `cec_exec_hint_op`. -/
public theorem cec_exec_hint_op_wp (Γ : Env)
    (hHint : ∀ xs m Q X, cecHintU32Spec xs m Q X →
      Γ "cec_hint_u32" [i64] [.bool, i32] xs m Q X)
    (hStr : ∀ xs m Q X, cecStrashStepSpec xs m Q X →
      Γ "cec_strash_step" [i64, i32] [.bool] xs m Q X)
    (hEq : ∀ xs m Q X, cecCheckEquivSatSpec xs m Q X →
      Γ "cec_check_equiv_sat" [i64, i32, i32, i32, i32] [.bool] xs m Q X)
    (hEqSim : ∀ xs m Q X, cecCheckEquivSimSpec xs m Q X →
      Γ "cec_check_equiv_sim" [i64, i32, i32, i32, i32, i32] [.bool] xs m Q X)
    (hOut : ∀ xs m Q X, cecCheckOutputSatSpec xs m Q X →
      Γ "cec_check_output_sat" [i64, i32] [.bool] xs m Q X)
    (hCex : ∀ xs m Q X, cecCheckCexPiSpec xs m Q X →
      Γ "cec_check_cex_pi" [i64, i32] [.bool] xs m Q X) :
    ∀ xs m Q X, cecExecHintOpSpec xs m Q X →
      Func.wp Γ cec_exec_hint_op_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X ⟨s, b, probBs, hintsBs, orig, ng, outs, R, hcx, hex, hne, hm, hQ⟩
  have hinv0 : s.work_base = s.work_base ∧ s.work_end = s.work_end ∧
      s.prob_ptr = s.prob_ptr ∧ s.prob_end = s.prob_end ∧
      s.hints_ptr = s.hints_ptr ∧ s.hints_end = s.hints_end ∧ s.n_ops = s.n_ops :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmAt : (cecCtxMem s.work_base s ⋆ array64 s.new_aig b.newW ⋆
      array (t := i32) s.subst b.sub ⋆ array (t := i32) s.ht b.ht ⋆
      array (t := i32) s.node_to_local b.n2l ⋆ array64 s.orig_aig b.origW ⋆
      bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
      array64 s.out_pairs b.outW ⋆ array (t := i32) s.local_to_node b.l2n ⋆
      array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
      bytesMem s.dimacs_buf b.dimBs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
      bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m := by
    unfold cecFullMem at hm
    rw [cecArenaMem_eq_initTables] at hm
    framecalc using hm
  rw [cecCtxMem_eq_At, ← hcx] at hmAt
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ false s b ng m hex hinv0 hm
    · ftactic => exact hQ false s b ng m hex hinv0 hm
    · ftactic =>
        clear hmAt
        apply wp_hint_u32_exec hHint _ hcx hne hex hm
        · intro hmF
          sym =>
            fsteps
            ftactic => exact hQ false s b ng m hex hinv0 hmF
        intro tag s1 m1 hs1 hex1 hm1
        have hcx1 : cxPtr = s1.work_base := by rw [← hs1, hcx]
        have hinv1 : s1.work_base = s.work_base ∧ s1.work_end = s.work_end ∧
            s1.prob_ptr = s.prob_ptr ∧ s1.prob_end = s.prob_end ∧
            s1.hints_ptr = s.hints_ptr ∧ s1.hints_end = s.hints_end ∧ s1.n_ops = s.n_ops := by
          rw [← hs1]; exact hinv0
        sym =>
          fsteps
          ftactic =>
            apply wp_hint_u32_exec hHint _ hcx1 hne hex1 hm1
            · intro hmF
              sym =>
                fsteps
                ftactic => exact hQ false s1 b ng m1 hex1 hinv1 hmF
            intro opLen s2 m2 hs2 hex2 hm2
            have hcx2 : cxPtr = s2.work_base := by rw [← hs2, hcx1]
            have hinv2 : s2.work_base = s.work_base ∧ s2.work_end = s.work_end ∧
                s2.prob_ptr = s.prob_ptr ∧ s2.prob_end = s.prob_end ∧
                s2.hints_ptr = s.hints_ptr ∧ s2.hints_end = s.hints_end ∧ s2.n_ops = s.n_ops := by
              rw [← hs2]; exact hinv1
            sym =>
              fsteps_nogrp
              · ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hm2
              · ftactic =>
                  apply wp_hint_u32_exec hHint _ hcx2 hne hex2 hm2
                  · intro hmF
                    exact wp_exec_strash hStr hQ hcx2 hne hinv2 hex2 hmF false 0#32
                  intro stopNode s3 m3 hs3 hex3 hm3
                  have hcx3 : cxPtr = s3.work_base := by rw [← hs3, hcx2]
                  have hinv3 : s3.work_base = s.work_base ∧ s3.work_end = s.work_end ∧
                      s3.prob_ptr = s.prob_ptr ∧ s3.prob_end = s.prob_end ∧
                      s3.hints_ptr = s.hints_ptr ∧ s3.hints_end = s.hints_end ∧
                      s3.n_ops = s.n_ops := by
                    rw [← hs3]; exact hinv2
                  exact wp_exec_strash hStr hQ hcx3 hne hinv3 hex3 hm3 true stopNode
              · ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hm2
              · ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hm2
              · ftactic =>
                  apply wp_hint_u32_exec hHint _ hcx2 hne hex2 hm2
                  · intro hmF
                    sym =>
                      fsteps
                      ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hmF
                  intro target s3 m3 hs3 hex3 hm3
                  have hcx3 : cxPtr = s3.work_base := by rw [← hs3, hcx2]
                  have hinv3 : s3.work_base = s.work_base ∧ s3.work_end = s.work_end ∧
                      s3.prob_ptr = s.prob_ptr ∧ s3.prob_end = s.prob_end ∧
                      s3.hints_ptr = s.hints_ptr ∧ s3.hints_end = s.hints_end ∧
                      s3.n_ops = s.n_ops := by
                    rw [← hs3]; exact hinv2
                  sym =>
                    fsteps
                    ftactic =>
                      apply wp_hint_u32_exec hHint _ hcx3 hne hex3 hm3
                      · intro hmF
                        sym =>
                          fsteps
                          ftactic => exact hQ false s3 b ng m3 hex3 hinv3 hmF
                      intro refLit s4 m4 hs4 hex4 hm4
                      have hcx4 : cxPtr = s4.work_base := by rw [← hs4, hcx3]
                      have hinv4 : s4.work_base = s.work_base ∧ s4.work_end = s.work_end ∧
                          s4.prob_ptr = s.prob_ptr ∧ s4.prob_end = s.prob_end ∧
                          s4.hints_ptr = s.hints_ptr ∧ s4.hints_end = s.hints_end ∧
                          s4.n_ops = s.n_ops := by
                        rw [← hs4]; exact hinv3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_hint_u32_exec hHint _ hcx4 hne hex4 hm4
                          · intro hmF
                            sym =>
                              fsteps
                              ftactic => exact hQ false s4 b ng m4 hex4 hinv4 hmF
                          intro flags s5 m5 hs5 hex5 hm5
                          have hcx5 : cxPtr = s5.work_base := by rw [← hs5, hcx4]
                          have hinv5 : s5.work_base = s.work_base ∧ s5.work_end = s.work_end ∧
                              s5.prob_ptr = s.prob_ptr ∧ s5.prob_end = s.prob_end ∧
                              s5.hints_ptr = s.hints_ptr ∧ s5.hints_end = s.hints_end ∧
                              s5.n_ops = s.n_ops := by
                            rw [← hs5]; exact hinv4
                          sym =>
                            fsteps
                            ftactic =>
                              apply wp_hint_u32_exec hHint _ hcx5 hne hex5 hm5
                              · intro hmF
                                sym =>
                                  fsteps
                                  ftactic => exact hQ false s5 b ng m5 hex5 hinv5 hmF
                              intro nCone s6 m6 hs6 hex6 hm6
                              have hcx6 : cxPtr = s6.work_base := by rw [← hs6, hcx5]
                              have hinv6 : s6.work_base = s.work_base ∧ s6.work_end = s.work_end ∧
                                  s6.prob_ptr = s.prob_ptr ∧ s6.prob_end = s.prob_end ∧
                                  s6.hints_ptr = s.hints_ptr ∧ s6.hints_end = s.hints_end ∧
                                  s6.n_ops = s.n_ops := by
                                rw [← hs6]; exact hinv5
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hQ false s6 b ng m6 hex6 hinv6 hm6
                                · ftactic =>
                                    exact wp_exec_equiv hEq hQ hcx6 hne hinv6 hex6 hm6
                                      target refLit flags nCone
              · ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hm2
              · ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hm2
              · ftactic =>
                  apply wp_hint_u32_exec hHint _ hcx2 hne hex2 hm2
                  · intro hmF
                    sym =>
                      fsteps
                      ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hmF
                  intro target s3 m3 hs3 hex3 hm3
                  have hcx3 : cxPtr = s3.work_base := by rw [← hs3, hcx2]
                  have hinv3 : s3.work_base = s.work_base ∧ s3.work_end = s.work_end ∧
                      s3.prob_ptr = s.prob_ptr ∧ s3.prob_end = s.prob_end ∧
                      s3.hints_ptr = s.hints_ptr ∧ s3.hints_end = s.hints_end ∧
                      s3.n_ops = s.n_ops := by
                    rw [← hs3]; exact hinv2
                  sym =>
                    fsteps
                    ftactic =>
                      apply wp_hint_u32_exec hHint _ hcx3 hne hex3 hm3
                      · intro hmF
                        sym =>
                          fsteps
                          ftactic => exact hQ false s3 b ng m3 hex3 hinv3 hmF
                      intro refLit s4 m4 hs4 hex4 hm4
                      have hcx4 : cxPtr = s4.work_base := by rw [← hs4, hcx3]
                      have hinv4 : s4.work_base = s.work_base ∧ s4.work_end = s.work_end ∧
                          s4.prob_ptr = s.prob_ptr ∧ s4.prob_end = s.prob_end ∧
                          s4.hints_ptr = s.hints_ptr ∧ s4.hints_end = s.hints_end ∧
                          s4.n_ops = s.n_ops := by
                        rw [← hs4]; exact hinv3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_hint_u32_exec hHint _ hcx4 hne hex4 hm4
                          · intro hmF
                            sym =>
                              fsteps
                              ftactic => exact hQ false s4 b ng m4 hex4 hinv4 hmF
                          intro flags s5 m5 hs5 hex5 hm5
                          have hcx5 : cxPtr = s5.work_base := by rw [← hs5, hcx4]
                          have hinv5 : s5.work_base = s.work_base ∧ s5.work_end = s.work_end ∧
                              s5.prob_ptr = s.prob_ptr ∧ s5.prob_end = s.prob_end ∧
                              s5.hints_ptr = s.hints_ptr ∧ s5.hints_end = s.hints_end ∧
                              s5.n_ops = s.n_ops := by
                            rw [← hs5]; exact hinv4
                          sym =>
                            fsteps
                            ftactic =>
                              apply wp_hint_u32_exec hHint _ hcx5 hne hex5 hm5
                              · intro hmF
                                sym =>
                                  fsteps
                                  ftactic => exact hQ false s5 b ng m5 hex5 hinv5 hmF
                              intro nCut s6 m6 hs6 hex6 hm6
                              have hcx6 : cxPtr = s6.work_base := by rw [← hs6, hcx5]
                              have hinv6 : s6.work_base = s.work_base ∧ s6.work_end = s.work_end ∧
                                  s6.prob_ptr = s.prob_ptr ∧ s6.prob_end = s.prob_end ∧
                                  s6.hints_ptr = s.hints_ptr ∧ s6.hints_end = s.hints_end ∧
                                  s6.n_ops = s.n_ops := by
                                rw [← hs6]; exact hinv5
                              sym =>
                                fsteps
                                ftactic =>
                                  apply wp_hint_u32_exec hHint _ hcx6 hne hex6 hm6
                                  · intro hmF
                                    sym =>
                                      fsteps
                                      ftactic => exact hQ false s6 b ng m6 hex6 hinv6 hmF
                                  intro nCone s7 m7 hs7 hex7 hm7
                                  have hcx7 : cxPtr = s7.work_base := by rw [← hs7, hcx6]
                                  have hinv7 :
                                      s7.work_base = s.work_base ∧ s7.work_end = s.work_end ∧
                                      s7.prob_ptr = s.prob_ptr ∧ s7.prob_end = s.prob_end ∧
                                      s7.hints_ptr = s.hints_ptr ∧ s7.hints_end = s.hints_end ∧
                                      s7.n_ops = s.n_ops := by
                                    rw [← hs7]; exact hinv6
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hQ false s7 b ng m7 hex7 hinv7 hm7
                                    · ftactic =>
                                        exact wp_exec_equiv_sim hEqSim hQ hcx7 hne hinv7 hex7 hm7
                                          target refLit flags nCut nCone
              · ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hm2
              · ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hm2
              · ftactic =>
                  apply wp_hint_u32_exec hHint _ hcx2 hne hex2 hm2
                  · intro hmF
                    sym =>
                      fsteps
                      ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hmF
                  intro nCone s3 m3 hs3 hex3 hm3
                  have hcx3 : cxPtr = s3.work_base := by rw [← hs3, hcx2]
                  have hinv3 : s3.work_base = s.work_base ∧ s3.work_end = s.work_end ∧
                      s3.prob_ptr = s.prob_ptr ∧ s3.prob_end = s.prob_end ∧
                      s3.hints_ptr = s.hints_ptr ∧ s3.hints_end = s.hints_end ∧
                      s3.n_ops = s.n_ops := by
                    rw [← hs3]; exact hinv2
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hQ false s3 b ng m3 hex3 hinv3 hm3
                    · ftactic =>
                        exact wp_exec_output hOut hQ hcx3 hne hinv3 hex3 hm3 nCone
              · ftactic => exact wp_exec_cex hCex hQ hcx2 hne hinv2 hex2 hm2 opLen
              · ftactic => exact hQ false s2 b ng m2 hex2 hinv2 hm2

end LeanQbe.T.Examples.Cec.Proofs.Driver