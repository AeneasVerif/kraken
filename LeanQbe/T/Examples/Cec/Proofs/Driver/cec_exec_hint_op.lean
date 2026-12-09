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

private theorem eh_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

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
    exact eh_sep_of_eq hm (by ac_rfl)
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
        dsimp only [s']
        exact eh_sep_of_eq hm' (by ac_rfl)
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
  have heq : s' = { s with cur := s'.cur, new_len := s'.new_len } := hs'.symm
  rw [heq] at hStr hSub hOk ⊢
  rcases hex with ⟨⟨hlay, horig, hnew, hht, hsub, hout, hn2l⟩, _, hparse, hpend, hhints, houtS,
    hcexS, hleCap⟩
  refine ⟨⟨?_, horig, hStr.1, hStr.2, hSub, hout, hn2l⟩, hOk, hparse, hpend, hhints, houtS,
    hcexS, hleCap⟩
  unfold CecLayoutInv at hlay ⊢
  dsimp only
  rw [hStr.1.2.2.2.2.2.1.trans hnew.2.2.2.2.2.1.symm, hSub.1.trans hsub.1.symm,
    hStr.2.1.trans hht.1.symm]
  exact hlay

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
  rw [hs'] at hSub hOk hBufs hStr ⊢
  rcases hex with ⟨⟨hlay, horig, hnew, hht, hsub, hout, hn2l⟩, _, hparse, hpend, _, houtS, hcexS,
    hleCap⟩
  have hbufs0 := cecModelInv_to_coneSatBufsOk hlay
  refine ⟨⟨?_, horig, hnew, hht, hSub, hout, hN2l⟩, hOk, hparse, hpend, by simpa [hne] using hStr,
    houtS, hcexS, hleCap⟩
  unfold CecLayoutInv at hlay ⊢
  dsimp only
  rw [hSub.1.trans hsub.1.symm, hN2l.1.trans hn2l.1.symm,
    hBufs.1.trans hbufs0.1.symm, hBufs.2.1.trans hbufs0.2.1.symm,
    hBufs.2.2.1.trans hbufs0.2.2.1.symm,
    hBufs.2.2.2.2.2.1.trans hbufs0.2.2.2.2.2.1.symm]
  exact hlay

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
            exact eh_sep_of_eq hm (by ac_rfl)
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
              exact eh_sep_of_eq hm' (by ac_rfl)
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
    exact eh_sep_of_eq hm (by ac_rfl)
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
      exact eh_sep_of_eq hm' (by ac_rfl)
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
    exact eh_sep_of_eq hm (by ac_rfl)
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
      exact eh_sep_of_eq hm' (by ac_rfl)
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
    exact eh_sep_of_eq hm (by ac_rfl)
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
      exact eh_sep_of_eq hm' (by ac_rfl)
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
    rw [(cecModelInv_to_coneSatBufsOk hlay).1]; exact hleCap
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
    exact eh_sep_of_eq hm (by ac_rfl)
  · intro ok s' l2n' m' hl2n' hs' hstr' hm' hTrue hFalse
    let b' : CecBufs := { b with l2n := l2n' }
    have heq : s' = { s with hints_pos := s'.hints_pos, cex_found := s'.cex_found } := hs'.symm
    have hcexS' : s'.cex_found ≠ 0#32 → MiterNonEquiv ⟨orig, outs⟩ := by
      by_cases hok : ok
      · intro _; exact (hTrue hok).2.2
      · have hf : ok = false := Bool.eq_false_iff.mpr hok
        rw [hFalse hf]; exact hcexS
    have hlay' : CecLayoutInv s' b' := by
      rw [heq]; unfold CecLayoutInv at hlay ⊢; dsimp only [b']; rw [hl2n']; exact hlay
    have hex' : CecExecInv s' b' probBs hintsBs orig ng outs := by
      rw [heq] at hlay' hstr' hcexS' ⊢
      refine ⟨⟨hlay', horig, hnew, hht, hsub, hout, hn2l⟩, hsok, hparse, hpend, ?_, houtS,
        hcexS', hleCap⟩
      simpa [hne] using hstr'
    have hinv' : s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
        s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
        s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
        s'.n_ops = s0.n_ops := by
      rw [heq]; exact hinv
    have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆ R) m' := by
      unfold cecFullMem
      rw [cecArenaMem_to_checkCexPi]
      dsimp only [b']
      rw [heq] at hm' ⊢
      dsimp only at hm' ⊢
      rw [hcx] at hm'
      exact eh_sep_of_eq hm' (by ac_rfl)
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
  have hmAt : ∃ R0 : Mem 64 → Prop, (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ R0) m := by
    have hm' := hm
    unfold cecFullMem cecArenaMem at hm'
    rw [← hcx, cecCtxMem_eq_At] at hm'
    simp only [Std.ExtHashMap.sep_assoc] at hm'
    exact ⟨_, hm'⟩
  obtain ⟨R0, hmAt⟩ := hmAt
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