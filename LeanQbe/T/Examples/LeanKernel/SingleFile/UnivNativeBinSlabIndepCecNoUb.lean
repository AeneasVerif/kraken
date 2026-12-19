/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# CEC v2 Separated-Placement No-UB Proof for `cec_run_ctx`
(`SingleFile/UnivNativeBinSlabIndepCecNoUb`)

Strictly arch-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`, `0`
`sorry`, `0` `maxHeartbeats`):
- `CecSeparatedSafe`: `CecExecInv` minus `CecLayoutInv` (keeping `ConeSatBufsOk`).
- `zs_cecRunCtx_no_ub_of_safe`: proves `∀ f, interpFn cecLinkedMod f zsCecRunCtxFn (cxPtr, ()) m ≠
.ub`
  for any separated placement (`ρ_mid` or contiguous) via the existing `CecLayoutInv`-free lower
  specs in `cecLinked_uninl_moduleOk`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepCecNoUb leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecNoUb

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan

/-! ## 1. `CecSeparatedSafe` & Preservation Helpers -/

/-- `CecLayoutInv`-free runtime safety invariant for `cec_run_ctx` on separated `ρ_mid`! -/
@[expose] public def CecSeparatedSafe (s : CecCtxState) (b : CecBufs)
    (_probBs hintsBs : List UInt8) (orig ng : Aig) (outs : List (UInt32 × UInt32)) : Prop :=
  OrigAigInv s b.origW orig ∧
  NewAigInv s b.newW ng ∧
  HtInv s b.newW b.ht ∧
  SubstInv s b.sub ∧
  OutPairsInv s b.outW outs ∧
  LocalClearInv s.new_cap.toNat b.n2l ∧
  ConeSatBufsOk s b.l2n b.cone b.lits b.dimBs ∧
  SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
  (if hintsBs.isEmpty then s.hints_ptr = 0#64 ∧ s.hints_end = 0#64
   else StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs) ∧
  s.orig_len.toNat ≤ s.new_cap.toNat

private theorem zs_sepSafe_after_hintsPos {s s' : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    (h : CecSeparatedSafe s b probBs hintsBs orig ng outs)
    (hs' : { s with hints_pos := s'.hints_pos } = s')
    (hstr : ¬ hintsBs.isEmpty → StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs) :
    CecSeparatedSafe s' b probBs hintsBs orig ng outs := by
  have heq : s' = { s with hints_pos := s'.hints_pos } := hs'.symm
  rw [heq] at hstr ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  by_cases hemp : hintsBs.isEmpty
  · simp only [hemp, ↓reduceIte] at h9 ⊢; exact h9
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]; exact hstr hemp

private theorem zs_sepSafe_after_fold {s s1 : CecCtxState} {b : CecBufs}
    {newW1 : List (BitVec 64)} {ht1 : List (BitVec 32)}
    {probBs hintsBs : List UInt8} {orig ng ng1 : Aig} {outs : List (UInt32 × UInt32)}
    (h : CecSeparatedSafe s b probBs hintsBs orig ng outs)
    (haig1 : NewAigInv s1 newW1 ng1) (hht1 : HtInv s1 newW1 ht1) (hng : NgExtends ng ng1)
    (hs1 : s1 = { s with new_len := s1.new_len }) :
    CecSeparatedSafe s1 { b with newW := newW1, ht := ht1 } probBs hintsBs orig ng1 outs := by
  rcases h with ⟨horig, haig, _, hsub, hout, hclr, hbufs, hsok, hhints, hleCap⟩
  have hnew_le : s.new_len.toNat ≤ s1.new_len.toNat := by
    have := haig.2.2.1; have := haig1.2.2.1; have := hng.1; have := hng.2.1; omega
  have hsub1 := substInv_of_newLen_le hsub (by rw [hs1]) (by rw [hs1]) (by rw [hs1]) hnew_le
  have hsok1 : SubstOk orig ng1 (b.sub.map UInt32.ofBitVec).toArray s1.cur.toNat := by
    rw [show s1.cur = s.cur by rw [hs1]]; exact substOk_of_ngExtends hsok hng haig1.1
  rw [hs1] at haig1 hht1 hsub1 hsok1 ⊢
  exact ⟨horig, haig1, hht1, hsub1, hout, hclr, hbufs, hsok1, hhints, hleCap⟩

private theorem zs_sepSafe_after_strash {s s' : CecCtxState} {b : CecBufs}
    {newW' : List (BitVec 64)} {sub' ht' : List (BitVec 32)}
    {probBs hintsBs : List UInt8} {orig ng ng' : Aig} {outs : List (UInt32 × UInt32)}
    (h : CecSeparatedSafe s b probBs hintsBs orig ng outs)
    (hStr : StrashInv s' newW' ht' ng') (hSub : SubstInv s' sub')
    (hs' : { s with cur := s'.cur, new_len := s'.new_len } = s')
    (hOk : SubstOk orig ng' (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat) :
    CecSeparatedSafe s' { b with newW := newW', sub := sub', ht := ht' }
      probBs hintsBs orig ng' outs := by
  have heq : s' = { s with cur := s'.cur, new_len := s'.new_len } := hs'.symm
  rw [heq] at hStr hSub hOk ⊢
  rcases h with ⟨horig, _, _, _, hout, hn2l, hbufs, _, hhints, hleCap⟩
  exact ⟨horig, hStr.1, hStr.2, hSub, hout, hn2l, hbufs, hOk, hhints, hleCap⟩

private theorem zs_sepSafe_after_equiv {s s' : CecCtxState} {b : CecBufs}
    {sub' n2l' l2n' cone' lits' : List (BitVec 32)} {dimBs' : List UInt8}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    (h : CecSeparatedSafe s b probBs hintsBs orig ng outs)
    (hs' : s' = { s with hints_pos := s'.hints_pos, kissat_hdr := s'.kissat_hdr,
                         kitten_ok := s'.kitten_ok, kitten_max_v := s'.kitten_max_v })
    (hSub : SubstInv s' sub')
    (hOk : SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat)
    (hN2l : LocalClearInv s.new_cap.toNat n2l')
    (hBufs : ConeSatBufsOk s' l2n' cone' lits' dimBs')
    (hStr : StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs)
    (hne : ¬ hintsBs.isEmpty) :
    CecSeparatedSafe s'
      { b with sub := sub', n2l := n2l', l2n := l2n', cone := cone', lits := lits', dimBs :=
        dimBs' }
      probBs hintsBs orig ng outs := by
  rw [hs'] at hSub hOk hBufs hStr ⊢
  rcases h with ⟨horig, hnew, hht, _, hout, _, _, _, _, hleCap⟩
  exact ⟨horig, hnew, hht, hSub, hout, hN2l, hBufs, hOk, by simpa [hne] using hStr, hleCap⟩

/-! ## 2. Layered Safe Contracts
(`cec_check_output_sat`, `cec_check_empty_hints`, `cec_exec_hint_op`, `cec_run_ctx`) -/

private def zsSafeOutputPost (s0 : CecCtxState) (probBs hintsBs : List UInt8)
    (orig : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop) : Post [.bool] :=
  fun (ok, ()) m' =>
    ok = true → ∃ s' b' ng',
      CecSeparatedSafe s' b' probBs hintsBs orig ng' outs ∧
      s'.work_base = s0.work_base ∧ s'.work_end = s0.work_end ∧
      s'.prob_ptr = s0.prob_ptr ∧ s'.prob_end = s0.prob_end ∧
      s'.hints_ptr = s0.hints_ptr ∧ s'.hints_end = s0.hints_end ∧
      s'.n_ops = s0.n_ops ∧
      (cecFullMem s' b' probBs hintsBs ⋆ R) m'

private def zsSafeOutputSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, _nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧ ¬ hintsBs.isEmpty ∧
      CecSeparatedSafe s b probBs hintsBs orig ng outs ∧
      (cecFullMem s b probBs hintsBs ⋆ R) m ∧
      (∀ res m', zsSafeOutputPost s probBs hintsBs orig outs R res m' → Q res m')

private def zsSafeHintOpSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧ ¬ hintsBs.isEmpty ∧
      CecSeparatedSafe s b probBs hintsBs orig ng outs ∧
      (cecFullMem s b probBs hintsBs ⋆ R) m ∧
      (∀ res m', zsSafeOutputPost s probBs hintsBs orig outs R res m' → Q res m')

private def zsSafeEmptyHintsSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecSeparatedSafe s b probBs hintsBs orig ng outs ∧
      (cecFullMem s b probBs hintsBs ⋆ R) m ∧
      (∀ res m', Q res m')

private def zsSafeRunEnv1 : Env :=
  fun f as bs xs m Q X =>
    zsCecLinkedOfMod f as bs xs m Q X ∨
    (∃ (_ : f = "cec_check_output_sat") (h2 : as = [i64, i32]) (h3 : bs = [.bool]),
      zsSafeOutputSpec (h2 ▸ xs) m (fun r m' => Q (h3 ▸ r) m') X)

private def zsSafeRunCtxEnv : Env :=
  fun f as bs xs m Q X =>
    zsSafeRunEnv1 f as bs xs m Q X ∨
    (∃ (_ : f = "cec_exec_hint_op") (h2 : as = [i64]) (h3 : bs = [.bool]),
      zsSafeHintOpSpec (h2 ▸ xs) m (fun r m' => Q (h3 ▸ r) m') X) ∨
    (∃ (_ : f = "cec_check_empty_hints") (h2 : as = [i64]) (h3 : bs = [.bool]),
      zsSafeEmptyHintsSpec (h2 ▸ xs) m (fun r m' => Q (h3 ▸ r) m') X)

private theorem cec_check_output_sat_safe :
    ∀ xs m Q X, zsSafeOutputSpec xs m Q X →
      Func.wp zsCecLinkedOfMod cec_check_output_sat_body xs m Q X := by
  rintro ⟨cxPtr, nCone, ⟨⟩⟩ m Q X
    ⟨s, b, probBs, hintsBs, orig, ng, outs, R, hcx, hne, hsafe, hm, hQ⟩
  subst hcx
  have hQ_f : ∀ m', Q (false, ()) m' := fun m' => hQ (false, ()) m' (fun h => by cases h)
  have hm_at : ∃ Rctx, (Eq ((toCecCtx s).At s.work_base) ⋆ Rctx) m := by
    have hm' := hm; unfold cecFullMem cecArenaMem at hm'; rw [cecCtxMem_eq_At] at hm'
    simp only [sep_assoc] at hm'; exact ⟨_, hm'⟩
  obtain ⟨Rctx, hm_at⟩ := hm_at
  unfold Func.wp cec_check_output_sat_body
  sym =>
    fsteps
    · tactic => exact hQ_f m
    · tactic => exact hQ_f m
    · tactic => exact hQ_f m
    · tactic =>
        clear hm_at Rctx
        let Rfold := array64 s.orig_aig b.origW ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
          array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
          bytesMem s.dimacs_buf b.dimBs ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
          bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R
        have hfold_pre : (cecCtxMem s.work_base s ⋆ array64 s.new_aig b.newW ⋆
            array (t := i32) s.ht b.ht ⋆ array (t := i32) s.subst b.sub ⋆
            array64 s.out_pairs b.outW ⋆ Rfold) m := by
          unfold cecFullMem at hm; rw [cecArenaMem_to_foldMiterXor] at hm
          dsimp only [Rfold]; fperm hm
        refine LeanQbe.T.wp_call_of_spec _ _ (zs_has_foldMiterXor _ _ _ _ ?_)
        dsimp only [vals, Arg.val]
        refine ⟨s, b.newW, b.outW, b.sub, b.ht, ng, outs, Rfold,
          hsafe.2.1, hsafe.2.2.1, hsafe.2.2.2.1, hsafe.2.2.2.2.1, ‹s.cur = s.orig_len›,
          hfold_pre, ?_⟩
        intro acc s1 newW1 ht1 ng1 m1 haig1 hht1 hng_ext hs1_eq hm1 _
        let b1 : CecBufs := { b with newW := newW1, ht := ht1 }
        have hsafe1 := zs_sepSafe_after_fold hsafe haig1 hht1 hng_ext hs1_eq
        have hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs := by
          have := hsafe1.2.2.2.2.2.2.2.2.1; simpa [hne] using this
        have hwb1 : s1.work_base = s.work_base := by rw [hs1_eq]
        sym =>
          fsteps_nogrp
          · tactic => exact hQ_f m1
          · tactic =>
              let Rrc := array64 s1.new_aig b1.newW ⋆ array (t := i32) s1.ht b1.ht ⋆
                array (t := i32) s1.subst b1.sub ⋆ array64 s1.out_pairs b1.outW ⋆
                array64 s1.orig_aig b1.origW ⋆
                bytesMem (s1.subst + BitVec.ofNat 64 (4 * s1.orig_len.toNat)) b1.subPad ⋆
                array (t := i32) s1.node_to_local b1.n2l ⋆
                array (t := i32) s1.local_to_node b1.l2n ⋆
                array (t := i32) s1.lits_buf b1.lits ⋆ bytesMem s1.dimacs_buf b1.dimBs ⋆
                cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
                  (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆
                bytesMem s1.prob_ptr probBs ⋆ R
              have hrc_pre : (cecCtxMem s.work_base s1 ⋆ array (t := i32) s1.cone_buf b1.cone ⋆
                  bytesMem s1.hints_ptr hintsBs ⋆ Rrc) m1 := by
                dsimp only [Rfold, Rrc, b1] at hm1 ⊢
                rw [hs1_eq] at hm1 ⊢; dsimp only at hm1 ⊢; fperm hm1
              refine LeanQbe.T.wp_call_of_spec _ _ (zs_has_readCone _ _ _ _ ?_)
              dsimp only [vals, Arg.val]
              have hcl1 : s1.new_len.toNat ≤ b1.cone.length := by
                rw [hsafe1.2.2.2.2.2.2.1.2.1]; exact haig1.2.2.2.1
              refine ⟨s1, hintsBs, b1.cone, Rrc, hstr1, hcl1, hrc_pre, ?_⟩
              intro okRc s2 cone2 m2 hm2 hcone2_len hrc_ok _
              cases okRc
              · simp only [wp_jnz, Arg.val, Bool.false_eq_true, false_implies, true_implies,
                  true_and, wp_ret]
                exact hQ_f m2
              · obtain ⟨hpos2, hs2_eq, hread2⟩ := hrc_ok rfl
                have hs2_eq' : s2 = { s1 with hints_pos := s2.hints_pos } := hs2_eq.symm
                let b2 : CecBufs := { b1 with cone := cone2 }
                have hstr2 : StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end hintsBs := by
                  rw [hs2_eq']; dsimp only
                  have h4 : 4 * nCone.toNat < 2 ^ 64 := by have := hread2.2.1; omega
                  have hpos_to : s2.hints_pos.toNat = s1.hints_pos.toNat + 4 * nCone.toNat := by
                    rw [hpos2, BitVec.toNat_add, BitVec.toNat_ofNat]
                    have := hread2.2.1; have := hstr1.1; have := hstr1.2.1
                    have := hstr1.2.2; have := s1.hints_end.isLt
                    rw [Nat.mod_eq_of_lt h4]; exact Nat.mod_eq_of_lt (by omega)
                  refine ⟨by have := hstr1.1; omega, ?_, hstr1.2.2⟩
                  have := hread2.2.1; have := hstr1.1; have := hstr1.2.1
                  have := hstr1.2.2; rw [hpos_to]; omega
                have hbufs2 : ConeSatBufsOk s2 b2.l2n b2.cone b2.lits b2.dimBs := by
                  have hb1 := hsafe1.2.2.2.2.2.2.1
                  rw [hs2_eq']; dsimp only [b2]; exact ⟨hb1.1, hcone2_len.trans hb1.2.1, hb1.2.2⟩
                have hwb2 : s2.work_base = s.work_base := by rw [hs2_eq', hwb1]
                let Rref := array (t := i32) s2.ht b2.ht ⋆ array (t := i32) s2.subst b2.sub ⋆
                  array64 s2.out_pairs b2.outW ⋆ array64 s2.orig_aig b2.origW ⋆
                  bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b2.subPad ⋆
                  bytesMem s2.prob_ptr probBs ⋆ bytesMem s2.hints_ptr hintsBs ⋆ R
                have href_pre : (coneSatMem s2 b2.newW b2.n2l b2.l2n b2.cone b2.lits b2.dimBs ⋆
                    Rref) m2 := by
                  unfold coneSatMem; rw [hwb2]; dsimp only [Rrc, Rref, b2] at hm2 ⊢
                  rw [hs2_eq'] at hm2 ⊢; dsimp only at hm2 ⊢; fperm hm2
                simp only [wp_jnz, Arg.val, true_implies, Bool.true_eq_false, false_implies,
                  and_true]
                refine LeanQbe.T.wp_call_of_spec _ _ (zs_has_coneRefute _ _ _ _ ?_)
                dsimp only [vals, Arg.val]
                refine ⟨s2, b2.newW, b2.n2l, b2.l2n, b2.cone, b2.lits, b2.dimBs, ng1, Rref,
                  hwb2.symm, by rw [hs2_eq']; exact hsafe1.2.1,
                  by rw [hs2_eq']; exact hsafe1.2.2.2.2.2.1,
                  hbufs2.1, hbufs2.2.2.1, hbufs2.2.2.2.1, hbufs2.2.2.2.2.1,
                  hbufs2.2.2.2.2.2.1, hbufs2.2.2.2.2.2.2,
                  by rw [hs2_eq']; exact hread2.2.2.1, href_pre, ?_⟩
                intro okRef s3 n2l3 l2n3 lits3 dimBs3 m3 hs3_eq hclr3 hl2n3 hlits3 hdim3 hm3 _
                cases okRef
                · simp only [wp_jnz, Arg.val, Bool.false_eq_true, false_implies, true_implies,
                    true_and, wp_ret]
                  exact hQ_f m3
                · let b3 : CecBufs :=
                    { b2 with n2l := n2l3, l2n := l2n3, lits := lits3, dimBs := dimBs3 }
                  have h3wb : s3.work_base = s.work_base := by rw [hs3_eq, hwb2]
                  let R3_tail := array64 s3.new_aig b3.newW ⋆
                      array (t := i32) s3.node_to_local b3.n2l ⋆
                    array (t := i32) s3.local_to_node b3.l2n ⋆
                      array (t := i32) s3.cone_buf b3.cone ⋆
                    array (t := i32) s3.lits_buf b3.lits ⋆ bytesMem s3.dimacs_buf b3.dimBs ⋆
                    cecSubWorkMem s3.sub_work (s3.work_end.toNat - s3.sub_work.toNat)
                      (s3.kitten_ok != 0#32) s3.kissat_hdr s3.kitten_max_v.toNat ⋆
                    array (t := i32) s3.ht b3.ht ⋆ array (t := i32) s3.subst b3.sub ⋆
                    array64 s3.out_pairs b3.outW ⋆ array64 s3.orig_aig b3.origW ⋆
                    bytesMem (s3.subst + BitVec.ofNat 64 (4 * s3.orig_len.toNat)) b3.subPad ⋆
                    bytesMem s3.prob_ptr probBs ⋆ bytesMem s3.hints_ptr hintsBs ⋆ R
                  have hm3_at : (Eq ((toCecCtx s3).At s.work_base) ⋆ R3_tail) m3 := by
                    rw [← h3wb]; unfold coneSatMem at hm3; rw [cecCtxMem_eq_At] at hm3
                    dsimp only [Rref, R3_tail, b3] at hm3 ⊢
                    rw [hs3_eq] at hm3 ⊢; dsimp only at hm3 ⊢; fperm hm3
                  simp only [wp_jnz, Arg.val, true_implies, Bool.true_eq_false, false_implies,
                    and_true]
                  sym =>
                    fsteps
                    tactic =>
                      rename_i m4 hm4
                      let s4 : CecCtxState := { s3 with out_ok := 1#32 }
                      have hm4_full : (cecFullMem s4 b3 probBs hintsBs ⋆ R) m4 := by
                        rw [toCecCtx_set_out_ok] at hm4
                        unfold cecFullMem cecArenaMem
                        rw [show s4.work_base = s.work_base from h3wb, cecCtxMem_eq_At]
                        dsimp only [s4, R3_tail] at hm4 ⊢; fperm hm4
                      have hsafe4 : CecSeparatedSafe s4 b3 probBs hintsBs orig ng1 outs := by
                        have hsafe2 : CecSeparatedSafe s2 b2 probBs hintsBs orig ng1 outs := by
                          rcases hsafe1 with ⟨a1, a2, a3, a4, a5, a6, _, a8, _, a10⟩
                          rw [hs2_eq'] at hstr2 ⊢
                          exact ⟨a1, a2, a3, a4, a5, a6, by rw [← hs2_eq']; exact hbufs2, a8,
                            by simpa [hne] using hstr2, a10⟩
                        rcases hsafe2 with ⟨a1, a2, a3, a4, a5, _, ab, a8, a9, a10⟩
                        have hbufs4 : ConeSatBufsOk s4 b3.l2n b3.cone b3.lits b3.dimBs := by
                          dsimp only [s4, b3]; rw [hs3_eq]
                          exact ⟨hl2n3, ab.2.1, hlits3, ab.2.2.2.1, ab.2.2.2.2.1, hdim3,
                            ab.2.2.2.2.2.2⟩
                        dsimp only [s4, b3]
                        rw [hs3_eq]
                        exact ⟨a1, a2, a3, a4, a5, hclr3, by rw [← hs3_eq]; exact hbufs4, a8, a9,
                          a10⟩
                      exact hQ (true, ()) m4 fun _ =>
                        ⟨s4, b3, ng1, hsafe4, h3wb,
                          by dsimp only [s4]; rw [hs3_eq, hs2_eq', hs1_eq],
                          by dsimp only [s4]; rw [hs3_eq, hs2_eq', hs1_eq],
                          by dsimp only [s4]; rw [hs3_eq, hs2_eq', hs1_eq],
                          by dsimp only [s4]; rw [hs3_eq, hs2_eq', hs1_eq],
                          by dsimp only [s4]; rw [hs3_eq, hs2_eq', hs1_eq],
                          by dsimp only [s4]; rw [hs3_eq, hs2_eq', hs1_eq], hm4_full⟩

private structure SafeConeFillSt (nPi nCone cap : Nat) where
  i : BitVec 32
  cone : List (BitVec 32)
  hi_le : i.toNat ≤ nCone
  hlen : cone.length = cap
  hall : ∀ j, j < i.toNat → cone[j]? = some (BitVec.ofNat 32 (nPi + 1 + j))

private theorem cec_check_empty_hints_safe :
    ∀ xs m Q X, zsSafeEmptyHintsSpec xs m Q X →
      Func.wp zsCecLinkedOfMod cec_check_empty_hints_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X ⟨s, b, probBs, hintsBs, orig, ng, outs, R, hcx, hsafe, hm, hQ⟩
  subst hcx
  rcases hsafe with ⟨hOrigInv, hNewInv, hHtInv, hSubstInv, hOutInv, hLocalClr, hBufs, hSubOk,
    _, _⟩
  let Rbytes := bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ R
  let Rstr := bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
    array64 s.out_pairs b.outW ⋆ array (t := i32) s.node_to_local b.n2l ⋆
    array (t := i32) s.local_to_node b.l2n ⋆ array (t := i32) s.cone_buf b.cone ⋆
    array (t := i32) s.lits_buf b.lits ⋆ bytesMem s.dimacs_buf b.dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ Rbytes
  have hmStr : (Eq ((toCecCtx s).At s.work_base) ⋆
      array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆
      array (t := i32) s.subst b.sub ⋆ array (t := i32) s.ht b.ht ⋆ Rstr) m := by
    unfold cecFullMem at hm; rw [cecArenaMem_eq_strashStepMem, strashStepMem, cecCtxMem_eq_At] at hm
    dsimp only [Rstr, Rbytes]; fperm hm
  sym =>
    fsteps
    · ftactic =>
        apply wp_call_of_spec
        refine zs_has_strashStep (s.work_base, s.orig_len, ()) m _ _
          ⟨s, b.origW, b.newW, b.sub, b.ht, orig, ng, Rstr, hOrigInv, ⟨hNewInv, hHtInv⟩,
            hSubstInv, hSubOk, by
              rw [← cecCtxMem_eq_At] at hmStr; unfold strashStepMem; fperm hmStr, ?_⟩
        rintro ok1 s1 newW1 sub1 ht1 ng1 m1 hStr1 hSub1 hs1Eq _ _ hm1 hOk1
        let b1 : CecBufs := { b with newW := newW1, sub := sub1, ht := ht1 }
        have fwb : s1.work_base = s.work_base := by rw [← hs1Eq]
        have fol : s1.orig_len = s.orig_len := by rw [← hs1Eq]
        sym =>
          fsteps_nogrp
          ftactic =>
              have hs1cur : s1.cur = s1.orig_len := by rw [fol]; exact (hOk1 (by assumption)).1
              let Rfold := array64 s1.orig_aig b1.origW ⋆
                bytesMem (s1.subst + BitVec.ofNat 64 (4 * s1.orig_len.toNat)) b1.subPad ⋆
                array (t := i32) s1.node_to_local b1.n2l ⋆
                array (t := i32) s1.local_to_node b1.l2n ⋆
                array (t := i32) s1.cone_buf b1.cone ⋆ array (t := i32) s1.lits_buf b1.lits ⋆
                bytesMem s1.dimacs_buf b1.dimBs ⋆
                cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
                  (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆ Rbytes
              have hmFold : (cecCtxMem s.work_base s1 ⋆ array64 s1.new_aig b1.newW ⋆
                  array (t := i32) s1.ht b1.ht ⋆ array (t := i32) s1.subst b1.sub ⋆
                  array64 s1.out_pairs b1.outW ⋆ Rfold) m1 := by
                dsimp only [strashStepMem, Rstr, Rfold, b1] at hm1 ⊢
                rw [← hs1Eq] at hm1 ⊢; dsimp only at hm1 ⊢; fperm hm1
              apply wp_call_of_spec
              refine zs_has_foldMiterXor _ _ _ _
                ⟨s1, b1.newW, b1.outW, b1.sub, b1.ht, ng1, outs, Rfold,
                  hStr1.1, hStr1.2, hSub1, by rw [← hs1Eq]; exact hOutInv, hs1cur, hmFold, ?_⟩
              rintro acc s2 newW2 ht2 ng2 m2 hNew2 _ _ hs2Eq hm2 _
              let b2 : CecBufs := { b1 with newW := newW2, ht := ht2 }
              have gwb : s2.work_base = s.work_base := by rw [hs2Eq, fwb]
              sym =>
                fsteps_nogrp
                ftactic =>
                    have hnpi1Lt : s2.n_pi.toNat + 1 ≤ s2.new_len.toNat := by
                      have ha := hNew2.2.1; have hb := hNew2.2.2.1; omega
                    have hnpi1Eq : (s2.n_pi + 1#32).toNat = s2.n_pi.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnpi1Lt s2.new_len.isLt)]
                    let nCone := s2.new_len - (s2.n_pi + 1#32)
                    have hnConeEq : nCone.toNat = s2.new_len.toNat - (s2.n_pi.toNat + 1) := by
                      dsimp only [nCone]
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hnpi1Eq.symm ▸ hnpi1Lt)),
                        hnpi1Eq]
                    have hcap : b2.cone.length = s2.new_cap.toNat := by
                      dsimp only [b2, b1]; rw [hs2Eq, ← hs1Eq]; exact hBufs.2.1
                    have hnlLeCap : s2.new_len.toNat ≤ s2.new_cap.toNat := hNew2.2.2.2.1
                    let Rcone := array64 s2.orig_aig b2.origW ⋆ array64 s2.new_aig b2.newW ⋆
                      array (t := i32) s2.subst b2.sub ⋆
                      bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b2.subPad ⋆
                      array (t := i32) s2.ht b2.ht ⋆ array64 s2.out_pairs b2.outW ⋆
                      array (t := i32) s2.node_to_local b2.n2l ⋆
                      array (t := i32) s2.local_to_node b2.l2n ⋆
                      array (t := i32) s2.lits_buf b2.lits ⋆ bytesMem s2.dimacs_buf b2.dimBs ⋆
                      cecSubWorkMem s2.sub_work (s2.work_end.toNat - s2.sub_work.toNat)
                        (s2.kitten_ok != 0#32) s2.kissat_hdr s2.kitten_max_v.toNat ⋆ Rbytes
                    have hmCone : (Eq ((toCecCtx s2).toBytes.At s.work_base) ⋆
                        array (t := i32) s2.cone_buf b2.cone ⋆ Rcone) m2 := by
                      rw [cecCtxMem_eq_At] at hm2; dsimp only [Rfold, Rcone, b2] at hm2 ⊢
                      rw [hs2Eq] at hm2 ⊢; dsimp only at hm2 ⊢; fperm hm2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_while_record (ts := [i32])
                            (proj := fun st : SafeConeFillSt s2.n_pi.toNat nCone.toNat
                              s2.new_cap.toNat => (st.i, ()))
                            (μ := fun st => nCone.toNat - st.i.toNat)
                            (Inv := fun _ => True)
                            (MemPred := fun st => Eq ((toCecCtx s2).toBytes.At s.work_base) ⋆
                              array (t := i32) s2.cone_buf st.cone)
                            (R := Rcone) ?_ ?_
                          · intro J hJ
                            sym =>
                              fsteps
                              ftactic =>
                                exact hJ ⟨0#32, b2.cone, Nat.zero_le _, hcap, fun _ hlt => by
                                  have : (0#32 : BitVec 32).toNat = 0 :=
                                      rfl; omega⟩ _ trivial hmCone
                          · rintro J st ml _ hmst ih
                            dsimp only; rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hlt : st.i.toNat < nCone.toNat := ‹st.i.toNat < nCone.toNat›
                                  have hi1 : (st.i + 1#32).toNat = st.i.toNat + 1 :=
                                    bv32_add1_toNat (by have := s2.new_len.isLt; omega)
                                  have hslen := st.hlen
                                  have hib : st.i.toNat < st.cone.length := by omega
                                  have hval : s2.n_pi + 1#32 + st.i =
                                      BitVec.ofNat 32 (s2.n_pi.toNat + 1 + st.i.toNat) := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [BitVec.toNat_add, hnpi1Eq, BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by have := s2.new_len.isLt; omega)]
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      refine ih ⟨st.i + 1#32,
                                        st.cone.set st.i.toNat (s2.n_pi + 1#32 + st.i),
                                        by omega, by simp [hslen],
                                          ?_⟩ _ (by dsimp only; omega) trivial (by
                                          rename_i hm_s; fold_pk at hm_s; dsimp only; fperm hm_s)
                                      intro j hj; rw [hi1] at hj
                                      by_cases hje : j = st.i.toNat
                                      · subst hje; rw [List.getElem?_set_self hib, hval]
                                      · rw [List.getElem?_set_ne (Ne.symm hje)]
                                        exact st.hall j (by omega)
                              · ftactic =>
                                  have hdone : st.i.toNat = nCone.toNat := by
                                    have hle := st.hi_le; have hlt32 := s2.new_len.isLt
                                    have h1 : BitVec.toNat (1 : BitVec 32) = 1 := rfl
                                    rw [h1] at hc
                                    omega
                                  have hcbv : ConeBufValid s2.n_pi.toNat s2.new_len.toNat
                                      nCone.toNat st.cone := by
                                    have hstlen := st.hlen
                                    refine ⟨by omega, by omega, fun j hj => ?_, fun j hj => ?_⟩
                                    · refine ⟨BitVec.ofNat 32 (s2.n_pi.toNat + 1 + j),
                                        st.hall j (by omega), ?_, ?_⟩
                                      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                                          have := s2.new_len.isLt; omega)]
                                        omega
                                      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                                          have := s2.new_len.isLt; omega)]
                                        omega
                                    · refine ⟨BitVec.ofNat 32 (s2.n_pi.toNat + 1 + j),
                                        BitVec.ofNat 32 (s2.n_pi.toNat + 1 + (j + 1)),
                                        st.hall j (by omega), st.hall (j + 1) (by omega), ?_⟩
                                      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt (by have := s2.new_len.isLt; omega),
                                        Nat.mod_eq_of_lt (by have := s2.new_len.isLt; omega)]; omega
                                  have hBufs2 : ConeSatBufsOk s2 b2.l2n st.cone b2.lits b2.dimBs :=
                                      by
                                    have hstlen : st.cone.length = s2.new_cap.toNat := st.hlen
                                    generalize st.cone = c0 at hstlen ⊢
                                    dsimp only [b2, b1]; rw [hs2Eq, ← hs1Eq] at hstlen ⊢
                                    exact ⟨hBufs.1, hstlen, hBufs.2.2⟩
                                  have hClr2 : LocalClearInv s2.new_cap.toNat b2.n2l := by
                                    dsimp only [b2, b1]; rw [hs2Eq, ← hs1Eq]; exact hLocalClr
                                  let Rref := array64 s2.orig_aig b2.origW ⋆
                                      array (t := i32) s2.subst b2.sub ⋆
                                    bytesMem (s2.subst +
                                      BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b2.subPad ⋆
                                    array (t := i32) s2.ht b2.ht ⋆ array64 s2.out_pairs b2.outW ⋆
                                      Rbytes
                                  have href_pre : (coneSatMem s2 b2.newW b2.n2l b2.l2n st.cone
                                      b2.lits b2.dimBs ⋆ Rref) ml := by
                                    unfold coneSatMem; rw [gwb, cecCtxMem_eq_At]
                                    dsimp only [Rcone, Rref] at hmst ⊢; fperm hmst
                                  apply wp_call_of_spec
                                  refine zs_has_coneRefute _ _ _ _
                                    ⟨s2, b2.newW, b2.n2l, b2.l2n, st.cone, b2.lits, b2.dimBs, ng2,
                                      Rref,
                                      gwb.symm, hNew2, hClr2, hBufs2.1, hBufs2.2.2.1,
                                        hBufs2.2.2.2.1,
                                      hBufs2.2.2.2.2.1, hBufs2.2.2.2.2.2.1, hBufs2.2.2.2.2.2.2,
                                      hcbv, href_pre, ?_⟩
                                  rintro ok3 s3 n2l3 l2n3 lits3 dimBs3 m3 hs3Eq _ _ _ _ hm3' _
                                  have h3wb : s3.work_base = s.work_base := by rw [hs3Eq, gwb]
                                  have hm3At : ∃ R3, (Eq ((toCecCtx s3).toBytes.At s.work_base) ⋆
                                      R3) m3 := by
                                    unfold coneSatMem at hm3'; rw [h3wb, cecCtxMem_eq_At] at hm3'
                                    simp only [sep_assoc] at hm3'; exact ⟨_, hm3'⟩
                                  obtain ⟨R3, hm3At⟩ := hm3At
                                  sym => fsteps_nogrp

private theorem wp_hint_u32_safe {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (K : Tup Val [.bool, i32] → Expr Val Cont [.bool])
    (hcx : cxPtr = s.work_base) (hne : ¬ hintsBs.isEmpty)
    (hsafe : CecSeparatedSafe s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m)
    (hFail : (cecFullMem s b probBs hintsBs ⋆ R) m →
      wp zsSafeRunEnv1 Q X (K (false, 0#32, ())) m)
    (hOk : ∀ v s' m',
      { s with hints_pos := s'.hints_pos } = s' →
      CecSeparatedSafe s' b probBs hintsBs orig ng outs →
      (cecFullMem s' b probBs hintsBs ⋆ R) m' →
      wp zsSafeRunEnv1 Q X (K (true, v, ())) m') :
    wp zsSafeRunEnv1 Q X
      (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
        "cec_hint_u32" (Arg.var cxPtr, ()) K) m := by
  have hhints := hsafe.2.2.2.2.2.2.2.2.1
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints
  apply wp_call_of_spec
  refine Or.inl (zs_has_hintU32 _ _ _ _ ?_)
  simp only [vals, Arg.val]
  let Rhint := array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆
      array (t := i32) s.subst b.sub ⋆
    bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
    array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
    array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
    array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
    bytesMem s.dimacs_buf b.dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    bytesMem s.prob_ptr probBs ⋆ R
  refine ⟨s, hintsBs, Rhint, hhints.1, hhints.2.2, ?_, ?_⟩
  · unfold cecFullMem at hm; rw [cecArenaMem_eq_initTables, ← hcx] at hm
    dsimp only [Rhint]; fperm hm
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
      have hsafe' := zs_sepSafe_after_hintsPos hsafe rfl (fun _ => hstr')
      have hmFull' : (cecFullMem s' b probBs hintsBs ⋆ R) m' := by
        unfold cecFullMem; rw [cecArenaMem_eq_initTables]
        have hw' : s'.work_base = cxPtr := hcx.symm
        rw [hw']; dsimp only [s', Rhint] at hm' ⊢; fperm hm'
      exact hOk _ s' m' rfl hsafe' hmFull'
    · simp only [hrem, ↓reduceIte]; exact hFail hm

private theorem cec_exec_hint_op_safe :
    ∀ xs m Q X, zsSafeHintOpSpec xs m Q X →
      Func.wp zsSafeRunEnv1 cec_exec_hint_op_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X ⟨s, b, probBs, hintsBs, orig, ng, outs, R, hcx, hne, hsafe, hm, hQ⟩
  have hQ_f : ∀ m', Q (false, ()) m' := fun m' => hQ (false, ()) m' (fun h => by cases h)
  have hinv0 : s.work_base = s.work_base ∧ s.work_end = s.work_end ∧
      s.prob_ptr = s.prob_ptr ∧ s.prob_end = s.prob_end ∧
      s.hints_ptr = s.hints_ptr ∧ s.hints_end = s.hints_end ∧ s.n_ops = s.n_ops :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmAt : ∃ R0 : Mem 64 → Prop, (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ R0) m := by
    have hm' := hm; unfold cecFullMem cecArenaMem at hm'; rw [← hcx, cecCtxMem_eq_At] at hm'
    simp only [sep_assoc] at hm'; exact ⟨_, hm'⟩
  obtain ⟨R0, hmAt⟩ := hmAt
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ_f m
    · ftactic => exact hQ_f m
    · ftactic =>
        clear hmAt R0
        apply wp_hint_u32_safe _ hcx hne hsafe hm
        · intro _; sym => fsteps; ftactic => exact hQ_f m
        intro tag s1 m1 hs1 hsafe1 hm1
        have hcx1 : cxPtr = s1.work_base := by rw [← hs1, hcx]
        have hinv1 : s1.work_base = s.work_base ∧ s1.work_end = s.work_end ∧
            s1.prob_ptr = s.prob_ptr ∧ s1.prob_end = s.prob_end ∧
            s1.hints_ptr = s.hints_ptr ∧ s1.hints_end = s.hints_end ∧ s1.n_ops = s.n_ops := by
          rw [← hs1]; exact hinv0
        sym =>
          fsteps
          ftactic =>
            apply wp_hint_u32_safe _ hcx1 hne hsafe1 hm1
            · intro _; sym => fsteps; ftactic => exact hQ_f m1
            intro opLen s2 m2 hs2 hsafe2 hm2
            have hcx2 : cxPtr = s2.work_base := by rw [← hs2, hcx1]
            have hinv2 : s2.work_base = s.work_base ∧ s2.work_end = s.work_end ∧
                s2.prob_ptr = s.prob_ptr ∧ s2.prob_end = s.prob_end ∧
                s2.hints_ptr = s.hints_ptr ∧ s2.hints_end = s.hints_end ∧ s2.n_ops = s.n_ops := by
              rw [← hs2]; exact hinv1
            sym =>
              fsteps_nogrp
              · ftactic => exact hQ_f m2
              · ftactic =>
                  apply wp_hint_u32_safe _ hcx2 hne hsafe2 hm2
                  · intro _
                    refine wp_join_state1 (fun st : Bool => st)
                      (fun ok _ => ok = false)
                      (fun _ ok m' hok => by subst hok; sym => fsteps; ftactic => exact hQ_f m')
                      (fun _ _ => by sym => fsteps; ftactic => rfl)
                  intro stopNode s3 m3 hs3 hsafe3 hm3
                  have hcx3 : cxPtr = s3.work_base := by rw [← hs3, hcx2]
                  have hinv3 : s3.work_base = s.work_base ∧ s3.work_end = s.work_end ∧
                      s3.prob_ptr = s.prob_ptr ∧ s3.prob_end = s.prob_end ∧
                      s3.hints_ptr = s.hints_ptr ∧ s3.hints_end = s.hints_end ∧
                        s3.n_ops = s.n_ops := by
                    rw [← hs3]; exact hinv2
                  refine wp_join_state1 (fun st : Bool => st)
                    (fun ok m' => zsSafeOutputPost s probBs hintsBs orig outs R (ok, ()) m') ?_ ?_
                  · intro _ ok m' hpost
                    sym => fsteps; ftactic => exact hQ (ok, ()) m' hpost
                  · intro _ _
                    sym =>
                      fsteps
                      ftactic =>
                        rcases hsafe3 with ⟨horig, hnew, hht, hsub, hout, hn2l, hbufs, hsok, hhints,
                          hleCap⟩
                        let Rstr :=
                            bytesMem (s3.subst + BitVec.ofNat 64 (4 * s3.orig_len.toNat)) b.subPad ⋆
                          array64 s3.out_pairs b.outW ⋆ array (t := i32) s3.node_to_local b.n2l ⋆
                          array (t := i32) s3.local_to_node b.l2n ⋆
                            array (t := i32) s3.cone_buf b.cone ⋆
                          array (t := i32) s3.lits_buf b.lits ⋆ bytesMem s3.dimacs_buf b.dimBs ⋆
                          cecSubWorkMem s3.sub_work (s3.work_end.toNat - s3.sub_work.toNat)
                            (s3.kitten_ok != 0#32) s3.kissat_hdr s3.kitten_max_v.toNat ⋆
                          bytesMem s3.prob_ptr probBs ⋆ bytesMem s3.hints_ptr hintsBs ⋆ R
                        apply wp_call_of_spec
                        refine Or.inl (zs_has_strashStep _ _ _ _ ?_)
                        simp only [vals, Arg.val]
                        refine ⟨s3, b.origW, b.newW, b.sub, b.ht, orig, ng, Rstr,
                          horig, ⟨hnew, hht⟩, hsub, hsok,
                          by unfold cecFullMem at hm3; rw [cecArenaMem_eq_strashStepMem,
                            ← hcx3] at hm3
                             dsimp only [Rstr]; fperm hm3, ?_⟩
                        intro ok2 s' newW' sub' ht' ng' m' hStr' hSub' hs' hOk' _ hm' _
                        cases ok2
                        · sym => fsteps; ftactic => exact fun h => by cases h
                        · let b' : CecBufs := { b with newW := newW', sub := sub', ht := ht' }
                          have hsafe' := zs_sepSafe_after_strash (probBs := probBs)
                            ⟨horig, hnew, hht, hsub, hout, hn2l, hbufs, hsok, hhints, hleCap⟩
                            hStr' hSub' hs' hOk'
                          have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆ R) m' := by
                            unfold cecFullMem; rw [cecArenaMem_eq_strashStepMem]
                            dsimp only [Rstr, b'] at hm' ⊢; rw [← hs'] at hm' ⊢; rw [hcx3] at hm'
                            dsimp only at hm' ⊢; fperm hm'
                          sym =>
                            fsteps
                            ftactic =>
                              exact fun _ =>
                                ⟨s', b', ng', hsafe', by rw [← hs']; exact hinv3.1,
                                  by rw [← hs']; exact hinv3.2.1, by rw [← hs']; exact hinv3.2.2.1,
                                  by rw [← hs']; exact hinv3.2.2.2.1,
                                    by rw [← hs']; exact hinv3.2.2.2.2.1,
                                  by rw [← hs']; exact hinv3.2.2.2.2.2.1,
                                    by rw [← hs']; exact hinv3.2.2.2.2.2.2,
                                  hmFull'⟩
              · ftactic => exact hQ_f m2
              · ftactic => exact hQ_f m2
              · ftactic =>
                  apply wp_hint_u32_safe _ hcx2 hne hsafe2 hm2
                  · intro _; sym => fsteps; ftactic => exact hQ_f m2
                  intro target s3 m3 hs3 hsafe3 hm3
                  have hcx3 : cxPtr = s3.work_base := by rw [← hs3, hcx2]
                  sym =>
                    fsteps
                    ftactic =>
                      apply wp_hint_u32_safe _ hcx3 hne hsafe3 hm3
                      · intro _; sym => fsteps; ftactic => exact hQ_f m3
                      intro refLit s4 m4 hs4 hsafe4 hm4
                      have hcx4 : cxPtr = s4.work_base := by rw [← hs4, hcx3]
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_hint_u32_safe _ hcx4 hne hsafe4 hm4
                          · intro _; sym => fsteps; ftactic => exact hQ_f m4
                          intro flags s5 m5 hs5 hsafe5 hm5
                          have hcx5 : cxPtr = s5.work_base := by rw [← hs5, hcx4]
                          sym =>
                            fsteps
                            ftactic =>
                              apply wp_hint_u32_safe _ hcx5 hne hsafe5 hm5
                              · intro _; sym => fsteps; ftactic => exact hQ_f m5
                              intro nCone s6 m6 hs6 hsafe6 hm6
                              have hcx6 : cxPtr = s6.work_base := by rw [← hs6, hcx5]
                              have hinv6 : s6.work_base = s.work_base ∧ s6.work_end = s.work_end ∧
                                  s6.prob_ptr = s.prob_ptr ∧ s6.prob_end = s.prob_end ∧
                                  s6.hints_ptr = s.hints_ptr ∧ s6.hints_end = s.hints_end ∧
                                    s6.n_ops = s.n_ops := by
                                rw [← hs6, ← hs5, ← hs4, ← hs3]; exact hinv2
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hQ_f m6
                                · ftactic =>
                                    have hhints6 := hsafe6.2.2.2.2.2.2.2.2.1
                                    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints6
                                    let Req := array64 s6.orig_aig b.origW ⋆
                                      bytesMem (s6.subst +
                                        BitVec.ofNat 64 (4 * s6.orig_len.toNat)) b.subPad ⋆
                                      array (t := i32) s6.ht b.ht ⋆ array64 s6.out_pairs b.outW ⋆
                                      bytesMem s6.prob_ptr probBs ⋆ R
                                    apply wp_call_of_spec
                                    refine Or.inl (zs_has_checkEquivSat _ _ _ _ ?_)
                                    simp only [vals, Arg.val]
                                    refine ⟨s6, b.newW, b.sub, b.n2l, b.l2n, b.cone, b.lits,
                                        b.dimBs,
                                      hintsBs, orig, ng, Req, hcx6, hsafe6.2.1, hsafe6.2.2.2.1,
                                      hsafe6.2.2.2.2.2.2.2.1, hsafe6.2.2.2.2.2.1,
                                        hsafe6.2.2.2.2.2.2.1,
                                      hhints6, by
                                        unfold cecFullMem at hm6
                                        rw [cecArenaMem_eq_coneSatMem] at hm6
                                        dsimp only [Req]; fperm hm6, ?_⟩
                                    intro ok s' sub' n2l' l2n' cone' lits' dimBs' m' hs' hSub' hOk'
                                      hN2l' hBufs' hStr' hm' _
                                    cases ok
                                    · sym => fsteps; ftactic => exact hQ_f m'
                                    · let b' : CecBufs :=
                                        { b with
                                          sub := sub', n2l := n2l', l2n := l2n',
                                          cone := cone', lits := lits', dimBs := dimBs' }
                                      have hsafe' :=
                                          zs_sepSafe_after_equiv hsafe6 hs' hSub' hOk' hN2l' hBufs'
                                            hStr' hne
                                      have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆ R) m' := by
                                        unfold cecFullMem; rw [cecArenaMem_eq_coneSatMem]
                                        dsimp only [Req, b'] at hm' ⊢
                                        rw [hs'] at hm' ⊢; dsimp only at hm' ⊢; fperm hm'
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          exact hQ (true, ()) m' fun _ =>
                                            ⟨s', b', ng, hsafe', by rw [hs']; exact hinv6.1,
                                              by rw [hs']; exact hinv6.2.1,
                                                by rw [hs']; exact hinv6.2.2.1,
                                              by rw [hs']; exact hinv6.2.2.2.1,
                                                by rw [hs']; exact hinv6.2.2.2.2.1,
                                              by rw [hs']; exact hinv6.2.2.2.2.2.1,
                                                by rw [hs']; exact hinv6.2.2.2.2.2.2,
                                              hmFull'⟩
              · ftactic => exact hQ_f m2
              · ftactic => exact hQ_f m2
              · ftactic =>
                  apply wp_hint_u32_safe _ hcx2 hne hsafe2 hm2
                  · intro _; sym => fsteps; ftactic => exact hQ_f m2
                  intro target s3 m3 hs3 hsafe3 hm3
                  have hcx3 : cxPtr = s3.work_base := by rw [← hs3, hcx2]
                  sym =>
                    fsteps
                    ftactic =>
                      apply wp_hint_u32_safe _ hcx3 hne hsafe3 hm3
                      · intro _; sym => fsteps; ftactic => exact hQ_f m3
                      intro refLit s4 m4 hs4 hsafe4 hm4
                      have hcx4 : cxPtr = s4.work_base := by rw [← hs4, hcx3]
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_hint_u32_safe _ hcx4 hne hsafe4 hm4
                          · intro _; sym => fsteps; ftactic => exact hQ_f m4
                          intro flags s5 m5 hs5 hsafe5 hm5
                          have hcx5 : cxPtr = s5.work_base := by rw [← hs5, hcx4]
                          sym =>
                            fsteps
                            ftactic =>
                              apply wp_hint_u32_safe _ hcx5 hne hsafe5 hm5
                              · intro _; sym => fsteps; ftactic => exact hQ_f m5
                              intro nCut s6 m6 hs6 hsafe6 hm6
                              have hcx6 : cxPtr = s6.work_base := by rw [← hs6, hcx5]
                              sym =>
                                fsteps
                                ftactic =>
                                  apply wp_hint_u32_safe _ hcx6 hne hsafe6 hm6
                                  · intro _; sym => fsteps; ftactic => exact hQ_f m6
                                  intro nCone s7 m7 hs7 hsafe7 hm7
                                  have hcx7 : cxPtr = s7.work_base := by rw [← hs7, hcx6]
                                  have hinv7 : s7.work_base = s.work_base ∧
                                      s7.work_end = s.work_end ∧
                                      s7.prob_ptr = s.prob_ptr ∧ s7.prob_end = s.prob_end ∧
                                      s7.hints_ptr = s.hints_ptr ∧ s7.hints_end = s.hints_end ∧
                                        s7.n_ops = s.n_ops := by
                                    rw [← hs7, ← hs6, ← hs5, ← hs4, ← hs3]; exact hinv2
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hQ_f m7
                                    · ftactic =>
                                        have hhints7 := hsafe7.2.2.2.2.2.2.2.2.1
                                        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints7
                                        let Rsim := array64 s7.orig_aig b.origW ⋆
                                          bytesMem (s7.subst +
                                            BitVec.ofNat 64 (4 * s7.orig_len.toNat)) b.subPad ⋆
                                          array (t := i32) s7.ht b.ht ⋆
                                            array64 s7.out_pairs b.outW ⋆
                                          bytesMem s7.prob_ptr probBs ⋆ R
                                        apply wp_call_of_spec
                                        refine Or.inl (zs_has_checkEquivSim _ _ _ _ ?_)
                                        simp only [vals, Arg.val]
                                        refine ⟨s7, b.newW, b.sub, b.n2l, b.l2n, b.cone, b.lits,
                                            b.dimBs,
                                          hintsBs, orig, ng, Rsim, hcx7, hsafe7.2.1, hsafe7.2.2.2.1,
                                          hsafe7.2.2.2.2.2.2.2.1, hsafe7.2.2.2.2.2.1,
                                            hsafe7.2.2.2.2.2.2.1,
                                          hhints7, by
                                            unfold cecFullMem at hm7
                                            rw [cecArenaMem_eq_coneSatMem] at hm7
                                            dsimp only [Rsim]; fperm hm7, ?_⟩
                                        intro ok s' sub' n2l' l2n' cone' dimBs' m' hs' hSub' hOk'
                                          hN2l' hBufs' hStr' hm' _
                                        cases ok
                                        · sym => fsteps; ftactic => exact hQ_f m'
                                        · let b' : CecBufs :=
                                            { b with
                                              sub := sub', n2l := n2l', l2n := l2n',
                                              cone := cone', dimBs := dimBs' }
                                          have hsEq' : s' =
                                              { s7 with
                                                hints_pos := s'.hints_pos,
                                                kissat_hdr := s'.kissat_hdr,
                                                kitten_ok := s'.kitten_ok,
                                                kitten_max_v := s'.kitten_max_v } := by
                                            rw [hs']
                                          have hsafe' :=
                                              zs_sepSafe_after_equiv hsafe7 hsEq' hSub' hOk' hN2l'
                                                hBufs' hStr' hne
                                          have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆
                                              R) m' := by
                                            unfold cecFullMem; rw [cecArenaMem_eq_coneSatMem]
                                            dsimp only [Rsim, b'] at hm' ⊢
                                            rw [hs'] at hm' ⊢; dsimp only at hm' ⊢; fperm hm'
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              exact hQ (true, ()) m' fun _ =>
                                                ⟨s', b', ng, hsafe', by rw [hs']; exact hinv7.1,
                                                  by rw [hs']; exact hinv7.2.1,
                                                    by rw [hs']; exact hinv7.2.2.1,
                                                  by rw [hs']; exact hinv7.2.2.2.1,
                                                    by rw [hs']; exact hinv7.2.2.2.2.1,
                                                  by rw [hs']; exact hinv7.2.2.2.2.2.1,
                                                    by rw [hs']; exact hinv7.2.2.2.2.2.2,
                                                  hmFull'⟩
              · ftactic => exact hQ_f m2
              · ftactic => exact hQ_f m2
              · ftactic =>
                  apply wp_hint_u32_safe _ hcx2 hne hsafe2 hm2
                  · intro _; sym => fsteps; ftactic => exact hQ_f m2
                  intro nCone s3 m3 hs3 hsafe3 hm3
                  have hcx3 : cxPtr = s3.work_base := by rw [← hs3, hcx2]
                  have hinv3 : s3.work_base = s.work_base ∧ s3.work_end = s.work_end ∧
                      s3.prob_ptr = s.prob_ptr ∧ s3.prob_end = s.prob_end ∧
                      s3.hints_ptr = s.hints_ptr ∧ s3.hints_end = s.hints_end ∧
                        s3.n_ops = s.n_ops := by
                    rw [← hs3]; exact hinv2
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hQ_f m3
                    · ftactic =>
                        apply wp_call_of_spec
                        refine Or.inr ⟨rfl, rfl, rfl, ?_⟩
                        dsimp only [vals, Arg.val]
                        refine ⟨s3, b, probBs, hintsBs, orig, ng, outs, R, hcx3, hne, hsafe3, hm3,
                            ?_⟩
                        intro res m' hpost
                        sym =>
                          fsteps
                          ftactic =>
                            refine hQ res m' fun hok => ?_
                            obtain ⟨s', b', ng', hs', f1, f2, f3, f4, f5, f6, f7, hm'⟩ := hpost hok
                            exact ⟨s', b', ng', hs', f1.trans hinv3.1, f2.trans hinv3.2.1,
                              f3.trans hinv3.2.2.1, f4.trans hinv3.2.2.2.1,
                                f5.trans hinv3.2.2.2.2.1,
                              f6.trans hinv3.2.2.2.2.2.1, f7.trans hinv3.2.2.2.2.2.2, hm'⟩
              · ftactic =>
                  have hhints2 := hsafe2.2.2.2.2.2.2.2.2.1
                  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hhints2
                  have hl2nLen : s2.orig_len.toNat ≤ b.l2n.length := by
                    rw [hsafe2.2.2.2.2.2.2.1.1]; exact hsafe2.2.2.2.2.2.2.2.2.2
                  let Rcex := array64 s2.new_aig b.newW ⋆ array (t := i32) s2.subst b.sub ⋆
                    bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b.subPad ⋆
                    array (t := i32) s2.ht b.ht ⋆ array (t := i32) s2.node_to_local b.n2l ⋆
                    array (t := i32) s2.cone_buf b.cone ⋆ array (t := i32) s2.lits_buf b.lits ⋆
                    bytesMem s2.dimacs_buf b.dimBs ⋆
                    cecSubWorkMem s2.sub_work (s2.work_end.toNat - s2.sub_work.toNat)
                      (s2.kitten_ok != 0#32) s2.kissat_hdr s2.kitten_max_v.toNat ⋆
                    bytesMem s2.prob_ptr probBs ⋆ R
                  apply wp_call_of_spec
                  refine Or.inl (zs_has_checkCexPi _ _ _ _ ?_)
                  simp only [vals, Arg.val]
                  refine ⟨s2, b.origW, b.outW, b.l2n, hintsBs, orig, outs, Rcex,
                    hsafe2.1, hsafe2.2.2.2.2.1, hl2nLen, hhints2,
                    by unfold cecFullMem at hm2; rw [cecArenaMem_to_checkCexPi, ← hcx2] at hm2
                       dsimp only [Rcex]; fperm hm2, ?_⟩
                  intro ok s' l2n' m' hl2n' hs' hstr' hm' _ _
                  cases ok
                  · sym => fsteps; ftactic => exact hQ_f m'
                  · let b' : CecBufs := { b with l2n := l2n' }
                    have heq : s' =
                        { s2 with hints_pos := s'.hints_pos, cex_found := s'.cex_found } :=
                      hs'.symm
                    have hsafe' : CecSeparatedSafe s' b' probBs hintsBs orig ng outs := by
                      rcases hsafe2 with ⟨a1, a2, a3, a4, a5, a6, ab, a8, _, a10⟩
                      rw [heq] at hstr' ⊢; dsimp only [b']
                      exact ⟨a1, a2, a3, a4, a5, a6, ⟨hl2n'.trans ab.1, ab.2⟩, a8,
                        by simpa [hne] using hstr', a10⟩
                    have hmFull' : (cecFullMem s' b' probBs hintsBs ⋆ R) m' := by
                      unfold cecFullMem
                      rw [cecArenaMem_to_checkCexPi]; dsimp only [Rcex, b'] at hm' ⊢
                      rw [heq] at hm' ⊢; dsimp only at hm' ⊢; rw [hcx2] at hm'; fperm hm'
                    sym =>
                      fsteps
                      ftactic =>
                        exact hQ (true, ()) m' fun _ =>
                          ⟨s', b', ng, hsafe', by rw [heq]; exact hinv2.1,
                            by rw [heq]; exact hinv2.2.1, by rw [heq]; exact hinv2.2.2.1,
                            by rw [heq]; exact hinv2.2.2.2.1, by rw [heq]; exact hinv2.2.2.2.2.1,
                            by rw [heq]; exact hinv2.2.2.2.2.2.1,
                              by rw [heq]; exact hinv2.2.2.2.2.2.2,
                            hmFull'⟩
              · ftactic => exact hQ_f m2

private theorem cec_run_ctx_safe {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcx : cxPtr = s.work_base)
    (hsafe : CecSeparatedSafe s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m) :
    Func.wp zsSafeRunCtxEnv cec_run_ctx_body (cxPtr,
      ()) m (fun _ _ => True) (fun _ _ _ _ => False) := by
  have hmLoad : ∃ R0, (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ R0) m := by
    have hm' := hm; unfold cecFullMem cecArenaMem at hm'; rw [← hcx, cecCtxMem_eq_At] at hm'
    simp only [sep_assoc] at hm'; exact ⟨_, hm'⟩
  obtain ⟨R0, hmLoad⟩ := hmLoad
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec
        refine Or.inr (Or.inr ⟨rfl, rfl, rfl, ?_⟩)
        dsimp only [vals, Arg.val]
        refine ⟨s, b, probBs, hintsBs, orig, ng, outs, R, hcx, hsafe, hm, fun _ _ => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => trivial
          · ftactic => trivial
    · ftactic =>
        have hne : s.hints_ptr ≠ s.hints_end := by assumption
        have hnEmp : ¬ hintsBs.isEmpty := by
          intro hemp
          have hh := hsafe.2.2.2.2.2.2.2.2.1
          simp only [hemp, ↓reduceIte] at hh
          rw [hh.1, hh.2] at hne; exact hne rfl
        let St := BitVec 32 × CecCtxState × CecBufs × Aig
        let proj : St → Tup Val [i32] := fun st => (st.1, ())
        let μ : St → Nat := fun st => s.n_ops.toNat - st.1.toNat
        let Inv : St → Mem 64 → Prop := fun st m' =>
          st.1.toNat ≤ s.n_ops.toNat ∧
          st.2.1.work_base = s.work_base ∧ st.2.1.work_end = s.work_end ∧
          st.2.1.prob_ptr = s.prob_ptr ∧ st.2.1.prob_end = s.prob_end ∧
          st.2.1.hints_ptr = s.hints_ptr ∧ st.2.1.hints_end = s.hints_end ∧
          st.2.1.n_ops = s.n_ops ∧
          CecSeparatedSafe st.2.1 st.2.2.1 probBs hintsBs orig st.2.2.2 outs ∧
          (cecFullMem st.2.1 st.2.2.1 probBs hintsBs ⋆ R) m'
        apply wp_while_state proj μ Inv
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              exact hJ (0#32, s, b, ng) m ⟨Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsafe,
                hm⟩
        · intro J ⟨opI, sI, bI, ngI⟩ mI ⟨hiLe, hwbI, hweI, hppI, hpeI, hhpI, hheI, hnopsI, hsafeI,
            hmI⟩ hStep
          dsimp only [Blocks.get, proj]
          have hmLoadI : ∃ R1, (Eq ((toCecCtx sI).toBytes.At cxPtr) ⋆ R1) mI := by
            have hm' := hmI; unfold cecFullMem cecArenaMem at hm'
            rw [← hcx.trans hwbI.symm, cecCtxMem_eq_At] at hm'
            simp only [sep_assoc] at hm'; exact ⟨_, hm'⟩
          obtain ⟨R1, hmLoadI⟩ := hmLoadI
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : opI.toNat < s.n_ops.toNat := hnopsI ▸ ‹opI.toNat < sI.n_ops.toNat›
                apply wp_call_of_spec
                refine Or.inr (Or.inl ⟨rfl, rfl, rfl, ?_⟩)
                dsimp only [vals, Arg.val]
                refine ⟨sI, bI, probBs, hintsBs, orig, ngI, outs, R,
                  hcx.trans hwbI.symm, hnEmp, hsafeI, hmI, ?_⟩
                intro ⟨ok, ⟨⟩⟩ m' hpost
                have h1 : (opI + 1#32).toNat = opI.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hiLt) s.n_ops.isLt)]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      obtain ⟨s', b', ng', hsafe', f1, f2, f3, f4, f5, f6, f7, hm'⟩ :=
                        hpost (by assumption)
                      exact hStep (opI + 1#32, s', b', ng') m'
                        (by dsimp only [μ]; omega)
                        ⟨by dsimp only; omega, f1.trans hwbI, f2.trans hweI, f3.trans hppI,
                          f4.trans hpeI,
                         f5.trans hhpI, f6.trans hheI, f7.trans hnopsI, hsafe', hm'⟩
                  · ftactic => trivial
            · ftactic => trivial
            · ftactic => trivial
            · ftactic => trivial
            · ftactic => trivial

private theorem zs_safeRunEnv1_sound : ModuleEnvSound zsSafeRunEnv1 cecLinkedMod := by
  have hBase := cecLinked_uninl_moduleOk.env_sound rfl
  have hwf_out : cec_check_output_sat_body.Wf :=
    LeanQbe.T.Examples.Cec.Src.ConeSat.fns_wf _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              List.mem_cons_self))))))))))))
  have hlk_out : lookupFn cecLinkedMod "cec_check_output_sat" [i64, i32] [.bool] =
      some cec_check_output_sat_body :=
    zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_cone
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              List.mem_cons_self)))))))))))))) rfl
  intro f as bs xs m Q X h
  rcases h with hB | ⟨rfl, rfl, rfl, hOut⟩
  · obtain ⟨body, hlk, hwp⟩ := hBase f as bs xs m Q X hB
    exact ⟨body, hlk, wp_env_mono (fun _ _ _ _ _ _ _ hr => Or.inl hr) _ m hwp⟩
  · refine ⟨cec_check_output_sat_body, hlk_out, ?_⟩
    have hren : denote Val Cont (reifyFunc cec_check_output_sat_body) (pushTup xs []) [] =
        cec_check_output_sat_body Val Cont xs := by
      have hr := congrFun (congrFun (congrFun (Func.renorm_eq_self hwf_out) Val) Cont) xs
      simpa [Func.renorm, denoteFunc] using hr
    rw [hren]
    exact wp_env_mono (fun _ _ _ _ _ _ _ hr => Or.inl hr) _ m
      (cec_check_output_sat_safe xs m Q X hOut)

private theorem zs_safeRunCtxEnv_sound : ModuleEnvSound zsSafeRunCtxEnv cecLinkedMod := by
  have hEnv1 := zs_safeRunEnv1_sound
  have hwf_exec : cec_exec_hint_op_body.Wf :=
    LeanQbe.T.Examples.Cec.Src.Driver.fns_wf _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hwf_empty : cec_check_empty_hints_body.Wf :=
    LeanQbe.T.Examples.Cec.Src.Driver.fns_wf _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  have hlk_exec : lookupFn cecLinkedMod "cec_exec_hint_op" [i64] [.bool] =
      some cec_exec_hint_op_body :=
    zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_drv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))))) rfl
  have hlk_empty : lookupFn cecLinkedMod "cec_check_empty_hints" [i64] [.bool] =
      some cec_check_empty_hints_body :=
    zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_drv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))) rfl
  intro f as bs xs m Q X h
  rcases h with h1 | ⟨rfl, rfl, rfl, hEx⟩ | ⟨rfl, rfl, rfl, hEm⟩
  · obtain ⟨body, hlk, hwp⟩ := hEnv1 f as bs xs m Q X h1
    exact ⟨body, hlk, wp_env_mono (fun _ _ _ _ _ _ _ hr => Or.inl hr) _ m hwp⟩
  · refine ⟨cec_exec_hint_op_body, hlk_exec, ?_⟩
    have hren : denote Val Cont (reifyFunc cec_exec_hint_op_body) (pushTup xs []) [] =
        cec_exec_hint_op_body Val Cont xs := by
      have hr := congrFun (congrFun (congrFun (Func.renorm_eq_self hwf_exec) Val) Cont) xs
      simpa [Func.renorm, denoteFunc] using hr
    rw [hren]
    exact wp_env_mono (fun _ _ _ _ _ _ _ hr => Or.inl hr) _ m
      (cec_exec_hint_op_safe xs m Q X hEx)
  · refine ⟨cec_check_empty_hints_body, hlk_empty, ?_⟩
    have hren : denote Val Cont (reifyFunc cec_check_empty_hints_body) (pushTup xs []) [] =
        cec_check_empty_hints_body Val Cont xs := by
      have hr := congrFun (congrFun (congrFun (Func.renorm_eq_self hwf_empty) Val) Cont) xs
      simpa [Func.renorm, denoteFunc] using hr
    rw [hren]
    exact wp_env_mono (fun _ _ _ _ _ _ _ hr => Or.inl (Or.inl hr)) _ m
      (cec_check_empty_hints_safe xs m Q X hEm)

/-- **Separated-Placement No-UB for `cec_run_ctx`:** holds on ANY placement (including `ρ_mid`
with disjoint `CecCtx`, `data`, and `sub_work`) satisfying `CecSeparatedSafe` and
`cxPtr = s.work_base`. -/
public theorem zs_cecRunCtx_no_ub_of_safe {cxPtr : BitVec 64} {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcx : cxPtr = s.work_base)
    (hsafe : CecSeparatedSafe s b probBs hintsBs orig ng outs)
    (hm : (cecFullMem s b probBs hintsBs ⋆ R) m) (fuel : Nat) :
    interpFn cecLinkedMod fuel
      ⟨"cec_run_ctx", [i64], [i64], cec_run_ctx_body⟩ (cxPtr, ()) m ≠ .ub := by
  have hwf : cec_run_ctx_body.Wf :=
    LeanQbe.T.Examples.Cec.Src.Driver.fns_wf _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
  intro hub
  have hok := interpFn_sound cecLinkedMod zsSafeRunCtxEnv zs_safeRunCtxEnv_sound
    ⟨"cec_run_ctx", [i64], [i64], cec_run_ctx_body⟩ (cxPtr, ()) m
    (fun _ _ => True) (fun _ _ _ _ => False) hwf (cec_run_ctx_safe hcx hsafe hm) fuel
  rw [hub] at hok; exact hok

private theorem univNativeBinSlabIndepCecNoUb_std3_bundle : True := by
  let _ := @zs_cecRunCtx_no_ub_of_safe
  trivial

#assert_std3 univNativeBinSlabIndepCecNoUb_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecNoUb
