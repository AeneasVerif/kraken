/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
/-! # FrameCalc WP Proofs: `lk_level_normalize`, `lk_level_is_geq`, `lk_level_is_equivalent`
(`ProofsCoreAlgLevel6.lean`) — `Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry`,
`framecalc.check true` WP proofs closing `Core/Level.lean` to 45/45 = 100%. -/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
  LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
  LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
  LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom LeanQbe.T.Examples.LeanKernel.Core.Name
  LeanQbe.T.Examples.LeanKernel.Core.Level LeanQbe.T.Examples.LeanKernel.Core.Spec
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open scoped LeanQbe.T.FC
local fc_simp_set! wpU := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq,
  wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons,
  Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]
public section
/-! ## 1. Public Specifications -/
/-- FrameCalc WP specification of `Core/Level.lean:lk_level_normalize`. -/
@[expose] def lkLevelNormalizeSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pool, u, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (_ : LkLevelNormLtOk W)
      (s : σ) (ext : AllocMap) (lu : LkLevel) (F : Mem 64 → Prop),
      lkLevelSize lu < 2 ^ 60 ∧ (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (lkLevelNormalizeLex lu) r)) → Q (r, ()) m'
/-- FrameCalc WP specification of `Core/Level.lean:lk_level_is_geq`. -/
@[expose] def lkLevelIsGeqSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, u, v, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (_ : LkLevelNormLtOk W)
      (s : σ) (ext : AllocMap) (lu lv : LkLevel) (F : Mem 64 → Prop),
      (∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2) ∧
      lkLevelSize lu < 2 ^ 60 ∧ lkLevelSize lv < 2 ^ 60 ∧
      (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧ W.RealL s lv v ∧
      ∀ res s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (res = (if (lkLevelNormalizeLex lu).geqCore (lkLevelNormalizeLex lv) then 1#32 else 0#32) ∨
          res = 2#32) → Q (res, ()) m'
/-- FrameCalc WP specification of `Core/Level.lean:lk_level_is_equivalent`. -/
@[expose] def lkLevelIsEquivalentSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, u, v, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (_ : LkLevelNormLtOk W)
      (s : σ) (ext : AllocMap) (lu lv : LkLevel) (F : Mem 64 → Prop),
      lkLevelSize lu < 2 ^ 60 ∧ lkLevelSize lv < 2 ^ 60 ∧
      (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧ W.RealL s lv v ∧
      ∀ res s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (res = (if (lu == lv) || (lkLevelNormalizeLex lu == lkLevelNormalizeLex lv) then 1#32
                else 0#32) ∨ res = 2#32) → Q (res, ()) m'
theorem lkLevelNormalizeSpec_xfree : lkLevelNormalizeSpec.XFree := by xfree
theorem lkLevelIsGeqSpec_xfree : lkLevelIsGeqSpec.XFree := by xfree
theorem lkLevelIsEquivalentSpec_xfree : lkLevelIsEquivalentSpec.XFree := by xfree
end
/-! ## 2. Modular Sub-Loop WP Lemmas for `lk_level_normalize` -/
section SubLoopHelpers
variable {Γ : Env} {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
  {s : σ} {ext : AllocMap} {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
private abbrev eNormPendDrainDesc (rt pbase pcap0 pPtr0 ptop0 cur0 : BitVec 64) (oom0 : BitVec 32)
    (Jout : Cont [i64, i64, i64, i64, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Jp => Blocks.cons (fun p =>
    nCmp64 CmpOp.ugt (Arg.var p.2.2.1) (Arg.var pbase) fun cgt =>
    Expr.jnz (Arg.var cgt)
      (nBin64 (OpCode.sub i64) (Arg.var p.2.2.1) (Arg.imm 1) fun pm1 =>
        nLdIdx8 (Arg.var p.2.1) (Arg.var pm1) fun item =>
        let jOom := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var pm1, Arg.var cur0,
          Arg.imm 1, ())
        let jItem := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var pm1, Arg.var item,
          Arg.var oom0, ())
        nBin64 (OpCode.and i64) (Arg.var item) (Arg.imm 1) fun b1 =>
        nCmp64 CmpOp.eq (Arg.var b1) (Arg.imm 0) fun cns =>
        Expr.jnz (Arg.var cns)
          (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var item, ()) fun tg =>
            nCmp32 CmpOp.eq (Arg.var tg.1) (Arg.imm 2) fun cmx =>
            Expr.jnz (Arg.var cmx)
              (Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pg =>
                eNormPendPushMax pg.2.1 pm1 item fun pt2 =>
                  Expr.jump Jp.1 (Arg.var pg.1, Arg.var pg.2.1, Arg.var pt2, ())) Blocks.nil)
                fun Jg => eGrowU64Plus2 rt p.1 p.2.1 pm1 jOom jOom
                  (fun nc np => Expr.jump Jg.1 (Arg.var nc, Arg.var np, Arg.var oom0, ()))) jItem)
          jItem)
      (Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var cur0,
        Arg.var oom0, ())))
    Blocks.nil) fun Jp => Expr.jump Jp.1 (Arg.var pcap0, Arg.var pPtr0, Arg.var ptop0, ())
private theorem lkNormPendDrainDesc_wp (ops : LkLevelWorldOps W)
    {pbase pcap0 pPtr0 ptop0 cur0 fPtr aPtr : BitVec 64} {fCap aCap pRawCap0 : Nat}
    {orig : LkLevel} {pBelow : List (BitVec 64)} {pend0 : List (LkLevel × BitVec 64)}
    {pTail0 : List UInt8} {Jout : Cont [i64, i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hfresh0 : Alloc3Fresh ext fPtr aPtr pPtr0) (hpbase : pBelow.length = pbase.toNat)
    (hptop0 : pBelow.length + pend0.length = ptop0.toNat) (hne0 : pend0 ≠ [])
    (htopLe0 : ptop0.toNat ≤ pcap0.toNat) (hcapPos0 : 0 < pcap0.toNat)
    (hcapLe0 : pcap0.toNat ≤ 0x01000000) (hrawGe0 : 8 * pcap0.toNat ≤ pRawCap0)
    (hrawLt0 : pRawCap0 < 2 ^ 64)
    (htot0 : 8 * (pBelow.length + pend0.length) + pTail0.length = pRawCap0)
    (hreal0 : ∀ e ∈ pend0, W.RealL s e.1 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig)
    (hm0 : (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr0 pRawCap0) ⋆
      bytes pPtr0 (bytes64 (pBelow ++ pend0.map Prod.snd) ++ pTail0) ⋆ F) m0)
    (hOom : ∀ pcap' pPtr' ptop' pRawCap' pWords' pTail' m', Alloc3Fresh ext fPtr aPtr pPtr' →
      pWords'.length = ptop'.toNat → ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat →
      pcap'.toNat ≤ 0x01000000 → 8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * pWords'.length + pTail'.length = pRawCap' →
      (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 pWords' ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', cur0, 1#32, ()) m')
    (hOk : ∀ pcap' pPtr' ptop' item itemLvl pRawCap' pend' pTail' m',
      Alloc3Fresh ext fPtr aPtr pPtr' → pBelow.length + pend'.length = ptop'.toNat →
      ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat → pcap'.toNat ≤ 0x01000000 →
      8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * (pBelow.length + pend'.length) + pTail'.length = pRawCap' → W.RealL s itemLvl item →
      lkLevelSize itemLvl ≤ lkLevelSize orig →
      (∀ e ∈ pend', W.RealL s e.1 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig) →
      lkReduceMax (lkFlattenMax (lkLevelNormalizeLex itemLvl) ++ lkNormPendFlat pend') =
        lkReduceMax (lkNormPendFlat pend0) →
      (1 + lkNormWork itemLvl) + lkNormPendWork pend' + 1 ≤ lkNormPendWork pend0 →
      (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (pBelow ++ pend'.map Prod.snd) ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', item, 0#32, ()) m') :
    wp Γ Q X (eNormPendDrainDesc rt pbase pcap0 pPtr0 ptop0 cur0 0#32 Jout) m0 := by
  refine wp_while_record (ts := [i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (LkLevel × BitVec 64) × List UInt8)
    (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => lkNormPendWork st.2.2.2.2.1)
    (fun st => let (pcap, pPtr, ptop, pRawCap, pend, pTail) := st
      Alloc3Fresh ext fPtr aPtr pPtr ∧ pend ≠ [] ∧ pBelow.length + pend.length = ptop.toNat ∧
      ptop.toNat ≤ pcap.toNat ∧ 0 < pcap.toNat ∧ pcap.toNat ≤ 0x01000000 ∧
      8 * pcap.toNat ≤ pRawCap ∧ pRawCap < 2 ^ 64 ∧
      8 * (pBelow.length + pend.length) + pTail.length = pRawCap ∧
      (∀ e ∈ pend, W.RealL s e.1 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig) ∧
      lkReduceMax (lkNormPendFlat pend) = lkReduceMax (lkNormPendFlat pend0) ∧
      lkNormPendWork pend ≤ lkNormPendWork pend0)
    (fun st => W.Inv s (allocMap3 ext fPtr fCap aPtr aCap st.2.1 st.2.2.2.1) ⋆
      bytes st.2.1 (bytes64 (pBelow ++ st.2.2.2.2.1.map Prod.snd) ++ st.2.2.2.2.2) ⋆ F) emp
    (fun _ hL => hL (pcap0, pPtr0, ptop0, pRawCap0, pend0, pTail0) m0
      ⟨hfresh0, hne0, hptop0, htopLe0, hcapPos0, hcapLe0, hrawGe0, hrawLt0, htot0, hreal0, rfl,
        Nat.le_refl _⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨pcap, pPtr, ptop, pRawCap, pend, pTail⟩ m1
      ⟨hfresh, hne, hptop, htopLe, hcapPos, hcapLe, hrawGe, hrawLt, htot, hreal, hred, hwk⟩
      hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at ⊢
  dsimp only at hfresh hne hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hreal hred hwk hm1
  obtain ⟨pInit, ⟨lvl, item⟩, rfl⟩ := list_exists_snoc hne
  have hgt : pbase.toNat < ptop.toNat := by simp at hptop; omega
  have hpm1 := bv64_sub1 (a := ptop) (by omega)
  have hpopLen : (pBelow ++ pInit.map Prod.snd).length + 1 = ptop.toNat := by simp at hptop ⊢; omega
  have hpopEq : pBelow ++ (pInit ++ [(lvl, item)]).map Prod.snd =
      (pBelow ++ pInit.map Prod.snd) ++ [item] := by simp [List.append_assoc]
  have hm1' : (bytes pPtr (bytes64 ((pBelow ++ pInit.map Prod.snd) ++ [item]) ++ pTail) ⋆
      (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆ F)) m1 := by
    rw [← hpopEq]; fperm hm1
  fsimp [wpU]; refine jnz_t (bv64_ult_t hgt) <| lkU64PopLoad hpopLen
    (by simp [List.length_append, List.length_map] at htot ⊢; omega) hm1' fun hm1p => ?_
  let pTail1 := Int.toBytes 8 item.toInt ++ pTail
  have htail1Len : 8 * (pBelow.length + pInit.length) + pTail1.length = pRawCap := by
    simp only [pTail1, List.length_append, Int.toBytes_length]
    simp only [List.length_append, List.length_singleton] at htot; omega
  have hm1p' : (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
      bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m1 := by fperm hm1p
  have hitem := hreal (lvl, item) (by simp)
  have hdone : ∀ (hl : lkLevelSize lvl ≤ lkLevelSize orig),
      Jout (pcap, pPtr, ptop - (1 : BitVec 64), item, 0#32, ()) m1 := fun hl =>
    hOk pcap pPtr (ptop - (1 : BitVec 64)) item lvl pRawCap pInit pTail1 m1 hfresh
      (by simp at hptop; omega) (by omega) hcapPos hcapLe hrawGe hrawLt htail1Len hitem.1 hl
      (fun e he => hreal e (List.mem_append_left _ he))
      (by rw [← lkNormPendFlat_snoc]; exact hred)
      (by rw [lkNormPendWork_append] at hwk; simp [lkNormPendWork] at hwk; omega) hm1p'
  cases hlv : lvl with
  | zero =>
    clear ih; exact jnz_np ((isTaggedScalar_iff_and1_ne item).mp
      ((ops.level_zero_iff (hlv ▸ hitem.1)).2.mpr rfl)) (hdone (hlv ▸ hitem.2))
  | succ _ | imax _ _ | param _ | mvar _ =>
    have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
      have := (ops.level_zero_iff (hlv ▸ hitem.1)).2.mp h; cases this
    clear ih; refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
      wpCall hTag <| ops.level_tag_ok (hlv ▸ hitem.1) (sep_h3 hm1p') ?_
    fsimp [wpU]; dsimp only [lkLevelTag]; exact jnz_np (by decide) (hdone (hlv ▸ hitem.2))
  | max l1 l2 =>
    subst hlv; have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
      have := (ops.level_zero_iff hitem.1).2.mp h; cases this
    have hOom1 : ∀ m', (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
        bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m' →
        Jout (pcap, pPtr, ptop - (1 : BitVec 64), cur0, 1#32, ()) m' := fun m' hm' =>
      hOom pcap pPtr (ptop - (1 : BitVec 64)) pRawCap (pBelow ++ pInit.map Prod.snd) pTail1 m'
        hfresh (by simp at hptop ⊢; omega) (by omega) hcapPos hcapLe hrawGe hrawLt
        (by simp [List.length_append, List.length_map]; exact htail1Len) hm'
    refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
      wpCall hTag <| ops.level_tag_ok hitem.1 (sep_h3 hm1p') ?_
    fsimp [wpU]; refine jnz_p rfl <| wp_fwd_join fun Jg hJg =>
      lkGrowU64Plus2_wp hRealloc hfresh (by simp at hptop ⊢; omega) hcapPos hcapLe (by omega)
        hrawGe hrawLt (by simp [List.length_append, List.length_map]; exact htail1Len) hm1p'
        (hOom1 m1 hm1p') hOom1
        fun pcap' pPtr' pRawCap' pTail' m2 hfresh' hle2 hcapPos' hcapLe' hrawGe' hrawLt' htot'
          h16 hm2 => hJg _ m2 <| lkNormPendPushMax_wp ops hGet hitem (by simp at hptop ⊢; omega)
            (by omega) h16 hrawLt' htot' hreal hred hm2
            fun s1 s0 m4 hpt2 htot4 hreal4 hred4 hmeas hm4' =>
            ih (pcap', pPtr', ((ptop - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64),
              pRawCap', pInit ++ [(l2, s1), (l1, s0)], pTail'.drop 16) m4
              (by dsimp only; exact hmeas)
              ⟨hfresh', by simp, by simp at hptop ⊢; omega, by omega, hcapPos', hcapLe', hrawGe',
                hrawLt', htot4, hreal4, hred4, by omega⟩ (by rw [sep_emp]; exact hm4')
private abbrev eNormPendDrainAsc (rt pbase pcap0 pPtr0 ptop0 cur0 : BitVec 64)
    (hasRes0 oom0 : BitVec 32) (Jout : Cont [i64, i64, i64, i64, i32, i32, i32]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i32, i32]]) (fun Jp => Blocks.cons (fun p =>
    let jExit := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1,
      Arg.var p.2.2.2.2.1, Arg.var oom0, Arg.var p.2.2.2.2.2.1, ())
    nCmp64 CmpOp.ugt (Arg.var p.2.2.1) (Arg.var pbase) fun cgt =>
    Expr.jnz (Arg.var cgt) (nCmp32 CmpOp.eq (Arg.var p.2.2.2.2.2.1) (Arg.imm 0) fun cfn =>
      Expr.jnz (Arg.var cfn) (nCmp32 CmpOp.eq (Arg.var oom0) (Arg.imm 0) fun coom =>
        Expr.jnz (Arg.var coom)
          (nBin64 (OpCode.sub i64) (Arg.var p.2.2.1) (Arg.imm 1) fun pm1 =>
            nLdIdx8 (Arg.var p.2.1) (Arg.var pm1) fun item =>
            let jOom := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var pm1,
              Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.imm 1, Arg.var p.2.2.2.2.2.1, ())
            Expr.group (sig := [[i64, i64, i64, i64, i32, i32, i32]]) (fun _ => Blocks.cons
              (fun q => Expr.jump Jp.1 (Arg.var q.1, Arg.var q.2.1, Arg.var q.2.2.1,
                Arg.var q.2.2.2.1, Arg.var q.2.2.2.2.1, Arg.var q.2.2.2.2.2.2.1, ())) Blocks.nil)
              fun Jnext =>
            let jFound := Expr.jump Jnext.1 (Arg.var p.1, Arg.var p.2.1, Arg.var pm1,
              Arg.var item, Arg.imm 0, Arg.var oom0, Arg.imm 1, ())
            nBin64 (OpCode.and i64) (Arg.var item) (Arg.imm 1) fun b1 =>
            nCmp64 CmpOp.eq (Arg.var b1) (Arg.imm 0) fun cns =>
            Expr.jnz (Arg.var cns)
              (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var item, ()) fun tg =>
                nCmp32 CmpOp.eq (Arg.var tg.1) (Arg.imm 2) fun cmx =>
                Expr.jnz (Arg.var cmx)
                  (Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pg =>
                    eNormPendPushMax pg.2.1 pm1 item fun pt2 =>
                      Expr.jump Jnext.1 (Arg.var pg.1, Arg.var pg.2.1, Arg.var pt2,
                        Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var pg.2.2.1,
                        Arg.var p.2.2.2.2.2.1, ())) Blocks.nil) fun Jg =>
                    eGrowU64Plus2 rt p.1 p.2.1 pm1 jOom jOom
                      (fun nc np => Expr.jump Jg.1 (Arg.var nc, Arg.var np, Arg.var oom0, ())))
                  jFound) jFound) jExit) jExit) jExit)
    Blocks.nil) fun Jp => Expr.jump Jp.1 (Arg.var pcap0, Arg.var pPtr0, Arg.var ptop0,
      Arg.var cur0, Arg.var hasRes0, Arg.imm 0, ())
private theorem lkNormPendDrainAsc_wp (ops : LkLevelWorldOps W)
    {pbase pcap0 pPtr0 ptop0 cur0 fPtr aPtr : BitVec 64} {hasRes0 : BitVec 32}
    {fCap aCap pRawCap0 : Nat} {orig : LkLevel} {pBelow : List (BitVec 64)}
    {pend0 : List (LkLevel × BitVec 64)} {pTail0 : List UInt8}
    {Jout : Cont [i64, i64, i64, i64, i32, i32, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hfresh0 : Alloc3Fresh ext fPtr aPtr pPtr0) (hpbase : pBelow.length = pbase.toNat)
    (hptop0 : pBelow.length + pend0.length = ptop0.toNat) (htopLe0 : ptop0.toNat ≤ pcap0.toNat)
    (hcapPos0 : 0 < pcap0.toNat) (hcapLe0 : pcap0.toNat ≤ 0x01000000)
    (hrawGe0 : 8 * pcap0.toNat ≤ pRawCap0) (hrawLt0 : pRawCap0 < 2 ^ 64)
    (htot0 : 8 * (pBelow.length + pend0.length) + pTail0.length = pRawCap0)
    (hreal0 : ∀ e ∈ pend0, W.RealL s e.1 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig)
    (hm0 : (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr0 pRawCap0) ⋆
      bytes pPtr0 (bytes64 (pBelow ++ pend0.map Prod.snd) ++ pTail0) ⋆ F) m0)
    (hOom : ∀ pcap' pPtr' ptop' pRawCap' pWords' pTail' m', Alloc3Fresh ext fPtr aPtr pPtr' →
      pWords'.length = ptop'.toNat → ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat →
      pcap'.toNat ≤ 0x01000000 → 8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * pWords'.length + pTail'.length = pRawCap' →
      (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 pWords' ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', cur0, hasRes0, 1#32, 0#32, ()) m')
    (hEmpty : pend0 = [] → ∀ m',
      (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr0 pRawCap0) ⋆
        bytes pPtr0 (bytes64 (pBelow ++ pend0.map Prod.snd) ++ pTail0) ⋆ F) m' →
      Jout (pcap0, pPtr0, ptop0, cur0, hasRes0, 0#32, 0#32, ()) m')
    (hFound : ∀ pcap' pPtr' ptop' item itemLvl pRawCap' pend' pTail' m',
      Alloc3Fresh ext fPtr aPtr pPtr' → pBelow.length + pend'.length = ptop'.toNat →
      ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat → pcap'.toNat ≤ 0x01000000 →
      8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * (pBelow.length + pend'.length) + pTail'.length = pRawCap' →
      W.RealL s itemLvl item → lkLevelSize itemLvl ≤ lkLevelSize orig →
      (∀ e ∈ pend', W.RealL s e.1 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig) →
      lkReduceMax (lkFlattenMax (lkLevelNormalizeLex itemLvl) ++ lkNormPendFlat pend') =
        lkReduceMax (lkNormPendFlat pend0) →
      (1 + lkNormWork itemLvl) + lkNormPendWork pend' + 1 ≤ lkNormPendWork pend0 →
      (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (pBelow ++ pend'.map Prod.snd) ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', item, 0#32, 0#32, 1#32, ()) m') :
    wp Γ Q X (eNormPendDrainAsc rt pbase pcap0 pPtr0 ptop0 cur0 hasRes0 0#32 Jout) m0 := by
  refine wp_while_record (ts := [i64, i64, i64, i64, i32, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      Nat × List (LkLevel × BitVec 64) × List UInt8 × LkLevel)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, ()))
    (fun st => (if st.2.2.2.2.2.1 = 0#32 then 1 else 0) + lkNormPendWork st.2.2.2.2.2.2.2.1)
    (fun st => let (pcap, pPtr, ptop, cur, hr, fn, pRawCap, pend, pTail, itLvl) := st
      Alloc3Fresh ext fPtr aPtr pPtr ∧ pBelow.length + pend.length = ptop.toNat ∧
      ptop.toNat ≤ pcap.toNat ∧ 0 < pcap.toNat ∧ pcap.toNat ≤ 0x01000000 ∧
      8 * pcap.toNat ≤ pRawCap ∧ pRawCap < 2 ^ 64 ∧
      8 * (pBelow.length + pend.length) + pTail.length = pRawCap ∧
      (∀ e ∈ pend, W.RealL s e.1 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig) ∧
      (fn = 0#32 → cur = cur0 ∧ hr = hasRes0 ∧
        (pend = [] → pend0 = [] ∧ pcap = pcap0 ∧ pPtr = pPtr0 ∧ ptop = ptop0 ∧
          pRawCap = pRawCap0 ∧ pTail = pTail0) ∧
        lkReduceMax (lkNormPendFlat pend) = lkReduceMax (lkNormPendFlat pend0) ∧
        lkNormPendWork pend ≤ lkNormPendWork pend0) ∧
      (fn ≠ 0#32 → fn = 1#32 ∧ hr = 0#32 ∧ W.RealL s itLvl cur ∧
        lkLevelSize itLvl ≤ lkLevelSize orig ∧
        lkReduceMax (lkFlattenMax (lkLevelNormalizeLex itLvl) ++ lkNormPendFlat pend) =
          lkReduceMax (lkNormPendFlat pend0) ∧
        (1 + lkNormWork itLvl) + lkNormPendWork pend + 1 ≤ lkNormPendWork pend0))
    (fun st => W.Inv s (allocMap3 ext fPtr fCap aPtr aCap st.2.1 st.2.2.2.2.2.2.1) ⋆
      bytes st.2.1 (bytes64 (pBelow ++ st.2.2.2.2.2.2.2.1.map Prod.snd) ++
        st.2.2.2.2.2.2.2.2.1) ⋆ F) emp
    (fun _ hL => hL (pcap0, pPtr0, ptop0, cur0, hasRes0, 0#32, pRawCap0, pend0, pTail0, .zero) m0
      ⟨hfresh0, hptop0, htopLe0, hcapPos0, hcapLe0, hrawGe0, hrawLt0, htot0, hreal0,
        fun _ => ⟨rfl, rfl, fun h => ⟨h, rfl, rfl, rfl, rfl, rfl⟩, rfl, Nat.le_refl _⟩,
        fun h => absurd rfl h⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨pcap, pPtr, ptop, cur, hr, fn, pRawCap, pend, pTail, itLvl⟩ m1
      ⟨hfresh, hptop, htopLe, hcapPos, hcapLe, hrawGe, hrawLt, htot, hreal, hfn0, hfn1⟩
      hm1 ih => ?_
  rw [sep_emp] at hm1
  dsimp only at hfresh hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hreal hfn0 hfn1 hm1
  dsimp only [Blocks.get] at ⊢
  by_cases hfnZ : fn = 0#32
  · subst hfnZ; rcases hfn0 rfl with ⟨rfl, rfl, hnil0, hred, hwk⟩
    cases pend with
    | nil =>
      rcases hnil0 rfl with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; clear ih; fsimp [wpU]
      exact jnz_f (bv64_ult_f (by simp at hptop; omega)) (hEmpty rfl m1 hm1)
    | cons pe pes =>
      obtain ⟨pInit, ⟨lvl, item⟩, hpEq⟩ := list_exists_snoc (xs := pe :: pes) (by simp)
      rw [hpEq] at hptop htot hreal hred hwk hm1
      have hgt : pbase.toNat < ptop.toNat := by simp at hptop; omega
      have hpm1 := bv64_sub1 (a := ptop) (by omega)
      have hpopLen : (pBelow ++ pInit.map Prod.snd).length + 1 = ptop.toNat := by
        simp at hptop ⊢; omega
      have hpopEq : pBelow ++ (pInit ++ [(lvl, item)]).map Prod.snd =
          (pBelow ++ pInit.map Prod.snd) ++ [item] := by simp [List.append_assoc]
      have hm1' : (bytes pPtr (bytes64 ((pBelow ++ pInit.map Prod.snd) ++ [item]) ++ pTail) ⋆
          (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆ F)) m1 := by
        rw [← hpopEq]; fperm hm1
      fsimp [wpU]; refine jnz_t (bv64_ult_t hgt) (jnz_p rfl (jnz_p rfl <| lkU64PopLoad hpopLen
        (by simp [List.length_append, List.length_map] at htot ⊢; omega) hm1' fun hm1p => ?_))
      let pTail1 := Int.toBytes 8 item.toInt ++ pTail
      have htail1Len : 8 * (pBelow.length + pInit.length) + pTail1.length = pRawCap := by
        simp only [pTail1, List.length_append, Int.toBytes_length]
        simp only [List.length_append, List.length_singleton] at htot; omega
      have hm1p' : (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
          bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m1 := by fperm hm1p
      have hitem := hreal (lvl, item) (by simp); refine wp_fwd_join fun Jnext hJnext => ?_
      have hfoundStep : ∀ (hl : lkLevelSize lvl ≤ lkLevelSize orig),
          Jnext (pcap, pPtr, ptop - (1 : BitVec 64), item, 0#32, 0#32, 1#32, ()) m1 := fun hl =>
        hJnext _ m1 <| ih (pcap, pPtr, ptop - (1 : BitVec 64), item, 0#32, 1#32, pRawCap,
          pInit, pTail1, lvl) m1
          (by dsimp only; rw [hpEq]
              simp only [ite_true, show (1#32 : BitVec 32) ≠ 0#32 by decide, ite_false,
                lkNormPendWork_append, lkNormPendWork]; omega)
          ⟨hfresh, by simp at hptop; omega, by omega, hcapPos, hcapLe, hrawGe, hrawLt, htail1Len,
            fun e he => hreal e (List.mem_append_left _ he), fun h => absurd h (by decide),
            fun _ => ⟨rfl, rfl, hitem.1, hl, by rw [← lkNormPendFlat_snoc]; exact hred,
              by rw [lkNormPendWork_append] at hwk; simp [lkNormPendWork] at hwk; omega⟩⟩
          (by rw [sep_emp]; exact hm1p')
      cases hlv : lvl with
      | zero => fsimp [wpU]; exact jnz_np ((isTaggedScalar_iff_and1_ne item).mp
          ((ops.level_zero_iff (hlv ▸ hitem.1)).2.mpr rfl)) (hfoundStep (hlv ▸ hitem.2))
      | succ _ | imax _ _ | param _ | mvar _ =>
        have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
          have := (ops.level_zero_iff (hlv ▸ hitem.1)).2.mp h; cases this
        fsimp [wpU]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
          wpCall hTag <| ops.level_tag_ok (hlv ▸ hitem.1) (sep_h3 hm1p') ?_
        fsimp [wpU]; dsimp only [lkLevelTag]; exact jnz_np (by decide) (hfoundStep (hlv ▸ hitem.2))
      | max l1 l2 =>
        subst hlv; have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
          have := (ops.level_zero_iff hitem.1).2.mp h; cases this
        have hOom1 : ∀ m', (W.Inv s (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
            bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m' →
            Jout (pcap, pPtr, ptop - (1 : BitVec 64), cur, hr, 1#32, 0#32, ()) m' := fun m' hm' =>
          hOom pcap pPtr (ptop - (1 : BitVec 64)) pRawCap (pBelow ++ pInit.map Prod.snd) pTail1 m'
            hfresh (by simp at hptop ⊢; omega) (by omega) hcapPos hcapLe hrawGe hrawLt
            (by simp [List.length_append, List.length_map]; exact htail1Len) hm'
        fsimp [wpU]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
          wpCall hTag <| ops.level_tag_ok hitem.1 (sep_h3 hm1p') ?_
        fsimp [wpU]; refine jnz_p rfl <| wp_fwd_join fun Jg hJg =>
          lkGrowU64Plus2_wp hRealloc hfresh (by simp at hptop ⊢; omega) hcapPos hcapLe (by omega)
            hrawGe hrawLt (by simp [List.length_append, List.length_map]; exact htail1Len) hm1p'
            (hOom1 m1 hm1p') hOom1
            fun pcap' pPtr' pRawCap' pTail' m2 hfresh' hle2 hcapPos' hcapLe' hrawGe' hrawLt' htot'
              h16 hm2 => hJg _ m2 <| lkNormPendPushMax_wp ops hGet hitem (by simp at hptop ⊢; omega)
                (by omega) h16 hrawLt' htot' hreal hred hm2 fun s1 s0 m4 hpt2 htot4 hreal4 hred4
                hmeas hm4' => hJnext _ m4 <| ih (pcap', pPtr',
                  ((ptop - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), cur, hr, 0#32,
                  pRawCap', pInit ++ [(l2, s1), (l1, s0)], pTail'.drop 16, .zero) m4
                  (by dsimp only; rw [hpEq]; omega)
                  ⟨hfresh', by simp at hptop ⊢; omega, by omega, hcapPos', hcapLe', hrawGe',
                    hrawLt', htot4, hreal4, fun _ => ⟨rfl, rfl, fun h => by simp at h, hred4,
                    by omega⟩, fun h => absurd rfl h⟩ (by rw [sep_emp]; exact hm4')
  · rcases hfn1 hfnZ with ⟨rfl, rfl, hitReal, hitSz, hred, hwk⟩; clear ih; fsimp [wpU]
    by_cases hgt : pbase.toNat < ptop.toNat
    · exact jnz_t (bv64_ult_t hgt) (jnz_np (by decide) (hFound pcap pPtr ptop cur itLvl pRawCap
        pend pTail m1 hfresh hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hitReal hitSz hreal
        hred hwk hm1))
    · exact jnz_f (bv64_ult_f hgt) (hFound pcap pPtr ptop cur itLvl pRawCap pend pTail m1 hfresh
        hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hitReal hitSz hreal hred hwk hm1)
private abbrev eNormFstkLoop (rt acap0 aPtr0 atop0 fsPtr0 : BitVec 64) (oom0 : BitVec 32)
    (Jafter : Cont [i64, i64, i64, i32, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64]]) (fun Jf => Blocks.cons (fun p =>
    let jExit := Expr.jump Jafter (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var oom0,
      Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1, ())
    nCmp64 CmpOp.ugt (Arg.var p.2.2.2.2.2.1) (Arg.imm 0) fun cgt =>
    Expr.jnz (Arg.var cgt) (nCmp32 CmpOp.eq (Arg.var oom0) (Arg.imm 0) fun coom =>
      Expr.jnz (Arg.var coom)
        (nBin64 (OpCode.sub i64) (Arg.var p.2.2.2.2.2.1) (Arg.imm 1) fun fm1 =>
          let jOom := Expr.jump Jafter (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.imm 1,
            Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var fm1, ())
          nLdIdx8 (Arg.var p.2.2.2.2.1) (Arg.var fm1) fun it =>
          Expr.group (sig := [[i64, i64, i64, i32, i64, i64, i64]]) (fun _ =>
            Blocks.cons (fun q => Expr.jump Jf.1 (Arg.var q.1, Arg.var q.2.1, Arg.var q.2.2.1,
              Arg.var q.2.2.2.2.1, Arg.var q.2.2.2.2.2.1, Arg.var q.2.2.2.2.2.2.1, ()))
              Blocks.nil) fun Jnext =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pa =>
              nStIdx8 (Arg.var pa.2.1) (Arg.var p.2.2.1) (Arg.var it)
                (nBin64 (OpCode.add i64) (Arg.var p.2.2.1) (Arg.imm 1) fun at1 =>
                  Expr.jump Jnext.1 (Arg.var pa.1, Arg.var pa.2.1, Arg.var at1, Arg.var pa.2.2.1,
                    Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var fm1, ()))) Blocks.nil)
              fun Ja =>
            let decOomA := Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
              (Arg.var rt, Arg.var it, ()) fun _ => jOom
            nCmp64 CmpOp.eq (Arg.var p.2.2.1) (Arg.var p.1) fun ceq =>
            Expr.jnz (Arg.var ceq)
              (nBin64 (OpCode.shl i64) (Arg.var p.1) (Arg.imm 1) fun nac =>
                Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => decOomA) Blocks.nil)
                  fun Jao => eGrowBody rt p.1 p.2.1 nac (OpCode.shl i64) 3 (Expr.jump Jao.1 ())
                    decOomA
                    (fun nc np => Expr.jump Ja.1 (Arg.var nc, Arg.var np, Arg.var oom0, ())))
              (Expr.jump Ja.1 (Arg.var p.1, Arg.var p.2.1, Arg.var oom0, ()))) Blocks.nil)
            fun JpushArg =>
          nBin64 (OpCode.and i64) (Arg.var it) (Arg.imm 1) fun b1 =>
          nCmp64 CmpOp.eq (Arg.var b1) (Arg.imm 0) fun cns =>
          Expr.jnz (Arg.var cns)
            (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var it, ()) fun tg =>
              nCmp32 CmpOp.eq (Arg.var tg.1) (Arg.imm 2) fun cmx =>
              Expr.jnz (Arg.var cmx)
                (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                  (Arg.var it, Arg.imm 0, ()) fun c0 =>
                  Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                    (Arg.var it, Arg.imm 1, ()) fun c1 =>
                  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var c0.1, ()) fun _ =>
                  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var c1.1, ()) fun _ =>
                  Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                    (Arg.var rt, Arg.var it, ()) fun _ =>
                  let decOomF := Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                    (Arg.var rt, Arg.var c0.1, ()) fun _ =>
                    Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                      (Arg.var rt, Arg.var c1.1, ()) fun _ => jOom
                  Expr.group (sig := [[i32, i64, i64]]) (fun _ => Blocks.cons (fun pf =>
                    nStIdx8 (Arg.var pf.2.2.1) (Arg.var fm1) (Arg.var c1.1)
                      (nBin64 (OpCode.add i64) (Arg.var fm1) (Arg.imm 1) fun f1 =>
                        nStIdx8 (Arg.var pf.2.2.1) (Arg.var f1) (Arg.var c0.1)
                          (nBin64 (OpCode.add i64) (Arg.var f1) (Arg.imm 1) fun f2 =>
                            Expr.jump Jnext.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                              Arg.var pf.1, Arg.var pf.2.1, Arg.var pf.2.2.1,
                              Arg.var f2, ())))) Blocks.nil) fun Jfs =>
                  nBin64 (OpCode.add i64) (Arg.var fm1) (Arg.imm 2) fun need =>
                  nCmp64 CmpOp.ugt (Arg.var need) (Arg.var p.2.2.2.1) fun cgtf =>
                  Expr.jnz (Arg.var cgtf)
                    (nBin64 (OpCode.shl i64) (Arg.var p.2.2.2.1) (Arg.imm 1) fun sh =>
                      nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nfc =>
                      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => decOomF) Blocks.nil)
                        fun Jfo => eGrowBody rt p.2.2.2.1 p.2.2.2.2.1 nfc (OpCode.shl i64) 3
                          (Expr.jump Jfo.1 ()) decOomF
                          (fun nc np => Expr.jump Jfs.1
                            (Arg.var oom0, Arg.var nc, Arg.var np, ())))
                    (Expr.jump Jfs.1 (Arg.var oom0, Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, ())))
                (Expr.jump JpushArg.1 ()))
            (Expr.jump JpushArg.1 ())) jExit) jExit)
    Blocks.nil) fun Jf => Expr.jump Jf.1 (Arg.var acap0, Arg.var aPtr0, Arg.var atop0, Arg.imm 8,
      Arg.var fsPtr0, Arg.imm 1, ())
private theorem lkNormFstkLoop_wp (ops : LkLevelWorldOps W)
    {acap0 aPtr0 atop0 fsPtr0 resPtr fPtr pPtr : BitVec 64} {s0 : σ}
    {fCap pCap aRawCap0 fsRawCap0 : Nat} {lu0 resOrig : LkLevel} {aBelow : List (BitVec 64)}
    {topArgs0 : List (LkLevel × BitVec 64)} {aTail0 fsTail0 : List UInt8}
    {Jafter : Cont [i64, i64, i64, i32, i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hst0 : W.Step s0 s)
    (hfresh0 : Alloc3Fresh ext fPtr aPtr0 pPtr) (hfs0 : fsPtr0 ≠ 0#64)
    (hfsNone0 : allocMap3 ext fPtr fCap aPtr0 aRawCap0 pPtr pCap fsPtr0 = none)
    (hatop0 : aBelow.length + topArgs0.length = atop0.toNat) (haLe0 : atop0.toNat ≤ acap0.toNat)
    (haPos0 : 0 < acap0.toNat) (haCap0 : acap0.toNat ≤ 0x01000000)
    (haRawGe0 : 8 * acap0.toNat ≤ aRawCap0) (haRawLt0 : aRawCap0 < 2 ^ 64)
    (haTot0 : 8 * (aBelow.length + topArgs0.length) + aTail0.length = aRawCap0)
    (hfsRawGe0 : 64 ≤ fsRawCap0) (hfsRawLt0 : fsRawCap0 < 2 ^ 64)
    (hfsTot0 : 8 + fsTail0.length = fsRawCap0) (hresSz : lkLevelSize resOrig ≤ lkLevelSize lu0)
    (hresReal : W.RealL s (lkLevelNormalizeLex resOrig) resPtr)
    (hargs0 : ∀ e ∈ topArgs0, W.RealL s e.1 e.2 ∧ e.1.getOffset < lkLevelSize lu0)
    (hm0 : (W.Inv s (AllocMap.insert (allocMap3 ext fPtr fCap aPtr0 aRawCap0 pPtr pCap)
        fsPtr0 fsRawCap0) ⋆
      bytes aPtr0 (bytes64 (aBelow ++ topArgs0.map Prod.snd) ++ aTail0) ⋆
      bytes fsPtr0 (bytes64 [resPtr] ++ fsTail0) ⋆ F) m0)
    (hAfter : ∀ acap' aPtr' atop' oom' fcap' fsPtr' fslen' s' aRawCap' fsRawCap'
      aWords' aTail' fsWords' fsTail' (topArgs' : List (LkLevel × BitVec 64)) m',
      W.Step s s' → W.Step s0 s' → Alloc3Fresh ext fPtr aPtr' pPtr → fsPtr' ≠ 0#64 →
      allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap fsPtr' = none →
      aWords'.length = atop'.toNat → atop'.toNat ≤ acap'.toNat → 0 < acap'.toNat →
      acap'.toNat ≤ 0x01000000 → 8 * acap'.toNat ≤ aRawCap' → aRawCap' < 2 ^ 64 →
      8 * aWords'.length + aTail'.length = aRawCap' → fsWords'.length = fslen'.toNat →
      fslen'.toNat ≤ fcap'.toNat → 0 < fcap'.toNat → fcap'.toNat ≤ 0x01000000 →
      8 * fcap'.toNat ≤ fsRawCap' → fsRawCap' < 2 ^ 64 →
      8 * fsWords'.length + fsTail'.length = fsRawCap' →
      aWords' = aBelow ++ topArgs'.map Prod.snd → (∀ e ∈ topArgs', W.RealL s' e.1 e.2) →
      (∀ w ∈ fsWords', W.ValidObj s' w) →
      (oom' = 0#32 → fslen' = 0#64 ∧ aBelow.length + topArgs'.length = atop'.toNat ∧
        topArgs'.map Prod.fst =
          topArgs0.map Prod.fst ++ lkFlattenMax (lkLevelNormalizeLex resOrig) ∧
        ∀ e ∈ topArgs', W.RealL s' e.1 e.2 ∧ e.1.getOffset < lkLevelSize lu0) →
      (W.Inv s' (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap)
          fsPtr' fsRawCap') ⋆ bytes aPtr' (bytes64 aWords' ++ aTail') ⋆
        bytes fsPtr' (bytes64 fsWords' ++ fsTail') ⋆ F) m' →
      Jafter (acap', aPtr', atop', oom', fcap', fsPtr', fslen', ()) m') :
    wp Γ Q X (eNormFstkLoop rt acap0 aPtr0 atop0 fsPtr0 0#32 Jafter) m0 := by
  refine wp_while_record (ts := [i64, i64, i64, i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × σ × Nat × Nat ×
      List (LkLevel × BitVec 64) × List UInt8 × List (LkLevel × BitVec 64) × List UInt8)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, ()))
    (fun st => lkFstkSizeSum st.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun st => let (acap, aPtr, atop, fcap, fsPtr, fslen, s1, aRawCap, fsRawCap,
        topArgs, aTail, fstk, fsTail) := st
      W.Step s s1 ∧ Alloc3Fresh ext fPtr aPtr pPtr ∧ fsPtr ≠ 0#64 ∧
      allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap fsPtr = none ∧
      aBelow.length + topArgs.length = atop.toNat ∧ atop.toNat ≤ acap.toNat ∧ 0 < acap.toNat ∧
      acap.toNat ≤ 0x01000000 ∧ 8 * acap.toNat ≤ aRawCap ∧ aRawCap < 2 ^ 64 ∧
      8 * (aBelow.length + topArgs.length) + aTail.length = aRawCap ∧
      fstk.length = fslen.toNat ∧ fslen.toNat ≤ fcap.toNat ∧ 0 < fcap.toNat ∧
      fcap.toNat ≤ 0x01000000 ∧ 8 * fcap.toNat ≤ fsRawCap ∧ fsRawCap < 2 ^ 64 ∧
      8 * fstk.length + fsTail.length = fsRawCap ∧
      (∀ e ∈ topArgs, W.RealL s1 e.1 e.2 ∧ e.1.getOffset < lkLevelSize lu0) ∧
      (∀ e ∈ fstk, W.RealL s1 e.1 e.2) ∧
      topArgs.map Prod.fst ++ lkFstkFlat fstk =
        topArgs0.map Prod.fst ++ lkFlattenMax (lkLevelNormalizeLex resOrig))
    (fun st =>
      let (_, aPtr, _, _, fsPtr, _, s1, aRawCap, fsRawCap, topArgs, aTail, fstk, fsTail) := st
      W.Inv s1 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
        bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fstk.map Prod.snd) ++ fsTail) ⋆ F) emp
    (fun _ hL => hL (acap0, aPtr0, atop0, 8#64, fsPtr0, 1#64, s, aRawCap0, fsRawCap0, topArgs0,
        aTail0, [(lkLevelNormalizeLex resOrig, resPtr)], fsTail0) m0
      ⟨W.step_refl s, hfresh0, hfs0, hfsNone0, hatop0, haLe0, haPos0, haCap0, haRawGe0, haRawLt0,
        haTot0, rfl, by decide, by decide, by decide, hfsRawGe0, hfsRawLt0, by simpa using hfsTot0,
        hargs0, fun e he => by simp at he; subst he; exact hresReal,
        by simp [lkFstkFlat]⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨acap, aPtr, atop, fcap, fsPtr, fslen, s1, aRawCap, fsRawCap, topArgs, aTail, fstk,
      fsTail⟩ m1 ⟨hst1, hfresh, hfsNe, hfsNone, hatop, haLe, haPos, haCap, haRawGe, haRawLt, haTot,
      hfslen, hfsLe, hfsPos, hfsCap, hfsRawGe, hfsRawLt, hfsTot, hargs, hfsReal, hflatInv⟩
      hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only at hm1; dsimp only [Blocks.get] at ⊢
  cases fstk with
  | nil =>
    have hf0 : fslen = 0#64 := BitVec.eq_of_toNat_eq (by simp at hfslen ⊢; exact hfslen.symm)
    subst hf0; clear ih; fsimp [wpU]
    refine jnz_f (bv64_ult_f (by decide)) (hAfter acap aPtr atop 0#32 fcap fsPtr 0#64 s1 aRawCap
      fsRawCap (aBelow ++ topArgs.map Prod.snd) aTail [] fsTail topArgs m1 hst1
      (W.step_trans hst0 hst1) hfresh hfsNe hfsNone (by simp [hatop]) haLe haPos haCap haRawGe
      haRawLt (by simp; exact haTot) rfl hfsLe hfsPos hfsCap hfsRawGe hfsRawLt hfsTot rfl
      (fun e he => (hargs e he).1) (fun _ h => by cases h)
      (fun _ => ⟨rfl, hatop, by simpa [lkFstkFlat] using hflatInv, hargs⟩) hm1)
  | cons fe fes =>
    obtain ⟨fsInit, ⟨lvl, it⟩, hfsEq⟩ := list_exists_snoc (xs := fe :: fes) (by simp)
    rw [hfsEq] at hfslen hfsTot hfsReal hflatInv hm1
    have hfsPos' : 0 < fslen.toNat := by simp at hfslen; omega
    have hfm1 := bv64_sub1 hfsPos'
    have hpopLen : (fsInit.map Prod.snd).length + 1 = fslen.toNat := by simp at hfslen ⊢; omega
    have hm1' : (bytes fsPtr (bytes64 (fsInit.map Prod.snd ++ [it]) ++ fsTail) ⋆
        (W.Inv s1 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap)
          ⋆ bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆ F)) m1 := by
      rw [List.map_append] at hm1; fperm hm1
    fsimp [wpU]; refine jnz_t (bv64_ult_t (by change 0 < fslen.toNat; exact hfsPos')) (jnz_p rfl ?_)
    refine lkU64PopLoad hpopLen (by simp [List.length_map] at hfsTot ⊢; omega) hm1' fun hm1p => ?_
    let fsTail1 := Int.toBytes 8 it.toInt ++ fsTail
    have hfsTail1Len : 8 * fsInit.length + fsTail1.length = fsRawCap := by
      simp only [fsTail1, List.length_append, Int.toBytes_length]
      simp only [List.length_append, List.length_singleton] at hfsTot; omega
    have hm1p' : (W.Inv s1 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap)
          fsPtr fsRawCap) ⋆
        bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m1 := by fperm hm1p
    have hitReal : W.RealL s1 lvl it := hfsReal (lvl, it) (by simp)
    refine wp_fwd_join fun Jnext hJnext => wp_fwd_join fun JpushArg hJpushArg => ?_
    have hPushArgOk : (∀ a b, lvl ≠ .max a b) → JpushArg () m1 := fun hnm => by
      refine hJpushArg () m1 ?_; dsimp only [Blocks.get]
      have hlvlOff : lvl.getOffset < lkLevelSize lu0 := by
        have hmem : lvl ∈ topArgs.map Prod.fst ++ lkFstkFlat (fsInit ++ [(lvl, it)]) := by
          rw [lkFstkFlat_snoc, lkFlattenMax_of_not_max hnm]; simp
        rw [hflatInv, List.mem_append] at hmem
        rcases hmem with h1 | h2
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1; exact (hargs0 e he).2
        · exact Nat.lt_of_lt_of_le (lkLevelNormalizeLex_flat_offset_lt h2) hresSz
      refine wp_fwd_join fun Ja hJa => ?_
      have hPushA : ∀ acap' aPtr' aRawCap' aTail' m2, Alloc3Fresh ext fPtr aPtr' pPtr →
          allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap fsPtr = none →
          atop.toNat + 1 ≤ acap'.toNat → 0 < acap'.toNat → acap'.toNat ≤ 0x01000000 →
          8 * acap'.toNat ≤ aRawCap' → aRawCap' < 2 ^ 64 →
          8 * (aBelow.length + topArgs.length) + aTail'.length = aRawCap' → 8 ≤ aTail'.length →
          (W.Inv s1 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap)
              fsPtr fsRawCap) ⋆ bytes aPtr' (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail') ⋆
            bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m2 →
          Ja (acap', aPtr', 0#32, ()) m2 :=
        fun acap' aPtr' aRawCap' aTail' m2 hfr' hfsN' hat1 haPos' haCap' haRG' haRL' haT' h8 hm2 =>
        hJa _ m2 <| by
          dsimp only [Blocks.get]; fsimp [wpU]
          refine lkU64Push1 (ws := aBelow ++ topArgs.map Prod.snd) (top := atop) (w := it)
            (by simp [hatop]) h8 (by simp; omega) (sep_2of4 hm2) fun m3 hm3 => ?_
          have hatp1 := bv64_add1 (a := atop) (by omega)
          have hm3' : (W.Inv s1 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap)
                fsPtr fsRawCap) ⋆ bytes aPtr' (bytes64 (aBelow ++
                (topArgs ++ [(lvl, it)]).map Prod.snd) ++ aTail'.drop 8) ⋆
              bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m3 := by
            simp only [List.map_append, List.map_singleton, List.append_assoc] at hm3 ⊢; fperm hm3
          exact hJnext _ m3 <| ih (acap', aPtr', atop + (1 : BitVec 64), fcap, fsPtr,
              fslen - (1 : BitVec 64), s1, aRawCap', fsRawCap, topArgs ++ [(lvl, it)],
              aTail'.drop 8, fsInit, fsTail1) m3
            (by dsimp only; rw [hfsEq, lkFstkSizeSum_append]; simp only [lkFstkSizeSum]
                have := lkLevelSize_pos lvl; omega)
            ⟨hst1, hfr', hfsNe, hfsN', by simp; omega, by omega, haPos', haCap', haRG', haRL',
              by simp [List.length_drop]; omega, by simp at hfslen; omega, by omega, hfsPos, hfsCap,
              hfsRawGe, hfsRawLt, hfsTail1Len, fun e he => by
                rcases List.mem_append.mp he with h1 | h2
                · exact hargs e h1
                · simp at h2; subst h2; exact ⟨hitReal, hlvlOff⟩,
              fun e he => hfsReal e (List.mem_append_left _ he),
              by rw [lkFstkFlat_snoc, lkFlattenMax_of_not_max hnm] at hflatInv
                 simpa [List.append_assoc] using hflatInv⟩ (by rw [sep_emp]; exact hm3')
      by_cases heqA : atop = acap
      · have hnac := bv64_shl1 haCap
        have hOomA : ∀ m2, (W.Inv s1 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap
                pPtr pCap) fsPtr fsRawCap) ⋆
              bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
              bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m2 →
            wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var it,
              ()) fun _ => Expr.jump Jafter (Arg.var acap, Arg.var aPtr, Arg.var atop, Arg.imm 1,
              Arg.var fcap, Arg.var fsPtr, Arg.var (fslen - (1 : BitVec 64)), ())) m2 :=
          fun m2 hm2 => wpCall hDec <| W.dec_ok (W.valid_of_realL hitReal) (sep_h4 hm2)
            fun _ s2 m3 hst2 hm3 =>
            hAfter acap aPtr atop 1#32 fcap fsPtr (fslen - (1 : BitVec 64)) s2 aRawCap fsRawCap
              (aBelow ++ topArgs.map Prod.snd) aTail (fsInit.map Prod.snd) fsTail1 topArgs m3
              (W.step_trans hst1 hst2) (W.step_trans hst0 (W.step_trans hst1 hst2))
              hfresh hfsNe hfsNone (by simp [hatop]) haLe haPos haCap haRawGe haRawLt
              (by simp; exact haTot) (by simp at hfslen ⊢; omega) (by omega) hfsPos hfsCap
              hfsRawGe hfsRawLt (by simp; exact hfsTail1Len) rfl
              (fun e he => W.realL_mono hst2 (hargs e he).1)
              (fun w hw => by
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
                exact W.valid_mono hst2 (W.valid_of_realL (hfsReal e (List.mem_append_left _ he))))
              (fun h => absurd h (by decide)) (sep_uh4 hm3)
        fsimp [wpU]; refine jnz_p heqA <| wp_fwd_join fun Jao hJao => ?_; fsimp [wpU]
        refine jnz_f (bv64_ule_f (a := acap <<< (1 : Nat)) (b := acap) (by omega)) ?_
        by_cases hbig : 0x01000000 < 2 * acap.toNat
        · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hJao () m1 (hOomA m1 hm1p'))
        · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) <|
            lkGrowRealloc_wp (stride := 8) (ws := aBelow ++ topArgs.map Prod.snd)
              (nc := acap <<< (1 : Nat)) (sz := BitVec.ofNat 64 (8 * (acap <<< (1 : Nat)).toNat))
              (rawCap := aRawCap) (onOk := fun nc np => Expr.jump Ja (Arg.var nc, Arg.var np,
                Arg.var 0#32, ())) hRealloc (allocMap4_lookup_a hfresh hfsNone) (by simp; omega)
              (by simp [haTot]) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
              (by fperm hm1p' : (W.Inv s1 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap
                  pPtr pCap) fsPtr fsRawCap) ⋆
                bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
                (bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F)) m1)
              (fun m2 hm2 => hOomA m2 (by fperm hm2))
              fun np newCap tail' m2 hnp0 hnone' hle' hlt' htot' hm2 => by
                obtain ⟨hfr', hfsN', heq4⟩ := allocMap4_realloc_a (newCap := newCap) hfresh hfsNone
                  hnp0 hnone'
                rw [heq4] at hm2; rw [wp_jump]; dsimp only [vals, Arg.val]
                exact hPushA _ np newCap tail' m2 hfr' hfsN' (by omega) (by omega) (by omega) hle'
                  hlt' (by simp at htot'; exact htot') (by simp at htot'; omega) (by fperm hm2)
      · have hltA : atop.toNat < acap.toNat :=
          Nat.lt_of_le_of_ne haLe (fun h => heqA (BitVec.eq_of_toNat_eq h))
        fsimp [wpU]; exact jnz_np heqA (hPushA acap aPtr aRawCap aTail m1 hfresh hfsNone (by omega)
          haPos haCap haRawGe haRawLt haTot (by omega) hm1p')
    cases hlv : lvl with
    | zero =>
      subst hlv; fsimp [wpU]
      exact jnz_np ((isTaggedScalar_iff_and1_ne it).mp ((ops.level_zero_iff hitReal).2.mpr rfl))
        (hPushArgOk fun _ _ h => by cases h)
    | succ _ | imax _ _ | param _ | mvar _ =>
      subst hlv; have hns : isTaggedScalar it = false := Bool.eq_false_iff.mpr fun h => by
        have := (ops.level_zero_iff hitReal).2.mp h; cases this
      fsimp [wpU]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq it).mp hns) <|
        wpCall hTag <| ops.level_tag_ok hitReal (sep_h4 hm1p') ?_
      fsimp [wpU]; dsimp only [lkLevelTag]
      exact jnz_np (by decide) (hPushArgOk fun _ _ h => by cases h)
    | max c0l c1l =>
      subst hlv; have hns : isTaggedScalar it = false := Bool.eq_false_iff.mpr fun h => by
        have := (ops.level_zero_iff hitReal).2.mp h; cases this
      fsimp [wpU]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq it).mp hns) <|
        wpCall hTag <| ops.level_tag_ok hitReal (sep_h4 hm1p') ?_
      fsimp [wpU]; refine jnz_p rfl <| wpCall hGet <| ops.level_max_lhs_ok hitReal
        (sep_h4 hm1p') fun c0 hc0 => wpCall hGet <| ops.level_max_rhs_ok hitReal
        (sep_h4 hm1p') fun c1 hc1 => wpCall hInc <| W.inc_ok (W.valid_of_realL hc0) (sep_h4 hm1p')
        fun s2 m2 hst2 hm2 => wpCall hInc <| W.inc_ok (W.valid_mono hst2 (W.valid_of_realL hc1)) hm2
        fun s3 m3 hst3 hm3 => wpCall hDec <| W.dec_ok
          (W.valid_mono (W.step_trans hst2 hst3) (W.valid_of_realL hitReal)) hm3
          fun _ s4 m4 hst4 hm4 => ?_
      have hst14 := W.step_trans hst2 (W.step_trans hst3 hst4)
      have hstS4 := W.step_trans hst1 hst14
      have hfsInitLen : fsInit.length = (fslen - (1 : BitVec 64)).toNat := by simp at hfslen; omega
      have hm4' : (W.Inv s4 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap)
            fsPtr fsRawCap) ⋆ bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
          bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m4 := sep_uh4 hm4
      refine wp_fwd_join fun Jfs hJfs => ?_
      have hPushFs : ∀ fcap' fsPtr' fsRawCap' fsTail' m5, fsPtr' ≠ 0#64 →
          allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap fsPtr' = none →
          (fslen - (1 : BitVec 64)).toNat + 2 ≤ fcap'.toNat → 0 < fcap'.toNat →
          fcap'.toNat ≤ 0x01000000 → 8 * fcap'.toNat ≤ fsRawCap' → fsRawCap' < 2 ^ 64 →
          8 * fsInit.length + fsTail'.length = fsRawCap' → 16 ≤ fsTail'.length →
          (W.Inv s4 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap)
              fsPtr' fsRawCap') ⋆ bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
            bytes fsPtr' (bytes64 (fsInit.map Prod.snd) ++ fsTail') ⋆ F) m5 →
          Jfs (0#32, fcap', fsPtr', ()) m5 :=
        fun fcap' fsPtr' fsRawCap' fsTail' m5 hfs0' hfsN' hle2 hfsP' hfsC' hfsRG' hfsRL'
          hfsT' h16 hm5 => hJfs _ m5 <| by
        dsimp only [Blocks.get]; fsimp [wpU]
        refine lkU64Push1 (ws := fsInit.map Prod.snd) (top := fslen - (1 : BitVec 64)) (w := c1)
          (Q := fun m6 =>
            storeOk m6 i64 (fsPtr' + ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) * 8#64) ∧
            Jnext (acap, aPtr, atop, 0#32, fcap', fsPtr',
              ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), ())
              (storeMem m6 i64 (fsPtr' + ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) * 8#64) c0))
          (by simp [hfsInitLen]) (by omega) (by simp; omega) (sep_3of4 hm5) fun m6 hm6 => ?_
        have hf1 := bv64_add1 (a := fslen - (1 : BitVec 64)) (by omega)
        have hf2 := bv64_add1 (a := (fslen - (1 : BitVec 64)) + (1 : BitVec 64)) (by omega)
        refine lkU64Push1 (ws := fsInit.map Prod.snd ++ [c1])
          (top := (fslen - (1 : BitVec 64)) + (1 : BitVec 64)) (w := c0)
          (by rw [List.length_append, List.length_singleton, List.length_map, hfsInitLen, hf1])
          (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega) hm6
          fun m7 hm7 => ?_
        have hm7' : (W.Inv s4 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap)
              fsPtr' fsRawCap') ⋆ bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
            bytes fsPtr' (bytes64 ((fsInit ++ [(c1l, c1), (c0l, c0)]).map Prod.snd) ++
              fsTail'.drop 16) ⋆ F) m7 := by
          rw [List.drop_drop] at hm7; simp only [List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.cons_append, List.nil_append] at hm7 ⊢; fperm hm7
        exact hJnext _ m7 <| ih (acap, aPtr, atop, fcap', fsPtr',
            ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), s4, aRawCap,
            fsRawCap', topArgs, aTail, fsInit ++ [(c1l, c1), (c0l, c0)], fsTail'.drop 16) m7
          (by dsimp only; rw [hfsEq]; simp only [lkFstkSizeSum_append, lkFstkSizeSum, lkLevelSize]
              omega)
          ⟨hstS4, hfresh, hfs0', hfsN', hatop, haLe, haPos, haCap, haRawGe, haRawLt, haTot,
            by rw [List.length_append, List.length_cons, List.length_singleton, hfsInitLen,
              hf2, hf1], by omega, hfsP', hfsC', hfsRG', hfsRL', by simp [List.length_drop]; omega,
            fun e he => ⟨W.realL_mono hst14 (hargs e he).1, (hargs e he).2⟩,
            fun e he => by
              rcases List.mem_append.mp he with h1 | h2
              · exact W.realL_mono hst14 (hfsReal e (List.mem_append_left _ h1))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact W.realL_mono hst14 hc1
                · exact W.realL_mono hst14 hc0,
            by rw [← hflatInv, show fsInit ++ [(c1l, c1), (c0l, c0)] =
                (fsInit ++ [(c1l, c1)]) ++ [(c0l, c0)] by simp,
                lkFstkFlat_snoc, lkFstkFlat_snoc, lkFstkFlat_snoc, lkFlattenMax,
                List.append_assoc]⟩ (by rw [sep_emp]; exact hm7')
      have hadd2 := bv64_add2 (a := fslen - (1 : BitVec 64)) (by omega)
      by_cases hneed : fcap.toNat < (fslen - (1 : BitVec 64)).toNat + 2
      · have hnfc := bv64_shl1_add2 hfsCap
        have hOomF : ∀ m5, (W.Inv s4 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap
                pPtr pCap) fsPtr fsRawCap) ⋆
              bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
              bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m5 →
            wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                (Arg.var rt, Arg.var c0, ()) fun _ =>
              Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var c1, ())
                fun _ => Expr.jump Jafter (Arg.var acap, Arg.var aPtr, Arg.var atop, Arg.imm 1,
                Arg.var fcap, Arg.var fsPtr, Arg.var (fslen - (1 : BitVec 64)), ())) m5 :=
          fun m5 hm5 => wpCall hDec <| W.dec_ok (W.valid_mono hst14 (W.valid_of_realL hc0))
            (sep_h4 hm5) fun _ s5 m6 hst5 hm6 => wpCall hDec <| W.dec_ok
              (W.valid_mono (W.step_trans hst14 hst5) (W.valid_of_realL hc1)) hm6
              fun _ s6 m7 hst6 hm7 =>
            let hst16 := W.step_trans hst14 (W.step_trans hst5 hst6)
            let hstS6 := W.step_trans hst1 hst16
            hAfter acap aPtr atop 1#32 fcap fsPtr (fslen - (1 : BitVec 64)) s6 aRawCap fsRawCap
              (aBelow ++ topArgs.map Prod.snd) aTail (fsInit.map Prod.snd) fsTail1 topArgs m7
              hstS6 (W.step_trans hst0 hstS6) hfresh hfsNe hfsNone (by simp [hatop]) haLe haPos
              haCap haRawGe haRawLt (by simp; exact haTot) (by simp [hfsInitLen]) (by omega)
              hfsPos hfsCap hfsRawGe hfsRawLt (by simp; exact hfsTail1Len) rfl
              (fun e he => W.realL_mono hst16 (hargs e he).1)
              (fun w hw => by
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
                exact W.valid_mono hst16 (W.valid_of_realL (hfsReal e (List.mem_append_left _ he))))
              (fun h => absurd h (by decide)) (sep_uh4 hm7)
        fsimp [wpU]; refine jnz_t (bv64_ult_t (by omega)) <| wp_fwd_join fun Jfo hJfo => ?_
        fsimp [wpU]
        refine jnz_f (bv64_ule_f (a := (fcap <<< (1 : Nat)) + (2 : BitVec 64)) (b := fcap)
          (by omega)) ?_
        by_cases hbig : 0x01000000 < 2 * fcap.toNat + 2
        · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hJfo () m4 (hOomF m4 hm4'))
        · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) <|
            lkGrowRealloc_wp (stride := 8) (ws := fsInit.map Prod.snd)
              (nc := (fcap <<< (1 : Nat)) + (2 : BitVec 64))
              (sz := BitVec.ofNat 64 (8 * ((fcap <<< (1 : Nat)) + (2 : BitVec 64)).toNat))
              (rawCap := fsRawCap) (onOk := fun nc np => Expr.jump Jfs (Arg.var 0#32, Arg.var nc,
                Arg.var np, ())) hRealloc (by simp [AllocMap.insert]) (by simp; omega)
              (by simp [hfsTail1Len]) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
              (by fperm hm4' : (W.Inv s4 (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap
                  pPtr pCap) fsPtr fsRawCap) ⋆
                bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆
                (bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆ F)) m4)
              (fun m5 hm5 => hOomF m5 (by fperm hm5))
              fun np newCap tail' m5 hnp0 hnone' hle' hlt' htot' hm5 => by
                rw [allocMap_erase_insert6 hfsNone] at hnone' hm5
                rw [wp_jump]; dsimp only [vals, Arg.val]
                exact hPushFs _ np newCap tail' m5 hnp0 hnone' (by omega) (by omega) (by omega) hle'
                  hlt' (by simp at htot'; exact htot') (by simp at htot'; omega) (by fperm hm5)
      · fsimp [wpU]; exact jnz_f (bv64_ult_f (by omega)) (hPushFs fcap fsPtr fsRawCap fsTail1 m4
          hfsNe hfsNone (by omega) hfsPos hfsCap hfsRawGe hfsRawLt hfsTail1Len (by omega) hm4')
end SubLoopHelpers
/-! ## 3. Modular Descent, Ascent, & Main `lk_level_normalize_wp` -/
private abbrev T13 := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32, i64, i32]
private abbrev J8 := Cont [i64, i64, i64, i64, i64, i64, i64, i32]
private abbrev J10 := Cont [i64, i64, i64, i64, i64, i64, i64, i32, i64, i32]
private abbrev J11 := Cont [i64, i64, i64, i64, i64, i64, i64, i64, i32, i64, i32]
private abbrev nKLet64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (v, ()) | _ => .ret (.imm 0, ())
private abbrev nKLetB (v : Bool) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bool]) _ k => k (v, ()) | _ => .ret (.imm 0, ())
private abbrev nKLoad64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v | _ => .ret (.imm 0, ())
private abbrev nKCall32 (v : BitVec 32) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := [Ty.bits 32]) _ _ k => k (v, ()) | _ => .ret (.imm 0, ())
private abbrev nKCall64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := [Ty.bits 64]) _ _ k => k (v, ()) | _ => .ret (.imm 0, ())
private abbrev nKJnzT : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
private abbrev nKJnzF : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ f => f | _ => .ret (.imm 0, ())
private abbrev nKGrpIn13 (J : J13) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 32]]) _ e =>
    e (J, ()) | _ => .ret (.imm 0, ())
private abbrev nKGrpB013 (J : J13) (x : Tup Val T13) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 32]]) b _ =>
    Blocks.get (b (J, ())) .here x | _ => .ret (.imm 0, ())
private abbrev nKGrpIn10 (J : J10) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 32]]) _ e => e (J, ()) | _ => .ret (.imm 0, ())
private abbrev nKGrpIn8 (J : J8) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 32]]) _ e => e (J, ()) | _ => .ret (.imm 0, ())
private abbrev nKGrpIn11 (J : J11) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 32]]) _ e =>
    e (J, ()) | _ => .ret (.imm 0, ())
private abbrev nKGrpB02 (x : Tup Val [i32, i32]) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 32, Ty.bits 32]]) b _ => Blocks.get (b (fun _ _ => True, ())) .here x
  | _ => .ret (.imm 0, ())
private abbrev nKGrpB00 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) b _ => Blocks.get (b (fun _ _ => True, ())) .here ()
  | _ => .ret (.imm 0, ())
private abbrev normBranchBase (rt pool : BitVec 64) (Jexit Jloop Jcont : J13)
    (p12 : Tup Val T13) : Expr Val Cont [i64] :=
  lk_level_normalize_body Val Cont (rt, pool, 0#64, ())
  |> nKCall32 0#32 |> nKLetB false |> nKJnzF
  |> nKLet64 512#64 |> nKCall64 0#64 |> nKLetB false |> nKJnzF
  |> nKLet64 128#64 |> nKCall64 0#64 |> nKLetB false |> nKJnzF
  |> nKLet64 128#64 |> nKCall64 0#64 |> nKLetB false |> nKJnzF
  |> nKGrpIn13 Jexit |> nKGrpB013 Jloop p12
  |> nKLetB true |> nKJnzT |> nKGrpIn13 Jcont |> nKLetB true
private abbrev normDescentExpr (rt pool : BitVec 64) (Jloop Jcont : J13) (p12 : Tup Val T13) :
    Expr Val Cont [i64] := nKJnzT (normBranchBase rt pool (fun _ _ => True) Jloop Jcont p12)
private abbrev normDescentMaxExpr (rt pool : BitVec 64) (Jloop : J13) (J5 : J8)
    (p12 : Tup Val T13) (kBv bp : BitVec 64) (isNzBv : BitVec 32) : Expr Val Cont [i64] :=
  normDescentExpr rt pool Jloop (fun _ _ => True) p12
  |> nKGrpIn10 (fun _ _ => True) |> nKCall32 0#32 |> nKLetB false |> nKJnzF
  |> nKCall64 kBv |> nKCall64 bp |> nKCall32 0#32
  |> nKGrpB02 (0#32, isNzBv, ()) |> nKGrpIn8 J5 |> nKGrpB00
private abbrev normAscentExpr (rt pool : BitVec 64) (Jexit Jloop Jcont : J13) (p12 : Tup Val T13) :
    Expr Val Cont [i64] := nKJnzF (normBranchBase rt pool Jexit Jloop Jcont p12)
private abbrev normAscentMaxExpr (rt pool : BitVec 64) (Jloop : J13) (J5 : J11)
    (p12 : Tup Val T13) (k abase pbase : BitVec 64) : Expr Val Cont [i64] :=
  normAscentExpr rt pool (fun _ _ => True) Jloop (fun _ _ => True) p12 |> nKLetB false |> nKJnzF
  |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLoad64 0#64
  |> nKGrpIn11 (fun _ _ => True) |> nKLetB false |> nKJnzF
  |> nKGrpIn11 (fun _ _ => True) |> nKLetB false |> nKJnzF
  |> nKGrpIn11 J5 |> nKLetB false |> nKJnzF
  |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLoad64 k
  |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLoad64 abase
  |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLoad64 pbase
local macro "wp_op" : tactic =>
  `(tactic| (first | rw [wp_let_add_eq] | rw [wp_let_sub_eq] | rw [wp_let_mul_eq] |
    rw [wp_let_shl_eq]) <;> dsimp only [Arg.val, lift2, i64, i32] <;>
    try simp only [BitVec.toNat_ofNat, Nat.reduceMod])
local macro "wp_jnz" : tactic =>
  `(tactic| rw [wp_let_cmp_eq, wp_jnz] <;>
    dsimp only [Arg.val, liftCmp, i64, i32] <;>
    try simp only [cast_eq, evalBits_eq_beq, evalBits_ne_bne, evalBits_ugt_eq, evalBits_ult_eq,
      evalBits_ule_eq, beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, bne_eq_false_iff_eq])
local macro "wp_st" : tactic => `(tactic| rw [wp_store] <;> dsimp only [Arg.val])
local macro "wp_ld" : tactic => `(tactic| wp_op <;> wp_op <;> rw [wp_load] <;> dsimp only [Arg.val])
local macro "wp_ld3" : tactic =>
  `(tactic| wp_op <;> wp_op <;> wp_op <;> rw [wp_load] <;> dsimp only [Arg.val])
section NormMainHelpers
variable {Γ : Env} {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
  (ops : LkLevelWorldOps W) {s0 : σ} {ext : AllocMap} {lu0 : LkLevel} {st : LkNormSt σ}
  {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jloop Jcont : J13}
include ops
private theorem lkNormDescentMax_wp {bp : BitVec 64} {isNz : Bool} {l1 l2 : LkLevel}
    {m1 : Mem 64} {J5 : J8} (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hsize : lkLevelSize lu0 < 2 ^ 60) (hRaw : st.RawInv W s0 ext) (hSem : st.SemInv W lu0)
    (hoom : st.oom = 0#32) (hhr : st.hasRes = 0#32)
    (hbp : W.RealL st.s st.curLvl.getLevelOffset bp)
    (hkind : (st.curLvl.getLevelOffset = .max l1 l2 ∧ isNz = false) ∨
      (st.curLvl.getLevelOffset = .imax l1 l2 ∧ isNz = true ∧ l2.isNeverZero = true))
    (hm1 : st.Mem W ext F m1)
    (hJ5 : ∀ (fcap' fPtr' ftop' pcap' pPtr' ptop' cur' : BitVec 64) (oom' : BitVec 32) m',
      Jcont (fcap', fPtr', ftop', st.acap, st.aPtr, st.atop, pcap', pPtr', ptop', cur',
        st.hasRes, st.res, oom', ()) m' →
      J5 (fcap', fPtr', ftop', pcap', pPtr', ptop', cur', oom', ()) m')
    (hStep : ∀ (st' : LkNormSt σ) m', st'.work < st.work → st'.Inv W s0 ext lu0 →
      st'.Mem W ext F m' → Jloop st'.args m' ∧ Jcont st'.args m') :
    wp Γ Q X (normDescentMaxExpr rt pool Jloop J5 st.args
      (BitVec.ofNat 64 st.curLvl.getOffset) bp (if isNz then 1#32 else 0#32)) m1 := by
  conv => arg 4; whnf
  dsimp only [LkNormSt.args]; dsimp only [LkNormSt.Mem] at hm1; have hRawOrig := hRaw
  rcases hRaw with ⟨hst0, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
    halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
    hpRawGe, hpRawLt, hpTot⟩
  rcases hSem with ⟨hfW, haW, hpW, hfrWf, _, hcur0, _⟩; obtain ⟨_, hchain⟩ := hcur0 hhr
  have hcurSz : lkLevelSize st.curLvl ≤ lkLevelSize lu0 := LkNormChainRev.size_le hchain
  have hcurOffLt := Nat.lt_of_lt_of_le (lkLevel_getOffset_lt_size st.curLvl) hcurSz
  let kBv := BitVec.ofNat 64 st.curLvl.getOffset
  have hkNat : kBv.toNat = st.curLvl.getOffset := by
    dsimp only [kBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbaseSize := lkLevel_size_eq_offset_add_base st.curLvl
  have hbaseWork := lkNormWork_eq_offset_add_base st.curLvl
  have hOom0 : ∀ (st' : LkNormSt σ) m', st'.oom = 1#32 → st'.RawInv W s0 ext →
      LkNormWordsValid W st'.s st'.aWords st'.fWords → st'.Mem W ext F m' →
      Jloop st'.args m' ∧ Jcont st'.args m' := fun st' m' ho hr hv hm' =>
    hStep st' m' (by simp [LkNormSt.work, lkNormStateWork, hoom, ho]; omega)
      ⟨hr, fun h => absurd (ho.symm.trans h) (by decide), fun _ => hv⟩ hm'
  have hValOrig : LkNormWordsValid W st.s st.aWords st.fWords := by
    rw [haW, hfW]; exact lkNormWordsValid_of_wf (W.step_refl _) hfrWf
  have hbp12 : (∀ {ext' : AllocMap} {F' m' Q' X'}, (W.Inv st.s ext' ⋆ F') m' →
      (∀ up, W.RealL st.s l1 up → Q' (up, ()) m') → lkCtorGetSpec (bp, 0#32, ()) m' Q' X') ∧
    (∀ {ext' : AllocMap} {F' m' Q' X'}, (W.Inv st.s ext' ⋆ F') m' →
      (∀ vp, W.RealL st.s l2 vp → Q' (vp, ()) m') → lkCtorGetSpec (bp, 1#32, ()) m' Q' X') ∧
    lkLevelSize st.curLvl = st.curLvl.getOffset + (lkLevelSize l1 + lkLevelSize l2 + 1) ∧
    lkNormWork st.curLvl = 2 * st.curLvl.getOffset + (6 + lkNormWork l1 + lkNormWork l2) := by
    rcases hkind with ⟨hb, _⟩ | ⟨hb, _, _⟩
    · rw [hb] at hbp hbaseSize hbaseWork; simp only [lkLevelSize, lkNormWork] at hbaseSize hbaseWork
      exact ⟨ops.level_max_lhs_ok hbp, ops.level_max_rhs_ok hbp, hbaseSize, hbaseWork⟩
    · rw [hb] at hbp hbaseSize hbaseWork; simp only [lkLevelSize, lkNormWork] at hbaseSize hbaseWork
      exact ⟨ops.level_imax_lhs_ok hbp, ops.level_imax_rhs_ok hbp, hbaseSize, hbaseWork⟩
  refine wp_fwd_join fun J7 hJ7 => lkGrowFramesPlus2_wp
    (onOk := fun nc np => Expr.jump J7 (Arg.var nc, Arg.var np, Arg.var 0#32, ()))
    hRealloc hfresh hflen hfPos hfCap hftopLe hfRawGe hfRawLt hfTot
    (by fperm hm1 : (W.Inv st.s (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap
        st.pPtr st.pRawCap) ⋆ bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
      (bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
        bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m1)
    (fun m' hm' => (hOom0 { st with oom := 1#32 } m' rfl hRawOrig hValOrig
      (by dsimp only [LkNormSt.Mem]; fperm hm')).1)
    fun fcap' fPtr' fRawCap' fTail' m2 hfr1 hft2 hfP1 hfC1 hfRG1 hfRL1 hfT1 h64 hm2 => ?_
  refine hJ7 _ m2 <| wpCall hGet <| hbp12.1 (sep_h3 hm2) fun s0p hs0 =>
    wpCall hGet <| hbp12.2.1 (sep_h3 hm2) fun s1p hs1 => wp_fwd_join fun J8 hJ8 => ?_
  have hOomP : ∀ m', (W.Inv st.s (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap
        st.pPtr st.pRawCap) ⋆ bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆
      (bytes fPtr' (bytes64 st.fWords ++ fTail') ⋆
        bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆ F)) m' →
      Jloop (fcap', fPtr', st.ftop, st.acap, st.aPtr, st.atop, st.pcap, st.pPtr, st.ptop,
        st.cur, st.hasRes, st.res, 1#32, ()) m' := fun m' hm' =>
    (hOom0 { st with
        fcap := fcap', fPtr := fPtr', fRawCap := fRawCap', fTail := fTail', oom := 1#32 } m' rfl
      ⟨hst0, hfr1, hflen, by dsimp only; omega, hfP1, hfC1, hfRG1, hfRL1, hfT1, halen, hatopLe,
        haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt,
        hpTot⟩ hValOrig (by dsimp only [LkNormSt.Mem]; fperm hm')).1
  refine lkGrowU64Plus2_wp
    (onOk := fun nc np => Expr.jump J8 (Arg.var nc, Arg.var np, Arg.var 0#32, ()))
    hRealloc hfr1 hplen hpPos hpCap hptopLe hpRawGe hpRawLt hpTot
    (by fperm hm2) (hOomP m2 (by fperm hm2)) hOomP
    fun pcap' pPtr' pRawCap' pTail' m3 hfr2 hpt2 hpP2 hpC2 hpRG2 hpRL2 hpT2 h16 hm3 => ?_
  refine hJ8 _ m3 ?_; wp_op; wp_op; wp_st
  refine lkU64Push1 (ws := st.pWords) (top := st.ptop) (w := s1p) hplen (by omega)
    (by omega) (sep_2of3 hm3) fun m4 hm4 => ?_
  have hpt1 := bv64_add1 (a := st.ptop) (by omega)
  have hpt2v := bv64_add1 (a := st.ptop + (1 : BitVec 64)) (by omega)
  wp_op; wp_op; wp_op; wp_st
  refine lkU64Push1 (ws := st.pWords ++ [s1p]) (top := st.ptop + (1 : BitVec 64)) (w := s0p)
    (by rw [List.length_append, List.length_singleton, hplen, hpt1])
    (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega) hm4 fun m5 hm5 => ?_
  wp_op; have hm5' : (W.Inv st.s (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap pPtr' pRawCap') ⋆
      bytes fPtr' (bytes64 st.fWords ++ fTail') ⋆ bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
      bytes pPtr' (bytes64 (st.pWords ++ [(l2, s1p), (l1, s0p)].map Prod.snd) ++
        pTail'.drop 16) ⋆ F) m5 := by
    rw [List.drop_drop, show (st.pWords ++ [s1p]) ++ [s0p] =
      st.pWords ++ [(l2, s1p), (l1, s0p)].map Prod.snd by simp [List.append_assoc]] at hm5
    dsimp only [vals, Arg.val] at hm5; fperm hm5
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkNormFrame × List (BitVec 64) × List UInt8 × LkLevel)
    (fun x => (x.1, x.2.1, ()))
    (fun x m6 => let (ft', mk', fs', fw', ftl', mOrig) := x
      fw' = lkNormQuadWords fs' ∧ fw'.length = 4 * ft'.toNat ∧ ft'.toNat + 1 ≤ fcap'.toNat ∧
      8 * fw'.length + ftl'.length = fRawCap' ∧ 32 ≤ ftl'.length ∧
      lkNormAllArgs fs' = lkNormAllArgs st.frames ∧ lkNormAllPend fs' = lkNormAllPend st.frames ∧
      LkNormFramesWf W st.s lu0 fs' 0 0 ∧ mk'.toNat < lkLevelSize lu0 ∧
      lkLevelSize mOrig ≤ lkLevelSize lu0 ∧ lkLevelSize l1 ≤ lkLevelSize mOrig ∧
      lkLevelSize l2 ≤ lkLevelSize mOrig ∧
      lkFinishMaxLex (lkFlattenMax (lkLevelNormalizeLex l1) ++
        lkFlattenMax (lkLevelNormalizeLex l2)) mk'.toNat = lkLevelNormalizeLex mOrig ∧
      LkNormChainRev lu0 fs'.reverse mOrig ∧ lkNormFramesWork fs' ≤ lkNormFramesWork st.frames + 1 ∧
      (W.Inv st.s (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap pPtr' pRawCap') ⋆
        bytes fPtr' (bytes64 fw' ++ ftl') ⋆ bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
        bytes pPtr' (bytes64 (st.pWords ++ [(l2, s1p), (l1, s0p)].map Prod.snd) ++
          pTail'.drop 16) ⋆ F) m6) ?_ ?_
  · rintro _ ⟨ft', mk', fs', fw', ftl', mOrig⟩ m6
      ⟨hfw', hfl', hft1', hfT', h32', hAA', hAP', hWf', hmkLt, hmoSz, hl1Sz, hl2Sz,
        hfinEq, hch', hfwk', hm6⟩
    rw [Blocks.get_here]; wp_op; wp_op; wp_op; wp_st; wp_op; wp_op; wp_op; wp_st
    wp_op; wp_op; wp_op; wp_st; wp_op; wp_op; wp_op; wp_st
    refine lkQuadPush4Step hfl' (by omega) h32' (by omega) (sep_2of5 hm6) fun m7 hm7 => ?_
    wp_op; have hftn := bv64_add1 (a := ft') (by omega)
    have hm7' : (W.Inv st.s (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (st.pWords ++ [(l2, s1p), (l1, s0p)].map Prod.snd) ++ pTail'.drop 16) ⋆
        (bytes fPtr' (bytes64 (fw' ++ [0#64, mk', st.atop, st.ptop]) ++ ftl'.drop 32) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆ F)) m7 := by
      dsimp only [vals, Arg.val] at hm7; fperm hm7
    refine wp_fwd_join fun J10 hJ10 => lkNormPendDrainDesc_wp ops hRealloc hTag hGet hfr2
      hplen (by simp [hplen]; omega) (by simp)
      (by dsimp only [vals, Arg.val]; rw [hpt2v, hpt1]; omega) hpP2 hpC2 hpRG2 hpRL2
      (by simp [List.length_drop]; omega)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hs1, hl2Sz⟩
        · exact ⟨hs0, hl1Sz⟩) hm7'
      (fun pcap2 pPtr2 ptop2 pRawCap2 pWords2 pTail2 m8 hfr3 hpw3 hpt3 hpP3 hpC3 hpRG3 hpRL3
          hpT3 hm8 => hJ10 _ m8 <| jump_apply <| hJ5 _ _ _ _ _ _ _ _ m8 (hOom0
        { st with
          fcap := fcap', fPtr := fPtr', ftop := ft' + (1 : BitVec 64), pcap := pcap2, pPtr := pPtr2,
          ptop := ptop2, oom := 1#32, fRawCap := fRawCap', fTail := ftl'.drop 32,
          fWords := fw' ++ [0#64, mk', st.atop, st.ptop], pRawCap := pRawCap2, pWords := pWords2,
          pTail := pTail2 } m8 rfl
        ⟨hst0, hfr3, by simp [hfl']; omega, by dsimp only; omega, hfP1, hfC1, hfRG1, hfRL1,
          by simp [List.length_drop]; omega, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot,
          hpw3, hpt3, hpP3, hpC3, hpRG3, hpRL3, hpT3⟩
        (lkNormWordsValid_push0 hfl'
          (by rw [haW, ← hAA', hfw']; exact lkNormWordsValid_of_wf (W.step_refl _) hWf'))
        (by dsimp only [LkNormSt.Mem]; fperm hm8)).2)
      fun pcap2 pPtr2 ptop2 item itemLvl pRawCap2 pend2 pTail2 m8 hfr3 hpt3 hpLe3 hpP3 hpC3
        hpRG3 hpRL3 hpT3 hitReal hitSz hpend3 hred3 hwk3 hm8 => ?_
    let fMax2 := LkNormFrame.maxFrame mk' st.atop st.ptop mOrig [] pend2
    exact hJ10 _ m8 <| jump_apply <| hJ5 _ _ _ _ _ _ _ _ m8 (hStep
      { st with
        fcap := fcap', fPtr := fPtr', ftop := ft' + (1 : BitVec 64), pcap := pcap2, pPtr := pPtr2,
        ptop := ptop2, cur := item, oom := 0#32, fRawCap := fRawCap', fTail := ftl'.drop 32,
        fWords := fw' ++ [0#64, mk', st.atop, st.ptop], pRawCap := pRawCap2,
        pWords := st.pWords ++ pend2.map Prod.snd, pTail := pTail2, curLvl := itemLvl,
        frames := fs' ++ [fMax2] } m8
      (by simp only [LkNormSt.work, lkNormStateWork, hoom, hhr, ne_eq, not_true_eq_false,
            ↓reduceIte, lkNormFramesWork_append, lkNormFramesWork, lkNormFrameWork, fMax2]
          simp only [lkNormPendWork] at hwk3; omega)
      ⟨⟨hst0, hfr3, by simp [hfl']; omega, by dsimp only; omega, hfP1, hfC1, hfRG1, hfRL1,
          by simp [List.length_drop]; omega, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot,
          by simp [hplen]; omega, hpLe3, hpP3, hpC3, hpRG3, hpRL3, by simp [hpT3]⟩,
        fun _ => ⟨by simp [lkNormQuadWords_append, lkNormQuadWords, LkNormFrame.words, hfw', fMax2],
          by simp [lkNormAllArgs_append, lkNormAllArgs, LkNormFrame.argSlice, hAA', haW, fMax2],
          by simp [lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice, hAP', hpW, fMax2],
          by rw [lkNormFramesWf_append]
             exact ⟨hWf', ⟨⟨by have h := congrArg List.length haW; simp [halen, ← hAA'] at h; omega,
               by have h := congrArg List.length hpW; simp [hplen, ← hAP'] at h; omega,
               hmkLt, hmoSz, fun _ h => by simp at h, hpend3⟩, trivial⟩⟩,
          Or.inl hhr, fun _ => ⟨hitReal, by
            rw [List.reverse_append]; refine ⟨?_, hitSz, hch'⟩
            dsimp only [lkNormFrameApply, LkNormFrame.orig, fMax2]
            rw [List.map_nil, List.nil_append, lkFinishMaxLex_eq_of_reduce_eq hred3, ← hfinEq]
            simp [lkNormPendFlat]⟩, fun h => absurd (hhr.symm.trans h) (by decide)⟩,
          fun h => absurd rfl h⟩
      (by dsimp only [LkNormSt.Mem]; fperm hm8)).2
  · intro J9 hJ9
    rcases hkind with ⟨hb, rfl⟩ | ⟨hb, rfl, hnzT⟩
    · wp_jnz; exact jnz_ne_f rfl (hJ9 (st.ftop, kBv, st.frames, st.fWords, fTail', st.curLvl) m5
        ⟨hfW, hflen, by omega, hfT1, by omega, rfl, rfl, hfrWf, by omega, hcurSz, by omega,
          by omega, by rw [hkNat, ← lkLevelNormalizeLex_of_base_max hb], hchain, Nat.le_succ _,
          hm5'⟩)
    · wp_jnz; refine jnz_ne_t (by decide) <| wp_fwd_join fun J10 hJ10 => ?_
      have hbaseSz : lkLevelSize (.imax l1 l2) ≤ lkLevelSize st.curLvl := by
        rw [← hb]; exact lkLevel_getLevelOffset_size_le st.curLvl
      have hbaseNorm : lkFinishMaxLex (lkFlattenMax (lkLevelNormalizeLex l1) ++
          lkFlattenMax (lkLevelNormalizeLex l2)) 0 = lkLevelNormalizeLex (.imax l1 l2) := by
        simpa [LkLevel.getOffset, LkLevel.addOffset] using
          (lkLevelNormalizeLex_of_base_imax_nz (u := .imax l1 l2) (l1 := l1) (l2 := l2)
            rfl hnzT).symm
      by_cases hkPos : 0 < st.curLvl.getOffset
      · wp_jnz; refine jnz_t (bv64_ult_t (by change 0 < kBv.toNat; omega)) ?_
        wp_op; wp_op; wp_op; wp_st; wp_op; wp_op; wp_op; wp_st
        wp_op; wp_op; wp_op; wp_st; wp_op; wp_op; wp_op; wp_st
        refine lkQuadPush4Step hflen (by omega) (by omega) (by omega) (sep_2of5 hm5')
          fun m6 hm6 => ?_
        wp_op; have hft1 := bv64_add1 (a := st.ftop) (by omega)
        let fAdd := LkNormFrame.addOff kBv st.curLvl
        exact hJ10 _ m6 <| jump_apply <| hJ9 (st.ftop + (1 : BitVec 64), 0#64, st.frames ++ [fAdd],
            st.fWords ++ [3#64, kBv, 0#64, 0#64], fTail'.drop 32, .imax l1 l2) m6
          ⟨by simp [lkNormQuadWords_append, lkNormQuadWords, LkNormFrame.words, hfW, fAdd],
            by rw [List.length_append, hflen, hft1]; simp; omega, by omega,
            by simp [List.length_drop]; omega, by simp [List.length_drop]; omega,
            by simp [lkNormAllArgs_append, lkNormAllArgs, LkNormFrame.argSlice, fAdd],
            by simp [lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice, fAdd],
            by rw [lkNormFramesWf_append]; exact ⟨hfrWf, ⟨⟨by omega, hcurSz⟩, trivial⟩⟩,
            by have := lkLevelSize_pos lu0; simp; omega, Nat.le_trans hbaseSz hcurSz,
            by simp [lkLevelSize]; omega, by simp [lkLevelSize]; omega, hbaseNorm,
            by rw [List.reverse_append]; refine ⟨?_, hbaseSz, hchain⟩
               dsimp only [lkNormFrameApply, LkNormFrame.orig, fAdd]
               rw [← hbaseNorm, hkNat, ← lkLevelNormalizeLex_of_base_imax_nz hb hnzT],
            by simp [lkNormFramesWork_append, lkNormFramesWork, lkNormFrameWork, fAdd],
            by dsimp only [vals, Arg.val] at hm6; fperm hm6⟩
      · have hcurEq : st.curLvl = .imax l1 l2 := by
          rw [← lkLevel_addOffset_getOffset st.curLvl, show st.curLvl.getOffset = 0 by omega, hb]
          rfl
        wp_jnz; exact jnz_f (bv64_ult_f (by change ¬ 0 < kBv.toNat; omega)) (hJ10 _ m5 <|
          jump_apply <| hJ9 (st.ftop, 0#64, st.frames, st.fWords, fTail', st.curLvl) m5
            ⟨hfW, hflen, by omega, hfT1, by omega, rfl, rfl, hfrWf,
              by have := lkLevelSize_pos lu0; simp; omega, hcurSz, by omega, by omega,
              by rw [hcurEq]; exact hbaseNorm, hchain, Nat.le_succ _, hm5'⟩)
private theorem lkNormDescent_wp {m : Mem 64}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCheap : Γ.Has "lk_level_is_already_norm_cheap" lkLevelIsAlreadyNormCheapSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetSpec)
    (hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec) (hsize : lkLevelSize lu0 < 2 ^ 60)
    (hRaw : st.RawInv W s0 ext) (hSem : st.SemInv W lu0) (hoom : st.oom = 0#32)
    (hhr : st.hasRes = 0#32) (hm : st.Mem W ext F m)
    (hStep : ∀ (st' : LkNormSt σ) m', st'.work < st.work → st'.Inv W s0 ext lu0 →
      st'.Mem W ext F m' → Jloop st'.args m' ∧ Jcont st'.args m') :
    wp Γ Q X (normDescentExpr rt pool Jloop Jcont st.args) m := by
  conv => arg 4; whnf
  dsimp only [LkNormSt.args]; have hRawOrig := hRaw; have hSemOrig := hSem
  rcases hRaw with ⟨hst0, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
    halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
    hpRawGe, hpRawLt, hpTot⟩
  rcases hSem with ⟨hfW, haW, hpW, hfrWf, _, hcur0, _⟩; obtain ⟨hcurReal, hchain⟩ := hcur0 hhr
  have hcurSz : lkLevelSize st.curLvl ≤ lkLevelSize lu0 := LkNormChainRev.size_le hchain
  have hcurOffLt := Nat.lt_of_lt_of_le (lkLevel_getOffset_lt_size st.curLvl) hcurSz
  have hOom0 : ∀ (st' : LkNormSt σ) m', st'.oom = 1#32 → st'.RawInv W s0 ext →
      LkNormWordsValid W st'.s st'.aWords st'.fWords → st'.Mem W ext F m' →
      Jloop st'.args m' ∧ Jcont st'.args m' := fun st' m' ho hr hv hm' =>
    hStep st' m' (by simp [LkNormSt.work, lkNormStateWork, hoom, ho]; omega)
      ⟨hr, fun h => absurd (ho.symm.trans h) (by decide), fun _ => hv⟩ hm'
  have hValOrig : LkNormWordsValid W st.s st.aWords st.fWords := by
    rw [haW, hfW]; exact lkNormWordsValid_of_wf (W.step_refl _) hfrWf
  refine wp_fwd_join fun J3 hJ3 => wpCall hCheap <|
    ops.level_is_already_norm_cheap_ok hcurReal (sep_h5 hm) ?_
  cases hch : lkLevelIsAlreadyNormCheap st.curLvl with
  | true =>
    wp_jnz; refine jnz_ne_t (by decide) <| wpCall hInc <| W.inc_ok (W.valid_of_realL hcurReal)
      (sep_h5 hm) fun s1 m1 hst1 hm1 => hJ3 _ m1 <| jump_apply <| (hStep
        { st with hasRes := 1#32, res := st.cur, s := s1, resOrig := st.curLvl } m1
      (by simp [LkNormSt.work, lkNormStateWork, hoom, hhr]; omega)
      ⟨⟨W.step_trans hst0 hst1, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
          halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
          hpRawGe, hpRawLt, hpTot⟩,
        fun _ => ⟨hfW, haW, hpW, hfrWf.mono hst1, Or.inr rfl, fun h => absurd h (by dsimp; decide),
          fun _ => ⟨by rw [lkLevelNormalizeLex_of_cheap hch]; exact W.realL_mono hst1 hcurReal,
            hchain⟩⟩, fun h => absurd hoom h⟩ (sep_uh5 hm1)).2
  | false =>
    wp_jnz; refine jnz_ne_f rfl <| wpCall hGOff <|
      ops.level_get_offset_ok hcurReal (sep_h5 hm) (by omega) <|
      wpCall hGLOff <| ops.level_get_level_offset_ok hcurReal (sep_h5 hm) fun bp hbp =>
      wpCall hTag <| ops.level_tag_ok hbp (sep_h5 hm) ?_
    let kBv := BitVec.ofNat 64 st.curLvl.getOffset
    have hkNat : kBv.toNat = st.curLvl.getOffset := by
      dsimp only [kBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbaseCases : (∃ l1 l2, st.curLvl.getLevelOffset = .max l1 l2) ∨
        (∃ l1 l2, st.curLvl.getLevelOffset = .imax l1 l2) := by
      cases hb : st.curLvl.getLevelOffset with
      | max a b => exact Or.inl ⟨a, b, rfl⟩
      | imax a b => exact Or.inr ⟨a, b, rfl⟩
      | succ v => exact absurd hb (lkLevel_getLevelOffset_ne_succ st.curLvl v)
      | zero | param _ | mvar _ =>
        have := (lkLevelIsAlreadyNormCheap_iff_base st.curLvl).mpr (by simp [hb])
        rw [hch] at this; cases this
    have hbaseSize := lkLevel_size_eq_offset_add_base st.curLvl
    have hbaseWork := lkNormWork_eq_offset_add_base st.curLvl
    refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × Bool)
      (fun x => (x.1, if x.2 then 1#32 else 0#32, ()))
      (fun x m1 => x.1 = 0#32 ∧ st.Mem W ext F m1 ∧
        ((∃ l1 l2, st.curLvl.getLevelOffset = .max l1 l2 ∧ x.2 = false) ∨
         (∃ l1 l2, st.curLvl.getLevelOffset = .imax l1 l2 ∧ x.2 = l2.isNeverZero))) ?_ ?_
    · rintro _ ⟨oom1, isNz⟩ m1 ⟨hoom1, hm1, hcase⟩
      dsimp only at hoom1 hm1 hcase; subst hoom1; rw [Blocks.get_here]
      refine wp_fwd_join fun J5 hJ5 => wp_fwd_join fun J6 hJ6 => ?_
      have hDoMax : ∀ (l1 l2 : LkLevel),
          (st.curLvl.getLevelOffset = .max l1 l2 ∧ isNz = false) ∨
          (st.curLvl.getLevelOffset = .imax l1 l2 ∧ isNz = true ∧ l2.isNeverZero = true) →
          J6 () m1 := fun l1 l2 hkind => hJ6 () m1 <|
        lkNormDescentMax_wp ops hRealloc hTag hGet hsize hRawOrig hSemOrig hoom hhr hbp hkind hm1
          (fun _ _ _ _ _ _ _ _ m' h => hJ5 _ m' <| jump_apply <| hJ3 _ m' <| jump_apply h) hStep
      rcases hcase with ⟨l1, l2, hb, rfl⟩ | ⟨l1, l2, hb, rfl⟩
      · rw [hb] at hbp ⊢; dsimp only [lkLevelTag]; wp_jnz
        exact jnz_p rfl (hDoMax l1 l2 (Or.inl ⟨hb, rfl⟩))
      · rw [hb] at hbp ⊢; dsimp only [lkLevelTag]
        cases hnz : l2.isNeverZero with
        | true =>
          wp_jnz; refine jnz_np (by decide) ?_; wp_jnz
          exact jnz_ne_t (by decide) (hDoMax l1 l2 (Or.inr ⟨hb, hnz, hnz⟩))
        | false =>
          dsimp only [LkNormSt.Mem] at hm1; wp_jnz; refine jnz_np (by decide) ?_; wp_jnz
          refine jnz_ne_f rfl <| wp_fwd_join fun J7 hJ7 => lkGrowFramesEq_wp
            (onOk := fun nc np => Expr.jump J7 (Arg.var nc, Arg.var np, Arg.var 0#32, ()))
            hRealloc hfresh hflen hfPos hfCap hftopLe hfRawGe hfRawLt hfTot
            (by fperm hm1 : (W.Inv st.s (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap
                st.pPtr st.pRawCap) ⋆ bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
              (bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
                bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m1)
            (fun m' hm' => (hOom0 { st with oom := 1#32 } m' rfl hRawOrig hValOrig
              (by dsimp only [LkNormSt.Mem]; fperm hm')).1)
            fun fcap' fPtr' fRawCap' fTail' m2 hfr1 hft1 hfP1 hfC1 hfRG1 hfRL1 hfT1 h32 hm2 => ?_
          refine hJ7 _ m2 ?_; wp_op; wp_op; wp_op; wp_st
          obtain ⟨ha0, ha1, ha2, ha3⟩ := lkQuadAddr fPtr' st.ftop (by omega)
          obtain ⟨_, _, _, _, hsp⟩ := lkQuadPushPrep h32 (by omega) (sep_2of3 hm2)
          obtain ⟨h0, hm2a⟩ := lkQuadStore0
            (a := fPtr' + (st.ftop <<< (2 : Nat)) * (8 : BitVec 64)) 1#64 hsp
            (by rw [ha0, hflen]; congr 1; congr 1; omega)
          refine ⟨h0, ?_⟩; wp_op; wp_op; wp_op; wp_st
          obtain ⟨h1, hm2b⟩ := lkQuadStore1
            (a := fPtr' + ((st.ftop <<< (2 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) kBv hm2a
            (by rw [ha1, hflen]; congr 1; congr 1; omega)
          refine ⟨h1, ?_⟩; wp_op; wp_op; wp_op
          refine wpCall hGet <| ops.level_imax_rhs_ok hbp
            (by dsimp only [vals, Arg.val, kBv] at hm2b ⊢
                simp only [BitVec.reduceToNat, Nat.reduceMod]; fperm hm2b :
              (W.Inv st.s (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
              (cell64 (fPtr' + BitVec.ofNat 64 (8 * st.fWords.length)) 1#64 ⋆
                cell64 (fPtr' + BitVec.ofNat 64 (8 * st.fWords.length + 8)) kBv ⋆
                cell64 (fPtr' + BitVec.ofNat 64 (8 * st.fWords.length + 16)) _ ⋆
                cell64 (fPtr' + BitVec.ofNat 64 (8 * st.fWords.length + 24)) _ ⋆
                bytes fPtr' (bytes64 st.fWords) ⋆
                bytes (fPtr' + BitVec.ofNat 64 (8 * (st.fWords.length + 4))) (fTail'.drop 32) ⋆
                bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
                bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) _) fun rp hrp => ?_
          wp_st; obtain ⟨h2, hm2c⟩ := lkQuadStore2
            (a := fPtr' + ((st.ftop <<< (2 : Nat)) + (2 : BitVec 64)) * (8 : BitVec 64)) rp hm2b
            (by rw [ha2, hflen]; congr 1; congr 1; omega)
          refine ⟨h2, ?_⟩; wp_op; wp_op; wp_op; wp_st
          obtain ⟨h3, hm2d⟩ := lkQuadStore3
            (a := fPtr' + ((st.ftop <<< (2 : Nat)) + (3 : BitVec 64)) * (8 : BitVec 64)) 0#64 hm2c
            (by rw [ha3, hflen]; congr 1; congr 1; omega)
          have hm3 := lkQuadPushFinish (by omega) (by simp [List.length_drop]; omega) hm2d
          refine ⟨h3, ?_⟩; wp_op; refine wpCall hGet <| ops.level_imax_lhs_ok hbp
            (by dsimp only [vals, Arg.val, kBv] at hm3 ⊢
                simp only [BitVec.reduceToNat, Nat.reduceMod]; fperm hm3 :
              (W.Inv st.s (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
              (bytes fPtr' (bytes64 (st.fWords ++ [1#64, kBv, rp, 0#64]) ++ fTail'.drop 32) ⋆
                bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
                bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) _) fun lp hlp => ?_
          have hftn := bv64_add1 (a := st.ftop) (by omega)
          rw [hb] at hbaseSize hbaseWork; simp only [lkLevelSize, lkNormWork] at hbaseSize hbaseWork
          let fIm := LkNormFrame.imaxLhs kBv st.curLvl l2 rp
          exact hJ5 _ _ <| jump_apply <| hJ3 _ _ <| jump_apply <| (hStep
            { st with
              fcap := fcap', fPtr := fPtr', ftop := st.ftop + (1 : BitVec 64), cur := lp,
              oom := 0#32, fRawCap := fRawCap', fWords := st.fWords ++ [1#64, kBv, rp, 0#64],
              fTail := fTail'.drop 32, curLvl := l1, frames := st.frames ++ [fIm] } _
            (by simp [LkNormSt.work, lkNormStateWork, hoom, hhr, lkNormFramesWork_append,
                  lkNormFramesWork, lkNormFrameWork, fIm]; omega)
            ⟨⟨hst0, hfr1, by rw [List.length_append, hflen, hftn]; simp; omega, by dsimp; omega,
                hfP1, hfC1, hfRG1, hfRL1, by simp [List.length_drop]; omega, halen, hatopLe, haPos,
                haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt,
                hpTot⟩,
              fun _ => ⟨by simp [lkNormQuadWords_append, lkNormQuadWords, LkNormFrame.words, hfW,
                  fIm],
                by simp [lkNormAllArgs_append, lkNormAllArgs, LkNormFrame.argSlice, haW, fIm],
                by simp [lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice, hpW, fIm],
                by rw [lkNormFramesWf_append]
                   exact ⟨hfrWf, ⟨⟨by omega, hcurSz, hrp, by omega⟩, trivial⟩⟩,
                Or.inl hhr, fun _ => ⟨hlp, by
                  rw [List.reverse_append]
                  refine ⟨?_, by dsimp only [LkNormFrame.orig, fIm]; omega, hchain⟩
                  dsimp only [lkNormFrameApply, LkNormFrame.orig, fIm]
                  rw [hkNat, ← lkLevelNormalizeLex_of_base_imax_not_nz hb hnz]⟩,
                fun h => absurd (hhr.symm.trans h) (by decide)⟩, fun h => absurd rfl h⟩
            (by dsimp only [LkNormSt.Mem, vals, Arg.val, kBv] at hm3 ⊢
                simp only [BitVec.reduceToNat, Nat.reduceMod]; fperm hm3)).2
    · intro J4 hJ4
      rcases hbaseCases with ⟨l1, l2, hb⟩ | ⟨l1, l2, hb⟩
      · rw [hb] at hbp ⊢; dsimp only [lkLevelTag]; wp_jnz
        exact jnz_np (by decide) (by
          rw [wp_jump, hoom]; exact hJ4 (0#32, false) m ⟨rfl, hm, Or.inl ⟨l1, l2, hb, rfl⟩⟩)
      · rw [hb] at hbp ⊢; dsimp only [lkLevelTag]; wp_jnz
        refine jnz_p rfl <| wpCall hGet <| ops.level_imax_rhs_ok hbp (sep_h5 hm) fun r2 hr2 =>
          wpCall hNZ <| ops.level_is_never_zero_ok hr2 (sep_h5 hm) fun nz m1 hm1 hnz => ?_
        rcases hnz with rfl | rfl
        · wp_jnz; exact jnz_np (by cases l2.isNeverZero <;> decide) (by
            rw [wp_jump, hoom]
            exact hJ4 (0#32, l2.isNeverZero) m1 ⟨rfl, sep_uh5 hm1, Or.inr ⟨l1, l2, hb, rfl⟩⟩)
        · wp_jnz; exact jnz_p rfl (hOom0 { st with oom := 1#32 } m1 rfl hRawOrig hValOrig
            (sep_uh5 hm1)).1
private theorem lkNormAscentMax_wp {k abase pbase : BitVec 64} (hNlt : LkLevelNormLtOk W)
    {orig : LkLevel} {fsInit : List LkNormFrame} {argSlice pendSlice : List (LkLevel × BitVec 64)}
    {m : Mem 64} {J5 : J11} (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hFinish : Γ.Has "lk_level_finish_max"
      lkLevelFinishMaxSpec) (hsize : lkLevelSize lu0 < 2 ^ 60) (hRaw : st.RawInv W s0 ext)
    (hSem : st.SemInv W lu0) (hoom : st.oom = 0#32) (hhr : st.hasRes = 1#32)
    (hfsEq : st.frames = fsInit ++ [.maxFrame k abase pbase orig argSlice pendSlice])
    (hm : st.Mem W ext F m)
    (hJ5 : ∀ ftop' acap' aPtr' atop' pcap' pPtr' ptop' cur' hasRes' res' oom' m',
      Jcont (st.fcap, st.fPtr, ftop', acap', aPtr', atop', pcap', pPtr', ptop', cur',
        hasRes', res', oom', ()) m' →
      J5 (ftop', acap', aPtr', atop', pcap', pPtr', ptop', cur', hasRes', res', oom', ()) m')
    (hStep : ∀ (st' : LkNormSt σ) m', st'.work < st.work → st'.Inv W s0 ext lu0 →
      st'.Mem W ext F m' → Jloop st'.args m' ∧ Jcont st'.args m') :
    wp Γ Q X (normAscentMaxExpr rt pool Jloop J5 st.args k abase pbase) m := by
  conv => arg 4; whnf
  dsimp only [LkNormSt.args]; rcases hRaw with ⟨hst0, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe,
    hfRawLt, hfTot, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos,
    hpCap, hpRawGe, hpRawLt, hpTot⟩
  rcases hSem with ⟨hfW, haW, hpW, hfrWf, _, _, hres1⟩; obtain ⟨hresReal, hchain⟩ := hres1 hhr
  have hresSz := LkNormChainRev.size_le hchain
  have hOom0 : ∀ (st' : LkNormSt σ) m', st'.oom = 1#32 → st'.RawInv W s0 ext →
      LkNormWordsValid W st'.s st'.aWords st'.fWords → st'.Mem W ext F m' →
      Jloop st'.args m' ∧ Jcont st'.args m' := fun st' m' ho hr hv hm' =>
    hStep st' m' (by simp [LkNormSt.work, lkNormStateWork, hoom, ho]; omega)
      ⟨hr, fun h => absurd (ho.symm.trans h) (by decide), fun _ => hv⟩ hm'
  have hftPos : 0 < st.ftop.toNat := by
    rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hflen
    simp [lkNormQuadWords, lkNormQuadWords_length] at hflen; omega
  have hfm1 := bv64_sub1 hftPos
  have hfsInitLen : (lkNormQuadWords fsInit).length = 4 * (st.ftop - (1 : BitVec 64)).toNat := by
    rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hflen
    simp only [List.length_append, lkNormQuadWords, List.length_cons, List.length_nil] at hflen
    rw [lkNormQuadWords_length] at hflen ⊢; omega
  let fTailPop := bytes64 [0#64, k, abase, pbase] ++ st.fTail
  have hfTailPopLen : 8 * (lkNormQuadWords fsInit).length + fTailPop.length = st.fRawCap := by
    rw [hfW, hfsEq, lkNormQuadWords_append] at hfTot
    simp only [fTailPop, List.length_append, bytes64_length, lkNormQuadWords, LkNormFrame.words,
      List.length_cons, List.length_nil] at hfTot ⊢; omega
  have hfeq : bytes64 st.fWords ++ st.fTail = bytes64 (lkNormQuadWords fsInit) ++ fTailPop := by
    rw [hfW, hfsEq, lkNormQuadWords_append]
    simp [fTailPop, lkNormQuadWords, LkNormFrame.words, bytes64_append, List.append_assoc]
  have hwfSplit := (lkNormFramesWf_append (W := W) (s := st.s) (lu0 := lu0)).mp (hfsEq ▸ hfrWf)
  rw [hfsEq, List.reverse_append] at hchain; obtain ⟨happly, _, hchainInit⟩ := hchain
  obtain ⟨⟨habEq, hpbEq, hkLt, horigSz, hargsOk, hpendOk⟩, _⟩ := hwfSplit.2
  let aBelow := (lkNormAllArgs fsInit).map Prod.snd
  let pBelow := (lkNormAllPend fsInit).map Prod.snd
  have haSplit : st.aWords = aBelow ++ argSlice.map Prod.snd := by
    rw [haW, hfsEq, lkNormAllArgs_append]; simp [aBelow, lkNormAllArgs, LkNormFrame.argSlice]
  have hpSplit : st.pWords = pBelow ++ pendSlice.map Prod.snd := by
    rw [hpW, hfsEq, lkNormAllPend_append]; simp [pBelow, lkNormAllPend, LkNormFrame.pendSlice]
  have haBelowLen : aBelow.length = abase.toNat := by simp [aBelow, habEq]
  have hpBelowLen : pBelow.length = pbase.toNat := by simp [pBelow, hpbEq]
  have hatopEq : aBelow.length + argSlice.length = st.atop.toNat := by
    rw [haSplit] at halen; simpa using halen
  have hptopEq : pBelow.length + pendSlice.length = st.ptop.toNat := by
    rw [hpSplit] at hplen; simpa using hplen
  wp_op; refine wpCall hMalloc <| W.malloc_ok (sep_h5 hm) fun fsPtr0 m1 hresM => ?_
  rcases hresM with ⟨rfl, hm1⟩ | ⟨fsRawCap0, hfs0, hfsSz, hfsLt, _, hfsNone0, hm1⟩
  · wp_jnz; exact jnz_p rfl <| wpCall hDec <| W.dec_ok (W.valid_of_realL hresReal) hm1
      fun _ s1 m2 hst1 hm2 => (hOom0 { st with oom := 1#32, s := s1 } m2 rfl
        ⟨W.step_trans hst0 hst1, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
         halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
         hpRawGe, hpRawLt, hpTot⟩ (by rw [haW, hfW]; exact lkNormWordsValid_of_wf hst1 hfrWf)
        (sep_uh5 hm2)).1
  · dsimp only [vals, Arg.val] at hfsSz hfsNone0 hm1
    have hfsGe64 : 64 ≤ fsRawCap0 := by
      simpa [show ((8 : BitVec 64) <<< (3 : Nat)).toNat = 64 by decide] using hfsSz
    obtain ⟨bsFs, hbsFsLen, hm1r⟩ := region_sep_unpack (by fperm hm1 :
      (region fsPtr0 fsRawCap0 ⋆ (W.Inv st.s (AllocMap.insert (allocMap3 ext st.fPtr st.fRawCap
        st.aPtr st.aRawCap st.pPtr st.pRawCap) fsPtr0 fsRawCap0) ⋆
        bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
        bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
        bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m1)
    wp_jnz; refine jnz_np hfs0 ?_; wp_op; wp_op; wp_st
    refine lkU64Push1 (stk := fsPtr0) (ws := []) (tail := bsFs) (top := 0#64) (w := st.res) rfl
      (by omega) (by simp; omega) (by simpa [bytes64] using hm1r) fun m2 hm2 => ?_
    have hm2' : (W.Inv st.s (AllocMap.insert (allocMap3 ext st.fPtr st.fRawCap st.aPtr
          st.aRawCap st.pPtr st.pRawCap) fsPtr0 fsRawCap0) ⋆
        bytes st.aPtr (bytes64 (aBelow ++ argSlice.map Prod.snd) ++ st.aTail) ⋆
        bytes fsPtr0 (bytes64 [st.res] ++ bsFs.drop 8) ⋆
        (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m2 := by
      rw [haSplit] at hm2; fperm hm2
    refine wp_fwd_join fun J6 hJ6 => ?_; rw [hoom]
    refine lkNormFstkLoop_wp ops hRealloc hInc hDec hTag hGet hst0 hfresh hfs0 hfsNone0 hatopEq
      hatopLe haPos haCap haRawGe haRawLt
      (by rw [haSplit] at haTot; simp [List.length_append, List.length_map] at haTot
          simpa [aBelow] using haTot) hfsGe64 hfsLt (by simp [List.length_drop, hbsFsLen]; omega)
      hresSz hresReal hargsOk hm2'
      fun acap1 aPtr1 atop1 oom1 fcap1 fsPtr1 fslen1 s1 aRawCap1 fsRawCap1 aWords1 aTail1
        fsWords1 fsTail1 topArgs1 m3 hstS1 hst01 hfr1 hfs1 hfsNone1 haWLen1 hatopLe1 haP1 haC1
        haRG1 haRL1 haT1 hfsWLen1 hfsLe1 hfsP1 hfsC1 hfsRG1 hfsRL1 hfsT1 haWEq1 htopReal1 hfsVal1
        hfsOk1 hm3 => ?_
    refine hJ6 _ m3 <| wp_while_record (ts := [i64]) (α := BitVec 64 × σ)
      (fun x => (x.1, ())) (fun x => x.1.toNat) (fun x => x.1.toNat ≤ fslen1.toNat ∧ W.Step s1 x.2)
      (fun x => W.Inv x.2 (AllocMap.insert (allocMap3 ext st.fPtr st.fRawCap aPtr1 aRawCap1
          st.pPtr st.pRawCap) fsPtr1 fsRawCap1) ⋆ bytes aPtr1 (bytes64 aWords1 ++ aTail1) ⋆
        bytes fsPtr1 (bytes64 fsWords1 ++ fsTail1) ⋆
        (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) emp
      (fun _ hL7 => hL7 (fslen1, s1) m3 ⟨Nat.le_refl _, W.step_refl s1⟩
        (by rw [sep_emp]; exact hm3))
      fun _ ⟨fsi, s2⟩ m4 ⟨hfsiLe, hst12⟩ hm4 ih7 => ?_
    rw [sep_emp] at hm4; dsimp only at hfsiLe hst12 hm4; dsimp only [Blocks.get] at ⊢
    by_cases hfsPos : 0 < fsi.toNat
    · have hfm1' := bv64_sub1 hfsPos
      fsimp [wpU]; exact jnz_t (bv64_ult_t (by change 0 < fsi.toNat; exact hfsPos)) (lkU64LoadAt
        (idx := fsi - (1 : BitVec 64)) (ws := fsWords1) (tail := fsTail1) (by omega) (by omega)
        (sep_3of4 hm4) <| wpCall hDec <| W.dec_ok
          (W.valid_mono hst12 (hfsVal1 _ (List.getElem_mem _))) (sep_h4 hm4)
          fun _ s3 m5 hst23 hm5 => ih7 (fsi - (1 : BitVec 64), s3) m5 (by dsimp only; omega)
            ⟨by dsimp only; omega, W.step_trans hst12 hst23⟩ (by rw [sep_emp]; exact sep_uh4 hm5))
    · clear ih7; fsimp [wpU]
      refine jnz_f (bv64_ult_f (by change ¬ 0 < fsi.toNat; exact hfsPos)) <|
        wpCall hFree <| lkBaseFreeBytes6 hfs1 hfsNone1
          (by rw [List.length_append, bytes64_length]; omega)
          (by fperm hm4 : (W.Inv s2 (AllocMap.insert (allocMap3 ext st.fPtr st.fRawCap aPtr1
            aRawCap1 st.pPtr st.pRawCap) fsPtr1 fsRawCap1) ⋆
            bytes fsPtr1 (bytes64 fsWords1 ++ fsTail1) ⋆ (bytes aPtr1 (bytes64 aWords1 ++ aTail1) ⋆
              bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
              bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m4) fun m5 hm5 => ?_
      have hstS2 := W.step_trans hstS1 hst12; have hst02 := W.step_trans hst0 hstS2
      have hValA1 : LkNormWordsValid W s2 aWords1 st.fWords := by
        refine ⟨fun w hw => ?_, by
          rw [hfW]; exact fun i h h2 => W.valid_mono hstS2 (lkNormFramesWf_quadsValid hfrWf i h h2)⟩
        rw [haWEq1, List.mem_append] at hw
        rcases hw with h1 | h2
        · exact W.valid_mono hstS2 (lkNormFramesWf_argsValid hwfSplit.1 w h1)
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
          exact W.valid_mono hst12 (W.valid_of_realL (htopReal1 e he))
      by_cases hoom1 : oom1 = 0#32
      · subst hoom1; obtain ⟨_, hatop1Eq, hflat1Eq, hargs1Ok⟩ := hfsOk1 rfl
        have hm5p : (W.Inv s2 (allocMap3 ext st.fPtr st.fRawCap aPtr1 aRawCap1 st.pPtr st.pRawCap) ⋆
            bytes st.pPtr (bytes64 (pBelow ++ pendSlice.map Prod.snd) ++ st.pTail) ⋆
            (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
              bytes aPtr1 (bytes64 aWords1 ++ aTail1) ⋆ F)) m5 := by rw [hpSplit] at hm5; fperm hm5
        fsimp [wpU]; refine jnz_ne_f rfl <| wp_fwd_join fun J8 hJ8 =>
          lkNormPendDrainAsc_wp ops hRealloc hTag hGet hfr1 hpBelowLen hptopEq hptopLe hpPos hpCap
            hpRawGe hpRawLt (by rw [hpSplit] at hpTot; simp [List.length_append, List.length_map]
                                  at hpTot; simpa [pBelow] using hpTot)
            (fun e he => ⟨W.realL_mono hstS2 (hpendOk e he).1, (hpendOk e he).2⟩) hm5p
            (fun pcap2 pPtr2 ptop2 pRawCap2 pWords2 pTail2 m6 hfr2 hpw2 hpt2 hpP2 hpC2 hpRG2
                hpRL2 hpT2 hm6 => hJ8 _ m6 <| wp_fwd_join fun J9 hJ9 => by
              fsimp [wpU]; exact jnz_p rfl (jnz_np (by decide) (hJ9 _ m6 <| jump_apply <|
                hJ5 _ _ _ _ _ _ _ _ _ _ _ m6 (hOom0
                  { st with
                    acap := acap1, aPtr := aPtr1, atop := atop1, pcap := pcap2, pPtr := pPtr2,
                    ptop := ptop2, res := 0#64, oom := 1#32, aRawCap := aRawCap1, aWords := aWords1,
                    aTail := aTail1, pRawCap := pRawCap2, pWords := pWords2, pTail := pTail2,
                    s := s2 } m6 rfl
                  ⟨hst02, hfr2, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, haWLen1,
                    hatopLe1, haP1, haC1, haRG1, haRL1, haT1, hpw2, hpt2, hpP2, hpC2, hpRG2, hpRL2,
                    hpT2⟩ hValA1 (by dsimp only [LkNormSt.Mem]; fperm hm6)).2)))
            (fun hpendNil m6 hm6 => hJ8 _ m6 <| wp_fwd_join fun J9 hJ9 => by
              have hm6a : (W.Inv s2 (allocMap3 ext st.fPtr st.fRawCap aPtr1 aRawCap1 st.pPtr
                  st.pRawCap) ⋆ bytes aPtr1 (bytes64 (aBelow ++ topArgs1.map Prod.snd) ++ aTail1) ⋆
                  (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
                    bytes st.pPtr (bytes64 (pBelow ++ pendSlice.map Prod.snd) ++ st.pTail) ⋆
                    F)) m6 := by rw [haWEq1] at hm6; fperm hm6
              fsimp [wpU]; refine jnz_p rfl (jnz_p rfl <| lkNormFinishMaxDec_wp ops hNlt hDec
                hFinish hst02 hsize haBelowLen hatop1Eq haRL1
                (by rw [haWEq1] at haT1; simp [List.length_append, List.length_map] at haT1
                    simpa [aBelow] using haT1) hkLt
                (fun e he => ⟨W.realL_mono hst12 (hargs1Ok e he).1, (hargs1Ok e he).2⟩) hm6a
                (fun s3 aTail2 m7 hst23 hst03 haT2 hm7 => (hOom0
                  { st with
                    ftop := st.ftop - (1 : BitVec 64), acap := acap1, aPtr := aPtr1, atop := abase,
                    res := 0#64, oom := 1#32, fWords := lkNormQuadWords fsInit, fTail := fTailPop,
                    aRawCap := aRawCap1, aWords := aBelow, aTail := aTail2, s := s3 } m7 rfl
                  ⟨hst03, hfr1, hfsInitLen, by dsimp only; omega, hfPos, hfCap, hfRawGe, hfRawLt,
                    hfTailPopLen, haBelowLen, by dsimp only; omega, haP1, haC1, haRG1, haRL1, haT2,
                    hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩
                  (lkNormWordsValid_of_wf (W.step_trans hstS2 hst23) hwfSplit.1)
                  (by dsimp only [LkNormSt.Mem]; rw [hfeq, ← hpSplit] at hm7; fperm hm7)).1)
                fun out s3 aTail2 m7 hst23 hst03 hout0 houtReal haT2 hm7 =>
                  hJ9 _ m7 <| jump_apply <| hJ5 _ _ _ _ _ _ _ _ _ _ _ m7 (hStep
                    { st with
                      ftop := st.ftop - (1 : BitVec 64), acap := acap1, aPtr := aPtr1,
                      atop := abase, res := out, oom := 0#32, fWords := lkNormQuadWords fsInit,
                      fTail := fTailPop, aRawCap := aRawCap1, aWords := aBelow, aTail := aTail2,
                      s := s3, resOrig := orig, frames := fsInit } m7
                    (by simp [LkNormSt.work, lkNormStateWork, hoom, hhr, hfsEq,
                          lkNormFramesWork_append, lkNormFramesWork, lkNormFrameWork]; omega)
                    ⟨⟨hst03, hfr1, hfsInitLen, by dsimp only; omega, hfPos, hfCap, hfRawGe, hfRawLt,
                        hfTailPopLen, haBelowLen, by dsimp only; omega, haP1, haC1, haRG1, haRL1,
                        haT2, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩,
                      fun _ => ⟨rfl, rfl, by rw [hpSplit, hpendNil]; simp [pBelow],
                        hwfSplit.1.mono (W.step_trans hstS2 hst23), Or.inr hhr,
                        fun h => absurd (hhr.symm.trans h) (by decide), fun _ => ⟨by
                          dsimp only; rw [hflat1Eq] at houtReal
                          dsimp only [LkNormFrame.orig] at happly
                          have heq : lkFinishMaxLex (argSlice.map Prod.fst ++
                              lkFlattenMax (lkLevelNormalizeLex st.resOrig)) k.toNat =
                              lkLevelNormalizeLex orig := by
                            rw [← happly]; simp [lkNormFrameApply, hpendNil, lkNormPendFlat]
                          rwa [heq] at houtReal, hchainInit⟩⟩, fun h => absurd rfl h⟩
                    (by dsimp only [LkNormSt.Mem]; rw [hfeq, ← hpSplit] at hm7; fperm hm7)).2))
            fun pcap2 pPtr2 ptop2 item itemLvl pRawCap2 pend2 pTail2 m6 hfr2 hpt2 hpLe2 hpP2
              hpC2 hpRG2 hpRL2 hpT2 hitReal hitSz hpend2 hred2 hwk2 hm6 =>
            hJ8 _ m6 <| wp_fwd_join fun J9 hJ9 => by
              fsimp [wpU]; let fUpd := LkNormFrame.maxFrame k abase pbase orig topArgs1 pend2
              exact jnz_np (by decide) (hJ9 _ m6 <| jump_apply <| hJ5 _ _ _ _ _ _ _ _ _ _ _ m6
                (hStep
                { st with
                  acap := acap1, aPtr := aPtr1, atop := atop1, pcap := pcap2, pPtr := pPtr2,
                  ptop := ptop2, cur := item, hasRes := 0#32, res := 0#64, oom := 0#32,
                  aRawCap := aRawCap1, aWords := aWords1, aTail := aTail1, pRawCap := pRawCap2,
                  pWords := pBelow ++ pend2.map Prod.snd, pTail := pTail2, s := s2,
                  curLvl := itemLvl, frames := fsInit ++ [fUpd] } m6
                (by simp only [LkNormSt.work, lkNormStateWork, hoom, hhr, hfsEq, ne_eq,
                      not_true_eq_false, ↓reduceIte, lkNormFramesWork_append, lkNormFramesWork,
                      lkNormFrameWork, fUpd, show (1#32 : BitVec 32) ≠ 0#32 by decide]; omega)
                ⟨⟨hst02, hfr2, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, haWLen1,
                    hatopLe1, haP1, haC1, haRG1, haRL1, haT1, by simp [hpt2], hpLe2, hpP2, hpC2,
                    hpRG2, hpRL2, by simp [hpT2]⟩,
                  fun _ => ⟨by rw [hfW, hfsEq]; simp [lkNormQuadWords_append, lkNormQuadWords,
                      LkNormFrame.words, fUpd],
                    by rw [haWEq1]; simp [aBelow, lkNormAllArgs_append, lkNormAllArgs,
                      LkNormFrame.argSlice, fUpd],
                    by simp [pBelow, lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice,
                      fUpd],
                    by rw [lkNormFramesWf_append]
                       exact ⟨hwfSplit.1.mono hstS2, ⟨⟨habEq, hpbEq, hkLt, horigSz,
                         fun e he => ⟨W.realL_mono hst12 (hargs1Ok e he).1, (hargs1Ok e he).2⟩,
                         hpend2⟩, trivial⟩⟩, Or.inl rfl, fun _ => ⟨hitReal, by
                      rw [List.reverse_append]; refine ⟨?_, hitSz, hchainInit⟩
                      dsimp only [lkNormFrameApply, LkNormFrame.orig, fUpd]
                      rw [hflat1Eq, List.append_assoc,
                        lkFinishMaxLex_eq_of_reduce_eq (lkReduceMax_append_congr rfl hred2)]
                      exact happly⟩, fun h => absurd h (by dsimp; decide)⟩, fun h => absurd rfl h⟩
                (by dsimp only [LkNormSt.Mem]; fperm hm6)).2)
      · fsimp [wpU]; exact jnz_ne_t hoom1 (hStep
          { st with
            acap := acap1, aPtr := aPtr1, atop := atop1, res := 0#64, oom := oom1,
            aRawCap := aRawCap1, aWords := aWords1, aTail := aTail1, s := s2 } m5
          (by simp [LkNormSt.work, lkNormStateWork, hoom, hoom1]; omega)
          ⟨⟨hst02, hfr1, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, haWLen1,
            hatopLe1, haP1, haC1, haRG1, haRL1, haT1, hplen, hptopLe, hpPos, hpCap, hpRawGe,
            hpRawLt, hpTot⟩, fun h => absurd h hoom1, fun _ => hValA1⟩
          (by dsimp only [LkNormSt.Mem]; fperm hm5)).1
private theorem lkNormAscent_wp (hNlt : LkLevelNormLtOk W) {m : Mem 64} {Jexit : J13}
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hAddOff : Γ.Has "lk_level_add_offset"
      lkLevelAddOffsetSpec) (hMkIMaxAux : Γ.Has "lk_level_mk_imax_aux" lkLevelMkIMaxAuxSpec)
    (hFinish : Γ.Has "lk_level_finish_max" lkLevelFinishMaxSpec) (hsize : lkLevelSize lu0 < 2 ^ 60)
    (hRaw : st.RawInv W s0 ext) (hSem : st.SemInv W lu0) (hoom : st.oom = 0#32)
    (hhr : st.hasRes = 1#32) (hm : st.Mem W ext F m)
    (hExit : ∀ (st' : LkNormSt σ) m', st'.RawInv W s0 ext → st'.Mem W ext F m' →
      (st'.oom ≠ 0#32 → LkNormWordsValid W st'.s st'.aWords st'.fWords) →
      (st'.oom = 0#32 → st'.res = 0#64 ∨ (st'.res ≠ 0#64 ∧ W.RealL st'.s (lkLevelNormalizeLex lu0)
        st'.res)) → Jexit st'.args m')
    (hStep : ∀ (st' : LkNormSt σ) m', st'.work < st.work → st'.Inv W s0 ext lu0 →
      st'.Mem W ext F m' → Jloop st'.args m' ∧ Jcont st'.args m') :
    wp Γ Q X (normAscentExpr rt pool Jexit Jloop Jcont st.args) m := by
  conv => arg 4; whnf
  dsimp only [LkNormSt.args]; have hRawOrig := hRaw; have hSemOrig := hSem
  rcases hRaw with ⟨hst0, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
    halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
    hpRawGe, hpRawLt, hpTot⟩
  rcases hSem with ⟨hfW, haW, hpW, hfrWf, _, _, hres1⟩; obtain ⟨hresReal, hchain⟩ := hres1 hhr
  have hOom0 : ∀ (st' : LkNormSt σ) m', st'.oom = 1#32 → st'.RawInv W s0 ext →
      LkNormWordsValid W st'.s st'.aWords st'.fWords → st'.Mem W ext F m' →
      Jloop st'.args m' ∧ Jcont st'.args m' := fun st' m' ho hr hv hm' =>
    hStep st' m' (by simp [LkNormSt.work, lkNormStateWork, hoom, ho]; omega)
      ⟨hr, fun h => absurd (ho.symm.trans h) (by decide), fun _ => hv⟩ hm'
  cases hfr : st.frames with
  | nil =>
    have hft0 : st.ftop = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hfr] at hfW; simp [lkNormQuadWords] at hfW; rw [hfW] at hflen; simp at hflen ⊢; omega)
    rw [hfr] at hchain; dsimp only [List.reverse_nil, LkNormChainRev] at hchain
    wp_jnz; exact jnz_p hft0 (hExit st m hRawOrig hm (fun h => absurd hoom h) fun _ =>
      if h0 : st.res = 0#64 then Or.inl h0 else Or.inr ⟨h0, hchain.1 ▸ hresReal⟩)
  | cons f0 fRest =>
    obtain ⟨fsInit, fTop, hfsEq⟩ := list_exists_snoc (xs := f0 :: fRest) (by simp)
    rw [← hfr] at hfsEq; have hftPos : 0 < st.ftop.toNat := by
      rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hflen
      simp [lkNormQuadWords, lkNormQuadWords_length] at hflen; omega
    have hftNe0 : st.ftop ≠ 0#64 := fun h => by rw [h] at hftPos; simp at hftPos
    have hfm1 := bv64_sub1 hftPos
    have hfsInitLen : (lkNormQuadWords fsInit).length = 4 * (st.ftop - (1 : BitVec 64)).toNat := by
      rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hflen
      simp only [List.length_append, lkNormQuadWords, List.length_cons, List.length_nil] at hflen
      rw [lkNormQuadWords_length] at hflen ⊢; omega
    obtain ⟨ha0, ha1, ha2, ha3⟩ := lkQuadAddr st.fPtr (st.ftop - (1 : BitVec 64)) (by omega)
    have hslotEq := lkQuadSlotEq st.fPtr fTop.words.1 fTop.words.2.1 fTop.words.2.2.1
      fTop.words.2.2.2 (lkNormQuadWords fsInit) st.fTail (by rw [lkNormQuadWords_length]; omega)
      (by rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hfTot
          simp only [List.length_append, lkNormQuadWords, List.length_cons, List.length_nil]
            at hfTot
          omega)
    have h1 : lkNormQuadWords [fTop] =
        [fTop.words.1, fTop.words.2.1, fTop.words.2.2.1, fTop.words.2.2.2] := rfl
    have hmF : (bytes st.fPtr (bytes64 (lkNormQuadWords fsInit ++ [fTop.words.1, fTop.words.2.1,
          fTop.words.2.2.1, fTop.words.2.2.2]) ++ st.fTail) ⋆
        (W.Inv st.s (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m := by
      have h := sep_2of5 hm; rw [hfW, hfsEq, lkNormQuadWords_append, h1] at h; exact h
    have hmSlot : (cell64 (st.fPtr + BitVec.ofNat 64 (8 * (lkNormQuadWords fsInit).length))
        fTop.words.1 ⋆
      cell64 (st.fPtr + BitVec.ofNat 64 (8 * (lkNormQuadWords fsInit).length + 8)) fTop.words.2.1 ⋆
      cell64 (st.fPtr + BitVec.ofNat 64 (8 * (lkNormQuadWords fsInit).length + 16))
        fTop.words.2.2.1 ⋆
      cell64 (st.fPtr + BitVec.ofNat 64 (8 * (lkNormQuadWords fsInit).length + 24))
        fTop.words.2.2.2 ⋆
      (bytes st.fPtr (bytes64 (lkNormQuadWords fsInit)) ⋆
        bytes (st.fPtr + BitVec.ofNat 64 (8 * ((lkNormQuadWords fsInit).length + 4))) st.fTail ⋆
        (W.Inv st.s (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F))) m := by
      rw [hslotEq] at hmF; fperm hmF
    let fTailPop := bytes64 [fTop.words.1, fTop.words.2.1, fTop.words.2.2.1, fTop.words.2.2.2] ++
      st.fTail
    have hfTailPopLen : 8 * (lkNormQuadWords fsInit).length + fTailPop.length = st.fRawCap := by
      rw [hfW, hfsEq, lkNormQuadWords_append] at hfTot
      simp only [fTailPop, List.length_append, bytes64_length, lkNormQuadWords, List.length_cons,
        List.length_nil] at hfTot ⊢; omega
    have hmPop : (W.Inv st.s (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr
        st.pRawCap) ⋆ (bytes st.fPtr (bytes64 (lkNormQuadWords fsInit) ++ fTailPop) ⋆
        bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
        bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m := by
      rw [bytes64_append, List.append_assoc] at hmF; fperm hmF
    have hRawPop : ∀ (s' : σ), W.Step s0 s' →
        ({ st with
          ftop := st.ftop - (1 : BitVec 64), fWords := lkNormQuadWords fsInit,
          fTail := fTailPop, s := s' } : LkNormSt σ).RawInv W s0 ext := fun s' hs' =>
      ⟨hs', hfresh, hfsInitLen, by dsimp only; omega, hfPos, hfCap, hfRawGe, hfRawLt,
        hfTailPopLen, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe,
        hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩
    have hwfSplit := (lkNormFramesWf_append (W := W) (s := st.s) (lu0 := lu0)).mp (hfsEq ▸ hfrWf)
    rw [hfsEq, List.reverse_append] at hchain; obtain ⟨happly, _, hchainInit⟩ := hchain
    wp_jnz; refine jnz_np hftNe0 ?_; wp_op; wp_op; wp_ld
    refine lkQuadLoad0 (a := st.fPtr + ((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) *
        (8 : BitVec 64)) hmSlot (by rw [ha0, hfsInitLen]; congr 1; congr 1; omega) <|
      wp_fwd_join fun J3 hJ3 => ?_
    cases fTop with
    | imaxLhs k orig rhs rp =>
      dsimp only [LkNormFrame.words] at hmSlot ⊢
      obtain ⟨⟨hkLt, horigSz, hrpReal, hrhsSz⟩, _⟩ := hwfSplit.2
      obtain ⟨hs0, hm1⟩ := lkQuadStore0
        (a := st.fPtr + ((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) * (8 : BitVec 64)) 2#64 hmSlot
        (by rw [ha0, hfsInitLen]; congr 1; congr 1; omega)
      obtain ⟨hs3, hm2⟩ := lkQuadStore3
        (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) + (3 : BitVec 64)) *
          (8 : BitVec 64)) st.res hm1 (by rw [ha3, hfsInitLen]; congr 1; congr 1; omega)
      wp_jnz; refine jnz_p rfl ?_; wp_op; wp_op; wp_st; refine ⟨hs0, ?_⟩
      wp_op; wp_op; wp_op; wp_st; refine ⟨hs3, ?_⟩; wp_ld3
      refine lkQuadLoad2 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (2 : BitVec 64)) * (8 : BitVec 64)) hm2
          (by rw [ha2, hfsInitLen]; congr 1; congr 1; omega) ?_
      have hm3 := lkQuadPushFinish (by rw [lkNormQuadWords_length]; omega)
        (by rw [hfsInitLen]; rw [hflen] at hfTot; omega) hm2
      let fNew := LkNormFrame.imaxRhs k orig (lkLevelNormalizeLex st.resOrig) st.res rp
      exact hJ3 _ _ <| (hStep
        { st with
          cur := rp, hasRes := 0#32, res := 0#64,
          fWords := lkNormQuadWords fsInit ++ [2#64, k, rp, st.res],
          curLvl := rhs, frames := fsInit ++ [fNew] } _
        (by simp [LkNormSt.work, lkNormStateWork, hoom, hhr, hfsEq, lkNormFramesWork_append,
              lkNormFramesWork, lkNormFrameWork, fNew]; omega)
        ⟨⟨hst0, hfresh, by simp [hfsInitLen]; omega, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt,
            by simp [hfsInitLen] at hfTot ⊢; rw [hflen] at hfTot; omega,
            halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
            hpRawGe, hpRawLt, hpTot⟩,
          fun _ => ⟨by simp [lkNormQuadWords_append, lkNormQuadWords, LkNormFrame.words, fNew],
            by rw [hfsEq, lkNormAllArgs_append] at haW
               simpa [lkNormAllArgs_append, lkNormAllArgs, LkNormFrame.argSlice, fNew] using haW,
            by rw [hfsEq, lkNormAllPend_append] at hpW
               simpa [lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice, fNew] using hpW,
            by rw [lkNormFramesWf_append]; exact ⟨hwfSplit.1, ⟨⟨hkLt, horigSz, hresReal⟩, trivial⟩⟩,
            Or.inl rfl, fun _ => ⟨hrpReal, by
              rw [List.reverse_append]; exact ⟨happly, hrhsSz, hchainInit⟩⟩,
            fun h => absurd h (by dsimp; decide)⟩, fun h => absurd hoom h⟩
          (by dsimp only [LkNormSt.Mem]
              simp only [BitVec.reduceToNat, Nat.reduceMod]; fperm hm3)).2
    | imaxRhs k orig lhsNorm lp rp =>
      dsimp only [LkNormFrame.words] at hmSlot fTailPop hfTailPopLen hmPop hRawPop ⊢
      obtain ⟨⟨_, _, hlpReal⟩, _⟩ := hwfSplit.2
      have haInit : st.aWords = (lkNormAllArgs fsInit).map Prod.snd := by
        rw [hfsEq, lkNormAllArgs_append] at haW
        simpa [lkNormAllArgs, LkNormFrame.argSlice] using haW
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J4 hJ4 => ?_; wp_jnz; refine jnz_p rfl ?_
      wp_ld3; refine lkQuadLoad1 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (1 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha1, hfsInitLen]; congr 1; congr 1; omega) ?_
      wp_ld3; refine lkQuadLoad3 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (3 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha3, hfsInitLen]; congr 1; congr 1; omega) ?_
      wp_op; refine wpCall hMkIMaxAux ⟨σ, W, ops, st.s,
          allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap,
          lhsNorm, lkLevelNormalizeLex st.resOrig, _, hmPop, hlpReal, hresReal,
          fun im s1 m1 hst1 hm1 him =>
        wpCall hDec <| W.dec_ok (W.valid_mono hst1 (W.valid_of_realL hlpReal)) hm1
          fun _ s2 m2 hst2 hm2 => wpCall hDec <| W.dec_ok
            (W.valid_mono (W.step_trans hst1 hst2) (W.valid_of_realL hresReal)) hm2
            fun _ s3 m3 hst3 hm3 => ?_⟩
      have hst13 := W.step_trans hst1 (W.step_trans hst2 hst3)
      rcases him with rfl | ⟨him0, himReal⟩
      · fsimp [wpU]; exact jnz_p rfl (hOom0
          { st with
            ftop := st.ftop - (1 : BitVec 64), oom := 1#32, fWords := lkNormQuadWords fsInit,
            fTail := fTailPop, s := s3 } m3 rfl (hRawPop s3 (W.step_trans hst0 hst13))
          (haInit ▸ lkNormWordsValid_of_wf hst13 hwfSplit.1) (sep_uh5 hm3)).1
      · fsimp [wpU]; refine jnz_np him0 <| wpCall hAddOff ⟨pool, σ, W, ops, s3,
          allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap,
          lkMkIMaxAux lhsNorm (lkLevelNormalizeLex st.resOrig), _, hm3,
          W.realL_mono (W.step_trans hst2 hst3) himReal, fun out s4 m4 hst4 hm4 hout =>
          wpCall hDec <| W.dec_ok
            (W.valid_mono (W.step_trans (W.step_trans hst2 hst3) hst4) (W.valid_of_realL himReal))
            hm4 fun _ s5 m5 hst5 hm5 => ?_⟩
        have hst15 := W.step_trans hst13 (W.step_trans hst4 hst5)
        rcases hout with rfl | ⟨hout0, houtReal⟩
        · fsimp [wpU]; exact jnz_p rfl (hOom0
            { st with
              ftop := st.ftop - (1 : BitVec 64), oom := 1#32, fWords := lkNormQuadWords fsInit,
              fTail := fTailPop, s := s5 } m5 rfl (hRawPop s5 (W.step_trans hst0 hst15))
            (haInit ▸ lkNormWordsValid_of_wf hst15 hwfSplit.1) (sep_uh5 hm5)).1
        · fsimp [wpU]; exact jnz_np hout0 <| hJ4 _ m5 <| hJ3 _ m5 <| (hStep
            { st with
              ftop := st.ftop - (1 : BitVec 64), res := out, fWords := lkNormQuadWords fsInit,
              fTail := fTailPop, s := s5, resOrig := orig, frames := fsInit } m5
            (by simp [LkNormSt.work, lkNormStateWork, hoom, hhr, hfsEq, lkNormFramesWork_append,
                  lkNormFramesWork, lkNormFrameWork])
            ⟨hRawPop s5 (W.step_trans hst0 hst15), fun _ => ⟨rfl, haInit,
              by rw [hfsEq, lkNormAllPend_append] at hpW
                 simpa [lkNormAllPend, LkNormFrame.pendSlice] using hpW,
              hwfSplit.1.mono hst15, Or.inr hhr, fun h => absurd (hhr.symm.trans h) (by decide),
              fun _ => ⟨by
                dsimp only [vals, Arg.val] at houtReal; dsimp only [LkNormFrame.orig] at happly
                dsimp only; rw [← happly]; exact W.realL_mono hst5 houtReal, hchainInit⟩⟩,
              fun h => absurd hoom h⟩ (sep_uh5 hm5)).2
    | addOff k orig =>
      dsimp only [LkNormFrame.words] at hmSlot fTailPop hfTailPopLen hmPop hRawPop ⊢
      have haInit : st.aWords = (lkNormAllArgs fsInit).map Prod.snd := by
        rw [hfsEq, lkNormAllArgs_append] at haW
        simpa [lkNormAllArgs, LkNormFrame.argSlice] using haW
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J4 hJ4 => ?_
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J5 hJ5 => ?_; wp_jnz; refine jnz_p rfl ?_
      wp_ld3; refine lkQuadLoad1 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (1 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha1, hfsInitLen]; congr 1; congr 1; omega) ?_
      wp_op; refine wpCall hAddOff ⟨pool, σ, W, ops, st.s,
          allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap,
          lkLevelNormalizeLex st.resOrig, _, hmPop, hresReal, fun out s1 m1 hst1 hm1 hout =>
        wpCall hDec <| W.dec_ok (W.valid_mono hst1 (W.valid_of_realL hresReal)) hm1
          fun _ s2 m2 hst2 hm2 => ?_⟩
      have hst12 := W.step_trans hst1 hst2
      rcases hout with rfl | ⟨hout0, houtReal⟩
      · fsimp [wpU]; exact jnz_p rfl (hOom0
          { st with
            ftop := st.ftop - (1 : BitVec 64), oom := 1#32, fWords := lkNormQuadWords fsInit,
            fTail := fTailPop, s := s2 } m2 rfl (hRawPop s2 (W.step_trans hst0 hst12))
          (haInit ▸ lkNormWordsValid_of_wf hst12 hwfSplit.1) (sep_uh5 hm2)).1
      · fsimp [wpU]; exact jnz_np hout0 <| hJ5 _ m2 <| hJ4 _ m2 <| hJ3 _ m2 <| (hStep
          { st with
            ftop := st.ftop - (1 : BitVec 64), res := out, fWords := lkNormQuadWords fsInit,
            fTail := fTailPop, s := s2, resOrig := orig, frames := fsInit } m2
          (by simp [LkNormSt.work, lkNormStateWork, hoom, hhr, hfsEq, lkNormFramesWork_append,
                lkNormFramesWork, lkNormFrameWork])
          ⟨hRawPop s2 (W.step_trans hst0 hst12), fun _ => ⟨rfl, haInit,
            by rw [hfsEq, lkNormAllPend_append] at hpW
               simpa [lkNormAllPend, LkNormFrame.pendSlice] using hpW,
            hwfSplit.1.mono hst12, Or.inr hhr, fun h => absurd (hhr.symm.trans h) (by decide),
            fun _ => ⟨by
              dsimp only [vals, Arg.val] at houtReal; dsimp only [LkNormFrame.orig] at happly
              dsimp only; rw [← happly]; exact W.realL_mono hst2 houtReal, hchainInit⟩⟩,
            fun h => absurd hoom h⟩ (sep_uh5 hm2)).2
    | maxFrame k abase pbase orig argSlice pendSlice =>
      dsimp only [LkNormFrame.words] at hmSlot ⊢
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J4 hJ4 => ?_
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J5 hJ5 => ?_
      wp_jnz; refine jnz_np (by decide) ?_
      wp_ld3; refine lkQuadLoad1 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (1 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha1, hfsInitLen]; congr 1; congr 1; omega) ?_
      wp_ld3; refine lkQuadLoad2 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (2 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha2, hfsInitLen]; congr 1; congr 1; omega) ?_
      wp_ld3; refine lkQuadLoad3 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (3 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha3, hfsInitLen]; congr 1; congr 1; omega) ?_
      exact lkNormAscentMax_wp ops hNlt hMalloc hRealloc hFree hInc hDec hTag hGet hFinish hsize
        hRawOrig hSemOrig hoom hhr hfsEq hm
        (fun _ _ _ _ _ _ _ _ _ _ _ m' h =>
          hJ5 _ m' <| jump_apply <| hJ4 _ m' <| jump_apply <| hJ3 _ m' <| jump_apply h) hStep
end NormMainHelpers
public section
/-- FrameCalc WP soundness proof of `Core/Level.lean:lk_level_normalize`. -/
theorem lk_level_normalize_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCheap : Γ.Has "lk_level_is_already_norm_cheap" lkLevelIsAlreadyNormCheapSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetSpec)
    (hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetSpec)
    (hMkIMaxAux : Γ.Has "lk_level_mk_imax_aux" lkLevelMkIMaxAuxSpec)
    (hFinish : Γ.Has "lk_level_finish_max" lkLevelFinishMaxSpec) :
    ∀ xs m Q X, lkLevelNormalizeSpec xs m Q X → Func.wp Γ lk_level_normalize.body xs m Q X := by
  dsimp [lk_level_normalize]; rintro ⟨rt, pool, u0, ⟨⟩⟩ m0 Q X
    ⟨σ, W, ops, hNlt, s0, ext, lu0, F, hsize, hm0, hu0, hQ0⟩
  unfold Func.wp lk_level_normalize_body
  refine wpCall hCheap <| ops.level_is_already_norm_cheap_ok hu0 hm0 ?_
  cases hch : lkLevelIsAlreadyNormCheap lu0 with
  | true =>
    fsimp [wpU]; exact jnz_ne_t (by decide) <| wpCall hInc <| W.inc_ok (W.valid_of_realL hu0) hm0
      fun s1 m1 hst1 hm1 => hQ0 u0 s1 m1 hst1 hm1 (if h0 : u0 = 0#64 then Or.inl h0
        else Or.inr ⟨h0, by rw [lkLevelNormalizeLex_of_cheap hch]; exact W.realL_mono hst1 hu0⟩)
  | false =>
    fsimp [wpU]; refine jnz_ne_f rfl <| wpCall hMalloc <| W.malloc_ok hm0 fun fPtr0 m1 hfM => ?_
    rcases hfM with ⟨rfl, hm1⟩ | ⟨fRawCap0, hf0, hfSz, hfLt, _, hfNone, hm1⟩
    · fsimp [wpU]; exact jnz_p rfl (hQ0 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl))
    · dsimp only [vals, Arg.val] at hfSz hfNone hm1
      have hfGe : 512 ≤ fRawCap0 := by
        simpa [show ((16 : BitVec 64) * (32 : BitVec 64)).toNat = 512 by decide] using hfSz
      fsimp [wpU]; refine jnz_np hf0 <| wpCall hMalloc <| W.malloc_ok (by fperm hm1 :
        (W.Inv s0 (AllocMap.insert ext fPtr0 fRawCap0) ⋆ (region fPtr0 fRawCap0 ⋆ F)) m1)
        fun aPtr0 m2 haM => ?_
      rcases haM with ⟨rfl, hm2⟩ | ⟨aRawCap0, ha0, haSz, haLt, _, haNone, hm2⟩
      · fsimp [wpU]; exact jnz_p rfl <| wpCall hFree <| W.free_ok (s := s0)
          (ext := AllocMap.insert ext fPtr0 fRawCap0) (cap := fRawCap0) (F := F) hf0
          (by simp [AllocMap.insert]) (by dsimp only [vals, Arg.val]; fperm hm2) fun m3 hm3 =>
          hQ0 0#64 s0 m3 (W.step_refl s0)
            (by dsimp only [vals, Arg.val] at hm3; rwa [allocMap_erase_insert6 hfNone] at hm3)
            (Or.inl rfl)
      · dsimp only [vals, Arg.val] at haSz haNone hm2
        have haGe : 128 ≤ aRawCap0 := by
          simpa [show ((16 : BitVec 64) <<< (3 : Nat)).toNat = 128 by decide] using haSz
        fsimp [wpU]; refine jnz_np ha0 <| wpCall hMalloc <| W.malloc_ok (by fperm hm2 :
          (W.Inv s0 (AllocMap.insert (AllocMap.insert ext fPtr0 fRawCap0) aPtr0 aRawCap0) ⋆
            (region aPtr0 aRawCap0 ⋆ region fPtr0 fRawCap0 ⋆ F)) m2) fun pPtr0 m3 hpM => ?_
        rcases hpM with ⟨rfl, hm3⟩ | ⟨pRawCap0, hp0, hpSz, hpLt, _, hpNone, hm3⟩
        · fsimp [wpU]; exact jnz_p rfl <| wpCall hFree <| W.free_ok (s := s0)
            (ext := AllocMap.insert (AllocMap.insert ext fPtr0 fRawCap0) aPtr0 aRawCap0)
            (cap := aRawCap0) (F := region fPtr0 fRawCap0 ⋆ F) ha0 (by simp [AllocMap.insert])
            (by dsimp only [vals, Arg.val]; fperm hm3) fun m4 hm4 => wpCall hFree <| W.free_ok
            (s := s0) (ext := AllocMap.insert ext fPtr0 fRawCap0) (cap := fRawCap0) (F := F) hf0
            (by simp [AllocMap.insert])
            (by dsimp only [vals, Arg.val] at hm4 ⊢; rw [allocMap_erase_insert6 haNone] at hm4
                fperm hm4) fun m5 hm5 => hQ0 0#64 s0 m5 (W.step_refl s0)
            (by dsimp only [vals, Arg.val] at hm5; rwa [allocMap_erase_insert6 hfNone] at hm5)
            (Or.inl rfl)
        · dsimp only [vals, Arg.val] at hpSz hpNone hm3
          have hpGe : 128 ≤ pRawCap0 := by
            simpa [show ((16 : BitVec 64) <<< (3 : Nat)).toNat = 128 by decide] using hpSz
          have hfresh0 : Alloc3Fresh ext fPtr0 aPtr0 pPtr0 := by
            have hfa : fPtr0 ≠ aPtr0 := fun h => by subst h; simp [AllocMap.insert] at haNone
            have hap : aPtr0 ≠ pPtr0 := fun h => by subst h; simp [AllocMap.insert] at hpNone
            have hfp : fPtr0 ≠ pPtr0 := fun h => by
              subst h; simp [AllocMap.insert, Ne.symm hap] at hpNone
            exact ⟨hf0, ha0, hp0, hfNone, by simpa [AllocMap.insert, Ne.symm hfa] using haNone,
              by simpa [AllocMap.insert, Ne.symm hfp, Ne.symm hap] using hpNone, hfa, hfp, hap⟩
          let ext3 := allocMap3 ext fPtr0 fRawCap0 aPtr0 aRawCap0 pPtr0 pRawCap0
          obtain ⟨bsF, hbsFLen, hm3a⟩ := region_sep_unpack (by fperm [ext3, allocMap3] hm3 :
            (region fPtr0 fRawCap0 ⋆ (W.Inv s0 ext3 ⋆ region aPtr0 aRawCap0 ⋆
              region pPtr0 pRawCap0 ⋆ F)) m3)
          obtain ⟨bsA, hbsALen, hm3b⟩ := region_sep_unpack (by fperm hm3a :
            (region aPtr0 aRawCap0 ⋆ (W.Inv s0 ext3 ⋆ bytes fPtr0 bsF ⋆
              region pPtr0 pRawCap0 ⋆ F)) m3)
          obtain ⟨bsP, hbsPLen, hm3c⟩ := region_sep_unpack (by fperm hm3b :
            (region pPtr0 pRawCap0 ⋆ (W.Inv s0 ext3 ⋆ bytes fPtr0 bsF ⋆ bytes aPtr0 bsA ⋆ F)) m3)
          fsimp [wpU]; refine jnz_np hp0 <| wp_join_state (ts := T13) (α := LkNormSt σ)
            LkNormSt.args (fun st m' => st.RawInv W s0 ext ∧ st.Mem W ext F m' ∧
              (st.oom ≠ 0#32 → LkNormWordsValid W st.s st.aWords st.fWords) ∧
              (st.oom = 0#32 → st.res = 0#64 ∨ (st.res ≠ 0#64 ∧
                W.RealL st.s (lkLevelNormalizeLex lu0) st.res)))
            (fun _ st m' ⟨hRaw, hm', hVal, hDone⟩ =>
              lkNormExit_wp hFree hDec hRaw hm' hVal hDone hQ0) fun Jexit hJexit => ?_
          let stInit : LkNormSt σ :=
            { fcap := 16#64, fPtr := fPtr0, ftop := 0#64, acap := 16#64, aPtr := aPtr0,
              atop := 0#64, pcap := 16#64, pPtr := pPtr0, ptop := 0#64, cur := u0, res := 0#64,
              hasRes := 0#32, oom := 0#32, fRawCap := fRawCap0, aRawCap := aRawCap0,
              pRawCap := pRawCap0, fWords := [], aWords := [], pWords := [], fTail := bsF,
              aTail := bsA, pTail := bsP, s := s0, curLvl := lu0, resOrig := lu0, frames := [] }
          refine wp_while_record (ts := T13) (α := LkNormSt σ) LkNormSt.args LkNormSt.work
            (fun st => st.Inv W s0 ext lu0) (fun st => st.Mem W ext F) emp
            (fun _ hL => hL stInit m3
              ⟨⟨W.step_refl s0, hfresh0, rfl, by simp [stInit], by simp [stInit], by simp [stInit],
                  hfGe, hfLt, by simp [stInit, hbsFLen], rfl, by simp [stInit], by simp [stInit],
                  by simp [stInit], haGe, haLt, by simp [stInit, hbsALen], rfl, by simp [stInit],
                  by simp [stInit], by simp [stInit], hpGe, hpLt, by simp [stInit, hbsPLen]⟩,
                fun _ => ⟨rfl, rfl, rfl, trivial, Or.inl rfl, fun _ => ⟨hu0, ⟨rfl, Nat.le_refl _⟩⟩,
                  fun h => by simp [stInit] at h⟩, fun h => absurd rfl h⟩
              (by rw [sep_emp]; dsimp only [LkNormSt.Mem, stInit]
                  simp only [bytes64, List.flatMap_nil, List.nil_append]; fperm [ext3] hm3c))
            fun Jloop st m' ⟨hRaw, hSem0, hVal⟩ hm' ih => ?_
          rw [sep_emp] at hm'; rw [Blocks.get_here]; dsimp only [LkNormSt.args] at ⊢
          by_cases hoom : st.oom = 0#32
          · have hSem := hSem0 hoom
            wp_jnz; refine jnz_p hoom <| wp_fwd_join fun Jcont hJcont => ?_
            have hStep : ∀ (st' : LkNormSt σ) m'', st'.work < st.work → st'.Inv W s0 ext lu0 →
                st'.Mem W ext F m'' → Jloop st'.args m'' ∧ Jcont st'.args m'' :=
              fun st' m'' hlt hI' hm'' =>
              ⟨ih st' m'' hlt hI' (by rw [sep_emp]; exact hm''),
                hJcont st'.args m'' (ih st' m'' hlt hI' (by rw [sep_emp]; exact hm''))⟩
            rcases hSem.2.2.2.2.1 with hhr | hhr
            · wp_jnz; exact jnz_p hhr (lkNormDescent_wp ops hRealloc hInc hTag hGet hCheap hGOff
                hGLOff hNZ hsize hRaw hSem hoom hhr hm' hStep)
            · wp_jnz; exact jnz_np (by rw [hhr]; decide) (lkNormAscent_wp ops hNlt hMalloc hRealloc
                hFree hInc hDec hTag hGet hAddOff hMkIMaxAux hFinish hsize hRaw hSem hoom hhr hm'
                (fun st' m'' hr' hm'' hv' hd' => hJexit st' m'' ⟨hr', hm'', hv', hd'⟩) hStep)
          · clear ih; wp_jnz
            exact jnz_np hoom (hJexit st m' ⟨hRaw, hm', hVal, fun h => absurd h hoom⟩)
/-! ## 4. `lk_level_is_geq_wp` & `lk_level_is_equivalent_wp` -/
/-- FrameCalc WP soundness proof of `Core/Level.lean:lk_level_is_geq`. -/
theorem lk_level_is_geq_wp (Γ : Env) (hNorm : Γ.Has "lk_level_normalize" lkLevelNormalizeSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGeqCore : Γ.Has "lk_level_is_geq_core" lkLevelIsGeqCoreSpec) :
    ∀ xs m Q X, lkLevelIsGeqSpec xs m Q X → Func.wp Γ lk_level_is_geq.body xs m Q X := by
  dsimp [lk_level_is_geq]; rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨σ, W, ops, hNlt, s0, ext, lu, lv, F, hDet, hsu, hsv, hm0, hu, hv, hQ0⟩
  unfold Func.wp lk_level_is_geq_body; refine wpCall hNorm ⟨σ, W, ops, hNlt, s0, ext, lu, F, hsu,
    hm0, hu, fun nu s1 m1 hst1 hm1 hnu => ?_⟩
  rcases hnu with rfl | ⟨hnu0, hnuReal⟩
  · fsimp [wpU]; exact jnz_p rfl (hQ0 2#32 s1 m1 hst1 hm1 (Or.inr rfl))
  · fsimp [wpU]; refine jnz_np hnu0 <| wpCall hNorm ⟨σ, W, ops, hNlt, s1, ext, lv, F, hsv, hm1,
      W.realL_mono hst1 hv, fun nv s2 m2 hst2 hm2 hnv => ?_⟩
    have hst02 := W.step_trans hst1 hst2
    rcases hnv with rfl | ⟨hnv0, hnvReal⟩
    · fsimp [wpU]; exact jnz_p rfl <| wpCall hDec <| W.dec_ok
        (W.valid_mono hst2 (W.valid_of_realL hnuReal)) hm2 fun _ s3 m3 hst3 hm3 =>
        hQ0 2#32 s3 m3 (W.step_trans hst02 hst3) hm3 (Or.inr rfl)
    · have hnuReal2 := W.realL_mono hst2 hnuReal
      fsimp [wpU]; exact jnz_np hnv0 (wpCall hGeqCore ⟨σ, W, ops, s2, ext,
        lkLevelNormalizeLex lu, lkLevelNormalizeLex lv, F,
        Nat.lt_trans (lkLevelNormalizeLex_structDepth_lt lu) (by omega),
        Nat.lt_trans (lkLevelNormalizeLex_structDepth_lt lv) (by omega),
        fun heq => hDet s2 nu _ _ hnuReal2
          (by dsimp only [Arg.val] at heq; rw [heq]; exact hnvReal),
        hm2, hnuReal2, hnvReal, fun r m3 hm3 hr => wpCall hDec <| W.dec_ok
          (W.valid_of_realL hnuReal2) hm3 fun _ s3 m4 hst3 hm4 => wpCall hDec <| W.dec_ok
          (W.valid_mono hst3 (W.valid_of_realL hnvReal)) hm4 fun _ s4 m5 hst4 hm5 =>
          hQ0 r s4 m5 (W.step_trans hst02 (W.step_trans hst3 hst4)) hm5 hr⟩)
/-- FrameCalc WP soundness proof of `Core/Level.lean:lk_level_is_equivalent`. -/
theorem lk_level_is_equivalent_wp (Γ : Env) (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hNorm : Γ.Has "lk_level_normalize" lkLevelNormalizeSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkLevelIsEquivalentSpec xs m Q X →
      Func.wp Γ lk_level_is_equivalent.body xs m Q X := by
  dsimp [lk_level_is_equivalent]; rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨σ, W, ops, hNlt, s0, ext, lu, lv, F, hsu, hsv, hm0, hu, hv, hQ0⟩
  unfold Func.wp lk_level_is_equivalent_body
  refine wpCall hEq <| ops.level_eq_ok hu hv hm0 fun eq0 m1 hm1 heq0 => ?_
  rcases heq0 with rfl | rfl
  · cases huv : (lu == lv) with
    | true =>
      simp only [↓reduceIte]; fsimp [wpU]
      exact jnz_ne_t (by decide) (hQ0 1#32 s0 m1 (W.step_refl s0) hm1 (Or.inl (by simp [huv])))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpU]; refine jnz_ne_f rfl <| wpCall hNorm
        ⟨σ, W, ops, hNlt, s0, ext, lu, F, hsu, hm1, hu, fun nu s1 m2 hst1 hm2 hnu => ?_⟩
      rcases hnu with rfl | ⟨hnu0, hnuReal⟩
      · fsimp [wpU]; exact jnz_p rfl (hQ0 2#32 s1 m2 hst1 hm2 (Or.inr rfl))
      · fsimp [wpU]; refine jnz_np hnu0 <| wpCall hNorm ⟨σ, W, ops, hNlt, s1, ext, lv, F, hsv,
          hm2, W.realL_mono hst1 hv, fun nv s2 m3 hst2 hm3 hnv => ?_⟩
        have hst02 := W.step_trans hst1 hst2
        rcases hnv with rfl | ⟨hnv0, hnvReal⟩
        · fsimp [wpU]; exact jnz_p rfl <| wpCall hDec <| W.dec_ok
            (W.valid_mono hst2 (W.valid_of_realL hnuReal)) hm3 fun _ s3 m4 hst3 hm4 =>
            hQ0 2#32 s3 m4 (W.step_trans hst02 hst3) hm4 (Or.inr rfl)
        · fsimp [wpU]; exact jnz_np hnv0 (wpCall hEq <| ops.level_eq_ok
            (W.realL_mono hst2 hnuReal) hnvReal hm3 fun r m4 hm4 hr =>
            wpCall hDec <| W.dec_ok (W.valid_mono hst2 (W.valid_of_realL hnuReal)) hm4
              fun _ s3 m5 hst3 hm5 => wpCall hDec <| W.dec_ok
              (W.valid_mono hst3 (W.valid_of_realL hnvReal)) hm5 fun _ s4 m6 hst4 hm6 =>
            hQ0 r s4 m6 (W.step_trans hst02 (W.step_trans hst3 hst4)) hm6
              (by simpa [huv] using hr))
  · fsimp [wpU]; exact jnz_ne_t (by decide) (hQ0 2#32 s0 m1 (W.step_refl s0) hm1 (Or.inr rfl))
end
end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
