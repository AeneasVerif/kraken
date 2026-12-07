/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_array_replicate
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_array
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_mark_persistent
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_array_replicate` (`Runtime.Proofs.Strings.lcnf_array_replicate`)

Proves the `Γ`-parametric contract `lcnf_array_replicate_wp` against `lcnfArrayReplicateSpec`
over any environment `Γ` supplying `r2_alloc_array`, `r2_dec_obj`, and `lcnf_mark_persistent`.

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem array_replicate_fill_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arr v cntBv : BitVec 64} {R' : Mem 64 → Prop} {mJ : Mem 64} {hc}
    (hregLe : 8 * cntBv.toNat ≤ 2 ^ 64)
    (hmJ : (cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
      cell64 (arr + 16#64) cntBv ⋆ region (arr + 24#64) (8 * cntBv.toNat) ⋆ R') mJ)
    (hdone : ∀ mF,
      (lcnfObjMem (mkArrObj arr (1#32) cntBv.toNat (List.replicate cntBv.toNat v)) ⋆ R') mF →
      Q (arr, ()) mF) :
    wp Γ Q X
      (Expr.group
        (fun (Js : Tup Cont [[i64]]) =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool hc,
                  args := (Arg.var p.fst, Arg.var cntBv, ()) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arr, Arg.imm 24, ()) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.imm 8, Arg.var p.fst, ()) }
                      fun p_3 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_2.fst, Arg.var p_3.fst, ()) }
                        fun p_4 =>
                        Expr.store (Arg.var (t := i64) v) (Arg.var p_4.fst)
                          (Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var p.fst, Arg.imm 1, ()) }
                            fun p => Expr.jump Js.fst (Arg.var p.fst, ())))
                  (Expr.ret (Arg.var arr, ())))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
      mJ := by
  have hcntLt : cntBv.toNat < 2 ^ 64 := cntBv.isLt
  change LeanQbe.T.wp _ _ _ _ _
  refine wp_loop_group
    (Inv := fun remCnt xsL mL =>
      ∃ filled,
        xsL = (BitVec.ofNat 64 filled.length, ()) ∧
        filled = List.replicate filled.length v ∧
        filled.length ≤ cntBv.toNat ∧
        remCnt = cntBv.toNat - filled.length ∧
        (cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
          cell64 (arr + 16#64) cntBv ⋆ array64 (arr + 24#64) filled ⋆
          region ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length))
            (8 * (cntBv.toNat - filled.length)) ⋆ R') mL)
    ?_ ?_
  · intro Jfill remCnt xsL mL hJfill hInvL
    rcases hInvL with ⟨filled, rfl, hrepl, hleL, rfl, hmL⟩
    by_cases hltNat : filled.length < cntBv.toNat
    · have hcmpT : BitVec.ofNat 64 filled.length < cntBv := by bv_omega
      have hleReg : 8 * (cntBv.toNat - filled.length) ≤ 2 ^ 64 := by omega
      obtain ⟨hstOk, hmStored⟩ := store_array64_snoc_step
        (arr := arr) (len := cntBv.toNat) (filled := filled)
        (R := cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
          cell64 (arr + 16#64) cntBv ⋆ R')
        v hltNat hleReg (by framecalc [-FC.cell64_eq_bytes, -FC.region_open] :
          (array64 (arr + 24#64) filled ⋆
            region ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length))
              (8 * (cntBv.toNat - filled.length)) ⋆
            (cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
              cell64 (arr + 16#64) cntBv ⋆ R')) mL)
      have hptrEq : arr + 24 + 8 * BitVec.ofNat 64 filled.length =
          (arr + 24#64) + BitVec.ofNat 64 (8 * filled.length) := by bv_omega
      rw [← hptrEq] at hstOk hmStored
      clear hmL
      sym =>
        fsteps
        tactic =>
          rw [wp_store]
          simp only [Arg.val_var]
          refine ⟨hstOk, ?_⟩
          sym =>
            fsteps
            tactic =>
              apply hJfill (cntBv.toNat - (filled ++ [v]).length)
                (BitVec.ofNat 64 filled.length + 1, ())
                (storeMem mL i64 (arr + 24 + 8 * BitVec.ofNat 64 filled.length) v)
              · simp; omega
              · refine ⟨filled ++ [v], ?_, ?_, by simp; omega, rfl,
                  by framecalc [-FC.cell64_eq_bytes, -FC.region_open]⟩
                · apply congrArg (·, ())
                  simp only [List.length_append, List.length_singleton]; bv_omega
                · rw [List.length_append, List.length_singleton, ← list_replicate_snoc, ← hrepl]
    · have hcmpF : ¬ BitVec.ofNat 64 filled.length < cntBv := by
        rw [BitVec.lt_def, bv64_toNat_ofNat_lt (by omega)]; exact hltNat
      have hlenEq : filled.length = cntBv.toNat := by omega
      have hfilledEq : filled = List.replicate cntBv.toNat v := by rw [hrepl, hlenEq]
      have hmArrDone : (cell64 arr arrHeaderWord ⋆
          cell64 (arr + 8#64) (BitVec.ofNat 64 cntBv.toNat) ⋆
          cell64 (arr + 16#64) (BitVec.ofNat 64 cntBv.toNat) ⋆
          array64 (arr + 24#64) (List.replicate cntBv.toNat v) ⋆
          region ((arr + 24#64) + BitVec.ofNat 64 (8 * (List.replicate cntBv.toNat v).length))
            (8 * (cntBv.toNat - (List.replicate cntBv.toNat v).length)) ⋆ R') mL := by
        have hbvCnt : BitVec.ofNat 64 cntBv.toNat = cntBv := by bv_omega
        rw [← hfilledEq, hbvCnt]
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      sym =>
        fsteps
        tactic => exact mkArrObj_mem_of_filled (List.length_replicate) hmArrDone
  · intro Jfill hJfill
    sym =>
      fsteps
      tactic =>
        have hz64 : BitVec.ofNat 64 0 = 0#64 := rfl
        exact hJfill cntBv.toNat (0#64, ()) mJ ⟨[], rfl, rfl, Nat.zero_le _, rfl, by
          rw [List.length_nil, Nat.mul_zero, hz64, BitVec.add_zero, Nat.sub_zero, array64_nil]
          framecalc [-FC.cell64_eq_bytes, -FC.region_open]⟩

private theorem array_replicate_rc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hlcnf_mark_persistent : Γ.Has "lcnf_mark_persistent" lcnfMarkPersistentSpec)
    {rt arr v hdr shVal cntBv : BitVec 64} {st st1 : RtC0State}
    {objs : List LcnfObj} {o : LcnfObj} {iO : Nat} {R : Mem 64 → Prop} {m1 : Mem 64}
    {J : Cont []} {P : Mem 64 → Prop} {hc1 hc2}
    (hhdr : hdr = o.header) (hsh : shVal.toNat = cntBv.toNat)
    (hcntPos : 1 ≤ cntBv.toNat) (_hcntMax : cntBv.toNat ≤ arrMaxCap)
    (hpr1 : st1.PreservesMeta st) (_hvNe0 : v ≠ 0#64) (hve : v &&& 1#64 = 0#64)
    (ho : o ∈ objs) (hoa : o.addr = v) (hwf : ∀ o ∈ objs, o.Wf)
    (hnodup : (objs.map LcnfObj.addr).Nodup)
    (hiO : iO < objs.length) (heqO : objs[iO] = o)
    (hfocusO : lcnfHeap objs = lcnfObjMem o ⋆
      (lcnfHeap (objs.take iO) ⋆ lcnfHeap (objs.drop (iO + 1))))
    (hclsO : ¬o.rc = 0#32 ∧ 2147483647 - o.rc.toNat < cntBv.toNat - 1 →
      objs.length ≤ st.workCap ∧ lcnfHeapClosed objs)
    (hm1 : (rtC0Inv rt st1 ⋆ cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
      cell64 (arr + 16#64) cntBv ⋆ region (arr + 24#64) (8 * cntBv.toNat) ⋆
      lcnfHeap objs ⋆ R) m1)
    (hP : ∀ stJ objsJ mJ, stJ.PreservesMeta st1 → stJ.rem ≤ st1.rem →
      (∃ o' ∈ objs, o'.addr = v ∧
        if o'.rc = 0#32 ∨ o'.rc.toNat + (cntBv.toNat - 1) ≤ 2147483647
        then objsJ = addRcObjList v (cntBv.toNat - 1) objs
        else MarkPersistRel v objs objsJ) →
      (rtC0Inv rt stJ ⋆ cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
        cell64 (arr + 16#64) cntBv ⋆ region (arr + 24#64) (8 * cntBv.toNat) ⋆
        lcnfHeap objsJ ⋆ R) mJ → P mJ)
    (hJ : ∀ m', P m' → wp Γ Q X (Expr.jump J ()) m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.and i64,
          args := (Arg.var hdr, Arg.imm 4294967295, ()) }
        fun p =>
        Expr.group (sig := [[]])
          (fun _Js => Blocks.cons (fun _p => Expr.jump J ()) Blocks.nil) fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool hc1,
              args := (Arg.var p.fst, Arg.imm 0, ()) }
            fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.group (sig := [[]])
                (fun _Js_1 => Blocks.cons (fun _p => Expr.jump Js.fst ()) Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.sub i64,
                    args := (Arg.var shVal, Arg.imm 1, ()) }
                  fun p_2 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.imm 2147483647, Arg.var p.fst, ()) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool hc2,
                        args := (Arg.var p_2.fst, Arg.var p.fst, ()) }
                      fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.sub i64,
                            args := (Arg.var shVal, Arg.imm 1, ()) }
                          fun p =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var hdr, Arg.var p.fst, ()) }
                            fun p =>
                            Expr.store (Arg.var p.fst) (Arg.var v) (Expr.jump Js.fst ()))
                        (Expr.call (as := [i64, i64]) (bs := [])
                          "lcnf_mark_persistent" (Arg.var rt, Arg.var v, ()) fun _p =>
                          Expr.jump Js.fst ()))
              (Expr.jump Js.fst ())) m1 := by
  subst hhdr
  have hoWf := hwf o ho
  have hoRcLt : o.rc.toNat < 2147483648 := (bv32_toNat_of_nonneg o.rc hoWf.2.2.1).1
  repeat (
    rw [wp_let]
    dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64, vals, Arg.val_var, Arg.val_imm, lift2]
    try rw [ite_eq_right (by decide)])
  refine LeanQbe.T.wp_unroll_group fun Js hJs => ?_
  rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64, Ty.bool, vals, Arg.val_var,
    Arg.val_imm, liftCmp, CmpOp.evalBits, CmpOp.evalBool]
  try rw [ite_eq_right (by decide)]
  rw [wp_jnz]; dsimp only [Arg.val_var]
  refine ⟨fun hrcNe0B => ?_, fun hrcIs0B => ?_⟩
  · have hrcNe0 : (o.header &&& 4294967295#64) ≠ 0#64 := by
      simpa [bne_iff_ne] using hrcNe0B
    rw [lcnfObjHeader_and_mask] at hrcNe0
    have hoRcNe : o.rc ≠ 0#32 := fun h0 => hrcNe0 (by simp [h0])
    refine LeanQbe.T.wp_unroll_group fun Js1 hJs1 => ?_
    repeat (
      rw [wp_let]
      dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64, Ty.bool, vals, Arg.val_var,
        Arg.val_imm, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool]
      try rw [ite_eq_right (by decide)])
    rw [wp_jnz]; dsimp only [Arg.val_var]
    have hshEq : shVal = cntBv := BitVec.eq_of_toNat_eq hsh
    rw [hshEq]
    have hmask : (4294967295 : BitVec 64) = 4294967295#64 := rfl
    have h1k : (1 : BitVec 64) = 1#64 := rfl
    have hmaxk : (2147483647 : BitVec 64) = 2147483647#64 := rfl
    have hdeltaVal := bv64_sub1_toNat_of_pos hcntPos
    have hslackVal := bv64_slack_toNat hoRcLt
    refine ⟨fun hule => ?_, fun huleF => ?_⟩
    · rw [BitVec.ule, decide_eq_true_eq, hmask, h1k, hmaxk, lcnfObjHeader_and_mask,
        hdeltaVal, hslackVal] at hule
      have hleAdd : o.rc.toNat + (cntBv.toNat - 1) ≤ 2147483647 := by omega
      have hmLdHdr : (lcnfObjMem o ⋆ (lcnfHeap (objs.take iO) ⋆
          lcnfHeap (objs.drop (iO + 1)) ⋆ rtC0Inv rt st1 ⋆
          cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
          cell64 (arr + 16#64) cntBv ⋆ region (arr + 24#64) (8 * cntBv.toNat) ⋆ R)) m1 := by
        rw [hfocusO] at hm1; framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      obtain ⟨hstOk, hmSt1⟩ := lcnfObjMem_store_rc
        (o.rc + BitVec.ofNat 32 (cntBv.toNat - 1)) hmLdHdr
      obtain ⟨hdrEq, _⟩ := lcnfObjHeader_add_nat o hoWf (cntBv.toNat - 1) hleAdd
      have hdeltaBv : cntBv - 1#64 = BitVec.ofNat 64 (cntBv.toNat - 1) := by bv_omega
      have hvalEq : o.header + (cntBv - 1#64) =
          (o.withRc (o.rc + BitVec.ofNat 32 (cntBv.toNat - 1))).header := by
        rw [hdeltaBv]; exact hdrEq
      repeat (
        rw [wp_let]
        dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64, vals, Arg.val_var,
          Arg.val_imm, lift2]
        try rw [ite_eq_right (by decide)])
      rw [h1k, hvalEq, wp_store]; dsimp only [Arg.val_var]
      rw [hoa] at hstOk hmSt1
      refine ⟨hstOk, ?_⟩
      rw [wp_jump]; apply hJs1; change wp Γ Q X (Expr.jump Js ()) _
      rw [wp_jump]; apply hJs; change wp Γ Q X (Expr.jump J ()) _
      apply hJ
      have hmHeapSet : (lcnfHeap (objs.set iO
          (o.withRc (o.rc + BitVec.ofNat 32 (cntBv.toNat - 1)))) ⋆
          (rtC0Inv rt st1 ⋆ cell64 arr arrHeaderWord ⋆
            cell64 (arr + 8#64) cntBv ⋆ cell64 (arr + 16#64) cntBv ⋆
            region (arr + 24#64) (8 * cntBv.toNat) ⋆ R))
          (storeMem m1 i64 v
            (o.withRc (o.rc + BitVec.ofNat 32 (cntBv.toNat - 1))).header) := by
        apply lcnfHeap_set_focus hiO
        framecalc using hmSt1 [-FC.cell64_eq_bytes, -FC.region_open]
      have haddEq := addRcObjList_eq_set hnodup hiO (heqO ▸ hoRcNe) (cntBv.toNat - 1)
      rw [heqO, hoa] at haddEq; rw [← haddEq] at hmHeapSet
      exact hP st1 (addRcObjList v (cntBv.toNat - 1) objs) _
        (RtC0State.PreservesMeta.refl st1) (Nat.le_refl _)
        ⟨o, ho, hoa, by rw [ite_eq_left (Or.inr hleAdd)]⟩
        (by framecalc using hmHeapSet [-FC.cell64_eq_bytes, -FC.region_open])
    · rw [BitVec.ule, decide_eq_false_iff_not, hmask, h1k, hmaxk, lcnfObjHeader_and_mask,
        hdeltaVal, hslackVal] at huleF
      have hgtOverflow : 2147483647 - o.rc.toNat < cntBv.toNat - 1 := by omega
      obtain ⟨hlenWc, hlc⟩ := hclsO ⟨hoRcNe, hgtOverflow⟩
      rw [← workCap_eq_of_preservesMeta hpr1] at hlenWc
      apply wp_call_of_spec; apply hlcnf_mark_persistent
      dsimp only [lcnfMarkPersistentSpec, vals, Arg.val_var]
      rw [ite_eq_right (by simp [hve])]
      refine ⟨st1, objs, cell64 arr arrHeaderWord ⋆
          cell64 (arr + 8#64) cntBv ⋆ cell64 (arr + 16#64) cntBv ⋆
          region (arr + 24#64) (8 * cntBv.toNat) ⋆ R,
        hlenWc, (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
        ⟨o, ho, hoa⟩, hwf, hlc,
        fun st2 objs2 m2 hpr2 hrem2 hmark hm2 => ?_⟩
      rw [wp_jump]; apply hJs1; change wp Γ Q X (Expr.jump Js ()) _
      rw [wp_jump]; apply hJs; change wp Γ Q X (Expr.jump J ()) _
      apply hJ
      exact hP st2 objs2 m2 hpr2 (Nat.le_of_eq hrem2)
        ⟨o, ho, hoa, by
          rw [ite_eq_right (fun hc => by
            rcases hc with h0 | hle
            · exact hoRcNe h0
            · omega)]
          exact hmark⟩
        (by framecalc using hm2 [-FC.cell64_eq_bytes, -FC.region_open])
  · have hrcIs0 : (o.header &&& 4294967295#64) = 0#64 := by
      have h1 : (o.header &&& 4294967295#64 != 0#64) = false := by simpa using hrcIs0B
      simpa [bne_iff_ne] using h1
    rw [lcnfObjHeader_and_mask] at hrcIs0
    have hoRc0 : o.rc = 0#32 := by
      have h1 : (BitVec.ofNat 64 o.rc.toNat).toNat = 0 := by rw [hrcIs0]; rfl
      have := hoRcLt; bv_omega
    have hadd0 := addRcObjList_of_rc_zero hnodup ho hoa hoRc0 (cntBv.toNat - 1)
    rw [wp_jump]; apply hJs; change wp Γ Q X (Expr.jump J ()) _
    apply hJ
    exact hP st1 objs m1 (RtC0State.PreservesMeta.refl st1) (Nat.le_refl _)
      ⟨o, ho, hoa, by rw [ite_eq_left (Or.inl hoRc0)]; exact hadd0.symm⟩ hm1

/-- `Γ`-parametric WP soundness proof for `lcnf_array_replicate` against
`lcnfArrayReplicateSpec`. -/
public theorem lcnf_array_replicate_wp (Γ : Env)
    (hr2_alloc_array : Γ.Has "r2_alloc_array" r2AllocArraySpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec)
    (hlcnf_mark_persistent : Γ.Has "lcnf_mark_persistent" lcnfMarkPersistentSpec) :
    ∀ xs m Q X, lcnfArrayReplicateSpec xs m Q X →
      Func.wp Γ lcnf_array_replicate_body xs m Q X := by
  intro ⟨rt, n, v, ⟨⟩⟩ m Q X hspec
  unfold lcnfArrayReplicateSpec at hspec
  dsimp only at hspec
  unfold lcnf_array_replicate_body Func.wp
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps
    · tactic =>
        have hn0 : n &&& 1#64 = 0#64 := by bv_omega
        rw [ite_eq_left (Or.inl hn0)] at hspec
        exact hspec
    · tactic =>
        have hbig : (33554428#64).toNat < (n >>> (1 : Nat)).toNat := by bv_omega
        have hbigNat : arrMaxCap < (n >>> (1 : Nat)).toNat := by
          have h33 : (33554428#64).toNat = 33554428 := rfl
          rw [h33] at hbig
          exact hbig
        rw [ite_eq_left (Or.inr hbigNat)] at hspec
        exact hspec
    · tactic => {
        have hn0 : ¬ (n &&& 1#64 = 0#64) := by bv_omega
        let cntBv : BitVec 64 := n >>> (1 : Nat)
        let cnt : Nat := cntBv.toNat
        have hnotBig : ¬ (33554428 < cnt) := by
          have h1 : ¬ ((33554428#64).toNat < (n >>> (1 : Nat)).toNat) := by bv_omega
          simpa [cnt, cntBv, BitVec.toNat_ofNat] using h1
        have hleCap : cnt ≤ arrMaxCap := by simp only [arrMaxCap]; omega
        have hbadFalse : ¬ (n &&& 1#64 = 0#64 ∨ arrMaxCap < cnt) := by
          intro h
          rcases h with h0 | hgt
          · exact hn0 h0
          · simp only [arrMaxCap] at hleCap hgt; omega
        rw [show (n >>> 1).toNat = cnt from rfl] at hspec
        rw [ite_eq_right hbadFalse] at hspec
        rcases hspec with ⟨st, objs, R, hfree, hwf, h0pre, hgtpre, hm0, hpostSpec⟩
        have hcntLt : cnt < 2 ^ 64 := cntBv.isLt
        have hregLe : 8 * cnt ≤ 2 ^ 64 := by simp only [arrMaxCap] at hleCap; omega
        have hcanon : ∀ arr : BitVec 64, arr ≠ 0#64 → arr.toNat % 8 = 0 →
            ArrCanon (mkArrObj arr (1#32) cnt (List.replicate cnt v)) :=
          fun arr ha0 ha8 => mkArrObj_canon ha0 ha8 (by decide) (by simp) hleCap
        apply wp_call_of_spec
        apply hr2_alloc_array
        dsimp only [r2AllocArraySpec, vals, Arg.val_var]
        rw [show (n >>> 1).toNat = cnt from rfl]
        rw [ite_eq_left ⟨Nat.le_refl _, hleCap⟩]
        refine ⟨st, lcnfHeap objs ⋆ R, hfree,
          (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
          fun arr st1 m1 ha0 ha8 hpr1 hrem1 _ hm1 => by {
        change (rtC0Inv rt st1 ⋆ cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
          cell64 (arr + 16#64) cntBv ⋆ region (arr + 24#64) (8 * cnt) ⋆
          (lcnfHeap objs ⋆ R)) m1 at hm1
        sym =>
          fsteps_nogrp
          · tactic => {
              have hzeroBv : cntBv = 0#64 := by dsimp [cntBv]; bv_omega
              have hcnt0 : cnt = 0 := by simp [cnt, hzeroBv]
              have hmArr0 : (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆
                  (lcnfObjMem (mkArrObj arr (1#32) cnt (List.replicate cnt v)) ⋆ R)) m1 := by
                have hm1' : (cell64 arr arrHeaderWord ⋆
                    cell64 (arr + 8#64) (BitVec.ofNat 64 cnt) ⋆
                    cell64 (arr + 16#64) (BitVec.ofNat 64 cnt) ⋆
                    array64 (arr + 24#64) (List.replicate cnt v) ⋆
                    region ((arr + 24#64) + BitVec.ofNat 64 (8 * (List.replicate cnt v).length))
                      (8 * (cnt - (List.replicate cnt v).length)) ⋆
                    (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆ R)) m1 := by
                  rw [hcnt0, List.replicate_zero, array64_nil]
                  have h0z : 8 * (0 - ([] : List (BitVec 64)).length) = 0 := rfl
                  rw [h0z, region_zero]
                  rw [show 8 * cnt = 0 by omega, region_zero, Std.ExtHashMap.sep_emp] at hm1
                  rw [hzeroBv] at hm1
                  framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                have hmObj := mkArrObj_mem_of_filled (List.length_replicate) hm1'
                framecalc [-FC.cell64_eq_bytes, -FC.region_open]
              sym =>
                fsteps
                tactic =>
                  refine l4c_wp_call_r2_dec_obj hr2_dec_obj rt v hwf
                    (fun himm => by
                      have hv0 : v ≠ 0#64 := fun h => himm (Or.inl h)
                      have hve : v &&& 1#64 = 0#64 :=
                        Classical.byContradiction fun hne => himm (Or.inr hne)
                      obtain ⟨o, ho, hoa, hcls⟩ := h0pre ⟨hcnt0, hv0, hve⟩
                      refine ⟨o, ho, hoa, fun hrc1 => ?_⟩
                      have ⟨hwc, hlc, hrs⟩ := hcls hrc1
                      rw [workCap_eq_of_preservesMeta hpr1]
                      exact ⟨hwc, hlc, hrs⟩)
                    hmArr0 fun st' objs' m' hpr' hrem' hdec' hm' => by {
                  sym =>
                    fsteps
                    tactic =>
                      exact hpostSpec arr st' objs' m' ha0 ha8
                        (RtC0State.PreservesMeta.trans hpr1 hpr')
                        (Nat.le_trans (Nat.le_of_eq hrem') hrem1) (hcanon arr ha0 ha8)
                        (fun _ => hdec') (fun h1 => by omega) (fun hgt => by omega)
                        (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]) } }
          · tactic => {
              have hnzBv : cntBv ≠ 0#64 := by dsimp [cntBv]; bv_omega
              have hcntPos : 1 ≤ cnt := by dsimp [cnt]; bv_omega
              let P_repl : Tup Val [] → Mem 64 → Prop := fun _ mJ =>
                ∃ stJ objsJ,
                  stJ.PreservesMeta st ∧ stJ.rem ≤ st.rem ∧
                  (cnt = 1 → objsJ = objs) ∧
                  (1 < cnt →
                    if v = 0#64 ∨ v &&& 1#64 ≠ 0#64 then objsJ = objs
                    else ∃ o, o ∈ objs ∧ o.addr = v ∧
                      if o.rc = 0#32 ∨ o.rc.toNat + (cnt - 1) ≤ 2147483647
                      then objsJ = addRcObjList v (cnt - 1) objs
                      else MarkPersistRel v objs objsJ) ∧
                  (rtC0Inv rt stJ ⋆ cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
                    cell64 (arr + 16#64) cntBv ⋆ region (arr + 24#64) (8 * cnt) ⋆
                    lcnfHeap objsJ ⋆ R) mJ
              refine wp_join_group P_repl ?_ ?_
              · intro Jouter xs0 mJ hP
                rcases xs0 with ⟨⟩
                rcases hP with ⟨stJ, objsJ, hprJ, hremJ, h1J, hgtJ, hmJ⟩
                sym =>
                  fsteps_nogrp
                  tactic =>
                    exact array_replicate_fill_wp
                      (R' := rtC0Inv rt stJ ⋆ lcnfHeap objsJ ⋆ R)
                      hregLe (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]) fun mF hmF =>
                      hpostSpec arr stJ objsJ mF ha0 ha8 hprJ hremJ (hcanon arr ha0 ha8)
                        (fun h0 => by omega) h1J hgtJ
                        (by framecalc [-FC.cell64_eq_bytes, -FC.region_open])
              · intro Jouter hJouter
                sym =>
                  fsteps
                  · tactic => {
                      have hcntGt1 : 1 < cnt := by
                        have hgt1 : (1#64).toNat < (n >>> (1 : Nat)).toNat := by bv_omega
                        simpa [cnt, cntBv, BitVec.toNat_ofNat] using hgt1
                      have hvNe0 : v ≠ 0#64 := by bv_omega
                      have hve : v &&& 1#64 = 0#64 := by bv_omega
                      obtain ⟨o, ho, hoa, hclsO⟩ := hgtpre ⟨hcntGt1, hvNe0, hve⟩
                      have hnodup : (objs.map LcnfObj.addr).Nodup := lcnfHeap_nodup_addrs
                        (by framecalc [-FC.cell64_eq_bytes, -FC.region_open] :
                          (lcnfHeap objs ⋆ (rtC0Inv rt st1 ⋆ cell64 arr arrHeaderWord ⋆
                            cell64 (arr + 8#64) cntBv ⋆ cell64 (arr + 16#64) cntBv ⋆
                            region (arr + 24#64) (8 * cnt) ⋆ R)) m1)
                      obtain ⟨iO, hiO, heqO, hfocusO⟩ := lcnfHeap_focus_obj ho
                      have hmLdHdr : (lcnfObjMem o ⋆ (lcnfHeap (objs.take iO) ⋆
                          lcnfHeap (objs.drop (iO + 1)) ⋆ rtC0Inv rt st1 ⋆
                          cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) cntBv ⋆
                          cell64 (arr + 16#64) cntBv ⋆ region (arr + 24#64) (8 * cnt) ⋆ R)) m1 := by
                        rw [hfocusO] at hm1
                        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                      have hldHdr := r2_lcnfObjMem_load_header hmLdHdr
                      rw [hoa] at hldHdr
                      refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ o.header ?_ ?_
                      · simpa only [Arg.val_var, lift2] using hldHdr
                      · refine array_replicate_rc_wp (arr := arr) (cntBv := cntBv) (st := st)
                          (m1 := m1) (P := P_repl ()) hlcnf_mark_persistent rfl ?_
                          hcntPos hleCap hpr1 hvNe0 hve ho hoa hwf hnodup hiO heqO hfocusO
                          hclsO (by framecalc [-FC.cell64_eq_bytes, -FC.region_open])
                          (fun stJ objsJ mJ hprJ hremJ hexJ hmJ =>
                            ⟨stJ, objsJ, RtC0State.PreservesMeta.trans hpr1 hprJ,
                              Nat.le_trans hremJ hrem1, fun h1 => by omega,
                              fun _ => by rw [ite_eq_right (by simp [hvNe0, hve])]; exact hexJ,
                              hmJ⟩)
                          (fun m' hmP => by
                            sym =>
                              fsteps)
                        dsimp only [cntBv] }
                  · tactic =>
                      have hoddV : ¬ (v &&& 1#64 = 0#64) := by bv_omega
                      have hcntGt1 : 1 < cnt := by dsimp [cnt, cntBv]; bv_omega
                      exact ⟨st1, objs, hpr1, hrem1, fun h1 => by omega,
                        fun _ => by rw [ite_eq_left (Or.inr hoddV)],
                        by framecalc [-FC.cell64_eq_bytes, -FC.region_open]⟩
                  · tactic =>
                      have hv0 : v = 0#64 := by bv_omega
                      have hcntGt1 : 1 < cnt := by dsimp [cnt, cntBv]; bv_omega
                      exact ⟨st1, objs, hpr1, hrem1, fun h1 => by omega,
                        fun _ => by simp [hv0],
                        by framecalc [-FC.cell64_eq_bytes, -FC.region_open]⟩
                  · tactic =>
                      have hcnt1 : cnt = 1 := by
                        change (n >>> (1 : BitVec 64)).toNat = 1
                        have h1 : ¬ (1 : BitVec 64).toNat < (n >>> (1 : BitVec 64)).toNat := by
                          simpa using hc
                        have h2 : (n >>> (1 : BitVec 64)) ≠ 0#64 := by assumption
                        bv_omega
                      exact ⟨st1, objs, hpr1, hrem1, fun _ => rfl,
                        fun hgt => by omega,
                        by framecalc [-FC.cell64_eq_bytes, -FC.region_open]⟩ } }⟩ }

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
