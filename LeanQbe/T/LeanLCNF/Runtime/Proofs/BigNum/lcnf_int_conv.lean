/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_conv
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_dec_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_int
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add_one
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2dHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2dHelpersConv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr

/-!
# WP Soundness Proof for `lcnf_int_conv` (`Runtime.Proofs.BigNum.lcnf_int_conv`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem bv64_neg_ofNat_small_enc (k : Nat) (hk : 1 ≤ k ∧ k ≤ 2 ^ 62) :
    ((0#64 - BitVec.ofNat 64 k) <<< (1 : BitVec 64) ||| 1#64) =
      BitVec.ofInt 64 (2 * (-(k : Int)) + 1) := by
  let x := 0#64 - BitVec.ofNat 64 k
  have hxNat : x.toNat = 2 ^ 64 - k := by
    change (0#64 - BitVec.ofNat 64 k).toNat = 2 ^ 64 - k
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have hxInt : x.toInt = -(k : Int) := by
    have htoInt := BitVec.toInt_eq_toNat_cond x
    omega
  have henc := bv64_ofInt_small_enc x ⟨by omega, by omega⟩
  rw [hxInt] at henc
  exact henc

private theorem lcnfIntConv_op2_helper (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hDecNat : Γ.Has "bn_dec_nat" bnDecNatSpec)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec)
    (rt op a : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal : Nat) (zNeg : Int)
    (hzNeg : zNeg < 0 ∧ zNeg.natAbs = aVal + 1) (R : Mem 64 → Prop)
    (hop : op.toNat = 2) (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs) (hMax : limbLenNat (aVal + 1) ≤ mpzMaxLimbs)
    (hBigPre : 2 ^ 63 ≤ aVal →
      limbLenNat aVal + 1 ≤ scrLimbs.length ∧ objs.length ≤ st.workCap ∧
      (∀ o ∈ objs, o.Wf) ∧ lcnfHeapClosed objs ∧
      (∀ o ∈ objs, o.addr = a → o.rc = 1#32 → RcSound a objs) ∧
      16 + 8 * limbLenNat (aVal + 1) ≤ st.rem)
    (hAlloc : aVal < 2 ^ 63 ∧ zNeg < -2 ^ 62 → canAllocBytes st 24)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        intRep res zNeg objs' →
        (∀ o ∈ objs, o.addr ≠ a →
          ∃ o' ∈ objs', o'.addr = o.addr ∧ o'.tag = o.tag ∧ o'.other = o.other ∧
            o'.arrSize = o.arrSize ∧ o'.cap = o.cap ∧ o'.limbs = o.limbs ∧ (o.Wf → o'.Wf)) →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_int_conv.body (rt, op, a, ()) m Q X := by
  have hopBv : op = 2#64 := BitVec.eq_of_toNat_eq hop
  subst hopBv
  dsimp only [Func.wp, lcnf_int_conv, lcnf_int_conv_body]
  by_cases haEven : a &&& 1#64 = 0#64
  · have haBig : 2 ^ 63 ≤ aVal := Nat.le_of_not_lt (natRep_big_of_even ha haEven)
    have ⟨hScrLen, hWorkCap, hWfObjs, hClosed, hRcSound, hRemRem⟩ := hBigPre haBig
    have hnsmNat : ¬ aVal < 2 ^ 63 := by omega
    have ha' := ha
    dsimp only [natRep] at ha'
    simp only [hnsmNat, ite_false] at ha'
    have ⟨_, obj, hmem, haddr, hcanon⟩ := ha'
    have ⟨hwfObj, htag, _, hszEq, h1le, hmax, hlast, hval, _⟩ := hcanon
    have hnaPos : 0 < aVal := by omega
    have hlenVal : limbLenNat aVal = obj.limbs.length :=
      limbLenNat_eq_length_of_trimmed (List.ne_nil_of_length_pos (by omega)) hlast |>.symm ▸
        congrArg limbLenNat hval.symm
    have hlenMono : limbLenNat aVal ≤ limbLenNat (aVal + 1) := limbLenNat_mono (by omega)
    have hnaLeMax : limbLenNat aVal ≤ mpzMaxLimbs := Nat.le_trans hlenMono hMax
    have hnaPlus1Lt : limbLenNat aVal + 1 < 2 ^ 64 := by
      have : mpzMaxLimbs = 33554429 := rfl; omega
    have hmpzEq : mpzMaxLimbs = 33554429 := rfl
    sym =>
      fsteps_nogrp
      fcall hNatLen
      fsteps_nogrp
      ftactic =>
        have hBnd := hWf.1
        have hscrNe : scr ≠ 0#64 := hWf.2.2.1
        have hscrBytes :
            BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 scr.toInt)) = scr :=
          BitVec.ofInt_ofBytes_toBytes 64 8 rfl scr
        have hcapBytes :
            BitVec.ofInt 64
              (Int.ofBytes (Int.toBytes 8 (BitVec.ofNat 64 scrLimbs.length).toInt)) =
              BitVec.ofNat 64 scrLimbs.length :=
          BitVec.ofInt_ofBytes_toBytes 64 8 rfl (BitVec.ofNat 64 scrLimbs.length)
        have hcapToNat : (BitVec.ofNat 64 scrLimbs.length).toNat = scrLimbs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hWf.2.2.2.2.1; omega)]
        have hneed : (BitVec.ofNat 64 (limbLenNat aVal) + 1).toNat = limbLenNat aVal + 1 := by
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt (by omega)]
        have hneedLe : (BitVec.ofNat 64 (limbLenNat aVal) + 1).toNat ≤ scrLimbs.length := by
          omega
        rw [bigNumRtInv_eq] at hm
        sym =>
          fcall hRequireScratch
          ftactic =>
            rcases List.mem_iff_getElem.mp hmem with ⟨idx, hlt, hobj⟩
            have hltLimbs : limbLenNat aVal ≤ obj.limbs.length := by omega
            have hm2F : (array64 (a + 16#64) obj.limbs ⋆ array64 scr scrLimbs ⋆
                (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                  cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                  cell64 obj.addr obj.header ⋆ cell64 (obj.addr + 8#64) obj.mpzMeta ⋆
                  (lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1))) ⋆ R)) m := by
              rw [lcnfHeap_focus objs hlt, hobj, lcnfObjMem_mpz_eq htag, haddr] at hm
              framecalc using hm
            apply wp_call_of
            apply hAddOne
            dsimp only [vals, Arg.val]
            refine ⟨obj.limbs, scrLimbs, _, ?_, ?_, ?_, hm2F, ?_⟩
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hltLimbs
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hScrLen
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hnaPlus1Lt
            · intro outXs' m3 houtLen hlenOut hvalOut hm3
              have htake : obj.limbs.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat =
                  obj.limbs := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlenVal, List.take_length]
              rw [htake, hval] at hvalOut hlenOut ⊢
              have hm3'' : (array64 (a + 16#64) obj.limbs ⋆ array64 scr outXs' ⋆
                  (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                    cell64 obj.addr obj.header ⋆ cell64 (obj.addr + 8#64) obj.mpzMeta ⋆
                    (lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1))) ⋆ R)) m3 := hm3
              have hm3Dec : (rtC0Inv rt st ⋆ lcnfHeap objs ⋆
                  (cell64 (rt + 33672#64) scr ⋆
                    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                    array64 scr outXs' ⋆ R)) m3 := by
                have hm3' : (rtC0Inv rt st ⋆
                    ((lcnfObjMem obj ⋆
                      (lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1)))) ⋆
                      (cell64 (rt + 33672#64) scr ⋆
                        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                        array64 scr outXs' ⋆ R))) m3 := by
                  rw [lcnfObjMem_mpz_eq htag, haddr]
                  framecalc using hm3''
                rw [← hobj, ← lcnfHeap_focus objs hlt] at hm3'
                framecalc using hm3'
              have hm3Heap : (lcnfHeap objs ⋆ (rtC0Inv rt st ⋆
                  cell64 (rt + 33672#64) scr ⋆
                  cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                  array64 scr outXs' ⋆ R)) m3 := by framecalc using hm3Dec
              apply wp_call_of
              apply hDecNat
              unfold bnDecNatSpec
              dsimp only [vals, Arg.val]
              have hne : ¬ ((a &&& 1#64) ≠ 0#64) := fun h => h haEven
              simp only [hne, ite_false]
              refine ⟨st, objs, _, hWorkCap, hm3Dec, ⟨obj, hmem, haddr⟩, hWfObjs, hClosed,
                hRcSound, fun st'' objs' m4 hdec hm4 => ?_⟩
              have ⟨hPresDec, hRemDec, hObjPres⟩ :=
                decNatRel_mpz_preserves haEven hm3Heap hWfObjs hmem haddr htag hdec
              have hBnd'' : st''.Bounded48 := by
                unfold RtC0State.Bounded48 at *
                rw [← hPresDec.2.2.2.1]; exact hWf.1
              have hm4' : (rtC0Inv rt st'' ⋆ array64 scr outXs' ⋆ lcnfHeap objs' ⋆
                  (cell64 (rt + 33672#64) scr ⋆
                    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)) m4 := by
                framecalc using hm4
              have hvalOut' : limbsVal (outXs'.take (limbLenNat (aVal + 1))) = aVal + 1 := by
                simpa [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : limbLenNat (aVal + 1) < 2 ^ 64)] using hvalOut
              have hlenOut' : limbLenNat (aVal + 1) ≤ outXs'.length := by omega
              have htrim : trimLenLoop outXs' (limbLenNat (aVal + 1)) =
                  limbLenNat (aVal + 1) :=
                trimLenLoop_eq_limbLenNat outXs' (aVal + 1) hvalOut' hlenOut'
              apply wp_call_of
              apply hIntFromLimbs
              dsimp only [vals, Arg.val]
              refine ⟨st'', outXs', objs', _, ?_, ?_, hBnd'', ?_, hm4', fun p st''' objs'' m5
                  hPres''' hRem''' hBnd''' hir _ hnew hm5 => ?_⟩
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlenOut'
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hMax
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htrim]
                have h1ne0 : (1 : BitVec 64) ≠ 0#64 := by decide
                have htnNz : limbLenNat (aVal + 1) ≠ 0 :=
                  Nat.ne_of_gt (limbLenNat_pos_iff.mpr (by omega))
                have hzEq : (if limbLenNat (aVal + 1) = 0 then (0 : Int)
                    else if (1 : BitVec 64) = 0#64 then
                      ↑(limbsVal (outXs'.take (limbLenNat (aVal + 1))))
                    else -↑(limbsVal (outXs'.take (limbLenNat (aVal + 1))))) = zNeg := by
                  simp only [htnNz, ite_false, h1ne0, hvalOut']
                  omega
                rw [hzEq]
                intro _
                right
                rw [hRemDec]
                exact hRemRem
              · have htnNz : limbLenNat (aVal + 1) ≠ 0 :=
                  Nat.ne_of_gt (limbLenNat_pos_iff.mpr (by omega))
                have h1ne0 : (1 : BitVec 64) ≠ 0#64 := by decide
                have htnNat : (BitVec.ofNat 64 (limbLenNat (aVal + 1))).toNat =
                    limbLenNat (aVal + 1) := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                simp only [htnNat, htrim, htnNz, ite_false, h1ne0, hvalOut'] at hir hnew
                have hnegEq : -(↑(aVal + 1) : Int) = zNeg := by omega
                rw [hnegEq] at hir hnew
                have hbigNeg : zNeg < -2 ^ 62 ∨ 2 ^ 62 ≤ zNeg := Or.inl (by omega)
                have ⟨newObj, _, _, hobjs''⟩ := hnew hbigNeg
                have hWf'' : BigNumRtWf rt st''' scr outXs' :=
                  ⟨hBnd''', hWf.2.1, hWf.2.2.1, hWf.2.2.2.1,
                    by have := hWf.2.2.2.2.1; omega, by have := hWf.2.2.2.2.2; omega⟩
                have hPresFin : st'''.PreservesMeta st := l2d_preservesMeta_trans hPres''' hPresDec
                have hRemFin : st'''.rem ≤ st.rem := by omega
                have hObjFin : ∀ o ∈ objs, o.addr ≠ a →
                    ∃ o' ∈ objs'', o'.addr = o.addr ∧ o'.tag = o.tag ∧
                      o'.other = o.other ∧ o'.arrSize = o.arrSize ∧ o'.cap = o.cap ∧
                      o'.limbs = o.limbs ∧ (o.Wf → o'.Wf) := by
                  intro o ho' hne
                  have ⟨o', ho'Mem, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := hObjPres o ho' hne
                  refine ⟨o', ?_, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩
                  rw [hobjs'']; exact List.mem_cons_of_mem _ ho'Mem
                refine hPost p st''' outXs' objs'' m5 hPresFin hRemFin hWf'' hir hObjFin ?_
                rw [bigNumRtInv_eq]
                have houtLen' : outXs'.length = scrLimbs.length := houtLen
                rw [houtLen']
                framecalc using hm5
  · obtain ⟨haLt, haEnc⟩ := natRep_small_of_odd ha haEven
    have ha1 : a >>> (1 : BitVec 64) = BitVec.ofNat 64 aVal := by
      rw [haEnc]; exact natSmallEnc_ushiftRight1 haLt
    have hu : a >>> (1 : BitVec 64) + 1#64 = BitVec.ofNat 64 (aVal + 1) := by
      rw [ha1]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hleNat : (a.toNat / 2 ^ 1 + (1 : BitVec 64).toNat) % 2 ^ 64 ≤
              (1 : BitVec 64).toNat * 2 ^ 62 % 2 ^ 64 := by assumption
          have huNat : (BitVec.ofNat 64 (aVal + 1)).toNat =
              (a.toNat / 2 ^ 1 + (1 : BitVec 64).toNat) % 2 ^ 64 := by
            rw [← hu]; bv_omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at huNat
          have hpow : (1 : BitVec 64).toNat * 2 ^ 62 % 2 ^ 64 = 2 ^ 62 := by decide
          rw [hpow] at hleNat
          have ha62 : aVal + 1 ≤ 2 ^ 62 := by omega
          have hres := bv64_neg_ofNat_small_enc (aVal + 1) ⟨by omega, ha62⟩
          rw [← hu] at hres
          have hnsEq : (-(↑(aVal + 1) : Int)) = zNeg := by omega
          rw [hnsEq] at hres
          change Q (((0#64 - (a >>> (1 : BitVec 64) + 1#64)) <<< (1 : BitVec 64) ||| 1#64), ()) m
          rw [hres]
          have hir : intRep (BitVec.ofInt 64 (2 * zNeg + 1)) zNeg objs := by
            dsimp only [intRep]
            have hsm : -2 ^ 62 ≤ zNeg ∧ zNeg < 2 ^ 62 := ⟨by omega, by omega⟩
            simp only [hsm, and_self, ite_true]
          exact hPost _ st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
            hir (fun o ho _ => ⟨o, ho, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩) hm
      · ftactic =>
          have hnle : ¬ (a.toNat / 2 ^ 1 + (1 : BitVec 64).toNat) % 2 ^ 64 ≤
              (1 : BitVec 64).toNat * 2 ^ 62 % 2 ^ 64 := by assumption
          have huNat : (BitVec.ofNat 64 (aVal + 1)).toNat =
              (a.toNat / 2 ^ 1 + (1 : BitVec 64).toNat) % 2 ^ 64 := by
            rw [← hu]; bv_omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at huNat
          have hpow : (1 : BitVec 64).toNat * 2 ^ 62 % 2 ^ 64 = 2 ^ 62 := by decide
          rw [hpow] at hnle
          have hgt : 2 ^ 62 < aVal + 1 := by omega
          have hnegBig : zNeg < -2 ^ 62 := by omega
          have hcan : st.hasFree 24 ∨ 24 ≤ st.rem := hAlloc ⟨haLt, hnegBig⟩
          have hBnd := hWf.1
          have h1max : BitVec.toNat (1 : BitVec 64) ≤ mpzMaxLimbs := by decide
          rw [bigNumRtInv_eq] at hm
          sym =>
            fsteps_nogrp
            fcall hNatAlloc
            ftactic =>
              rename_i p st' m' hwf0 hpEven hPres hRem hBnd'
              let obj0 : LcnfObj :=
                { addr := p, rc := 1#32, csSz := 24, other := 0, tag := mpzTag,
                  cap := 1, arrSize := 1, limbs := [0#64] }
              let obj1 : LcnfObj := { obj0 with other := 1 }
              change (rtC0Inv rt st' ⋆ (lcnfObjMem obj0 ⋆
                (cell64 (rt + 33672#64) scr ⋆
                  (cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                    (array64 scr scrLimbs ⋆ (lcnfHeap objs ⋆ R)))))) m' at hm
              have hwf0' : obj0.Wf := hwf0
              rw [lcnfObjMem_mpz_eq (rfl : obj0.tag = mpzTag)] at hm
              sym =>
                fsteps
                ftactic =>
                  rename_i pk hpk _ hmStore
                  have hpkEq : pk = [BitVec.ofNat 64 (aVal + 1)] := by
                    rw [hpk]; dsimp only [obj0]
                    change [0#64].set 0 (a >>> (1 : BitVec 64) + 1#64) = _
                    rw [hu]; rfl
                  have hhdrEq : obj0.header ||| 281474976710656#64 = obj1.header := by
                    change obj0.header ||| (1 : BitVec 64) <<< (48 : BitVec 64) = obj1.header
                    exact obj0_header_set_other1 p
                  dsimp only [obj0] at hmStore hhdrEq
                  rw [hpkEq, hhdrEq] at hmStore
                  let newObj : LcnfObj := { obj1 with limbs := [BitVec.ofNat 64 (aVal + 1)] }
                  have hcanon : mpzIntCanon newObj zNeg :=
                    mpzIntCanon_of_alloc1 p (BitVec.ofNat 64 (aVal + 1)) 1 zNeg
                      hwf0' (Or.inr rfl) (by simp [hzNeg.1])
                      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                      (Or.inl hnegBig)
                  have hrep : intRep p zNeg (newObj :: objs) := by
                    dsimp only [intRep]
                    have hnsm : ¬ (-2 ^ 62 ≤ zNeg ∧ zNeg < 2 ^ 62) := by omega
                    simp only [hnsm, ite_false]
                    exact ⟨hpEven, newObj, List.mem_cons_self, rfl, hcanon⟩
                  have hWf' : BigNumRtWf rt st' scr scrLimbs :=
                    ⟨hBnd', hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2⟩
                  refine hPost p st' scrLimbs (newObj :: objs) _ hPres hRem hWf'
                    hrep (fun o ho _ => ⟨o, List.mem_cons_of_mem _ ho, rfl, rfl, rfl, rfl, rfl,
                      rfl, fun h => h⟩) ?_
                  rw [bigNumRtInv_eq, lcnfHeap_cons_eq,
                    lcnfObjMem_mpz_eq (rfl : newObj.tag = mpzTag)]
                  have hhdr : newObj.header = obj1.header := rfl
                  have hmeta : newObj.mpzMeta = obj0.mpzMeta := rfl
                  rw [hhdr, hmeta]
                  framecalc using hmStore

private theorem lcnfIntConv_op39_helper (Γ : Env)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hIntLen : Γ.Has "bn_int_len" bnIntLenSpec)
    (hLoadInt : Γ.Has "bn_load_int" bnLoadIntSpec)
    (rt op a : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (z : Int) (R : Mem 64 → Prop)
    (hop : op.toNat = 3 ∨ op.toNat = 9) (hWf : BigNumRtWf rt st scr scrLimbs)
    (hz : intRep a z objs)
    (hLenPre : z ≠ 0 → limbLenNat z.natAbs ≤ scrLimbs.length)
    (hAlloc : z ≠ 0 →
      (op.toNat = 3 → -z < -2 ^ 62 ∨ 2 ^ 62 ≤ -z →
        canAllocBytes st (16 + 8 * limbLenNat z.natAbs)) ∧
      (op.toNat = 9 → 2 ^ 63 ≤ z.natAbs →
        canAllocBytes st (16 + 8 * limbLenNat z.natAbs)))
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        (op.toNat = 3 → intRep res (-z) objs') →
        (op.toNat = 9 → natRep res z.natAbs objs') →
        (∀ o ∈ objs, o ∈ objs') →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_int_conv.body (rt, op, a, ()) m Q X := by
  have hop1 : op ≠ 1#64 := fun h => by subst h; simp at hop
  have hop13 : op ≠ 13#64 := fun h => by subst h; simp at hop
  have hop16 : op ≠ 16#64 := fun h => by subst h; simp at hop
  have hop2 : op ≠ 2#64 := fun h => by subst h; simp at hop
  have hlenMax := intRep_limbLen_le_max hz
  have hmpzEq : mpzMaxLimbs = 33554429 := rfl
  dsimp only [Func.wp, lcnf_int_conv, lcnf_int_conv_body]
  sym =>
    fsteps_nogrp
    fcall hIntLen
    fsteps_nogrp
    · ftactic =>
        have h0 : BitVec.ofNat 64 (limbLenNat z.natAbs) = 0#64 := by assumption
        have hlen0 : limbLenNat z.natAbs = 0 := by
          have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
            Nat.mod_eq_of_lt (by omega)] at this
          exact this
        have hna0 : z.natAbs = 0 := by
          by_cases hn : z.natAbs = 0
          · exact hn
          · have := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hn); omega
        have hz0 : z = 0 := Int.natAbs_eq_zero.mp hna0
        have hir0 : op.toNat = 3 → intRep 1#64 (-z) objs := fun _ => by
          rw [hz0]; dsimp only [intRep]; simp
        have hnr0 : op.toNat = 9 → natRep 1#64 z.natAbs objs := fun _ => by
          rw [hna0]; dsimp only [natRep]; simp
        exact hPost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
          hir0 hnr0 (fun _ ho => ho) hm
    · ftactic =>
        have hne0 : BitVec.ofNat 64 (limbLenNat z.natAbs) ≠ 0#64 := by assumption
        have hlenNz : limbLenNat z.natAbs ≠ 0 := fun h => by
          rw [h] at hne0; exact hne0 rfl
        have hzNz : z ≠ 0 := fun h => by
          rw [h] at hlenNz; simp [limbLenNat] at hlenNz
        have hlenPos : 0 < limbLenNat z.natAbs := Nat.pos_of_ne_zero hlenNz
        have hScrLen := hLenPre hzNz
        have hBnd := hWf.1
        have hscrNe : scr ≠ 0#64 := hWf.2.2.1
        have hscrBytes :
            BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 scr.toInt)) = scr :=
          BitVec.ofInt_ofBytes_toBytes 64 8 rfl scr
        have hcapBytes :
            BitVec.ofInt 64
              (Int.ofBytes (Int.toBytes 8 (BitVec.ofNat 64 scrLimbs.length).toInt)) =
              BitVec.ofNat 64 scrLimbs.length :=
          BitVec.ofInt_ofBytes_toBytes 64 8 rfl (BitVec.ofNat 64 scrLimbs.length)
        have hcapToNat : (BitVec.ofNat 64 scrLimbs.length).toNat = scrLimbs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hWf.2.2.2.2.1; omega)]
        have hneed : (BitVec.ofNat 64 (limbLenNat z.natAbs)).toNat = limbLenNat z.natAbs := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hneedLe : (BitVec.ofNat 64 (limbLenNat z.natAbs)).toNat ≤ scrLimbs.length := by
          omega
        rw [bigNumRtInv_eq] at hm
        sym =>
          fcall hRequireScratch
          ftactic =>
            have hm2L : (lcnfHeap objs ⋆ array64 scr scrLimbs ⋆
                (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                  cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)) m := by
              framecalc using hm
            apply wp_call_of
            apply hLoadInt
            dsimp only [vals, Arg.val]
            refine ⟨z, objs, scrLimbs, _, hz, hScrLen, hm2L,
              fun scrLimbs'' m3 hlen'' hval'' hdrop'' hm3 => ?_⟩
            have hlt63 : limbLenNat z.natAbs < 2 ^ 63 := by omega
            have hnEq :
                (BitVec.ofNat 64 (limbLenNat z.natAbs) <<< 1 |||
                  if z < 0 then 1#64 else 0#64) >>> (1 : BitVec 64) =
                BitVec.ofNat 64 (limbLenNat z.natAbs) := by
              by_cases hneg : z < 0
              · simp only [hneg, ite_true]
                rw [show BitVec.ofNat 64 (limbLenNat z.natAbs) <<< 1 ||| 1#64 =
                    BitVec.ofNat 64 (2 * limbLenNat z.natAbs + 1) from by
                    rw [show BitVec.ofNat 64 (limbLenNat z.natAbs) <<< 1 =
                      BitVec.ofNat 64 (limbLenNat z.natAbs) <<< (1 : BitVec 64) from rfl]
                    exact l2d_bv64_encodeNat (limbLenNat z.natAbs) hlt63]
                exact natSmallEnc_ushiftRight1 hlt63
              · simp only [hneg, ite_false]
                change ((BitVec.ofNat 64 (limbLenNat z.natAbs) <<< 1 ||| 0#64) >>> 1) = _
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft,
                  BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
                  Nat.or_zero, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                rw [Nat.mod_eq_of_lt (by omega : limbLenNat z.natAbs < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : limbLenNat z.natAbs * 2 < 2 ^ 64)]
                omega
            have hnegEq :
                (BitVec.ofNat 64 (limbLenNat z.natAbs) <<< 1 |||
                  if z < 0 then 1#64 else 0#64) &&& 1#64 =
                if z < 0 then 1#64 else 0#64 := by
              by_cases hneg : z < 0
              · simp only [hneg, ite_true]
                rw [show BitVec.ofNat 64 (limbLenNat z.natAbs) <<< 1 ||| 1#64 =
                    BitVec.ofNat 64 (2 * limbLenNat z.natAbs + 1) from by
                    rw [show BitVec.ofNat 64 (limbLenNat z.natAbs) <<< 1 =
                      BitVec.ofNat 64 (limbLenNat z.natAbs) <<< (1 : BitVec 64) from rfl]
                    exact l2d_bv64_encodeNat (limbLenNat z.natAbs) hlt63]
                exact natSmallEnc_and1 hlt63
              · simp only [hneg, ite_false]
                change (BitVec.ofNat 64 (limbLenNat z.natAbs) <<< 1 ||| 0#64) &&& 1#64 = 0#64
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_shiftLeft,
                  BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
                  show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.or_zero, Nat.shiftLeft_eq, Nat.pow_one, Nat.and_one_is_mod]
                rw [Nat.mod_eq_of_lt (by omega : limbLenNat z.natAbs < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : limbLenNat z.natAbs * 2 < 2 ^ 64)]
                omega
            have hval''N : limbsVal (scrLimbs''.take (limbLenNat z.natAbs)) = z.natAbs := hval''
            have hlen''' : limbLenNat z.natAbs ≤ scrLimbs''.length := by omega
            have htrim : trimLenLoop scrLimbs'' (limbLenNat z.natAbs) =
                limbLenNat z.natAbs :=
              trimLenLoop_eq_limbLenNat scrLimbs'' z.natAbs hval''N hlen'''
            rcases hop with hop3 | hop9
            · have hopBv : op = 3#64 := BitVec.eq_of_toNat_eq hop3
              subst hopBv
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (P := fun (r : Tup Val [i64]) m4 =>
                    m4 = m3 ∧ r.fst = if z < 0 then 0#64 else 1#64)
                  · rintro _ ⟨s, ⟨⟩⟩ m4 ⟨hm4, hs⟩
                    dsimp only at hs
                    rw [hm4, hs]
                    have hm4F : (rtC0Inv rt st ⋆ array64 scr scrLimbs'' ⋆ lcnfHeap objs ⋆
                        (cell64 (rt + 33672#64) scr ⋆
                          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)) m3 := by
                      framecalc using hm3
                    apply wp_call_of
                    apply hIntFromLimbs
                    dsimp only [vals, Arg.val]
                    erw [hnEq]
                    refine ⟨st, scrLimbs'', objs, _, ?_, ?_, hWf.1, ?_, hm4F,
                      fun p st'' objs' m5 hPres'' hRem'' hBnd'' hir heqObj hnewObj hm5 => ?_⟩
                    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlen'''
                    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlenMax
                    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htrim]
                      simp only [hlenNz, ite_false]
                      have hzSignEq : (if (if z < 0 then (0#64 : BitVec 64) else 1#64) = 0#64
                          then (↑(limbsVal (scrLimbs''.take (limbLenNat z.natAbs))) : Int)
                          else -(↑(limbsVal (scrLimbs''.take (limbLenNat z.natAbs))) : Int)) =
                          -z := by
                        rw [hval''N]
                        by_cases hneg : z < 0
                        · simp only [hneg, ite_true]; omega
                        · simp only [hneg, ite_false]
                          have : (1#64 : BitVec 64) ≠ 0#64 := by decide
                          simp only [this, ite_false]; omega
                      rw [hzSignEq]
                      intro hbig
                      exact (hAlloc hzNz).1 (by rfl) hbig
                    · have hnNat : (BitVec.ofNat 64 (limbLenNat z.natAbs)).toNat =
                          limbLenNat z.natAbs := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      simp only [hnNat, htrim, hlenNz, ite_false, hval''N] at hir heqObj hnewObj
                      have hzSignEq : (if (if z < 0 then (0#64 : BitVec 64) else 1#64) = 0#64
                          then (↑z.natAbs : Int) else -(↑z.natAbs : Int)) = -z := by
                        by_cases hneg : z < 0
                        · simp only [hneg, ite_true]; omega
                        · simp only [hneg, ite_false]
                          have : (1#64 : BitVec 64) ≠ 0#64 := by decide
                          simp only [this, ite_false]; omega
                      rw [hzSignEq] at hir heqObj hnewObj
                      have hWf'' : BigNumRtWf rt st'' scr scrLimbs'' :=
                        bigNumRtWf_of_len hWf hBnd'' hlen''
                      have hMemFin : ∀ o ∈ objs, o ∈ objs' := by
                        by_cases hsm : -2 ^ 62 ≤ -z ∧ -z < 2 ^ 62
                        · rw [heqObj hsm]; exact fun _ ho => ho
                        · have ⟨newObj, _, _, hobjs'⟩ := hnewObj (by omega)
                          intro o ho; rw [hobjs']; exact List.mem_cons_of_mem _ ho
                      refine hPost p st'' scrLimbs'' objs' m5 hPres'' hRem'' hWf''
                        (fun _ => hir) (fun h9 => by simp at h9) hMemFin ?_
                      rw [bigNumRtInv_eq, hlen'']
                      framecalc using hm5
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        change m3 = m3 ∧ 1#64 -
                          ((BitVec.ofNat 64 (limbLenNat z.natAbs) <<< 1 |||
                            if z < 0 then 1#64 else 0#64) &&& 1#64) = _
                        rw [hnegEq]
                        refine ⟨rfl, ?_⟩
                        by_cases hneg : z < 0 <;> simp [hneg]
            · have hopBv : op = 9#64 := BitVec.eq_of_toNat_eq hop9
              subst hopBv
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hm3F : (rtC0Inv rt st ⋆ array64 scr scrLimbs'' ⋆ lcnfHeap objs ⋆
                      (cell64 (rt + 33672#64) scr ⋆
                        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)) m3 := by
                    framecalc using hm3
                  apply wp_call_of
                  apply hNatFromLimbs
                  dsimp only [vals, Arg.val]
                  erw [hnEq]
                  refine ⟨st, scrLimbs'', objs, _, ?_, ?_, hWf.1, ?_, hm3F,
                    fun p st'' objs' m5 hPres'' hRem'' hBnd'' hnr heqObj hnewObj hm5 => ?_⟩
                  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlen'''
                  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlenMax
                  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htrim, hval''N]
                    intro hbig
                    exact (hAlloc hzNz).2 (by rfl) hbig
                  · have hnNat : (BitVec.ofNat 64 (limbLenNat z.natAbs)).toNat =
                        limbLenNat z.natAbs := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    simp only [hnNat, hval''N] at hnr heqObj hnewObj
                    have hWf'' : BigNumRtWf rt st'' scr scrLimbs'' :=
                      bigNumRtWf_of_len hWf hBnd'' hlen''
                    have hMemFin : ∀ o ∈ objs, o ∈ objs' := by
                      by_cases hsm : z.natAbs < 2 ^ 63
                      · rw [heqObj hsm]; exact fun _ ho => ho
                      · have ⟨newObj, _, _, hobjs'⟩ := hnewObj (by omega)
                        intro o ho; rw [hobjs']; exact List.mem_cons_of_mem _ ho
                    refine hPost p st'' scrLimbs'' objs' m5 hPres'' hRem'' hWf''
                      (fun h3 => by simp at h3) (fun _ => hnr) hMemFin ?_
                    rw [bigNumRtInv_eq, hlen'']
                    framecalc using hm5

/-- `Γ`-parametric WP soundness proof for `lcnf_int_conv` against `lcnfIntConvSpec`. -/
public theorem lcnf_int_conv_wp (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hDecNat : Γ.Has "bn_dec_nat" bnDecNatSpec)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hIntLen : Γ.Has "bn_int_len" bnIntLenSpec)
    (hLoadInt : Γ.Has "bn_load_int" bnLoadIntSpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec) :
    ∀ xs m Q X, lcnfIntConvSpec xs m Q X → Func.wp Γ lcnf_int_conv.body xs m Q X := by
  intro xs m Q X hspec
  rcases xs with ⟨rt, op, a, ⟨⟩⟩
  dsimp only [lcnfIntConvSpec] at hspec
  rcases hspec with ⟨st, scr, scrLimbs, objs, R, hWf, hm, hbranch⟩
  by_cases h1 : op.toNat = 1
  · simp only [h1, ite_true] at hbranch
    rcases hbranch with ⟨aVal, ha, hAlloc, hPost⟩
    let zVal : Int := (aVal : Int)
    exact lcnfIntConv_op1_helper Γ hNatAlloc rt op a m Q X st scr scrLimbs objs aVal zVal
      ⟨by omega, Int.toNat_natCast _⟩ R h1 hWf ha hAlloc hm hPost
  · simp only [h1, ite_false] at hbranch
    by_cases h13 : op.toNat = 13
    · simp only [h13, ite_true] at hbranch
      exact lcnfIntConv_op13_helper Γ hNatAlloc rt op a m Q X st scr scrLimbs objs R h13 hWf
        hbranch.1 hm hbranch.2
    · simp only [h13, ite_false] at hbranch
      by_cases h16 : op.toNat = 16
      · simp only [h16, ite_true] at hbranch
        rcases hbranch with ⟨z, hz, hPost⟩
        exact lcnfIntConv_op16_helper Γ rt op a m Q X st scr scrLimbs objs z R h16 hWf hz hm
          hPost
      · simp only [h16, ite_false] at hbranch
        by_cases h2 : op.toNat = 2
        · simp only [h2, ite_true] at hbranch
          rcases hbranch with ⟨aVal, ha, hMax, hBigPre, hAlloc, hPost⟩
          let zNeg : Int := Int.negSucc aVal
          exact lcnfIntConv_op2_helper Γ hNatAlloc hDecNat hRequireScratch hIntFromLimbs hNatLen
            hAddOne rt op a m Q X st scr scrLimbs objs aVal zNeg ⟨Int.negSucc_lt_zero _, rfl⟩ R
            h2 hWf ha hMax hBigPre hAlloc hm hPost
        · simp only [h2, ite_false] at hbranch
          by_cases h3 : op.toNat = 3
          · simp only [h3, ite_true] at hbranch
            rcases hbranch with ⟨z, hz, hPre, hPost⟩
            refine lcnfIntConv_op39_helper Γ hRequireScratch hNatFromLimbs hIntFromLimbs hIntLen
              hLoadInt rt op a m Q X st scr scrLimbs objs z R (Or.inl h3) hWf hz
              (fun hnz => (hPre hnz).1)
              (fun hnz => ⟨fun _ => (hPre hnz).2, fun h9 => by simp [h3] at h9⟩)
              hm (fun res st' scrLimbs' objs' m' hp hr hw h3p _ hmemb hm' =>
                hPost res st' scrLimbs' objs' m' hp hr hw (h3p h3) hmemb hm')
          · simp only [h3, ite_false] at hbranch
            by_cases h9 : op.toNat = 9
            · simp only [h9, ite_true] at hbranch
              rcases hbranch with ⟨z, hz, hPre, hPost⟩
              refine lcnfIntConv_op39_helper Γ hRequireScratch hNatFromLimbs hIntFromLimbs hIntLen
                hLoadInt rt op a m Q X st scr scrLimbs objs z R (Or.inr h9) hWf hz
                (fun hnz => (hPre hnz).1)
                (fun hnz => ⟨fun h3' => by simp [h9] at h3', fun _ => (hPre hnz).2⟩)
                hm (fun res st' scrLimbs' objs' m' hp hr hw _ h9p hmemb hm' =>
                  hPost res st' scrLimbs' objs' m' hp hr hw (h9p h9) hmemb hm')
            · simp only [h9, ite_false] at hbranch

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
