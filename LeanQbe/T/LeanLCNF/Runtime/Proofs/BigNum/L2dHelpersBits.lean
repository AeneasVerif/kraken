/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_bits
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_bitwise
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_shl
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_shr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2dHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc Helper Proofs for `lcnf_nat_bits` (`Runtime.Proofs.BigNum.L2dHelpersBits`)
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

private theorem tonat_mask_eq (aVal : Nat) (b : BitVec 64)
    (hb0 : b.toNat ≠ 0) (hb64 : b.toNat < 64) :
    BitVec.ofNat 64 aVal &&& (1 : BitVec 64) <<< (b.toNat % 64) - 1 =
      BitVec.ofNat 64 (aVal % 2 ^ b.toNat) := by
  have hmask := ofNat64_mask_bits (BitVec.ofNat 64 aVal) b
  have hne : b ≠ 0#64 := by
    intro h; subst h; exact hb0 rfl
  have hbeq : (b == 0#64) = false := beq_false_of_ne hne
  have hnotle : ¬ (64#64 ≤ b) := by
    intro h
    have : 64 ≤ b.toNat := BitVec.le_def.mp h
    omega
  have hlt64 : ¬ 64 ≤ b.toNat := by omega
  rw [hbeq] at hmask
  simp only [Bool.false_eq_true, ↓reduceIte, hnotle, hb0, hlt64] at hmask
  have hmod : (BitVec.ofNat 64 aVal).toNat % 2 ^ b.toNat = aVal % 2 ^ b.toNat := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd aVal (Nat.pow_dvd_pow 2 (Nat.le_of_lt hb64))
  rw [Nat.mod_eq_of_lt hb64]
  change BitVec.ofNat 64 aVal &&& 1#64 <<< b.toNat - 1#64 = _
  rw [hmask, hmod]

public theorem lcnfNatBits_tonat_helper (Γ : Env) (rt op a b : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal : Nat) (R : Mem 64 → Prop)
    (hop : op.toNat = 13) (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost 13 aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_group (fun x m' => m' = m ∧ x.1 = BitVec.ofNat 64 aVal) ?_ ?_
        · intro Js ⟨lo, ⟨⟩⟩ m1 ⟨hm1, hlo⟩
          rw [hm1, show lo = BitVec.ofNat 64 aVal from hlo]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hb0 : b.toNat = 0 := by c0_bv_omega
                exact hPost 0#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _)
                  hWf ⟨rfl, by simp [hb0]⟩ hm
            · ftactic =>
                have hb0 : b.toNat ≠ 0 := by c0_bv_omega
                have hb64 : 64 ≤ b.toNat := by c0_bv_omega
                exact hPost (BitVec.ofNat 64 aVal) st scrLimbs objs m (preservesMeta_refl st)
                  (Nat.le_refl _) hWf ⟨rfl, by simp [hb0, hb64]⟩ hm
            · ftactic =>
                have hb0 : b.toNat ≠ 0 := by c0_bv_omega
                have hb64 : b.toNat < 64 := by c0_bv_omega
                rw [tonat_mask_eq aVal b hb0 hb64]
                exact hPost _ st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _)
                  hWf ⟨rfl, by simp [hb0, show ¬ 64 ≤ b.toNat by omega]⟩ hm
        · intro Js hJs
          by_cases hEven : a &&& 1#64 = 0#64
          · have hBig := natRep_big_of_even ha hEven
            dsimp only [natRep] at ha
            simp only [hBig, ↓reduceIte] at ha
            rcases ha with ⟨_, obj, hmem, haddr, hcanon⟩
            rcases hcanon with ⟨hwf, htag, _, hszEq, h1le, _, hlast, hval, _⟩
            have hszPos : 0 < obj.arrSize := by omega
            have hmHeap : (lcnfHeap objs ⋆ (bigNumRtInv rt st scr scrLimbs ⋆ R)) m := by
              framecalc using hm
            obtain ⟨idx, _, _, _, hltSz, hmeta, hmF⟩ :=
              mpz_focus_meta hmem haddr hwf htag hszEq.symm hszPos hlast hval hmHeap
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_group
                    (fun x m' => m' = m ∧ x.1 = BitVec.ofNat 64 aVal) ?_ ?_
                  · intro Js1 ⟨v, ⟨⟩⟩ m1 ⟨hm1, hv⟩
                    exact hJs (v, ()) m1 ⟨hm1, hv⟩
                  · intro Js1 hJs1
                    cases hlimbs : obj.limbs with
                    | nil =>
                        rw [hlimbs] at h1le
                        simp at h1le
                    | cons hd tl =>
                        replace hmF : (cell64 (a + 16#64) hd ⋆ array64 (a + 24#64) tl ⋆
                            cell64 (a + 8#64) obj.mpzMeta ⋆ cell64 a obj.header ⋆
                            (lcnfHeap (List.take idx objs) ⋆
                              lcnfHeap (List.drop (idx + 1) objs) ⋆
                              (bigNumRtInv rt st scr scrLimbs ⋆ R))) m := by
                          rw [hlimbs] at hmF
                          framecalc using hmF
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hhd : hd = BitVec.ofNat 64 aVal := by
                                rw [← hval, hlimbs, limbsVal_cons]
                                apply BitVec.eq_of_toNat_eq
                                simp [BitVec.toNat_ofNat]
                              exact ⟨rfl, hhd⟩
                          · ftactic =>
                              have hpos : 0 < (obj.mpzMeta >>> 32#64).toNat := by
                                rw [hmeta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltSz]
                                exact hszPos
                              have hzero : (obj.mpzMeta >>> 32#64).toNat = 0 := by c0_bv_omega
                              omega
          · have hSmall := natRep_small_of_odd ha hEven
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine ⟨rfl, ?_⟩
                  rw [hSmall.2]
                  exact natSmallEnc_ushiftRight1 hSmall.1

public theorem lcnfNatBits_ofnat_helper (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (rt op a b : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal : Nat) (R : Mem 64 → Prop)
    (hop : op.toNat = 14) (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : aVal = a.toNat) (hOk : 2 ^ 63 ≤ aVal → canAllocBytes st 24)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost 14 aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have haLt : aVal < 2 ^ 63 := by rw [ha]; c0_bv_omega
        have henc : a <<< OfNat.ofNat 1 ||| 1 = BitVec.ofNat 64 (2 * aVal + 1) := by
          change a <<< (1 : BitVec 64) ||| 1 = _
          rw [ha]; exact bv64_ofNat_small_enc (by rw [← ha]; exact haLt)
        rw [henc]
        have hrep : natRep (BitVec.ofNat 64 (2 * aVal + 1)) aVal objs := by
          dsimp only [natRep]; simp [haLt]
        exact hPost _ st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
          ⟨hrep, fun o ho => ho⟩ hm
    · ftactic =>
        have haGe : 2 ^ 63 ≤ aVal := by rw [ha]; c0_bv_omega
        have hcan : st.hasFree 24 ∨ 24 ≤ st.rem := hOk haGe
        have hBnd := hWf.1
        have h1max : BitVec.toNat (1 : BitVec 64) ≤ mpzMaxLimbs := by decide
        rw [bigNumRtInv_eq] at hm
        sym =>
          fcall hNatAlloc
          ftactic =>
            rename_i p st' m' hwf0 hpEven hPres hRem hBnd'
            let obj0 : LcnfObj :=
              { addr := p, rc := 1#32, csSz := 24, other := 0, tag := mpzTag,
                cap := 1, arrSize := 1, limbs := [0#64] }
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
                have hpkEq : pk = [a] := by rw [hpk]; rfl
                rw [hpkEq] at hmStore
                let newObj : LcnfObj := { obj0 with limbs := [a] }
                have hcanon : mpzNatCanon newObj aVal :=
                  mpzNatCanon_of_alloc1 p a aVal hwf0' ha.symm haGe
                have hrep : natRep p aVal (newObj :: objs) := by
                  dsimp only [natRep]
                  simp only [show ¬ aVal < 2 ^ 63 by omega, ↓reduceIte]
                  exact ⟨hpEven, newObj, List.mem_cons_self, rfl, hcanon⟩
                have hWf' : BigNumRtWf rt st' scr scrLimbs :=
                  ⟨hBnd', hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2⟩
                refine hPost p st' scrLimbs (newObj :: objs) _ hPres hRem hWf'
                  ⟨hrep, fun o ho => List.mem_cons_of_mem _ ho⟩ ?_
                rw [bigNumRtInv_eq, lcnfHeap_cons_eq,
                  lcnfObjMem_mpz_eq (rfl : newObj.tag = mpzTag)]
                have hhdr : newObj.header = obj0.header := rfl
                have hmeta : newObj.mpzMeta = obj0.mpzMeta := rfl
                rw [hhdr, hmeta]
                framecalc using hmStore

private theorem list_drop_len_sub_one {α : Type} (xs : List α) (hne : xs ≠ []) :
    xs.drop (xs.length - 1) = [xs.getLast hne] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
          have hne' : y :: ys ≠ [] := by simp
          simpa using ih hne'

private theorem log2_boxed_core (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (rt op a b : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (obj : LcnfObj) (idx aVal : Nat) (R : Mem 64 → Prop)
    (_hop13 : op ≠ 13#64) (_hop14 : op ≠ 14#64) (hop19 : op = 19#64)
    (hEven : a &&& 1#64 = 0#64)
    (hlt : idx < objs.length) (hobj : objs[idx] = obj)
    (haddr : obj.addr = a) (_hwf : obj.Wf) (htag : obj.tag = mpzTag)
    (hszEq : obj.arrSize = obj.limbs.length) (h1le : 1 ≤ obj.limbs.length)
    (hmax : obj.limbs.length ≤ mpzMaxLimbs) (hlast : obj.limbs.getLast! ≠ 0#64)
    (hval : limbsVal obj.limbs = aVal) (hltSz : obj.arrSize < 2 ^ 64)
    (hmeta : obj.mpzMeta >>> 32#64 = BitVec.ofNat 64 obj.arrSize)
    (hmF : (cell64 (a + 8#64) obj.mpzMeta ⋆ cell64 a obj.header ⋆
        array64 (a + 16#64) obj.limbs ⋆
        (lcnfHeap (List.take idx objs) ⋆ lcnfHeap (List.drop (idx + 1) objs) ⋆
          (bigNumRtInv rt st scr scrLimbs ⋆ R))) m)
    (hWf : BigNumRtWf rt st scr scrLimbs)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost 19 aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
  have hne : obj.limbs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast' : obj.limbs.getLast hne ≠ 0#64 := by
    rw [← list_getLast!_eq_getLast obj.limbs hne]; exact hlast
  have htrimLen : trimLenLoop obj.limbs (BitVec.ofNat 64 obj.arrSize).toNat =
      obj.limbs.length := by
    have htoNat : (BitVec.ofNat 64 obj.arrSize).toNat = obj.limbs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltSz, hszEq]
    rw [htoNat, ← limbLenNat_trimLenLoop (Nat.le_refl _), List.take_length]
    exact limbLenNat_eq_length_of_trimmed hne hlast
  have hsplit := array64_split2 (a + 16#64) obj.limbs (obj.limbs.length - 1) (by omega)
  rw [list_drop_len_sub_one obj.limbs hne] at hsplit
  have hptr : a + (2#64 + BitVec.ofNat 64 obj.limbs.length - 1#64) * 8#64 =
      a + 16#64 + BitVec.ofNat 64 (8 * (obj.limbs.length - 1)) := by
    have hstep1 : (2#64 + BitVec.ofNat 64 obj.limbs.length - 1#64) * 8#64 =
        16#64 + (BitVec.ofNat 64 obj.limbs.length - 1#64) * 8#64 := by bv_omega
    have hstep2 : (BitVec.ofNat 64 obj.limbs.length - 1#64) * 8#64 =
        BitVec.ofNat 64 (8 * (obj.limbs.length - 1)) := by
      have hsub : BitVec.ofNat 64 obj.limbs.length - 1#64 =
          BitVec.ofNat 64 (obj.limbs.length - 1) := by
        apply BitVec.eq_of_toNat_eq
        have hmpz : mpzMaxLimbs = 33554429 := rfl
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : obj.limbs.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : obj.limbs.length - 1 < 2 ^ 64)]
        omega
      rw [hsub]
      apply BitVec.eq_of_toNat_eq
      have hmpz : mpzMaxLimbs = 33554429 := rfl
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : obj.limbs.length - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (obj.limbs.length - 1) * 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * (obj.limbs.length - 1) < 2 ^ 64), Nat.mul_comm]
    rw [hstep1, hstep2]
    bv_omega
  sym =>
    fsteps_nogrp
    fcall hTrim
    fsteps_nogrp
    · ftactic =>
        have hmeta' : obj.mpzMeta >>> OfNat.ofNat 32 = BitVec.ofNat 64 obj.arrSize := hmeta
        have hnZero : BitVec.ofNat 64
            (trimLenLoop obj.limbs (obj.mpzMeta >>> OfNat.ofNat 32).toNat) = 0#64 := by
          c0_bv_omega
        rw [hmeta', htrimLen] at hnZero
        have hmpz : mpzMaxLimbs = 33554429 := rfl
        have := congrArg BitVec.toNat hnZero
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : obj.limbs.length < 2 ^ 64)] at this
        omega
    · ftactic =>
        replace hmF : (cell64 (a + 8#64) obj.mpzMeta ⋆ cell64 a obj.header ⋆
            array64 (a + 16#64) (List.take (obj.limbs.length - 1) obj.limbs) ⋆
            array64 (a + 16#64 + BitVec.ofNat 64 (8 * (obj.limbs.length - 1)))
              [obj.limbs.getLast hne] ⋆
            (lcnfHeap (List.take idx objs) ⋆ lcnfHeap (List.drop (idx + 1) objs) ⋆
              (bigNumRtInv rt st scr scrLimbs ⋆ R))) m := by
          rw [hsplit] at hmF
          framecalc using hmF
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmeta' : obj.mpzMeta >>> OfNat.ofNat 32 = BitVec.ofNat 64 obj.arrSize := hmeta
            rw [hmeta', htrimLen]
            have hclz := nat_clz_boxed_eq hne hlast' hval hmax
            have henc : natRep (BitVec.ofNat 64 (2 * aVal.log2 + 1)) aVal.log2 objs := by
              have hmpz : mpzMaxLimbs = 33554429 := rfl
              have hlog := limbsVal_log2 hne hlast'
              rw [hval] at hlog
              have hltLog : aVal.log2 < 2 ^ 63 := by omega
              dsimp only [natRep]; simp [hltLog]
            have hmF0 : (cell64 obj.addr obj.header ⋆ cell64 (obj.addr + 8#64) obj.mpzMeta ⋆
                array64 (obj.addr + 16#64) obj.limbs ⋆
                (lcnfHeap (List.take idx objs) ⋆ lcnfHeap (List.drop (idx + 1) objs) ⋆
                  (bigNumRtInv rt st scr scrLimbs ⋆ R))) m := by
              rw [haddr, hsplit]
              framecalc using hmF
            have hmR := lcnfHeap_mpz_restore hlt hobj htag hmF0
            have hmOrig : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m := by
              framecalc using hmR
            have hres : natRep
                (((BitVec.ofNat 64 obj.limbs.length * 64 - 1) -
                    (obj.limbs.getLast hne).clz) <<< OfNat.ofNat 1 ||| 1)
                aVal.log2 objs := by
              change natRep
                (((BitVec.ofNat 64 obj.limbs.length * 64#64 - 1#64) -
                    (obj.limbs.getLast hne).clz) <<< (1 : BitVec 64) ||| 1) _ _
              rw [hclz]
              exact henc
            exact hPost _ st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
              ⟨hres, rfl⟩ hmOrig

public theorem lcnfNatBits_log2_helper (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (rt op a b : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal : Nat) (R : Mem 64 → Prop)
    (hop : op.toNat = 19) (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost 19 aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  have hop13 : op ≠ 13#64 := fun h => by subst h; simp at hop
  have hop14 : op ≠ 14#64 := fun h => by subst h; simp at hop
  have hop19 : op = 19#64 := BitVec.eq_of_toNat_eq hop
  by_cases hEven : a &&& 1#64 = 0#64
  · have hBig := natRep_big_of_even ha hEven
    dsimp only [natRep] at ha
    simp only [hBig, ↓reduceIte] at ha
    rcases ha with ⟨_, obj, hmem, haddr, hcanon⟩
    rcases hcanon with ⟨hwf, htag, _, hszEq, h1le, hmax, hlast, hval, _⟩
    have hszPos : 0 < obj.arrSize := by omega
    have hmHeap : (lcnfHeap objs ⋆ (bigNumRtInv rt st scr scrLimbs ⋆ R)) m := by
      framecalc using hm
    obtain ⟨idx, hlt, hobj, _, hltSz, hmeta, hmF⟩ :=
      mpz_focus_meta hmem haddr hwf htag hszEq.symm hszPos hlast hval hmHeap
    exact log2_boxed_core Γ hTrim rt op a b m Q X st scr scrLimbs objs obj idx aVal R
      hop13 hop14 hop19 hEven hlt hobj haddr hwf htag hszEq h1le hmax hlast hval hltSz hmeta hmF
      hWf hPost
  · have hSmall := natRep_small_of_odd ha hEven
    dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have ha1 : a >>> (1 : BitVec 64) = BitVec.ofNat 64 aVal := by
            rw [hSmall.2]; exact natSmallEnc_ushiftRight1 hSmall.1
          have ha0 : aVal = 0 := by
            have h0 : a >>> OfNat.ofNat 1 = 0#64 := by assumption
            change a >>> (1 : BitVec 64) = 0#64 at h0
            rw [ha1] at h0
            have := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
            simpa using this
          have hrep : natRep 1#64 aVal.log2 objs := by
            rw [ha0]; dsimp only [natRep]; simp
          exact hPost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
            ⟨hrep, rfl⟩ hm
      · ftactic =>
          have ha1 : a >>> (1 : BitVec 64) = BitVec.ofNat 64 aVal := by
            rw [hSmall.2]; exact natSmallEnc_ushiftRight1 hSmall.1
          have haPos : 0 < aVal := Nat.pos_of_ne_zero fun h0 => by
            rw [h0] at ha1
            have : a >>> OfNat.ofNat 1 = 0#64 := ha1
            contradiction
          have hclz := nat_clz_small_eq (v := BitVec.ofNat 64 aVal)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact haPos)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hSmall.1)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hclz
          change _ = BitVec.ofNat 64 (2 * aVal.log2 + 1) at hclz
          have ha1' : a >>> OfNat.ofNat 1 = BitVec.ofNat 64 aVal := ha1
          rw [ha1']
          have hlogLt : aVal.log2 < 2 ^ 63 := by
            have := (Nat.log2_lt (by omega : aVal ≠ 0)).mpr hSmall.1
            omega
          have hrep : natRep (BitVec.ofNat 64 (2 * aVal.log2 + 1)) aVal.log2 objs := by
            dsimp only [natRep]; simp [hlogLt]
          have hres : natRep
              ((63 - (BitVec.ofNat 64 aVal).clz) <<< OfNat.ofNat 1 ||| 1) aVal.log2 objs := by
            change natRep ((63#64 - (BitVec.ofNat 64 aVal).clz) <<< (1 : BitVec 64) ||| 1) _ _
            rw [hclz]
            exact hrep
          exact hPost _ st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
            ⟨hres, rfl⟩ hm

private theorem shr_boxed_core (Γ : Env)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hLoadNat : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hShr : Γ.Has "bn_shr" bnShrSpec)
    (rt op a b : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (aVal bVal : Nat) (R : Mem 64 → Prop)
    (_hop : op.toNat = 9) (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs) (hb : natRep b bVal objs)
    (hEvenA : a &&& 1#64 = 0#64) (hOddB : b &&& 1#64 ≠ 0#64) (hbLt : bVal < 2 ^ 63)
    (hbEnc : b = BitVec.ofNat 64 (2 * bVal + 1))
    (hOk : (aVal < 2 ^ 63 ∨ 2 ^ 63 ≤ bVal ∨ limbLenNat aVal ≤ bVal / 64) ∨
      2 * limbLenNat aVal - bVal / 64 ≤ scrLimbs.length ∧
        (2 ^ 63 ≤ aVal >>> bVal → canAllocBytes st (16 + 8 * limbLenNat (aVal >>> bVal))))
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost 9 aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  have _haBig := natRep_big_of_even ha hEvenA
  have hnaMax : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep ha
  have hmpz : mpzMaxLimbs = 33554429 := rfl
  have hws : b >>> OfNat.ofNat 1 >>> OfNat.ofNat 6 = BitVec.ofNat 64 (bVal / 64) :=
    natSmallEnc_div64 hbLt hbEnc
  have hbs : b >>> OfNat.ofNat 1 &&& 63 = BitVec.ofNat 64 (bVal % 64) :=
    natSmallEnc_mod64 hbLt hbEnc
  have hdivMod : 64 * (bVal / 64) + bVal % 64 = bVal := by omega
  dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
  sym =>
    fsteps_nogrp
    fcall hNatLen
    ftactic =>
      refine wp_join_group (fun _ m' => m' = m ∧ limbLenNat aVal ≤ bVal / 64) ?_ ?_
      · rintro J ⟨⟩ m1 ⟨hm1, hle⟩
        rw [hm1, hws]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hzero : aVal >>> bVal = 0 := by
                rw [← hdivMod]
                exact nat_shr_eq_zero_of_limbLen_le hle
              have hrep : natRep 1#64 (aVal >>> bVal) objs := by
                rw [hzero]; dsimp only [natRep]; simp
              exact hPost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _)
                hWf ⟨bVal, hb, fun _ ho => ho, hrep⟩ hm
      · intro J hJ
        rw [hws, hbs]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hle : limbLenNat aVal ≤ bVal / 64 := by c0_bv_omega
              exact ⟨rfl, hle⟩
          · ftactic =>
              have hltWs : bVal / 64 < limbLenNat aVal := by c0_bv_omega
              have hOkCase : 2 * limbLenNat aVal - bVal / 64 ≤ scrLimbs.length ∧
                  (2 ^ 63 ≤ aVal >>> bVal →
                    canAllocBytes st (16 + 8 * limbLenNat (aVal >>> bVal))) := by
                rcases hOk with hfast | hok
                · exfalso; omega
                · exact hok
              have hneedLe : 2 * limbLenNat aVal - bVal / 64 ≤ scrLimbs.length := hOkCase.1
              have hneedEq : (2#64 * BitVec.ofNat 64 (limbLenNat aVal) -
                  BitVec.ofNat 64 (bVal / 64)).toNat = 2 * limbLenNat aVal - bVal / 64 := by
                simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
              rw [bigNumRtInv_eq] at hm
              have hscrNe : scr ≠ 0#64 := hWf.2.2.1
              have hscrBytes : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 scr.toInt)) = scr :=
                BitVec.ofInt_ofBytes_toBytes 64 8 rfl scr
              have hcapBytes : BitVec.ofInt 64
                  (Int.ofBytes (Int.toBytes 8 (BitVec.ofNat 64 scrLimbs.length).toInt)) =
                  BitVec.ofNat 64 scrLimbs.length :=
                BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
              have hcapToNat : (BitVec.ofNat 64 scrLimbs.length).toNat = scrLimbs.length := by
                have := array64_length_le_pow61 (a := scr) (xs := scrLimbs) (m := m)
                  (R := lcnfHeap objs ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)
                  (by framecalc using hm)
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              sym =>
                fcall hRequireScratch
                ftactic =>
                  have hsplit := array64_split2 scr scrLimbs (limbLenNat aVal) (by omega)
                  let xs1 := scrLimbs.take (limbLenNat aVal)
                  let xs2 := scrLimbs.drop (limbLenNat aVal)
                  have hlen1 : xs1.length = limbLenNat aVal := by
                    simp [xs1]; omega
                  have hlen2 : xs2.length = scrLimbs.length - limbLenNat aVal := by simp [xs2]
                  replace hm : (lcnfHeap objs ⋆ array64 scr xs1 ⋆
                      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                        array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) xs2 ⋆ R)) m := by
                    rw [hsplit] at hm
                    framecalc using hm
                  sym =>
                    fcall hLoadNat
                    fsteps_nogrp
                    ftactic =>
                      rename_i xs1' m1 hxs1Len hloadVal _
                      have hptr : scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal) =
                          scr + BitVec.ofNat 64 (8 * limbLenNat aVal) :=
                        bv64_add_8_mul scr (limbLenNat aVal)
                      replace hm : (array64 scr xs1' ⋆
                          array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2 ⋆
                          (lcnfHeap objs ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)) m1 := by
                        rw [hptr]
                        framecalc using hm
                      sym =>
                        fcall hShr
                        fsteps_nogrp
                        ftactic =>
                          rename_i xs2' m2 hxs2Len htnLe hshrVal
                          have hnaToNat : (BitVec.ofNat 64 (limbLenNat aVal)).toNat =
                              limbLenNat aVal := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          have hvalShr : limbsVal (List.take
                              (BitVec.ofNat 64 (limbLenNat aVal)).toNat xs1') >>>
                              (64 * (BitVec.ofNat 64 (bVal / 64)).toNat +
                                (BitVec.ofNat 64 (bVal % 64)).toNat) = aVal >>> bVal := by
                            rw [hnaToNat, hloadVal, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hdivMod]
                          have htnMax : limbLenNat (aVal >>> bVal) ≤ mpzMaxLimbs := by
                            have := limbLenNat_shr_le aVal (bVal / 64) (bVal % 64)
                            rw [hdivMod] at this; omega
                          have hvalFrom : limbsVal (List.take (BitVec.ofNat 64 (limbLenNat
                              (limbsVal (List.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat xs1')
                                >>> (64 * (BitVec.ofNat 64 (bVal / 64)).toNat +
                                  (BitVec.ofNat 64 (bVal % 64)).toNat)))).toNat xs2') =
                              aVal >>> bVal := by
                            rw [hvalShr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            rw [hvalShr] at hshrVal
                            exact hshrVal
                          have hcanAlloc : 2 ^ 63 ≤ aVal >>> bVal →
                              st.hasFree (16 + 8 * limbLenNat (aVal >>> bVal)) ∨
                              16 + 8 * limbLenNat (aVal >>> bVal) ≤ st.rem :=
                            hOkCase.2
                          have h8 : (8#64 : BitVec 64) = 8 := rfl
                          replace hm : (rtC0Inv rt st ⋆
                              array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2' ⋆
                              lcnfHeap objs ⋆
                              (array64 scr xs1' ⋆ cell64 (rt + 33672#64) scr ⋆
                                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                                R)) m2 := by
                            framecalc using hm
                          rw [h8] at hm
                          dsimp only
                          rw [hvalShr]
                          dsimp only [wp]
                          refine ⟨Q, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
                          apply hNatFromLimbs
                          dsimp only [vals, Arg.val]
                          refine ⟨st, xs2', objs,
                            (array64 scr xs1' ⋆ cell64 (rt + 33672#64) scr ⋆
                              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R),
                            ?_, ?_, hWf.1, ?_, hm, ?_⟩
                          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            rw [hvalShr] at htnLe
                            exact hxs2Len.symm ▸ htnLe
                          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            exact htnMax
                          · intro hge
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hge ⊢
                            rw [hvalShr] at hshrVal
                            rw [hshrVal] at hge
                            have hlenTake : limbLenNat (aVal >>> bVal) ≤ xs2'.length := by
                              rw [hxs2Len]; rw [hvalShr] at htnLe; exact htnLe
                            have htl := trimLenLoop_eq_limbLenNat xs2' (aVal >>> bVal)
                              hshrVal hlenTake
                            rw [htl]
                            exact hcanAlloc hge
                          · intro res st' objs' m' hPres hRem hBnd' hrepRes hSmallEq hNew hm'
                            rw [BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega)] at hrepRes hSmallEq hNew
                            rw [hvalShr] at hshrVal
                            rw [hshrVal] at hrepRes hSmallEq hNew
                            have hlenJoin : (xs1' ++ xs2').length = scrLimbs.length := by
                              simp [hxs1Len, hxs2Len, hlen1, hlen2]; omega
                            have hjoin : (array64 scr xs1' ⋆
                                array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2') =
                                array64 scr (xs1' ++ xs2') := by
                              rw [hptr, ← hlen1, ← hxs1Len]
                              exact l2d_array64_append scr xs1' xs2'
                            have hsubObjs : ∀ o ∈ objs, o ∈ objs' := by
                              by_cases hsmallRes : aVal >>> bVal < 2 ^ 63
                              · intro o ho; rw [hSmallEq hsmallRes]; exact ho
                              · rcases hNew (by omega) with ⟨newObj, _, _, hcons⟩
                                intro o ho; rw [hcons]; exact List.mem_cons_of_mem _ ho
                            have hWf' := bigNumRtWf_of_len hWf hBnd' hlenJoin
                            refine hPost res st' (xs1' ++ xs2') objs' m' hPres hRem hWf'
                              ⟨bVal, hb, hsubObjs, hrepRes⟩ ?_
                            rw [bigNumRtInv_eq, hlenJoin, ← hjoin, h8]
                            framecalc using hm'

public theorem lcnfNatBits_shr_helper (Γ : Env)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hLoadNat : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hShr : Γ.Has "bn_shr" bnShrSpec)
    (rt op a b : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal : Nat) (R : Mem 64 → Prop)
    (hop : op.toNat = 9) (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs) (hOk : natBitsOk 9 aVal b objs scrLimbs.length st)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost 9 aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  dsimp only [natBitsOk] at hOk
  rcases hOk with ⟨bVal, hb, hOk⟩
  by_cases haEven : a &&& 1#64 = 0#64
  · by_cases hbEven : b &&& 1#64 = 0#64
    · have hBigB := natRep_big_of_even hb hbEven
      have hzero := natRep_shr_ge_pow63_zero ha (bVal := bVal) (by omega)
      dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
      sym =>
        fsteps_nogrp
        ftactic =>
          have hrep : natRep 1#64 (aVal >>> bVal) objs := by
            rw [hzero]; dsimp only [natRep]; simp
          exact hPost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
            ⟨bVal, hb, fun _ ho => ho, hrep⟩ hm
    · have hSmallB := natRep_small_of_odd hb hbEven
      exact shr_boxed_core Γ hRequireScratch hNatFromLimbs hNatLen hLoadNat hShr
        rt op a b m Q X st scr scrLimbs objs aVal bVal R hop hWf ha hb haEven hbEven
        hSmallB.1 hSmallB.2 hOk hm hPost
  · have hSmallA := natRep_small_of_odd ha haEven
    by_cases hbEven : b &&& 1#64 = 0#64
    · have hBigB := natRep_big_of_even hb hbEven
      have hzero := natRep_shr_ge_pow63_zero ha (bVal := bVal) (by omega)
      dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
      sym =>
        fsteps_nogrp
        ftactic =>
          have hrep : natRep 1#64 (aVal >>> bVal) objs := by
            rw [hzero]; dsimp only [natRep]; simp
          exact hPost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
            ⟨bVal, hb, fun _ ho => ho, hrep⟩ hm
    · have hSmallB := natRep_small_of_odd hb hbEven
      have hb1 : b >>> (1 : BitVec 64) = BitVec.ofNat 64 bVal := by
        rw [hSmallB.2]; exact natSmallEnc_ushiftRight1 hSmallB.1
      dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hb64 : 64 ≤ bVal := by
              have hge : 64#64 ≤ b >>> (1 : BitVec 64) := by c0_bv_omega
              rw [hb1] at hge
              have := BitVec.le_def.mp hge
              simp only [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : bVal < 2 ^ 64)] at this
              omega
            have hltPow : aVal < 2 ^ bVal :=
              Nat.lt_of_lt_of_le hSmallA.1 (Nat.pow_le_pow_right (by omega) (by omega))
            have hzero : aVal >>> bVal = 0 := by
              rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hltPow
            have hrep : natRep 1#64 (aVal >>> bVal) objs := by
              rw [hzero]; dsimp only [natRep]; simp
            exact hPost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
              ⟨bVal, hb, fun _ ho => ho, hrep⟩ hm
        · ftactic =>
            have hbLt64 : bVal < 64 := by
              have hnotge : ¬ 64#64 ≤ b >>> (1 : BitVec 64) := by c0_bv_omega
              rw [hb1] at hnotge
              exact Nat.lt_of_not_ge fun h => hnotge (BitVec.le_def.mpr (by
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bVal < 2 ^ 64)]
                omega))
            have henc := natSmallEnc_shr_small hSmallA.1 hSmallA.2 hbLt64 hSmallB.2
            have hbMod64 : (b >>> OfNat.ofNat 1).toNat % 64 = (b >>> (1 : BitVec 64)).toNat := by
              have hb1' : (b >>> OfNat.ofNat 1).toNat = bVal := by
                change (b >>> (1 : BitVec 64)).toNat = bVal
                rw [hb1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bVal < 2 ^ 64)]
              change _ = (b >>> OfNat.ofNat 1).toNat
              rw [hb1', Nat.mod_eq_of_lt hbLt64]
            have hres : natRep
                (a >>> OfNat.ofNat 1 >>> ((b >>> OfNat.ofNat 1).toNat % 64) <<<
                  OfNat.ofNat 1 ||| 1)
                (aVal >>> bVal) objs := by
              rw [hbMod64]
              change natRep
                (((a >>> (1 : BitVec 64)) >>> (b >>> (1 : BitVec 64))) <<< (1 : BitVec 64) ||| 1)
                _ _
              rw [henc]
              have hshrLt : aVal >>> bVal < 2 ^ 63 :=
                Nat.lt_of_le_of_lt (Nat.shiftRight_le aVal bVal) hSmallA.1
              dsimp only [natRep]; simp [hshrLt]
            exact hPost _ st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
              ⟨bVal, hb, fun _ ho => ho, hres⟩ hm

private theorem shl_boxed_core (Γ : Env)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hLoadNat : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hShl : Γ.Has "bn_shl" bnShlSpec)
    (rt op a b : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal bVal : Nat) (R : Mem 64 → Prop)
    (_hop : op.toNat = 15) (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs) (hb : natRep b bVal objs)
    (haPos : 0 < aVal) (hOddB : b &&& 1#64 ≠ 0#64) (hbLt : bVal < 2 ^ 63)
    (hbEnc : b = BitVec.ofNat 64 (2 * bVal + 1))
    (hsumMax : limbLenNat aVal + bVal / 64 + 1 ≤ mpzMaxLimbs)
    (hscrLe : 2 * limbLenNat aVal + bVal / 64 + 1 ≤ scrLimbs.length)
    (hcanAlloc : 2 ^ 63 ≤ aVal <<< bVal →
      canAllocBytes st (16 + 8 * limbLenNat (aVal <<< bVal)))
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost 15 aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  have hnaMax : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep ha
  have hnaPos : 0 < limbLenNat aVal := Nat.pos_of_ne_zero fun h0 => by
    have hlt : aVal < 2 ^ (64 * limbLenNat aVal) := limbLenNat_lt_pow
    rw [h0] at hlt; simp at hlt; omega
  have hmpz : mpzMaxLimbs = 33554429 := rfl
  have hnaNe0 : BitVec.ofNat 64 (limbLenNat aVal) ≠ 0#64 := by
    intro h0
    have h1 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hws : b >>> OfNat.ofNat 1 >>> OfNat.ofNat 6 = BitVec.ofNat 64 (bVal / 64) :=
    natSmallEnc_div64 hbLt hbEnc
  have hbs : b >>> OfNat.ofNat 1 &&& 63 = BitVec.ofNat 64 (bVal % 64) :=
    natSmallEnc_mod64 hbLt hbEnc
  have hdivMod : 64 * (bVal / 64) + bVal % 64 = bVal := by omega
  dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
  sym =>
    fsteps_nogrp
    fcall hNatLen
    fsteps_nogrp
    ftactic =>
      rw [hws, hbs]
      apply wp_join_group (P := fun (_ : PUnit) m1 => m1 = m ∧ False)
      · intro _ _ _ ⟨_, hf⟩
        exact hf.elim
      · intro J hJ
        dsimp only
        have hsumLt : (BitVec.ofNat 64 (limbLenNat aVal) +
            BitVec.ofNat 64 (bVal / 64) + 1).toNat ≤ 33554429 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : limbLenNat aVal < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bVal / 64 < 2 ^ 64),
            show (1 : BitVec 64).toNat = 1 by decide]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        sym =>
          fsteps_nogrp
          ftactic =>
              have hneedEq : (2#64 * BitVec.ofNat 64 (limbLenNat aVal) +
                  BitVec.ofNat 64 (bVal / 64) + 1#64).toNat =
                  2 * limbLenNat aVal + bVal / 64 + 1 := by
                simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                have h1 : 2 % 2 ^ 64 * (limbLenNat aVal % 2 ^ 64) % 2 ^ 64 =
                    2 * limbLenNat aVal := by
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]
                rw [h1, Nat.mod_eq_of_lt (by omega : bVal / 64 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 2 * limbLenNat aVal + bVal / 64 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 2 * limbLenNat aVal + bVal / 64 + 1 < 2 ^ 64)]
              rw [bigNumRtInv_eq] at hm
              have hscrNe : scr ≠ 0#64 := hWf.2.2.1
              have hscrBytes : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 scr.toInt)) = scr :=
                BitVec.ofInt_ofBytes_toBytes 64 8 rfl scr
              have hcapBytes : BitVec.ofInt 64
                  (Int.ofBytes (Int.toBytes 8 (BitVec.ofNat 64 scrLimbs.length).toInt)) =
                  BitVec.ofNat 64 scrLimbs.length :=
                BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
              have hcapToNat : (BitVec.ofNat 64 scrLimbs.length).toNat = scrLimbs.length := by
                have := array64_length_le_pow61 (a := scr) (xs := scrLimbs) (m := m)
                  (R := lcnfHeap objs ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)
                  (by framecalc using hm)
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              sym =>
                fcall hRequireScratch
                ftactic =>
                  have hsplit := array64_split2 scr scrLimbs (limbLenNat aVal) (by omega)
                  let xs1 := scrLimbs.take (limbLenNat aVal)
                  let xs2 := scrLimbs.drop (limbLenNat aVal)
                  have hlen1 : xs1.length = limbLenNat aVal := by
                    simp only [xs1, List.length_take]; omega
                  have hlen2 : xs2.length = scrLimbs.length - limbLenNat aVal := by
                    simp [xs2, List.length_drop]
                  replace hm : (lcnfHeap objs ⋆ array64 scr xs1 ⋆
                      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                        array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) xs2 ⋆ R)) m := by
                    rw [hsplit] at hm
                    framecalc using hm
                  sym =>
                    fcall hLoadNat
                    fsteps_nogrp
                    ftactic =>
                      rename_i xs1' m1 hxs1Len hloadVal _
                      have hptr : scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal) =
                          scr + BitVec.ofNat 64 (8 * limbLenNat aVal) :=
                        bv64_add_8_mul scr (limbLenNat aVal)
                      replace hm : (array64 scr xs1' ⋆
                          array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2 ⋆
                          (lcnfHeap objs ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                            R)) m1 := by
                        rw [hptr]
                        framecalc using hm
                      sym =>
                        fcall hShl
                        fsteps_nogrp
                        ftactic =>
                          rename_i xs2' m2 hxs2Len htnLe hshlVal
                          have hnaToNat : (BitVec.ofNat 64 (limbLenNat aVal)).toNat =
                              limbLenNat aVal := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          have hvalShl : limbsVal (List.take
                              (BitVec.ofNat 64 (limbLenNat aVal)).toNat xs1') <<<
                              (64 * (BitVec.ofNat 64 (bVal / 64)).toNat +
                                (BitVec.ofNat 64 (bVal % 64)).toNat) = aVal <<< bVal := by
                            rw [hnaToNat, hloadVal, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hdivMod]
                          have htnMax : limbLenNat (aVal <<< bVal) ≤ mpzMaxLimbs := by
                            have := limbLenNat_shl_le haPos (bVal := bVal); omega
                          have hcanAlloc' : 2 ^ 63 ≤ aVal <<< bVal →
                              st.hasFree (16 + 8 * limbLenNat (aVal <<< bVal)) ∨
                              16 + 8 * limbLenNat (aVal <<< bVal) ≤ st.rem :=
                            hcanAlloc
                          have h8 : (8#64 : BitVec 64) = 8 := rfl
                          replace hm : (rtC0Inv rt st ⋆
                              array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2' ⋆
                              lcnfHeap objs ⋆
                              (array64 scr xs1' ⋆ cell64 (rt + 33672#64) scr ⋆
                                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                                R)) m2 := by
                            framecalc using hm
                          rw [h8] at hm
                          dsimp only
                          rw [hvalShl]
                          dsimp only [wp]
                          refine ⟨Q, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
                          apply hNatFromLimbs
                          dsimp only [vals, Arg.val]
                          refine ⟨st, xs2', objs,
                            (array64 scr xs1' ⋆ cell64 (rt + 33672#64) scr ⋆
                              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R),
                            ?_, ?_, hWf.1, ?_, hm, ?_⟩
                          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            rw [hvalShl] at htnLe
                            exact hxs2Len.symm ▸ htnLe
                          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            exact htnMax
                          · intro hge
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hge ⊢
                            rw [hvalShl] at hshlVal
                            rw [hshlVal] at hge
                            have hlenTake : limbLenNat (aVal <<< bVal) ≤ xs2'.length := by
                              rw [hxs2Len]; rw [hvalShl] at htnLe; exact htnLe
                            have htl := trimLenLoop_eq_limbLenNat xs2' (aVal <<< bVal)
                              hshlVal hlenTake
                            rw [htl]
                            exact hcanAlloc' hge
                          · intro res st' objs' m' hPres hRem hBnd' hrepRes hSmallEq hNew hm'
                            rw [BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega)] at hrepRes hSmallEq hNew
                            rw [hvalShl] at hshlVal
                            rw [hshlVal] at hrepRes hSmallEq hNew
                            have hlenJoin : (xs1' ++ xs2').length = scrLimbs.length := by
                              simp [hxs1Len, hxs2Len, hlen1, hlen2]; omega
                            have hjoin : (array64 scr xs1' ⋆
                                array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2') =
                                array64 scr (xs1' ++ xs2') := by
                              rw [hptr, ← hlen1, ← hxs1Len]
                              exact l2d_array64_append scr xs1' xs2'
                            have hsubObjs : ∀ o ∈ objs, o ∈ objs' := by
                              by_cases hsmallRes : aVal <<< bVal < 2 ^ 63
                              · intro o ho; rw [hSmallEq hsmallRes]; exact ho
                              · rcases hNew (by omega) with ⟨newObj, _, _, hcons⟩
                                intro o ho; rw [hcons]; exact List.mem_cons_of_mem _ ho
                            have hWf' := bigNumRtWf_of_len hWf hBnd' hlenJoin
                            refine hPost res st' (xs1' ++ xs2') objs' m' hPres hRem hWf'
                              ⟨bVal, hb, hsubObjs, hrepRes⟩ ?_
                            rw [bigNumRtInv_eq, hlenJoin, ← hjoin, h8]
                            framecalc using hm'

public theorem lcnfNatBits_shl_helper (Γ : Env)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hLoadNat : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hShl : Γ.Has "bn_shl" bnShlSpec)
    (rt op a b : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal : Nat) (R : Mem 64 → Prop)
    (hop : op.toNat = 15) (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs) (hOk : natBitsOk 15 aVal b objs scrLimbs.length st)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost 15 aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  dsimp only [natBitsOk] at hOk
  rcases hOk with ⟨bVal, hb, hOk⟩
  by_cases ha0 : aVal = 0
  · have hlen0 : limbLenNat aVal = 0 := by rw [ha0, limbLenNat_zero]
    dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
    sym =>
      fsteps_nogrp
      fcall hNatLen
      fsteps_nogrp
      ftactic =>
        have hshl0 : aVal <<< bVal = 0 := by rw [ha0]; simp
        have hrep : natRep 1#64 (aVal <<< bVal) objs := by
          rw [hshl0]; dsimp only [natRep]; simp
        exact hPost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
          ⟨bVal, hb, fun _ ho => ho, hrep⟩ hm
  · have haPos : 0 < aVal := Nat.pos_of_ne_zero ha0
    rcases hOk with h0 | ⟨hbLt, hsumMax, hscrLe, hcanAlloc⟩
    · exact absurd h0 ha0
    · by_cases hbEven : b &&& 1#64 = 0#64
      · have := natRep_big_of_even hb hbEven; omega
      · have hSmallB := natRep_small_of_odd hb hbEven
        exact shl_boxed_core Γ hRequireScratch hNatFromLimbs hNatLen hLoadNat hShl
          rt op a b m Q X st scr scrLimbs objs aVal bVal R hop hWf ha hb haPos hbEven
          hSmallB.1 hSmallB.2 hsumMax hscrLe hcanAlloc hm hPost

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
