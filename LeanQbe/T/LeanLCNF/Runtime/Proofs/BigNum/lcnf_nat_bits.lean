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
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2dHelpersBits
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
# WP Soundness Proof for `lcnf_nat_bits` (`Runtime.Proofs.BigNum.lcnf_nat_bits`)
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

private theorem lcnfNatBits_bw_helper (Γ : Env)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hLoadNat : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseSpec)
    (rt op a b : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal : Nat) (R : Mem 64 → Prop)
    (hop : op.toNat = 10 ∨ op.toNat = 11 ∨ op.toNat = 12)
    (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs) (hOk : natBitsOk op.toNat aVal b objs scrLimbs.length st)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost op.toNat aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  have hopNe : op ≠ 13#64 ∧ op ≠ 14#64 ∧ op ≠ 19#64 ∧ op ≠ 9#64 ∧ op ≠ 15#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      (have hv := congrArg BitVec.toNat h
       simp [BitVec.toNat_ofNat] at hv
       rcases hop with hop' | hop' | hop' <;> omega)
  let resVal (bVal : Nat) : Nat :=
    if op.toNat = 10 then aVal.land bVal else if op.toNat = 11 then aVal.lor bVal else
      aVal.xor bVal
  dsimp only [natBitsOk] at hOk
  have hOk' : ∃ bVal, natRep b bVal objs ∧
      limbLenNat aVal + limbLenNat bVal + max (limbLenNat aVal) (limbLenNat bVal) + 1 ≤
        scrLimbs.length ∧
      (2 ^ 63 ≤ resVal bVal → canAllocBytes st (16 + 8 * limbLenNat (resVal bVal))) := by
    rcases hop with h | h | h <;> rw [h] at hOk <;> simpa [resVal, h] using hOk
  rcases hOk' with ⟨bVal, hb, hscrLe, hcanAlloc⟩
  have hnaMax : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep ha
  have hnbMax : limbLenNat bVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep hb
  have hmpz : mpzMaxLimbs = 33554429 := rfl
  have hbwOp : op - 10 = 0#64 ∨ op - 10 = 1#64 ∨ op - 10 = 2#64 := by
    rcases hop with h | h | h
    · left; have hOp : op = 10#64 := BitVec.eq_of_toNat_eq h; rw [hOp]; decide
    · right; left; have hOp : op = 11#64 := BitVec.eq_of_toNat_eq h; rw [hOp]; decide
    · right; right; have hOp : op = 12#64 := BitVec.eq_of_toNat_eq h; rw [hOp]; decide
  have hresEq : (if op - 10 = 0#64 then aVal.land bVal
      else if op - 10 = 1#64 then aVal.lor bVal else aVal.xor bVal) = resVal bVal := by
    rcases hop with h | h | h
    · have hOp : op = 10#64 := BitVec.eq_of_toNat_eq h
      simp [resVal, hOp]
    · have hOp : op = 11#64 := BitVec.eq_of_toNat_eq h
      simp [resVal, hOp]
    · have hOp : op = 12#64 := BitVec.eq_of_toNat_eq h
      simp [resVal, hOp]
  have htnMax : limbLenNat (resVal bVal) ≤ mpzMaxLimbs := by
    rcases hop with h | h | h
    · have h10 : resVal bVal = aVal.land bVal := by simp [resVal, h]
      rw [h10]; have := limbLenNat_land_le aVal bVal; omega
    · have h11 : resVal bVal = aVal.lor bVal := by simp [resVal, h]
      rw [h11]; have := limbLenNat_lor_le aVal bVal; omega
    · have h12 : resVal bVal = aVal.xor bVal := by simp [resVal, h]
      rw [h12]; have := limbLenNat_xor_le aVal bVal; omega
  dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
  sym =>
    fsteps_nogrp
    fcall hNatLen
    fsteps_nogrp
    fcall hNatLen
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (P := fun (_ : PUnit) m1 => m1 = m ∧ False)
      · intro _ _ _ ⟨_, hf⟩
        exact hf.elim
      · intro _ _
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_join_group (P := fun (mx : BitVec 64 × PUnit) m1 =>
              m1 = m ∧ mx.1 = BitVec.ofNat 64 (max (limbLenNat aVal) (limbLenNat bVal)))
            · rintro _ ⟨mx, ⟨⟩⟩ m1 ⟨hmEq, hmx⟩
              rw [hmEq]
              dsimp only at hmx
              subst hmx
              have hneedEq : (BitVec.ofNat 64 (limbLenNat aVal) +
                  BitVec.ofNat 64 (limbLenNat bVal) +
                  BitVec.ofNat 64 (max (limbLenNat aVal) (limbLenNat bVal)) + 1).toNat =
                  limbLenNat aVal + limbLenNat bVal +
                    max (limbLenNat aVal) (limbLenNat bVal) + 1 := by
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (1 : BitVec 64).toNat = 1 by decide]
                rw [Nat.mod_eq_of_lt (by omega : limbLenNat aVal < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : limbLenNat bVal < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega :
                    max (limbLenNat aVal) (limbLenNat bVal) < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : limbLenNat aVal + limbLenNat bVal < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : limbLenNat aVal + limbLenNat bVal +
                    max (limbLenNat aVal) (limbLenNat bVal) < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : limbLenNat aVal + limbLenNat bVal +
                    max (limbLenNat aVal) (limbLenNat bVal) + 1 < 2 ^ 64)]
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
                fsteps_nogrp
                fcall hRequireScratch
                ftactic =>
                  have hsplit := array64_split3 scr scrLimbs
                    (limbLenNat aVal) (limbLenNat bVal) (by omega)
                  let xs1 := scrLimbs.take (limbLenNat aVal)
                  let xs2 := (scrLimbs.drop (limbLenNat aVal)).take (limbLenNat bVal)
                  let xs3 := scrLimbs.drop (limbLenNat aVal + limbLenNat bVal)
                  have hlen1 : xs1.length = limbLenNat aVal := by
                    simp only [xs1, List.length_take]; omega
                  have hlen2 : xs2.length = limbLenNat bVal := by
                    simp only [xs2, List.length_take, List.length_drop]; omega
                  have hlen3 : xs3.length =
                      scrLimbs.length - (limbLenNat aVal + limbLenNat bVal) := by
                    simp only [xs3, List.length_drop]
                  replace hm : (lcnfHeap objs ⋆ array64 scr xs1 ⋆
                      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                        array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) xs2 ⋆
                        array64 (scr + BitVec.ofNat 64
                          (8 * (limbLenNat aVal + limbLenNat bVal))) xs3 ⋆ R)) m := by
                    rw [hsplit] at hm
                    framecalc using hm
                  sym =>
                    fsteps_nogrp
                    fcall hLoadNat
                    fsteps_nogrp
                    ftactic =>
                      rename_i xs1' m1 hxs1Len hloadValA _
                      have hptr2 : scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal) =
                          scr + BitVec.ofNat 64 (8 * limbLenNat aVal) :=
                        bv64_add_8_mul scr (limbLenNat aVal)
                      have h8 : (8#64 : BitVec 64) = 8 := rfl
                      replace hm : (lcnfHeap objs ⋆
                          array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2 ⋆
                          (array64 scr xs1' ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                            array64 (scr + BitVec.ofNat 64
                              (8 * (limbLenNat aVal + limbLenNat bVal))) xs3 ⋆ R)) m1 := by
                        rw [hptr2]
                        framecalc using hm
                      sym =>
                        fcall hLoadNat
                        fsteps_nogrp
                        ftactic =>
                          rename_i xs2' m2 hxs2Len hloadValB _
                          have hptr3 : scr + 8#64 * (BitVec.ofNat 64 (limbLenNat aVal) +
                              BitVec.ofNat 64 (limbLenNat bVal)) =
                              scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal)) := by
                            have hsum : BitVec.ofNat 64 (limbLenNat aVal) +
                                BitVec.ofNat 64 (limbLenNat bVal) =
                                BitVec.ofNat 64 (limbLenNat aVal + limbLenNat bVal) := by
                              apply BitVec.eq_of_toNat_eq
                              simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                                Nat.add_mod_mod, Nat.mod_add_mod]
                            rw [hsum]
                            exact bv64_add_8_mul scr (limbLenNat aVal + limbLenNat bVal)
                          replace hm : (array64 scr xs1' ⋆
                              array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2' ⋆
                              array64 (scr + 8#64 * (BitVec.ofNat 64 (limbLenNat aVal) +
                                BitVec.ofNat 64 (limbLenNat bVal))) xs3 ⋆
                              (lcnfHeap objs ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                                R)) m2 := by
                            rw [hptr3]
                            framecalc using hm
                          rw [h8] at hm
                          dsimp only
                          dsimp only [wp]
                          refine ⟨_, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
                          apply hBitwise
                          dsimp only [vals, Arg.val]
                          refine ⟨xs1', xs2', xs3,
                            (lcnfHeap objs ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R),
                            hbwOp, ?_, ?_, ?_, hm, ?_⟩
                          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            by_cases h0 : op - 10 = 0#64 <;>
                              simp only [h0, ite_true, ite_false] <;> omega
                          · intro xs3' m3 hxs3Len htnLe hbwVal hm3
                            have hnaToNat : (BitVec.ofNat 64 (limbLenNat aVal)).toNat =
                                limbLenNat aVal := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            have hnbToNat : (BitVec.ofNat 64 (limbLenNat bVal)).toNat =
                                limbLenNat bVal := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            have hvalBw : (if op - 10 = 0#64 then
                                  (limbsVal (List.take
                                    (BitVec.ofNat 64 (limbLenNat aVal)).toNat xs1')).land
                                    (limbsVal (List.take
                                      (BitVec.ofNat 64 (limbLenNat bVal)).toNat xs2'))
                                else if op - 10 = 1#64 then
                                  (limbsVal (List.take
                                    (BitVec.ofNat 64 (limbLenNat aVal)).toNat xs1')).lor
                                    (limbsVal (List.take
                                      (BitVec.ofNat 64 (limbLenNat bVal)).toNat xs2'))
                                else
                                  (limbsVal (List.take
                                    (BitVec.ofNat 64 (limbLenNat aVal)).toNat xs1')).xor
                                    (limbsVal (List.take
                                      (BitVec.ofNat 64 (limbLenNat bVal)).toNat xs2'))) =
                                resVal bVal := by
                              rw [hnaToNat, hnbToNat, hloadValA, hloadValB]
                              exact hresEq
                            have hcanAlloc' : 2 ^ 63 ≤ resVal bVal →
                                st.hasFree (16 + 8 * limbLenNat (resVal bVal)) ∨
                                16 + 8 * limbLenNat (resVal bVal) ≤ st.rem :=
                              hcanAlloc
                            have hm3' : (rtC0Inv rt st ⋆
                                array64 (scr + 8 * (BitVec.ofNat 64 (limbLenNat aVal) +
                                  BitVec.ofNat 64 (limbLenNat bVal))) xs3' ⋆
                                lcnfHeap objs ⋆
                                (array64 scr xs1' ⋆
                                  array64 (scr + 8 * BitVec.ofNat 64 (limbLenNat aVal))
                                    xs2' ⋆
                                  cell64 (rt + 33672#64) scr ⋆
                                  cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                                  R)) m3 := by
                              framecalc using hm3
                            rw [hvalBw]
                            try dsimp only [wp]
                            refine ⟨Q, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
                            apply hNatFromLimbs
                            refine ⟨st, xs3', objs,
                              (array64 scr xs1' ⋆
                                array64 (scr + 8 * BitVec.ofNat 64 (limbLenNat aVal)) xs2' ⋆
                                cell64 (rt + 33672#64) scr ⋆
                                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R),
                              ?_, ?_, hWf.1, ?_, hm3', ?_⟩
                            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                              rw [hvalBw] at htnLe
                              exact hxs3Len.symm ▸ htnLe
                            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                              exact htnMax
                            · intro hge
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hge ⊢
                              rw [hvalBw] at hbwVal
                              rw [hbwVal] at hge
                              have hlenTake : limbLenNat (resVal bVal) ≤ xs3'.length := by
                                rw [hxs3Len]; rw [hvalBw] at htnLe; exact htnLe
                              have htl := trimLenLoop_eq_limbLenNat xs3' (resVal bVal)
                                hbwVal hlenTake
                              rw [htl]
                              exact hcanAlloc' hge
                            · intro res st' objs' m' hPres hRem hBnd' hrepRes hSmallEq hNew hm'
                              rw [BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega)] at hrepRes hSmallEq hNew
                              rw [hvalBw] at hbwVal
                              rw [hbwVal] at hrepRes hSmallEq hNew
                              have hlenJoin :
                                  (xs1' ++ xs2' ++ xs3').length = scrLimbs.length := by
                                simp only [List.length_append]
                                omega
                              have hjoin : (array64 scr xs1' ⋆
                                  array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2' ⋆
                                  array64 (scr + 8#64 * (BitVec.ofNat 64 (limbLenNat aVal) +
                                    BitVec.ofNat 64 (limbLenNat bVal))) xs3') =
                                  array64 scr (xs1' ++ xs2' ++ xs3') := by
                                rw [hptr2, hptr3, ← hlen1, ← hxs1Len, ← hlen2, ← hxs2Len]
                                exact array64_append3 scr xs1' xs2' xs3'
                              have hsubObjs : ∀ o ∈ objs, o ∈ objs' := by
                                by_cases hsmallRes : resVal bVal < 2 ^ 63
                                · intro o ho; rw [hSmallEq hsmallRes]; exact ho
                                · rcases hNew (by omega) with ⟨newObj, _, _, hcons⟩
                                  intro o ho; rw [hcons]; exact List.mem_cons_of_mem _ ho
                              have hpost : natBitsPost op.toNat aVal b res objs objs' := by
                                rcases hop with h | h | h
                                · rw [h]; exact ⟨bVal, hb, hsubObjs,
                                    by simpa [resVal, h] using hrepRes⟩
                                · rw [h]; exact ⟨bVal, hb, hsubObjs,
                                    by simpa [resVal, h] using hrepRes⟩
                                · rw [h]; exact ⟨bVal, hb, hsubObjs,
                                    by simpa [resVal, h] using hrepRes⟩
                              have hWf' := bigNumRtWf_of_len hWf hBnd' hlenJoin
                              refine hPost res st' (xs1' ++ xs2' ++ xs3') objs' m' hPres hRem
                                hWf' hpost ?_
                              rw [bigNumRtInv_eq, hlenJoin, ← hjoin, h8]
                              framecalc using hm'
            · intro _ _
              have hna64 : limbLenNat aVal < 2 ^ 64 := by omega
              have hnb64 : limbLenNat bVal < 2 ^ 64 := by omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbv : BitVec.ofNat 64 (limbLenNat bVal) <
                        BitVec.ofNat 64 (limbLenNat aVal) := by
                      c0_bv_omega
                    have hlt := BitVec.lt_def.mp hbv
                    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt hnb64, Nat.mod_eq_of_lt hna64] at hlt
                    exact ⟨rfl, by rw [Nat.max_eq_left (by omega)]⟩
                · ftactic =>
                    have hle : ¬ BitVec.ofNat 64 (limbLenNat bVal) <
                        BitVec.ofNat 64 (limbLenNat aVal) := by
                      c0_bv_omega
                    have hnot : limbLenNat aVal ≤ limbLenNat bVal := Nat.le_of_not_lt fun h =>
                      hle (BitVec.lt_def.mpr (by
                        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt hnb64, Nat.mod_eq_of_lt hna64]
                        exact h))
                    exact ⟨rfl, by rw [Nat.max_eq_right hnot]⟩

/-- `Γ`-parametric WP soundness proof for `lcnf_nat_bits` against `lcnfNatBitsSpec`. -/
public theorem lcnf_nat_bits_wp (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hLoadNat : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseSpec)
    (hShl : Γ.Has "bn_shl" bnShlSpec)
    (hShr : Γ.Has "bn_shr" bnShrSpec) :
    ∀ xs m Q X, lcnfNatBitsSpec xs m Q X → Func.wp Γ lcnf_nat_bits.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, objs, aVal, R, hWf, ha, hOk, hm, hPost⟩
  by_cases hop13 : op.toNat = 13
  · have hne14 : op.toNat ≠ 14 := by omega
    simp only [hne14, ite_false] at ha
    exact lcnfNatBits_tonat_helper Γ rt op a b m Q X st scr scrLimbs objs aVal R
      hop13 hWf ha hm (fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
        hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop13] using h4))
  · by_cases hop14 : op.toNat = 14
    · simp only [hop14, ite_true] at ha
      exact lcnfNatBits_ofnat_helper Γ hNatAlloc rt op a b m Q X st scr scrLimbs objs aVal R
        hop14 hWf ha (by simpa [natBitsOk, hop14] using hOk) hm
        (fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
          hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop14] using h4))
    · simp only [hop14, ite_false] at ha
      by_cases hop19 : op.toNat = 19
      · exact lcnfNatBits_log2_helper Γ hTrim rt op a b m Q X st scr scrLimbs objs aVal R
          hop19 hWf ha hm (fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
            hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop19] using h4))
      · by_cases hop9 : op.toNat = 9
        · exact lcnfNatBits_shr_helper Γ hRequireScratch hNatFromLimbs hNatLen hLoadNat hShr
            rt op a b m Q X st scr scrLimbs objs aVal R
            hop9 hWf ha (by simpa [natBitsOk, hop9] using hOk) hm
            (fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
              hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop9] using h4))
        · by_cases hop15 : op.toNat = 15
          · exact lcnfNatBits_shl_helper Γ hRequireScratch hNatFromLimbs hNatLen hLoadNat hShl
              rt op a b m Q X st scr scrLimbs objs aVal R
              hop15 hWf ha (by simpa [natBitsOk, hop15] using hOk) hm
              (fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
                hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop15] using h4))
          · by_cases hopBw : op.toNat = 10 ∨ op.toNat = 11 ∨ op.toNat = 12
            · exact lcnfNatBits_bw_helper Γ hRequireScratch hNatFromLimbs hNatLen hLoadNat
                hBitwise rt op a b m Q X st scr scrLimbs objs aVal R
                hopBw hWf ha hOk hm hPost
            · exfalso
              dsimp only [natBitsOk] at hOk
              simp [hop13, hop14, hop19, hop9, hop15] at hOk
              rcases hOk with ⟨_, _, hbw, _⟩
              exact hopBw hbw

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
