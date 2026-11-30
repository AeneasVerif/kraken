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
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Shared Helpers & Branch Lemmas for `lcnf_int_conv` (`Runtime.Proofs.BigNum.L2dHelpersConv`)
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

private theorem lcnfHeap_addr_uniq {objs : List LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfHeap objs ⋆ R) m) {o1 o2 : LcnfObj}
    (ho1 : o1 ∈ objs) (ho2 : o2 ∈ objs) (haddr : o1.addr = o2.addr) : o1 = o2 := by
  have hnodup : (objs.map LcnfObj.addr).Nodup := RtCommon.lcnfHeap_nodup_addrs hm
  rcases List.mem_iff_getElem.mp ho1 with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp ho2 with ⟨j, hj, rfl⟩
  have heq : (objs.map LcnfObj.addr)[i]'(by simp [hi]) =
      (objs.map LcnfObj.addr)[j]'(by simp [hj]) := by
    simp [haddr]
  have hij : i = j := by
    by_cases hlt : i < j
    · exact absurd heq
        (List.pairwise_iff_getElem.mp hnodup i j (by simp [hi]) (by simp [hj]) hlt)
    · by_cases hgt : j < i
      · exact absurd heq.symm
          (List.pairwise_iff_getElem.mp hnodup j i (by simp [hj]) (by simp [hi]) hgt)
      · omega
  subst hij; rfl

public theorem bv64_toInt_ofInt {z : Int} (hlo : -2 ^ 63 ≤ z) (hhi : z < 2 ^ 63) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hpow : (2 ^ 64 : Int) = 2 * (2 ^ 63 : Int) := by decide
  have hm : z % (2 ^ 64) = if 0 ≤ z then z else z + 2 ^ 64 := by
    split
    · exact Int.emod_eq_of_lt (by assumption) (by omega)
    · have hadd : (z + 2 ^ 64) % (2 ^ 64 : Int) = z % (2 ^ 64 : Int) := by
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      rw [← hadd, Int.emod_eq_of_lt (by omega) (by omega)]
  split <;> omega

private theorem bv64_shl1_toNat (z : BitVec 64) :
    (z <<< (1 : BitVec 64)).toNat = (z.toNat * 2) % 2 ^ 64 := by
  c0_bv_omega

public theorem bv64_ofInt_small_enc (x : BitVec 64)
    (hx : -2 ^ 62 ≤ x.toInt ∧ x.toInt < 2 ^ 62) :
    ((x <<< (1 : BitVec 64)) ||| 1#64) = BitVec.ofInt 64 (2 * x.toInt + 1) := by
  let k : Nat := x.toNat % 2 ^ 63
  have hkLt : k < 2 ^ 63 := Nat.mod_lt _ (by decide)
  let y : BitVec 64 := BitVec.ofNat 64 k
  have hyNat : y.toNat = k := by
    dsimp [y]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hshlEq : x <<< (1 : BitVec 64) = y <<< (1 : BitVec 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_shl1_toNat x, bv64_shl1_toNat y, hyNat]
    have hpow : (2 ^ 64 : Nat) = 2 ^ 63 * 2 := by decide
    rw [hpow, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod_of_dvd _ (by decide)]
  have hkEnc := l2d_bv64_encodeNat k hkLt
  rw [hshlEq, show y <<< (1 : BitVec 64) ||| 1#64 =
    BitVec.ofNat 64 k <<< (1 : BitVec 64) ||| 1 from rfl, hkEnc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have htoInt := BitVec.toInt_eq_toNat_cond x
  have hlt64 := x.isLt
  have hkInt : (k : Int) = if 0 ≤ x.toInt then x.toInt else x.toInt + 2 ^ 63 := by
    dsimp [k]; omega
  have hmodInt : (2 * x.toInt + 1) % (2 ^ 64 : Int) =
      if 0 ≤ x.toInt then 2 * x.toInt + 1 else 2 * x.toInt + 1 + 2 ^ 64 := by
    split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · have hadd : (2 * x.toInt + 1 + 2 ^ 64) % (2 ^ 64 : Int) =
          (2 * x.toInt + 1) % (2 ^ 64 : Int) := by
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      rw [← hadd, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

public theorem bv64_smallInt_ashr1 {a : BitVec 64} {z : Int}
    (hz : -2 ^ 62 ≤ z ∧ z < 2 ^ 62) (ha : a = BitVec.ofInt 64 (2 * z + 1)) :
    BitVec.sshiftRight a 1 = BitVec.ofInt 64 z := by
  subst ha
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, bv64_toInt_ofInt (by omega) (by omega),
    bv64_toInt_ofInt (by omega) (by omega)]
  cases z with
  | ofNat n =>
    have heq : 2 * Int.ofNat n + 1 = Int.ofNat (2 * n + 1) := rfl
    rw [heq]
    change Int.ofNat ((2 * n + 1) >>> 1) = Int.ofNat n
    simp [Nat.shiftRight_eq_div_pow]; omega
  | negSucc n =>
    have heq : 2 * Int.negSucc n + 1 = Int.negSucc (2 * n) := by omega
    rw [heq]
    change (Int.negSucc (2 * n) >>> 1 : Int) = Int.negSucc n
    simp [Nat.shiftRight_eq_div_pow]

public theorem bv64_neg_abs_of_slt (x : BitVec 64) (hneg : x.toInt < 0) :
    0#64 - x = BitVec.ofNat 64 x.toInt.natAbs := by
  have hna : (x.toInt.natAbs : Int) = -x.toInt := Int.ofNat_natAbs_of_nonpos (by omega)
  have htoInt := BitVec.toInt_eq_toNat_cond x
  have hlt64 := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

public theorem bv64_pos_of_nonneg (x : BitVec 64) (hpos : 0 ≤ x.toInt) :
    x = BitVec.ofNat 64 x.toInt.natAbs := by
  have hna : (x.toInt.natAbs : Int) = x.toInt := Int.natAbs_of_nonneg hpos
  have htoInt := BitVec.toInt_eq_toNat_cond x
  have hlt64 := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

public theorem intRep_big_elim {a : BitVec 64} {z : Int} {objs : List LcnfObj}
    (h : intRep a z objs) (hEven : a &&& 1#64 = 0#64) :
    (z < -2 ^ 62 ∨ 2 ^ 62 ≤ z) ∧ ∃ obj, obj ∈ objs ∧ obj.addr = a ∧ mpzIntCanon obj z := by
  have hnsm : ¬ (-2 ^ 62 ≤ z ∧ z < 2 ^ 62) := intRep_big_of_even h hEven
  dsimp only [intRep] at h
  simp only [hnsm, ite_false] at h
  exact ⟨by omega, h.2⟩

public theorem intRep_limbLen_le_max {a : BitVec 64} {z : Int} {objs : List LcnfObj}
    (h : intRep a z objs) : limbLenNat z.natAbs ≤ mpzMaxLimbs := by
  by_cases hOdd : a &&& 1#64 ≠ 0#64
  · obtain ⟨⟨hlo, hhi⟩, _⟩ := intRep_small_of_odd h hOdd
    have hlt : z.natAbs < 2 ^ (64 * 1) := by omega
    have := limbLenNat_le_of_lt_pow hlt
    have hmpz : mpzMaxLimbs = 33554429 := rfl
    omega
  · have hEven : a &&& 1#64 = 0#64 := Classical.byContradiction hOdd
    obtain ⟨_, obj, _, _, hcanon⟩ := intRep_big_elim h hEven
    rcases hcanon with ⟨_, _, _, _, h1le, hmax, hlast, hval, _, _⟩
    have hne : obj.limbs ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [← hval, limbLenNat_eq_length_of_trimmed hne hlast]
    exact hmax

public theorem natRep_to_intRep_of_even {a : BitVec 64} {aVal : Nat} {objs : List LcnfObj}
    {z : Int} (hz : 0 ≤ z ∧ z.toNat = aVal)
    (ha : natRep a aVal objs) (hEven : a &&& 1#64 = 0#64) :
    intRep a z objs := by
  have haBig : 2 ^ 63 ≤ aVal := Nat.le_of_not_lt (natRep_big_of_even ha hEven)
  have hBig := natRep_big_of_even ha hEven
  dsimp only [natRep] at ha
  simp only [hBig, ↓reduceIte] at ha
  have hAnd := ha.1
  have ⟨obj, hmem, haddr, hwf, htag, hother, hsz, h1le, hmax, hlast, hval, _⟩ := ha.2
  dsimp only [intRep]
  have hnotSmall : ¬ (-2 ^ 62 ≤ z ∧ z < 2 ^ 62) := by omega
  simp only [hnotSmall, ite_false]
  refine ⟨hAnd, obj, hmem, haddr, hwf, htag, Or.inl hother, hsz, h1le, hmax, hlast, ?_, ?_, ?_⟩
  · omega
  · simp [hother]; omega
  · right; omega

public theorem mpzIntCanon_of_alloc1 (p limb : BitVec 64) (other : Nat) (z : Int)
    (hwf0 : LcnfObj.Wf
      { addr := p, rc := 1#32, csSz := 24, other := 0, tag := mpzTag,
        cap := 1, arrSize := 1, limbs := [0#64] })
    (hother : other = 0 ∨ other = 1) (hneg : other = 1 ↔ z < 0)
    (hlimb : limb.toNat = z.natAbs) (hbig : z < -2 ^ 62 ∨ 2 ^ 62 ≤ z) :
    mpzIntCanon
      { addr := p, rc := 1#32, csSz := 24, other := other, tag := mpzTag,
        cap := 1, arrSize := 1, limbs := [limb] } z := by
  have hne : limb ≠ 0#64 := by
    intro h; subst h; simp at hlimb; omega
  refine ⟨?_, rfl, hother, rfl, by simp, by simp [mpzMaxLimbs], ?_, ?_, hneg, hbig⟩
  · rcases hwf0 with ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10⟩
    refine ⟨h1, h2, h3, h4, by rcases hother with h | h <;> simp [h], h6, h7, h8, ?_, ?_⟩
    · simp [LcnfObj.totalBytes, mpzTag, arrayTag, sarrayTag, stringTag] at h9 ⊢
    · simp [mpzTag, arrayTag, sarrayTag, stringTag] at h10 ⊢
  · simpa using hne
  · simp [limbsVal_cons, limbsVal_nil, hlimb]

public theorem header_other_extract (o : LcnfObj) (hwf : o.Wf) :
    ((o.header >>> (48 : BitVec 64)) &&& 255#64) = BitVec.ofNat 64 o.other := by
  have hother : o.other < 256 := hwf.2.2.2.2.1
  have htag : o.tag < 256 := hwf.2.2.2.2.2.1
  have hcs : o.csSz < 65536 := hwf.2.2.2.1
  have hsh : o.header >>> (48 : BitVec 64) = o.header >>> 48 := rfl
  rw [hsh]
  exact o.header_other hcs hother htag

private theorem nonPersistReach_mpz_eq {objs : List LcnfObj} {obj : LcnfObj} {a b : BitVec 64}
    (hm : ∃ (R : Mem 64 → Prop) (m : Mem 64), (lcnfHeap objs ⋆ R) m)
    (ho : obj ∈ objs) (haddr : obj.addr = a) (htag : obj.tag = mpzTag)
    (hnpr : NonPersistReach objs a b) : b = a := by
  induction hnpr with
  | refl _ => rfl
  | @step u b _ hchild _ _ ih =>
    rcases hm with ⟨R, m, hm⟩
    rcases hchild with ⟨o1, ho1, hu, hb⟩
    have huEq : u = a := ih
    rw [huEq] at hu
    have heq : o1 = obj := lcnfHeap_addr_uniq hm ho1 ho (hu.trans haddr.symm)
    have htag1 : o1.tag = mpzTag := heq ▸ htag
    have hcf : o1.childFields = [] := by
      delta LcnfObj.childFields
      have : ¬ (o1.tag ≤ 244 ∨ o1.tag = closureTag ∨ o1.tag = arrayTag) := by
        rw [htag1]; decide
      simp [this]
    rw [hcf] at hb
    simp at hb

public theorem decNatRel_mpz_preserves {a : BitVec 64} {st st' : RtC0State}
    {objs objs' : List LcnfObj} {obj : LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    (hEven : a &&& 1#64 = 0#64) (hm : (lcnfHeap objs ⋆ R) m)
    (hwfO : ∀ o ∈ objs, o.Wf)
    (ho : obj ∈ objs) (haddr : obj.addr = a) (htag : obj.tag = mpzTag)
    (hdec : DecNatRel a st st' objs objs') :
    st'.PreservesMeta st ∧ st'.rem = st.rem ∧
      ∀ (o : LcnfObj), o ∈ objs → o.addr ≠ a →
        ∃ o' ∈ objs', o'.addr = o.addr ∧ o'.tag = o.tag ∧ o'.other = o.other ∧
          o'.arrSize = o.arrSize ∧ o'.cap = o.cap ∧ o'.limbs = o.limbs ∧ (o.Wf → o'.Wf) := by
  rcases hdec with ⟨hOdd, _⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
      ⟨_, i, hi, haddrI, _, rfl, rfl⟩ | ⟨_, hPres, hRemEq, hCold⟩
  · exact absurd hEven hOdd
  · refine ⟨preservesMeta_refl _, rfl, fun o ho' _ =>
      ⟨o, ho', rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩⟩
  · refine ⟨preservesMeta_refl _, rfl, fun o ho' hne => ?_⟩
    rcases List.mem_iff_getElem.mp ho' with ⟨k, hk, rfl⟩
    by_cases hki : k = i
    · subst hki; rw [haddrI] at hne; exact absurd rfl hne
    · refine ⟨objs[k], List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by
        rw [List.getElem_set_ne (by omega)]⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩
  · refine ⟨hPres, hRemEq, fun o ho' hne => ?_⟩
    rcases hCold with ⟨_, _, _, _, hback, _, _, hzero, hpos⟩
    by_cases hrc0 : o.rc = 0#32
    · rcases hzero o ho' hrc0 with ⟨o', ho'Mem, haddr', _⟩
      rcases hback o' ho'Mem with ⟨hwf', _, o2, ho2Mem, h2addr, _, h2other, h2tag, _, _,
        h2cap, h2arr, _, _, _, h2limbs, _⟩
      have heq : o2 = o := lcnfHeap_addr_uniq hm ho2Mem ho' (h2addr.trans haddr')
      subst heq
      exact ⟨o', ho'Mem, haddr', h2tag, h2other, h2arr, h2cap, h2limbs, fun _ => hwf'⟩
    · have hrcWf : 0 ≤ o.rc.toInt := (hwfO o ho').2.2.1
      have hrcPos : 0 < o.rc.toInt := by
        have hnz : o.rc.toInt ≠ 0 := fun h => hrc0 (BitVec.eq_of_toInt_eq h)
        omega
      by_cases hfr : o ∈ freedObjs objs objs'
      · exfalso
        have hnpr : NonPersistReach objs a o.addr := ((hpos o ho' hrcPos).2 hfr).2
        have heq := nonPersistReach_mpz_eq ⟨R, m, hm⟩ ho haddr htag hnpr
        exact hne heq
      · have hex : ∃ o' ∈ objs', o'.addr = o.addr := by
          have hmemC : (objs'.map LcnfObj.addr).contains o.addr = true := by
            unfold freedObjs at hfr
            cases hc : (objs'.map LcnfObj.addr).contains o.addr
            · exfalso; apply hfr
              rw [List.mem_filter]
              exact ⟨ho', by rw [hc]; rfl⟩
            · rfl
          rcases List.mem_map.mp (List.contains_iff_mem.mp hmemC) with ⟨o', ho'Mem, haddr'⟩
          exact ⟨o', ho'Mem, haddr'⟩
        rcases hex with ⟨o', ho'Mem, haddr'⟩
        rcases hback o' ho'Mem with ⟨hwf', _, o2, ho2Mem, h2addr, _, h2other, h2tag, _, _,
          h2cap, h2arr, _, _, _, h2limbs, _⟩
        have heq : o2 = o := lcnfHeap_addr_uniq hm ho2Mem ho' (h2addr.trans haddr')
        subst heq
        exact ⟨o', ho'Mem, haddr', h2tag, h2other, h2arr, h2cap, h2limbs, fun _ => hwf'⟩

public theorem obj0_header_set_other1 (p : BitVec 64) :
    ({ addr := p, rc := 1#32, csSz := 24, other := 0, tag := mpzTag,
       cap := 1, arrSize := 1, limbs := [0#64] } : LcnfObj).header |||
        (1 : BitVec 64) <<< (48 : BitVec 64) =
      ({ addr := p, rc := 1#32, csSz := 24, other := 1, tag := mpzTag,
         cap := 1, arrSize := 1, limbs := [0#64] } : LcnfObj).header := by
  delta LcnfObj.header mpzTag
  dsimp only
  decide

public theorem lcnfIntConv_op1_helper (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (rt op a : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal : Nat) (z : Int)
    (hz : 0 ≤ z ∧ z.toNat = aVal) (R : Mem 64 → Prop)
    (hop : op.toNat = 1) (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs) (hAlloc : 2 ^ 62 ≤ aVal ∧ aVal < 2 ^ 63 → canAllocBytes st 24)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_int_conv.body (rt, op, a, ()) m Q X := by
  have hopBv : op = 1#64 := BitVec.eq_of_toNat_eq hop
  subst hopBv
  dsimp only [Func.wp, lcnf_int_conv, lcnf_int_conv_body]
  by_cases haEven : a &&& 1#64 = 0#64
  · sym =>
      fsteps_nogrp
      ftactic =>
        have hir := natRep_to_intRep_of_even hz ha haEven
        exact hPost a st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
          hir (fun _ ho => ho) hm
  · obtain ⟨haLt, haEnc⟩ := natRep_small_of_odd ha haEven
    have ha1 : a >>> (1 : BitVec 64) = BitVec.ofNat 64 aVal := by
      rw [haEnc]; exact natSmallEnc_ushiftRight1 haLt
    sym =>
      fsteps_nogrp
      · ftactic =>
          have ha62 : aVal < 2 ^ 62 := by
            have hlt : a >>> (1 : BitVec 64) < (1 : BitVec 64) <<< (62 : BitVec 64) := by
              c0_bv_omega
            rw [ha1] at hlt
            have h1 := BitVec.lt_def.mp hlt
            have hpow : ((1 : BitVec 64) <<< (62 : BitVec 64)).toNat = 2 ^ 62 := by decide
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hpow] at h1
            exact h1
          have hres : ((a >>> (1 : BitVec 64)) <<< (1 : BitVec 64) ||| 1) = a := by
            rw [ha1, l2d_bv64_encodeNat aVal haLt, haEnc]
          have hres' : (a >>> OfNat.ofNat 1 <<< OfNat.ofNat 1 ||| 1) = a := hres
          rw [hres']
          have hir : intRep a z objs := by
            dsimp only [intRep]
            have hsm : -2 ^ 62 ≤ z ∧ z < 2 ^ 62 := by omega
            simp only [hsm, haEnc]
            apply BitVec.eq_of_toNat_eq
            have h21 : 2 * z + 1 = ((2 * aVal + 1 : Nat) : Int) := by omega
            rw [h21, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
              Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast,
              Nat.mod_eq_of_lt (by omega)]
          exact hPost a st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
            hir (fun _ ho => ho) hm
      · ftactic =>
          have haGe : 2 ^ 62 ≤ aVal := by
            have hnlt : ¬ a >>> (1 : BitVec 64) < (1 : BitVec 64) <<< (62 : BitVec 64) := by
              c0_bv_omega
            rw [ha1] at hnlt
            exact Nat.le_of_not_lt fun hlt => hnlt (BitVec.lt_def.mpr (by
              have hpow : ((1 : BitVec 64) <<< (62 : BitVec 64)).toNat = 2 ^ 62 := by decide
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hpow]
              exact hlt))
          have hcan : st.hasFree 24 ∨ 24 ≤ st.rem := hAlloc ⟨haGe, haLt⟩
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
                  have hpkEq : pk = [BitVec.ofNat 64 aVal] := by
                    rw [hpk]; dsimp only [obj0]
                    change [0#64].set 0 (a >>> (1 : BitVec 64)) = _
                    rw [ha1]; rfl
                  rw [hpkEq] at hmStore
                  let newObj : LcnfObj := { obj0 with limbs := [BitVec.ofNat 64 aVal] }
                  have hcanon : mpzIntCanon newObj z :=
                    mpzIntCanon_of_alloc1 p (BitVec.ofNat 64 aVal) 0 z
                      hwf0' (Or.inl rfl) (by simp; omega)
                      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                      (Or.inr (by omega))
                  have hrep : intRep p z (newObj :: objs) := by
                    dsimp only [intRep]
                    have hnsm : ¬ (-2 ^ 62 ≤ z ∧ z < 2 ^ 62) := by omega
                    simp only [hnsm, ite_false]
                    exact ⟨hpEven, newObj, List.mem_cons_self, rfl, hcanon⟩
                  have hWf' : BigNumRtWf rt st' scr scrLimbs :=
                    ⟨hBnd', hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2⟩
                  refine hPost p st' scrLimbs (newObj :: objs) _ hPres hRem hWf'
                    hrep (fun _ ho => List.mem_cons_of_mem _ ho) ?_
                  rw [bigNumRtInv_eq, lcnfHeap_cons_eq,
                    lcnfObjMem_mpz_eq (rfl : newObj.tag = mpzTag)]
                  have hhdr : newObj.header = obj0.header := rfl
                  have hmeta : newObj.mpzMeta = obj0.mpzMeta := rfl
                  rw [hhdr, hmeta]
                  framecalc using hmStore

public theorem lcnfIntConv_op16_helper (Γ : Env)
    (rt op a : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (z : Int) (R : Mem 64 → Prop)
    (hop : op.toNat = 16) (_hWf : BigNumRtWf rt st scr scrLimbs)
    (hz : intRep a z objs)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (m' : Mem 64),
        (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m' →
        Q (if 0 ≤ z then 1#64 else 0#64, ()) m') :
    Func.wp Γ lcnf_int_conv.body (rt, op, a, ()) m Q X := by
  have hopBv : op = 16#64 := BitVec.eq_of_toNat_eq hop
  subst hopBv
  dsimp only [Func.wp, lcnf_int_conv, lcnf_int_conv_body]
  by_cases haOdd : a &&& 1#64 ≠ 0#64
  · obtain ⟨⟨hlo, hhi⟩, haEnc⟩ := intRep_small_of_odd hz haOdd
    have hashr : BitVec.sshiftRight a 1 = BitVec.ofInt 64 z :=
      bv64_smallInt_ashr1 ⟨hlo, hhi⟩ haEnc
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_join_group (P := fun (r : Tup Val [i64]) m1 =>
          m1 = m ∧ r.fst = if 0 ≤ z then 1#64 else 0#64)
        · rintro _ ⟨r, ⟨⟩⟩ m1 ⟨hm1, hr⟩
          dsimp only at hr
          rw [hm1, hr]
          sym =>
            fsteps_nogrp
            ftactic => exact hm
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hsge : 0 ≤ (BitVec.sshiftRight a 1).toInt := by
                  have hsle : (0#64).sle (BitVec.sshiftRight a 1) = true := by assumption
                  simpa using BitVec.sle_iff_toInt_le.mp hsle
                rw [hashr] at hsge
                have hnonneg : 0 ≤ z := by
                  rw [bv64_toInt_ofInt (by omega) (by omega)] at hsge; exact hsge
                simp [hnonneg]
            · ftactic =>
                have hslt : (BitVec.sshiftRight a 1).toInt < 0 := by
                  have hnsle : (0#64).sle (BitVec.sshiftRight a 1) = false := by assumption
                  exact Int.lt_of_not_ge fun hge =>
                    Bool.noConfusion
                      (hnsle.symm.trans (BitVec.sle_iff_toInt_le.mpr (by simpa using hge)))
                rw [hashr] at hslt
                have hneg : z < 0 := by
                  rw [bv64_toInt_ofInt (by omega) (by omega)] at hslt; exact hslt
                simp [Int.not_le.mpr hneg]
  · have haEven : a &&& 1#64 = 0#64 := Classical.byContradiction haOdd
    obtain ⟨_, obj, hmem, haddr, hwf, htag, hother, hsz, h1le, hmax, hlast, hval, hnegIff, _⟩ :=
      intRep_big_elim hz haEven
    have hmHeap : (lcnfHeap objs ⋆ (bigNumRtInv rt st scr scrLimbs ⋆ R)) m := by
      framecalc using hm
    rcases List.mem_iff_getElem.mp hmem with ⟨idx, hlt, hobj⟩
    rw [lcnfHeap_focus objs hlt, hobj, lcnfObjMem_mpz_eq htag, haddr] at hmHeap
    have hotherExtract := header_other_extract obj hwf
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_join_group (P := fun (r : Tup Val [i64]) m1 =>
          m1 = m ∧ r.fst = if 0 ≤ z then 1#64 else 0#64)
        · rintro _ ⟨r, ⟨⟩⟩ m1 ⟨hm1, hr⟩
          dsimp only at hr
          rw [hm1, hr]
          sym =>
            fsteps_nogrp
            ftactic => exact hm
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic =>
                have ho0 : obj.other = 0 := by
                  have hbv : BitVec.ofNat 64 obj.other = 0#64 := by
                    rw [← hotherExtract]
                    change (obj.header >>> (48 : BitVec 64) &&& 255#64) = 0#64
                    assumption
                  have := congrArg BitVec.toNat hbv
                  have hlt256 := hwf.2.2.2.2.1
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
                    Nat.mod_eq_of_lt (by omega)] at this
                  exact this
                have hnonneg : 0 ≤ z := Int.not_lt.mp fun hneg => by
                  have := hnegIff.mpr hneg; omega
                simp [hnonneg]
            · ftactic =>
                have ho1 : obj.other = 1 := by
                  have hne0 : BitVec.ofNat 64 obj.other ≠ 0#64 := by
                    rw [← hotherExtract]
                    change ¬ (obj.header >>> (48 : BitVec 64) &&& 255#64) = 0#64
                    assumption
                  rcases hother with h0 | h1
                  · rw [h0] at hne0; exact absurd rfl hne0
                  · exact h1
                have hneg : z < 0 := hnegIff.mp ho1
                simp [Int.not_le.mpr hneg]

public theorem lcnfIntConv_op13_helper (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (rt op a : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop)
    (hop : op.toNat = 13) (hWf : BigNumRtWf rt st scr scrLimbs)
    (hAlloc : a.toInt < -2 ^ 62 ∨ 2 ^ 62 ≤ a.toInt → canAllocBytes st 24)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        intRep res a.toInt objs' → (∀ o ∈ objs, o ∈ objs') →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_int_conv.body (rt, op, a, ()) m Q X := by
  have hopBv : op = 13#64 := BitVec.eq_of_toNat_eq hop
  subst hopBv
  dsimp only [Func.wp, lcnf_int_conv, lcnf_int_conv_body]
  have hlimInt : ((1 : BitVec 64) <<< (62 : BitVec 64)).toInt = 2 ^ 62 := by decide
  have hnlimInt : (-((1 : BitVec 64) <<< (62 : BitVec 64))).toInt = -2 ^ 62 := by decide
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (P := fun _ m1 =>
        m1 = m ∧ (a.toInt < -2 ^ 62 ∨ 2 ^ 62 ≤ a.toInt))
      · rintro _ ⟨⟩ m1 ⟨hm1, haBig⟩
        rw [hm1]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_join_group (P := fun (r : Tup Val [i64]) m2 =>
              m2 = m ∧ r.fst = if a.toInt < 0 then 1#64 else 0#64)
            · rintro _ ⟨neg, ⟨⟩⟩ m2 ⟨hm2, hneg⟩
              dsimp only at hneg
              rw [hm2, hneg]
              apply wp_join_group (P := fun (r : Tup Val [i64]) m3 =>
                m3 = m ∧ r.fst = BitVec.ofNat 64 a.toInt.natAbs)
              · rintro _ ⟨abs, ⟨⟩⟩ m3 ⟨hm3, habs⟩
                dsimp only at habs
                rw [hm3, habs]
                have hcan : st.hasFree 24 ∨ 24 ≤ st.rem := hAlloc haBig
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
                    let obj1 : LcnfObj :=
                      { obj0 with other := if a.toInt < 0 then 1 else 0 }
                    change (rtC0Inv rt st' ⋆ (lcnfObjMem obj0 ⋆
                      (cell64 (rt + 33672#64) scr ⋆
                        (cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                          (array64 scr scrLimbs ⋆ (lcnfHeap objs ⋆ R)))))) m' at hm
                    have hwf0' : obj0.Wf := hwf0
                    rw [lcnfObjMem_mpz_eq (rfl : obj0.tag = mpzTag)] at hm
                    apply wp_join_group (P := fun _ m4 =>
                      (rtC0Inv rt st' ⋆ (cell64 p obj1.header ⋆
                        cell64 (p + 8#64) obj0.mpzMeta ⋆ array64 (p + 16#64) [0#64] ⋆
                        (cell64 (rt + 33672#64) scr ⋆
                          (cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                            (array64 scr scrLimbs ⋆ (lcnfHeap objs ⋆ R)))))) m4)
                    · rintro _ ⟨⟩ m4 hm4
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i hmStore
                          let newObj : LcnfObj :=
                            { obj1 with limbs := [BitVec.ofNat 64 a.toInt.natAbs] }
                          have hlt64 := a.isLt
                          have htoInt := BitVec.toInt_eq_toNat_cond a
                          have hnaLt : a.toInt.natAbs < 2 ^ 64 := by omega
                          have hcanon : mpzIntCanon newObj a.toInt :=
                            mpzIntCanon_of_alloc1 p (BitVec.ofNat 64 a.toInt.natAbs)
                              (if a.toInt < 0 then 1 else 0) a.toInt hwf0'
                              (by split <;> simp)
                              (by by_cases hlt : a.toInt < 0 <;> simp [hlt])
                              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnaLt]) haBig
                          have hrep : intRep p a.toInt (newObj :: objs) := by
                            dsimp only [intRep]
                            have hnsm : ¬ (-2 ^ 62 ≤ a.toInt ∧ a.toInt < 2 ^ 62) := by omega
                            simp only [hnsm, ite_false]
                            exact ⟨hpEven, newObj, List.mem_cons_self, rfl, hcanon⟩
                          have hWf' : BigNumRtWf rt st' scr scrLimbs :=
                            ⟨hBnd', hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1,
                              hWf.2.2.2.2.2⟩
                          refine hPost p st' scrLimbs (newObj :: objs) _ hPres hRem hWf'
                            hrep (fun _ ho => List.mem_cons_of_mem _ ho) ?_
                          rw [bigNumRtInv_eq, lcnfHeap_cons_eq,
                            lcnfObjMem_mpz_eq (rfl : newObj.tag = mpzTag)]
                          have hhdr : newObj.header = obj1.header := rfl
                          have hmeta : newObj.mpzMeta = obj0.mpzMeta := rfl
                          have hlimbs : newObj.limbs = [BitVec.ofNat 64 a.toInt.natAbs] := rfl
                          rw [hhdr, hmeta, hlimbs]
                          framecalc using hmStore
                    · intro _ _
                      have hhdrBytes :
                          BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 obj0.header.toInt)) =
                            obj0.header :=
                        BitVec.ofInt_ofBytes_toBytes 64 8 rfl obj0.header
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i hmStore
                            have hne : (if a.toInt < 0 then 1#64 else 0#64) ≠ 0#64 := by
                              assumption
                            have hneg : a.toInt < 0 :=
                              Classical.byContradiction fun hc => by simp [hc] at hne
                            have hotherEq : obj0.header |||
                                (1 : BitVec 64) <<< (48 : BitVec 64) = obj1.header := by
                              dsimp only [obj1]; simp only [hneg, ite_true]
                              exact obj0_header_set_other1 p
                            rw [hhdrBytes] at *
                            dsimp only [obj0] at hmStore hotherEq
                            let obj0' : LcnfObj :=
                              { addr := p, rc := 1#32, csSz := 24, other := 0, tag := mpzTag,
                                cap := 1, arrSize := 1, limbs := [0#64] }
                            change (rtC0Inv rt st' ⋆
                                (cell64 p (obj0'.header |||
                                  (1 : BitVec 64) <<< (48 : BitVec 64)) ⋆
                                  (cell64 (p + 8#64) obj0.mpzMeta ⋆
                                    (array64 (p + 16#64) [0#64] ⋆
                                      (cell64 (rt + 33672#64) scr ⋆
                                        (cell64 (rt + 33680#64)
                                          (BitVec.ofNat 64 scrLimbs.length) ⋆
                                          (array64 scr scrLimbs ⋆
                                            (lcnfHeap objs ⋆ R)))))))) _ at hmStore
                            rw [hotherEq] at hmStore
                            framecalc using hmStore
                        · ftactic =>
                            have heq0 : (if a.toInt < 0 then 1#64 else 0#64) = 0#64 := by
                              assumption
                            have hnneg : ¬ a.toInt < 0 := fun hlt => by simp [hlt] at heq0
                            have hotherEq : obj0.header = obj1.header := by
                              dsimp only [obj1]; simp [hnneg]; rfl
                            dsimp only [obj0] at hm
                            rw [← hotherEq]
                            framecalc using hm
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hne : (if a.toInt < 0 then 1#64 else 0#64) ≠ 0#64 := by assumption
                      have hneg : a.toInt < 0 :=
                        Classical.byContradiction fun hc => by simp [hc] at hne
                      exact ⟨rfl, bv64_neg_abs_of_slt a hneg⟩
                  · ftactic =>
                      have heq0 : (if a.toInt < 0 then 1#64 else 0#64) = 0#64 := by assumption
                      have hnneg : 0 ≤ a.toInt := Int.not_lt.mp fun hlt => by simp [hlt] at heq0
                      exact ⟨rfl, bv64_pos_of_nonneg a hnneg⟩
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hslt : a.slt 0#64 = true := by assumption
                    have hneg : a.toInt < 0 := by
                      simpa using BitVec.slt_iff_toInt_lt.mp hslt
                    exact ⟨rfl, by simp [hneg]⟩
                · ftactic =>
                    have hnslt : a.slt 0#64 = false := by assumption
                    have hnneg : ¬ a.toInt < 0 := fun hlt =>
                      Bool.noConfusion
                        (hnslt.symm.trans (BitVec.slt_iff_toInt_lt.mpr (by simpa using hlt)))
                    exact ⟨rfl, by simp [hnneg]⟩
      · intro _ _
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsge : (-((1 : BitVec 64) <<< (62 : BitVec 64))).sle a = true := by
                assumption
              have hslt : a.slt ((1 : BitVec 64) <<< (62 : BitVec 64)) = true := by
                assumption
              have hlo : -2 ^ 62 ≤ a.toInt := by
                have := BitVec.sle_iff_toInt_le.mp hsge
                rw [hnlimInt] at this; exact this
              have hhi : a.toInt < 2 ^ 62 := by
                have := BitVec.slt_iff_toInt_lt.mp hslt
                rw [hlimInt] at this; exact this
              have hres : ((a <<< (1 : BitVec 64)) ||| 1#64) =
                  BitVec.ofInt 64 (2 * a.toInt + 1) :=
                bv64_ofInt_small_enc a ⟨hlo, hhi⟩
              have hir : intRep ((a <<< (1 : BitVec 64)) ||| 1#64) a.toInt objs := by
                dsimp only [intRep]
                simp only [show -2 ^ 62 ≤ a.toInt ∧ a.toInt < 2 ^ 62 from ⟨hlo, hhi⟩]
                exact hres
              exact hPost _ st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hWf
                hir (fun _ ho => ho) hm
          · ftactic =>
              have hslt : a.slt ((1 : BitVec 64) <<< (62 : BitVec 64)) = false := by
                assumption
              have hhi : 2 ^ 62 ≤ a.toInt := Int.not_lt.mp fun hlt =>
                Bool.noConfusion
                  (hslt.symm.trans (BitVec.slt_iff_toInt_lt.mpr (by rw [hlimInt]; exact hlt)))
              exact ⟨rfl, Or.inr hhi⟩
          · ftactic =>
              have hsge : (-((1 : BitVec 64) <<< (62 : BitVec 64))).sle a = false := by
                assumption
              have hlo : a.toInt < -2 ^ 62 := Int.lt_of_not_ge fun hge =>
                Bool.noConfusion
                  (hsge.symm.trans (BitVec.sle_iff_toInt_le.mpr (by rw [hnlimInt]; exact hge)))
              exact ⟨rfl, Or.inl hlo⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
