/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared `Containers` Representation, Memory, and RC Lemmas (`Runtime.Proofs.Lib.Containers`)

Canonical `BaCanon`/`ArrCanon` well-formedness, `RtC0State.PreservesMeta` helpers,
`bytes`/`region` splitting & update lemmas, `LcnfObj` header/RC focus & update lemmas,
`lcnfHeap_nodup_addrs`, `nonPersistRefs` algebra, `HandlesRcSound` COW exclusivity,
and `ByteArray` layout assembly helpers shared by `Runtime.Proofs.Lib.Cow`, `Strings`,
`Ffi`, and Wave 2 (`L3`–`L6`) proofs.

Zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public theorem BaCanon.wf {o : LcnfObj} (h : BaCanon o) : o.Wf := by
  rcases h with ⟨h0, h8, hrc, hcs, ho, ht, hlen, hsc, hcap⟩
  have hb : o.cap ≤ 268435416 := by unfold baMaxCap at hcap; exact hcap
  have htb : o.totalBytes = align8 (24 + o.cap) := by
    simp [LcnfObj.totalBytes, ht, ho, sarrayTag, arrayTag]
  refine ⟨h0, h8, hrc, by omega, by omega, by simp [ht, sarrayTag], ?_, ?_, ?_, ?_⟩
  · rw [htb]; unfold align8 rtMinObjBytes; omega
  · rw [htb]; unfold align8 rtMaxObjBytes; omega
  · rw [htb]; unfold align8; omega
  · simp [ht, sarrayTag, arrayTag, closureTag]
    have hars : o.arrSize < 18446744073709551616 := by omega
    rw [hlen] at hsc
    exact ⟨by omega, hars, by simp [ho, hsc]⟩

public theorem ArrCanon.wf {o : LcnfObj} (h : ArrCanon o) : o.Wf := by
  rcases h with ⟨h0, h8, hrc, hcs, ho, ht, hfc, hcap⟩
  have ha : o.cap ≤ 33554428 := by unfold arrMaxCap at hcap; exact hcap
  have htb : o.totalBytes = 24 + 8 * o.cap := by
    simp [LcnfObj.totalBytes, ht, arrayTag]
  refine ⟨h0, h8, hrc, by omega, by omega, by simp [ht, arrayTag], ?_, ?_, ?_, ?_⟩
  · rw [htb]; unfold rtMinObjBytes; omega
  · rw [htb]; unfold rtMaxObjBytes; omega
  · rw [htb]; omega
  · simp [ht, arrayTag, closureTag]
    exact ⟨hfc, ha⟩

public theorem RtC0State.PreservesMeta.toExceptBaEmpty {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.PreservesMetaExceptBaEmpty st :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

public theorem RtC0State.PreservesMeta.trans {st1 st2 st3 : RtC0State}
    (h12 : st2.PreservesMeta st1) (h23 : st3.PreservesMeta st2) :
    st3.PreservesMeta st1 := by
  rcases h12 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  rcases h23 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
    a7.trans b7, a8.trans b8, a9.trans b9⟩

public theorem RtC0State.PreservesMeta.refl (st : RtC0State) : st.PreservesMeta st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Canonical Object Constructors & `HandlesRcSound` -/

public theorem mkBaObj_canon {p : BitVec 64} {rc : BitVec 32} {cap : Nat} {data : List UInt8}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0) (hrc : 0 ≤ rc.toInt)
    (hlen : data.length ≤ cap) (hcap : cap ≤ baMaxCap) :
    BaCanon (mkBaObj p rc cap data) :=
  ⟨hp0, hp8, hrc, rfl, rfl, rfl, rfl, hlen, hcap⟩

public theorem mkArrObj_canon {p : BitVec 64} {rc : BitVec 32} {cap : Nat}
    {elems : List (BitVec 64)}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0) (hrc : 0 ≤ rc.toInt)
    (hlen : elems.length ≤ cap) (hcap : cap ≤ arrMaxCap) :
    ArrCanon (mkArrObj p rc cap elems) :=
  ⟨hp0, hp8, hrc, rfl, rfl, rfl, hlen, hcap⟩

/-- Header word of `mkBaObj p 1#32 cap data` equals `baHeaderWord`. -/
public theorem mkBaObj_header (p : BitVec 64) (cap : Nat) (data : List UInt8) :
    (mkBaObj p 1#32 cap data).header = baHeaderWord := by
  apply BitVec.eq_of_getLsbD_eq
  simp only [LcnfObj.header, mkBaObj, sarrayTag, baHeaderWord,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  decide

/-- Header word of `mkArrObj p 1#32 cap elems` equals `arrHeaderWord`. -/
public theorem mkArrObj_header (p : BitVec 64) (cap : Nat) (elems : List (BitVec 64)) :
    (mkArrObj p 1#32 cap elems).header = arrHeaderWord := by
  apply BitVec.eq_of_getLsbD_eq
  simp only [LcnfObj.header, mkArrObj, arrayTag, arrHeaderWord,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  decide

public theorem handlesRcSound_singleton_iff (root : BitVec 64) (objs : List LcnfObj) :
    HandlesRcSound [root] objs ↔ RcSound root objs := by
  simp only [HandlesRcSound, RcSound]
  have hcnt : ∀ a : BitVec 64, [root].count a = if a = root then 1 else 0 := by
    intro a
    rw [List.count_cons, List.count_nil]
    by_cases h : root = a
    · have hb : (root == a) = true := beq_iff_eq.mpr h
      rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true h.symm)]
    · have hb : (root == a) = false := beq_false_of_ne h
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hb])),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]
  simp only [hcnt]

public theorem workCap_eq_of_preservesMeta {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.workCap = st.workCap := by
  unfold RtC0State.workCap
  rw [h.2.2.2.2.2.1]

/-! ## 2. BitVec, Pointer, and Memory Load/Store Helpers -/

public theorem ptr_add_nat_r2 (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem bv64_and1_zero_of_mod8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    (p &&& 1#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (p.toNat &&& (2 ^ 1 - 1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
  omega

public theorem r2_bv64_mul8_eq_ofNat (i : BitVec 64) :
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_comm]

public theorem bv64_8mul_eq_ofNat (i : BitVec 64) :
    8#64 * i = BitVec.ofNat 64 (8 * i.toNat) := by
  rw [BitVec.mul_comm, r2_bv64_mul8_eq_ofNat]

public theorem bv64_setWidth8_ofNat (n : Nat) :
    ((BitVec.ofNat 64 n).setWidth 8).toNat = n % 256 := by
  simp

public theorem uint8_ofNat_setWidth8 (v : BitVec 64) :
    UInt8.ofNat (v.setWidth 8).toNat = UInt8.ofNat v.toNat := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

public theorem r2_load_array64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 8#64 * i) = some (xs[i.toNat]'hi) := by
  rw [bv64_8mul_eq_ofNat]
  exact loadVal_array64 hi h

public theorem r2_store_array64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 8#64 * i) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + 8#64 * i) v) := by
  rw [bv64_8mul_eq_ofNat]
  exact store_array64 v hi h

public theorem r2_load_array64_add24_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 24#64) xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 24#64 + 8#64 * i) = some (xs[i.toNat]'hi) :=
  r2_load_array64_mul8 h hi

public theorem r2_store_array64_add24_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 24#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 24#64 + 8#64 * i) ∧
      (array64 (a + 24#64) (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + 24#64 + 8#64 * i) v) :=
  r2_store_array64_mul8 v h hi

/-! ## 3. `bytes` & `region` Byte-Granularity Helpers -/

public theorem bytes_nil_eq (a : BitVec 64) : bytes a [] = emp :=
  (eq_nil_At a).symm

public theorem bytes_singleton_eq_cell8 (a : BitVec 64) (b : UInt8) :
    bytes a [b] = cell (t := i8) a (BitVec.ofNat 8 b.toNat) := by
  rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
  simpa using congrArg (bytes a) (toBytes_u8 b).symm

public theorem bytes_append (a : BitVec 64) (xs ys : List UInt8)
    (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) := by
  simp only [bytes]
  exact eq_append_At a xs ys hfit

public theorem bytes_split2 (a : BitVec 64) (xs : List UInt8) (k : Nat) (hk : k ≤ xs.length)
    (hfit : xs.length ≤ 2 ^ 64) :
    bytes a xs = (bytes a (xs.take k) ⋆ bytes (a + BitVec.ofNat 64 k) (xs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [bytes_append a (xs.take k) (xs.drop k) (by simp; omega), List.length_take_of_le hk]

public theorem r2_load_bytes_bv {a i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i) = some (BitVec.ofNat 8 (bs[i.toNat]'hi).toNat) := by
  simpa using load_bytes_at (base := a) (i := i.toNat) hi hlen h

public theorem store_bytes_at_bv {a i : BitVec 64} {bs : List UInt8} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes a bs ⋆ R) m) :
    storeOk m i8 (a + i) ∧
      (bytes a (bs.set i.toNat (UInt8.ofNat v.toNat)) ⋆ R) (storeMem m i8 (a + i) v) := by
  rw [bytes_split2 a bs i.toNat (Nat.le_of_lt hi) hlen,
    List.drop_eq_getElem_cons hi, ← List.singleton_append,
    bytes_append _ [_] _ (by simp; omega), bytes_singleton_eq_cell8,
    show BitVec.ofNat 64 i.toNat = i from by simp] at hm
  have hm' : (cell (t := i8) (a + i) (BitVec.ofNat 8 (bs[i.toNat]'hi).toNat) ⋆
      (bytes a (bs.take i.toNat) ⋆ bytes (a + i + 1#64) (bs.drop (i.toNat + 1)) ⋆ R)) m :=
    sep_cast hm (by simp only [List.length_singleton, BitVec.add_assoc]; ac_rfl)
  obtain ⟨hok, hst⟩ := store_cell (t := i8) v (by decide) hm'
  refine ⟨hok, ?_⟩
  have hvEq : v = BitVec.ofNat 8 (UInt8.ofNat v.toNat).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hvEq, ← bytes_singleton_eq_cell8] at hst
  have hset : bs.set i.toNat (UInt8.ofNat v.toNat) =
      bs.take i.toNat ++ [UInt8.ofNat v.toNat] ++ bs.drop (i.toNat + 1) := by
    conv => lhs; rw [← List.take_append_drop i.toNat (bs.set i.toNat (UInt8.ofNat v.toNat))]
    rw [List.take_set_of_le (Nat.le_refl _), List.drop_eq_getElem_cons (by simp [hi]),
      List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self _), List.append_assoc,
      List.singleton_append]
  rw [hset]
  framecalc using hst

public theorem region_pop_byte {a : BitVec 64} {rem : Nat} (hrem : 0 < rem) (hfit : rem ≤ 2 ^ 64)
    {m : Mem 64} (hm : region a rem m) :
    ∃ v0 : BitVec 8, (cell (t := i8) a v0 ⋆ region (a + 1#64) (rem - 1)) m := by
  framecalc

public theorem region_pop_store_byte {a : BitVec 64} {rem : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hrem : 0 < rem) (hfit : rem ≤ 2 ^ 64)
    (hm : (region a rem ⋆ R) m) :
    storeOk m i8 a ∧
      (bytes a [UInt8.ofNat v.toNat] ⋆ region (a + 1#64) (rem - 1) ⋆ R) (storeMem m i8 a v) := by
  have hm1 : ∃ v0 : BitVec 8, (cell (t := i8) a v0 ⋆ (region (a + 1#64) (rem - 1) ⋆ R)) m := by
    framecalc
  obtain ⟨v0, hm1⟩ := hm1
  obtain ⟨hok, hst⟩ := store_cell (t := i8) v (by decide) hm1
  refine ⟨hok, ?_⟩
  have hvEq : v = BitVec.ofNat 8 (UInt8.ofNat v.toNat).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hvEq, ← bytes_singleton_eq_cell8] at hst
  framecalc using hst

public theorem byte_to_region {a : BitVec 64} {b : UInt8} {m : Mem 64}
    (h : bytes a [b] m) : region a 1 m := by
  simpa using bytes_to_region h

/-! ## 4. `LcnfC0Rt` & `LcnfObj` Focus, Update, and Header RC Lemmas -/

public theorem rtC0Inv_hdr_focus {rt : BitVec 64} {st : RtC0State} {H R : Mem 64 → Prop}
    {m : Mem 64} (hm : (rtC0Inv rt st ⋆ H ⋆ R) m) :
    (LcnfC0Rt.At rt st.hdr ⋆
      (array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
        array64 (rt + 33024#64) st.freeList ⋆ array64 st.hdr.s_work st.workBuf ⋆
        smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
        largeFreeList st.hdr.s_large_free st.largeNodes ⋆
        region st.hdr.s_cur st.rem ⋆ H ⋆ R)) m := by
  unfold rtC0Inv at hm
  exact sep_cast hm (by ac_rfl)

public theorem rtC0Inv_load_s_ba_empty {rt : BitVec 64} {st : RtC0State} {H R : Mem 64 → Prop}
    {m : Mem 64} (hm : (rtC0Inv rt st ⋆ H ⋆ R) m) :
    loadVal m i64 (rt + 33544#64) = some st.hdr.s_ba_empty :=
  LcnfC0Rt.load_s_ba_empty (rtC0Inv_hdr_focus hm)

public theorem rtC0Inv_store_s_ba_empty {rt : BitVec 64} {st : RtC0State} (p : BitVec 64)
    {H R : Mem 64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ H ⋆ R) m) :
    storeOk m i64 (rt + 33544#64) ∧
      ((rtC0Inv rt { st with hdr := { st.hdr with s_ba_empty := p } } ⋆ H) ⋆ R)
        (storeMem m i64 (rt + 33544#64) p) := by
  have h1 := LcnfC0Rt.store_s_ba_empty p (rtC0Inv_hdr_focus hm)
  refine ⟨h1.1, ?_⟩
  unfold rtC0Inv
  exact sep_cast h1.2 (by ac_rfl)

public theorem lcnfObjMem_header_body (o : LcnfObj) :
    ∃ (body : Mem 64 → Prop),
      lcnfObjMem o = (cell64 o.addr o.header ⋆ body) ∧
      (∀ rc' : BitVec 32, lcnfObjMem { o with rc := rc' } =
        (cell64 o.addr { o with rc := rc' }.header ⋆ body)) :=
  ⟨RtCommon.lcnfObjBody o, RtCommon.lcnfObjMem_eq_header_body o, fun rc' => by
    rw [RtCommon.lcnfObjMem_eq_header_body, ← RtCommon.lcnfObjBody_withRc o rc']; rfl⟩

public theorem r2_lcnfObjMem_load_header {o : LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ R) m) : loadVal m i64 o.addr = some o.header :=
  RtCommon.lcnfObjMem_load_header hm

public theorem lcnfObjMem_store_rc {o : LcnfObj} (rc' : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    storeOk m i64 o.addr ∧
      (lcnfObjMem (o.withRc rc') ⋆ R) (storeMem m i64 o.addr (o.withRc rc').header) :=
  RtCommon.lcnfObjMem_store_rc rc' hm

public theorem lcnfObjHeader_add1 (o : LcnfObj) (hwf : o.Wf) (hlt : o.rc.toInt < 2147483647) :
    o.header + 1#64 = (o.withRc (o.rc + 1#32)).header :=
  RtCommon.lcnfObjHeader_add1 o hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2.1 hwf.2.2.1 hlt

public theorem lcnfObjHeader_sub1 (o : LcnfObj) (hwf : o.Wf) (hgt : 1 < o.rc.toNat) :
    o.header - 1#64 = (o.withRc (o.rc - 1#32)).header :=
  RtCommon.lcnfObjHeader_sub1_wf o hwf hgt

public theorem lcnfObjMem_sarray_eq {o : LcnfObj} (h : o.tag = sarrayTag) :
    lcnfObjMem o =
      (cell64 o.addr o.header ⋆
        cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
        cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
        bytes (o.addr + 24#64) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
          (o.totalBytes - (24 + o.scalarData.length))) := by
  simp [lcnfObjMem, h, show sarrayTag ≠ closureTag by decide,
    show sarrayTag ≠ arrayTag by decide]

public theorem lcnfObjMem_array_eq {o : LcnfObj} (h : o.tag = arrayTag) :
    lcnfObjMem o =
      (cell64 o.addr o.header ⋆
        cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.fields.length) ⋆
        cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
        array64 (o.addr + 24#64) o.fields ⋆
        region (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length))
          (8 * (o.cap - o.fields.length))) := by
  simp [lcnfObjMem, h, show arrayTag ≠ closureTag by decide]

/-! ## 5. Heap Nodup, `nonPersistRefs`, `HandlesRcSound` COW & `ByteArray` Layout Lemmas -/

public theorem cell64_sep_ne {a1 a2 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m) : a1 ≠ a2 := by
  rintro rfl; exact RtCommon.cell64_conflict a1 v1 v2 emp R m (sep_cast h (by ac_rfl))

public theorem lcnfHeap_addr_ne {objs : List LcnfObj} {i j : Nat}
    (hij : i < j) (hj : j < objs.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfHeap objs ⋆ R) m) :
    objs[i].addr ≠ objs[j].addr :=
  RtCommon.lcnfHeap_addr_lt hm hij hj

public theorem lcnfHeap_nodup_addrs {objs : List LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfHeap objs ⋆ R) m) : (objs.map LcnfObj.addr).Nodup :=
  RtCommon.lcnfHeap_nodup_addrs hm

public theorem nodup_addr_eq_of_mem {objs : List LcnfObj} (hnd : (objs.map LcnfObj.addr).Nodup)
    {a b : LcnfObj} (ha : a ∈ objs) (hb : b ∈ objs) (heq : a.addr = b.addr) : a = b :=
  RtCommon.nodup_addr_eq_of_mem hnd ha hb heq

public theorem nonPersistRefs_foldl_shift (objs : List LcnfObj) (a : BitVec 64) (init : Nat) :
    objs.foldl (fun acc p => if p.rc = 0#32 then acc else acc + p.childFields.count a) init =
      init + nonPersistRefs objs a :=
  RtCommon.nonPersistRefs_foldl_shift objs a init

public theorem nonPersistRefs_cons (o : LcnfObj) (os : List LcnfObj) (a : BitVec 64) :
    nonPersistRefs (o :: os) a =
      (if o.rc = 0#32 then 0 else o.childFields.count a) + nonPersistRefs os a :=
  RtCommon.nonPersistRefs_cons o os a

public theorem nonPersistRefs_append (xs ys : List LcnfObj) (a : BitVec 64) :
    nonPersistRefs (xs ++ ys) a = nonPersistRefs xs a + nonPersistRefs ys a :=
  RtCommon.nonPersistRefs_append xs ys a

public theorem nonPersistRefs_focus (objs : List LcnfObj) {idx : Nat} (hidx : idx < objs.length)
    (a : BitVec 64) :
    nonPersistRefs objs a =
      (if objs[idx].rc = 0#32 then 0 else objs[idx].childFields.count a) +
      nonPersistRefs (objs.eraseIdx idx) a :=
  RtCommon.nonPersistRefs_focus objs hidx a

public theorem handlesRcSound_exclusive_no_aliases {a : BitVec 64}
    {extraHandles : List (BitVec 64)} {objs : List LcnfObj}
    (hrc : HandlesRcSound (a :: extraHandles) objs)
    {aObj : LcnfObj} (hmem : aObj ∈ objs) (ha : aObj.addr = a) (h1 : aObj.rc = 1#32) :
    nonPersistRefs objs a = 0 ∧ extraHandles.count a = 0 ∧ a ∉ aObj.childFields := by
  have hpos : 0 < aObj.rc.toInt := by rw [h1]; decide
  have hle := hrc.2 aObj hmem hpos
  rw [ha, h1] at hle
  have hcnt : (a :: extraHandles).count a = 1 + extraHandles.count a := by
    rw [List.count_cons]; simp; omega
  rw [hcnt, show (1#32 : BitVec 32).toNat = 1 from rfl] at hle
  have hnp : nonPersistRefs objs a = 0 := by omega
  have hex : extraHandles.count a = 0 := by omega
  refine ⟨hnp, hex, fun hchild => ?_⟩
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨idx, hidx, rfl⟩ := hmem
  have hsp := nonPersistRefs_focus objs hidx a
  have hcntChild : 0 < objs[idx].childFields.count a := List.count_pos_iff.mpr hchild
  rw [hnp, h1] at hsp
  simp at hsp
  omega

public theorem lcnfObjMem_array_incChildren_map (fields : List (BitVec 64)) (y : LcnfObj) :
    (fun o : LcnfObj =>
      if 0 < o.rc.toInt then o.withRc (BitVec.ofNat 32 (o.rc.toNat + fields.count o.addr))
      else o) y =
      if 0 < y.rc.toInt then y.withRc (BitVec.ofNat 32 (y.rc.toNat + fields.count y.addr))
      else y := rfl

public theorem incChildrenObjs_length (fields : List (BitVec 64)) (objs : List LcnfObj) :
    (incChildrenObjs fields objs).length = objs.length := by
  simp [incChildrenObjs]

public theorem lcnfObjMem_incChildren_step (fields : List (BitVec 64))
    (objs : List LcnfObj) :
    incChildrenObjs (fields.take 0) objs = objs := by
  simp [incChildrenObjs, LcnfObj.withRc]

public theorem align8_idemp (n : Nat) : align8 (align8 n) = align8 n := by
  unfold align8; omega

public theorem baAllocBytes_ge (cap : Nat) : 24 + cap ≤ baAllocBytes cap := by
  unfold baAllocBytes align8; omega

public theorem baAllocBytes_mod8 (cap : Nat) : baAllocBytes cap % 8 = 0 := by
  unfold baAllocBytes align8; omega

public theorem ba_sz_mask_toNat (cap : BitVec 64) (hcap : cap.toNat ≤ baMaxCap) :
    ((24#64 + cap + 7#64) &&& 0xfffffffffffffff8#64).toNat = baAllocBytes cap.toNat := by
  have hfit : 24 + cap.toNat + 7 < 2 ^ 64 := by unfold baMaxCap at hcap; omega
  have hsum : (24#64 + cap + 7#64).toNat = 24 + cap.toNat + 7 := by
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    have h7 : (7#64 : BitVec 64).toNat = 7 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, h24, h7]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [show (0xfffffffffffffff8#64 : BitVec 64) = ~~~7#64 from by decide,
    bv64_and_not7_eq, hsum]
  unfold baAllocBytes align8
  omega

public theorem mkBaObj_totalBytes (r : BitVec 64) (rc : BitVec 32) (cap : Nat)
    (data : List UInt8) :
    (mkBaObj r rc cap data).totalBytes = baAllocBytes cap := by
  simp [LcnfObj.totalBytes, mkBaObj, sarrayTag, arrayTag, baAllocBytes]

public theorem mkBaObj_mem_of_parts {r : BitVec 64} {cap : Nat} {data : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 r baHeaderWord ⋆
      cell64 (r + 8#64) (BitVec.ofNat 64 data.length) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 cap) ⋆
      bytes (r + 24#64) data ⋆
      region (r + 24#64 + BitVec.ofNat 64 data.length) (baAllocBytes cap - 24 - data.length) ⋆
      R) m) :
    (lcnfObjMem (mkBaObj r 1#32 cap data) ⋆ R) m := by
  rw [lcnfObjMem_sarray_eq rfl, mkBaObj_header]
  have h1 : (mkBaObj r 1#32 cap data).arrSize = data.length := rfl
  have h2 : (mkBaObj r 1#32 cap data).cap = cap := rfl
  have h3 : (mkBaObj r 1#32 cap data).scalarData = data := rfl
  have h4 : (mkBaObj r 1#32 cap data).totalBytes = baAllocBytes cap := mkBaObj_totalBytes _ _ _ _
  have haddr : (mkBaObj r 1#32 cap data).addr = r := rfl
  rw [haddr, h1, h2, h3, h4]
  rw [ptr_add_nat_r2,
    show baAllocBytes cap - 24 - data.length = baAllocBytes cap - (24 + data.length) by omega] at hm
  exact hm

public theorem lcnfObjMem_mkBaObj_eq_of_canon {o : LcnfObj} (hc : BaCanon o) :
    lcnfObjMem (mkBaObj o.addr o.rc o.cap o.scalarData) = lcnfObjMem o := by
  rw [lcnfObjMem_sarray_eq rfl, lcnfObjMem_sarray_eq hc.2.2.2.2.2.1]
  have hhdr : (mkBaObj o.addr o.rc o.cap o.scalarData).header = o.header := by
    unfold LcnfObj.header mkBaObj
    rw [hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1]
  have htb1 : (mkBaObj o.addr o.rc o.cap o.scalarData).totalBytes = baAllocBytes o.cap :=
    mkBaObj_totalBytes _ _ _ _
  have htb2 : o.totalBytes = baAllocBytes o.cap := by
    unfold LcnfObj.totalBytes
    simp [hc.2.2.2.2.2.1, hc.2.2.2.2.1, sarrayTag, arrayTag, baAllocBytes]
  have haddr : (mkBaObj o.addr o.rc o.cap o.scalarData).addr = o.addr := rfl
  have hars : (mkBaObj o.addr o.rc o.cap o.scalarData).arrSize = o.arrSize :=
    hc.2.2.2.2.2.2.1.symm
  have hcap : (mkBaObj o.addr o.rc o.cap o.scalarData).cap = o.cap := rfl
  have hdat : (mkBaObj o.addr o.rc o.cap o.scalarData).scalarData = o.scalarData := rfl
  rw [hhdr, htb1, htb2, haddr, hars, hcap, hdat]

public theorem lcnfObjMem_sarray_elim {o : LcnfObj} (hc : BaCanon o)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    (cell64 o.addr o.header ⋆
      cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
      cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
      bytes (o.addr + 24#64) o.scalarData ⋆
      region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
        (baAllocBytes o.cap - (24 + o.scalarData.length)) ⋆ R) m := by
  rw [lcnfObjMem_sarray_eq hc.2.2.2.2.2.1] at hm
  have htb : o.totalBytes = baAllocBytes o.cap := by
    unfold LcnfObj.totalBytes
    simp [hc.2.2.2.2.2.1, hc.2.2.2.2.1, sarrayTag, arrayTag, baAllocBytes]
  rwa [htb] at hm

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
