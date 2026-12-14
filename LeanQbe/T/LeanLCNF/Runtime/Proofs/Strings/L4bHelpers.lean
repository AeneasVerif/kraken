/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
public import LeanQbe.T.Logic.FrameCalc.Lemmas
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# Shared `Strings` L4b Helpers (`Runtime.Proofs.Strings.L4bHelpers`)

Shared pure arithmetic/BitVec bounds, heap focus/dec-obj helpers, `strGrowCap` lemmas,
`fc_mkStrObj` FrameCalc adapter, and `Γ`-parametric `str_copy_from_heap` for the Wave 2
`L4b` FrameCalc string proofs (`lcnf_string_push`, `lcnf_string_append`, `lcnf_string_cmp_op`).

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
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 0. Shared L4a Offset / Byte-Slice, UTF-8, String-Layout, and List Helpers -/

public theorem r2b_c0_load_array64_add16_mul8 {a i : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 16#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 16#64 + 8#64 * i) = some xs[i.toNat] := by
  rw [bv64_8mul_eq_ofNat]; exact loadVal_array64 hi h

public theorem r2b_c0_store_array64_add16_mul8 {a i : BitVec 64}
    {xs : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 16#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 16#64 + 8#64 * i) ∧
      (array64 (a + 16#64) (xs.set i.toNat v) ⋆ R)
        (storeMem m i64 (a + 16#64 + 8#64 * i) v) := by
  rw [bv64_8mul_eq_ofNat]; exact store_array64 v hi h

public theorem r2b_c0_load_bytes_add32 {a i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes (a + 32#64) bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + 32#64 + i) = some (BitVec.ofNat 8 bs[i.toNat].toNat) :=
  r2_load_bytes_bv h hi hlen

public theorem r2b_c0_store_bytes_add32 {a i : BitVec 64} {bs : List UInt8}
    (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (bytes (a + 32#64) bs ⋆ R) m) (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    storeOk m i8 (a + 32#64 + i) ∧
      (bytes (a + 32#64) (bs.set i.toNat (UInt8.ofNat v.toNat)) ⋆ R)
        (storeMem m i8 (a + 32#64 + i) v) :=
  store_bytes_at_bv v hi hlen h

public theorem r2b_c0_load_bytes_bv_addk {a i k : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a bs ⋆ R) m)
    (hi : (i + k).toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i + k) = some (BitVec.ofNat 8 bs[(i + k).toNat].toNat) := by
  rw [BitVec.add_assoc a i k]; exact r2_load_bytes_bv h hi hlen

public theorem bytes_to_region {a : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (h : bytes a bs m) : region a bs.length m :=
  LeanQbe.T.bytes_to_region h

/-- UTF-8 byte length of any natural code point lies in `[1, 4]`. -/
public theorem utf8LenNat_bounds (cp : Nat) : 1 ≤ utf8LenNat cp ∧ utf8LenNat cp ≤ 4 := by
  unfold utf8LenNat; repeat (first | omega | split)

public theorem str_payload_lt_max (o : LcnfObj) (hc : StrCanon o) :
    (strPayload o).length < strMaxCap := by
  have hplen := strPayload_length hc
  rcases hc with ⟨_, _, _, _, _, _, _, _, hcap, _, _, _⟩
  unfold strMaxCap at *; omega

public theorem str_sz_sub1_eq (o : LcnfObj) (_hc : StrCanon o) :
    BitVec.ofNat 64 ((strPayload o).length + 1) - (1 : BitVec 64) =
      BitVec.ofNat 64 (strPayload o).length := by
  rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _

@[expose] public def strRest (o : LcnfObj) : Mem 64 → Prop :=
  cell64 o.addr o.header ⋆
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 ((strPayload o).length + 1)) ⋆
    cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
    cell64 (o.addr + 24#64) (BitVec.ofNat 64 o.strLen) ⋆
    bytes (o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length) [(0 : UInt8)] ⋆
    region (o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length + 1#64)
      (strAllocBytes o.cap - (32 + (strPayload o).length + 1))

public theorem strObj_eq_bytes_rest {o : LcnfObj} (hc : StrCanon o) :
    lcnfObjMem o = (bytes (o.addr + 32#64) (strPayload o) ⋆ strRest o) := by
  have hplen : (strPayload o).length = o.arrSize - 1 := strPayload_length hc
  have hdata : o.scalarData = strPayload o ++ [(0 : UInt8)] := str_scalarData_eq_payload_nul hc
  rcases hc with ⟨_, _, _, _, _, htag, ha1, hac, hcap, hsl, _, _⟩
  have htb : o.totalBytes = strAllocBytes o.cap := by
    unfold LcnfObj.totalBytes strAllocBytes; simp [htag, stringTag, arrayTag, sarrayTag]
  have hApp := bytes_append (o.addr + 32#64) (strPayload o) [(0 : UInt8)]
    (by simp only [List.length_singleton]; unfold strMaxCap at hcap; omega)
  have hPos : o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length + 1#64 =
      o.addr + BitVec.ofNat 64 (32 + o.scalarData.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hplen, hsl]; omega
  rw [lcnfObjMem_string_eq htag, htb, ← hPos, hdata, hApp,
    show o.arrSize = (strPayload o).length + 1 by omega,
    show 32 + (strPayload o ++ [(0 : UInt8)]).length =
      32 + (strPayload o).length + 1 by simp; omega]
  dsimp only [strRest]; sep_perm

public theorem str_load_sz {o : LcnfObj} (hc : StrCanon o) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 8#64) = some (BitVec.ofNat 64 ((strPayload o).length + 1)) :=
  loadVal_cell64 (by fperm (lcnfObjMem_string_elim hc hm))

public theorem strObj_expose_bytes {o : LcnfObj} (hc : StrCanon o)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    ∃ Rest : Mem 64 → Prop,
      (bytes (o.addr + 32#64) (strPayload o) ⋆ Rest) m ∧
      (∀ m', (bytes (o.addr + 32#64) (strPayload o) ⋆ Rest) m' → (lcnfObjMem o ⋆ R) m') := by
  rw [strObj_eq_bytes_rest hc] at hm ⊢
  exact ⟨strRest o ⋆ R, by fperm hm, fun m' hm' => by fperm hm'⟩

public theorem bv_ofNat_add1_mod64 (len : Nat) (h : len < 2 ^ 64) :
    BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 ((len + 1) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h, Nat.mod_mod]

public theorem str_sub_mod_lt (a b : Nat) (ha : a < 2 ^ 64) (hb : b ≤ a) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat = a - b := by
  rw [BitVec.toNat_sub_of_le]
  · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    exact hb

public theorem utf8CountFrom_step {bs : List UInt8} {idx : Nat} (h : idx < bs.length) :
    utf8CountFrom bs idx = 1 + utf8CountFrom bs (idx + utf8DecodeStepAt bs idx) := by
  unfold utf8CountFrom; conv => lhs; unfold utf8DecodeFrom
  rw [dite_eq_left h, List.length_cons, Nat.add_comm]

public theorem utf8CountFrom_end {bs : List UInt8} {idx : Nat} (h : ¬ idx < bs.length) :
    utf8CountFrom bs idx = 0 := by
  unfold utf8CountFrom; conv => lhs; unfold utf8DecodeFrom
  rw [dite_eq_right h]; rfl

public theorem nodup_map_getElem_eq {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      f xs[i] = f xs[j] → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: xs, hnd, 0, j + 1, _, hj, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hj' : j < xs.length := by simp at hj; omega
    exact absurd ⟨xs[j], List.getElem_mem hj', h.symm⟩ hnd.1
  | _ :: xs, hnd, i + 1, 0, hi, _, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hi' : i < xs.length := by simp at hi; omega
    exact absurd ⟨xs[i], List.getElem_mem hi', h⟩ hnd.1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact congrArg Nat.succ
      (nodup_map_getElem_eq f hnd.2 (by simp at hi; omega) (by simp at hj; omega) h)

public theorem list_set_eq_map_of_nodup {objs : List LcnfObj} {k : Nat} (hk : k < objs.length)
    (rObj : LcnfObj) (hnd : (objs.map LcnfObj.addr).Nodup) :
    objs.set k rObj = objs.map (fun o => if o.addr = objs[k].addr then rObj else o) := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_set, List.getElem_map]
  split
  · next heq => subst heq; simp
  · next hne =>
    have hiLen : i < objs.length := by simp at hi2; exact hi2
    exact (ite_eq_right (fun ha => hne (RtCommon.nodup_addr_idx_eq hnd hk hiLen ha.symm))).symm

scoped fc_recipe! l4b_lets := "
  repeat (
    rw [wp_let]
    dsimp (config := { zeta := false }) only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64,
      Ty.bool, vals, Arg.val_var, Arg.val_imm, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool]
    try rw [ite_eq_right (by decide)])"

/-- FrameCalc backward rule assembling `lcnfObjMem (mkStrObj r 1#32 cap payload len)`
from its separated parts. -/
public theorem fc_mkStrObj (r : BitVec 64) (cap len : Nat) (payload : List UInt8)
    (hcap : FC.Later (cap ≤ strMaxCap)) (hfit : FC.Later (payload.length + 1 ≤ cap))
    (m : Mem 64)
    (hm : (cell64 r strHeaderWord ⋆
      cell64 (r + 8#64) (BitVec.ofNat 64 (payload.length + 1)) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (r + 24#64) (BitVec.ofNat 64 len) ⋆
      bytes (r + 32#64) payload ⋆
      bytes (r + 32#64 + BitVec.ofNat 64 payload.length) [(0 : UInt8)] ⋆
      region (r + 32#64 + BitVec.ofNat 64 payload.length + 1#64)
        (strAllocBytes cap - (32 + payload.length + 1))) m) :
    lcnfObjMem (mkStrObj r 1#32 cap payload len) m := by
  simpa only [sep_emp] using
    mkStrObj_mem_of_parts (R := emp) hcap hfit (by simpa only [sep_emp] using hm)

/-- Upper bound `o.cap < 2 ^ 64` for canonical strings. -/
public theorem str_cap_lt_64 (o : LcnfObj) (hc : StrCanon o) : o.cap < 2 ^ 64 := by
  have := hc.2.2.2.2.2.2.2.2.1; unfold strMaxCap at this; omega

/-- Upper bound `o.strLen < 2 ^ 64` for canonical strings. -/
public theorem str_len_lt_64 (o : LcnfObj) (hc : StrCanon o) : o.strLen < 2 ^ 64 :=
  hc.2.2.2.2.2.2.2.2.2.2.2

/-- Loads the header word at offset 0 of a canonical string object. -/
public theorem str_load_hdr {o : LcnfObj} (hc : StrCanon o) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ R) m) : loadVal m i64 o.addr = some o.header :=
  loadVal_cell64 (by fperm (lcnfObjMem_string_elim hc hm))

/-- Loads the capacity field at offset 16 of a canonical string object. -/
public theorem str_load_cap {o : LcnfObj} (hc : StrCanon o) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 16#64) = some (BitVec.ofNat 64 o.cap) :=
  loadVal_cell64 (by fperm (lcnfObjMem_string_elim hc hm))

/-- Loads the code-point length field at offset 24 of a canonical string object. -/
public theorem str_load_len {o : LcnfObj} (hc : StrCanon o) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 24#64) = some (BitVec.ofNat 64 o.strLen) :=
  loadVal_cell64 (by fperm (lcnfObjMem_string_elim hc hm))

/-- Merges a single byte followed by a contiguous region into one `region (1 + rem)`. -/
public theorem bytes1_merge_region {a : BitVec 64} {b : UInt8} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 1 + rem ≤ 2 ^ 64)
    (hm : (bytes a [b] ⋆ region (a + 1#64) rem ⋆ R) m) :
    (region a (1 + rem) ⋆ R) m := by
  have hr1 : (region a 1 ⋆ (region (a + 1#64) rem ⋆ R)) m :=
    sep_mono (fun _ hb1 => bytes_to_region hb1) (by fperm hm)
  have hmg := region_merge_eq (a := a) (n1 := 1) (n2 := rem) (n := 1 + rem) rfl hfit
  rw [show a + BitVec.ofNat 64 1 = a + 1#64 from rfl] at hmg
  have hr1' : ((region a 1 ⋆ region (a + 1#64) rem) ⋆ R) m := by fperm hr1
  rwa [hmg] at hr1'

/-- Folds the 7 exploded header/payload/NUL/tail atoms of a newly constructed string into
`lcnfObjMem (mkStrObj addr 1#32 cap pay len)`. -/
public theorem str_mem_fold {addr : BitVec 64} {cap len : Nat} {pay : List UInt8}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hcap : pay.length + 1 ≤ cap) (hmax : cap ≤ strMaxCap)
    (hm : (cell64 addr strHeaderWord ⋆
      cell64 (addr + 8#64) (BitVec.ofNat 64 (pay.length + 1)) ⋆
      cell64 (addr + 16#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (addr + 24#64) (BitVec.ofNat 64 len) ⋆
      bytes (addr + 32#64) pay ⋆
      bytes (addr + 32#64 + BitVec.ofNat 64 pay.length) [(0 : UInt8)] ⋆
      region (addr + 32#64 + BitVec.ofNat 64 pay.length + 1#64)
        (strAllocBytes cap - (32 + pay.length + 1)) ⋆ Rest) m) :
    (lcnfObjMem (mkStrObj addr 1#32 cap pay len) ⋆ Rest) m := by
  framecalc [← fc_mkStrObj, -FC.cell64_eq_bytes, -FC.region_open]

/-- Decrementing a cold rc=1 singleton string heap yields the empty heap. -/
private theorem decColdRel_singleton_nil {s : BitVec 64} {sObj : LcnfObj}
    {objs' : List LcnfObj} (haddr : sObj.addr = s) (_hrc1 : sObj.rc = 1#32)
    (hcold : DecColdRel s [sObj] objs') : objs' = [] := by
  cases objs' with
  | nil => rfl
  | cons o' tl =>
    have hmem := hcold.2.2.2.2.1 o' (by simp)
    rcases hmem with ⟨_, hne, o, hoMem, hoEq, _⟩
    simp only [List.mem_singleton] at hoMem
    rcases hoMem with rfl
    exact absurd (hoEq.symm.trans haddr) hne

/-- Evaluates `lcnfHeap objs'` after `DecObjRel s [sObj] objs'` on a singleton string heap. -/
public theorem decObjRel_singleton_heap {s : BitVec 64} {sObj : LcnfObj}
    {objs' : List LcnfObj} (hcanon : StrCanon sObj) (haddr : sObj.addr = s)
    (hdec : DecObjRel s [sObj] objs') :
    lcnfHeap objs' =
      if sObj.rc = 1#32 then emp else lcnfObjMem (sObj.withRc (decNonExclRc sObj.rc)) := by
  have hs0 : s ≠ 0#64 := haddr ▸ hcanon.1
  have hs1 : (s &&& 1#64) = 0#64 := haddr ▸ bv64_and1_zero_of_mod8 hcanon.2.1
  have hnot : ¬ (s = 0#64 ∨ (s &&& 1#64) ≠ 0#64) := by simp [hs0, hs1]
  unfold DecObjRel at hdec
  rw [ite_eq_right hnot] at hdec
  rcases hdec with ⟨obj, hoMem, _, hbr⟩
  simp only [List.mem_singleton] at hoMem
  rw [hoMem] at hbr
  by_cases hrc1 : sObj.rc = 1#32
  · rw [ite_eq_left hrc1] at hbr ⊢
    rw [decColdRel_singleton_nil haddr hrc1 hbr]
    rfl
  · rw [ite_eq_right hrc1] at hbr ⊢
    rw [hbr]
    simp only [List.map_cons, List.map_nil, haddr, ↓reduceIte, lcnfHeap, sep_emp]

/-- Singleton string heap satisfies `RcSound` whenever the string is canonical. -/
public theorem rcSound_singleton_str {s : BitVec 64} {sObj : LcnfObj}
    (hcanon : StrCanon sObj) (haddr : sObj.addr = s) : RcSound s [sObj] := by
  rw [← handlesRcSound_singleton_iff]
  refine ⟨?_, ?_⟩
  · intro p hp _ f hf
    simp only [List.mem_singleton] at hp
    rw [hp] at hf
    simp [LcnfObj.childFields, hcanon.2.2.2.2.2.1, stringTag, closureTag, arrayTag] at hf
  · intro y hy hpos
    simp only [List.mem_singleton] at hy
    have hnp : nonPersistRefs [sObj] y.addr = 0 := by
      rw [hy]
      simp [nonPersistRefs, LcnfObj.childFields, hcanon.2.2.2.2.2.1,
        stringTag, closureTag, arrayTag]
    have hcnt : [s].count y.addr = 1 := by rw [hy, haddr]; simp
    rw [hnp, hcnt, hy]
    rw [hy] at hpos
    have hne0 : sObj.rc.toNat ≠ 0 := by
      intro h0
      have he : sObj.rc = 0#32 := BitVec.eq_of_toNat_eq h0
      rw [he] at hpos
      exact absurd hpos (by decide)
    omega

/-- Singleton canonical string heap is closed (strings have no child pointers). -/
public theorem lcnfHeapClosed_singleton_str {sObj : LcnfObj} (hcanon : StrCanon sObj) :
    lcnfHeapClosed [sObj] := by
  intro o ho f hf
  simp only [List.mem_singleton] at ho
  rw [ho] at hf
  simp [LcnfObj.childFields, hcanon.2.2.2.2.2.1, stringTag, closureTag, arrayTag] at hf

/-- Any element of `objs` at a different address remains in `objs.eraseIdx k1`. -/
public theorem l4b_mem_eraseIdx_of_addr_ne {objs : List LcnfObj} {k1 : Nat} (hk1 : k1 < objs.length)
    {o2 : LcnfObj} (h2 : o2 ∈ objs) (hne : o2.addr ≠ objs[k1].addr) :
    o2 ∈ objs.eraseIdx k1 := by
  obtain ⟨k2, hk2, hobj2⟩ := List.getElem_of_mem h2
  have hkNe : k2 ≠ k1 := by intro heq; apply hne; subst heq; rw [← hobj2]
  rw [List.eraseIdx_eq_take_drop_succ, List.mem_append]
  rcases Nat.lt_or_gt_of_ne hkNe with hlt | hgt
  · left
    have hltTake : k2 < (objs.take k1).length := by rw [List.length_take]; omega
    have heq : (objs.take k1)[k2] = o2 := by rw [List.getElem_take, hobj2]
    rw [← heq]
    exact List.getElem_mem hltTake
  · right
    have hltDrop : k2 - (k1 + 1) < (objs.drop (k1 + 1)).length := by
      rw [List.length_drop]; omega
    have heq : (objs.drop (k1 + 1))[k2 - (k1 + 1)] = o2 := by
      rw [← hobj2, List.getElem_drop]; congr 1; omega
    rw [← heq]
    exact List.getElem_mem hltDrop

/-- Replaces a single string object at index `k` under address uniqueness. -/
public theorem lcnfObjMem_mkStr_replace {objs : List LcnfObj} {k : Nat} (hk : k < objs.length)
    {sObj rObj : LcnfObj} (hobj : objs[k] = sObj)
    (hnd : (objs.map LcnfObj.addr).Nodup) :
    lcnfHeap (objs.map fun o => if o.addr = sObj.addr then rObj else o) =
      lcnfObjMem rObj ⋆ lcnfHeap (objs.eraseIdx k) := by
  have hset : objs.set k rObj = objs.map fun o => if o.addr = sObj.addr then rObj else o := by
    rw [← hobj]
    exact list_set_eq_map_of_nodup hk rObj hnd
  rw [← hset, lcnfHeap_focus (objs.set k rObj) (by simpa), List.getElem_set_self,
    ← lcnfHeap_eraseIdx (objs.set k rObj), eraseIdx_set_eq_self]

/-- Lower and upper bounds on `strGrowCap rc oldCap need`. -/
public theorem strGrowCap_props (rc : BitVec 32) (oldCap need : Nat)
    (hneed : need ≤ strMaxCap) :
    need ≤ strGrowCap rc oldCap need ∧ strGrowCap rc oldCap need ≤ strMaxCap := by
  unfold strGrowCap
  split <;> unfold strMaxCap at * <;> omega

/-- `strGrowCap` saturates to `strMaxCap` when doubling exceeds `strMaxCap`. -/
public theorem strGrowCap_case_dbl_cap {oldCap newSz : Nat}
    (hd : newSz + 1 < oldCap * 2) (hc : strMaxCap < oldCap * 2) :
    strGrowCap 1#32 oldCap (newSz + 1) = strMaxCap := by
  unfold strGrowCap strMaxCap at *; simp; omega

/-- `strGrowCap` doubles `oldCap` when `newSz + 1 < oldCap * 2 ≤ strMaxCap`. -/
public theorem strGrowCap_case_dbl {oldCap newSz : Nat}
    (hd : newSz + 1 < oldCap * 2) (hc : oldCap * 2 ≤ strMaxCap) :
    strGrowCap 1#32 oldCap (newSz + 1) = oldCap * 2 := by
  unfold strGrowCap strMaxCap at *; simp; omega

/-- `strGrowCap` returns `newSz + 1` when doubling is insufficient. -/
public theorem strGrowCap_case_new {oldCap newSz : Nat}
    (hd : oldCap * 2 ≤ newSz + 1) (hc : newSz + 1 ≤ strMaxCap) :
    strGrowCap 1#32 oldCap (newSz + 1) = newSz + 1 := by
  unfold strGrowCap strMaxCap at *; simp; omega

/-- Equal byte-slice comparison implies equal lengths. -/
public theorem cmpByteSlices_eq_one_len :
    ∀ (xs ys : List UInt8), cmpByteSlices xs ys = 1#64 → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpByteSlices] at h
  | _ :: _, [], h => by simp [cmpByteSlices] at h
  | x :: xs, y :: ys, h => by
    simp only [cmpByteSlices] at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp [cmpByteSlices_eq_one_len xs ys h]

/-- `Γ`-parametric WP lemma copying a string's payload from `lcnfHeap objs` into `region dst`. -/
public theorem str_copy_from_heap (Γ : Env)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    {objs : List LcnfObj} {sObj : LcnfObj}
    {dst s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {outs : List Ty} {Q : Post outs} {X : XPost} {kRest : Expr Val Cont outs}
    (hsMem : sObj ∈ objs) (hsAddr : sObj.addr = s) (hcanon : StrCanon sObj)
    (hm : (region dst (strPayload sObj).length ⋆ lcnfHeap objs ⋆ R) m)
    (hk : ∀ m', (bytes dst (strPayload sObj) ⋆ lcnfHeap objs ⋆ R) m' → wp Γ Q X kRest m') :
    wp Γ Q X
      (Expr.call "r2_mem_copy_bytes" (as := [i64, i64, i64]) (bs := [])
        (Arg.var dst, Arg.var (s + 32#64), Arg.var (BitVec.ofNat 64 (strPayload sObj).length), ())
        (fun _ => kRest)) m := by
  obtain ⟨k, hkLen, hobjk⟩ := List.getElem_of_mem hsMem
  have hfocus : lcnfHeap objs = lcnfObjMem sObj ⋆ lcnfHeap (objs.eraseIdx k) := by
    rw [lcnfHeap_focus objs hkLen, hobjk, ← lcnfHeap_eraseIdx objs]
  have hmExp : (bytes (s + 32#64) (strPayload sObj) ⋆
      (strRest sObj ⋆ lcnfHeap (objs.eraseIdx k) ⋆ region dst (strPayload sObj).length ⋆ R)) m := by
    rw [hfocus, strObj_eq_bytes_rest hcanon, hsAddr] at hm
    fperm hm
  have hszLt := str_payload_lt_max sObj hcanon
  have hszTo : (BitVec.ofNat 64 (strPayload sObj).length).toNat = (strPayload sObj).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold strMaxCap at hszLt; omega)]
  refine LeanQbe.T.wp_call_of_spec _ _ (hr2_mem_copy_bytes _ _ _ _ ?_)
  dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
  refine ⟨strPayload sObj, (strPayload sObj).length,
    strRest sObj ⋆ lcnfHeap (objs.eraseIdx k) ⋆ R, hszTo.symm, Nat.le_of_eq hszTo,
    by unfold strMaxCap at hszLt; omega, by fperm hmExp, fun m' hm' => ?_⟩
  rw [hszTo, Nat.sub_self, region_zero] at hm'
  simp only [sep_emp] at hm'
  have hmClose : (lcnfHeap objs ⋆ bytes dst (strPayload sObj) ⋆ R) m' := by
    rw [hfocus, strObj_eq_bytes_rest hcanon, hsAddr]
    fperm hm'
  exact hk m' (by fperm hmClose)

/-- Evaluates `(BitVec.ofNat 64 M - BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true`. -/
public theorem bv64_sub_ule_true {M a b : Nat} (hM : M < 2 ^ 64) (ha : a ≤ M) (hb : b < 2 ^ 64)
    (h : M - a ≤ b) :
    ((BitVec.ofNat 64 M - BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b)) = true := by
  have heq : (BitVec.ofNat 64 M - BitVec.ofNat 64 a).toNat = M - a := by
    rw [BitVec.toNat_sub_of_le]
    · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
    · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
      exact ha
  rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, heq, decide_eq_true_iff]
  exact h

/-- Evaluates `(BitVec.ofNat 64 M - BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false`. -/
public theorem bv64_sub_ule_false {M a b : Nat} (hM : M < 2 ^ 64) (ha : a ≤ M) (hb : b < 2 ^ 64)
    (h : ¬ (M - a ≤ b)) :
    ((BitVec.ofNat 64 M - BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b)) = false := by
  have heq : (BitVec.ofNat 64 M - BitVec.ofNat 64 a).toNat = M - a := by
    rw [BitVec.toNat_sub_of_le]
    · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
    · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
      exact ha
  rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, heq, decide_eq_false_iff_not]
  exact h

/-- String allocation byte count fits in 64 bits for any capacity `≤ strMaxCap`. -/
public theorem strAllocBytes_le_2pow64 (cap : Nat) (h : cap ≤ strMaxCap) :
    strAllocBytes cap ≤ 2 ^ 64 := by
  unfold strAllocBytes align8 strMaxCap at *; omega

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
