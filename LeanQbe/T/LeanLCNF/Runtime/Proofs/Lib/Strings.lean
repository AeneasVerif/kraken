/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared `Strings` Canonical Object, UTF-8, & Layout Lemmas (`Runtime.Proofs.Lib.Strings`)

Canonical well-formedness (`StrCanon.wf`, `ListConsCanon.wf`, `MpzCanon.wf`), constructor &
pure helper lemmas (`mkStrObj_canon`, `mkListConsObj_canon`, `utf8EncodeBytes_length`,
`natToDecimalBytes_pos`), plus shared String / ListCons / MPZ separation-logic layout helpers
for Wave 2 (`L4a`–`L4d`) proofs.

Zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

public theorem StrCanon.wf {o : LcnfObj} (h : StrCanon o) : o.Wf := by
  rcases h with ⟨h0, h8, hrc, hcs, ho, htag, ha1, hac, hcap, hsl, _, hlen⟩
  have htb : o.totalBytes = align8 (32 + o.cap) := by
    unfold LcnfObj.totalBytes; simp [htag, stringTag, arrayTag, sarrayTag]
  have hmin : rtMinObjBytes ≤ o.totalBytes := by
    rw [htb]; unfold rtMinObjBytes align8; omega
  have hmax : o.totalBytes < rtMaxObjBytes := by
    rw [htb]; unfold rtMaxObjBytes align8 strMaxCap at *; omega
  have hmod : o.totalBytes % 8 = 0 := by
    rw [htb]; unfold align8; omega
  refine ⟨h0, h8, hrc, by omega, by omega, by rw [htag]; decide, hmin, hmax, hmod, ?_⟩
  simp only [htag, stringTag, closureTag, arrayTag, sarrayTag,
    show (249 : Nat) ≠ 246 by decide, show (249 : Nat) ≠ 248 by decide, ↓reduceIte]
  unfold strMaxCap at hcap
  exact ⟨hcap, by omega, hlen, by omega⟩

public theorem ListConsCanon.wf {o : LcnfObj} (h : ListConsCanon o) : o.Wf := by
  rcases h with ⟨h0, h8, hrc, hcs, ho, htag, hf, hs⟩
  have htb : o.totalBytes = o.csSz := by
    unfold LcnfObj.totalBytes; simp [htag, listConsTag, arrayTag, sarrayTag, stringTag, mpzTag]
  refine ⟨h0, h8, hrc, by omega, by omega, by rw [htag]; decide, ?_, ?_, ?_, ?_⟩
  · rw [htb, hcs]; unfold rtMinObjBytes; omega
  · rw [htb, hcs]; unfold rtMaxObjBytes; omega
  · rw [htb, hcs]
  · simp [htag, listConsTag, closureTag, arrayTag, sarrayTag, stringTag, mpzTag,
      hf, ho, hs, hcs]

public theorem MpzCanon.wf {o : LcnfObj} (h : MpzCanon o) : o.Wf := by
  rcases h with ⟨h0, h8, hrc, hcs, ho, htag, hl, hac, hcap⟩
  have htb : o.totalBytes = 16 + 8 * o.cap := by
    unfold LcnfObj.totalBytes; simp [htag, arrayTag, sarrayTag, stringTag, mpzTag]
  refine ⟨h0, h8, hrc, by omega, by omega, by rw [htag]; decide, ?_, ?_, ?_, ?_⟩
  · rw [htb]; unfold rtMinObjBytes; omega
  · rw [htb]; unfold rtMaxObjBytes; omega
  · rw [htb]; omega
  · simp [htag, closureTag, arrayTag, sarrayTag, stringTag, mpzTag]
    exact ⟨hl, hcap, by omega⟩

public theorem utf8DecodeStepAt_pos {bs : List UInt8} {idx : Nat} (h : idx < bs.length) :
    1 ≤ utf8DecodeStepAt bs idx ∧ idx + utf8DecodeStepAt bs idx ≤ bs.length := by
  unfold utf8DecodeStepAt
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  dsimp only
  split
  · omega
  · split
    · split <;> omega
    · split
      · split <;> omega
      · split
        · split <;> omega
        · omega

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-! ## 1. Pure Constructor, UTF-8, & Decimal Lemmas -/

public theorem mkStrObj_canon {p : BitVec 64} {rc : BitVec 32} {cap len : Nat}
    {payload : List UInt8} (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0)
    (hrc : 0 ≤ rc.toInt) (hlen : payload.length + 1 ≤ cap) (hcap : cap ≤ strMaxCap)
    (hslen : len < 2 ^ 64) : StrCanon (mkStrObj p rc cap payload len) := by
  refine ⟨hp0, hp8, hrc, rfl, rfl, rfl, Nat.succ_pos _, hlen, hcap, ?_, ?_, hslen⟩
  · simp [mkStrObj]
  · simp [mkStrObj]

public theorem mkListConsObj_canon {p : BitVec 64} {rc : BitVec 32} {hd tl : BitVec 64}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0) (hrc : 0 ≤ rc.toInt) :
    ListConsCanon (mkListConsObj p rc hd tl) :=
  ⟨hp0, hp8, hrc, rfl, rfl, rfl, rfl, rfl⟩

public theorem utf8EncodeBytes_length (cp : Nat) :
    (utf8EncodeBytes cp).length = utf8LenNat cp := by
  unfold utf8EncodeBytes utf8LenNat
  by_cases h1 : cp ≤ 0x7f
  · simp [h1]
  · by_cases h2 : cp ≤ 0x7ff
    · simp [h1, h2]
    · by_cases h3 : cp ≤ 0xffff <;> simp [h1, h2, h3]

public theorem natToDecimalBytes_pos (n : Nat) : 1 ≤ (natToDecimalBytes n).length := by
  unfold natToDecimalBytes
  split
  · simp
  · next h =>
    have h1 : natDigitsRev n =
        UInt8.ofNat (48 + n % 10) :: natDigitsRev (n / 10) := by
      conv => lhs; unfold natDigitsRev
      simp [h]
    rw [h1]; simp

/-! ## 2. Pointer, Region, & String/ListCons/MPZ Layout Helpers -/

public theorem ptr_add_nat_r2b (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem bv64_add8_add8 (p : BitVec 64) : p + 8#64 + 8#64 = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

public theorem bv64_add8_add8_raw (p : BitVec 64) : p + 8#64 + 8 = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

public theorem bv64_add16_add8 (p : BitVec 64) : p + 16#64 + 8#64 = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

public theorem bv64_add24_add8 (p : BitVec 64) : p + 24#64 + 8#64 = p + 32#64 := by
  rw [BitVec.add_assoc]; rfl

public theorem region_pop_bytes {a : BitVec 64} {rem k : Nat} (hk : k ≤ rem)
    (hfit : rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a rem ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = k ∧
      (bytes a bs ⋆ region (a + BitVec.ofNat 64 k) (rem - k) ⋆ R) m := by
  have hsp : region a rem = region a k ⋆ region (a + BitVec.ofNat 64 k) (rem - k) := by
    conv => lhs; rw [show rem = k + (rem - k) by omega]
    exact region_split (by omega)
  rw [hsp, sep_assoc] at hm
  have hrk : ∀ f, region a k f → ∃ bs : List UInt8, bs.length = k ∧ bytes a bs f :=
    fun _ ⟨bs, hl, hm1⟩ => ⟨bs, hl, hm1.symm⟩
  obtain ⟨bs, hm1⟩ := sep_ex_l.mp (sep_mono hrk hm)
  obtain ⟨hbsLen, hm2⟩ := sep_pure_l.mp hm1
  change (bytes a bs ⋆ _) m at hm2
  exact ⟨bs, hbsLen, by fperm hm2⟩

public theorem region_to_array64_sep {a : BitVec 64} {n : Nat} (hfit : 8 * n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a (8 * n) ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = n ∧ (array64 a xs ⋆ R) m := by
  framecalc [→ region_to_array64]

public theorem strAllocBytes_ge (cap : Nat) : 32 + cap ≤ strAllocBytes cap := by
  unfold strAllocBytes align8; omega

public theorem strAllocBytes_mod8 (cap : Nat) : strAllocBytes cap % 8 = 0 := by
  unfold strAllocBytes align8; omega

public theorem str_sz_mask_toNat (cap : BitVec 64) (hcap : cap.toNat ≤ strMaxCap) :
    ((32 + cap + 7 &&& 18446744073709551608 : BitVec 64)).toNat = strAllocBytes cap.toNat := by
  rw [show (18446744073709551608 : BitVec 64) = ~~~7#64 from by decide,
    bv64_and_not7_eq]
  have hlt : 32 + cap.toNat + 7 < 2 ^ 64 := by unfold strMaxCap at hcap; omega
  have hsum : (32 + cap + 7 : BitVec 64).toNat = 32 + cap.toNat + 7 := by
    simp only [BitVec.toNat_add]
    rw [show (32 : BitVec 64).toNat = 32 from rfl, show (7 : BitVec 64).toNat = 7 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsum]
  unfold strAllocBytes align8
  omega

public theorem mpz_sz_mask_toNat (cap : BitVec 64) (hcap : cap.toNat ≤ 33554429) :
    ((16 : BitVec 64) + 8 * cap).toNat = mpzAllocBytes cap.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  rw [show (8 : BitVec 64).toNat = 8 from rfl, show (16 : BitVec 64).toNat = 16 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rfl

public theorem lcnfObjMem_string_eq {o : LcnfObj} (h : o.tag = stringTag) :
    lcnfObjMem o =
      cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
        cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
        cell64 (o.addr + 24#64) (BitVec.ofNat 64 o.strLen) ⋆
        bytes (o.addr + 32#64) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (32 + o.scalarData.length))
          (o.totalBytes - (32 + o.scalarData.length)) := by
  unfold lcnfObjMem
  rw [ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide),
    ite_eq_right (by rw [h]; decide), ite_eq_left h]

public theorem mkStrObj_totalBytes (r : BitVec 64) (rc : BitVec 32) (cap len : Nat)
    (payload : List UInt8) :
    (mkStrObj r rc cap payload len).totalBytes = strAllocBytes cap := by
  unfold LcnfObj.totalBytes mkStrObj strAllocBytes
  simp [stringTag, arrayTag, sarrayTag]

public theorem mkStrObj_header (r : BitVec 64) (cap len : Nat) (payload : List UInt8) :
    (mkStrObj r 1#32 cap payload len).header = strHeaderWord := by
  dsimp only [LcnfObj.header, mkStrObj, strHeaderWord, stringTag]
  decide

public theorem mkStrObj_mem_of_parts {r : BitVec 64} {cap len : Nat} {payload : List UInt8}
    {m : Mem 64} {R : Mem 64 → Prop} (hcap : cap ≤ strMaxCap)
    (hfit : payload.length + 1 ≤ cap)
    (hm : (cell64 r strHeaderWord ⋆
      cell64 (r + 8#64) (BitVec.ofNat 64 (payload.length + 1)) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (r + 24#64) (BitVec.ofNat 64 len) ⋆
      bytes (r + 32#64) payload ⋆
      bytes (r + 32#64 + BitVec.ofNat 64 payload.length) [(0 : UInt8)] ⋆
      region (r + 32#64 + BitVec.ofNat 64 payload.length + 1#64)
        (strAllocBytes cap - (32 + payload.length + 1)) ⋆ R) m) :
    (lcnfObjMem (mkStrObj r 1#32 cap payload len) ⋆ R) m := by
  rw [lcnfObjMem_string_eq rfl, mkStrObj_header, mkStrObj_totalBytes]
  dsimp only [mkStrObj]
  have hfit64 : payload.length + 1 ≤ 2 ^ 64 := by unfold strMaxCap at hcap; omega
  rw [bytes_append (r + 32#64) payload [(0 : UInt8)] (by simpa using hfit64)]
  framecalc [-FC.cell64_eq_bytes, -FC.region_open]

public theorem strPayload_length {o : LcnfObj} (hc : StrCanon o) :
    (strPayload o).length = o.arrSize - 1 := by
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, hsl, _, _⟩
  unfold strPayload
  rw [List.length_dropLast, hsl]

public theorem str_scalarData_eq_payload_nul {o : LcnfObj} (hc : StrCanon o) :
    o.scalarData = strPayload o ++ [(0 : UInt8)] := by
  rcases hc with ⟨_, _, _, _, _, _, ha1, _, _, hsl, hlast, _⟩
  unfold strPayload
  have hne : o.scalarData ≠ [] := by intro h; simp [h] at hsl; omega
  have hspec := List.dropLast_concat_getLast hne
  have hgl : o.scalarData.getLast hne = 0 := by
    have h1 := List.getLast?_eq_some_getLast hne
    rw [hlast] at h1
    injection h1 with h2
    exact h2.symm
  rw [← hgl]
  exact hspec.symm

public theorem lcnfObjMem_string_elim {o : LcnfObj} (hc : StrCanon o)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    (cell64 o.addr o.header ⋆
      cell64 (o.addr + 8#64) (BitVec.ofNat 64 ((strPayload o).length + 1)) ⋆
      cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
      cell64 (o.addr + 24#64) (BitVec.ofNat 64 o.strLen) ⋆
      bytes (o.addr + 32#64) (strPayload o) ⋆
      bytes (o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length) [(0 : UInt8)] ⋆
      region (o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length + 1#64)
        (strAllocBytes o.cap - (32 + (strPayload o).length + 1)) ⋆ R) m := by
  have hplen : (strPayload o).length = o.arrSize - 1 := strPayload_length hc
  have hdata : o.scalarData = strPayload o ++ [(0 : UInt8)] := str_scalarData_eq_payload_nul hc
  rcases hc with ⟨_, _, _, _, _, htag, ha1, _, hcap, hsl, _, _⟩
  have htb : o.totalBytes = strAllocBytes o.cap := by
    unfold LcnfObj.totalBytes strAllocBytes; simp [htag, stringTag, arrayTag, sarrayTag]
  have hfit64 : (strPayload o).length + 1 ≤ 2 ^ 64 := by unfold strMaxCap at hcap; omega
  rw [lcnfObjMem_string_eq htag, htb, hdata, bytes_append _ _ _ (by simpa using hfit64)] at hm
  framecalc [-FC.cell64_eq_bytes, -FC.region_open]

public theorem lcnfObjMem_listCons_eq {o : LcnfObj} (hc : ListConsCanon o) :
    ∃ hd tl, o.fields = [hd, tl] ∧
      lcnfObjMem o =
        cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) hd ⋆ cell64 (o.addr + 16#64) tl := by
  rcases hc with ⟨_, _, _, hcs, ho, htag, hf, hs⟩
  obtain ⟨hd, tl, hft⟩ : ∃ hd tl, o.fields = [hd, tl] := by
    match o.fields, hf with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  refine ⟨hd, tl, hft, ?_⟩
  unfold lcnfObjMem
  rw [ite_eq_right (by rw [htag]; decide), ite_eq_right (by rw [htag]; decide),
    ite_eq_right (by rw [htag]; decide), ite_eq_right (by rw [htag]; decide),
    ite_eq_right (by rw [htag]; decide)]
  dsimp only
  rw [hft, hs, hcs]
  simp only [List.length_cons, List.length_nil, Nat.add_zero, Nat.mul_succ, Nat.mul_zero,
    Nat.add_assoc]
  rw [show 24 - 24 = 0 by decide, region_zero, bytes_nil_eq,
    array64_cons, array64_cons, array64_nil, bv64_add8_add8_raw]
  ext m
  simp only [sep_emp, sep_assoc]

public theorem mkListConsObj_header (p : BitVec 64) (hd tl : BitVec 64) :
    (mkListConsObj p 1#32 hd tl).header = listConsHeaderWord := by
  dsimp only [LcnfObj.header, mkListConsObj, listConsHeaderWord, listConsTag]
  decide

public theorem mkListConsObj_mem {p hd tl : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0)
    (hm : (cell64 p listConsHeaderWord ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl ⋆ R) m) :
    (lcnfObjMem (mkListConsObj p 1#32 hd tl) ⋆ R) m := by
  have hc : ListConsCanon (mkListConsObj p 1#32 hd tl) :=
    mkListConsObj_canon hp0 hp8 (by decide)
  obtain ⟨h1, t1, hft, hmem⟩ := lcnfObjMem_listCons_eq hc
  dsimp only [mkListConsObj] at hft
  injection hft with h_hd hft2
  injection hft2 with h_tl _
  subst h_hd; subst h_tl
  rw [hmem, mkListConsObj_header]
  exact hm

public theorem r2b_lcnfObjMem_mpz_eq {o : LcnfObj} (h : o.tag = mpzTag) :
    lcnfObjMem o =
      cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) o.mpzMeta ⋆
        array64 (o.addr + 16#64) o.limbs :=
  lcnfObjMem_mpz_eq h

public theorem mkMpzObj_header (p : BitVec 64) (cap sz : Nat) (limbs : List (BitVec 64)) :
    ({ addr := p, rc := 1#32, csSz := 0, other := 0, tag := mpzTag,
       cap := cap, arrSize := sz, limbs := limbs : LcnfObj }).header = mpzHeaderWord := by
  dsimp only [LcnfObj.header, mpzHeaderWord, mpzTag]
  decide

public theorem obj_rc_of_mask_eq1 {o : LcnfObj} (hwf : o.Wf)
    (hm : (o.header &&& 4294967295#64) = 1#64) : o.rc = 1#32 :=
  ba_rc_of_mask_eq1 hwf hm

public theorem obj_rc_ne1_of_mask {o : LcnfObj} (hwf : o.Wf)
    (hm : (o.header &&& 4294967295#64) ≠ 1#64) : o.rc ≠ 1#32 :=
  ba_rc_ne1_of_mask hwf hm

public theorem header_and_mask_eq_rc (o : LcnfObj) (hwf : o.Wf) :
    o.header &&& 4294967295#64 = BitVec.ofNat 64 o.rc.toNat :=
  LcnfObj.header_rc o hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2.1

public theorem str_sz_lt_max_iff (sObj : LcnfObj) (hc : StrCanon sObj) :
    (BitVec.ofNat 64 (strPayload sObj).length).toNat < 268435415 := by
  have hplen := strPayload_length hc
  rcases hc with ⟨_, _, _, _, _, _, _, hac, hcap, hsl, _, _⟩
  rw [hplen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · unfold strMaxCap at hcap; omega
  · unfold strMaxCap at hcap; omega

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
