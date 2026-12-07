/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState

/-!
# Shared `Containers` L3a Helpers (`Runtime.Proofs.Containers.L3aHelpers`)

Provides:
1. `BaCanon.arrSize_lt_64`, `BaCanon.cap_lt_64`, and `RtC0State.workCap_eq_of_preservesMeta`
   dot-notation helpers in `LeanQbe.T.LeanLCNF`.
2. `@[c0_load]` / `@[c0_store]` wrappers over `Runtime.Proofs.Lib.Containers` for legacy
   `lc_hcstep` compatibility (`LcnfC0ContainersProof3`, `LcnfC0StringsProof*`).
3. Shared `ByteArray` header/field load helpers and `obj_rc_mask_toNat` used across `L3a`
   leaves (`0` `Src` imports, `0` legacy imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public theorem BaCanon.arrSize_lt_64 {o : LcnfObj} (hc : BaCanon o) : o.arrSize < 2 ^ 64 := by
  have := hc.2.2.2.2.2.2.2.1
  have := hc.2.2.2.2.2.2.2.2
  unfold baMaxCap at *; omega

public theorem BaCanon.cap_lt_64 {o : LcnfObj} (hc : BaCanon o) : o.cap < 2 ^ 64 := by
  have := hc.2.2.2.2.2.2.2.2
  unfold baMaxCap at *; omega

public theorem RtC0State.workCap_eq_of_preservesMeta {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.workCap = st.workCap :=
  Runtime.Proofs.Lib.workCap_eq_of_preservesMeta h

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

@[c0_load] public theorem r2_c0_load_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m i64 a = some v :=
  loadVal_cell64 h

@[c0_store] public theorem r2_c0_store_cell64 {a v0 : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell64 a v0 ⋆ R) m) :
    storeOk m i64 a ∧ (cell64 a v ⋆ R) (storeMem m i64 a v) :=
  store_cell64 v h

@[c0_load] public theorem r2_c0_load_cell64_add8 {a v : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 (a + 8#64) v ⋆ R) m) :
    loadVal m i64 (a + 8#64) = some v :=
  loadVal_cell64 h

@[c0_store] public theorem r2_c0_store_cell64_add8 {a v0 : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell64 (a + 8#64) v0 ⋆ R) m) :
    storeOk m i64 (a + 8#64) ∧ (cell64 (a + 8#64) v ⋆ R) (storeMem m i64 (a + 8#64) v) :=
  store_cell64 v h

@[c0_load] public theorem r2_c0_load_cell64_add16 {a v : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 (a + 16#64) v ⋆ R) m) :
    loadVal m i64 (a + 16#64) = some v :=
  loadVal_cell64 h

@[c0_store] public theorem r2_c0_store_cell64_add16 {a v0 : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell64 (a + 16#64) v0 ⋆ R) m) :
    storeOk m i64 (a + 16#64) ∧ (cell64 (a + 16#64) v ⋆ R) (storeMem m i64 (a + 16#64) v) :=
  store_cell64 v h

@[c0_load] public theorem r2_c0_load_array64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 8#64 * i) = some (xs[i.toNat]'hi) :=
  r2_load_array64_mul8 h hi

@[c0_store] public theorem r2_c0_store_array64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 8#64 * i) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + 8#64 * i) v) :=
  r2_store_array64_mul8 v h hi

@[c0_load] public theorem r2_c0_load_array64_add24_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 24#64) xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 24#64 + 8#64 * i) = some (xs[i.toNat]'hi) :=
  r2_load_array64_add24_mul8 h hi

@[c0_store] public theorem r2_c0_store_array64_add24_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 24#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 24#64 + 8#64 * i) ∧
      (array64 (a + 24#64) (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + 24#64 + 8#64 * i) v) :=
  r2_store_array64_add24_mul8 v h hi

@[c0_load] public theorem r2_c0_load_bytes_bv {a i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i) = some (BitVec.ofNat 8 (bs[i.toNat]'hi).toNat) :=
  r2_load_bytes_bv h hi hlen

@[c0_load] public theorem r2_c0_load_bytes_add24 {a i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes (a + 24#64) bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + 24#64 + i) = some (BitVec.ofNat 8 (bs[i.toNat]'hi).toNat) :=
  r2_c0_load_bytes_bv h hi hlen

@[c0_store] public theorem r2_c0_store_bytes_bv {a i : BitVec 64} {bs : List UInt8} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bytes a bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    storeOk m i8 (a + i) ∧
      (bytes a (bs.set i.toNat (UInt8.ofNat v.toNat)) ⋆ R) (storeMem m i8 (a + i) v) :=
  store_bytes_at_bv v hi hlen hm

@[c0_store] public theorem r2_c0_store_bytes_add24 {a i : BitVec 64} {bs : List UInt8}
    (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64} (hm : (bytes (a + 24#64) bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    storeOk m i8 (a + 24#64 + i) ∧
      (bytes (a + 24#64) (bs.set i.toNat (UInt8.ofNat v.toNat)) ⋆ R)
        (storeMem m i8 (a + 24#64 + i) v) :=
  store_bytes_at_bv v hi hlen hm

public theorem obj_rc_mask_toNat (o : LcnfObj) (hwf : o.Wf) :
    (o.header &&& 4294967295#64).toNat = o.rc.toNat ∧ o.rc.toNat < 2147483648 := by
  have hrcEq := LcnfObj.header_rc o hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2.1
  have h0 := hwf.2.2.1
  have hlt := o.rc.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h0
  refine ⟨?_, by split at h0 <;> omega⟩
  rw [hrcEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]

public theorem uint8_ofNat_truncate8 (w : BitVec 64) :
    UInt8.ofNat (BitVec.truncate 8 w).toNat = UInt8.ofNat w.toNat := by
  apply UInt8.eq_of_toFin_eq
  apply Fin.ext
  change (BitVec.setWidth 8 w).toNat % 256 = w.toNat % 256
  simp [BitVec.toNat_setWidth]

public theorem ba_load_header_mid {o : LcnfObj} {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ lcnfObjMem o ⋆ R) m) : loadVal m i64 o.addr = some o.header :=
  r2_lcnfObjMem_load_header (R := A ⋆ R) (sep_cast hm (by ac_rfl))

public theorem ba_load_sz {o : LcnfObj} (hc : BaCanon o) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 8#64) = some (BitVec.ofNat 64 o.arrSize) := by
  have hmS := lcnfObjMem_sarray_elim hc hm
  exact r2_c0_load_cell64_add8 (R := cell64 o.addr o.header ⋆
    cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
    bytes (o.addr + 24#64) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
      (baAllocBytes o.cap - (24 + o.scalarData.length)) ⋆ R) (sep_cast hmS (by ac_rfl))

public theorem ba_load_sz_mid {o : LcnfObj} (hc : BaCanon o) {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 8#64) = some (BitVec.ofNat 64 o.arrSize) :=
  ba_load_sz hc (R := A ⋆ R) (sep_cast hm (by ac_rfl))

public theorem ba_load_cap_mid {o : LcnfObj} (hc : BaCanon o) {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 16#64) = some (BitVec.ofNat 64 o.cap) := by
  have hmS := lcnfObjMem_sarray_elim hc (R := A ⋆ R) (sep_cast hm (by ac_rfl))
  exact r2_c0_load_cell64_add16 (R := cell64 o.addr o.header ⋆
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
    bytes (o.addr + 24#64) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
      (baAllocBytes o.cap - (24 + o.scalarData.length)) ⋆ A ⋆ R) (sep_cast hmS (by ac_rfl))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
