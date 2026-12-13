/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Spec.Core
public import LeanQbe.T.Examples.Cec.Witness.Spec.HdrRecord
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Model
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Common
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Witness Checker Memory Bridges & Arena Lemmas (`Cec/Witness/Proofs/Common.lean`)

Provides:
- `WitDescState` ↔ `Spec.WitDesc` and `WcCtxState` ↔ `Spec.WcCtx` bijections (`witDescMem_eq_At`,
  `wcCtxMem_eq_At`)
- `wcArenaMem` construction from `region` and collapse back to `bytesMem`
- Pure `parseAiger19` assembly helper allowing `C ≥ 0` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs (align8_bv64_mask)
open LeanQbe.T.Examples.Cec.Ref (u32LE u32sLE)
open LeanQbe.T.Examples.Cec.Witness.Spec

/-! ## 1. `WitDescState` ↔ `Spec.WitDesc` -/

@[expose] public def toWitDesc (d : WitDescState) : Spec.WitDesc :=
  { aig_ptr := d.aig_ptr, aig_len := d.aig_len
  , wit_ptr := d.wit_ptr, wit_len := d.wit_len
  , work_ptr := d.work_ptr, work_cap := d.work_cap }

@[simp] public theorem witDescState_u64s_len (d : WitDescState) : d.u64s.length = 6 := rfl

/-! ## 2. `WcCtxState` ↔ `Spec.WcCtx` Bijection & Footprints -/

@[expose] public def toWcCtx (s : WcCtxState) : Spec.WcCtx :=
  { aig_ptr := s.aig_ptr, aig_len := s.aig_len, aig_pos := s.aig_pos
  , wit_ptr := s.wit_ptr, wit_len := s.wit_len, wit_pos := s.wit_pos
  , work_ptr := s.work_ptr, work_cap := s.work_cap
  , lnxt := s.lnxt, lrst := s.lrst, bad := s.bad, cons := s.cons
  , ands := s.ands, val := s.val, state := s.state
  , M := s.M, I := s.I, L := s.L, O := s.O, A := s.A
  , B := s.B, C := s.C, J := s.J, F := s.F
  , n_bad := s.n_bad, prop := s.prop, _pad := s._pad }

@[expose] public def ofWcCtx (r : Spec.WcCtx) : WcCtxState :=
  { aig_ptr := r.aig_ptr, aig_len := r.aig_len, aig_pos := r.aig_pos
  , wit_ptr := r.wit_ptr, wit_len := r.wit_len, wit_pos := r.wit_pos
  , work_ptr := r.work_ptr, work_cap := r.work_cap
  , lnxt := r.lnxt, lrst := r.lrst, bad := r.bad, cons := r.cons
  , ands := r.ands, val := r.val, state := r.state
  , M := r.M, I := r.I, L := r.L, O := r.O, A := r.A
  , B := r.B, C := r.C, J := r.J, F := r.F
  , n_bad := r.n_bad, prop := r.prop, _pad := r._pad }

@[simp] public theorem ofWcCtx_toWcCtx (s : WcCtxState) : ofWcCtx (toWcCtx s) = s := by
  cases s; rfl
@[simp] public theorem toWcCtx_ofWcCtx (r : Spec.WcCtx) : toWcCtx (ofWcCtx r) = r := by
  cases r; rfl
@[simp] public theorem wcCtxState_u64s_len (s : WcCtxState) : s.u64s.length = 15 := rfl
@[simp] public theorem wcCtxState_u32s_len (s : WcCtxState) : s.u32s.length = 12 := rfl
@[simp] public theorem toWcCtx_toBytes_len (s : WcCtxState) :
    (toWcCtx s).toBytes.length = wcCtxBytesNat :=
  Spec.WcCtx.toBytes_length (toWcCtx s)

private theorem wcCtx_bytesOf_eq_toBytes (s : WcCtxState) :
    bytesOf (t := i64) s.u64s ++ bytesOf (t := i32) s.u32s = (toWcCtx s).toBytes := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  simp only [WcCtxState.u64s, WcCtxState.u32s, bytesOf, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, FC.RegionBytes.toInt_i64_setWidth, FC.RegionBytes.toInt_i32_setWidth,
    hb8, hb4, Spec.WcCtx.toBytes, toWcCtx, List.append_assoc]

public theorem wcCtxMem_eq_At (cx : BitVec 64) (s : WcCtxState) :
    wcCtxMem cx s = Eq ((toWcCtx s).At cx) := by
  have hu64 : 8 * s.u64s.length ≤ 2 ^ 64 := by rw [wcCtxState_u64s_len]; decide
  have hu32 : 4 * s.u32s.length ≤ 2 ^ 64 := by rw [wcCtxState_u32s_len]; decide
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  have hl1 : (bytesOf (t := i64) s.u64s).length = 120 := by
    rw [bytesOf_length, hb8, wcCtxState_u64s_len]
  have hl2 : (bytesOf (t := i32) s.u32s).length = 48 := by
    rw [bytesOf_length, hb4, wcCtxState_u32s_len]
  have h120 : (120#64 : BitVec 64) = BitVec.ofNat 64 (bytesOf (t := i64) s.u64s).length := by
    rw [hl1]
  unfold wcCtxMem
  rw [FC.RegionBytes.array64_eq_bytes cx s.u64s hu64,
    FC.RegionBytes.array_i32_eq_bytes (cx + 120#64) s.u32s hu32]
  rw [← bytesMem_eq_bytes cx _ (by rw [hl1]; decide),
    ← bytesMem_eq_bytes (cx + 120#64) _ (by rw [hl2]; decide)]
  rw [h120, ← bytesMem_append]
  rw [bytesMem_eq_bytes cx _ (by simp [hl1, hl2])]
  rw [wcCtx_bytesOf_eq_toBytes s]
  rfl

public theorem witDescMem_eq_At (dp : BitVec 64) (d : WitDescState) :
    witDescMem dp d = Eq ((toWitDesc d).At dp) := by
  have hb8 : i64.bytes = 8 := by decide
  have hu64 : 8 * d.u64s.length ≤ 2 ^ 64 := by simp
  unfold witDescMem
  rw [FC.RegionBytes.array64_eq_bytes dp d.u64s hu64]
  have hby : bytesOf (t := i64) d.u64s = (toWitDesc d).toBytes := by
    simp only [WitDescState.u64s, bytesOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, FC.RegionBytes.toInt_i64_setWidth, hb8, Spec.WitDesc.toBytes,
      toWitDesc, List.append_assoc]
  rw [hby]
  rfl

public theorem region_to_wcCtxMem_frame {cx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region cx wcCtxBytesNat ⋆ R) m) : ∃ s : WcCtxState, (wcCtxMem cx s ⋆ R) m := by
  obtain ⟨r, hr⟩ := Spec.WcCtx.of_region_frame hm
  refine ⟨ofWcCtx r, ?_⟩
  rwa [wcCtxMem_eq_At, toWcCtx_ofWcCtx]

/-! ## 3. `wcArenaMem` Split & Collapse Helpers -/

private theorem wc_le_align8 (k : Nat) : k ≤ align8Nat k := by
  unfold align8Nat
  have hm : (k + 7) % 8 ≤ 7 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have hd : 8 * ((k + 7) / 8) + (k + 7) % 8 = k + 7 := Nat.div_add_mod (k + 7) 8
  have hle : k + 7 ≤ ((k + 7) / 8) * 8 + 7 :=
    calc k + 7 = 8 * ((k + 7) / 8) + (k + 7) % 8 := hd.symm
      _ ≤ 8 * ((k + 7) / 8) + 7 := Nat.add_le_add_left hm _
      _ = ((k + 7) / 8) * 8 + 7 := by rw [Nat.mul_comm]
  exact Nat.le_of_add_le_add_right hle

private theorem wc_align8_le_u64 {k : Nat} (hk : k ≤ 2 ^ 40) : align8Nat k ≤ 2 ^ 64 := by
  unfold align8Nat
  exact Nat.le_trans (Nat.div_mul_le_self (k + 7) 8)
    (Nat.le_trans (Nat.add_le_add_right hk 7) (by decide))

private theorem wc_align8_4u32 (x : BitVec 32) : align8Nat (4 * x.toNat) ≤ 2 ^ 64 :=
  wc_align8_le_u64 (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt x.isLt)) (by decide))

private theorem wc_align8_u32 (x : BitVec 32) : align8Nat x.toNat ≤ 2 ^ 64 :=
  wc_align8_le_u64 (Nat.le_trans (Nat.le_of_lt x.isLt) (by decide))

private theorem wc_align8_m1 (x : BitVec 32) : align8Nat (x.toNat + 1) ≤ 2 ^ 64 :=
  wc_align8_le_u64 (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt x.isLt) 1) (by decide))

private theorem wc_arr32_pad_to_region {p : BitVec 64} {ws : List (BitVec 32)} {k : Nat}
    (hl : ws.length = k) (hf : align8Nat (4 * k) ≤ 2 ^ 64) {m : Mem 64}
    (hm : (array (t := i32) p ws ⋆
      region (p + BitVec.ofNat 64 (4 * k)) (align8Nat (4 * k) - 4 * k)) m) :
    region p (align8Nat (4 * k)) m := by
  have hle := wc_le_align8 (4 * k)
  rw [← region_merge_of_sum (a := p) (n1 := 4 * k) (n2 := align8Nat (4 * k) - 4 * k)
    rfl (Nat.add_sub_of_le hle) hf]
  exact sep_mono (fun _ => array_i32_to_region_len hl (Nat.le_trans hle hf)) hm

private theorem wc_bytes_pad_to_region {p : BitVec 64} {bs : List UInt8} {k : Nat}
    (hl : bs.length = k) (hf : align8Nat k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (bytesMem p bs ⋆ region (p + BitVec.ofNat 64 k) (align8Nat k - k)) m) :
    region p (align8Nat k) m := by
  have hle := wc_le_align8 k
  rw [← region_merge_of_sum (a := p) (n1 := k) (n2 := align8Nat k - k)
    rfl (Nat.add_sub_of_le hle) hf]
  exact sep_mono (fun _ => bytesMem_to_region_len hl (Nat.le_trans hle hf)) hm

private theorem wc_sep_pad {P Q R S S' : Mem 64 → Prop}
    (h : ∀ m1, (P ⋆ Q) m1 → R m1) (hS : ∀ m2, S m2 → S' m2)
    (m : Mem 64) (hm : (P ⋆ (Q ⋆ S)) m) : (R ⋆ S') m := by
  rw [← sep_assoc] at hm
  exact sep_mono2 h hS m hm

private theorem wcArenaPre_to_region_core {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hLn : lnxt.length = s.L.toNat) (hLr : lrst.length = s.L.toNat)
    (hBd : bad.length = s.n_bad.toNat) (hCn : cons.length = s.C.toNat)
    (hAn : ands.length = 2 * s.A.toNat) (hVl : val.length = s.M.toNat + 1)
    (hSt : st.length = s.L.toNat)
    (hm : (wcCtxMem s.work_ptr s ⋆
      (array (t := i32) s.lnxt lnxt ⋆
      (region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat))
        (align8Nat (4 * s.L.toNat) - 4 * s.L.toNat) ⋆
      (bytesMem s.lrst lrst ⋆
      (region (s.lrst + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
      (array (t := i32) s.bad bad ⋆
      (region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat))
        (align8Nat (4 * s.n_bad.toNat) - 4 * s.n_bad.toNat) ⋆
      (array (t := i32) s.cons cons ⋆
      (region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat))
        (align8Nat (4 * s.C.toNat) - 4 * s.C.toNat) ⋆
      (array (t := i32) s.ands ands ⋆
      (bytesMem s.val val ⋆
      (region (s.val + BitVec.ofNat 64 (s.M.toNat + 1))
        (align8Nat (s.M.toNat + 1) - (s.M.toNat + 1)) ⋆
      (bytesMem s.state st ⋆
      (region (s.state + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
      R)))))))))))))) m) :
    (region s.work_ptr (wcNeedBytes s) ⋆ R) m := by
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hStP, hNeed⟩
  have hNeed64 : wcNeedBytes s ≤ 2 ^ 64 := Nat.le_trans hNeed (Nat.le_of_lt s.work_cap.isLt)
  have hCtxR : ∀ m1, wcCtxMem s.work_ptr s m1 → region s.work_ptr wcCtxBytesNat m1 := by
    rw [wcCtxMem_eq_At]; exact fun _ h => toWcCtx_toBytes_len s ▸ bytes_to_region h
  have h8A : 4 * (2 * s.A.toNat) = 8 * s.A.toNat := by
    rw [← Nat.mul_assoc]
  have h8ALe : 4 * (2 * s.A.toNat) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 (Nat.le_of_lt s.A.isLt)))
      (by decide)
  have hAndsR : ∀ m1, array (t := i32) s.ands ands m1 → region s.ands (8 * s.A.toNat) m1 :=
    fun _ h => h8A ▸ array_i32_to_region_len hAn h8ALe h
  have hSeq : (SliceCarve.regionSeq
      [ (s.work_ptr, wcCtxBytesNat)
      , (s.lnxt, align8Nat (4 * s.L.toNat))
      , (s.lrst, align8Nat s.L.toNat)
      , (s.bad, align8Nat (4 * s.n_bad.toNat))
      , (s.cons, align8Nat (4 * s.C.toNat))
      , (s.ands, 8 * s.A.toNat)
      , (s.val, align8Nat (s.M.toNat + 1))
      , (s.state, align8Nat s.L.toNat) ] ⋆ R) m := by
    simp only [SliceCarve.regionSeq, sep_emp, sep_assoc]
    exact sep_mono2 hCtxR (wc_sep_pad (fun _ => wc_arr32_pad_to_region hLn (wc_align8_4u32 _))
      (wc_sep_pad (fun _ => wc_bytes_pad_to_region hLr (wc_align8_u32 _))
      (wc_sep_pad (fun _ => wc_arr32_pad_to_region hBd (wc_align8_4u32 _))
      (wc_sep_pad (fun _ => wc_arr32_pad_to_region hCn (wc_align8_4u32 _))
      (sep_mono2 hAndsR
      (wc_sep_pad (fun _ => wc_bytes_pad_to_region hVl (wc_align8_m1 _))
      (wc_sep_pad (fun _ => wc_bytes_pad_to_region hSt (wc_align8_u32 _))
      (fun _ => id)))))))) m hm
  have hSum : (List.map Prod.snd
      [ (s.work_ptr, wcCtxBytesNat)
      , (s.lnxt, align8Nat (4 * s.L.toNat))
      , (s.lrst, align8Nat s.L.toNat)
      , (s.bad, align8Nat (4 * s.n_bad.toNat))
      , (s.cons, align8Nat (4 * s.C.toNat))
      , (s.ands, 8 * s.A.toNat)
      , (s.val, align8Nat (s.M.toNat + 1))
      , (s.state, align8Nat s.L.toNat) ]).sum = wcNeedBytes s := by
    simp only [List.map, List.sum, List.foldr_cons, List.foldr_nil, Nat.add_zero]
    unfold wcNeedBytes; simp only [Nat.add_assoc]
  refine SliceCarve.region_merge_many ?_ hSum hNeed64 hSeq
  exact ⟨rfl, hLnxt, hLrst, hBad, hCons, hAnds, hVal, hStP, trivial⟩

/-- Collapse the fixed witness-arena prefix (ctx + model arrays + pads) into a single
`region s.work_ptr (wcNeedBytes s)` via `SliceCarve.region_merge_many`. -/
public theorem wcArenaPre_to_region {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hLn : lnxt.length = s.L.toNat) (hLr : lrst.length = s.L.toNat)
    (hBd : bad.length = s.n_bad.toNat) (hCn : cons.length = s.C.toNat)
    (hAn : ands.length = 2 * s.A.toNat) (hVl : val.length = s.M.toNat + 1)
    (hSt : st.length = s.L.toNat)
    (hm0 : (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      wcArenaPads s ⋆ R) m) :
    (region s.work_ptr (wcNeedBytes s) ⋆ R) m := by
  unfold wcArenaPads at hm0
  exact wcArenaPre_to_region_core hPtrs hLn hLr hBd hCn hAn hVl hSt (by fperm hm0)

private theorem wc_region_to_arr32_pad_tail {p : BitVec 64} {k : Nat}
    (hk : align8Nat (4 * k) ≤ 2 ^ 64) {S : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p (align8Nat (4 * k)) ⋆ S) m) :
    ∃ ws : List (BitVec 32), ws.length = k ∧
      (array (t := i32) p ws ⋆
        (region (p + BitVec.ofNat 64 (4 * k)) (align8Nat (4 * k) - 4 * k) ⋆ S)) m := by
  have hle := wc_le_align8 (4 * k)
  rw [← region_merge_of_sum (a := p) (n1 := 4 * k) (n2 := align8Nat (4 * k) - 4 * k)
    rfl (Nat.add_sub_of_le hle) hk, sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨mA, mPS, hun, hd, hRegA, hPS⟩
  obtain ⟨ws, hws, hArr⟩ := region_to_array_i32 k (Nat.le_trans hle hk) hRegA
  exact ⟨ws, hws, sep_iff.mpr ⟨mA, mPS, hun, hd, hArr, hPS⟩⟩

private theorem wc_region_to_bytes_pad_tail {p : BitVec 64} {k : Nat}
    (hk : align8Nat k ≤ 2 ^ 64) {S : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p (align8Nat k) ⋆ S) m) :
    ∃ bs : List UInt8, bs.length = k ∧
      (bytesMem p bs ⋆
        (region (p + BitVec.ofNat 64 k) (align8Nat k - k) ⋆ S)) m := by
  have hle := wc_le_align8 k
  rw [← region_merge_of_sum (a := p) (n1 := k) (n2 := align8Nat k - k)
    rfl (Nat.add_sub_of_le hle) hk, sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨mB, mPS, hun, hd, hRegB, hPS⟩
  obtain ⟨bs, hbs, hB⟩ := region_to_bytesMem (Nat.le_trans hle hk) hRegB
  exact ⟨bs, hbs, sep_iff.mpr ⟨mB, mPS, hun, hd, hB, hPS⟩⟩

public theorem wc_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

/-- Carve `region (s.work_ptr + 168) (s.work_cap - 168)` into `wcArenaMem`. -/
public theorem wcArenaMem_of_region {s : WcCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hm : (wcCtxMem s.work_ptr s ⋆
      region (s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
        (s.work_cap.toNat - wcCtxBytesNat) ⋆ R) m) :
    ∃ (lnxt : List (BitVec 32)) (lrst : List UInt8)
      (bad cons ands : List (BitVec 32)) (val st : List UInt8),
      lnxt.length = s.L.toNat ∧ lrst.length = s.L.toNat ∧
      bad.length = s.n_bad.toNat ∧ cons.length = s.C.toNat ∧
      ands.length = 2 * s.A.toNat ∧ val.length = s.M.toNat + 1 ∧
      st.length = s.L.toNat ∧
      (wcArenaMem s lnxt lrst bad cons ands val st ⋆ R) m := by
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hSt, hNeed⟩
  have hCapLt : s.work_cap.toNat ≤ 2 ^ 64 := Nat.le_of_lt s.work_cap.isLt
  have hCtxLe : wcCtxBytesNat ≤ wcNeedBytes s := by
    simp only [wcNeedBytes, Nat.add_assoc]; exact Nat.le_add_right _ _
  have hPreLe : wcNeedBytes s - wcCtxBytesNat ≤ s.work_cap.toNat - wcCtxBytesNat :=
    Nat.sub_le_sub_right hNeed wcCtxBytesNat
  have hTailEq : s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
      BitVec.ofNat 64 (wcNeedBytes s - wcCtxBytesNat) =
      s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s) := by
    rw [ptr_add_ofNat_assoc, Nat.add_sub_of_le hCtxLe]
  have hLenEq : s.work_cap.toNat - wcCtxBytesNat - (wcNeedBytes s - wcCtxBytesNat) =
      s.work_cap.toNat - wcNeedBytes s := by
    rw [Nat.sub_sub, Nat.add_sub_of_le hCtxLe]
  have hPreSum : (List.map Prod.snd
      [ (s.lnxt, align8Nat (4 * s.L.toNat))
      , (s.lrst, align8Nat s.L.toNat)
      , (s.bad, align8Nat (4 * s.n_bad.toNat))
      , (s.cons, align8Nat (4 * s.C.toNat))
      , (s.ands, 8 * s.A.toNat)
      , (s.val, align8Nat (s.M.toNat + 1))
      , (s.state, align8Nat s.L.toNat) ]).sum = wcNeedBytes s - wcCtxBytesNat := by
    simp only [List.map, List.sum, List.foldr_cons, List.foldr_nil, Nat.add_zero]
    unfold wcNeedBytes; simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
  have hCon : SliceCarve.Contig s.lnxt
      [ (s.lnxt, align8Nat (4 * s.L.toNat))
      , (s.lrst, align8Nat s.L.toNat)
      , (s.bad, align8Nat (4 * s.n_bad.toNat))
      , (s.cons, align8Nat (4 * s.C.toNat))
      , (s.ands, 8 * s.A.toNat)
      , (s.val, align8Nat (s.M.toNat + 1))
      , (s.state, align8Nat s.L.toNat) ] :=
    ⟨rfl, hLrst, hBad, hCons, hAnds, hVal, hSt, trivial⟩
  rcases sep_iff.mp hm with ⟨mCtxBuf, mR, hU1, hD1, hmCtxBuf, hmR⟩
  rcases sep_iff.mp hmCtxBuf with ⟨mCtx, mBuf, hU0, hD0, hmCtx, hmBuf⟩
  rw [← hLnxt, region_split_eq (n1 := wcNeedBytes s - wcCtxBytesNat)
    (n2 := s.work_cap.toNat - wcCtxBytesNat - (wcNeedBytes s - wcCtxBytesNat))
    (Nat.add_sub_of_le hPreLe)
    (Nat.le_trans (Nat.sub_le _ _) hCapLt)] at hmBuf
  rw [hLnxt, hTailEq, hLenEq] at hmBuf
  rcases sep_iff.mp hmBuf with ⟨mPre, mTail, hU2, hD2, hmPre, hmTail⟩
  have hSeq := SliceCarve.region_split_many hCon hPreSum
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hNeed hCapLt))
    (R := region (s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s)) (s.work_cap.toNat - wcNeedBytes s))
    (by rw [hLnxt]; exact sep_iff.mpr ⟨mPre, mTail, hU2, hD2, hmPre, hmTail⟩)
  simp only [SliceCarve.regionSeq_cons, SliceCarve.regionSeq_nil, emp_sep, sep_assoc] at hSeq
  obtain ⟨lnxt, hLnxtL, hSeq1⟩ := wc_region_to_arr32_pad_tail (wc_align8_4u32 _) hSeq
  rcases sep_iff.mp hSeq1 with ⟨mA0, m1, hUa0, hDa0, ha0, hSeq1b⟩
  rcases sep_iff.mp hSeq1b with ⟨mP0, m1b, hUp0, hDp0, hp0, hSeq2⟩
  obtain ⟨lrst, hLrstL, hSeq2a⟩ := wc_region_to_bytes_pad_tail (wc_align8_u32 _) hSeq2
  rcases sep_iff.mp hSeq2a with ⟨mA1, m2, hUa1, hDa1, ha1, hSeq2b⟩
  rcases sep_iff.mp hSeq2b with ⟨mP1, m2b, hUp1, hDp1, hp1, hSeq3⟩
  obtain ⟨bad, hBadL, hSeq3a⟩ := wc_region_to_arr32_pad_tail (wc_align8_4u32 _) hSeq3
  rcases sep_iff.mp hSeq3a with ⟨mA2, m3, hUa2, hDa2, ha2, hSeq3b⟩
  rcases sep_iff.mp hSeq3b with ⟨mP2, m3b, hUp2, hDp2, hp2, hSeq4⟩
  obtain ⟨cons, hConsL, hSeq4a⟩ := wc_region_to_arr32_pad_tail (wc_align8_4u32 _) hSeq4
  rcases sep_iff.mp hSeq4a with ⟨mA3, m4, hUa3, hDa3, ha3, hSeq4b⟩
  rcases sep_iff.mp hSeq4b with ⟨mP3, m4b, hUp3, hDp3, hp3, hSeq5⟩
  rcases sep_iff.mp hSeq5 with ⟨m4, m5, hUs4, hDs4, hr4, hSeq6⟩
  have h8ALe : 4 * (2 * s.A.toNat) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 (Nat.le_of_lt s.A.isLt)))
      (by decide)
  obtain ⟨ands, hAndsL, hm4⟩ :=
    region_to_array_i32 (2 * s.A.toNat) h8ALe (by rw [← Nat.mul_assoc]; exact hr4)
  obtain ⟨val, hValL, hSeq6a⟩ := wc_region_to_bytes_pad_tail (wc_align8_m1 _) hSeq6
  rcases sep_iff.mp hSeq6a with ⟨mA5, m6, hUa5, hDa5, ha5, hSeq6b⟩
  rcases sep_iff.mp hSeq6b with ⟨mP5, m6b, hUp5, hDp5, hp5, hSeq7⟩
  obtain ⟨st, hStL, hSeq7a⟩ := wc_region_to_bytes_pad_tail (wc_align8_u32 _) hSeq7
  refine ⟨lnxt, lrst, bad, cons, ands, val, st,
    hLnxtL, hLrstL, hBadL, hConsL, hAndsL, hValL, hStL, ?_⟩
  unfold wcArenaMem; dsimp only
  exact sep_iff.mpr ⟨_, mR, hU1, hD1,
    sep_iff.mpr ⟨mCtx, _, hU0, hD0, hmCtx,
      sep_iff.mpr ⟨mA0, _, hUa0, hDa0, ha0,
        sep_iff.mpr ⟨mP0, _, hUp0, hDp0, hp0,
          sep_iff.mpr ⟨mA1, _, hUa1, hDa1, ha1,
            sep_iff.mpr ⟨mP1, _, hUp1, hDp1, hp1,
              sep_iff.mpr ⟨mA2, _, hUa2, hDa2, ha2,
                sep_iff.mpr ⟨mP2, _, hUp2, hDp2, hp2,
                  sep_iff.mpr ⟨mA3, _, hUa3, hDa3, ha3,
                    sep_iff.mpr ⟨mP3, _, hUp3, hDp3, hp3,
                      sep_iff.mpr ⟨m4, _, hUs4, hDs4, hm4,
                        sep_iff.mpr ⟨mA5, _, hUa5, hDa5, ha5,
                          sep_iff.mpr ⟨mP5, _, hUp5, hDp5, hp5,
                            hSeq7a⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, hmR⟩

/-- Collapse `wcArenaMem` back into a single `bytesMem s.work_ptr workBs'` of length `work_cap`. -/
public theorem wcArenaMem_to_bytesMem {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hLnxtL : lnxt.length = s.L.toNat) (hLrstL : lrst.length = s.L.toNat)
    (hBadL : bad.length = s.n_bad.toNat) (hConsL : cons.length = s.C.toNat)
    (hAndsL : ands.length = 2 * s.A.toNat) (hValL : val.length = s.M.toNat + 1)
    (hStL : st.length = s.L.toNat)
    (hm : (wcArenaMem s lnxt lrst bad cons ands val st ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧
      (bytesMem s.work_ptr workBs' ⋆ R) m := by
  have hNeed := hPtrs.2.2.2.2.2.2.2
  have hCapLt := Nat.le_of_lt s.work_cap.isLt
  unfold wcArenaMem at hm; dsimp only at hm
  simp only [sep_assoc] at hm
  have hm1 := wcArenaPre_to_region_core hPtrs hLnxtL hLrstL hBadL hConsL hAndsL hValL hStL hm
  rw [← sep_assoc] at hm1
  have hFull (m0 : Mem 64) : region s.work_ptr s.work_cap.toNat m0 →
      ∃ workBs' : List UInt8, workBs'.length = s.work_cap.toNat ∧ bytesMem s.work_ptr workBs' m0 :=
    region_to_bytesMem hCapLt
  rcases sep_iff.mp hm1 with ⟨mL, mR, hun, hd, hmL, hR⟩
  have hMerge : region s.work_ptr s.work_cap.toNat mL := by
    rw [← region_merge_of_sum rfl (Nat.add_sub_of_le hNeed) hCapLt]; exact hmL
  obtain ⟨workBs', hLen, hmB⟩ := hFull mL hMerge
  exact ⟨workBs', hLen, sep_iff.mpr ⟨mL, mR, hun, hd, hmB, hR⟩⟩

/-- Collapse `wcCtxMem + trailing region` back into `bytesMem s.work_ptr workBs'`. -/
public theorem wcCtx_region_to_bytesMem {s : WcCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hCap : wcCtxBytesNat ≤ s.work_cap.toNat)
    (hm : (wcCtxMem s.work_ptr s ⋆
      region (s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
        (s.work_cap.toNat - wcCtxBytesNat) ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧
      (bytesMem s.work_ptr workBs' ⋆ R) m := by
  have hCapLt := Nat.le_of_lt s.work_cap.isLt
  have hCtxR : ∀ m1, wcCtxMem s.work_ptr s m1 → region s.work_ptr wcCtxBytesNat m1 := by
    rw [wcCtxMem_eq_At]; exact fun _ h => toWcCtx_toBytes_len s ▸ bytes_to_region h
  rcases sep_iff.mp hm with ⟨mL, mR, hun, hd, hmL, hR⟩
  have hMerge : region s.work_ptr s.work_cap.toNat mL := by
    rw [← region_merge_of_sum rfl (Nat.add_sub_of_le hCap) hCapLt]
    exact sep_mono hCtxR hmL
  obtain ⟨workBs', hLen, hmB⟩ := region_to_bytesMem hCapLt hMerge
  exact ⟨workBs', hLen, sep_iff.mpr ⟨mL, mR, hun, hd, hmB, hR⟩⟩

/-! ## 5. General `parseAiger19` Assembly (Allowing `C ≥ 0`) -/

/-- Assemble all parsed binary AIGER 1.9 sections (with arbitrary `C`) into `parseAiger19`. -/
public theorem parseAiger19_of_all_stages {bs : List UInt8} {hdr : AigerHdr19}
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 : Nat}
    {lnxt outs bad cons fair : Array UInt32} {lrst : Array LatchReset}
    {jSizes : Array Nat} {justice : Array (Array UInt32)}
    {ands : Array (UInt32 × UInt32)}
    (hHdr : parseAigerHdr19 bs = some (hdr, p1))
    (hLat : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] = some (lnxt, lrst, p2))
    (hOut : parseAigOutsAux bs hdr.M hdr.O p2 #[] = some (outs, p3))
    (hBad : parseLitSecAux bs hdr.M hdr.B p3 #[] = some (bad, p4))
    (hCons : parseLitSecAux bs hdr.M hdr.C p4 #[] = some (cons, p5))
    (hJSz : parseJusticeSizesAux bs hdr.J p5 #[] = some (jSizes, p6))
    (hJLits : parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[] = some (justice, p7))
    (hFair : parseLitSecAux bs hdr.M hdr.F p7 #[] = some (fair, p8))
    (hAnds : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[] = some (ands, p9)) :
    parseAiger19 bs = some {
      base := {
        I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A,
        latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands
      }
      bad := bad, cons := cons, justice := justice, fair := fair, nFields := hdr.nFields
    } := by
  unfold parseAiger19
  dsimp only [bind, Option.bind]
  rw [hHdr]; dsimp only
  rw [hLat]; dsimp only
  rw [hOut]; dsimp only
  rw [hBad]; dsimp only
  rw [hCons]; dsimp only
  rw [hJSz]; dsimp only
  rw [hJLits]; dsimp only
  rw [hFair]; dsimp only
  rw [hAnds]

/-- Extract `align8Nat` equality from the C0 `(x + 7) & ~7` mask formula. -/
public theorem bv64_align8_eq {x : Nat} (hx : x + 7 < 2 ^ 64) :
    ((BitVec.ofNat 64 x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat x) := by
  rw [align8_bv64_mask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right x 7) hx),
    Nat.mod_eq_of_lt (by decide : 7 < 2 ^ 64), Nat.mod_eq_of_lt hx]
  have hDiv : (x + 7) >>> 3 = (x + 7) / 8 := Nat.shiftRight_eq_div_pow _ 3
  have hMul : ((x + 7) / 8) <<< 3 = ((x + 7) / 8) * 8 := by
    rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 by decide]
  rw [hDiv, hMul]
  have hLt : ((x + 7) / 8) * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self (x + 7) 8) hx
  have hLt2 : align8Nat x < 2 ^ 64 := by unfold align8Nat; exact hLt
  rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hLt2]
  rfl

/-! ## 6. Shared Arithmetic, BitVec, Parser, Pair-List & `CEC2` Encoding Helpers -/

public theorem bv32_add1_lt {j n : BitVec 32} (h : j.toNat < n.toNat) :
    (j + 1).toNat = j.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h 1) n.isLt)]

public theorem bv64_add1_lt {p n : BitVec 64} (h : p.toNat < n.toNat) :
    (p + 1).toNat = p.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h 1) n.isLt)]

public theorem bv32_two_mul_lt {j : BitVec 32} (h : 2 * j.toNat < 2 ^ 32) :
    (2#32 * j).toNat = 2 * j.toNat := by
  rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
    Nat.mod_eq_of_lt h]

public theorem bv32_two_mul_add1_lt {j : BitVec 32} (h : 2 * j.toNat + 1 < 2 ^ 32) :
    (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := by
  rw [BitVec.toNat_add, bv32_two_mul_lt (Nat.lt_trans (Nat.lt_succ_self _) h),
    show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem nat_sub_eq_succ {a b : Nat} (h : b < a) : a - b = (a - (b + 1)) + 1 := by
  cases a with
  | zero => cases h
  | succ a => rw [Nat.succ_sub_succ, Nat.succ_sub (Nat.lt_succ_iff.mp h)]

public theorem nat_2j1_lt_of_lt {j n : Nat} (hn : 2 * n + 1 < 2 ^ 32) (hj : j < n) :
    2 * j + 1 < 2 ^ 32 :=
  Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hj (by decide)) 1) hn

public theorem nat_2j_lt_2n {j n : Nat} (h : j < n) : 2 * j < 2 * n :=
  Nat.mul_lt_mul_of_pos_left h (by decide)

public theorem nat_2j1_lt_2n {j n : Nat} (h : j < n) : 2 * j + 1 < 2 * n := by
  have h1 : 2 * j + 1 < 2 * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.lt_succ_self _
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 h)

public theorem list_eq_of_len_pref {α : Type} {xs ys : List α} {n : Nat}
    (hx : xs.length = n) (hy : ys.length = n) (hPref : ∀ k < n, xs[k]? = ys[k]?) :
    xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro k h1 h2
  have hP := hPref k (hx ▸ h1)
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hP
  exact hP

public theorem u8_eq_of_zext_wc {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 k) : b = UInt8.ofNat k := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  have hbLt : b.toBitVec.toNat < 2 ^ 32 := Nat.lt_trans b.toBitVec.isLt (by decide)
  have hkLt : k < 2 ^ 32 := Nat.lt_trans hk (by decide)
  rw [Nat.mod_eq_of_lt hbLt, Nat.mod_eq_of_lt hkLt] at h'
  rw [UInt8.toNat_toBitVec (UInt8.ofNat k), UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
  exact h'

public theorem parseCh_bv_some_wc {bs : List UInt8} (c : UInt8) {p : BitVec 64} {ok : Bool}
    {p' : BitVec 64} {cb : BitVec 8}
    (h : ok = true → parseCh bs p.toNat ⟨cb⟩ = some p'.toNat)
    (hok : ok = true) (hc : cb = c.toBitVec := by decide) :
    parseCh bs p.toNat c = some p'.toNat := by
  simpa [hc] using h hok

public theorem parseCh0_bv_some_wc {bs : List UInt8} (c : UInt8) {ok : Bool} {p' : BitVec 64}
    {cb : BitVec 8}
    (h : ok = true → parseCh bs (0#64).toNat ⟨cb⟩ = some p'.toNat)
    (hok : ok = true) (hc : cb = c.toBitVec := by decide) :
    parseCh bs 0 c = some p'.toNat := by
  simpa [hc] using h hok

private theorem wcU32List_getElem_eq (a : Array UInt32) (i : Nat)
    (hi : i < a.size) (hi' : i < (wcU32List a).length) :
    (wcU32List a)[i]'hi' = (a[i]'hi).toBitVec := by
  simp only [wcU32List, List.getElem_map, Array.getElem_toList]

public theorem u32_mk_ands_even (ands : Array (UInt32 × UInt32)) {i j : Nat} (hij : i = 2 * j)
    (hj : j < ands.size) (hi : i < (wcAndsFlat ands).length) :
    UInt32.ofBitVec ((wcAndsFlat ands)[i]'hi) = (ands[j]'hj).1 := by
  subst hij; rw [wcAndsFlat_get_even hj]

public theorem u32_mk_ands_odd (ands : Array (UInt32 × UInt32)) {i j : Nat} (hij : i = 2 * j + 1)
    (hj : j < ands.size) (hi : i < (wcAndsFlat ands).length) :
    UInt32.ofBitVec ((wcAndsFlat ands)[i]'hi) = (ands[j]'hj).2 := by
  subst hij; rw [wcAndsFlat_get_odd hj]

public theorem wcPairsFlat_cons (p : UInt32 × UInt32) (ps : List (UInt32 × UInt32)) :
    wcPairsFlat (p :: ps) = [p.1.toBitVec, p.2.toBitVec] ++ wcPairsFlat ps := by
  rcases p with ⟨a, b⟩; simp [wcPairsFlat]

public theorem wcPairsFlat_length (ps : List (UInt32 × UInt32)) :
    (wcPairsFlat ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [wcPairsFlat_cons, List.length_append, List.length_cons, List.length_cons,
      List.length_nil, ih, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm 2]

public theorem wcPairsFlat_append (xs ys : List (UInt32 × UInt32)) :
    wcPairsFlat (xs ++ ys) = wcPairsFlat xs ++ wcPairsFlat ys := by
  simp only [wcPairsFlat, List.flatMap_append]

public theorem wcPairsFlat_map_toNat (ps : List (UInt32 × UInt32)) :
    (wcPairsFlat ps).map BitVec.toNat =
      (ps.map fun q => (q.1.toNat, q.2.toNat)).flatMap fun q => [q.1, q.2] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [wcPairsFlat, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      UInt32.toNat_toBitVec] at ih ⊢
    rw [ih]

public theorem eq_wcPairsFlat {xs : List (BitVec 32)} {ps : List (UInt32 × UInt32)}
    (hLen : xs.length = 2 * ps.length)
    (hPref : ∀ k < ps.length, xs[2 * k]? = some (ps.getD k (0, 0)).1.toBitVec ∧
      xs[2 * k + 1]? = some (ps.getD k (0, 0)).2.toBitVec) :
    xs = wcPairsFlat ps := by
  induction ps generalizing xs with
  | nil =>
    rw [List.length_nil, Nat.mul_zero] at hLen
    exact List.eq_nil_of_length_eq_zero hLen
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    cases xs with
    | nil => cases hLen
    | cons x0 xs1 =>
      cases xs1 with
      | nil =>
        rw [List.length_cons, List.length_nil, List.length_cons, Nat.mul_add, Nat.mul_one] at hLen
        cases hLen
      | cons x1 rest =>
        have h0 := hPref 0 (Nat.zero_lt_succ _)
        rw [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_cons_zero, List.getD_cons_zero, Option.some.injEq,
          Option.some.injEq] at h0
        rw [h0.1, h0.2, wcPairsFlat_cons]
        congr 2
        rw [List.length_cons, List.length_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
          Nat.add_right_cancel_iff, Nat.add_right_cancel_iff] at hLen
        apply ih hLen
        intro k hk
        have hk' := hPref (k + 1) (Nat.succ_lt_succ hk)
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc (2 * k) 2 1,
          List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_cons_succ, List.getElem?_cons_succ, List.getD_cons_succ] at hk'
        exact hk'

public theorem pair_pref_step {α : Type} {xs : List α} {f g : Nat → α} {j : Nat}
    {v0 v1 : α} (hj1 : 2 * j + 1 < xs.length)
    (hPref : ∀ k < j, xs[2 * k]? = some (f k) ∧ xs[2 * k + 1]? = some (g k))
    (h0 : v0 = f j) (h1 : v1 = g j) :
    ∀ k < j + 1,
      ((xs.set (2 * j) v0).set (2 * j + 1) v1)[2 * k]? = some (f k) ∧
      ((xs.set (2 * j) v0).set (2 * j + 1) v1)[2 * k + 1]? = some (g k) := by
  intro k hk
  by_cases hkj : k = j
  · subst hkj
    have hL0 : 2 * k < (xs.set (2 * k) v0).length := by
      rw [List.length_set]; exact Nat.lt_trans (Nat.lt_succ_self _) hj1
    have hL1 : 2 * k + 1 < (xs.set (2 * k) v0).length := by
      rw [List.length_set]; exact hj1
    constructor
    · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
        List.getElem?_eq_getElem hL0, List.getElem_set_self, h0]
    · rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hL1),
        List.getElem_set_self, h1]
  · have hkj' : k < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj
    have hOld := hPref k hkj'
    have h2k1 : 2 * k + 1 < 2 * j := nat_2j1_lt_2n hkj'
    have h2k : 2 * k < 2 * j := Nat.lt_trans (Nat.lt_succ_self _) h2k1
    constructor
    · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans h2k (Nat.lt_succ_self _))),
        List.getElem?_set_ne (Nat.ne_of_gt h2k), hOld.1]
    · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans h2k1 (Nat.lt_succ_self _))),
        List.getElem?_set_ne (Nat.ne_of_gt h2k1), hOld.2]

public theorem wcPairsFlat_join {a : BitVec 64} {xs ys : List (UInt32 × UInt32)}
    {b : BitVec 64} (hb : b = a + BitVec.ofNat 64 (8 * xs.length)) :
    (array (t := i32) a (wcPairsFlat xs) ⋆ array (t := i32) b (wcPairsFlat ys)) =
      array (t := i32) a (wcPairsFlat (xs ++ ys)) := by
  subst hb; rw [wcPairsFlat_append]
  exact array_i32_join (by rw [wcPairsFlat_length, ← Nat.mul_assoc])

private theorem bytesOf_i32_eq_u32sLE (ws : List (BitVec 32)) :
    bytesOf (t := i32) ws = u32sLE (ws.map BitVec.toNat) := by
  unfold bytesOf u32sLE; rw [List.flatMap_map]
  congr 1; funext x
  rw [RegionBytes.toInt_i32_setWidth, show i32.bytes = 4 from rfl, BytesU32.toBytes4_bv32]
  simp only [u32LE, show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

public theorem u32sLE_map_toNat_len (ws : List (BitVec 32)) :
    (u32sLE (ws.map BitVec.toNat)).length = 4 * ws.length := by
  rw [← bytesOf_i32_eq_u32sLE, FC.bytesOf_i32_length]

public theorem array_i32_eq_bytesMem_u32sLE (a : BitVec 64) (ws : List (BitVec 32))
    (hfit : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) a ws = bytesMem a (u32sLE (ws.map BitVec.toNat)) := by
  rw [RegionBytes.array_i32_eq_bytes a ws hfit,
    ← bytesMem_eq_bytes a _ (by rw [FC.bytesOf_i32_length]; exact hfit), bytesOf_i32_eq_u32sLE]

public theorem wcHdrMatch_of_pres {s1 s2 : WcCtxState} {hdr : AigerHdr19}
    (hPres : WcLayoutPreserves s2 s1) (hMatch : WcHdrMatch s1 hdr) : WcHdrMatch s2 hdr := by
  rcases hPres with ⟨_, _, _, _, _, _, _, _, hM, hI, hL, hO, hA, hB, hC, hJ, hF, hNb⟩
  rcases hMatch with ⟨mM, mI, mL, mO, mA, mB, mC, mJ, mF, mNb, mBd, mSum⟩
  exact ⟨hM ▸ mM, hI ▸ mI, hL ▸ mL, hO ▸ mO, hA ▸ mA, hB ▸ mB,
    hC ▸ mC, hJ ▸ mJ, hF ▸ mF, hNb ▸ mNb, mBd, mSum⟩

public theorem wcArenaMem_unpack {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (wcArenaMem s lnxt lrst bad cons ands val st ⋆ R) m) :
    (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      wcArenaPads s ⋆ region (wcArenaTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m := by
  unfold wcArenaMem at hm
  unfold wcArenaPads wcArenaTail
  dsimp only at hm ⊢
  fperm hm

public theorem wcArenaMem_collapse {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hLn : lnxt.length = s.L.toNat) (hLr : lrst.length = s.L.toNat)
    (hBd : bad.length = s.n_bad.toNat) (hCn : cons.length = s.C.toNat)
    (hAn : ands.length = 2 * s.A.toNat) (hVl : val.length = s.M.toNat + 1)
    (hSt : st.length = s.L.toNat)
    (hm : (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      wcArenaPads s ⋆ region (wcArenaTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧ (bytesMem s.work_ptr workBs' ⋆ R) m := by
  refine wcArenaMem_to_bytesMem hPtrs hLn hLr hBd hCn hAn hVl hSt ?_
  unfold wcArenaMem
  unfold wcArenaPads wcArenaTail at hm
  dsimp only at hm ⊢
  fperm hm

public theorem wc_cec_check_tail_split {workPtr workCap pp pl : BitVec 64}
    {pre probBs post : List UInt8} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPl : pl.toNat = probBs.length)
    (hPp : pp = workPtr + BitVec.ofNat 64 pre.length)
    (hLen : pre.length + probBs.length + post.length = workCap.toNat)
    (hFit : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hPostGt : 8 < post.length)
    (hm1 : (bytesMem workPtr pre ⋆ bytesMem pp probBs ⋆ bytesMem (pp + pl) post ⋆ R) m1) :
    ∃ (cw : BitVec 64) (padBs tailBs : List UInt8),
      (pp + pl + 7 &&& 18446744073709551608) = cw ∧
      tailBs.length = (workPtr + workCap - cw).toNat ∧
      (bytesMem pp probBs ⋆ bytesMem cw tailBs ⋆
        (bytesMem workPtr pre ⋆ bytesMem (pp + pl) padBs ⋆ R)) m1 ∧
      ∀ (rest' : List UInt8) (m2 : Mem 64),
        rest'.length = (workPtr + workCap - cw).toNat →
        (bytesMem pp probBs ⋆ bytesMem cw rest' ⋆
          (bytesMem workPtr pre ⋆ bytesMem (pp + pl) padBs ⋆ R)) m2 →
        (pre ++ probBs ++ (padBs ++ rest')).length = workCap.toNat ∧
        (bytesMem workPtr (pre ++ probBs ++ (padBs ++ rest')) ⋆ R) m2 := by
  have hplEq : pl = BitVec.ofNat 64 probBs.length := by
    apply BitVec.eq_of_toNat_eq; rw [hPl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEnd : pp + pl = workPtr + BitVec.ofNat 64 (pre ++ probBs).length := by
    rw [hPp, hplEq, List.length_append, BitVec.add_assoc, ← BitVec.ofNat_add]
  let endN := workPtr.toNat + (pre ++ probBs).length
  let cwN := align8Nat endN
  let padN := cwN - endN
  have hA1 : endN ≤ cwN := wc_le_align8 endN
  have hA2 : cwN ≤ endN + 7 := Nat.div_mul_le_self (endN + 7) 8
  have hEL : (pre ++ probBs).length = pre.length + probBs.length := List.length_append
  have hE64 : pp + pl = BitVec.ofNat 64 endN := by
    apply BitVec.eq_of_toNat_eq
    rw [hEnd, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hCw : (pp + pl + 7 &&& 18446744073709551608) = BitVec.ofNat 64 cwN := by
    rw [hE64]; exact bv64_align8_eq (by omega)
  have hCwEq : pp + pl + BitVec.ofNat 64 padN = BitVec.ofNat 64 cwN := by
    rw [hE64, ← BitVec.ofNat_add]; congr 1; omega
  have hAlLe : cwN ≤ workPtr.toNat + workCap.toNat := by omega
  have hRestLen : (post.drop padN).length = (workPtr + workCap - BitVec.ofNat 64 cwN).toNat := by
    rw [List.length_drop, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFit,
          Nat.mod_eq_of_lt (by omega)]
        exact hAlLe)),
      BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFit, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [bytesMem_split (pp + pl) post (by omega : padN ≤ post.length), hCwEq] at hm1
  refine ⟨BitVec.ofNat 64 cwN, post.take padN, post.drop padN, hCw, hRestLen, by fperm hm1, ?_⟩
  intro rest' m2 hRest' hm2
  have hPadL : (post.take padN).length = padN := by simp [List.length_take]; omega
  have hCw' : BitVec.ofNat 64 cwN = pp + pl + BitVec.ofNat 64 (post.take padN).length := by
    rw [hPadL, hCwEq]
  refine ⟨by simp only [List.length_append, hPadL, hRest', ← hRestLen, List.length_drop]; omega, ?_⟩
  rw [← bytesMem_join (a := workPtr) (xs := pre ++ probBs) hEnd,
    ← bytesMem_join (a := workPtr) (xs := pre) hPp,
    ← bytesMem_join (a := pp + pl) (xs := post.take padN) hCw']
  fperm hm2

end LeanQbe.T.Examples.Cec.Witness.Proofs
