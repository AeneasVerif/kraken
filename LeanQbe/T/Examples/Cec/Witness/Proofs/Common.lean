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
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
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
  have hu64 : 8 * s.u64s.length ≤ 2 ^ 64 := by simp
  have hu32 : 4 * s.u32s.length ≤ 2 ^ 64 := by simp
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
  rw [← bytesMem_eq_bytes cx _ (by omega), ← bytesMem_eq_bytes (cx + 120#64) _ (by omega)]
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

public theorem wcCtxMem_to_bytesMem_frame {cx : BitVec 64} {s : WcCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (wcCtxMem cx s ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = wcCtxBytesNat ∧ (bytesMem cx bs ⋆ R) m := by
  refine ⟨(toWcCtx s).toBytes, toWcCtx_toBytes_len s, ?_⟩
  rw [wcCtxMem_eq_At] at hm
  exact sep_mono (fun _ h => bytes_to_bytesMem (by simp [wcCtxBytesNat]) h) hm

/-! ## 3. `wcArenaMem` Split & Collapse Helpers -/

private theorem join_region_bytes_wc {a : BitVec 64} {xs : List UInt8} {n : Nat}
    (hn : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ region (a + BitVec.ofNat 64 xs.length) n) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + n ∧ (bytesMem a ys ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, hreg⟩
  obtain ⟨b, hbl, hb⟩ := region_to_bytesMem hn hreg
  refine ⟨xs ++ b, by simp [hbl], sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩⟩
  rw [bytesMem_append]
  exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs, hb⟩

private theorem join_bytes_bytes_wc {a : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ bytesMem (a + BitVec.ofNat 64 xs.length) ys) ⋆ R) m) :
    (bytesMem a (xs ++ ys) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  refine sep_iff.mpr ⟨mL, mR, hunLR, hdLR, ?_, hR⟩
  rwa [bytesMem_append]

private theorem join_array32_bytes_wc {a : BitVec 64} {xs : List UInt8} {ws : List (BitVec 32)}
    (hfit : 4 * ws.length ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((bytesMem a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 xs.length) ws) ⋆ R) m) :
    ∃ ys : List UInt8, ys.length = xs.length + 4 * ws.length ∧ (bytesMem a ys ⋆ R) m := by
  have hb4 : i32.bytes = 4 := by decide
  rcases sep_iff.mp hm with ⟨mL, mR, hunLR, hdLR, hmL, hR⟩
  rcases sep_iff.mp hmL with ⟨m1, m2, hun12, hd12, hxs, harr⟩
  have hby : bytes (a + BitVec.ofNat 64 xs.length) (bytesOf (t := i32) ws) m2 := by
    rwa [← FC.RegionBytes.array_i32_eq_bytes _ ws hfit]
  have hmL' : bytesMem a (xs ++ bytesOf (t := i32) ws) mL := by
    rw [bytesMem_append]
    exact sep_iff.mpr ⟨m1, m2, hun12, hd12, hxs,
      bytes_to_bytesMem (by rw [bytesOf_length, hb4]; exact hfit) hby⟩
  exact ⟨xs ++ bytesOf (t := i32) ws, by simp [bytesOf_length, hb4],
    sep_iff.mpr ⟨mL, mR, hunLR, hdLR, hmL', hR⟩⟩

private theorem split_region_array32 {p : BitVec 64} {cnt sz rem : Nat}
    (hLe : 4 * cnt ≤ sz) (hSz : sz ≤ rem) (hRemFit : rem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = cnt ∧
      (array (t := i32) p ws ⋆
        (region (p + BitVec.ofNat 64 (4 * cnt)) (sz - 4 * cnt) ⋆
          (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R))) m := by
  have hm1 : (region p sz ⋆ (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R)) m := by
    have hsplit : region p rem = region p sz ⋆ region (p + BitVec.ofNat 64 sz) (rem - sz) := by
      have h := region_split (a := p) (n1 := sz) (n2 := rem - sz) (by omega)
      rwa [show sz + (rem - sz) = rem from by omega] at h
    rw [hsplit, sep_assoc] at hm
    exact hm
  have hm2 : (region p (4 * cnt) ⋆
      (region (p + BitVec.ofNat 64 (4 * cnt)) (sz - 4 * cnt) ⋆
        (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R))) m := by
    have hsplit : region p sz =
        region p (4 * cnt) ⋆ region (p + BitVec.ofNat 64 (4 * cnt)) (sz - 4 * cnt) := by
      have h := region_split (a := p) (n1 := 4 * cnt) (n2 := sz - 4 * cnt) (by omega)
      rwa [show 4 * cnt + (sz - 4 * cnt) = sz from by omega] at h
    rw [hsplit, sep_assoc] at hm1
    exact hm1
  rcases sep_iff.mp hm2 with ⟨mArr, mRest, hun, hd, hRegA, hRest⟩
  obtain ⟨ws, hwsLen, hArr⟩ := region_to_array_i32 cnt (by omega) hRegA
  exact ⟨ws, hwsLen, sep_iff.mpr ⟨mArr, mRest, hun, hd, hArr, hRest⟩⟩

private theorem split_region_bytes {p : BitVec 64} {cnt sz rem : Nat}
    (hLe : cnt ≤ sz) (hSz : sz ≤ rem) (hRemFit : rem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = cnt ∧
      (bytesMem p bs ⋆
        (region (p + BitVec.ofNat 64 cnt) (sz - cnt) ⋆
          (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R))) m := by
  have hm1 : (region p sz ⋆ (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R)) m := by
    have hsplit : region p rem = region p sz ⋆ region (p + BitVec.ofNat 64 sz) (rem - sz) := by
      have h := region_split (a := p) (n1 := sz) (n2 := rem - sz) (by omega)
      rwa [show sz + (rem - sz) = rem from by omega] at h
    rw [hsplit, sep_assoc] at hm
    exact hm
  have hm2 : (region p cnt ⋆
      (region (p + BitVec.ofNat 64 cnt) (sz - cnt) ⋆
        (region (p + BitVec.ofNat 64 sz) (rem - sz) ⋆ R))) m := by
    have hsplit : region p sz =
        region p cnt ⋆ region (p + BitVec.ofNat 64 cnt) (sz - cnt) := by
      have h := region_split (a := p) (n1 := cnt) (n2 := sz - cnt) (by omega)
      rwa [show cnt + (sz - cnt) = sz from by omega] at h
    rw [hsplit, sep_assoc] at hm1
    exact hm1
  exact region_to_bytesMem_frame (by omega) hm2

private theorem wc_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem split_region_array32_nopad {p : BitVec 64} {cnt rem : Nat}
    (hSz : 4 * cnt ≤ rem) (hRemFit : rem ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = cnt ∧
      (region (p + BitVec.ofNat 64 (4 * cnt)) (rem - 4 * cnt) ⋆
        (array (t := i32) p ws ⋆ R)) m := by
  have hm1 : (region p (4 * cnt) ⋆
      (region (p + BitVec.ofNat 64 (4 * cnt)) (rem - 4 * cnt) ⋆ R)) m := by
    have hsplit : region p rem =
        region p (4 * cnt) ⋆ region (p + BitVec.ofNat 64 (4 * cnt)) (rem - 4 * cnt) := by
      have h := region_split (a := p) (n1 := 4 * cnt) (n2 := rem - 4 * cnt) (by omega)
      rwa [show 4 * cnt + (rem - 4 * cnt) = rem from by omega] at h
    rw [hsplit, sep_assoc] at hm
    exact hm
  rcases sep_iff.mp hm1 with ⟨mArr, mRest, hun, hd, hRegA, hRest⟩
  obtain ⟨ws, hwsLen, hArr⟩ := region_to_array_i32 cnt (by omega) hRegA
  have hJoin := sep_iff.mpr ⟨mArr, mRest, hun, hd, hArr, hRest⟩
  exact ⟨ws, hwsLen, wc_sep_of_eq hJoin (by ac_rfl)⟩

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
  have hAl : ∀ k, k ≤ align8Nat k := fun k => by unfold align8Nat; omega
  have hCapLe : s.work_cap.toNat ≤ 2 ^ 64 := Nat.le_of_lt s.work_cap.isLt
  have hSubLe : ∀ a, s.work_cap.toNat - a ≤ 2 ^ 64 := fun a => Nat.le_trans (Nat.sub_le _ _) hCapLe
  have hSubSub : ∀ x a b : Nat, x - a - b = x - (a + b) := Nat.sub_sub
  unfold wcNeedBytes at hNeed
  let szLnxt := align8Nat (4 * s.L.toNat)
  let szLrst := align8Nat s.L.toNat
  let szBad  := align8Nat (4 * s.n_bad.toNat)
  let szCons := align8Nat (4 * s.C.toNat)
  let szAnds := 8 * s.A.toNat
  let szVal  := align8Nat (s.M.toNat + 1)
  let szSt   := align8Nat s.L.toNat
  have hN7 : wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal + szSt ≤
      s.work_cap.toNat := hNeed
  have hN6 : wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal ≤
      s.work_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hN7
  have hN5 : wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds ≤
      s.work_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hN6
  have hN4 : wcCtxBytesNat + szLnxt + szLrst + szBad + szCons ≤
      s.work_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hN5
  have hN3 : wcCtxBytesNat + szLnxt + szLrst + szBad ≤
      s.work_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hN4
  have hN2 : wcCtxBytesNat + szLnxt + szLrst ≤
      s.work_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hN3
  have hN1 : wcCtxBytesNat + szLnxt ≤ s.work_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hN2
  have h0 : (region s.lnxt (s.work_cap.toNat - wcCtxBytesNat) ⋆
      (wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hLnxt]; exact wc_sep_of_eq hm (by ac_rfl)
  obtain ⟨lnxt, hLnxtL, h1⟩ := split_region_array32 (cnt := s.L.toNat) (sz := szLnxt)
    (hAl _) (Nat.le_sub_of_add_le' hN1) (hSubLe _) h0
  have h1' : (region s.lrst (s.work_cap.toNat - wcCtxBytesNat - szLnxt) ⋆
      (array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hLrst]; exact wc_sep_of_eq h1 (by dsimp only [szLnxt]; ac_rfl)
  obtain ⟨lrst, hLrstL, h2⟩ := split_region_bytes (cnt := s.L.toNat) (sz := szLrst)
    (hAl _) (by rw [hSubSub]; exact Nat.le_sub_of_add_le' hN2) (by rw [hSubSub]; exact hSubLe _) h1'
  have h2' : (region s.bad (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst) ⋆
      (bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hBad]; exact wc_sep_of_eq h2 (by ac_rfl)
  obtain ⟨bad, hBadL, h3⟩ := split_region_array32 (cnt := s.n_bad.toNat) (sz := szBad)
    (hAl _) (by simp only [hSubSub]; exact Nat.le_sub_of_add_le' hN3)
    (by simp only [hSubSub]; exact hSubLe _) h2'
  have h3' : (region s.cons (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad) ⋆
      (array (t := i32) s.bad bad ⋆
        region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
        bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hCons]; exact wc_sep_of_eq h3 (by dsimp only [szBad]; ac_rfl)
  obtain ⟨cons, hConsL, h4⟩ := split_region_array32 (cnt := s.C.toNat) (sz := szCons)
    (hAl _) (by simp only [hSubSub]; exact Nat.le_sub_of_add_le' hN4)
    (by simp only [hSubSub]; exact hSubLe _) h3'
  have h4' : (region s.ands
      (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad - szCons) ⋆
      (array (t := i32) s.cons cons ⋆
        region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (szCons - 4 * s.C.toNat) ⋆
        array (t := i32) s.bad bad ⋆
        region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
        bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hAnds]; exact wc_sep_of_eq h4 (by dsimp only [szCons]; ac_rfl)
  have h42 : 4 * (2 * s.A.toNat) = szAnds := by dsimp only [szAnds]; rw [← Nat.mul_assoc]
  obtain ⟨ands, hAndsL, h5⟩ := split_region_array32_nopad (cnt := 2 * s.A.toNat)
    (by rw [h42]; simp only [hSubSub]; exact Nat.le_sub_of_add_le' hN5)
    (by simp only [hSubSub]; exact hSubLe _) h4'
  have hValEq : s.ands + BitVec.ofNat 64 (4 * (2 * s.A.toNat)) = s.val := by
    rw [hVal, h42]
  have h5' : (region s.val
      (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad - szCons - szAnds) ⋆
      (array (t := i32) s.ands ands ⋆
        array (t := i32) s.cons cons ⋆
        region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (szCons - 4 * s.C.toNat) ⋆
        array (t := i32) s.bad bad ⋆
        region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
        bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hValEq, h42] at h5
    exact wc_sep_of_eq h5 (by ac_rfl)
  obtain ⟨val, hValL, h6⟩ := split_region_bytes (cnt := s.M.toNat + 1) (sz := szVal)
    (hAl _) (by simp only [hSubSub]; exact Nat.le_sub_of_add_le' hN6)
    (by simp only [hSubSub]; exact hSubLe _) h5'
  have h6' : (region s.state
      (s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad - szCons - szAnds - szVal) ⋆
      (bytesMem s.val val ⋆
        region (s.val + BitVec.ofNat 64 (s.M.toNat + 1)) (szVal - (s.M.toNat + 1)) ⋆
        array (t := i32) s.ands ands ⋆
        array (t := i32) s.cons cons ⋆
        region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (szCons - 4 * s.C.toNat) ⋆
        array (t := i32) s.bad bad ⋆
        region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
        bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
        array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
        wcCtxMem s.work_ptr s ⋆ R)) m := by
    rw [hSt]; exact wc_sep_of_eq h6 (by ac_rfl)
  obtain ⟨st, hStL, h7⟩ := split_region_bytes (cnt := s.L.toNat) (sz := szSt)
    (hAl _) (by simp only [hSubSub]; exact Nat.le_sub_of_add_le' hN7)
    (by simp only [hSubSub]; exact hSubLe _) h6'
  have hTailPtr :
      s.state + BitVec.ofNat 64 szSt = s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s) := by
    rw [hSt, hVal, hAnds, hCons, hBad, hLrst, hLnxt]
    simp only [ptr_add_ofNat_assoc, wcNeedBytes, Nat.add_assoc]
    rfl
  have hTailLen : s.work_cap.toNat - wcCtxBytesNat - szLnxt - szLrst - szBad - szCons - szAnds -
      szVal - szSt = s.work_cap.toNat - wcNeedBytes s := by
    unfold wcNeedBytes; simp only [hSubSub]; rfl
  rw [hTailPtr, hTailLen] at h7
  refine ⟨lnxt, lrst, bad, cons, ands, val, st,
    hLnxtL, hLrstL, hBadL, hConsL, hAndsL, hValL, hStL, ?_⟩
  unfold wcArenaMem
  dsimp only
  exact wc_sep_of_eq h7 (by dsimp only [szLnxt, szLrst, szBad, szCons, szAnds, szVal, szSt]; ac_rfl)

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
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hSt, hNeed⟩
  have align8_pad_le : ∀ x : Nat, align8Nat x - x ≤ 2 ^ 64 := fun x => by
    unfold align8Nat; omega
  have add_align8_sub : ∀ a x : Nat, a + x + (align8Nat x - x) = a + align8Nat x := fun a x => by
    unfold align8Nat; omega
  have h4bv : ∀ x : BitVec 32, 4 * x.toNat ≤ 2 ^ 64 := fun x =>
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt x.isLt)) (by decide)
  have h8bv : ∀ x : BitVec 32, 4 * (2 * x.toNat) ≤ 2 ^ 64 := fun x =>
    Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 (Nat.le_of_lt x.isLt))) (by decide)
  unfold wcArenaMem at hm
  dsimp only at hm
  let szLnxt := align8Nat (4 * s.L.toNat)
  let szLrst := align8Nat s.L.toNat
  let szBad  := align8Nat (4 * s.n_bad.toNat)
  let szCons := align8Nat (4 * s.C.toNat)
  let szAnds := 8 * s.A.toNat
  let szVal  := align8Nat (s.M.toNat + 1)
  let szSt   := align8Nat s.L.toNat
  simp only [sep_assoc] at hm
  obtain ⟨b0, hb0L, hm0⟩ := wcCtxMem_to_bytesMem_frame hm
  rw [← sep_assoc] at hm0
  have hp0 : s.lnxt = s.work_ptr + BitVec.ofNat 64 b0.length := by rw [hLnxt, hb0L]
  rw [hp0] at hm0
  obtain ⟨b1, hb1L, hm1⟩ := join_array32_bytes_wc (by rw [hLnxtL]; exact h4bv s.L) hm0
  rw [← sep_assoc] at hm1
  have hp1 : s.work_ptr + BitVec.ofNat 64 b0.length + BitVec.ofNat 64 (4 * s.L.toNat) =
      s.work_ptr + BitVec.ofNat 64 b1.length := by
    rw [ptr_add_ofNat_assoc, hb1L, hLnxtL]
  rw [hp1] at hm1
  obtain ⟨b2, hb2L, hm2⟩ := join_region_bytes_wc (align8_pad_le _) hm1
  have hb2Le : b2.length = wcCtxBytesNat + szLnxt := by
    rw [hb2L, hb1L, hb0L, hLnxtL]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm2
  have hp2 : s.lrst = s.work_ptr + BitVec.ofNat 64 b2.length := by
    rw [hLrst, hLnxt, ptr_add_ofNat_assoc, hb2Le]
  rw [hp2] at hm2
  have hm3 := join_bytes_bytes_wc hm2
  let b3 := b2 ++ lrst
  have hb3L : b3.length = wcCtxBytesNat + szLnxt + s.L.toNat := by
    simp only [b3, List.length_append, hb2Le, hLrstL]
  rw [← sep_assoc] at hm3
  have hp3 : s.work_ptr + BitVec.ofNat 64 b2.length + BitVec.ofNat 64 s.L.toNat =
      s.work_ptr + BitVec.ofNat 64 b3.length := by
    rw [ptr_add_ofNat_assoc, hb2Le, hb3L]
  rw [hp3] at hm3
  obtain ⟨b4, hb4L, hm4⟩ := join_region_bytes_wc (align8_pad_le _) hm3
  have hb4Le : b4.length = wcCtxBytesNat + szLnxt + szLrst := by
    rw [hb4L, hb3L]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm4
  have hp4 : s.bad = s.work_ptr + BitVec.ofNat 64 b4.length := by
    rw [hBad, hLrst, hLnxt, hb4Le]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp4] at hm4
  obtain ⟨b5, hb5L, hm5⟩ := join_array32_bytes_wc (by rw [hBadL]; exact h4bv s.n_bad) hm4
  rw [← sep_assoc] at hm5
  have hp5 : s.work_ptr + BitVec.ofNat 64 b4.length + BitVec.ofNat 64 (4 * s.n_bad.toNat) =
      s.work_ptr + BitVec.ofNat 64 b5.length := by
    rw [ptr_add_ofNat_assoc, hb5L, hBadL]
  rw [hp5] at hm5
  obtain ⟨b6, hb6L, hm6⟩ := join_region_bytes_wc (align8_pad_le _) hm5
  have hb6Le : b6.length = wcCtxBytesNat + szLnxt + szLrst + szBad := by
    rw [hb6L, hb5L, hb4Le, hBadL]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm6
  have hp6 : s.cons = s.work_ptr + BitVec.ofNat 64 b6.length := by
    rw [hCons, hBad, hLrst, hLnxt, hb6Le]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp6] at hm6
  obtain ⟨b7, hb7L, hm7⟩ := join_array32_bytes_wc (by rw [hConsL]; exact h4bv s.C) hm6
  rw [← sep_assoc] at hm7
  have hp7 : s.work_ptr + BitVec.ofNat 64 b6.length + BitVec.ofNat 64 (4 * s.C.toNat) =
      s.work_ptr + BitVec.ofNat 64 b7.length := by
    rw [ptr_add_ofNat_assoc, hb7L, hConsL]
  rw [hp7] at hm7
  obtain ⟨b8, hb8L, hm8⟩ := join_region_bytes_wc (align8_pad_le _) hm7
  have hb8Le : b8.length = wcCtxBytesNat + szLnxt + szLrst + szBad + szCons := by
    rw [hb8L, hb7L, hb6Le, hConsL]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm8
  have hp8 : s.ands = s.work_ptr + BitVec.ofNat 64 b8.length := by
    rw [hAnds, hCons, hBad, hLrst, hLnxt, hb8Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp8] at hm8
  obtain ⟨b9, hb9L, hm9⟩ := join_array32_bytes_wc (by rw [hAndsL]; exact h8bv s.A) hm8
  have hb9Le : b9.length = wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds := by
    rw [hb9L, hb8Le, hAndsL]; dsimp only [szAnds]; rw [← Nat.mul_assoc]
  rw [← sep_assoc] at hm9
  have hp9 : s.val = s.work_ptr + BitVec.ofNat 64 b9.length := by
    rw [hVal, hAnds, hCons, hBad, hLrst, hLnxt, hb9Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp9] at hm9
  have hm10 := join_bytes_bytes_wc hm9
  let b10 := b9 ++ val
  have hb10L : b10.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + (s.M.toNat + 1) := by
    simp only [b10, List.length_append, hb9Le, hValL]
  rw [← sep_assoc] at hm10
  have hp10 : s.work_ptr + BitVec.ofNat 64 b9.length + BitVec.ofNat 64 (s.M.toNat + 1) =
      s.work_ptr + BitVec.ofNat 64 b10.length := by
    rw [ptr_add_ofNat_assoc, hb9Le, hb10L]
  rw [hp10] at hm10
  obtain ⟨b11, hb11L, hm11⟩ := join_region_bytes_wc (align8_pad_le _) hm10
  have hb11Le : b11.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal := by
    rw [hb11L, hb10L]; exact add_align8_sub _ _
  rw [← sep_assoc] at hm11
  have hp11 : s.state = s.work_ptr + BitVec.ofNat 64 b11.length := by
    rw [hSt, hVal, hAnds, hCons, hBad, hLrst, hLnxt, hb11Le]
    simp only [ptr_add_ofNat_assoc, Nat.add_assoc]; rfl
  rw [hp11] at hm11
  have hm12 := join_bytes_bytes_wc hm11
  let b12 := b11 ++ st
  have hb12L : b12.length =
      wcCtxBytesNat + szLnxt + szLrst + szBad + szCons + szAnds + szVal + s.L.toNat := by
    simp only [b12, List.length_append, hb11Le, hStL]
  rw [← sep_assoc] at hm12
  have hp12 : s.work_ptr + BitVec.ofNat 64 b11.length + BitVec.ofNat 64 s.L.toNat =
      s.work_ptr + BitVec.ofNat 64 b12.length := by
    rw [ptr_add_ofNat_assoc, hb11Le, hb12L]
  rw [hp12] at hm12
  obtain ⟨b13, hb13L, hm13⟩ := join_region_bytes_wc (align8_pad_le _) hm12
  have hb13Le : b13.length = wcNeedBytes s := by
    rw [hb13L, hb12L]; exact add_align8_sub _ _
  rw [← sep_assoc, ← hb13Le] at hm13
  obtain ⟨b14, hb14L, hm14⟩ :=
    join_region_bytes_wc (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt s.work_cap.isLt)) hm13
  exact ⟨b14, by rw [hb14L, hb13Le, Nat.add_sub_of_le hNeed], hm14⟩

/-- Collapse `wcCtxMem + trailing region` back into `bytesMem s.work_ptr workBs'`. -/
public theorem wcCtx_region_to_bytesMem {s : WcCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hCap : wcCtxBytesNat ≤ s.work_cap.toNat)
    (hm : (wcCtxMem s.work_ptr s ⋆
      region (s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
        (s.work_cap.toNat - wcCtxBytesNat) ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧
      (bytesMem s.work_ptr workBs' ⋆ R) m := by
  rw [sep_assoc] at hm
  obtain ⟨b0, hb0L, hm0⟩ := wcCtxMem_to_bytesMem_frame hm
  rw [← sep_assoc, ← hb0L] at hm0
  obtain ⟨b1, hb1L, hm1⟩ :=
    join_region_bytes_wc (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt s.work_cap.isLt)) hm0
  exact ⟨b1, by rw [hb1L, hb0L, Nat.add_sub_of_le hCap], hm1⟩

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
  simp only [bind, Option.bind]
  rw [hHdr]; dsimp only
  rw [hLat]; dsimp only
  rw [hOut]; dsimp only
  rw [hBad]; dsimp only
  rw [hCons]; dsimp only
  rw [hJSz]; dsimp only
  rw [hJLits]; dsimp only
  rw [hFair]; dsimp only
  rw [hAnds]

private theorem bv64_align8_mask (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFF8#64) = (x >>> 3) <<< 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hmask : ∀ k < 64, (0xFFFFFFFFFFFFFFF8#64 : BitVec 64).getLsbD k = decide (3 ≤ k) := by
    decide
  rw [hmask i hi]
  by_cases h3 : i < 3
  · have hd : decide (3 ≤ i) = false := decide_eq_false (by omega)
    simp [hd, h3]
  · have hge : 3 ≤ i := by omega
    have hd : decide (3 ≤ i) = true := decide_eq_true hge
    have hlt : ¬ i < 3 := by omega
    have hi3 : 3 + (i - 3) = i := by omega
    simp [hd, hlt, hi, hi3]

/-- Extract `align8Nat` equality from the C0 `(x + 7) & ~7` mask formula. -/
public theorem bv64_align8_eq {x : Nat} (hx : x + 7 < 2 ^ 64) :
    ((BitVec.ofNat 64 x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat x) := by
  rw [bv64_align8_mask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
    Nat.mod_eq_of_lt hx]
  have hDiv : (x + 7) >>> 3 = (x + 7) / 8 := Nat.shiftRight_eq_div_pow _ 3
  have hMul : ((x + 7) / 8) <<< 3 = ((x + 7) / 8) * 8 := by
    rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 by decide]
  rw [hDiv, hMul]
  have hLt : ((x + 7) / 8) * 8 < 2 ^ 64 := by omega
  have hLt2 : align8Nat x < 2 ^ 64 := by unfold align8Nat; omega
  rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hLt2]
  rfl

end LeanQbe.T.Examples.Cec.Witness.Proofs
