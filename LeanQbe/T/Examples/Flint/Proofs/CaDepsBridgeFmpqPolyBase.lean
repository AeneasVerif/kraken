/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyXgcdBase
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation

/-!
# Base `CaDeps` Bridges for FLINT `fmpq_poly` (`CaDepsBridgeFmpqPolyBase.lean`)

Discharges the `10` unconditional `fmpq_poly_*` contracts of `CaDeps.caDepsSpecs`
(`canonicalise`, `zero`, `one`, `equal`, `set`, `make_monic`, `neg`, `add`, `sub`, `mul`)
and exports shared `FmpqPolyReads`, IR-expression, arena, and math helpers for
`CaDepsBridgeFmpqPoly.lean` (`rem`, `invmod`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 0. Zero-Solver Arithmetic & Bundled-Frame Helpers -/

private theorem qpb_add1_lt64 {a b : Nat} (h1 : a < b) (h2 : b < 2 ^ 58) : a + 1 < 2 ^ 64 :=
  fk_lt64_58 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h1) h2)

private theorem qpb_mul_out_lt58 {a b : Nat} (ha : a ≤ 0x0FFFFFFF) (hb : b ≤ 0x0FFFFFFF) :
    a + b - 1 < 2 ^ 58 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ 1) (Nat.add_le_add ha hb)) (by decide)

private theorem qpb_mul_sum_lt64 {a b : Nat} (ha : a ≤ 0x0FFFFFFF) (hb : b ≤ 0x0FFFFFFF) :
    a + b < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) (by decide)

private theorem qpb_mul_ij_lt_out {i j a b : Nat} (hi : i < a) (hj : j < b) :
    i + j < a + b - 1 := by
  have h1 : i + j + 1 < a + b := by
    have ha : i + 1 ≤ a := Nat.succ_le_of_lt hi
    have h2 : i + 1 + j < a + b := Nat.add_lt_add_of_le_of_lt ha hj
    rwa [Nat.add_right_comm] at h2
  exact Nat.lt_sub_of_add_lt h1

private theorem qpb_add_lt_succ_eq {i j t : Nat} (hne : t ≠ i + j) :
    (i ≤ t ∧ t < i + (j + 1)) = (i ≤ t ∧ t < i + j) := by
  rw [← Nat.add_assoc]
  exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) hne⟩,
    fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_trans h2 (Nat.lt_succ_self _)⟩⟩

private theorem qpb_take_drop_len {α : Type} {ws : List α} {n alloc : Nat}
    (hge : n ≤ alloc) (hlen : ws.length = alloc) :
    (ws.take n).length + (ws.drop n).length = alloc := by
  rw [List.length_take_of_le (hlen.symm ▸ hge), List.length_drop, hlen, Nat.add_sub_of_le hge]

private theorem qpb_int_natCast_mul (a b : Nat) : (a : Int) * (b : Int) = ((a * b : Nat) : Int) :=
  (Int.natCast_mul a b).symm

private def BaseAddStatic (ctx pool arena res hd0 : BitVec 64) (ar1 : ArenaState)
    (n0 alloc : Nat) : Mem 64 → Prop :=
  FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
  cell64 (res + 8#64) hd0 ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
  cell64 (res + 24#64) (BitVec.ofNat 64 alloc)

private def BaseSetStatic (arena res hd0 : BitVec 64) (ar1 : ArenaState)
    (n0 alloc : Nat) : Mem 64 → Prop :=
  FlintArenaAt arena ar1 ⋆ cell64 (res + 8#64) hd0 ⋆
  cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc)

private def MulStaticBg (ctx pool arena res hd0 : BitVec 64) (ar : ArenaState)
    (outLen n0 alloc : Nat) : Mem 64 → Prop :=
  FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆
  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ cell64 (res + 8#64) hd0 ⋆
  cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc)

private def MulInnerBg (ctx pool arena res cRes0 hd0 : BitVec 64) (ar : ArenaState)
    (outLen n0 alloc : Nat) (ws0 : List (BitVec 64)) : Mem 64 → Prop :=
  cell64 res cRes0 ⋆ array64 cRes0 ws0 ⋆ MulStaticBg ctx pool arena res hd0 ar outLen n0 alloc

/-! ## 1. Reusable `FmpqPolyReads`, Frame, & Complex-Eval Helpers -/

private theorem wp_st_var {Γ : Env} {t : Ty} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs}
    (h : storeOk m t p) (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_idx_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {buf idx v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 (buf + idx * 8#64)) (hk : wp Γ Q X k (storeMem m i64 (buf + idx * 8#64) v)) :
    wp Γ Q X (.let_ { code := .mul i64, args := (Arg.var idx, Arg.imm 8, ()) } fun p1 =>
      .let_ { code := .add i64, args := (Arg.var buf, Arg.var p1.1, ()) } fun p2 =>
      .store (t := i64) (Arg.var v) (Arg.var p2.1) k) m := by
  fsteps_straight; exact ⟨h, hk⟩

private theorem wp_st_idx_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {buf idx v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 (buf + idx * 8#64)) (hk : wp Γ Q X k (storeMem m i64 (buf + idx * 8#64) v)) :
    wp Γ Q X (.let_ { code := .mul i64, args := (Arg.var idx, Arg.imm 8, ()) } fun p1 =>
      .let_ { code := .add i64, args := (Arg.var buf, Arg.var p1.1, ()) } fun p2 =>
      .store (t := i64) (Arg.imm v) (Arg.var p2.1) k) m := by
  fsteps_straight; exact ⟨h, hk⟩

public section

theorem ca_int_eq_of_cmpInt64_eq_zero {a b : Int}
    (h : cmpInt64 a b = 0#64) : a = b :=
  (cmpInt64_eq_zero_iff_kit a b).mp h

theorem ca_cmpInt64_self (a : Int) : cmpInt64 a a = 0#64 :=
  (cmpInt64_eq_zero_iff_kit a a).mpr rfl

theorem ca_bv_succ_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  fk_add1_tn h

theorem ca_bv_pred_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 :=
  fk_sub1_pos h

theorem qp_eq_memSub_right {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (P ⋆ Eq mR) m) : memSub mR m := by
  obtain ⟨_, m2, rfl, _, _, rfl⟩ := sep_iff.mp hm
  exact memSub_union_right

theorem qp_eq_loadVal {P : Mem 64 → Prop} {mR m : Mem 64} {t : Ty} {a : BitVec 64}
    {v : Val t} (hld : loadVal mR t a = some v) (hm : (P ⋆ Eq mR) m) :
    loadVal m t a = some v :=
  loadVal_of_memSub (qp_eq_memSub_right hm) hld

theorem qp_eq_to_R {P R : Mem 64 → Prop} {mR m : Mem 64}
    (hR : R mR) (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := by
  obtain ⟨m1, m2, rfl, hd, h1, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, rfl, hd, h1, hR⟩

theorem ca_align8_mul8 {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 58) :
    (((if (BitVec.ofNat 64 n * 8).toNat = 0 then 8
        else (BitVec.ofNat 64 n * 8).toNat) + 7) / 8) * 8 = 8 * n := by
  have h8lt : 8 * n < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by decide)) (by decide)
  have h8 : (BitVec.ofNat 64 n * 8).toNat = 8 * n := by
    rw [BitVec.toNat_mul, fk_ofNat58 hlt, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mul_comm, Nat.mod_eq_of_lt h8lt]
  rw [h8]
  simp only [Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 8) hpos), ↓reduceIte]
  rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm]

theorem qp_withDom_slotCap_to_slot {p : BitVec 64} {alloc : Nat} {D : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m) :
    (FmpqPolySlot p ⋆ R) m :=
  sep_mono (P' := FmpqPolySlot p) (fun _ h => fmpqPolySlotCap_to_slot h) (withDom_elim hm)

theorem qp_reads_unpack_hs {st : PoolState} {mR : Mem 64} {p : BitVec 64} {P : FmpqPoly}
    (hr : FmpqPolyReads st mR p P) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr hd : BitVec 64) (hs : List (BitVec 64)),
      0 < den ∧ zPolyIsNormal cs ∧ (cs = [] → den = 1) ∧
      (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧ P = qPolyOfZPoly cs den ∧
      P.length = cs.length ∧ hs.length = cs.length ∧ cs.length < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧ BigInt.Denotes st hd (den : Int) ∧
      loadVal mR i64 p = some cPtr ∧
      loadVal mR i64 (p + 8#64) = some hd ∧
      loadVal mR i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) ∧
      ∀ (i : BitVec 64), i.toNat < cs.length →
        loadVal mR i64 (cPtr + i * 8#64) = some (hs.getD i.toNat 0#64) := by
  rcases hr with ⟨mSub, hsub, hat⟩
  have hat1 : (FmpqPolyAt st p P ⋆ emp) mSub := by rw [sep_emp]; exact hat
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, hz, hg, hP, hPl, hlen, hlt,
    hden, hdd, hflat⟩ := fmpqPolyAt_unpack hat1
  refine ⟨cs, den, cPtr, hd, hs, hdp, hn, hz, hg, hP, hPl, hlen,
    Nat.lt_of_le_of_lt (hlen ▸ Nat.le_add_right hs.length tail.length) hlt, hden, hdd,
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hflat)),
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hflat)),
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hflat)), fun i hi => ?_⟩
  have hiH : i.toNat < hs.length := hlen.symm ▸ hi
  have hiArr : i.toNat < (hs ++ tail).length := by
    rw [List.length_append]; exact Nat.lt_of_lt_of_le hiH (Nat.le_add_right _ _)
  have hldSub := qp_array64_load_idx hiArr (fperm% hflat : (array64 cPtr (hs ++ tail) ⋆ _) mSub)
  rw [List.getElem_append_left hiH, ← list_getD_lt hiH] at hldSub
  exact loadVal_of_memSub hsub hldSub

theorem qp_reads_unpack {st : PoolState} {mR : Mem 64} {p : BitVec 64} {P : FmpqPoly}
    (hr : FmpqPolyReads st mR p P) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr hd : BitVec 64),
      0 < den ∧ zPolyIsNormal cs ∧ (cs = [] → den = 1) ∧
      (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧ P = qPolyOfZPoly cs den ∧
      P.length = cs.length ∧ cs.length < 2 ^ 58 ∧
      BigInt.Denotes st hd (den : Int) ∧
      loadVal mR i64 p = some cPtr ∧
      loadVal mR i64 (p + 8#64) = some hd ∧
      loadVal mR i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) ∧
      ∀ (i : BitVec 64) (hi : i.toNat < cs.length),
        ∃ h : BitVec 64,
          loadVal mR i64 (cPtr + i * 8#64) = some h ∧
          BigInt.Denotes st h (cs[i.toNat]'hi) := by
  obtain ⟨cs, den, cPtr, hd, hs, hdp, hn, hz, hg, hP, hPl, hlen, hlt, hden, hdd,
    hldC, hldD, hldL, hldI⟩ := qp_reads_unpack_hs hr
  refine ⟨cs, den, cPtr, hd, hdp, hn, hz, hg, hP, hPl, hlt, hdd, hldC, hldD, hldL, fun i hi =>
    ⟨hs.getD i.toNat 0#64, hldI i hi, ?_⟩⟩
  rw [list_getD_lt (hlen.symm ▸ hi)]
  exact BigIntListDenotes.getElem hden i.toNat (hlen.symm ▸ hi) hi

theorem qp_mem_of_loadVal_i64 {m : Mem 64} {a v : BitVec 64}
    (h : loadVal m i64 a = some v) : a ∈ m := by
  rw [loadVal, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, _⟩ := h
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, _⟩ := hi
  simpa using Mem.mem_of_loadBytes hbs (show 0 < i64.bytes by decide)

theorem qp_cell64_eq_reads_ne {a b v1 v2 : BitVec 64} {P : Mem 64 → Prop} {mR m : Mem 64}
    (hld : loadVal mR i64 b = some v2) (hm : (cell64 a v1 ⋆ P ⋆ Eq mR) m) : a ≠ b := by
  intro heq; subst heq
  have hm' : ((cell64 a v1 ⋆ Eq mR) ⋆ P) m := fperm% hm
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hm'
  obtain ⟨m1, m2, _, hd12, h1, rfl⟩ := sep_iff.mp h12
  have ha1 : a ∈ m1 := by
    rw [← h1, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have ha2 : a ∈ mR := qp_mem_of_loadVal_i64 hld
  exact eq_empty_iff_forall_not_mem.mp hd12 a
    (by rw [inter_eq, mem_inter_iff]; exact ⟨ha1, ha2⟩)

theorem qp_slotCap_eq_reads_ne {st : PoolState} {p q : BitVec 64} {alloc : Nat}
    {A : FmpqPoly} {D : BitVec 64 → Prop} {P : Mem 64 → Prop} {mR m : Mem 64}
    (hr : FmpqPolyReads st mR q A) (hm : (WithDom (FmpqPolySlotCap p alloc) D ⋆ P ⋆ Eq mR) m) :
    p ≠ q := by
  obtain ⟨cP, _, _, _, _, _, _, _, hflat⟩ := fmpqPolySlotCap_withDom_unpack
    (fperm% hm : (WithDom (FmpqPolySlotCap p alloc) D ⋆ (P ⋆ Eq mR)) m)
  obtain ⟨_, _, cQ, _, _, _, _, _, _, _, _, _, hldQ, _, _, _⟩ := qp_reads_unpack hr
  exact qp_cell64_eq_reads_ne hldQ (fperm% hflat : (cell64 p cP ⋆ _ ⋆ Eq mR) m)

theorem qp_take_set_denotes {st st' : PoolState} {ws : List (BitVec 64)} {csR : FmpzPoly}
    {idx : Nat} {vH : BitVec 64} (hExt : st.Extends st') (hws : idx < ws.length)
    (hcs : idx < csR.length) (hden : BigIntListDenotes st (ws.take idx) (csR.take idx))
    (hv : BigInt.Denotes st' vH (csR[idx]'hcs)) :
    BigIntListDenotes st' ((ws.set idx vH).take (idx + 1)) (csR.take (idx + 1)) := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hws),
      List.take_succ_eq_append_getElem hcs, List.getElem_set_self]
  have htk : (ws.set idx vH).take idx = ws.take idx := List.take_set_of_le (Nat.le_refl idx)
  rw [htk]
  exact BigIntListDenotes.append (BigIntListDenotes.mono hExt hden) ⟨hv, trivial⟩

theorem ca_at2_slot {st1 st2 : PoolState} {p1 p2 : BitVec 64} {P1 P2 : FmpqPoly}
    {c1 c2 : Nat} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st1 p1 P1 c1) d1 ⋆
      WithDom (FmpqPolyAtCap st2 p2 P2 c2) d2 ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p1 c1) d1 ⋆ WithDom (FmpqPolySlotCap p2 c2) d2 ⋆ R) m := by
  have h1 := qp_xgcd_atCap_to_slot (fperm% hm :
    (WithDom (FmpqPolyAtCap st1 p1 P1 c1) d1 ⋆ _) m)
  have h2 := qp_xgcd_atCap_to_slot (fperm% h1 :
    (WithDom (FmpqPolyAtCap st2 p2 P2 c2) d2 ⋆ _) m)
  fperm h2

theorem ca_at3_slot {st1 st2 st3 : PoolState} {p1 p2 p3 : BitVec 64} {P1 P2 P3 : FmpqPoly}
    {c1 c2 c3 : Nat} {d1 d2 d3 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st1 p1 P1 c1) d1 ⋆
      WithDom (FmpqPolyAtCap st2 p2 P2 c2) d2 ⋆
      WithDom (FmpqPolyAtCap st3 p3 P3 c3) d3 ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p1 c1) d1 ⋆ WithDom (FmpqPolySlotCap p2 c2) d2 ⋆
     WithDom (FmpqPolySlotCap p3 c3) d3 ⋆ R) m := by
  have h1 := ca_at2_slot (fperm% hm :
    (WithDom (FmpqPolyAtCap st1 p1 P1 c1) d1 ⋆ WithDom (FmpqPolyAtCap st2 p2 P2 c2) d2 ⋆ _) m)
  have h2 := qp_xgcd_atCap_to_slot (fperm% h1 :
    (WithDom (FmpqPolyAtCap st3 p3 P3 c3) d3 ⋆ _) m)
  fperm h2

theorem ca_slots2_memDom {p1 p2 : BitVec 64} {c1 c2 : Nat} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p1 c1) d1 ⋆ WithDom (FmpqPolySlotCap p2 c2) d2 ⋆ R) m) :
    (MemDom (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have h1 := withDom_toMemDom (fperm% hm : (WithDom (FmpqPolySlotCap p1 c1) d1 ⋆ _) m)
  have h2 := withDom_toMemDom (fperm% h1 : (WithDom (FmpqPolySlotCap p2 c2) d2 ⋆ _) m)
  have hm1 := memDom_merge (fperm% h2 : (MemDom d1 ⋆ MemDom d2 ⋆ _) m)
  fperm hm1

theorem ca_slots4_memDom {p1 p2 p3 p4 : BitVec 64} {c1 c2 c3 c4 : Nat}
    {d1 d2 d3 d4 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p1 c1) d1 ⋆ WithDom (FmpqPolySlotCap p2 c2) d2 ⋆
      WithDom (FmpqPolySlotCap p3 c3) d3 ⋆ WithDom (FmpqPolySlotCap p4 c4) d4 ⋆ R) m) :
    (MemDom (fun k => d1 k ∨ d2 k ∨ d3 k ∨ d4 k) ⋆ R) m := by
  have h1 := ca_slots2_memDom (fperm% hm :
    (WithDom (FmpqPolySlotCap p1 c1) d1 ⋆ WithDom (FmpqPolySlotCap p2 c2) d2 ⋆ _) m)
  have h2 := ca_slots2_memDom (fperm% h1 :
    (WithDom (FmpqPolySlotCap p3 c3) d3 ⋆ WithDom (FmpqPolySlotCap p4 c4) d4 ⋆ _) m)
  have hm1 := memDom_merge (fperm% h2 :
    (MemDom (fun k => d1 k ∨ d2 k) ⋆ MemDom (fun k => d3 k ∨ d4 k) ⋆ _) m)
  have hEq : (fun k => (d1 k ∨ d2 k) ∨ d3 k ∨ d4 k) = (fun k => d1 k ∨ d2 k ∨ d3 k ∨ d4 k) :=
    funext fun _ => propext or_assoc
  rw [hEq] at hm1
  fperm hm1

end

@[expose] public section

abbrev caSlot (p : BitVec 64) (c : Nat) (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpqPolySlotCap p c) d

abbrev caAt (st : PoolState) (p : BitVec 64) (P : FmpqPoly) (c : Nat)
    (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (FmpqPolyAtCap st p P c) d

abbrev caOp2 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk c (a, b, ())) fun p => k p.fst

abbrev caCmp (op : CmpOp) (a b : Arg Val i64)
    (k : Val Ty.bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool rfl) (a, b, ())) fun p => k p.fst

abbrev caOff (p : Val i64) (off : Int) (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  caOp2 (OpCode.add i64) (Arg.var p) (Arg.imm off) k

abbrev caIdx (buf idx : Val i64) (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  caOp2 (OpCode.mul i64) (Arg.var idx) (Arg.imm 8) fun o =>
  caOp2 (OpCode.add i64) (Arg.var buf) (Arg.var o) k

abbrev caAbort (arena savedTop : Val i64) : Expr Val Cont [i64] :=
  caOff arena 8 fun pt => Expr.store (Arg.var savedTop) (Arg.var pt) (Expr.ret (Arg.imm 0, ()))

abbrev caLdOff (p : Val i64) (off : Int) (k : Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := caOff p off fun q => Expr.load i64 (Arg.var q) k

abbrev caStOff (v p : Val i64) (off : Int) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  caOff p off fun q => Expr.store (Arg.var v) (Arg.var q) k

abbrev caLdIdx (buf idx : Val i64) (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  caIdx buf idx fun q => Expr.load i64 (Arg.var q) k

abbrev caStIdx (v buf idx : Val i64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  caIdx buf idx fun q => Expr.store (Arg.var v) (Arg.var q) k

abbrev caCall1 (as : List Ty) (nm : Sym) (xs : Tup (Arg Val) as)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call (as := as) (bs := [i64]) nm xs fun p => k p.fst

abbrev caCallZ (as : List Ty) (nm : Sym) (xs : Tup (Arg Val) as)
    (kZ kNz : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call (as := as) (bs := [i64]) nm xs fun pr =>
  caCmp CmpOp.eq (Arg.var pr.fst) (Arg.imm 0) fun pz => Expr.jnz (Arg.var pz) kZ kNz

end

private theorem qp_make_monic_raw_props {cs : FmpzPoly} (hn : zPolyIsNormal cs)
    (hlen : 2 ≤ cs.length) :
    let lc := cs.getD (cs.length - 1) 0
    let M := qPolyNormalise (cs.map fun c : Int => (c : Rat) / (lc : Rat))
    lc ≠ 0 ∧ qPolyIsMonic M ∧ M.length = cs.length ∧
    ∀ z : CComplex, evalZPolyC cs z = (0, 0) → evalQPolyC M z = (0, 0) := by
  intro lc M
  have hcsNe : cs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hlcNz : lc ≠ 0 := zPolyIsNormal_last_ne_zero hn hcsNe
  have hmapNorm : qPolyIsNormal (cs.map fun c : Int => (c : Rat) / (lc : Rat)) :=
    qPolyDivMap_normal hn hlcNz
  have hMeq : M = cs.map fun c : Int => (c : Rat) / (lc : Rat) := hmapNorm.symm
  have hMlen : M.length = cs.length := by rw [hMeq, List.length_map]
  have hMne : M ≠ [] := List.ne_nil_of_length_pos (hMlen.symm ▸ Nat.lt_of_lt_of_le (by decide) hlen)
  have hMonic : qPolyIsMonic M := by
    refine ⟨qPolyIsNormal_normalise _, hMne, ?_⟩
    rw [qPolyLead_eq_getD (qPolyIsNormal_normalise _) hMne, hMlen, qPolyNormalise_getD,
      qPolyDivMap_getD]
    have hlcR : (lc : Rat) ≠ 0 := rat_intCast_ne_zero hlcNz
    change (lc : Rat) / (lc : Rat) = 1
    rw [Rat.div_def, Rat.mul_inv_cancel _ hlcR]
  refine ⟨hlcNz, hMonic, hMlen, fun z hz => ?_⟩
  rw [evalQPolyC_eq, evalQPolyComplex_divMap, ← evalZPolyC_eq, hz]
  change CComplex.cMul (CReal.ofRat ((1 : Rat) / (lc : Rat)), 0) (0, 0) = (0, 0)
  apply CComplex.ext <;> simp only [CComplex.cMul, CReal.mul_zero, CReal.sub_zero, CReal.add_zero]

/-! ## 2. Direct `Spec.Le` Bridges (`canonicalise`, `zero`, `one`) -/

public section

/-- `Spec.Le` bridge: `CaDeps.fmpqPolyCanonSpec ≤ fmpqPolyCanonicaliseFullSpec`. -/
theorem fmpqPolyCanon_le_ca :
    Spec.Le CaDeps.fmpqPolyCanonSpec fmpqPolyCanonicaliseFullSpec := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, cs, den, R, hwf, hdenPos, hm, hQ⟩
  left
  refine ⟨st, cs, (den : Int), R, hwf, hm, ?_⟩
  dsimp only; intro rc st' m' hrc hwf' hExt
  have hPeq : qPolyNormalise (cs.map fun c : Int => (c : Rat) / ((den : Int) : Rat)) =
      qPolyOfZPoly cs den := rfl
  rw [hPeq]
  exact hQ rc st' m' hrc ⟨hwf', hExt⟩

/-- `Spec.Le` bridge: `CaDeps.fmpqPolyZeroSpec ≤ fmpqPolyZeroSpec`. -/
theorem fmpqPolyZero_le_ca :
    Spec.Le CaDeps.fmpqPolyZeroSpec fmpqPolyZeroSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  obtain ⟨dP, hm1⟩ := withDom_intro hm
  obtain ⟨alloc, hm2⟩ := qp_slot_withDom_to_cap hm1
  refine ⟨st, alloc, dP, R, hwf, hm2, fun m' hm' => ?_⟩
  exact hQ m' (qp_withDom_atCap_to_at hm')

/-- `Spec.Le` bridge: `CaDeps.fmpqPolyOneSpec ≤ fmpqPolyOneSpec`. -/
theorem fmpqPolyOne_le_ca :
    Spec.Le CaDeps.fmpqPolyOneSpec fmpqPolyOneSpec := by
  rintro ⟨arena, p, ⟨⟩⟩ m Q X ⟨st, ar, R, hwf, harWf, hm, hQ⟩
  obtain ⟨dP, hm1⟩ := withDom_intro (fperm% hm : (FmpqPolySlot p ⋆ _) m)
  obtain ⟨alloc, hm2⟩ := qp_slot_withDom_to_cap hm1
  refine ⟨st, ar, alloc, dP, R, hwf, harWf, fperm% hm2, ?_⟩
  intro rc ar' alloc' dRes' m' hrc har' hExtAr _ _
  constructor
  · intro h1 hm'
    have h1' := qp_withDom_atCap_to_at
      (fperm% hm' : (WithDom (FmpqPolyAtCap st p qPolyOne alloc') dRes' ⋆ _) m')
    change (FmpqPolyAt st p [1] ⋆ _) m' at h1'
    exact (hQ rc ar' m' hrc har' hExtAr).1 h1 (fperm% h1')
  · intro h0 hm'
    have h0' := qp_withDom_slotCap_to_slot
      (fperm% hm' : (WithDom (FmpqPolySlotCap p alloc') dRes' ⋆ _) m')
    exact (hQ rc ar' m' hrc har' hExtAr).2 h0 (fperm% h0')

/-! ## 3. Core `Reads` / Raw WP Proofs (`equal`, `set`, `make_monic`, `neg`) -/

/-- `fmpq_poly_equal(pool, a, b) -> 1` iff `A = B` (`CaDeps.fmpqPolyEqualReadsSpec`). -/
theorem fmpq_poly_equal_ca_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolyEqualReadsSpec xs m Q X →
      Func.wp Γ fmpq_poly_equal.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, A, B, R, hwf, hm, hQ⟩
  obtain ⟨mPool, mR, rfl, hdPR, hPool, hrA, hrB, hRmR⟩ := sep_iff.mp hm
  have hmEq : (BiPool.At pool st ⋆ Eq mR) (mPool.union mR) :=
    sep_iff.mpr ⟨mPool, mR, rfl, hdPR, hPool, rfl⟩
  obtain ⟨csA, denA, cA, hdA, hdpA, hnA, hzA, hgA, hPA, hPlA, hltA,
    hddA, hldCA, hldDA, hldLA, hldAi⟩ := qp_reads_unpack hrA
  obtain ⟨csB, denB, cB, hdB, hdpB, hnB, hzB, hgB, hPB, hPlB, hltB,
    hddB, hldCB, hldDB, hldLB, hldBi⟩ := qp_reads_unpack hrB
  have hlenANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := fk_ofNat58 hltA
  have hlenBNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := fk_ofNat58 hltB
  dsimp only [Func.wp, fmpq_poly_equal, fmpq_poly_equal_body]
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldLA hmEq) ?_
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldLB hmEq) ?_
  fbranch hneLen heqLen
  · fsteps_straight
    have hABne : A ≠ B := fun h => by
      apply hneLen; have := congrArg List.length h; rw [hPlA, hPlB] at this; rw [this]
    simp only [hABne, ↓reduceIte] at hQ; exact hQ
  have hlenEq : csA.length = csB.length := by
    have := congrArg BitVec.toNat heqLen; rwa [hlenANat, hlenBNat] at this
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldLA hmEq) ?_
  fbranch hlen0 hlenNz
  · fsteps_straight
    have hcsA0 : csA.length = 0 := hlenANat ▸ bv64_eq_zero_toNat hlen0
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (hPlA.trans hcsA0)
    have hB0 : B = [] := List.eq_nil_of_length_eq_zero (hPlB.trans (hlenEq.symm.trans hcsA0))
    simp only [hA0, hB0, ↓reduceIte] at hQ; exact hQ
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldDA hmEq) ?_
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldDB hmEq) ?_; fsteps_straight
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (denA : Int), (denB : Int), Eq mR, hwf, hddA, hddB, hmEq, ?_⟩
  dsimp only
  fbranch hdNe hdEq
  · fsteps_straight
    have hABne : A ≠ B := by
      intro h; subst h
      have hU := fmpq_poly_canon_unique hdpA hdpB hnA hnB hzA hzB hgA hgB (hPA.symm.trans hPB)
      exact hdNe (by rw [hU.2]; exact ca_cmpInt64_self _)
    simp only [hABne, ↓reduceIte] at hQ; exact hQ
  have hdenEq : denA = denB := Int.ofNat.inj (ca_int_eq_of_cmpInt64_eq_zero hdEq)
  fwhile_vars (μ := fun i => csA.length - i.toNat)
    (inv := fun i mi =>
      mi = mPool.union mR ∧ i.toNat ≤ csA.length ∧
      ∀ k, k < i.toNat → csA.getD k 0 = csB.getD k 0)
  · rintro ⟨rfl, hile, hpref⟩
    fsteps_straight; refine wp_ld (qp_eq_loadVal hldLA hmEq) ?_
    fbranch hilt hige
    · rw [hlenANat] at hilt
      have hiltB : i.toNat < csB.length := hlenEq ▸ hilt
      obtain ⟨hAi, hldAiM, hAiDen⟩ := hldAi i hilt
      obtain ⟨hBi, hldBiM, hBiDen⟩ := hldBi i hiltB
      fsteps_straight; refine wp_ld (qp_eq_loadVal hldCA hmEq) ?_
      fsteps_straight; refine wp_ld (qp_eq_loadVal hldAiM hmEq) ?_
      fsteps_straight; refine wp_ld (qp_eq_loadVal hldCB hmEq) ?_
      fsteps_straight; refine wp_ld (qp_eq_loadVal hldBiM hmEq) ?_; fsteps_straight
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st, csA[i.toNat]'hilt, csB[i.toNat]'hiltB, Eq mR, hwf, hAiDen, hBiDen, hmEq, ?_⟩
      dsimp only
      fbranch hciNe hciEq
      · fsteps_straight
        have hABne : A ≠ B := by
          intro h; subst h
          have hU := fmpq_poly_canon_unique hdpA hdpB hnA hnB hzA hzB hgA hgB (hPA.symm.trans hPB)
          have heqC : csA[i.toNat]'hilt = csB[i.toNat]'hiltB := by simp [hU.1]
          exact hciNe (by rw [heqC]; exact ca_cmpInt64_self _)
        simp only [hABne, ↓reduceIte] at hQ; exact hQ
      · fsteps_straight
        have heqC : csA[i.toNat]'hilt = csB[i.toNat]'hiltB :=
          ca_int_eq_of_cmpInt64_eq_zero hciEq
        have hi1 := ca_bv_succ_toNat (x := i) (qpb_add1_lt64 hilt hltA)
        refine hBack (i + 1#64) _ (by rw [hi1]; exact fk_sub_dec hilt)
          ⟨rfl, by rw [hi1]; exact Nat.succ_le_of_lt hilt, fun k hk => ?_⟩
        rw [hi1] at hk
        by_cases hki : k = i.toNat
        · subst hki; rw [list_getD_lt hilt, list_getD_lt hiltB]; exact heqC
        · exact hpref k (fk_lt_succ_ne hk hki)
    · fsteps_straight; rw [hlenANat] at hige
      have hcsEq : csA = csB := by
        apply List.ext_getElem hlenEq
        intro k hk1 hk2
        have := hpref k (Nat.lt_of_lt_of_le hk1 hige)
        rwa [list_getD_lt hk1, list_getD_lt hk2] at this
      have hABeq : A = B := by rw [hPA, hPB, hcsEq, hdenEq]
      simp only [hABeq, ↓reduceIte] at hQ; exact hQ
  · fsteps_straight; exact hJ 0#64 _ ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩

end

@[expose] public section

/-- Unified `fmpq_poly_set` contract for Calcium bridges:
* `res = a`: unconditional no-op returning `1#64` (works on `FmpqPolyRawAt`, `FmpqPolyAt`, etc.).
* `res ≠ a`: `WithDom` + capacity-preserving + zero-realloc copy from `FmpqPolyReads`. -/
def fmpqPolySetCaFullSpec : Spec [i64, i64, i64] [i64] := fun (arena, res, a, ()) m Q _ =>
  (res = a ∧ Q (1#64, ()) m) ∨
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpqPoly) (alloc : Nat)
    (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap res alloc) dRes ⋆
     (fun mR => FmpqPolyReads st mR a A ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
      (A.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      (rc = 1#64 →
        (FlintArenaAt arena ar' ⋆ WithDom (FmpqPolyAtCap st res A alloc') dRes' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arena ar' ⋆ WithDom (FmpqPolySlotCap res alloc') dRes' ⋆ R) m' →
          Q (0#64, ()) m')

end

public section

/-- `fmpq_poly_set(arena, res, a) -> {0, 1}` (`fmpqPolySetCaFullSpec`). -/
theorem fmpq_poly_set_ca_full_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec) :
    ∀ xs m Q X, fmpqPolySetCaFullSpec xs m Q X → Func.wp Γ fmpq_poly_set.body xs m Q X := by
  rintro ⟨arena, res, a, ⟨⟩⟩ m Q X (⟨hEq, hQ⟩ | ⟨st, ar, A, alloc, dRes, R, hwf, harWf, hm, hQ⟩)
  · subst hEq
    dsimp only [Func.wp, fmpq_poly_set, fmpq_poly_set_body]
    fguard; fsteps_straight; exact hQ
  · have hmSp : ((FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap res alloc) dRes) ⋆
        (fun mR => FmpqPolyReads st mR a A ∧ R mR)) m := fperm% hm
    obtain ⟨mH, mR, rfl, hdHR, hH, hrA, hRmR⟩ := sep_iff.mp hmSp
    have hmEq : (FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap res alloc) dRes ⋆ Eq mR)
        (mH.union mR) := by
      have h1 : ((FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap res alloc) dRes) ⋆ Eq mR)
          (mH.union mR) := sep_iff.mpr ⟨mH, mR, rfl, hdHR, hH, rfl⟩
      fperm h1
    have hNe : res ≠ a := qp_slotCap_eq_reads_ne hrA
      (fperm% hmEq : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ _ ⋆ Eq mR) (mH.union mR))
    obtain ⟨csA, denA, cA, hdA, hdpA, hnA, hzA, hgA, hPA, hPlA, hltA,
      hddA, hldCA, hldDA, hldLA, hldAi⟩ := qp_reads_unpack hrA
    have hcsANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := fk_ofNat58 hltA
    dsimp only [Func.wp, fmpq_poly_set, fmpq_poly_set_body]
    fbranch hEq _hNe'
    · exact absurd hEq hNe
    fsteps_straight; refine wp_ld (qp_eq_loadVal hldLA (fperm% hmEq : (_ ⋆ Eq mR) (mH.union mR))) ?_
    fbranch hlen0 hlenNz
    · have hA0 : A = qPolyZero := by
        have h0 : csA.length = 0 := by have := bv64_eq_zero_toNat hlen0; rwa [hcsANat] at this
        have hnil : csA = [] := List.eq_nil_of_length_eq_zero h0
        rw [hPA, hnil]; rfl
      refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, alloc, dRes, FlintArenaAt arena ar ⋆ Eq mR, hwf, fperm% hmEq, ?_⟩
      dsimp only; intro m1 hm1; fsteps_straight
      rw [← hA0] at hm1
      exact (hQ 1#64 ar alloc dRes m1 (Or.inr rfl) harWf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
        (qp_eq_to_R hRmR (fperm% hm1))
    obtain ⟨cRes0, hdRes0, n0, ws0, hn0le, hws0Len, hltRes0, hdomRes0, hflatRes⟩ :=
      fmpqPolySlotCap_withDom_unpack
        (fperm% hmEq : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ _) (mH.union mR))
    have hbuf : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dRes ⋆
        (FlintArenaAt arena ar ⋆ Eq mR)) (mH.union mR) :=
      fmpqPolyBufAt_withDom_pack (p := res) (cPtr := cRes0) (hd := hdRes0) (n := n0)
        (ws := ws0) (D := dRes) (hws0Len.symm ▸ hn0le) (hws0Len.symm ▸ hltRes0)
        (by simpa [hws0Len] using hdomRes0) (by rw [hws0Len]; fperm hflatRes)
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, n0, hdRes0, ws0, dRes, Eq mR, harWf, fperm% hbuf, ?_⟩
    dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 hCons1 hNoRealloc
    constructor
    · intro h1 hgeOld hgeLen _ hm1
      subst h1; fguard
      rw [hcsANat] at hgeLen
      obtain ⟨cRes1, _, hltRes1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws1) dNew ⋆ _) m1)
      have hflat1B : (cell64 res cRes1 ⋆ array64 cRes1 ws1 ⋆
          BaseSetStatic arena res hdRes0 ar1 n0 ws1.length ⋆ Eq mR) m1 := by
        unfold BaseSetStatic; fperm hflat1
      fwhile_vars (μ := fun i => csA.length - i.toNat)
        (inv := fun i mi =>
          ∃ wsI : List (BitVec 64),
            i.toNat ≤ csA.length ∧ wsI.length = ws1.length ∧
            BigIntListDenotes st (wsI.take i.toNat) (csA.take i.toNat) ∧
            (cell64 res cRes1 ⋆ array64 cRes1 wsI ⋆
             BaseSetStatic arena res hdRes0 ar1 n0 ws1.length ⋆ Eq mR) mi)
      · rintro ⟨wsI, hile, hwsILen, hdenI, hmi⟩
        fbranch hilt hige
        · rw [hcsANat] at hilt
          have hiW : i.toNat < wsI.length := hwsILen.symm ▸ Nat.lt_of_lt_of_le hilt hgeLen
          obtain ⟨hAi, hldAiM, hAiDen⟩ := hldAi i hilt
          obtain ⟨hstI, hmi1⟩ := qp_array64_store_idx (i := i) (v := hAi) hiW
            (fperm% hmi : (array64 cRes1 wsI ⋆ _) mi)
          have hi1 := ca_bv_succ_toNat (x := i) (qpb_add1_lt64 hilt hltA)
          fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmi)) ?_
          fsteps_straight; refine wp_ld (qp_eq_loadVal hldCA (fperm% hmi : (_ ⋆ Eq mR) mi)) ?_
          fsteps_straight; refine wp_ld (qp_eq_loadVal hldAiM (fperm% hmi : (_ ⋆ Eq mR) mi)) ?_
          refine wp_st_idx_var hstI ?_; fsteps_straight
          refine hBack (i + 1#64) _ (by rw [hi1]; exact fk_sub_dec hilt)
            ⟨wsI.set i.toNat hAi, by rw [hi1]; exact Nat.succ_le_of_lt hilt, by simp [hwsILen],
              ?_, fperm% hmi1⟩
          rw [hi1]
          exact qp_take_set_denotes (PoolState.Extends.refl st) hiW hilt hdenI hAiDen
        · rw [hcsANat] at hige
          have hiEq : i.toNat = csA.length := Nat.le_antisymm hile hige
          rw [hiEq, List.take_length] at hdenI
          unfold BaseSetStatic at hmi
          obtain ⟨hstD, hmi1⟩ := store_cell64 hdA (fperm% hmi : (cell64 (res + 8#64) hdRes0 ⋆ _) mi)
          obtain ⟨hstL, hmi2⟩ := store_cell64 (BitVec.ofNat 64 csA.length) (fperm% hmi1 :
              (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) (storeMem mi i64 (res + 8#64) hdA))
          have hsplit : wsI = wsI.take csA.length ++ wsI.drop csA.length :=
            (List.take_append_drop csA.length wsI).symm
          have hpack : (WithDom (FmpqPolyAtCap st res A ws1.length) dNew ⋆
              (FlintArenaAt arena ar1 ⋆ Eq mR))
              (storeMem (storeMem mi i64 (res + 8#64) hdA) i64 (res + 16#64)
                (BitVec.ofNat 64 csA.length)) :=
            fmpqPolyAtCap_withDom_pack (st := st) (p := res) (cPtr := cRes1)
              (hd := hdA) (cs := csA) (den := denA) (P := A) (hs := wsI.take csA.length)
              (tail := wsI.drop csA.length) (alloc := ws1.length) (D := dNew)
              hdpA hnA hzA hgA hPA (List.length_take_of_le (hwsILen.symm ▸ hgeLen))
              (qpb_take_drop_len hgeLen hwsILen) hltRes1 hdenI hddA hdNew
              (by rw [← hsplit]; fperm hmi2)
          fsteps_straight; refine wp_ld (qp_eq_loadVal hldDA (fperm% hmi : (_ ⋆ Eq mR) mi)) ?_
          refine wp_st_off_var hstD (wp_st_off_var hstL ?_); fsteps_straight
          exact (hQ 1#64 ar1 ws1.length dNew _ (Or.inr rfl) har1 hExt1 hCons1 (fun hle => by
            obtain ⟨rfl, rfl, hwsEq⟩ := hNoRealloc (by rw [hcsANat, hws0Len, ← hPlA]; exact hle)
            exact ⟨rfl, rfl, by rw [hwsEq, hws0Len]⟩)).1 rfl
            (qp_eq_to_R hRmR (fperm% hpack))
      · fsteps_straight; exact hJ 0#64 m1 ⟨ws1, Nat.zero_le _, rfl, by simp [BigIntListDenotes],
          hflat1B⟩
    · intro h0 harEq hdEq hm1
      subst h0; subst harEq; subst hdEq
      fguard; fsteps_straight
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dNew ⋆ _) m1)
      rw [hws0Len] at hsp
      exact (hQ 0#64 ar1 alloc dNew m1 (Or.inl rfl) harWf (ArenaState.Extends.refl ar1)
        (ArenaState.Conserves.refl ar1 dNew) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
        (qp_eq_to_R hRmR (fperm% hsp))

/-- `Spec.Le` bridge: `CaDeps.fmpqPolySetReadsSpec ≤ fmpqPolySetCaFullSpec`. -/
theorem fmpqPolySetCaFull_le_ca :
    Spec.Le CaDeps.fmpqPolySetReadsSpec fmpqPolySetCaFullSpec := by
  rintro ⟨arena, res, a, ⟨⟩⟩ m Q X ⟨st, ar, A, R, hwf, harWf, hm, hQ⟩
  right
  obtain ⟨dRes, hm1⟩ := withDom_intro (fperm% hm : (FmpqPolySlot res ⋆ _) m)
  obtain ⟨alloc, hm2⟩ := qp_slot_withDom_to_cap hm1
  refine ⟨st, ar, A, alloc, dRes, R, hwf, harWf, fperm% hm2, ?_⟩
  intro rc ar' alloc' dRes' m' hrc har' hExtAr _ _
  constructor
  · intro h1 hm'
    have h1' := qp_withDom_atCap_to_at
      (fperm% hm' : (WithDom (FmpqPolyAtCap st res A alloc') dRes' ⋆ _) m')
    exact (hQ rc ar' m' hrc har' hExtAr).1 h1 (fperm% h1')
  · intro h0 hm'
    have h0' := qp_withDom_slotCap_to_slot
      (fperm% hm' : (WithDom (FmpqPolySlotCap res alloc') dRes' ⋆ _) m')
    exact (hQ rc ar' m' hrc har' hExtAr).2 h0 (fperm% h0')

/-- `fmpq_poly_set(arena, res, a) -> {0, 1}` (`CaDeps.fmpqPolySetReadsSpec`). -/
theorem fmpq_poly_set_ca_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolySetReadsSpec xs m Q X →
      Func.wp Γ fmpq_poly_set.body xs m Q X :=
  fun xs m Q X h => fmpq_poly_set_ca_full_wp Γ hZero hFit xs m Q X
    (fmpqPolySetCaFull_le_ca xs m Q X h)

/-- `fmpq_poly_make_monic(ctx, res, res) -> {0, 1}` (`CaDeps.fmpqPolyMakeMonicRawSpec`). -/
theorem fmpq_poly_make_monic_ca_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolyMakeMonicRawSpec xs m Q X →
      Func.wp Γ fmpq_poly_make_monic.body xs m Q X := by
  rintro ⟨ctx, res, a, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, cs, den, R, hEq, hwf, harWf, hn, hlen2, hdnz, hm, hQ⟩
  subst hEq
  have hmRaw : (FmpqPolyRawAt st res cs den ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ R)) m := fperm% [CaPolyCtxPtrs] hm
  rcases sep_iff.mp hmRaw with ⟨m1, m2, rfl, hd12,
    ⟨cR, hdR, hsR, tailR, _, hlenR, hltR, hdenR, hddR, hm1⟩, hm2⟩
  have hflat : (cell64 res cR ⋆ cell64 (res + 8#64) hdR ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (res + 24#64) (BitVec.ofNat 64 (hsR.length + tailR.length)) ⋆
      array64 cR (hsR ++ tailR) ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ R) (m1.union m2) := by
    have h0 : ((cell64 res cR ⋆ cell64 (res + 8#64) hdR ⋆
        cell64 (res + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (res + 24#64) (BitVec.ofNat 64 (hsR.length + tailR.length)) ⋆
        array64 cR (hsR ++ tailR)) ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
        BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ R)) (m1.union m2) :=
      sep_iff.mpr ⟨m1, m2, rfl, hd12, hm1, hm2⟩
    fperm h0
  have hcsLt58 : cs.length < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (hlenR ▸ Nat.le_add_right hsR.length tailR.length) hltR
  have hcsPos : 0 < cs.length := Nat.lt_of_lt_of_le (by decide) hlen2
  have hcsNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := fk_ofNat58 hcsLt58
  have hlenNe0 : BitVec.ofNat 64 cs.length ≠ 0#64 := fun h =>
    Nat.ne_of_gt hcsPos (hcsNat ▸ bv64_eq_zero_toNat h)
  have hidxNat : (BitVec.ofNat 64 cs.length - 1#64).toNat = cs.length - 1 := by
    rw [ca_bv_pred_toNat (hcsNat.symm ▸ hcsPos), hcsNat]
  have hm1LtC : cs.length - 1 < cs.length := Nat.sub_lt hcsPos Nat.zero_lt_one
  have hm1LtH : cs.length - 1 < hsR.length := hlenR.symm ▸ hm1LtC
  have hltArr : (BitVec.ofNat 64 cs.length - 1#64).toNat < (hsR ++ tailR).length := by
    rw [hidxNat, List.length_append]; exact Nat.lt_of_lt_of_le hm1LtH (Nat.le_add_right _ _)
  let lcH := (hsR ++ tailR)[(BitVec.ofNat 64 cs.length - 1#64).toNat]'hltArr
  have hgetLc : lcH = hsR[cs.length - 1]'hm1LtH := by
    dsimp only [lcH]; rw [List.getElem_append_left (hidxNat.symm ▸ hm1LtH)]; congr 1
  have hlcDen : BigInt.Denotes st lcH (cs.getD (cs.length - 1) 0) := by
    rw [hgetLc, list_getD_lt hm1LtC]
    exact BigIntListDenotes.getElem hdenR (cs.length - 1) hm1LtH hm1LtC
  obtain ⟨hlcNz, hMonic, hMlen, hMroot⟩ := qp_make_monic_raw_props hn hlen2
  dsimp only [Func.wp, fmpq_poly_make_monic, fmpq_poly_make_monic_body]
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat)) ?_
  fbranch hlen0 _hlenNz
  · exact absurd hlen0 hlenNe0
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat)) ?_; fsteps_straight
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine Or.inl ⟨rfl, ?_⟩
  fguard
  obtain ⟨hstD, hmAfter⟩ := store_cell64 lcH
    (fperm% hflat : (cell64 (res + 8#64) hdR ⋆ _) (m1.union m2))
  have hraw2 : (BiPool.At pool st ⋆ FmpqPolyRawAt st res cs (cs.getD (cs.length - 1) 0) ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆ R))
      (storeMem (m1.union m2) i64 (res + 8#64) lcH) := by
    have h0 : ((cell64 res cR ⋆ cell64 (res + 8#64) lcH ⋆
        cell64 (res + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (res + 24#64) (BitVec.ofNat 64 (hsR.length + tailR.length)) ⋆
        array64 cR (hsR ++ tailR)) ⋆
        (BiPool.At pool st ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         FlintArenaAt arena ar ⋆ R)) (storeMem (m1.union m2) i64 (res + 8#64) lcH) := fperm% hmAfter
    rcases sep_iff.mp h0 with ⟨mA, mB, hu, hd, hA, hB⟩
    have hA' : FmpqPolyRawAt st res cs (cs.getD (cs.length - 1) 0) mA :=
      ⟨cR, lcH, hsR, tailR, hlcNz, hlenR, hltR, hdenR, hlcDen, hA⟩
    have h1 : (FmpqPolyRawAt st res cs (cs.getD (cs.length - 1) 0) ⋆
        (BiPool.At pool st ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         FlintArenaAt arena ar ⋆ R)) (storeMem (m1.union m2) i64 (res + 8#64) lcH) :=
      sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩
    fperm h1
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat)) ?_
  fsteps_straight; refine wp_ld (qp_array64_load_idx hltArr (fperm% hflat)) ?_
  refine wp_st_off_var hstD ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hmAfter)) ?_; fsteps_straight
  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
  refine ⟨st, cs, cs.getD (cs.length - 1) 0, _, hwf, hraw2, ?_⟩
  dsimp only; intro rc st' m' hrc hwf' hExt
  have hStep : CaPolyStep st st' ar ar := ⟨hwf', hExt, harWf, ArenaState.Extends.refl ar⟩
  constructor
  · intro h1 hm'
    exact (hQ rc st' ar _ m' hrc hStep).1 h1 hMonic hMlen hMroot (fperm% [CaPolyCtxPtrs] hm')
  · intro h0 hm'
    exact (hQ rc st' ar [] m' hrc hStep).2 h0 (fperm% [CaPolyCtxPtrs] hm')

/-- `fmpq_poly_neg(ctx, res, a) -> {0, 1}` (`CaDeps.fmpqPolyNegSpec`). -/
theorem fmpq_poly_neg_ca_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolyNegSpec xs m Q X → Func.wp Γ fmpq_poly_neg.body xs m Q X := by
  rintro ⟨ctx, res, a, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, R, hwf, harWf, hm, hQ⟩
  by_cases hEq : res = a
  · -- In-place `res = a`: delegate directly to `fmpq_poly_neg_wp`!
    subst hEq
    simp only [↓reduceIte, ne_eq, not_true_eq_false, false_implies, true_and] at hm
    have hmR' : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyAt st res A ⋆ R) m := hm
    obtain ⟨alloc, dRes, hm1⟩ := qp_at_to_withDom_atCap (fperm% hmR' : (FmpqPolyAt st res A ⋆ _) m)
    refine fmpq_poly_neg_wp Γ hZero hFit hNeg (ctx, res, res, ()) m Q X
      ⟨pool, arena, st, ar, A, alloc, alloc, dRes, dRes, R, hwf, harWf, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre FlintPolyCtxPtrs; unfold CaPolyCtxPtrs at hm1
      simp only [↓reduceIte]; fperm hm1
    · intro rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr _ _
      constructor
      · intro h1 hm'
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm'
        simp only [↓reduceIte] at hm'
        have h1' := qp_withDom_atCap_to_at (fperm% hm' :
          (WithDom (FmpqPolyAtCap st' res (qPolyNeg A) alloc') dRes' ⋆ _) m')
        exact (hQ rc st' ar' m' hrc ⟨hwf', hExt, har', hExtAr⟩).1 h1
          (fperm% [CaPolyCtxPtrs, FlintPolyCtxPtrs] h1')
      · intro h0 hm'
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm'
        simp only [↓reduceIte] at hm'
        have h0' := qp_withDom_slotCap_to_slot
          (fperm% hm' : (WithDom (FmpqPolySlotCap res alloc') dRes' ⋆ _) m')
        exact (hQ rc st' ar' m' hrc ⟨hwf', hExt, har', hExtAr⟩).2 h0
          (fperm% [CaPolyCtxPtrs, FlintPolyCtxPtrs] h0')
  · -- Disjoint `res ≠ a`: `a` read via `FmpqPolyReads` in fixed `mR`!
    simp only [hEq, ↓reduceIte, ne_eq, not_false_eq_true, forall_const] at hm
    have hmSp : ((CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res) ⋆
        (fun mR => FmpqPolyReads st mR a A ∧ R mR)) m := fperm% hm
    obtain ⟨mH, mR, rfl, hdHR, hH, hrA, hRmR⟩ := sep_iff.mp hmSp
    have hmEq : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res ⋆ Eq mR) (mH.union mR) := by
      have h0 : ((CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res) ⋆ Eq mR) (mH.union mR) :=
        sep_iff.mpr ⟨mH, mR, rfl, hdHR, hH, rfl⟩
      fperm h0
    obtain ⟨dRes, hmD⟩ := withDom_intro (fperm% hmEq : (FmpqPolySlot res ⋆ _) (mH.union mR))
    obtain ⟨alloc, hmCap⟩ := qp_slot_withDom_to_cap hmD
    obtain ⟨csA, denA, cA, hdA, hdpA, hnA, hzA, hgA, hPA, hPlA, hltA,
      hddA, hldCA, hldDA, hldLA, hldAi⟩ := qp_reads_unpack hrA
    have hcsANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := fk_ofNat58 hltA
    dsimp only [Func.wp, fmpq_poly_neg, fmpq_poly_neg_body]
    fsteps_straight; refine wp_ld (qp_eq_loadVal hldLA (fperm% hmCap : (_ ⋆ Eq mR) _)) ?_
    fbranch hlen0 hlenNz
    · have hcsNil : csA = [] := List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat hlen0; rwa [hcsANat] at this)
      have hNeg0 : qPolyNeg A = qPolyZero := by rw [hPA, hcsNil]; rfl
      refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, alloc, dRes, CaPolyCtxPtrs ctx pool arena st ar ⋆ Eq mR, hwf,
        fperm% hmCap, ?_⟩
      dsimp only; intro m1 hm1; fsteps_straight
      have h1' := qp_withDom_atCap_to_at
        (fperm% hm1 : (WithDom (FmpqPolyAtCap st res qPolyZero alloc) dRes ⋆ _) m1)
      rw [← hNeg0] at h1'
      exact (hQ 1#64 st ar m1 (Or.inr rfl)
        ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).1 rfl
        (qp_eq_to_R hRmR (fperm% h1'))
    -- len > 0
    have hmCtx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap res alloc) dRes ⋆ Eq mR) (mH.union mR) :=
      fperm% [CaPolyCtxPtrs] hmCap
    obtain ⟨cRes0, hdRes0, n0, ws0, hn0le, hws0Len, hltRes0, hdomRes0, hflatRes⟩ :=
      fmpqPolySlotCap_withDom_unpack
        (fperm% hmCtx : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ _) (mH.union mR))
    have hbuf : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dRes ⋆
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar ⋆ Eq mR)) (mH.union mR) :=
      fmpqPolyBufAt_withDom_pack (p := res) (cPtr := cRes0) (hd := hdRes0) (n := n0)
        (ws := ws0) (D := dRes) (hws0Len.symm ▸ hn0le) (hws0Len.symm ▸ hltRes0)
        (by simpa [hws0Len] using hdomRes0) (by rw [hws0Len]; fperm hflatRes)
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmCtx)) ?_; fsteps_straight
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, n0, hdRes0, ws0, dRes, _, harWf, fperm% hbuf, ?_⟩
    dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 _ _
    constructor
    · intro h1 hgeOld hgeLen _ hm1
      subst h1; fguard
      rw [hcsANat] at hgeLen
      obtain ⟨cRes1, _, hltRes1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws1) dNew ⋆ _) m1)
      fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat1)) ?_
      let csNeg := csA.map (- ·)
      have hcanNeg := fmpq_poly_neg_canon hdpA hnA hzA hgA
      have hn0LeWs1 : n0 ≤ ws1.length := Nat.le_trans (hws0Len.symm ▸ hn0le) hgeOld
      have hflat1B : (BiPool.At pool st ⋆ cell64 res cRes1 ⋆ array64 cRes1 ws1 ⋆
          BaseAddStatic ctx pool arena res hdRes0 ar1 n0 ws1.length ⋆ Eq mR) m1 := by
        unfold BaseAddStatic; fperm hflat1
      fwhile_vars (μ := fun i => csA.length - i.toNat)
        (inv := fun i mi =>
          ∃ (sti : PoolState) (wsI : List (BitVec 64)),
            sti.Wf ∧ st.Extends sti ∧ i.toNat ≤ csA.length ∧ wsI.length = ws1.length ∧
            BigIntListDenotes sti (wsI.take i.toNat) (csNeg.take i.toNat) ∧
            (BiPool.At pool sti ⋆ cell64 res cRes1 ⋆ array64 cRes1 wsI ⋆
             BaseAddStatic ctx pool arena res hdRes0 ar1 n0 ws1.length ⋆ Eq mR) mi)
      · rintro ⟨sti, wsI, hwfI, hExtI, hile, hwsILen, hdenI, hmi⟩
        fbranch hilt hige
        · rw [hcsANat] at hilt
          obtain ⟨hAi, hldAiM, hAiDen0⟩ := hldAi i hilt
          have hAiDen := BigInt.Denotes.mono hExtI hAiDen0
          fsteps_straight; refine wp_ld (qp_eq_loadVal hldCA (fperm% hmi : (_ ⋆ Eq mR) mi)) ?_
          fsteps_straight; refine wp_ld (qp_eq_loadVal hldAiM (fperm% hmi : (_ ⋆ Eq mR) mi)) ?_
          fsteps_straight
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨sti, csA[i.toNat]'hilt, _, hwfI, hAiDen, fperm% hmi, ?_⟩
          dsimp only; intro ciH st2 m2 hwf2 hExtI2 hciRes hm2
          have hExt02 := PoolState.Extends.trans hExtI hExtI2
          fbranch _hciOom hciOk
          · fsteps_straight; unfold BaseAddStatic at hm2
            have hslot : (WithDom (FmpqPolySlotCap res ws1.length) dNew ⋆ _) m2 :=
              fmpqPolySlotCap_withDom_pack (p := res) (cPtr := cRes1) (hd := hdRes0) (n := n0)
                (alloc := ws1.length) (ws := wsI) (D := dNew) hn0LeWs1 hwsILen hltRes1 hdNew
                (fperm% hm2)
            have hsl := qp_withDom_slotCap_to_slot hslot
            exact (hQ 0#64 st2 ar1 m2 (Or.inl rfl) ⟨hwf2, hExt02, har1, hExt1⟩).2 rfl
              (qp_eq_to_R hRmR (fperm% [CaPolyCtxPtrs] hsl))
          · have hciDen : BigInt.Denotes st2 ciH (-(csA[i.toNat]'hilt)) :=
              hciRes.resolve_left hciOk
            have hiW : i.toNat < wsI.length := hwsILen.symm ▸ Nat.lt_of_lt_of_le hilt hgeLen
            obtain ⟨hstI, hm3⟩ := qp_array64_store_idx (i := i) (v := ciH) hiW
              (fperm% hm2 : (array64 cRes1 wsI ⋆ _) m2)
            have hi1 := ca_bv_succ_toNat (x := i) (qpb_add1_lt64 hilt hltA)
            fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm2)) ?_
            refine wp_st_idx_var hstI ?_; fsteps_straight
            refine hBack (i + 1#64) _ (by rw [hi1]; exact fk_sub_dec hilt)
              ⟨st2, wsI.set i.toNat ciH, hwf2, hExt02, by rw [hi1]; exact Nat.succ_le_of_lt hilt,
                by simp [hwsILen], ?_, fperm% hm3⟩
            rw [hi1]
            exact qp_take_set_denotes hExtI2 hiW (by rw [List.length_map]; exact hilt) hdenI
              (by simpa [csNeg] using hciDen)
        · rw [hcsANat] at hige
          have hiEq : i.toNat = csA.length := Nat.le_antisymm hile hige
          rw [hiEq, show csNeg.take csA.length = csNeg from
            List.take_of_length_le (by simp [csNeg])] at hdenI
          unfold BaseAddStatic at hmi
          obtain ⟨hstD, hm2⟩ := store_cell64 hdA (fperm% hmi : (cell64 (res + 8#64) hdRes0 ⋆ _) mi)
          obtain ⟨hstL, hm3⟩ := store_cell64 (BitVec.ofNat 64 csA.length) (fperm% hm2 :
              (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) (storeMem mi i64 (res + 8#64) hdA))
          have hsplit : wsI = wsI.take csA.length ++ wsI.drop csA.length :=
            (List.take_append_drop csA.length wsI).symm
          have hpack := fmpqPolyAtCap_withDom_pack (st := sti) (p := res) (cPtr := cRes1)
            (hd := hdA) (cs := csNeg) (den := denA) (P := qPolyNeg A)
            (hs := wsI.take csA.length) (tail := wsI.drop csA.length) (alloc := ws1.length)
            (D := dNew) hdpA hcanNeg.1 hcanNeg.2.1 hcanNeg.2.2.1
            (by rw [hPA]; exact hcanNeg.2.2.2.symm)
            (by rw [List.length_take_of_le (hwsILen.symm ▸ hgeLen)]; simp [csNeg])
            (qpb_take_drop_len hgeLen hwsILen) hltRes1 hdenI (BigInt.Denotes.mono hExtI hddA) hdNew
            (by
              have hm3' : (cell64 res cRes1 ⋆ cell64 (res + 8#64) hdA ⋆
                  cell64 (res + 16#64) (BitVec.ofNat 64 csNeg.length) ⋆
                  cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
                  (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                   cell64 (ctx + 8#64) arena ⋆ Eq mR))
                  (storeMem (storeMem mi i64 (res + 8#64) hdA) i64 (res + 16#64)
                    (BitVec.ofNat 64 csA.length)) := by
                simp only [csNeg, List.length_map]; fperm hm3
              rw [← hsplit]; exact hm3')
          have hAt := qp_withDom_atCap_to_at hpack
          fsteps_straight; refine wp_ld (qp_eq_loadVal hldDA (fperm% hmi : (_ ⋆ Eq mR) mi)) ?_
          refine wp_st_off_var hstD (wp_st_off_var hstL ?_); fsteps_straight
          exact (hQ 1#64 sti ar1 _ (Or.inr rfl) ⟨hwfI, hExtI, har1, hExt1⟩).1 rfl
            (qp_eq_to_R hRmR (fperm% [CaPolyCtxPtrs] hAt))
      · fsteps_straight
        exact hJ 0#64 m1 ⟨st, ws1, hwf, PoolState.Extends.refl st, Nat.zero_le _, rfl,
          by simp [BigIntListDenotes], hflat1B⟩
    · intro h0 harEq hdEq hm1
      subst h0; subst harEq; subst hdEq
      fguard; fsteps_straight
      have hsp := qp_withDom_slotCap_to_slot (withDom_mono_pred
        (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dNew ⋆ _) m1))
      exact (hQ 0#64 st ar1 m1 (Or.inl rfl)
        ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar1⟩).2 rfl
        (qp_eq_to_R hRmR (fperm% [CaPolyCtxPtrs] hsp))

end

/-! ## 4. Binary Arithmetic `CaDeps` WP Proofs (`add`, `sub`, `mul`) -/

public section

theorem qp_bin_to_cap {ctx pool arena r a : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpqPoly} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      (if r = a then FmpqPolyAt st r A else FmpqPolySlot r) ⋆ P) m) :
    ∃ (alloc : Nat) (dR : BitVec 64 → Prop),
      (CaPolyCtxPtrs ctx pool arena st ar ⋆
        (if r = a then WithDom (FmpqPolyAtCap st r A alloc) dR
         else WithDom (FmpqPolySlotCap r alloc) dR) ⋆ P) m := by
  obtain ⟨mH, mP, hmU, hd, hH, hP⟩ := sep_iff.mp hm
  by_cases hEq : r = a
  · simp only [show (r = a) ↔ True from iff_true_intro hEq, ↓reduceIte] at hH ⊢
    obtain ⟨al, dR, hH'⟩ := qp_at_to_withDom_atCap
      (fperm% hH : (FmpqPolyAt st r A ⋆ CaPolyCtxPtrs ctx pool arena st ar) mH)
    exact ⟨al, dR, sep_iff.mpr ⟨mH, mP, hmU, hd, fperm% hH', hP⟩⟩
  · simp only [show (r = a) ↔ False from iff_false_intro hEq, ↓reduceIte] at hH ⊢
    obtain ⟨dR, hH1⟩ := withDom_intro
      (fperm% hH : (FmpqPolySlot r ⋆ CaPolyCtxPtrs ctx pool arena st ar) mH)
    obtain ⟨al, hH2⟩ := qp_slot_withDom_to_cap hH1
    exact ⟨al, dR, sep_iff.mpr ⟨mH, mP, hmU, hd, fperm% hH2, hP⟩⟩

theorem qp_bin_cap_pre_unpack {ctx pool arena r a b : BitVec 64} {st : PoolState}
    {ar : ArenaState} {A B : FmpqPoly} {allocR : Nat} {dR : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      (if r = a then WithDom (FmpqPolyAtCap st r A allocR) dR
       else WithDom (FmpqPolySlotCap r allocR) dR) ⋆
      (fun mR => (r ≠ a → FmpqPolyReads st mR a A) ∧ FmpqPolyReads st mR b B ∧ R mR)) m) :
    ∃ (mR : Mem 64) (cR0 hd0 : BitVec 64) (n0 : Nat) (ws0 : List (BitVec 64))
      (csA : FmpzPoly) (da : Nat) (cA hdA : BitVec 64) (hsA : List (BitVec 64))
      (csB : FmpzPoly) (db : Nat) (cB hdB : BitVec 64),
      R mR ∧ FmpqPolyReads st mR b B ∧ (r ≠ a → FmpqPolyReads st mR a A) ∧
      n0 ≤ allocR ∧ ws0.length = allocR ∧ allocR < 2 ^ 58 ∧
      (∀ k, dR k ↔ inRange r 32 k ∨ inRange cR0 (8 * allocR) k) ∧
      0 < da ∧ zPolyIsNormal csA ∧ A = qPolyOfZPoly csA da ∧
      A.length = csA.length ∧ hsA.length = csA.length ∧ csA.length < 2 ^ 58 ∧
      BigIntListDenotes st hsA csA ∧ BigInt.Denotes st hdA (da : Int) ∧
      (r = a → n0 = csA.length ∧ cR0 = cA ∧ hd0 = hdA ∧ ws0.take n0 = hsA) ∧
      (r ≠ a → loadVal mR i64 a = some cA ∧ loadVal mR i64 (a + 8#64) = some hdA ∧
        loadVal mR i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) ∧
        ∀ (i : BitVec 64), i.toNat < csA.length →
          loadVal mR i64 (cA + i * 8#64) = some (hsA.getD i.toNat 0#64)) ∧
      0 < db ∧ zPolyIsNormal csB ∧ B = qPolyOfZPoly csB db ∧
      B.length = csB.length ∧ csB.length < 2 ^ 58 ∧ BigInt.Denotes st hdB (db : Int) ∧
      loadVal mR i64 b = some cB ∧ loadVal mR i64 (b + 8#64) = some hdB ∧
      loadVal mR i64 (b + 16#64) = some (BitVec.ofNat 64 csB.length) ∧
      (∀ (i : BitVec 64) (hi : i.toNat < csB.length),
        ∃ h : BitVec 64, loadVal mR i64 (cB + i * 8#64) = some h ∧
          BigInt.Denotes st h (csB[i.toNat]'hi)) ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆
        (if r = a then WithDom (FmpqPolyAtCap st r A allocR) dR
         else WithDom (FmpqPolySlotCap r allocR) dR) ⋆ Eq mR) m ∧
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
        WithDom (FmpqPolySlotCap r allocR) dR ⋆ Eq mR) m ∧
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
        cell64 r cR0 ⋆ cell64 (r + 8#64) hd0 ⋆ cell64 (r + 16#64) (BitVec.ofNat 64 n0) ⋆
        cell64 (r + 24#64) (BitVec.ofNat 64 allocR) ⋆ array64 cR0 ws0 ⋆ Eq mR) m := by
  obtain ⟨mH, mR, rfl, hdHR, hH, hrA, hrB, hRmR⟩ := sep_iff.mp hm
  have hmOrig : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      (if r = a then WithDom (FmpqPolyAtCap st r A allocR) dR
       else WithDom (FmpqPolySlotCap r allocR) dR) ⋆ Eq mR) (mH.union mR) :=
    sep_iff.mpr ⟨mH, mR, rfl, hdHR, hH, rfl⟩
  obtain ⟨csB, db, cB, hdB, hdb, hnB, _, _, hPB, hPlB, hltB, hddB, hldCB, hldDB, hldLB, hldBi⟩ :=
    qp_reads_unpack hrB
  by_cases hEq : r = a
  · have hmAt : (WithDom (FmpqPolyAtCap st r A allocR) dR ⋆
        (CaPolyCtxPtrs ctx pool arena st ar ⋆ Eq mR)) (mH.union mR) := by
      have h1 := hmOrig; simp only [hEq, ↓reduceIte] at h1; fperm! h1
    have hmSl : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap r allocR) dR ⋆ Eq mR) (mH.union mR) := by
      have h1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h) hmAt
      unfold CaPolyCtxPtrs at h1; fperm h1
    obtain ⟨csA, da, cA, hdA, hsA, tailA, hda, hnA, _, _, hPA, hPlA, hlenA, halA, hltA,
      hdenA, hddA, hdRes, hflat⟩ := fmpqPolyAtCap_withDom_unpack hmAt
    have hcsALe : csA.length ≤ allocR := halA ▸ hlenA ▸ Nat.le_add_right hsA.length tailA.length
    refine ⟨mR, cA, hdA, csA.length, hsA ++ tailA, csA, da, cA, hdA, hsA, csB, db, cB, hdB,
      hRmR, hrB, hrA, hcsALe, by rw [List.length_append, halA], hltA, hdRes, hda, hnA, hPA, hPlA,
      hlenA, Nat.lt_of_le_of_lt hcsALe hltA,
      hdenA, hddA, fun _ => ⟨rfl, rfl, rfl, by rw [← hlenA, List.take_left]⟩,
      fun hne => absurd hEq hne, hdb, hnB, hPB, hPlB, hltB, hddB, hldCB, hldDB, hldLB, hldBi,
      hmOrig, hmSl, ?_⟩
    unfold CaPolyCtxPtrs at hflat; fperm hflat
  · have hmSl0 : (WithDom (FmpqPolySlotCap r allocR) dR ⋆
        (CaPolyCtxPtrs ctx pool arena st ar ⋆ Eq mR)) (mH.union mR) := by
      have h1 := hmOrig; simp only [hEq, ↓reduceIte] at h1; fperm! h1
    have hmSl : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap r allocR) dR ⋆ Eq mR) (mH.union mR) := by
      unfold CaPolyCtxPtrs at hmSl0; fperm hmSl0
    obtain ⟨cR0, hd0, n0, ws0, hn0le, hws0L, hltRes, hdRes, hflat⟩ :=
      fmpqPolySlotCap_withDom_unpack hmSl0
    obtain ⟨csA, da, cA, hdA, hsA, hda, hnA, _, _, hPA, hPlA, hlenA, hltA, hdenA, hddA,
      hldCA, hldDA, hldLA, hldAi⟩ := qp_reads_unpack_hs (hrA hEq)
    refine ⟨mR, cR0, hd0, n0, ws0, csA, da, cA, hdA, hsA, csB, db, cB, hdB,
      hRmR, hrB, hrA, hn0le, hws0L, hltRes, hdRes, hda, hnA, hPA, hPlA, hlenA, hltA, hdenA, hddA,
      fun h => absurd h hEq, fun _ => ⟨hldCA, hldDA, hldLA, hldAi⟩,
      hdb, hnB, hPB, hPlB, hltB, hddB, hldCB, hldDB, hldLB, hldBi, hmOrig, hmSl, ?_⟩
    unfold CaPolyCtxPtrs at hflat; fperm hflat

theorem qp_bin_pre_a_loads {res a cR0 hd0 cA hdA : BitVec 64} {n0 : Nat} {csA csB : FmpzPoly}
    {hsA ws0 : List (BitVec 64)} {P : Mem 64 → Prop} {mR m : Mem 64}
    (hltA : csA.length < 2 ^ 58) (hltB : csB.length < 2 ^ 58)
    (hEqA : res = a → n0 = csA.length ∧ cR0 = cA ∧ hd0 = hdA ∧ ws0.take n0 = hsA)
    (hNeA : res ≠ a → loadVal mR i64 a = some cA ∧ loadVal mR i64 (a + 8#64) = some hdA ∧
      loadVal mR i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) ∧
      ∀ (i : BitVec 64), i.toNat < csA.length →
        loadVal mR i64 (cA + i * 8#64) = some (hsA.getD i.toNat 0#64))
    (hm : (cell64 res cR0 ⋆ cell64 (res + 8#64) hd0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ P ⋆ Eq mR) m) :
    (BitVec.ofNat 64 csA.length).toNat = csA.length ∧
    (BitVec.ofNat 64 csB.length).toNat = csB.length ∧
    loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) ∧
    loadVal m i64 (a + 8#64) = some hdA := by
  refine ⟨fk_ofNat58 hltA, fk_ofNat58 hltB, ?_, ?_⟩
  · by_cases hEq : res = a
    · subst hEq; rw [← (hEqA rfl).1]; exact loadVal_cell64 (fperm% hm)
    · exact qp_eq_loadVal (hNeA hEq).2.2.1 (fperm% hm : (_ ⋆ Eq mR) m)
  · by_cases hEq : res = a
    · subst hEq; rw [← (hEqA rfl).2.2.1]; exact loadVal_cell64 (fperm% hm)
    · exact qp_eq_loadVal (hNeA hEq).2.1 (fperm% hm : (_ ⋆ Eq mR) m)

theorem qp_bin_load_a_coeff {res a cRes cA : BitVec 64} {st sti : PoolState}
    {csA : FmpzPoly} {hsA wsI : List (BitVec 64)} {i : BitVec 64} {P : Mem 64 → Prop}
    {mR m : Mem 64}
    (hExt : st.Extends sti) (hilt : i.toNat < csA.length) (hlenA : hsA.length = csA.length)
    (hiWs : res = a → i.toNat < wsI.length)
    (hdenA : BigIntListDenotes st hsA csA)
    (hEqA : res = a → wsI.getD i.toNat 0#64 = hsA.getD i.toNat 0#64)
    (hNeA : res ≠ a → loadVal mR i64 a = some cA ∧
      ∀ (j : BitVec 64), j.toNat < csA.length →
        loadVal mR i64 (cA + j * 8#64) = some (hsA.getD j.toNat 0#64))
    (hm : (cell64 res cRes ⋆ array64 cRes wsI ⋆ P ⋆ Eq mR) m) :
    ∃ cP hAi : BitVec 64,
      loadVal m i64 a = some cP ∧ loadVal m i64 (cP + i * 8#64) = some hAi ∧
      BigInt.Denotes sti hAi (csA.getD i.toNat 0) := by
  have hiH : i.toNat < hsA.length := hlenA.symm ▸ hilt
  have hAiDen : BigInt.Denotes sti (hsA.getD i.toNat 0#64) (csA.getD i.toNat 0) := by
    rw [list_getD_lt hiH, list_getD_lt hilt]
    exact BigInt.Denotes.mono hExt (BigIntListDenotes.getElem hdenA i.toNat hiH hilt)
  by_cases hEq : res = a
  · subst hEq
    have hiW := hiWs rfl
    have hldArr := qp_array64_load_idx hiW (fperm% hm : (array64 cRes wsI ⋆ _) m)
    rw [← list_getD_lt hiW, hEqA rfl] at hldArr
    exact ⟨cRes, hsA.getD i.toNat 0#64, loadVal_cell64 (fperm% hm), hldArr, hAiDen⟩
  · obtain ⟨hldCA, hldAi⟩ := hNeA hEq
    exact ⟨cA, hsA.getD i.toNat 0#64,
      qp_eq_loadVal hldCA (fperm% hm : (_ ⋆ Eq mR) m),
      qp_eq_loadVal (hldAi i hilt) (fperm% hm : (_ ⋆ Eq mR) m), hAiDen⟩

theorem qp_bin_load_a_coeff_init {res a cR0 cA hd0 hdA : BitVec 64} {st sti : PoolState}
    {n0 alloc : Nat} {csA : FmpzPoly} {hsA ws0 : List (BitVec 64)} {i : BitVec 64}
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hExt : st.Extends sti) (hilt : i.toNat < csA.length) (hlenA : hsA.length = csA.length)
    (hn0le : n0 ≤ alloc) (hws0L : ws0.length = alloc) (hdenA : BigIntListDenotes st hsA csA)
    (hEqA : res = a → n0 = csA.length ∧ cR0 = cA ∧ hd0 = hdA ∧ ws0.take n0 = hsA)
    (hNeA : res ≠ a → loadVal mR i64 a = some cA ∧ loadVal mR i64 (a + 8#64) = some hdA ∧
      loadVal mR i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) ∧
      ∀ (j : BitVec 64), j.toNat < csA.length →
        loadVal mR i64 (cA + j * 8#64) = some (hsA.getD j.toNat 0#64))
    (hm : (cell64 res cR0 ⋆ array64 cR0 ws0 ⋆ P ⋆ Eq mR) m) :
    ∃ cP hAi : BitVec 64,
      loadVal m i64 a = some cP ∧ loadVal m i64 (cP + i * 8#64) = some hAi ∧
      BigInt.Denotes sti hAi (csA.getD i.toNat 0) :=
  qp_bin_load_a_coeff hExt hilt hlenA
    (fun h => hws0L.symm ▸ Nat.lt_of_lt_of_le ((hEqA h).1 ▸ hilt) hn0le) hdenA
    (fun h => by
      obtain ⟨hn0Eq, _, _, htk0⟩ := hEqA h
      have hiW : i.toNat < ws0.length := hws0L.symm ▸ Nat.lt_of_lt_of_le (hn0Eq ▸ hilt) hn0le
      have hiH : i.toNat < hsA.length := hlenA.symm ▸ hilt
      rw [list_getD_lt hiW, list_getD_lt hiH]
      have h1 : (ws0.take csA.length)[i.toNat]'(by rw [← hn0Eq, htk0, hlenA]; exact hilt) =
          hsA[i.toNat]'hiH := by simp [← hn0Eq, htk0]
      simpa [List.getElem_take] using h1)
    (fun h => ⟨(hNeA h).1, (hNeA h).2.2.2⟩) hm

theorem qp_bin_finish_raw {ctx pool arena res cRes1 hd0 ndH maxl : BitVec 64}
    {sti : PoolState} {ar1 : ArenaState} {csR : FmpzPoly} {n0 maxlN denN alloc : Nat}
    {wsI : List (BitVec 64)} {mR mi : Mem 64}
    (hdenPos : 0 < denN) (hcsRLen : csR.length = maxlN) (hmaxlEq : maxl.toNat = maxlN)
    (hge : maxlN ≤ alloc) (hwsILen : wsI.length = alloc) (hlt : alloc < 2 ^ 58)
    (hdenI : BigIntListDenotes sti (wsI.take maxlN) csR)
    (hndDen : BigInt.Denotes sti ndH (denN : Int))
    (hmi : (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hd0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cRes1 wsI ⋆ Eq mR) mi) :
    storeOk mi i64 (res + 8#64) ∧
    storeOk (storeMem mi i64 (res + 8#64) ndH) i64 (res + 16#64) ∧
    (BiPool.At pool sti ⋆ FmpqPolyRawAt sti res csR (denN : Int) ⋆
      (FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mR))
      (storeMem (storeMem mi i64 (res + 8#64) ndH) i64 (res + 16#64) maxl) := by
  obtain ⟨hstD, hm1⟩ := store_cell64 ndH (fperm% hmi : (cell64 (res + 8#64) hd0 ⋆ _) mi)
  obtain ⟨hstL, hm2⟩ := store_cell64 maxl (fperm% hm1 :
    (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) (storeMem mi i64 (res + 8#64) ndH))
  have hmaxlBv : maxl = BitVec.ofNat 64 csR.length := BitVec.eq_of_toNat_eq
    (by rw [hcsRLen, hmaxlEq, fk_ofNat_le58 hge hlt])
  have hsplit : wsI = wsI.take maxlN ++ wsI.drop maxlN := (List.take_append_drop maxlN wsI).symm
  have halEq : (wsI.take maxlN).length + (wsI.drop maxlN).length = alloc :=
    qpb_take_drop_len hge hwsILen
  have h0 : ((cell64 res cRes1 ⋆ cell64 (res + 8#64) ndH ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 csR.length) ⋆
      cell64 (res + 24#64) (BitVec.ofNat 64 ((wsI.take maxlN).length + (wsI.drop maxlN).length)) ⋆
      array64 cRes1 (wsI.take maxlN ++ wsI.drop maxlN)) ⋆
      (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ Eq mR))
      (storeMem (storeMem mi i64 (res + 8#64) ndH) i64 (res + 16#64) maxl) := by
    rw [← hsplit, halEq, ← hmaxlBv]; fperm hm2
  rcases sep_iff.mp h0 with ⟨mA, mB, hu, hd, hA, hB⟩
  have hRaw : FmpqPolyRawAt sti res csR (denN : Int) mA :=
    ⟨cRes1, ndH, wsI.take maxlN, wsI.drop maxlN, Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hdenPos),
      by rw [List.length_take_of_le (hwsILen.symm ▸ hge), hcsRLen], halEq.symm ▸ hlt,
      hdenI, hndDen, hA⟩
  have h1 : (FmpqPolyRawAt sti res csR (denN : Int) ⋆
      (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ Eq mR))
      (storeMem (storeMem mi i64 (res + 8#64) ndH) i64 (res + 16#64) maxl) :=
    sep_iff.mpr ⟨mA, mB, hu, hd, hRaw, hB⟩
  exact ⟨hstD, hstL, fperm% h1⟩

theorem qp_bin_fail_pack {ctx pool arena res cRes1 hd0 : BitVec 64} {stF : PoolState}
    {ar1 : ArenaState} {n0 alloc : Nat} {wsF : List (BitVec 64)} {R : Mem 64 → Prop}
    {mR mF : Mem 64}
    (hRmR : R mR) (hn : n0 ≤ alloc) (hws : wsF.length = alloc) (hlt : alloc < 2 ^ 58)
    (hmF : (BiPool.At pool stF ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hd0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cRes1 wsF ⋆ Eq mR) mF) :
    (CaPolyCtxPtrs ctx pool arena stF ar1 ⋆ FmpqPolySlot res ⋆ R) mF := by
  have h0 : ((cell64 res cRes1 ⋆ cell64 (res + 8#64) hd0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cRes1 wsF) ⋆
      (CaPolyCtxPtrs ctx pool arena stF ar1 ⋆ Eq mR)) mF := by
    unfold CaPolyCtxPtrs; fperm hmF
  rcases sep_iff.mp h0 with ⟨mA, mB, hu, hd, hA, hB⟩
  have hSl : FmpqPolySlot res mA := ⟨alloc, cRes1, hd0, n0, wsF, hws.symm ▸ hn, hws, hlt, hA⟩
  have h1 : (FmpqPolySlot res ⋆ (CaPolyCtxPtrs ctx pool arena stF ar1 ⋆ Eq mR)) mF :=
    sep_iff.mpr ⟨mA, mB, hu, hd, hSl, hB⟩
  exact qp_eq_to_R hRmR (fperm% h1)

theorem qp_mul_release_tmp_ca {arena tmp : BitVec 64} {ar : ArenaState} {outLen : Nat}
    {tmpWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfTmp : (ar.clearRetired.bump (8 * outLen)).Wf)
    (htmpEq : tmp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hfit : 8 * outLen ≤ 2 ^ 64) (htmpL : tmpWs.length = outLen)
    (hm : (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆
      array64 tmp tmpWs ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 : (array64 tmp tmpWs ⋆
      (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆ R)) m :=
    fperm% hm
  have h2 : (region tmp (8 * outLen) ⋆
      (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆ R)) m :=
    sep_mono (P' := region tmp (8 * outLen))
      (fun _ ha => by rw [← htmpL]; exact array64_to_region (htmpL.symm ▸ hfit) ha) h1
  rw [region_eq_memDom hfit] at h2
  exact arena_release_frame (ar0 := ar) (arF := ar.clearRetired.bump (8 * outLen))
    (dDead := inRange tmp (8 * outLen)) hwfTmp rfl rfl (Nat.le_add_right _ _)
    (fun k => by rw [htmpEq]; simp [ArenaState.clearRetired, ArenaState.bump]) (fperm% h2)

theorem qp_mul_zero_take_step {st : PoolState} {ws : List (BitVec 64)} {k : Nat}
    (hk : k < ws.length) (hden : BigIntListDenotes st (ws.take k) (List.replicate k 0)) :
    BigIntListDenotes st ((ws.set k 1#64).take (k + 1)) (List.replicate (k + 1) 0) := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hk), List.getElem_set_self,
    List.replicate_succ', List.take_set_of_le (Nat.le_refl k)]
  exact BigIntListDenotes.append hden ⟨BigInt.Denotes.zero st, trivial⟩

theorem qp_mul_set_denotes {st st' : PoolState} {hs : List (BitVec 64)} {zs : FmpzPoly}
    {idx : Nat} {h : BitVec 64} {v : Int}
    (hExt : st.Extends st') (hden : BigIntListDenotes st hs zs) (hv : BigInt.Denotes st' h v)
    (hidx : idx < hs.length) :
    BigIntListDenotes st' (hs.set idx h) (zs.set idx v) := by
  induction hs generalizing zs idx with
  | nil => simp at hidx
  | cons x xs ih =>
    cases zs with
    | nil => cases hden
    | cons z zs' =>
      cases idx with
      | zero => exact ⟨hv, BigIntListDenotes.mono hExt hden.2⟩
      | succ k =>
        exact ⟨BigInt.Denotes.mono hExt hden.1, ih hden.2 (by simpa using hidx)⟩

theorem qp_mul_take_set_ca {ws tmpI : List (BitVec 64)} {k : Nat}
    (hk1 : k < ws.length) (hk2 : k < tmpI.length) (htk : ws.take k = tmpI.take k) :
    (ws.set k (tmpI[k]'hk2)).take (k + 1) = tmpI.take (k + 1) := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hk1), List.getElem_set_self,
    List.take_succ_eq_append_getElem hk2, List.take_set_of_le (Nat.le_refl k), htk]

end

private theorem qp_mul_sum_finalize_ca {csA csB zI : FmpzPoly} {da db outLen : Nat}
    (hda : 0 < da) (hdb : 0 < db) (hcsANe : csA ≠ []) (hcsBNe : csB ≠ [])
    (hout : outLen = csA.length + csB.length - 1) (hzILen : zI.length = outLen)
    (hsumI : ∀ t, t < outLen → zI.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) csA.length) :
    0 < da * db ∧
    qPolyNormalise (zI.map fun c : Int => (c : Rat) / (((da * db : Nat) : Int) : Rat)) =
      qPolyMul (qPolyOfZPoly csA da) (qPolyOfZPoly csB db) := by
  refine fmpq_poly_mul_raw hda hdb hcsANe hcsBNe (hzILen.trans hout) fun t ht => ?_
  have ht' : t < outLen := hzILen ▸ ht
  rw [hsumI t ht']
  by_cases hle : csA.length ≤ t + 1
  · rw [← intSum_of_zero_above hle (fun ii hii _ => by
      simp only [show csA.getD ii 0 = 0 from list_getD_eq_zero_of_le hii, Int.zero_mul, ite_self])]
    exact intSum_congr fun ii hii => by simp [Nat.le_of_lt_succ hii]
  · rw [intSum_of_zero_above (Nat.le_of_not_le hle) (fun ii hii _ => by
      simp only [Nat.not_le_of_gt (Nat.lt_of_succ_le hii), ↓reduceIte])]
    exact intSum_congr fun ii hii => by simp [Nat.le_of_lt_succ hii]

private theorem qp_mul_inner_step_ca (csA csB zI zJ : FmpzPoly) (i j outLen t : Nat)
    (ht : t < outLen) (hzJL : zJ.length = outLen)
    (hsumJ : ∀ t, t < outLen → zJ.getD t 0 = zI.getD t 0 +
      if i ≤ t ∧ t < i + j then csA.getD i 0 * csB.getD (t - i) 0 else 0) :
    (zJ.set (i + j) (zJ.getD (i + j) 0 + csA.getD i 0 * csB.getD j 0)).getD t 0 =
      zI.getD t 0 +
        if i ≤ t ∧ t < i + (j + 1) then csA.getD i 0 * csB.getD (t - i) 0 else 0 := by
  have htZ : t < zJ.length := hzJL.symm ▸ ht
  rw [list_getD_lt (by rw [List.length_set]; exact htZ)]
  by_cases hteq : t = i + j
  · subst hteq; rw [List.getElem_set_self, hsumJ _ ht]
    have hlt1 : ¬ (i + j < i + j) := Nat.lt_irrefl _
    have hlt2 : i + j < i + (j + 1) := Nat.add_lt_add_left (Nat.lt_succ_self j) i
    simp only [Nat.le_add_right, hlt1, hlt2, Nat.add_sub_cancel_left, and_false, and_true,
      ↓reduceIte, Int.add_zero]
  · rw [List.getElem_set_ne (Ne.symm hteq), ← list_getD_lt htZ, hsumJ t ht]
    simp only [qpb_add_lt_succ_eq hteq]

private theorem qp_mul_inner_zero_ca (csA csB zI zJ : FmpzPoly) (i j outLen t : Nat)
    (ht : t < outLen) (hbj0 : csB.getD j 0 = 0)
    (hsumJ : ∀ t, t < outLen → zJ.getD t 0 = zI.getD t 0 +
      if i ≤ t ∧ t < i + j then csA.getD i 0 * csB.getD (t - i) 0 else 0) :
    zJ.getD t 0 = zI.getD t 0 +
      if i ≤ t ∧ t < i + (j + 1) then csA.getD i 0 * csB.getD (t - i) 0 else 0 := by
  rw [hsumJ t ht]
  by_cases hteq : t = i + j
  · subst hteq
    have hlt1 : ¬ (i + j < i + j) := Nat.lt_irrefl _
    have hlt2 : i + j < i + (j + 1) := Nat.add_lt_add_left (Nat.lt_succ_self j) i
    simp only [Nat.le_add_right, hlt1, hlt2, Nat.add_sub_cancel_left, hbj0, Int.mul_zero,
      and_false, and_true, ↓reduceIte]
  · simp only [qpb_add_lt_succ_eq hteq]

private theorem qp_mul_inner_done_ca (csA csB zI zJ : FmpzPoly) (i outLen t : Nat)
    (ht : t < outLen)
    (hsumI : ∀ t, t < outLen → zI.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) i)
    (hsumJ : ∀ t, t < outLen → zJ.getD t 0 = zI.getD t 0 +
      if i ≤ t ∧ t < i + csB.length then csA.getD i 0 * csB.getD (t - i) 0 else 0) :
    zJ.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) (i + 1) := by
  rw [hsumJ t ht, hsumI t ht, intSum]
  by_cases hit : i ≤ t
  · by_cases hlt : t < i + csB.length
    · simp only [hit, hlt, and_self, ↓reduceIte]
    · have h0 : csB.getD (t - i) 0 = 0 := list_getD_eq_zero_of_le
        (Nat.le_sub_of_add_le' (Nat.le_of_not_lt hlt))
      simp only [hit, hlt, and_false, ↓reduceIte, h0, Int.mul_zero]
  · simp only [hit, false_and, ↓reduceIte]

private theorem qp_mul_outer_zero_ca (csA csB zI : FmpzPoly) (i outLen t : Nat)
    (ht : t < outLen) (hai0 : csA.getD i 0 = 0)
    (hsumI : ∀ t, t < outLen → zI.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) i) :
    zI.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) (i + 1) := by
  rw [hsumI t ht, intSum, hai0]; simp only [Int.zero_mul, ite_self, Int.add_zero]

private theorem qp_mul_copy_raw_ca {ctx pool arena res cRes0 hd0 ndH tmp : BitVec 64}
    {sti : PoolState} {ar : ArenaState} {zI : FmpzPoly} {da db n0 outLen alloc : Nat}
    {tmpI wsK : List (BitVec 64)} {mR mk : Mem 64}
    (hwfTmp : (ar.clearRetired.bump (8 * outLen)).Wf)
    (htmpEq : tmp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hpos : 0 < da * db) (htmpILen : tmpI.length = outLen) (hzILen : zI.length = outLen)
    (hwsKLen : wsK.length = alloc) (houtLe : outLen ≤ alloc) (hltRes : alloc < 2 ^ 58)
    (htkK : wsK.take outLen = tmpI)
    (hdenI : BigIntListDenotes sti tmpI zI)
    (hndDen : BigInt.Denotes sti ndH (((da * db : Nat) : Int)))
    (hmk : (BiPool.At pool sti ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
      MemDom ar.retired ⋆ array64 tmp tmpI ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cRes0 wsK ⋆ Eq mR) mk) :
    let m1 := storeMem mk i64 (res + 16#64) (BitVec.ofNat 64 outLen)
    let m2 := storeMem m1 i64 (res + 8#64) ndH
    let m3 := storeMem m2 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)
    storeOk mk i64 (res + 16#64) ∧ storeOk m1 i64 (res + 8#64) ∧ storeOk m2 i64 (arena + 8#64) ∧
    (BiPool.At pool sti ⋆ FmpqPolyRawAt sti res zI (((da * db : Nat) : Int)) ⋆
      (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mR)) m3 := by
  dsimp only
  obtain ⟨hstL, hmk1⟩ := store_cell64 (BitVec.ofNat 64 outLen)
    (fperm% hmk : (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) mk)
  obtain ⟨hstD, hmk2⟩ := store_cell64 ndH (fperm% hmk1 :
      (cell64 (res + 8#64) hd0 ⋆ _) (storeMem mk i64 (res + 16#64) (BitVec.ofNat 64 outLen)))
  obtain ⟨hstTop, hmk3⟩ := qp_mul_release_tmp_ca hwfTmp htmpEq
    (fk_mul8_le64 (Nat.lt_of_le_of_lt houtLe hltRes)) htmpILen
    (fperm% hmk2 : (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
      MemDom ar.retired ⋆ array64 tmp tmpI ⋆ _)
      (storeMem (storeMem mk i64 (res + 16#64) (BitVec.ofNat 64 outLen)) i64 (res + 8#64) ndH))
  have hsplit : wsK = wsK.take outLen ++ wsK.drop outLen := (List.take_append_drop outLen wsK).symm
  have halEq : (wsK.take outLen).length + (wsK.drop outLen).length = alloc :=
    qpb_take_drop_len houtLe hwsKLen
  have h0 : ((cell64 res cRes0 ⋆ cell64 (res + 8#64) ndH ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 zI.length) ⋆
      cell64 (res + 24#64) (BitVec.ofNat 64 ((wsK.take outLen).length + (wsK.drop outLen).length)) ⋆
      array64 cRes0 (wsK.take outLen ++ wsK.drop outLen)) ⋆
      (BiPool.At pool sti ⋆ FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ Eq mR))
      (storeMem (storeMem (storeMem mk i64 (res + 16#64) (BitVec.ofNat 64 outLen))
        i64 (res + 8#64) ndH) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
    rw [← hsplit, hzILen, halEq]
    fperm hmk3
  rcases sep_iff.mp h0 with ⟨mA, mB, hu, hd, hA', hB'⟩
  have hR' : FmpqPolyRawAt sti res zI (((da * db : Nat) : Int)) mA :=
    ⟨cRes0, ndH, wsK.take outLen, wsK.drop outLen, Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hpos),
      by rw [htkK, htmpILen, hzILen], halEq.symm ▸ hltRes,
      by rw [htkK]; exact hdenI, hndDen, hA'⟩
  have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, hR', hB'⟩
  exact ⟨hstL, hstD, hstTop, fperm% h1⟩

private theorem qp_mul_steal_raw_ca {ctx pool arena res cRes0 hd0 ndH tmp : BitVec 64}
    {sti : PoolState} {ar : ArenaState} {zI : FmpzPoly} {da db n0 outLen alloc : Nat}
    {tmpI ws0 : List (BitVec 64)} {mR mi : Mem 64}
    (harWf : ar.Wf) (htmpLe : 8 * outLen ≤ ar.cap - ar.top)
    (hpos : 0 < da * db) (htmpILen : tmpI.length = outLen) (hzILen : zI.length = outLen)
    (houtLt : outLen < 2 ^ 58) (hws0L : ws0.length = alloc) (hltRes : alloc < 2 ^ 58)
    (hdenI : BigIntListDenotes sti tmpI zI)
    (hndDen : BigInt.Denotes sti ndH (((da * db : Nat) : Int)))
    (hmi : (BiPool.At pool sti ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
      MemDom ar.retired ⋆ array64 tmp tmpI ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cRes0 ws0 ⋆ Eq mR) mi) :
    let m1 := storeMem mi i64 res tmp
    let m2 := storeMem m1 i64 (res + 24#64) (BitVec.ofNat 64 outLen)
    let m3 := storeMem m2 i64 (res + 16#64) (BitVec.ofNat 64 outLen)
    let m4 := storeMem m3 i64 (res + 8#64) ndH
    let ar' := (ar.bump (8 * outLen)).retire (inRange cRes0 (8 * ws0.length))
    storeOk mi i64 res ∧ storeOk m1 i64 (res + 24#64) ∧
    storeOk m2 i64 (res + 16#64) ∧ storeOk m3 i64 (res + 8#64) ∧
    ar'.Wf ∧ ar.Extends ar' ∧
    (BiPool.At pool sti ⋆ FmpqPolyRawAt sti res zI (((da * db : Nat) : Int)) ⋆
      (FlintArenaAt arena ar' ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mR)) m4 := by
  dsimp only
  let m1 := storeMem mi i64 res tmp
  let m2 := storeMem m1 i64 (res + 24#64) (BitVec.ofNat 64 outLen)
  let m3 := storeMem m2 i64 (res + 16#64) (BitVec.ofNat 64 outLen)
  let m4 := storeMem m3 i64 (res + 8#64) ndH
  obtain ⟨hstC, hm1s⟩ := store_cell64 tmp (fperm% hmi : (cell64 res cRes0 ⋆ _) mi)
  change (_ ⋆ _) m1 at hm1s
  obtain ⟨hstA, hm2s⟩ := store_cell64 (BitVec.ofNat 64 outLen)
    (fperm% hm1s : (cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ _) m1)
  change (_ ⋆ _) m2 at hm2s
  obtain ⟨hstL, hm3s⟩ := store_cell64 (BitVec.ofNat 64 outLen)
    (fperm% hm2s : (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) m2)
  change (_ ⋆ _) m3 at hm3s
  obtain ⟨hstD, hm4s⟩ := store_cell64 ndH (fperm% hm3s : (cell64 (res + 8#64) hd0 ⋆ _) m3)
  change (_ ⋆ _) m4 at hm4s
  have hmAr : (FlintArenaAt arena (ar.bump (8 * outLen)) ⋆ array64 cRes0 ws0 ⋆
      (BiPool.At pool sti ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       cell64 res tmp ⋆ cell64 (res + 8#64) ndH ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 outLen) ⋆
       cell64 (res + 24#64) (BitVec.ofNat 64 outLen) ⋆ array64 tmp tmpI ⋆ Eq mR)) m4 := by
    have h1 : (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆
        (BiPool.At pool sti ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         cell64 res tmp ⋆ cell64 (res + 8#64) ndH ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 outLen) ⋆
         cell64 (res + 24#64) (BitVec.ofNat 64 outLen) ⋆
         array64 tmp tmpI ⋆ array64 cRes0 ws0 ⋆ Eq mR)) m4 := fperm% hm4s
    unfold FlintArenaAt at h1 ⊢; dsimp [ArenaState.clearRetired, ArenaState.bump] at h1 ⊢
    rw [memDom_empty] at h1; fperm h1
  have hAbs := arena_absorb_array64 (hws0L.symm ▸ fk_mul8_le64 hltRes) hmAr
  have h0 : ((cell64 res tmp ⋆ cell64 (res + 8#64) ndH ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 zI.length) ⋆
      cell64 (res + 24#64) (BitVec.ofNat 64 (tmpI.length + ([] : List (BitVec 64)).length)) ⋆
      array64 tmp (tmpI ++ [])) ⋆
      (BiPool.At pool sti ⋆ FlintArenaAt arena ((ar.bump (8 * outLen)).retire
        (inRange cRes0 (8 * ws0.length))) ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
        Eq mR)) m4 := by
    simp only [List.append_nil, List.length_nil, Nat.add_zero, hzILen, htmpILen]
    fperm hAbs
  rcases sep_iff.mp h0 with ⟨mA, mB, hu, hd, hA', hB'⟩
  have hR' : FmpqPolyRawAt sti res zI (((da * db : Nat) : Int)) mA :=
    ⟨tmp, ndH, tmpI, [], Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hpos), htmpILen.trans hzILen.symm,
      by simp [htmpILen, houtLt], hdenI, hndDen, hA'⟩
  have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, hR', hB'⟩
  dsimp only [m4, m3, m2, m1] at h1
  exact ⟨hstC, hstA, hstL, hstD,
    ArenaState.Wf.retire (ArenaState.Wf.bump harWf htmpLe (Nat.mul_mod_right 8 outLen)),
    ArenaState.Extends.trans (ArenaState.Extends.bump ar _) (ArenaState.Extends.retire _ _),
    fperm% h1⟩

private theorem qp_bin_set_from_reads_pack {ctx pool arena res p cRes0 hd0 : BitVec 64}
    {st : PoolState} {ar : ArenaState} {P : FmpqPoly} {n0 alloc : Nat} {ws0 : List (BitVec 64)}
    {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR m : Mem 64}
    (hRmR : R mR) (hrP : FmpqPolyReads st mR p P) (hn0le : n0 ≤ alloc) (hws0L : ws0.length = alloc)
    (hltRes : alloc < 2 ^ 58) (hdRes : ∀ k, dRes k ↔ inRange res 32 k ∨ inRange cRes0 (8 * alloc) k)
    (hflat0 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cRes0 ws0 ⋆ Eq mR) m) :
    (FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap res alloc) dRes ⋆
      (fun mX => FmpqPolyReads st mX p P ∧
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R) mX)) m := by
  have hslot0 : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆
      (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆ Eq mR)) m :=
    fmpqPolySlotCap_withDom_pack (p := res) (cPtr := cRes0) (hd := hd0) (n := n0)
      (alloc := alloc) (ws := ws0) (D := dRes) hn0le hws0L hltRes hdRes (fperm% hflat0)
  have h1 : ((FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap res alloc) dRes) ⋆
      ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st) ⋆ Eq mR)) m :=
    fperm% hslot0
  rcases sep_iff.mp h1 with ⟨mA, mB, rfl, hd, hA', hB'⟩
  rcases sep_iff.mp hB' with ⟨mC, mR', rfl, hdC, hC, rfl⟩
  have hResP : (fun mX => FmpqPolyReads st mX p P ∧
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R) mX) (mC.union mR) :=
    ⟨FmpqPolyReads.mono_mem memSub_union_right hrP, by
      have := sep_iff.mpr ⟨mC, mR, rfl, hdC, hC, hRmR⟩; fperm this⟩
  exact sep_iff.mpr ⟨mA, mC.union mR, rfl, hd, hA', hResP⟩

private theorem qp_bin_can_dispatch {ctx pool arena res : BitVec 64} {st stI : PoolState}
    {ar ar1 : ArenaState} {P : FmpqPoly} {R : Mem 64 → Prop} {Q : Post [i64]} {mR : Mem 64}
    (hRmR : R mR) (hExt0I : st.Extends stI) (har1 : ar1.Wf) (hExtAr : ar.Extends ar1)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' res P ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot res ⋆ R) m' →
        Q (0#64, ()) m')) :
    ∀ (rc : BitVec 64) (stF : PoolState) (mF : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stF.Wf → stI.Extends stF →
      (rc = 1#64 → (BiPool.At pool stF ⋆ FmpqPolyAt stF res P ⋆
        (FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mR)) mF →
        Q (1#64, ()) mF) ∧
      (rc = 0#64 → (BiPool.At pool stF ⋆ FmpqPolySlot res ⋆
        (FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mR)) mF →
        Q (0#64, ()) mF) := by
  intro rc stF mF hrc hwfF hExtIF
  have hStep : CaPolyStep st stF ar ar1 :=
    ⟨hwfF, PoolState.Extends.trans hExt0I hExtIF, har1, hExtAr⟩
  refine ⟨fun h1 hmF => (hQ rc stF ar1 mF hrc hStep).1 h1
            (qp_eq_to_R hRmR (fperm% [CaPolyCtxPtrs] hmF)),
          fun h0 hmF => (hQ rc stF ar1 mF hrc hStep).2 h0
            (qp_eq_to_R hRmR (fperm% [CaPolyCtxPtrs] hmF))⟩

private theorem qp_bin_set_early_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec)
    {ctx pool arena res src cRes0 hd0 : BitVec 64} {st : PoolState} {ar : ArenaState}
    {P ResP : FmpqPoly} {n0 alloc : Nat} {ws0 : List (BitVec 64)} {dRes : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mR m : Mem 64}
    (hwf : st.Wf) (harWf : ar.Wf) (hRmR : R mR) (hrP : FmpqPolyReads st mR src P)
    (hEqRes : ResP = P) (hn0le : n0 ≤ alloc) (hws0L : ws0.length = alloc) (hltRes : alloc < 2 ^ 58)
    (hdRes : ∀ k, dRes k ↔ inRange res 32 k ∨ inRange cRes0 (8 * alloc) k)
    (hflat0 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cRes0 ws0 ⋆ Eq mR) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' res ResP ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot res ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (caOff ctx 8 fun par => Expr.load i64 (Arg.var par) fun arP =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
        (Arg.var arP, Arg.var res, Arg.var src, ()) fun pr => Expr.ret (Arg.var pr.fst, ())) m := by
  dsimp only [caOff, caOp2]; fsteps_straight; dsimp only [lift2, Arg.val]
  refine wp_ld (loadVal_cell64 (a := ctx + 8#64) (fperm% hflat0)) ?_; fsteps_straight
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine Or.inr ⟨st, ar, P, alloc, dRes,
    cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R, hwf, harWf,
    qp_bin_set_from_reads_pack hRmR hrP hn0le hws0L hltRes hdRes hflat0, ?_⟩
  dsimp only; intro rc ar1 alloc1 dRes1 m1 hrc har1 hExt1 _ _
  constructor
  · intro h1 hm1
    have h1' := qp_withDom_atCap_to_at
      (fperm% hm1 : (WithDom (FmpqPolyAtCap st res P alloc1) dRes1 ⋆ _) m1)
    rw [← hEqRes] at h1'
    exact (hQ rc st ar1 m1 hrc ⟨hwf, PoolState.Extends.refl st, har1, hExt1⟩).1 h1
      (fperm% [CaPolyCtxPtrs] h1')
  · intro h0 hm1
    have h0' := qp_withDom_slotCap_to_slot
      (fperm% hm1 : (WithDom (FmpqPolySlotCap res alloc1) dRes1 ⋆ _) m1)
    exact (hQ rc st ar1 m1 hrc ⟨hwf, PoolState.Extends.refl st, har1, hExt1⟩).2 h0
      (fperm% [CaPolyCtxPtrs] h0')

private noncomputable abbrev caAddSubCoreExpr (opNm : Sym) (ctx res a b la lb : Val i64) :
    Expr Val Cont [i64] :=
  let r0 := Expr.ret (Arg.imm 0, ())
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pMax =>
    caLdOff a 8 fun da => caLdOff b 8 fun db => caLdOff ctx 8 fun arena =>
    caCallZ [i64, i64, i64] "fmpq_poly_fit_length"
      (Arg.var arena, Arg.var res, Arg.var pMax.fst, ()) r0
      (Expr.load i64 (Arg.var ctx) fun pool =>
       caCall1 [i64, i64, i64] "bi_gcd" (Arg.var pool, Arg.var da, Arg.var db, ()) fun g =>
       caCmp CmpOp.eq (Arg.var g) (Arg.imm 0) fun pg0 => Expr.jnz (Arg.var pg0) r0
         (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun psa =>
            Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun psb =>
              caCmp CmpOp.eq (Arg.var psa.fst) (Arg.imm 0) fun psa0 => Expr.jnz (Arg.var psa0) r0
                (caCmp CmpOp.eq (Arg.var psb.fst) (Arg.imm 0) fun psb0 => Expr.jnz (Arg.var psb0) r0
                  (caCall1 [i64, i64, i64] "bi_mul" (Arg.var pool, Arg.var psb.fst, Arg.var db, ())
                    fun nd => caCmp CmpOp.eq (Arg.var nd) (Arg.imm 0) fun pnd0 =>
                    Expr.jnz (Arg.var pnd0) r0
                      (Expr.group (sig := [[i64]]) (fun Ji => Blocks.cons (fun pi =>
                         caCmp CmpOp.ult (Arg.var pi.fst) (Arg.var pMax.fst) fun plt =>
                         Expr.jnz (Arg.var plt)
                           (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pta =>
                              Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun ptb =>
                                caCmp CmpOp.eq (Arg.var pta.fst) (Arg.imm 0) fun p0 =>
                                Expr.jnz (Arg.var p0) r0
                                  (caCmp CmpOp.eq (Arg.var ptb.fst) (Arg.imm 0) fun p1 =>
                                   Expr.jnz (Arg.var p1) r0
                                     (caCall1 [i64, i64, i64] opNm
                                        (Arg.var pool, Arg.var pta.fst, Arg.var ptb.fst, ())
                                        fun s =>
                                      caCmp CmpOp.eq (Arg.var s) (Arg.imm 0) fun ps0 =>
                                      Expr.jnz (Arg.var ps0) r0
                                        (Expr.load i64 (Arg.var res) fun cR =>
                                         caStIdx s cR pi.fst (caOff pi.fst 1 fun pn =>
                                           Expr.jump Ji.fst (Arg.var pn, ())))))) Blocks.nil)
                                fun Jtb =>
                                caCmp CmpOp.ult (Arg.var pi.fst) (Arg.var lb) fun plb =>
                                Expr.jnz (Arg.var plb)
                                  (Expr.load i64 (Arg.var b) fun cB =>
                                   caLdIdx cB pi.fst fun bi =>
                                   caCall1 [i64, i64, i64] "bi_mul"
                                     (Arg.var pool, Arg.var bi, Arg.var psb.fst, ()) fun pm =>
                                   Expr.jump Jtb.fst (Arg.var pm, ()))
                                  (Expr.jump Jtb.fst (Arg.imm 1, ()))) Blocks.nil)
                              fun Jta =>
                              caCmp CmpOp.ult (Arg.var pi.fst) (Arg.var la) fun pla =>
                              Expr.jnz (Arg.var pla)
                                (Expr.load i64 (Arg.var a) fun cA => caLdIdx cA pi.fst fun ai =>
                                 caCall1 [i64, i64, i64] "bi_mul"
                                   (Arg.var pool, Arg.var ai, Arg.var psa.fst, ()) fun pm =>
                                 Expr.jump Jta.fst (Arg.var pm, ()))
                                (Expr.jump Jta.fst (Arg.imm 1, ())))
                           (caStOff nd res 8 (caStOff pMax.fst res 16
                             (caCall1 [i64, i64] "fmpq_poly_canonicalise"
                               (Arg.var pool, Arg.var res, ()) fun rc =>
                               Expr.ret (Arg.var rc, ())))))
                           Blocks.nil)
                         fun Ji => Expr.jump Ji.fst (Arg.imm 0, ()))))) Blocks.nil)
              fun Jsb =>
              caCmp CmpOp.eq (Arg.var g) (Arg.imm 3) fun pg1 =>
              Expr.jnz (Arg.var pg1) (Expr.jump Jsb.fst (Arg.var da, ()))
                (caCall1 [i64, i64, i64, i64] "bi_divmod"
                   (Arg.var pool, Arg.var da, Arg.var g, Arg.imm 0, ()) fun q =>
                 Expr.jump Jsb.fst (Arg.var q, ()))) Blocks.nil)
            fun Jsa =>
            caCmp CmpOp.eq (Arg.var g) (Arg.imm 3) fun pg1 =>
            Expr.jnz (Arg.var pg1) (Expr.jump Jsa.fst (Arg.var db, ()))
              (caCall1 [i64, i64, i64, i64] "bi_divmod"
                 (Arg.var pool, Arg.var db, Arg.var g, Arg.imm 0, ()) fun q =>
               Expr.jump Jsa.fst (Arg.var q, ()))))) Blocks.nil)
    fun Jmax =>
    caCmp CmpOp.ugt (Arg.var la) (Arg.var lb) fun pgt =>
    Expr.jnz (Arg.var pgt) (Expr.jump Jmax.fst (Arg.var la, ()))
      (Expr.jump Jmax.fst (Arg.var lb, ()))

private theorem ca_add_sub_div_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    {pool gH hdX : BitVec 64} {st2 stX : PoolState} {da db dX : Nat}
    {R : Mem 64 → Prop} {mX : Mem 64} {J : Cont [i64]}
    (hwfX : stX.Wf) (hExt2X : st2.Extends stX)
    (hgDen : BigInt.Denotes st2 gH ((Nat.gcd da db : Nat) : Int))
    (hddX : BigInt.Denotes stX hdX (dX : Int)) (hmX : (BiPool.At pool stX ⋆ R) mX)
    (hJX : ∀ sH stY mY, stY.Wf → stX.Extends stY →
      (sH = 0#64 ∨ BigInt.Denotes stY sH ((dX / Nat.gcd da db : Nat) : Int)) →
      (BiPool.At pool stY ⋆ R) mY → J (sH, ()) mY) :
    wp Γ Q X (caCmp CmpOp.eq (Arg.var gH) (Arg.imm 3) fun pg1 =>
      Expr.jnz (Arg.var pg1) (Expr.jump J (Arg.var hdX, ()))
        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
          (Arg.var pool, Arg.var hdX, Arg.var gH, Arg.imm 0, ()) fun pq =>
          Expr.jump J (Arg.var pq.fst, ()))) mX := by
  fsteps_straight; fbranch hg1 hgNe1
  · fsteps_straight
    have hgEq1 : Nat.gcd da db = 1 :=
      Int.ofNat.inj ((BigInt.Denotes.eq_three_iff (BigInt.Denotes.mono hExt2X hgDen)).mp hg1)
    exact hJX hdX stX mX hwfX (PoolState.Extends.refl stX)
      (Or.inr (by rw [hgEq1, Nat.div_one]; exact hddX)) hmX
  · refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
    refine ⟨stX, (dX : Int), ((Nat.gcd da db : Nat) : Int), 0#64, _, hwfX, hddX,
      BigInt.Denotes.mono hExt2X hgDen, by
        simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte]; fperm hmX, ?_⟩
    dsimp only; intro sH _ stY mY hwfY hExtXY hdivRes hmY; fsteps_straight
    simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hmY
    refine hJX sH stY mY hwfY hExtXY ?_ (fperm% hmY)
    rcases hdivRes with h | ⟨_, hqd, _⟩; exact Or.inl h; exact Or.inr hqd

private theorem ca_add_sub_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {opNm : Sym} {fInt : Int → Int → Int} {ResP : FmpqPoly}
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hOp : Γ.Has opNm ((fun (pool, x, y, ()) m Q' _ =>
      ∃ (st : PoolState) (a b : Int) (R : Mem 64 → Prop),
        st.Wf ∧ BigInt.Denotes st x a ∧ BigInt.Denotes st y b ∧ (BiPool.At pool st ⋆ R) m ∧
        ∀ (h : BitVec 64) (st' : PoolState) (m' : Mem 64),
          st'.Wf → st.Extends st' → (h = 0#64 ∨ BigInt.Denotes st' h (fInt a b)) →
          (BiPool.At pool st' ⋆ R) m' → Q' (h, ()) m') : Spec [i64, i64, i64] [i64]))
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseSpec)
    {ctx pool arena res a b cRes0 hd0 cA hdA cB hdB : BitVec 64}
    {st : PoolState} {ar : ArenaState} {csA csB : FmpzPoly} {da db n0 alloc : Nat}
    {ws0 hsA : List (BitVec 64)} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR m : Mem 64}
    (hwf : st.Wf) (harWf : ar.Wf) (hRmR : R mR)
    (hn0le : n0 ≤ alloc) (hws0L : ws0.length = alloc) (hltRes : alloc < 2 ^ 58)
    (hdRes : ∀ k, dRes k ↔ inRange res 32 k ∨ inRange cRes0 (8 * alloc) k)
    (_hda : 0 < da) (_hdb : 0 < db) (hlenA : hsA.length = csA.length)
    (hltA : csA.length < 2 ^ 58) (hltB : csB.length < 2 ^ 58)
    (hdenA : BigIntListDenotes st hsA csA) (hddA : BigInt.Denotes st hdA (da : Int))
    (hddB : BigInt.Denotes st hdB (db : Int))
    (hEqA : res = a → n0 = csA.length ∧ cRes0 = cA ∧ hd0 = hdA ∧ ws0.take n0 = hsA)
    (hNeA : res ≠ a → loadVal mR i64 a = some cA ∧ loadVal mR i64 (a + 8#64) = some hdA ∧
      loadVal mR i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) ∧
      ∀ (i : BitVec 64), i.toNat < csA.length →
        loadVal mR i64 (cA + i * 8#64) = some (hsA.getD i.toNat 0#64))
    (hldDa : loadVal m i64 (a + 8#64) = some hdA)
    (hldCB : loadVal mR i64 b = some cB) (hldDB : loadVal mR i64 (b + 8#64) = some hdB)
    (hldBi : ∀ (i : BitVec 64) (hi : i.toNat < csB.length),
      ∃ h : BitVec 64, loadVal mR i64 (cB + i * 8#64) = some h ∧
        BigInt.Denotes st h (csB[i.toNat]'hi))
    (hRawMath : ∀ (csR : FmpzPoly), csR.length = max csA.length csB.length →
      (∀ i, i < csR.length → csR.getD i 0 =
        fInt (csA.getD i 0 * ((db / Nat.gcd da db : Nat) : Int))
             (csB.getD i 0 * ((da / Nat.gcd da db : Nat) : Int))) →
      0 < (da / Nat.gcd da db) * db ∧
      qPolyNormalise (csR.map fun c : Int =>
        (c : Rat) / ((((da / Nat.gcd da db) * db : Nat) : Int) : Rat)) = ResP)
    (hflat0 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cRes0 ws0 ⋆ Eq mR) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' res ResP ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot res ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (caAddSubCoreExpr opNm ctx res a b
      (BitVec.ofNat 64 csA.length) (BitVec.ofNat 64 csB.length)) m := by
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := fk_ofNat58 hltA
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := fk_ofNat58 hltB
  obtain ⟨maxlN, hmaxlDef⟩ : ∃ x : Nat, x = max csA.length csB.length := ⟨_, rfl⟩
  have hmaxLt58 : maxlN < 2 ^ 58 := hmaxlDef.symm ▸ Nat.max_lt.mpr ⟨hltA, hltB⟩
  have haLeMax : csA.length ≤ maxlN := hmaxlDef.symm ▸ Nat.le_max_left _ _
  dsimp only [caAddSubCoreExpr]
  refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun maxl m0 => m0 = m ∧ maxl.toNat = maxlN)
    (fun _ maxl m0 hM0 => ?_) (fun Jmax hJmax => ?_)
  · rcases hM0 with ⟨rfl, hmaxlEq⟩
    have hbuf : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dRes ⋆
        (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         BiPool.At pool st ⋆ Eq mR)) m0 :=
      fmpqPolyBufAt_withDom_pack (hws0L.symm ▸ hn0le) (hws0L.symm ▸ hltRes)
        (by simpa [hws0L] using hdRes) (by rw [hws0L]; fperm hflat0)
    dsimp only [caLdOff, caOff, caOp2]; fsteps_straight; dsimp only [lift2, Arg.val]
    refine wp_ld hldDa ?_; fsteps_straight; dsimp only [lift2, Arg.val]
    refine wp_ld (qp_eq_loadVal hldDB (fperm% hflat0 : (_ ⋆ Eq mR) m0)) ?_
    fsteps_straight; dsimp only [lift2, Arg.val]
    refine wp_ld (loadVal_cell64 (a := ctx + 8#64) (fperm% hflat0)) ?_; fsteps_straight
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, n0, hd0, ws0, dRes, _, harWf, fperm% hbuf, ?_⟩
    dsimp only; intro _ ar1 ws1 dNew m1 _ har1 hExt1 _ _
    constructor
    · intro h1 hgeOld hgeMax htake1 hm1
      subst h1; dsimp only [caCmp]; fguard
      rw [hmaxlEq] at hgeMax
      have hn0LeWs1 : n0 ≤ ws1.length := Nat.le_trans (hws0L.symm ▸ hn0le) hgeOld
      obtain ⟨cRes1, _, hltRes1, _, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hd0 ws1) dNew ⋆ _) m1)
      fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat1)) ?_; fsteps_straight
      refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
      refine ⟨st, (da : Int), (db : Int), _, hwf, hddA, hddB, fperm% hflat1, ?_⟩
      dsimp only; intro gH st2 m2 hwf2 hExt02 hgRes hm2
      fbranch hgOom hgOk
      · fsteps_straight; exact (hQ 0#64 st2 ar1 m2 (Or.inl rfl) ⟨hwf2, hExt02, har1, hExt1⟩).2 rfl
          (qp_bin_fail_pack hRmR hn0LeWs1 rfl hltRes1 (fperm% hm2))
      have hgDen : BigInt.Denotes st2 gH ((Nat.gcd da db : Nat) : Int) := by
        simpa [Int.natAbs_natCast] using hgRes.resolve_left hgOk
      have hm2B : (BiPool.At pool st2 ⋆ (cell64 res cRes1 ⋆ array64 cRes1 ws1 ⋆
          BaseAddStatic ctx pool arena res hd0 ar1 n0 ws1.length ⋆ Eq mR)) m2 := by
        unfold BaseAddStatic; fperm hm2
      refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun saH m3 =>
        ∃ st3 : PoolState, st3.Wf ∧ st2.Extends st3 ∧
          (saH = 0#64 ∨ BigInt.Denotes st3 saH ((db / Nat.gcd da db : Nat) : Int)) ∧
          (BiPool.At pool st3 ⋆ (cell64 res cRes1 ⋆ array64 cRes1 ws1 ⋆
            BaseAddStatic ctx pool arena res hd0 ar1 n0 ws1.length ⋆ Eq mR)) m3)
        (fun _ saH m3 ⟨st3, hwf3, hExt23, hsaRes, hm3⟩ => ?_)
        (fun Jsa hJsa => ca_add_sub_div_step_wp hDiv hwf2 (PoolState.Extends.refl st2) hgDen
          (BigInt.Denotes.mono hExt02 hddB) hm2B
          fun sH st3 m3 h1 h2 h3 h4 => hJsa sH m3 ⟨st3, h1, h2, h3, h4⟩)
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun sbH m4 =>
        ∃ st4 : PoolState, st4.Wf ∧ st3.Extends st4 ∧
          (sbH = 0#64 ∨ BigInt.Denotes st4 sbH ((da / Nat.gcd da db : Nat) : Int)) ∧
          (BiPool.At pool st4 ⋆ (cell64 res cRes1 ⋆ array64 cRes1 ws1 ⋆
            BaseAddStatic ctx pool arena res hd0 ar1 n0 ws1.length ⋆ Eq mR)) m4)
        (fun _ sbH m4 ⟨st4, hwf4, hExt34, hsbRes, hm4⟩ => ?_)
        (fun Jsb hJsb => ca_add_sub_div_step_wp hDiv hwf3 hExt23 hgDen
          (BigInt.Denotes.mono hExt03 hddA) hm3
          fun sH st4 m4 h1 h2 h3 h4 => hJsb sH m4 ⟨st4, h1, h2, h3, h4⟩)
      let g := Nat.gcd da db
      have hExt04 := PoolState.Extends.trans hExt03 hExt34
      have hFail4 : ∀ {stF : PoolState} {wsF : List (BitVec 64)} {mF : Mem 64},
          stF.Wf → st.Extends stF → wsF.length = ws1.length →
          (BiPool.At pool stF ⋆ (cell64 res cRes1 ⋆ array64 cRes1 wsF ⋆
            BaseAddStatic ctx pool arena res hd0 ar1 n0 ws1.length ⋆ Eq mR)) mF →
          Q (0#64, ()) mF := fun {stF _ _} hwfF hExtF hwsFL hmF => by
        unfold BaseAddStatic at hmF
        exact (hQ 0#64 stF ar1 _ (Or.inl rfl) ⟨hwfF, hExtF, har1, hExt1⟩).2 rfl
          (qp_bin_fail_pack hRmR hn0LeWs1 hwsFL hltRes1 (fperm% hmF))
      fsteps_straight; fbranch hsaOom hsaOk; · fsteps_straight; exact hFail4 hwf4 hExt04 rfl hm4
      fbranch hsbOom hsbOk; · fsteps_straight; exact hFail4 hwf4 hExt04 rfl hm4
      have hsaDen := BigInt.Denotes.mono hExt34 (hsaRes.resolve_left hsaOk)
      have hsbDen := hsbRes.resolve_left hsbOk
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨st4, ((da / g : Nat) : Int), (db : Int), _, hwf4, hsbDen,
        BigInt.Denotes.mono hExt04 hddB, hm4, ?_⟩
      dsimp only; intro ndH st5 m5 hwf5 hExt45 hndRes hm5
      have hExt05 := PoolState.Extends.trans hExt04 hExt45
      fbranch hndOom hndOk
      · fsteps_straight; exact hFail4 hwf5 hExt05 rfl hm5
      have hndDen : BigInt.Denotes st5 ndH (((da / g) * db : Nat) : Int) := by
        have h := hndRes.resolve_left hndOk
        rwa [qpb_int_natCast_mul] at h
      let csR : FmpzPoly := (List.range maxlN).map fun i =>
        fInt (csA.getD i 0 * ((db / g : Nat) : Int)) (csB.getD i 0 * ((da / g : Nat) : Int))
      have hcsRLen : csR.length = maxlN := by simp [csR]
      have hcsRGet : ∀ i, i < csR.length → csR.getD i 0 =
          fInt (csA.getD i 0 * ((db / g : Nat) : Int))
               (csB.getD i 0 * ((da / g : Nat) : Int)) := fun i hi => by
        rw [list_getD_lt hi]; simp only [csR, List.getElem_map, List.getElem_range]
      fwhile_vars (μ := fun i => maxlN - i.toNat)
        (inv := fun i mi => ∃ (sti : PoolState) (wsI : List (BitVec 64)),
          sti.Wf ∧ st5.Extends sti ∧ i.toNat ≤ maxlN ∧ wsI.length = ws1.length ∧
          BigIntListDenotes sti (wsI.take i.toNat) (csR.take i.toNat) ∧
          (res = a → ∀ k, i.toNat ≤ k → k < csA.length → wsI.getD k 0#64 = hsA.getD k 0#64) ∧
          (BiPool.At pool sti ⋆ (cell64 res cRes1 ⋆ array64 cRes1 wsI ⋆
            BaseAddStatic ctx pool arena res hd0 ar1 n0 ws1.length ⋆ Eq mR)) mi)
      · rintro ⟨sti, wsI, hwfI, hExt5I, hile, hwsILen, hdenI, hAlI, hmi⟩
        have hExt0I := PoolState.Extends.trans hExt05 hExt5I
        have hExt4I := PoolState.Extends.trans hExt45 hExt5I
        fbranch hilt hige
        · rw [hmaxlEq] at hilt
          refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun taH mA =>
            ∃ stA : PoolState, stA.Wf ∧ sti.Extends stA ∧
              (taH = 0#64 ∨ BigInt.Denotes stA taH (csA.getD i.toNat 0 * ((db / g : Nat) : Int))) ∧
              (BiPool.At pool stA ⋆ (cell64 res cRes1 ⋆ array64 cRes1 wsI ⋆
                BaseAddStatic ctx pool arena res hd0 ar1 n0 ws1.length ⋆ Eq mR)) mA)
            (fun _ taH mA ⟨stA, hwfA, hExtIA, htaRes, hmA⟩ => ?_) (fun Jta hJta => ?_)
          · have hExt0A := PoolState.Extends.trans hExt0I hExtIA
            have hExt4A := PoolState.Extends.trans hExt4I hExtIA
            refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun tbH mB =>
              ∃ stB : PoolState, stB.Wf ∧ stA.Extends stB ∧
                (tbH = 0#64 ∨ BigInt.Denotes stB tbH
                  (csB.getD i.toNat 0 * ((da / g : Nat) : Int))) ∧
                (BiPool.At pool stB ⋆ (cell64 res cRes1 ⋆ array64 cRes1 wsI ⋆
                  BaseAddStatic ctx pool arena res hd0 ar1 n0 ws1.length ⋆ Eq mR)) mB)
              (fun _ tbH mB ⟨stB, hwfB, hExtAB, htbRes, hmB⟩ => ?_) (fun Jtb hJtb => ?_)
            · have hExt0B := PoolState.Extends.trans hExt0A hExtAB
              have hExt5B := PoolState.Extends.trans hExt5I (PoolState.Extends.trans hExtIA hExtAB)
              fsteps_straight
              fbranch htaOom htaOk; · fsteps_straight; exact hFail4 hwfB hExt0B hwsILen hmB
              fbranch htbOom htbOk; · fsteps_straight; exact hFail4 hwfB hExt0B hwsILen hmB
              have htaDen := BigInt.Denotes.mono hExtAB (htaRes.resolve_left htaOk)
              have htbDen := htbRes.resolve_left htbOk
              refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
              refine ⟨stB, csA.getD i.toNat 0 * ((db / g : Nat) : Int),
                csB.getD i.toNat 0 * ((da / g : Nat) : Int), _, hwfB, htaDen, htbDen, hmB, ?_⟩
              intro sH stC mC hwfC hExtBC hsRes hmC
              have hExt0C := PoolState.Extends.trans hExt0B hExtBC
              have hExt5C := PoolState.Extends.trans hExt5B hExtBC
              fbranch hsOom hsOk
              · fsteps_straight; exact hFail4 hwfC hExt0C hwsILen hmC
              have hsDen := hsRes.resolve_left hsOk
              have hiW : i.toNat < wsI.length :=
                hwsILen.symm ▸ Nat.lt_of_lt_of_le hilt hgeMax
              obtain ⟨hstI, hmD⟩ := qp_array64_store_idx (i := i) (v := sH) hiW
                (fperm% hmC : (array64 cRes1 wsI ⋆ _) mC)
              have hi1 := ca_bv_succ_toNat (x := i) (qpb_add1_lt64 hilt hmaxLt58)
              fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmC)) ?_
              refine wp_st_idx_var hstI ?_; fsteps_straight
              refine hBack (i + 1#64) _ (by rw [hi1]; exact fk_sub_dec hilt)
                ⟨stC, wsI.set i.toNat sH, hwfC, hExt5C,
                  by rw [hi1]; exact Nat.succ_le_of_lt hilt, by simp [hwsILen], ?_, ?_,
                  fperm% hmD⟩
              · rw [hi1]
                exact qp_take_set_denotes
                  (PoolState.Extends.trans hExtIA (PoolState.Extends.trans hExtAB hExtBC))
                  hiW (by rw [hcsRLen]; exact hilt) hdenI
                  (by simp only [csR, List.getElem_map, List.getElem_range]; exact hsDen)
              · intro hEq k hk1 hk2
                rw [hi1] at hk1
                have hkLt : k < wsI.length :=
                  hwsILen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk2 haLeMax) hgeMax
                have hne : i.toNat ≠ k := Nat.ne_of_lt (Nat.lt_of_succ_le hk1)
                rw [list_getD_lt (by rw [List.length_set]; exact hkLt),
                  List.getElem_set_ne hne, ← list_getD_lt hkLt]
                exact hAlI hEq k (Nat.le_of_succ_le hk1) hk2
            · fbranch hiLtB hiGeB
              · rw [hlbNat] at hiLtB
                obtain ⟨hBi, hldBiM, hBiDen0⟩ := hldBi i hiLtB
                have hBiDen : BigInt.Denotes stA hBi (csB.getD i.toNat 0) := by
                  rw [list_getD_lt hiLtB]; exact BigInt.Denotes.mono hExt0A hBiDen0
                fsteps_straight
                refine wp_ld (qp_eq_loadVal hldCB (fperm% hmA : (_ ⋆ Eq mR) mA)) ?_
                fsteps_straight
                refine wp_ld (qp_eq_loadVal hldBiM (fperm% hmA : (_ ⋆ Eq mR) mA)) ?_
                fsteps_straight
                refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                refine ⟨stA, csB.getD i.toNat 0, ((da / g : Nat) : Int), _, hwfA, hBiDen,
                  BigInt.Denotes.mono hExt4A hsbDen, hmA, ?_⟩
                dsimp only; intro tbH stB mB hwfB hExtAB htbRes hmB; fsteps_straight
                exact hJtb tbH mB ⟨stB, hwfB, hExtAB, htbRes, hmB⟩
              · rw [hlbNat] at hiGeB; fsteps_straight
                exact hJtb 1#64 mA ⟨stA, hwfA, PoolState.Extends.refl stA, Or.inr (by
                  rw [list_getD_eq_zero_of_le hiGeB, Int.zero_mul]; exact BigInt.Denotes.zero stA),
                  hmA⟩
          · fbranch hiLtA hiGeA
            · rw [hlaNat] at hiLtA
              have hiW : i.toNat < wsI.length :=
                hwsILen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hiLtA haLeMax) hgeMax
              obtain ⟨cP, hAi, hldPA, hldAi, hAiDen⟩ := qp_bin_load_a_coeff hExt0I hiLtA hlenA
                (fun _ => hiW) hdenA (fun h => hAlI h i.toNat (Nat.le_refl _) hiLtA)
                (fun h => ⟨(hNeA h).1, (hNeA h).2.2.2⟩)
                (fperm% hmi : (cell64 res cRes1 ⋆ array64 cRes1 wsI ⋆ _ ⋆ Eq mR) mi)
              fsteps_straight; refine wp_ld hldPA ?_
              fsteps_straight; refine wp_ld hldAi ?_; fsteps_straight
              refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
              refine ⟨sti, csA.getD i.toNat 0, ((db / g : Nat) : Int), _, hwfI, hAiDen,
                BigInt.Denotes.mono hExt4I hsaDen, hmi, ?_⟩
              dsimp only; intro taH stA mA hwfA hExtIA htaRes hmA; fsteps_straight
              exact hJta taH mA ⟨stA, hwfA, hExtIA, htaRes, hmA⟩
            · rw [hlaNat] at hiGeA; fsteps_straight
              exact hJta 1#64 mi ⟨sti, hwfI, PoolState.Extends.refl sti, Or.inr (by
                rw [list_getD_eq_zero_of_le hiGeA, Int.zero_mul]; exact BigInt.Denotes.zero sti),
                hmi⟩
        · rw [hmaxlEq] at hige
          have hiEq : i.toNat = maxlN := Nat.le_antisymm hile hige
          rw [hiEq, show csR.take maxlN = csR from List.take_of_length_le (Nat.le_of_eq hcsRLen)]
            at hdenI
          have hmath := hRawMath csR (hcsRLen.trans hmaxlDef) hcsRGet
          unfold BaseAddStatic at hmi
          obtain ⟨hstD, hstL, hraw⟩ := qp_bin_finish_raw hmath.1 hcsRLen hmaxlEq
            hgeMax hwsILen hltRes1 hdenI (BigInt.Denotes.mono hExt5I hndDen) (fperm% hmi)
          refine wp_st_off_var hstD (wp_st_off_var hstL ?_); fsteps_straight
          refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
          refine ⟨sti, csR, (((da / g) * db : Nat) : Int), _, hwfI, hraw, ?_⟩
          dsimp only; rw [hmath.2]; exact qp_bin_can_dispatch hRmR hExt0I har1 hExt1 hQ
      · fsteps_straight
        refine hJ 0#64 m5 ⟨st5, ws1, hwf5, PoolState.Extends.refl st5, Nat.zero_le _, rfl,
          by simp [BigIntListDenotes], ?_, hm5⟩
        intro hEq k _ hk
        obtain ⟨hn0Eq, _, _, htk0⟩ := hEqA hEq
        have htk : ws1.take csA.length = hsA := by rw [← hn0Eq, htake1, htk0]
        have hkW : k < ws1.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk haLeMax) hgeMax
        have hkH : k < hsA.length := hlenA.symm ▸ hk
        rw [list_getD_lt hkW, list_getD_lt hkH]
        have h1 : (ws1.take csA.length)[k]'(by rw [htk, hlenA]; exact hk) = hsA[k]'hkH :=
          by simp [htk]
        simpa [List.getElem_take] using h1
    · intro h0 harEq hdEq hm1
      subst h0; subst harEq; subst hdEq
      dsimp only [caCmp]; fguard; fsteps_straight
      have hsp := qp_withDom_slotCap_to_slot (withDom_mono_pred
        (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dNew ⋆ _) m1))
      exact (hQ 0#64 st ar1 m1 (Or.inl rfl)
        ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar1⟩).2 rfl
        (qp_eq_to_R hRmR (fperm% [CaPolyCtxPtrs] hsp))
  · fbranch hgt hle
    · rw [hlaNat, hlbNat] at hgt; fsteps_straight
      exact hJmax (BitVec.ofNat 64 csA.length) m ⟨rfl, by
        rw [hlaNat, hmaxlDef, Nat.max_eq_left (Nat.le_of_lt hgt)]⟩
    · rw [hlaNat, hlbNat] at hle; fsteps_straight
      exact hJmax (BitVec.ofNat 64 csB.length) m ⟨rfl, by
        rw [hlbNat, hmaxlDef, Nat.max_eq_right hle]⟩

public section

/-- `fmpq_poly_add(ctx, res, a, b) -> {0, 1}` (`CaDeps.fmpqPolyAddSpec`). -/
theorem fmpq_poly_add_ca_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAdd : Γ.Has "bi_add" biAddOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolyAddSpec xs m Q X → Func.wp Γ fmpq_poly_add.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, R, hwf, harWf, hm, hQ⟩
  obtain ⟨alloc, dRes, hmC⟩ := qp_bin_to_cap hm
  obtain ⟨mR, cRes0, hd0, n0, ws0, csA, da, cA, hdA, hsA, csB, db, cB, hdB,
    hRmR, hrB, hrA, hn0le, hws0L, hltRes, hdRes, hda, _, hPA, hPlA, hlenA, hltA, hdenA, hddA,
    hEqA, hNeA, hdb, _, hPB, hPlB, hltB, hddB, hldCB, hldDB, hldLB, hldBi, hmOrig, _, hflat0⟩ :=
    qp_bin_cap_pre_unpack hmC
  obtain ⟨hlaNat, hlbNat, hldLa, hldDa⟩ := qp_bin_pre_a_loads (m := m) hltA hltB hEqA hNeA
    (fperm% hflat0)
  dsimp only [Func.wp, fmpq_poly_add, fmpq_poly_add_body]
  fsteps_straight; refine wp_ld hldLa ?_
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldLB (fperm% hflat0 : (_ ⋆ Eq mR) m)) ?_
  fbranch hla0 _hlaNz
  · have hA0 : A = [] :=
      List.eq_nil_of_length_eq_zero (hPlA.trans (hlaNat ▸ bv64_eq_zero_toNat hla0))
    have hadd0 : qPolyAdd A B = B := by
      rw [hA0]; apply qPoly_eq_of_normal_getD (qPolyIsNormal_add _ _)
        (by rw [hPB]; exact qPolyOfZPoly_isNormal _ _)
      intro i; rw [qPolyAdd_getD]; exact Rat.zero_add _
    exact qp_bin_set_early_wp hSet hwf harWf hRmR hrB hadd0 hn0le hws0L hltRes hdRes hflat0 hQ
  fbranch hlb0 _hlbNz
  · have hB0 : B = [] :=
      List.eq_nil_of_length_eq_zero (hPlB.trans (hlbNat ▸ bv64_eq_zero_toNat hlb0))
    have hadd0 : qPolyAdd A B = A := by
      rw [hB0]; apply qPoly_eq_of_normal_getD (qPolyIsNormal_add _ _)
        (by rw [hPA]; exact qPolyOfZPoly_isNormal _ _)
      intro i; rw [qPolyAdd_getD]; exact Rat.add_zero _
    by_cases hEq : res = a
    · fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat0)) ?_; fsteps_straight
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine Or.inl ⟨hEq, ?_⟩
      simp only [show (res = a) ↔ True from iff_true_intro hEq, ↓reduceIte] at hmOrig
      have hmA := qp_withDom_atCap_to_at
        (fperm% hmOrig : (WithDom (FmpqPolyAtCap st res A alloc) dRes ⋆ _) m)
      rw [← hadd0] at hmA
      exact (hQ 1#64 st ar m (Or.inr rfl)
        ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).1 rfl
        (qp_eq_to_R hRmR (fperm% hmA))
    · exact qp_bin_set_early_wp hSet hwf harWf hRmR (hrA hEq) hadd0 hn0le hws0L hltRes hdRes
        hflat0 hQ
  exact ca_add_sub_core_wp (fInt := (· + ·)) hFit hGcd hDiv hMul hAdd hCan hwf harWf hRmR
    hn0le hws0L hltRes hdRes hda hdb hlenA hltA hltB hdenA hddA hddB hEqA hNeA hldDa hldCB hldDB
    hldBi (fun csR hL hG => by rw [hPA, hPB]; exact fmpq_poly_add_raw hda hdb hL hG) hflat0 hQ

/-- `fmpq_poly_sub(ctx, res, a, b) -> {0, 1}` (`CaDeps.fmpqPolySubSpec`). -/
theorem fmpq_poly_sub_ca_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec)
    (hNeg : Γ.Has "fmpq_poly_neg" CaDeps.fmpqPolyNegSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hSub : Γ.Has "bi_sub" biSubOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolySubSpec xs m Q X → Func.wp Γ fmpq_poly_sub.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, R, hwf, harWf, hm, hQ⟩
  obtain ⟨alloc, dRes, hmC⟩ := qp_bin_to_cap hm
  obtain ⟨mR, cRes0, hd0, n0, ws0, csA, da, cA, hdA, hsA, csB, db, cB, hdB,
    hRmR, hrB, hrA, hn0le, hws0L, hltRes, hdRes, hda, _, hPA, hPlA, hlenA, hltA, hdenA, hddA,
    hEqA, hNeA, hdb, _, hPB, hPlB, hltB, hddB, hldCB, hldDB, hldLB, hldBi, hmOrig, _, hflat0⟩ :=
    qp_bin_cap_pre_unpack hmC
  obtain ⟨hlaNat, hlbNat, hldLa, hldDa⟩ := qp_bin_pre_a_loads (m := m) hltA hltB hEqA hNeA
    (fperm% hflat0)
  dsimp only [Func.wp, fmpq_poly_sub, fmpq_poly_sub_body]
  fsteps_straight; refine wp_ld hldLa ?_
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldLB (fperm% hflat0 : (_ ⋆ Eq mR) m)) ?_
  fbranch hlb0 _hlbNz
  · have hB0 : B = [] :=
      List.eq_nil_of_length_eq_zero (hPlB.trans (hlbNat ▸ bv64_eq_zero_toNat hlb0))
    have hsub0 : qPolySub A B = A := by
      rw [hB0]; unfold qPolySub qPolyNeg qPolyAdd qPolyAddRaw
      simp only [List.map_nil, qPolyNormalise]
      cases hA : A with | nil => rfl | cons _ _ =>
        have : qPolyNormalise A = A := by rw [hPA]; exact (qPolyOfZPoly_isNormal csA da).symm
        simpa [hA] using this
    by_cases hEq : res = a
    · fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat0)) ?_; fsteps_straight
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine Or.inl ⟨hEq, ?_⟩
      simp only [show (res = a) ↔ True from iff_true_intro hEq, ↓reduceIte] at hmOrig
      have hmA := qp_withDom_atCap_to_at
        (fperm% hmOrig : (WithDom (FmpqPolyAtCap st res A alloc) dRes ⋆ _) m)
      rw [← hsub0] at hmA
      exact (hQ 1#64 st ar m (Or.inr rfl)
        ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).1 rfl
        (qp_eq_to_R hRmR (fperm% hmA))
    · exact qp_bin_set_early_wp hSet hwf harWf hRmR (hrA hEq) hsub0 hn0le hws0L hltRes hdRes
        hflat0 hQ
  fbranch hla0 _hlaNz
  · have hA0 : A = [] :=
      List.eq_nil_of_length_eq_zero (hPlA.trans (hlaNat ▸ bv64_eq_zero_toNat hla0))
    have hsub0 : qPolySub A B = qPolyNeg B := by
      rw [hA0]; unfold qPolySub qPolyAdd qPolyAddRaw; exact (qPolyIsNormal_neg B).symm
    have hNeB : res ≠ b := qp_cell64_eq_reads_ne hldCB
      (fperm% hflat0 : (cell64 res cRes0 ⋆ _ ⋆ Eq mR) m)
    have hslot0 : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res ⋆ Eq mR) m :=
      qp_bin_fail_pack (R := Eq mR) rfl hn0le hws0L hltRes (fperm% hflat0)
    refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st, ar, B, R, hwf, harWf, ?_, by rw [← hsub0]; exact hQ⟩
    simp only [hNeB, ↓reduceIte, ne_eq, not_false_eq_true, forall_const]
    have h1 : ((CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res) ⋆ Eq mR) m := fperm% hslot0
    rcases sep_iff.mp h1 with ⟨mA, mR', rfl, hd, hA', rfl⟩
    exact sep_iff.mpr ⟨mA, mR, rfl, hd, hA', ⟨hrB, hRmR⟩⟩
  exact ca_add_sub_core_wp (fInt := (· - ·)) hFit hGcd hDiv hMul hSub hCan hwf harWf hRmR
    hn0le hws0L hltRes hdRes hda hdb hlenA hltA hltB hdenA hddA hddB hEqA hNeA hldDa hldCB hldDB
    hldBi (fun csR hL hG => by rw [hPA, hPB]; exact fmpq_poly_sub_raw hda hdb hL hG) hflat0 hQ

/-- `fmpq_poly_mul(ctx, res, a, b) -> {0, 1}` (`CaDeps.fmpqPolyMulSpec`). -/
theorem fmpq_poly_mul_ca_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAdd : Γ.Has "bi_add" biAddOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolyMulSpec xs m Q X → Func.wp Γ fmpq_poly_mul.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, R, hwf, harWf, hm, hQ⟩
  obtain ⟨alloc, dRes, hmC⟩ := qp_bin_to_cap hm
  obtain ⟨mR, cRes0, hd0, n0, ws0, csA, da, cA, hdA, hsA, csB, db, cB, hdB,
    hRmR, hrB, hrA, hn0le, hws0L, hltRes, hdRes, hda, hnA, hPA, hPlA, hlenA, hltA, hdenA, hddA,
    hEqA, hNeA, hdb, hnB, hPB, hPlB, hltB, hddB, hldCB, hldDB, hldLB, hldBi, _, hmSl, hflat0⟩ :=
    qp_bin_cap_pre_unpack hmC
  obtain ⟨hlaNat, hlbNat, hldLa, hldDa⟩ := qp_bin_pre_a_loads (m := m) hltA hltB hEqA hNeA
    (fperm% hflat0)
  dsimp only [Func.wp, fmpq_poly_mul, fmpq_poly_mul_body]
  fsteps_straight; refine wp_ld hldLa ?_
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldLB (fperm% hflat0 : (_ ⋆ Eq mR) m)) ?_
  refine wp_join_state0 (α := Unit) (fun _ m0 => m0 = m ∧ (A = [] ∨ B = []))
    (fun _ _ m0 ⟨rfl, hzeroCase⟩ => ?_) (fun Jz hJz => ?_)
  · have hmul0 : qPolyMul A B = qPolyZero := by
      rcases hzeroCase with rfl | rfl
      · rfl
      · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
        intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]
        change CComplex.cMul (evalQPolyComplex A z) (0, 0) = (0, 0)
        apply CComplex.ext <;> simp only [CComplex.cMul, CReal.mul_zero, CReal.sub_zero,
          CReal.add_zero]
    fsteps_straight; refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dRes, _, hwf, fperm% hmSl, ?_⟩
    dsimp only; intro m1 hm1; fsteps_straight
    have h1 := qp_withDom_atCap_to_at
      (fperm% hm1 : (WithDom (FmpqPolyAtCap st res qPolyZero alloc) dRes ⋆ _) m1)
    rw [← hmul0] at h1
    exact (hQ 1#64 st ar m1 (Or.inr rfl)
      ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).1 rfl
      (qp_eq_to_R hRmR (fperm% [CaPolyCtxPtrs] h1))
  · fbranch hla0 hlaNz
    · fsteps_straight; exact hJz () m ⟨rfl, Or.inl (List.eq_nil_of_length_eq_zero
        (hPlA.trans (hlaNat ▸ bv64_eq_zero_toNat hla0)))⟩
    fbranch hlb0 hlbNz
    · fsteps_straight; exact hJz () m ⟨rfl, Or.inr (List.eq_nil_of_length_eq_zero
        (hPlB.trans (hlbNat ▸ bv64_eq_zero_toNat hlb0)))⟩
    have hAne : A ≠ [] := fun h => hlaNz (by rw [h] at hPlA; simp at hPlA; rw [← hPlA]; rfl)
    have hBne : B ≠ [] := fun h => hlbNz (by rw [h] at hPlB; simp at hPlB; rw [← hPlB]; rfl)
    have hcsANe : csA ≠ [] := fun h => hAne (by rw [hPA, h]; rfl)
    have hcsBNe : csB ≠ [] := fun h => hBne (by rw [hPB, h]; rfl)
    have hlaPos : 1 ≤ csA.length := by
      cases csA with
      | nil => exact absurd rfl hcsANe
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hlbPos : 1 ≤ csB.length := by
      cases csB with
      | nil => exact absurd rfl hcsBNe
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hFail0 : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF →
        (BiPool.At pool stF ⋆ FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
         cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cRes0 ws0 ⋆ Eq mR) mF →
        Q (0#64, ()) mF := fun {stF _} hwfF hExtF hmF =>
      (hQ 0#64 stF ar _ (Or.inl rfl) ⟨hwfF, hExtF, harWf, ArenaState.Extends.refl ar⟩).2 rfl
        (qp_bin_fail_pack hRmR hn0le hws0L hltRes hmF)
    fbranch hbigA hsmallA
    · fsteps_straight; exact hFail0 hwf (PoolState.Extends.refl st) (fperm% hflat0)
    fbranch hbigB hsmallB
    · fsteps_straight; exact hFail0 hwf (PoolState.Extends.refl st) (fperm% hflat0)
    have hlaLe : csA.length ≤ 0x0FFFFFFF := by rw [hlaNat] at hsmallA; exact hsmallA
    have hlbLe : csB.length ≤ 0x0FFFFFFF := by rw [hlbNat] at hsmallB; exact hsmallB
    obtain ⟨outLen, houtDef⟩ : ∃ x : Nat, x = csA.length + csB.length - 1 := ⟨_, rfl⟩
    have houtPos : 1 ≤ outLen := by
      rw [houtDef, Nat.add_sub_assoc hlbPos]; exact Nat.le_trans hlaPos (Nat.le_add_right _ _)
    have houtLt58 : outLen < 2 ^ 58 := houtDef.symm ▸ qpb_mul_out_lt58 hlaLe hlbLe
    have hsumLt64 : csA.length + csB.length < 2 ^ 64 := qpb_mul_sum_lt64 hlaLe hlbLe
    have houtNat : (BitVec.ofNat 64 outLen).toNat = outLen := fk_ofNat58 houtLt58
    have houtBv : BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length - 1 =
        BitVec.ofNat 64 outLen := BitVec.eq_of_toNat_eq (by
      have h1 : 1 ≤ (BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length).toNat := by
        rw [BitVec.toNat_add, hlaNat, hlbNat, Nat.mod_eq_of_lt hsumLt64]
        exact Nat.le_trans hlaPos (Nat.le_add_right _ _)
      change (BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length - 1#64).toNat = _
      rw [fk_sub1_tn h1, BitVec.toNat_add, hlaNat, hlbNat, Nat.mod_eq_of_lt hsumLt64,
        houtNat, houtDef])
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat0)) ?_
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat0)) ?_
    fsteps_straight; refine wp_ld hldDa ?_
    fsteps_straight; refine wp_ld (qp_eq_loadVal hldDB (fperm% hflat0 : (_ ⋆ Eq mR) m)) ?_
    fsteps_straight
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨st, (da : Int), (db : Int), _, hwf, hddA, hddB, fperm% hflat0, ?_⟩
    dsimp only; intro ndH st1 m1 hwf1 hExt01 hndRes hm1
    fbranch hndOom hndOk; · fsteps_straight; exact hFail0 hwf1 hExt01 (fperm% hm1)
    have hndDen : BigInt.Denotes st1 ndH (((da * db : Nat) : Int)) := by
      have h := hndRes.resolve_left hndOk
      rwa [qpb_int_natCast_mul] at h
    have hldTop : loadVal m1 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
      loadVal_cell64 (by unfold FlintArenaAt at hm1; fperm hm1)
    have halOut := ca_align8_mul8 (n := outLen) houtPos houtLt58
    fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
    dsimp only [lift2]; rw [houtBv]
    have hEnter := arena_enter_frame (fperm% hm1 : (FlintArenaAt arena ar ⋆ _) m1)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, fperm% hEnter, ?_⟩
    dsimp only; intro tmp m2 htmpRes
    fbranch htmp0 htmpNz
    · fsteps_straight
      rcases htmpRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
      · have hBackAr : (FlintArenaAt arena ar ⋆ (BiPool.At pool st1 ⋆ cell64 ctx pool ⋆
            cell64 (ctx + 8#64) arena ⋆ cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
            cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
            cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cRes0 ws0 ⋆ Eq mR)) m2 := by
          unfold FlintArenaAt at hm2 ⊢; dsimp [ArenaState.clearRetired] at hm2
          rw [memDom_empty] at hm2; fperm hm2
        exact hFail0 hwf1 hExt01 (fperm% hBackAr)
      · exact absurd htmp0 hne
    rcases htmpRes with ⟨h0, _⟩ | ⟨htmpEq, _, htmpLe, hwfTmp, hExtTmp, hm2⟩
    · exact absurd h0 htmpNz
    rw [halOut] at htmpLe hwfTmp hExtTmp hm2
    have hfitOut : 8 * outLen ≤ 2 ^ 64 := fk_mul8_le64 houtLt58
    obtain ⟨tmpInit, htmpLen, hm2Arr⟩ := qp_region_to_array64_sep (n := outLen) hfitOut
      (fperm% hm2 : (region tmp (8 * outLen) ⋆ _) m2)
    have hm2B : (BiPool.At pool st1 ⋆ (array64 tmp tmpInit ⋆
        MulInnerBg ctx pool arena res cRes0 hd0 ar outLen n0 alloc ws0 ⋆ Eq mR)) m2 := by
      unfold MulInnerBg MulStaticBg; fperm hm2Arr
    have hReleaseFail : ∀ {stF : PoolState} {tmpWs : List (BitVec 64)} {mF : Mem 64},
        stF.Wf → st.Extends stF → tmpWs.length = outLen →
        (BiPool.At pool stF ⋆ (array64 tmp tmpWs ⋆
          MulInnerBg ctx pool arena res cRes0 hd0 ar outLen n0 alloc ws0 ⋆ Eq mR)) mF →
        storeOk mF i64 (arena + 8#64) ∧
        Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
      intro stF tmpWs mF hwfF hExtF htmpL hmF
      unfold MulInnerBg MulStaticBg at hmF
      obtain ⟨hstTop, hmRel⟩ := qp_mul_release_tmp_ca (m := mF) hwfTmp htmpEq hfitOut htmpL
        (fperm% hmF : (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆
           array64 tmp tmpWs ⋆ _) mF)
      exact ⟨hstTop, hFail0 hwfF hExtF (fperm% hmRel)⟩
    fwhile_vars (μ := fun k => outLen - k.toNat)
      (inv := fun k mk => ∃ tmpWs : List (BitVec 64),
        k.toNat ≤ outLen ∧ tmpWs.length = outLen ∧
        BigIntListDenotes st1 (tmpWs.take k.toNat) (List.replicate k.toNat 0) ∧
        (BiPool.At pool st1 ⋆ (array64 tmp tmpWs ⋆
          MulInnerBg ctx pool arena res cRes0 hd0 ar outLen n0 alloc ws0 ⋆ Eq mR)) mk)
    · rintro ⟨tmpWs, hkle, htmpWsLen, htmpZero, hmk⟩
      fbranch hklt hkge
      · rw [houtNat] at hklt
        have hkT : k.toNat < tmpWs.length := htmpWsLen.symm ▸ hklt
        obtain ⟨hstK, hmk1⟩ := qp_array64_store_idx (i := k) (v := 1#64) hkT
          (fperm% hmk : (array64 tmp tmpWs ⋆ _) mk)
        have hk1 := ca_bv_succ_toNat (x := k) (qpb_add1_lt64 hklt houtLt58)
        refine wp_st_idx_imm hstK ?_; fsteps_straight
        exact hBack (k + 1#64) _ (by rw [hk1]; exact fk_sub_dec hklt)
          ⟨tmpWs.set k.toNat 1#64, by rw [hk1]; exact Nat.succ_le_of_lt hklt,
            by simp [htmpWsLen], by rw [hk1]; exact qp_mul_zero_take_step hkT htmpZero,
            fperm% hmk1⟩
      · rw [houtNat] at hkge
        have hkEq : k.toNat = outLen := Nat.le_antisymm hkle hkge
        rw [hkEq, List.take_of_length_le (Nat.le_of_eq htmpWsLen)] at htmpZero
        fwhile_vars (μ := fun i => csA.length - i.toNat)
          (inv := fun i mi => ∃ (sti : PoolState) (tmpI : List (BitVec 64)) (zI : FmpzPoly),
            sti.Wf ∧ st1.Extends sti ∧ i.toNat ≤ csA.length ∧
            tmpI.length = outLen ∧ zI.length = outLen ∧ BigIntListDenotes sti tmpI zI ∧
            (∀ t, t < outLen → zI.getD t 0 = intSum
              (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) i.toNat) ∧
            (BiPool.At pool sti ⋆ (array64 tmp tmpI ⋆
              MulInnerBg ctx pool arena res cRes0 hd0 ar outLen n0 alloc ws0 ⋆ Eq mR)) mi)
        · rintro ⟨sti, tmpI, zI, hwfI, hExt1I, hile, htmpILen, hzILen, hdenI, hsumI, hmi⟩
          have hExt0I := PoolState.Extends.trans hExt01 hExt1I
          fbranch hilt hige
          · rw [hlaNat] at hilt
            obtain ⟨cP, vA, hldPA, hldAi, hAiDen⟩ := qp_bin_load_a_coeff_init hExt0I hilt hlenA
              hn0le hws0L hdenA hEqA hNeA
              (by unfold MulInnerBg at hmi; fperm hmi :
                (cell64 res cRes0 ⋆ array64 cRes0 ws0 ⋆ _ ⋆ Eq mR) mi)
            have hi1 := ca_bv_succ_toNat (x := i) (qpb_add1_lt64 hilt hltA)
            fsteps_straight; refine wp_ld hldPA ?_
            fsteps_straight; refine wp_ld hldAi ?_; fsteps_straight
            refine wp_join_state0 (α := Unit) (fun _ mN =>
              ∃ (stN : PoolState) (tmpN : List (BitVec 64)) (zN : FmpzPoly),
                stN.Wf ∧ st1.Extends stN ∧ tmpN.length = outLen ∧ zN.length = outLen ∧
                BigIntListDenotes stN tmpN zN ∧
                (∀ t, t < outLen → zN.getD t 0 =
                  intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0)
                    (i.toNat + 1)) ∧
                (BiPool.At pool stN ⋆ (array64 tmp tmpN ⋆
                  MulInnerBg ctx pool arena res cRes0 hd0 ar outLen n0 alloc ws0 ⋆ Eq mR)) mN)
              (fun _ _ mN ⟨stN, tmpN, zN, hwfN, hExtN, htmpNL, hzNL, hdenN, hsumN, hmN⟩ => by
                fsteps_straight; exact hBack (i + 1#64) mN (by rw [hi1]; exact fk_sub_dec hilt)
                  ⟨stN, tmpN, zN, hwfN, hExtN, by rw [hi1]; exact Nat.succ_le_of_lt hilt,
                    htmpNL, hzNL, hdenN, by rw [hi1]; exact hsumN, hmN⟩)
              (fun Jout hJout => ?_)
            fbranch haiNz haiZero
            · fwhile_vars (μ := fun j => csB.length - j.toNat)
                (inv := fun j mj => ∃ (stj : PoolState) (tmpJ : List (BitVec 64)) (zJ : FmpzPoly),
                  stj.Wf ∧ sti.Extends stj ∧ j.toNat ≤ csB.length ∧
                  tmpJ.length = outLen ∧ zJ.length = outLen ∧ BigIntListDenotes stj tmpJ zJ ∧
                  (∀ t, t < outLen → zJ.getD t 0 = zI.getD t 0 +
                    if i.toNat ≤ t ∧ t < i.toNat + j.toNat then
                      csA.getD i.toNat 0 * csB.getD (t - i.toNat) 0 else 0) ∧
                  (BiPool.At pool stj ⋆ (array64 tmp tmpJ ⋆
                    MulInnerBg ctx pool arena res cRes0 hd0 ar outLen n0 alloc ws0 ⋆ Eq mR)) mj)
              · rintro ⟨stj, tmpJ, zJ, hwfJ, hExtIJ, hjle, htmpJL, hzJL, hdenJ, hsumJ, hmj⟩
                have hExt1J := PoolState.Extends.trans hExt1I hExtIJ
                have hExt0J := PoolState.Extends.trans hExt0I hExtIJ
                fbranch hjlt hjge
                · rw [hlbNat] at hjlt
                  obtain ⟨vB, hldBjM, hBjDen0⟩ := hldBi j hjlt
                  have hBjDen : BigInt.Denotes stj vB (csB.getD j.toNat 0) := by
                    rw [list_getD_lt hjlt]; exact BigInt.Denotes.mono hExt0J hBjDen0
                  have hj1 := ca_bv_succ_toNat (x := j) (qpb_add1_lt64 hjlt hltB)
                  fsteps_straight
                  refine wp_ld (qp_eq_loadVal hldCB (fperm% hmj : (_ ⋆ Eq mR) mj)) ?_
                  fsteps_straight
                  refine wp_ld (qp_eq_loadVal hldBjM (fperm% hmj : (_ ⋆ Eq mR) mj)) ?_
                  fsteps_straight
                  refine wp_join_state0 (α := Unit) (fun _ mN =>
                    ∃ (stN : PoolState) (tmpN : List (BitVec 64)) (zN : FmpzPoly),
                      stN.Wf ∧ sti.Extends stN ∧ tmpN.length = outLen ∧ zN.length = outLen ∧
                      BigIntListDenotes stN tmpN zN ∧
                      (∀ t, t < outLen → zN.getD t 0 = zI.getD t 0 +
                        if i.toNat ≤ t ∧ t < i.toNat + (j.toNat + 1) then
                          csA.getD i.toNat 0 * csB.getD (t - i.toNat) 0 else 0) ∧
                      (BiPool.At pool stN ⋆ (array64 tmp tmpN ⋆
                        MulInnerBg ctx pool arena res cRes0 hd0 ar outLen n0 alloc ws0 ⋆ Eq mR)) mN)
                    (fun _ _ mN ⟨stN, tmpN, zN, hwfN, hExtN, htmpNL, hzNL, hdenN, hsumN, hmN⟩ => by
                      fsteps_straight
                      exact hBack (j + 1#64) mN (by rw [hj1]; exact fk_sub_dec hjlt)
                        ⟨stN, tmpN, zN, hwfN, hExtN, by rw [hj1]; exact Nat.succ_le_of_lt hjlt,
                         htmpNL, hzNL, hdenN, by rw [hj1]; exact hsumN, hmN⟩)
                    (fun Jin hJin => ?_)
                  fbranch hbjNz hbjZero
                  · refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                    refine ⟨stj, csA.getD i.toNat 0, csB.getD j.toNat 0, _, hwfJ,
                      BigInt.Denotes.mono hExtIJ hAiDen, hBjDen, hmj, ?_⟩
                    dsimp only; intro prodH st2 m2 hwf2 hExtJ2 hprodRes hm2
                    have hExt02 := PoolState.Extends.trans hExt0J hExtJ2
                    have hExtI2 := PoolState.Extends.trans hExtIJ hExtJ2
                    fbranch hprodOom hprodOk
                    · obtain ⟨hstT, hret⟩ := hReleaseFail (mF := m2) hwf2 hExt02 htmpJL hm2
                      exact wp_st_off_var hstT (by fsteps_straight; exact hret)
                    have hprodDen := hprodRes.resolve_left hprodOk
                    have hijLtOut : i.toNat + j.toNat < outLen :=
                      houtDef.symm ▸ qpb_mul_ij_lt_out hilt hjlt
                    have hijNat : (i + j).toNat = i.toNat + j.toNat :=
                      fk_add_tn (fk_lt64_58 (Nat.lt_trans hijLtOut houtLt58))
                    have hijLtT : i.toNat + j.toNat < tmpJ.length := htmpJL.symm ▸ hijLtOut
                    have hijLtZ : i.toNat + j.toNat < zJ.length := hzJL.symm ▸ hijLtOut
                    have hijLt : (i + j).toNat < tmpJ.length := hijNat.symm ▸ hijLtT
                    have htmpDen : BigInt.Denotes st2 (tmpJ[(i + j).toNat]'hijLt)
                        (zJ.getD (i.toNat + j.toNat) 0) := by
                      rw [list_getD_lt hijLtZ]
                      have hd := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtJ2 hdenJ)
                        (i.toNat + j.toNat) hijLtT hijLtZ
                      simpa [hijNat] using hd
                    fsteps_straight; refine wp_ld (qp_array64_load_idx hijLt (fperm% hm2)) ?_
                    fsteps_straight
                    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
                    refine ⟨st2, zJ.getD (i.toNat + j.toNat) 0,
                      csA.getD i.toNat 0 * csB.getD j.toNat 0, _, hwf2, htmpDen, hprodDen,
                      hm2, ?_⟩
                    dsimp only; intro sumH st3 m3 hwf3 hExt23 hsumRes hm3
                    have hExt03 := PoolState.Extends.trans hExt02 hExt23
                    have hExtI3 := PoolState.Extends.trans hExtI2 hExt23
                    fbranch hsumOom hsumOk
                    · obtain ⟨hstT, hret⟩ := hReleaseFail (mF := m3) hwf3 hExt03 htmpJL hm3
                      exact wp_st_off_var hstT (by fsteps_straight; exact hret)
                    have hsumDen := hsumRes.resolve_left hsumOk
                    obtain ⟨hstS, hm4⟩ := qp_array64_store_idx (i := i + j) (v := sumH) hijLt
                      (fperm% hm3 : (array64 tmp tmpJ ⋆ _) m3)
                    let zNext := zJ.set (i.toNat + j.toNat)
                      (zJ.getD (i.toNat + j.toNat) 0 + csA.getD i.toNat 0 * csB.getD j.toNat 0)
                    have hdenN : BigIntListDenotes st3 (tmpJ.set (i + j).toNat sumH) zNext := by
                      rw [hijNat]; exact qp_mul_set_denotes (PoolState.Extends.trans hExtJ2 hExt23)
                        hdenJ hsumDen hijLtT
                    fsteps_straight; refine wp_st_var hstS ?_; fsteps_straight
                    exact hJin () _ ⟨st3, tmpJ.set (i + j).toNat sumH, zNext,
                      hwf3, hExtI3, by simp [htmpJL], by simp [zNext, hzJL], hdenN,
                      fun t ht => qp_mul_inner_step_ca csA csB zI zJ i.toNat j.toNat outLen
                        t ht hzJL hsumJ, fperm% hm4⟩
                  · fsteps_straight
                    have hbj0 : csB.getD j.toNat 0 = 0 :=
                      (BigInt.Denotes.eq_one_iff hBjDen).mp hbjZero
                    exact hJin () mj ⟨stj, tmpJ, zJ, hwfJ, hExtIJ, htmpJL, hzJL, hdenJ, fun t ht =>
                      qp_mul_inner_zero_ca csA csB zI zJ i.toNat j.toNat outLen t ht hbj0 hsumJ,
                      hmj⟩
                · rw [hlbNat] at hjge; fsteps_straight
                  have hjEq : j.toNat = csB.length := Nat.le_antisymm hjle hjge
                  rw [hjEq] at hsumJ
                  exact hJout () mj ⟨stj, tmpJ, zJ, hwfJ, hExt1J, htmpJL, hzJL, hdenJ,
                    fun t ht => qp_mul_inner_done_ca csA csB zI zJ i.toNat outLen t ht hsumI hsumJ,
                    hmj⟩
              · fsteps_straight
                exact hJ 0#64 mi ⟨sti, tmpI, zI, hwfI, PoolState.Extends.refl sti, Nat.zero_le _,
                  htmpILen, hzILen, hdenI, fun t ht => by
                    have h0 : ¬ (i.toNat ≤ t ∧ t < i.toNat + (0#64).toNat) := by simp
                    simp only [h0, ↓reduceIte, Int.add_zero], hmi⟩
            · fsteps_straight
              have hai0 : csA.getD i.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hAiDen).mp haiZero
              exact hJout () mi ⟨sti, tmpI, zI, hwfI, hExt1I, htmpILen, hzILen, hdenI,
                fun t ht => qp_mul_outer_zero_ca csA csB zI i.toNat outLen t ht hai0 hsumI, hmi⟩
          · rw [hlaNat] at hige
            have hiEq : i.toNat = csA.length := Nat.le_antisymm hile hige
            rw [hiEq] at hsumI
            have hmulMath := qp_mul_sum_finalize_ca hda hdb hcsANe hcsBNe houtDef hzILen hsumI
            rw [← hPA, ← hPB] at hmulMath
            have halNat : (BitVec.ofNat 64 alloc).toNat = alloc := fk_ofNat58 hltRes
            fsteps_straight
            refine wp_ld (loadVal_cell64 (by unfold MulInnerBg MulStaticBg at hmi; fperm hmi)) ?_
            fbranch hgeAlloc hltAlloc
            · rw [halNat, houtNat] at hgeAlloc
              have hmiC : (BiPool.At pool sti ⋆ array64 tmp tmpI ⋆ cell64 res cRes0 ⋆
                  array64 cRes0 ws0 ⋆
                  MulStaticBg ctx pool arena res hd0 ar outLen n0 alloc ⋆ Eq mR) mi := by
                unfold MulInnerBg at hmi; fperm hmi
              fwhile_vars (μ := fun k => outLen - k.toNat)
                (inv := fun k mk => ∃ wsK : List (BitVec 64),
                  k.toNat ≤ outLen ∧ wsK.length = alloc ∧
                  wsK.take k.toNat = tmpI.take k.toNat ∧
                  (BiPool.At pool sti ⋆ array64 tmp tmpI ⋆ cell64 res cRes0 ⋆
                    array64 cRes0 wsK ⋆
                    MulStaticBg ctx pool arena res hd0 ar outLen n0 alloc ⋆ Eq mR) mk)
              · rintro ⟨wsK, hkle, hwsKLen, htkK, hmk⟩
                fbranch hklt hkge
                · rw [houtNat] at hklt
                  have hkT : k.toNat < tmpI.length := htmpILen.symm ▸ hklt
                  have hkW : k.toNat < wsK.length :=
                    hwsKLen.symm ▸ Nat.lt_of_lt_of_le hklt hgeAlloc
                  obtain ⟨hstK, hmk1⟩ := qp_array64_store_idx (i := k)
                    (v := tmpI[k.toNat]'hkT) hkW (fperm% hmk : (array64 cRes0 wsK ⋆ _) mk)
                  have hk1 := ca_bv_succ_toNat (x := k) (qpb_add1_lt64 hklt houtLt58)
                  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmk)) ?_
                  fsteps_straight; refine wp_ld (qp_array64_load_idx hkT (fperm% hmk)) ?_
                  refine wp_st_idx_var hstK ?_; fsteps_straight
                  exact hBack (k + 1#64) _ (by rw [hk1]; exact fk_sub_dec hklt)
                    ⟨wsK.set k.toNat (tmpI[k.toNat]'hkT), by rw [hk1]; exact Nat.succ_le_of_lt hklt,
                      by simp [hwsKLen],
                      by rw [hk1]; exact qp_mul_take_set_ca hkW hkT htkK, fperm% hmk1⟩
                · rw [houtNat] at hkge
                  have hkEq : k.toNat = outLen := Nat.le_antisymm hkle hkge
                  rw [hkEq, show tmpI.take outLen = tmpI from
                    List.take_of_length_le (Nat.le_of_eq htmpILen)] at htkK
                  unfold MulStaticBg at hmk
                  obtain ⟨hstL, hstD, hstTop, hraw⟩ := qp_mul_copy_raw_ca hwfTmp htmpEq hmulMath.1
                    htmpILen hzILen hwsKLen hgeAlloc hltRes htkK hdenI
                    (BigInt.Denotes.mono hExt1I hndDen) (fperm% hmk)
                  refine wp_st_off_var hstL (wp_st_off_var hstD (wp_st_off_var hstTop ?_))
                  fsteps_straight
                  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
                  refine ⟨sti, zI, (((da * db : Nat) : Int)), _, hwfI, hraw, ?_⟩
                  dsimp only; rw [hmulMath.2]
                  exact qp_bin_can_dispatch hRmR hExt0I harWf (ArenaState.Extends.refl ar) hQ
              · fsteps_straight; exact hJ 0#64 mi ⟨ws0, Nat.zero_le _, hws0L, rfl, hmiC⟩
            · unfold MulInnerBg MulStaticBg at hmi
              obtain ⟨hstC, hstA, hstL, hstD, har'Wf, hExtAr', hraw⟩ :=
                qp_mul_steal_raw_ca harWf htmpLe hmulMath.1 htmpILen hzILen houtLt58 hws0L hltRes
                  hdenI (BigInt.Denotes.mono hExt1I hndDen) (fperm% hmi)
              fsteps_straight; refine wp_st_var hstC (wp_st_off_var hstA
                (wp_st_off_var hstL (wp_st_off_var hstD ?_)))
              fsteps_straight
              refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
              refine ⟨sti, zI, (((da * db : Nat) : Int)), _, hwfI, hraw, ?_⟩
              dsimp only; rw [hmulMath.2]
              exact qp_bin_can_dispatch hRmR hExt0I har'Wf hExtAr' hQ
        · fsteps_straight
          exact hJ 0#64 mk ⟨st1, tmpWs, List.replicate outLen 0, hwf1, PoolState.Extends.refl st1,
            Nat.zero_le _, htmpWsLen, List.length_replicate, htmpZero, fun t ht => by
              rw [list_getD_lt (by rw [List.length_replicate]; exact ht),
                List.getElem_replicate]; rfl, hmk⟩
    · fsteps_straight
      exact hJ 0#64 m2 ⟨tmpInit, Nat.zero_le _, htmpLen, by simp [BigIntListDenotes], hm2B⟩

end

end LeanQbe.T.Examples.Flint.Proofs
