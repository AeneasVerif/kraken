/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.InitScalarHelpers
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic

/-!
# Kissat Initial Scalar Normalization Equivalence (`Kissat.DetReloc.InitScalarBridge`)

Proves `same_placement_scalar_eq`: at any single valid buffer placement `(inPtr, workPtr)` with
`3456 ≤ wInit.length`, executing `kissat_solve_bytes` from `wInit` vs `canonWorkInit ρ wInit`
yields identical `(r, ())`, preserves `cnfBytes`, and produces `kissatScalarBytesEq` post-work
buffers (and identical post-memories & `extractSolverModel` whenever initialization succeeds).

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Det.BoundaryKit LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. Arithmetic, Byte-Slice & O(1) WP Stepping Helpers -/

private theorem take8_ge_none' {bs : List UInt8} {k : Nat} (hk : ¬k < 8) :
    (bs.take 8)[k]? = none :=
  List.getElem?_eq_none (Nat.le_trans (List.length_take_le 8 bs) (Nat.le_of_not_lt hk))

private theorem slot_disj' {q1 q2 k : Nat} (hne : q1 ≠ q2) (hk : k < 8) :
    ¬(8 * q1 ≤ 8 * q2 + k ∧ 8 * q2 + k < 8 * q1 + 8) := by
  rintro ⟨hlo, hhi⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.not_lt.mpr
      (Nat.le_trans (Nat.mul_le_mul_left 8 hlt) (Nat.le_add_right _ k)) hhi
  · exact Nat.not_lt.mpr hlo
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.mul_le_mul_left 8 hgt))

private theorem writeU64Slot_slice_neq {bs : List UInt8} {q₀ q : Nat} (v : BitVec 64)
    (hbs : bs.length = 1152) (hne : q₀ ≠ q) :
    ((writeU64Slot bs (8 * q₀) v).drop (8 * q)).take 8 = (bs.drop (8 * q)).take 8 := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop,
      List.getElem?_drop]
    dsimp only [writeU64Slot]
    by_cases hlt : 8 * q + k < 1152
    · rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx, hbs]; exact hlt),
        List.getElem?_eq_getElem (hbs.symm ▸ hlt), List.getElem_mapIdx]
      simp only [slot_disj' hne hk, ↓reduceIte]
    · rw [List.getElem?_eq_none (by rw [List.length_mapIdx, hbs]; exact Nat.le_of_not_lt hlt),
        List.getElem?_eq_none (by rw [hbs]; exact Nat.le_of_not_lt hlt)]
  · rw [take8_ge_none' hk, take8_ge_none' hk]

private theorem writeU64Slot_slice_self {bs : List UInt8} {q : Nat} (v : BitVec 64)
    (hbs : bs.length = 1152) (hq : 8 * q + 8 ≤ 1152) :
    ((writeU64Slot bs (8 * q) v).drop (8 * q)).take 8 = Int.toBytes 8 v.toInt := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
    dsimp only [writeU64Slot]
    have hlt : 8 * q + k < 1152 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hq
    rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx, hbs]; exact hlt), List.getElem_mapIdx]
    have hc : 8 * q ≤ 8 * q + k ∧ 8 * q + k < 8 * q + 8 :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩
    simp only [hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]; rfl
  · rw [take8_ge_none' hk,
      List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hk)]

private theorem writeU64Slot_slice_eq {bs1 bs2 : List UInt8} {q₀ q : Nat} (v : BitVec 64)
    (hbs1 : bs1.length = 1152) (hbs2 : bs2.length = 1152) (hq0 : 8 * q₀ + 8 ≤ 1152)
    (h12 : (bs1.drop (8 * q)).take 8 = (bs2.drop (8 * q)).take 8) :
    ((writeU64Slot bs1 (8 * q₀) v).drop (8 * q)).take 8 =
      ((writeU64Slot bs2 (8 * q₀) v).drop (8 * q)).take 8 := by
  by_cases heq : q₀ = q
  · subst heq; rw [writeU64Slot_slice_self v hbs1 hq0, writeU64Slot_slice_self v hbs2 hq0]
  · rw [writeU64Slot_slice_neq v hbs1 heq, writeU64Slot_slice_neq v hbs2 heq]; exact h12

private theorem nc40_add136_toNat' {nc : Nat} (hnc_lt : nc < dimacsBound) :
    (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136 := by
  have hnc : nc < 268435456 := hnc_lt
  have hnc64 : nc < 2 ^ 64 := Nat.lt_trans hnc (by decide)
  have hmul64 : nc * 40 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hnc (by decide)) (by decide)
  have hadd64 : nc * 40 + 136 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hnc (by decide)) 136)
      (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc64, Nat.mod_eq_of_lt (by decide : 40 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 136 < 2 ^ 64), Nat.mod_eq_of_lt hmul64,
    Nat.mod_eq_of_lt hadd64]

private theorem add_1152_sub_3456 {n : Nat} (h : 3456 ≤ n) : 1152 + (n - 3456) = n - 2304 :=
  Nat.eq_sub_of_add_eq' (by rw [← Nat.add_assoc]; exact Nat.add_sub_cancel' h)

private theorem isKissatScalarOff_hdr {q k : Nat} (hq : q < 144) (hk : k < 8)
    (hns : q ∉ kissatHdrPtrSlots) : isKissatScalarOff (2304 + 8 * q + k) = true := by
  dsimp only [isKissatScalarOff]
  have hq8k : 8 * q + k < 1152 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.mul_le_mul_left 8 hq)
  have hlo : 2304 ≤ 2304 + 8 * q + k :=
    Nat.le_trans (Nat.le_add_right 2304 (8 * q)) (Nat.le_add_right _ k)
  have hhi : 2304 + 8 * q + k < 3456 := by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hq8k 2304
  have hslot : (2304 + 8 * q + k - 2304) / 8 = q := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt hk, Nat.add_zero]
  simp only [decide_eq_true hlo, decide_eq_true hhi, Bool.and_self, ↓reduceIte, hslot]
  have hnc : kissatHdrPtrSlots.contains q = false := by
    cases hc : kissatHdrPtrSlots.contains q
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hns
  rw [hnc]; rfl

private theorem initArenas_join
    {inPtr hdr_addr max_v adyn dc ec : BitVec 64}
    {d' : KissatDimacs} {cnfBytes bs1_3 bs1 bs2_3 bs2 tail : List UInt8}
    {m1_3 m2_3 : Mem 64} {k : Tup Val [] → Expr Val Cont [.bool]}
    {Q : Post [.bool]} {X : XPost}
    (hfit_h1152 : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    (hbs1_3 : bs1_3.length = 1152) (hbs2_3 : bs2_3.length = 1152)
    (htrue1 : hdrRangeMem hdr_addr bs1 4 140 true = hdrRangeMem hdr_addr bs1_3 4 140 true)
    (htrue2 : hdrRangeMem hdr_addr bs2 4 140 true = hdrRangeMem hdr_addr bs2_3 4 140 true)
    (hscal_bs3 : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1_3.drop (8 * q)).take 8 = (bs2_3.drop (8 * q)).take 8)
    (hmaxv_lt : max_v.toNat < 2 * dimacsBound)
    (hdc_lt : dc.toNat < dimacsBound) (hec_lt : ec.toNat < dimacsBound)
    (hdc_slot : (bs1_3.drop (8 * 56)).take 8 = Int.toBytes 8 dc.toInt)
    (hec_slot : (bs1_3.drop (8 * 113)).take 8 = Int.toBytes 8 ec.toInt)
    (hm1 : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs1_3 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs1 4 140 true) ⋆
      Eq (tail.At (hdr_addr + 1152#64))) m1_3)
    (hm2 : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs2_3 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs2 4 140 true) ⋆
      Eq (tail.At (hdr_addr + 1152#64))) m2_3)
    (hwp1 : wp (Env.ofModule kissatModule (runEnv kissatModule)) Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_arenas"
        (Arg.var hdr_addr, Arg.var hdr_addr, Arg.var max_v, Arg.var adyn, ()) k) m1_3) :
    wp (Env.ofModule kissatModule (runEnv kissatModule)) Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_arenas"
        (Arg.var hdr_addr, Arg.var hdr_addr, Arg.var max_v, Arg.var adyn, ()) k) m2_3 := by
  rw [htrue1] at hm1; rw [htrue2] at hm2
  obtain ⟨m_h1, m_t1, hm1_u, hdj1, hm_h1, hm_t1⟩ := sep_iff.mp (sep_pack_hdr_tail hm1)
  obtain ⟨m_h2, m_t2, hm2_u, hdj2, hm_h2, hm_t2⟩ := sep_iff.mp (sep_pack_hdr_tail hm2)
  obtain ⟨hd1, _, hnon1, hhd1_at⟩ := fullHdr_of_dimacs_range hbs1_3 hfit_h1152 hm_h1
  obtain ⟨hd2, _, hnon2, hhd2_at⟩ := fullHdr_of_dimacs_range hbs2_3 hfit_h1152 hm_h2
  have hnon_eq : ∀ q < 144, q ∉ fullHdrDataPtrQs →
      (hd1.toBytes.drop (8 * q)).take 8 = (hd2.toBytes.drop (8 * q)).take 8 := by
    intro q hq hnotin
    rw [hnon1 q hq hnotin, hnon2 q hq hnotin]
    by_cases hq4 : q < 4
    · simp only [hq4, ↓reduceIte]
    · simp only [hq4, ↓reduceIte]; exact hscal_bs3 q (Nat.le_of_not_lt hq4) hq hnotin
  obtain ⟨hdc_eq, hec_eq, har_eq⟩ := initArenasUpd_eq_of_eq_outside_41 hnon_eq hdr_addr
    max_v.toNat adyn.toNat
  have hd1_dc : hd1.delayed_cap = dc := by
    have hs := hnon1 56 (by decide) (by decide)
    simp only [show ¬(56 < 4) by decide, ↓reduceIte, hdc_slot] at hs
    rw [fullHdrToBytes_eq_wordsToBytes hd1, wordsToBytes_slice
      (by rw [fullHdrWords_length]; decide)] at hs
    exact bv64_of_toBytes_eq' hs
  have hd1_ec : hd1.extend_cap = ec := by
    have hs := hnon1 113 (by decide) (by decide)
    simp only [show ¬(113 < 4) by decide, ↓reduceIte, hec_slot] at hs
    rw [fullHdrToBytes_eq_wordsToBytes hd1, wordsToBytes_slice
      (by rw [fullHdrWords_length]; decide)] at hs
    exact bv64_of_toBytes_eq' hs
  let hd_ar := initArenasUpd hd1 hdr_addr max_v.toNat adyn.toNat
  let R_tail : Mem 64 → Prop := bytes inPtr cnfBytes ⋆ Eq (tail.At (hdr_addr + 1152#64))
  have hwp_ar1 : fullEnv "kissat_init_arenas" [i64, i64, i64, i64] []
      (hdr_addr, hdr_addr, max_v, adyn, ()) m1_3 (fun _ m' => (Eq (hd_ar.At hdr_addr) ⋆ R_tail) m')
      (fun _ _ _ _ => False) :=
    fullEnv_has_init_arenas _ _ _ _
      ⟨hd1, R_tail, hmaxv_lt, hd1_dc ▸ hdc_lt, hd1_ec ▸ hec_lt,
       sep_iff.mpr ⟨m_h1, m_t1, hm1_u, hdj1, hhd1_at, hm_t1⟩, fun _ hm' => hm'⟩
  have hwp_ar2 : fullEnv "kissat_init_arenas" [i64, i64, i64, i64] []
      (hdr_addr, hdr_addr, max_v, adyn, ()) m2_3 (fun _ m' => (Eq (hd_ar.At hdr_addr) ⋆ R_tail) m')
      (fun _ _ _ _ => False) :=
    fullEnv_has_init_arenas _ _ _ _
      ⟨hd2, R_tail, hmaxv_lt, by rw [← hdc_eq, hd1_dc]; exact hdc_lt,
       by rw [← hec_eq, hd1_ec]; exact hec_lt,
       sep_iff.mpr ⟨m_h2, m_t2, hm2_u, hdj2, hhd2_at, hm_t2⟩,
       fun _ hm' => by dsimp only [hd_ar]; rw [har_eq]; exact hm'⟩
  obtain ⟨hm_ar1, f_ar1, hrun_ar1⟩ := detOutcome_spec full_moduleOk rfl fnMem_initArenas hwp_ar1
  obtain ⟨hm_ar2, f_ar2, hrun_ar2⟩ := detOutcome_spec full_moduleOk rfl fnMem_initArenas hwp_ar2
  obtain ⟨_, m_ar1, hdet_ar1⟩ : ∃ r m',
      detOutcome kissatModule Src.Internal.fns[8] (hdr_addr, hdr_addr, max_v, adyn, ()) m1_3 =
        (r, m') := ⟨_, _, rfl⟩
  obtain ⟨_, m_ar2, hdet_ar2⟩ : ∃ r m',
      detOutcome kissatModule Src.Internal.fns[8] (hdr_addr, hdr_addr, max_v, adyn, ()) m2_3 =
        (r, m') := ⟨_, _, rfl⟩
  have hrun_ar1' : interpFn kissatModule f_ar1 Src.Internal.fns[8]
      (hdr_addr, hdr_addr, max_v, adyn, ()) m1_3 = .ok () m_ar1 := by
    simpa [hdet_ar1] using hrun_ar1
  have hrun_ar2' : interpFn kissatModule f_ar2 Src.Internal.fns[8]
      (hdr_addr, hdr_addr, max_v, adyn, ()) m2_3 = .ok () m_ar2 := by
    simpa [hdet_ar2] using hrun_ar2
  rw [hdet_ar1] at hm_ar1; rw [hdet_ar2] at hm_ar2
  have hm_eq : m_ar1 = m_ar2 := by
    change (Eq (hd_ar.At hdr_addr) ⋆ (Eq (cnfBytes.At inPtr) ⋆
        Eq (tail.At (hdr_addr + 1152#64)))) m_ar1 at hm_ar1
    change (Eq (hd_ar.At hdr_addr) ⋆ (Eq (cnfBytes.At inPtr) ⋆
        Eq (tail.At (hdr_addr + 1152#64)))) m_ar2 at hm_ar2
    exact sep_eq_uniq3 (a := hd_ar.At hdr_addr) (b := cnfBytes.At inPtr)
      (c := tail.At (hdr_addr + 1152#64)) (by fperm hm_ar1) (by fperm hm_ar2)
  dsimp only [wp] at hwp1
  obtain ⟨_, _, hcall1, hcont1, _⟩ := hwp1
  have hwp_k := hcont1 () m_ar1 (runEnv_call_extract fnMem_initArenas hrun_ar1' hcall1)
  rw [hm_eq] at hwp_k
  dsimp only [wp]
  exact ⟨fun _ m' => m' = m_ar2, fun _ _ _ _ => False,
    runEnv_call_intro fnMem_initArenas hrun_ar2' rfl,
    fun r _ h => by cases r; subst h; exact hwp_k, fun _ _ _ _ h => nomatch h⟩

private def wpHold (Γ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (b : Tup Val ts → Expr Val Cont rs) (xs : Tup Val ts) (md : Mem 64) : Prop :=
  wp Γ Q X (b xs) md

private theorem wp_group_hold_elim {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {b : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : wp Γ Q X (.group (sig := [ts]) (fun _ => Blocks.cons b .nil) entry) m) :
    wp Γ Q X (entry (wpHold Γ Q X b, ())) m :=
  h (wpHold Γ Q X b, ()) ⟨fun _ _ hw => hw, trivial⟩

private theorem wpHold_arg3_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {b : Tup Val [i64, i64, i64] → Expr Val Cont rs}
    {e₁ e₂ s₁ s₂ d₁ d₂ : Val i64} (h : wpHold Γ Q X b (e₁, s₁, d₁, ()) m)
    (he : e₁ = e₂) (hs : s₁ = s₂) (hd : d₁ = d₂) :
    wpHold Γ Q X b (e₂, s₂, d₂, ()) m := by
  subst he hs hd; exact h

private theorem ite_wp_dc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {P : Prop} [Decidable P] {b : Tup Val [i64] → Expr Val Cont rs} {v₁ v₂ : Val i64}
    (ht : P → wpHold Γ Q X b (v₁, ()) m) (hf : ¬P → wpHold Γ Q X b (v₂, ()) m) :
    wp Γ Q X (b (if P then v₁ else v₂, ())) m := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]; exact ht hP
  · simp only [hP, ↓reduceIte]; exact hf hP

private theorem wp_sext32_64_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (a, ()) } k) m) :
    wp Γ Q X (k (a.val.signExtend 64, ())) m :=
  (LeanQbe.T.wp_let_sext_eq 32 64 (a, ()) k (Γ := Γ) (Q := Q) (X := X) (m := m)).mp h

private theorem wp_shl64_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.shl i64, args := (a, b, ()) } k) m) :
    wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m :=
  (LeanQbe.T.wp_let_shl_eq i64 (a, b, ()) k).mp h

private theorem wp_add64_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k) m) :
    wp Γ Q X (k (a.val + b.val, ())) m :=
  (LeanQbe.T.wp_let_add_eq i64 (a, b, ()) k).mp h

private theorem wp_sub64_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k) m) :
    wp Γ Q X (k (a.val - b.val, ())) m :=
  (LeanQbe.T.wp_let_sub_eq i64 (a, b, ()) k).mp h

private theorem wp_mul64_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k) m) :
    wp Γ Q X (k (a.val * b.val, ())) m :=
  (LeanQbe.T.wp_let_mul_eq i64 (a, b, ()) k).mp h

private theorem wp_ult64_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hm : Ty.bool = i64.mask} {a b : Arg Val i64}
    {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (h : wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool hm, args := (a, b, ()) } k)
      m) :
    wp Γ Q X (k (a.val.ult b.val, ())) m := by
  rw [LeanQbe.T.wp_let_cmp_eq] at h
  dsimp only [Ty.hasFloat, liftCmp] at h; rwa [evalBits_ult_eq] at h

private theorem wp_ugt64_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hm : Ty.bool = i64.mask} {a b : Arg Val i64}
    {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (h : wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool hm, args := (a, b, ()) } k)
      m) :
    wp Γ Q X (k (b.val.ult a.val, ())) m := by
  rw [LeanQbe.T.wp_let_cmp_eq] at h
  dsimp only [Ty.hasFloat, liftCmp] at h; rwa [evalBits_ugt_eq] at h

private theorem wp_uge64_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hm : Ty.bool = i64.mask} {a b : Arg Val i64}
    {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (h : wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool hm, args := (a, b, ()) } k)
      m) :
    wp Γ Q X (k (b.val.ule a.val, ())) m := by
  rw [LeanQbe.T.wp_let_cmp_eq] at h
  dsimp only [Ty.hasFloat, liftCmp] at h; rwa [evalBits_uge_eq] at h

private theorem wp_load_det_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {a : Arg Val i64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (hld : loadVal m t a.val = some v) (h : wp Γ Q X (.load t a k) m) :
    wp Γ Q X (k v) m := by
  obtain ⟨v', hv', hk⟩ :=
    (LeanQbe.T.wp_load (Γ := Γ) (Q := Q) (X := X) (m := m) (t := t) (a := a) (k := k)).mp h
  rw [hld, Option.some.injEq] at hv'; exact hv' ▸ hk

private theorem wp_store_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {v : Arg Val t} {a : Arg Val i64} {k : Expr Val Cont rs}
    (h : wp Γ Q X (.store v a k) m) :
    wp Γ Q X k (storeMem m t a.val v.val) :=
  ((LeanQbe.T.wp_store (Γ := Γ) (Q := Q) (X := X) (m := m) (t := t) (v := v) (a := a)
    (k := k)).mp h).2

private theorem wp_jnz_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (h : wp Γ Q X (.jnz c t e) m) :
    (c.val = true → wp Γ Q X t m) ∧ (c.val = false → wp Γ Q X e m) :=
  (LeanQbe.T.wp_jnz (Γ := Γ) (Q := Q) (X := X) (m := m) (c := c) (t := t) (e := e)).mp h

private theorem wp_jump_fwd {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J : Cont ts} {args : Tup (Arg Val) ts}
    (h : wp Γ Q X (.jump J args) m) : J (vals args) m :=
  h

private theorem wp_call_det_fwd {fn : Fn} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m m0 : Mem 64} {args : Tup (Arg Val) fn.as} {r0 : Tup Val fn.rs}
    {k : Tup Val fn.rs → Expr Val Cont rs}
    (hfn : fn ∈ kissatModule.fns)
    (h : wp (Env.ofModule kissatModule (runEnv kissatModule)) Q X (.call fn.name args k) m)
    (hrun : ∃ f0, interpFn kissatModule f0 fn (vals args) m = .ok r0 m0) :
    wp (Env.ofModule kissatModule (runEnv kissatModule)) Q X (k r0) m0 := by
  obtain ⟨_, hrun⟩ := hrun
  obtain ⟨_, _, hcall, hcont, _⟩ := h
  exact hcont r0 m0 (runEnv_call_extract hfn hrun hcall)

private theorem runEnv_call_step {fn : Fn} {rs : List Ty} {Q : Post rs}
    {m m0 : Mem 64} {args : Tup Val fn.as} {r0 : Tup Val fn.rs}
    {k : Tup Val fn.rs → Expr Val Cont rs}
    (hfn : fn ∈ kissatModule.fns)
    (hrun : ∃ f0, interpFn kissatModule f0 fn args m = .ok r0 m0)
    (hk : wp (Env.ofModule kissatModule (runEnv kissatModule)) Q (fun _ _ _ _ => False)
      (k r0) m0) :
    ∃ P E, (Env.ofModule kissatModule (runEnv kissatModule)) fn.name fn.as fn.rs args m P E ∧
      (∀ r m', P r m' → wp (Env.ofModule kissatModule (runEnv kissatModule)) Q
        (fun _ _ _ _ => False) (k r) m') ∧
      (∀ g cs xs m', E g cs xs m' → False) :=
  let ⟨_, hrun⟩ := hrun
  ⟨fun r m' => r = r0 ∧ m' = m0, fun _ _ _ _ => False,
   runEnv_call_intro hfn hrun ⟨rfl, rfl⟩,
   fun _ _ ⟨hr, hm⟩ => hr ▸ hm ▸ hk, fun _ _ _ _ h => h⟩

private theorem wp_step_oom_lt8192 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {rem : BitVec 64} {hm : Ty.bool = i64.mask} {t e : Expr Val Cont rs}
    (hlt : ¬ 8192 ≤ rem.toNat)
    (h : wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool hm,
               args := (Arg.var rem, Arg.imm 8192#64, ()) }
        fun p => .jnz (Arg.var p.1) t e) m) :
    wp Γ Q X e m :=
  (wp_jnz_fwd (wp_uge64_fwd h)).2 (by dsimp only [Arg.val, BitVec.ule]; exact decide_eq_false hlt)

private theorem wp_rem2_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val [i64, i64, i64] → Expr Val Cont rs}
    {hm1 hm2 : Ty.bool = i64.mask}
    {rem dc ext_cap sc_in dn_in nc_bv ec sc dn : BitVec 64} {t_oom : Expr Val Cont rs}
    (hnoom : ¬(rem.ult (dn_in + nc_bv * 40#64 + 136#64) = true ∧ 8192 ≤ rem.toNat))
    (hec_t : rem.ult (dn_in + nc_bv * 40#64 + 136#64) = true → 0#64 = ec)
    (hsc_t : rem.ult (dn_in + nc_bv * 40#64 + 136#64) = true → 0#64 = sc)
    (hdn_t : rem.ult (dn_in + nc_bv * 40#64 + 136#64) = true → dc * 12#64 = dn)
    (hec_f : rem.ult (dn_in + nc_bv * 40#64 + 136#64) = false → ext_cap = ec)
    (hsc_f : rem.ult (dn_in + nc_bv * 40#64 + 136#64) = false → sc_in = sc)
    (hdn_f : rem.ult (dn_in + nc_bv * 40#64 + 136#64) = false → dn_in = dn)
    (h : wp Γ Q X
      (.group (sig := [[i64, i64, i64]])
        (fun _ => Blocks.cons
          (fun p => .jump (wpHold Γ Q X b) (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ()))
          .nil)
        fun Js =>
          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var nc_bv, Arg.imm 40#64, ()) } fun p1 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var dn_in, Arg.var p1.1, ()) } fun p2 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.1, Arg.imm 136#64, ()) } fun p3 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool hm1,
                  args := (Arg.var rem, Arg.var p3.1, ()) } fun p4 =>
          .jnz (Arg.var p4.1)
            (.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool hm2,
                     args := (Arg.var rem, Arg.imm 8192#64, ()) } fun p5 =>
             .jnz (Arg.var p5.1) t_oom
               (.jump Js.1 (Arg.imm 0#64, Arg.imm 0#64, Arg.var (dc * 12#64), ())))
            (.jump Js.1 (Arg.var ext_cap, Arg.var sc_in, Arg.var dn_in, ()))) m) :
    wpHold Γ Q X b (ec, sc, dn, ()) m := by
  have hi := wp_jnz_fwd (wp_ult64_fwd (wp_add64_fwd (wp_add64_fwd (wp_mul64_fwd
    (wp_group_join_elim h)))))
  dsimp only [Arg.val] at hi
  by_cases h2 : rem.ult (dn_in + nc_bv * 40#64 + 136#64) = true
  · have hi' := wp_jump_fwd (wp_step_oom_lt8192 (fun h8 => hnoom ⟨h2, h8⟩) (hi.1 h2))
    exact wpHold_arg3_eq (wp_jump_fwd hi') (hec_t h2) (hsc_t h2) (hdn_t h2)
  · have h2f := Bool.eq_false_iff.mpr h2
    have hi' := wp_jump_fwd (hi.2 h2f)
    exact wpHold_arg3_eq (wp_jump_fwd hi') (hec_f h2f) (hsc_f h2f) (hdn_f h2f)

private def initStateTailExpr (hdr_addr mv max_v fuel adyn : BitVec 64) :
    Expr Val Cont [.bool] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_arenas"
    (Arg.var hdr_addr, Arg.var hdr_addr, Arg.var max_v, Arg.var adyn, ()) fun _ =>
  Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_header"
    (Arg.var hdr_addr, Arg.var mv, Arg.var max_v, Arg.var fuel, ()) fun _ =>
  Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part1" (Arg.var hdr_addr, ()) fun _ =>
  Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part2" (Arg.var hdr_addr, ()) fun _ =>
  Expr.ret (Arg.imm true, ())

private def initRem (avail max_v : BitVec 64) : BitVec 64 :=
  avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)

private def initDc (rem : BitVec 64) : BitVec 64 :=
  if 524288 ≤ rem.toNat then 4096#64 else 8#64

private def initDyn (rem ext_cap scr_cap : BitVec 64) : BitVec 64 :=
  initDc rem * 12#64 + ext_cap <<< 2 + scr_cap <<< 2

private def initBRem1 (rem ext_cap scr_cap : BitVec 64) (nc : Nat) : Bool :=
  rem.ult (initDyn rem ext_cap scr_cap + BitVec.ofNat 64 nc * 40#64 + 136#64)

private def initBScr (scr_cap : BitVec 64) : Bool :=
  (8388608#64).ult scr_cap

private def initSc1 (scr_cap : BitVec 64) : BitVec 64 :=
  if initBScr scr_cap then 8388608#64 else scr_cap

private def initDn1 (rem ext_cap scr_cap : BitVec 64) : BitVec 64 :=
  if initBScr scr_cap then (initDc rem * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2
  else initDyn rem ext_cap scr_cap

private def initBRem2 (rem ext_cap scr_cap : BitVec 64) (nc : Nat) : Bool :=
  rem.ult (initDn1 rem ext_cap scr_cap + BitVec.ofNat 64 nc * 40#64 + 136#64)

private def initEc (rem ext_cap scr_cap : BitVec 64) (nc : Nat) : BitVec 64 :=
  if initBRem1 rem ext_cap scr_cap nc then
    (if initBRem2 rem ext_cap scr_cap nc then 0#64 else ext_cap)
  else ext_cap

private def initSc (rem ext_cap scr_cap : BitVec 64) (nc : Nat) : BitVec 64 :=
  if initBRem1 rem ext_cap scr_cap nc then
    (if initBRem2 rem ext_cap scr_cap nc then 0#64 else initSc1 scr_cap)
  else scr_cap

private def initDn (rem ext_cap scr_cap : BitVec 64) (nc : Nat) : BitVec 64 :=
  if initBRem1 rem ext_cap scr_cap nc then
    (if initBRem2 rem ext_cap scr_cap nc then initDc rem * 12#64 else initDn1 rem ext_cap scr_cap)
  else initDyn rem ext_cap scr_cap

private def InitOomCond (avail max_v ext_cap scr_cap : BitVec 64) (nc : Nat) : Prop :=
  let rem := initRem avail max_v
  initBRem1 rem ext_cap scr_cap nc = true ∧
  initBRem2 rem ext_cap scr_cap nc = true ∧
  8192 ≤ rem.toNat

private structure InitPrefixRuns
    (inPtr cnf_end hdr_addr avail f0 max_v ext_cap scr_cap : BitVec 64)
    (mv nc : Nat) (mTail m_post : Mem 64) : Prop where
  ph : ∃ f, interpFn kissatModule f Src.Dimacs.fns[5] (inPtr, cnf_end, hdr_addr, ())
    mTail = .ok (true, ()) m_post
  ld_mv : loadVal m_post i64 hdr_addr = some (BitVec.ofNat 64 mv)
  ld_nc : loadVal m_post i64 (hdr_addr + 8#64) = some (BitVec.ofNat 64 nc)
  fb : ∃ f, interpFn kissatModule f Src.Internal.fns[2] (BitVec.ofNat 64 mv, ())
    m_post = .ok (f0, ()) m_post
  f1_f : avail.ult f0 = false
  f2_f : (avail - f0).ult (BitVec.ofNat 64 nc * 40#64 + 136#64) = false
  mv_run : ∃ f, interpFn kissatModule f Src.Internal.fns[5]
    (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ()) m_post = .ok (max_v, ()) m_post
  fm_run : ∃ f, interpFn kissatModule f Src.Internal.fns[2] (max_v, ())
    m_post = .ok (BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ()) m_post
  ex_run : ∃ f, interpFn kissatModule f Src.Internal.fns[6]
    (initRem avail max_v, ()) m_post = .ok (ext_cap, ()) m_post
  sc_run : ∃ f, interpFn kissatModule f Src.Internal.fns[7]
    (initRem avail max_v, ()) m_post = .ok (scr_cap, ()) m_post

/-! ## 2. Unified Goal-Side WP Intro & Forward Tail Extraction for `kissat_init_state_impl` -/

private theorem initStateImpl_wp_intro
    {inPtr cnf_end hdr_addr avail fuel f0 max_v ext_cap scr_cap : BitVec 64}
    {mv nc : Nat} {mTail m_post : Mem 64} {Q : Post [.bool]}
    (hr : InitPrefixRuns inPtr cnf_end hdr_addr avail f0 max_v ext_cap scr_cap mv nc mTail m_post)
    (hoom : InitOomCond avail max_v ext_cap scr_cap nc →
      storeOk m_post i64 (hdr_addr + 760#64) ∧
      Q (false, ()) (storeMem m_post i64 (hdr_addr + 760#64) 1#64))
    (hcont : let rem := initRem avail max_v
      let m1 := storeMem m_post i64 (hdr_addr + BitVec.ofNat 64 (8 * 56)) (initDc rem)
      let m2 := storeMem m1 i64 (hdr_addr + BitVec.ofNat 64 (8 * 113))
        (initEc rem ext_cap scr_cap nc)
      let m3 := storeMem m2 i64 (hdr_addr + BitVec.ofNat 64 (8 * 116))
        (initSc rem ext_cap scr_cap nc)
      ¬InitOomCond avail max_v ext_cap scr_cap nc →
        storeOk m_post i64 (hdr_addr + BitVec.ofNat 64 (8 * 56)) ∧
        storeOk m1 i64 (hdr_addr + BitVec.ofNat 64 (8 * 113)) ∧
        storeOk m2 i64 (hdr_addr + BitVec.ofNat 64 (8 * 116)) ∧
        wp (Env.ofModule kissatModule (runEnv kissatModule)) Q (fun _ _ _ _ => False)
          (initStateTailExpr hdr_addr (BitVec.ofNat 64 mv) max_v fuel
            (rem - initDn rem ext_cap scr_cap nc)) m3) :
    Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_state_impl_body
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) mTail Q (fun _ _ _ _ => False) := by
  let rem := initRem avail max_v
  dsimp only [Func.wp, Src.Internal.kissat_init_state_impl_body]
  fsteps_straight
  refine runEnv_call_step fnMem_parseHeader hr.ph ?_
  fguard
  refine ⟨BitVec.ofNat 64 mv, hr.ld_mv, ?_⟩
  fsteps_straight
  refine ⟨BitVec.ofNat 64 nc, hr.ld_nc, ?_⟩
  fsteps_straight
  refine runEnv_call_step fnMem_fixedBytes hr.fb ?_
  fsteps_straight
  refine jnz_false hr.f1_f ?_
  fsteps_straight
  refine jnz_false hr.f2_f ?_
  fsteps_straight
  refine runEnv_call_step fnMem_calcMaxVars hr.mv_run ?_
  fsteps_straight
  refine runEnv_call_step fnMem_fixedBytes hr.fm_run ?_
  fsteps_straight
  refine wp_join_group (ts := [i64]) (fun xs md => xs = (initDc rem, ()) ∧ md = m_post) ?_ ?_
  · rintro _ ⟨dc', ⟨⟩⟩ md ⟨hxs, hmd⟩
    rw [hmd]
    have hdc' : dc' = initDc rem := congrArg Prod.fst hxs
    subst hdc'
    rw [Blocks.get_here]; dsimp only
    fsteps_straight
    refine runEnv_call_step fnMem_calcExtendCap hr.ex_run ?_
    fsteps_straight
    refine runEnv_call_step fnMem_calcScratchCap hr.sc_run ?_
    fsteps_straight
    refine wp_join_group (ts := [i64, i64, i64])
      (fun xs md => ¬InitOomCond avail max_v ext_cap scr_cap nc ∧
        xs = (initEc rem ext_cap scr_cap nc, initSc rem ext_cap scr_cap nc,
          initDn rem ext_cap scr_cap nc, ()) ∧ md = m_post) ?_ ?_
    · rintro _ xs md ⟨hnoom, rfl, hmd⟩
      rw [hmd, Blocks.get_here]; dsimp only
      obtain ⟨h2_1, h2_2, h2_3, htail⟩ := hcont hnoom
      fsteps_straight; refine ⟨h2_1, ?_⟩
      fsteps_straight; refine ⟨h2_2, ?_⟩
      fsteps_straight; refine ⟨h2_3, ?_⟩
      fsteps_straight; exact htail
    · intro J_out hJ_out
      fsteps_straight
      by_cases h1 : initBRem1 rem ext_cap scr_cap nc = true
      · refine jnz_true h1 ?_
        fsteps_straight
        refine wp_join_group (ts := [i64, i64])
          (fun xs md => xs = (initSc1 scr_cap, initDn1 rem ext_cap scr_cap, ()) ∧ md = m_post)
          ?_ ?_
        · rintro _ ⟨_, _, ⟨⟩⟩ md ⟨hxs3, hmd⟩
          rw [hmd]; cases hxs3; rw [Blocks.get_here]; dsimp only
          fsteps_straight
          refine wp_join_group (ts := [i64, i64, i64])
            (fun xs md => ¬InitOomCond avail max_v ext_cap scr_cap nc ∧
              xs = (initEc rem ext_cap scr_cap nc, initSc rem ext_cap scr_cap nc,
                initDn rem ext_cap scr_cap nc, ()) ∧ md = m_post) ?_ ?_
          · rintro _ ⟨_, _, _, ⟨⟩⟩ md ⟨hnoom, hxs4, hmd⟩
            rw [hmd]; cases hxs4; rw [Blocks.get_here]; dsimp only
            fsteps_straight
            exact hJ_out (initEc rem ext_cap scr_cap nc, initSc rem ext_cap scr_cap nc,
              initDn rem ext_cap scr_cap nc, ()) _ ⟨hnoom, rfl, rfl⟩
          · intro J_in hJ_in
            fsteps_straight
            by_cases h2 : initBRem2 rem ext_cap scr_cap nc = true
            · refine jnz_true h2 ?_
              by_cases h8 : 8192 ≤ rem.toNat
              · have hu8 : ((8191#64).ult rem) = true := by
                  dsimp only [BitVec.ult]; rw [decide_eq_true_eq]
                  exact Nat.lt_of_lt_of_le (by decide : (8191#64 : BitVec 64).toNat < 8192) h8
                fsteps_straight; refine jnz_true hu8 ?_; fsteps_straight
                exact hoom ⟨h1, h2, h8⟩
              · have hu8 : ((8191#64).ult rem) = false := by
                  dsimp only [BitVec.ult]; rw [decide_eq_false_iff_not]; exact fun h => h8 h
                fsteps_straight; refine jnz_false hu8 ?_; fsteps_straight
                exact hJ_in (0#64, 0#64, initDc rem * 12#64, ()) _
                  ⟨fun h => h8 h.2.2,
                   by simp only [initEc, initSc, initDn, h1, h2, ↓reduceIte], rfl⟩
            · have h2f := Bool.eq_false_iff.mpr h2
              refine jnz_false h2f ?_; fsteps_straight
              exact hJ_in (ext_cap, initSc1 scr_cap, initDn1 rem ext_cap scr_cap, ()) _
                ⟨fun h => h2 h.2.1,
                 by simp only [initEc, initSc, initDn, h1, h2f, Bool.false_eq_true, ↓reduceIte],
                 rfl⟩
        · intro J_mid hJ_mid
          fsteps_straight
          by_cases h3 : initBScr scr_cap = true
          · refine jnz_true h3 ?_; fsteps_straight
            exact hJ_mid
              (8388608#64, (initDc rem * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2, ()) _
              ⟨by simp only [initSc1, initDn1, h3, ↓reduceIte], rfl⟩
          · have h3f := Bool.eq_false_iff.mpr h3
            refine jnz_false h3f ?_; fsteps_straight
            exact hJ_mid (scr_cap, initDyn rem ext_cap scr_cap, ()) _
              ⟨by simp only [initSc1, initDn1, h3f, Bool.false_eq_true, ↓reduceIte], rfl⟩
      · have h1f := Bool.eq_false_iff.mpr h1
        refine jnz_false h1f ?_; fsteps_straight
        exact hJ_out (ext_cap, scr_cap, initDyn rem ext_cap scr_cap, ()) _
          ⟨fun h => h1 h.1,
           by simp only [initEc, initSc, initDn, h1f, Bool.false_eq_true, ↓reduceIte], rfl⟩
  · intro J_dc hJ_dc
    fguard_split h524, h524f =>
      exact hJ_dc (4096#64, ()) _
        ⟨by simp only [initDc, show 524288 ≤ rem.toNat from h524, ↓reduceIte], rfl⟩
    fsteps_straight
    exact hJ_dc (8#64, ()) _
      ⟨by simp only [initDc, show ¬ 524288 ≤ rem.toNat from Nat.not_le.mpr h524f, ↓reduceIte], rfl⟩

private theorem initStateImpl_wp_extract_tail
    {inPtr cnf_end hdr_addr avail fuel f0 max_v ext_cap scr_cap : BitVec 64}
    {mv nc : Nat} {mTail m_post : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hr : InitPrefixRuns inPtr cnf_end hdr_addr avail f0 max_v ext_cap scr_cap mv nc mTail m_post)
    (hnoom : ¬InitOomCond avail max_v ext_cap scr_cap nc)
    (hwp : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_state_impl_body
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) mTail Q X) :
    let rem := initRem avail max_v
    let m1 := storeMem m_post i64 (hdr_addr + BitVec.ofNat 64 (8 * 56)) (initDc rem)
    let m2 := storeMem m1 i64 (hdr_addr + BitVec.ofNat 64 (8 * 113))
      (initEc rem ext_cap scr_cap nc)
    let m3 := storeMem m2 i64 (hdr_addr + BitVec.ofNat 64 (8 * 116))
      (initSc rem ext_cap scr_cap nc)
    wp (Env.ofModule kissatModule (runEnv kissatModule)) Q X
      (initStateTailExpr hdr_addr (BitVec.ofNat 64 mv) max_v fuel
        (rem - initDn rem ext_cap scr_cap nc)) m3 := by
  let rem := initRem avail max_v
  dsimp only [Func.wp, Src.Internal.kissat_init_state_impl_body] at hwp
  have h1 := wp_load_det_fwd (v := BitVec.ofNat 64 mv) hr.ld_mv
    ((wp_jnz_fwd (wp_call_det_fwd fnMem_parseHeader hwp hr.ph)).1 rfl)
  clear hwp
  have h2 := wp_load_det_fwd (v := BitVec.ofNat 64 nc) hr.ld_nc (wp_add64_fwd h1)
  clear h1
  have h3 := (wp_jnz_fwd (wp_ult64_fwd (wp_call_det_fwd fnMem_fixedBytes h2 hr.fb))).2 hr.f1_f
  clear h2
  have h4 := (wp_jnz_fwd (wp_ult64_fwd (wp_add64_fwd (wp_mul64_fwd (wp_sub64_fwd h3))))).2 hr.f2_f
  clear h3
  have h5 := wp_jnz_fwd (wp_uge64_fwd (wp_group_hold_elim (wp_sub64_fwd
    (wp_call_det_fwd fnMem_fixedBytes (wp_call_det_fwd fnMem_calcMaxVars h4 hr.mv_run) hr.fm_run))))
  clear h4; dsimp only [Arg.val] at h5
  have h6 := ite_wp_dc (P := 524288 ≤ rem.toNat) (v₁ := 4096#64) (v₂ := 8#64)
    (fun h524 => wp_jump_fwd (h5.1 (by dsimp only [BitVec.ule]; exact decide_eq_true h524)))
    (fun h524 => wp_jump_fwd (h5.2 (by dsimp only [BitVec.ule]; exact decide_eq_false h524)))
  clear h5
  have hdc_eq : initDc rem = if 524288 ≤ rem.toNat then 4096#64 else 8#64 := rfl
  rw [← hdc_eq] at h6
  have h7 := wp_jnz_fwd (wp_ult64_fwd (wp_add64_fwd (wp_add64_fwd (wp_mul64_fwd
    (wp_group_hold_elim (wp_add64_fwd (wp_shl64_fwd (wp_sext32_64_fwd
      (wp_add64_fwd (wp_shl64_fwd (wp_sext32_64_fwd
        (wp_call_det_fwd fnMem_calcScratchCap
          (wp_call_det_fwd fnMem_calcExtendCap (wp_mul64_fwd h6) hr.ex_run) hr.sc_run))))))))))))
  clear h6; dsimp only [Arg.val] at h7
  let tailBody : Tup Val [i64, i64, i64] → Expr Val Cont [.bool] := fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var hdr_addr, Arg.imm 448#64, ()) } fun p1 =>
    Expr.store (t := i64) (Arg.var (initDc rem)) (Arg.var p1.1)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hdr_addr, Arg.imm 904#64, ()) } fun p2 =>
      Expr.store (t := i64) (Arg.var p.1) (Arg.var p2.1)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hdr_addr, Arg.imm 928#64, ()) } fun p3 =>
        Expr.store (t := i64) (Arg.var p.2.1) (Arg.var p3.1)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.sub i64,
              args := (Arg.var rem, Arg.var p.2.2.1, ()) } fun p4 =>
          initStateTailExpr hdr_addr (BitVec.ofNat 64 mv) max_v fuel p4.1)))
  have hwp_ec : wpHold (Env.ofModule kissatModule (runEnv kissatModule)) Q X tailBody
      (initEc rem ext_cap scr_cap nc, initSc rem ext_cap scr_cap nc,
        initDn rem ext_cap scr_cap nc, ()) m_post := by
    by_cases h1 : initBRem1 rem ext_cap scr_cap nc = true
    · have hm := wp_jnz_fwd (wp_ugt64_fwd (wp_group_join_elim (h7.1 h1)))
      dsimp only [Arg.val] at hm
      by_cases h3 : initBScr scr_cap = true
      · have hm1 := wp_add64_fwd (wp_shl64_fwd (wp_sext32_64_fwd
          (wp_add64_fwd (wp_shl64_fwd (wp_sext32_64_fwd (hm.1 h3))))))
        have hdn_t : (initDc rem * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2 =
            initDn1 rem ext_cap scr_cap := by simp only [initDn1, h3, ↓reduceIte]
        have hbr2' : rem.ult (((initDc rem * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2) +
            BitVec.ofNat 64 nc * 40#64 + 136#64) = initBRem2 rem ext_cap scr_cap nc := by
          rw [hdn_t]; rfl
        exact wp_rem2_fwd (dc := initDc rem) (ext_cap := ext_cap) (sc_in := 8388608#64)
          (dn_in := (initDc rem * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2)
          (fun h => hnoom ⟨h1, hbr2' ▸ h.1, h.2⟩)
          (fun h2 => by simp only [initEc, h1, hbr2' ▸ h2, ↓reduceIte])
          (fun h2 => by simp only [initSc, h1, hbr2' ▸ h2, ↓reduceIte])
          (fun h2 => by simp only [initDn, h1, hbr2' ▸ h2, ↓reduceIte])
          (fun h2 => by simp only [initEc, h1, hbr2' ▸ h2, Bool.false_eq_true, ↓reduceIte])
          (fun h2 => by simp only [initSc, initSc1, h1, h3, hbr2' ▸ h2, Bool.false_eq_true,
                        ↓reduceIte])
          (fun h2 => by rw [hdn_t]; simp only [initDn, h1, hbr2' ▸ h2, Bool.false_eq_true,
                        ↓reduceIte])
          hm1
      · have h3f := Bool.eq_false_iff.mpr h3
        have hdn_f : initDyn rem ext_cap scr_cap = initDn1 rem ext_cap scr_cap := by
          simp only [initDn1, h3f, Bool.false_eq_true, ↓reduceIte]
        have hbr2' : rem.ult (initDyn rem ext_cap scr_cap + BitVec.ofNat 64 nc * 40#64 + 136#64) =
            initBRem2 rem ext_cap scr_cap nc := by rw [hdn_f]; rfl
        exact wp_rem2_fwd (dc := initDc rem) (ext_cap := ext_cap) (sc_in := scr_cap)
          (dn_in := initDyn rem ext_cap scr_cap)
          (fun h => hnoom ⟨h1, hbr2' ▸ h.1, h.2⟩)
          (fun h2 => by simp only [initEc, h1, hbr2' ▸ h2, ↓reduceIte])
          (fun h2 => by simp only [initSc, h1, hbr2' ▸ h2, ↓reduceIte])
          (fun h2 => by simp only [initDn, h1, hbr2' ▸ h2, ↓reduceIte])
          (fun h2 => by simp only [initEc, h1, hbr2' ▸ h2, Bool.false_eq_true, ↓reduceIte])
          (fun h2 => by simp only [initSc, initSc1, h1, h3f, hbr2' ▸ h2, Bool.false_eq_true,
                        ↓reduceIte])
          (fun h2 => by rw [hdn_f]; simp only [initDn, h1, hbr2' ▸ h2, Bool.false_eq_true,
                        ↓reduceIte])
          (hm.2 h3f)
    · have h1f := Bool.eq_false_iff.mpr h1
      exact wpHold_arg3_eq (h7.2 h1f)
        (by simp only [initEc, h1f, Bool.false_eq_true, ↓reduceIte]; rfl)
        (by simp only [initSc, h1f, Bool.false_eq_true, ↓reduceIte]; rfl)
        (by simp only [initDn, initDyn, h1f, Bool.false_eq_true, ↓reduceIte]; rfl)
  dsimp only [wpHold, tailBody] at hwp_ec
  exact wp_sub64_fwd (wp_store_fwd (wp_add64_fwd (wp_store_fwd (wp_add64_fwd
    (wp_store_fwd (wp_add64_fwd hwp_ec))))))

/-! ## 3. Pure Setup, 3-Store Frame, OOM & Succeed Lockstep -/

private theorem initStateImpl_pure_setup
    {avail f0 : BitVec 64} {mv nc : Nat}
    (hmv_lt : mv < dimacsBound) (hnc_lt : nc < dimacsBound)
    (hmv_bv : (BitVec.ofNat 64 mv).toNat = mv) (hnc_bv : (BitVec.ofNat 64 nc).toNat = nc)
    (hf0_nat : f0.toNat = Spec.Internal.fullFixedBytes mv)
    (hge_tot : Spec.Internal.fullFixedBytes mv + nc * 40 + 136 ≤ avail.toNat) :
    ∃ (max_v ext_cap scr_cap : BitVec 64) (f_mv f_fm f_ex f_sc : Nat),
      let fmax := BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)
      let rem := avail - fmax
      interpFn kissatModule f_mv Src.Internal.fns[5]
        (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ()) ∅ = .ok (max_v, ()) ∅ ∧
      interpFn kissatModule f_fm Src.Internal.fns[2] (max_v, ()) ∅ = .ok (fmax, ()) ∅ ∧
      interpFn kissatModule f_ex Src.Internal.fns[6] (rem, ()) ∅ = .ok (ext_cap, ()) ∅ ∧
      interpFn kissatModule f_sc Src.Internal.fns[7] (rem, ()) ∅ = .ok (scr_cap, ()) ∅ ∧
      max_v.toNat < 2 * dimacsBound ∧ ext_cap.toNat ≤ 4194304 := by
  have hwp_maxv : fullEnv "kissat_calc_max_vars" [i64, i64, i64, i64] [i64]
      (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ()) ∅
      (fun r m' => m' = ∅ ∧ mv ≤ r.1.toNat ∧ r.1.toNat < 2 * dimacsBound ∧
        Spec.Internal.fullFixedBytes r.1.toNat + nc * 40 + 136 ≤ avail.toNat)
      (fun _ _ _ _ => False) :=
    fullEnv_has_calc_max_vars _ _ _ _
      ⟨hmv_bv.symm ▸ hmv_lt, hnc_bv.symm ▸ hnc_lt,
       hmv_bv.symm ▸ hf0_nat, by rw [hnc_bv, hf0_nat]; exact hge_tot,
       fun r h1 h2 h3 => ⟨rfl, hmv_bv ▸ h1, h2, hnc_bv ▸ h3⟩⟩
  obtain ⟨⟨hm_mv0, _, hmaxv_lt, _⟩, f_mv, hrun_mv0⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_calcMaxVars hwp_maxv
  obtain ⟨max_v, hm_mv_det⟩ : ∃ max_v,
      detOutcome kissatModule Src.Internal.fns[5]
        (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ()) ∅ = ((max_v, ()), ∅) :=
    ⟨_, Prod.ext rfl hm_mv0⟩
  have hrun_mv0' : interpFn kissatModule f_mv Src.Internal.fns[5]
      (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ()) ∅ = .ok (max_v, ()) ∅ := by
    simpa [hm_mv_det] using hrun_mv0
  rw [hm_mv_det] at hmaxv_lt; dsimp only at hmaxv_lt
  have hwp_fmax : fullEnv "kissat_fixed_bytes" [i64] [i64] (max_v, ()) ∅
      (fun r m' => r = (BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ()) ∧
        m' = ∅) (fun _ _ _ _ => False) :=
    fullEnv_has_fixed_bytes _ _ _ _ ⟨hmaxv_lt, rfl, rfl⟩
  obtain ⟨⟨hr_fm, hm_fm⟩, f_fm, hrun_fm0⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_fixedBytes hwp_fmax
  rw [hr_fm, hm_fm] at hrun_fm0
  let rem := avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)
  have hwp_ext : fullEnv "kissat_calc_extend_cap" [i64] [i64] (rem, ()) ∅
      (fun r m' => m' = ∅ ∧ r.1.toNat ≤ 4194304) (fun _ _ _ _ => False) :=
    fullEnv_has_calc_extend_cap _ _ _ _ fun _ h1 _ _ => ⟨rfl, h1⟩
  obtain ⟨⟨hm_ex0, hec_bnd⟩, f_ex, hrun_ex0⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_calcExtendCap hwp_ext
  obtain ⟨ext_cap, hm_ex_det⟩ : ∃ ext_cap,
      detOutcome kissatModule Src.Internal.fns[6] (rem, ()) ∅ = ((ext_cap, ()), ∅) :=
    ⟨_, Prod.ext rfl hm_ex0⟩
  have hrun_ex0' : interpFn kissatModule f_ex Src.Internal.fns[6] (rem, ()) ∅ =
      .ok (ext_cap, ()) ∅ := by simpa [hm_ex_det] using hrun_ex0
  rw [hm_ex_det] at hec_bnd
  have hwp_scr : fullEnv "kissat_calc_scratch_cap" [i64] [i64] (rem, ()) ∅
      (fun _ m' => m' = ∅) (fun _ _ _ _ => False) :=
    fullEnv_has_calc_scratch_cap _ _ _ _ fun _ _ _ _ => rfl
  obtain ⟨hm_sc0, f_sc, hrun_sc0⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_calcScratchCap hwp_scr
  obtain ⟨scr_cap, hm_sc_det⟩ : ∃ scr_cap,
      detOutcome kissatModule Src.Internal.fns[7] (rem, ()) ∅ = ((scr_cap, ()), ∅) :=
    ⟨_, Prod.ext rfl hm_sc0⟩
  have hrun_sc0' : interpFn kissatModule f_sc Src.Internal.fns[7] (rem, ()) ∅ =
      .ok (scr_cap, ()) ∅ := by simpa [hm_sc_det] using hrun_sc0
  exact ⟨max_v, ext_cap, scr_cap, f_mv, f_fm, f_ex, f_sc, hrun_mv0', hrun_fm0, hrun_ex0',
    hrun_sc0', hmaxv_lt, hec_bnd⟩

private theorem hdr_store3_facts
    {inPtr hdr_addr dc ec sc : BitVec 64} {cnfBytes bs1 bs2 tail : List UInt8}
    {d' : KissatDimacs} {m_ph1 m_rest1 m_rest2 : Mem 64}
    (hfit_h1152 : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    (hbs1 : bs1.length = 1152) (hbs2 : bs2.length = 1152)
    (hscal_bs : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1.drop (8 * q)).take 8 = (bs2.drop (8 * q)).take 8)
    (hm1_sep : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs1 4 140 true) ⋆
      Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_rest1))
    (hm2_sep : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs2 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs2 4 140 true) ⋆
      Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_rest2)) :
    let bs1_1 := writeU64Slot bs1 (8 * 56) dc
    let bs1_2 := writeU64Slot bs1_1 (8 * 113) ec
    let bs1_3 := writeU64Slot bs1_2 (8 * 116) sc
    let bs2_1 := writeU64Slot bs2 (8 * 56) dc
    let bs2_2 := writeU64Slot bs2_1 (8 * 113) ec
    let bs2_3 := writeU64Slot bs2_2 (8 * 116) sc
    let m1_1 := storeMem (m_ph1.union m_rest1) i64 (hdr_addr + BitVec.ofNat 64 (8 * 56)) dc
    let m1_2 := storeMem m1_1 i64 (hdr_addr + BitVec.ofNat 64 (8 * 113)) ec
    let m1_3 := storeMem m1_2 i64 (hdr_addr + BitVec.ofNat 64 (8 * 116)) sc
    let m2_1 := storeMem (m_ph1.union m_rest2) i64 (hdr_addr + BitVec.ofNat 64 (8 * 56)) dc
    let m2_2 := storeMem m2_1 i64 (hdr_addr + BitVec.ofNat 64 (8 * 113)) ec
    let m2_3 := storeMem m2_2 i64 (hdr_addr + BitVec.ofNat 64 (8 * 116)) sc
    bs1_3.length = 1152 ∧ bs2_3.length = 1152 ∧
    storeOk (m_ph1.union m_rest2) i64 (hdr_addr + BitVec.ofNat 64 (8 * 56)) ∧
    storeOk m2_1 i64 (hdr_addr + BitVec.ofNat 64 (8 * 113)) ∧
    storeOk m2_2 i64 (hdr_addr + BitVec.ofNat 64 (8 * 116)) ∧
    (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆ Eq (hdrRangeMem hdr_addr bs1_3 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs1 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m1_3 ∧
    (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆ Eq (hdrRangeMem hdr_addr bs2_3 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs2 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m2_3 ∧
    hdrRangeMem hdr_addr bs1 4 140 true = hdrRangeMem hdr_addr bs1_3 4 140 true ∧
    hdrRangeMem hdr_addr bs2 4 140 true = hdrRangeMem hdr_addr bs2_3 4 140 true ∧
    (∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1_3.drop (8 * q)).take 8 = (bs2_3.drop (8 * q)).take 8) ∧
    (bs1_3.drop (8 * 56)).take 8 = Int.toBytes 8 dc.toInt ∧
    (bs1_3.drop (8 * 113)).take 8 = Int.toBytes 8 ec.toInt := by
  have h56 : (56 : Nat) ∉ fullHdrDataPtrQs := by decide
  have h113 : (113 : Nat) ∉ fullHdrDataPtrQs := by decide
  have h116 : (116 : Nat) ∉ fullHdrDataPtrQs := by decide
  let bs1_1 := writeU64Slot bs1 (8 * 56) dc
  let bs1_2 := writeU64Slot bs1_1 (8 * 113) ec
  let bs1_3 := writeU64Slot bs1_2 (8 * 116) sc
  let bs2_1 := writeU64Slot bs2 (8 * 56) dc
  let bs2_2 := writeU64Slot bs2_1 (8 * 113) ec
  let bs2_3 := writeU64Slot bs2_2 (8 * 116) sc
  have hbs1_1 : bs1_1.length = 1152 := by simp [bs1_1, writeU64Slot, hbs1]
  have hbs1_2 : bs1_2.length = 1152 := by simp [bs1_2, writeU64Slot, hbs1_1]
  have hbs1_3 : bs1_3.length = 1152 := by simp [bs1_3, writeU64Slot, hbs1_2]
  have hbs2_1 : bs2_1.length = 1152 := by simp [bs2_1, writeU64Slot, hbs2]
  have hbs2_2 : bs2_2.length = 1152 := by simp [bs2_2, writeU64Slot, hbs2_1]
  have hbs2_3 : bs2_3.length = 1152 := by simp [bs2_3, writeU64Slot, hbs2_2]
  obtain ⟨_, hm1_1⟩ := store_hdr_false_step hbs1 hfit_h1152 (by decide) (by decide) h56 hm1_sep
  obtain ⟨_, hm1_2⟩ := store_hdr_false_step hbs1_1 hfit_h1152 (by decide) (by decide) h113 hm1_1
  obtain ⟨_, hm1_3⟩ := store_hdr_false_step hbs1_2 hfit_h1152 (by decide) (by decide) h116 hm1_2
  obtain ⟨h2_1, hm2_1⟩ := store_hdr_false_step hbs2 hfit_h1152 (by decide) (by decide) h56 hm2_sep
  obtain ⟨h2_2, hm2_2⟩ :=
    store_hdr_false_step hbs2_1 hfit_h1152 (by decide) (by decide) h113 hm2_1
  obtain ⟨h2_3, hm2_3⟩ :=
    store_hdr_false_step hbs2_2 hfit_h1152 (by decide) (by decide) h116 hm2_2
  have htrue1 : hdrRangeMem hdr_addr bs1 4 140 true = hdrRangeMem hdr_addr bs1_3 4 140 true :=
    (hdrRangeMem_writeU64Slot_true h56).trans
      ((hdrRangeMem_writeU64Slot_true h113).trans (hdrRangeMem_writeU64Slot_true h116))
  have htrue2 : hdrRangeMem hdr_addr bs2 4 140 true = hdrRangeMem hdr_addr bs2_3 4 140 true :=
    (hdrRangeMem_writeU64Slot_true h56).trans
      ((hdrRangeMem_writeU64Slot_true h113).trans (hdrRangeMem_writeU64Slot_true h116))
  have hscal3 : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1_3.drop (8 * q)).take 8 = (bs2_3.drop (8 * q)).take 8 := fun q hq4 hq144 hq41 =>
    writeU64Slot_slice_eq sc hbs1_2 hbs2_2 (by decide)
      (writeU64Slot_slice_eq ec hbs1_1 hbs2_1 (by decide)
        (writeU64Slot_slice_eq dc hbs1 hbs2 (by decide) (hscal_bs q hq4 hq144 hq41)))
  have hdc_sl : (bs1_3.drop (8 * 56)).take 8 = Int.toBytes 8 dc.toInt :=
    (writeU64Slot_slice_neq (bs := bs1_2) (q₀ := 116) (q := 56) sc hbs1_2 (by decide)).trans
      ((writeU64Slot_slice_neq (bs := bs1_1) (q₀ := 113) (q := 56) ec hbs1_1 (by decide)).trans
        (writeU64Slot_slice_self (bs := bs1) (q := 56) dc hbs1 (by decide)))
  have hec_sl : (bs1_3.drop (8 * 113)).take 8 = Int.toBytes 8 ec.toInt :=
    (writeU64Slot_slice_neq (bs := bs1_2) (q₀ := 116) (q := 113) sc hbs1_2 (by decide)).trans
      (writeU64Slot_slice_self (bs := bs1_1) (q := 113) ec hbs1_1 (by decide))
  exact ⟨hbs1_3, hbs2_3, h2_1, h2_2, h2_3, hm1_3, hm2_3, htrue1, htrue2, hscal3, hdc_sl, hec_sl⟩

private theorem initStateImpl_oom_single
    {inPtr cnf_end hdr_addr avail fuel f0 max_v ext_cap scr_cap : BitVec 64}
    {mv nc : Nat} {mTail m_post : Mem 64}
    (hr : InitPrefixRuns inPtr cnf_end hdr_addr avail f0 max_v ext_cap scr_cap mv nc mTail m_post)
    (hoom : InitOomCond avail max_v ext_cap scr_cap nc)
    (hst : storeOk m_post i64 (hdr_addr + 760#64)) :
    ∃ f, interpFn kissatModule f fnInitStateImpl (inPtr, cnf_end, hdr_addr, avail, fuel, ())
      mTail = .ok (false, ()) (storeMem m_post i64 (hdr_addr + 760#64) 1#64) := by
  have hwp := initStateImpl_wp_intro (fuel := fuel)
    (Q := fun r m' => r = (false, ()) ∧ m' = storeMem m_post i64 (hdr_addr + 760#64) 1#64)
    hr (fun _ => ⟨hst, rfl, rfl⟩) (fun hno => False.elim (hno hoom))
  obtain ⟨f, r_out, m_out, hrun, hok⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_initStateImpl' hwp
  rw [hok.1, hok.2] at hrun; exact ⟨f, hrun⟩

private abbrev LockstepRes (inPtr cnf_end hdr_addr avail fuel : BitVec 64)
    (cnfBytes tail : List UInt8) (d' : KissatDimacs) (mTail₁ mTail₂ : Mem 64) : Prop :=
  ∃ (r_is : Bool) (mTail₁' mTail₂' : Mem 64),
    (∃ f₁, interpFn kissatModule f₁ fnInitStateImpl (inPtr, cnf_end, hdr_addr, avail, fuel, ())
      mTail₁ = .ok (r_is, ()) mTail₁') ∧
    (∃ f₂, interpFn kissatModule f₂ fnInitStateImpl (inPtr, cnf_end, hdr_addr, avail, fuel, ())
      mTail₂ = .ok (r_is, ()) mTail₂') ∧
    (mTail₁' = mTail₂' ∨
      (r_is = false ∧
        ∃ (bs1' bs2' : List UInt8),
          bs1'.length = 1152 ∧ bs2'.length = 1152 ∧
          (∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
            (bs1'.drop (8 * q)).take 8 = (bs2'.drop (8 * q)).take 8) ∧
          (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
            Eq (hdrRangeMem hdr_addr bs1' 4 140 false) ⋆
            Eq (hdrRangeMem hdr_addr bs1' 4 140 true) ⋆
            Eq (tail.At (hdr_addr + 1152#64))) mTail₁' ∧
          (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
            Eq (hdrRangeMem hdr_addr bs2' 4 140 false) ⋆
            Eq (hdrRangeMem hdr_addr bs2' 4 140 true) ⋆
            Eq (tail.At (hdr_addr + 1152#64))) mTail₂'))

private theorem initStateImpl_lockstep_oom
    {inPtr cnf_end hdr_addr avail fuel f0 max_v ext_cap scr_cap : BitVec 64}
    {mv nc : Nat} {cnfBytes bs1 bs2 tail : List UInt8}
    {d' : KissatDimacs} {mTail₁ mTail₂ m_ph1 m_rest1 m_rest2 : Mem 64}
    (hfit_h1152 : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    (hbs1 : bs1.length = 1152) (hbs2 : bs2.length = 1152)
    (hscal_bs : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1.drop (8 * q)).take 8 = (bs2.drop (8 * q)).take 8)
    (hm1_sep : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs1 4 140 true) ⋆
      Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_rest1))
    (hm2_sep : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs2 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs2 4 140 true) ⋆
      Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_rest2))
    (hr1 : InitPrefixRuns inPtr cnf_end hdr_addr avail f0 max_v ext_cap scr_cap mv nc
      mTail₁ (m_ph1.union m_rest1))
    (hr2 : InitPrefixRuns inPtr cnf_end hdr_addr avail f0 max_v ext_cap scr_cap mv nc
      mTail₂ (m_ph1.union m_rest2))
    (hoom : InitOomCond avail max_v ext_cap scr_cap nc) :
    LockstepRes inPtr cnf_end hdr_addr avail fuel cnfBytes tail d' mTail₁ mTail₂ := by
  have h95 : (95 : Nat) ∉ fullHdrDataPtrQs := by decide
  obtain ⟨hst1, hm1_oom⟩ :=
    store_hdr_false_step (v := 1#64) hbs1 hfit_h1152 (by decide) (by decide) h95 hm1_sep
  obtain ⟨hst2, hm2_oom⟩ :=
    store_hdr_false_step (v := 1#64) hbs2 hfit_h1152 (by decide) (by decide) h95 hm2_sep
  have h760 : BitVec.ofNat 64 (8 * 95) = 760#64 := rfl
  rw [h760] at hst1 hm1_oom hst2 hm2_oom
  obtain ⟨f1, h1'⟩ := initStateImpl_oom_single (fuel := fuel) hr1 hoom hst1
  obtain ⟨f2, h2'⟩ := initStateImpl_oom_single (fuel := fuel) hr2 hoom hst2
  rw [hdrRangeMem_writeU64Slot_true h95] at hm1_oom hm2_oom
  exact ⟨false, _, _, ⟨f1, h1'⟩, ⟨f2, h2'⟩, .inr ⟨rfl,
    writeU64Slot bs1 (8 * 95) 1#64, writeU64Slot bs2 (8 * 95) 1#64,
    by simp [writeU64Slot, hbs1], by simp [writeU64Slot, hbs2],
    fun q hq4 hq144 hq41 =>
      writeU64Slot_slice_eq 1#64 hbs1 hbs2 (by decide) (hscal_bs q hq4 hq144 hq41),
    hm1_oom, hm2_oom⟩⟩

private theorem initStateImpl_lockstep_succeed
    {inPtr cnf_end hdr_addr avail fuel f0 : BitVec 64}
    {mv nc : Nat} {cnfBytes bs1 bs2 tail : List UInt8}
    {d' : KissatDimacs} {mTail₁ mTail₂ m_ph1 m_rest1 m_rest2 : Mem 64}
    {f_ph1 f_ph2 f_f0 : Nat}
    (hcend : cnf_end = inPtr + BitVec.ofNat 64 cnfBytes.length)
    (hfit_c : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_h : hdr_addr.toNat + avail.toNat < 2 ^ 64)
    (hav_ge_1152 : 1152 ≤ avail.toNat)
    (hbs1 : bs1.length = 1152) (hbs2 : bs2.length = 1152)
    (hscal_bs : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1.drop (8 * q)).take 8 = (bs2.drop (8 * q)).take 8)
    (hmv_lt : mv < dimacsBound) (hnc_lt : nc < dimacsBound)
    (hmv_bv : (BitVec.ofNat 64 mv).toNat = mv) (hnc_bv : (BitVec.ofNat 64 nc).toNat = nc)
    (hdmv : d'.mv = BitVec.ofNat 64 mv) (hdnc : d'.nc = BitVec.ofNat 64 nc)
    (hf0_nat : f0.toNat = Spec.Internal.fullFixedBytes mv)
    (hge_tot : Spec.Internal.fullFixedBytes mv + nc * 40 + 136 ≤ avail.toNat)
    (hrun_f0 : interpFn kissatModule f_f0 Src.Internal.fns[2] (BitVec.ofNat 64 mv, ()) ∅ =
      .ok (f0, ()) ∅)
    (hmTail1_reg : (bytes inPtr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ emp) mTail₁)
    (hm_ph_sep : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr)) m_ph1)
    (hrest1_sep : (Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs1 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m_rest1)
    (hrest2_sep : (Eq (hdrRangeMem hdr_addr bs2 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs2 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m_rest2)
    (hdj_mr1 : m_ph1.inter m_rest1 = ∅) (hdj_mr2 : m_ph1.inter m_rest2 = ∅)
    (hph1' : interpFn kissatModule f_ph1 Src.Dimacs.fns[5] (inPtr, cnf_end, hdr_addr, ())
      mTail₁ = .ok (true, ()) (m_ph1.union m_rest1))
    (hph2' : interpFn kissatModule f_ph2 Src.Dimacs.fns[5] (inPtr, cnf_end, hdr_addr, ())
      mTail₂ = .ok (true, ()) (m_ph1.union m_rest2)) :
    LockstepRes inPtr cnf_end hdr_addr avail fuel cnfBytes tail d' mTail₁ mTail₂ := by
  have hfit_h1152 : hdr_addr.toNat + 1152 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hav_ge_1152 _) hfit_h)
  have hwp_full1 : fullEnv "kissat_init_state_impl" [i64, i64, i64, i64, i64] [.bool]
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) mTail₁
      (fun _ _ => True) (fun _ _ _ _ => False) :=
    fullEnv_has_init_state_impl _ _ _ _
      ⟨cnfBytes, emp, hcend, hfit_c, hfit_h, hav_ge_1152, hmTail1_reg,
        fun _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
  obtain ⟨_, f1, hrun1⟩ := detOutcome_spec full_moduleOk rfl fnMem_initStateImpl' hwp_full1
  obtain ⟨r_is, mTail₁', hdet_is⟩ : ∃ r_is mTail₁',
      detOutcome kissatModule fnInitStateImpl (inPtr, cnf_end, hdr_addr, avail, fuel, ())
        mTail₁ = (r_is, mTail₁') := ⟨_, _, rfl⟩
  have hrun1' : interpFn kissatModule f1 fnInitStateImpl
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) mTail₁ = .ok r_is mTail₁' := by
    simpa [hdet_is] using hrun1
  have hwp1 := runEnv_wp_of_det fnMem_initStateImpl' hrun1'
  have hm1_sep := unpack_pair_mem hm_ph_sep hrest1_sep hdj_mr1
  have hm2_sep := unpack_pair_mem hm_ph_sep hrest2_sep hdj_mr2
  have ⟨hld_mv1, hld_nc1⟩ := sep_dimacs_load_mv_nc hdmv hdnc hm1_sep
  have ⟨hld_mv2, hld_nc2⟩ := sep_dimacs_load_mv_nc hdmv hdnc hm2_sep
  obtain ⟨max_v, ext_cap, scr_cap, f_mv, f_fm, f_ex, f_sc, hrun_mv0', hrun_fm0, hrun_ex0',
    hrun_sc0', hmaxv_lt, hec_bnd⟩ :=
    initStateImpl_pure_setup hmv_lt hnc_lt hmv_bv hnc_bv hf0_nat hge_tot
  have hf0_le : f0 ≤ avail := by
    rw [BitVec.le_def, hf0_nat]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hge_tot
  have hf1_f : avail.ult f0 = false := by
    dsimp only [BitVec.ult]; rw [decide_eq_false_iff_not]; exact Nat.not_lt.mpr hf0_le
  have hf2_f : (avail - f0).ult (BitVec.ofNat 64 nc * 40#64 + 136#64) = false := by
    dsimp only [BitVec.ult]; rw [decide_eq_false_iff_not]
    rw [BitVec.toNat_sub_of_le hf0_le, hf0_nat, nc40_add136_toNat' hnc_lt]
    exact Nat.not_lt.mpr (Nat.le_sub_of_add_le' (Nat.add_assoc _ _ _ ▸ hge_tot))
  have hr1 : InitPrefixRuns inPtr cnf_end hdr_addr avail f0 max_v ext_cap scr_cap mv nc
      mTail₁ (m_ph1.union m_rest1) :=
    ⟨⟨_, hph1'⟩, hld_mv1, hld_nc1, eval_pure_call fnMem_fixedBytes hrun_f0, hf1_f, hf2_f,
     eval_pure_call fnMem_calcMaxVars hrun_mv0', eval_pure_call fnMem_fixedBytes hrun_fm0,
     eval_pure_call fnMem_calcExtendCap hrun_ex0', eval_pure_call fnMem_calcScratchCap hrun_sc0'⟩
  have hr2 : InitPrefixRuns inPtr cnf_end hdr_addr avail f0 max_v ext_cap scr_cap mv nc
      mTail₂ (m_ph1.union m_rest2) :=
    ⟨⟨_, hph2'⟩, hld_mv2, hld_nc2, eval_pure_call fnMem_fixedBytes hrun_f0, hf1_f, hf2_f,
     eval_pure_call fnMem_calcMaxVars hrun_mv0', eval_pure_call fnMem_fixedBytes hrun_fm0,
     eval_pure_call fnMem_calcExtendCap hrun_ex0', eval_pure_call fnMem_calcScratchCap hrun_sc0'⟩
  let rem := initRem avail max_v
  by_cases hoom : InitOomCond avail max_v ext_cap scr_cap nc
  · exact initStateImpl_lockstep_oom hfit_h1152 hbs1 hbs2 hscal_bs hm1_sep hm2_sep hr1 hr2 hoom
  rw [show fnInitStateImpl.body = Src.Internal.kissat_init_state_impl_body from rfl] at hwp1
  have htail1 := initStateImpl_wp_extract_tail hr1 hoom hwp1
  have hdc_lt : (initDc rem).toNat < dimacsBound := by
    dsimp only [initDc]
    by_cases h524 : 524288 ≤ rem.toNat <;> simp only [h524, ↓reduceIte] <;>
      unfold dimacsBound <;> decide
  have hec_lt : (initEc rem ext_cap scr_cap nc).toNat < dimacsBound := by
    dsimp only [initEc]; unfold dimacsBound
    by_cases h1 : initBRem1 rem ext_cap scr_cap nc = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : initBRem2 rem ext_cap scr_cap nc = true
      · simp only [h2, ↓reduceIte]; decide
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_of_le_of_lt hec_bnd (by decide)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_of_le_of_lt hec_bnd (by decide)
  obtain ⟨hbs1_3, hbs2_3, h2_1, h2_2, h2_3, hm1_3, hm2_3, htrue1, htrue2, hscal3, hdc_sl,
    hec_sl⟩ := hdr_store3_facts (dc := initDc rem) (ec := initEc rem ext_cap scr_cap nc)
      (sc := initSc rem ext_cap scr_cap nc) hfit_h1152 hbs1 hbs2 hscal_bs hm1_sep hm2_sep
  have htail2 := initArenas_join hfit_h1152 hbs1_3 hbs2_3 htrue1 htrue2 hscal3 hmaxv_lt hdc_lt
    hec_lt hdc_sl hec_sl hm1_3 hm2_3 htail1
  have hwp2 := initStateImpl_wp_intro (Q := fun r m' => r = r_is ∧ m' = mTail₁') hr2
    (fun h => absurd h hoom) (fun _ => ⟨h2_1, h2_2, h2_3, htail2⟩)
  obtain ⟨f2, r_out, m_out, hrun2, hok2⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_initStateImpl' hwp2
  rw [hok2.1, hok2.2] at hrun2
  exact ⟨r_is.1, mTail₁', mTail₁', ⟨f1, hrun1'⟩, ⟨f2, hrun2⟩, .inl rfl⟩

private theorem initStateImpl_parseHeader_fail
    {inPtr cnf_end hdr_addr avail fuel : BitVec 64} {m_cd m_out m_r : Mem 64} {f_p : Nat}
    (hdj_r : m_cd.inter m_r = ∅)
    (hph : interpFn kissatModule f_p Src.Dimacs.fns[5] (inPtr, cnf_end, hdr_addr, ())
      m_cd = .ok (false, ()) m_out) :
    ∃ f_is, interpFn kissatModule f_is fnInitStateImpl
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) (m_cd.union m_r) =
      .ok (false, ()) (m_out.union m_r) := by
  obtain ⟨_, hph'⟩ := interpFlat_frame hdj_r hph
  have hwp : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_state_impl_body
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) (m_cd.union m_r)
      (fun r m' => r = (false, ()) ∧ m' = m_out.union m_r) (fun _ _ _ _ => False) := by
    dsimp only [Func.wp, Src.Internal.kissat_init_state_impl_body]
    fsteps_straight
    refine runEnv_call_step fnMem_parseHeader ⟨_, hph'⟩ ?_
    fguard; fsteps_straight; exact ⟨rfl, rfl⟩
  obtain ⟨f_is, r_out, m_out', hrun_out, hok_out⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_initStateImpl' hwp
  rw [hok_out.1, hok_out.2] at hrun_out; exact ⟨f_is, hrun_out⟩

private theorem sep5_split_cd {inPtr hdr_addr : BitVec 64} {cnfBytes bs1 bs_t tail : List UInt8}
    {d : KissatDimacs} {m : Mem 64}
    (hm : (bytes inPtr cnfBytes ⋆ Eq (d.At hdr_addr) ⋆ Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m) :
    ∃ m_rest, m = ((cnfBytes.At inPtr).union (d.At hdr_addr)).union m_rest ∧
      ((cnfBytes.At inPtr).union (d.At hdr_addr)).inter m_rest = ∅ ∧
      (Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆
        Eq (tail.At (hdr_addr + 1152#64))) m_rest := by
  obtain ⟨ma, mb, hm_eq, hma, hmb⟩ := pack_pair_mem hm
  obtain ⟨_, _, huca, _, rfl, rfl⟩ := sep_iff.mp hma
  obtain ⟨_, _, hmr_eq, hdjr, rfl, rfl⟩ := sep_iff.mp hm_eq
  exact ⟨mb, hmr_eq.symm.trans (by rw [← huca]), huca ▸ hdjr, hmb⟩

private theorem disj_ph_rest {inPtr hdr_addr : BitVec 64} {cnfBytes bs1 bs_t tail : List UInt8}
    {d_in d' : KissatDimacs} {m_ph m_r : Mem 64}
    (hdj_r : ((cnfBytes.At inPtr).union (d_in.At hdr_addr)).inter m_r = ∅)
    (hm_d12 : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr)) m_ph)
    (hr_sep : (Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m_r) :
    m_ph.inter m_r = ∅ := by
  obtain ⟨_, _, hua, _, rfl, rfl⟩ := sep_iff.mp hm_d12
  rw [eq_empty_iff_forall_not_mem]; intro a ha; rw [inter_eq, mem_inter_iff] at ha
  obtain ⟨_, _, hm_r_eq, _, hm_ft, rfl⟩ := sep_iff.mp hr_sep
  obtain ⟨_, _, hm_ft_eq, _, rfl, rfl⟩ := sep_iff.mp hm_ft
  rcases ha with ⟨ha1, ha2⟩
  rw [← hua, union_eq, mem_union_iff] at ha1
  rw [← hm_r_eq, ← hm_ft_eq, union_eq, union_eq, mem_union_iff, mem_union_iff] at ha2
  have hbot := eq_empty_iff_forall_not_mem.mp hdj_r a
  rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff, ← hm_r_eq, ← hm_ft_eq,
    union_eq, union_eq, mem_union_iff, mem_union_iff] at hbot
  rcases ha1 with ha_c | ha_d
  · exact hbot ⟨.inl ha_c, ha2⟩
  · have hloc_d : a ∈ d_in.At hdr_addr := by
      rw [mem_At_iff, KissatDimacs.toBytes_length] at ha_d ⊢; exact ha_d
    exact hbot ⟨.inr hloc_d, ha2⟩

private theorem dimacs_toBytes_of_eq_At {hdr_addr : BitVec 64} {d : KissatDimacs} {b : List UInt8}
    (hb : b.length = 32) (heq : Eq (d.At hdr_addr) = Eq (b.At hdr_addr)) : d.toBytes = b := by
  have hm_d : (bytes hdr_addr d.toBytes ⋆ emp) (b.At hdr_addr) := by
    rw [sep_emp]; change Eq (d.At hdr_addr) (b.At hdr_addr); rw [heq]
  have hm_b : (bytes hdr_addr b ⋆ emp) (b.At hdr_addr) := by rw [sep_emp]; rfl
  have l1 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; decide) hm_d
  have l2 := loadBytes_sep_At (by rw [hb]; decide) hm_b
  rw [KissatDimacs.toBytes_length] at l1; rw [hb] at l2
  rw [l2, Option.some.injEq] at l1; exact l1.symm

private theorem canon_hdr_slice_eq {ρ : Placement} {wInit : List UInt8} {q : Nat}
    (hq : q < 144) (hns : q ∉ kissatHdrPtrSlots) :
    (((wInit.drop 2304).take 1152).drop (8 * q)).take 8 =
      ((((canonWorkInit ρ wInit).drop 2304).take 1152).drop (8 * q)).take 8 := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · have hq8k : 8 * q + k < 1152 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.mul_le_mul_left 8 hq)
    rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
      List.getElem?_drop, List.getElem?_drop,
      List.getElem?_take_of_lt hq8k, List.getElem?_take_of_lt hq8k,
      List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc]
    exact (canonWorkInit_scalar ρ wInit (isKissatScalarOff_hdr hq hk hns)).symm
  · rw [take8_ge_none' hk, take8_ge_none' hk]

/-! ## 4. Public `initStateImpl_lockstep_ok_ge` Entrypoint -/

public theorem initStateImpl_lockstep_ok_ge
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length) :
    let ρ := placementOfBuffers inPtr workPtr cnfBytes.length wInit.length
    let wCanon := canonWorkInit ρ wInit
    let cnf_end := inPtr + BitVec.ofNat 64 cnfBytes.length
    let hdr_addr := workPtr + 2304#64
    let avail := BitVec.ofNat 64 (wInit.length - 2304)
    let bs1 := (wInit.drop 2304).take 1152
    let bs2 := (wCanon.drop 2304).take 1152
    let tail := wInit.drop 3456
    let mTail₁ := (cnfBytes.At inPtr).union ((bs1 ++ tail).At hdr_addr)
    let mTail₂ := (cnfBytes.At inPtr).union ((bs2 ++ tail).At hdr_addr)
    ∃ (r_is : Bool) (mTail₁' mTail₂' : Mem 64),
      (∃ f₁, interpFn kissatModule f₁ fnInitStateImpl (inPtr, cnf_end, hdr_addr, avail, fuel, ())
        mTail₁ = .ok (r_is, ()) mTail₁') ∧
      (∃ f₂, interpFn kissatModule f₂ fnInitStateImpl (inPtr, cnf_end, hdr_addr, avail, fuel, ())
        mTail₂ = .ok (r_is, ()) mTail₂') ∧
      (mTail₁' = mTail₂' ∨
        (r_is = false ∧
          ((mTail₁' = mTail₁ ∧ mTail₂' = mTail₂) ∨
            ∃ (d' : KissatDimacs) (bs1' bs2' : List UInt8),
              bs1'.length = 1152 ∧ bs2'.length = 1152 ∧
              (∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
                (bs1'.drop (8 * q)).take 8 = (bs2'.drop (8 * q)).take 8) ∧
              (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
                Eq (hdrRangeMem hdr_addr bs1' 4 140 false) ⋆
                Eq (hdrRangeMem hdr_addr bs1' 4 140 true) ⋆
                Eq (tail.At (hdr_addr + 1152#64))) mTail₁' ∧
              (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
                Eq (hdrRangeMem hdr_addr bs2' 4 140 false) ⋆
                Eq (hdrRangeMem hdr_addr bs2' 4 140 true) ⋆
                Eq (tail.At (hdr_addr + 1152#64))) mTail₂'))) := by
  intro ρ wCanon cnf_end hdr_addr avail bs1 bs2 tail mTail₁ mTail₂
  have hfit_c := hbuf.in_fit
  have hfit_w := hbuf.work_fit
  have hw_len_c : wCanon.length = wInit.length := canonWorkInit_length ρ wInit
  have hw2304 : 2304 ≤ wInit.length := Nat.le_trans (by decide) hw3456
  have hbs1 : bs1.length = 1152 := by
    dsimp only [bs1]
    exact List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hw3456)
  have hbs2 : bs2.length = 1152 := by
    dsimp only [bs2]
    exact List.length_take_of_le
      (by rw [List.length_drop, hw_len_c]; exact Nat.le_sub_of_add_le' hw3456)
  have htail_len : tail.length = wInit.length - 3456 := by dsimp only [tail]; exact List.length_drop
  have hbt_sub : bs1.length + tail.length = wInit.length - 2304 := by
    rw [hbs1, htail_len]; exact add_1152_sub_3456 hw3456
  have hh_nat : hdr_addr.toNat = workPtr.toNat + 2304 := by
    dsimp only [hdr_addr]
    rw [BitVec.toNat_add, show (2304#64 : BitVec 64).toNat = 2304 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hw2304 _) hfit_w)]
  have hav_to : avail.toNat = wInit.length - 2304 := by
    dsimp only [avail]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ workPtr.toNat)) hfit_w)]
  have hsum_eq : hdr_addr.toNat + (bs1.length + tail.length) = workPtr.toNat + wInit.length := by
    rw [hh_nat, hbt_sub, Nat.add_assoc, Nat.add_sub_cancel' hw2304]
  have hfit_h : hdr_addr.toNat + (bs1.length + tail.length) < 2 ^ 64 := hsum_eq.symm ▸ hfit_w
  have hfit_h2 : hdr_addr.toNat + (bs2.length + tail.length) < 2 ^ 64 := by
    rw [hbs2, ← hbs1]; exact hfit_h
  have hdj_t1 : DisjointBytes inPtr cnfBytes.length hdr_addr (bs1.length + tail.length) := by
    rcases hdj with h | h | h | h
    · exact .inl h
    · exact absurd (h ▸ hw3456) (by decide)
    · exact .inr (.inr (.inl (Nat.le_trans h (by rw [hh_nat]; exact Nat.le_add_right _ _))))
    · exact .inr (.inr (.inr (hsum_eq.symm ▸ h)))
  have hdj_t2 : DisjointBytes inPtr cnfBytes.length hdr_addr (bs2.length + tail.length) := by
    rw [hbs2, ← hbs1]; exact hdj_t1
  obtain ⟨d1, hd1_eq, hmTail1_sep⟩ := sep_unfold_initTail hbs1 hfit_c hfit_h hdj_t1
  obtain ⟨d2, hd2_eq, hmTail2_sep⟩ := sep_unfold_initTail hbs2 hfit_c hfit_h2 hdj_t2
  have hfalse_eq : hdrRangeMem hdr_addr bs2 4 140 false =
      hdrRangeMem hdr_addr bs1 4 140 false := by
    dsimp only [bs1, bs2]
    exact (canonWorkInit_hdrRangeMem_false (inPtr := inPtr) (workPtr := workPtr)
      (hdr_addr := hdr_addr) (cnfBytes := cnfBytes) hw3456).symm
  rw [hfalse_eq] at hmTail2_sep
  have hd_mvnc : d1.mv = d2.mv ∧ d1.nc = d2.nc ∧ d1.val = d2.val := by
    have hslice_eq : ∀ q, q = 0 ∨ q = 1 ∨ q = 3 →
        (d1.toBytes.drop (8 * q)).take 8 = (d2.toBytes.drop (8 * q)).take 8 := by
      intro q hq
      have hq32 : ∀ k < 8, 8 * q + k < 32 := fun k hk => by
        rcases hq with rfl | rfl | rfl
        · rw [Nat.mul_zero, Nat.zero_add]; exact Nat.lt_trans hk (by decide)
        · exact Nat.lt_trans (Nat.add_lt_add_left hk 8) (by decide)
        · exact Nat.add_lt_add_left hk 24
      have hns : q ∉ kissatHdrPtrSlots := by rcases hq with rfl | rfl | rfl <;> decide
      have hq144 : q < 144 := by rcases hq with rfl | rfl | rfl <;> decide
      rw [dimacs_toBytes_of_eq_At (List.length_take_of_le (by rw [hbs1]; decide)) hd1_eq,
        dimacs_toBytes_of_eq_At (List.length_take_of_le (by rw [hbs2]; decide)) hd2_eq]
      have hsc := canon_hdr_slice_eq (ρ := ρ) (wInit := wInit) hq144 hns
      apply List.ext_getElem?; intro k
      by_cases hk : k < 8
      · have hq3 := hq32 k hk
        have := congrArg (·[k]?) hsc
        simp only [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_take_of_lt hq3]
        simpa only [List.getElem?_take_of_lt hk, List.getElem?_drop] using this
      · rw [take8_ge_none' hk, take8_ge_none' hk]
    have h0 := hslice_eq 0 (.inl rfl); simp only [Nat.mul_zero, List.drop_zero] at h0
    exact dimacs_eq_mv_nc_val_of_bytes h0 (hslice_eq 1 (.inr (.inl rfl)))
      (hslice_eq 3 (.inr (.inr rfl)))
  have h32_le_bt : 32 ≤ bs1.length + tail.length :=
    Nat.le_trans (by decide : 32 ≤ 1152) (by rw [← hbs1]; exact Nat.le_add_right _ _)
  have hdj_32 : DisjointBytes inPtr cnfBytes.length hdr_addr 32 := by
    rcases hdj_t1 with h | h | h | h
    · exact .inl h
    · exact absurd (h ▸ h32_le_bt) (by decide)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (Nat.le_trans (Nat.add_le_add_left h32_le_bt _) h)))
  obtain ⟨ok_ph, m_ph1, m_ph2, ⟨f_ph1, hrun_ph1⟩, ⟨f_ph2, hrun_ph2⟩, hph_out⟩ :=
    parseHeader_cur_lockstep hfit_c
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left h32_le_bt _) hfit_h)
      hdj_32 hd_mvnc.1 hd_mvnc.2.1 hd_mvnc.2.2
  obtain ⟨m_rest1, hm_tail1_u, hdj_rest1, hrest1_sep⟩ := sep5_split_cd hmTail1_sep
  obtain ⟨m_rest2, hm_tail2_u, hdj_rest2, hrest2_sep⟩ := sep5_split_cd hmTail2_sep
  have hscal_bs : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1.drop (8 * q)).take 8 = (bs2.drop (8 * q)).take 8 := by
    intro q hq4 hq144 hq41
    have hns : q ∉ kissatHdrPtrSlots := by
      intro hm
      rw [show kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs by decide, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · exact absurd hq4 (by decide)
      · exact hq41 hrest
    exact canon_hdr_slice_eq hq144 hns
  cases ok_ph with
  | false =>
    rcases hph_out with ⟨_, rfl, rfl⟩ | ⟨hm_ph_eq, d', hm_ph_sep, _⟩
    · obtain ⟨f1, h1⟩ := initStateImpl_parseHeader_fail hdj_rest1 hrun_ph1
      obtain ⟨f2, h2⟩ := initStateImpl_parseHeader_fail hdj_rest2 hrun_ph2
      rw [← hm_tail1_u] at h1; rw [← hm_tail2_u] at h2
      exact ⟨false, mTail₁, mTail₂, ⟨f1, h1⟩, ⟨f2, h2⟩, .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
    · subst hm_ph_eq
      have hdj_mr1 := disj_ph_rest hdj_rest1 hm_ph_sep hrest1_sep
      have hdj_mr2 := disj_ph_rest hdj_rest2 hm_ph_sep hrest2_sep
      obtain ⟨f1, h1⟩ := initStateImpl_parseHeader_fail hdj_rest1 hrun_ph1
      obtain ⟨f2, h2⟩ := initStateImpl_parseHeader_fail hdj_rest2 hrun_ph2
      rw [← hm_tail1_u] at h1; rw [← hm_tail2_u] at h2
      exact ⟨false, m_ph1.union m_rest1, m_ph1.union m_rest2, ⟨f1, h1⟩, ⟨f2, h2⟩,
        .inr ⟨rfl, .inr ⟨d', bs1, bs2, hbs1, hbs2, hscal_bs,
          unpack_pair_mem hm_ph_sep hrest1_sep hdj_mr1,
          by rw [hfalse_eq]; exact unpack_pair_mem hm_ph_sep hrest2_sep hdj_mr2⟩⟩⟩
  | true =>
    rcases hph_out with ⟨hf, _⟩ | ⟨hm_ph_eq, d', hm_ph_sep, hmvnc⟩
    · exact absurd hf (by decide)
    · subst hm_ph_eq
      obtain ⟨mv, nc, hmv_lt, hnc_lt, hdmv, hdnc⟩ := hmvnc rfl
      have hmv_2 : mv < 2 * dimacsBound :=
        Nat.lt_of_lt_of_le hmv_lt (Nat.le_mul_of_pos_left _ (by decide))
      have hmv_bv : (BitVec.ofNat 64 mv).toNat = mv := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hmv_lt (by decide))]
      have hnc_bv : (BitVec.ofNat 64 nc).toNat = nc := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnc_lt (by decide))]
      obtain ⟨_, hph1'⟩ := interpFlat_frame hdj_rest1 hrun_ph1
      obtain ⟨_, hph2'⟩ := interpFlat_frame hdj_rest2 hrun_ph2
      have hdj_mr1 := disj_ph_rest hdj_rest1 hm_ph_sep hrest1_sep
      have hdj_mr2 := disj_ph_rest hdj_rest2 hm_ph_sep hrest2_sep
      have hwp_fix0 : fullEnv "kissat_fixed_bytes" [i64] [i64] (BitVec.ofNat 64 mv, ()) ∅
          (fun r m' => r = (BitVec.ofNat 64 (Spec.Internal.fullFixedBytes mv), ()) ∧ m' = ∅)
          (fun _ _ _ _ => False) :=
        fullEnv_has_fixed_bytes _ _ _ _ ⟨hmv_bv.symm ▸ hmv_2, by rw [hmv_bv]; exact ⟨rfl, rfl⟩⟩
      obtain ⟨⟨hr_f0, hm_f0⟩, f_f0, hrun_f0⟩ :=
        detOutcome_spec full_moduleOk rfl fnMem_fixedBytes hwp_fix0
      rw [hr_f0, hm_f0] at hrun_f0
      let f0 := BitVec.ofNat 64 (Spec.Internal.fullFixedBytes mv)
      have hf0_lt : Spec.Internal.fullFixedBytes mv < 2 ^ 64 :=
        Nat.lt_trans (Proofs.Internal.fullFixedBytes_lt (mx := mv) hmv_2) (by decide)
      have hf0_nat : f0.toNat = Spec.Internal.fullFixedBytes mv := by
        dsimp only [f0]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf0_lt]
      by_cases hfail : avail.toNat < Spec.Internal.fullFixedBytes mv + nc * 40 + 136
      · obtain ⟨f1, h1⟩ := initStateImpl_lockstep_fail hnc_lt hdmv hdnc hf0_nat hfail hrun_f0
          hm_ph_sep hrest1_sep hdj_mr1 hph1'
        obtain ⟨f2, h2⟩ := initStateImpl_lockstep_fail hnc_lt hdmv hdnc hf0_nat hfail hrun_f0
          hm_ph_sep hrest2_sep hdj_mr2 hph2'
        rw [← hm_tail1_u] at h1; rw [← hm_tail2_u] at h2
        exact ⟨false, m_ph1.union m_rest1, m_ph1.union m_rest2, ⟨f1, h1⟩, ⟨f2, h2⟩,
          .inr ⟨rfl, .inr ⟨d', bs1, bs2, hbs1, hbs2, hscal_bs,
            unpack_pair_mem hm_ph_sep hrest1_sep hdj_mr1,
            by rw [hfalse_eq]; exact unpack_pair_mem hm_ph_sep hrest2_sep hdj_mr2⟩⟩⟩
      · have hge_tot : Spec.Internal.fullFixedBytes mv + nc * 40 + 136 ≤ avail.toNat :=
          Nat.le_of_not_lt hfail
        have hav_ge_1152 : 1152 ≤ avail.toNat := by
          rw [hav_to]; exact Nat.le_sub_of_add_le' hw3456
        have hfit_hav : hdr_addr.toNat + avail.toNat < 2 ^ 64 := by
          rw [hav_to, ← hbt_sub]; exact hfit_h
        have hmTail1_reg : (bytes inPtr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ emp) mTail₁ := by
          have hbs_t : (bs1 ++ tail).length = avail.toNat := by
            rw [List.length_append, hbt_sub, hav_to]
          have hdj_bt : (cnfBytes.At inPtr).inter ((bs1 ++ tail).At hdr_addr) = ∅ :=
            bytes_At_inter_empty hfit_c (hbs_t.symm ▸ hfit_hav)
              (by rw [hbs_t, hav_to, ← hbt_sub]; exact hdj_t1)
          rw [sep_emp]
          exact sep_iff.mpr ⟨_, _, rfl, hdj_bt, rfl, ⟨bs1 ++ tail, hbs_t, rfl⟩⟩
        rw [← hfalse_eq] at hrest2_sep
        rw [← hm_tail1_u] at hph1'; rw [← hm_tail2_u] at hph2'
        obtain ⟨r_is, mTail₁', mTail₂', ⟨f1, h1⟩, ⟨f2, h2⟩, hm_s⟩ := initStateImpl_lockstep_succeed
          rfl hfit_c hfit_hav hav_ge_1152 hbs1 hbs2 hscal_bs hmv_lt hnc_lt
          hmv_bv hnc_bv hdmv hdnc hf0_nat hge_tot hrun_f0 hmTail1_reg hm_ph_sep hrest1_sep
          hrest2_sep hdj_mr1 hdj_mr2 hph1' hph2'
        rcases hm_s with rfl | ⟨hrf, bs1', bs2', hb1', hb2', hsc', hs1', hs2'⟩
        · exact ⟨r_is, mTail₁', mTail₁', ⟨f1, h1⟩, ⟨f2, h2⟩, .inl rfl⟩
        · exact ⟨r_is, mTail₁', mTail₂', ⟨f1, h1⟩, ⟨f2, h2⟩,
            .inr ⟨hrf, .inr ⟨d', bs1', bs2', hb1', hb2', hsc', hs1', hs2'⟩⟩⟩

end LeanQbe.T.Examples.Kissat.DetReloc
