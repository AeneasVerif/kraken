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
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers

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

open Std.Sat Std.ExtHashMap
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
  rw [htrue1] at hm1
  rw [htrue2] at hm2
  have hm1_p := sep_pack_hdr_tail hm1
  have hm2_p := sep_pack_hdr_tail hm2
  obtain ⟨m_h1, m_t1, hm1_u, hdj1, hm_h1, hm_t1⟩ := sep_iff.mp hm1_p
  obtain ⟨m_h2, m_t2, hm2_u, hdj2, hm_h2, hm_t2⟩ := sep_iff.mp hm2_p
  obtain ⟨hd1, hdd1, hnon1, hhd1_at⟩ := fullHdr_of_dimacs_range hbs1_3 hfit_h1152 hm_h1
  obtain ⟨hd2, hdd2, hnon2, hhd2_at⟩ := fullHdr_of_dimacs_range hbs2_3 hfit_h1152 hm_h2
  have hnon_eq : ∀ q < 144, q ∉ fullHdrDataPtrQs →
      (hd1.toBytes.drop (8 * q)).take 8 = (hd2.toBytes.drop (8 * q)).take 8 := by
    intro q hq hnotin
    rw [hnon1 q hq hnotin, hnon2 q hq hnotin]
    by_cases hq4 : q < 4
    · simp only [hq4, ↓reduceIte]
    · simp only [hq4, ↓reduceIte]
      exact hscal_bs3 q (by omega) hq hnotin
  obtain ⟨hdc_eq, hec_eq, har_eq⟩ := initArenasUpd_eq_of_eq_outside_41 hnon_eq hdr_addr
    max_v.toNat adyn.toNat
  have h56_notin : (56 : Nat) ∉ fullHdrDataPtrQs := by decide
  have h113_notin : (113 : Nat) ∉ fullHdrDataPtrQs := by decide
  have hd1_dc : hd1.delayed_cap = dc := by
    have hs := hnon1 56 (by decide) h56_notin
    simp only [show ¬(56 < 4) by decide, ↓reduceIte, hdc_slot] at hs
    rw [fullHdrToBytes_eq_wordsToBytes hd1, wordsToBytes_slice
      (by rw [fullHdrWords_length]; decide)] at hs
    exact bv64_of_toBytes_eq' hs
  have hd1_ec : hd1.extend_cap = ec := by
    have hs := hnon1 113 (by decide) h113_notin
    simp only [show ¬(113 < 4) by decide, ↓reduceIte, hec_slot] at hs
    rw [fullHdrToBytes_eq_wordsToBytes hd1, wordsToBytes_slice
      (by rw [fullHdrWords_length]; decide)] at hs
    exact bv64_of_toBytes_eq' hs
  let hd_ar := initArenasUpd hd1 hdr_addr max_v.toNat adyn.toNat
  let R_tail : Mem 64 → Prop := bytes inPtr cnfBytes ⋆ Eq (tail.At (hdr_addr + 1152#64))
  have hm1_ar_in : (Eq (hd1.At hdr_addr) ⋆ R_tail) m1_3 :=
    sep_iff.mpr ⟨m_h1, m_t1, hm1_u, hdj1, hhd1_at, hm_t1⟩
  have hm2_ar_in : (Eq (hd2.At hdr_addr) ⋆ R_tail) m2_3 :=
    sep_iff.mpr ⟨m_h2, m_t2, hm2_u, hdj2, hhd2_at, hm_t2⟩
  have hwp_ar1 : fullEnv "kissat_init_arenas" [i64, i64, i64, i64] []
      (hdr_addr, hdr_addr, max_v, adyn, ()) m1_3 (fun _ m' => (Eq (hd_ar.At hdr_addr) ⋆ R_tail) m')
      (fun _ _ _ _ => False) :=
    fullEnv_has_init_arenas _ _ _ _
      ⟨hd1, R_tail, hmaxv_lt, by rw [hd1_dc]; exact hdc_lt, by rw [hd1_ec]; exact hec_lt,
       hm1_ar_in, fun _ hm' => hm'⟩
  have hwp_ar2 : fullEnv "kissat_init_arenas" [i64, i64, i64, i64] []
      (hdr_addr, hdr_addr, max_v, adyn, ()) m2_3 (fun _ m' => (Eq (hd_ar.At hdr_addr) ⋆ R_tail) m')
      (fun _ _ _ _ => False) :=
    fullEnv_has_init_arenas _ _ _ _
      ⟨hd2, R_tail, hmaxv_lt, by rw [← hdc_eq, hd1_dc]; exact hdc_lt,
       by rw [← hec_eq, hd1_ec]; exact hec_lt, hm2_ar_in,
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
  rw [hdet_ar1] at hm_ar1
  rw [hdet_ar2] at hm_ar2
  have hm_eq : m_ar1 = m_ar2 := by
    change (Eq (hd_ar.At hdr_addr) ⋆ (Eq (cnfBytes.At inPtr) ⋆
        Eq (tail.At (hdr_addr + 1152#64)))) m_ar1 at hm_ar1
    change (Eq (hd_ar.At hdr_addr) ⋆ (Eq (cnfBytes.At inPtr) ⋆
        Eq (tail.At (hdr_addr + 1152#64)))) m_ar2 at hm_ar2
    exact sep_eq_uniq3 (sep_cast hm_ar1 (by ac_rfl)) (sep_cast hm_ar2 (by ac_rfl))
  dsimp only [wp] at hwp1
  obtain ⟨P1, E1, hcall1, hcont1, _⟩ := hwp1
  have hwp_k := hcont1 () m_ar1 (runEnv_call_extract fnMem_initArenas hrun_ar1' hcall1)
  rw [hm_eq] at hwp_k
  dsimp only [wp]
  exact ⟨fun _ m' => m' = m_ar2, fun _ _ _ _ => False,
    runEnv_call_intro fnMem_initArenas hrun_ar2' rfl,
    fun r _ h => by cases r; subst h; exact hwp_k, fun _ _ _ _ h => nomatch h⟩

local macro "wp_unfold_at " h:Lean.Parser.Tactic.locationHyp : tactic =>
  `(tactic| simp only [
    LeanQbe.T.op1_eq_mk, LeanQbe.T.op2_eq_mk, LeanQbe.T.op3_eq_mk,
    LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
    LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_shl_eq, LeanQbe.T.wp_let_cmp_eq,
    LeanQbe.T.wp_load, LeanQbe.T.wp_store, LeanQbe.T.wp_jnz, LeanQbe.T.wp_jump,
    LeanQbe.T.wp_ret,
    LeanQbe.T.OpCode.eq, LeanQbe.T.OpCode.ne, LeanQbe.T.OpCode.ult, LeanQbe.T.OpCode.ule,
    LeanQbe.T.OpCode.ugt, LeanQbe.T.OpCode.uge,
    LeanQbe.T.vals_nil, LeanQbe.T.vals_cons, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm,
    LeanQbe.T.Blocks.get_here, LeanQbe.T.Blocks.get_there,
    LeanQbe.T.Ty.hasFloat_vec, LeanQbe.T.Ty.hasFloat,
    LeanQbe.T.evalBits_eq_beq, LeanQbe.T.evalBits_ne_bne,
    LeanQbe.T.evalBits_ult_eq, LeanQbe.T.evalBits_ule_eq,
    LeanQbe.T.evalBits_ugt_eq, LeanQbe.T.evalBits_uge_eq,
    LeanQbe.T.lift1, LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.shl_three,
    cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true] at $h)

private theorem writeU64Slot_slice_eq {bs1 bs2 : List UInt8} {q₀ q : Nat} (v : BitVec 64)
    (hbs1 : bs1.length = 1152) (hbs2 : bs2.length = 1152) (_hq0 : 8 * q₀ + 8 ≤ 1152)
    (h12 : (bs1.drop (8 * q)).take 8 = (bs2.drop (8 * q)).take 8) :
    ((writeU64Slot bs1 (8 * q₀) v).drop (8 * q)).take 8 =
      ((writeU64Slot bs2 (8 * q₀) v).drop (8 * q)).take 8 := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop,
      List.getElem?_drop]
    unfold writeU64Slot
    by_cases hlt : 8 * q + k < 1152
    · rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx, hbs1]; exact hlt),
        List.getElem?_eq_getElem (by rw [List.length_mapIdx, hbs2]; exact hlt),
        List.getElem_mapIdx, List.getElem_mapIdx]
      split
      · rename_i h_in
        rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)]
        rfl
      · have hslice : bs1[8 * q + k]? = bs2[8 * q + k]? := by
          have := congrArg (·[k]?) h12
          simpa only [List.getElem?_take_of_lt hk, List.getElem?_drop] using this
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          Option.some.injEq] at hslice
        exact congrArg some hslice
    · rw [List.getElem?_eq_none (by rw [List.length_mapIdx, hbs1]; omega),
        List.getElem?_eq_none (by rw [List.length_mapIdx, hbs2]; omega)]
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [List.length_take]; omega)]

private theorem writeU64Slot_slice_neq {bs : List UInt8} {q₀ q : Nat} (v : BitVec 64)
    (hbs : bs.length = 1152) (hne : q₀ ≠ q) :
    ((writeU64Slot bs (8 * q₀) v).drop (8 * q)).take 8 = (bs.drop (8 * q)).take 8 := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop,
      List.getElem?_drop]
    unfold writeU64Slot
    by_cases hlt : 8 * q + k < 1152
    · rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx, hbs]; exact hlt),
        List.getElem?_eq_getElem (by rw [hbs]; exact hlt), List.getElem_mapIdx]
      have hnc : ¬(8 * q₀ ≤ 8 * q + k ∧ 8 * q + k < 8 * q₀ + 8) := by omega
      simp [hnc]
    · rw [List.getElem?_eq_none (by rw [List.length_mapIdx, hbs]; omega),
        List.getElem?_eq_none (by rw [hbs]; omega)]
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [List.length_take]; omega)]

private theorem writeU64Slot_slice_self {bs : List UInt8} {q : Nat} (v : BitVec 64)
    (hbs : bs.length = 1152) (hq : 8 * q + 8 ≤ 1152) :
    ((writeU64Slot bs (8 * q) v).drop (8 * q)).take 8 = Int.toBytes 8 v.toInt := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
    unfold writeU64Slot
    rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx, hbs]; omega), List.getElem_mapIdx]
    have hc : 8 * q ≤ 8 * q + k ∧ 8 * q + k < 8 * q + 8 := by omega
    simp only [hc, and_self, ↓reduceIte, show 8 * q + k - 8 * q = k by omega]
    rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]; rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)]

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

private theorem join2_ec_sc_dn_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m₁ m₂ : Mem 64} {b : Tup Val [i64, i64, i64] → Expr Val Cont rs}
    {ec sc dn : Val i64}
    (h1 : wpHold Γ Q X b (ec, sc, dn, ()) m₁)
    (hstep : wp Γ Q X (b (ec, sc, dn, ())) m₁ → wp Γ Q X (b (ec, sc, dn, ())) m₂) :
    wp Γ Q X ((Blocks.cons b .nil).get .here (ec, sc, dn, ())) m₂ :=
  hstep h1

private theorem ite_wp_dc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {P : Prop} [Decidable P] {b : Tup Val [i64] → Expr Val Cont rs} {v₁ v₂ : Val i64}
    (ht : P → wpHold Γ Q X b (v₁, ()) m) (hf : ¬P → wpHold Γ Q X b (v₂, ()) m) :
    wp Γ Q X (b (if P then v₁ else v₂, ())) m := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]; exact ht hP
  · simp only [hP, ↓reduceIte]; exact hf hP

private theorem wp_let_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {args : Tup (Arg Val) [i32]} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := args } k) m) :
    ∃ v : Val i64, v = args.1.val.signExtend 64 ∧ wp Γ Q X (k (v, ())) m :=
  ⟨args.1.val.signExtend 64, rfl,
    (LeanQbe.T.wp_let_sext_eq 32 64 args k (Γ := Γ) (Q := Q) (X := X) (m := m)).mp h⟩

private theorem wp_let_shl64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.shl i64, args := args } k) m) :
    ∃ v : Val i64, v = args.1.val <<< (args.2.1.val.toNat % 64) ∧ wp Γ Q X (k (v, ())) m :=
  ⟨args.1.val <<< (args.2.1.val.toNat % 64), rfl, by
    rw [LeanQbe.T.wp_let_shl_eq i64 args k] at h; simpa [Ty.hasFloat, lift2] using h⟩

private theorem wp_let_add64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64, args := args } k) m) :
    ∃ v : Val i64, v = args.1.val + args.2.1.val ∧ wp Γ Q X (k (v, ())) m :=
  ⟨args.1.val + args.2.1.val, rfl, by
    rw [LeanQbe.T.wp_let_add_eq i64 args k] at h; simpa [Ty.hasFloat, lift2] using h⟩

private theorem wp_let_mul64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := args } k) m) :
    ∃ v : Val i64, v = args.1.val * args.2.1.val ∧ wp Γ Q X (k (v, ())) m :=
  ⟨args.1.val * args.2.1.val, rfl, by
    rw [LeanQbe.T.wp_let_mul_eq i64 args k] at h; simpa [Ty.hasFloat, lift2] using h⟩

private theorem wp_let_ult64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hm : Ty.bool = i64.mask} {args : Tup (Arg Val) [i64, i64]}
    {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (h : wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool hm, args := args } k) m) :
    ∃ b : Bool, b = args.1.val.ult args.2.1.val ∧ wp Γ Q X (k (b, ())) m :=
  ⟨args.1.val.ult args.2.1.val, rfl, by
    rw [LeanQbe.T.wp_let_cmp_eq] at h
    simpa [Ty.hasFloat, liftCmp, evalBits_ult_eq] using h⟩

private theorem wp_let_ugt64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hm : Ty.bool = i64.mask} {args : Tup (Arg Val) [i64, i64]}
    {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (h : wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool hm, args := args } k) m) :
    ∃ b : Bool, b = args.2.1.val.ult args.1.val ∧ wp Γ Q X (k (b, ())) m :=
  ⟨args.2.1.val.ult args.1.val, rfl, by
    rw [LeanQbe.T.wp_let_cmp_eq] at h
    simpa [Ty.hasFloat, liftCmp, evalBits_ugt_eq] using h⟩

private theorem wp_let_uge64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hm : Ty.bool = i64.mask} {args : Tup (Arg Val) [i64, i64]}
    {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (h : wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool hm, args := args } k) m) :
    ∃ b : Bool, b = args.2.1.val.ule args.1.val ∧ wp Γ Q X (k (b, ())) m :=
  ⟨args.2.1.val.ule args.1.val, rfl, by
    rw [LeanQbe.T.wp_let_cmp_eq] at h
    simpa [Ty.hasFloat, liftCmp, evalBits_uge_eq] using h⟩

private theorem wp_let_sub64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.sub i64, args := args } k) m) :
    ∃ v : Val i64, v = args.1.val - args.2.1.val ∧ wp Γ Q X (k (v, ())) m :=
  ⟨args.1.val - args.2.1.val, rfl, by
    rw [LeanQbe.T.wp_let_sub_eq i64 args k] at h; simpa [Ty.hasFloat, lift2] using h⟩

private theorem wp_store_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {v : Arg Val t} {a : Arg Val i64} {k : Expr Val Cont rs}
    (h : wp Γ Q X (.store v a k) m) :
    storeOk m t a.val ∧ wp Γ Q X k (storeMem m t a.val v.val) := by
  simpa [LeanQbe.T.wp_store] using h

private theorem wp_jnz_fwd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (h : wp Γ Q X (.jnz c t e) m) :
    (c.val = true → wp Γ Q X t m) ∧ (c.val = false → wp Γ Q X e m) := by
  simpa [LeanQbe.T.wp_jnz] using h

private theorem wp_jump_fwd {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J : Cont ts} {args : Tup (Arg Val) ts}
    (h : wp Γ Q X (.jump J args) m) : J (vals args) m :=
  h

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
      max_v.toNat < 2 * dimacsBound ∧
      fmax.toNat = Spec.Internal.fullFixedBytes max_v.toNat ∧
      rem.toNat = avail.toNat - Spec.Internal.fullFixedBytes max_v.toNat ∧
      nc * 40 + 136 ≤ rem.toNat ∧
      ext_cap.toNat ≤ 4194304 ∧ (rem.toNat < 8192 → ext_cap = 0#64) ∧
      4 * ext_cap.toNat ≤ rem.toNat / 8 ∧
      scr_cap.toNat ≤ 67108864 ∧ (rem.toNat < 8192 → scr_cap = 0#64) ∧
      4 * scr_cap.toNat ≤ rem.toNat / 4 := by
  have hwp_maxv : fullEnv "kissat_calc_max_vars" [i64, i64, i64, i64] [i64]
      (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ()) ∅
      (fun r m' => m' = ∅ ∧ mv ≤ r.1.toNat ∧ r.1.toNat < 2 * dimacsBound ∧
        Spec.Internal.fullFixedBytes r.1.toNat + nc * 40 + 136 ≤ avail.toNat)
      (fun _ _ _ _ => False) :=
    fullEnv_has_calc_max_vars _ _ _ _
      ⟨by rw [hmv_bv]; exact hmv_lt, by rw [hnc_bv]; exact hnc_lt,
       by rw [hmv_bv]; exact hf0_nat, by rw [hnc_bv, hf0_nat]; exact hge_tot,
       fun r h1 h2 h3 => ⟨rfl, by rw [hmv_bv] at h1; exact h1, h2,
         by rw [hnc_bv] at h3; exact h3⟩⟩
  obtain ⟨⟨hm_mv0, hmv_ge, hmaxv_lt, hmaxv_sz⟩, f_mv, hrun_mv0⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_calcMaxVars hwp_maxv
  obtain ⟨max_v, hm_mv_det⟩ : ∃ max_v,
      detOutcome kissatModule Src.Internal.fns[5]
        (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ()) ∅ = ((max_v, ()), ∅) :=
    ⟨_, Prod.ext rfl hm_mv0⟩
  have hrun_mv0' : interpFn kissatModule f_mv Src.Internal.fns[5]
      (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ()) ∅ = .ok (max_v, ()) ∅ := by
    simpa [hm_mv_det] using hrun_mv0
  rw [hm_mv_det] at hmv_ge hmaxv_lt hmaxv_sz
  dsimp only at hmv_ge hmaxv_lt hmaxv_sz
  have hwp_fmax : fullEnv "kissat_fixed_bytes" [i64] [i64] (max_v, ()) ∅
      (fun r m' => r = (BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ()) ∧
        m' = ∅) (fun _ _ _ _ => False) :=
    fullEnv_has_fixed_bytes _ _ _ _ ⟨hmaxv_lt, rfl, rfl⟩
  obtain ⟨⟨hr_fm, hm_fm⟩, f_fm, hrun_fm0⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_fixedBytes hwp_fmax
  rw [hr_fm, hm_fm] at hrun_fm0
  let fmax := BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)
  let rem := avail - fmax
  have hfx_lt : Spec.Internal.fullFixedBytes max_v.toNat < 2 ^ 64 :=
    Nat.lt_trans (Proofs.Internal.fullFixedBytes_lt hmaxv_lt) (by decide)
  have hfmax_nat : fmax.toNat = Spec.Internal.fullFixedBytes max_v.toNat := by
    dsimp only [fmax]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfx_lt]
  have hfmax_le : fmax ≤ avail := by
    rw [BitVec.le_def, hfmax_nat]; have := hmaxv_sz; omega
  have hrem_nat : rem.toNat = avail.toNat - Spec.Internal.fullFixedBytes max_v.toNat := by
    rw [show rem = avail - fmax from rfl, BitVec.toNat_sub_of_le hfmax_le, hfmax_nat]
  have hnc_rem : nc * 40 + 136 ≤ rem.toNat := by rw [hrem_nat]; omega
  have hwp_ext : fullEnv "kissat_calc_extend_cap" [i64] [i64] (rem, ()) ∅
      (fun r m' => m' = ∅ ∧ r.1.toNat ≤ 4194304 ∧
        (rem.toNat < 8192 → r.1 = 0#64) ∧ 4 * r.1.toNat ≤ rem.toNat / 8)
      (fun _ _ _ _ => False) :=
    fullEnv_has_calc_extend_cap _ _ _ _ fun r h1 h2 h3 => ⟨rfl, h1, h2, h3⟩
  obtain ⟨⟨hm_ex0, hec_bnd, hec_0, hec_sz⟩, f_ex, hrun_ex0⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_calcExtendCap hwp_ext
  obtain ⟨ext_cap, hm_ex_det⟩ : ∃ ext_cap,
      detOutcome kissatModule Src.Internal.fns[6] (rem, ()) ∅ = ((ext_cap, ()), ∅) :=
    ⟨_, Prod.ext rfl hm_ex0⟩
  have hrun_ex0' : interpFn kissatModule f_ex Src.Internal.fns[6] (rem, ()) ∅ =
      .ok (ext_cap, ()) ∅ := by simpa [hm_ex_det] using hrun_ex0
  rw [hm_ex_det] at hec_bnd hec_0 hec_sz
  have hwp_scr : fullEnv "kissat_calc_scratch_cap" [i64] [i64] (rem, ()) ∅
      (fun r m' => m' = ∅ ∧ r.1.toNat ≤ 67108864 ∧
        (rem.toNat < 8192 → r.1 = 0#64) ∧ 4 * r.1.toNat ≤ rem.toNat / 4)
      (fun _ _ _ _ => False) :=
    fullEnv_has_calc_scratch_cap _ _ _ _ fun r h1 h2 h3 => ⟨rfl, h1, h2, h3⟩
  obtain ⟨⟨hm_sc0, hsc_bnd, hsc_0, hsc_sz⟩, f_sc, hrun_sc0⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_calcScratchCap hwp_scr
  obtain ⟨scr_cap, hm_sc_det⟩ : ∃ scr_cap,
      detOutcome kissatModule Src.Internal.fns[7] (rem, ()) ∅ = ((scr_cap, ()), ∅) :=
    ⟨_, Prod.ext rfl hm_sc0⟩
  have hrun_sc0' : interpFn kissatModule f_sc Src.Internal.fns[7] (rem, ()) ∅ =
      .ok (scr_cap, ()) ∅ := by simpa [hm_sc_det] using hrun_sc0
  rw [hm_sc_det] at hsc_bnd hsc_0 hsc_sz
  exact ⟨max_v, ext_cap, scr_cap, f_mv, f_fm, f_ex, f_sc, hrun_mv0', hrun_fm0, hrun_ex0',
    hrun_sc0', hmaxv_lt, hfmax_nat, hrem_nat, hnc_rem, hec_bnd, hec_0, hec_sz, hsc_bnd, hsc_0,
    hsc_sz⟩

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
  have h56_notin : (56 : Nat) ∉ fullHdrDataPtrQs := by decide
  have h113_notin : (113 : Nat) ∉ fullHdrDataPtrQs := by decide
  have h116_notin : (116 : Nat) ∉ fullHdrDataPtrQs := by decide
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
  obtain ⟨_, hm1_1⟩ :=
    store_hdr_false_step hbs1 hfit_h1152 (by decide) (by decide) h56_notin hm1_sep
  obtain ⟨_, hm1_2⟩ :=
    store_hdr_false_step hbs1_1 hfit_h1152 (by decide) (by decide) h113_notin hm1_1
  obtain ⟨_, hm1_3⟩ :=
    store_hdr_false_step hbs1_2 hfit_h1152 (by decide) (by decide) h116_notin hm1_2
  obtain ⟨h2_1, hm2_1⟩ := store_hdr_false_step hbs2 hfit_h1152 (by decide) (by decide)
    h56_notin hm2_sep
  obtain ⟨h2_2, hm2_2⟩ := store_hdr_false_step hbs2_1 hfit_h1152 (by decide) (by decide)
    h113_notin hm2_1
  obtain ⟨h2_3, hm2_3⟩ := store_hdr_false_step hbs2_2 hfit_h1152 (by decide) (by decide)
    h116_notin hm2_2
  have htrue1 : hdrRangeMem hdr_addr bs1 4 140 true = hdrRangeMem hdr_addr bs1_3 4 140 true :=
    (hdrRangeMem_writeU64Slot_true h56_notin).trans
      ((hdrRangeMem_writeU64Slot_true h113_notin).trans (hdrRangeMem_writeU64Slot_true h116_notin))
  have htrue2 : hdrRangeMem hdr_addr bs2 4 140 true = hdrRangeMem hdr_addr bs2_3 4 140 true :=
    (hdrRangeMem_writeU64Slot_true h56_notin).trans
      ((hdrRangeMem_writeU64Slot_true h113_notin).trans (hdrRangeMem_writeU64Slot_true h116_notin))
  have hscal3 : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1_3.drop (8 * q)).take 8 = (bs2_3.drop (8 * q)).take 8 := fun q hq4 hq144 hq41 =>
    writeU64Slot_slice_eq sc hbs1_2 hbs2_2 (by decide)
      (writeU64Slot_slice_eq ec hbs1_1 hbs2_1 (by decide)
        (writeU64Slot_slice_eq dc hbs1 hbs2 (by decide) (hscal_bs q hq4 hq144 hq41)))
  have hdc_sl : (bs1_3.drop (8 * 56)).take 8 = Int.toBytes 8 dc.toInt := by
    have h0 := writeU64Slot_slice_self (bs := bs1) (q := 56) dc hbs1 (by decide)
    have h1 := writeU64Slot_slice_neq (bs := bs1_1) (q₀ := 113) (q := 56) ec hbs1_1 (by decide)
    have h2 := writeU64Slot_slice_neq (bs := bs1_2) (q₀ := 116) (q := 56) sc hbs1_2 (by decide)
    exact h2.trans (h1.trans h0)
  have hec_sl : (bs1_3.drop (8 * 113)).take 8 = Int.toBytes 8 ec.toInt := by
    have h0 := writeU64Slot_slice_self (bs := bs1_1) (q := 113) ec hbs1_1 (by decide)
    have h2 := writeU64Slot_slice_neq (bs := bs1_2) (q₀ := 116) (q := 113) sc hbs1_2 (by decide)
    exact h2.trans h0
  exact ⟨hbs1_3, hbs2_3, h2_1, h2_2, h2_3, hm1_3, hm2_3, htrue1, htrue2, hscal3, hdc_sl, hec_sl⟩

private theorem initStateImpl_oom_single
    {inPtr cnf_end hdr_addr avail fuel f0 max_v ext_cap scr_cap : BitVec 64}
    {mv nc : Nat} {mTail m_post : Mem 64}
    {f_ph f_fb f_mv f_fm f_ex f_sc : Nat}
    (hph : interpFn kissatModule f_ph Src.Dimacs.fns[5] (inPtr, cnf_end, hdr_addr, ())
      mTail = .ok (true, ()) m_post)
    (hld_mv : loadVal m_post i64 hdr_addr = some (BitVec.ofNat 64 mv))
    (hld_nc : loadVal m_post i64 (hdr_addr + 8#64) = some (BitVec.ofNat 64 nc))
    (hrun_fb : interpFn kissatModule f_fb Src.Internal.fns[2] (BitVec.ofNat 64 mv, ())
      m_post = .ok (f0, ()) m_post)
    (hf1_f : avail.ult f0 = false)
    (hf2_f : (avail - f0).ult (BitVec.ofNat 64 nc * 40#64 + 136#64) = false)
    (hrun_mv : interpFn kissatModule f_mv Src.Internal.fns[5]
      (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ()) m_post = .ok (max_v, ()) m_post)
    (hrun_fm : interpFn kissatModule f_fm Src.Internal.fns[2] (max_v, ())
      m_post = .ok (BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ()) m_post)
    (hrun_ex : interpFn kissatModule f_ex Src.Internal.fns[6]
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ())
      m_post = .ok (ext_cap, ()) m_post)
    (hrun_sc : interpFn kissatModule f_sc Src.Internal.fns[7]
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ())
      m_post = .ok (scr_cap, ()) m_post)
    (h1 : let rem := avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)
      let dc : BitVec 64 := if 524288 ≤ rem.toNat then 4096#64 else 8#64
      let dyn := dc * 12#64 + ext_cap <<< 2 + scr_cap <<< 2
      rem.ult (dyn + BitVec.ofNat 64 nc * 40#64 + 136#64) = true)
    (h2 : let rem := avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)
      let dc : BitVec 64 := if 524288 ≤ rem.toNat then 4096#64 else 8#64
      let dyn := dc * 12#64 + ext_cap <<< 2 + scr_cap <<< 2
      let b_scr := (8388608#64).ult scr_cap
      let dn1 := if b_scr then (dc * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2 else dyn
      rem.ult (dn1 + BitVec.ofNat 64 nc * 40#64 + 136#64) = true)
    (h8192 : 8192 ≤ (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)).toNat)
    (hst : storeOk m_post i64 (hdr_addr + 760#64)) :
    ∃ f, interpFn kissatModule f fnInitStateImpl (inPtr, cnf_end, hdr_addr, avail, fuel, ())
      mTail = .ok (false, ()) (storeMem m_post i64 (hdr_addr + 760#64) 1#64) := by
  let fmax := BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)
  let rem := avail - fmax
  let dc : BitVec 64 := if 524288 ≤ rem.toNat then 4096#64 else 8#64
  let dyn := dc * 12#64 + ext_cap <<< 2 + scr_cap <<< 2
  let b_scr := (8388608#64).ult scr_cap
  let sc1 := if b_scr then 8388608#64 else scr_cap
  let dn1 := if b_scr then (dc * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2 else dyn
  have hu8 : ((8191#64).ult rem) = true := by
    change 8192 ≤ rem.toNat at h8192
    dsimp only [BitVec.ult]; rw [decide_eq_true_eq]
    have : (8191#64 : BitVec 64).toNat = 8191 := rfl; omega
  have hwp : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_state_impl_body
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) mTail
      (fun r m' => r = (false, ()) ∧ m' = storeMem m_post i64 (hdr_addr + 760#64) 1#64)
      (fun _ _ _ _ => False) := by
    unfold Func.wp Src.Internal.kissat_init_state_impl_body
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (true, ()) ∧ m' = m_post)
      fnMem_parseHeader hph ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, hm⟩; rw [hm]
    c0_hstraight
    refine jnz_true rfl ?_
    refine ⟨BitVec.ofNat 64 mv, hld_mv, ?_⟩
    c0_hstraight
    refine ⟨BitVec.ofNat 64 nc, hld_nc, ?_⟩
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (f0, ()) ∧ m' = m_post)
      fnMem_fixedBytes hrun_fb ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, hm⟩; rw [hm]
    c0_hstraight
    refine jnz_false hf1_f ?_
    c0_hstraight
    refine jnz_false hf2_f ?_
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (max_v, ()) ∧ m' = m_post)
      fnMem_calcMaxVars hrun_mv ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, hm⟩; rw [hm]
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (fmax, ()) ∧ m' = m_post)
      fnMem_fixedBytes hrun_fm ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, hm⟩; rw [hm]
    c0_hstraight
    refine wp_join_group (ts := [i64]) (fun xs md => xs = (dc, ()) ∧ md = m_post) ?_ ?_
    · rintro _ ⟨dc', ⟨⟩⟩ md ⟨hxs, hmd⟩
      rw [hmd]
      have hdc' : dc' = dc := congrArg Prod.fst hxs
      subst hdc'
      rw [Blocks.get_here]; dsimp only
      c0_hfast_nogrp
      refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (ext_cap, ()) ∧ m' = m_post)
        fnMem_calcExtendCap hrun_ex ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro _ _ ⟨rfl, hm⟩; rw [hm]
      c0_hfast_nogrp
      refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (scr_cap, ()) ∧ m' = m_post)
        fnMem_calcScratchCap hrun_sc ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro _ _ ⟨rfl, hm⟩; rw [hm]
      c0_hfast_nogrp
      refine wp_join_group (ts := [i64, i64, i64]) (fun _ _ => False) ?_ ?_
      · rintro _ _ _ h; exact False.elim h
      · intro _ _
        c0_hstraight
        refine jnz_true h1 ?_
        c0_hstraight
        refine wp_join_group (ts := [i64, i64]) (fun xs md => xs = (sc1, dn1, ()) ∧ md = m_post)
          ?_ ?_
        · rintro _ ⟨_, _, ⟨⟩⟩ md ⟨hxs3, hmd⟩
          rw [hmd]; cases hxs3
          rw [Blocks.get_here]; dsimp only
          c0_hstraight
          refine wp_join_group (ts := [i64, i64, i64]) (fun _ _ => False) ?_ ?_
          · rintro _ _ _ h; exact False.elim h
          · intro _ _
            c0_hstraight
            refine jnz_true h2 ?_
            c0_hstraight
            refine jnz_true hu8 ?_
            c0_hstraight
            exact ⟨hst, rfl, rfl⟩
        · intro J_mid hJ_mid
          c0_hstraight
          by_cases h3 : b_scr = true
          · refine jnz_true h3 ?_
            c0_hstraight
            exact hJ_mid (8388608#64, (dc * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2, ()) _
              ⟨by simp only [sc1, dn1, h3, ↓reduceIte], rfl⟩
          · have h3f := Bool.eq_false_iff.mpr h3
            refine jnz_false h3f ?_
            c0_hstraight
            exact hJ_mid (scr_cap, dyn, ()) _
              ⟨by simp only [sc1, dn1, h3f, Bool.false_eq_true, ↓reduceIte], rfl⟩
    · intro J_dc hJ_dc
      c0_hstraight
      by_cases h524 : 524288 ≤ rem.toNat
      · have hu : ((524287#64).ult rem) = true := by
          dsimp only [BitVec.ult]; rw [decide_eq_true_eq]
          have : (524287#64 : BitVec 64).toNat = 524287 := rfl; omega
        refine jnz_true hu ?_
        c0_hstraight
        exact hJ_dc (4096#64, ()) _ ⟨by simp only [dc, h524, ↓reduceIte], rfl⟩
      · have hu : ((524287#64).ult rem) = false := by
          dsimp only [BitVec.ult]; rw [decide_eq_false_iff_not]
          have : (524287#64 : BitVec 64).toNat = 524287 := rfl; omega
        refine jnz_false hu ?_
        c0_hstraight
        exact hJ_dc (8#64, ()) _ ⟨by simp only [dc, h524, ↓reduceIte], rfl⟩
  obtain ⟨f, r_out, m_out, hrun, hok⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_initStateImpl' hwp
  rw [hok.1, hok.2] at hrun
  exact ⟨f, hrun⟩

private theorem sep_dimacs_load_mv_nc {inPtr hdr_addr : BitVec 64} {mv nc : Nat}
    {cnfBytes bs_f bs_t tail : List UInt8} {d' : KissatDimacs} {m_r : Mem 64}
    (hdmv : d'.mv = BitVec.ofNat 64 mv) (hdnc : d'.nc = BitVec.ofNat 64 nc)
    (hm_r : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs_f 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m_r) :
    loadVal m_r i64 hdr_addr = some (BitVec.ofNat 64 mv) ∧
    loadVal m_r i64 (hdr_addr + 8#64) = some (BitVec.ofNat 64 nc) := by
  have hm_d := sep_dimacs_to_mv hm_r (dimacs_At_cells d' hdr_addr)
  have hm_nc := sep_mv_to_nc hm_d
  exact ⟨by rw [← hdmv]; exact loadVal_cell (by decide : i64.bytes ≤ 2 ^ 64) hm_d,
    by rw [← hdnc]; exact loadVal_cell (by decide : i64.bytes ≤ 2 ^ 64) hm_nc⟩

private theorem wp_step_oom_lt8192 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {rem : BitVec 64} {hm : Ty.bool = i64.mask} {t e : Expr Val Cont rs}
    (hlt : ¬ 8192 ≤ rem.toNat)
    (h : wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool hm,
               args := (Arg.var rem, Arg.imm 8192#64, ()) }
        fun p => .jnz (Arg.var p.1) t e) m) :
    wp Γ Q X e m := by
  obtain ⟨b8, hb8, hi_r⟩ := wp_let_uge64 h
  have hi_r := wp_jnz_fwd hi_r
  have hb8_f : b8 = false := by
    rw [hb8]; dsimp only [Arg.val, BitVec.ule]; rw [decide_eq_false_iff_not]
    have : (8192#64 : BitVec 64).toNat = 8192 := rfl; omega
  exact hi_r.2 hb8_f

private theorem initStateImpl_lockstep_oom
    {inPtr cnf_end hdr_addr avail fuel f0 max_v ext_cap scr_cap : BitVec 64}
    {mv nc : Nat} {cnfBytes bs1 bs2 tail : List UInt8}
    {d' : KissatDimacs} {mTail₁ mTail₂ m_ph1 m_rest1 m_rest2 : Mem 64}
    {f_ph1 f_ph2 f_fb1 f_fb2 f_mv1 f_mv2 f_fm1 f_fm2 f_ex1 f_ex2 f_sc1 f_sc2 : Nat}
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
    (hph1' : interpFn kissatModule f_ph1 Src.Dimacs.fns[5] (inPtr, cnf_end, hdr_addr, ())
      mTail₁ = .ok (true, ()) (m_ph1.union m_rest1))
    (hph2' : interpFn kissatModule f_ph2 Src.Dimacs.fns[5] (inPtr, cnf_end, hdr_addr, ())
      mTail₂ = .ok (true, ()) (m_ph1.union m_rest2))
    (hld_mv1 : loadVal (m_ph1.union m_rest1) i64 hdr_addr = some (BitVec.ofNat 64 mv))
    (hld_nc1 : loadVal (m_ph1.union m_rest1) i64 (hdr_addr + 8#64) = some (BitVec.ofNat 64 nc))
    (hld_mv2 : loadVal (m_ph1.union m_rest2) i64 hdr_addr = some (BitVec.ofNat 64 mv))
    (hld_nc2 : loadVal (m_ph1.union m_rest2) i64 (hdr_addr + 8#64) = some (BitVec.ofNat 64 nc))
    (hf1_f : avail.ult f0 = false)
    (hf2_f : (avail - f0).ult (BitVec.ofNat 64 nc * 40#64 + 136#64) = false)
    (hrun_fb1 : interpFn kissatModule f_fb1 Src.Internal.fns[2] (BitVec.ofNat 64 mv, ())
      (m_ph1.union m_rest1) = .ok (f0, ()) (m_ph1.union m_rest1))
    (hrun_fb2 : interpFn kissatModule f_fb2 Src.Internal.fns[2] (BitVec.ofNat 64 mv, ())
      (m_ph1.union m_rest2) = .ok (f0, ()) (m_ph1.union m_rest2))
    (hrun_mv1 : interpFn kissatModule f_mv1 Src.Internal.fns[5]
      (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ())
      (m_ph1.union m_rest1) = .ok (max_v, ()) (m_ph1.union m_rest1))
    (hrun_mv2 : interpFn kissatModule f_mv2 Src.Internal.fns[5]
      (avail, BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, f0, ())
      (m_ph1.union m_rest2) = .ok (max_v, ()) (m_ph1.union m_rest2))
    (hrun_fm1 : interpFn kissatModule f_fm1 Src.Internal.fns[2] (max_v, ())
      (m_ph1.union m_rest1) =
        .ok (BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ()) (m_ph1.union m_rest1))
    (hrun_fm2 : interpFn kissatModule f_fm2 Src.Internal.fns[2] (max_v, ())
      (m_ph1.union m_rest2) =
        .ok (BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ()) (m_ph1.union m_rest2))
    (hrun_ex1 : interpFn kissatModule f_ex1 Src.Internal.fns[6]
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ())
      (m_ph1.union m_rest1) = .ok (ext_cap, ()) (m_ph1.union m_rest1))
    (hrun_ex2 : interpFn kissatModule f_ex2 Src.Internal.fns[6]
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ())
      (m_ph1.union m_rest2) = .ok (ext_cap, ()) (m_ph1.union m_rest2))
    (hrun_sc1 : interpFn kissatModule f_sc1 Src.Internal.fns[7]
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ())
      (m_ph1.union m_rest1) = .ok (scr_cap, ()) (m_ph1.union m_rest1))
    (hrun_sc2 : interpFn kissatModule f_sc2 Src.Internal.fns[7]
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat), ())
      (m_ph1.union m_rest2) = .ok (scr_cap, ()) (m_ph1.union m_rest2))
    (h1 : let rem := avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)
      let dc : BitVec 64 := if 524288 ≤ rem.toNat then 4096#64 else 8#64
      let dyn := dc * 12#64 + ext_cap <<< 2 + scr_cap <<< 2
      rem.ult (dyn + BitVec.ofNat 64 nc * 40#64 + 136#64) = true)
    (h2 : let rem := avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)
      let dc : BitVec 64 := if 524288 ≤ rem.toNat then 4096#64 else 8#64
      let dyn := dc * 12#64 + ext_cap <<< 2 + scr_cap <<< 2
      let b_scr := (8388608#64).ult scr_cap
      let dn1 := if b_scr then (dc * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2 else dyn
      rem.ult (dn1 + BitVec.ofNat 64 nc * 40#64 + 136#64) = true)
    (h8192 : 8192 ≤ (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)).toNat) :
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
              Eq (tail.At (hdr_addr + 1152#64))) mTail₂')) := by
  have h95_notin : (95 : Nat) ∉ fullHdrDataPtrQs := by decide
  obtain ⟨hst1, hm1_oom⟩ :=
    store_hdr_false_step (v := 1#64) hbs1 hfit_h1152 (by decide) (by decide) h95_notin hm1_sep
  obtain ⟨hst2, hm2_oom⟩ :=
    store_hdr_false_step (v := 1#64) hbs2 hfit_h1152 (by decide) (by decide) h95_notin hm2_sep
  have h760 : BitVec.ofNat 64 (8 * 95) = 760#64 := rfl
  rw [h760] at hst1 hm1_oom hst2 hm2_oom
  obtain ⟨f1, h1'⟩ := initStateImpl_oom_single hph1' hld_mv1 hld_nc1 hrun_fb1 hf1_f hf2_f
    hrun_mv1 hrun_fm1 hrun_ex1 hrun_sc1 h1 h2 h8192 hst1
  obtain ⟨f2, h2'⟩ := initStateImpl_oom_single hph2' hld_mv2 hld_nc2 hrun_fb2 hf1_f hf2_f
    hrun_mv2 hrun_fm2 hrun_ex2 hrun_sc2 h1 h2 h8192 hst2
  rw [hdrRangeMem_writeU64Slot_true h95_notin] at hm1_oom hm2_oom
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
              Eq (tail.At (hdr_addr + 1152#64))) mTail₂')) := by
  have hfit_h1152 : hdr_addr.toNat + 1152 ≤ 2 ^ 64 := by omega
  have hmv_lt' : mv < 268435456 := by unfold dimacsBound at hmv_lt; exact hmv_lt
  have hnc_lt' : nc < 268435456 := by unfold dimacsBound at hnc_lt; exact hnc_lt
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
  have hm1_sep : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs1 4 140 true) ⋆
      Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_rest1) :=
    unpack_pair_mem hm_ph_sep hrest1_sep hdj_mr1
  have hm2_sep : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs2 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs2 4 140 true) ⋆
      Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_rest2) :=
    unpack_pair_mem hm_ph_sep hrest2_sep hdj_mr2
  have ⟨hld_mv1, hld_nc1⟩ := sep_dimacs_load_mv_nc hdmv hdnc hm1_sep
  have ⟨hld_mv2, hld_nc2⟩ := sep_dimacs_load_mv_nc hdmv hdnc hm2_sep
  obtain ⟨max_v, ext_cap, scr_cap, f_mv, f_fm, f_ex, f_sc, hrun_mv0', hrun_fm0, hrun_ex0',
    hrun_sc0', hmaxv_lt, hfmax_nat, hrem_nat, hnc_rem, hec_bnd, hec_0, hec_sz, hsc_bnd, hsc_0,
    hsc_sz⟩ := initStateImpl_pure_setup hmv_lt hnc_lt hmv_bv hnc_bv hf0_nat hge_tot
  let fmax := BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat)
  let rem := avail - fmax
  have hf1_f : avail.ult f0 = false := by
    dsimp only [BitVec.ult]; rw [decide_eq_false_iff_not, hf0_nat]; omega
  have hf2_f : (avail - f0).ult (BitVec.ofNat 64 nc * 40#64 + 136#64) = false := by
    dsimp only [BitVec.ult]; rw [decide_eq_false_iff_not]
    have : (avail - f0).toNat = avail.toNat - Spec.Internal.fullFixedBytes mv := by grind
    have : (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136 := by grind
    omega
  obtain ⟨f_fb1, hrun_fb1⟩ := eval_pure_call fnMem_fixedBytes (m := m_ph1.union m_rest1) hrun_f0
  obtain ⟨f_fb2, hrun_fb2⟩ := eval_pure_call fnMem_fixedBytes (m := m_ph1.union m_rest2) hrun_f0
  obtain ⟨f_mv1, hrun_mv1⟩ := eval_pure_call fnMem_calcMaxVars (m := m_ph1.union m_rest1) hrun_mv0'
  obtain ⟨f_mv2, hrun_mv2⟩ := eval_pure_call fnMem_calcMaxVars (m := m_ph1.union m_rest2) hrun_mv0'
  obtain ⟨f_fm1, hrun_fm1⟩ := eval_pure_call fnMem_fixedBytes (m := m_ph1.union m_rest1) hrun_fm0
  obtain ⟨f_fm2, hrun_fm2⟩ := eval_pure_call fnMem_fixedBytes (m := m_ph1.union m_rest2) hrun_fm0
  obtain ⟨f_ex1, hrun_ex1⟩ :=
    eval_pure_call fnMem_calcExtendCap (m := m_ph1.union m_rest1) hrun_ex0'
  obtain ⟨f_ex2, hrun_ex2⟩ :=
    eval_pure_call fnMem_calcExtendCap (m := m_ph1.union m_rest2) hrun_ex0'
  obtain ⟨f_sc1, hrun_sc1⟩ :=
    eval_pure_call fnMem_calcScratchCap (m := m_ph1.union m_rest1) hrun_sc0'
  obtain ⟨f_sc2, hrun_sc2⟩ :=
    eval_pure_call fnMem_calcScratchCap (m := m_ph1.union m_rest2) hrun_sc0'
  let dc : BitVec 64 := if 524288 ≤ rem.toNat then 4096#64 else 8#64
  let dyn := dc * 12#64 + ext_cap <<< 2 + scr_cap <<< 2
  let b_rem1 := rem.ult (dyn + BitVec.ofNat 64 nc * 40#64 + 136#64)
  let b_scr := (8388608#64).ult scr_cap
  let sc1 := if b_scr then 8388608#64 else scr_cap
  let dn1 := if b_scr then (dc * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2 else dyn
  let b_rem2 := rem.ult (dn1 + BitVec.ofNat 64 nc * 40#64 + 136#64)
  by_cases hoom : b_rem1 = true ∧ b_rem2 = true ∧ 8192 ≤ rem.toNat
  · exact initStateImpl_lockstep_oom hfit_h1152 hbs1 hbs2 hscal_bs hm1_sep hm2_sep hph1' hph2'
      hld_mv1 hld_nc1 hld_mv2 hld_nc2 hf1_f hf2_f hrun_fb1 hrun_fb2 hrun_mv1 hrun_mv2
      hrun_fm1 hrun_fm2 hrun_ex1 hrun_ex2 hrun_sc1 hrun_sc2 hoom.1 hoom.2.1 hoom.2.2
  rw [show fnInitStateImpl.body = Src.Internal.kissat_init_state_impl_body from rfl] at hwp1
  unfold Func.wp Src.Internal.kissat_init_state_impl_body at hwp1
  wp_unfold_at hwp1
  obtain ⟨_, _, hcall_ph, hcont_ph, _⟩ := hwp1
  have hwp1 := hcont_ph (true, ()) _ (runEnv_call_extract fnMem_parseHeader hph1' hcall_ph)
  wp_unfold_at hwp1
  have hwp1 := hwp1.1 rfl
  rcases hwp1 with ⟨mv', hlv_mv, hwp1⟩
  dsimp only [Arg.val] at hlv_mv
  rw [hld_mv1, Option.some.injEq] at hlv_mv; subst hlv_mv
  wp_unfold_at hwp1
  rcases hwp1 with ⟨nc', hlv_nc, hwp1⟩
  change loadVal _ i64 (hdr_addr + 8#64) = some nc' at hlv_nc
  rw [hld_nc1, Option.some.injEq] at hlv_nc; subst hlv_nc
  wp_unfold_at hwp1
  obtain ⟨_, _, hcall_fb, hcont_fb, _⟩ := hwp1
  have hwp1 := hcont_fb (f0, ()) _ (runEnv_call_extract fnMem_fixedBytes hrun_fb1 hcall_fb)
  wp_unfold_at hwp1
  have hwp1 := hwp1.2 hf1_f
  have hwp1 := hwp1.2 hf2_f
  obtain ⟨_, _, hcall_mv, hcont_mv, _⟩ := hwp1
  have hwp1 := hcont_mv (max_v, ()) _ (runEnv_call_extract fnMem_calcMaxVars hrun_mv1 hcall_mv)
  wp_unfold_at hwp1
  obtain ⟨_, _, hcall_fm, hcont_fm, _⟩ := hwp1
  have hwp1 := hcont_fm (fmax, ()) _ (runEnv_call_extract fnMem_fixedBytes hrun_fm1 hcall_fm)
  wp_unfold_at hwp1
  have hwp1 := wp_group_hold_elim hwp1
  wp_unfold_at hwp1
  have hwp2 : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_state_impl_body
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) mTail₂
      (fun r m' => r = r_is ∧ m' = mTail₁') (fun _ _ _ _ => False) := by
    unfold Func.wp Src.Internal.kissat_init_state_impl_body
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (true, ()) ∧ m' = m_ph1.union m_rest2)
      fnMem_parseHeader hph2' ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, rfl⟩
    c0_hstraight
    refine jnz_true rfl ?_
    refine ⟨BitVec.ofNat 64 mv, hld_mv2, ?_⟩
    c0_hstraight
    refine ⟨BitVec.ofNat 64 nc, hld_nc2, ?_⟩
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (f0, ()) ∧ m' = m_ph1.union m_rest2)
      fnMem_fixedBytes hrun_fb2 ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, rfl⟩
    c0_hstraight
    refine jnz_false hf1_f ?_
    c0_hstraight
    refine jnz_false hf2_f ?_
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (max_v, ()) ∧ m' = m_ph1.union m_rest2)
      fnMem_calcMaxVars hrun_mv2 ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, rfl⟩
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (fmax, ()) ∧ m' = m_ph1.union m_rest2)
      fnMem_fixedBytes hrun_fm2 ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, rfl⟩
    c0_hstraight
    refine wp_join_group (ts := [i64]) (fun xs md => xs = (dc, ()) ∧ md = m_ph1.union m_rest2)
      ?_ ?_
    · rintro _ ⟨dc', ⟨⟩⟩ md ⟨hxs, rfl⟩
      have hdc' : dc' = dc := congrArg Prod.fst hxs
      subst hdc'
      rw [Blocks.get_here]; dsimp only
      have hwp1_dc := ite_wp_dc
        (P := 524288 ≤ rem.toNat) (v₁ := 4096#64) (v₂ := 8#64)
        (fun (h524 : 524288 ≤ rem.toNat) => hwp1.1 (by
          dsimp only [Arg.val, liftCmp, CmpOp.evalBits, CmpOp.uge, evalBits_uge_eq, BitVec.ule]
          rw [decide_eq_true_eq]
          have : (524288#64 : BitVec 64).toNat = 524288 := rfl; exact h524))
        (fun (h524 : ¬ 524288 ≤ rem.toNat) => hwp1.2 (by
          dsimp only [Arg.val, liftCmp, CmpOp.evalBits, CmpOp.uge, evalBits_uge_eq, BitVec.ule]
          rw [decide_eq_false_iff_not]
          have : (524288#64 : BitVec 64).toNat = 524288 := rfl; exact h524))
      have hdc_lt : dc.toNat < dimacsBound := by
        by_cases h524 : 524288 ≤ rem.toNat <;> simp only [dc, h524, ↓reduceIte] <;>
          unfold dimacsBound <;> decide
      have hdb_le : 12 * dc.toNat + 40 ≤ rem.toNat := by
        by_cases h524 : 524288 ≤ rem.toNat <;> simp only [dc, h524, ↓reduceIte] <;> grind
      have hdb_eq : (dc * 12#64).toNat = 12 * dc.toNat := by
        unfold dimacsBound at hdc_lt; grind
      wp_unfold_at hwp1_dc
      obtain ⟨_, _, hcall_ex, hcont_ex, _⟩ := hwp1_dc
      have hwp1_dc := hcont_ex (ext_cap, ()) _
        (runEnv_call_extract fnMem_calcExtendCap hrun_ex1 hcall_ex)
      wp_unfold_at hwp1_dc
      obtain ⟨_, _, hcall_sc, hcont_sc, _⟩ := hwp1_dc
      have hwp1_dc := hcont_sc (scr_cap, ()) _
        (runEnv_call_extract fnMem_calcScratchCap hrun_sc1 hcall_sc)
      obtain ⟨p2_1, hp2_1, hwp1_dc⟩ := wp_let_sext32_64 hwp1_dc; dsimp only at hwp1_dc
      obtain ⟨sh1, hsh1, hwp1_dc⟩ := wp_let_shl64 hwp1_dc; dsimp only at hwp1_dc
      obtain ⟨s1, hs1, hwp1_dc⟩ := wp_let_add64 hwp1_dc; dsimp only at hwp1_dc
      obtain ⟨p2_2, hp2_2, hwp1_dc⟩ := wp_let_sext32_64 hwp1_dc; dsimp only at hwp1_dc
      obtain ⟨sh2, hsh2, hwp1_dc⟩ := wp_let_shl64 hwp1_dc; dsimp only at hwp1_dc
      obtain ⟨dyn1, hdyn1, hwp1_dc⟩ := wp_let_add64 hwp1_dc; dsimp only at hwp1_dc
      have hwp1_dc := wp_group_hold_elim hwp1_dc; dsimp only at hwp1_dc
      obtain ⟨nc40, hnc40, hwp1_dc⟩ := wp_let_mul64 hwp1_dc; dsimp only at hwp1_dc
      obtain ⟨dnc1, hdnc1, hwp1_dc⟩ := wp_let_add64 hwp1_dc; dsimp only at hwp1_dc
      obtain ⟨tot1, htot1, hwp1_dc⟩ := wp_let_add64 hwp1_dc; dsimp only at hwp1_dc
      obtain ⟨b1, hb1, hwp1_dc⟩ := wp_let_ult64 hwp1_dc; dsimp only at hwp1_dc
      have hwp1_dc := wp_jnz_fwd hwp1_dc
      simp only [Arg.val_var] at hb1
      have hsh1' : sh1 = ext_cap <<< 2 := by rw [hsh1, hp2_1]; dsimp [Arg.val]
      have hsh2' : sh2 = scr_cap <<< 2 := by rw [hsh2, hp2_2]; dsimp [Arg.val]
      have hdyn1' : dyn1 = dc * 12#64 + ext_cap <<< 2 + scr_cap <<< 2 := by
        rw [hdyn1, hs1, hsh1', hsh2']; rfl
      have hb1_eq : b1 = rem.ult (dc * 12#64 + ext_cap <<< 2 + scr_cap <<< 2 +
          BitVec.ofNat 64 nc * 40#64 + 136#64) := by
        rw [hb1, htot1, hdnc1, hdyn1', hnc40]; rfl
      dsimp only [Arg.val] at hwp1_dc
      rw [hb1_eq] at hwp1_dc
      c0_hfast_nogrp
      refine ⟨_, _, runEnv_call_intro
          (P := fun r m' => r = (ext_cap, ()) ∧ m' = m_ph1.union m_rest2)
        fnMem_calcExtendCap hrun_ex2 ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro _ _ ⟨rfl, rfl⟩
      c0_hfast_nogrp
      refine ⟨_, _, runEnv_call_intro
          (P := fun r m' => r = (scr_cap, ()) ∧ m' = m_ph1.union m_rest2)
        fnMem_calcScratchCap hrun_sc2 ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro _ _ ⟨rfl, rfl⟩
      c0_hfast_nogrp
      let ec := if b_rem1 then (if b_rem2 then 0#64 else ext_cap) else ext_cap
      let sc := if b_rem1 then (if b_rem2 then 0#64 else sc1) else scr_cap
      let dn := if b_rem1 then (if b_rem2 then dc * 12#64 else dn1) else dyn
      have hec_lt : ec.toNat < dimacsBound := by
        unfold dimacsBound; dsimp only [ec]
        split
        · split
          · decide
          · exact Nat.lt_of_le_of_lt hec_bnd (by decide)
        · exact Nat.lt_of_le_of_lt hec_bnd (by decide)
      have hsc_lt : sc.toNat < dimacsBound := by
        unfold dimacsBound; dsimp only [sc, sc1]
        split
        · split
          · decide
          · split
            · decide
            · exact Nat.lt_of_le_of_lt hsc_bnd (by decide)
        · exact Nat.lt_of_le_of_lt hsc_bnd (by decide)
      refine wp_join_group (ts := [i64, i64, i64])
        (fun xs md => xs = (ec, sc, dn, ()) ∧ md = m_ph1.union m_rest2) ?_ ?_
      · rintro _ xs md ⟨rfl, rfl⟩
        refine join2_ec_sc_dn_wp (m₁ := m_ph1.union m_rest1) ?_ ?_
        · by_cases h1 : b_rem1 = true
          · have hm := wp_group_join_elim (hwp1_dc.1 h1); dsimp only at hm
            obtain ⟨bs, hbs, hm⟩ := wp_let_ugt64 hm; dsimp only at hm
            have hm := wp_jnz_fwd hm; dsimp only [Arg.val] at hm
            have hbs_eq : bs = b_scr := hbs
            rw [hbs_eq] at hm
            by_cases h3 : b_scr = true
            · have hm1 := hm.1 h3
              obtain ⟨q1, hq1, hm1⟩ := wp_let_sext32_64 hm1; dsimp only at hm1
              obtain ⟨q2, hq2, hm1⟩ := wp_let_shl64 hm1; dsimp only at hm1
              obtain ⟨q3, hq3, hm1⟩ := wp_let_add64 hm1; dsimp only at hm1
              obtain ⟨q4, hq4, hm1⟩ := wp_let_sext32_64 hm1; dsimp only at hm1
              obtain ⟨q5, hq5, hm1⟩ := wp_let_shl64 hm1; dsimp only at hm1
              obtain ⟨q6, hq6, hm1⟩ := wp_let_add64 hm1; dsimp only at hm1
              have hq6_eq : q6 = dn1 := by
                have hq2' : q2 = ext_cap <<< 2 := by rw [hq2, hq1]; dsimp [Arg.val]
                have hq5' : q5 = 8388608#64 <<< 2 := by rw [hq5, hq4]; dsimp [Arg.val]
                rw [hq6, hq3, hq2', hq5']
                simp only [dn1, h3, ↓reduceIte]; rfl
              have hi := wp_group_join_elim hm1; dsimp only at hi
              obtain ⟨u1, hu1, hi⟩ := wp_let_mul64 hi; dsimp only at hi
              obtain ⟨u2, hu2, hi⟩ := wp_let_add64 hi; dsimp only at hi
              obtain ⟨u3, hu3, hi⟩ := wp_let_add64 hi; dsimp only at hi
              obtain ⟨u4, hu4, hi⟩ := wp_let_ult64 hi; dsimp only at hi
              have hi := wp_jnz_fwd hi; dsimp only [Arg.val] at hi
              have hu4_eq : u4 = b_rem2 := by
                rw [hu4, hu3, hu2, hu1, hq6_eq]; rfl
              rw [hu4_eq] at hi
              by_cases h2 : b_rem2 = true
              · have hi' := wp_jump_fwd
                  (wp_step_oom_lt8192 (fun h => hoom ⟨h1, h2, h⟩) (hi.1 h2))
                dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm] at hi'
                exact wpHold_arg3_eq (wp_jump_fwd hi')
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [ec, h1, h2, ↓reduceIte]; try rfl)
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [sc, h1, h2, ↓reduceIte]; try rfl)
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [dn, h1, h2, ↓reduceIte]; try rfl)
              · have h2f := Bool.eq_false_iff.mpr h2
                have hi' := wp_jump_fwd (hi.2 h2f)
                dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm] at hi'
                exact wpHold_arg3_eq (wp_jump_fwd hi')
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [ec, h1, h2f, Bool.false_eq_true, ↓reduceIte]; try rfl)
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [sc, sc1, h1, h3, h2f, Bool.false_eq_true, ↓reduceIte]; try rfl)
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      rw [hq6_eq]; simp only [dn, dn1, h1, h3, h2f, Bool.false_eq_true, ↓reduceIte]
                      try rfl)
            · have h3f := Bool.eq_false_iff.mpr h3
              have hdn1_eq : dyn = dn1 := by simp only [dn1, h3f, Bool.false_eq_true, ↓reduceIte]
              have hi := wp_group_join_elim (hm.2 h3f); dsimp only at hi
              obtain ⟨u1, hu1, hi⟩ := wp_let_mul64 hi; dsimp only at hi
              obtain ⟨u2, hu2, hi⟩ := wp_let_add64 hi; dsimp only at hi
              obtain ⟨u3, hu3, hi⟩ := wp_let_add64 hi; dsimp only at hi
              obtain ⟨u4, hu4, hi⟩ := wp_let_ult64 hi; dsimp only at hi
              have hi := wp_jnz_fwd hi; dsimp only [Arg.val] at hi
              have hu4_eq : u4 = b_rem2 := by
                rw [hu4, hu3, hu2, hu1]
                dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                rw [hdyn1']
                simp only [b_rem2, dn1, dyn, rem, h3f, Bool.false_eq_true, ↓reduceIte]; rfl
              rw [hu4_eq] at hi
              by_cases h2 : b_rem2 = true
              · have hi' := wp_jump_fwd
                  (wp_step_oom_lt8192 (fun h => hoom ⟨h1, h2, h⟩) (hi.1 h2))
                dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm] at hi'
                exact wpHold_arg3_eq (wp_jump_fwd hi')
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [ec, h1, h2, ↓reduceIte]; try rfl)
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [sc, h1, h2, ↓reduceIte]; try rfl)
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [dn, h1, h2, ↓reduceIte]; try rfl)
              · have h2f := Bool.eq_false_iff.mpr h2
                have hi' := wp_jump_fwd (hi.2 h2f)
                dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm] at hi'
                exact wpHold_arg3_eq (wp_jump_fwd hi')
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [ec, h1, h2f, Bool.false_eq_true, ↓reduceIte]; try rfl)
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      simp only [sc, sc1, h1, h3f, h2f, Bool.false_eq_true, ↓reduceIte]; try rfl)
                  (by dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
                      rw [hdyn1']; simp only [dn, dn1, h1, h3f, h2f, Bool.false_eq_true,
                        ↓reduceIte]; try rfl)
          · have h1f := Bool.eq_false_iff.mpr h1
            exact wpHold_arg3_eq (hwp1_dc.2 h1f)
              (by dsimp only [Arg.val]; simp only [ec, h1f, Bool.false_eq_true, ↓reduceIte])
              (by dsimp only [Arg.val]; simp only [sc, h1f, Bool.false_eq_true, ↓reduceIte])
              (by dsimp only [Arg.val]; rw [hdyn1']; simp only [dn, h1f, Bool.false_eq_true,
                ↓reduceIte]; rfl)
        · intro hwp1_ec
          dsimp only at hwp1_ec ⊢
          obtain ⟨hbs1_3, hbs2_3, h2_1, h2_2, h2_3, hm1_3, hm2_3, htrue1, htrue2, hscal3,
            hdc_sl, hec_sl⟩ := hdr_store3_facts hfit_h1152 hbs1 hbs2 hscal_bs hm1_sep hm2_sep
          obtain ⟨pa1, hpa1, hwp1_ec⟩ := wp_let_add64 hwp1_ec; dsimp only at hwp1_ec
          rcases wp_store_fwd hwp1_ec with ⟨_, hwp1_ec⟩
          obtain ⟨pa2, hpa2, hwp1_ec⟩ := wp_let_add64 hwp1_ec; dsimp only at hwp1_ec
          rcases wp_store_fwd hwp1_ec with ⟨_, hwp1_ec⟩
          obtain ⟨pa3, hpa3, hwp1_ec⟩ := wp_let_add64 hwp1_ec; dsimp only at hwp1_ec
          rcases wp_store_fwd hwp1_ec with ⟨_, hwp1_ec⟩
          obtain ⟨adyn, hadyn, hwp1_ec⟩ := wp_let_sub64 hwp1_ec; dsimp only at hwp1_ec
          have hpa1' : pa1 = hdr_addr + BitVec.ofNat 64 (8 * 56) := by rw [hpa1]; dsimp [Arg.val]
          have hpa2' : pa2 = hdr_addr + BitVec.ofNat 64 (8 * 113) := by rw [hpa2]; dsimp [Arg.val]
          have hpa3' : pa3 = hdr_addr + BitVec.ofNat 64 (8 * 116) := by rw [hpa3]; dsimp [Arg.val]
          dsimp only [Arg.val] at hwp1_ec hadyn
          rw [hpa1', hpa2', hpa3', hadyn] at hwp1_ec
          c0_hfast_nogrp
          refine ⟨h2_1, ?_⟩
          c0_hfast_nogrp
          refine ⟨h2_2, ?_⟩
          c0_hfast_nogrp
          refine ⟨h2_3, ?_⟩
          c0_hfast_nogrp
          exact initArenas_join hfit_h1152 hbs1_3 hbs2_3 htrue1 htrue2 hscal3 hmaxv_lt hdc_lt hec_lt
            hdc_sl hec_sl hm1_3 hm2_3 hwp1_ec
      · intro J_out hJ_out
        c0_hstraight
        by_cases h1 : b_rem1 = true
        · refine jnz_true h1 ?_
          c0_hstraight
          refine wp_join_group (ts := [i64, i64])
            (fun xs md => xs = (sc1, dn1, ()) ∧ md = m_ph1.union m_rest2) ?_ ?_
          · rintro _ ⟨_, _, ⟨⟩⟩ md ⟨hxs3, rfl⟩
            cases hxs3
            rw [Blocks.get_here]; dsimp only
            c0_hstraight
            refine wp_join_group (ts := [i64, i64, i64])
              (fun xs md => xs = (ec, sc, dn, ()) ∧ md = m_ph1.union m_rest2) ?_ ?_
            · rintro _ ⟨_, _, _, ⟨⟩⟩ md ⟨hxs4, rfl⟩
              cases hxs4
              rw [Blocks.get_here]; dsimp only
              c0_hstraight
              exact hJ_out (ec, sc, dn, ()) _ ⟨rfl, rfl⟩
            · intro J_in hJ_in
              c0_hstraight
              by_cases h2 : b_rem2 = true
              · refine jnz_true h2 ?_
                have h8192 : ¬ 8192 ≤ rem.toNat := fun h => hoom ⟨h1, h2, h⟩
                have hu8 : ((8191#64).ult rem) = false := by
                  dsimp only [BitVec.ult]; rw [decide_eq_false_iff_not]
                  have : (8191#64 : BitVec 64).toNat = 8191 := rfl; omega
                c0_hstraight
                refine jnz_false hu8 ?_
                c0_hstraight
                exact hJ_in (0#64, 0#64, dc * 12#64, ()) _
                  ⟨by simp only [ec, sc, dn, h1, h2, ↓reduceIte], rfl⟩
              · have h2f := Bool.eq_false_iff.mpr h2
                refine jnz_false h2f ?_
                c0_hstraight
                exact hJ_in (ext_cap, sc1, dn1, ()) _
                  ⟨by simp only [ec, sc, dn, h1, h2f, Bool.false_eq_true, ↓reduceIte], rfl⟩
          · intro J_mid hJ_mid
            c0_hstraight
            by_cases h3 : b_scr = true
            · refine jnz_true h3 ?_
              c0_hstraight
              exact hJ_mid (8388608#64, (dc * 12#64 + ext_cap <<< 2) + 8388608#64 <<< 2, ()) _
                ⟨by simp only [sc1, dn1, h3, ↓reduceIte], rfl⟩
            · have h3f := Bool.eq_false_iff.mpr h3
              refine jnz_false h3f ?_
              c0_hstraight
              exact hJ_mid (scr_cap, dyn, ()) _
                ⟨by simp only [sc1, dn1, h3f, Bool.false_eq_true, ↓reduceIte], rfl⟩
        · have h1f := Bool.eq_false_iff.mpr h1
          refine jnz_false h1f ?_
          c0_hstraight
          exact hJ_out (ext_cap, scr_cap, dyn, ()) _
            ⟨by simp only [ec, sc, dn, h1f, Bool.false_eq_true, ↓reduceIte], rfl⟩
    · intro J_dc hJ_dc
      c0_hstraight
      by_cases h524 : 524288 ≤ rem.toNat
      · have hu : ((524287#64).ult rem) = true := by
          dsimp only [BitVec.ult]; rw [decide_eq_true_eq]
          have : (524287#64 : BitVec 64).toNat = 524287 := rfl; omega
        refine jnz_true hu ?_
        c0_hstraight
        exact hJ_dc (4096#64, ()) _ ⟨by simp only [dc, h524, ↓reduceIte], rfl⟩
      · have hu : ((524287#64).ult rem) = false := by
          dsimp only [BitVec.ult]; rw [decide_eq_false_iff_not]
          have : (524287#64 : BitVec 64).toNat = 524287 := rfl; omega
        refine jnz_false hu ?_
        c0_hstraight
        exact hJ_dc (8#64, ()) _ ⟨by simp only [dc, h524, ↓reduceIte], rfl⟩
  obtain ⟨f2, r_out, m_out, hrun2, hok2⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_initStateImpl' hwp2
  rw [hok2.1, hok2.2] at hrun2
  exact ⟨r_is.1, mTail₁', mTail₁', ⟨f1, hrun1'⟩, ⟨f2, hrun2⟩, .inl rfl⟩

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
  have hbs1 : bs1.length = 1152 := by
    dsimp only [bs1]; rw [List.length_take_of_le (by simp only [List.length_drop]; omega)]
  have hbs2 : bs2.length = 1152 := by
    dsimp only [bs2]; rw [List.length_take_of_le (by simp only [List.length_drop, hw_len_c]; omega)]
  have htail_len : tail.length = wInit.length - 3456 := by simp only [tail, List.length_drop]
  have hh_nat : hdr_addr.toNat = workPtr.toNat + 2304 := by
    dsimp only [hdr_addr]
    have h2304 : (2304#64 : BitVec 64).toNat = 2304 := rfl
    rw [BitVec.toNat_add, h2304, Nat.mod_eq_of_lt (by omega)]
  have hav_to : avail.toNat = wInit.length - 2304 := by
    dsimp only [avail]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfit_h : hdr_addr.toNat + (bs1.length + tail.length) < 2 ^ 64 := by omega
  have hfit_h2 : hdr_addr.toNat + (bs2.length + tail.length) < 2 ^ 64 := by omega
  have hdj_t1 : DisjointBytes inPtr cnfBytes.length hdr_addr (bs1.length + tail.length) := by
    rcases hdj with h | h | h | h
    · exact .inl h
    · omega
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr (by omega)))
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
      have hsc_slot : ∀ k < 8, isKissatScalarOff (2304 + 8 * q + k) = true := by
        intro k hk
        have hlo : 2304 ≤ 2304 + 8 * q + k := by omega
        have hhi : 2304 + 8 * q + k < 3456 := by rcases hq with rfl | rfl | rfl <;> omega
        have hslot : (2304 + 8 * q + k - 2304) / 8 = q := by omega
        unfold isKissatScalarOff
        simp only [decide_eq_true hlo, decide_eq_true hhi, Bool.and_self, ↓reduceIte, hslot]
        rcases hq with rfl | rfl | rfl <;> decide
      have h12 : ((bs1.take 32).drop (8 * q)).take 8 = ((bs2.take 32).drop (8 * q)).take 8 := by
        dsimp only [bs1, bs2]
        apply List.ext_getElem?; intro k
        by_cases hk : k < 8
        · have hq3 : 8 * q + k < 32 := by rcases hq with rfl | rfl | rfl <;> omega
          simp only [List.getElem?_take_of_lt hk, List.getElem?_drop,
            List.getElem?_take_of_lt hq3, List.getElem?_take_of_lt (by omega : 8 * q + k < 1152)]
          rw [show 2304 + (8 * q + k) = 2304 + 8 * q + k by omega]
          exact (canonWorkInit_scalar ρ wInit (hsc_slot k hk)).symm
        · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
            List.getElem?_eq_none (by simp only [List.length_take]; omega)]
      have hl_d : ∀ (d : KissatDimacs) (b : List UInt8), b.length = 32 →
          Eq (d.At hdr_addr) = Eq (b.At hdr_addr) → d.toBytes = b := by
        intro d b hb heq
        have hm_d : (bytes hdr_addr d.toBytes ⋆ emp) (b.At hdr_addr) := by
          rw [sep_emp]; change Eq (d.At hdr_addr) (b.At hdr_addr); rw [heq]
        have hm_b : (bytes hdr_addr b ⋆ emp) (b.At hdr_addr) := by rw [sep_emp]; rfl
        have l1 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; omega) hm_d
        have l2 := loadBytes_sep_At (by rw [hb]; omega) hm_b
        rw [KissatDimacs.toBytes_length] at l1
        rw [hb] at l2
        rw [l2, Option.some.injEq] at l1; exact l1.symm
      rw [hl_d d1 (bs1.take 32) (List.length_take_of_le (by omega)) hd1_eq,
        hl_d d2 (bs2.take 32) (List.length_take_of_le (by omega)) hd2_eq]
      exact h12
    have h0 := hslice_eq 0 (.inl rfl)
    have h1 := hslice_eq 1 (.inr (.inl rfl))
    have h3 := hslice_eq 3 (.inr (.inr rfl))
    simp only [Nat.mul_zero, List.drop_zero] at h0
    exact dimacs_eq_mv_nc_val_of_bytes h0 h1 h3
  have hdj_32 : DisjointBytes inPtr cnfBytes.length hdr_addr 32 := by
    rcases hdj_t1 with h | h | h | h
    · exact .inl h
    · omega
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (by omega)))
  obtain ⟨ok_ph, m_ph1, m_ph2, ⟨f_ph1, hrun_ph1⟩, ⟨f_ph2, hrun_ph2⟩, hph_out⟩ :=
    parseHeader_cur_lockstep hfit_c (by omega) hdj_32 hd_mvnc.1 hd_mvnc.2.1 hd_mvnc.2.2
  have split5 : ∀ {d : KissatDimacs} {bs_t : List UInt8} {m : Mem 64},
      (bytes inPtr cnfBytes ⋆ Eq (d.At hdr_addr) ⋆ Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
        Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m →
      ∃ m_rest, m = ((cnfBytes.At inPtr).union (d.At hdr_addr)).union m_rest ∧
        ((cnfBytes.At inPtr).union (d.At hdr_addr)).inter m_rest = ∅ ∧
        (Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
          Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆
          Eq (tail.At (hdr_addr + 1152#64))) m_rest := by
    intro d bs_t m hm
    obtain ⟨ma, mb, hm_eq, hma, hmb⟩ := pack_pair_mem hm
    obtain ⟨mca, mcb, huca, hdjca, rfl, rfl⟩ := sep_iff.mp hma
    obtain ⟨mr, mr', hmr_eq, hdjr, rfl, rfl⟩ := sep_iff.mp hm_eq
    exact ⟨mb, hmr_eq.symm.trans (by rw [← huca]), huca ▸ hdjr, hmb⟩
  obtain ⟨m_rest1, hm_tail1_u, hdj_rest1, hrest1_sep⟩ := split5 hmTail1_sep
  obtain ⟨m_rest2, hm_tail2_u, hdj_rest2, hrest2_sep⟩ := split5 hmTail2_sep
  have hdj_m_ph_rest : ∀ {d_in : KissatDimacs} {d' : KissatDimacs} {m_ph m_r : Mem 64}
      {bs_t : List UInt8},
      ((cnfBytes.At inPtr).union (d_in.At hdr_addr)).inter m_r = ∅ →
      (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr)) m_ph →
      (Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
        Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆
        Eq (tail.At (hdr_addr + 1152#64))) m_r →
      m_ph.inter m_r = ∅ := by
    intro d_in d' m_ph m_r bs_t hdj_r hm_d12 hr_sep
    obtain ⟨ma, mb, hua, hdja, rfl, rfl⟩ := sep_iff.mp hm_d12
    rw [eq_empty_iff_forall_not_mem]
    intro a ha; rw [inter_eq, mem_inter_iff] at ha
    obtain ⟨m_ft, m_tl, hm_r_eq, _, hm_ft, rfl⟩ := sep_iff.mp hr_sep
    obtain ⟨m_f, m_t, hm_ft_eq, _, rfl, rfl⟩ := sep_iff.mp hm_ft
    rcases ha with ⟨ha1, ha2⟩
    rw [← hua, union_eq, mem_union_iff] at ha1
    rw [← hm_r_eq, ← hm_ft_eq, union_eq, union_eq, mem_union_iff, mem_union_iff] at ha2
    rcases ha1 with ha_c | ha_d
    · have hbot := eq_empty_iff_forall_not_mem.mp hdj_r a
      rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff, ← hm_r_eq, ← hm_ft_eq,
        union_eq, union_eq, mem_union_iff, mem_union_iff] at hbot
      exact hbot ⟨.inl ha_c, ha2⟩
    · have hloc_d : a ∈ d_in.At hdr_addr := by
        rw [mem_At_iff, KissatDimacs.toBytes_length] at ha_d ⊢; exact ha_d
      have hbot := eq_empty_iff_forall_not_mem.mp hdj_r a
      rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff, ← hm_r_eq, ← hm_ft_eq,
        union_eq, union_eq, mem_union_iff, mem_union_iff] at hbot
      exact hbot ⟨.inr hloc_d, ha2⟩
  have hscal_bs : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1.drop (8 * q)).take 8 = (bs2.drop (8 * q)).take 8 := by
    intro q hq4 hq144 hq41
    apply List.ext_getElem?; intro k
    by_cases hk : k < 8
    · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
        List.getElem?_drop, List.getElem?_drop]
      dsimp only [bs1, bs2]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_drop, List.getElem?_drop,
        show 2304 + (8 * q + k) = 2304 + 8 * q + k by omega]
      have hsc : isKissatScalarOff (2304 + 8 * q + k) = true := by
        have hlo : 2304 ≤ 2304 + 8 * q + k := by omega
        have hhi : 2304 + 8 * q + k < 3456 := by omega
        have hsl : (2304 + 8 * q + k - 2304) / 8 = q := by omega
        unfold isKissatScalarOff
        simp only [decide_eq_true hlo, decide_eq_true hhi, Bool.and_self, ↓reduceIte, hsl]
        have hnc : kissatHdrPtrSlots.contains q = false := by
          cases hc : kissatHdrPtrSlots.contains q
          · rfl
          · have hm := List.contains_iff_mem.mp hc
            have hqs : kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs := by decide
            rw [hqs, List.mem_cons] at hm
            rcases hm with h2 | hrest
            · omega
            · exact absurd hrest hq41
        rw [hnc]; rfl
      exact (canonWorkInit_scalar ρ wInit hsc).symm
    · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
        List.getElem?_eq_none (by simp only [List.length_take]; omega)]
  cases ok_ph with
  | false =>
    have run_ph_f : ∀ {m_cd m_out m_r : Mem 64} (hdj_r : m_cd.inter m_r = ∅) {f_p : Nat}
        (hph : interpFn kissatModule f_p Src.Dimacs.fns[5] (inPtr, cnf_end, hdr_addr, ())
          m_cd = .ok (false, ()) m_out),
        ∃ f_is, interpFn kissatModule f_is fnInitStateImpl
          (inPtr, cnf_end, hdr_addr, avail, fuel, ()) (m_cd.union m_r) =
          .ok (false, ()) (m_out.union m_r) := by
      intro m_cd m_out m_r hdj_r f_p hph
      obtain ⟨_, hph'⟩ := interpFlat_frame hdj_r hph
      have hwp : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
          Src.Internal.kissat_init_state_impl_body
          (inPtr, cnf_end, hdr_addr, avail, fuel, ()) (m_cd.union m_r)
          (fun r m' => r = (false, ()) ∧ m' = m_out.union m_r) (fun _ _ _ _ => False) := by
        unfold Func.wp Src.Internal.kissat_init_state_impl_body
        c0_hstraight
        refine ⟨_, _, runEnv_call_intro
          (P := fun r m' => r = (false, ()) ∧ m' = m_out.union m_r)
          fnMem_parseHeader hph' ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
        rintro _ _ ⟨rfl, rfl⟩
        c0_hstraight
        refine jnz_false rfl (by c0_hstraight; exact ⟨rfl, rfl⟩)
      obtain ⟨f_is, r_out, m_out', hrun_out, hok_out⟩ :=
        interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_initStateImpl' hwp
      rw [hok_out.1, hok_out.2] at hrun_out
      exact ⟨f_is, hrun_out⟩
    rcases hph_out with ⟨_, rfl, rfl⟩ | ⟨hm_ph_eq, d', hm_ph_sep, _⟩
    · obtain ⟨f1, h1⟩ := run_ph_f hdj_rest1 hrun_ph1
      obtain ⟨f2, h2⟩ := run_ph_f hdj_rest2 hrun_ph2
      rw [← hm_tail1_u] at h1
      rw [← hm_tail2_u] at h2
      exact ⟨false, mTail₁, mTail₂, ⟨f1, h1⟩, ⟨f2, h2⟩, .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
    · subst hm_ph_eq
      have hdj_mr1 := hdj_m_ph_rest hdj_rest1 hm_ph_sep hrest1_sep
      have hdj_mr2 := hdj_m_ph_rest hdj_rest2 hm_ph_sep hrest2_sep
      obtain ⟨f1, h1⟩ := run_ph_f hdj_rest1 hrun_ph1
      obtain ⟨f2, h2⟩ := run_ph_f hdj_rest2 hrun_ph2
      rw [← hm_tail1_u] at h1
      rw [← hm_tail2_u] at h2
      have hs1 : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
          Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs1 4 140 true) ⋆
          Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_rest1) :=
        unpack_pair_mem hm_ph_sep hrest1_sep hdj_mr1
      have hs2 : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
          Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs2 4 140 true) ⋆
          Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_rest2) :=
        unpack_pair_mem hm_ph_sep hrest2_sep hdj_mr2
      exact ⟨false, m_ph1.union m_rest1, m_ph1.union m_rest2,
        ⟨f1, h1⟩, ⟨f2, h2⟩, .inr ⟨rfl, .inr ⟨d', bs1, bs2, hbs1, hbs2, hscal_bs, hs1,
          by rw [hfalse_eq]; exact hs2⟩⟩⟩
  | true =>
    rcases hph_out with ⟨hf, _⟩ | ⟨hm_ph_eq, d', hm_ph_sep, hmvnc⟩
    · exact absurd hf (by decide)
    · subst hm_ph_eq
      obtain ⟨mv, nc, hmv_lt, hnc_lt, hdmv, hdnc⟩ := hmvnc rfl
      have hmv_lt' : mv < 268435456 := by unfold dimacsBound at hmv_lt; exact hmv_lt
      have hnc_lt' : nc < 268435456 := by unfold dimacsBound at hnc_lt; exact hnc_lt
      have hmv_bv : (BitVec.ofNat 64 mv).toNat = mv := by grind
      have hnc_bv : (BitVec.ofNat 64 nc).toNat = nc := by grind
      obtain ⟨_, hph1'⟩ := interpFlat_frame hdj_rest1 hrun_ph1
      obtain ⟨_, hph2'⟩ := interpFlat_frame hdj_rest2 hrun_ph2
      have hre_sep : ∀ {bs_t : List UInt8} {m_r : Mem 64},
          (Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
            Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆
            Eq (tail.At (hdr_addr + 1152#64))) m_r →
          m_ph1.inter m_r = ∅ →
          (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
            Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
            Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆
            Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_r) :=
        fun hm_r hdj_m => unpack_pair_mem hm_ph_sep hm_r hdj_m
      have hdj_mr1 : m_ph1.inter m_rest1 = ∅ := hdj_m_ph_rest hdj_rest1 hm_ph_sep hrest1_sep
      have hdj_mr2 : m_ph1.inter m_rest2 = ∅ := hdj_m_ph_rest hdj_rest2 hm_ph_sep hrest2_sep
      have hsep1_ph := hre_sep hrest1_sep hdj_mr1
      have hsep2_ph := hre_sep hrest2_sep hdj_mr2
      have hwp_fix0 : fullEnv "kissat_fixed_bytes" [i64] [i64] (BitVec.ofNat 64 mv, ()) ∅
          (fun r m' => r = (BitVec.ofNat 64 (Spec.Internal.fullFixedBytes mv), ()) ∧ m' = ∅)
          (fun _ _ _ _ => False) :=
        fullEnv_has_fixed_bytes _ _ _ _
          ⟨by rw [hmv_bv]; unfold dimacsBound at hmv_lt ⊢; omega, by rw [hmv_bv]; exact ⟨rfl, rfl⟩⟩
      obtain ⟨⟨hr_f0, hm_f0⟩, f_f0, hrun_f0⟩ :=
        detOutcome_spec full_moduleOk rfl fnMem_fixedBytes hwp_fix0
      rw [hr_f0, hm_f0] at hrun_f0
      let f0 := BitVec.ofNat 64 (Spec.Internal.fullFixedBytes mv)
      have hf0_lt : Spec.Internal.fullFixedBytes mv < 2 ^ 64 :=
        Nat.lt_trans (Proofs.Internal.fullFixedBytes_lt (mx := mv) (by unfold dimacsBound; omega))
          (by decide)
      have hf0_nat : f0.toNat = Spec.Internal.fullFixedBytes mv := by
        dsimp only [f0]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf0_lt]
      by_cases hfail : avail.toNat < Spec.Internal.fullFixedBytes mv + nc * 40 + 136
      · obtain ⟨f1, h1⟩ := initStateImpl_lockstep_fail hnc_lt hdmv hdnc hf0_nat hfail hrun_f0
          hm_ph_sep hrest1_sep hdj_mr1 hph1'
        obtain ⟨f2, h2⟩ := initStateImpl_lockstep_fail hnc_lt hdmv hdnc hf0_nat hfail hrun_f0
          hm_ph_sep hrest2_sep hdj_mr2 hph2'
        rw [← hm_tail1_u] at h1
        rw [← hm_tail2_u] at h2
        exact ⟨false, m_ph1.union m_rest1, m_ph1.union m_rest2,
          ⟨f1, h1⟩, ⟨f2, h2⟩, .inr ⟨rfl, .inr ⟨d', bs1, bs2, hbs1, hbs2, hscal_bs, hsep1_ph,
            by rw [hfalse_eq]; exact hsep2_ph⟩⟩⟩
      · have hge_tot : Spec.Internal.fullFixedBytes mv + nc * 40 + 136 ≤ avail.toNat := by omega
        have hav_ge_1152 : 1152 ≤ avail.toNat := by omega
        have hmTail1_reg : (bytes inPtr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ emp) mTail₁ := by
          have hbs_t : (bs1 ++ tail).length = avail.toNat := by
            rw [List.length_append, hbs1, htail_len, hav_to]; omega
          have hdj_bt : (cnfBytes.At inPtr).inter ((bs1 ++ tail).At hdr_addr) = ∅ := by
            refine bytes_At_inter_empty hfit_c (by rw [hbs_t, hh_nat, hav_to]; omega) ?_
            rw [hbs_t, hav_to, show wInit.length - 2304 = bs1.length + tail.length by omega]
            exact hdj_t1
          rw [sep_emp]
          exact sep_iff.mpr ⟨_, _, rfl, hdj_bt, rfl, ⟨bs1 ++ tail, hbs_t, rfl⟩⟩
        rw [← hfalse_eq] at hrest2_sep
        rw [← hm_tail1_u] at hph1'
        rw [← hm_tail2_u] at hph2'
        obtain ⟨r_is, mTail₁', mTail₂', ⟨f1, h1⟩, ⟨f2, h2⟩, hm_s⟩ := initStateImpl_lockstep_succeed
          rfl hfit_c (by rw [hh_nat, hav_to]; omega) hav_ge_1152 hbs1 hbs2 hscal_bs hmv_lt hnc_lt
          hmv_bv hnc_bv hdmv hdnc hf0_nat hge_tot hrun_f0 hmTail1_reg hm_ph_sep hrest1_sep
          hrest2_sep hdj_mr1 hdj_mr2 hph1' hph2'
        rcases hm_s with rfl | ⟨hrf, bs1', bs2', hb1', hb2', hsc', hs1', hs2'⟩
        · exact ⟨r_is, mTail₁', mTail₁', ⟨f1, h1⟩, ⟨f2, h2⟩, .inl rfl⟩
        · exact ⟨r_is, mTail₁', mTail₂', ⟨f1, h1⟩, ⟨f2, h2⟩,
            .inr ⟨hrf, .inr ⟨d', bs1', bs2', hb1', hb2', hsc', hs1', hs2'⟩⟩⟩

end LeanQbe.T.Examples.Kissat.DetReloc
