/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Sat.CNF
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
public import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc

/-!
# Kitten Workspace & Clause Soundness Bridge (`Cec.Proofs.ConeSat.KittenBridge`)

Bridges `Cec.Spec.CecKittenHdrOk` / `cecKittenMem` / `coneCnf1` with `Kissat.Spec.Kitten`
(`KittenHdrOk`, `kittenWorkMem`, `kittenSemEntails`) using zero `Kissat.Proof.*` imports:
- `kittenMaxVarsNat_eq` & `cecKittenHdrOk_iff_kittenHdrOk` (`m4`)
- `initWorkspace_to_cecSubWorkRaw`, `cecKittenMem_split_work`, `cecKittenMem_collapse_work`
- `coneKittenPred`, `kittenSemEntails_of_mem_coneCnfClauses1`, & `coneKittenPred_unsat` (`m5`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Kitten
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## 1. `kittenMaxVarsNat` & `CecKittenHdrOk ↔ KittenHdrOk` (`m4`) -/

public theorem kittenMaxVarsNat_eq (cap : Nat) :
    kittenMaxVarsNat cap = kittenMaxVars cap := by
  unfold kittenMaxVarsNat kittenMaxVars kittenMinScr kittenMaxVCap cecK6MaxVNat
  by_cases h1 : cap < 24576
  · simp [h1]
  · by_cases h2 : 524288 ≤ cap
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      change (let raw := (((cap - 1312) / 45) / 64) * 64;
        if raw < 512 then 512 else min raw 8192) =
        (let raw := ((cap - 1312) / 45) / 64 * 64; max 512 (min 8192 raw))
      generalize (((cap - 1312) / 45) / 64) * 64 = raw
      dsimp only
      by_cases hraw : raw < 512 <;> simp [hraw] <;> omega

public theorem cecKittenHdrOk_iff_kittenHdrOk {h : FullHdr} {hp : BitVec 64}
    {avail maxV : Nat} :
    CecKittenHdrOk h hp avail maxV ↔ KittenHdrOk h hp avail maxV := by
  unfold CecKittenHdrOk
  rw [kittenMaxVarsNat_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  · intro hk
    exact ⟨hk.mv_lt, hk.max_vars_eq, hk.max_vars_lt, hk.nc_lt, hk.arena_cap_lt, hk.wcap_lt,
      hk.delayed_cap_lt, hk.red_cap_lt, hk.extend_cap_lt, hk.scratch_cap_lt, hk.scr_ge,
      hk.maxV_eq, hk.maxV_pos, hk.avail_ge, hk.hp_fit, hk.hsize, hk.ptrs_eq, hk.watch_stk_eq,
      hk.delayed_eq, hk.red_refs_eq, hk.extend_stk_eq, hk.scratch_buf_eq, hk.cur_vars_le,
      hk.arena_len_le, hk.wlen_le, hk.trail_end_le, hk.propagated_le, hk.tmp_len_le,
      hk.min_clr_len_le⟩

/-! ## 2. Sub-Workspace Init / Open / Collapse Bridges -/

private theorem kb_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

public theorem initWorkspace_to_cecSubWorkRaw {subWork hp : BitVec 64} {subAvail : Nat}
    {h : FullHdr} {ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hge : 3456 ≤ subAvail) (hfit : subAvail ≤ 2 ^ 64)
    (hhp : hp = subWork + 2304#64) (hext : ext.length = 288)
    (hm : (array64 subWork ext ⋆ Eq (h.At hp) ⋆ region (hp + 1152#64) (subAvail - 3456) ⋆ R) m) :
    (cecSubWorkRaw subWork subAvail ⋆ R) m := by
  have hreg_l : ∀ ml, array64 subWork ext ml → region subWork 2304 ml := fun ml hml =>
    show region subWork (8 * 288) ml from array64_to_region_len hext (by decide) hml
  have hreg_m : ∀ mm, Eq (h.At hp) mm → region hp 1152 mm := fun mm hmm => by
    have hmm' : bytes hp h.toBytes mm := hmm
    exact FullHdr.toBytes_length h ▸ bytes_to_region hmm'
  have hm_assoc : (array64 subWork ext ⋆
      ((Eq (h.At hp) ⋆ region (hp + 1152#64) (subAvail - 3456)) ⋆ R)) m := by
    exact kb_sep_of_eq hm (by ac_rfl)
  have h_l : (region subWork 2304 ⋆
      ((Eq (h.At hp) ⋆ region (hp + 1152#64) (subAvail - 3456)) ⋆ R)) m :=
    sep_mono hreg_l hm_assoc
  have h_m : (region subWork 2304 ⋆
      ((region hp 1152 ⋆ region (hp + 1152#64) (subAvail - 3456)) ⋆ R)) m :=
    sep_mono_r (fun _ hx => sep_mono (fun _ hy => sep_mono hreg_m hy) hx) h_l
  have hhp2 : hp + 1152#64 = hp + BitVec.ofNat 64 1152 := rfl
  rw [region_merge_of_sum hhp2 (by omega : 1152 + (subAvail - 3456) = subAvail - 2304)
    (by omega)] at h_m
  have h_top : ((region subWork 2304 ⋆ region hp (subAvail - 2304)) ⋆ R) m := by
    exact kb_sep_of_eq h_m (by ac_rfl)
  rw [region_merge_of_sum hhp (by omega : 2304 + (subAvail - 2304) = subAvail) hfit] at h_top
  exact sep_mono (fun _ hr => region_to_cecSubWorkRaw hfit hr) h_top

public theorem cecKittenMem_split_work {subWork : BitVec 64} {subAvail : Nat}
    {hp : BitVec 64} {maxV : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cecKittenMem subWork subAvail hp maxV ⋆ R) m) :
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (gu scr : List (BitVec 32)),
      cecKittenMinAvailNat ≤ subAvail ∧
      hp = subWork + 2304#64 ∧
      subWork.toNat + subAvail < 2 ^ 64 ∧
      ext.length = 288 ∧
      KittenHdrOk h hp (subAvail - 2304) maxV ∧
      gu.length = 64 ∧
      scr.length = h.scratch_cap.toNat ∧
      (array64 subWork ext ⋆ Eq (h.At hp) ⋆
        kittenWorkMem h hp (subAvail - 2304) gu scr ⋆ R) m := by
  have hm_ex := sep_mono (fun _ hx => cecKittenMem_unfold_kissat hx) hm
  simp only [sep_ex_l, sep_pure_l] at hm_ex
  obtain ⟨h, ext, hmin, hhp, hbound, hext, hcechdr, hm_core⟩ := hm_ex
  have hk : KittenHdrOk h hp (subAvail - 2304) maxV := cecKittenHdrOk_iff_kittenHdrOk.mp hcechdr
  have hminNat : 3456 ≤ subAvail := by
    have : cecKittenMinAvailNat = 524288 := rfl
    omega
  have hreg_pre : (region (hp + 1152#64) ((subAvail - 2304) - 1152) ⋆
      (array64 subWork ext ⋆ Eq (h.At hp) ⋆ R)) m := by
    rw [show (subAvail - 2304) - 1152 = subAvail - 3456 by omega]
    exact kb_sep_of_eq hm_core (by ac_rfl)
  obtain ⟨gu, scr, hgu, hscr, hm_split⟩ := region_split_kittenWorkMem hk hreg_pre
  exact ⟨h, ext, gu, scr, hmin, hhp, hbound, hext, hk, hgu, hscr,
    kb_sep_of_eq hm_split (by ac_rfl)⟩

public theorem cecKittenMem_collapse_work {subWork hp : BitVec 64} {subAvail maxV : Nat}
    {h : FullHdr} {ext : List (BitVec 64)} {gu scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmin : cecKittenMinAvailNat ≤ subAvail)
    (hhp : hp = subWork + 2304#64)
    (hbound : subWork.toNat + subAvail < 2 ^ 64)
    (hext : ext.length = 288)
    (hk : KittenHdrOk h hp (subAvail - 2304) maxV)
    (hgu : gu.length = 64) (hscr : scr.length = h.scratch_cap.toNat)
    (hm : (array64 subWork ext ⋆ Eq (h.At hp) ⋆
      kittenWorkMem h hp (subAvail - 2304) gu scr ⋆ R) m) :
    (cecKittenMem subWork subAvail hp maxV ⋆ R) m := by
  have hm_wk : (kittenWorkMem h hp (subAvail - 2304) gu scr ⋆
      (array64 subWork ext ⋆ Eq (h.At hp) ⋆ R)) m := by
    exact kb_sep_of_eq hm (by ac_rfl)
  have hm_reg := kittenWorkMem_to_region hk hgu hscr hm_wk
  have hminNat : 3456 ≤ subAvail := by
    have : cecKittenMinAvailNat = 524288 := rfl
    omega
  rw [show (subAvail - 2304) - 1152 = subAvail - 3456 by omega] at hm_reg
  have hm_rebuild : ((array64 subWork ext ⋆ Eq (h.At hp) ⋆
      region (hp + 1152#64) (subAvail - 3456)) ⋆ R) m := by
    exact kb_sep_of_eq hm_reg (by ac_rfl)
  exact sep_mono (fun _ hx =>
    cecKittenMem_rebuild hmin hhp hbound hext (cecKittenHdrOk_iff_kittenHdrOk.mpr hk) hx)
    hm_rebuild

/-! ## 3. Semantic Predicate & 0-Based ↔ 1-Based Clause Entailment Bridge (`m5`) -/

@[expose] public def coneKittenPred (newW : List (BitVec 64)) (n2l cone : List (BitVec 32))
    (lhs rhs : UInt32) (nCone : Nat) : (Nat → Bool) → Prop :=
  fun β => (coneCnf1 newW n2l cone lhs rhs nCone).Sat (fun v => β (v - 1))

private theorem litToLiteral_eq_shift_dimacsLitOf0 (x : Nat) (β : Nat → Bool) :
    ((fun v => β (v - 1)) (dimacsLitOf0 x).1 = (dimacsLitOf0 x).2) =
      (β (litToLiteral x).1 = (litToLiteral x).2) := by
  simp only [dimacsLitOf0, litToLiteral, litVar, litSign, Nat.add_sub_cancel]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

private theorem sat_cnfClause_iff_dimacs (xs : List Nat) (β : Nat → Bool) :
    (cnfClause xs).Sat β ↔
      (CNF.Clause.ofLiterals (xs.map dimacsLitOf0)).Sat (fun v => β (v - 1)) := by
  rw [CNF.Clause.sat_iff_exists_mem_eq, CNF.Clause.sat_iff_exists_mem_eq]
  simp only [cnfClause, ← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals,
    List.mem_map]
  constructor
  · rintro ⟨l, hl_mem, hl⟩
    rcases hl_mem with ⟨x, hx, rfl⟩
    refine ⟨dimacsLitOf0 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [litToLiteral_eq_shift_dimacsLitOf0]; exact hl
  · rintro ⟨l, hl_mem, hl⟩
    rcases hl_mem with ⟨x, hx, rfl⟩
    refine ⟨litToLiteral x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← litToLiteral_eq_shift_dimacsLitOf0]; exact hl

private theorem sat_foldl_cnf_iff {a : Nat → Bool} {cls : List (CNF.Clause Nat)} {init : CNF Nat} :
    CNF.Sat a (cls.foldl CNF.add init) ↔ CNF.Sat a init ∧ ∀ cl ∈ cls, cl.Sat a := by
  induction cls generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, ih, CNF.sat_add, List.mem_cons, forall_eq_or_imp,
      and_assoc, and_left_comm]

public theorem kittenSemEntails_of_mem_coneCnfClauses1
    {newW : List (BitVec 64)} {n2l cone : List (BitVec 32)} {lhs rhs : UInt32}
    {nCone : Nat} {xs : List Nat}
    (hmem : CNF.Clause.ofLiterals (xs.map dimacsLitOf0) ∈
      coneCnfClauses1 newW n2l cone lhs rhs nCone) :
    kittenSemEntails (coneKittenPred newW n2l cone lhs rhs nCone) xs := by
  intro β hsat
  rw [sat_cnfClause_iff_dimacs]
  exact ((sat_foldl_cnf_iff.mp hsat).2) _ hmem

public theorem coneKittenPred_unsat
    {s : CecCtxState} {newW : List (BitVec 64)} {n2l l2n cone : List (BitVec 32)}
    {lhs rhs : UInt32} {nCone nv : Nat}
    (hinv : ConeAssignedInv s newW n2l l2n cone lhs rhs nCone nv)
    (hnv_bd : nv < 0x80000000)
    (hlhs : 2 ≤ lhs.toNat)
    (hno : ∀ β : Nat → Bool, ¬ coneKittenPred newW n2l cone lhs rhs nCone β) :
    (coneCnf1 newW n2l cone lhs rhs nCone).Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  let β : Nat → Bool := fun v => α (v + 1)
  refine hno β ?_
  unfold coneKittenPred coneCnf1 at *
  rw [sat_foldl_cnf_iff] at hsat ⊢
  refine ⟨CNF.sat_empty, fun cl hmem_cls => ?_⟩
  have hcl_sat := hsat.2 cl hmem_cls
  rw [CNF.Clause.sat_iff_exists_mem_eq] at hcl_sat ⊢
  obtain ⟨l, hl_mem, hl_sat⟩ := hcl_sat
  have hl_pos := (coneCnfClauses1_lit_bounds hinv hnv_bd hlhs cl hmem_cls l
    (CNF.Clause.mem_literals_iff.mpr hl_mem)).1
  refine ⟨l, hl_mem, ?_⟩
  change α (l.1 - 1 + 1) = l.2
  rw [Nat.sub_add_cancel hl_pos]
  exact hl_sat

end LeanQbe.T.Examples.Cec.Proofs.ConeSat