/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePass2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc V2 Proof for `kissat_congruence_forward_subsume`

Assembles Pass-1 loop body (`fs_pass1_body_wp`), Pass-1 exit / mergesort (`fs_pass1_exit_wp`),
and entry proof (`kissat_congruence_forward_subsume_wp`) using `FwdSubsumePass2` and phase helpers.
Zero `FullMem`, zero `public section`, `<= 450`L/decl.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Common LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 0. Pure Arithmetic, Arena, Carving & `O(1)` Direct `wp` Micro-Kit -/

private theorem fs_sub_succ_lt {a c : Nat} (ha : a < c) : c - (a + 1) < c - a :=
  Nat.sub_lt_sub_left ha (Nat.lt_succ_self a)
private theorem fs_sub_lt {a b c : Nat} (hab : a < b) (hbc : b ≤ c) : c - b < c - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbc) hab
private theorem fs_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnot : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.not_lt.mp hnot)
private theorem fs_bv64_inc {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1).toNat = x.toNat + 1 := bv64_add1_toNat_lt h
private theorem fs_bv32_add1_lt {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1).toNat = x.toNat + 1 := Common.bv32_add1_toNat (Nat.lt_of_le_of_lt h y.isLt)

private theorem fs_sub_lt_of_lt {a b c : Nat} (ha : a < c) (hab : a < b) : c - b < c - a := by
  by_cases hbc : b ≤ c
  · exact Nat.sub_lt_sub_left ha hab
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hbc)]; exact Nat.sub_pos_of_lt ha

private theorem fs_shl1_sext_toNat (x : BitVec 64) (hx : x.toNat < 2 ^ 30) :
    (x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat :=
  Common.bv64_shl1_nat_toNat
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hx Nat.zero_lt_two) (by decide))

private theorem fs_shl2_sext_toNat (x : BitVec 64) (hx : x.toNat < 2 ^ 30) :
    (x <<< BitVec.signExtend 64 2#32).toNat = 4 * x.toNat := by
  rw [show x <<< BitVec.signExtend 64 2#32 = x <<< (2 : Nat) from rfl, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))]

private theorem fs_ne_add2_of_add3 (p k : Nat) : p + 3 + k ≠ p + 2 := fun h => by
  rw [Nat.add_assoc] at h
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_right 3 k))
    (Nat.add_left_cancel h)

private theorem fs_lit_lt_vals {l : BitVec 32} {nlits mv vlen : Nat}
    (hc : l.toNat % 2 ^ 64 < nlits) (hnl : nlits ≤ 2 * mv) (hv : vlen = 2 * mv) :
    l.toNat < vlen := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans l.isLt (by decide))] at hc
  rw [hv]; exact Nat.lt_of_lt_of_le hc hnl

private theorem fs_arena_ref_arr {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    {r : Nat} (href : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    r < vs.arena.length ∧ r + 2 < vs.arena.length := by
  have hwf1 := (hst.core.witness.arena.refs_wf r href).1
  have hle : h.arena_len.toNat ≤ vs.arena.length :=
    (hst.arr_lens .arena (by decide)).symm ▸ hst.core.bounds.arena_len_le
  have hr3 : r + 3 ≤ vs.arena.length := Nat.le_trans hwf1 hle
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hr3,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) r) hr3⟩

private theorem fs_clause_lit_arr {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    {sp : BitVec 64} {sz k : Nat} (href : sp.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsz : arenaClauseSize vs.arena sp.toNat = sz) (hk : k < sz) :
    sp.toNat + 3 + k < vs.arena.length ∧ sp.toNat + 3 + k < 2 ^ 64 := by
  have hwf := hst.core.witness.arena.refs_wf sp.toNat href
  have halen : sp.toNat + 3 + k < h.arena_len.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hsz ▸ hk) (sp.toNat + 3))
      (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1)
  have hcap : sp.toNat + 3 + k < h.arena_cap.toNat :=
    Nat.lt_of_lt_of_le halen hst.core.bounds.arena_len_le
  exact ⟨(hst.arr_lens .arena (by decide)).symm ▸ hcap,
    Nat.lt_trans hcap (Nat.lt_trans hst.core.bounds.arena_cap_lt (by decide))⟩

private theorem fs_arena_step_props {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    {p : BitVec 64} (hp_lt : p.toNat < h.arena_len.toNat)
    (hp_mem : p.toNat = h.arena_len.toNat ∨
      p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) :
    p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
    p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    p.toNat < vs.arena.length ∧ ∃ (hp2_arr : p.toNat + 2 < vs.arena.length),
      (p.setWidth 32).toNat = p.toNat ∧ (p + 2#64).toNat = p.toNat + 2 ∧ ArenaOk h vs.arena ∧
      ((BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat
        (p.setWidth 32).toNat)).setWidth 64).toNat =
        arenaNextOff vs.arena h.arena_len.toNat p.toNat ∧
      (p.toNat < arenaNextOff vs.arena h.arena_len.toNat p.toNat ∧
        arenaNextOff vs.arena h.arena_len.toNat p.toNat ≤ h.arena_len.toNat) ∧
      (arenaNextOff vs.arena h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
        arenaNextOff vs.arena h.arena_len.toNat p.toNat ∈
          arenaClauseRefs vs0.arena h0.arena_len.toNat) ∧
      arenaClauseSize vs.arena p.toNat = (vs.arena[p.toNat + 2]'hp2_arr).toNat := by
  have hp_ref0 := hp_mem.resolve_left (Nat.ne_of_lt hp_lt)
  have hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
    hst.arena_refs.symm ▸ hp_ref0
  obtain ⟨hp_arr, hp2_arr⟩ := fs_arena_ref_arr hst hp_ref
  have hwf := hst.core.witness.arena.refs_wf p.toNat hp_ref
  have halen32 : h.arena_len.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hst.core.bounds.arena_len_le
    (Nat.lt_trans hst.core.bounds.arena_cap_lt (by decide))
  have hp_32n := bv64_setWidth32_toNat (Nat.lt_trans hp_lt halen32)
  have hp2_eq : (p + 2#64).toNat = p.toNat + 2 := bv64_add2_toNat (Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide) _) hwf.1) halen32)
    (by decide))
  have har_ok := cg_arenaOk_of_dense hst.core.bounds (hst.arr_lens .arena (by decide))
  have hnp_n : ((BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat
      (p.setWidth 32).toNat)).setWidth 64).toNat =
      arenaNextOff vs.arena h.arena_len.toNat p.toNat := by
    rw [FC.bv32_setWidth64_toNat, hp_32n,
      bv32_ofNat_toNat (Nat.lt_of_le_of_lt hwf.2.2.2.1 halen32)]
  have hnp_gt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
    (Nat.le_trans (Nat.le_add_right _ _) hwf.2.2.1)
  have hnp_mem := (cg_arenaClauseRefs_next_or_end hst.core.witness.arena hp_ref).elim Or.inl
    fun h2 => Or.inr (hst.arena_refs ▸ h2)
  have hsz_eq : arenaClauseSize vs.arena p.toNat = (vs.arena[p.toNat + 2]'hp2_arr).toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hp2_arr, Option.getD_some]
  exact ⟨hp_ref0, hp_ref, hp_arr, hp2_arr, hp_32n, hp2_eq, har_ok, hnp_n,
    ⟨hnp_gt, hwf.2.2.2.1⟩, hnp_mem, hsz_eq⟩

private theorem fs_cand_push_bounds {maxCand ncand : BitVec 64} {scap : Nat}
    (hmaxc : maxCand.toNat = scap / 2) (hsc : scap < dimacsBound)
    (hnc : ncand.toNat < maxCand.toNat) :
    (ncand + 1).toNat = ncand.toNat + 1 ∧ (ncand + 1).toNat ≤ maxCand.toNat ∧
    (ncand <<< BitVec.signExtend 64 1#32).toNat = 2 * ncand.toNat ∧
    (ncand <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * ncand.toNat + 1 ∧
    2 * ncand.toNat < scap ∧ 2 * ncand.toNat + 1 < scap := by
  have hle2 : 2 * (ncand.toNat + 1) ≤ scap :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (hmaxc ▸ Nat.succ_le_of_lt hnc)) (Nat.mul_div_le scap 2)
  have h21 : 2 * ncand.toNat + 1 < scap :=
    Nat.lt_of_lt_of_le (by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left (by decide) _)
      hle2
  have h20 : 2 * ncand.toNat < scap := Nat.lt_trans (Nat.lt_succ_self _) h21
  have hnc30 : ncand.toNat < 2 ^ 30 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ Nat.zero_lt_two) h20)
      (Nat.lt_trans hsc (by decide))
  have hnc1 : (ncand + 1).toNat = ncand.toNat + 1 := fs_bv64_inc hnc
  have hsh0 := fs_shl1_sext_toNat ncand hnc30
  have hsh1 : (ncand <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * ncand.toNat + 1 := by
    rw [bv64_add1_toNat (by rw [hsh0]; exact Nat.lt_trans h21 (Nat.lt_trans hsc (by decide))), hsh0]
  exact ⟨hnc1, hnc1.symm ▸ hnc, hsh0, hsh1, h20, h21⟩

private theorem fs_carve_tmp (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
    [.tmp_lits] (by decide) congFwdSubsumeArrs_nodup (by decide)
  rw [h1]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

private abbrev FsRefsPred (h0 : FullHdr) (vs0 : ArrVals) : BitVec 32 → BitVec 32 → Prop :=
  fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat

private abbrev FsExitPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (hp : BitVec 64) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
    FwdArenaTail h0 vs0 vs' → CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
    (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
    (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m'

private abbrev FsPass1Next (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 h : FullHdr)
    (vs0 : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop) (maxCand tl p : Val i64)
    (Jp : Cont [i64, i64, i64]) : Prop :=
  ∀ (h' : FullHdr) (vs' : ArrVals) (np' ncand' ticks' : Val i64) (m' : Mem 64),
    h'.CfgEq h → h'.arena_len = h.arena_len → p.toNat < np'.toNat →
    np'.toNat ≤ h'.arena_len.toNat →
    (np'.toNat = h'.arena_len.toNat ∨
      np'.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) →
    ncand'.toNat ≤ maxCand.toNat → ticks'.toNat ≤ tl.toNat →
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' → FwdArenaTail h0 vs0 vs' →
    CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
    CongPairsOk (FsRefsPred h0 vs0) vs'.scratch_buf ncand'.toNat →
    (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Jp (np', ncand', ticks', ()) m'

private theorem wp_ld_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (hblen.symm ▸ hoff) (hblen.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_of (loadVal_cell64 hm1) hk

private theorem wp_st_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h h' : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {v : Arg Val i64}
    {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At p) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At p) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := hblen.symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := hblen.symm ▸ (by decide)
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [bytes_slice p h.toBytes off 8 hlen hfit, sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop, Nat.le_sub_iff_add_le
      (Nat.le_trans (Nat.le_add_right off 8) hlen), Nat.add_comm]; exact hlen)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v (.var (p + BitVec.ofNat 64 off)) k m rfl
    (FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)) (hk _ ?_)
  show (bytes p h'.toBytes ⋆ R) _
  rw [← hupd, bytes_slice_replace p h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]
  exact Mem.storeInt_sep (p + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt

private theorem wp_ld8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 8)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i8 → Expr Val Cont [i64]}
    (hm : (array (t := i8) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) : wp Γ Q X (.load i8 (.var (a + i)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi; have hld := c0_load_array8 hm hi'
  rw [show xs[i.toNat]'hi' = xs[idx]'hi by congr 1] at hld; exact wp_load_of hld hk

private theorem wp_ld32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i32 → Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) : wp Γ Q X (.load i32 (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array (t := i32) hm hi' rfl (by decide)
  rw [show xs[i.toNat]'hi' = xs[idx]'hi by congr 1] at hld; exact wp_load_of hld hk

private theorem wp_st32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i32) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m := by
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm (hidx ▸ hi) rfl (by decide)
  rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩

private noncomputable def fs_markGarb_expr {V : Ty → Type} {L : List Ty → Type}
    (hp pArena p64 : V i64) (hdr sz0 : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.mul i64, (.var p64, (.imm 4, ()))⟩ fun pm1 =>
  .let_ ⟨.add i64, (.var pArena, (.var pm1.1, ()))⟩ fun pm2 =>
  .let_ ⟨.or i32, (.var hdr, (.imm 524288, ()))⟩ fun pm3 =>
  .store (t := i32) (.var pm3.1) (.var pm2.1)
    (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg1 => .load i64 (.var pg1.1) fun ldg =>
     .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
     .let_ ⟨.zext 32 64, (.var sz0, ())⟩ fun pg3 =>
     .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
     .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg5 =>
     .store (t := i64) (.var pg4.1) (.var pg5.1) (fs_dec_hdr_red_expr hp hdr k))

private theorem fs_markGarb_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vsc : ArrVals}
    {R : Mem 64 → Prop} {hp p : Val i64} {hdr sz : Val i32} {k : Expr Val Cont [i64]}
    (hstc : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsc)
    (hp_ref : p.toNat ∈ arenaClauseRefs vsc.arena h.arena_len.toNat)
    (hp_arr : p.toNat < vsc.arena.length) (hhdr : vsc.arena[p.toNat]'hp_arr = hdr)
    (hmc : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsc ⋆ R) m)
    (hk : ∀ (h_d : FullHdr) (m_d : Mem 64), h_d.CfgEq h → h_d.arena_len = h.arena_len →
      let vsm := vsc.set .arena
        (vsc.arena.set p.toNat ((vsc.arena[p.toNat]'hp_arr) ||| 0x00080000#32))
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h_d vs0 vsm →
      (Eq (h_d.At hp) ⋆ ArrSet h_d congFwdSubsumeArrs vsm ⋆ R) m_d → wp Γ Q X k m_d) :
    wp Γ Q X (fs_markGarb_expr hp h.arena p hdr sz k) m := by
  unfold fs_markGarb_expr
  have hm_ar : (array (t := i32) h.arena vsc.arena ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsc ⋆ R)) m := by
    rw [fs_carve_arena] at hmc; fperm hmc
  c0_hfast_nogrp_nobound
  refine wp_st32 hm_ar rfl hp_arr fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (off := 472) (by decide) (FullHdr.slice_arena_garbage h) (by fperm hm1) ?_
  c0_hfast_nogrp_nobound
  refine wp_st_hdr64 (off := 472) (by decide) (FullHdr.set_arena_garbage_toBytes h _)
    (by fperm hm1) fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
  let ag' := h.arena_garbage + 3#64 + sz.setWidth 64
  let hm := h.set_arena_garbage ag'
  let vsm := vsc.set .arena (vsc.arena.set p.toNat ((vsc.arena[p.toNat]'hp_arr) ||| 0x00080000#32))
  have hstm := fs_coreState_markGarb hstc hp_ref hp_arr ag'
  have hrestm : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsc =
      ArrSet hm (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsm :=
    (by arr_congr : ArrSet h _ vsc = ArrSet h _ vsm).trans (ArrSet.congr_hdr rfl)
  refine fs_dec_hdr_red_wp Γ hstm (by
      rw [fs_carve_arena, ← hrestm, show vsm.arena = vsc.arena.set p.toNat (hdr ||| 524288#32)
        by dsimp only [vsm]; rw [hhdr]; rfl, show hm.arena = h.arena from rfl]
      dsimp only [ag', hm, Arg.val] at hm2 ⊢; fperm hm2)
    fun h_d m_d hcfg_d hal_d _ hst_d hm_d => hk h_d m_d hcfg_d hal_d hst_d hm_d

/-! ## 1. Pass-1 Loop Body (`fs_pass1_body_expr`, `fs_pass1_body_wp`) -/

private noncomputable def fs_pass1_post_expr {V : Ty → Type} {L : List Ty → Type}
    (hp pArena pLitMark pTmp pScr maxCand np ncand tk1 p : V i64) (hdr sz : V i32)
    (sat taut cMch ovf : V .bool) (msz : V i32) (Jp : L [i64, i64, i64]) : Expr V L [i64] :=
  let jNext : Expr V L [i64] := .jump Jp (.var np, (.var ncand, (.var tk1, ())))
  fs_clear_lm_expr pLitMark pTmp msz
    (.group (sig := [[]]) (fun _Jst => .cons (fun _ => fs_markGarb_expr hp pArena p hdr sz jNext)
       .nil) fun Jst =>
     .jnz (.var sat) (.jump Jst.1 ()) (.jnz (.var taut) (.jump Jst.1 ()) (.jnz (.var ovf) jNext
       (.let_ ⟨.cmp .eq i32 .bool rfl, (.var msz, (.imm 0, ()))⟩ fun p0 => .jnz (.var p0.1)
         (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pi2 =>
          .store (t := i64) (.imm 1) (.var pi2.1) (.ret (.imm 20, ())))
         (.let_ ⟨.cmp .eq i32 .bool rfl, (.var msz, (.imm 1, ()))⟩ fun p1b => .jnz (.var p1b.1)
           (fs_markGarb_expr hp pArena p hdr sz
              (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu1 =>
               .let_ ⟨.mul i64, (.var pu1.1, (.imm 4, ()))⟩ fun pu2 =>
               .let_ ⟨.add i64, (.var pTmp, (.var pu2.1, ()))⟩ fun pu3 => .load i32 (.var pu3.1)
                 fun u0 =>
               .call "kissat_assign_unit" (as := [i64, i32]) (bs := [.bool])
                 (Arg.var hp, (Arg.var u0, ())) fun pok =>
               .jnz (.var pok.1) jNext (.ret (.imm 20, ()))))
           (.jnz (.var cMch)
              (.group (sig := [[i64]]) (fun _Jnc => .cons (fun pnc_out =>
                 .jump Jp (.var np, (.var pnc_out.1, (.var tk1, ())))) .nil) fun Jnc =>
               .let_ ⟨.cmp .ult i64 .bool rfl, (.var ncand, (.var maxCand, ()))⟩ fun pnc =>
               .jnz (.var pnc.1)
                 (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps2b =>
                  .let_ ⟨.shl i64, (.var ncand, (.var ps2b.1, ()))⟩ fun pa1 =>
                  .let_ ⟨.mul i64, (.var pa1.1, (.imm 4, ()))⟩ fun pa2 =>
                  .let_ ⟨.add i64, (.var pScr, (.var pa2.1, ()))⟩ fun pa3 =>
                  .store (t := i32) (.var msz) (.var pa3.1)
                    (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps3b =>
                     .let_ ⟨.shl i64, (.var ncand, (.var ps3b.1, ()))⟩ fun pb1 =>
                     .let_ ⟨.add i64, (.var pb1.1, (.imm 1, ()))⟩ fun pb2 =>
                     .let_ ⟨.mul i64, (.var pb2.1, (.imm 4, ()))⟩ fun pb3 =>
                     .let_ ⟨.add i64, (.var pScr, (.var pb3.1, ()))⟩ fun pb4 =>
                     .let_ ⟨.trunc 64 32, (.var p, ())⟩ fun p32b =>
                     .store (t := i32) (.var p32b.1) (.var pb4.1)
                       (.let_ ⟨.add i64, (.var ncand, (.imm 1, ()))⟩ fun nc1 =>
                        .jump Jnc.1 (.var nc1.1, ())))) (.jump Jnc.1 (.var ncand, ()))) jNext))))))

private noncomputable def fs_pass1_step_expr {V : Ty → Type} {L : List Ty → Type}
    (hp cv64 pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand p np ncand tk1 : V i64)
    (hdr sz : V i32) (Jp : L [i64, i64, i64]) : Expr V L [i64] :=
  let jNext : Expr V L [i64] := .jump Jp (.var np, (.var ncand, (.var tk1, ())))
  .let_ ⟨.and i32, (.var hdr, (.imm 524288, ()))⟩ fun p6 =>
  .let_ ⟨.cmp .ne i32 .bool rfl, (.var p6.1, (.imm 0, ()))⟩ fun p7 =>
  .jnz (.var p7.1) jNext
    (.let_ ⟨.cmp .ult i32 .bool rfl, (.var sz, (.imm 3, ()))⟩ fun p8 =>
     .jnz (.var p8.1) jNext
       (.group (sig := [[.bool, .bool, .bool, .bool, i32, i32]]) (fun _Jk1 =>
           .cons (fun pk =>
             fs_pass1_post_expr hp pArena pLitMark pTmp pScr maxCand np ncand
               tk1 p hdr sz pk.1 pk.2.1 pk.2.2.1 pk.2.2.2.1 pk.2.2.2.2.1 Jp) .nil) fun Jk1 =>
        fs_pass1_k_expr pRepr pMinClr pArena pVals pLitMark pTmp p cv64 sz Jk1.1))

private noncomputable def fs_pass1_body_expr {V : Ty → Type} {L : List Ty → Type}
    (hp cv64 tl pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand lastIrred
      p ncand ticks : V i64) (Jp : L [i64, i64, i64]) (JpEx : L []) : Expr V L [i64] :=
  .let_ ⟨.cmp .ule i64 .bool rfl, (.var p, (.var lastIrred, ()))⟩ fun pc1 => .jnz (.var pc1.1)
    (.let_ ⟨.add i64, (.var hp, (.imm 48, ()))⟩ fun pa => .load i64 (.var pa.1) fun alen =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var p, (.var alen, ()))⟩ fun pc2 => .jnz (.var pc2.1)
       (.let_ ⟨.cmp .ult i64 .bool rfl, (.var ticks, (.var tl, ()))⟩ fun pc3 => .jnz (.var pc3.1)
          (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pi1 => .load i64 (.var pi1.1) fun inc =>
           .let_ ⟨.cmp .eq i64 .bool rfl, (.var inc, (.imm 0, ()))⟩ fun pc4 => .jnz (.var pc4.1)
             (.let_ ⟨.mul i64, (.var p, (.imm 4, ()))⟩ fun p1 =>
              .let_ ⟨.add i64, (.var pArena, (.var p1.1, ()))⟩ fun p2 => .load i32 (.var p2.1)
                fun hdr =>
              .let_ ⟨.add i64, (.var p, (.imm 2, ()))⟩ fun p3 =>
              .let_ ⟨.mul i64, (.var p3.1, (.imm 4, ()))⟩ fun p4 =>
              .let_ ⟨.add i64, (.var pArena, (.var p4.1, ()))⟩ fun p5 => .load i32 (.var p5.1)
                fun sz =>
              .let_ ⟨.trunc 64 32, (.var p, ())⟩ fun p32 =>
              .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32])
                (Arg.var hp, (Arg.var p32.1, ())) fun pnp32 =>
              .let_ ⟨.zext 32 64, (.var pnp32.1, ())⟩ fun np =>
              .let_ ⟨.add i64, (.var ticks, (.imm 1, ()))⟩ fun tk1 =>
              fs_pass1_step_expr hp cv64 pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand
                p np.1 ncand tk1.1 hdr sz Jp)
             (.jump JpEx ())) (.jump JpEx ())) (.jump JpEx ())) (.jump JpEx ())

private theorem fs_pass1_post_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mk : Mem 64} {hp : BitVec 64}
    {tl maxCand np p ncand ticks : Val i64} {hdr sz msz : Val i32}
    {sat taut c_mch ovf : Bool} {Jp : Cont [i64, i64, i64]}
    {repr_k tmp_k : List (BitVec 32)} {lm_k : List (BitVec 8)}
    (hmaxc_eq : maxCand.toNat = h.scratch_cap.toNat / 2) (hnc_le : ncand.toNat ≤ maxCand.toNat)
    (htk1 : (ticks + 1).toNat = ticks.toNat + 1) (htk_lt : ticks.toNat < tl.toNat)
    (hp_32n : (p.setWidth 32).toNat = p.toNat)
    (hp_ref0 : p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng_p : arenaClauseGarb vs.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz.toNat)
    (hhdr_eq : ∀ hp_arr : p.toNat < vs.arena.length, vs.arena[p.toNat]'hp_arr = hdr)
    (hnp_n : np.toNat = arenaNextOff vs.arena h.arena_len.toNat p.toNat)
    (hnp_bds : p.toNat < arenaNextOff vs.arena h.arena_len.toNat p.toNat ∧
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ≤ h.arena_len.toNat)
    (hnp_mem : arenaNextOff vs.arena h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ∈
        arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs) (htail : FwdArenaTail h0 vs0 vs)
    (hpairs : CongPairsOk (FsRefsPred h0 vs0) vs.scratch_buf ncand.toNat)
    (hstk : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0
      (((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k))
    (hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (hmk_ok : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k)
    (hsem_ok : sat = false → taut = false → ovf = false →
      FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat msz.toNat)
    (hmk : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs
      (((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k) ⋆ R) mk)
    (hJp : FsPass1Next F0 F_cur h0 h vs0 hp R maxCand tl p Jp)
    (hQ : FsExitPost F0 F_cur h0 vs0 hp R Q) :
    wp Γ Q X (fs_pass1_post_expr hp h.arena h.lit_mark h.tmp_lits h.scratch_buf maxCand np ncand
      (ticks + 1) p hdr sz sat taut c_mch ovf msz Jp) mk := by
  have htk1_le : (ticks + 1).toNat ≤ tl.toNat := htk1.symm ▸ htk_lt
  have hJc1 : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' → CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (FsRefsPred h0 vs0) vs'.scratch_buf ncand.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jp (np, ncand, ticks + 1, ()) m' := fun h' vs' m' hcfg' hal' hst' htail' hlm' hpairs' hm' =>
    hJp h' vs' np ncand (ticks + 1) m' hcfg' hal'
      (hnp_n.symm ▸ hnp_bds.1) (by rw [hal', hnp_n]; exact hnp_bds.2)
      (by rw [hal', hnp_n]; exact hnp_mem) hnc_le htk1_le hst' htail' hlm' hpairs' hm'
  have hsc := hst.core.caps.scratch_cap_lt
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hst.arr_lens .scratch_buf (by decide)
  have hcv_le := hst.core.bounds.cur_vars_le
  let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
  have hp_arr_k : p.toNat < vsk.arena.length := (fs_arena_ref_arr hst hp_ref).1
  unfold fs_pass1_post_expr
  refine fs_clear_lm_wp Γ hstk hmk hmsz_cv hmk_ok fun lm' mc hstc hclrc hmc => by
    let vsc := vsk.set .lit_mark lm'
    have hp_ref_c : p.toNat ∈ arenaClauseRefs vsc.arena h.arena_len.toNat := hp_ref
    have hp_arr_c : p.toNat < vsc.arena.length := hp_arr_k
    have hsc_c : vsc.scratch_buf = vs.scratch_buf := rfl
    have har_c : vsc.arena = vs.arena := rfl
    have hhdr_c : vsc.arena[p.toNat]'hp_arr_c = hdr := hhdr_eq (har_c ▸ hp_arr_c)
    refine wp_join0 (fun m' => m' = mc ∧ (sat = true ∨ taut = true)) ?_ ?_
    · rintro _ m' ⟨hm', _⟩; subst m'; rw [Blocks.get_here]
      refine fs_markGarb_wp hstc hp_ref_c hp_arr_c hhdr_c hmc
        fun h_d m_d hcfg_d hal_d hst_d hm_d => ?_
      have hmv_d : h_d.max_vars = h.max_vars := (congrArg FullHdrCfg.max_vars hcfg_d).symm
      exact hJc1 h_d _ m_d hcfg_d hal_d hst_d
        (fs_arenaTail_markGarb htail hst.hdr.arena_len hstc.core.witness.arena hp_ref_c hp_arr_c)
        (hmv_d ▸ hclrc) hpairs hm_d
    · intro Jst hJst; c0_hfast_nogrp_nobound
      · exact hJst mc ⟨rfl, Or.inl (by assumption)⟩
      · exact hJst mc ⟨rfl, Or.inr (by assumption)⟩
      · exact hJc1 h vsc mc rfl rfl hstc htail hclrc hpairs hmc
      · have hmsz0 : msz.toNat = 0 := congrArg BitVec.toNat (show msz = 0 from by assumption)
        have hsem0 := hmsz0 ▸ hsem_ok (by assumption) (by assumption) (by assumption)
        have hu_cur := fs_msz0_unsat (har_c ▸ har_len) hstc.core hp_ref_c hng_p hsz_eq hsem0
        refine wp_st_hdr64 (off := 1024) (by decide) (FullHdr.set_inconsistent_toBytes h _)
          (by fperm hmc) fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
        let hinc := h.set_inconsistent 1#64
        refine hQ 20#64 hinc vsc m1 (fs_coreState_set_inc hstc hu_cur 1#64) htail hclrc (Or.inr rfl)
          (fun _ => hstc.core.witness.ext_sound.2 hu_cur) ?_
        rw [← ArrSet.congr_hdr (show h.CfgEq hinc from rfl)]
        dsimp only [hinc, Arg.val] at hm1 ⊢; fperm hm1
      · have hmsz1 : msz.toNat = 1 := congrArg BitVec.toNat (show msz = 1 from by assumption)
        have h0_msz : 0 < msz.toNat := hmsz1.symm ▸ Nat.zero_lt_one
        have h0_tmp : 0 < vsc.tmp_lits.length := by
          change 0 < tmp_k.length
          rw [show tmp_k.length = h.max_vars.toNat from hstc.arr_lens .tmp_lits (by decide)]
          exact Nat.lt_of_lt_of_le h0_msz (Nat.le_trans hmsz_cv hcv_le)
        have h0_k : 0 < tmp_k.length := h0_tmp
        let u0 := vsc.tmp_lits[0]'h0_tmp
        have hu0_def : u0 = tmp_k[0]'h0_k := rfl
        have hu0_lt : u0.toNat < 2 * h.cur_vars.toNat := by
          have h_lt := hmk_ok.1 0 h0_msz
          rw [List.getElem?_eq_getElem h0_k, Option.getD_some] at h_lt; rwa [hu0_def]
        have hsem1 : FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat 1 :=
          hmsz1 ▸ hsem_ok (by assumption) (by assumption) (by assumption)
        have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [u0.toNat]) := by
          have h1 := fs_msz1_entails (har_c ▸ har_len) hstc.core hp_ref_c hng_p hsz_eq hsem1
          rw [List.getElem?_eq_getElem h0_k, Option.getD_some] at h1; rwa [hu0_def]
        refine fs_markGarb_wp hstc hp_ref_c hp_arr_c hhdr_c hmc
          fun h_d m_d hcfg_d hal_d hst_d hm_d => ?_
        let vsm := vsc.set .arena
          (vsc.arena.set p.toNat ((vsc.arena[p.toNat]'hp_arr_c) ||| 0x00080000#32))
        have hm_d_tmp : (array (t := i32) h_d.tmp_lits vsc.tmp_lits ⋆
            (Eq (h_d.At hp) ⋆ ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits])) vsm ⋆
              R)) m_d := by
          have h1 := hm_d; rw [fs_carve_tmp] at h1
          rw [show vsm.tmp_lits = vsc.tmp_lits from rfl] at h1; fperm h1
        rw [show h.tmp_lits = h_d.tmp_lits from congrArg FullHdrCfg.tmp_lits hcfg_d]
        c0_hfast_nogrp_nobound
        refine wp_ld32 hm_d_tmp (by decide) h0_tmp ?_; clear hm_d_tmp
        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddUnit
        refine ⟨F0, F_cur, h_d, vsm,
          ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm ⋆ R,
          cg_assignUnitOk_of_core hst_d.core.bounds
            (fun a ha => hst_d.arr_lens a (assignUnitArrs_sub_fwdSubsume ha)) hst_d.core.witness,
          fun _ => hent_u, ?_, ?_⟩
        · rw [show (Eq (h_d.At hp) ⋆ ArrSet h_d assignUnitArrs vsm ⋆
              (ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm ⋆ R)) =
              (Eq (h_d.At hp) ⋆ ArrSet h_d congFwdSubsumeArrs vsm ⋆ R) by
            rw [fs_carve_assignUnit]; fperm]; exact hm_d
        intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs1 m1 _h1
          hpost1 hm1
        let h1 := assignUnitHdr h_d te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
        have hst1 := cg_coreState_of_assignUnit hst_d hpost1
        have htail1 : FwdArenaTail h0 vs0 vs1 := fun idx hidx => by
          rw [show vs1.arena = vsm.arena from hpost1.unowned_eq .arena (by decide)]
          exact fs_arenaTail_markGarb htail hst.hdr.arena_len hstc.core.witness.arena
            hp_ref_c hp_arr_c idx hidx
        have hlm1' : CongLitMarksClear h1.max_vars.toNat vs1.lit_mark := by
          change CongLitMarksClear h_d.max_vars.toNat vs1.lit_mark
          rw [show vs1.lit_mark = vsm.lit_mark from hpost1.unowned_eq .lit_mark (by decide),
            show h_d.max_vars = h.max_vars from (congrArg FullHdrCfg.max_vars hcfg_d).symm]
          exact hclrc
        have hm1_pack : (Eq (h1.At hp) ⋆ ArrSet h1 congFwdSubsumeArrs vs1 ⋆ R) m1 := by
          have hrest : ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm =
              ArrSet h1 (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs1 :=
            (ArrSet.congr_vals fun a ha => by
              have hf := (List.mem_filter.mp ha).2
              simp only [decide_eq_true_eq] at hf
              exact (hpost1.unowned_eq a hf).symm).trans (ArrSet.congr_hdr rfl)
          rw [fs_carve_assignUnit, ← hrest]; fperm hm1
        c0_hfast_nogrp_nobound
        · exact hJc1 h1 vs1 m1 hcfg_d hal_d hst1 htail1 hlm1'
            (by rw [show vs1.scratch_buf = vsm.scratch_buf from
              hpost1.unowned_eq .scratch_buf (by decide)]; exact hpairs) hm1_pack
        · have hu0 := (hpost1.on_false_lt (by
            change u0.toNat < 2 * h_d.cur_vars.toNat
            rw [hst_d.hdr.cur_vars, hst.hdr.cur_vars.symm]; exact hu0_lt) (by assumption)).1
          exact hQ 20#64 h1 vs1 m1 hst1 htail1 hlm1' (Or.inr rfl) (fun _ => hu0) hm1_pack
      · refine wp_join_group (ts := [i64])
          (fun (nc', ()) mj => ∃ vsj, nc'.toNat ≤ maxCand.toNat ∧
            CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsj ∧
            FwdArenaTail h0 vs0 vsj ∧ CongLitMarksClear h.max_vars.toNat vsj.lit_mark ∧
            CongPairsOk (FsRefsPred h0 vs0) vsj.scratch_buf nc'.toNat ∧
            (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsj ⋆ R) mj) ?_ ?_
        · rintro _ ⟨nc', ⟨⟩⟩ mj ⟨vsj, hncj, hstj, htailj, hlmj, hpairsj, hmj⟩
          rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          exact hJp h vsj np nc' (ticks + 1) mj rfl rfl
            (hnp_n.symm ▸ hnp_bds.1) (hnp_n.symm ▸ hnp_bds.2)
            (hnp_n.symm ▸ hnp_mem) hncj htk1_le hstj htailj hlmj hpairsj hmj
        · intro Jnc hJnc
          c0_hfast_nogrp_nobound
          · obtain ⟨hnc1, hnc1_le, hnc2_s, hnc21_s, h2nc, h2nc1⟩ :=
              fs_cand_push_bounds hmaxc_eq hsc (by assumption)
            have hm_sc_c : (array (t := i32) h.scratch_buf vsc.scratch_buf ⋆
                (Eq (h.At hp) ⋆ ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsc ⋆
                  R)) mc := by rw [fs_carve_scr] at hmc; fperm hmc
            clear hmc
            refine wp_st32 hm_sc_c hnc2_s (by rw [hsc_c, hscr_len]; exact h2nc) fun m1 hm1 => ?_
            c0_hfast_nogrp_nobound
            refine wp_st32 hm1 hnc21_s (by rw [List.length_set, hsc_c, hscr_len]; exact h2nc1)
              fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
            let scr_n := (vsc.scratch_buf.set (2 * ncand.toNat) msz).set
              (2 * ncand.toNat + 1) (p.setWidth 32)
            let vsn := vsc.set .scratch_buf scr_n
            have hstn := fs_coreState_set_arr hstc (a := .scratch_buf) (xs := scr_n) (by decide)
              (by unfold expectedArrLen; dsimp only [scr_n]
                  exact List.length_set.trans (List.length_set.trans (hsc_c ▸ hscr_len)))
            have hpairs' := fs_congPairsOk_push hpairs (key := msz) (cr := p.setWidth 32)
              (hscr_len ▸ h2nc1) (by dsimp only [FsRefsPred]; rw [hp_32n]; exact hp_ref0)
            refine hJnc (ncand + 1, ()) m2 ⟨vsn, hnc1_le, hstn, htail, hclrc,
              hnc1.symm ▸ hpairs', ?_⟩
            rw [fs_carve_scr h vsn]
            have hrest : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsn =
                ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsc := by arr_congr
            rw [hrest]; dsimp only [vsn, scr_n, Arg.val] at hm2 ⊢; fperm hm2
          · exact hJnc (ncand, ()) mc ⟨vsc, hnc_le, hstc, htail, hclrc, hpairs, hmc⟩
      · exact hJc1 h vsc mc rfl rfl hstc htail hclrc hpairs hmc

private theorem fs_pass1_step_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mp : Mem 64} {hp : BitVec 64}
    {tl maxCand p np ncand ticks : Val i64} {hdr sz : Val i32} {Jp : Cont [i64, i64, i64]}
    (hmaxc_eq : maxCand.toNat = h.scratch_cap.toNat / 2) (hnc_le : ncand.toNat ≤ maxCand.toNat)
    (htk1 : (ticks + 1).toNat = ticks.toNat + 1) (htk_lt : ticks.toNat < tl.toNat)
    (hp_32n : (p.setWidth 32).toNat = p.toNat)
    (hp_ref0 : p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz.toNat)
    (hnp_n : np.toNat = arenaNextOff vs.arena h.arena_len.toNat p.toNat)
    (hnp_bds : p.toNat < arenaNextOff vs.arena h.arena_len.toNat p.toNat ∧
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ≤ h.arena_len.toNat)
    (hnp_mem : arenaNextOff vs.arena h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ∈
        arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs) (htail : FwdArenaTail h0 vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpairs : CongPairsOk (FsRefsPred h0 vs0) vs.scratch_buf ncand.toNat)
    (hhdr_eq : ∀ hp_arr : p.toNat < vs.arena.length, vs.arena[p.toNat]'hp_arr = hdr)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp)
    (hJp : FsPass1Next F0 F_cur h0 h vs0 hp R maxCand tl p Jp)
    (hQ : FsExitPost F0 F_cur h0 vs0 hp R Q) :
    wp Γ Q X (fs_pass1_step_expr hp h.cur_vars h.repr h.min_clr h.arena h.values h.lit_mark
      h.tmp_lits h.scratch_buf maxCand p np ncand (ticks + 1#64) hdr sz Jp) mp := by
  have hp_arr := (fs_arena_ref_arr hst hp_ref).1
  unfold fs_pass1_step_expr; c0_hfast_nogrp_nobound
  · exact hJp h vs np ncand (ticks + 1) mp rfl rfl (hnp_n.symm ▸ hnp_bds.1)
      (hnp_n.symm ▸ hnp_bds.2) (hnp_n.symm ▸ hnp_mem) hnc_le (htk1.symm ▸ htk_lt)
      hst htail hlm hpairs hmp
  · exact hJp h vs np ncand (ticks + 1) mp rfl rfl (hnp_n.symm ▸ hnp_bds.1)
      (hnp_n.symm ▸ hnp_bds.2) (hnp_n.symm ▸ hnp_mem) hnc_le (htk1.symm ▸ htk_lt)
      hst htail hlm hpairs hmp
  · have hng_p : arenaClauseGarb vs.arena p.toNat = false := by
      unfold arenaClauseGarb arenaHdr
      rw [List.getElem?_eq_getElem hp_arr, Option.getD_some, hhdr_eq hp_arr]
      exact fs_garb_false_of_and (by assumption)
    refine wp_join_group (ts := [.bool, .bool, .bool, .bool, i32, i32])
      (fun (sat, taut, _c_mch, ovf, msz, _k, ()) mk => ∃ repr_k tmp_k lm_k,
        let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
        msz.toNat ≤ h.cur_vars.toNat ∧
        FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
        (sat = false → taut = false → ovf = false →
          FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat msz.toNat) ∧
        (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk) ?_ ?_
    · rintro _ ⟨sat, taut, c_mch, ovf, msz, _k, ⟨⟩⟩ mk
        ⟨repr_k, tmp_k, lm_k, hstk, hmsz_cv, hmk_ok, hsem_ok, hmk⟩
      rw [Blocks.get_here]; dsimp only
      exact fs_pass1_post_wp Γ hAddUnit hmaxc_eq hnc_le htk1 htk_lt hp_32n
        hp_ref0 hp_ref hng_p hsz_eq (fun _ => hhdr_eq _) hnp_n hnp_bds hnp_mem hst htail
        hpairs hstk hmsz_cv hmk_ok hsem_ok hmk hJp hQ
    · intro Jk1 hJk1
      exact fs_pass1_k_wp Γ hFind hst hlm hp_ref hng_p hsz_eq hmp
        fun sat taut c_mch ovf msz k_r mk h => hJk1 (sat, taut, c_mch, ovf, msz, k_r, ()) mk h

private theorem fs_pass1_body_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mp : Mem 64} {hp : BitVec 64}
    {tl maxCand lastIrred p ncand ticks : Val i64} {Jp : Cont [i64, i64, i64]} {JpEx : Cont []}
    (hmaxc_eq : maxCand.toNat = h.scratch_cap.toNat / 2) (hnc_le : ncand.toNat ≤ maxCand.toNat)
    (hp_mem : p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs) (htail : FwdArenaTail h0 vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpairs : CongPairsOk (FsRefsPred h0 vs0) vs.scratch_buf ncand.toNat)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp)
    (hJp : FsPass1Next F0 F_cur h0 h vs0 hp R maxCand tl p Jp) (hJpEx : JpEx () mp)
    (hQ : FsExitPost F0 F_cur h0 vs0 hp R Q) :
    wp Γ Q X (fs_pass1_body_expr hp h.cur_vars tl h.repr h.min_clr h.arena h.values h.lit_mark
      h.tmp_lits h.scratch_buf maxCand lastIrred p ncand ticks Jp JpEx) mp := by
  unfold fs_pass1_body_expr; c0_hfast_nogrp_nobound
  · refine wp_ld_hdr64 (off := 48) (by decide) (FullHdr.slice_arena_len h) (by fperm hmp) ?_
    c0_hfast_nogrp_nobound
    · refine wp_ld_hdr64 (off := 1024) (by decide) (FullHdr.slice_inconsistent h) (by fperm hmp) ?_
      c0_hfast_nogrp_nobound
      · have hp_lt : p.toNat < h.arena_len.toNat := by assumption
        have htk_lt : ticks.toNat < tl.toNat := by assumption
        obtain ⟨hp_ref0, hp_ref, hp_arr, hp2_arr, hp_32n, hp2_eq, har_ok, hnp_n, hnp_bds,
          hnp_mem, hsz_eq⟩ := fs_arena_step_props hst hp_lt hp_mem
        have hm_ar : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
            (ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vs ⋆ R)) mp := by
          rw [fs_carve_arena] at hmp; fperm hmp
        refine wp_ld32 (by fperm hm_ar) rfl hp_arr ?_; c0_hfast_nogrp_nobound
        refine wp_ld32 (by fperm hm_ar) hp2_eq hp2_arr ?_; c0_hfast_nogrp_nobound
        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hNext
        refine ⟨h, vs.arena, _, har_ok, hm_ar, ?_⟩; c0_hfast_nogrp_nobound
        exact fs_pass1_step_wp Γ hAddUnit hFind hmaxc_eq hnc_le (fs_bv64_inc htk_lt) htk_lt
          hp_32n hp_ref0 hp_ref hsz_eq hnp_n hnp_bds hnp_mem hst htail hlm hpairs
          (fun _ => rfl) hmp hJp hQ
      · exact hJpEx
    · exact hJpEx
    · exact hJpEx
  · exact hJpEx

/-! ## 1b. Pre-pass Watch-Slot Fixup (`fs_swap_slot_wp`, `fs_prepass_wp`) -/

private theorem fs_carve_ar_vals (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena, .values])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
    [.arena, .values] (by decide) congFwdSubsumeArrs_nodup (by decide)
  rw [h1]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

private noncomputable def fs_swap_slot_expr {V : Ty → Type} {L : List Ty → Type}
    (pArena pVals sp nlits : V i64) (ssz : V i32) (slot : Nat)
    (k : Expr V L [i64]) : Expr V L [i64] :=
  let sgn0 (op : CmpOp) (v : V i8) (kf : V .bool → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 => .let_ ⟨.sext 8 32, (.var v, ())⟩ fun v32 =>
    .let_ ⟨.sext 8 32, (.var z8.1, ())⟩ fun z32 =>
    .let_ ⟨.cmp op i32 .bool rfl, (.var v32.1, (.var z32.1, ()))⟩ fun c => kf c.1
  .let_ ⟨.add i64, (.var sp, (.imm (BitVec.ofNat 64 (3 + slot)), ()))⟩ fun p1 =>
  .let_ ⟨.mul i64, (.var p1.1, (.imm 4, ()))⟩ fun p2 =>
  .let_ ⟨.add i64, (.var pArena, (.var p2.1, ()))⟩ fun p3 => .load i32 (.var p3.1) fun a =>
  .group (sig := [[]]) (fun _Jd => .cons (fun _ => k) .nil) fun Jd =>
  .let_ ⟨.zext 32 64, (.var a, ())⟩ fun az =>
  .let_ ⟨.cmp .ult i64 .bool rfl, (.var az.1, (.var nlits, ()))⟩ fun c1 => .jnz (.var c1.1)
    (.let_ ⟨.zext 32 64, (.var a, ())⟩ fun az2 =>
     .let_ ⟨.add i64, (.var pVals, (.var az2.1, ()))⟩ fun pv => .load i8 (.var pv.1) fun va =>
     sgn0 .slt va fun c2 => .jnz (.var c2)
       (.group (sig := [[i32]]) (fun _Jb => .cons (fun _ => .jump Jd.1 ()) .nil) fun Jb =>
        .group (sig := [[i32]]) (fun Jsk => .cons (fun sk =>
          .let_ ⟨.cmp .ult i32 .bool rfl, (.var sk.1, (.var ssz, ()))⟩ fun c3 => .jnz (.var c3.1)
            (.let_ ⟨.add i64, (.var sp, (.imm 3, ()))⟩ fun q1 =>
             .let_ ⟨.zext 32 64, (.var sk.1, ())⟩ fun q2 =>
             .let_ ⟨.add i64, (.var q1.1, (.var q2.1, ()))⟩ fun q3 =>
             .let_ ⟨.mul i64, (.var q3.1, (.imm 4, ()))⟩ fun q4 =>
             .let_ ⟨.add i64, (.var pArena, (.var q4.1, ()))⟩ fun q5 => .load i32 (.var q5.1)
               fun sl =>
             .group (sig := [[]]) (fun _Jc => .cons (fun _ =>
               .let_ ⟨.add i32, (.var sk.1, (.imm 1, ()))⟩ fun sk1 =>
               .jump Jsk.1 (.var sk1.1, ())) .nil) fun Jc =>
             .let_ ⟨.zext 32 64, (.var sl, ())⟩ fun slz =>
             .let_ ⟨.cmp .ult i64 .bool rfl, (.var slz.1, (.var nlits, ()))⟩ fun c4 =>
             .jnz (.var c4.1)
               (.let_ ⟨.zext 32 64, (.var sl, ())⟩ fun slz2 =>
                .let_ ⟨.add i64, (.var pVals, (.var slz2.1, ()))⟩ fun pv2 =>
                .load i8 (.var pv2.1) fun vsl => sgn0 .sge vsl fun c5 => .jnz (.var c5)
                  (.let_ ⟨.add i64, (.var sp, (.imm (BitVec.ofNat 64 (3 + slot)), ()))⟩ fun s1 =>
                   .let_ ⟨.mul i64, (.var s1.1, (.imm 4, ()))⟩ fun s2 =>
                   .let_ ⟨.add i64, (.var pArena, (.var s2.1, ()))⟩ fun s3 =>
                   .store (t := i32) (.var sl) (.var s3.1)
                     (.let_ ⟨.add i64, (.var sp, (.imm 3, ()))⟩ fun t1 =>
                      .let_ ⟨.zext 32 64, (.var sk.1, ())⟩ fun t2 =>
                      .let_ ⟨.add i64, (.var t1.1, (.var t2.1, ()))⟩ fun t3 =>
                      .let_ ⟨.mul i64, (.var t3.1, (.imm 4, ()))⟩ fun t4 =>
                      .let_ ⟨.add i64, (.var pArena, (.var t4.1, ()))⟩ fun t5 =>
                      .store (t := i32) (.var a) (.var t5.1) (.jump Jb.1 (.var sk.1, ()))))
                  (.jump Jc.1 ())) (.jump Jc.1 ())) (.jump Jb.1 (.var sk.1, ()))) .nil)
          fun Jsk => .jump Jsk.1 (.imm (BitVec.ofNat 32 (1 + slot)), ())) (.jump Jd.1 ()))
    (.jump Jd.1 ())

private theorem fs_swap_slot_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp sp nlits : Val i64} {ssz : Val i32} {slot : Nat}
    {k : Expr Val Cont [i64]}
    (hslot : slot < 2) (hnlits : nlits.toNat = 2 * h0.cur_vars.toNat)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    (hsp_ref : sp.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat)
    (hsz_eq : arenaClauseSize vs.arena sp.toNat = ssz.toNat) (hsz_ge : 3 ≤ ssz.toNat)
    (hm : (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs' →
      FwdArenaTail h0 vs0 vs' → (∀ b, b ≠ .arena → vs' b = vs b) →
      arenaClauseSize vs'.arena sp.toNat = ssz.toNat →
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_swap_slot_expr h0.arena h0.values sp nlits ssz slot k) m := by
  have hnl_le : nlits.toNat ≤ 2 * h0.max_vars.toNat :=
    hnlits ▸ Nat.mul_le_mul_left 2 hst.core.bounds.cur_vars_le
  have hvl_len : vs.values.length = 2 * h0.max_vars.toNat := hst.arr_lens .values (by decide)
  have hslot_sz : slot < ssz.toNat :=
    Nat.lt_of_lt_of_le hslot (Nat.le_trans (by decide) hsz_ge)
  obtain ⟨hpa, hpa64⟩ := fs_clause_lit_arr hst hsp_ref hsz_eq hslot_sz
  have hslot_off : (sp + BitVec.ofNat 64 (3 + slot)).toNat = sp.toNat + 3 + slot := by
    rw [Common.bv64_add_off_toNat (3 + slot) (by rw [← Nat.add_assoc]; exact hpa64), Nat.add_assoc]
  have hnoop_mem := hm; rw [fs_carve_ar_vals] at hm
  let R' := ArrSet h0 (congFwdSubsumeArrs.filter (· ∉ [.arena, .values])) vs ⋆ R
  have hm' : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      array (t := i8) h0.values vs.values ⋆ R') m := by dsimp only [R']; fperm hm
  have packMem : ∀ (ar' : List (BitVec 32)) (m' : Mem 64),
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar' ⋆
        array (t := i8) h0.values vs.values ⋆ R') m' →
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs (vs.set .arena ar') ⋆ R) m' := by
    intro ar' m' hm1
    have hrest : ArrSet h0 (congFwdSubsumeArrs.filter (· ∉ [.arena, .values]))
        (vs.set .arena ar') =
        ArrSet h0 (congFwdSubsumeArrs.filter (· ∉ [.arena, .values])) vs := by arr_congr
    rw [fs_carve_ar_vals, hrest, show (vs.set .arena ar').arena = ar' from rfl,
      show (vs.set .arena ar').values = vs.values from rfl]
    dsimp only [R'] at hm1; fperm hm1
  clear hm; clear_value R'
  unfold fs_swap_slot_expr; c0_hfast_nogrp_nobound
  refine wp_ld32 (by fperm hm') hslot_off hpa ?_
  let a := vs.arena[sp.toNat + 3 + slot]'hpa
  refine wp_join0
    (fun md => ∃ vs', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs' ∧
      FwdArenaTail h0 vs0 vs' ∧ (∀ b, b ≠ .arena → vs' b = vs b) ∧
      arenaClauseSize vs'.arena sp.toNat = ssz.toNat ∧
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs' ⋆ R) md) ?_ ?_
  · rintro _ md ⟨vs', hst', htail', hne', hsz', hmd⟩
    rw [Blocks.get_here]; exact hk vs' md hst' htail' hne' hsz' hmd
  · intro Jd hJd
    have hnoop : Jd () m := hJd m ⟨vs, hst, htail, fun _ _ => rfl, hsz_eq, hnoop_mem⟩
    clear hnoop_mem; c0_hfast_nogrp_nobound
    · have ha_lt := fs_lit_lt_vals (l := a) (by assumption) hnl_le hvl_len
      refine wp_ld8 (by fperm hm') (FC.bv32_setWidth64_toNat a) ha_lt ?_
      c0_hfast_nogrp_nobound
      · refine wp_join_group (ts := [i32]) (fun _ mb => Jd () mb) ?_ ?_
        · rintro _ _ mb hmb; rw [Blocks.get_here]; exact hmb
        · intro Jb hJb
          refine wp_loop_inv (ts := [i32])
            (fun (sk, ()) m' => m' = m ∧ sk.toNat ≤ ssz.toNat)
            (fun (sk, ()) _ => ssz.toNat - sk.toNat) ?_ ?_
          · intro _ hJsk; c0_hfast_nogrp_nobound
            have h1s : 1 + slot < 3 := Nat.add_lt_add_left hslot 1
            exact hJsk (BitVec.ofNat 32 (1 + slot), ()) m
              ⟨rfl, by rw [bv32_ofNat_toNat (Nat.lt_trans h1s (by decide))]
                       exact Nat.le_trans (Nat.le_of_lt h1s) hsz_ge⟩
          · rintro _ ⟨sk, ⟨⟩⟩ m' ⟨hm'_eq, _⟩ hJsk
            subst m'; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            · have hsk_lt : sk.toNat < ssz.toNat := by assumption
              obtain ⟨hpb, hpb64⟩ := fs_clause_lit_arr hst hsp_ref hsz_eq hsk_lt
              have hpb_off := bv64_add3_zext_toNat (p := sp) (j := sk) hpb64
              have hsk1 := fs_bv32_add1_lt hsk_lt
              refine wp_ld32 (by fperm hm') hpb_off hpb ?_
              let sl := vs.arena[sp.toNat + 3 + sk.toNat]'hpb
              refine wp_join0 (fun m'' => m'' = m) ?_ ?_
              · rintro _ m'' hm''; subst m''; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
                exact hJsk (sk + 1, ()) m (by dsimp only; rw [hsk1]; exact fs_sub_succ_lt hsk_lt)
                  ⟨rfl, hsk1.symm ▸ hsk_lt⟩
              · intro Jc hJc; c0_hfast_nogrp_nobound
                · have hsl_lt := fs_lit_lt_vals (l := sl) (by assumption) hnl_le hvl_len
                  refine wp_ld8 (by fperm hm') (FC.bv32_setWidth64_toNat sl) hsl_lt ?_
                  c0_hfast_nogrp_nobound
                  · refine wp_st32 (by fperm hm') hslot_off hpa fun m1 hm1 => ?_
                    c0_hfast_nogrp_nobound
                    refine wp_st32 hm1 hpb_off (by rw [List.length_set]; exact hpb)
                      fun m_sw hm_sw => ?_; c0_hfast_nogrp_nobound
                    obtain ⟨hst', htail'⟩ := fs_coreState_swapLits hst htail hsp_ref hsz_eq
                      hslot_sz hsk_lt hpa hpb
                    let ar' := (vs.arena.set (sp.toNat + 3 + slot) sl).set
                      (sp.toNat + 3 + sk.toNat) a
                    have hsz' : arenaClauseSize ar' sp.toNat = ssz.toNat := by
                      unfold arenaClauseSize; dsimp only [ar']
                      rw [List.getElem?_set_ne (fs_ne_add2_of_add3 _ _),
                        List.getElem?_set_ne (fs_ne_add2_of_add3 _ _)]
                      exact hsz_eq
                    have hmar' : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar' ⋆
                        array (t := i8) h0.values vs.values ⋆ R') m_sw := by
                      dsimp only [ar', sl, a, Arg.val] at hm_sw ⊢; fperm hm_sw
                    exact hJb (sk, ()) m_sw (hJd m_sw ⟨vs.set .arena ar', hst', htail',
                      fun b hb => ArrVals.get_set_ne vs hb ar', hsz', packMem ar' m_sw hmar'⟩)
                  · exact hJc m rfl
                · exact hJc m rfl
            · exact hJb (sk, ()) m hnoop
      · exact hnoop
    · exact hnoop

private noncomputable def fs_prepass_expr {V : Ty → Type} {L : List Ty → Type}
    (hp pArena pVals nlits : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Jsp => .cons (fun sp =>
    .let_ ⟨.add i64, (.var hp, (.imm 48, ()))⟩ fun p1 => .load i64 (.var p1.1) fun alen =>
    .let_ ⟨.cmp .ult i64, (.var sp.1, (.var alen, ()))⟩ fun c0 => .jnz (.var c0.1)
      (.let_ ⟨.mul i64, (.var sp.1, (.imm 4, ()))⟩ fun p3 =>
       .let_ ⟨.add i64, (.var pArena, (.var p3.1, ()))⟩ fun p4 => .load i32 (.var p4.1) fun shdr =>
       .let_ ⟨.add i64, (.var sp.1, (.imm 2, ()))⟩ fun p5 =>
       .let_ ⟨.mul i64, (.var p5.1, (.imm 4, ()))⟩ fun p6 =>
       .let_ ⟨.add i64, (.var pArena, (.var p6.1, ()))⟩ fun p7 => .load i32 (.var p7.1) fun ssz =>
       .let_ ⟨.trunc 64 32, (.var sp.1, ())⟩ fun p8 =>
       .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32])
         (Arg.var hp, (Arg.var p8.1, ())) fun p9 =>
       .let_ ⟨.zext 32 64, (.var p9.1, ())⟩ fun snp =>
       .group (sig := [[]]) (fun Jn => .cons (fun _ => .jump Jsp.1 (.var snp.1, ())) .nil) fun Jn =>
       .let_ ⟨.and i32, (.var shdr, (.imm 524288, ()))⟩ fun p11 =>
       .let_ ⟨.cmp .eq i32, (.var p11.1, (.imm 0, ()))⟩ fun p12 => .jnz (.var p12.1)
         (.let_ ⟨.cmp .uge i32, (.var ssz, (.imm 3, ()))⟩ fun p13 => .jnz (.var p13.1)
            (fs_swap_slot_expr pArena pVals sp.1 nlits ssz 0
              (fs_swap_slot_expr pArena pVals sp.1 nlits ssz 1 (.jump Jn.1 ())))
            (.jump Jn.1 ())) (.jump Jn.1 ())) k) .nil) (fun Jsp => .jump Jsp.1 (.imm 0, ()))

private theorem fs_prepass_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64} {hp nlits : Val i64}
    {k : Expr Val Cont [i64]}
    (hnlits : nlits.toNat = 2 * h0.cur_vars.toNat)
    (hst2 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs2)
    (htail2 : FwdArenaTail h0 vs0 vs2)
    (hlm2 : CongLitMarksClear h0.max_vars.toNat vs2.lit_mark)
    (hm2 : (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs2 ⋆ R) m2)
    (hk : ∀ vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs' →
      FwdArenaTail h0 vs0 vs' → CongLitMarksClear h0.max_vars.toNat vs'.lit_mark →
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_prepass_expr hp h0.arena h0.values nlits k) m2 := by
  unfold fs_prepass_expr
  have h0_mem : 0 = h0.arena_len.toNat ∨ 0 ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
    (Nat.eq_zero_or_pos h0.arena_len.toNat).elim (fun hz => Or.inl hz.symm) fun hpos =>
      Or.inr (hst2.arena_refs ▸ cg_arenaClauseRefs_zero_mem hst2.core.witness.arena hpos)
  refine wp_loop_inv (ts := [i64])
    (fun (sp, ()) msp => ∃ vs_s, sp.toNat ≤ h0.arena_len.toNat ∧
      (sp.toNat = h0.arena_len.toNat ∨ sp.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs_s ∧ FwdArenaTail h0 vs0 vs_s ∧
      CongLitMarksClear h0.max_vars.toNat vs_s.lit_mark ∧
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs_s ⋆ R) msp)
    (fun (sp, ()) _ => h0.arena_len.toNat - sp.toNat) ?_ ?_
  · intro _ hJsp; c0_hfast_nogrp_nobound
    exact hJsp (0#64, ()) m2 ⟨vs2, Nat.zero_le _, h0_mem, hst2, htail2, hlm2, hm2⟩
  · rintro _ ⟨sp, ⟨⟩⟩ msp ⟨vs_s, _, hsp_mem, hst_s, htail_s, hlm_s, hm_s⟩ ihsp
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_ld_hdr64 (off := 48) (by decide) (FullHdr.slice_arena_len h0) (by fperm hm_s) ?_
    c0_hfast_nogrp_nobound
    · obtain ⟨hsp_ref0, hsp_ref, hsp_arr, hsp2_arr, _, hsp2_eq, har_ok, hsnp_n, hsnp_bds,
        hsnp_mem, hsz_eq⟩ := fs_arena_step_props hst_s (by assumption) hsp_mem
      have hhm : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs_s.arena ⋆
          (ArrSet h0 (congFwdSubsumeArrs.filter (· ∉ [.arena])) vs_s ⋆ R)) msp := by
        rw [fs_carve_arena] at hm_s; fperm hm_s
      refine wp_ld32 (by fperm hhm) rfl hsp_arr ?_; c0_hfast_nogrp_nobound
      refine wp_ld32 (by fperm hhm) hsp2_eq hsp2_arr ?_; c0_hfast_nogrp_nobound
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hNext
      refine ⟨h0, vs_s.arena, _, har_ok, hhm, ?_⟩; c0_hfast_nogrp_nobound
      refine wp_join0
        (fun mn => ∃ vs_n, CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs_n ∧
          FwdArenaTail h0 vs0 vs_n ∧ CongLitMarksClear h0.max_vars.toNat vs_n.lit_mark ∧
          (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs_n ⋆ R) mn) ?_ ?_
      · rintro _ mn ⟨vs_n, hst_n, htail_n, hlm_n, hmn⟩
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact ihsp (_, ()) mn (by dsimp only; rw [hsnp_n]; exact fs_sub_lt hsnp_bds.1 hsnp_bds.2)
          ⟨vs_n, hsnp_n.symm ▸ hsnp_bds.2, hsnp_n.symm ▸ hsnp_mem, hst_n, htail_n, hlm_n, hmn⟩
      · intro Jn hJn; c0_hfast_nogrp_nobound
        · have hsz_ge : 3 ≤ (vs_s.arena[sp.toNat + 2]'hsp2_arr).toNat := by assumption
          refine fs_swap_slot_wp Γ (slot := 0) (by decide) hnlits hst_s htail_s
            hsp_ref hsz_eq hsz_ge hm_s fun vs_a ma hst_a htail_a hne_a hsz_a hma => ?_
          refine fs_swap_slot_wp Γ (slot := 1) (by decide) hnlits hst_a htail_a
            (hst_a.arena_refs.symm ▸ hsp_ref0) hsz_a hsz_ge hma
            fun vs_b mb hst_b htail_b hne_b _ hmb => ?_
          have hlm_b : CongLitMarksClear h0.max_vars.toNat vs_b.lit_mark := by
            rw [show vs_b.lit_mark = vs_s.lit_mark from
              (hne_b .lit_mark (by decide)).trans (hne_a .lit_mark (by decide))]
            exact hlm_s
          simpa only [LeanQbe.T.wp_jump] using hJn mb ⟨vs_b, hst_b, htail_b, hlm_b, hmb⟩
        · exact hJn msp ⟨vs_s, hst_s, htail_s, hlm_s, hm_s⟩
        · exact hJn msp ⟨vs_s, hst_s, htail_s, hlm_s, hm_s⟩
    · exact hk vs_s msp hst_s htail_s hlm_s hm_s

/-! ## 1c. Candidate Mergesort Fast-Path (`fs_mergesort_wp`) -/

private abbrev FsTmpPairsOk (P : BitVec 32 → BitVec 32 → Prop) (scr : List (BitVec 32))
    (n st en : Nat) : Prop :=
  ∀ i, st ≤ i → i < en → P (scr[2 * n + 2 * i]?.getD 0#32) (scr[2 * n + 2 * i + 1]?.getD 0#32)

private theorem fs_set_pair_eq {xs : List (BitVec 32)} {dst : Nat} {v0 v1 : BitVec 32}
    (hd1 : 2 * dst + 1 < xs.length) :
    let xs' := (xs.set (2 * dst) v0).set (2 * dst + 1) v1
    xs'.length = xs.length ∧ xs'[2 * dst]? = some v0 ∧ xs'[2 * dst + 1]? = some v1 ∧
    ∀ j, j ≠ dst → xs'[2 * j]? = xs[2 * j]? ∧ xs'[2 * j + 1]? = xs[2 * j + 1]? := by
  intro xs'
  have hd0 : 2 * dst < xs.length := Nat.lt_trans (Nat.lt_succ_self _) hd1
  have he := SortKit.list_set_even_eq (v := v0) hd0
  have ho := SortKit.list_set_odd_eq (xs := xs.set (2 * dst) v0) (v := v1)
    (by rw [List.length_set]; exact hd1)
  exact ⟨by rw [List.length_set, List.length_set], (ho dst).1.trans (he dst).2.2, (ho dst).2.2,
    fun j hj => ⟨(ho j).1.trans ((he j).2.1 hj), ((ho j).2.1 hj).trans (he j).1⟩⟩

private theorem fs_pair_idx_kit {ncand k : BitVec 64} {scrLen : Nat}
    (hscr_lt : scrLen < 2 ^ 28) (hcap : 4 * ncand.toNat ≤ scrLen) (hk : k.toNat < ncand.toNat) :
    2 * k.toNat < scrLen ∧ 2 * k.toNat + 1 < scrLen ∧
    2 * ncand.toNat + 2 * k.toNat < scrLen ∧ 2 * ncand.toNat + 2 * k.toNat + 1 < scrLen ∧
    2 * k.toNat + 1 < 2 * ncand.toNat ∧
    (k <<< BitVec.signExtend 64 1#32).toNat = 2 * k.toNat ∧
    (k <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * k.toNat + 1 ∧
    ((ncand + k) <<< BitVec.signExtend 64 1#32).toNat = 2 * ncand.toNat + 2 * k.toNat ∧
    ((ncand + k) <<< BitVec.signExtend 64 1#32 + 1#64).toNat =
      2 * ncand.toNat + 2 * k.toNat + 1 := by
  have h2n : 2 * ncand.toNat + 2 * ncand.toNat ≤ scrLen :=
    (Nat.add_mul 2 2 ncand.toNat).symm ▸ hcap
  have h2k1_2n : 2 * k.toNat + 1 < 2 * ncand.toNat :=
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (by decide) _)
      (Nat.mul_le_mul_left 2 hk)
  have hk1 : 2 * k.toNat + 1 < scrLen :=
    Nat.lt_of_lt_of_le h2k1_2n (Nat.le_trans (Nat.le_add_right _ _) h2n)
  have hk0 : 2 * k.toNat < scrLen := Nat.lt_trans (Nat.lt_succ_self _) hk1
  have hnk1 : 2 * ncand.toNat + 2 * k.toNat + 1 < scrLen := by
    rw [Nat.add_assoc]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2k1_2n _) h2n
  have hnk0 : 2 * ncand.toNat + 2 * k.toNat < scrLen := Nat.lt_trans (Nat.lt_succ_self _) hnk1
  have hn_lt : ncand.toNat < 2 ^ 28 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hcap) hscr_lt
  have hk30 : k.toNat < 2 ^ 30 := Nat.lt_trans (Nat.lt_trans hk hn_lt) (by decide)
  have hs0 := fs_shl1_sext_toNat k hk30
  have hs1 : (k <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * k.toNat + 1 := by
    rw [bv64_add1_toNat (by rw [hs0]; exact Nat.lt_trans hk1 (Nat.lt_trans hscr_lt (by decide))),
      hs0]
  have hnk_add : (ncand + k).toNat = ncand.toNat + k.toNat :=
    bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add hn_lt (Nat.lt_trans hk hn_lt)) (by decide))
  have hnk30 : (ncand + k).toNat < 2 ^ 30 := by
    rw [hnk_add]; exact Nat.lt_trans (Nat.add_lt_add hn_lt (Nat.lt_trans hk hn_lt)) (by decide)
  have hd0 : ((ncand + k) <<< BitVec.signExtend 64 1#32).toNat = 2 * ncand.toNat + 2 * k.toNat := by
    rw [fs_shl1_sext_toNat _ hnk30, hnk_add, Nat.mul_add]
  have hd1 : ((ncand + k) <<< BitVec.signExtend 64 1#32 + 1#64).toNat =
      2 * ncand.toNat + 2 * k.toNat + 1 := by
    rw [bv64_add1_toNat (by rw [hd0]; exact Nat.lt_trans hnk1 (Nat.lt_trans hscr_lt (by decide))),
      hd0]
  exact ⟨hk0, hk1, hnk0, hnk1, h2k1_2n, hs0, hs1, hd0, hd1⟩

private theorem fs_pairs_cpToTmp {P : BitVec 32 → BitVec 32 → Prop} {scr : List (BitVec 32)}
    {n st o : Nat} (src : Nat) (hsrc : src < n) (hd1 : 2 * n + 2 * o + 1 < scr.length)
    (hp : CongPairsOk P scr n) (ht : FsTmpPairsOk P scr n st o)
    (hs0 : 2 * src < scr.length) (hs1 : 2 * src + 1 < scr.length) :
    let scr' := (scr.set (2 * n + 2 * o) (scr[2 * src]'hs0)).set (2 * n + 2 * o + 1)
      (scr[2 * src + 1]'hs1)
    scr'.length = scr.length ∧ CongPairsOk P scr' n ∧ FsTmpPairsOk P scr' n st (o + 1) := by
  intro scr'
  have hmul : 2 * (n + o) = 2 * n + 2 * o := Nat.mul_add 2 n o
  obtain ⟨hlen, he0, he1, hne⟩ := fs_set_pair_eq (xs := scr) (dst := n + o)
    (v0 := scr[2 * src]'hs0) (v1 := scr[2 * src + 1]'hs1) (hmul.symm ▸ hd1)
  have hscr_eq : scr' = (scr.set (2 * (n + o)) (scr[2 * src]'hs0)).set
      (2 * (n + o) + 1) (scr[2 * src + 1]'hs1) := by rw [hmul]
  rw [hscr_eq]; refine ⟨hlen, fun i hi => ?_, fun i hsi hi => ?_⟩
  · obtain ⟨h0, h1⟩ := hne i (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right n o)))
    rw [h0, h1]; exact hp i hi
  · rw [← Nat.mul_add 2 n i]
    by_cases hio : i = o
    · subst i; rw [he0, he1]; have hok := hp src hsrc
      rw [List.getElem?_eq_getElem hs0, List.getElem?_eq_getElem hs1] at hok; exact hok
    · obtain ⟨h0, h1⟩ := hne (n + i) (fun h => hio (Nat.add_left_cancel h))
      rw [h0, h1, Nat.mul_add 2 n i]
      exact ht i hsi (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hio)

private theorem fs_pairs_cpFromTmp {P : BitVec 32 → BitVec 32 → Prop} {scr : List (BitVec 32)}
    {n st en : Nat} (cp : Nat) (hen : en ≤ n) (hcp1 : st ≤ cp) (hcp2 : cp < en)
    (hd1 : 2 * cp + 1 < scr.length) (hp : CongPairsOk P scr n) (ht : FsTmpPairsOk P scr n st en)
    (hs0 : 2 * n + 2 * cp < scr.length) (hs1 : 2 * n + 2 * cp + 1 < scr.length) :
    let scr' := (scr.set (2 * cp) (scr[2 * n + 2 * cp]'hs0)).set (2 * cp + 1)
      (scr[2 * n + 2 * cp + 1]'hs1)
    scr'.length = scr.length ∧ CongPairsOk P scr' n ∧ FsTmpPairsOk P scr' n st en := by
  intro scr'
  obtain ⟨hlen, he0, he1, hne⟩ := fs_set_pair_eq (xs := scr) (dst := cp)
    (v0 := scr[2 * n + 2 * cp]'hs0) (v1 := scr[2 * n + 2 * cp + 1]'hs1) hd1
  refine ⟨hlen, fun i hi => ?_, fun i hsi hi => ?_⟩
  · by_cases hic : i = cp
    · subst i; rw [he0, he1]; have hok := ht cp hcp1 hcp2
      rw [List.getElem?_eq_getElem hs0, List.getElem?_eq_getElem hs1] at hok; exact hok
    · obtain ⟨h0, h1⟩ := hne i hic; rw [h0, h1]; exact hp i hi
  · rw [← Nat.mul_add 2 n i]
    obtain ⟨h0, h1⟩ := hne (n + i)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hcp2 (Nat.le_trans hen (Nat.le_add_right n i))))
    rw [h0, h1, Nat.mul_add 2 n i]; exact ht i hsi hi

private noncomputable def fs_shl1_expr {V : Ty → Type} {L : List Ty → Type}
    (x : V i64) (kf : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s => .let_ ⟨.shl i64, (.var x, (.var s.1, ()))⟩ (kf ·.1)

private noncomputable def fs_addr0_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr idx : V i64) (kf : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  fs_shl1_expr idx fun a => .let_ ⟨.mul i64, (.var a, (.imm 4, ()))⟩ fun b =>
  .let_ ⟨.add i64, (.var pScr, (.var b.1, ()))⟩ (kf ·.1)

private noncomputable def fs_addr1_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr idx : V i64) (kf : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  fs_shl1_expr idx fun a => .let_ ⟨.add i64, (.var a, (.imm 1, ()))⟩ fun a1 =>
  .let_ ⟨.mul i64, (.var a1.1, (.imm 4, ()))⟩ fun b =>
  .let_ ⟨.add i64, (.var pScr, (.var b.1, ()))⟩ (kf ·.1)

private noncomputable def fs_cpToTmp_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr ncand o src : V i64) (kf : Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.add i64, (.var ncand, (.var o, ()))⟩ fun d0 =>
  fs_addr0_expr pScr d0.1 fun da0 => fs_addr0_expr pScr src fun sa0 =>
  .load i32 (.var sa0) fun v0 => .store (t := i32) (.var v0) (.var da0)
    (.let_ ⟨.add i64, (.var ncand, (.var o, ()))⟩ fun d1 =>
     fs_addr1_expr pScr d1.1 fun da1 => fs_addr1_expr pScr src fun sa1 =>
     .load i32 (.var sa1) fun v1 => .store (t := i32) (.var v1) (.var da1) kf)

private noncomputable def fs_cpFromTmp_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr ncand cp : V i64) (kf : Expr V L [i64]) : Expr V L [i64] :=
  fs_addr0_expr pScr cp fun da0 => .let_ ⟨.add i64, (.var ncand, (.var cp, ()))⟩ fun s0 =>
  fs_addr0_expr pScr s0.1 fun sa0 => .load i32 (.var sa0) fun v0 =>
  .store (t := i32) (.var v0) (.var da0)
    (fs_addr1_expr pScr cp fun da1 => .let_ ⟨.add i64, (.var ncand, (.var cp, ()))⟩ fun s1 =>
     fs_addr1_expr pScr s1.1 fun sa1 => .load i32 (.var sa1) fun v1 =>
     .store (t := i32) (.var v1) (.var da1) kf)

private theorem fs_cpToTmp_wp (Γ : Env) {P : BitVec 32 → BitVec 32 → Prop}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pScr ncand o src : Val i64} {st scrLen : Nat} {scr : List (BitVec 32)}
    {kf : Expr Val Cont [i64]}
    (hscr_lt : scrLen < 2 ^ 28) (hlen : scr.length = scrLen) (hcap : 4 * ncand.toNat ≤ scrLen)
    (hsrc : src.toNat < ncand.toNat) (ho : o.toNat < ncand.toNat)
    (hp : CongPairsOk P scr ncand.toNat) (ht : FsTmpPairsOk P scr ncand.toNat st o.toNat)
    (hm : (array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ scr' m', scr'.length = scrLen → CongPairsOk P scr' ncand.toNat →
      FsTmpPairsOk P scr' ncand.toNat st (o.toNat + 1) →
      (array (t := i32) pScr scr' ⋆ R) m' → wp Γ Q X kf m') :
    wp Γ Q X (fs_cpToTmp_expr pScr ncand o src kf) m := by
  obtain ⟨hsrc0, hsrc1, _, _, hsrc_2n, hs0, hs1, _, _⟩ := fs_pair_idx_kit hscr_lt hcap hsrc
  obtain ⟨_, _, hno0, hno1, _, _, _, hd0, hd1⟩ := fs_pair_idx_kit hscr_lt hcap ho
  unfold fs_cpToTmp_expr fs_addr0_expr fs_addr1_expr fs_shl1_expr; c0_hfast_nogrp_nobound
  refine wp_ld32 hm hs0 (hlen.symm ▸ hsrc0) ?_
  refine wp_st32 hm hd0 (hlen.symm ▸ hno0) fun m1 hm1 => ?_; dsimp only [Arg.val] at hm1
  c0_hfast_nogrp_nobound
  refine wp_ld32 hm1 hs1 (by rw [List.length_set, hlen]; exact hsrc1) ?_
  refine wp_st32 hm1 hd1 (by rw [List.length_set, hlen]; exact hno1) fun m2 hm2 => ?_
  obtain ⟨hl', hp', ht'⟩ := fs_pairs_cpToTmp src.toNat hsrc (hlen.symm ▸ hno1) hp ht
    (hlen.symm ▸ hsrc0) (hlen.symm ▸ hsrc1)
  dsimp only [Arg.val] at hm2
  rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hsrc_2n (Nat.le_add_right _ _)))] at hm2
  exact hk _ m2 (hl'.trans hlen) hp' ht' hm2

private theorem fs_cpFromTmp_wp (Γ : Env) {P : BitVec 32 → BitVec 32 → Prop}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pScr ncand cp : Val i64} {st en scrLen : Nat} {scr : List (BitVec 32)}
    {kf : Expr Val Cont [i64]}
    (hscr_lt : scrLen < 2 ^ 28) (hlen : scr.length = scrLen) (hcap : 4 * ncand.toNat ≤ scrLen)
    (hen : en ≤ ncand.toNat) (hcp1 : st ≤ cp.toNat) (hcp2 : cp.toNat < en)
    (hp : CongPairsOk P scr ncand.toNat) (ht : FsTmpPairsOk P scr ncand.toNat st en)
    (hm : (array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ scr' m', scr'.length = scrLen → CongPairsOk P scr' ncand.toNat →
      FsTmpPairsOk P scr' ncand.toNat st en →
      (array (t := i32) pScr scr' ⋆ R) m' → wp Γ Q X kf m') :
    wp Γ Q X (fs_cpFromTmp_expr pScr ncand cp kf) m := by
  obtain ⟨hcp0, hcpl1, hncp0, hncp1, hcp_2n, hd0, hd1, hs0, hs1⟩ :=
    fs_pair_idx_kit hscr_lt hcap (Nat.lt_of_lt_of_le hcp2 hen)
  unfold fs_cpFromTmp_expr fs_addr0_expr fs_addr1_expr fs_shl1_expr; c0_hfast_nogrp_nobound
  refine wp_ld32 hm hs0 (hlen.symm ▸ hncp0) ?_
  refine wp_st32 hm hd0 (hlen.symm ▸ hcp0) fun m1 hm1 => ?_; dsimp only [Arg.val] at hm1
  c0_hfast_nogrp_nobound
  refine wp_ld32 hm1 hs1 (by rw [List.length_set, hlen]; exact hncp1) ?_
  refine wp_st32 hm1 hd1 (by rw [List.length_set, hlen]; exact hcpl1) fun m2 hm2 => ?_
  obtain ⟨hl', hp', ht'⟩ := fs_pairs_cpFromTmp cp.toNat hen hcp1 hcp2 (hlen.symm ▸ hcpl1) hp ht
    (hlen.symm ▸ hncp0) (hlen.symm ▸ hncp1)
  dsimp only [Arg.val] at hm2
  rw [List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _)
    (Nat.lt_of_lt_of_le hcp_2n (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))))] at hm2
  exact hk _ m2 (hl'.trans hlen) hp' ht' hm2

private noncomputable def fs_merge_run_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr ncand st md en : V i64) (Jst : L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun Jlro => .cons (fun lro =>
    .group (sig := [[]]) (fun _Jex1 => .cons (fun _ =>
      .group (sig := [[i64, i64]]) (fun Jl => .cons (fun lo =>
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var lo.1, (.var md, ()))⟩ fun cl2 => .jnz (.var cl2.1)
          (fs_cpToTmp_expr pScr ncand lo.2.1 lo.1
            (.let_ ⟨.add i64, (.var lo.1, (.imm 1, ()))⟩ fun l1 =>
             .let_ ⟨.add i64, (.var lo.2.1, (.imm 1, ()))⟩ fun o1 =>
             .jump Jl.1 (.var l1.1, (.var o1.1, ()))))
          (.group (sig := [[i64, i64]]) (fun Jr => .cons (fun ro =>
            .let_ ⟨.cmp .ult i64 .bool rfl, (.var ro.1, (.var en, ()))⟩ fun cr2 => .jnz (.var cr2.1)
              (fs_cpToTmp_expr pScr ncand ro.2.1 ro.1
                (.let_ ⟨.add i64, (.var ro.1, (.imm 1, ()))⟩ fun r1 =>
                 .let_ ⟨.add i64, (.var ro.2.1, (.imm 1, ()))⟩ fun o1 =>
                 .jump Jr.1 (.var r1.1, (.var o1.1, ()))))
              (.group (sig := [[i64]]) (fun Jcp => .cons (fun cp =>
                .let_ ⟨.cmp .ult i64 .bool rfl, (.var cp.1, (.var en, ()))⟩ fun ccp =>
                .jnz (.var ccp.1)
                  (fs_cpFromTmp_expr pScr ncand cp.1
                    (.let_ ⟨.add i64, (.var cp.1, (.imm 1, ()))⟩ fun cp1 =>
                     .jump Jcp.1 (.var cp1.1, ())))
                  (.jump Jst (.var en, ()))) .nil) fun Jcp => .jump Jcp.1 (.var st, ()))) .nil)
            fun Jr => .jump Jr.1 (.var lro.2.1, (.var lo.2.1, ())))) .nil)
        fun Jl => .jump Jl.1 (.var lro.1, (.var lro.2.2.1, ()))) .nil) fun Jex1 =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var lro.1, (.var md, ()))⟩ fun cl1 => .jnz (.var cl1.1)
      (.let_ ⟨.cmp .ult i64 .bool rfl, (.var lro.2.1, (.var en, ()))⟩ fun cr1 => .jnz (.var cr1.1)
         (.group (sig := [[i64, i64]]) (fun _Jif => .cons (fun lr =>
           .let_ ⟨.add i64, (.var lro.2.2.1, (.imm 1, ()))⟩ fun o1 =>
           .jump Jlro.1 (.var lr.1, (.var lr.2.1, (.var o1.1, ())))) .nil) fun Jif =>
          fs_addr0_expr pScr lro.1 fun al => .load i32 (.var al) fun kl =>
          fs_addr0_expr pScr lro.2.1 fun ar => .load i32 (.var ar) fun kr =>
          .let_ ⟨.cmp .ule i32 .bool rfl, (.var kl, (.var kr, ()))⟩ fun cle => .jnz (.var cle.1)
            (fs_cpToTmp_expr pScr ncand lro.2.2.1 lro.1
              (.let_ ⟨.add i64, (.var lro.1, (.imm 1, ()))⟩ fun l1 =>
               .jump Jif.1 (.var l1.1, (.var lro.2.1, ()))))
            (fs_cpToTmp_expr pScr ncand lro.2.2.1 lro.2.1
              (.let_ ⟨.add i64, (.var lro.2.1, (.imm 1, ()))⟩ fun r1 =>
               .jump Jif.1 (.var lro.1, (.var r1.1, ())))))
         (.jump Jex1.1 ())) (.jump Jex1.1 ())) .nil)
    fun Jlro => .jump Jlro.1 (.var st, (.var md, (.var st, ())))

private theorem fs_merge_o_lt_l {o md l r n : Nat}
    (ho : o + md = l + r) (hl : l < md) (hr : r ≤ n) : o < n :=
  Nat.lt_of_add_lt_add_right (by rw [ho, Nat.add_comm n md]; exact Nat.add_lt_add_of_lt_of_le hl hr)

private theorem fs_merge_run_wp (Γ : Env) {P : BitVec 32 → BitVec 32 → Prop}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mst : Mem 64}
    {pScr ncand st md en : Val i64} {scrLen : Nat} {scr_s : List (BitVec 32)}
    {Jst : Cont [i64]}
    (hscr_lt : scrLen < 2 ^ 28) (hlen_s : scr_s.length = scrLen) (hcap : 4 * ncand.toNat ≤ scrLen)
    (hst_md : st.toNat < md.toNat) (hmd_en : md.toNat ≤ en.toNat) (hen_le : en.toNat ≤ ncand.toNat)
    (hp_s : CongPairsOk P scr_s ncand.toNat)
    (hm_s : (array (t := i32) pScr scr_s ⋆ R) mst)
    (hJst : ∀ scr' m', scr'.length = scrLen → CongPairsOk P scr' ncand.toNat →
      (array (t := i32) pScr scr' ⋆ R) m' → Jst (en, ()) m') :
    wp Γ Q X (fs_merge_run_expr pScr ncand st md en Jst) mst := by
  have hmd_le_n : md.toNat ≤ ncand.toNat := Nat.le_trans hmd_en hen_le
  unfold fs_merge_run_expr
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (l, r, o, ()) mlro => ∃ scr, st.toNat ≤ l.toNat ∧ l.toNat ≤ md.toNat ∧
      md.toNat ≤ r.toNat ∧ r.toNat ≤ en.toNat ∧ o.toNat + md.toNat = l.toNat + r.toNat ∧
      scr.length = scrLen ∧ CongPairsOk P scr ncand.toNat ∧
      FsTmpPairsOk P scr ncand.toNat st.toNat o.toNat ∧ (array (t := i32) pScr scr ⋆ R) mlro)
    (fun (l, r, _, ()) _ => (md.toNat - l.toNat) + (en.toNat - r.toNat)) ?_ ?_
  · intro _ hJlro; c0_hfast_nogrp_nobound
    exact hJlro (st, md, st, ()) mst ⟨scr_s, Nat.le_refl _, Nat.le_of_lt hst_md, Nat.le_refl _,
      hmd_en, rfl, hlen_s, hp_s, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1), hm_s⟩
  · rintro _ ⟨l, r, o, ⟨⟩⟩ mlro ⟨scr1, hsl, hlm, hmr, hre, ho_eq, hlen1, hp1, ht1, hm1⟩ ihlro
    rw [Blocks.get_here]; refine wp_join0 (fun m' => m' = mlro) ?_ ?_
    · rintro _ m' hm'; subst m'; rw [Blocks.get_here]
      refine wp_loop_inv (ts := [i64, i64])
        (fun (l2, o2, ()) mlo => ∃ scr, st.toNat ≤ l2.toNat ∧ l2.toNat ≤ md.toNat ∧
          o2.toNat + md.toNat = l2.toNat + r.toNat ∧ scr.length = scrLen ∧
          CongPairsOk P scr ncand.toNat ∧ FsTmpPairsOk P scr ncand.toNat st.toNat o2.toNat ∧
          (array (t := i32) pScr scr ⋆ R) mlo) (fun (l2, _, ()) _ => md.toNat - l2.toNat) ?_ ?_
      · intro _ hJl; c0_hfast_nogrp_nobound
        exact hJl (l, o, ()) mlro ⟨scr1, hsl, hlm, ho_eq, hlen1, hp1, ht1, hm1⟩
      · rintro _ ⟨l2, o2, ⟨⟩⟩ mlo ⟨scr2, hsl2, hlm2, ho2, hlen2, hp2, ht2, hm2⟩ ihl2
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        · have hl2_lt : l2.toNat < md.toNat := by assumption
          have ho2_lt := fs_merge_o_lt_l ho2 hl2_lt (Nat.le_trans hre hen_le)
          have hl21 := fs_bv64_inc hl2_lt; have ho21 := fs_bv64_inc ho2_lt
          refine fs_cpToTmp_wp Γ hscr_lt hlen2 hcap (Nat.lt_of_lt_of_le hl2_lt hmd_le_n) ho2_lt
            hp2 ht2 hm2 fun scr' m_sw hl' hp' ht' hm_sw => ?_; c0_hfast_nogrp_nobound
          exact ihl2 (l2 + 1, o2 + 1, ()) m_sw
            (by dsimp only; rw [hl21]; exact fs_sub_succ_lt hl2_lt)
            ⟨scr', hl21.symm ▸ Nat.le_succ_of_le hsl2, hl21.symm ▸ hl2_lt,
              by rw [ho21, hl21, Nat.add_right_comm o2.toNat, Nat.add_right_comm l2.toNat, ho2],
              hl', hp', ho21.symm ▸ ht', hm_sw⟩
        · have hlm2_eq := fs_eq_of_le_not_lt hlm2 (by assumption)
          have ho2_r : o2.toNat = r.toNat :=
            Nat.add_right_cancel (by rw [ho2, hlm2_eq, Nat.add_comm])
          refine wp_loop_inv (ts := [i64, i64])
            (fun (r2, o3, ()) mro => ∃ scr, md.toNat ≤ r2.toNat ∧ r2.toNat ≤ en.toNat ∧
              o3.toNat = r2.toNat ∧ scr.length = scrLen ∧ CongPairsOk P scr ncand.toNat ∧
              FsTmpPairsOk P scr ncand.toNat st.toNat o3.toNat ∧
              (array (t := i32) pScr scr ⋆ R) mro) (fun (r2, _, ()) _ => en.toNat - r2.toNat) ?_ ?_
          · intro _ hJr; c0_hfast_nogrp_nobound
            exact hJr (r, o2, ()) mlo ⟨scr2, hmr, hre, ho2_r, hlen2, hp2, ht2, hm2⟩
          · rintro _ ⟨r2, o3, ⟨⟩⟩ mro ⟨scr3, hmr3, hre3, ho3, hlen3, hp3, ht3, hm3⟩ ihr2
            rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            · have hr2_lt : r2.toNat < en.toNat := by assumption
              have hr2_n := Nat.lt_of_lt_of_le hr2_lt hen_le; have ho3_n := ho3 ▸ hr2_n
              have hr21 := fs_bv64_inc hr2_lt; have ho31 := fs_bv64_inc ho3_n
              refine fs_cpToTmp_wp Γ hscr_lt hlen3 hcap hr2_n ho3_n hp3 ht3 hm3
                fun scr' m_sw hl' hp' ht' hm_sw => ?_; c0_hfast_nogrp_nobound
              exact ihr2 (r2 + 1, o3 + 1, ()) m_sw
                (by dsimp only; rw [hr21]; exact fs_sub_succ_lt hr2_lt)
                ⟨scr', hr21.symm ▸ Nat.le_succ_of_le hmr3, hr21.symm ▸ hr2_lt,
                  by rw [ho31, hr21, ho3], hl', hp', ho31.symm ▸ ht', hm_sw⟩
            · have hre3_eq := fs_eq_of_le_not_lt hre3 (by assumption)
              have ht_en : FsTmpPairsOk P scr3 ncand.toNat st.toNat en.toNat := by
                rwa [← hre3_eq, ← ho3]
              refine wp_loop_inv (ts := [i64])
                (fun (cp, ()) mcp => ∃ scr, st.toNat ≤ cp.toNat ∧ cp.toNat ≤ en.toNat ∧
                  scr.length = scrLen ∧ CongPairsOk P scr ncand.toNat ∧
                  FsTmpPairsOk P scr ncand.toNat st.toNat en.toNat ∧
                  (array (t := i32) pScr scr ⋆ R) mcp)
                (fun (cp, ()) _ => en.toNat - cp.toNat) ?_ ?_
              · intro _ hJcp; c0_hfast_nogrp_nobound
                exact hJcp (st, ()) mro ⟨scr3, Nat.le_refl _,
                  Nat.le_trans (Nat.le_of_lt hst_md) hmd_en, hlen3, hp3, ht_en, hm3⟩
              · rintro _ ⟨cp, ⟨⟩⟩ mcp ⟨scr4, hsc4, _, hlen4, hp4, ht4, hm4⟩ ihcp
                rw [Blocks.get_here]; c0_hfast_nogrp_nobound
                · have hcp_lt : cp.toNat < en.toNat := by assumption
                  have hcp1 := fs_bv64_inc hcp_lt
                  refine fs_cpFromTmp_wp Γ hscr_lt hlen4 hcap hen_le hsc4 hcp_lt hp4 ht4 hm4
                    fun scr' m_sw hl' hp' ht' hm_sw => ?_; c0_hfast_nogrp_nobound
                  exact ihcp (cp + 1, ()) m_sw
                    (by dsimp only; rw [hcp1]; exact fs_sub_succ_lt hcp_lt)
                    ⟨scr', hcp1.symm ▸ Nat.le_succ_of_le hsc4, hcp1.symm ▸ hcp_lt,
                      hl', hp', ht', hm_sw⟩
                · exact hJst scr4 mcp hlen4 hp4 hm4
    · intro Jex1 hJex1; c0_hfast_nogrp_nobound
      · have hl_lt : l.toNat < md.toNat := by assumption
        have hr_lt : r.toNat < en.toNat := by assumption
        have hl_n := Nat.lt_of_lt_of_le hl_lt hmd_le_n; have hr_n := Nat.lt_of_lt_of_le hr_lt hen_le
        have ho_n := fs_merge_o_lt_l ho_eq hl_lt (Nat.le_of_lt hr_n)
        have hl1 := fs_bv64_inc hl_lt; have hr1 := fs_bv64_inc hr_lt; have ho1 := fs_bv64_inc ho_n
        refine wp_join_group (ts := [i64, i64])
          (fun (l', r', ()) mif => ∃ scr, st.toNat ≤ l'.toNat ∧
            l'.toNat ≤ md.toNat ∧ md.toNat ≤ r'.toNat ∧ r'.toNat ≤ en.toNat ∧
            (o.toNat + 1) + md.toNat = l'.toNat + r'.toNat ∧
            (md.toNat - l'.toNat) + (en.toNat - r'.toNat) <
              (md.toNat - l.toNat) + (en.toNat - r.toNat) ∧
            scr.length = scrLen ∧ CongPairsOk P scr ncand.toNat ∧
            FsTmpPairsOk P scr ncand.toNat st.toNat (o.toNat + 1) ∧
            (array (t := i32) pScr scr ⋆ R) mif) ?_ ?_
        · rintro _ ⟨l', r', ⟨⟩⟩ mif
            ⟨scr', hsl', hlm', hmr', hre', hsum', hdec', hlen', hp', ht', hm'⟩
          rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          exact ihlro (l', r', o + 1, ()) mif hdec'
            ⟨scr', hsl', hlm', hmr', hre', ho1.symm ▸ hsum', hlen', hp', ho1.symm ▸ ht', hm'⟩
        · intro Jif hJif
          obtain ⟨hl0_s, _, _, _, _, hsl0, _, _, _⟩ := fs_pair_idx_kit hscr_lt hcap hl_n
          obtain ⟨hr0_s, _, _, _, _, hsr0, _, _, _⟩ := fs_pair_idx_kit hscr_lt hcap hr_n
          unfold fs_addr0_expr fs_shl1_expr; c0_hfast_nogrp_nobound
          refine wp_ld32 hm1 hsl0 (hlen1.symm ▸ hl0_s) ?_; c0_hfast_nogrp_nobound
          refine wp_ld32 hm1 hsr0 (hlen1.symm ▸ hr0_s) ?_; c0_hfast_nogrp_nobound
          · refine fs_cpToTmp_wp Γ hscr_lt hlen1 hcap hl_n ho_n hp1 ht1 hm1
              fun scr' m_sw hl' hp' ht' hm_sw => ?_; c0_hfast_nogrp_nobound
            exact hJif (l + 1, r, ()) m_sw ⟨scr', hl1.symm ▸ Nat.le_succ_of_le hsl,
              hl1.symm ▸ hl_lt, hmr, hre,
              by rw [hl1, Nat.add_right_comm o.toNat, Nat.add_right_comm l.toNat, ho_eq],
              by rw [hl1]; exact Nat.add_lt_add_right (fs_sub_succ_lt hl_lt) _,
              hl', hp', ht', hm_sw⟩
          · refine fs_cpToTmp_wp Γ hscr_lt hlen1 hcap hr_n ho_n hp1 ht1 hm1
              fun scr' m_sw hl' hp' ht' hm_sw => ?_; c0_hfast_nogrp_nobound
            exact hJif (l, r + 1, ()) m_sw ⟨scr', hsl, hlm, hr1.symm ▸ Nat.le_succ_of_le hmr,
              hr1.symm ▸ hr_lt, by rw [hr1, Nat.add_right_comm o.toNat, ← Nat.add_assoc, ho_eq],
              by rw [hr1]; exact Nat.add_lt_add_left (fs_sub_succ_lt hr_lt) _,
              hl', hp', ht', hm_sw⟩
      · exact hJex1 mlro rfl
      · exact hJex1 mlro rfl

private noncomputable def fs_mergesort_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr ncand : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Jw => .cons (fun w =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var w.1, (.var ncand, ()))⟩ fun cw => .jnz (.var cw.1)
      (.group (sig := [[i64]]) (fun Jst => .cons (fun st =>
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var st.1, (.var ncand, ()))⟩ fun cst => .jnz (.var cst.1)
          (.let_ ⟨.add i64, (.var st.1, (.var w.1, ()))⟩ fun md0 =>
           .group (sig := [[i64]]) (fun _Jmd => .cons (fun md =>
             .let_ ⟨.add i64, (.var md.1, (.var w.1, ()))⟩ fun en0 =>
             .group (sig := [[i64]]) (fun _Jen => .cons (fun en =>
               fs_merge_run_expr pScr ncand st.1 md.1 en.1 Jst.1) .nil) fun Jen =>
               .let_ ⟨.cmp .ugt i64 .bool rfl, (.var en0.1, (.var ncand, ()))⟩ fun cen =>
               .jnz (.var cen.1) (.jump Jen.1 (.var ncand, ()))
                 (.jump Jen.1 (.var en0.1, ()))) .nil) fun Jmd =>
             .let_ ⟨.cmp .ugt i64 .bool rfl, (.var md0.1, (.var ncand, ()))⟩ fun cmd =>
             .jnz (.var cmd.1) (.jump Jmd.1 (.var ncand, ())) (.jump Jmd.1 (.var md0.1, ())))
          (fs_shl1_expr w.1 fun w2 => .jump Jw.1 (.var w2, ()))) .nil)
        fun Jst => .jump Jst.1 (.imm 0, ())) k) .nil) (fun Jw => .jump Jw.1 (.imm 1, ()))

private theorem fs_mergesort_wp (Γ : Env) {P : BitVec 32 → BitVec 32 → Prop}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {pScr ncand : Val i64} {scr0 : List (BitVec 32)} {k : Expr Val Cont [i64]}
    (hscr_lt : scr0.length < 2 ^ 28) (hcap : 4 * ncand.toNat ≤ scr0.length)
    (hp0 : CongPairsOk P scr0 ncand.toNat)
    (hm0 : (array (t := i32) pScr scr0 ⋆ R) m0)
    (hk : ∀ scr' m', scr'.length = scr0.length → CongPairsOk P scr' ncand.toNat →
      (array (t := i32) pScr scr' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_mergesort_expr pScr ncand k) m0 := by
  have hn_lt : ncand.toNat < 2 ^ 28 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hcap) hscr_lt
  unfold fs_mergesort_expr fs_shl1_expr
  refine wp_loop_inv (ts := [i64])
    (fun (w, ()) mw => ∃ scr, 1 ≤ w.toNat ∧ w.toNat < 2 ^ 28 ∧
      scr.length = scr0.length ∧ CongPairsOk P scr ncand.toNat ∧
      (array (t := i32) pScr scr ⋆ R) mw)
    (fun (w, ()) _ => ncand.toNat - w.toNat) ?_ ?_
  · intro _ hJw; c0_hfast_nogrp_nobound
    exact hJw (1#64, ()) m0 ⟨scr0, by decide, by decide, rfl, hp0, hm0⟩
  · rintro _ ⟨w, ⟨⟩⟩ mw ⟨scr_w, hw1, hw_bd, hlen_w, hp_w, hm_w⟩ ihw
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    · have hw_lt : w.toNat < ncand.toNat := by assumption
      have hw2 : (w <<< BitVec.signExtend 64 1#32).toNat = 2 * w.toNat :=
        fs_shl1_sext_toNat w (Nat.lt_trans hw_bd (by decide))
      refine wp_loop_inv (ts := [i64])
        (fun (st, ()) mst => ∃ scr, st.toNat ≤ ncand.toNat ∧
          scr.length = scr0.length ∧ CongPairsOk P scr ncand.toNat ∧
          (array (t := i32) pScr scr ⋆ R) mst)
        (fun (st, ()) _ => ncand.toNat - st.toNat) ?_ ?_
      · intro _ hJst; c0_hfast_nogrp_nobound
        exact hJst (0#64, ()) mw ⟨scr_w, Nat.zero_le _, hlen_w, hp_w, hm_w⟩
      · rintro _ ⟨st, ⟨⟩⟩ mst ⟨scr_s, _, hlen_s, hp_s, hm_s⟩ ihst
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        · have hst_lt : st.toNat < ncand.toNat := by assumption
          have hmd0 : (st + w).toNat = st.toNat + w.toNat :=
            bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add (Nat.lt_trans hst_lt hn_lt) hw_bd)
              (by decide))
          refine wp_join_group (ts := [i64])
            (fun (md, ()) m' => m' = mst ∧ st.toNat < md.toNat ∧ md.toNat ≤ ncand.toNat) ?_ ?_
          · rintro _ ⟨md, ⟨⟩⟩ m' ⟨hm', hst_md, hmd_le⟩
            subst m'; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            have hen0 : (md + w).toNat = md.toNat + w.toNat :=
              bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt hmd_le hn_lt) hw_bd)
                (by decide))
            refine wp_join_group (ts := [i64])
              (fun (en, ()) m'' => m'' = mst ∧ md.toNat ≤ en.toNat ∧ en.toNat ≤ ncand.toNat) ?_ ?_
            · rintro _ ⟨en, ⟨⟩⟩ m'' ⟨hm'', hmd_en, hen_le⟩
              subst m''; rw [Blocks.get_here]
              exact fs_merge_run_wp Γ hscr_lt hlen_s hcap hst_md hmd_en hen_le hp_s hm_s
                fun scr' m' hl' hp' hm' => ihst (en, ()) m'
                  (fs_sub_lt_of_lt hst_lt (Nat.lt_of_lt_of_le hst_md hmd_en))
                  ⟨scr', hen_le, hl', hp', hm'⟩
            · intro _ hJen; c0_hfast_nogrp_nobound
              · exact hJen (ncand, ()) mst ⟨rfl, hmd_le, Nat.le_refl _⟩
              · exact hJen (md + w, ()) mst
                  ⟨rfl, hen0.symm ▸ Nat.le_add_right _ _, Nat.not_lt.mp (by assumption)⟩
          · intro _ hJmd; c0_hfast_nogrp_nobound
            · exact hJmd (ncand, ()) mst ⟨rfl, hst_lt, Nat.le_refl _⟩
            · exact hJmd (st + w, ()) mst
                ⟨rfl, hmd0.symm ▸ Nat.lt_add_of_pos_right hw1, Nat.not_lt.mp (by assumption)⟩
        · have hw2_lt : 2 * w.toNat < 2 ^ 28 :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt hw_lt))
              (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) hcap)) hscr_lt
          have hw_lt2w : w.toNat < 2 * w.toNat := by
            rw [Nat.two_mul]; exact Nat.lt_add_of_pos_left hw1
          exact ihw (w <<< BitVec.signExtend 64 1#32, ()) mst
            (by dsimp only; rw [hw2]; exact fs_sub_lt_of_lt hw_lt hw_lt2w)
            ⟨scr_s, hw2.symm ▸ Nat.le_trans hw1 (Nat.le_of_lt hw_lt2w), hw2.symm ▸ hw2_lt,
              hlen_s, hp_s, hm_s⟩
    · exact hk scr_w mw hlen_w hp_w hm_w

/-! ## 2. Pass-1 Exit, Structural Slices & Entry Theorem (`kissat_congruence_forward_subsume_wp`) -/

private theorem fs_cfg_fields {h0 h1 : FullHdr} (h : h1.CfgEq h0) :
    h0.repr = h1.repr ∧ h0.min_clr = h1.min_clr ∧ h0.arena = h1.arena ∧ h0.values = h1.values ∧
    h0.lit_mark = h1.lit_mark ∧ h0.tmp_lits = h1.tmp_lits ∧ h0.scratch_buf = h1.scratch_buf ∧
    h0.work_stk2 = h1.work_stk2 ∧ h0.watch_vec = h1.watch_vec ∧ h0.watch_stk = h1.watch_stk :=
  ⟨congrArg FullHdrCfg.repr h, congrArg FullHdrCfg.min_clr h, congrArg FullHdrCfg.arena h,
   congrArg FullHdrCfg.values h, congrArg FullHdrCfg.lit_mark h, congrArg FullHdrCfg.tmp_lits h,
   congrArg FullHdrCfg.scratch_buf h, congrArg FullHdrCfg.work_stk2 h,
   congrArg FullHdrCfg.watch_vec h, congrArg FullHdrCfg.watch_stk h⟩

private theorem fs_pass1_body_expr_cfg {hp tl maxCand lastIrred p ncand ticks : Val i64}
    {Jp : Cont [i64, i64, i64]} {JpEx : Cont []} {h0 h1 : FullHdr}
    (hcfg : h1.CfgEq h0) (hcv : h1.cur_vars = h0.cur_vars) :
    fs_pass1_body_expr hp h0.cur_vars tl h0.repr h0.min_clr h0.arena h0.values h0.lit_mark
      h0.tmp_lits h0.scratch_buf maxCand lastIrred p ncand ticks Jp JpEx =
    fs_pass1_body_expr hp h1.cur_vars tl h1.repr h1.min_clr h1.arena h1.values h1.lit_mark
      h1.tmp_lits h1.scratch_buf maxCand lastIrred p ncand ticks Jp JpEx := by
  rcases fs_cfg_fields hcfg with ⟨r1, r2, r3, r4, r5, r6, r7, _, _, _⟩
  rw [r1, r2, r3, r4, r5, r6, r7, hcv]

private theorem fs_pass2_expr_cfg {hp tl ncand ticks io : Val i64} {h0 h1 : FullHdr}
    (hcfg : h1.CfgEq h0) (hcv : h1.cur_vars = h0.cur_vars) :
    fs_pass2_expr (L := Cont) hp (h0.cur_vars <<< BitVec.signExtend 64 1#32) tl h0.repr h0.arena
      h0.values h0.lit_mark h0.tmp_lits h0.scratch_buf h0.work_stk2 h0.watch_vec ncand ticks
      h0.watch_stk h0.cur_vars io =
    fs_pass2_expr (L := Cont) hp (h1.cur_vars <<< (1 : Nat)) tl h1.repr h1.arena h1.values
      h1.lit_mark h1.tmp_lits h1.scratch_buf h1.work_stk2 h1.watch_vec ncand ticks h1.watch_stk
      h1.cur_vars io := by
  rcases fs_cfg_fields hcfg with ⟨r1, _, r3, r4, r5, r6, r7, r8, r9, r10⟩
  change fs_pass2_expr (L := Cont) hp (h0.cur_vars <<< (1 : Nat)) tl .. = _
  rw [r1, r3, r4, r5, r6, r7, r8, r9, r10, hcv]

private noncomputable def fs_pass1_exit_expr {V : Ty → Type} {L : List Ty → Type}
    (hp tl cv nlits pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec pWstk ncand ticks : V i64) :
    Expr V L [i64] :=
  .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pi => .load i64 (.var pi.1) fun inc =>
  .let_ ⟨.cmp .ne i64, (.var inc, (.imm 0, ()))⟩ fun cinc => .jnz (.var cinc.1) (.ret (.imm 20, ()))
    (.group (sig := [[]]) (fun _Jfin => .cons (fun _ => fs_finish_dense_prop_expr hp) .nil)
      fun Jfin =>
     .let_ ⟨.cmp .ule i64, (.var ncand, (.imm 1, ()))⟩ fun cnc =>
     .jnz (.var cnc.1) (.jump Jfin.1 ())
       (.let_ ⟨.cmp .uge i64, (.var ticks, (.var tl, ()))⟩ fun ctk =>
        .jnz (.var ctk.1) (.jump Jfin.1 ())
          (.group (sig := [[]]) (fun _Jsort => .cons (fun _ =>
             .group (sig := [[i64]]) (fun Jio => .cons (fun io =>
               .let_ ⟨.cmp .ult i64, (.var io.1, (.var nlits, ()))⟩ fun cio => .jnz (.var cio.1)
                 (.let_ ⟨.mul i64, (.var io.1, (.imm 4, ()))⟩ fun po1 =>
                  .let_ ⟨.add i64, (.var pW2, (.var po1.1, ()))⟩ fun po2 =>
                  .store (t := i32) (.imm 0) (.var po2.1)
                    (.let_ ⟨.add i64, (.var io.1, (.imm 1, ()))⟩ fun io1 =>
                     .jump Jio.1 (.var io1.1, ())))
                 (fs_pass2_expr hp nlits tl pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec ncand
                   ticks pWstk cv io.1)) .nil) fun Jio => .jump Jio.1 (.imm 0, ())) .nil)
           fun Jsort =>
           .let_ ⟨.sext 32 64, (.imm 2, ())⟩ fun ps2 =>
           .let_ ⟨.shl i64, (.var ncand, (.var ps2.1, ()))⟩ fun n4 =>
           .let_ ⟨.add i64, (.var hp, (.imm 928, ()))⟩ fun psc2 => .load i64 (.var psc2.1)
             fun scap2 =>
           .let_ ⟨.cmp .ule i64, (.var n4.1, (.var scap2, ()))⟩ fun c4 =>
           .jnz (.var c4.1) (fs_mergesort_expr pScr ncand (.jump Jsort.1 ()))
             (.call "kissat_congruence_sort_pairs" (as := [i64, i64]) (bs := [])
               (Arg.var pScr, (Arg.var ncand, ())) fun _ => .jump Jsort.1 ()))))

private noncomputable def fs_after_entry_expr {V : Ty → Type} {L : List Ty → Type}
    (hp tl cv nlits pRepr pFlags pMinClr pArena pVals pLitMark pTmp pScr pW2 pWvec pWstk :
      V i64) : Expr V L [i64] :=
  fs_mch_init_expr pMinClr pFlags pRepr cv fun im => .jnz (.var im.2.1)
    (fs_last_irred_expr hp pArena fun lip =>
     .let_ ⟨.cmp .eq i64, (.var lip.1, (.imm 18446744073709551615, ()))⟩ fun cli =>
     .jnz (.var cli.1) (.ret (.imm 1, ()))
       (.let_ ⟨.add i64, (.var hp, (.imm 928, ()))⟩ fun psc => .load i64 (.var psc.1) fun scap =>
        .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps1 =>
        .let_ ⟨.lshr i64, (.var scap, (.var ps1.1, ()))⟩ fun maxCand =>
        fs_prepass_expr hp pArena pVals nlits
          (.group (sig := [[i64, i64, i64]]) (fun Jp => .cons (fun pnt =>
             .group (sig := [[]]) (fun _JpEx => .cons (fun _ =>
                fs_pass1_exit_expr hp tl cv nlits pRepr pArena pVals pLitMark pTmp pScr pW2 pWvec
                  pWstk pnt.2.1 pnt.2.2.1) .nil) fun JpEx =>
             fs_pass1_body_expr hp cv tl pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand.1
               lip.1 pnt.1 pnt.2.1 pnt.2.2.1 Jp.1 JpEx.1) .nil)
           fun Jp => .jump Jp.1 (.imm 0, (.imm 0, (.imm 0, ())))))) (.ret (.imm 1, ()))

private c0_subexpr_slice! fsEntrySlice from kissat_congruence_forward_subsume_body at []
  cut [k_mch at [to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
    to_jnz, jnzF, to_group]]

private c0_subexpr fsAfterEntrySub from kissat_congruence_forward_subsume_body at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
    to_group]

private theorem fs_body_decomp (hp tick_lim : Val i64) :
    kissat_congruence_forward_subsume_body Val Cont (hp, tick_lim, ()) =
    fsEntrySlice hp tick_lim (fun a b c d e f g h i j k l m n =>
      fsAfterEntrySub hp a b c d e f g h i j k l m n) := rfl

private theorem fs_after_eq (hp tl cv nlits pRepr pFlags pMinClr pArena pVals pLitMark pTmp pScr
    pW2 pWvec pWstk : Val i64) :
    fsAfterEntrySub hp tl cv nlits pRepr pFlags pMinClr pArena pVals pLitMark pTmp pScr pW2 pWvec
      pWstk =
    fs_after_entry_expr hp tl cv nlits pRepr pFlags pMinClr pArena pVals pLitMark pTmp pScr pW2
      pWvec pWstk := rfl

private theorem fs_entry_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {hp tick_lim : Val i64}
    {K : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hst0 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs0)
    (hlm0 : CongLitMarksClear h0.max_vars.toNat vs0.lit_mark)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs0 ⋆ R) m0)
    (hQ : FsExitPost F0 F_cur h0 vs0 hp R Q)
    (hK : ∀ tl : Val i64, tl.toNat ≤ 0x7FFFFFFFFFFFFFFF →
      wp Γ Q X (K tl h0.cur_vars (h0.cur_vars <<< BitVec.signExtend 64 1#32) h0.repr h0.flags
        h0.min_clr h0.arena h0.values h0.lit_mark h0.tmp_lits h0.scratch_buf h0.work_stk2
        h0.watch_vec h0.watch_stk) m0) :
    wp Γ Q X (fsEntrySlice hp tick_lim K) m0 := by
  unfold fsEntrySlice; c0_hfast_nogrp_nobound
  refine wp_join0 (fun m' => m' = m0 ∧ (h0.inconsistent ≠ 0#64 ∨ h0.ant_sz ≠ 0#64)) ?_ ?_
  · rintro _ m' ⟨hm', _⟩; subst m'; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i64])
      (fun (r, ()) m'' => m'' = m0 ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat)) ?_ ?_
    · rintro _ ⟨r, ⟨⟩⟩ m'' ⟨hm'', hr_dom, huns⟩; subst m''; rw [Blocks.get_here]
      c0_hfast_nogrp_nobound
      exact hQ r h0 vs0 m0 hst0 (fun _ _ => rfl) hlm0 hr_dom huns hm0
    · intro _ hJr; c0_hfast_nogrp_nobound
      refine wp_ld_hdr64 (off := 1024) (by decide) (FullHdr.slice_inconsistent h0) (by fperm hm0) ?_
      c0_hfast_nogrp_nobound
      · exact hJr (20#64, ()) m0
          ⟨rfl, Or.inr rfl, fun _ => cg_unsat_of_inconsistent hst0.core.witness (by assumption)⟩
      · exact hJr (1#64, ()) m0 ⟨rfl, Or.inl rfl, fun h => by cases h⟩
  · intro _ hJearly; c0_hfast_nogrp_nobound
    refine wp_ld_hdr64 (off := 1024) (by decide) (FullHdr.slice_inconsistent h0) (by fperm hm0) ?_
    c0_hfast_nogrp_nobound
    · exact hJearly m0 ⟨rfl, Or.inl (by assumption)⟩
    · refine wp_ld_hdr64 (off := 1136) (by decide) (FullHdr.slice_ant_sz h0) (by fperm hm0) ?_
      c0_hfast_nogrp_nobound
      · exact hJearly m0 ⟨rfl, Or.inr (by assumption)⟩
      · refine wp_join_group (ts := [i64])
          (fun (tl, ()) m' => m' = m0 ∧ tl.toNat ≤ 0x7FFFFFFFFFFFFFFF) ?_ ?_
        · rintro _ ⟨tl, ⟨⟩⟩ m' ⟨hm', htl_le⟩; subst m'; rw [Blocks.get_here]
          c0_hfast_nogrp_nobound
          · exact hQ 1#64 h0 vs0 m0 hst0 (fun _ _ => rfl) hlm0 (Or.inl rfl)
              (fun h => by cases h) hm0
          · let hld := fun {off val k} h1 h2 hk =>
              wp_ld_hdr64 (Γ := Γ) (Q := Q) (X := X) (m := m0) (h := h0) (p := hp)
                (R := ArrSet h0 congFwdSubsumeArrs vs0 ⋆ R) (off := off) (val := val) (k := k)
                h1 h2 (by fperm hm0) hk
            refine hld (off := 928) (by decide) (FullHdr.slice_scratch_cap h0) ?_
            c0_hfast_nogrp_nobound
            · exact hQ 1#64 h0 vs0 m0 hst0 (fun _ _ => rfl) hlm0 (Or.inl rfl)
                (fun h => by cases h) hm0
            · refine hld (by decide) (FullHdr.slice_cur_vars h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_repr h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_flags h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_min_clr h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_arena h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_values h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_lit_mark h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_tmp_lits h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_scratch_buf h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_work_stk2 h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_watch_vec h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_watch_stk h0) ?_; c0_hfast_nogrp_nobound
              exact hK tl htl_le
        · intro _ hJtl; c0_hfast_nogrp_nobound
          · exact hJtl (0x7FFFFFFFFFFFFFFF#64, ()) m0 ⟨rfl, by decide⟩
          · exact hJtl (tick_lim, ()) m0 ⟨rfl, Nat.not_lt.mp (by assumption)⟩

private theorem fs_pass1_exit_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hSortPairs : Γ.Has "kissat_congruence_sort_pairs" congSortPairsSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hp_s : FullHdr} {vs0 vsp : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mp : Mem 64}
    {hp tl ncand ticks : Val i64}
    (hcfg_p : hp_s.CfgEq h0) (hnc_le : ncand.toNat ≤ h0.scratch_cap.toNat / 2)
    (htk_le : ticks.toNat ≤ tl.toNat) (htl_le : tl.toNat ≤ 0x7FFFFFFFFFFFFFFF)
    (hnlits_n : (h0.cur_vars <<< (1 : BitVec 64)).toNat = 2 * h0.cur_vars.toNat)
    (hst_p : CongCoreState F0 F_cur congFwdSubsumeArrs h0 hp_s vs0 vsp)
    (htail_p : FwdArenaTail h0 vs0 vsp)
    (hlm_p : CongLitMarksClear hp_s.max_vars.toNat vsp.lit_mark)
    (hpairs_p : CongPairsOk (FsRefsPred h0 vs0) vsp.scratch_buf ncand.toNat)
    (hm_p : (Eq (hp_s.At hp) ⋆ ArrSet hp_s congFwdSubsumeArrs vsp ⋆ R) mp)
    (hExit : FsExitPost F0 F_cur h0 vs0 hp R Q) :
    wp Γ Q X (fs_pass1_exit_expr hp tl h0.cur_vars (h0.cur_vars <<< BitVec.signExtend 64 1#32)
      h0.repr h0.arena h0.values h0.lit_mark h0.tmp_lits h0.scratch_buf h0.work_stk2 h0.watch_vec
      h0.watch_stk ncand ticks) mp := by
  have hsc_p : hp_s.scratch_cap = h0.scratch_cap := (congrArg FullHdrCfg.scratch_cap hcfg_p).symm
  have hsc : hp_s.scratch_cap.toNat < dimacsBound := hst_p.core.caps.scratch_cap_lt
  unfold fs_pass1_exit_expr; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (off := 1024) (by decide) (FullHdr.slice_inconsistent hp_s) (by fperm hm_p) ?_
  c0_hfast_nogrp_nobound
  · exact hExit 20#64 hp_s vsp mp hst_p htail_p hlm_p (Or.inr rfl)
      (fun _ => cg_unsat_of_inconsistent hst_p.core.witness (by assumption)) hm_p
  · refine wp_join0 (fun m'' => m'' = mp) (fun _ m'' hm'' => by
      subst m''; rw [Blocks.get_here]
      exact fs_finish_dense_prop_wp Γ hDenseProp hst_p htail_p hlm_p hm_p hExit) ?_
    intro _ hJfin; c0_hfast_nogrp_nobound
    · exact hJfin mp rfl
    · exact hJfin mp rfl
    · have hnc_gt1 : 1 < ncand.toNat := Nat.lt_of_not_le (by assumption)
      have hsc_e_len : vsp.scratch_buf.length = hp_s.scratch_cap.toNat :=
        hst_p.arr_lens .scratch_buf (by decide)
      have hmv_e : hp_s.max_vars = h0.max_vars := (congrArg FullHdrCfg.max_vars hcfg_p).symm
      have hm_sc_e : (Eq (hp_s.At hp) ⋆ array (t := i32) hp_s.scratch_buf vsp.scratch_buf ⋆
          ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsp ⋆ R) mp := by
        rw [fs_carve_scr] at hm_p; fperm hm_p
      refine wp_join0 (fun m_s => ∃ scr_s, scr_s.length = vsp.scratch_buf.length ∧
          CongPairsOk (FsRefsPred h0 vs0) scr_s ncand.toNat ∧
          (Eq (hp_s.At hp) ⋆ array (t := i32) h0.scratch_buf scr_s ⋆
            ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsp ⋆ R) m_s) ?_ ?_
      · rintro _ m_s ⟨scr_s, hscrl_s, hpairs_s, hm_s⟩
        let vss := vsp.set .scratch_buf scr_s
        have hsts := fs_coreState_set_arr hst_p (a := .scratch_buf) (by decide)
          (by dsimp only [expectedArrLen]; exact hscrl_s.trans hsc_e_len)
        have hm_s' : (Eq (hp_s.At hp) ⋆ ArrSet hp_s congFwdSubsumeArrs vss ⋆ R) m_s := by
          rw [fs_carve_scr hp_s vss]
          have hrest : ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vss =
              ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsp := by arr_congr
          rw [hrest, show hp_s.scratch_buf = h0.scratch_buf
            from (congrArg FullHdrCfg.scratch_buf hcfg_p).symm,
            show vss.scratch_buf = scr_s from rfl]
          fperm hm_s
        have hm_w2 : (Eq (hp_s.At hp) ⋆ array (t := i32) hp_s.work_stk2 vss.work_stk2 ⋆
            ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vss ⋆ R) m_s := by
          rw [fs_carve_w2] at hm_s'; fperm hm_s'
        rw [Blocks.get_here]
        refine wp_loop_inv (ts := [i64]) (fun (io, ()) mio => ∃ vsio,
            io.toNat ≤ 2 * h0.cur_vars.toNat ∧
            CongCoreState F0 F_cur congFwdSubsumeArrs h0 hp_s vs0 vsio ∧
            FwdArenaTail h0 vs0 vsio ∧ CongLitMarksClear hp_s.max_vars.toNat vsio.lit_mark ∧
            CongPairsOk (FsRefsPred h0 vs0) vsio.scratch_buf ncand.toNat ∧
            (Eq (hp_s.At hp) ⋆ array (t := i32) hp_s.work_stk2 vsio.work_stk2 ⋆
              ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vsio ⋆ R) mio)
          (fun (io, ()) _ => 2 * h0.cur_vars.toNat - io.toNat)
          (fun _ hJio => by
            c0_hfast_nogrp_nobound
            exact hJio (0#64, ()) m_s ⟨vss, Nat.zero_le _, hsts, htail_p, hlm_p, hpairs_s, hm_w2⟩)
          ?_
        rintro _ ⟨io, ⟨⟩⟩ mio ⟨vsio, _, hstio, htailio, hlmio, hpairsio, hmio⟩ ihio
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        · have hc : io.toNat < (h0.cur_vars <<< (1 : BitVec 64)).toNat := by assumption
          have hio_lt : io.toNat < 2 * h0.cur_vars.toNat := hnlits_n ▸ hc
          have hio1 := fs_bv64_inc hc
          have hw2_io : vsio.work_stk2.length = 2 * hp_s.max_vars.toNat :=
            hstio.arr_lens .work_stk2 (by decide)
          have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
            hst_p.hdr.cur_vars ▸ hmv_e ▸ hst_p.core.bounds.cur_vars_le
          rw [show h0.work_stk2 = hp_s.work_stk2 from congrArg FullHdrCfg.work_stk2 hcfg_p]
          refine wp_st32 (by fperm hmio) rfl
            (by rw [hw2_io, hmv_e]; exact Nat.lt_of_lt_of_le hio_lt (Nat.mul_le_mul_left 2 hcv_le0))
            fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
          let vsio' := vsio.set .work_stk2 (vsio.work_stk2.set io.toNat 0#32)
          have hstio' := fs_coreState_set_arr hstio (a := .work_stk2)
            (xs := vsio.work_stk2.set io.toNat 0#32) (by decide)
            (by unfold expectedArrLen; exact List.length_set.trans hw2_io)
          have hrest : ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vsio' =
              ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vsio := by arr_congr
          refine ihio (io + 1, ()) m1 (by dsimp only; rw [hio1]; exact fs_sub_succ_lt hio_lt)
            ⟨vsio', hio1.symm ▸ hio_lt, hstio', htailio, hlmio, hpairsio, ?_⟩
          rw [hrest]; dsimp only [vsio', Arg.val] at hm1 ⊢; fperm hm1
        · have hm_p2 : (Eq (hp_s.At hp) ⋆ ArrSet hp_s congFwdSubsumeArrs vsio ⋆ R) mio := by
            rw [fs_carve_w2]; fperm hmio
          exact Ext.wp_congr_expr (fs_pass2_expr_cfg hcfg_p hst_p.hdr.cur_vars)
            (fs_pass2_wp Γ hAddUnit hFind hWatchPush hDenseProp (Q := Q) (X := X) (iInit := io)
              hnc_gt1 (hsc_p ▸ hnc_le) htk_le htl_le hstio htailio hlmio hpairsio hm_p2 hExit)
      · intro _ hJsort; clear hm_p; c0_hfast_nogrp_nobound
        have hm_ms : (array (t := i32) h0.scratch_buf vsp.scratch_buf ⋆
            (Eq (hp_s.At hp) ⋆ ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsp ⋆
              R)) mp := by
          rw [show h0.scratch_buf = hp_s.scratch_buf from
            congrArg FullHdrCfg.scratch_buf hcfg_p]; fperm hm_sc_e
        refine wp_ld_hdr64 (off := 928) (by decide) (FullHdr.slice_scratch_cap hp_s)
          (by fperm hm_sc_e) ?_; c0_hfast_nogrp_nobound
        · have h2nc_le : 2 * ncand.toNat ≤ hp_s.scratch_cap.toNat :=
            Nat.le_trans (Nat.mul_le_mul_left 2 (hsc_p ▸ hnc_le)) (Nat.mul_div_le _ 2)
          have hnc30 : ncand.toNat < 2 ^ 30 :=
            Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans
              (Nat.le_mul_of_pos_left _ Nat.zero_lt_two) h2nc_le) hsc) (by decide)
          have h4n : 4 * ncand.toNat ≤ vsp.scratch_buf.length := by
            rw [hsc_e_len, ← fs_shl2_sext_toNat ncand hnc30]; exact by assumption
          refine fs_mergesort_wp Γ (hsc_e_len.symm ▸ hsc) h4n hpairs_p hm_ms
            fun scr_s m_s hscrl_s hpairs_s hm_s => ?_; c0_hfast_nogrp_nobound
          exact hJsort m_s ⟨scr_s, hscrl_s, hpairs_s, by fperm hm_s⟩
        · clear hm_sc_e
          have h2nc_le : 2 * ncand.toNat ≤ vsp.scratch_buf.length :=
            hsc_e_len.symm ▸ Nat.le_trans (Nat.mul_le_mul_left 2 (hsc_p ▸ hnc_le))
              (Nat.mul_div_le _ 2)
          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSortPairs
          refine ⟨_, vsp.scratch_buf, _, h2nc_le,
            hsc_e_len.symm ▸ Nat.lt_trans hsc (by decide), hpairs_p, hm_ms,
            fun scr_s m_s hscrl_s hpairs_s _ hm_s => ?_⟩
          c0_hfast_nogrp_nobound
          exact hJsort m_s ⟨scr_s, hscrl_s, hpairs_s, by fperm hm_s⟩

public theorem kissat_congruence_forward_subsume_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hSortPairs : Γ.Has "kissat_congruence_sort_pairs" congSortPairsSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec) :
    ∀ args m Q X, congFwdSubsumeSpec args m Q X →
      Func.wp Γ kissat_congruence_forward_subsume_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h0, vs0, R, hlen0, hcore0, hlm0, hrepr0, hm0, hQ⟩
  have hst0 := cg_coreState_init hlen0 hcore0 hrepr0
  have hExit : FsExitPost F0 F_cur h0 vs0 hp R Q :=
    fun _ _ _ _ hst' htail' hlm' hr huns hm' => fs_exit_eq hQ hst' htail' hlm' hr huns hm'
  refine Ext.func_wp_eq (fs_body_decomp hp tick_lim) ?_
  refine fs_entry_wp hst0 hlm0 hm0 hExit fun tl htl_le => ?_
  refine Ext.wp_congr_expr (fs_after_eq ..) ?_
  unfold fs_after_entry_expr
  refine fs_mch_init_wp Γ hFind hst0 hm0
    fun _i2 hmch vs2 m2 hst2 ha2 _ _ hl2 _ _ _ _ hm2 => ?_
  have htail2 : FwdArenaTail h0 vs0 vs2 := fun idx _ => by rw [ha2]
  have hlm2 : CongLitMarksClear h0.max_vars.toNat vs2.lit_mark := hl2.symm ▸ hlm0
  dsimp only; c0_hfast_nogrp_nobound
  · refine fs_last_irred_wp Γ hNext hst2 hm2 fun last_irred _p_f => ?_
    c0_hfast_nogrp_nobound
    · exact hExit 1#64 h0 vs2 m2 hst2 htail2 hlm2 (Or.inl rfl) (fun h => by cases h) hm2
    · refine wp_ld_hdr64 (off := 928) (by decide) (FullHdr.slice_scratch_cap h0)
        (by fperm hm2) ?_; c0_hfast_nogrp_nobound
      have hmaxc_n : (h0.scratch_cap >>> BitVec.signExtend 64 1#32).toNat =
          h0.scratch_cap.toNat / 2 :=
        bv64_ushr1_nat_toNat h0.scratch_cap
      have hnlits_n : (h0.cur_vars <<< (1 : BitVec 64)).toNat = 2 * h0.cur_vars.toNat :=
        bv64_shl1_bv_lt63_toNat (Nat.lt_of_le_of_lt hcore0.bounds.cur_vars_le
          (Nat.lt_trans hcore0.bounds.max_vars_lt (by decide)))
      have h0_mem : 0 = h0.arena_len.toNat ∨ 0 ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
        (Nat.eq_zero_or_pos h0.arena_len.toNat).elim (fun hz => Or.inl hz.symm) fun hpos =>
          Or.inr (cg_arenaClauseRefs_zero_mem hcore0.witness.arena hpos)
      refine fs_prepass_wp Γ hNext hnlits_n hst2 htail2 hlm2 hm2
        fun vs2p m2p hst2p htail2p hlm2p hm2p => ?_
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (p, ncand, ticks, ()) mp => ∃ hp_s vsp,
          hp_s.CfgEq h0 ∧ hp_s.arena_len = h0.arena_len ∧ p.toNat ≤ hp_s.arena_len.toNat ∧
          (p.toNat = hp_s.arena_len.toNat ∨
            p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) ∧
          ncand.toNat ≤ h0.scratch_cap.toNat / 2 ∧ ticks.toNat ≤ tl.toNat ∧
          CongCoreState F0 F_cur congFwdSubsumeArrs h0 hp_s vs0 vsp ∧ FwdArenaTail h0 vs0 vsp ∧
          CongLitMarksClear hp_s.max_vars.toNat vsp.lit_mark ∧
          CongPairsOk (FsRefsPred h0 vs0) vsp.scratch_buf ncand.toNat ∧
          (Eq (hp_s.At hp) ⋆ ArrSet hp_s congFwdSubsumeArrs vsp ⋆ R) mp)
        (fun (p, _, _, ()) _ => h0.arena_len.toNat - p.toNat) ?_ ?_
      · intro _ hJp; c0_hfast_nogrp_nobound
        exact hJp (0#64, 0#64, 0#64, ()) m2p
          ⟨h0, vs2p, rfl, rfl, Nat.zero_le _, h0_mem, Nat.zero_le _, Nat.zero_le _,
            hst2p, htail2p, hlm2p, fun _ h => absurd h (Nat.not_lt_zero _), hm2p⟩
      · rintro _ ⟨p, ncand, ticks, ⟨⟩⟩ mp
          ⟨hp_s, vsp, hcfg_p, hal_p, _, hp_mem, hnc_le, htk_le, hst_p, htail_p,
            hlm_p, hpairs_p, hm_p⟩ ihp
        have hsc_p : hp_s.scratch_cap = h0.scratch_cap :=
          (congrArg FullHdrCfg.scratch_cap hcfg_p).symm
        rw [Blocks.get_here]
        refine wp_join0 (fun m' => m' = mp) ?_ ?_
        · rintro _ m' hm'; subst m'; rw [Blocks.get_here]
          exact fs_pass1_exit_wp Γ hAddUnit hFind hSortPairs hWatchPush hDenseProp
            hcfg_p hnc_le htk_le htl_le hnlits_n hst_p htail_p hlm_p hpairs_p hm_p hExit
        · intro _ hJpEx
          refine Ext.wp_congr_expr (fs_pass1_body_expr_cfg hcfg_p hst_p.hdr.cur_vars) ?_
          exact fs_pass1_body_wp Γ hNext hAddUnit hFind (h := hp_s) (Q := Q) (X := X)
            (maxCand := h0.scratch_cap >>> BitVec.signExtend 64 1#32) (lastIrred := last_irred)
            (hsc_p ▸ hmaxc_n) (hsc_p ▸ hnc_le) (hal_p ▸ hp_mem) hst_p htail_p hlm_p hpairs_p hm_p
            (fun h' vs' np' nc' tk' m' hcfg' hal' hnp_gt hnp_le hnp_mem hnc' htk' hst' htail' hlm'
              hpairs' hm' => ihp (np', nc', tk', ()) m'
                (fs_sub_lt hnp_gt ((hal'.trans hal_p) ▸ hnp_le))
                ⟨h', vs', hcfg'.trans hcfg_p, hal'.trans hal_p, hnp_le, hal_p ▸ hnp_mem,
                  hsc_p ▸ hnc', htk', hst', htail', hlm', hpairs', hm'⟩)
            (hJpEx mp rfl) hExit
  · exact hExit 1#64 h0 vs2 m2 hst2 htail2 hlm2 (Or.inl rfl) (fun h => by cases h) hm2

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
