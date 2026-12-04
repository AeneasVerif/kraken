/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_state
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_tiers_init
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_init_workspace` (`Proofs.Internal.kissat_init_workspace`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

private theorem sep_ws_split {A B1 B2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B1 ⋆ B2) ⋆ R) m) : (A ⋆ B2 ⋆ (B1 ⋆ R)) m := sep_ac h

private theorem sep_ws_merge {A B1 B2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B2 ⋆ (B1 ⋆ R)) m) : (A ⋆ (B1 ⋆ B2) ⋆ R) m := sep_ac h

private theorem sep_ws_repack_ext {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ R)) m) : (A ⋆ B ⋆ D ⋆ C ⋆ R) m := sep_ac h

private theorem sep_ws_for_hdr {A H E C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ H ⋆ E ⋆ C ⋆ R) m) : (H ⋆ E ⋆ (A ⋆ C ⋆ R)) m := sep_ac h

private theorem sep_ws_from_hdr {H E A C R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ E ⋆ (A ⋆ C ⋆ R)) m) : (A ⋆ E ⋆ H ⋆ C ⋆ R) m := sep_ac h

private theorem initWorkspaceHdrOk_of_state {h : FullHdr} {hp : BitVec 64} {availHdr : Nat}
    {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {j : Nat} {rest : List UInt8}
    {fuel : BitVec 64}
    (hs : InitStateHdrOk h hp availHdr cnf_ptr cnfBytes j rest fuel) :
    InitWorkspaceHdrOk h hp availHdr cnf_ptr cnfBytes j rest fuel := by
  have hh := hs.header_eq
  have hcur : h.cur_vars = h.d.mv := by rw [← hh]; cases h; rfl
  have haren : h.arena_len = 0#64 := by rw [← hh]; rfl
  have hwlen : h.wlen = 1#64 := by rw [← hh]; rfl
  have htrl : h.trail_end = 0#64 := by rw [← hh]; rfl
  have hprop : h.propagated = 0#64 := by rw [← hh]; rfl
  have hclvl : h.cur_level = 0#64 := by rw [← hh]; rfl
  have hfuel : h.fuel = fuel := by rw [← hh]; rfl
  have hoom : h.oom = 0#64 := by rw [← hh]; rfl
  have hinc : h.inconsistent = 0#64 := by rw [← hh]; rfl
  have hprb : h.probing = 0#64 := by rw [← hh]; rfl
  have htmp : h.tmp_len = 0#64 := by rw [← hh]; rfl
  have hmclr : h.min_clr_len = 0#64 := by rw [← hh]; rfl
  exact
    { mv_lt := hs.mv_lt
    , max_vars_eq := hs.max_vars_eq
    , max_vars_lt := hs.max_vars_lt
    , nc_lt := hs.nc_lt
    , arena_cap_lt := hs.arena_cap_lt
    , wcap_lt := hs.wcap_lt
    , delayed_cap_lt := hs.delayed_cap_lt
    , red_cap_lt := hs.red_cap_lt
    , extend_cap_lt := hs.extend_cap_lt
    , scratch_cap_lt := hs.scratch_cap_lt
    , avail_ge := hs.avail_ge
    , hp_fit := hs.hp_fit
    , hsize := hs.hsize
    , ptrs_eq := hs.ptrs_eq
    , watch_stk_eq := hs.watch_stk_eq
    , delayed_eq := hs.delayed_eq
    , red_refs_eq := hs.red_refs_eq
    , extend_stk_eq := hs.extend_stk_eq
    , scratch_buf_eq := hs.scratch_buf_eq
    , cur_vars_le := by rw [hcur, hs.max_vars_eq]; omega
    , arena_len_le := by rw [haren]; simp
    , wlen_le := by rw [hwlen]; simpa using hs.wcap_pos
    , trail_end_le := by rw [htrl]; simp
    , propagated_le := by rw [hprop]; simp
    , tmp_len_le := by rw [htmp]; simp
    , min_clr_len_le := by rw [hmclr]; simp
    , parse_ok := hs.parse_ok
    , j_le := hs.j_le
    , drop_eq := hs.drop_eq
    , d_cur_eq := hs.d_cur_eq
    , cur_vars_eq := hcur
    , arena_len_eq := haren
    , wlen_eq := hwlen
    , trail_end_eq := htrl
    , propagated_eq := hprop
    , cur_level_eq := hclvl
    , fuel_eq := hfuel
    , oom_eq := hoom
    , incons_eq := hinc
    , probing_eq := hprb }

private theorem sep_ws_mono3 {A B P P' R : Mem 64 → Prop}
    (h : ∀ m, P m → P' m) {m : Mem 64}
    (hm : (A ⋆ B ⋆ P ⋆ R) m) : (A ⋆ B ⋆ P' ⋆ R) m := by
  have hm1 : (P ⋆ (A ⋆ B ⋆ R)) m := sep_ac hm
  exact sep_ac (sep_mono h hm1)

private theorem sep_ws_mono4 {A B C P P' R : Mem 64 → Prop}
    (h : ∀ m, P m → P' m) {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ (P ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ (P' ⋆ R)) m := by
  have hm1 : (P ⋆ (A ⋆ B ⋆ C ⋆ R)) m := sep_ac hm
  exact sep_ac (sep_mono h hm1)

private theorem sep_ws_ext_pull {A B C R : Mem 64 → Prop} {P : List (BitVec 64) → Mem 64 → Prop}
    {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ ((fun m => ∃ ext : List (BitVec 64), ext.length = 288 ∧ P ext m) ⋆ R)) m) :
    ∃ ext : List (BitVec 64), ext.length = 288 ∧ (A ⋆ B ⋆ P ext ⋆ C ⋆ R) m := by
  have hm1 : ((fun m => ∃ ext : List (BitVec 64), ext.length = 288 ∧ P ext m) ⋆
      (A ⋆ B ⋆ C ⋆ R)) m := sep_ac hm
  rw [sep_ex_l] at hm1
  obtain ⟨ext, hm2⟩ := hm1
  rw [sep_pure_l] at hm2
  exact ⟨ext, hm2.1, sep_ac hm2.2⟩

private theorem init_ws_repack_ext {work_base cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {avail j : Nat} {rest : List UInt8} {fuel : BitVec 64} {hd : FullHdr} {R : Mem 64 → Prop}
    {m : Mem 64}
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    (hsOk : InitStateHdrOk hd (work_base + 2304#64) (avail - 2304) cnf_ptr cnfBytes
      j rest fuel)
    (hm : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At (work_base + 2304#64)) ⋆
      initStateArrsMem hd (avail - 2304) a ⋆ (region work_base 2304 ⋆ R)) m) :
    ∃ ext : List (BitVec 64), ext.length = 288 ∧
      (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At (work_base + 2304#64)) ⋆ array64 work_base ext ⋆
        region ((work_base + 2304#64) + 1152#64) (avail - 3456) ⋆ R) m := by
  let hp := work_base + 2304#64
  have hm_reg : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hp) ⋆
      region (hp + 1152#64) (avail - 3456) ⋆ (region work_base (8 * 288) ⋆ R)) m := by
    rw [show (8 * 288 : Nat) = 2304 from rfl]
    have hm1 := sep_ws_mono3
      (fun _ => Proofs.Internal.initStateArrsMem_to_region (initGeom_of_hdrOk hsOk) a) hm
    rwa [show avail - 2304 - 1152 = avail - 3456 by omega] at hm1
  have hm1 : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hp) ⋆ region (hp + 1152#64) (avail - 3456) ⋆
      ((fun m => ∃ ext : List (BitVec 64), ext.length = 288 ∧ array64 work_base ext m) ⋆ R)) m :=
    sep_ws_mono4 (fun _ hr => region_to_array64 288 (by decide) hr) hm_reg
  exact sep_ws_ext_pull hm1

private theorem init_ws_tiers_ok {Γ : Env} (hTiers : Γ.Has "kissat_tiers_init" tiersInitSpec)
    {work_base cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {avail j : Nat}
    {rest : List UInt8} {fuel : BitVec 64} {hd : FullHdr} {R : Mem 64 → Prop}
    {m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hav3456 : 3456 ≤ avail)
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    (hsOk : InitStateHdrOk hd (work_base + 2304#64) (avail - 2304) cnf_ptr cnfBytes
      j rest fuel)
    (hm' : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At (work_base + 2304#64)) ⋆
      initStateArrsMem hd (avail - 2304) a ⋆ (region work_base 2304 ⋆ R)) m')
    (hOk : ∀ (h : FullHdr) (ext : List (BitVec 64)) (j : Nat) (rest : List UInt8) (m' : Mem 64),
      have hp := work_base + 2304#64
      3456 ≤ avail → ext.length = 288 →
      InitWorkspaceHdrOk h hp (avail - 2304) cnf_ptr cnfBytes j rest fuel →
      (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext ⋆ Eq (h.At hp) ⋆
        region (hp + 1152#64) (avail - 3456) ⋆ R) m' → Q (hp, ()) m') :
    wp Γ Q X
      (@Expr.call Val Cont [i64] "kissat_tiers_init" [i64] []
        ((Arg.var (work_base + 2304#64) : Arg Val i64), PUnit.unit)
        fun _ => @Expr.ret Val Cont [i64]
          ((Arg.var (work_base + 2304#64) : Arg Val i64), PUnit.unit))
      m' := by
  let hp := work_base + 2304#64
  obtain ⟨ext, hext_len, hm'_ext⟩ := init_ws_repack_ext a hsOk hm'
  have heq_base : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
  have hm'_wm : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      region (hp + 1152#64) (avail - 3456) ⋆ R) m' := by
    rw [heq_base]; exact hm'_ext
  c0_hcall hTiers
  let rf := (bytes hp ((FullHdr.toBytes hd).take 560) ⋆
    bytes (hp + 568#64) ((FullHdr.toBytes hd).drop 568) ⋆
    (bytes cnf_ptr cnfBytes ⋆ region (hp + 1152#64) (avail - 3456) ⋆ R))
  have hwm : (wmMem false hp hd.switched ext ⋆ rf) m' := by
    have heq := congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hp ext
      (bytes cnf_ptr cnfBytes ⋆ region (hp + 1152#64) (avail - 3456) ⋆ R)) m'
    exact heq.mp (sep_ws_for_hdr hm'_wm)
  refine ⟨hd.switched, ext, rf, hext_len, hwm, ?_⟩
  intro m'' hm''
  have hm''_hdr : (bytes cnf_ptr cnfBytes ⋆ array64 work_base (m6InitExt hd.switched) ⋆
      Eq (hd.At hp) ⋆ region (hp + 1152#64) (avail - 3456) ⋆ R) m'' := by
    have heq := congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hp (m6InitExt hd.switched)
      (bytes cnf_ptr cnfBytes ⋆ region (hp + 1152#64) (avail - 3456) ⋆ R)) m''
    have hm2 := heq.mpr hm''
    rw [heq_base] at hm2
    exact sep_ws_from_hdr hm2
  have hext'_len : (m6InitExt hd.switched).length = 288 := by
    simpa [m6ExtWords] using Proofs.Tiers.m6InitExt_len hd.switched
  c0_hfast_nogrp
  exact hOk hd (m6InitExt hd.switched) j rest m'' hav3456 hext'_len
    (initWorkspaceHdrOk_of_state hsOk) hm''_hdr

private theorem init_ws_tiers_full {Γ : Env} (hTiers : Γ.Has "kissat_tiers_init" tiersInitSpec)
    {work_base cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {avail j : Nat}
    {rest : List UInt8} {fuel : BitVec 64} {hd : FullHdr} {R : Mem 64 → Prop}
    {m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hav3456 : 3456 ≤ avail)
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    (hsOk : InitStateHdrOk hd (work_base + 2304#64) (avail - 2304) cnf_ptr cnfBytes
      j rest fuel)
    (hm' : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At (work_base + 2304#64)) ⋆
      initStateArrsMem hd (avail - 2304) a ⋆ (region work_base 2304 ⋆ R)) m')
    (hOk : ∀ (h : FullHdr) (ext : List (BitVec 64))
        (a : InitDynArrs h.max_vars.toNat h.arena_cap.toNat h.wcap.toNat
          h.delayed_cap.toNat h.red_cap.toNat h.extend_cap.toNat h.scratch_cap.toNat)
        (j : Nat) (rest : List UInt8) (m' : Mem 64),
      have hp := work_base + 2304#64
      3456 ≤ avail → ext.length = 288 →
      InitStateHdrOk h hp (avail - 2304) cnf_ptr cnfBytes j rest fuel →
      (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext ⋆ Eq (h.At hp) ⋆
        initStateArrsMem h (avail - 2304) a ⋆ R) m' → Q (hp, ()) m') :
    wp Γ Q X
      (@Expr.call Val Cont [i64] "kissat_tiers_init" [i64] []
        ((Arg.var (work_base + 2304#64) : Arg Val i64), PUnit.unit)
        fun _ => @Expr.ret Val Cont [i64]
          ((Arg.var (work_base + 2304#64) : Arg Val i64), PUnit.unit))
      m' := by
  let hp := work_base + 2304#64
  have hm_ext : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hp) ⋆
      initStateArrsMem hd (avail - 2304) a ⋆
      ((fun m => ∃ ext : List (BitVec 64), ext.length = 288 ∧ array64 work_base ext m) ⋆ R)) m' :=
    sep_ws_mono4 (fun _ hr => region_to_array64 288 (by decide) hr) hm'
  obtain ⟨ext, hext_len, hm'_ext⟩ := sep_ws_ext_pull hm_ext
  have heq_base : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
  have hm'_wm : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      initStateArrsMem hd (avail - 2304) a ⋆ R) m' := by
    rw [heq_base]; exact hm'_ext
  c0_hcall hTiers
  let rf := (bytes hp ((FullHdr.toBytes hd).take 560) ⋆
    bytes (hp + 568#64) ((FullHdr.toBytes hd).drop 568) ⋆
    (bytes cnf_ptr cnfBytes ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R))
  have hwm : (wmMem false hp hd.switched ext ⋆ rf) m' := by
    have heq := congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hp ext
      (bytes cnf_ptr cnfBytes ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R)) m'
    exact heq.mp (sep_ws_for_hdr hm'_wm)
  refine ⟨hd.switched, ext, rf, hext_len, hwm, ?_⟩
  intro m'' hm''
  have hm''_hdr : (bytes cnf_ptr cnfBytes ⋆ array64 work_base (m6InitExt hd.switched) ⋆
      Eq (hd.At hp) ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R) m'' := by
    have heq := congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hp (m6InitExt hd.switched)
      (bytes cnf_ptr cnfBytes ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R)) m''
    have hm2 := heq.mpr hm''
    rw [heq_base] at hm2
    exact sep_ws_from_hdr hm2
  have hext'_len : (m6InitExt hd.switched).length = 288 := by
    simpa [m6ExtWords] using Proofs.Tiers.m6InitExt_len hd.switched
  c0_hfast_nogrp
  exact hOk hd (m6InitExt hd.switched) a j rest m'' hav3456 hext'_len hsOk hm''_hdr

/-- Generic WP soundness proof for `kissat_init_workspace` parameterized over the
`kissat_init_state` → `kissat_tiers_init` tail. -/
public theorem kissat_init_workspace_wp_gen (Γ : Env)
    {cnf_ptr cend work_base avail fuel : BitVec 64} {cnfBytes : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwfit : work_base.toNat + avail.toNat < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m)
    (hTooSmall : avail.toNat < 3456 → Q (0#64, ()) m)
    (hTail : 3456 ≤ avail.toNat → (work_base + 2304).toNat = work_base.toNat + 2304 →
      (avail - 2304).toNat = avail.toNat - 2304 →
      region work_base avail.toNat =
        (region work_base 2304 ⋆ region (work_base + 2304) (avail - 2304).toNat) →
      (bytes cnf_ptr cnfBytes ⋆ region (work_base + 2304) (avail - 2304).toNat ⋆
        (region work_base 2304 ⋆ R)) m →
      wp Γ Q X
        (@Expr.call Val Cont [i64] "kissat_init_state" [i64, i64, i64, i64, i64] [.bool]
          (Arg.var cnf_ptr, Arg.var cend, Arg.var (work_base + 2304),
            Arg.var (avail - 2304), Arg.var fuel, PUnit.unit)
          fun ok =>
            .jnz (Arg.var ok.fst)
              (@Expr.call Val Cont [i64] "kissat_tiers_init" [i64] []
                ((Arg.var (work_base + 2304) : Arg Val i64), PUnit.unit)
                fun _ => @Expr.ret Val Cont [i64]
                  ((Arg.var (work_base + 2304) : Arg Val i64), PUnit.unit))
              (@Expr.ret Val Cont [i64] ((Arg.imm 0 : Arg Val i64), PUnit.unit))) m) :
    Func.wp Γ kissat_init_workspace_body (cnf_ptr, cend, work_base, avail, fuel, ()) m Q X := by
  unfold Func.wp kissat_init_workspace_body
  run_tac LeanQbe.T.C0HeadStep.headSteps { unrollGroup := false, splitJnz := false } 10000
  rw [show (avail.ult (3456 : BitVec 64)) = decide (avail.toNat < 3456) by grind [BitVec.ult]]
  refine wp_jnz_of (fun hlt => ?_) (fun hnot_lt => ?_)
  · exact hTooSmall (of_decide_eq_true hlt)
  · have hav3456 : 3456 ≤ avail.toNat := Nat.le_of_not_lt (of_decide_eq_false hnot_lt)
    run_tac LeanQbe.T.C0HeadStep.headSteps { unrollGroup := false, splitJnz := false } 10000
    rw [show (((18446744073709551615 : BitVec 64) - avail).ult work_base) = false by
      grind [BitVec.ult]]
    refine wp_jnz_of (fun h => Bool.noConfusion h) (fun _ => ?_)
    run_tac LeanQbe.T.C0HeadStep.headSteps { unrollGroup := false, splitJnz := false } 10000
    let hp := work_base + 2304
    have hhp_to : hp.toNat = work_base.toNat + 2304 := by grind
    have hrem_to : (avail - 2304).toNat = avail.toNat - 2304 := by grind
    have hreg : region work_base avail.toNat =
        (region work_base 2304 ⋆ region hp (avail - 2304).toNat) := by
      rw [show avail.toNat = 2304 + (avail - 2304).toNat by grind]
      dsimp only [hp]
      exact region_split (by grind)
    have hsp : (bytes cnf_ptr cnfBytes ⋆ region hp (avail - 2304).toNat ⋆
        (region work_base 2304 ⋆ R)) m := by
      rw [hreg] at hm
      exact sep_ws_split hm
    exact hTail hav3456 hhp_to hrem_to hreg hsp

/-- WP soundness proof for `kissat_init_workspace`. -/
public theorem kissat_init_workspace_wp (Γ : Env)
    (hInit : Γ.Has "kissat_init_state" kissatInitStateSpec)
    (hTiers : Γ.Has "kissat_tiers_init" tiersInitSpec) :
    ∀ a m Q X, kissatInitWorkspaceSpec a m Q X →
      Func.wp Γ kissat_init_workspace_body a m Q X := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hcfit, hwfit, hm, hFail, hOk⟩
  refine kissat_init_workspace_wp_gen Γ hwfit hm (fun hlt => hFail m hm (Or.inl hlt))
    fun hav3456 hhp_to hrem_to hreg hsp => ?_
  c0_hcall hInit
  refine ⟨cnfBytes, (region work_base 2304 ⋆ R), hcend, hcfit,
    by rw [hhp_to, hrem_to]; omega, by rw [hrem_to]; omega, hsp, ?_, ?_⟩
  · intro m' hm' hNoHdr
    c0_hfast_nogrp
    · exact Bool.noConfusion hc
    · have hm_merged : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' := by
        rw [hreg]
        exact sep_ws_merge hm'
      exact hFail m' hm_merged (Or.inr fun mv nc rest hp_ => by
        have hlt := hNoHdr mv nc rest hp_
        rw [hrem_to] at hlt
        exact hlt)
  · intro hd dynArr j rest m' hsOk hm'
    rw [hrem_to] at hsOk hm'
    c0_hfast_nogrp
    · exact init_ws_tiers_ok hTiers hav3456 dynArr hsOk hm' hOk
    · exact Bool.noConfusion hc

/-- Full-array WP soundness proof for `kissat_init_workspace` against
`kissatInitWorkspaceFullSpec`. -/
public theorem kissat_init_workspace_full_wp (Γ : Env)
    (hInit : Γ.Has "kissat_init_state" kissatInitStateSpec)
    (hTiers : Γ.Has "kissat_tiers_init" tiersInitSpec) :
    ∀ a m Q X, kissatInitWorkspaceFullSpec a m Q X →
      Func.wp Γ kissat_init_workspace_body a m Q X := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hcfit, hwfit, hm, hFail, hOk⟩
  refine kissat_init_workspace_wp_gen Γ hwfit hm (fun hlt => hFail m hm (Or.inl hlt))
    fun hav3456 hhp_to hrem_to hreg hsp => ?_
  c0_hcall hInit
  refine ⟨cnfBytes, (region work_base 2304 ⋆ R), hcend, hcfit,
    by rw [hhp_to, hrem_to]; omega, by rw [hrem_to]; omega, hsp, ?_, ?_⟩
  · intro m' hm' hNoHdr
    c0_hfast_nogrp
    · exact Bool.noConfusion hc
    · have hm_merged : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' := by
        rw [hreg]
        exact sep_ws_merge hm'
      exact hFail m' hm_merged (Or.inr fun mv nc rest hp_ => by
        have hlt := hNoHdr mv nc rest hp_
        rw [hrem_to] at hlt
        exact hlt)
  · intro hd dynArr j rest m' hsOk hm'
    rw [hrem_to] at hsOk hm'
    c0_hfast_nogrp
    · exact init_ws_tiers_full hTiers hav3456 dynArr hsOk hm' hOk
    · exact Bool.noConfusion hc

end LeanQbe.T.Examples.Kissat.Proofs.Internal
