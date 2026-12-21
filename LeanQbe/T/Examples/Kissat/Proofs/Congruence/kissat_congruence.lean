/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopAttach
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopWorklist
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopBinRebuild
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Proof of `kissat_congruence` (`Proofs.Congruence.kissat_congruence`)

WP proof of `kissat_congruence_wp : Γ.Has "kissat_congruence" congDenseSpec` using pure `O(1)`
`FC.Head` + `MemLemmas` combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Pure Separation, Arithmetic & `FC.Head` Micro-Kit -/

private theorem cg_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem cg_carve_mem {H A B C R : Mem 64 → Prop} {m : Mem 64}
    (heq : A = (B ⋆ C)) (hm : (H ⋆ A ⋆ R) m) : (H ⋆ B ⋆ (C ⋆ R)) m := by
  rw [heq] at hm
  exact (show (H ⋆ (B ⋆ C) ⋆ R) = (H ⋆ B ⋆ (C ⋆ R)) by
    rw [← sep_assoc H B C, sep_assoc (H ⋆ B) C R]) ▸ hm

private theorem cg_merge_mem {H A B C R : Mem 64 → Prop} {m : Mem 64}
    (heq : A = (B ⋆ C)) (hm : (H ⋆ B ⋆ (C ⋆ R)) m) : (H ⋆ A ⋆ R) m := by
  rw [heq]
  exact (show (H ⋆ B ⋆ (C ⋆ R)) = (H ⋆ (B ⋆ C) ⋆ R) by
    rw [← sep_assoc (H ⋆ B) C R, sep_assoc H B C]) ▸ hm

private theorem cg_overlay_merge {hp : BitVec 64} {h h' : FullHdr} {sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ congAllArrs) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (congAllArrs.filter (· ∉ sub)) vs ⋆ R)) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs (cgOverlay sub vs' vs) ⋆ R) m' :=
  cg_merge_mem (by
    rw [cgOverlay_arrSet hsub congAllArrs_nodup hnd]
    exact congrArg (ArrSet h' sub vs' ⋆ ·) (ArrSet.congr_hdr hcfg).symm) hm'

private theorem cg_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)

private theorem cg_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩

private theorem cg_hdr_ld_base {h : FullHdr} {hp val : BitVec 64} {off : Nat} {m0 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m0) : loadVal m0 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m0 := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1

private theorem cg_hdr_st_base {h h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {m0 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h.At hp = m0) : storeOk m0 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m0 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m0 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hu, FC.bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2

private theorem cg_addr4 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem cg_wp_hdr {h : FullHdr} {hp val : BitVec 64} {P R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ P ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl ⟨val, cg_ld_l hm fun a => cg_ld_l a (cg_hdr_ld_base hoff hs), hk⟩

private theorem cg_wp_st_hdr {h h1 : FullHdr} {hp v0 : BitVec 64} {P R : Mem 64 → Prop}
    {off : Nat} {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h.At hp) ⋆ P ⋆ R) m) (hk : ∀ m', (Eq (h1.At hp) ⋆ P ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store v (.var p.fst) k) m :=
  head_wp_add rfl rfl <|
    let hr := cg_st_l hm fun a => cg_st_l a (cg_hdr_st_base hoff hs hu); ⟨hr.1, hk _ hr.2⟩

private theorem cg_wp_st_mid32 {A R : Mem 64 → Prop} {base idx : BitVec 64}
    {xs : List (BitVec 32)} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hi : idx.toNat < xs.length) (hm : (A ⋆ array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (A ⋆ array (t := i32) base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .store v (.var p2.fst) k) m := by
  have hs := cg_st_l hm fun a =>
    let ⟨h1, h2⟩ := store_array (t := i32) v.val (by decide) hi (sep_comm A _ ▸ a)
    ⟨h1, sep_comm _ A ▸ h2⟩
  have ha := cg_addr4 base idx
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨ha.symm ▸ hs.1, hk _ (ha.symm ▸ hs.2)⟩

private theorem cg_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem cg_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem cg_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
end HeadKit

private theorem cg_gcap_bounds (scr_cap : BitVec 64) (hsc_lt : scr_cap.toNat < dimacsBound) :
    let g_cap0 := (scr_cap * 3#64) >>> 3
    g_cap0.toNat ≤ 3 * scr_cap.toNat / 8 ∧
      (67108863 < g_cap0.toNat → 67108863 ≤ 3 * scr_cap.toNat / 8 ∧ 67108863 ≤ 67108863) ∧
      (g_cap0.toNat ≤ 67108863 → g_cap0.toNat ≤ 67108863) := by
  unfold dimacsBound at hsc_lt
  have h3lt : 3 * scr_cap.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hsc_lt (by decide)) (by decide)
  have h3 : (scr_cap * 3#64).toNat = 3 * scr_cap.toNat := by
    rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt h3lt]
  have hr : ((scr_cap * 3#64) >>> 3).toNat = 3 * scr_cap.toNat / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h3]
  exact ⟨hr ▸ Nat.le_refl _, fun hlt => ⟨hr ▸ Nat.le_of_lt hlt, Nat.le_refl _⟩, id⟩

/-! ## 2. Pipeline Step Helpers (`dense_propagate`, `find_units_equivs`, `worklist_merge`) -/

private def cgMidInv (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (hp g_len ctrl_off : BitVec 64) (has_wl : Bool) (R : Mem 64 → Prop)
    (e : Bool) (m : Mem 64) : Prop :=
  ∃ h vs, CongCoreState F0 F_cur congAllArrs h0 h vs0 vs ∧
    CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
    CgWlState F_cur g_len ctrl_off has_wl h vs ∧ (e = true → F0.Unsat) ∧
    (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m

private theorem cg_dense_prop_step (Γ : Env)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp g_len ctrl_off : BitVec 64} {early20 has_wl : Bool} {J_out : Cont [.bool]}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hwl : CgWlState F_cur g_len ctrl_off has_wl h vs) (huns : early20 = true → F0.Unsat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m)
    (hJ : ∀ e' m',
      cgMidInv F0 F_cur h0 vs0 hp g_len ctrl_off has_wl R e' m' → J_out (e', ()) m') :
    wp Γ Q X (.jnz (.var early20) (.jump J_out (.var early20, ()))
      (.let_ ⟨.add i64, (.var hp, (.imm 152, ()))⟩ fun p1 => .load i64 (.var p1.1) fun l1 =>
       .let_ ⟨.add i64, (.var hp, (.imm 144, ()))⟩ fun p2 => .load i64 (.var p2.1) fun l2 =>
       .let_ ⟨.cmp .ult i64 .bool rfl, (.var l1, (.var l2, ()))⟩ fun pc =>
       .jnz (.var pc.1)
         (.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (.var hp, ()) fun pr =>
          .jnz (.var pr.1) (.jump J_out (.var early20, ())) (.jump J_out (.imm true, ())))
         (.jump J_out (.var early20, ())))) m := by
  refine head_wp_jnz rfl
    (fun _ => head_wp_jump rfl rfl <| hJ early20 m ⟨h, vs, hst, hlm, hwl, huns, hm⟩) fun _ =>
    cg_wp_hdr (by decide) h.slice_propagated hm <| cg_wp_hdr (by decide) h.slice_trail_end hm <|
    cg_jnz_ult ?_ fun _ => head_wp_jump rfl rfl <| hJ early20 m ⟨h, vs, hst, hlm, hwl, huns, hm⟩
  intro _
  refine head_wp_call rfl <| hDenseProp _ _ _ _
    ⟨h, F0, F_cur, vs, ArrSet h (congAllArrs.filter (· ∉ densePropArrs)) vs ⋆ R,
     hst.core.bounds, (fun _ ha => hst.arr_lens _ (densePropArrs_sub_all ha)),
     cg_coreDense_to_level0 hst.core, hst.core.nodup, hst.core.dense_nonzero,
     cg_carve_mem (cg_carve_denseProp h vs) hm,
     fun ok h' vs' m' hfr hdb' hlen' hlw' hnd' hte' _ h_f hm' => ?_⟩
  let vs_m := cgOverlay densePropArrs vs' vs
  have hst' := cg_coreState_of_denseProp hst hfr hdb' hlen' hlw' hnd' hte'
  have hlm' : CongLitMarksClear h'.max_vars.toNat vs_m.lit_mark := by
    change CongLitMarksClear h'.max_vars.toNat (vs_m.get .lit_mark)
    have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.hdr.cfg
    rw [cgOverlay_not_mem (a := .lit_mark) (by decide), hmv]; exact hlm
  have hwl' : CgWlState F_cur g_len ctrl_off has_wl h' vs_m :=
    cg_wlState_congr hwl (hst.hdr.cfg.symm.trans hst'.hdr.cfg)
      (hst'.hdr.cur_vars.trans hst.hdr.cur_vars.symm)
      (cgOverlay_not_mem (sub := densePropArrs) (a := .scratch_buf) (by decide))
  have hm_all := cg_overlay_merge densePropArrs_sub_all (by decide) hfr.hdr.cfg hm'
  exact head_wp_jnz rfl
    (fun _ => head_wp_jump rfl rfl <| hJ early20 m' ⟨h', vs_m, hst', hlm', hwl', huns, hm_all⟩)
    (fun hokf => head_wp_jump rfl rfl <|
      hJ true m' ⟨h', vs_m, hst', hlm', hwl', fun _ => (h_f hokf).1, hm_all⟩)

private theorem cg_find_units_step (Γ : Env)
    (hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h4 : FullHdr} {vs0 vs4 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m4 : Mem 64}
    {hp g_len ctrl_off : BitVec 64} {e1 has_wl : Bool} {J_out : Cont [.bool]}
    (hst4 : CongCoreState F0 F_cur congAllArrs h0 h4 vs0 vs4)
    (hlm4 : CongLitMarksClear h4.max_vars.toNat vs4.lit_mark)
    (hwl4 : CgWlState F_cur g_len ctrl_off has_wl h4 vs4) (huns1 : e1 = true → F0.Unsat)
    (hm4 : (Eq (h4.At hp) ⋆ ArrSet h4 congAllArrs vs4 ⋆ R) m4)
    (hJ : ∀ e' m',
      cgMidInv F0 F_cur h0 vs0 hp g_len ctrl_off has_wl R e' m' → J_out (e', ()) m') :
    wp Γ Q X (.jnz (.var e1) (.jump J_out (.var e1, ()))
      (.call (as := [i64, i64]) (bs := [i64]) "kissat_congruence_find_units_equivs"
         (.var hp, (.var ctrl_off, ())) fun r =>
       .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, (.imm 20, ()))⟩ fun cr =>
       .jnz (.var cr.1) (.jump J_out (.imm true, ())) (.jump J_out (.var e1, ())))) m4 := by
  refine head_wp_jnz rfl
    (fun _ => head_wp_jump rfl rfl <| hJ e1 m4 ⟨h4, vs4, hst4, hlm4, hwl4, huns1, hm4⟩) fun _ => ?_
  have hqctx_ex : ∃ (gl ho hs : Nat),
      CongQueueCtx h4 vs4.scratch_buf gl ctrl_off.toNat ho hs ∧
      (∀ (h5 : FullHdr) (vs5 : ArrVals), h4.CfgEq h5 → h5.cur_vars = h4.cur_vars →
        CongQueueCtx h5 vs5.scratch_buf gl ctrl_off.toNat ho hs →
        (∀ ob bo to io qo,
          CongCtrlLayout h4 vs4.scratch_buf gl ctrl_off.toNat ob bo to io qo ho hs →
          ∀ idx, idx ≠ ctrl_off.toNat + 5 → ¬ (qo ≤ idx ∧ idx < qo + ob) →
            ¬ (io ≤ idx ∧ idx < io + congInqWords h4.cur_vars.toNat) →
            vs5.scratch_buf[idx]? = vs4.scratch_buf[idx]?) →
        CgWlState F_cur g_len ctrl_off has_wl h5 vs5) := by
    cases has_wl
    · simp only [CgWlState, Bool.false_eq_true, ↓reduceIte] at hwl4 ⊢
      exact ⟨0, 0, 0, Or.inl (by simp [hwl4]), fun _ _ _ _ _ _ => hwl4⟩
    · simp only [CgWlState, ↓reduceIte] at hwl4 ⊢
      obtain ⟨hgl0, hgl_co, ob, bo, to, io, qo, ho, hs, hseq, hlay, hht, hocc⟩ := hwl4
      refine ⟨g_len.toNat, ho, hs, Or.inr (Or.inr ⟨ob, bo, to, io, qo, hlay⟩),
        fun h5 vs5 hcfg5 hcv5 hq5 hkeep5 => ?_⟩
      obtain ⟨hseq5, hlay5, hht5, hocc5⟩ := cg_wl_after_findUnits hcfg5 hcv5
        hst4.core.caps.scratch_cap_lt hseq hlay hht hocc hq5 (hkeep5 ob bo to io qo hlay)
      exact ⟨hgl0, hgl_co, ob, bo, to, io, qo, ho, hs, hseq5, hlay5, hht5, hocc5⟩
  obtain ⟨gl, ho, hs, hqctx4, hwl_step⟩ := hqctx_ex
  refine head_wp_call rfl <| hUnits _ _ _ _
    ⟨F0, F_cur, h4, vs4, gl, ho, hs,
     ArrSet h4 (congAllArrs.filter (· ∉ congFindUnitsArrs)) vs4 ⋆ R,
     (fun _ ha => hst4.arr_lens _ (congFindUnitsArrs_sub_all ha)),
     hst4.core, hlm4, hst4.repr_inv, hqctx4, cg_carve_mem (cg_carve_findUnits h4 vs4) hm4,
     fun r5 h5 vs5 m5 hcfg5 hlen5 hcore5 hlm5 hcv5 hfl5 hal5 htmp5 hmc5 hext5 hdel5 hd5 hrefs5
       hrepr5 hqctx5 _ hctrl5 _ huns5 hgu5 hm5 => ?_⟩
  let vs_m := cgOverlay congFindUnitsArrs vs5 vs4
  have hst5 := cg_coreState_of_sub_cong hst4
    ⟨hcfg5, hcv5, hfl5, hal5, htmp5, hmc5, hext5, hdel5, hd5⟩
    hlen5 hcore5 hrefs5 hrepr5 (fun _ => hgu5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hlm5' : CongLitMarksClear h5.max_vars.toNat vs_m.lit_mark := by
    change CongLitMarksClear h5.max_vars.toNat (vs_m.get .lit_mark)
    rw [cgOverlay_mem (sub := congFindUnitsArrs) (a := .lit_mark) (by decide)]; exact hlm5
  have hscr_m : vs_m.scratch_buf = vs5.scratch_buf :=
    cgOverlay_mem (sub := congFindUnitsArrs) (a := .scratch_buf) (by decide)
  have hwl5 := hwl_step h5 vs_m hcfg5 hcv5 (hscr_m ▸ hqctx5) fun ob bo to io qo hl idx h1 h2 h3 =>
    hscr_m ▸ (hctrl5 ob bo to io qo hl).2.2.2.2.2.2.2.2.2.2.2 idx h1 h2 h3
  have hm5_all := cg_overlay_merge congFindUnitsArrs_sub_all (by decide) hcfg5 hm5
  exact cg_jnz_eq
    (fun hr20 => head_wp_jump rfl rfl <|
      hJ true m5 ⟨h5, vs_m, hst5, hlm5', hwl5, fun _ => huns5 hr20, hm5_all⟩)
    (fun _ => head_wp_jump rfl rfl <| hJ e1 m5 ⟨h5, vs_m, hst5, hlm5', hwl5, huns1, hm5_all⟩)

private theorem cg_worklist_merge_step (Γ : Env)
    (hWorkMrg : Γ.Has "kissat_congruence_worklist_merge" congWorklistMergeSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h6 : FullHdr} {vs0 vs6 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m6 : Mem 64}
    {hp tick_lim g_len ctrl_off : BitVec 64} {e3 has_wl : Bool} {Js : Cont [.bool]}
    (hst6 : CongCoreState F0 F_cur congAllArrs h0 h6 vs0 vs6)
    (hlm6 : CongLitMarksClear h6.max_vars.toNat vs6.lit_mark)
    (hwl6 : CgWlState F_cur g_len ctrl_off has_wl h6 vs6) (huns3 : e3 = true → F0.Unsat)
    (hm6 : (Eq (h6.At hp) ⋆ ArrSet h6 congAllArrs vs6 ⋆ R) m6)
    (hJs : ∀ e' m', (∃ h7 vs7, CongCoreState F0 F_cur congAllArrs h0 h7 vs0 vs7 ∧
      CongLitMarksClear h7.max_vars.toNat vs7.lit_mark ∧ (e' = true → F0.Unsat) ∧
      (Eq (h7.At hp) ⋆ ArrSet h7 congAllArrs vs7 ⋆ R) m') → Js (e', ()) m') :
    wp Γ Q X (.jnz (.var e3) (.jump Js (.var e3, ()))
      (.jnz (.var has_wl)
        (.group (sig := [[.bool]]) (fun _Jm => .cons (fun pm => .jump Js (.var pm.1, ())) .nil)
         fun Jm =>
         .call (as := [i64, i64, i64, i64]) (bs := [i64]) "kissat_congruence_worklist_merge"
           (.var hp, (.var g_len, (.var ctrl_off, (.var tick_lim, ())))) fun r =>
         .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, (.imm 20, ()))⟩ fun cr =>
         .jnz (.var cr.1) (.jump Jm.1 (.imm true, ())) (.jump Jm.1 (.var e3, ())))
        (.jump Js (.var e3, ())))) m6 := by
  refine head_wp_jnz rfl
    (fun _ => head_wp_jump rfl rfl <| hJs e3 m6 ⟨h6, vs6, hst6, hlm6, huns3, hm6⟩) fun _ =>
    head_wp_jnz rfl ?_ fun _ => head_wp_jump rfl rfl <| hJs e3 m6 ⟨h6, vs6, hst6, hlm6, huns3, hm6⟩
  intro hwl_t; subst hwl_t
  simp only [CgWlState, ↓reduceIte] at hwl6
  obtain ⟨hgl0, hgl_co, ob, bo, to, io, qo, ho, hs, hseq, hlay, hht, hocc⟩ := hwl6
  refine wp_join_group (ts := [.bool])
    (fun pm m7 => ∃ h7 vs7, CongCoreState F0 F_cur congAllArrs h0 h7 vs0 vs7 ∧
      CongLitMarksClear h7.max_vars.toNat vs7.lit_mark ∧ (pm.fst = true → F0.Unsat) ∧
      (Eq (h7.At hp) ⋆ ArrSet h7 congAllArrs vs7 ⋆ R) m7)
    (fun _ pm m7 h => head_wp_jump rfl rfl <| hJs pm.fst m7 h) fun _ hJm =>
    head_wp_call rfl <| hWorkMrg _ _ _ _
      ⟨F0, F_cur, h6, vs6, ob, bo, to, io, qo, ho, hs,
       ArrSet h6 (congAllArrs.filter (· ∉ congEvalGateArrs)) vs6 ⋆ R,
       (fun _ ha => hst6.arr_lens _ (congEvalGateArrs_sub_all ha)),
       hst6.core, hlm6, hst6.repr_inv, hgl0, hgl_co, hseq, hlay, hht, hocc,
       cg_carve_mem (cg_carve_worklist h6 vs6) hm6,
       fun r7 h7 vs7 m7 hcfg7 hlen7 hcore7 hlm7 hcv7 hfl7 hal7 htmp7 hmc7 hext7 hdel7 hd7 hrefs7
         hrepr7 _ huns7 hgu7 hm7 => ?_⟩
  let vs_m := cgOverlay congEvalGateArrs vs7 vs6
  have hst7 := cg_coreState_of_sub_cong hst6
    ⟨hcfg7, hcv7, hfl7, hal7, htmp7, hmc7, hext7, hdel7, hd7⟩
    hlen7 hcore7 hrefs7 hrepr7 (fun _ => hgu7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hlm7' : CongLitMarksClear h7.max_vars.toNat vs_m.lit_mark := by
    change CongLitMarksClear h7.max_vars.toNat (vs_m.get .lit_mark)
    rw [cgOverlay_mem (sub := congEvalGateArrs) (a := .lit_mark) (by decide)]; exact hlm7
  have hm7_all := cg_overlay_merge congEvalGateArrs_sub_all (by decide) hcfg7 hm7
  exact cg_jnz_eq
    (fun hr20 => head_wp_jump rfl rfl <|
      hJm (true, ()) m7 ⟨h7, vs_m, hst7, hlm7', fun _ => huns7 hr20, hm7_all⟩)
    (fun _ => head_wp_jump rfl rfl <| hJm (e3, ()) m7 ⟨h7, vs_m, hst7, hlm7', huns3, hm7_all⟩)

/-! ## 3. Factored Pipeline Stages (`mid`, `post_clear`, `pre_clear`) -/

private theorem cg_mid_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec)
    (hSave : Γ.Has "kissat_cong_save_clear_bins" congSaveClearBinsSpec)
    (hRestore : Γ.Has "kissat_cong_restore_bins" congRestoreBinsSpec)
    (hWorkMrg : Γ.Has "kissat_congruence_worklist_merge" congWorklistMergeSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hFlush : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m3 : Mem 64}
    {hp tick_lim g_len ctrl_off nlits : BitVec 64} {e0 has_wl : Bool}
    (hnlits3 : nlits.toNat = 2 * h3.cur_vars.toNat)
    (hst3 : CongCoreState F0 F_cur congAllArrs h0 h3 vs0 vs3)
    (hlm3 : CongLitMarksClear h3.max_vars.toNat vs3.lit_mark)
    (hwl3 : CgWlState F_cur g_len ctrl_off has_wl h3 vs3) (huns0 : e0 = true → F0.Unsat)
    (hm3 : (Eq (h3.At hp) ⋆ ArrSet h3 congAllArrs vs3 ⋆ R) m3)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark → (r = 1#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) → (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X (.group (sig := [[.bool]]) (fun _J1 => .cons (fun p1 =>
      .group (sig := [[.bool]]) (fun _J2 => .cons (fun p2 =>
        .group (sig := [[.bool]]) (fun _J3 => .cons (fun p3 =>
          .group (sig := [[.bool]]) (fun _J4 => .cons (fun p4 =>
            .let_ ⟨.add i64, (.var hp, (.imm 104, ()))⟩ fun aw1 => .load i64 (.var aw1.1) fun wv =>
            .let_ ⟨.add i64, (.var hp, (.imm 120, ()))⟩ fun aw2 => .load i64 (.var aw2.1) fun ws =>
            cg_flush_defrag_expr hp nlits wv ws
              (cg_tail_v2_expr hp tick_lim h0.cur_vars h0.repr h0.tarjan_mark h0.values p4.1)) .nil)
          fun J4 => .jnz (.var p3.1) (.jump J4.1 (.var p3.1, ()))
            (.jnz (.var has_wl)
              (.group (sig := [[.bool]])
                (fun _Jm => .cons (fun pm => .jump J4.1 (.var pm.1, ())) .nil)
               fun Jm =>
               .call (as := [i64, i64, i64, i64]) (bs := [i64]) "kissat_congruence_worklist_merge"
                 (.var hp, (.var g_len, (.var ctrl_off, (.var tick_lim, ())))) fun r =>
               .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, (.imm 20, ()))⟩ fun cr =>
               .jnz (.var cr.1) (.jump Jm.1 (.imm true, ())) (.jump Jm.1 (.var p3.1, ())))
              (.jump J4.1 (.var p3.1, ())))) .nil)
        fun J3 => .jnz (.var p2.1) (.jump J3.1 (.var p2.1, ()))
          (.let_ ⟨.add i64, (.var hp, (.imm 152, ()))⟩ fun q1 => .load i64 (.var q1.1) fun l1 =>
           .let_ ⟨.add i64, (.var hp, (.imm 144, ()))⟩ fun q2 => .load i64 (.var q2.1) fun l2 =>
           .let_ ⟨.cmp .ult i64 .bool rfl, (.var l1, (.var l2, ()))⟩ fun pc =>
           .jnz (.var pc.1)
             (.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (.var hp, ()) fun pr =>
              .jnz (.var pr.1) (.jump J3.1 (.var p2.1, ())) (.jump J3.1 (.imm true, ())))
             (.jump J3.1 (.var p2.1, ())))) .nil)
      fun J2 => .jnz (.var p1.1) (.jump J2.1 (.var p1.1, ()))
        (.call (as := [i64, i64]) (bs := [i64]) "kissat_congruence_find_units_equivs"
           (.var hp, (.var ctrl_off, ())) fun r =>
         .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, (.imm 20, ()))⟩ fun cr =>
         .jnz (.var cr.1) (.jump J2.1 (.imm true, ())) (.jump J2.1 (.var p1.1, ())))) .nil)
    fun J1 => .jnz (.var e0) (.jump J1.1 (.var e0, ()))
      (.let_ ⟨.add i64, (.var hp, (.imm 152, ()))⟩ fun q1 => .load i64 (.var q1.1) fun l1 =>
       .let_ ⟨.add i64, (.var hp, (.imm 144, ()))⟩ fun q2 => .load i64 (.var q2.1) fun l2 =>
       .let_ ⟨.cmp .ult i64 .bool rfl, (.var l1, (.var l2, ()))⟩ fun pc =>
       .jnz (.var pc.1)
         (.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (.var hp, ()) fun pr =>
          .jnz (.var pr.1) (.jump J1.1 (.var e0, ())) (.jump J1.1 (.imm true, ())))
         (.jump J1.1 (.var e0, ())))) m3 := by
  refine wp_join_group (ts := [.bool])
    (fun pe m4 => cgMidInv F0 F_cur h0 vs0 hp g_len ctrl_off has_wl R pe.fst m4)
    ?_ fun _ hJ1 => cg_dense_prop_step Γ hDenseProp hst3 hlm3 hwl3 huns0 hm3
      fun e' m' h => hJ1 (e', ()) m' h
  rintro _ ⟨e1, ⟨⟩⟩ m4 ⟨h4, vs4, hst4, hlm4, hwl4, huns1, hm4⟩
  refine wp_join_group (ts := [.bool])
    (fun pe m5 => cgMidInv F0 F_cur h0 vs0 hp g_len ctrl_off has_wl R pe.fst m5)
    ?_ fun _ hJ2 => cg_find_units_step Γ hUnits hst4 hlm4 hwl4 huns1 hm4
      fun e' m' h => hJ2 (e', ()) m' h
  rintro _ ⟨e2, ⟨⟩⟩ m5 ⟨h5, vs5, hst5, hlm5, hwl5, huns2, hm5⟩
  refine wp_join_group (ts := [.bool])
    (fun pe m6 => cgMidInv F0 F_cur h0 vs0 hp g_len ctrl_off has_wl R pe.fst m6)
    ?_ fun _ hJ3 => cg_dense_prop_step Γ hDenseProp hst5 hlm5 hwl5 huns2 hm5
      fun e' m' h => hJ3 (e', ()) m' h
  rintro _ ⟨e3, ⟨⟩⟩ m6 ⟨h6, vs6, hst6, hlm6, hwl6, huns3, hm6⟩
  refine wp_join_group (ts := [.bool])
    (fun pe m7 => ∃ h7 vs7, CongCoreState F0 F_cur congAllArrs h0 h7 vs0 vs7 ∧
      CongLitMarksClear h7.max_vars.toNat vs7.lit_mark ∧ (pe.fst = true → F0.Unsat) ∧
      (Eq (h7.At hp) ⋆ ArrSet h7 congAllArrs vs7 ⋆ R) m7)
    ?_ fun _ hJ4 => cg_worklist_merge_step Γ hWorkMrg hst6 hlm6 hwl6 huns3 hm6
      fun e' m' h => hJ4 (e', ()) m' h
  rintro _ ⟨e4, ⟨⟩⟩ m7 ⟨h7, vs7, hst7, hlm7, huns4, hm7⟩
  have hnlits7 : nlits.toNat = 2 * h7.cur_vars.toNat := by
    rw [hst7.hdr.cur_vars, ← hst3.hdr.cur_vars]; exact hnlits3
  refine cg_wp_hdr (by decide) h7.slice_watch_vec hm7 <|
    cg_wp_hdr (by decide) h7.slice_watch_stk hm7 <|
    cg_flush_defrag_wp Γ hDefrag (Q := Q) (X := X) hnlits7 hst7 hm7
      fun hd vsd md hstd hlmd_e hmd => ?_
  have hlmd : CongLitMarksClear hd.max_vars.toNat vsd.lit_mark := by
    change CongLitMarksClear hd.max_vars.toNat vsd.lit_mark
    have hmv : hd.max_vars = h7.max_vars :=
      (congrArg FullHdrCfg.max_vars hstd.hdr.cfg).trans
        (congrArg FullHdrCfg.max_vars hst7.hdr.cfg).symm
    rw [hlmd_e, hmv]; exact hlm7
  exact cg_tail_v2_wp Γ hFind hSave hRestore hFwd hFlush (Q := Q) (X := X) hstd hlmd huns4 hmd hQ

private theorem cg_post_clear_wp (Γ : Env)
    (hIte : Γ.Has "kissat_congruence_extract_ites" congExtractItesSpec)
    (hFid : Γ.Has "kissat_congruence_extract_gates" congExtractGatesSpec)
    (hWorkExt : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {vs0 vs_3 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mt : Mem 64}
    {hp tick_lim g_cap0 nlits te_init d0 : BitVec 64}
    {k_mid : Tup Val [i64] → Tup Val [i64, .bool, i64, .bool] → Val i64 → Expr Val Cont [i64]}
    (hscr_ge : 256 ≤ h1.scratch_cap.toNat) (hgcap_eq : g_cap0 = (h1.scratch_cap * 3#64) >>> 3)
    (hnlits : nlits.toNat = 2 * h1.cur_vars.toNat)
    (hst3 : CongCoreState F0 F_cur congAllArrs h0 h1 vs0 vs_3)
    (hlm3 : CongLitMarksClear h1.max_vars.toNat vs_3.lit_mark)
    (hmt : (Eq (h1.At hp) ⋆ ArrSet h1 congAllArrs vs_3 ⋆ R) mt)
    (hk_mid : ∀ (g_len d_w : BitVec 64) (e0 : Bool) (co : BitVec 64) (hwl : Bool)
      (ha : FullHdr) (vsa : ArrVals) (ma : Mem 64),
      nlits.toNat = 2 * ha.cur_vars.toNat →
      CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa →
      CongLitMarksClear ha.max_vars.toNat vsa.lit_mark →
      CgWlState F_cur g_len co hwl ha vsa → (e0 = true → F0.Unsat) →
      (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma →
      wp Γ Q X (k_mid (g_len, ()) (d_w, e0, co, hwl, ()) h0.values) ma) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _Js => .cons (fun g_cap =>
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "kissat_congruence_extract_gates"
        (.var hp, (.imm 0, (.var g_cap.1, (.var tick_lim, ())))) fun g_len0 =>
      .group (sig := [[i64]]) (fun _Js => .cons (fun g_len =>
        .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun ainc => .load i64 (.var ainc.1) fun inc =>
        .let_ ⟨.cmp .ne i64 .bool rfl, (.var inc, (.imm 0, ()))⟩ fun e20 =>
        .group (sig := [[.bool]]) (fun _Jhw => .cons (fun hwl =>
          .group (sig := [[i64, .bool, i64, .bool]]) (fun _Jws => .cons (fun p28 =>
            .let_ ⟨.add i64, (.var hp, (.imm 112, ()))⟩ fun pa => .load i64 (.var pa.1) fun p_ar =>
            .let_ ⟨.add i64, (.var hp, (.imm 64, ()))⟩ fun pv => .load i64 (.var pv.1) fun p_vals =>
            .let_ ⟨.not .bool, (.var p28.2.1, ())⟩ fun att_ok =>
            cg_attach_loop_expr hp p_ar p_vals nlits att_ok.1 (k_mid g_len p28 p_vals)) .nil)
          fun Jws => cg_worklist_setup_expr Jws.1 hp tick_lim h1.cur_vars nlits g_len.1
            h1.scratch_buf te_init d0 e20.1 hwl.1) .nil)
        fun Jhw => .jnz (.var e20.1) (.jump Jhw.1 (.imm false, ()))
          (.let_ ⟨.cmp .ugt i64 .bool rfl, (.var g_len.1, (.imm 0, ()))⟩ fun cg0 =>
           .jnz (.var cg0.1)
             (.let_ ⟨.cmp .ule i64 .bool rfl, (.var g_len.1, (.var g_cap.1, ()))⟩ fun cgc =>
              .jnz (.var cgc.1) (.jump Jhw.1 (.imm true, ())) (.jump Jhw.1 (.imm false, ())))
             (.jump Jhw.1 (.imm false, ())))) .nil)
      fun Js =>
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var g_len0.1, (.var g_cap.1, ()))⟩ fun cg =>
      .jnz (.var cg.1)
        (.let_ ⟨.trunc 64 32, (.var g_len0.1, ())⟩ fun gl32 =>
         .let_ ⟨.trunc 64 32, (.var g_cap.1, ())⟩ fun gc32 =>
         .call (as := [i64, i32, i32, i64]) (bs := [i32]) "kissat_congruence_extract_ites"
           (.var hp, (.var gl32.1, (.var gc32.1, (.var tick_lim, ())))) fun gi =>
         .let_ ⟨.zext 32 64, (.var gi.1, ())⟩ fun gi64 => .jump Js.1 (.var gi64.1, ()))
        (.jump Js.1 (.var g_len0.1, ()))) .nil)
    fun Js =>
    .let_ ⟨.cmp .ugt i64 .bool rfl, (.var g_cap0, (.imm 67108863, ()))⟩ fun cu =>
    .jnz (.var cu.1) (.jump Js.1 (.imm 67108863, ())) (.jump Js.1 (.var g_cap0, ()))) mt := by
  obtain ⟨hgcap0_le, hgcap_gt, hgcap_le⟩ :=
    cg_gcap_bounds h1.scratch_cap hst3.core.caps.scratch_cap_lt
  rw [← hgcap_eq] at hgcap0_le hgcap_gt hgcap_le
  refine wp_join_group (ts := [i64])
    (fun pg mg => mt = mg ∧ pg.fst.toNat ≤ 3 * h1.scratch_cap.toNat / 8 ∧ pg.fst.toNat ≤ 67108863)
    ?_ fun _ hJgc => cg_jnz_ugt
      (fun hgt => head_wp_jump rfl rfl <| hJgc (67108863#64, ()) mt ⟨rfl, hgcap_gt hgt⟩)
      (fun hle => head_wp_jump rfl rfl <| hJgc (g_cap0, ()) mt ⟨rfl, hgcap0_le, hgcap_le hle⟩)
  rintro _ ⟨g_cap, ⟨⟩⟩ _ ⟨rfl, hgcap_38, hgcap_67⟩
  have hgcap_sc : g_cap.toNat ≤ h1.scratch_cap.toNat :=
    Nat.le_trans hgcap_38 (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by decide : 3 ≤ 8)))
  refine head_wp_call rfl <| hFid _ _ _ _
    ⟨F0, F_cur, h1, vs_3, ArrSet h1 (congAllArrs.filter (· ∉ congExtractGatesArrs)) vs_3 ⋆ R,
     hst3.core.bounds, hst3.core.caps,
     (fun _ ha => hst3.arr_lens _ (congExtractGatesArrs_sub_all ha)),
     hst3.core.witness.arena, hst3.core.nodup, hst3.core.witness.watches,
     cg_congValsSound_of_core hst3.core.witness hst3.core.cur_level_zero,
     hst3.core.witness.ext_sound, hlm3, hst3.core.cur_level_zero, hst3.core.dense_nonzero,
     Nat.zero_le _, hgcap_sc, .done, cg_carve_mem (cg_carve_extractGates h1 vs_3) hmt,
     fun g_len0 rsz' vs4 m4 hlen4 har4 hval4 hwv4 hws4 hlm4 _ hgl0_cap hgates0 hm4 => ?_⟩
  let h2 := h1.set_res_sz rsz'; let vs_4 := cgOverlay congExtractGatesArrs vs4 vs_3
  have hst_eg : CongCoreState F0 F_cur congAllArrs h0 h2 vs0 vs_4 :=
    cg_coreState_of_extractGates hst3 rsz' hlen4 har4 hval4 hwv4 hws4
  have hlm_4 : CongLitMarksClear h2.max_vars.toNat vs_4.lit_mark := by
    change CongLitMarksClear h2.max_vars.toNat (vs_4.get .lit_mark)
    rw [cgOverlay_mem (sub := congExtractGatesArrs) (a := .lit_mark) (by decide)]; exact hlm4
  have hscr_4 : vs_4.scratch_buf = vs4.scratch_buf :=
    cgOverlay_mem (sub := congExtractGatesArrs) (a := .scratch_buf) (by decide)
  have hgates_4 : CongGateSeqOk congAndArityMax F_cur h2.cur_vars.toNat vs_4.scratch_buf
      g_len0.toNat 0 := hscr_4.symm ▸ hgates0
  have hm_4 := cg_overlay_merge congExtractGatesArrs_sub_all (by decide) (rfl : h1.CfgEq h2) hm4
  refine wp_join_group (ts := [i64])
    (fun pg m5 => ∃ h5 vs5, CongCoreState F0 F_cur congAllArrs h0 h5 vs0 vs5 ∧
      CongLitMarksClear h5.max_vars.toNat vs5.lit_mark ∧ pg.fst.toNat ≤ g_cap.toNat ∧
      CongGateSeqOk congAndArityMax F_cur h5.cur_vars.toNat vs5.scratch_buf pg.fst.toNat 0 ∧
      (Eq (h5.At hp) ⋆ ArrSet h5 congAllArrs vs5 ⋆ R) m5)
    ?_ fun _ hJgl => cg_jnz_ult ?_ fun _ => head_wp_jump rfl rfl <|
      hJgl (g_len0, ()) m4 ⟨h2, vs_4, hst_eg, hlm_4, hgl0_cap, hgates_4, hm_4⟩
  · rintro _ ⟨g_len, ⟨⟩⟩ m5 ⟨h5, vs5, hst5, hlm5, hgl_cap, hgates5, hm5⟩
    have hsc_e5 : h5.cfg.scratch_cap = h1.cfg.scratch_cap :=
      (congrArg FullHdrCfg.scratch_cap hst5.hdr.cfg).trans
        (congrArg FullHdrCfg.scratch_cap hst3.hdr.cfg).symm
    have hscr5 : 256 ≤ h5.scratch_cap.toNat := by
      change 256 ≤ h5.cfg.scratch_cap.toNat; rw [hsc_e5]; exact hscr_ge
    have hg_cap5 : g_cap.toNat ≤ 3 * h5.scratch_cap.toNat / 8 := by
      change g_cap.toNat ≤ 3 * h5.cfg.scratch_cap.toNat / 8; rw [hsc_e5]; exact hgcap_38
    have hcv51 : h1.cur_vars = h5.cur_vars := hst3.hdr.cur_vars.trans hst5.hdr.cur_vars.symm
    have hnlits5 : nlits.toNat = 2 * h5.cur_vars.toNat := hcv51 ▸ hnlits
    have hscr_b5 : h1.scratch_buf = h5.scratch_buf :=
      (congrArg FullHdrCfg.scratch_buf hst3.hdr.cfg).trans
        (congrArg FullHdrCfg.scratch_buf hst5.hdr.cfg).symm
    have huns_e20 : (h5.inconsistent != 0#64) = true → F0.Unsat := fun he =>
      hst5.core.witness.ext_sound.2 (hst5.core.witness.inconsistent_sound (bne_iff_ne.mp he))
    refine cg_wp_hdr (by decide) h5.slice_inconsistent hm5 <| head_wp_cmp_ne rfl rfl <|
      wp_join_group (ts := [.bool])
        (fun ph m6 => m5 = m6 ∧
          (ph.fst = true → (h5.inconsistent != 0#64) = false ∧ 0 < g_len.toNat ∧
            g_len.toNat ≤ g_cap.toNat))
        ?_ fun _ hJhw => head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl <| hJhw (false, ()) m5 ⟨rfl, fun h => by cases h⟩)
          fun hne_f => cg_jnz_ugt
            (fun hg0 => head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
              (fun _ => head_wp_jump rfl rfl <|
                hJhw (true, ()) m5 ⟨rfl, fun _ => ⟨hne_f, hg0, hgl_cap⟩⟩)
              (fun _ => head_wp_jump rfl rfl <| hJhw (false, ()) m5 ⟨rfl, fun h => by cases h⟩))
            (fun _ => head_wp_jump rfl rfl <| hJhw (false, ()) m5 ⟨rfl, fun h => by cases h⟩)
    rintro _ ⟨hwl, ⟨⟩⟩ _ ⟨rfl, hhwl⟩
    refine wp_join_group (ts := [i64, .bool, i64, .bool])
      (fun pw m7 => cgMidInv F0 F_cur h0 vs0 hp g_len pw.snd.snd.fst pw.snd.snd.snd.fst R
        pw.snd.fst m7)
      ?_ fun Jws hJws => by
        dsimp only [Arg.val]; rw [hscr_b5]
        exact cg_worklist_setup_wp Γ hWorkExt (Q := Q) (X := X) hscr5 hg_cap5 hgcap_67 hcv51
          hnlits5 hhwl hst5 hlm5 hgates5 huns_e20 hm5
          fun d e' co' hwl' hb vsb mb hstb hlmb hwlb hunsb hmb =>
            hJws (d, e', co', hwl', ()) mb ⟨hb, vsb, hstb, hlmb, hwlb, hunsb, hmb⟩
    rintro _ ⟨d_w, e0, co', hwl', ⟨⟩⟩ m7 ⟨h7, vs7, hst7, hlm7, hwl7, huns7, hm7⟩
    have hnlits7 : nlits.toNat = 2 * h7.cur_vars.toNat := by
      rw [hst7.hdr.cur_vars, ← hst5.hdr.cur_vars]; exact hnlits5
    have hva70 : h7.values = h0.values := congrArg FullHdrCfg.values hst7.hdr.cfg
    refine cg_wp_hdr (by decide) h7.slice_arena hm7 <| cg_wp_hdr (by decide) h7.slice_values hm7 <|
      head_wp_not_bool rfl <|
      cg_attach_loop_wp Γ hNext hWatchPush (Q := Q) (X := X) hnlits7
        ⟨hst7.arr_lens, hst7.core, .refl h7, rfl, hst7.repr_inv, rfl⟩ hm7
        fun ha vsa ma hsta hlm_e hscr_e hma => ?_
    have hlm_a : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark := by
      change CongLitMarksClear ha.max_vars.toNat vsa.lit_mark
      have hmv : ha.max_vars = h7.max_vars := congrArg FullHdrCfg.max_vars hsta.hdr.cfg
      rw [hlm_e, hmv]; exact hlm7
    rw [hva70]
    exact hk_mid g_len d_w e0 co' hwl' ha vsa ma (hsta.hdr.cur_vars.symm ▸ hnlits7)
      (cg_coreState_rebase hst7 hsta) hlm_a
      (cg_wlState_congr hwl7 hsta.hdr.cfg hsta.hdr.cur_vars hscr_e) huns7 hma
  · intro hlt_cap
    have hgc_lt32 : g_cap.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hgcap_67 (by decide)
    have hgl0_lt32 : g_len0.toNat < 2 ^ 32 := Nat.lt_trans hlt_cap hgc_lt32
    have hgl32_n : (g_len0.setWidth 32).toNat = g_len0.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hgl0_lt32]
    have hgc32_n : (g_cap.setWidth 32).toNat = g_cap.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hgc_lt32]
    refine head_wp_trunc rfl (by decide) <| head_wp_trunc rfl (by decide) <|
      head_wp_call rfl <| hIte _ _ _ _
        ⟨congAndArityMax, F_cur, h2, vs_4,
         ArrSet h2 (congAllArrs.filter (· ∉ congExtractItesArrs)) vs_4 ⋆ R,
         by decide, Nat.le_refl _, hst_eg.core.bounds, hst_eg.core.caps,
         (fun _ ha => hst_eg.arr_lens _ (congExtractItesArrs_sub_all ha)),
         hst_eg.core.witness.arena, hst_eg.core.witness.watches,
         cg_congValsSound_of_core hst_eg.core.witness hst_eg.core.cur_level_zero,
         hst_eg.core.cur_level_zero, hst_eg.core.dense_nonzero,
         by dsimp only [Arg.val]; rw [hgl32_n, hgc32_n]; exact Nat.le_of_lt hlt_cap,
         by dsimp only [Arg.val]; rw [show h2.scratch_cap = h1.scratch_cap from rfl, hgc32_n]
            exact hgcap_sc,
         by dsimp only [Arg.val]; rw [hgl32_n]; exact hgates_4,
         cg_carve_mem (cg_carve_extractItes h2 vs_4) hm_4,
         fun ret wlen' wu' oom' vs5 m5 hdb5 hlen5 hmw5 _ hval5 har5 _ hret_le _ hgates5 hm5 => ?_⟩
    let h5 := ((h2.set_wlen wlen').set_wusable wu').set_oom oom'
    let vs_5 := cgOverlay congExtractItesArrs vs5 vs_4
    have hst5 : CongCoreState F0 F_cur congAllArrs h0 h5 vs0 vs_5 :=
      cg_coreState_of_extractItes hst_eg hdb5 hlen5 hmw5 hval5 har5
    have hlm5 : CongLitMarksClear h5.max_vars.toNat vs_5.lit_mark := by
      change CongLitMarksClear h5.max_vars.toNat (vs_5.get .lit_mark)
      rw [cgOverlay_not_mem (sub := congExtractItesArrs) (a := .lit_mark) (by decide)]
      exact hlm_4
    have hscr5 : vs_5.scratch_buf = vs5.scratch_buf :=
      cgOverlay_mem (sub := congExtractItesArrs) (a := .scratch_buf) (by decide)
    have hret_n : (ret.setWidth 64).toNat = ret.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans ret.isLt (by decide))
    have hm5_all := cg_overlay_merge congExtractItesArrs_sub_all (by decide) (rfl : h2.CfgEq h5) hm5
    exact head_wp_zext rfl (by decide) <| head_wp_jump rfl rfl <| hJgl (ret.setWidth 64, ()) m5
      ⟨h5, vs_5, hst5, hlm5,
       by rw [hret_n]; dsimp only [Arg.val] at hret_le; rwa [hgc32_n] at hret_le,
       hret_n.symm ▸ hscr5.symm ▸ hgates5, hm5_all⟩

private theorem cg_pre_clear_wp (Γ : Env)
    (hBin : Γ.Has "kissat_congruence_extract_binaries" congExtractBinariesSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {hp tick_lim : BitVec 64}
    {k_post : Val i64 → Tup Val [i64] → Val i64 → Val i64 → Val i64 → Tup Val [i64] → Val i64 →
      Tup Val [i64] → Expr Val Cont [i64]}
    (hlen0 : ArrLensOk h0 congAllArrs vs0) (hcore0 : CongDenseCore F0 F_cur h0 vs0)
    (hlm0 : CongLitMarksClear h0.max_vars.toNat vs0.lit_mark)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 congAllArrs vs0 ⋆ R) m0)
    (hQ : ∀ r F' h' vs' m', h0.CfgEq h' → ArrLensOk h' congAllArrs vs' →
      CongDenseCore F0 F' h' vs' → CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m')
    (hk_post : ∀ (h1 : FullHdr) (vs_3 : ArrVals) (mt : Mem 64) (d0 : BitVec 64),
      256 ≤ h1.scratch_cap.toNat → (h1.cur_vars <<< 1).toNat = 2 * h1.cur_vars.toNat →
      CongCoreState F0 F_cur congAllArrs h0 h1 vs0 vs_3 →
      CongLitMarksClear h1.max_vars.toNat vs_3.lit_mark →
      (Eq (h1.At hp) ⋆ ArrSet h1 congAllArrs vs_3 ⋆ R) mt →
      wp Γ Q X (k_post h1.cur_vars (h1.cur_vars <<< 1, ()) h1.repr h1.tarjan_mark h1.scratch_buf
        (d0, ()) h1.trail_end ((h1.scratch_cap * 3#64) >>> 3, ())) mt) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm 928, ())⟩ fun a0 => .load i64 (.var a0.1) fun sc =>
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var sc, .imm 256, ())⟩ fun c0 =>
      .jnz (.var c0.1) (.ret (.imm 1, ()))
      (.let_ ⟨.cmp .eq i64 .bool rfl, (.var tick_lim, .imm 0, ())⟩ fun c1 =>
       .jnz (.var c1.1) (.ret (.imm 1, ()))
       (.let_ ⟨.add i64, (.var hp, .imm 1136, ())⟩ fun a1 => .store (t := i64) (.imm 0) (.var a1.1)
        (.call (as := [i64, i64]) (bs := [i64]) "kissat_congruence_extract_binaries"
           (.var hp, (.var tick_lim, ())) fun r1 =>
         .let_ ⟨.cmp .eq i64 .bool rfl, (.var r1.1, .imm 20, ())⟩ fun c2 =>
         .jnz (.var c2.1)
           (.let_ ⟨.add i64, (.var hp, .imm 1136, ())⟩ fun a2 =>
            .store (t := i64) (.imm 0) (.var a2.1) (.ret (.imm 20, ())))
           (.let_ ⟨.add i64, (.var hp, .imm 776, ())⟩ fun a3 => .load i64 (.var a3.1) fun cv =>
            .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s1 =>
            .let_ ⟨.shl i64, (.var cv, .var s1.1, ())⟩ fun nl =>
            .let_ ⟨.add i64, (.var hp, .imm 816, ())⟩ fun a4 => .load i64 (.var a4.1) fun pR =>
            .let_ ⟨.add i64, (.var hp, .imm 864, ())⟩ fun a5 => .load i64 (.var a5.1) fun pT =>
            .let_ ⟨.add i64, (.var hp, .imm 920, ())⟩ fun a6 => .load i64 (.var a6.1) fun pS =>
            .group (sig := [[i64]]) (fun Jr => .cons (fun pi =>
              .let_ ⟨.cmp .ult i64 .bool rfl, (.var pi.1, .var nl.1, ())⟩ fun cr =>
              .jnz (.var cr.1)
                (.let_ ⟨.mul i64, (.var pi.1, .imm 4, ())⟩ fun o1 =>
                 .let_ ⟨.add i64, (.var pR, .var o1.1, ())⟩ fun p1 =>
                 .let_ ⟨.trunc 64 32, (.var pi.1, ())⟩ fun v1 =>
                 .store (t := i32) (.var v1.1) (.var p1.1)
                   (.let_ ⟨.add i64, (.var pi.1, .imm 1, ())⟩ fun i1 => .jump Jr.1 (.var i1.1, ())))
                (.group (sig := [[i64]]) (fun Jt => .cons (fun pj =>
                  .let_ ⟨.cmp .ult i64 .bool rfl, (.var pj.1, .var cv, ())⟩ fun ct =>
                  .jnz (.var ct.1)
                    (.let_ ⟨.mul i64, (.var pj.1, .imm 4, ())⟩ fun o2 =>
                     .let_ ⟨.add i64, (.var pT, .var o2.1, ())⟩ fun p2 =>
                     .store (t := i32) (.imm 0) (.var p2.1)
                       (.let_ ⟨.add i64, (.var pj.1, .imm 1, ())⟩ fun j1 =>
                        .jump Jt.1 (.var j1.1, ())))
                    (.let_ ⟨.add i64, (.var hp, .imm 144, ())⟩ fun a7 =>
                     .load i64 (.var a7.1) fun te =>
                     .let_ ⟨.add i64, (.var hp, .imm 928, ())⟩ fun a8 =>
                     .load i64 (.var a8.1) fun sc2 =>
                     .let_ ⟨.mul i64, (.var sc2, .imm 3, ())⟩ fun sc3 =>
                     .let_ ⟨.sext 32 64, (.imm 3, ())⟩ fun s3 =>
                     .let_ ⟨.lshr i64, (.var sc3.1, .var s3.1, ())⟩ fun gc =>
                       k_post cv nl pR pT pS pj te gc)) .nil)
                 fun Jt => .jump Jt.1 (.imm 0, ()))) .nil)
            fun Jr => .jump Jr.1 (.imm 0, ())))))) m0 := by
  have hret1 : Q (1#64, ()) m0 :=
    hQ 1#64 F_cur h0 vs0 m0 rfl hlen0 hcore0 hlm0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Or.inl rfl) (fun h => absurd h (by decide)) rfl hm0
  refine cg_wp_hdr (by decide) h0.slice_scratch_cap hm0 <|
    cg_jnz_ult (fun _ => head_wp_ret rfl hret1) fun hscr_ge =>
    cg_jnz_eq (fun _ => head_wp_ret rfl hret1) fun _ => ?_
  let h_a0 := h0.set_ant_sz 0#64
  have hhdr_a0 : UnitHdrFrame h0 h_a0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen_a0 : ArrLensOk h_a0 congAllArrs vs0 := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr_a0.cfg a]; exact hlen0 a ha
  have hcore_a0 := cg_core_congr_set_hdr hcore0 hhdr_a0 rfl rfl rfl rfl rfl rfl rfl
  refine cg_wp_st_hdr (by decide) h0.slice_ant_sz (h0.set_ant_sz_toBytes 0#64) hm0 fun ma0 hma0 =>
    head_wp_call rfl <| hBin _ _ _ _
      ⟨F0, F_cur, h_a0, vs0, ArrSet h_a0 (congAllArrs.filter (· ∉ congExtractBinsArrs)) vs0 ⋆ R,
       (fun a ha => hlen_a0 a (congExtractBinsArrs_sub_all ha)), hcore_a0,
       cg_carve_mem (cg_carve_extractBins h_a0 vs0)
         (ArrSet.congr_hdr (h := h0) (h' := h_a0) rfl ▸ hma0),
       fun r1 h1 vs1 m1 hcfg1 hlen1 hcore1 hcv1 hfl1 hal1 htmp1 hmc1 hext1 hdel1 hd1 har1 hft1
         _ huns1 hgu1 hm1 => ?_⟩
  let vs_1 := cgOverlay congExtractBinsArrs vs1 vs0
  have hhdr01 := hhdr_a0.trans ⟨hcfg1, hcv1, hfl1, hal1, htmp1, hmc1, hext1, hdel1, hd1⟩
  have hlen_1 : ArrLensOk h1 congAllArrs vs_1 := cgOverlay_arrLensOk hcfg1 hlen1 hlen_a0
  have har_1 : vs_1.arena = vs0.arena :=
    (cgOverlay_mem (sub := congExtractBinsArrs) (a := .arena) (by decide)).trans har1
  have hgu_1 : vs_1.glue_used[23]? = vs0.glue_used[23]? := by
    change (vs_1.get .glue_used)[23]? = vs0.glue_used[23]?
    rw [cgOverlay_mem (sub := congExtractBinsArrs) (a := .glue_used) (by decide)]; exact hgu1
  have hcore_1 : CongDenseCore F0 F_cur h1 vs_1 :=
    cg_congDenseCore_congr hcore1 rfl rfl rfl rfl rfl rfl hcore1.cur_level_zero rfl rfl
      hcore1.witness.inconsistent_sound
      (cgOverlay_mem (sub := congExtractBinsArrs) (a := .values) (by decide))
      (cgOverlay_mem (sub := congExtractBinsArrs) (a := .level) (by decide))
      (cgOverlay_mem (sub := congExtractBinsArrs) (a := .reason) (by decide))
      (cgOverlay_mem (sub := congExtractBinsArrs) (a := .trail) (by decide))
      (cgOverlay_mem (sub := congExtractBinsArrs) (a := .trail_pos) (by decide))
      ((cgOverlay_not_mem (sub := congExtractBinsArrs) (a := .frame_trail) (by decide)).trans
        hft1.symm)
      (cgOverlay_mem (sub := congExtractBinsArrs) (a := .arena) (by decide))
      (cgOverlay_mem (sub := congExtractBinsArrs) (a := .watch_vec) (by decide))
      (cgOverlay_mem (sub := congExtractBinsArrs) (a := .watch_stk) (by decide))
  have hlm_1 : CongLitMarksClear h1.max_vars.toNat vs_1.lit_mark := by
    change CongLitMarksClear h1.max_vars.toNat (vs_1.get .lit_mark)
    have hmv : h1.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hhdr01.cfg
    rw [cgOverlay_not_mem (sub := congExtractBinsArrs) (a := .lit_mark) (by decide), hmv]
    exact hlm0
  have hm_1 := cg_overlay_merge congExtractBinsArrs_sub_all (by decide) hcfg1 hm1
  refine cg_jnz_eq ?_ fun _ => ?_
  · intro hr20
    let h1' := h1.set_ant_sz 0#64
    have hhdr1' : UnitHdrFrame h1 h1' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hlen1' : ArrLensOk h1' congAllArrs vs_1 := fun a ha => by
      rw [expectedArrLen_congr_hdr hhdr1'.cfg a]; exact hlen_1 a ha
    have hcore1' := cg_core_congr_set_hdr hcore_1 hhdr1' rfl rfl rfl rfl rfl rfl rfl
    refine cg_wp_st_hdr (by decide) h1.slice_ant_sz (h1.set_ant_sz_toBytes 0#64) hm_1
      fun m1' hm1' => head_wp_ret rfl <|
        hQ 20#64 F_cur h1' vs_1 m1' (hhdr01.trans hhdr1').cfg hlen1' hcore1' hlm_1
          hhdr01.cur_vars hhdr01.fuel hhdr01.arena_len hhdr01.tmp_len hhdr01.min_clr_len
          hhdr01.extend_len hhdr01.delayed_len hhdr01.d_eq
          (by rw [har_1, show h1'.arena_len = h1.arena_len from rfl, hhdr01.arena_len])
          (Or.inr rfl) (fun _ => huns1 hr20) (by rw [hgu_1])
          (ArrSet.congr_hdr (h := h1) (h' := h1') rfl ▸ hm1')
  have hcv_le1 := hcore_1.bounds.cur_vars_le
  have hmx1 := hcore_1.bounds.max_vars_lt; unfold dimacsBound at hmx1
  have h2cv_2mv : 2 * h1.cur_vars.toNat ≤ 2 * h1.max_vars.toNat := Nat.mul_le_mul_left 2 hcv_le1
  have h2mv_u32 : 2 * h1.max_vars.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx1 (by decide)) (by decide)
  have h2mv_u64 : 2 * h1.max_vars.toNat < 2 ^ 64 := Nat.lt_trans h2mv_u32 (by decide)
  have hnlits1 : (h1.cur_vars <<< 1).toNat = 2 * h1.cur_vars.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2cv_2mv h2mv_u64)]
  have hrep_len0 : vs_1.repr.length = 2 * h1.max_vars.toNat := hlen_1 .repr (by decide)
  have hm_rep0 := cg_carve_mem (cg_carve_repr h1 vs_1) hm_1
  refine cg_wp_hdr (by decide) h1.slice_cur_vars hm_1 <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm rfl rfl <| cg_wp_hdr (by decide) h1.slice_repr hm_1 <|
    cg_wp_hdr (by decide) h1.slice_tarjan_mark hm_1 <|
    cg_wp_hdr (by decide) h1.slice_scratch_buf hm_1 <|
    wp_loop_inv (ts := [i64])
      (Inv := fun p mr => ∃ rep : List (BitVec 32), p.fst.toNat ≤ 2 * h1.cur_vars.toNat ∧
        rep.length = 2 * h1.max_vars.toNat ∧
        (∀ l, l < p.fst.toNat → (rep[l]?.getD 0#32).toNat = l) ∧
        (Eq (h1.At hp) ⋆ array (t := i32) h1.repr rep ⋆
          (ArrSet h1 (congAllArrs.filter (· ∉ [.repr])) vs_1 ⋆ R)) mr)
      (μ := fun p _ => 2 * h1.cur_vars.toNat - p.fst.toNat)
      (fun _ hJr => head_wp_jump rfl rfl <| hJr (0#64, ()) m1
        ⟨vs_1.repr, Nat.zero_le _, hrep_len0, fun _ hl => absurd hl (Nat.not_lt_zero _), hm_rep0⟩)
      (fun _ p mr ⟨rep, hi_le, hr_len, hid, hmr⟩ ihr => ?_)
  let i := p.fst
  refine cg_jnz_ult ?_ fun hi_ge => ?_
  · intro hi_lt_raw
    have hi_lt : i.toNat < 2 * h1.cur_vars.toNat := hnlits1 ▸ hi_lt_raw
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi_lt)
          (Nat.lt_of_le_of_lt h2cv_2mv h2mv_u64))]
    have hi_arr : i.toNat < rep.length := hr_len.symm ▸ Nat.lt_of_lt_of_le hi_lt h2cv_2mv
    have hs := cg_st_l hmr fun a =>
      let ⟨h1s, h2s⟩ := store_array (t := i32) (i.setWidth 32) (by decide) hi_arr
        (sep_comm (Eq (h1.At hp)) _ ▸ a)
      ⟨h1s, sep_comm _ (Eq (h1.At hp)) ▸ h2s⟩
    have ha := cg_addr4 h1.repr i
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
      ⟨ha.symm ▸ hs.1, head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ihr (i + 1#64, ()) _
        (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
        ⟨rep.set i.toNat (i.setWidth 32), hi1 ▸ Nat.succ_le_of_lt hi_lt,
         List.length_set.trans hr_len, fun l hl => ?_, ha.symm ▸ hs.2⟩⟩
    rw [hi1] at hl
    by_cases hli : l = i.toNat
    · subst hli
      rw [List.getElem?_set_self hi_arr, Option.getD_some, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hi_lt h2cv_2mv) h2mv_u32)]
    · rw [List.getElem?_set_ne (Ne.symm hli)]
      exact hid l (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hl) hli)
  have hi_eq : i.toNat = 2 * h1.cur_vars.toNat := Nat.le_antisymm hi_le (hnlits1 ▸ hi_ge)
  have hrepr_inv := cg_congReprInv_of_id F_cur _ rep (hr_len.symm ▸ h2cv_2mv)
    fun l hl => hid l (hi_eq.symm ▸ hl)
  let vs_2 := vs_1.set .repr rep
  have hlen_2 : ArrLensOk h1 congAllArrs vs_2 := cg_arrLensOk_set hlen_1 (a := .repr) hr_len
  have hm_2 : (Eq (h1.At hp) ⋆ ArrSet h1 congAllArrs vs_2 ⋆ R) mr :=
    cg_merge_mem (by
      rw [cg_carve_repr h1 vs_2]
      have h1e : ArrSet h1 (congAllArrs.filter (· ∉ [.repr])) vs_2 =
          ArrSet h1 (congAllArrs.filter (· ∉ [.repr])) vs_1 :=
        ArrSet.congr_vals fun b hb => ArrVals.get_set_ne _ (fun e => by subst e; simp at hb) _
      rw [h1e]; rfl) hmr
  have hm_tmk0 := cg_carve_mem (cg_carve_tmk h1 vs_2) hm_2
  have htmk_len0 : vs_2.tarjan_mark.length = 2 * h1.max_vars.toNat :=
    hlen_2 .tarjan_mark (by decide)
  refine wp_loop_inv (ts := [i64])
    (Inv := fun p mt => ∃ tmk : List (BitVec 32), p.fst.toNat ≤ h1.cur_vars.toNat ∧
      tmk.length = 2 * h1.max_vars.toNat ∧
      (Eq (h1.At hp) ⋆ array (t := i32) h1.tarjan_mark tmk ⋆
        (ArrSet h1 (congAllArrs.filter (· ∉ [.tarjan_mark])) vs_2 ⋆ R)) mt)
    (μ := fun p _ => h1.cur_vars.toNat - p.fst.toNat)
    (fun _ hJt => head_wp_jump rfl rfl <| hJt (0#64, ()) mr ⟨vs_2.tarjan_mark, Nat.zero_le _,
      htmk_len0, hm_tmk0⟩)
    (fun _ p mt ⟨tmk, hj_le, ht_len, hmt⟩ iht => ?_)
  let j := p.fst
  refine cg_jnz_ult ?_ fun _ => ?_
  · intro hj_lt_raw
    have hj_lt : j.toNat < h1.cur_vars.toNat := hj_lt_raw
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt)
          (Nat.lt_trans (Nat.lt_of_le_of_lt hcv_le1 hmx1) (by decide : 2 * 2 ^ 28 < 2 ^ 64)))]
    have hj_arr : j.toNat < tmk.length :=
      ht_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj_lt hcv_le1)
        (Nat.le_mul_of_pos_left _ (by decide))
    exact cg_wp_st_mid32 hj_arr hmt fun mt' hmt' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <| iht (j + 1#64, ()) mt'
        (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
        ⟨tmk.set j.toNat 0#32, hj1 ▸ Nat.succ_le_of_lt hj_lt, List.length_set.trans ht_len, hmt'⟩
  let vs_3 := vs_2.set .tarjan_mark tmk
  have hlen_3 : ArrLensOk h1 congAllArrs vs_3 := cg_arrLensOk_set hlen_2 (a := .tarjan_mark) ht_len
  have hcore_3 : CongDenseCore F0 F_cur h1 vs_3 :=
    cg_congDenseCore_congr hcore_1 rfl rfl rfl rfl rfl rfl hcore_1.cur_level_zero rfl rfl
      hcore_1.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hst3 : CongCoreState F0 F_cur congAllArrs h0 h1 vs0 vs_3 :=
    ⟨hlen_3, hcore_3, hhdr01,
     (by change arenaClauseRefs vs_1.arena h1.arena_len.toNat = _; rw [har_1, hhdr01.arena_len]),
     hrepr_inv, (by change vs_1.glue_used[23]? = vs0.glue_used[23]?; rw [hgu_1])⟩
  have hm_3 : (Eq (h1.At hp) ⋆ ArrSet h1 congAllArrs vs_3 ⋆ R) mt :=
    cg_merge_mem (by
      rw [cg_carve_tmk h1 vs_3]
      have h1e : ArrSet h1 (congAllArrs.filter (· ∉ [.tarjan_mark])) vs_3 =
          ArrSet h1 (congAllArrs.filter (· ∉ [.tarjan_mark])) vs_2 :=
        ArrSet.congr_vals fun b hb => ArrVals.get_set_ne _ (fun e => by subst e; simp at hb) _
      rw [h1e]; rfl) hmt
  have hscr_ge1 : 256 ≤ h1.scratch_cap.toNat := by
    change 256 ≤ h1.cfg.scratch_cap.toNat; rw [congrArg FullHdrCfg.scratch_cap hhdr01.cfg]
    exact hscr_ge
  exact cg_wp_hdr (by decide) h1.slice_trail_end hm_3 <|
    cg_wp_hdr (by decide) h1.slice_scratch_cap hm_3 <| head_wp_mul rfl rfl <|
    head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl rfl <|
    hk_post h1 vs_3 mt j hscr_ge1 hnlits1 hst3 hlm_1 hm_3

/-! ## 4. Main WP Proof -/

public theorem kissat_congruence_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hBin : Γ.Has "kissat_congruence_extract_binaries" congExtractBinariesSpec)
    (hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec)
    (hIte : Γ.Has "kissat_congruence_extract_ites" congExtractItesSpec)
    (hFid : Γ.Has "kissat_congruence_extract_gates" congExtractGatesSpec)
    (hWorkExt : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec)
    (hWorkMrg : Γ.Has "kissat_congruence_worklist_merge" congWorklistMergeSpec)
    (hSave : Γ.Has "kissat_cong_save_clear_bins" congSaveClearBinsSpec)
    (hRestore : Γ.Has "kissat_cong_restore_bins" congRestoreBinsSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hFlush : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec) :
    ∀ args m Q X, congDenseSpec args m Q X →
      Func.wp Γ kissat_congruence_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h0, vs0, R, hlen0, hcore0, hlm0, hm0, hQ⟩
  refine cg_func_wp rfl <|
    cg_pre_clear_wp Γ hBin (Q := Q) (X := X) hlen0 hcore0 hlm0 hm0 hQ
      fun h1 vs_3 mt d0 hscr_ge1 hnlits1 hst3 hlm_1 hm_3 => ?_
  have hQ_core : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark → (r = 1#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) → (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' →
      Q (r, ()) m' :=
    fun r h' vs' m' hst' hlm' hr_or huns' hm' =>
      hQ r F_cur h' vs' m' hst'.hdr.cfg hst'.arr_lens hst'.core hlm' hst'.hdr.cur_vars
        hst'.hdr.fuel hst'.hdr.arena_len hst'.hdr.tmp_len hst'.hdr.min_clr_len
        hst'.hdr.extend_len hst'.hdr.delayed_len hst'.hdr.d_eq hst'.arena_refs hr_or huns'
        hst'.glue_used23_eq hm'
  refine cg_post_clear_wp Γ hIte hFid hWorkExt hNext hWatchPush (Q := Q) (X := X)
    hscr_ge1 rfl hnlits1 hst3 hlm_1 hm_3
    fun g_len _ e0 co hwl ha vsa ma hnlits_a hsta hlm_a hwl_a huns_a hma => ?_
  have hcv10 : h1.cur_vars = h0.cur_vars := hst3.hdr.cur_vars
  have hrp10 : h1.repr = h0.repr := congrArg FullHdrCfg.repr hst3.hdr.cfg
  have htmk10 : h1.tarjan_mark = h0.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hst3.hdr.cfg
  rw [hcv10, hrp10, htmk10]
  exact cg_mid_wp Γ hFind hUnits hSave hRestore hWorkMrg hFwd hDenseProp hDefrag hFlush
    (Q := Q) (X := X) (hcv10 ▸ hnlits_a) hsta hlm_a hwl_a huns_a hma hQ_core

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
