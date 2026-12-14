/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_backbone_propagate`
(`Proofs.Backbone.kissat_backbone_propagate`)
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone
open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open LeanQbe.T.FC.Ext hiding bv32_xor1_toNat
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex hiding
  bv64_add_toNat bv64_add1_toNat bv64_mul4_div4 bv64_sub1_toNat bv64_lshr1_toNat
  bv32_lshr1_toNat bv32_zext64_toNat bv64_shl1_toNat bv64_shl1_add1_toNat
  bv32_add1_toNat bv32_sub1_toNat bv32_shl1_toNat

/-! ## 1. `O(1)` Direct `wp` Array/Header Combinators & Sub-Expressions -/
private c0_subexpr_slice! bbPropPrologueSub from kissat_backbone_propagate_body at []
  cut [cont at [to_group]]
private c0_subexpr! bbPropOuterFull from kissat_backbone_propagate_body at [to_group]
private c0_subexpr_slice! bbPropOuterSub from bbPropOuterFull at []
  cut [inner at [body 0, to_jnz, jnzT, to_group]]
private c0_subexpr! bbPropInnerSub from bbPropOuterFull at [body 0, to_jnz, jnzT, to_group]
private c0_subexpr_slice! bbPropInnerSlice from bbPropInnerSub at []
  cut [binBody at [entry, body 0, to_jnz, jnzT, to_jnz, jnzF, to_group, entry]]
private c0_subexpr! bbPropBinBodySub from bbPropInnerSub at
  [entry, body 0, to_jnz, jnzT, to_jnz, jnzF, to_group, entry]
private theorem nat_lt_u64_of_lt29 {a : Nat} (h : a < 2 * 2 ^ 28) : a + 1 < 2 ^ 64 :=
  Nat.lt_trans (Nat.succ_lt_succ h) (by decide)
private theorem nat_mul2_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at h1; exact Nat.lt_of_succ_le h1
private theorem nat_mul4_of_lt_mul2 {a b c : Nat} (ha : a < 2 * b) (hb : b ≤ c) :
    2 * a + 1 < 4 * c :=
  Nat.lt_of_lt_of_le (nat_mul2_add1_lt ha)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hb)
private theorem nat_sub_lt_sub_succ {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem nat_add_le_of_le_sub {a b c : Nat} (hab : a ≤ b) (hc : c ≤ b - a) : a + c ≤ b :=
  Nat.add_comm c a ▸ (Nat.le_sub_iff_add_le hab).mp hc
private theorem nat_lt_two_mul_of_le {a b c : Nat} (ha : a < 2 * b) (hbc : b ≤ c) : a < 2 * c :=
  Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left 2 hbc)
private theorem wp_ld_hdr64 {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64} {h : FullHdr} {p :
    BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont
    [.bool]} (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8
    val.toInt) (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (.load i64 (.var (p +
    BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (hblen.symm ▸ hoff) (hblen.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_of (loadVal_cell64 hm1) hk
private theorem wp_ld_hdr64_let {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var p, .imm (BitVec.ofNat 64 off), ())⟩ fun p' =>
      .load i64 (.var p'.1) k) m :=
  wp_ld_hdr64 hoff hslice hm hk
private theorem wp_st_hdr64 {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64} {h h' : FullHdr}
    {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {v : Arg Val i64} {k : Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++
    h.toBytes.drop (off + 8) = h'.toBytes) (hm : (Eq (h.At p) ⋆ R) m) (hk : ∀ m', (Eq (h'.At p) ⋆ R)
    m' → wp Γ Q X k m') : wp Γ Q X (.store (t := i64) v (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := hblen.symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := hblen.symm ▸ (by decide)
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [bytes_slice p h.toBytes off 8 hlen hfit, sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop, Nat.le_sub_iff_add_le
      (Nat.le_trans (Nat.le_add_right off 8) hlen), Nat.add_comm]; exact hlen)
  have hok : storeOk m i64 (p + BitVec.ofNat 64 off) :=
    FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v (.var (p + BitVec.ofNat 64 off)) k m rfl hok ?_
  apply hk
  show (bytes p h'.toBytes ⋆ R) _
  rw [← hupd, bytes_slice_replace p h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]
  exact Mem.storeInt_sep (p + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt
private theorem wp_ld8 {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 8)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i8 → Expr Val Cont [.bool]}
    (hm : (array (t := i8) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i8 (.var (a + i)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi; have hld := c0_load_array8 hm hi'
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk
private theorem wp_ld32 {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i32 → Expr Val Cont [.bool]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i32 (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array (t := i32) hm hi' rfl (by decide)
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk
private theorem wp_st8 {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i8} {xs : List (BitVec 8)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont [.bool]}
    (hm : (array (t := i8) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i8) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) v (.var (a + i)) k) m :=
  let hst := c0_store_array8 v.val hm (hidx ▸ hi)
  ⟨hst.1, hk _ (hidx ▸ hst.2)⟩
private theorem wp_st32 {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont [.bool]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i32) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m :=
  let hst := c0_store_array (t := i32) v.val hm (hidx ▸ hi) rfl (by decide)
  ⟨hst.1, hk _ (hidx ▸ hst.2)⟩

/-! ## 2. Loop Invariants & Pure Helpers -/
/-- Shared loop invariant between outer (`prop`) and inner (`q`) propagation loops. -/
private structure BbPropLoopInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (prop_start saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 : List (BitVec 32)) (te_cur : BitVec 64) (vs_cur : ArrVals) : Prop where
  arrs_eq : ∃ vals' lvl' rsns' trl',
    vs_cur = { vs with values := vals', level := lvl', reason := rsns', trail := trl' }
  arrs_ok : ArrLensOk (h.set_trail_end te_cur) bbPropArrs vs_cur
  trail_inv : BbTrailInv F_cur h.cur_vars.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0
    te_cur.toNat h.cur_level.toNat vs_cur.values vs_cur.level vs_cur.reason vs_cur.trail
  te_mono : h.trail_end.toNat ≤ te_cur.toNat
  trl_prefix : ∀ i < h.trail_end.toNat, vs_cur.trail[i]? = vs.trail[i]?
  lvl_rsn_prefix : ∀ i < h.trail_end.toNat,
    let v := (vs.trail[i]?.getD 0#32).toNat / 2
    vs_cur.level[v]? = vs.level[v]? ∧ vs_cur.reason[v]? = vs.reason[v]?
  lvl0_prop : h.cur_level.toNat = 0 →
    ∀ i, prop_start ≤ i → i < te_cur.toNat →
      (vs_cur.level[(vs_cur.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
  probe_seg_pres : ∀ saved, saved0 ≤ saved → saved ≤ prop_start → 0 < h.cur_level.toNat →
    BackboneProbeSeg F_cur h.cur_vars.toNat h.trail_end.toNat vs.level vs.reason vs.trail
      saved h.cur_level.toNat →
    BackboneProbeSeg F_cur h.cur_vars.toNat te_cur.toNat vs_cur.level vs_cur.reason vs_cur.trail
      saved h.cur_level.toNat
private theorem bb_prop_loopInv_init {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0) :
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 h.trail_end vs := by
  have hse : h.set_trail_end h.trail_end = h := rfl
  refine
    { arrs_eq := ⟨vs.values, vs.level, vs.reason, vs.trail, rfl⟩
      arrs_ok := by rw [hse]; exact hpre.hdr_ok.arrs_ok
      trail_inv := hpre.trail_inv
      te_mono := Nat.le_refl _
      trl_prefix := fun _ _ => rfl
      lvl_rsn_prefix := fun _ _ => ⟨rfl, rfl⟩
      lvl0_prop := fun hl0 i hi1 hi2 => by
        rcases hpre.lvl_mode with ⟨_, h0⟩ | ⟨hlt, _⟩
        · exact h0 i hi1 hi2
        · exact absurd (hl0 ▸ hlt) (Nat.lt_irrefl 0)
      probe_seg_pres := fun _ _ _ _ hs => hs }
private theorem bb_prop_loopInv_to_post {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)}
    {lvl0 rsns0 trl0 : List (BitVec 32)} {te_cur c0 c1 asz st_cur : BitVec 64}
    {vs_cur : ArrVals} {ok : Bool}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0)
    (hinv : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te_cur vs_cur)
    (hon : ok = false → c0.toNat < 2 * h.cur_vars.toNat ∧ c1.toNat < 2 * h.cur_vars.toNat ∧
      vs_cur.values[c0.toNat]?.getD 0#8 = 0xFF#8 ∧ vs_cur.values[c1.toNat]?.getD 0#8 = 0xFF#8 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [c0.toNat, c1.toNat]) ∧
      ∃ idx0, prop_start ≤ idx0 ∧ idx0 < te_cur.toNat ∧
        (vs_cur.trail[idx0]?.getD 0#32).toNat = c0.toNat ^^^ 1) :
    let h' := ((((h.set_trail_end te_cur).set_confl_lit0 c0).set_confl_lit1 c1).set_ant_sz
      asz).set_search_ticks st_cur
    BbPropPost F_cur h h' vs vs_cur prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 ok := by
  intro h'
  have hte_le_cv := BbTrailInv.te_le_cur_vars hinv.trail_inv; have hcv_le := hpre.hdr_ok.cur_vars_le
  refine
    { hdr_eq := ⟨te_cur, c0, c1, asz, st_cur, rfl⟩, arrs_eq := hinv.arrs_eq
      hdr_ok :=
        { max_vars_lt := hpre.hdr_ok.max_vars_lt, wcap_lt := hpre.hdr_ok.wcap_lt
          cur_vars_le := hpre.hdr_ok.cur_vars_le
          trail_end_le := Nat.le_trans hte_le_cv hcv_le
          wlen_le := hpre.hdr_ok.wlen_le
          arrs_ok := arrLensOk_congr_hdr rfl hinv.arrs_ok }
      trail_inv := hinv.trail_inv, te_mono := hinv.te_mono
      trl_prefix := hinv.trl_prefix, lvl_rsn_prefix := hinv.lvl_rsn_prefix
      probe_seg_pres := hinv.probe_seg_pres, on_confl := hon }
private theorem bb_prop_loopInv_push {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)}
    {lvl0 rsns0 trl0 : List (BitVec 32)} {te_cur : BitVec 64} {vs_cur : ArrVals}
    {prop_idx : Nat} {lit not_lit ot : BitVec 32}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0)
    (hinv : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te_cur vs_cur)
    (hprop_ge : prop_start ≤ prop_idx) (hprop_lt : prop_idx < te_cur.toNat)
    (hlit : vs_cur.trail[prop_idx]?.getD 0#32 = lit) (hnl : not_lit = lit ^^^ 1#32)
    (hot_lt : ot.toNat < 2 * h.cur_vars.toNat) (hot_0 : vs_cur.values[ot.toNat]?.getD 0#8 = 0#8)
    (hte_lt : te_cur.toNat < h.max_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_lit.toNat, ot.toNat])) :
    let clvl := h.cur_level.setWidth 32
    let rsn := (not_lit &&& pwLitMask) ||| pwBinFlag
    let vals' := (vs_cur.values.set ot.toNat 1#8).set (ot.toNat ^^^ 1) 0xFF#8
    let lvl' := vs_cur.level.set (ot.toNat / 2) clvl
    let rsns' := vs_cur.reason.set (ot.toNat / 2) rsn; let trl' := vs_cur.trail.set te_cur.toNat ot
    let vs' := { vs_cur with values := vals', level := lvl', reason := rsns', trail := trl' }
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0
      (te_cur + 1#64) vs' := by
  intro clvl rsn vals' lvl' rsns' trl' vs'
  have hmx := hpre.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre.hdr_ok.cur_vars_le; have hte_cv := BbTrailInv.te_le_cur_vars hinv.trail_inv
  have hte1 : (te_cur + 1#64).toNat = te_cur.toNat + 1 :=
    Lib.BvIndex.bv64_add1_toNat (nat_lt_u64_of_lt29 (Nat.lt_trans hte_lt hmx))
  have hcl_lt_u32 : h.cur_level.toNat < 2 ^ 32 := by
    rcases hpre.lvl_mode with ⟨hl0, _⟩ | ⟨_, hcm⟩
    · exact hl0 ▸ (by decide)
    · exact Nat.lt_trans (Nat.lt_of_le_of_lt hcm hmx) (by decide)
  have hclvl_nat : clvl.toNat = h.cur_level.toNat := bv64_setWidth32_toNat hcl_lt_u32
  have hvals_len : vs_cur.values.length = 2 * h.max_vars.toNat := hinv.arrs_ok .values (by decide)
  have hlvl_len : vs_cur.level.length = h.max_vars.toNat := hinv.arrs_ok .level (by decide)
  have hrsns_len : vs_cur.reason.length = h.max_vars.toNat := hinv.arrs_ok .reason (by decide)
  have htrl_len : vs_cur.trail.length = h.max_vars.toNat := hinv.arrs_ok .trail (by decide)
  have h2cv_vl : 2 * h.cur_vars.toNat ≤ vs_cur.values.length :=
    hvals_len.symm ▸ Nat.mul_le_mul_left 2 hcv
  have hcv_lvl : h.cur_vars.toNat ≤ vs_cur.level.length := hlvl_len.symm ▸ hcv
  have hcv_rsn : h.cur_vars.toNat ≤ vs_cur.reason.length := hrsns_len.symm ▸ hcv
  have hot_div_mx : ot.toNat / 2 < h.max_vars.toNat :=
    Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hot_lt) hcv
  have hte_trl : te_cur.toNat < vs_cur.trail.length := htrl_len.symm ▸ hte_lt
  have hot_lvl : ot.toNat / 2 < vs_cur.level.length := hlvl_len.symm ▸ hot_div_mx
  have hmiss := BbTrailInv.var_unassigned hinv.trail_inv hot_0
  have hl0_ent : clvl.toNat = 0 → (cnfOfClauses F_cur).EntailsClause (cnfClause [ot.toNat]) := by
    intro hc0; rw [hclvl_nat] at hc0; have hlv_lit := hinv.lvl0_prop hc0 prop_idx hprop_ge hprop_lt
    have hlit_ent := hinv.trail_inv.l0_entails prop_idx hprop_lt hlv_lit; rw [hlit] at hlit_ent
    have hnl_neg : not_lit.toNat ^^^ 1 = lit.toNat := by
      rw [hnl, bv32_xor1_toNat]; exact nat_xor1_xor1 _
    rw [← hnl_neg] at hlit_ent; exact backbone_resolve_l0 (bb_entails_comm2 hent) hlit_ent
  have hbt' : BbTrailInv F_cur h.cur_vars.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0
      (te_cur + 1#64).toNat h.cur_level.toNat vals' lvl' rsns' trl' := by
    rw [hte1]
    exact BbTrailInv.push hinv.trail_inv (Nat.le_refl _) hot_lt hot_0 h2cv_vl hcv_lvl hte_trl
      (by rw [hclvl_nat]; exact hinv.trail_inv.cur_le_max)
      hinv.trail_inv.cur_le_max hl0_ent
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
    rw [← hlit]; exact hinv.trail_inv.trl_lits_lt prop_idx hprop_lt
  have hnl_lt : not_lit.toNat < 2 * h.cur_vars.toNat := by
    rw [hnl, bv32_xor1_toNat]; exact litNeg_lt_two_mul hlit_lt
  have hte_mono0 := hinv.te_mono
  have hvs_eq : ∃ vals1 lvl1 rsns1 trl1,
      vs' = { vs with values := vals1, level := lvl1, reason := rsns1, trail := trl1 } := by
    rcases hinv.arrs_eq with ⟨va, lv, rs, tr, hcur⟩
    exact ⟨vals', lvl', rsns', trl', by simp only [vs', hcur]⟩
  have harrs_ok' : ArrLensOk (h.set_trail_end (te_cur + 1#64)) bbPropArrs vs' := by
    have hcongr := arrLensOk_congr_hdr (h' := h.set_trail_end (te_cur + 1#64)) rfl hinv.arrs_ok
    have hvl : vals'.length = vs_cur.values.length := by
      dsimp only [vals']; rw [List.length_set, List.length_set]
    have hll : lvl'.length = vs_cur.level.length := by dsimp only [lvl']; rw [List.length_set]
    have hrl : rsns'.length = vs_cur.reason.length := by dsimp only [rsns']; rw [List.length_set]
    have htl : trl'.length = vs_cur.trail.length := by dsimp only [trl']; rw [List.length_set]
    intro a ha; have h1 := hcongr a ha
    simp only [bbPropArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hvl.trans h1
    · exact hll.trans h1
    · exact hrl.trans h1
    · exact htl.trans h1
    · exact h1
    · exact h1
  refine
    { arrs_eq := hvs_eq, arrs_ok := harrs_ok', trail_inv := hbt'
      te_mono := hte1.symm ▸ Nat.le_trans hte_mono0 (Nat.le_succ _)
      trl_prefix := fun i hi => by
        change trl'[i]? = vs.trail[i]?
        rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hte_mono0))]
        exact hinv.trl_prefix i hi
      lvl_rsn_prefix := fun i hi => by
        have hti := hinv.trl_prefix i hi
        have hne_v : (vs.trail[i]?.getD 0#32).toNat / 2 ≠ ot.toNat / 2 := by
          rw [← hti]; exact hmiss i (Nat.lt_of_lt_of_le hi hte_mono0)
        change lvl'[(vs.trail[i]?.getD 0#32).toNat / 2]? =
            vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]? ∧
          rsns'[(vs.trail[i]?.getD 0#32).toNat / 2]? =
            vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?
        rw [List.getElem?_set_ne hne_v.symm, List.getElem?_set_ne hne_v.symm]
        exact hinv.lvl_rsn_prefix i hi
      lvl0_prop := fun hc0 i hi1 hi2 => by
        rw [hte1] at hi2
        by_cases hie : i = te_cur.toNat
        · subst hie
          change (lvl'[(trl'[te_cur.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
          rw [List.getElem?_set_self hte_trl, Option.getD_some,
            List.getElem?_set_self hot_lvl, Option.getD_some, hclvl_nat]; exact hc0
        · have hi_lt : i < te_cur.toNat := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi2) hie
          change (lvl'[(trl'[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
          rw [List.getElem?_set_ne (Ne.symm hie), List.getElem?_set_ne (Ne.symm (hmiss i hi_lt))]
          exact hinv.lvl0_prop hc0 i hi1 hi_lt
      probe_seg_pres := fun saved hs0 hsp hpos hseg => by
        rw [hte1]; have hseg_te := hinv.probe_seg_pres saved hs0 hsp hpos hseg
        exact BackboneProbeSeg.push hinv.trail_inv hseg_te hot_lt hot_0 hcv_lvl hcv_rsn hte_trl
          hclvl_nat hnl_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
            (Nat.lt_of_le_of_lt hcv hmx) (by decide : 0 < 2)) (by decide))
          (bb_entails_comm2 hent) (Nat.le_trans hsp hprop_ge) hprop_lt
          (by rw [hlit, hnl, bv32_xor1_toNat]; exact (nat_xor1_xor1 _).symm) }
private abbrev BbMem (hp : BitVec 64) (h : FullHdr) (te st_cur : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (((h.set_trail_end te).set_search_ticks st_cur).At hp) ⋆
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
    array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆ R
private abbrev BbPropOutSt := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × ArrVals
private def BbPropOutInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (prop_start saved0
    max_lvl : Nat) (vals0 : List (BitVec 8)) (lvl0 rsns0 trl0 : List (BitVec 32)) (hp : BitVec 64)
    (R : Mem 64 → Prop) (st : BbPropOutSt) (m1 : Mem 64) : Prop :=
  prop_start ≤ st.2.2.1.toNat ∧ st.2.2.1.toNat ≤ st.2.2.2.1.toNat ∧
  BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 st.2.2.2.1 st.2.2.2.2 ∧
  (Eq (((h.set_trail_end st.2.2.2.1).set_search_ticks st.2.1).At hp) ⋆
    ArrSet h bbPropArrs st.2.2.2.2 ⋆ R) m1
private abbrev BbPropBrkSt := BitVec 64 × BitVec 64 × ArrVals
private def BbPropBrkPost (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (prop_start saved0
    max_lvl : Nat) (vals0 : List (BitVec 8)) (lvl0 rsns0 trl0 : List (BitVec 32)) (hp prop st_cur :
    BitVec 64) (R : Mem 64 → Prop) (st : BbPropBrkSt) (mb : Mem 64) : Prop :=
  prop.toNat < st.2.1.toNat ∧
  BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 st.2.1 st.2.2 ∧
  BbMem hp h st.2.1 st_cur st.2.2 R mb
private abbrev BbPropInSt := BitVec 64 × BitVec 64 × ArrVals
private def BbPropInInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (prop_start saved0
    max_lvl : Nat) (vals0 : List (BitVec 8)) (lvl0 rsns0 trl0 : List (BitVec 32)) (hp prop off end_
    st_cur : BitVec 64) (lit not_lit : BitVec 32) (wstk : List (BitVec 32)) (R : Mem 64 → Prop) (st
    : BbPropInSt) (mi : Mem 64) : Prop :=
  off.toNat ≤ st.1.toNat ∧ st.1.toNat ≤ end_.toNat ∧
  prop.toNat < st.2.1.toNat ∧ st.2.2.trail[prop.toNat]?.getD 0#32 = lit ∧
  st.2.2.watch_stk = wstk ∧
  BbWatchSliceOk F_cur h.cur_vars.toNat wstk not_lit.toNat st.1.toNat (end_.toNat - st.1.toNat) ∧
  BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 st.2.1 st.2.2 ∧
  BbMem hp h st.2.1 st_cur st.2.2 R mi
private def BbPropBinInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (prop_start saved0
    max_lvl : Nat) (vals0 : List (BitVec 8)) (lvl0 rsns0 trl0 : List (BitVec 32)) (hp prop st_cur :
    BitVec 64) (lit : BitVec 32) (wstk : List (BitVec 32)) (R : Mem 64 → Prop) (st : BitVec 64 ×
    ArrVals) (m' : Mem 64) : Prop :=
  prop.toNat < st.1.toNat ∧ st.2.trail[prop.toNat]?.getD 0#32 = lit ∧
  BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 st.1 st.2 ∧
  st.2.watch_stk = wstk ∧ BbMem hp h st.1 st_cur st.2 R m'
private theorem bb_prop_watch_slice {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    {vs_cur : ArrVals} {te_cur off sz end_ : BitVec 64} {not_lit : BitVec 32} {wvec wstk : List
    (BitVec 32)} {hinv : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0
    te_cur vs_cur} (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0)
    (hwvec : wvec = vs_cur.watch_vec) (hwstk : wstk = vs_cur.watch_stk) (hnl_lt : not_lit.toNat < 2
    * h.cur_vars.toNat) (hnl0 : 2 * not_lit.toNat < wvec.length) (hnl1 : 2 * not_lit.toNat + 1 <
    wvec.length) (hoff : off = BitVec.setWidth 64 (wvec[2 * not_lit.toNat]'hnl0)) (hsz : sz =
    BitVec.setWidth 64 (wvec[2 * not_lit.toNat + 1]'hnl1)) (hend : end_ = off + sz) : off.toNat =
    watchOff wvec not_lit.toNat ∧ sz.toNat = watchSize wvec not_lit.toNat ∧ end_.toNat = off.toNat +
    sz.toNat ∧ end_.toNat ≤ h.wcap.toNat ∧ BbWatchSliceOk F_cur h.cur_vars.toNat wstk not_lit.toNat
    off.toNat (end_.toNat - off.toNat) ∧ watchOff wvec not_lit.toNat + watchSize wvec not_lit.toNat
    ≤ h.wcap.toNat := by
  have hwc := hpre.hdr_ok.wcap_lt; unfold dimacsBound at hwc
  have hw_eq : wvec = vs.watch_vec := by
    rcases hinv.arrs_eq with ⟨_, _, _, _, hcur⟩; rw [hwvec, hcur]
  have hws_eq : wstk = vs.watch_stk := by
    rcases hinv.arrs_eq with ⟨_, _, _, _, hcur⟩; rw [hwstk, hcur]
  have hwb := hpre.watches_ok.bounds not_lit.toNat hnl_lt; have hwl := hpre.hdr_ok.wlen_le
  have hoff_eq : off.toNat = watchOff wvec not_lit.toNat := by
    rw [hoff, watchOff, List.getElem?_eq_getElem hnl0, Option.getD_some, bv32_setWidth64_toNat]
  have hsz_eq : sz.toNat = watchSize wvec not_lit.toNat := by
    rw [hsz, watchSize, List.getElem?_eq_getElem hnl1, Option.getD_some, bv32_setWidth64_toNat]
  have hwb_cap : watchOff wvec not_lit.toNat + watchSize wvec not_lit.toNat ≤ h.wcap.toNat :=
    Nat.le_trans (hw_eq.symm ▸ hwb) hwl
  have hend_nat : end_.toNat = off.toNat + sz.toNat := by
    rw [hend]; exact Lib.BvIndex.bv64_add_toNat
      (Nat.lt_trans (Nat.lt_of_le_of_lt (hoff_eq.symm ▸ hsz_eq.symm ▸ hwb_cap) hwc) (by decide))
  have hend_le : end_.toNat ≤ h.wcap.toNat := by rw [hend_nat, hoff_eq, hsz_eq]; exact hwb_cap
  have hslice0 : BbWatchSliceOk F_cur h.cur_vars.toNat wstk not_lit.toNat
      off.toNat (end_.toNat - off.toNat) := by
    rw [hws_eq, hoff_eq, show end_.toNat - watchOff wvec not_lit.toNat =
      watchSize wvec not_lit.toNat from by
        rw [hend_nat, hoff_eq, hsz_eq, Nat.add_sub_cancel_left]]
    rw [hw_eq]; exact hpre.watches_ok.slices not_lit.toNat hnl_lt
  exact ⟨hoff_eq, hsz_eq, hend_nat, hend_le, hslice0, hwb_cap⟩
private theorem bb_prop_bin_confl {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)}
    {lvl0 rsns0 trl0 : List (BitVec 32)} {prop te_i ticks st_cur : BitVec 64} {vs_i : ArrVals}
    {lit not_lit ot : BitVec 32}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0)
    (hprop_ge : prop_start ≤ prop.toNat) (hprop_lt_i : prop.toNat < te_i.toNat)
    (hlit_i : vs_i.trail[prop.toNat]?.getD 0#32 = lit) (hnl : not_lit = lit ^^^ 1#32)
    (hnl_lt : not_lit.toNat < 2 * h.cur_vars.toNat) (hot_lt : ot.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_lit.toNat, ot.toNat]))
    (hinv_i : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te_i vs_i)
    (hov_neg : (BitVec.signExtend 32 (vs_i.values[ot.toNat]?.getD 0#8)).slt 0#32 = true) :
    let h' := ((((h.set_trail_end te_i).set_confl_lit0 (BitVec.setWidth 64 not_lit)).set_confl_lit1
      (BitVec.setWidth 64 ot)).set_ant_sz ticks).set_search_ticks st_cur
    BbPropPost F_cur h h' vs vs_i prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 false := by
  intro h'
  have hov_ff : vs_i.values[ot.toNat]?.getD 0#8 = 0xFF#8 :=
    (bv8_dom_slt0 (hinv_i.trail_inv.vals_dom ot.toNat hot_lt)).mp hov_neg
  have hnl_ff : vs_i.values[not_lit.toNat]?.getD 0#8 = 0xFF#8 := by
    have htr := hinv_i.trail_inv.trl_vals_ok prop.toNat hprop_lt_i
    rw [hlit_i] at htr; dsimp only at htr
    have hle : lit.toNat ^^^ 1 = not_lit.toNat := by rw [hnl, bv32_xor1_toNat]
    rw [hle] at htr; exact htr.2
  exact bb_prop_loopInv_to_post (c0 := BitVec.setWidth 64 not_lit)
    (c1 := BitVec.setWidth 64 ot) (asz := ticks) (st_cur := st_cur) hpre hinv_i fun _ =>
      ⟨by rw [bv32_setWidth64_toNat]; exact hnl_lt,
       by rw [bv32_setWidth64_toNat]; exact hot_lt,
       by rw [bv32_setWidth64_toNat]; exact hnl_ff,
       by rw [bv32_setWidth64_toNat]; exact hov_ff,
       by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact hent,
       prop.toNat, hprop_ge, hprop_lt_i,
       by rw [bv32_setWidth64_toNat, hlit_i, hnl, bv32_xor1_toNat]; exact (nat_xor1_xor1 _).symm⟩
private theorem m6InitExt_len (sw : BitVec 64) : (Spec.Tiers.m6InitExt sw).length = 288 := by
  dsimp only [Spec.Tiers.m6InitExt, Spec.Config.m6ExtWords]
  simp only [List.length_set, List.length_replicate]
private theorem addTicksExt_m6Geom {hp : BitVec 64} {sw probing stable ticks : BitVec 64}
    {ext : List (BitVec 64)} (hm6 : M6Geom hp ext) :
    M6Geom hp (Spec.Tiers.addTicksExt sw probing stable ext ticks) := by
  unfold Spec.Tiers.addTicksExt Spec.Tiers.m6Ensure
  refine M6Geom.set ?_ _ _
  split
  · exact hm6
  · exact ⟨hm6.cfg, m6InitExt_len sw⟩
private theorem addTicksExt_w2aRel (sw probing stable ticks : BitVec 64) (ext : List (BitVec 64)) :
    M6ExtW2aRel ext (Spec.Tiers.addTicksExt sw probing stable ext ticks) := by
  intro ⟨hlen, h0⟩
  have hidx : 29 ≤ Spec.Tiers.addTicksIdx probing stable := by
    unfold Spec.Tiers.addTicksIdx Spec.Config.m6WWmBase Spec.Tiers.m6WmProbingTicks
      Spec.Tiers.m6WmStableTicks Spec.Tiers.m6WmFocusedTicks
    by_cases hp : probing ≠ 0#64
    · rw [ite_eq_left hp]; decide
    · rw [ite_eq_right hp]; by_cases hs : stable ≠ 0#64
      · rw [ite_eq_left hs]; decide
      · rw [ite_eq_right hs]; decide
  have hme : Spec.Tiers.m6Ensure sw ext = ext := by
    unfold Spec.Tiers.m6Ensure; simp only [h0, ↓reduceIte]
  unfold Spec.Tiers.addTicksExt; rw [hme]
  refine ⟨⟨by rw [List.length_set]; exact hlen, ?_⟩, fun k hk1 hk8 => ?_⟩
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hidx))]; exact h0
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans hk8 (by decide))
    hidx))]
private theorem bb_prop_finish_q {Q : Post [.bool]} {F_cur : List (List Nat)} {h h' : FullHdr} {vs
    vs' : ArrVals} {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 :
    List (BitVec 32)} {res : Bool} {hp : BitVec 64} {ext0 : List (BitVec 64)} {R : Mem 64 → Prop} {m
    : Mem 64} (hQ : ∀ ok h' ext' vs' m', M6Geom hp ext' → M6ExtW2aRel ext0 ext' → BbPropPost F_cur h
    h' vs vs' prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 ok → (Eq (h'.At hp) ⋆ array64 (hp -
    2304#64) ext' ⋆ ArrSet h' bbPropArrs vs' ⋆ R) m' → Q (ok, PUnit.unit) m') (hcfg : h.CfgEq h')
    (hpost : BbPropPost F_cur h h' vs vs' prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 res) (hm :
    (Eq (h'.At hp) ⋆ bbExtInv hp ext0 ⋆ (ArrSet h bbPropArrs vs' ⋆ R)) m) : Q (res, PUnit.unit) m :=
    by
  rw [ArrSet.congr_hdr hcfg] at hm; obtain ⟨ext', hm6', hrel', hm'⟩ := sep_bbExtInv_elim hm
  exact hQ res h' ext' vs' m hm6' hrel' hpost (by fperm hm')

/-! ## 3. Inner Loop & Top-Level WP Proofs -/
private theorem bb_prop_after_step
    {Γ : Env} {Q : Post [.bool]} {X : XPost} {F_cur : List (List Nat)} {h : FullHdr}
    {ext0 : List (BitVec 64)} {vs : ArrVals} {prop_start saved0 max_lvl : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {R : Mem 64 → Prop}
    {hp ticks st_cur prop prop1 off_raw q_b te_b : BitVec 64}
    {vs_b : ArrVals} {mb : Mem 64} {J_out : Cont [.bits 64, .bits 64]}
    (hAddTicks : Γ.Has "kissat_add_ticks" bbAddTicksSpec)
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0) (hOut : ∀ st' m'',
      h.cur_vars.toNat - st'.2.2.1.toNat < h.cur_vars.toNat - prop.toNat →
      BbPropOutInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 hp
        (bbExtInv hp ext0 ⋆ R) st' m'' → J_out (st'.1, st'.2.2.1, PUnit.unit) m'')
    (hprop1 : prop1 = prop + 1#64) (hprop_ge : prop_start ≤ prop.toNat)
    (hBrk : BbPropBrkPost F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0
      hp prop st_cur (bbExtInv hp ext0 ⋆ R) (q_b, te_b, vs_b) mb) : wp Γ Q X
      (Expr.let_ (op2 (.sub i64) (Arg.var q_b) (Arg.var off_raw)) fun p =>
        Expr.let_ (op2 (.add i64) (Arg.var p.1) (Arg.imm 31)) fun p =>
          Expr.let_ (op1 (.sext 32 64) (Arg.imm 5)) fun p_1 =>
            Expr.let_ (op2 (.lshr i64) (Arg.var p.1) (Arg.var p_1.1)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.imm 1) (Arg.var p.1)) fun p =>
                Expr.call (as := [i64, i64]) (bs := []) "kissat_add_ticks"
                  (Arg.var hp, Arg.var p.1, PUnit.unit) fun _ =>
                Expr.group (sig := [[i64]])
                  (fun _Js => Blocks.cons (fun p_ =>
                    Expr.jump J_out (Arg.var p_.1, Arg.var prop1, ())) Blocks.nil)
                  fun Js =>
                  Expr.let_ (op2 (.cmp .ugt i64 .bool (by decide)) (Arg.var ticks) (Arg.var p.1))
                    fun p_2 =>
                    Expr.jnz (Arg.var p_2.1)
                      (Expr.let_ (op2 (.sub i64) (Arg.var ticks) (Arg.var p.1)) fun p =>
                        Expr.jump Js.1 (Arg.var p.1, ()))
                      (Expr.jump Js.1 (Arg.imm 0, ())))
      mb := by
  subst prop1
  rcases hBrk with ⟨hprop_lt_b, hinv_b, hmb⟩
  let R_arr : Mem 64 → Prop :=
    array (t := i8) h.values vs_b.values ⋆ array (t := i32) h.level vs_b.level ⋆
      array (t := i32) h.reason vs_b.reason ⋆ array (t := i32) h.trail vs_b.trail ⋆
      array (t := i32) h.watch_vec vs_b.watch_vec ⋆
      array (t := i32) h.watch_stk vs_b.watch_stk ⋆ R
  have hmb_ext : (Eq (((h.set_trail_end te_b).set_search_ticks st_cur).At hp) ⋆
      bbExtInv hp ext0 ⋆ R_arr) mb := by fperm [R_arr] hmb
  obtain ⟨ext_c, hm6_c, hrel_c, hmb_c⟩ := sep_bbExtInv_elim hmb_ext
  simp only [op1_eq_mk, op2_eq_mk]; c0_hfast_nogrp_nobound
  refine wp_call_of_spec _ _ (hAddTicks _ mb _ X
    ⟨(h.set_trail_end te_b).set_search_ticks st_cur, ext_c, R_arr, hm6_c, by fperm hmb_c,
      fun mt hmt => ?_⟩)
  have hhdr_eq : ∀ t_arg : BitVec 64,
      Spec.Tiers.addTicksHdr ((h.set_trail_end te_b).set_search_ticks st_cur) t_arg =
        (h.set_trail_end te_b).set_search_ticks
          (if h.probing ≠ 0#64 then st_cur else st_cur + t_arg) := fun t_arg => by
    have hpb : ((h.set_trail_end te_b).set_search_ticks st_cur).probing = h.probing := rfl
    unfold Spec.Tiers.addTicksHdr; rw [hpb]; split <;> rfl
  have hext_eq : ∀ t_arg : BitVec 64,
      Spec.Tiers.addTicksExt ((h.set_trail_end te_b).set_search_ticks st_cur).switched
        ((h.set_trail_end te_b).set_search_ticks st_cur).probing
        ((h.set_trail_end te_b).set_search_ticks st_cur).stable ext_c t_arg =
        Spec.Tiers.addTicksExt h.switched h.probing h.stable ext_c t_arg := fun _ => rfl
  dsimp only [Arg.val, Prod.fst] at hmt; rw [hhdr_eq, hext_eq] at hmt
  obtain ⟨t_arg, hhm⟩ : ∃ t_arg : BitVec 64,
      (Eq (((h.set_trail_end te_b).set_search_ticks
          (if h.probing ≠ 0#64 then st_cur else st_cur + t_arg)).At hp) ⋆
        array64 (hp - 2304#64)
          (Spec.Tiers.addTicksExt h.switched h.probing h.stable ext_c t_arg) ⋆ R_arr) mt :=
    ⟨1#64 + (q_b - off_raw + 31#64) >>> BitVec.signExtend 64 5#32, by fperm hmt⟩
  have hmt' := sep_bbExtInv_intro
    (addTicksExt_m6Geom (sw := h.switched) (probing := h.probing) (stable := h.stable)
      (ticks := t_arg) hm6_c)
    (m6ExtW2aRel_trans hrel_c (addTicksExt_w2aRel h.switched h.probing h.stable t_arg ext_c))
    hhm
  refine wp_join_group (ts := [i64]) (fun _ m1 => mt = m1)
    (fun _ xs m1 hm1 => by
      subst hm1; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      have hte_cv_b := BbTrailInv.te_le_cur_vars hinv_b.trail_inv
      have hprop_cv : prop.toNat < h.cur_vars.toNat := Nat.lt_of_lt_of_le hprop_lt_b hte_cv_b
      have hmx := hpre.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
      have hp1 : (prop + 1#64).toNat = prop.toNat + 1 := Lib.BvIndex.bv64_add1_toNat
        (nat_lt_u64_of_lt29 (Nat.lt_of_lt_of_le hprop_cv (Nat.le_trans hpre.hdr_ok.cur_vars_le
          (Nat.le_of_lt hmx))))
      exact hOut (xs.1, if h.probing ≠ 0#64 then st_cur else st_cur + t_arg, prop + 1#64, te_b,
        vs_b) mt (by dsimp only; rw [hp1]; exact nat_sub_lt_sub_succ hprop_cv)
        ⟨hp1.symm ▸ Nat.le_trans hprop_ge (Nat.le_succ _), hp1.symm ▸ Nat.succ_le_of_lt hprop_lt_b,
          hinv_b, by rw [arrSet_bbProp]; fperm [R_arr] hmt'⟩)
    (fun _ hJs => by c0_hfast_nogrp_nobound <;> exact hJs _ mt rfl)
private theorem bb_prop_bin_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {Js : Cont []} {F_cur :
    List (List Nat)} {h : FullHdr} {vs vs_i : ArrVals} {prop_start saved0 max_lvl : Nat} {vals0 :
    List (BitVec 8)} {lvl0 rsns0 trl0 wstk : List (BitVec 32)} {ext0 : List (BitVec 64)} {hp nlits
    prop te_i st_cur ticks : BitVec 64} {lit not_lit ot : BitVec 32} {R : Mem 64 → Prop} {mi : Mem
    64} (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0) (hQ : ∀ ok h'
    ext' vs' m', M6Geom hp ext' → M6ExtW2aRel ext0 ext' → BbPropPost F_cur h h' vs vs' prop_start
    saved0 max_lvl vals0 lvl0 rsns0 trl0 ok → (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet
    h' bbPropArrs vs' ⋆ R) m' → Q (ok, PUnit.unit) m') (hJs : ∀ st m', BbPropBinInv F_cur h vs
    prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 hp prop st_cur lit wstk (bbExtInv hp ext0 ⋆ R)
    st m' → Js () m') (hprop_ge : prop_start ≤ prop.toNat) (hprop_lt_i : prop.toNat < te_i.toNat)
    (hlit_i : vs_i.trail[prop.toNat]?.getD 0#32 = lit) (hnl : not_lit = lit ^^^ 1#32) (hnl_lt :
    not_lit.toNat < 2 * h.cur_vars.toNat) (hot_lt : ot.toNat < 2 * h.cur_vars.toNat) (hent :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [not_lit.toNat, ot.toNat])) (hws_i :
    vs_i.watch_stk = wstk) (hinv_i : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0
    rsns0 trl0 te_i vs_i) (hmi : BbMem hp h te_i st_cur vs_i (bbExtInv hp ext0 ⋆ R) mi) : wp Γ Q X
    (bbPropBinBodySub hp nlits h.values h.level h.reason h.trail (BitVec.setWidth 32 h.cur_level)
    ticks not_lit ot (Js, ())) mi := by
  have hmx := hpre.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre.hdr_ok.cur_vars_le
  have hvals_len : vs_i.values.length = 2 * h.max_vars.toNat := hinv_i.arrs_ok .values (by decide)
  have hlvl_len : vs_i.level.length = h.max_vars.toNat := hinv_i.arrs_ok .level (by decide)
  have hrsns_len : vs_i.reason.length = h.max_vars.toNat := hinv_i.arrs_ok .reason (by decide)
  have htrl_len : vs_i.trail.length = h.max_vars.toNat := hinv_i.arrs_ok .trail (by decide)
  have hot_vals : ot.toNat < vs_i.values.length := hvals_len.symm ▸ nat_lt_two_mul_of_le hot_lt hcv
  unfold bbPropBinBodySub; c0_hfast_nogrp_nobound
  · refine wp_ld8 (by fperm hmi) (bv32_setWidth64_toNat ot) hot_vals ?_; c0_hfast_nogrp_nobound
    · have hov_neg : (BitVec.signExtend 32 (vs_i.values[ot.toNat]?.getD 0#8)).slt 0#32 = true := by
        rw [List.getElem?_eq_getElem hot_vals, Option.getD_some]; exact hc
      let h0 := (h.set_trail_end te_i).set_search_ticks st_cur
      refine wp_st_hdr64 (by decide) (FullHdr.set_confl_lit0_toBytes h0 _) (by fperm hmi)
        fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
      refine wp_st_hdr64 (by decide) (FullHdr.set_confl_lit1_toBytes _ _) hm1
        fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
      refine wp_st_hdr64 (by decide) (FullHdr.set_ant_sz_toBytes _ _) hm2
        fun m3 hm3 => ?_; c0_hfast_nogrp_nobound
      have hhdr_confl :
          (((h0.set_confl_lit0 (BitVec.setWidth 64 not_lit)).set_confl_lit1
            (BitVec.setWidth 64 ot)).set_ant_sz ticks) =
          ((((h.set_trail_end te_i).set_confl_lit0 (BitVec.setWidth 64 not_lit)).set_confl_lit1
            (BitVec.setWidth 64 ot)).set_ant_sz ticks).set_search_ticks st_cur := rfl
      refine bb_prop_finish_q (F_cur := F_cur) (h := h) (vs := vs)
        (prop_start := prop_start) (saved0 := saved0) (max_lvl := max_lvl)
        (vals0 := vals0) (lvl0 := lvl0) (rsns0 := rsns0) (trl0 := trl0)
        (hp := hp) (ext0 := ext0) (R := R) hQ (by rfl)
        (bb_prop_bin_confl (ticks := ticks) (st_cur := st_cur)
          hpre hprop_ge hprop_lt_i hlit_i hnl hnl_lt hot_lt hent hinv_i hov_neg) ?_
      rw [arrSet_bbProp, ← hhdr_confl]; fperm hm3
    · refine wp_join0 (fun m' => ∃ st,
          BbPropBinInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 hp prop st_cur
            lit wstk (bbExtInv hp ext0 ⋆ R) st m')
        (fun _ m' hst => by
          rcases hst with ⟨st, hst⟩; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          exact hJs st m' hst)
        (fun _ hJp => ?_)
      c0_hfast_nogrp_nobound
      · have hov_sext0 : BitVec.signExtend 32 (vs_i.values[ot.toNat]'hot_vals) = 0#32 := by
          assumption
        have hot_0 : vs_i.values[ot.toNat]?.getD 0#8 = 0#8 := by
          rw [List.getElem?_eq_getElem hot_vals, Option.getD_some]
          exact (bv8_sext32_eq0 _).mp hov_sext0
        let h0 := (h.set_trail_end te_i).set_search_ticks st_cur
        refine wp_ld_hdr64 (by decide) (FullHdr.slice_trail_end h0) (by fperm hmi) ?_
        c0_hfast_nogrp_nobound
        refine wp_ld_hdr64 (by decide) (FullHdr.slice_max_vars h0) (by fperm hmi) ?_
        c0_hfast_nogrp_nobound
        · have hte_lt : te_i.toNat < h.max_vars.toNat := hc
          have hot1_vals : (ot.toNat ^^^ 1) < vs_i.values.length :=
            hvals_len.symm ▸ nat_lt_two_mul_of_le (litNeg_lt_two_mul hot_lt) hcv
          have hot_sh : (BitVec.setWidth 64 (ot >>> 1#32)).toNat = ot.toNat / 2 := by
            rw [bv32_setWidth64_toNat]; exact Common.bv32_lshr1_toNat ot
          have hot1_n : (BitVec.setWidth 64 (ot ^^^ 1#32)).toNat = ot.toNat ^^^ 1 := by
            rw [bv32_setWidth64_toNat, bv32_xor1_toNat]
          have hot_div_mx : ot.toNat / 2 < h.max_vars.toNat :=
            Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hot_lt) hcv
          refine wp_st8 (by fperm hmi) (bv32_setWidth64_toNat ot) hot_vals fun m1 hm1 => ?_
          c0_hfast_nogrp_nobound
          refine wp_st8 hm1 hot1_n ((List.length_set ..).symm ▸ hot1_vals) fun m2 hm2 => ?_
          c0_hfast_nogrp_nobound
          refine wp_st32 (by fperm hm2) hot_sh (hlvl_len.symm ▸ hot_div_mx) fun m3 hm3 => ?_
          c0_hfast_nogrp_nobound
          refine wp_st32 (by fperm hm3) hot_sh (hrsns_len.symm ▸ hot_div_mx) fun m4 hm4 => ?_
          c0_hfast_nogrp_nobound
          refine wp_ld_hdr64 (by decide) (FullHdr.slice_trail_end h0) (by fperm hm4) ?_
          c0_hfast_nogrp_nobound
          refine wp_st32 (idx := te_i.toNat) (by fperm hm4) rfl (htrl_len.symm ▸ hte_lt)
            fun m5 hm5 => ?_; c0_hfast_nogrp_nobound
          refine wp_ld_hdr64 (by decide) (FullHdr.slice_trail_end h0) (by fperm hm5) ?_
          c0_hfast_nogrp_nobound
          refine wp_st_hdr64 (by decide) (FullHdr.set_trail_end_toBytes h0 _) (by fperm hm5)
            fun m6 hm6 => ?_; c0_hfast_nogrp_nobound
          have hpush := bb_prop_loopInv_push hpre hinv_i hprop_ge hprop_lt_i hlit_i hnl hot_lt
            hot_0 hte_lt hent
          have hte1 : (te_i + 1#64).toNat = te_i.toNat + 1 :=
            Lib.BvIndex.bv64_add1_toNat (nat_lt_u64_of_lt29 (Nat.lt_trans hte_lt hmx))
          have hhdr_te : h0.set_trail_end (te_i + 1#64) =
              (h.set_trail_end (te_i + 1#64)).set_search_ticks st_cur := rfl
          refine hJp m6 ⟨(te_i + 1#64, _), hte1.symm ▸ Nat.lt_succ_of_lt hprop_lt_i, ?_, hpush,
            hws_i, ?_⟩
          · change (vs_i.trail.set te_i.toNat ot)[prop.toNat]?.getD 0#32 = lit
            rw [List.getElem?_set_ne (Nat.ne_of_gt hprop_lt_i)]; exact hlit_i
          · dsimp only [BbMem, pwLitMask, pwBinFlag]
            rw [← hhdr_te]; fperm hm6
        · exact hJp mi ⟨(te_i, vs_i), hprop_lt_i, hlit_i, hinv_i, hws_i, hmi⟩
      · exact hJp mi ⟨(te_i, vs_i), hprop_lt_i, hlit_i, hinv_i, hws_i, hmi⟩
  · exact hJs (te_i, vs_i) mi ⟨hprop_lt_i, hlit_i, hinv_i, hws_i, hmi⟩
private theorem bb_prop_inner_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {J_out : Cont [.bits 64,
    .bits 64]} {F_cur : List (List Nat)} {h : FullHdr} {vs vs_cur : ArrVals} {prop_start saved0
    max_lvl : Nat} {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {ext0 : List
    (BitVec 64)} {hp ticks st_cur prop prop1 te_cur off end_ : BitVec 64} {stop_early : Bool} {lit
    not_lit : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64} {binBody : Val i32 → Tup Cont [[]] → Expr
    Val Cont [.bool]} (hAddTicks : Γ.Has "kissat_add_ticks" bbAddTicksSpec) (hpre : BbPropPre F_cur
    h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0) (hOut : ∀ st' m'', h.cur_vars.toNat -
    st'.2.2.1.toNat < h.cur_vars.toNat - prop.toNat → BbPropOutInv F_cur h vs prop_start saved0
    max_lvl vals0 lvl0 rsns0 trl0 hp (bbExtInv hp ext0 ⋆ R) st' m'' → J_out (st'.1, st'.2.2.1,
    PUnit.unit) m'') (hprop1 : prop1 = prop + 1#64) (hprop_ge : prop_start ≤ prop.toNat) (hprop_lt :
    prop.toNat < te_cur.toNat) (hlit_eq : vs_cur.trail[prop.toNat]?.getD 0#32 = lit) (hoff_le :
    off.toNat ≤ end_.toNat) (hend_le : end_.toNat ≤ h.wcap.toNat) (hslice0 : BbWatchSliceOk F_cur
    h.cur_vars.toNat vs_cur.watch_stk not_lit.toNat off.toNat (end_.toNat - off.toNat)) (hinv :
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te_cur vs_cur) (hm1 :
    BbMem hp h te_cur st_cur vs_cur (bbExtInv hp ext0 ⋆ R) m1) (hBin : ∀ (ot : Val i32) (Js : Cont
    []) (te_i : BitVec 64) (vs_i : ArrVals) (mi : Mem 64), prop.toNat < te_i.toNat →
    vs_i.trail[prop.toNat]?.getD 0#32 = lit → ot.toNat < 2 * h.cur_vars.toNat → (cnfOfClauses
    F_cur).EntailsClause (cnfClause [not_lit.toNat, ot.toNat]) → vs_i.watch_stk = vs_cur.watch_stk →
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te_i vs_i → BbMem hp h
    te_i st_cur vs_i (bbExtInv hp ext0 ⋆ R) mi → (∀ st m', BbPropBinInv F_cur h vs prop_start saved0
    max_lvl vals0 lvl0 rsns0 trl0 hp prop st_cur lit vs_cur.watch_stk (bbExtInv hp ext0 ⋆ R) st m' →
    Js () m') → wp Γ Q X (binBody ot (Js, ())) mi) : wp Γ Q X (bbPropInnerSlice hp stop_early
    h.watch_stk (J_out, ()) ticks prop1 off end_ binBody) m1 := by
  have hwc := hpre.hdr_ok.wcap_lt; unfold dimacsBound at hwc
  have hws_len' : vs_cur.watch_stk.length = h.wcap.toNat := hinv.arrs_ok .watch_stk (by decide)
  let wstk := vs_cur.watch_stk; unfold bbPropInnerSlice
  refine wp_while_break_state
    (fun b : BbPropBrkSt => (b.1, ()))
    (BbPropBrkPost F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 hp prop st_cur
      (bbExtInv hp ext0 ⋆ R))
    (fun s : BbPropInSt => (s.1, ())) (fun s => end_.toNat - s.1.toNat)
    (BbPropInInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 hp prop off end_
      st_cur lit not_lit wstk (bbExtInv hp ext0 ⋆ R)) ?_ ?_ ?_
  · rintro _ ⟨q_b, te_b, vs_b⟩ mb hBrk
    rw [Blocks.get_here]; exact bb_prop_after_step hAddTicks hpre hOut hprop1 hprop_ge hBrk
  · rintro _ _ ⟨q, te_i, vs_i⟩ mi hB hL
      ⟨hq_ge, hq_le, hprop_lt_i, hlit_i, hws_i, hslice_i, hinv_i, hmi⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    · have hq_lt : q.toNat < end_.toNat := hc
      have hq_lt_cap : q.toNat < h.wcap.toNat := Nat.lt_of_lt_of_le hq_lt hend_le
      have hws_i_len : vs_i.watch_stk.length = h.wcap.toNat := by rw [hws_i]; exact hws_len'
      have hq_ws : q.toNat < vs_i.watch_stk.length := hws_i_len.symm ▸ hq_lt_cap
      have hq1 : (q + 1#64).toNat = q.toNat + 1 :=
        Lib.BvIndex.bv64_add1_toNat (nat_lt_u64_of_lt29 (Nat.lt_trans hq_lt_cap hwc))
      refine wp_ld32 (by fperm hmi) rfl hq_ws ?_; c0_hfast_nogrp_nobound
      · exact hB (q + 1#64, te_i, vs_i) mi ⟨hprop_lt_i, hinv_i, hmi⟩
      · have hqw_large : (vs_i.watch_stk[q.toNat]'hq_ws &&& pwBinFlag) = 0#32 := by assumption
        obtain ⟨h2le, hslice'⟩ := BbWatchSliceOk.step_large hslice_i (Nat.sub_pos_of_lt hq_lt)
          (by rw [← hws_i, List.getElem?_eq_getElem hq_ws]) hqw_large
        have hq2_le : q.toNat + 2 ≤ end_.toNat := nat_add_le_of_le_sub hq_le h2le
        have hq2 : (q + 1#64 + 1#64).toNat = q.toNat + 2 := by
          rw [Lib.BvIndex.bv64_add1_toNat (hq1.symm ▸ Nat.lt_trans
            (Nat.lt_of_le_of_lt (Nat.le_trans hq2_le hend_le) hwc) (by decide)), hq1]
        have hlt_q2 : end_.toNat - (q.toNat + 2) < end_.toNat - q.toNat :=
          Nat.sub_lt_sub_left hq_lt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
        exact hL (q + 1#64 + 1#64, te_i, vs_i) mi (by dsimp only; rw [hq2]; exact hlt_q2)
          ⟨hq2.symm ▸ Nat.le_trans hq_ge (Nat.le_add_right _ 2), hq2.symm ▸ hq2_le,
            hprop_lt_i, hlit_i, hws_i, by rw [hq2]; exact hslice', hinv_i, hmi⟩
      · have hqw_bin : (vs_i.watch_stk[q.toNat]'hq_ws &&& pwBinFlag) ≠ 0#32 := by assumption
        obtain ⟨_, hot_lt, hent, hslice'⟩ := BbWatchSliceOk.step_bin hslice_i
          (Nat.sub_pos_of_lt hq_lt) (by rw [← hws_i, List.getElem?_eq_getElem hq_ws]) hqw_bin
        refine wp_join0 (fun m' => ∃ st_bin,
            BbPropBinInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 hp prop
              st_cur lit wstk (bbExtInv hp ext0 ⋆ R) st_bin m')
          (fun _ m' hbin => by
            rcases hbin with ⟨⟨te', vs'⟩, hplt', hlit', hinv', hws', hm'⟩
            rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            exact hL (q + 1#64, te', vs') m'
              (by dsimp only; rw [hq1]; exact nat_sub_lt_sub_succ hq_lt)
              ⟨hq1.symm ▸ Nat.le_trans hq_ge (Nat.le_succ _), hq1.symm ▸ Nat.succ_le_of_lt hq_lt,
                hplt', hlit', hws', by rw [hq1]; exact hslice', hinv', hm'⟩)
          (fun Js hJs =>
            hBin _ Js te_i vs_i mi hprop_lt_i hlit_i hot_lt hent hws_i hinv_i hmi
              fun st m' hst => hJs m' ⟨st, hst⟩)
    · exact hB (q, te_i, vs_i) mi ⟨hprop_lt_i, hinv_i, hmi⟩
  · intro _ _ _ hL; c0_hfast_nogrp_nobound
    exact hL (off, te_cur, vs_cur) m1
      ⟨Nat.le_refl _, hoff_le, hprop_lt, hlit_eq, rfl, hslice0, hinv, hm1⟩
private theorem bb_prop_prologue_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {h :
    FullHdr} {R_p : Mem 64 → Prop} {m0 : Mem 64} {cont : Val i64 → Val i64 → Val i64 → Val i64 → Val
    i64 → Val i64 → Val i64 → Val i64 → Val i32 → Expr Val Cont [.bool]} (hm : (Eq (h.At hp) ⋆ R_p)
    m0) (hcont : wp Γ Q X (cont (h.cur_vars <<< (1 : Nat)) h.values h.level h.reason h.trail
    h.watch_vec h.watch_stk h.ant_sz (BitVec.setWidth 32 h.cur_level)) m0) : wp Γ Q X
    (bbPropPrologueSub hp cont) m0 := by
  unfold bbPropPrologueSub
  refine wp_ld_hdr64_let (by decide) (FullHdr.slice_cur_vars h) hm ?_; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_values h) hm ?_
  refine wp_ld_hdr64_let (by decide) (FullHdr.slice_level h) hm ?_
  refine wp_ld_hdr64_let (by decide) (FullHdr.slice_reason h) hm ?_
  refine wp_ld_hdr64_let (by decide) (FullHdr.slice_trail h) hm ?_
  refine wp_ld_hdr64_let (by decide) (FullHdr.slice_watch_vec h) hm ?_
  refine wp_ld_hdr64_let (by decide) (FullHdr.slice_watch_stk h) hm ?_
  refine wp_ld_hdr64_let (by decide) (FullHdr.slice_ant_sz h) hm ?_
  refine wp_ld_hdr64_let (by decide) (FullHdr.slice_cur_level h) hm ?_; c0_hfast_nogrp_nobound
  exact hcont
private theorem bb_prop_outer_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {F_cur : List (List Nat)}
    {h : FullHdr} {ext0 : List (BitVec 64)} {vs : ArrVals} {saved0 max_lvl : Nat} {vals0 : List
    (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {hp prop_start : BitVec 64} {R : Mem 64 → Prop}
    {m0 : Mem 64} {inner : Tup Cont [[i64, i64]] → Val i64 → Val i64 → Val i32 → Val i64 → Val i64 →
    Expr Val Cont [.bool]} (hm6_0 : M6Geom hp ext0) (hpre : BbPropPre F_cur h vs prop_start.toNat
    saved0 max_lvl vals0 lvl0 rsns0 trl0) (hm0 : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
    ArrSet h bbPropArrs vs ⋆ R) m0) (hQ : ∀ ok h' ext' vs' m', M6Geom hp ext' → M6ExtW2aRel ext0
    ext' → BbPropPost F_cur h h' vs vs' prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 ok →
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbPropArrs vs' ⋆ R) m' → Q (ok,
    PUnit.unit) m') (hInner : ∀ (J_out : Cont [i64, i64]) (ticks st_cur prop te_cur off end_ :
    BitVec 64) (lit not_lit : BitVec 32) (vs_cur : ArrVals) (m1 : Mem 64), (∀ st' m'',
    h.cur_vars.toNat - st'.2.2.1.toNat < h.cur_vars.toNat - prop.toNat → BbPropOutInv F_cur h vs
    prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 hp (bbExtInv hp ext0 ⋆ R) st' m'' → J_out
    (st'.1, st'.2.2.1, PUnit.unit) m'') → prop_start.toNat ≤ prop.toNat → prop.toNat < te_cur.toNat
    → vs_cur.trail[prop.toNat]?.getD 0#32 = lit → not_lit = lit ^^^ 1#32 → not_lit.toNat < 2 *
    h.cur_vars.toNat → off.toNat ≤ end_.toNat → end_.toNat ≤ h.wcap.toNat → BbWatchSliceOk F_cur
    h.cur_vars.toNat vs_cur.watch_stk not_lit.toNat off.toNat (end_.toNat - off.toNat) →
    BbPropLoopInv F_cur h vs prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 te_cur vs_cur →
    BbMem hp h te_cur st_cur vs_cur (bbExtInv hp ext0 ⋆ R) m1 → wp Γ Q X (inner (J_out, ()) ticks
    (prop + 1#64) not_lit off end_) m1) : wp Γ Q X (bbPropOuterSub hp prop_start h.trail h.watch_vec
    h.ant_sz inner) m0 := by
  have hmx := hpre.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre.hdr_ok.cur_vars_le; unfold bbPropOuterSub
  refine wp_while_state (ts := [i64, i64])
    (fun st : BbPropOutSt => (st.1, st.2.2.1, ()))
    (fun st => h.cur_vars.toNat - st.2.2.1.toNat)
    (BbPropOutInv F_cur h vs prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 hp
      (bbExtInv hp ext0 ⋆ R)) ?_ ?_
  · intro _ hJ; c0_hfast_nogrp_nobound
    have hm0' : (Eq (h.At hp) ⋆ ArrSet h bbPropArrs vs ⋆ bbExtInv hp ext0 ⋆ R) m0 :=
      sep_bbExtInv_intro hm6_0 (m6ExtW2aRel_refl ext0) (by fperm hm0)
    exact hJ (h.ant_sz, h.search_ticks, prop_start, h.trail_end, vs) m0
      ⟨Nat.le_refl _, hpre.prop_le, bb_prop_loopInv_init hpre,
        by have hse : (h.set_trail_end h.trail_end).set_search_ticks h.search_ticks = h := rfl
           rw [hse]; fperm hm0'⟩
  · rintro J_out ⟨ticks, st_cur, prop, te_cur, vs_cur⟩ m1 ⟨hprop_ge, hprop_le, hinv, hm1⟩ hOut
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    have hte_cv := BbTrailInv.te_le_cur_vars hinv.trail_inv
    have htrl_len : vs_cur.trail.length = h.max_vars.toNat := hinv.arrs_ok .trail (by decide)
    have hwv_len : vs_cur.watch_vec.length = 4 * h.max_vars.toNat :=
      hinv.arrs_ok .watch_vec (by decide)
    rw [arrSet_bbProp] at hm1; let h0 := (h.set_trail_end te_cur).set_search_ticks st_cur
    refine wp_ld_hdr64 (by decide) (FullHdr.slice_trail_end h0) (by fperm hm1) ?_
    c0_hfast_nogrp_nobound
    · have hprop_lt : prop.toNat < te_cur.toNat := hc
      have hprop_cv : prop.toNat < h.cur_vars.toNat := Nat.lt_of_lt_of_le hprop_lt hte_cv
      have hprop_trl : prop.toNat < vs_cur.trail.length :=
        htrl_len.symm ▸ Nat.lt_of_lt_of_le hprop_cv hcv
      let lit := vs_cur.trail[prop.toNat]'hprop_trl
      have hlit_eq : vs_cur.trail[prop.toNat]?.getD 0#32 = lit := by
        rw [List.getElem?_eq_getElem hprop_trl, Option.getD_some]
      have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
        rw [← hlit_eq]; exact hinv.trail_inv.trl_lits_lt prop.toNat hprop_lt
      let not_lit := lit ^^^ 1#32
      have hnl_lt : not_lit.toNat < 2 * h.cur_vars.toNat := by
        change (lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat
        rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hlit_lt
      have hnl_wv1 : 2 * not_lit.toNat + 1 < vs_cur.watch_vec.length :=
        hwv_len.symm ▸ nat_mul4_of_lt_mul2 hnl_lt hcv
      have hnl_wv0 : 2 * not_lit.toNat < vs_cur.watch_vec.length := Nat.lt_of_succ_lt hnl_wv1
      have hnl_lt63 : not_lit.toNat < 2 ^ 63 :=
        Nat.lt_trans (nat_lt_two_mul_of_le hnl_lt hcv)
          (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide : 0 < 2)) (by decide))
      have hsh1 : ((BitVec.setWidth 64 not_lit) <<< BitVec.signExtend 64 1#32).toNat =
          2 * not_lit.toNat := bv64_shl1_sext (by rw [bv32_setWidth64_toNat]; exact hnl_lt63)
      have hsh1_add1 : (((BitVec.setWidth 64 not_lit) <<< BitVec.signExtend 64 1#32) + 1#64).toNat =
          2 * not_lit.toNat + 1 := by
        rw [Lib.BvIndex.bv64_add1_toNat (hsh1.symm ▸ Nat.lt_trans
          (Nat.lt_of_lt_of_le hnl_wv1 (hwv_len.symm ▸ Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left
            hmx (by decide : 0 < 4)))) (by decide)), hsh1]
      refine wp_ld32 (by fperm hm1) rfl hprop_trl ?_; c0_hfast_nogrp_nobound
      refine wp_ld32 (by fperm hm1) hsh1 hnl_wv0 ?_; c0_hfast_nogrp_nobound
      refine wp_ld32 (by fperm hm1) hsh1_add1 hnl_wv1 ?_; c0_hfast_nogrp_nobound
      let off := BitVec.setWidth 64 (vs_cur.watch_vec[2 * not_lit.toNat]'hnl_wv0)
      let sz := BitVec.setWidth 64 (vs_cur.watch_vec[2 * not_lit.toNat + 1]'hnl_wv1)
      let end_ := off + sz
      obtain ⟨_, _, hend_nat, hend_le, hslice0, _⟩ :=
        bb_prop_watch_slice (wvec := vs_cur.watch_vec) (wstk := vs_cur.watch_stk) (off := off)
          (sz := sz) (end_ := end_) hpre rfl rfl hnl_lt hnl_wv0 hnl_wv1 rfl rfl rfl
          (hinv := hinv)
      exact hInner J_out ticks st_cur prop te_cur off end_ lit not_lit vs_cur m1 hOut hprop_ge
        hprop_lt hlit_eq rfl hnl_lt (by rw [hend_nat]; exact Nat.le_add_right _ _) hend_le
        hslice0 hinv (by fperm hm1)
    · refine wp_st_hdr64 (by decide) (FullHdr.set_ant_sz_toBytes h0 ticks) (by fperm hm1)
        fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
      have hsc :
          ((((h.set_trail_end te_cur).set_confl_lit0 h.confl_lit0).set_confl_lit1
            h.confl_lit1).set_ant_sz ticks).set_search_ticks st_cur = h0.set_ant_sz ticks := rfl
      refine bb_prop_finish_q (F_cur := F_cur) (h := h) (vs := vs)
        (prop_start := prop_start.toNat) (saved0 := saved0) (max_lvl := max_lvl)
        (vals0 := vals0) (lvl0 := lvl0) (rsns0 := rsns0) (trl0 := trl0)
        (hp := hp) (ext0 := ext0) (R := R) hQ (by rfl)
        (bb_prop_loopInv_to_post (c0 := h.confl_lit0) (c1 := h.confl_lit1)
          (asz := ticks) (st_cur := st_cur) hpre hinv (fun hc => by cases hc)) ?_
      rw [arrSet_bbProp, hsc]; fperm hm2
/-- FrameCalc WP soundness proof for `kissat_backbone_propagate`. -/
public theorem kissat_backbone_propagate_wp (Γ : Env) (hAddTicks : Γ.Has "kissat_add_ticks"
    bbAddTicksSpec) : ∀ a m Q X, backbonePropagateSpec a m Q X → Func.wp Γ
    kissat_backbone_propagate_body a m Q X := by
  rintro ⟨hp, prop_start, stop_early, ⟨⟩⟩ m0 Q X
    ⟨F_cur, h, ext0, vs, saved0, max_lvl, vals0, lvl0, rsns0, trl0, R, hm6_0, hpre, hm0, hQ⟩
  have hmHdr : (Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext0 ⋆ ArrSet h bbPropArrs vs ⋆ R)) m0 := by
    fperm hm0
  unfold Func.wp; rw [bbPropPrologueSub_eq]
  refine bb_prop_prologue_wp hmHdr ?_
  change wp Γ Q X (bbPropOuterFull hp prop_start stop_early (h.cur_vars <<< (1 : Nat))
    h.values h.level h.reason h.trail h.watch_vec h.watch_stk h.ant_sz
    (BitVec.setWidth 32 h.cur_level)) m0
  rw [bbPropOuterSub_eq]
  refine bb_prop_outer_wp hm6_0 hpre hm0 hQ fun J_out ticks st_cur prop te_cur off end_ lit not_lit
      vs_cur m1 hOut hprop_ge hprop_lt hlit_eq hnl hnl_lt hoff_le hend_le hslice0 hinv hm1 => ?_
  change wp Γ Q X (bbPropInnerSub hp stop_early (h.cur_vars <<< (1 : Nat)) h.values h.level
    h.reason h.trail h.watch_stk (BitVec.setWidth 32 h.cur_level) (J_out, ()) ticks
    (prop + 1#64) not_lit off end_) m1
  rw [bbPropInnerSlice_eq]
  exact bb_prop_inner_wp hAddTicks hpre hOut rfl hprop_ge hprop_lt hlit_eq hoff_le hend_le
    hslice0 hinv hm1 fun ot Js te_i vs_i mi hplt hlit' hot_lt hent hws' hinv' hmi' hJs =>
    bb_prop_bin_body_wp hpre hQ hJs hprop_ge hplt hlit' hnl hnl_lt hot_lt hent hws' hinv' hmi'

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
