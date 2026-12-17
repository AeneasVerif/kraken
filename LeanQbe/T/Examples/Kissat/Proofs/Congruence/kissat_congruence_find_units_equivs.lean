/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FindUnitsHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Proof of `kissat_congruence_find_units_equivs`
(`Proofs.Congruence.kissat_congruence_find_units_equivs`)

Certifies `Src.Congruence.kissat_congruence_find_units_equivs` against canonical
`Spec.Congruence.congFindUnitsEquivsSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem wp_bind_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {P : α → Prop} {a : α}
    (hstep : ∀ k, P k → wp Γ Q X (f k) m) (ha : P a) : wp Γ Q X (f a) m :=
  hstep a ha

private c0_subexpr_slice! fuePrologueSlice from kissat_congruence_find_units_equivs_body at []
  cut [kAfter at [to_loop]]
private c0_subexpr fueAfterPrologue from kissat_congruence_find_units_equivs_body at [to_loop]
private c0_subexpr fuePass2Expr from fueAfterPrologue at [body 0, body 0]
private c0_subexpr_slice! fuePass2Slice from fuePass2Expr at [] cut [kMark at [to_loop 2]]
private c0_subexpr fuePass2MarkExpr from fuePass2Expr at [to_loop 2]
private c0_subexpr_slice! fuePass2MarkSlice from fuePass2MarkExpr at [] cut [kSce at [to_loop 2]]
private c0_subexpr fuePass2SceProj from fuePass2MarkExpr at [to_loop 2]
private c0_subexpr_slice! fuePass2SceSlice from fuePass2SceProj at [] cut [kC2 at [to_loop 2]]
private c0_subexpr fuePass2ClearProj from fuePass2SceProj at [to_loop 2]
private c0_subexpr fuePass1BodyExpr from fueAfterPrologue at [body 0, entry]
private c0_subexpr_slice! fuePass1BodySlice from fuePass1BodyExpr at [] cut [kSgn at [to_loop]]
private c0_subexpr fuePass1SgnExpr from fuePass1BodyExpr at [to_loop]
private c0_subexpr_slice! fuePass1SgnSlice from fuePass1SgnExpr at []
  cut [kM1 at [body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group]]
private c0_subexpr fuePass1MarkProj from fuePass1SgnExpr at
  [body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group]

/-! ## Private Framing, Arithmetic & Watch-Slice Step Micro-Kit -/

private def FueStPost (hp : BitVec 64) (g_len ctrl_off ht_off ht_sz : Nat)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : Tup Val [] → Mem 64 → Prop :=
  fun _ mst => ∃ hst vst,
    FueState g_len ctrl_off ht_off ht_sz F0 F_cur h hst vs0 vst ∧
    (Eq (hst.At hp) ⋆ ArrSet hst congFindUnitsArrs vst ⋆ R) mst

private def FueVarInv (hp : BitVec 64) (g_len ctrl_off ht_off ht_sz : Nat)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : Tup Val [i64] → Mem 64 → Prop :=
  fun xs mv => ∃ hv vv,
    FueState g_len ctrl_off ht_off ht_sz F0 F_cur h hv vs0 vv ∧
    xs.1.toNat ≤ hv.cur_vars.toNat ∧
    (Eq (hv.At hp) ⋆ ArrSet hv congFindUnitsArrs vv ⋆ R) mv

private def FueQOk (hp : BitVec 64) (g_len ctrl_off ht_off ht_sz : Nat)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    FueState g_len ctrl_off ht_off ht_sz F0 F_cur h h' vs0 vs' →
    (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
    (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' → Q (r, ()) m'

private theorem fue_to_fv {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h0.flags vs.flags ⋆ array (t := i8) h0.values vs.values ⋆
      ArrSet h0 (congFindUnitsArrs.filter (· ∉ fueFvTags)) vs) ⋆ R) m := by
  rwa [← ArrSet.congr_hdr hcfg, fue_carve_fv] at hm

private theorem fue_of_fv {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h0.flags vs.flags ⋆
      array (t := i8) h0.values vs.values ⋆
      ArrSet h0 (congFindUnitsArrs.filter (· ∉ fueFvTags)) vs) ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs vs ⋆ R) m := by
  rwa [← fue_carve_fv, ArrSet.congr_hdr hcfg] at hm

private theorem fue_to_watch {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ fue_watch_mem h0 vs vs.lit_mark vs.tmp_lits ⋆ R) m := by
  unfold fue_watch_mem; rwa [← ArrSet.congr_hdr hcfg, fue_carve_watch] at hm

private theorem fue_of_watch {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ fue_watch_mem h0 vs vs.lit_mark vs.tmp_lits ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs vs ⋆ R) m := by
  unfold fue_watch_mem at hm; rwa [← fue_carve_watch, ArrSet.congr_hdr hcfg] at hm

private theorem fue_pack_watch {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {lm' : List (BitVec 8)} {tmp' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ fue_watch_mem h0 vs lm' tmp' ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h congFindUnitsArrs
      ((vs.set .lit_mark lm').set .tmp_lits tmp') ⋆ R) m := by
  unfold fue_watch_mem at hm; rwa [← ArrSet.congr_hdr hcfg, ← fue_merge_watch]

private theorem fue_state_bounds {g_len ctrl_off ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h vs0 vs) :
    h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.max_vars.toNat < 2 * dimacsBound ∧
    h.cur_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound :=
  ⟨hst.coreSt.core.bounds.cur_vars_le, hst.coreSt.core.bounds.max_vars_lt,
    Nat.lt_of_le_of_lt hst.coreSt.core.bounds.cur_vars_le hst.coreSt.core.bounds.max_vars_lt,
    hst.coreSt.core.bounds.wcap_lt⟩

private theorem fue_lt_2dimacs {a b c : Nat}
    (h1 : a < b) (h2 : b ≤ c) (h3 : c < 2 * dimacsBound) : a < 2 * dimacsBound :=
  Nat.lt_trans (Nat.lt_of_lt_of_le h1 h2) h3

private theorem fue_sub_add_lt {a d c : Nat} (ha : a < c) (hd : 0 < d) : c - (a + d) < c - a := by
  rw [Nat.sub_add_eq]; exact Nat.sub_lt (Nat.sub_pos_of_lt ha) hd

private theorem fue_bv64_add1 {x : BitVec 64} (hx : x.toNat < 2 * dimacsBound) :
    (x + 1#64).toNat = x.toNat + 1 :=
  Common.bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hx 1) (by decide))

private theorem fue_bv64_add2 {x : BitVec 64} (hx : x.toNat < 2 * dimacsBound) :
    (x + 2#64).toNat = x.toNat + 2 :=
  Common.bv64_add2_toNat (Nat.lt_trans (Nat.add_lt_add_right hx 2) (by decide))

private theorem fue_dec1 {x : BitVec 64} {lim : Nat}
    (hx : x.toNat < lim) (hd : x.toNat < 2 * dimacsBound) :
    lim - (x + 1#64).toNat < lim - x.toNat := by
  rw [fue_bv64_add1 hd]; exact fue_sub_add_lt hx Nat.zero_lt_one

private theorem fue_dec2 {x : BitVec 64} {lim cap : Nat}
    (hx : x.toNat < lim) (hb : lim ≤ cap) (hc : cap < 2 * dimacsBound) :
    lim - (x + 2#64).toNat < lim - x.toNat := by
  rw [fue_bv64_add2 (fue_lt_2dimacs hx hb hc)]; exact fue_sub_add_lt hx Nat.zero_lt_two

private theorem fue_slice_entry_ok {F_cur : List (List Nat)} {cv alen lit off sz : Nat}
    {ar wstk : List (BitVec 32)} {off_bv : BitVec 64} (hoff : off_bv.toNat = off)
    (hsl : DenseWatchSliceOk F_cur cv alen ar wstk lit off sz) :
    off ≤ off_bv.toNat ∧ off_bv.toNat ≤ off + sz ∧
    DenseWatchSliceOk F_cur cv alen ar wstk lit off_bv.toNat (off + sz - off_bv.toNat) := by
  rw [hoff, Nat.add_sub_cancel_left]; exact ⟨Nat.le_refl off, Nat.le_add_right off sz, hsl⟩

private theorem fue_exit_eq_le {p : BitVec 64} {lim end_ : Nat}
    (hhi : p.toNat ≤ end_) (hend : lim = end_) (hle : lim ≤ p.toNat) : p.toNat = end_ :=
  Nat.le_antisymm hhi (hend ▸ hle)

private theorem fue_wstk_inb {p : BitVec 64} {end_ wcap : Nat} {wstk : List (BitVec 32)}
    (hp_lt : p.toNat < end_) (hb : end_ ≤ wcap) (hwl : wstk.length = wcap) :
    p.toNat < wstk.length :=
  hwl.symm ▸ Nat.lt_of_lt_of_le hp_lt hb

private theorem fue_occ_step {F_cur : List (List Nat)} {cv alen wcap lit off sz : Nat}
    {ar wstk : List (BitVec 32)} {p : BitVec 64}
    (hp_lt : p.toNat < off + sz) (hb : off + sz ≤ wcap) (hwc : wcap < 2 * dimacsBound)
    (hwl : wstk.length = wcap) (hlo : off ≤ p.toNat)
    (hsl : DenseWatchSliceOk F_cur cv alen ar wstk lit p.toNat (off + sz - p.toNat))
    (hz : ∀ h : p.toNat < wstk.length, (wstk[p.toNat]'h &&& 0x80000000#32) = 0#32) :
    (p + 2#64).toNat = p.toNat + 2 ∧
    off ≤ (p + 2#64).toNat ∧ (p + 2#64).toNat ≤ off + sz ∧ p.toNat ≤ (p + 2#64).toNat ∧
    DenseWatchSliceOk F_cur cv alen ar wstk lit (p + 2#64).toNat (off + sz - (p + 2#64).toNat) ∧
    ((wstk[p.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32) ∧
    ((wstk[p.toNat + 1]?.getD 0#32 &&& 0x80000000#32) = 0#32) := by
  have hp2 : (p + 2#64).toNat = p.toNat + 2 := fue_bv64_add2 (fue_lt_2dimacs hp_lt hb hwc)
  obtain ⟨hi_len, _, hstep_o⟩ := fue_denseSlice_step hp_lt hb hwl hsl
  obtain ⟨hle2, hms1, hsl_r⟩ := hstep_o (hz hi_len)
  have hms0 : (wstk[p.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
    rw [List.getElem?_eq_getElem hi_len, Option.getD_some]; exact hz hi_len
  refine ⟨hp2, ?_, ?_, ?_, ?_, hms0, hms1⟩
  · rw [hp2]; exact Nat.le_trans hlo (Nat.le_add_right _ 2)
  · rw [hp2]; exact hle2
  · rw [hp2]; exact Nat.le_add_right _ 2
  · rw [hp2]; exact hsl_r

private theorem fue_bin_step {F_cur : List (List Nat)} {cv alen wcap lit off sz : Nat}
    {ar wstk : List (BitVec 32)} {p : BitVec 64}
    (hp_lt : p.toNat < off + sz) (hb : off + sz ≤ wcap) (hwc : wcap < 2 * dimacsBound)
    (hwl : wstk.length = wcap) (hlo : off ≤ p.toNat)
    (hsl : DenseWatchSliceOk F_cur cv alen ar wstk lit p.toNat (off + sz - p.toNat))
    (hnz : ∀ h : p.toNat < wstk.length, (wstk[p.toNat]'h &&& 0x80000000#32) ≠ 0#32) :
    ∃ hi_len : p.toNat < wstk.length,
      (p + 1#64).toNat = p.toNat + 1 ∧
      off + sz - (p + 1#64).toNat < off + sz - p.toNat ∧
      off ≤ (p + 1#64).toNat ∧ (p + 1#64).toNat ≤ off + sz ∧
      (wstk[p.toNat]'hi_len &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit, (wstk[p.toNat]'hi_len &&& 0x7FFFFFFF#32).toNat]) ∧
      DenseWatchSliceOk F_cur cv alen ar wstk lit (p + 1#64).toNat
        (off + sz - (p + 1#64).toNat) := by
  have hd : p.toNat < 2 * dimacsBound := fue_lt_2dimacs hp_lt hb hwc
  have hp1 : (p + 1#64).toNat = p.toNat + 1 := fue_bv64_add1 hd
  obtain ⟨hi_len, hstep_b, _⟩ := fue_denseSlice_step hp_lt hb hwl hsl
  obtain ⟨hot_lt, hent_b, hsl_r⟩ := hstep_b (hnz hi_len)
  refine ⟨hi_len, hp1, fue_dec1 hp_lt hd, ?_, ?_, hot_lt, hent_b, ?_⟩
  · rw [hp1]; exact Nat.le_trans hlo (Nat.le_succ _)
  · rw [hp1]; exact Nat.succ_le_of_lt hp_lt
  · rw [hp1]; exact hsl_r

private theorem fue_ot_step_bounds {w : BitVec 32} {nlits : BitVec 64} {cv mv : Nat}
    {lm : List (BitVec 8)} (hot_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hnl : nlits.toNat = 2 * cv) (hcv_le : cv ≤ mv) (hmv : mv < 2 * dimacsBound)
    (hlm : lm.length = 2 * mv) :
    (w &&& 0x7FFFFFFF#32).toNat = w.toNat % 2 ^ 31 ∧
    (w &&& 0x7FFFFFFF#32).toNat < nlits.toNat ∧
    w.toNat % 2 ^ 31 < nlits.toNat ∧
    (w.toNat % 2 ^ 31) / 2 < 2 ^ 64 ∧ (1 : Nat) < 2 ^ 64 ∧
    w.toNat % 2 ^ 31 < lm.length ∧
    ((w &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat < 2 * mv ∧
    ((w &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat < lm.length ∧
    (w.toNat % 2 ^ 31 ^^^ 1) < lm.length := by
  have hmod : (w &&& 0x7FFFFFFF#32).toNat = w.toNat % 2 ^ 31 := by
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2le : 2 * cv ≤ 2 * mv := Nat.mul_le_mul_left 2 hcv_le
  have h1 : (w &&& 0x7FFFFFFF#32).toNat < 2 * mv := Nat.lt_of_lt_of_le hot_lt h2le
  have h2mv64 : 2 * mv < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv Nat.zero_lt_two) (by decide)
  have hlt_nl : (w &&& 0x7FFFFFFF#32).toNat < nlits.toNat := hnl.symm ▸ hot_lt
  have hx2 : ((w &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat < 2 * mv :=
    Nat.lt_of_lt_of_le (Common.bv32_xor1_lt hot_lt) h2le
  have hxl : ((w &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat < lm.length := hlm ▸ hx2
  have hxor_mod : ((w &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat = w.toNat % 2 ^ 31 ^^^ 1 := by
    rw [Common.bv32_xor1_toNat, hmod]
  exact ⟨hmod, hlt_nl, hmod ▸ hlt_nl,
    Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (Nat.lt_trans (hmod ▸ h1) h2mv64),
    by decide, hmod ▸ (hlm ▸ h1), hx2, hxl, hxor_mod ▸ hxl⟩

private theorem fue_lm_nz_of_sw32_ne0 {lm : List (BitVec 8)} {idx : Nat}
    (hlt : idx < lm.length) (hne : (lm[idx]'hlt).setWidth 32 ≠ 0#32) :
    lm[idx]?.getD 0#8 ≠ 0#8 := by
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]; intro hz; exact hne (by rw [hz]; rfl)

private theorem fue_lm_nz_of_sw32_eq1 {lm : List (BitVec 8)} {idx : Nat}
    (hlt : idx < lm.length) (heq : (lm[idx]'hlt).setWidth 32 = 1#32) :
    lm[idx]?.getD 0#8 ≠ 0#8 :=
  fue_lm_nz_of_sw32_ne0 hlt (heq ▸ by decide)

private theorem fue_four_mul (n : Nat) : 4 * n = 2 * (2 * n) := Nat.mul_assoc 2 2 n

private theorem fue_odd_lt_2cv {v cv : Nat} (hv : v < cv) : 2 * v + 1 < 2 * cv := by
  have h1 : 2 * v + 2 ≤ 2 * cv := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hv)
  exact Nat.lt_of_succ_le h1

private theorem fue_wvec_idx_bounds {l cv mv wv_len : Nat}
    (hl : l < 2 * cv) (hcv : cv ≤ mv) (hwv : wv_len = 4 * mv) :
    2 * l < wv_len ∧ 2 * l + 1 < wv_len := by
  have hl_mv : l + 1 ≤ 2 * mv :=
    Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv))
  have h4 : 2 * l + 2 ≤ wv_len := by
    rw [hwv, fue_four_mul mv, show 2 * l + 2 = 2 * (l + 1) from (Nat.mul_succ 2 l).symm]
    exact Nat.mul_le_mul_left 2 hl_mv
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.zero_lt_two) h4, Nat.lt_of_succ_le h4⟩

private theorem fue_u32_sum_lt64 (a b : BitVec 32) : a.toNat + b.toNat < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide)

private theorem fue_wvec_end {wvec : List (BitVec 32)} {l i0 i1 : Nat}
    (h0 : i0 = 2 * l) (h1 : i1 = 2 * l + 1) (hlt0 : i0 < wvec.length) (hlt1 : i1 < wvec.length) :
    (BitVec.setWidth 64 (wvec[i0]'hlt0) + BitVec.setWidth 64 (wvec[i1]'hlt1)).toNat =
      watchOff wvec l + watchSize wvec l := by
  rw [Common.bv32_set64_sum_toNat (fue_u32_sum_lt64 _ _)]; exact fue_wvec_add_toNat h0 h1 hlt0 hlt1

private theorem fue_var_step_props {g_len ctrl_off ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals} {v : BitVec 64}
    (hst : FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 h vs0 vs)
    (hv0 : v.toNat < h0.cur_vars.toNat) :
    v.toNat < h.cur_vars.toNat ∧
    h0.cur_vars.toNat - (v + 1#64).toNat < h0.cur_vars.toNat - v.toNat ∧
    (∀ {hc : FullHdr} {vc : ArrVals},
      FueState g_len ctrl_off ht_off ht_sz F0 F_cur h0 hc vs0 vc →
      (v + 1#64).toNat ≤ hc.cur_vars.toNat) ∧
    v.toNat < vs.flags.length ∧
    (v <<< (1 : Nat)) = BitVec.ofNat 64 (2 * v.toNat) ∧
    2 * v.toNat < vs.values.length ∧
    (v <<< (1 : Nat)).toNat < vs.values.length ∧
    (v <<< 1#64).toNat < vs.values.length ∧
    (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := by
  obtain ⟨hcv_le, hmv_lt, hcv_dim, _⟩ := fue_state_bounds hst
  have hv_lt : v.toNat < h.cur_vars.toNat := by rw [hst.coreSt.hdr.cur_vars]; exact hv0
  have hv_mv : v.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hv_lt hcv_le
  have hv_dim : v.toNat < 2 * dimacsBound := Nat.lt_trans hv_mv hmv_lt
  have hv1 : (v + 1#64).toNat = v.toNat + 1 := fue_bv64_add1 hv_dim
  have hv_shl : (v <<< (1 : Nat)).toNat = 2 * v.toNat :=
    Common.bv64_shl1_lt63_toNat (Nat.lt_trans hv_dim (by decide))
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hst.coreSt.arr_lens .values (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hst.coreSt.arr_lens .flags (by decide)
  have h2v_val : 2 * v.toNat < vs.values.length :=
    hval_len.symm ▸ Nat.mul_lt_mul_of_pos_left hv_mv Nat.zero_lt_two
  have hval_bd : (v <<< (1 : Nat)).toNat < vs.values.length := hv_shl.symm ▸ h2v_val
  have hcv0_dim : h0.cur_vars.toNat < 2 * dimacsBound := hst.coreSt.hdr.cur_vars ▸ hcv_dim
  exact ⟨hv_lt, fue_dec1 hv0 hv_dim,
    fun hstc => by rw [hv1, hstc.coreSt.hdr.cur_vars]; exact Nat.succ_le_of_lt hv0,
    hfl_len.symm ▸ hv_mv,
    fue_bv64_shl1_nat_eq (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv_dim Nat.zero_lt_two)
      (by decide)),
    h2v_val, hval_bd, hval_bd,
    by rw [Common.bv64_shl1_lt63_toNat (Nat.lt_trans hcv0_dim (by decide)),
         hst.coreSt.hdr.cur_vars]⟩

private theorem fue_sgn_lit_props {v1 sgn : BitVec 64} {cv : Nat}
    (hv1 : v1.toNat < cv) (hcv : cv < 2 * dimacsBound) (hsgn : sgn.toNat < 2) :
    (sgn + 1#64).toNat ≤ 2 ∧ 2 - (sgn + 1#64).toNat < 2 - sgn.toNat ∧
    ((v1 <<< (1 : Nat)) ||| sgn).toNat = 2 * v1.toNat + sgn.toNat ∧
    (((v1 <<< (1 : Nat)) ||| sgn).setWidth 32).toNat = 2 * v1.toNat + sgn.toNat ∧
    (((v1 <<< (1 : Nat)) ||| sgn).setWidth 32).toNat < 2 * cv := by
  have hv_dim : v1.toNat < 2 * dimacsBound := Nat.lt_trans hv1 hcv
  have hs_dim : sgn.toNat < 2 * dimacsBound := Nat.lt_trans hsgn (by decide)
  have hs1 : (sgn + 1#64).toNat = sgn.toNat + 1 := fue_bv64_add1 hs_dim
  have hor : ((v1 <<< (1 : Nat)) ||| sgn).toNat = 2 * v1.toNat + sgn.toNat := by
    rw [BitVec.toNat_or, Common.bv64_shl1_lt63_toNat (Nat.lt_trans hv_dim (by decide))]
    exact fue_two_mul_or_bit v1.toNat sgn.toNat hsgn
  have hlt2cv : 2 * v1.toNat + sgn.toNat < 2 * cv :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsgn (2 * v1.toNat))
      (Nat.mul_succ 2 v1.toNat ▸ Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hv1))
  have hsw : (((v1 <<< (1 : Nat)) ||| sgn).setWidth 32).toNat = 2 * v1.toNat + sgn.toNat := by
    rw [Common.bv64_setWidth32_toNat (by
      rw [hor]; exact Nat.lt_trans hlt2cv
        (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hcv Nat.zero_lt_two) (by decide))), hor]
  exact ⟨hs1 ▸ Nat.succ_le_of_lt hsgn, fue_dec1 hsgn hs_dim, hor, hsw, hsw ▸ hlt2cv⟩

private theorem fue_lit_shl_eq (lit : BitVec 32) :
    (lit.setWidth 64 <<< (1 : Nat)) = BitVec.ofNat 64 (2 * lit.toNat) :=
  fue_bv64_shl1_nat_eq (by
    rw [Common.bv32_setWidth64_toNat]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left lit.isLt Nat.zero_lt_two) (by decide))

private theorem fue_even_lit_wvec_props {v2 : BitVec 64} {cv mv wv_len : Nat}
    (hv2 : v2.toNat < cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) (hwv : wv_len = 4 * mv) :
    let lit2 := (BitVec.ofNat 64 (2 * v2.toNat)).setWidth 32
    lit2.toNat = 2 * v2.toNat ∧ lit2.toNat < 2 * cv ∧
    (lit2 ^^^ 1#32).toNat = 2 * v2.toNat + 1 ∧ (lit2 ^^^ 1#32).toNat < 2 * cv ∧
    (lit2.setWidth 64 <<< (1 : Nat)) = BitVec.ofNat 64 (2 * lit2.toNat) ∧
    (lit2.setWidth 64 <<< 1#64).toNat < wv_len ∧
    ((lit2.setWidth 64 <<< 1#64) + 1#64).toNat < wv_len ∧
    4 * v2.toNat < wv_len ∧ 4 * v2.toNat + 1 < wv_len ∧
    2 * (lit2 ^^^ 1#32).toNat < wv_len ∧ 2 * (lit2 ^^^ 1#32).toNat + 1 < wv_len := by
  intro lit2
  have hv_dim : v2.toNat < 2 * dimacsBound := fue_lt_2dimacs hv2 hcv hmv
  have h2v32 : 2 * v2.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv_dim Nat.zero_lt_two) (by decide)
  have h2v64 : 2 * v2.toNat < 2 ^ 64 := Nat.lt_trans h2v32 (by decide)
  have hlit_nat : lit2.toNat = 2 * v2.toNat := by
    dsimp only [lit2]
    rw [Common.bv64_setWidth32_toNat (by rw [Common.bv64_ofNat_toNat h2v64]; exact h2v32),
      Common.bv64_ofNat_toNat h2v64]
  have hlit_lt : lit2.toNat < 2 * cv :=
    hlit_nat ▸ Nat.mul_lt_mul_of_pos_left hv2 Nat.zero_lt_two
  have hnlit_nat : (lit2 ^^^ 1#32).toNat = 2 * v2.toNat + 1 := by
    rw [Common.bv32_xor1_toNat, hlit_nat, fue_two_mul_xor_one]
  have hnlit_lt : (lit2 ^^^ 1#32).toNat < 2 * cv := hnlit_nat ▸ fue_odd_lt_2cv hv2
  obtain ⟨hw0, hw1⟩ := fue_wvec_idx_bounds (hlit_nat ▸ hlit_lt) hcv hwv
  have hw4_0 : 4 * v2.toNat < wv_len := (fue_four_mul v2.toNat).symm ▸ hw0
  have hw4_1 : 4 * v2.toNat + 1 < wv_len := by rw [fue_four_mul]; exact hw1
  have hshl0 : (lit2.setWidth 64 <<< 1#64).toNat = 4 * v2.toNat := by
    rw [Common.bv64_shl1_bv_lt63_toNat
      (by rw [Common.bv32_setWidth64_toNat]; exact Nat.lt_trans lit2.isLt (by decide)),
      Common.bv32_setWidth64_toNat, hlit_nat, ← fue_four_mul]
  have hshl1 : ((lit2.setWidth 64 <<< 1#64) + 1#64).toNat = 4 * v2.toNat + 1 := by
    rw [Common.bv64_shl1_add1_toNat (by
      rw [Common.bv32_setWidth64_toNat]; exact Nat.lt_trans
        (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lit2.isLt Nat.zero_lt_two) 1)
        (by decide)),
      Common.bv32_setWidth64_toNat, hlit_nat, ← fue_four_mul]
  obtain ⟨hw2, hw3⟩ := fue_wvec_idx_bounds (hnlit_nat ▸ hnlit_lt) hcv hwv
  exact ⟨hlit_nat, hlit_lt, hnlit_nat, hnlit_lt, fue_lit_shl_eq lit2,
    hshl0 ▸ hw4_0, hshl1 ▸ hw4_1, hw4_0, hw4_1, hnlit_nat.symm ▸ hw2,
    by rw [hnlit_nat]; exact hw3⟩

private theorem fue_sort_u32_tmp_ok {F_cur : List (List Nat)} {cv v2 n : Nat}
    {tmp tmp' : List (BitVec 32)} (hn_le : n ≤ tmp.length)
    (hperm : List.Perm (tmp'.take n) (tmp.take n))
    (hold : ∀ k < n, (tmp[k]?.getD 0#32).toNat < 2 * cv ∧
      LitEquiv (cnfOfClauses F_cur) (2 * v2) (tmp[k]?.getD 0#32).toNat) :
    ∀ k < n, (tmp'[k]?.getD 0#32).toNat < 2 * cv ∧
      LitEquiv (cnfOfClauses F_cur) (2 * v2) (tmp'[k]?.getD 0#32).toNat := by
  have htl : (tmp.take n).length = n := List.length_take_of_le hn_le
  have htl' : (tmp'.take n).length = n := hperm.length_eq.trans htl
  intro k hk
  have hk_take : k < (tmp'.take n).length := htl'.symm ▸ hk
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mp (List.getElem_mem hk_take))
  have hj_n : j < n := htl ▸ hj
  have hk_len : k < tmp'.length :=
    Nat.lt_of_lt_of_le (List.length_take .. ▸ hk_take) (Nat.min_le_right n tmp'.length)
  have hj_len : j < tmp.length := Nat.lt_of_lt_of_le hj_n hn_le
  rw [List.getElem_take, List.getElem_take] at heq
  have heq' : tmp'[k]? = tmp[j]? := by
    rw [List.getElem?_eq_getElem hk_len, List.getElem?_eq_getElem hj_len, heq]
  rw [heq']; exact hold j hj_n

/-! ## Sub-Expression WP Lemmas -/

private theorem fue_p2_clear_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp2p : FullHdr} {vs0 vp2p : ArrVals} {v2 mcnt : BitVec 64}
    {off0 sz0 : Nat} {nlits_bv off0_bv end0_bv : BitVec 64} {lit2_bv : BitVec 32}
    {lm_s : List (BitVec 8)} {tmp_s : List (BitVec 32)} {R : Mem 64 → Prop} {ms : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jc_p2 : Cont [i64, i64]}
    (hQ : FueQOk hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R Q)
    (hJc_p2 : ∀ xs m, FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R () m →
      Jc_p2 xs m)
    (hst2p : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2p vs0 vp2p)
    (hcfg2 : h.CfgEq hp2p)
    (hlit2_bv : lit2_bv.toNat = 2 * v2.toNat) (hlit2_lt : 2 * v2.toNat < 2 * hp2p.cur_vars.toNat)
    (hoff0_bv : off0_bv.toNat = off0) (hend0_bv : end0_bv.toNat = off0 + sz0)
    (hnlits_bv : nlits_bv.toNat = 2 * hp2p.cur_vars.toNat)
    (hb2_0 : off0 + sz0 ≤ hp2p.wcap.toNat)
    (hsl2_0 : DenseWatchSliceOk F_cur hp2p.cur_vars.toNat hp2p.arena_len.toNat
      vp2p.arena vp2p.watch_stk (2 * v2.toNat) off0 sz0)
    (hlms : lm_s.length = 2 * hp2p.max_vars.toNat) (htmps : tmp_s.length = hp2p.max_vars.toNat)
    (hmc_le : mcnt.toNat ≤ hp2p.cur_vars.toNat)
    (hpref_s : FueMarkPrefix vp2p.watch_stk off0 (off0 + sz0) hp2p.max_vars.toNat
      hp2p.cur_vars.toNat (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm_s)
    (htmp_eq : ∀ k < mcnt.toNat, (tmp_s[k]?.getD 0#32).toNat < 2 * hp2p.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat) (tmp_s[k]?.getD 0#32).toNat)
    (hms : (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm_s tmp_s ⋆ R) ms) :
    wp Γ Q X (fuePass2ClearProj hp ctrl_off h.cur_vars nlits_bv h.watch_stk h.lit_mark h.tmp_lits
      v2 lit2_bv off0_bv end0_bv (Jc_p2, ()) mcnt) ms := by
  obtain ⟨hcv2_le, hmx2, _, hwc2⟩ := fue_state_bounds hst2p
  have hws_len : vp2p.watch_stk.length = hp2p.wcap.toNat :=
    hst2p.coreSt.arr_lens .watch_stk (by decide)
  unfold fuePass2ClearProj
  refine wp_loop_inv (FueC2Inv hp F_cur h hp2p vp2p v2 off0 sz0 tmp_s R)
    (fun xs _ => off0 + sz0 - xs.1.toNat) ?_ ?_
  · intro Jc2 hJc2
    obtain ⟨hlo0, hhi0, hsl0_0⟩ := fue_slice_entry_ok hoff0_bv hsl2_0
    sym => fsteps; ftactic => exact ⟨lm_s, hlms, hlo0, hhi0, hsl0_0, hoff0_bv.symm ▸ hpref_s, hms⟩
  · rintro Jc2 ⟨ic2, ⟨⟩⟩ mc2 ⟨lm_c, hlmc, hic_lo, hic_hi, hsl_c, hpref_c, hmc2⟩ ihc2
    rw [Blocks.get_here]
    fguard => hic_lt_bv hic_ge_bv
    · have hic_lt : ic2.toNat < off0 + sz0 := hend0_bv ▸ hic_lt_bv
      have hic_inb := fue_wstk_inb hic_lt hb2_0 hws_len
      sym =>
        fsteps_nogrp
        · ftactic => exact fue_dec2 hic_lt hb2_0 hwc2
        · ftactic =>
            obtain ⟨hp2, hlo', hhi', _, hsl_r, hms0, hms1⟩ :=
              fue_occ_step hic_lt hb2_0 hwc2 hws_len hic_lo hsl_c fun _ => ‹_›
            exact ⟨lm_c, hlmc, hlo', hhi', hsl_r,
              hp2.symm ▸ fueClear_step_occ hpref_c hms0 hms1, hmc2⟩
        · ftactic =>
            obtain ⟨hic_len, hp1, hdec1, hlo1, hhi1, hot_lt, _, hsl_r⟩ :=
              fue_bin_step hic_lt hb2_0 hwc2 hws_len hic_lo hsl_c fun _ => ‹_›
            refine wp_join_group (ts := []) (fun _ mc2' =>
              ∃ lm_c', lm_c'.length = 2 * hp2p.max_vars.toNat ∧
                FueMarkPrefix vp2p.watch_stk (ic2.toNat + 1) (off0 + sz0)
                  hp2p.max_vars.toNat hp2p.cur_vars.toNat (2 * v2.toNat)
                  (fun l => v2.toNat < l / 2) F_cur lm_c' ∧
                (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm_c' tmp_s ⋆ R) mc2') ?_ ?_
            · rintro _ ⟨⟩ mc2' ⟨lm_c', hlmc', hpref_c', hmc2'⟩
              rw [Blocks.get_here]
              sym =>
                fsteps
                · ftactic => exact hdec1
                · ftactic => exact ⟨lm_c', hlmc', hlo1, hhi1, hsl_r, hp1.symm ▸ hpref_c', hmc2'⟩
            · intro Jcc hJcc
              obtain ⟨hand_mod, hot_lt_nl, hot_mod_nl, hot_div64, h1_lt64, hot_lm, _, _, _⟩ :=
                fue_ot_step_bounds hot_lt hnlits_bv hcv2_le hmx2 hlmc
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i m_pk pk hpk_eq hpk_len hpk_mem; subst hpk_eq
                    refine ⟨_, by rw [List.length_set, hlmc],
                      fueClear_step_bin_set0 hpref_c (List.getElem?_eq_getElem hic_len), ?_⟩
                    rw [hand_mod]; fperm hpk_mem
                · ftactic =>
                    exact ⟨lm_c, hlmc, fueClear_step_bin_skip hpref_c
                      (List.getElem?_eq_getElem hic_len) (by
                        change ¬ v2.toNat <
                          (vp2p.watch_stk[ic2.toNat]'hic_len &&& 0x7FFFFFFF#32).toNat / 2
                        rw [hand_mod]; exact Nat.not_lt.mpr ‹_›), hmc2⟩
    · have hmc2_base := hmc2
      refine wp_join_group (ts := []) (fun _ ms => ∃ tmp_s',
        tmp_s'.length = hp2p.max_vars.toNat ∧
        (∀ k < mcnt.toNat,
          (tmp_s'[k]?.getD 0#32).toNat < 2 * hp2p.cur_vars.toNat ∧
          LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat) (tmp_s'[k]?.getD 0#32).toNat) ∧
        (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm_c tmp_s' ⋆ R) ms) ?_ ?_
      · rintro _ ⟨⟩ ms ⟨tmp_s', htmps', htmp_eq', hms⟩
        rw [Blocks.get_here]
        rw [fue_exit_eq_le hic_hi hend0_bv hic_ge_bv] at hpref_c
        have hmc2_pack := fue_pack_watch hcfg2 hms
        have hst_c := fue_state_with_tmp_lm hst2p hlmc htmps' (fueClear_done hpref_c)
        let I_eq : Tup Val [i64] → Mem 64 → Prop := fun xs meq =>
          ∃ heq veq,
            FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h heq vs0 veq ∧
            heq.cur_vars = hp2p.cur_vars ∧ veq.tmp_lits = tmp_s' ∧
            xs.1.toNat ≤ mcnt.toNat ∧
            (Eq (heq.At hp) ⋆ ArrSet heq congFindUnitsArrs veq ⋆ R) meq
        refine wp_loop_inv I_eq (fun xs _ => mcnt.toNat - xs.1.toNat) ?_ ?_
        · intro Jeq hJeq
          sym => fsteps; ftactic => exact ⟨hp2p, _, hst_c, rfl, rfl, Nat.zero_le _, hmc2_pack⟩
        · rintro Jeq ⟨k, ⟨⟩⟩ meq ⟨heq, veq, hste, hcv_e, htmp_e, _, hmeq⟩ iheq
          rw [Blocks.get_here]
          have hcfg_e : h.CfgEq heq := hste.coreSt.hdr.cfg
          fguard => hk_lt _
          · have hk_mv : k.toNat < hp2p.max_vars.toNat :=
              Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk_lt hmc_le) hcv2_le
            have hk_tmps : k.toNat < tmp_s'.length := htmps'.symm ▸ hk_mv
            have hktmp : k.toNat < veq.tmp_lits.length := htmp_e.symm ▸ hk_tmps
            have hmeq_w := fue_to_watch hcfg_e hmeq
            clear hmeq
            sym =>
              fsteps_nogrp
              · ftactic =>
                  let ek := veq.tmp_lits[k.toNat]'hktmp
                  have hek_eq : ek = tmp_s'[k.toNat]'hk_tmps := by
                    dsimp only [ek]; simp only [htmp_e]
                  obtain ⟨hek_lt, hek_eqv⟩ := htmp_eq' k.toNat hk_lt
                  rw [List.getElem?_eq_getElem hk_tmps, Option.getD_some,
                    ← hek_eq] at hek_lt hek_eqv
                  rw [← hcv_e] at hek_lt
                  have hlit_lt_e : lit2_bv.toNat < 2 * heq.cur_vars.toNat := by
                    rw [hlit2_bv, hcv_e]; exact hlit2_lt
                  rw [← hlit2_bv] at hek_eqv
                  refine fue_call_evalEquiv hEval hste hlit_lt_e hek_lt hek_eqv
                    (fue_of_watch hcfg_e hmeq_w)
                    fun r h' vs' m' hst' hcv htmp_keep hr2 hm_pack => ?_
                  have hk_dim : k.toNat < 2 * dimacsBound := Nat.lt_trans hk_mv hmx2
                  have hk1 : (k + 1#64).toNat = k.toNat + 1 := fue_bv64_add1 hk_dim
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hQ 20#64 h' vs' m' hst' (Or.inr rfl) (fun _ => hr2 ‹_›) hm_pack
                    · ftactic => exact fue_dec1 hk_lt hk_dim
                    · ftactic =>
                        exact ⟨h', vs', hst', by rw [hcv, hcv_e], htmp_keep.trans htmp_e,
                          hk1 ▸ Nat.succ_le_of_lt hk_lt, hm_pack⟩
              · ftactic => exact ⟨heq, veq, hste, fue_of_watch hcfg_e hmeq_w⟩
          · sym => fsteps_nogrp; ftactic => exact ⟨heq, veq, hste, hmeq⟩
      · intro Jsort hJsort
        have hmc_mod : mcnt.toNat % 2 ^ 32 = mcnt.toNat :=
          Nat.mod_eq_of_lt (Nat.lt_trans
            (Nat.lt_of_le_of_lt (Nat.le_trans hmc_le hcv2_le) hmx2) (by decide))
        have hmc_tmps : mcnt.toNat ≤ tmp_s.length := htmps.symm ▸ Nat.le_trans hmc_le hcv2_le
        have hmc_mod_le : mcnt.toNat % 2 ^ 32 ≤ tmp_s.length := hmc_mod.symm ▸ hmc_tmps
        have hmc_sw_le : (mcnt.setWidth 32).toNat ≤ tmp_s.length := hmc_mod_le
        sym =>
          fsteps_nogrp
          · fcall! hSort
            fsteps_nogrp
            tactic =>
              rename_i _ _ tmp_s' _ hlen' hperm' _
              exact ⟨tmp_s', by rw [hlen', htmps],
                fue_sort_u32_tmp_ok hmc_tmps hperm' htmp_eq, by fperm⟩
          · ftactic => exact ⟨tmp_s, htmps, htmp_eq, by fperm hmc2_base⟩
          · ftactic => exact ⟨tmp_s, htmps, htmp_eq, by fperm hmc2_base⟩

private theorem fue_p2_sce_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp2p : FullHdr} {vs0 vp2p : ArrVals} {v2 : BitVec 64}
    {off0 sz0 off1 sz1 : Nat}
    {off1_bv nend_bv nlits_bv off0_bv end0_bv : BitVec 64} {lit2_bv : BitVec 32}
    {lm' : List (BitVec 8)} {R : Mem 64 → Prop} {mm : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jc_p2 : Cont [i64, i64]}
    (hQ : FueQOk hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R Q)
    (hJc_p2 : ∀ xs m, FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R () m →
      Jc_p2 xs m)
    (hst2p : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2p vs0 vp2p)
    (hcfg2 : h.CfgEq hp2p)
    (hlit2_bv : lit2_bv.toNat = 2 * v2.toNat) (hlit2_lt : 2 * v2.toNat < 2 * hp2p.cur_vars.toNat)
    (hoff1_bv : off1_bv.toNat = off1) (hnend_bv : nend_bv.toNat = off1 + sz1)
    (hoff0_bv : off0_bv.toNat = off0) (hend0_bv : end0_bv.toNat = off0 + sz0)
    (hnlits_bv : nlits_bv.toNat = 2 * hp2p.cur_vars.toNat)
    (hb2_0 : off0 + sz0 ≤ hp2p.wcap.toNat) (hb2_1 : off1 + sz1 ≤ hp2p.wcap.toNat)
    (hsl2_0 : DenseWatchSliceOk F_cur hp2p.cur_vars.toNat hp2p.arena_len.toNat
      vp2p.arena vp2p.watch_stk (2 * v2.toNat) off0 sz0)
    (hsl2_1 : DenseWatchSliceOk F_cur hp2p.cur_vars.toNat hp2p.arena_len.toNat
      vp2p.arena vp2p.watch_stk (2 * v2.toNat + 1) off1 sz1)
    (hlml : lm'.length = 2 * hp2p.max_vars.toNat)
    (hpref : FueMarkPrefix vp2p.watch_stk off0 (off0 + sz0) hp2p.max_vars.toNat
      hp2p.cur_vars.toNat (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm')
    (hmm : (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm' vp2p.tmp_lits ⋆ R) mm) :
    wp Γ Q X (fuePass2SceProj hp ctrl_off h.cur_vars nlits_bv h.watch_stk
      h.lit_mark h.tmp_lits v2 lit2_bv off0_bv end0_bv (Jc_p2, ()) off1_bv nend_bv) mm := by
  obtain ⟨hcv2_le, hmx2, _, hwc2⟩ := fue_state_bounds hst2p
  have hws_len : vp2p.watch_stk.length = hp2p.wcap.toNat :=
    hst2p.coreSt.arr_lens .watch_stk (by decide)
  have htmp2_len : vp2p.tmp_lits.length = hp2p.max_vars.toNat :=
    hst2p.coreSt.arr_lens .tmp_lits (by decide)
  fsplit_wp fuePass2SceSlice_eq
  refine wp_bind_tail (P := fun kC2 =>
    ∀ (mcnt : BitVec 64) (lm_s : List (BitVec 8)) (tmp_s : List (BitVec 32)) (ms : Mem 64),
      lm_s.length = 2 * hp2p.max_vars.toNat → tmp_s.length = hp2p.max_vars.toNat →
      mcnt.toNat ≤ hp2p.cur_vars.toNat →
      FueMarkPrefix vp2p.watch_stk off0 (off0 + sz0) hp2p.max_vars.toNat
        hp2p.cur_vars.toNat (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm_s →
      (∀ k < mcnt.toNat, (tmp_s[k]?.getD 0#32).toNat < 2 * hp2p.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat) (tmp_s[k]?.getD 0#32).toNat) →
      (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm_s tmp_s ⋆ R) ms →
      wp Γ Q X (kC2 mcnt) ms) ?_ ?_
  · intro kC2 hkC2
    unfold fuePass2SceSlice
    refine wp_loop_inv (FueS2Inv hp F_cur h hp2p vp2p v2 off0 sz0 off1 sz1 R)
      (fun xs _ => off1 + sz1 - xs.1.toNat) ?_ ?_
    · intro Js2 hJs2
      obtain ⟨hlo1, hhi1, hsl1_0⟩ := fue_slice_entry_ok hoff1_bv hsl2_1
      sym =>
        fsteps
        ftactic =>
          exact ⟨lm', vp2p.tmp_lits, hlml, htmp2_len, hlo1, hhi1, Nat.zero_le _,
            hsl1_0, hpref, fun _ hk => absurd hk (Nat.not_lt_zero _), hmm⟩
    · rintro Js2 ⟨is2, mcnt, ⟨⟩⟩ ms
        ⟨lm_s, tmp_s, hlms, htmps, his_lo, _, hmc_le, hsl_s, hpref_s, htmp_eq, hms⟩ ihs2
      rw [Blocks.get_here]
      fguard => his_lt_bv _
      · have his_lt : is2.toNat < off1 + sz1 := hnend_bv ▸ his_lt_bv
        have his_inb := fue_wstk_inb his_lt hb2_1 hws_len
        sym =>
          fsteps_nogrp
          · ftactic => exact fue_dec2 his_lt hb2_1 hwc2
          · ftactic =>
              obtain ⟨_, hlo', hhi', _, hsl_r, _, _⟩ :=
                fue_occ_step his_lt hb2_1 hwc2 hws_len his_lo hsl_s fun _ => ‹_›
              exact ⟨lm_s, tmp_s, hlms, htmps, hlo', hhi', hmc_le, hsl_r, hpref_s, htmp_eq, hms⟩
          · ftactic =>
              obtain ⟨his_len, _, hdec1, hlo1, hhi1, hot_lt, hent_b, hsl_r⟩ :=
                fue_bin_step his_lt hb2_1 hwc2 hws_len his_lo hsl_s fun _ => ‹_›
              refine wp_join_group (ts := [i64]) (fun xs ms' =>
                ∃ lm_n tmp_n, lm_n.length = 2 * hp2p.max_vars.toNat ∧
                  tmp_n.length = hp2p.max_vars.toNat ∧ xs.1.toNat ≤ hp2p.cur_vars.toNat ∧
                  FueMarkPrefix vp2p.watch_stk off0 (off0 + sz0) hp2p.max_vars.toNat
                    hp2p.cur_vars.toNat (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm_n ∧
                  (∀ k < xs.1.toNat, (tmp_n[k]?.getD 0#32).toNat < 2 * hp2p.cur_vars.toNat ∧
                    LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat) (tmp_n[k]?.getD 0#32).toNat) ∧
                  (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm_n tmp_n ⋆ R) ms') ?_ ?_
              · rintro _ ⟨nmc, ⟨⟩⟩ ms' ⟨lm_n, tmp_n, hlmn, htmpn, hnmc_le, hpref_n, htmp_n, hms'⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps
                  · ftactic => exact hdec1
                  · ftactic =>
                      exact ⟨lm_n, tmp_n, hlmn, htmpn, hlo1, hhi1, hnmc_le, hsl_r, hpref_n, htmp_n,
                        hms'⟩
              · intro Js1 hJs1
                let ot := vp2p.watch_stk[is2.toNat]'his_len &&& 0x7FFFFFFF#32
                obtain ⟨_, hot_lt_nl, hot_mod_nl, hot_div64, h1_lt64, _, hot_x_mv, hot_x_lm,
                  hot_x_mod_lm⟩ := fue_ot_step_bounds hot_lt hnlits_bv hcv2_le hmx2 hlms
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i m_pk pk hpk_eq hpk_len hpk_mem; subst hpk_eq
                      have hnz_old := fue_lm_nz_of_sw32_eq1 hot_x_lm (by simpa [ot] using ‹_›)
                      obtain ⟨_, _, hent_mark, _⟩ := hpref_s.2 (ot ^^^ 1#32).toNat hot_x_mv hnz_old
                      have hle_eq : LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat) ot.toNat := by
                        rw [cg_bv32_xor1_eq_litNeg] at hent_mark
                        change (cnfOfClauses F_cur).EntailsClause
                          (cnfClause [litNeg (2 * v2.toNat), ot.toNat]) ∧
                          (cnfOfClauses F_cur).EntailsClause
                            (cnfClause [2 * v2.toNat, litNeg ot.toNat])
                        rw [show litNeg (2 * v2.toNat) = 2 * v2.toNat + 1 from
                          fue_two_mul_xor_one v2.toNat]
                        exact ⟨hent_b, hent_mark⟩
                      have hpref3 := fueMarkPrefix_set_nz hpref_s hot_x_mv hnz_old 3#8
                      refine wp_join_group (ts := [i64]) (fun xs ms' =>
                        ∃ tmp_n, tmp_n.length = hp2p.max_vars.toNat ∧
                          xs.1.toNat ≤ hp2p.cur_vars.toNat ∧
                          (∀ k < xs.1.toNat,
                            (tmp_n[k]?.getD 0#32).toNat < 2 * hp2p.cur_vars.toNat ∧
                            LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat)
                              (tmp_n[k]?.getD 0#32).toNat) ∧
                          (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p
                            (lm_s.set (ot ^^^ 1#32).toNat 3#8) tmp_n ⋆ R) ms') ?_ ?_
                      · rintro _ ⟨nmc, ⟨⟩⟩ ms' ⟨tmp_n, htmpn, hnmc_le, htmp_n, hms'⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps
                          ftactic =>
                            exact ⟨_, tmp_n, by rw [List.length_set, hlms], htmpn, hnmc_le,
                              hpref3, htmp_n, hms'⟩
                      · intro Js2_m hJs2_m
                        fguard => hmc_lt_h _
                        · have hmc_cur : mcnt.toNat < hp2p.cur_vars.toNat :=
                            hst2p.coreSt.hdr.cur_vars.symm ▸ hmc_lt_h
                          have hmc_mv : mcnt.toNat < hp2p.max_vars.toNat :=
                            Nat.lt_of_lt_of_le hmc_cur hcv2_le
                          have hmc_lt : mcnt.toNat < tmp_s.length := htmps.symm ▸ hmc_mv
                          have hmc1 : (mcnt + 1#64).toNat = mcnt.toNat + 1 :=
                            fue_bv64_add1 (Nat.lt_trans hmc_mv hmx2)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i pk1 hpk1_eq _ pk2 hpk2_eq _ hm2; subst hpk1_eq hpk2_eq
                              exact ⟨tmp_s.set mcnt.toNat ot, by rw [List.length_set, htmps],
                                hmc1 ▸ Nat.succ_le_of_lt hmc_cur,
                                fun k hk => fue_s2_tmp_set hmc_lt hot_lt hle_eq htmp_eq k
                                  (hmc1 ▸ hk), by fperm hm2⟩
                        · sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨tmp_s, htmps, hmc_le, htmp_eq, by fperm hpk_mem⟩
                  · ftactic => exact ⟨lm_s, tmp_s, hlms, htmps, hmc_le, hpref_s, htmp_eq, hms⟩
                  · ftactic => exact ⟨lm_s, tmp_s, hlms, htmps, hmc_le, hpref_s, htmp_eq, hms⟩
      · exact hkC2 mcnt lm_s tmp_s ms hlms htmps hmc_le hpref_s htmp_eq hms
  · intro mcnt lm_s tmp_s ms hlms htmps hmc_le hpref_s htmp_eq hms
    exact fue_p2_clear_wp Γ hSort hEval hQ hJc_p2 hst2p hcfg2 hlit2_bv hlit2_lt hoff0_bv hend0_bv
      hnlits_bv hb2_0 hsl2_0 hlms htmps hmc_le hpref_s htmp_eq hms

private theorem fue_p2_mark_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp2p : FullHdr} {vs0 vp2p : ArrVals} {v2 : BitVec 64}
    {off0 sz0 off1 sz1 : Nat} {off0_bv end0_bv nlits_bv : BitVec 64} {lit2_bv : BitVec 32}
    {R : Mem 64 → Prop} {mp2 : Mem 64} {Q : Post [i64]} {X : XPost} {Jp2_l : Cont [i64]}
    (hQ : FueQOk hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R Q)
    (ihp2 : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      h.cur_vars.toNat - ys.1.toNat < h.cur_vars.toNat - v2.toNat →
      FueVarInv hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R ys m' → Jp2_l ys m')
    (hst2p : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2p vs0 vp2p)
    (hcfg2 : h.CfgEq hp2p)
    (hv2_lt_h : v2.toNat < h.cur_vars.toNat) (hlit2_nat : lit2_bv.toNat = 2 * v2.toNat)
    (hoff0_bv : off0_bv.toNat = off0) (hend0_bv : end0_bv.toNat = off0 + sz0)
    (hnl_toNat : nlits_bv.toNat = 2 * hp2p.cur_vars.toNat)
    (hb2_0 : off0 + sz0 ≤ hp2p.wcap.toNat) (hb2_1 : off1 + sz1 ≤ hp2p.wcap.toNat)
    (hwv2_2 : 2 * (lit2_bv ^^^ 1#32).toNat < vp2p.watch_vec.length)
    (hwv2_3 : 2 * (lit2_bv ^^^ 1#32).toNat + 1 < vp2p.watch_vec.length)
    (hoff1_eq : (BitVec.setWidth 64 (vp2p.watch_vec[2 * (lit2_bv ^^^ 1#32).toNat]'hwv2_2)).toNat =
      off1)
    (hnend_eq : (BitVec.setWidth 64 (vp2p.watch_vec[2 * (lit2_bv ^^^ 1#32).toNat]'hwv2_2) +
      BitVec.setWidth 64 (vp2p.watch_vec[2 * (lit2_bv ^^^ 1#32).toNat + 1]'hwv2_3)).toNat =
      off1 + sz1)
    (hsl2_0 : DenseWatchSliceOk F_cur hp2p.cur_vars.toNat hp2p.arena_len.toNat
      vp2p.arena vp2p.watch_stk (2 * v2.toNat) off0 sz0)
    (hsl2_1 : DenseWatchSliceOk F_cur hp2p.cur_vars.toNat hp2p.arena_len.toNat
      vp2p.arena vp2p.watch_stk (2 * v2.toNat + 1) off1 sz1)
    (hmp2p_w : (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p vp2p.lit_mark vp2p.tmp_lits ⋆ R) mp2) :
    wp Γ Q X (fuePass2MarkExpr hp ctrl_off h.cur_vars nlits_bv h.watch_vec h.watch_stk h.lit_mark
      h.tmp_lits (Jp2_l, ()) v2 lit2_bv off0_bv end0_bv) mp2 := by
  obtain ⟨hcv2_le, hmx2, _, hwc2⟩ := fue_state_bounds hst2p
  obtain ⟨hv2_lt, hv2_dec, hv2_next, _, _, _, _, _, _⟩ := fue_var_step_props hst2p hv2_lt_h
  have hws2_len : vp2p.watch_stk.length = hp2p.wcap.toNat :=
    hst2p.coreSt.arr_lens .watch_stk (by decide)
  have hlm2_len : vp2p.lit_mark.length = 2 * hp2p.max_vars.toNat :=
    hst2p.coreSt.arr_lens .lit_mark (by decide)
  have htmp2_len : vp2p.tmp_lits.length = hp2p.max_vars.toNat :=
    hst2p.coreSt.arr_lens .tmp_lits (by decide)
  fsplit_wp fuePass2MarkSlice_eq
  refine wp_bind_tail (P := fun kSce =>
    ∀ (Jc_p2 : Cont [i64, i64]) (off1_bv nend_bv : BitVec 64)
      (lm' : List (BitVec 8)) (mm : Mem 64),
      (∀ xs m, FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R () m → Jc_p2 xs m) →
      off1_bv.toNat = off1 → nend_bv.toNat = off1 + sz1 →
      lm'.length = 2 * hp2p.max_vars.toNat →
      FueMarkPrefix vp2p.watch_stk off0 (off0 + sz0) hp2p.max_vars.toNat
        hp2p.cur_vars.toNat (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm' →
      (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm' vp2p.tmp_lits ⋆ R) mm →
      wp Γ Q X (kSce (Jc_p2, ()) off1_bv nend_bv) mm) ?_ ?_
  · intro kSce hkSce
    unfold fuePass2MarkSlice
    refine wp_loop_inv (FueM2Inv hp F_cur h hp2p vp2p v2 off0 sz0 R)
      (fun xs _ => off0 + sz0 - xs.1.toNat) ?_ ?_
    · intro Jm2 hJm2
      obtain ⟨hlo0, hhi0, hsl0_0⟩ := fue_slice_entry_ok hoff0_bv hsl2_0
      sym =>
        fsteps
        ftactic =>
          exact ⟨vp2p.lit_mark, hlm2_len, hlo0, hhi0, hsl0_0,
            hoff0_bv.symm ▸ fueMarkPrefix_init hlm2_len hst2p.marks, fun _ => hst2p.marks, hmp2p_w⟩
    · rintro Jm2 ⟨im2, mkd, ⟨⟩⟩ mm ⟨lm', hlml, him_lo, him_hi, hslm, hpref, hmkf, hmm⟩ ihm2
      rw [Blocks.get_here]
      fguard => him_lt_bv him_ge_bv
      · have him_lt : im2.toNat < off0 + sz0 := hend0_bv ▸ him_lt_bv
        have him_inb := fue_wstk_inb him_lt hb2_0 hws2_len
        sym =>
          fsteps_nogrp
          · ftactic => exact fue_dec2 him_lt hb2_0 hwc2
          · ftactic =>
              obtain ⟨_, hlo', hhi', hle', hsl_r, _, _⟩ :=
                fue_occ_step him_lt hb2_0 hwc2 hws2_len him_lo hslm fun _ => ‹_›
              exact ⟨lm', hlml, hlo', hhi', hsl_r, fueMarkPrefix_mono hle' hpref, hmkf, hmm⟩
          · ftactic =>
              obtain ⟨hi_len, hp1, hdec1, hlo1, hhi1, hot_lt, hent_b, hsl_r⟩ :=
                fue_bin_step him_lt hb2_0 hwc2 hws2_len him_lo hslm fun _ => ‹_›
              refine wp_join_group (ts := [.bool]) (fun xs mm' =>
                ∃ lm'', lm''.length = 2 * hp2p.max_vars.toNat ∧
                  FueMarkPrefix vp2p.watch_stk off0 (im2.toNat + 1) hp2p.max_vars.toNat
                    hp2p.cur_vars.toNat (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm'' ∧
                  (xs.1 = false → ∀ l < 2 * hp2p.max_vars.toNat, lm''[l]?.getD 0#8 = 0#8) ∧
                  (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm'' vp2p.tmp_lits ⋆ R) mm') ?_ ?_
              · rintro _ ⟨nmk, ⟨⟩⟩ mm' ⟨lm'', hlml'', hpref'', hmkf'', hmm'⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps
                  · ftactic => exact hdec1
                  · ftactic =>
                      exact ⟨lm'', hlml'', hlo1, hhi1, hsl_r, hp1.symm ▸ hpref'', hmkf'', hmm'⟩
              · intro Jm2c hJm2c
                obtain ⟨hand_mod, hot_lt_nl, hot_mod_nl, hot_div64, h1_lt64, hot_lm, _, _, _⟩ :=
                  fue_ot_step_bounds hot_lt hnl_toNat hcv2_le hmx2 hlml
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hot_div : v2.toNat <
                          (vp2p.watch_stk[im2.toNat]'hi_len &&& 0x7FFFFFFF#32).toNat / 2 :=
                        hand_mod.symm ▸ ‹_›
                      rename_i m_pk pk hpk_eq hpk_len hpk_mem; subst hpk_eq
                      refine ⟨lm'.set (vp2p.watch_stk[im2.toNat].toNat % 2 ^ 31) 1#8,
                        by rw [List.length_set, hlml], ?_, fun hf => Bool.noConfusion hf,
                        by fperm hpk_mem⟩
                      rw [← hand_mod]
                      exact fueMarkPrefix_set hpref him_lo (List.getElem?_eq_getElem hi_len)
                        ‹_› hot_lt hcv2_le hot_div hent_b 1#8
                  · ftactic =>
                      exact ⟨lm', hlml, fueMarkPrefix_mono (Nat.le_succ _) hpref, hmkf, hmm⟩
      · rw [fue_exit_eq_le him_hi hend0_bv him_ge_bv] at hpref
        refine wp_join_group (ts := [i64, i64])
          (fun _ mc' => FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R () mc')
          ?_ ?_
        · rintro _ ⟨_, _, ⟨⟩⟩ mc' ⟨hc', vc', hstc', hmc'⟩
          rw [Blocks.get_here]
          sym =>
            fsteps
            · ftactic => exact hv2_dec
            · ftactic => exact ⟨hc', vc', hstc', hv2_next hstc', hmc'⟩
        · intro Jc_p2 hJc_p2
          have hwv2_2x : 2 * (lit2_bv.toNat ^^^ 1) < vp2p.watch_vec.length :=
            Common.bv32_xor1_toNat lit2_bv ▸ hwv2_2
          have hwv2_3x : 2 * (lit2_bv.toNat ^^^ 1) + 1 < vp2p.watch_vec.length :=
            (congrArg (fun x => 2 * x + 1) (Common.bv32_xor1_toNat lit2_bv)) ▸ hwv2_3
          sym =>
            fsteps_nogrp
            · ftactic => exact hkSce Jc_p2 _ _ lm' mm hJc_p2 hoff1_eq hnend_eq hlml hpref hmm
            · ftactic =>
                exact ⟨hp2p, _, fue_state_with_tmp_lm hst2p hlml htmp2_len (hmkf ‹_›),
                  fue_pack_watch hcfg2 hmm⟩
  · intro Jc_p2 off1_bv nend_bv lm' mm hJc_p2 hoff1_bv hnend_bv hlml hpref hmm
    exact fue_p2_sce_wp (lit2_bv := lit2_bv) Γ hSort hEval hQ hJc_p2 hst2p hcfg2
      hlit2_nat (Nat.mul_lt_mul_of_pos_left hv2_lt Nat.zero_lt_two)
      hoff1_bv hnend_bv hoff0_bv hend0_bv hnl_toNat hb2_0 hb2_1 hsl2_0 hsl2_1 hlml hpref hmm

private theorem fue_p2_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp2 : FullHdr} {vs0 vp2 : ArrVals} {R : Mem 64 → Prop} {mp2_0 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hQ : FueQOk hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R Q)
    (hst2 : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2 vs0 vp2)
    (hmp2 : (Eq (hp2.At hp) ⋆ ArrSet hp2 congFindUnitsArrs vp2 ⋆ R) mp2_0) :
    wp Γ Q X (fuePass2Expr hp ctrl_off h.cur_vars (h.cur_vars <<< (1 : Nat))
      h.watch_vec h.watch_stk h.lit_mark h.values h.tmp_lits h.flags) mp2_0 := by
  fsplit_wp fuePass2Slice_eq
  refine wp_bind_tail (P := fun kMark =>
    ∀ (Jp2_l : Cont [i64]) (v2 : BitVec 64) (lit2_bv : BitVec 32) (off0_bv end0_bv : BitVec 64)
      (hp2p : FullHdr) (vp2p : ArrVals) (mp2 : Mem 64),
      (∀ (ys : Tup Val [i64]) (m' : Mem 64),
        h.cur_vars.toNat - ys.1.toNat < h.cur_vars.toNat - v2.toNat →
        FueVarInv hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R ys m' → Jp2_l ys m') →
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2p vs0 vp2p →
      h.CfgEq hp2p → v2.toNat < h.cur_vars.toNat →
      lit2_bv = (BitVec.ofNat 64 (2 * v2.toNat)).setWidth 32 →
      off0_bv.toNat = watchOff vp2p.watch_vec (2 * v2.toNat) →
      end0_bv.toNat = watchOff vp2p.watch_vec (2 * v2.toNat) +
        watchSize vp2p.watch_vec (2 * v2.toNat) →
      (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p vp2p.lit_mark vp2p.tmp_lits ⋆ R) mp2 →
      wp Γ Q X (kMark (Jp2_l, ()) v2 lit2_bv off0_bv end0_bv) mp2) ?_ ?_
  · intro kMark hkMark
    unfold fuePass2Slice
    refine wp_loop_inv (FueVarInv hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R)
      (fun xs _ => h.cur_vars.toNat - xs.1.toNat) ?_ ?_
    · intro Jp2_l hJp2_l
      sym => fsteps; ftactic => exact ⟨hp2, vp2, hst2, Nat.zero_le _, hmp2⟩
    · rintro Jp2_l ⟨v2, ⟨⟩⟩ mp2 ⟨hp2p, vp2p, hst2p, _, hmp2p⟩ ihp2
      refine wp_join_group (ts := [])
        (FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R) ?_ ?_
      · rintro _ ⟨⟩ me ⟨he, ve, hste, hme⟩
        rw [Blocks.get_here]
        refine wp_join_group (ts := [i64]) (fun xs mf =>
          ∃ hf vf, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hf vs0 vf ∧
            (xs.1 = 1#64 ∨ xs.1 = 20#64) ∧ (xs.1 = 20#64 → F0.Unsat) ∧
            (Eq (hf.At hp) ⋆ ArrSet hf congFindUnitsArrs vf ⋆ R) mf) ?_ ?_
        · rintro _ ⟨r, ⟨⟩⟩ mf ⟨hf, vf, hstf, hr, h20, hmf⟩
          rw [Blocks.get_here]
          sym => fsteps; ftactic => exact hQ r hf vf mf hstf hr h20 hmf
        · intro Jret hJret
          sym =>
            fsteps
            · ftactic =>
                exact ⟨he, ve, hste, Or.inr rfl, fun _ =>
                  cg_unsat_of_inconsistent hste.coreSt.core.witness ‹_›, hme⟩
            · ftactic =>
                exact ⟨he, ve, hste, Or.inl rfl, fun hbad => absurd hbad (by decide), hme⟩
      · intro Jex2 hJex2
        obtain ⟨hcv2_le, hmx2, _, _⟩ := fue_state_bounds hst2p
        have hwv2_len : vp2p.watch_vec.length = 4 * hp2p.max_vars.toNat :=
          hst2p.coreSt.arr_lens .watch_vec (by decide)
        have hcfg2 : h.CfgEq hp2p := hst2p.coreSt.hdr.cfg
        fguard => hv2_lt_h _
        · obtain ⟨hv2_lt, hv2_dec, hv2_next, hfl2_bd, hv2_shl_eq, h2v_val, _, hval2_bd, _⟩ :=
            fue_var_step_props hst2p hv2_lt_h
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (ts := [])
                  (FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R) ?_ ?_
                · rintro _ ⟨⟩ mc2 ⟨hc2, vc2, hstc2, hmc2⟩
                  sym =>
                    fsteps
                    · ftactic => exact hv2_dec
                    · ftactic => exact ⟨hc2, vc2, hstc2, hv2_next hstc2, hmc2⟩
                · intro Jc2 hJc2
                  have hmp2p_fv := fue_to_fv hcfg2 hmp2p
                  clear hmp2p
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨hp2p, vp2p, hst2p, fue_of_fv hcfg2 hmp2p_fv⟩
                    · ftactic => exact ⟨hp2p, vp2p, hst2p, fue_of_fv hcfg2 hmp2p_fv⟩
                    · ftactic =>
                        have hmp2p := fue_of_fv hcfg2 hmp2p_fv
                        obtain ⟨_, _, _, _, hlit2_shl_eq, hwv2_0, hwv2_1, hwv4_0, hwv4_1, _, _⟩ :=
                          fue_even_lit_wvec_props hv2_lt hcv2_le hmx2 hwv2_len
                        have hoff0_eq := fue_wvec_off (fue_four_mul v2.toNat) hwv4_0
                        have hend0_bv := fue_wvec_end (fue_four_mul v2.toNat)
                          (congrArg (· + 1) (fue_four_mul v2.toNat)) hwv4_0 hwv4_1
                        have hmp2p_w := fue_to_watch hcfg2 hmp2p
                        clear hmp2p hmp2p_fv
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hkMark Jp2_l v2 _ _ _ hp2p vp2p mp2 ihp2 hst2p hcfg2 hv2_lt_h
                              rfl hoff0_eq hend0_bv hmp2p_w
            · ftactic => exact ⟨hp2p, vp2p, hst2p, hmp2p⟩
        · sym => fsteps_nogrp; ftactic => exact ⟨hp2p, vp2p, hst2p, hmp2p⟩
  · rintro Jp2_l v2 _ off0_bv end0_bv hp2p vp2p mp2 ihp2 hst2p hcfg2 hv2_lt_h rfl hoff0_eq
      hend0_bv hmp2p_w
    obtain ⟨hcv2_le, hmx2, _, _⟩ := fue_state_bounds hst2p
    obtain ⟨hv2_lt, _, _, _, _, _, _, _, hnl_toNat⟩ := fue_var_step_props hst2p hv2_lt_h
    have hwv2_len : vp2p.watch_vec.length = 4 * hp2p.max_vars.toNat :=
      hst2p.coreSt.arr_lens .watch_vec (by decide)
    obtain ⟨hlit2_nat, hlit2_lt, hnlit2_nat, hnlit2_lt, _, _, _, _, _, hwv2_2, hwv2_3⟩ :=
      fue_even_lit_wvec_props hv2_lt hcv2_le hmx2 hwv2_len
    obtain ⟨hb2_0, hsl2_0⟩ := fue_dense_slices hst2p.coreSt.core hlit2_lt
    rw [hlit2_nat] at hb2_0 hsl2_0
    obtain ⟨hb2_1, hsl2_1⟩ := fue_dense_slices hst2p.coreSt.core hnlit2_lt
    rw [hnlit2_nat] at hb2_1 hsl2_1
    have hoff1_eq := fue_wvec_off (congrArg (2 * ·) hnlit2_nat) hwv2_2
    have hnend_eq := fue_wvec_end (congrArg (2 * ·) hnlit2_nat)
      (congrArg (fun x => 2 * x + 1) hnlit2_nat) hwv2_2 hwv2_3
    exact fue_p2_mark_wp Γ hSort hEval hQ ihp2 hst2p hcfg2 hv2_lt_h hlit2_nat hoff0_eq hend0_bv
      hnl_toNat hb2_0 hb2_1 hwv2_2 hwv2_3 hoff1_eq hnend_eq hsl2_0 hsl2_1 hmp2p_w

private theorem fue_p1_mark_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hs : FullHdr} {vs0 vs_s : ArrVals} {sgn nlits_bv off_bv end_bv : BitVec 64}
    {lit : BitVec 32} {off sz : Nat} {R : Mem 64 → Prop} {ms : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jsgn : Cont [i64]}
    (hQ : FueQOk hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R Q)
    (ihsgn : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      2 - ys.1.toNat < 2 - sgn.toNat →
      (∃ hs' vs_s', FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hs' vs0 vs_s' ∧
        ys.1.toNat ≤ 2 ∧
        (Eq (hs'.At hp) ⋆ ArrSet hs' congFindUnitsArrs vs_s' ⋆ R) m') → Jsgn ys m')
    (hss : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hs vs0 vs_s)
    (hcfgs : h.CfgEq hs)
    (hsgn_le1 : (sgn + 1#64).toNat ≤ 2) (hsgn_dec : 2 - (sgn + 1#64).toNat < 2 - sgn.toNat)
    (hlit_lt : lit.toNat < 2 * hs.cur_vars.toNat)
    (hoff_eq : off_bv.toNat = off) (hend_bv : end_bv.toNat = off + sz)
    (hnl_toNat : nlits_bv.toNat = 2 * hs.cur_vars.toNat)
    (hb_s : off + sz ≤ hs.wcap.toNat)
    (hsl_s : DenseWatchSliceOk F_cur hs.cur_vars.toNat hs.arena_len.toNat
      vs_s.arena vs_s.watch_stk lit.toNat off sz)
    (hms_w : (Eq (hs.At hp) ⋆ fue_watch_mem h vs_s vs_s.lit_mark vs_s.tmp_lits ⋆ R) ms) :
    wp Γ Q X (fuePass1MarkProj hp nlits_bv h.watch_stk h.lit_mark (Jsgn, ()) sgn lit off_bv end_bv)
      ms := by
  obtain ⟨hcvs_le, hmxs, _, hwcs⟩ := fue_state_bounds hss
  have hws_len : vs_s.watch_stk.length = hs.wcap.toNat :=
    hss.coreSt.arr_lens .watch_stk (by decide)
  have hlm_len : vs_s.lit_mark.length = 2 * hs.max_vars.toNat :=
    hss.coreSt.arr_lens .lit_mark (by decide)
  have htmp_len : vs_s.tmp_lits.length = hs.max_vars.toNat :=
    hss.coreSt.arr_lens .tmp_lits (by decide)
  unfold fuePass1MarkProj
  refine wp_join_group (ts := [.bool, i64]) (fun xs mpm =>
    ∃ lm', lm'.length = 2 * hs.max_vars.toNat ∧
      FueMarkPrefix vs_s.watch_stk off (off + sz) hs.max_vars.toNat
        hs.cur_vars.toNat lit.toNat (fun _ => True) F_cur lm' ∧
      (xs.1 = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
      (Eq (hs.At hp) ⋆ fue_watch_mem h vs_s lm' vs_s.tmp_lits ⋆ R) mpm) ?_ ?_
  · rintro _ ⟨fu, _ist, ⟨⟩⟩ mpm ⟨lm_m, hlmm, hpref_m, hfu_ent, hmpm⟩
    rw [Blocks.get_here]
    refine wp_loop_inv (FueC1Inv hp F_cur h hs vs_s lit off sz R)
      (fun xs _ => off + sz - xs.1.toNat) ?_ ?_
    · intro Jc1_l hJc1_l
      obtain ⟨hlo0, hhi0, hsl_0⟩ := fue_slice_entry_ok hoff_eq hsl_s
      sym => fsteps; ftactic => exact ⟨lm_m, hlmm, hlo0, hhi0, hsl_0, hoff_eq.symm ▸ hpref_m, hmpm⟩
    · rintro Jc1_l ⟨ic1, ⟨⟩⟩ mc1 ⟨lm_c, hlmc, hic_lo, hic_hi, hsl_c, hpref_c, hmc1⟩ ihc1
      rw [Blocks.get_here]
      fguard => hic_lt_raw hic_ge_raw
      · have hic_lt : ic1.toNat < off + sz := hend_bv ▸ hic_lt_raw
        have hic_inb := fue_wstk_inb hic_lt hb_s hws_len
        sym =>
          fsteps_nogrp
          · ftactic => exact fue_dec2 hic_lt hb_s hwcs
          · ftactic =>
              obtain ⟨hp2, hlo', hhi', _, hsl_r, hms0, hms1⟩ :=
                fue_occ_step hic_lt hb_s hwcs hws_len hic_lo hsl_c fun _ => ‹_›
              exact ⟨lm_c, hlmc, hlo', hhi', hsl_r,
                hp2.symm ▸ fueClear_step_occ hpref_c hms0 hms1, hmc1⟩
          · ftactic =>
              obtain ⟨hic_len, hp1, hdec1, hlo1, hhi1, hot_lt, _, hsl_r⟩ :=
                fue_bin_step hic_lt hb_s hwcs hws_len hic_lo hsl_c fun _ => ‹_›
              refine wp_join_group (ts := []) (fun _ mc1' =>
                ∃ lm_c', lm_c'.length = 2 * hs.max_vars.toNat ∧
                  FueMarkPrefix vs_s.watch_stk (ic1.toNat + 1) (off + sz)
                    hs.max_vars.toNat hs.cur_vars.toNat lit.toNat (fun _ => True) F_cur lm_c' ∧
                  (Eq (hs.At hp) ⋆ fue_watch_mem h vs_s lm_c' vs_s.tmp_lits ⋆ R) mc1') ?_ ?_
              · rintro _ ⟨⟩ mc1' ⟨lm_c', hlmc', hpref_c', hmc1'⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps
                  · ftactic => exact hdec1
                  · ftactic => exact ⟨lm_c', hlmc', hlo1, hhi1, hsl_r, hp1.symm ▸ hpref_c', hmc1'⟩
              · intro Jcc1 hJcc1
                obtain ⟨hand_mod, hot_lt_nl, hot_mod_nl, _, _, hot_lm, _, _, _⟩ :=
                  fue_ot_step_bounds hot_lt hnl_toNat hcvs_le hmxs hlmc
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_pk pk hpk_eq hpk_len hpk_mem; subst hpk_eq
                    refine ⟨_, by rw [List.length_set, hlmc],
                      fueClear_step_bin_set0 hpref_c (List.getElem?_eq_getElem hic_len), ?_⟩
                    rw [hand_mod]; fperm hpk_mem
      · rw [fue_exit_eq_le hic_hi hend_bv hic_ge_raw] at hpref_c
        have hmc1_pack := fue_pack_watch hcfgs hmc1
        have hss_c := fue_state_with_tmp_lm hss hlmc htmp_len (fueClear_done hpref_c)
        refine wp_join_group (ts := [])
          (FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R) ?_ ?_
        · rintro _ ⟨⟩ mn ⟨hn, vsn, hstn, hmn⟩
          rw [Blocks.get_here]
          sym =>
            fsteps
            · ftactic => exact hsgn_dec
            · ftactic => exact ⟨hn, vsn, hstn, hsgn_le1, hmn⟩
        · intro Jsn hJsn
          fguard => hfu_t _
          · exact fue_call_assignUnit hAddUnit hss_c hlit_lt (hfu_ent hfu_t)
              hmc1_pack fun ok h2 vs2 m2 hst2 h20 hm2 => by
                fguard => _ hok_f
                · exact fue_call_unitFold hUnit hst2 hm2 fun r3 h3 vs3 m3 hst3 hr2 hm3 => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hQ 20#64 h3 vs3 m3 hst3 (Or.inr rfl) (fun _ => hr2 ‹_›) hm3
                      · ftactic => exact ⟨h3, vs3, hst3, hm3⟩
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hQ 20#64 h2 vs2 m2 hst2 (Or.inr rfl) (fun _ => (h20 hok_f).2) hm2
          · sym => fsteps_nogrp; ftactic => exact ⟨hs, _, hss_c, hmc1_pack⟩
  · intro Jpm hJpm
    refine wp_loop_inv (FueM1Inv hp F_cur h hs vs_s lit off sz R)
      (fun xs _ => off + sz - xs.1.toNat) ?_ ?_
    · intro Jm1 hJm1
      obtain ⟨hlo0, hhi0, hsl_0⟩ := fue_slice_entry_ok hoff_eq hsl_s
      sym =>
        fsteps
        ftactic =>
          exact ⟨vs_s.lit_mark, hlm_len, hlo0, hhi0, hsl_0,
            hoff_eq.symm ▸ fueMarkPrefix_init hlm_len hss.marks, hms_w⟩
    · rintro Jm1 ⟨im1, ⟨⟩⟩ mm ⟨lm', hlml, him_lo, him_hi, hslm, hpref, hmm⟩ ihm1
      rw [Blocks.get_here]
      fguard => him_lt_raw him_ge_raw
      · have him_lt : im1.toNat < off + sz := hend_bv ▸ him_lt_raw
        have him_inb := fue_wstk_inb him_lt hb_s hws_len
        sym =>
          fsteps_nogrp
          · ftactic => exact fue_dec2 him_lt hb_s hwcs
          · ftactic =>
              obtain ⟨_, hlo', hhi', hle', hsl_r, _, _⟩ :=
                fue_occ_step him_lt hb_s hwcs hws_len him_lo hslm fun _ => ‹_›
              exact ⟨lm', hlml, hlo', hhi', hsl_r, fueMarkPrefix_mono hle' hpref, hmm⟩
          · ftactic =>
              obtain ⟨hi_len, hp1, hdec1, hlo1, hhi1, hot_lt, hent_b, hsl_r⟩ :=
                fue_bin_step him_lt hb_s hwcs hws_len him_lo hslm fun _ => ‹_›
              refine wp_join_group (ts := [.bool]) (fun _ mm' =>
                ∃ lm'', lm''.length = 2 * hs.max_vars.toNat ∧
                  FueMarkPrefix vs_s.watch_stk off (im1.toNat + 1)
                    hs.max_vars.toNat hs.cur_vars.toNat lit.toNat (fun _ => True) F_cur lm'' ∧
                  (Eq (hs.At hp) ⋆ fue_watch_mem h vs_s lm'' vs_s.tmp_lits ⋆ R) mm') ?_ ?_
              · rintro _ ⟨_stp, ⟨⟩⟩ mm' ⟨lm'', hlml'', hpref'', hmm'⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps
                  · ftactic => exact hdec1
                  · ftactic => exact ⟨lm'', hlml'', hlo1, hhi1, hsl_r, hp1.symm ▸ hpref'', hmm'⟩
              · intro Jm1c hJm1c
                let ot := vs_s.watch_stk[im1.toNat]'hi_len &&& 0x7FFFFFFF#32
                obtain ⟨hand_mod, hot_lt_nl, hot_mod_nl, _, _, hot_lm, hot_x_mv,
                  hot_x_lm0, hot_x_lm⟩ :=
                  fue_ot_step_bounds hot_lt hnl_toNat hcvs_le hmxs hlml
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have heq_l : ot.toNat = lit.toNat := congrArg BitVec.toNat (‹ot = lit›)
                      rw [heq_l] at hent_b
                      exact ⟨lm', hlml, fueMarkPrefix_mono him_hi hpref,
                        fun _ => fue_self_unit hent_b, hmm⟩
                  · ftactic =>
                      have hnz_o := fue_lm_nz_of_sw32_ne0 hot_x_lm0 ‹_›
                      obtain ⟨_, _, hent_mark, _⟩ := hpref.2 (ot ^^^ 1#32).toNat hot_x_mv hnz_o
                      rw [cg_bv32_xor1_eq_litNeg] at hent_mark
                      exact ⟨lm', hlml, fueMarkPrefix_mono him_hi hpref,
                        fun _ => fue_resolve_unit hent_b hent_mark, hmm⟩
                  · ftactic =>
                      rename_i m_pk pk hpk_eq hpk_len hpk_mem; subst hpk_eq
                      refine ⟨lm'.set (vs_s.watch_stk[im1.toNat].toNat % 2 ^ 31) 1#8,
                        by rw [List.length_set, hlml], ?_, by fperm hpk_mem⟩
                      rw [← hand_mod]
                      exact fueMarkPrefix_set hpref him_lo (List.getElem?_eq_getElem hi_len)
                        ‹_› hot_lt hcvs_le trivial hent_b 1#8
      · rw [fue_exit_eq_le him_hi hend_bv him_ge_raw] at hpref
        sym => fsteps_nogrp; ftactic => exact ⟨lm', hlml, hpref, fun hf => Bool.noConfusion hf, hmm⟩

private theorem fue_p1_sgn_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp1 : FullHdr} {vs0 vp1 : ArrVals} {v1 : BitVec 64}
    {R : Mem 64 → Prop} {mp1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jp1 : Cont [i64]}
    (hQ : FueQOk hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R Q)
    (ihp1 : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      h.cur_vars.toNat - ys.1.toNat < h.cur_vars.toNat - v1.toNat →
      FueVarInv hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R ys m' → Jp1 ys m')
    (hst1 : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp1 vs0 vp1)
    (hv1_lt_h : v1.toNat < h.cur_vars.toNat)
    (hmp1 : (Eq (hp1.At hp) ⋆ ArrSet hp1 congFindUnitsArrs vp1 ⋆ R) mp1) :
    wp Γ Q X (fuePass1SgnExpr hp (h.cur_vars <<< (1 : Nat))
      h.watch_vec h.watch_stk h.lit_mark h.values (Jp1, ()) v1) mp1 := by
  let I_sgn : Tup Val [i64] → Mem 64 → Prop := fun xs ms =>
    ∃ hs vs_s, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hs vs0 vs_s ∧
      xs.1.toNat ≤ 2 ∧ (Eq (hs.At hp) ⋆ ArrSet hs congFindUnitsArrs vs_s ⋆ R) ms
  fsplit_wp fuePass1SgnSlice_eq
  refine wp_bind_tail (P := fun kM1 =>
    ∀ (Jsgn : Cont [i64]) (sgn : BitVec 64) (lit : BitVec 32) (off_bv end_bv : BitVec 64)
      (hs : FullHdr) (vs_s : ArrVals) (ms : Mem 64),
      (∀ (ys : Tup Val [i64]) (m' : Mem 64),
        2 - ys.1.toNat < 2 - sgn.toNat → I_sgn ys m' → Jsgn ys m') →
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hs vs0 vs_s →
      h.CfgEq hs → sgn.toNat < 2 → lit = ((v1 <<< (1 : Nat)) ||| sgn).setWidth 32 →
      off_bv.toNat = watchOff vs_s.watch_vec lit.toNat →
      end_bv.toNat = watchOff vs_s.watch_vec lit.toNat + watchSize vs_s.watch_vec lit.toNat →
      (Eq (hs.At hp) ⋆ fue_watch_mem h vs_s vs_s.lit_mark vs_s.tmp_lits ⋆ R) ms →
      wp Γ Q X (kM1 (Jsgn, ()) sgn lit off_bv end_bv) ms) ?_ ?_
  · intro kM1 hkM1
    unfold fuePass1SgnSlice
    refine wp_loop_inv I_sgn (fun xs _ => 2 - xs.1.toNat) ?_ ?_
    · intro Jsgn hJsgn
      sym => fsteps; ftactic => exact ⟨hp1, vp1, hst1, Nat.zero_le _, hmp1⟩
    · rintro Jsgn ⟨sgn, ⟨⟩⟩ ms ⟨hs, vs_s, hss, _, hms⟩ ihsgn
      rw [Blocks.get_here]
      obtain ⟨hcvs_le, _, hcvs_dim, _⟩ := fue_state_bounds hss
      obtain ⟨hv1_lt, hv1_dec, hv1_next, _, hv1_shl_eq, h2v_val, hval_bd, _, _⟩ :=
        fue_var_step_props hss hv1_lt_h
      refine wp_join_group (ts := [])
        (FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R) ?_ ?_
      · rintro _ ⟨⟩ msb ⟨hsb, vsb, hssb, hmsb⟩
        rw [Blocks.get_here]
        sym =>
          fsteps
          · ftactic => exact hv1_dec
          · ftactic => exact ⟨hsb, vsb, hssb, hv1_next hssb, hmsb⟩
      · intro Jsbrk hJsbrk
        have hcfgs : h.CfgEq hs := hss.coreSt.hdr.cfg
        have hwv_len : vs_s.watch_vec.length = 4 * hs.max_vars.toNat :=
          hss.coreSt.arr_lens .watch_vec (by decide)
        fguard => hsgn_lt _
        · have hms_fv := fue_to_fv hcfgs hms
          clear hms
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hms := fue_of_fv hcfgs hms_fv
                let lit := ((v1 <<< (1 : Nat)) ||| sgn).setWidth 32
                obtain ⟨_, _, hlit_or, hlit_nat, hlit_lt⟩ :=
                  fue_sgn_lit_props hv1_lt hcvs_dim hsgn_lt
                change lit.toNat = 2 * v1.toNat + sgn.toNat at hlit_nat
                change lit.toNat < 2 * hs.cur_vars.toNat at hlit_lt
                have hlit_wv : (v1 <<< (1 : Nat) ||| sgn).toNat = lit.toNat :=
                  hlit_or.trans hlit_nat.symm
                have hlit_shl_eq := fue_lit_shl_eq lit
                obtain ⟨hwv_0, hwv_1⟩ := fue_wvec_idx_bounds hlit_lt hcvs_le hwv_len
                have hwv_0' : 2 * (v1 <<< (1 : Nat) ||| sgn).toNat < vs_s.watch_vec.length :=
                  hlit_wv.symm ▸ hwv_0
                have hwv_1' : 2 * (v1 <<< (1 : Nat) ||| sgn).toNat + 1 < vs_s.watch_vec.length := by
                  rw [hlit_wv]; exact hwv_1
                have hoff_eq := fue_wvec_off (congrArg (2 * ·) hlit_wv) hwv_0'
                have hend_bv := fue_wvec_end (congrArg (2 * ·) hlit_wv)
                  (congrArg (fun x => 2 * x + 1) hlit_wv) hwv_0' hwv_1'
                have hms_w := fue_to_watch hcfgs hms
                clear hms hms_fv
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hkM1 Jsgn sgn _ _ _ hs vs_s ms ihsgn hss hcfgs hsgn_lt rfl hoff_eq
                      hend_bv hms_w
            · ftactic => exact ⟨hs, vs_s, hss, fue_of_fv hcfgs hms_fv⟩
            · ftactic => exact ⟨hs, vs_s, hss, fue_of_fv hcfgs hms_fv⟩
        · sym => fsteps_nogrp; ftactic => exact ⟨hs, vs_s, hss, hms⟩
  · rintro Jsgn sgn _ off_bv end_bv hs vs_s ms ihsgn hss hcfgs hsgn_lt rfl hoff_eq hend_bv hms_w
    obtain ⟨_, _, hcvs_dim, _⟩ := fue_state_bounds hss
    obtain ⟨hv1_lt, _, _, _, _, _, _, _, hnl_toNat⟩ := fue_var_step_props hss hv1_lt_h
    obtain ⟨hsgn_le1, hsgn_dec, _, _, hlit_lt⟩ := fue_sgn_lit_props hv1_lt hcvs_dim hsgn_lt
    obtain ⟨hb_s, hsl_s⟩ := fue_dense_slices hss.coreSt.core hlit_lt
    exact fue_p1_mark_wp Γ hAddUnit hUnit hQ ihsgn hss hcfgs hsgn_le1 hsgn_dec hlit_lt hoff_eq
      hend_bv hnl_toNat hb_s hsl_s hms_w

private theorem fue_p1_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp1 : FullHdr} {vs0 vp1 : ArrVals} {v1 : BitVec 64}
    {R : Mem 64 → Prop} {mp1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jp1 : Cont [i64]} {Jp2 : Cont []}
    (hQ : FueQOk hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R Q)
    (ihp1 : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      h.cur_vars.toNat - ys.1.toNat < h.cur_vars.toNat - v1.toNat →
      FueVarInv hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R ys m' → Jp1 ys m')
    (hJp2 : ∀ xs m, FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R () m → Jp2 xs m)
    (hst1 : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp1 vs0 vp1)
    (hmp1 : (Eq (hp1.At hp) ⋆ ArrSet hp1 congFindUnitsArrs vp1 ⋆ R) mp1) :
    wp Γ Q X (fuePass1BodyExpr hp h.cur_vars (h.cur_vars <<< (1 : Nat))
      h.watch_vec h.watch_stk h.lit_mark h.values h.flags (Jp1, ()) v1 (Jp2, ())) mp1 := by
  have hcfg1 : h.CfgEq hp1 := hst1.coreSt.hdr.cfg
  fsplit_wp fuePass1BodySlice_eq
  refine wp_bind_tail (P := fun kSgn =>
    v1.toNat < h.cur_vars.toNat →
    (Eq (hp1.At hp) ⋆ ArrSet hp1 congFindUnitsArrs vp1 ⋆ R) mp1 → wp Γ Q X kSgn mp1) ?_ ?_
  · intro kSgn hkSgn
    unfold fuePass1BodySlice
    fguard => hv1_lt_h _
    · obtain ⟨_, hv1_dec, hv1_next, hfl_bd, _, h2v_val, hval_bd, _, _⟩ :=
        fue_var_step_props hst1 hv1_lt_h
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_group (ts := [])
              (FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs0 R) ?_ ?_
            · rintro _ ⟨⟩ mc ⟨hc1, vc1, hstc1, hmc⟩
              sym =>
                fsteps
                · ftactic => exact hv1_dec
                · ftactic => exact ⟨hc1, vc1, hstc1, hv1_next hstc1, hmc⟩
            · intro Jc1 hJc1
              have hmp1_fv := fue_to_fv hcfg1 hmp1
              clear hmp1
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨hp1, vp1, hst1, fue_of_fv hcfg1 hmp1_fv⟩
                · ftactic => exact ⟨hp1, vp1, hst1, fue_of_fv hcfg1 hmp1_fv⟩
                · ftactic => exact hkSgn hv1_lt_h (fue_of_fv hcfg1 hmp1_fv)
        · ftactic => exact ⟨hp1, vp1, hst1, hmp1⟩
    · sym => fsteps_nogrp; ftactic => exact ⟨hp1, vp1, hst1, hmp1⟩
  · intro hv1_lt_h hmp1'
    exact fue_p1_sgn_wp Γ hAddUnit hUnit hQ ihp1 hst1 hv1_lt_h hmp1'

public theorem kissat_congruence_find_units_equivs_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec) :
    ∀ a m Q X, congFindUnitsEquivsSpec a m Q X →
      Func.wp Γ kissat_congruence_find_units_equivs_body a m Q X := by
  rintro ⟨hp, ctrl_off, ⟨⟩⟩ m0 Q X
    ⟨F0, F_cur, h, vs, g_len, ht_off, ht_sz, R, hlen, hdc, hlm, hrepr, hqctx, hm0, hQ⟩
  have hst0 : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h h vs vs :=
    ⟨cg_coreState_init hlen hdc hrepr, hlm,
     fue_queuePreserved_init (hlen .scratch_buf (by decide)) hqctx⟩
  have hQ_ok : FueQOk hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs R Q :=
    fun _ _ _ _ hst hr h20 hm => fue_finish hst hr h20 hm hQ
  fsplit_wp fuePrologueSlice_eq
  refine wp_bind_tail (P := fun k =>
    wp Γ Q X (k h.cur_vars (h.cur_vars <<< (1 : Nat)) h.watch_vec h.watch_stk
      h.lit_mark h.values h.tmp_lits h.flags) m0) ?_ ?_
  · intro k hk
    unfold fuePrologueSlice
    sym => fsteps_nogrp; ftactic => exact hk
  · refine wp_loop_inv (FueVarInv hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs R)
      (fun xs _ => h.cur_vars.toNat - xs.1.toNat) ?_ ?_
    · intro Jp1 hJp1
      sym => fsteps; ftactic => exact ⟨h, vs, hst0, Nat.zero_le _, hm0⟩
    · rintro Jp1 ⟨v1, ⟨⟩⟩ mp1 ⟨hp1, vp1, hst1, _, hmp1⟩ ihp1
      refine wp_join_group (ts := [])
        (FueStPost hp g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h vs R) ?_ ?_
      · rintro _ ⟨⟩ mp2_0 ⟨hp2, vp2, hst2, hmp2⟩
        rw [Blocks.get_here]
        exact fue_p2_wp Γ hSort hEval hQ_ok hst2 hmp2
      · intro Jp2 hJp2
        exact fue_p1_wp Γ hAddUnit hUnit hQ_ok ihp1 hJp2 hst1 hmp1

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
