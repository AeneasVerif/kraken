/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Inv
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpFwdSubsume0
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Top-Level Helpers (`WpDense0`)

Helper invariants, scratch-layout lemmas, attach/flush/defrag preservation lemmas, and
memory split/join helpers used by `LeanQbe.T.Examples.Kissat.Proof.Congruence.WpDense`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Congruence

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open Kraken.Bedrock2.Test
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Congruence.CongTactics

public section

/-! ### Helper invariants and layout lemmas for `congruence_dense` -/

theorem fullDenseInvW_to_dense {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hd : FullDenseInvW c F0 F_cur s) : FullDenseInv c F0 s :=
  ⟨⟨hd.1, ⟨F_cur, hd.2.1⟩⟩, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1,
    hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩

theorem fullDenseInvW_with_tarjan_mark {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hd : FullDenseInvW c F0 F_cur s)
    {tm' : List (BitVec 32)} (htm : tm'.length = 2 * c.max_vars) :
    FullDenseInvW c F0 F_cur
      { core := s.core, scratch := { s.scratch with tarjan_mark := tm' } } :=
  ⟨⟨hd.1.core_ok, { hd.1.scratch_ok with tarjan_mark_len := htm }⟩,
    hd.2.1, hd.2.2.1, hd.2.2.2.1,
    fullExtScratchOk_of_eq hd.2.2.2.2.1 rfl rfl rfl rfl,
    hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩

theorem fullCongReprInv_of_id (F_cur : List (List Nat)) (nlits : Nat)
    (repr : List (BitVec 32)) (hlen : nlits ≤ repr.length)
    (hid : ∀ l, l < nlits → (repr[l]?.getD 0#32).toNat = l) :
    FullCongReprInv F_cur nlits repr :=
  ⟨⟨hlen, fun l hl => by rw [hid l hl]; exact Nat.le_refl _⟩,
    fun l hl => by rw [hid l hl]; exact LitEquiv.refl _ _⟩

theorem bv64_sext_one : BitVec.signExtend 64 1#32 = 1#64 := by decide

theorem bv32_trunc_eq_ofNat (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem pow2_le_self_of_le23 {p : Nat} (hp : p ≤ 23) : 2 ^ p ≤ 8388608 :=
  le_trans (Nat.pow_le_pow_right (by omega) hp) (by decide)

theorem cong_ht_bkt_bound {g_len scr_cap v547 : Nat}
    (hscr : 256 ≤ scr_cap) (hgl_le : g_len ≤ 3 * scr_cap / 8)
    (hv_ge : 64 ≤ v547) (hv_top : v547 = 64 ∨ 2 * v547 ≤ scr_cap - g_len) :
    v547 + 56 ≤ scr_cap - g_len := by
  rcases hv_top with rfl | _ <;> omega

theorem cong_bkt_mul16_bound {v554 v552 : Nat}
    (hv_ge : 16 ≤ v554) (hmul : 16 * v554 ≤ v552) : 3 * v554 + 8 ≤ v552 := by
  omega

theorem congCtrlLayout_mk {c : FullCfg} {scr : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz p : Nat}
    (hctrl_lt : ctrl_off < c.scratch_cap) (hctrl8 : ctrl_off + 8 ≤ q_off)
    (hgl_ctrl : g_len ≤ ctrl_off) (hgl_max : g_len ≤ 67108863)
    (h0 : scr[ctrl_off]? = some (BitVec.ofNat 32 occ_bkt))
    (h1 : scr[ctrl_off + 1]? = some (BitVec.ofNat 32 bkt_off))
    (h2 : scr[ctrl_off + 2]? = some (BitVec.ofNat 32 inq_off))
    (h3 : scr[ctrl_off + 3]? = some (BitVec.ofNat 32 q_off))
    (h4 : scr[ctrl_off + 4]? = some 0#32) (h5 : scr[ctrl_off + 5]? = some 0#32)
    (h6 : scr[ctrl_off + 6]? = some (BitVec.ofNat 32 ht_off))
    (h7 : scr[ctrl_off + 7]? = some (BitVec.ofNat 32 ht_sz))
    (hp1 : 1 ≤ p) (hp21 : p ≤ 21) (hocc : occ_bkt = 2 ^ p)
    (hocc_max : occ_bkt ≤ congOccBktMax) (hht_pos : 0 < ht_sz)
    (hq_inq : q_off + occ_bkt ≤ inq_off) (hinq_bkt : inq_off + occ_bkt ≤ bkt_off)
    (hbkt_ht : bkt_off + occ_bkt ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ c.scratch_cap) :
    CongCtrlLayout c scr g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz := by
  have hocc_pos : 0 < occ_bkt := by rw [hocc]; exact Nat.pow_pos (by omega)
  refine ⟨hctrl_lt, by omega, hgl_ctrl, hgl_max, by simp [h0], by simp [h1], by simp [h2],
    by simp [h3], by simp [h6], by simp [h7], hocc_pos, hocc_max, ⟨p, hp1, hp21, hocc⟩, hht_pos,
    hctrl8, hq_inq, hinq_bkt, hbkt_ht, hht_cap, by simp [h4]; exact hocc_pos,
    by simp [h5], fun k hk => by simp [h5] at hk⟩

theorem dense_ctrl_setup_ok {maxA : Nat} {F_cur : List (List Nat)} {c : FullCfg}
    {cv g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz p : Nat}
    {scr0 scr : List (BitVec 32)}
    {w0 w1 w2 w3 w6 w7 : BitVec 32}
    (hlen : scr.length = c.scratch_cap)
    (hpref : ∀ idx, idx < g_len → scr[idx]? = scr0[idx]?)
    (hht_clr : ∀ k, k < ht_sz → scr[ht_off + k]? = some 4294967295#32)
    (hctrl_lt : ctrl_off < c.scratch_cap) (hctrl8 : ctrl_off + 8 ≤ q_off)
    (hgl_ctrl : g_len ≤ ctrl_off) (hgl_max : g_len ≤ 67108863)
    (hw0 : w0 = BitVec.ofNat 32 occ_bkt) (hw1 : w1 = BitVec.ofNat 32 bkt_off)
    (hw2 : w2 = BitVec.ofNat 32 inq_off) (hw3 : w3 = BitVec.ofNat 32 q_off)
    (hw6 : w6 = BitVec.ofNat 32 ht_off) (hw7 : w7 = BitVec.ofNat 32 ht_sz)
    (hp1 : 1 ≤ p) (hp21 : p ≤ 21) (hocc : occ_bkt = 2 ^ p)
    (hocc_max : occ_bkt ≤ congOccBktMax) (hht_pos : 0 < ht_sz)
    (hq_inq : q_off + occ_bkt ≤ inq_off) (hinq_bkt : inq_off + occ_bkt ≤ bkt_off)
    (hbkt_ht : bkt_off + occ_bkt ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ c.scratch_cap) :
    let scr' :=
      (((((((scr.set ctrl_off w0).set (ctrl_off + 1) w1).set (ctrl_off + 2) w2).set
        (ctrl_off + 3) w3).set (ctrl_off + 4) 0#32).set (ctrl_off + 5) 0#32).set
        (ctrl_off + 6) w6).set (ctrl_off + 7) w7
    scr'.length = c.scratch_cap ∧
      CongCtrlLayout c scr' g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz ∧
      (∀ idx, idx < g_len → scr'[idx]? = scr0[idx]?) ∧
      CongHtInv maxA F_cur cv scr0 scr' g_len ht_off ht_sz := by
  intro scr'
  have hlen' : scr'.length = c.scratch_cap := by simp [scr', hlen]
  have hc8_lt : ctrl_off + 8 ≤ c.scratch_cap := by omega
  have hget : ∀ (k : Nat), k < 8 →
      scr'[ctrl_off + k]? =
        some (match k with
          | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
          | 4 => 0#32 | 5 => 0#32 | 6 => w6 | _ => w7) := by
    intro k hk
    have hlt : ∀ m, m < 7 →
        ctrl_off + m < scr.length := fun m hm => by rw [hlen]; omega
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [scr', Nat.add_zero]
      repeat first
        | rw [List.getElem?_set_ne (by omega)]
        | rw [List.getElem?_set_self (by simp [hlen]; omega)]
  have hlay := congCtrlLayout_mk hctrl_lt hctrl8 hgl_ctrl hgl_max
    (hw0 ▸ hget 0 (by omega)) (hw1 ▸ hget 1 (by omega)) (hw2 ▸ hget 2 (by omega))
    (hw3 ▸ hget 3 (by omega)) (hget 4 (by omega)) (hget 5 (by omega))
    (hw6 ▸ hget 6 (by omega)) (hw7 ▸ hget 7 (by omega))
    hp1 hp21 hocc hocc_max hht_pos hq_inq hinq_bkt hbkt_ht hht_cap
  have hpref' : ∀ idx, idx < g_len → scr'[idx]? = scr0[idx]? := by
    intro idx hidx; simp only [scr']
    repeat rw [List.getElem?_set_ne (by omega)]
    exact hpref idx hidx
  have hht' : CongHtInv maxA F_cur cv scr0 scr' g_len ht_off ht_sz := by
    refine congHtInv_clear (fun k hk => ?_)
    simp only [scr']
    repeat rw [List.getElem?_set_ne (by omega)]
    exact hht_clr k hk
  exact ⟨hlen', hlay, hpref', hht'⟩

/-! ### Pure step helpers for `kissat_congruence_wp` -/

theorem bv64_add_imm_lt (x : BitVec 64) (k : Nat) (hk : k < 2 ^ 64)
    (h : x.toNat + k < 2 ^ 64) : (x + OfNat.ofNat k).toNat = x.toNat + k := by
  change (x + BitVec.ofNat 64 k).toNat = x.toNat + k
  exact bv64_addk_lt_of hk h

theorem dense_tmk_step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sk : FullState} {cv : Nat} {k : BitVec 64}
    (hd : FullDenseInvW c F0 F_cur sk) (_hcv_eq : sk.core.cur_vars = cv)
    (hc : k.toNat < cv % 2 ^ 64) (hcv_max : cv ≤ c.max_vars) :
    k.toNat < cv ∧ k.toNat < sk.scratch.tarjan_mark.length ∧
      (k + 1#64).toNat = k.toNat + 1 ∧
      FullDenseInvW c F0 F_cur
        { core := sk.core, scratch :=
          { sk.scratch with tarjan_mark := sk.scratch.tarjan_mark.set k.toNat 0#32 } } := by
  have hmax31 : c.max_vars < 2 ^ 31 := Nat.lt_trans c.hmaxv (by decide)
  have hk_lt : k.toNat < cv := Nat.lt_of_lt_of_le hc (Nat.mod_le _ _)
  have htm : k.toNat < sk.scratch.tarjan_mark.length := by
    rw [hd.1.scratch_ok.tarjan_mark_len]; omega
  exact ⟨hk_lt, htm, bv64_add1_lt (by omega),
    fullDenseInvW_with_tarjan_mark hd (tm' := sk.scratch.tarjan_mark.set k.toNat 0#32)
      (by rw [List.length_set, hd.1.scratch_ok.tarjan_mark_len])⟩

theorem dense_ht_sz_step {v561 v547 : BitVec 64} {g_len : Nat}
    (hpos : 0 < v561.toNat) (_hlt : v561.toNat < g_len) (hv_le : v561.toNat ≤ v547.toNat)
    (hv547_le : v547.toNat ≤ 8388608)
    (hle2 : (v561 <<< BitVec.signExtend 64 1#32).toNat ≤ v547.toNat) :
    v547.toNat - (v561 <<< 1#64).toNat < v547.toNat - v561.toNat ∧
      0 < (v561 <<< 1#64).toNat ∧ (v561 <<< 1#64).toNat ≤ v547.toNat ∧
      (v561 <<< 1#64).toNat ≤ 8388608 := by
  have h2 : (v561 <<< BitVec.signExtend 64 1#32).toNat = 2 * v561.toNat := by
    rw [bv64_sext_one]; exact bv64_shl1_lt (by omega)
  have h2' : (v561 <<< 1#64).toNat = 2 * v561.toNat := bv64_shl1_lt (by omega)
  omega

theorem dense_occ_step {cap v g p : Nat} {v554 : BitVec 64}
    (hp4 : 4 ≤ p) (hp21 : p ≤ 21) (hvp : v554.toNat = 2 ^ p) (hv_ge : 16 ≤ v554.toNat)
    (hv_max : v554.toNat ≤ congOccBktMax) (hcap : cap < 2 ^ 64)
    (hv_3 : 3 * v554.toNat + 8 ≤ cap - v - g)
    (hsh : (v554 <<< BitVec.signExtend 64 1#32).toNat ≤ 2097152)
    (hmul : (2 * v554.toNat % 2 ^ 64 * (16 : BitVec 64).toNat) % 2 ^ 64 ≤
      (2 ^ 64 - g + (2 ^ 64 - v + cap)) % 2 ^ 64) :
    2097152 - (v554 <<< 1#64).toNat < 2097152 - v554.toNat ∧
      (∃ p', 4 ≤ p' ∧ p' ≤ 21 ∧ (v554 <<< 1#64).toNat = 2 ^ p') ∧
      16 ≤ (v554 <<< 1#64).toNat ∧ (v554 <<< 1#64).toNat ≤ congOccBktMax ∧
      3 * (v554 <<< 1#64).toNat + 8 ≤ cap - v - g := by
  unfold congOccBktMax at hv_max ⊢
  have hsh1 : (v554 <<< BitVec.signExtend 64 1#32).toNat = 2 * v554.toNat := by
    rw [bv64_sext_one]; exact bv64_shl1_lt (by omega)
  have h2le : 2 * v554.toNat ≤ 2097152 := by omega
  have hsh' : (v554 <<< 1#64).toNat = 2 * v554.toNat := bv64_shl1_lt (by omega)
  have h16le : 16 * (2 * v554.toNat) ≤ cap - v - g := by
    rw [show (16 : BitVec 64).toNat = 16 from by decide,
      Nat.mod_eq_of_lt (by omega : 2 * v554.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * v554.toNat * 16 < 2 ^ 64)] at hmul
    have hrem : (2 ^ 64 - g + (2 ^ 64 - v + cap)) % 2 ^ 64 = cap - v - g := by omega
    omega
  have hp1_le : p + 1 ≤ 21 := by
    rcases (by omega : p ≤ 20 ∨ p = 21) with _ | rfl
    · omega
    · rw [hvp, (by decide : 2 ^ 21 = 2097152)] at h2le; omega
  exact ⟨by omega, ⟨p + 1, by omega, hp1_le, by rw [hsh', hvp, Nat.pow_succ']⟩,
    by omega, by omega, cong_bkt_mul16_bound (by omega) (by rw [hsh']; exact h16le)⟩

theorem dense_ht_step {cap g p547 : Nat} {v547 : BitVec 64}
    (hp6 : 6 ≤ p547) (hp23 : p547 ≤ 23) (hvp : v547.toNat = 2 ^ p547)
    (hv_ge : 64 ≤ v547.toNat) (hv_le : v547.toNat ≤ 8388608) (hcap : cap < 2 ^ 64)
    (hg : g ≤ cap) (hlt : v547.toNat < 8388608)
    (hmul : (v547.toNat * (4 : BitVec 64).toNat) % 2 ^ 64 ≤ (2 ^ 64 - g + cap) % 2 ^ 64) :
    8388608 - (v547 <<< 1#64).toNat < 8388608 - v547.toNat ∧
      (∃ p', 6 ≤ p' ∧ p' ≤ 23 ∧ (v547 <<< 1#64).toNat = 2 ^ p') ∧
      64 ≤ (v547 <<< 1#64).toNat ∧ (v547 <<< 1#64).toNat ≤ 8388608 ∧
      ((v547 <<< 1#64).toNat = 64 ∨ 2 * (v547 <<< 1#64).toNat ≤ cap - g) := by
  have h4le : 4 * v547.toNat ≤ cap - g := by
    rw [show (4 : BitVec 64).toNat = 4 from by decide,
      Nat.mod_eq_of_lt (by omega : v547.toNat * 4 < 2 ^ 64)] at hmul
    have hrem : (2 ^ 64 - g + cap) % 2 ^ 64 = cap - g := by omega
    omega
  have hp1_le : p547 + 1 ≤ 23 := by
    rcases (by omega : p547 ≤ 22 ∨ p547 = 23) with _ | rfl
    · omega
    · rw [hvp, (by decide : 2 ^ 23 = 8388608)] at hlt; omega
  have hsh' : (v547 <<< 1#64).toNat = 2 * v547.toNat := bv64_shl1_lt (by omega)
  have hpow : (v547 <<< 1#64).toNat = 2 ^ (p547 + 1) := by rw [hsh', hvp, Nat.pow_succ']
  refine ⟨by omega, ⟨p547 + 1, by omega, hp1_le, hpow⟩, by omega,
    by rw [hpow]; exact pow2_le_self_of_le23 hp1_le, Or.inr (by omega)⟩

theorem dense_hv551_init {cap : Nat} {v547 g_len : BitVec 64}
    (hcap : cap < 2 ^ 64) (h56 : v547.toNat + 56 ≤ cap - g_len.toNat) :
    (BitVec.ofNat 64 cap - v547).toNat = cap - v547.toNat ∧
      (BitVec.ofNat 64 cap - v547 - g_len).toNat = cap - v547.toNat - g_len.toNat ∧
      3 * (16#64 : BitVec 64).toNat + 8 ≤ cap - v547.toNat - g_len.toNat := by
  have h551 : (BitVec.ofNat 64 cap - v547).toNat = cap - v547.toNat := by
    rw [bv64_sub_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  have h552 : (BitVec.ofNat 64 cap - v547 - g_len).toNat = cap - v547.toNat - g_len.toNat := by
    rw [bv64_sub_toNat (by rw [h551]; omega), h551]
  exact ⟨h551, h552, by rw [show (16#64 : BitVec 64).toNat = 16 from rfl]; omega⟩

theorem dense_sub_chain {cap : Nat} {v547 v554 g_len : BitVec 64}
    (hv551 : (BitVec.ofNat 64 cap - v547).toNat = cap - v547.toNat)
    (hv3 : 3 * v554.toNat + 8 ≤ cap - v547.toNat - g_len.toNat) :
    let v551 := BitVec.ofNat 64 cap - v547
    let v556 := v551 - v554
    let v557 := v556 - v554
    let v558 := v557 - v554
    let v559 := v558 - (8 : BitVec 64)
    v556.toNat = cap - v547.toNat - v554.toNat ∧
      v557.toNat = cap - v547.toNat - 2 * v554.toNat ∧
      v558.toNat = cap - v547.toNat - 3 * v554.toNat ∧
      v559.toNat = cap - v547.toNat - 3 * v554.toNat - 8 := by
  intro v551 v556 v557 v558 v559
  have h556 : v556.toNat = cap - v547.toNat - v554.toNat := by
    rw [bv64_sub_toNat (by rw [hv551]; omega), hv551]
  have h557 : v557.toNat = cap - v547.toNat - 2 * v554.toNat := by
    rw [bv64_sub_toNat (by rw [h556]; omega), h556]; omega
  have h558 : v558.toNat = cap - v547.toNat - 3 * v554.toNat := by
    rw [bv64_sub_toNat (by rw [h557]; omega), h557]; omega
  have h559 : v559.toNat = cap - v547.toNat - 3 * v554.toNat - 8 := by
    rw [bv64_sub_toNat (by rw [h558, show (8 : BitVec 64).toNat = 8 from rfl]; omega), h558]
    rfl
  exact ⟨h556, h557, h558, h559⟩

theorem dense_ht_clr_step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sk : FullState} {scr0 : List (BitVec 32)} {v547 v551 v554 v561 g_len k : BitVec 64}
    (hdsk : FullDenseInvW c F0 F_cur sk) (hscr_lt31 : c.scratch_cap < 2 ^ 31)
    (hv551 : v551.toNat = c.scratch_cap - v547.toNat) (hle561 : v561.toNat ≤ v547.toNat)
    (hv554_3 : 3 * v554.toNat + 8 ≤ c.scratch_cap - v547.toNat - g_len.toNat)
    (hk_lt : k.toNat < v561.toNat)
    (hpref_k : ∀ idx, idx < g_len.toNat → sk.scratch.scratch_buf[idx]? = scr0[idx]?)
    (hht_k : ∀ t, t < k.toNat → sk.scratch.scratch_buf[v551.toNat + t]? = some 4294967295#32) :
    let scr' := sk.scratch.scratch_buf.set (v551 + k).toNat 4294967295#32
    (v551 + k).toNat = v551.toNat + k.toNat ∧
      (v551 + k).toNat < sk.scratch.scratch_buf.length ∧
      (k + 1#64).toNat = k.toNat + 1 ∧
      v561.toNat - (k + 1#64).toNat < v561.toNat - k.toNat ∧
      (k + 1#64).toNat ≤ v561.toNat ∧
      FullDenseInvW c F0 F_cur
        { core := sk.core, scratch := { sk.scratch with scratch_buf := scr' } } ∧
      (∀ idx, idx < g_len.toNat → scr'[idx]? = scr0[idx]?) ∧
      (∀ t, t < (k + 1#64).toNat → scr'[v551.toNat + t]? = some 4294967295#32) := by
  intro scr'
  have hk_idx : (v551 + k).toNat = v551.toNat + k.toNat := by
    rw [BitVec.toNat_add, hv551]; exact Nat.mod_eq_of_lt (by omega)
  have hk_len : (v551 + k).toNat < sk.scratch.scratch_buf.length := by
    rw [hdsk.1.scratch_ok.scratch_buf_len, hk_idx, hv551]; omega
  have hk1 : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_lt (by omega)
  refine ⟨hk_idx, hk_len, hk1, by omega, by omega,
    fullDenseInvW_with_scr hdsk (scr' := scr')
      (by rw [List.length_set, hdsk.1.scratch_ok.scratch_buf_len]),
    fun idx hidx => ?_, fun t ht => ?_⟩
  · dsimp only [scr']
    rw [List.getElem?_set_ne (by rw [hk_idx, hv551]; omega)]
    exact hpref_k idx hidx
  · dsimp only [scr']; by_cases htk : t = k.toNat
    · subst htk; rw [← hk_idx, List.getElem?_set_self hk_len]
    · rw [List.getElem?_set_ne (by rw [hk_idx]; omega)]; exact hht_k t (by omega)

theorem dense_ctrl_addrs {cap len : Nat} {v547 v554 v559 g_len : BitVec 64}
    (hlen : len = cap) (hcap : cap < 2 ^ 31)
    (hv559 : v559.toNat = cap - v547.toNat - 3 * v554.toNat - 8)
    (hv3 : 3 * v554.toNat + 8 ≤ cap - v547.toNat - g_len.toNat) :
    (v559.toNat < len ∧
      (v559 + OfNat.ofNat 1).toNat < len ∧ (v559 + OfNat.ofNat 2).toNat < len ∧
      (v559 + OfNat.ofNat 3).toNat < len ∧ (v559 + OfNat.ofNat 4).toNat < len ∧
      (v559 + OfNat.ofNat 5).toNat < len ∧ (v559 + OfNat.ofNat 6).toNat < len ∧
      (v559 + OfNat.ofNat 7).toNat < len) ∧
      (v559 + OfNat.ofNat 1).toNat = v559.toNat + 1 ∧
      (v559 + OfNat.ofNat 2).toNat = v559.toNat + 2 ∧
      (v559 + OfNat.ofNat 3).toNat = v559.toNat + 3 ∧
      (v559 + OfNat.ofNat 4).toNat = v559.toNat + 4 ∧
      (v559 + OfNat.ofNat 5).toNat = v559.toNat + 5 ∧
      (v559 + OfNat.ofNat 6).toNat = v559.toNat + 6 ∧
      (v559 + OfNat.ofNat 7).toNat = v559.toNat + 7 := by
  have hc1 := bv64_add_imm_lt v559 1 (by decide) (by rw [hv559]; omega)
  have hc2 := bv64_add_imm_lt v559 2 (by decide) (by rw [hv559]; omega)
  have hc3 := bv64_add_imm_lt v559 3 (by decide) (by rw [hv559]; omega)
  have hc4 := bv64_add_imm_lt v559 4 (by decide) (by rw [hv559]; omega)
  have hc5 := bv64_add_imm_lt v559 5 (by decide) (by rw [hv559]; omega)
  have hc6 := bv64_add_imm_lt v559 6 (by decide) (by rw [hv559]; omega)
  have hc7 := bv64_add_imm_lt v559 7 (by decide) (by rw [hv559]; omega)
  exact ⟨⟨by rw [hlen, hv559]; omega,
    by rw [hc1, hlen, hv559]; omega, by rw [hc2, hlen, hv559]; omega,
    by rw [hc3, hlen, hv559]; omega, by rw [hc4, hlen, hv559]; omega,
    by rw [hc5, hlen, hv559]; omega, by rw [hc6, hlen, hv559]; omega,
    by rw [hc7, hlen, hv559]; omega⟩, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩

theorem dense_ctrl_bundle {maxA : Nat} {F_cur : List (List Nat)} {c : FullCfg}
    {cv p : Nat} {scr0 scr : List (BitVec 32)}
    {g_len v32 v547 v551 v554 v556 v557 v558 v559 v561 k : BitVec 64}
    (hlen : scr.length = c.scratch_cap) (hscr_lt31 : c.scratch_cap < 2 ^ 31)
    (hpref : ∀ idx, idx < g_len.toNat → scr[idx]? = scr0[idx]?)
    (hht_k : ∀ t, t < k.toNat → scr[v551.toNat + t]? = some 4294967295#32)
    (hk_ge : ¬k.toNat < v561.toNat) (hgl_le : g_len.toNat ≤ v32.toNat)
    (hv32_cap : v32.toNat ≤ 67108863)
    (hp4 : 4 ≤ p) (hp21 : p ≤ 21) (hv554_p : v554.toNat = 2 ^ p)
    (hv554_max : v554.toNat ≤ congOccBktMax)
    (hv554_3 : 3 * v554.toNat + 8 ≤ c.scratch_cap - v547.toNat - g_len.toNat)
    (hpos561 : 0 < v561.toNat) (hle561 : v561.toNat ≤ v547.toNat)
    (hmax561 : v561.toNat ≤ 8388608)
    (hv551 : v551.toNat = c.scratch_cap - v547.toNat)
    (hv556 : v556.toNat = c.scratch_cap - v547.toNat - v554.toNat)
    (hv557 : v557.toNat = c.scratch_cap - v547.toNat - 2 * v554.toNat)
    (hv558 : v558.toNat = c.scratch_cap - v547.toNat - 3 * v554.toNat)
    (hv559 : v559.toNat = c.scratch_cap - v547.toNat - 3 * v554.toNat - 8) :
    let scr' :=
      (((((((scr.set v559.toNat (BitVec.setWidth 32 v554)).set (v559.toNat + 1)
        (BitVec.setWidth 32 v556)).set (v559.toNat + 2)
        (BitVec.setWidth 32 v557)).set (v559.toNat + 3)
        (BitVec.setWidth 32 v558)).set (v559.toNat + 4) 0#32).set
        (v559.toNat + 5) 0#32).set (v559.toNat + 6)
        (BitVec.setWidth 32 v551)).set (v559.toNat + 7)
        (BitVec.setWidth 32 v561)
    scr'.length = c.scratch_cap ∧
      CongCtrlLayout c scr' g_len.toNat v559.toNat v554.toNat v556.toNat v557.toNat v558.toNat
        v551.toNat v561.toNat ∧
      (∀ idx, idx < g_len.toNat → scr'[idx]? = scr0[idx]?) ∧
      CongHtInv maxA F_cur cv scr0 scr' g_len.toNat v551.toNat v561.toNat := by
  have h232 : 2 ^ 31 < 2 ^ 32 := by decide
  exact dense_ctrl_setup_ok hlen hpref (fun t ht => hht_k t (by omega))
    (by rw [hv559]; omega) (by rw [hv559, hv558]; omega) (by rw [hv559]; omega) (by omega)
    (bv32_trunc_eq_ofNat v554 (by omega))
    (bv32_trunc_eq_ofNat v556 (by rw [hv556]; omega))
    (bv32_trunc_eq_ofNat v557 (by rw [hv557]; omega))
    (bv32_trunc_eq_ofNat v558 (by rw [hv558]; omega))
    (bv32_trunc_eq_ofNat v551 (by rw [hv551]; omega))
    (bv32_trunc_eq_ofNat v561 (by omega))
    (by omega) hp21 hv554_p hv554_max hpos561
    (by rw [hv558, hv557]; omega) (by rw [hv557, hv556]; omega)
    (by rw [hv556, hv551]; omega) (by rw [hv551]; omega)

def FullMemNoScr (c : FullCfg) (s : FullState) : Mem 64 → Prop :=
  dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur s.core.d_val ⋆
    array64 (c.hdr + 32) (hdrTailWords c s) ⋆ FullCoreArrays c s.core ⋆
    (FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
      FullScrMetaArrs c s.scratch ⋆
      (array (t := i32) c.pDelayed s.scratch.delayed ⋆
        array (t := i32) c.pRedRefs s.scratch.red_refs ⋆
        array (t := i32) c.pExtendStk s.scratch.extend_stk)) ⋆ c.pad

theorem fullMem_split_scr {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (FullMem c s ⋆ R) m) :
    (array (t := i32) c.pScratchBuf s.scratch.scratch_buf ⋆ (FullMemNoScr c s ⋆ R)) m := by
  unfold FullMem FullScratchArrays FullScrDynArrs at h
  unfold FullMemNoScr
  have h1 : (((dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc)
      s.core.d_cur s.core.d_val ⋆ array64 (c.hdr + 32) (hdrTailWords c s) ⋆
      FullCoreArrays c s.core ⋆
      (FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
        FullScrMetaArrs c s.scratch ⋆
        (array (t := i32) c.pDelayed s.scratch.delayed ⋆
          array (t := i32) c.pRedRefs s.scratch.red_refs ⋆
          array (t := i32) c.pExtendStk s.scratch.extend_stk))) ⋆
      array (t := i32) c.pScratchBuf s.scratch.scratch_buf) ⋆ (c.pad ⋆ R)) m := by
    simpa only [sep_assoc] using h
  rw [sep_comm _ (array (t := i32) c.pScratchBuf s.scratch.scratch_buf), sep_assoc] at h1
  simpa only [sep_assoc] using h1

theorem fullMem_join_scr {c : FullCfg} {s : FullState} {scr' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array (t := i32) c.pScratchBuf scr' ⋆ (FullMemNoScr c s ⋆ R)) m) :
    (FullMem c { core := s.core, scratch := { s.scratch with scratch_buf := scr' } } ⋆ R) m := by
  let s' : FullState := { core := s.core, scratch := { s.scratch with scratch_buf := scr' } }
  have heq1 : hdrTailWords c s' = hdrTailWords c s := rfl
  have heq2 : FullScrByteArrs c s'.scratch = FullScrByteArrs c s.scratch := rfl
  have heq3 : FullScrU32A c s'.scratch = FullScrU32A c s.scratch := rfl
  have heq4 : FullScrWksArrs c s'.scratch = FullScrWksArrs c s.scratch := rfl
  have heq5 : FullScrMetaArrs c s'.scratch = FullScrMetaArrs c s.scratch := rfl
  change (FullMem c s' ⋆ R) m
  unfold FullMem FullScratchArrays FullScrDynArrs
  rw [heq1, heq2, heq3, heq4, heq5]
  unfold FullMemNoScr at h
  have h1 : (array (t := i32) c.pScratchBuf scr' ⋆
      ((dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc)
        s.core.d_cur s.core.d_val ⋆ array64 (c.hdr + 32) (hdrTailWords c s) ⋆
        FullCoreArrays c s.core ⋆
        (FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
          FullScrMetaArrs c s.scratch ⋆
          (array (t := i32) c.pDelayed s.scratch.delayed ⋆
            array (t := i32) c.pRedRefs s.scratch.red_refs ⋆
            array (t := i32) c.pExtendStk s.scratch.extend_stk))) ⋆ (c.pad ⋆ R))) m := by
    simpa only [sep_assoc] using h
  rw [← sep_assoc, sep_comm (array (t := i32) c.pScratchBuf scr')] at h1
  simpa only [sep_assoc] using h1

theorem arr32_store_step {Γ : Env} {Q : Post [i64]} {X : XPost} {base i : BitVec 64}
    {v : BitVec 32} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {e : Expr Val Cont [i64]}
    (hm : (array (t := i32) base scr ⋆ R) m) (hi : i.toNat < scr.length)
    (hk : ∀ m', (array (t := i32) base (scr.set i.toNat v) ⋆ R) m' → wp Γ Q X e m') :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var (base + i * 4)) e) m := by
  c0_hstep
  exact hk _ (by assumption)

theorem arr32_store0_step {Γ : Env} {Q : Post [i64]} {X : XPost} {base i : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {e : Expr Val Cont [i64]}
    (hm : (array (t := i32) base scr ⋆ R) m) (hi : i.toNat < scr.length)
    (hk : ∀ m', (array (t := i32) base (scr.set i.toNat 0#32) ⋆ R) m' → wp Γ Q X e m') :
    wp Γ Q X (Expr.store (t := i32) (Arg.imm 0) (Arg.var (base + i * 4)) e) m := by
  c0_hstep
  exact hk _ (by assumption)

theorem dense_defrag_inv {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hd : FullDenseInvW c F0 F_cur s)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : Nat}
    (hlen' : ({ s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := 0#64 }
      scratch := { s.scratch with wsort := wsort' } } : FullState).LengthsOk c)
    (hlay' : WatchStackLayout
      { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := 0#64 })
    (hslices : ∀ l < 2 * s.core.cur_vars,
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := 0#64 } l =
        fullWatchSize s l ∧
      ∀ k < fullWatchSize s l,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := 0#64 } l + k]? =
          s.core.wstk[fullWatchOff s l + k]?) :
    FullDenseInvW c F0 F_cur
      { s with
        core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := 0#64 }
        scratch := { s.scratch with wsort := wsort' } } := by
  let k' : FullCoreState :=
    { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := 0#64 }
  have hdw := fid_denseWatchesInv hd
  have hrefl : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  have hdw' : DenseWatchesInv F_cur k' := ⟨hlay', fun l hl => by
    obtain ⟨hsz, hpre⟩ := hslices l hl
    rw [hsz]
    exact DenseWatchSliceOk.relocate (k := s.core) (k' := k') hrefl (Nat.le_refl _)
      (fun _ r => r) hpre (hdw.slices l hl)⟩
  have hwat' : ModeWatchesInv F_cur k' := by
    unfold ModeWatchesInv
    simp only [show k'.dense_mode = s.core.dense_mode from rfl, hd.2.2.2.2.2.2, ↓reduceIte]
    exact hdw'
  exact ⟨hlen',
    { hd.2.1 with
      arena := { hd.2.1.arena with len_ok := hd.2.1.arena.len_ok }
      watches := hwat'
      bcp_ok := ⟨hd.2.1.bcp_ok.srch_ok, fun hdm' => by
        have hdm_ne : ¬ k'.dense_mode = 0#64 := by
          simp only [show k'.dense_mode = s.core.dense_mode from rfl,
            hd.2.2.2.2.2.2, not_false_eq_true]
        exact absurd hdm' hdm_ne⟩ },
    hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩

@[expose] def fid_cong_flush_defrag_expr {V : Ty → Type} {L : List Ty → Type}
    (h nlits pWvec pWstk : V i64) (k_after : Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var pi.1, (.var nlits, ()))⟩ fun pc1 =>
     .jnz (.var pc1.1)
       (.let_ ⟨.shl i64, (.var pi.1, (.imm 1, ()))⟩ fun pw1 =>
        ld32 pWvec pw1.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
        .let_ ⟨.shl i64, (.var pi.1, (.imm 1, ()))⟩ fun pw2 =>
        .let_ ⟨.add i64, (.var pw2.1, (.imm 1, ()))⟩ fun pw3 =>
        ld32 pWvec pw3.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
        .group (sig := [[]]) (fun _ => .cons (fun _ =>
           .let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ()))
           .nil) fun Jocc =>
        .let_ ⟨.cmp .ugt i64 .bool rfl, (.var wsz.1, (.imm 0, ()))⟩ fun pc2 =>
        .jnz (.var pc2.1)
          (.let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
           .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
             .let_ ⟨.cmp .ult i64 .bool rfl, (.var pw.1, (.var wend.1, ()))⟩ fun pwc =>
             .jnz (.var pwc.1)
               (ld32 pWstk pw.1 fun w0 =>
                .group (sig := [[i64, i64]]) (fun _ => .cons (fun pwif =>
                   .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
                .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pm1 =>
                .let_ ⟨.cmp .ne i32 .bool rfl, (.var pm1.1, (.imm 0, ()))⟩ fun pm2 =>
                .jnz (.var pm2.1)
                  (.let_ ⟨.mul i64, (.var pw.2.1, (.imm 4, ()))⟩ fun pq1 =>
                   .let_ ⟨.add i64, (.var pWstk, (.var pq1.1, ()))⟩ fun pq2 =>
                   .store (t := i32) (.var w0) (.var pq2.1)
                     (.let_ ⟨.add i64, (.var pw.2.1, (.imm 1, ()))⟩ fun wq1 =>
                      .let_ ⟨.add i64, (.var pw.1, (.imm 1, ()))⟩ fun wp1 =>
                      .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
                  (.let_ ⟨.add i64, (.var pw.1, (.imm 2, ()))⟩ fun wp2 =>
                   .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
               (.let_ ⟨.shl i64, (.var pi.1, (.imm 1, ()))⟩ fun q1 =>
                .let_ ⟨.add i64, (.var q1.1, (.imm 1, ()))⟩ fun q2 =>
                .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
                .let_ ⟨.add i64, (.var pWvec, (.var q3.1, ()))⟩ fun q4 =>
                .let_ ⟨.sub i64, (.var pw.2.1, (.var woff.1, ()))⟩ fun q5 =>
                .let_ ⟨.trunc 64 32, (.var q5.1, ())⟩ fun q6 =>
                .store (t := i32) (.var q6.1) (.var q4.1)
                  (.group (sig := [[i64]]) (fun _ => .cons (fun _ => .jump Jocc.1 ()) .nil)
                   fun Jwu =>
                   .let_ ⟨.cmp .ult i64 .bool rfl, (.var pw.2.1, (.var wend.1, ()))⟩ fun qc =>
                   .jnz (.var qc.1)
                     (.let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu1 =>
                      .load i64 (.var pu1.1) fun wus =>
                      .let_ ⟨.sub i64, (.var wend.1, (.var pw.2.1, ()))⟩ fun pu2 =>
                      .let_ ⟨.add i64, (.var wus, (.var pu2.1, ()))⟩ fun pu3 =>
                      .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu4 =>
                      .store (t := i64) (.var pu3.1) (.var pu4.1)
                        (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                           .let_ ⟨.cmp .ult i64 .bool rfl, (.var pf.1, (.var wend.1, ()))⟩
                           fun pfc => .jnz (.var pfc.1)
                             (.let_ ⟨.mul i64, (.var pf.1, (.imm 4, ()))⟩ fun pf1 =>
                              .let_ ⟨.add i64, (.var pWstk, (.var pf1.1, ()))⟩ fun pf2 =>
                              .store (t := i32) (.imm 4294967295) (.var pf2.1)
                                (.let_ ⟨.add i64, (.var pf.1, (.imm 1, ()))⟩ fun pf3 =>
                                 .jump Jf.1 (.var pf3.1, ())))
                             (.jump Jwu.1 (.var pf.1, ()))) .nil)
                         fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                     (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
           fun Jw => .jump Jw.1 (.var woff.1, (.var woff.1, ())))
          (.jump Jocc.1 ()))
       (.group (sig := [[]]) (fun _ => .cons (fun _ => k_after) .nil) fun Jdf =>
        .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun d1 =>
        .load i64 (.var d1.1) fun wu =>
        .let_ ⟨.mul i64, (.var wu, (.imm 2, ()))⟩ fun d2 =>
        .let_ ⟨.add i64, (.var h, (.imm 40, ()))⟩ fun d3 =>
        .load i64 (.var d3.1) fun wc =>
        .let_ ⟨.cmp .ugt i64 .bool rfl, (.var d2.1, (.var wc, ()))⟩ fun dc =>
        .jnz (.var dc.1)
          (.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (.var h, ())
            fun _ => .jump Jdf.1 ())
          (.jump Jdf.1 ())))
     .nil) fun Ji => .jump Ji.1 (.imm 0, ())

theorem fid_cong_flush_defrag_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" fullWstackDefragSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s5 : FullState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m5 : Mem 64}
    {nlits pWvec pWstk hdr : Val i64} {k_after : Expr Val Cont [i64]}
    (hhdr : hdr = c.hdr) (hpWvec : pWvec = c.pWvec) (hpWstk : pWstk = c.pWstk)
    (hnlits : nlits.toNat = 2 * s5.core.cur_vars)
    (hd5 : FullDenseInvW c F0 F_cur s5) (hm5 : (FullMem c s5 ⋆ R) m5)
    (hk_after : ∀ sd md, FullDenseInvW c F0 F_cur sd →
      sd.core.cur_vars = s5.core.cur_vars → sd.core.fuel = s5.core.fuel →
      sd.core.repr = s5.core.repr → (FullMem c sd ⋆ R) md →
      wp Γ Q X k_after md) :
    wp Γ Q X (fid_cong_flush_defrag_expr hdr nlits pWvec pWstk k_after) m5 := by
  subst hhdr hpWvec hpWstk
  unfold fid_cong_flush_defrag_expr
  have hmx := c.hmaxv; have hwc := c.hwcap; unfold dimacsBound at hmx hwc
  refine wp_loop_inv (ts := [i64])
    (Inv := fun (li, ()) mf => ∃ sf : FullState,
      li.toNat ≤ 2 * s5.core.cur_vars ∧ FullDenseInvW c F0 F_cur sf ∧
      sf.core.cur_vars = s5.core.cur_vars ∧ sf.core.fuel = s5.core.fuel ∧
      sf.core.repr = s5.core.repr ∧ (FullMem c sf ⋆ R) mf)
    (μ := fun (li, ()) _ => 2 * s5.core.cur_vars - li.toNat)
    (fun Jfl hJfl => by
      c0_hsteps!; exact hJfl (0#64, ()) m5 ⟨s5, Nat.zero_le _, hd5, rfl, rfl, rfl, hm5⟩)
    (fun Jfl ⟨li, ⟨⟩⟩ mf ⟨sf, hli_le, hdf, hcvf, hflf, hreprf, hmf⟩ ihfl => ?_)
  c0_hsplit; rotate_left 1
  · refine wp_join_group
      (fun () md => ∃ sd : FullState, FullDenseInvW c F0 F_cur sd ∧
        sd.core.cur_vars = s5.core.cur_vars ∧ sd.core.fuel = s5.core.fuel ∧
        sd.core.repr = s5.core.repr ∧ (FullMem c sd ⋆ R) md)
      (fun _ ⟨⟩ md ⟨sd, hdd, hcvd, hfld, hreprd, hmd⟩ => by
        c0_hsteps!; exact hk_after sd md hdd hcvd hfld hreprd hmd)
      (fun Jdf hJdf => by
        c0_hsplit
        · clear hc; c0_hstraight; c0_hcall hDefrag
          refine ⟨c, sf, R, rfl, hdf.1, (fid_denseWatchesInv hdf).layout, hmf,
            fun wvec' wstk' wlen' wsort' md hlen' hlay' _ hslices hmd => ?_⟩
          let sd : FullState :=
            { sf with
              core := { sf.core with
                wvec := wvec', wstk := wstk', wlen := wlen', wusable := 0#64 }
              scratch := { sf.scratch with wsort := wsort' } }
          have hdd' := dense_defrag_inv hdf hlen' hlay' hslices
          c0_hsteps!; exact hJdf () md ⟨sd, hdd', hcvf, hflf, hreprf, hmd⟩
        · c0_hsteps!; exact hJdf () mf ⟨sf, hdf, hcvf, hflf, hreprf, hmf⟩)
  have hli_lt : li.toNat < 2 * sf.core.cur_vars := by
    have h : li.toNat < nlits.toNat := hc; omega
  clear hc
  have hcv_le_f : sf.core.cur_vars ≤ c.max_vars := hdf.1.core_ok.cur_vars_le
  have hli1 : (li + 1#64).toNat = li.toNat + 1 := bv64_add1_lt (by omega)
  have hli_wv0 : (li <<< 1#64).toNat = 2 * li.toNat := bv64_shl1_lt (by omega)
  have hli_wv1 : (li <<< 1#64 + 1#64).toNat = 2 * li.toNat + 1 := bv64_shl1_add1_lt (by omega)
  have hli_wv0_len : (li <<< 1#64).toNat < sf.core.wvec.length := by
    rw [hli_wv0, hdf.1.core_ok.wvec_len]; omega
  have hli_wv1_len : (li <<< 1#64 + 1#64).toNat < sf.core.wvec.length := by
    rw [hli_wv1, hdf.1.core_ok.wvec_len]; omega
  have hdw_f := fid_denseWatchesInv hdf
  have hbd_f : fullWatchOffCore sf.core li.toNat + fullWatchSizeCore sf.core li.toNat ≤
      c.wcap := by
    have := hdw_f.layout.bounds li.toNat hli_lt; have := hdf.1.core_ok.wlen_le; omega
  let woff := BitVec.setWidth 64 (sf.core.wvec[(li <<< 1#64).toNat]'hli_wv0_len)
  let wsz := BitVec.setWidth 64 (sf.core.wvec[(li <<< 1#64 + 1#64).toNat]'hli_wv1_len)
  have hwoff_n : woff.toNat = fullWatchOffCore sf.core li.toNat := by
    dsimp only [woff, fullWatchOffCore]; rw [bv_zext32_toNat]
    rw [List.getElem?_eq_getElem (by rw [← hli_wv0]; exact hli_wv0_len), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr hli_wv0 _ _)
  have hwsz_n : wsz.toNat = fullWatchSizeCore sf.core li.toNat := by
    dsimp only [wsz, fullWatchSizeCore]; rw [bv_zext32_toNat]
    rw [List.getElem?_eq_getElem (by rw [← hli_wv1]; exact hli_wv1_len), Option.getD_some]
    exact congrArg BitVec.toNat (list_getElem_congr hli_wv1 _ _)
  let wend := woff + wsz
  have hwend_n : wend.toNat = woff.toNat + wsz.toNat := by
    dsimp only [wend]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hwend_hc := fid_flush_wend_hc (li := li) (wend := wend) hdf.1.core_ok.wvec_len
    (by omega) (by omega) (by rw [hwend_n, hwoff_n, hwsz_n])
    (by rw [hdf.1.core_ok.wvec_len]; bv_omega) (by rw [hdf.1.core_ok.wvec_len]; bv_omega)
  have hwend_bv := fid_flush_wend_bv (li := li) (wend := wend) hdf.1.core_ok.wvec_len
    (by omega) (by omega) (by rw [hwend_n, hwoff_n, hwsz_n])
    (by rw [hdf.1.core_ok.wvec_len]; bv_omega) (by rw [hdf.1.core_ok.wvec_len]; bv_omega)
  c0_hsteps_nogrp
  refine wp_join_group (ts := []) (fun () mf2 => ∃ sf2 : FullState,
    FullDenseInvW c F0 F_cur sf2 ∧ sf2.core.cur_vars = s5.core.cur_vars ∧
    sf2.core.fuel = s5.core.fuel ∧ sf2.core.repr = s5.core.repr ∧
    (FullMem c sf2 ⋆ R) mf2)
    (fun _ ⟨⟩ mf2 ⟨sf2, hd2, hcv2f, hfl2f, hrepr2f, hmf2⟩ => by
      c0_hsteps!; exact ihfl (li + 1#64, ()) mf2 (by dsimp only; omega)
        ⟨sf2, by omega, hd2, hcv2f, hfl2f, hrepr2f, hmf2⟩) ?_
  intro Jfl2 hJfl2; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJfl2 () mf ⟨sf, hdf, hcvf, hflf, hreprf, hmf⟩
  clear hc; c0_hsteps_nogrp
  let FlushInv (wp wq : Val i64) (mw : Mem 64) : Prop :=
    ∃ wstk1 : List (BitVec 32), woff.toNat ≤ wq.toNat ∧ wq.toNat ≤ wp.toNat ∧
      wp.toNat ≤ wend.toNat ∧ wstk1.length = c.wcap ∧
      (∀ idx, idx < woff.toNat ∨ wp.toNat ≤ idx → wstk1[idx]? = sf.core.wstk[idx]?) ∧
      DenseWatchSliceOk F_cur sf.core li.toNat wp.toNat (wend.toNat - wp.toNat) ∧
      DenseWatchSliceOk F_cur { sf.core with wstk := wstk1 } li.toNat woff.toNat
        (wq.toNat - woff.toNat) ∧
      (FullMem c { sf with core := { sf.core with wstk := wstk1 } } ⋆ R) mw
  refine wp_loop_inv (ts := [i64, i64]) (fun (wp, wq, ()) mw => FlushInv wp wq mw)
    (fun (wp, _, ()) _ => wend.toNat - wp.toNat)
    (fun Jw hJw => by
      c0_hsteps!; exact hJw (woff, woff, ()) mf ⟨sf.core.wstk, Nat.le_refl _, Nat.le_refl _,
        by omega, hdf.1.core_ok.wstk_len_arr, fun _ _ => rfl,
        by rw [hwend_n, Nat.add_sub_cancel_left, hwoff_n, hwsz_n]
           exact hdw_f.slices li.toNat hli_lt,
        by rw [Nat.sub_self]; exact .empty, hmf⟩)
    (fun Jw ⟨wp, wq, ⟨⟩⟩ mw ⟨wstk1, hwq_lo, hwq_wp, hwp_end, hwl1, hkeep1, hsl_rem,
      hsl_pre, hmw⟩ ihw => ?_)
  c0_hsplit
  · have hwp_lt : wp.toNat < wend.toNat := hwend_hc ▸ hc
    have hwp_arr : wp.toNat < wstk1.length := by omega
    have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 := bv64_add1_lt (by omega)
    clear hc; c0_hsteps_nogrp
    refine wp_join_group (ts := [i64, i64])
      (fun (wp', wq', ()) mw' => wp.toNat < wp'.toNat ∧ FlushInv wp' wq' mw')
      (fun _ ⟨wp', wq', ⟨⟩⟩ mw' ⟨_, hinv⟩ => by
        c0_hsteps!; exact ihw (wp', wq', ()) mw' (by dsimp only; omega) hinv) ?_
    intro Jwif hJwif; c0_hsplit
    · have hwq1 : (wq + 1#64).toNat = wq.toNat + 1 := bv64_add1_lt (by omega)
      have hwq_arr : wq.toNat < wstk1.length := by omega
      have hstep := fid_flush_bin_step hwl1 (by rw [← hwoff_n]; exact hwq_lo) hwq_wp hwp_lt
        (by omega) (by simpa only [hwoff_n] using hkeep1) hsl_rem
        (by simpa only [hwoff_n] using hsl_pre) (List.getElem?_eq_getElem hwp_arr) hc
      clear hc; c0_hsteps!; exact hJwif (wp + 1#64, wq + 1#64, ()) _ ⟨by omega,
        _, by omega, by omega, by omega, hstep.1,
        by rw [hwp1]; simpa only [hwoff_n] using hstep.2.1,
        by rw [hwp1]; exact hstep.2.2.1, by rw [hwq1]; simpa only [hwoff_n] using hstep.2.2.2,
        hm⟩
    · have hw0_z : (wstk1[wp.toNat]'hwp_arr) &&& 0x80000000#32 = 0#32 := hc
      have hw0_s : sf.core.wstk[wp.toNat]? = some (wstk1[wp.toNat]'hwp_arr) := by
        rw [← List.getElem?_eq_getElem hwp_arr]
        exact (hkeep1 wp.toNat (Or.inr (Nat.le_refl _))).symm
      obtain ⟨w0', hw0', _, hocc⟩ := fid_denseWatchSlice_step hwp_lt hsl_rem
      rw [hw0_s] at hw0'; cases hw0'; obtain ⟨_, _, hrest⟩ := hocc hw0_z
      have hwp2 : (wp + 2#64).toNat = wp.toNat + 2 := bv64_add2_lt (by omega)
      clear hc; c0_hsteps!; exact hJwif (wp + 2#64, wq, ()) mw ⟨by omega,
        wstk1, hwq_lo, by omega, by omega, hwl1,
        fun idx hidx => hkeep1 idx (by rw [hwp2] at hidx; omega), by rw [hwp2]; exact hrest,
        hsl_pre, hmw⟩
  have hwp_eq : wp.toNat = wend.toNat := by rw [hwend_hc] at hc; omega
  clear hc Jw ihw hsl_rem
  have hwv1_s : (li <<< 1#64 + 1#64).toNat < sf.core.wvec.length := hli_wv1_len
  let new_sz : Nat := wq.toNat - woff.toNat
  have hnsz_le : new_sz ≤ fullWatchSizeCore sf.core li.toNat := by omega
  have hset_sz' := fun hidx => fid_flush_set_sz hdf.1.core_ok.wvec_len (by omega) (by omega)
    hwoff_n hwq_lo (by omega) hidx
  clear hwp_eq hwq_wp hwp_end; c0_hsteps_nogrp
  refine wp_join_group (ts := [i64])
    (fun (_wq', ()) mw2 => ∃ wstk2 : List (BitVec 32), wstk2.length = c.wcap ∧
      (∀ idx, idx < woff.toNat ∨ wend.toNat ≤ idx → wstk2[idx]? = sf.core.wstk[idx]?) ∧
      DenseWatchSliceOk F_cur { sf.core with wstk := wstk2 } li.toNat woff.toNat new_sz ∧
      (FullMem c { sf with core := { sf.core with
        wvec := sf.core.wvec.set (li <<< 1#64 + 1#64).toNat (BitVec.ofNat 32 new_sz),
        wstk := wstk2, wusable := sf.core.wusable + (wend - wq) } } ⋆ R) mw2)
    (fun _ ⟨_wq', ⟨⟩⟩ mw2 ⟨wstk2, hwl2, hout2, hsl2, hmw2⟩ => by
      have hd_f2 := fid_dense_shrink_slice_inv hdf hli_lt hnsz_le hwl2
        (sf.core.wusable + (wend - wq))
        (by simpa only [hwoff_n, hwend_n, hwsz_n] using hout2)
        (by simpa only [hwoff_n] using hsl2)
      rw [← hli_wv1] at hd_f2; exact hJfl2 () mw2 ⟨_, hd_f2, hcvf, hflf, hreprf, hmw2⟩)
    (fun Jwu hJwu => by
      c0_hsplit; rotate_left 1
      · have hq_eq : wq = wend := BitVec.eq_of_toNat_eq (by
          dsimp only [new_sz] at hnsz_le; omega)
        have hdz : sf.core.wusable + (wend - wq) = sf.core.wusable := by simp [hq_eq]
        c0_hsteps!
        exact hJwu (wq, ()) _ ⟨wstk1, hwl1, fun idx hidx => hkeep1 idx (by omega), hsl_pre,
          (congrArg (fun st => (FullMem c st ⋆ R) _) (by
            dsimp only; congr 1; congr 1
            · exact hdz.symm
            · congr 1
              simp only [show (li <<< (1 : Nat)).toNat = 2 * li.toNat % 2 ^ 64 from by
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]]
              exact hset_sz' (by rw [hdf.1.core_ok.wvec_len]; omega))).mp hm⟩
      clear hc; c0_hsteps_nogrp
      refine wp_loop_inv (ts := [i64])
        (fun (wq2, ()) mw2 => ∃ wstk2 : List (BitVec 32), wq.toNat ≤ wq2.toNat ∧
          wq2.toNat ≤ wend.toNat ∧ wstk2.length = c.wcap ∧
          (∀ idx, idx < wq.toNat ∨ wend.toNat ≤ idx → wstk2[idx]? = wstk1[idx]?) ∧
          (FullMem c { sf with core := { sf.core with
            wvec := sf.core.wvec.set (li <<< 1#64 + 1#64).toNat (BitVec.ofNat 32 new_sz),
            wstk := wstk2, wusable := sf.core.wusable + (wend - wq) } } ⋆ R) mw2)
        (fun (wq2, ()) _ => wend.toNat - wq2.toNat)
        (fun Jf hJf => by
          c0_hsteps!
          exact hJf (wq, ()) _ ⟨wstk1, Nat.le_refl _, by omega, hwl1, fun _ _ => rfl,
            (congrArg (fun st => (FullMem c st ⋆ R) _) (by
              dsimp only; congr 1; congr 1
              · congr 1
                simp only [show (li <<< (1 : Nat)).toNat = 2 * li.toNat % 2 ^ 64 from by
                  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]]
                exact hset_sz' (by rw [hdf.1.core_ok.wvec_len]; omega))).mp hm⟩)
        (fun Jf ⟨wq2, ⟨⟩⟩ mw2 ⟨wstk2, hq2_lo, hq2_end, hwl2, hkeep2, hmw2⟩ ihf => ?_)
      c0_hsplit
      · have hq2_lt : wq2.toNat < wend.toNat := hwend_hc ▸ hc
        have hq2_arr : wq2.toNat < wstk2.length := by omega
        have hq21 : (wq2 + 1#64).toNat = wq2.toNat + 1 := bv64_add1_lt (by omega)
        clear hc; c0_hsteps!; exact ihf (wq2 + 1#64, ()) _ (by dsimp only; omega)
          ⟨_, by omega, by omega, by simp [hwl2],
           fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hkeep2 idx hidx,
           hm⟩
      · have hq2_eq : wq2.toNat = wend.toNat := by rw [hwend_hc] at hc; omega
        have hsl2 : DenseWatchSliceOk F_cur { sf.core with wstk := wstk2 } li.toNat
            woff.toNat new_sz :=
          DenseWatchSliceOk.relocate (k := { sf.core with wstk := wstk1 })
            (k' := { sf.core with wstk := wstk2 }) (p := woff.toNat) (p' := woff.toNat)
            (by rw [CNF.entails_def]; exact fun _ h => h) (Nat.le_refl _) (fun _ r => r)
            (fun idx hidx => by
              have hi : woff.toNat + idx < wq.toNat := by omega
              simp [hkeep2 (woff.toNat + idx) (Or.inl hi)]) hsl_pre
        c0_hsteps!; exact hJwu (wq2, ()) mw2 ⟨wstk2, hwl2,
          fun idx hidx => by rw [hkeep2 idx (by omega), hkeep1 idx (by omega)], hsl2, hmw2⟩)

@[expose] def fid_cong_attach_loop_expr {V : Ty → Type} {L : List Ty → Type}
    (h pArena pVals nlits : V i64) (k_after : Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64, .bool]]) (fun Js => .cons (fun p =>
    .group (sig := [[]]) (fun _ => .cons (fun _ => k_after) .nil) fun Js_1 =>
    .let_ ⟨.add i64, (.var h, (.imm 48, ()))⟩ fun p_1 =>
    .load i64 (.var p_1.1) fun ld =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.1, (.var ld, ()))⟩ fun p_2 =>
    .jnz (.var p_2.1)
      (.jnz (.var p.2.1)
        (ld32 pArena p.1 fun ld_hdr =>
         .let_ ⟨.add i64, (.var p.1, (.imm 2, ()))⟩ fun p_5 =>
         ld32 pArena p_5.1 fun ld_sz =>
         .let_ ⟨.trunc 64 32, (.var p.1, ())⟩ fun p_8 =>
         .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
           (.var h, (.var p_8.1, ())) fun p_9 =>
         .let_ ⟨.zext 32 64, (.var p_9.1, ())⟩ fun p_10 =>
         .group (sig := [[.bool]]) (fun _ => .cons (fun q =>
            .jump Js.1 (.var p_10.1, (.var q.1, ()))) .nil) fun Jatt2 =>
         .let_ ⟨.and i32, (.var ld_hdr, (.imm 524288, ()))⟩ fun p_11 =>
         .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_11.1, (.imm 0, ()))⟩ fun p_12 =>
         .jnz (.var p_12.1)
           (.let_ ⟨.cmp .uge i32 .bool rfl, (.var ld_sz, (.imm 3, ()))⟩ fun p_13 =>
            .jnz (.var p_13.1)
              (.group (sig := [[.bool, i32]]) (fun _ => .cons (fun q =>
                 .group (sig := [[.bool, i32]]) (fun _ => .cons (fun r =>
                    .jump Jatt2.1 (.var r.1, ())) .nil) fun Jatt3 =>
                 .jnz (.var q.1)
                   (.let_ ⟨.mul i64, (.var p.1, (.imm 4, ()))⟩ fun a1 =>
                    .let_ ⟨.add i64, (.var pArena, (.var a1.1, ()))⟩ fun a2 =>
                    .let_ ⟨.or i32, (.var ld_hdr, (.imm 524288, ()))⟩ fun a3 =>
                    .store (t := i32) (.var a3.1) (.var a2.1)
                      (.let_ ⟨.add i64, (.var h, (.imm 472, ()))⟩ fun g1 =>
                       .load i64 (.var g1.1) fun ld_g =>
                       .let_ ⟨.add i64, (.var ld_g, (.imm 3, ()))⟩ fun g2 =>
                       .let_ ⟨.zext 32 64, (.var ld_sz, ())⟩ fun g3 =>
                       .let_ ⟨.add i64, (.var g2.1, (.var g3.1, ()))⟩ fun g4 =>
                       .let_ ⟨.add i64, (.var h, (.imm 472, ()))⟩ fun g5 =>
                       .store (t := i64) (.var g4.1) (.var g5.1)
                         (.jump Jatt3.1 (.var p.2.1, (.var q.2.1, ())))))
                   (.let_ ⟨.and i32, (.var ld_sz, (.imm 2147483647, ()))⟩ fun w0p =>
                    .group (sig := [[.bool, i32]]) (fun _ => .cons (fun r =>
                       .jump Jatt3.1 (.var r.1, (.var r.2.1, ()))) .nil) fun Jps =>
                    .group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
                       .let_ ⟨.cmp .ult i32 .bool rfl, (.var pk.1, (.var ld_sz, ()))⟩ fun c1 =>
                       .jnz (.var c1.1)
                         (.let_ ⟨.add i64, (.var p.1, (.imm 3, ()))⟩ fun l1 =>
                          .let_ ⟨.zext 32 64, (.var pk.1, ())⟩ fun l2 =>
                          .let_ ⟨.add i64, (.var l1.1, (.var l2.1, ()))⟩ fun l3 =>
                          ld32 pArena l3.1 fun cl =>
                          .let_ ⟨.trunc 64 32, (.var p.1, ())⟩ fun cr32 =>
                          .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                            "kissat_push_watch"
                            (.var h, (.var cl, (.var w0p.1, (.var cr32.1, (.imm 2, ())))))
                            fun ok =>
                          .jnz (.var ok.1)
                            (.let_ ⟨.add i32, (.var pk.1, (.imm 1, ()))⟩ fun pk1 =>
                             .jump Jk.1 (.var pk1.1, ()))
                            (.let_ ⟨.add i64, (.var h, (.imm 760, ()))⟩ fun o1 =>
                             .store (t := i64) (.imm 0) (.var o1.1)
                               (.jump Jps.1 (.imm false, (.var pk.1, ())))))
                         (.jump Jps.1 (.var p.2.1, (.var pk.1, ())))) .nil)
                      fun Jk => .jump Jk.1 (.imm 0, ()))) .nil)
               fun Jsat =>
               .group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
                  .let_ ⟨.cmp .ult i32 .bool rfl, (.var pk.1, (.var ld_sz, ()))⟩ fun c1 =>
                  .jnz (.var c1.1)
                    (.let_ ⟨.add i64, (.var p.1, (.imm 3, ()))⟩ fun l1 =>
                     .let_ ⟨.zext 32 64, (.var pk.1, ())⟩ fun l2 =>
                     .let_ ⟨.add i64, (.var l1.1, (.var l2.1, ()))⟩ fun l3 =>
                     ld32 pArena l3.1 fun cl =>
                     .group (sig := [[]]) (fun _ => .cons (fun _ =>
                        .let_ ⟨.add i32, (.var pk.1, (.imm 1, ()))⟩ fun pk1 =>
                        .jump Jk.1 (.var pk1.1, ())) .nil) fun Jks =>
                     .let_ ⟨.zext 32 64, (.var cl, ())⟩ fun cl64 =>
                     .let_ ⟨.cmp .ult i64 .bool rfl, (.var cl64.1, (.var nlits, ()))⟩ fun cn =>
                     .jnz (.var cn.1)
                       (.let_ ⟨.zext 32 64, (.var cl, ())⟩ fun vc1 =>
                        .let_ ⟨.add i64, (.var pVals, (.var vc1.1, ()))⟩ fun vc2 =>
                        .load i8 (.var vc2.1) fun vld =>
                        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z0 =>
                        .let_ ⟨.sext 8 32, (.var vld, ())⟩ fun sv1 =>
                        .let_ ⟨.sext 8 32, (.var z0.1, ())⟩ fun sv2 =>
                        .let_ ⟨.cmp .sgt i32 .bool rfl, (.var sv1.1, (.var sv2.1, ()))⟩ fun cs =>
                        .jnz (.var cs.1) (.jump Jsat.1 (.imm true, (.var pk.1, ())))
                          (.jump Jks.1 ()))
                       (.jump Jks.1 ()))
                    (.jump Jsat.1 (.imm false, (.var pk.1, ())))) .nil)
                 fun Jk => .jump Jk.1 (.imm 0, ()))
              (.jump Jatt2.1 (.var p.2.1, ())))
           (.jump Jatt2.1 (.var p.2.1, ())))
        (.jump Js_1.1 ()))
      (.jump Js_1.1 ()))
    .nil) fun Js => .jump Js.1 (.imm 0, (.imm true, ()))

theorem fid_cong_attach_loop_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" fullWatchPushSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s_ext : FullState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_ext : Mem 64}
    {hdr pArena pVals nlits : Val i64} {k_after : Expr Val Cont [i64]}
    (hhdr : hdr = c.hdr) (hpArena : pArena = c.pArena) (hpVals : pVals = c.pVals)
    (hnlits : nlits.toNat = 2 * s_ext.core.cur_vars)
    (hd_ext : FullDenseInvW c F0 F_cur s_ext) (hm_ext : (FullMem c s_ext ⋆ R) m_ext)
    (hk_after : ∀ s_att m_att, FullDenseInvW c F0 F_cur s_att →
      s_att.core.cur_vars = s_ext.core.cur_vars → s_att.core.fuel = s_ext.core.fuel →
      s_att.core.repr = s_ext.core.repr →
      s_att.scratch.scratch_buf = s_ext.scratch.scratch_buf →
      (FullMem c s_att ⋆ R) m_att → wp Γ Q X k_after m_att) :
    wp Γ Q X (fid_cong_attach_loop_expr hdr pArena pVals nlits k_after) m_ext := by
  subst hhdr hpArena hpVals
  unfold fid_cong_attach_loop_expr
  have hac := c.harena; have hmxc := c.hmaxv; unfold dimacsBound at hac hmxc
  let AttInv (ap : Val i64) (m_a : Mem 64) : Prop :=
    ∃ sa : FullState, FullDenseInvW c F0 F_cur sa ∧
      sa.core.cur_vars = s_ext.core.cur_vars ∧ sa.core.fuel = s_ext.core.fuel ∧
      sa.core.repr = s_ext.core.repr ∧ sa.core.arena_len = s_ext.core.arena_len ∧
      sa.scratch.scratch_buf = s_ext.scratch.scratch_buf ∧
      ap.toNat ≤ sa.core.arena_len ∧
      (ap.toNat = sa.core.arena_len ∨ ap.toNat ∈ fullArenaClauseRefs sa) ∧
      (FullMem c sa ⋆ R) m_a
  refine wp_loop_inv (ts := [i64, .bool])
    (fun (ap, _att_ok, ()) ma => AttInv ap ma)
    (fun (ap, _, ()) _ => s_ext.core.arena_len - ap.toNat)
    (fun Jap hJap => by
      c0_hsteps!
      refine hJap (0#64, true, ()) m_ext ⟨s_ext, hd_ext, rfl, rfl, rfl, rfl, rfl,
        Nat.zero_le _, ?_, hm_ext⟩
      by_cases hz : 0 < s_ext.core.arena_len
      · exact Or.inr (fullArenaClauseRefs_zero_mem hd_ext.2.1 hz)
      · exact Or.inl (by change (0#64).toNat = s_ext.core.arena_len; simp; omega))
    (fun Jap ⟨ap, att_ok, ⟨⟩⟩ ma
      ⟨sa, hda, hcva, hfla, hrepra, hala, hscra, hap_le, hap_ref, hma⟩ ihap => ?_)
  refine wp_join_group
    (fun () m_att =>
      ∃ s_att : FullState, FullDenseInvW c F0 F_cur s_att ∧
        s_att.core.cur_vars = s_ext.core.cur_vars ∧ s_att.core.fuel = s_ext.core.fuel ∧
        s_att.core.repr = s_ext.core.repr ∧
        s_att.scratch.scratch_buf = s_ext.scratch.scratch_buf ∧
        (FullMem c s_att ⋆ R) m_att)
    (fun _ ⟨⟩ m_att ⟨s_att, hd_att, hcv_att, hfl_att, hrepr_att, hscr_att, hm_att⟩ => by
      c0_hsteps!; exact hk_after s_att m_att hd_att hcv_att hfl_att hrepr_att hscr_att hm_att)
    (fun Jatt hJatt => ?_)
  have har_len_a : sa.core.arena_len < 4294967296 := by
    have := hda.1.core_ok.arena_len_le; omega
  c0_hstraight; c0_hsplit; rotate_left 1
  · c0_hsteps!
    exact hJatt () ma ⟨sa, hda, hcva, hfla, hrepra, hscra, hma⟩
  have hap_lt : ap.toNat < sa.core.arena_len := by
    rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
  clear hc; c0_hsplit; rotate_left 1
  · c0_hsteps!
    exact hJatt () ma ⟨sa, hda, hcva, hfla, hrepra, hscra, hma⟩
  have hap_mem : ap.toNat ∈ fullArenaClauseRefs sa := hap_ref.resolve_left (by omega)
  have hwf := hda.2.1.arena.refs_wf ap.toNat hap_mem
  have hap0 : ap.toNat < sa.core.arena.length := by
    have := hda.1.core_ok.arena_len_le; have := hda.1.core_ok.arena_len_arr; omega
  have hap2_n : (ap + 2#64).toNat = ap.toNat + 2 := by bv_omega
  have hap2 : (ap + 2#64).toNat < sa.core.arena.length := by
    have := hda.1.core_ok.arena_len_le; have := hda.1.core_ok.arena_len_arr; omega
  clear hc; c0_hsteps_nogrp; c0_hcall hNext
  refine ⟨c, sa, R, rfl, hda.1, hma, ?_⟩
  have hap_w32 : (ap.setWidth 32).toNat = ap.toNat := by
    change ap.toNat % 4294967296 = ap.toNat; exact Nat.mod_eq_of_lt (by omega)
  let ncr := BitVec.ofNat 32 (fullArenaNextOff sa.core.arena sa.core.arena_len
    (ap.setWidth 32).toNat)
  have hnxt_bnd := fullArenaNextOff_bounds (ar := sa.core.arena) (alen := sa.core.arena_len)
    (cref := ap.toNat) hwf.1
  have hncr64_nat : (ncr.setWidth 64).toNat =
      fullArenaNextOff sa.core.arena sa.core.arena_len ap.toNat := by
    dsimp only [ncr]; rw [bv_zext32_toNat, hap_w32]
    exact bv32_ofNat_toNat_lt (by have := hnxt_bnd.2; omega)
  have hdec : s_ext.core.arena_len - (ncr.setWidth 64).toNat <
      s_ext.core.arena_len - ap.toNat := by
    rw [hncr64_nat, ← hala]; have := hnxt_bnd.1; have := hnxt_bnd.2; omega
  have hncr_ref := fullArenaClauseRefs_next_or_end hda.2.1 hap_mem
  c0_hsteps_nogrp
  refine wp_join_group (ts := [.bool]) (fun (att_ok', ()) mc => AttInv (ncr.setWidth 64) mc)
    (fun _ ⟨att_ok', ⟨⟩⟩ mc hmc => by
      c0_hsteps!; exact ihap (ncr.setWidth 64, att_ok', ()) mc hdec hmc) ?_
  intro Jatt2 hJatt2
  have hnext_inv : ∀ (sb : FullState), FullDenseInvW c F0 F_cur sb →
      sb.core.cur_vars = sa.core.cur_vars → sb.core.fuel = sa.core.fuel →
      sb.core.repr = sa.core.repr → sb.core.arena_len = sa.core.arena_len →
      sb.scratch.scratch_buf = sa.scratch.scratch_buf →
      fullArenaClauseRefs sb = fullArenaClauseRefs sa → (FullMem c sb ⋆ R) ma →
      AttInv (ncr.setWidth 64) ma := fun sb hdb hcvb hflb hreprb halb hscrb hrefsb hmb =>
    ⟨sb, hdb, hcvb.trans hcva, hflb.trans hfla, hreprb.trans hrepra, halb.trans hala,
      hscrb.trans hscra, by rw [hncr64_nat, halb]; exact hnxt_bnd.2,
      by rw [hncr64_nat, halb, hrefsb]; exact hncr_ref, hmb⟩
  c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJatt2 (att_ok, ()) ma
      (hnext_inv sa hda rfl rfl rfl rfl rfl rfl hma)
  clear hc; c0_hsplit; rotate_left 1
  · c0_hsteps!; exact hJatt2 (att_ok, ()) ma
      (hnext_inv sa hda rfl rfl rfl rfl rfl rfl hma)
  let sz := sa.core.arena[(ap + 2#64).toNat]'hap2
  have hsz_ge3 : 3 ≤ sz.toNat := by assumption
  have hsz_eq : fullArenaClauseSizeCore sa.core ap.toNat = sz.toNat := by
    unfold fullArenaClauseSizeCore; have : ap.toNat + 2 < sa.core.arena.length := by omega
    rw [List.getElem?_eq_getElem this, Option.getD_some]; congr 2; exact hap2_n.symm
  have hbd_sz : ap.toNat + 3 + sz.toNat ≤ sa.core.arena.length := by
    rw [← hsz_eq]
    exact Nat.le_trans hwf.2.2.1 (Nat.le_trans hnxt_bnd.2
      (by rw [hda.1.core_ok.arena_len_arr]; exact hda.1.core_ok.arena_len_le))
  have hsz_lt31 : sz.toNat < 2 ^ 31 := by
    have := hda.1.core_ok.arena_len_arr; omega
  clear hc; c0_hsteps_nogrp
  refine wp_join_group (ts := [.bool, i32]) (fun (sat, _k, ()) ms => ms = ma)
    (fun _ ⟨sat, _k, ⟨⟩⟩ ms hms => ?_)
    (fun Jsat hJsat => by
      refine wp_loop_inv (ts := [i32])
        (fun (k, ()) mk => mk = ma ∧ k.toNat ≤ sz.toNat)
        (fun (k, ()) _ => sz.toNat - k.toNat)
        (fun Jk hJk => by c0_hsteps!; exact hJk (0#32, ()) ma ⟨rfl, Nat.zero_le _⟩)
        (fun Jk ⟨k, ⟨⟩⟩ mk ⟨hmk, hk_le⟩ ihk => ?_)
      subst mk; c0_hsplit; rotate_left 1
      · c0_hsteps!; exact hJsat (false, k, ()) ma rfl
      have hk_lt : k.toNat < sz.toNat := by
        have h2 : (ap.toNat + 2) % 2 ^ 64 = (ap + 2#64).toNat := by bv_omega
        have hsz_hc := congrArg BitVec.toNat
          (list_getElem_congr h2 (by rw [h2]; exact hap2) hap2)
        rw [← hsz_hc]; exact hc
      have hk_ar : (ap + 3#64 + k.setWidth 64).toNat < sa.core.arena.length := by
        have := hda.1.core_ok.arena_len_le; have := hda.1.core_ok.arena_len_arr; bv_omega
      have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by
        have := sz.isLt; bv_omega
      clear hc; c0_hsteps_nogrp
      refine wp_join_group (ts := []) (fun () mk2 => mk2 = ma)
        (fun _ ⟨⟩ mk2 hmk2 => by
          subst mk2; c0_hsteps!; exact ihk (k + 1#32, ()) ma (by dsimp only; omega)
            ⟨rfl, by omega⟩)
        (fun Jks hJks => by
          c0_hsplit; rotate_left 1
          · c0_hsteps!; exact hJks () ma rfl
          have hcl_nl : (sa.core.arena[(ap + 3#64 + k.setWidth 64).toNat]'hk_ar).toNat <
              2 * sa.core.cur_vars := by
            have har_idx : (ap.toNat + BitVec.toNat 3#64 + k.toNat) % 2 ^ 64 =
                (ap + 3#64 + k.setWidth 64).toNat := by
              have := hda.1.core_ok.arena_len_le; bv_omega
            have hcl_eq := congrArg BitVec.toNat
              (list_getElem_congr har_idx (by rw [har_idx]; exact hk_ar) hk_ar)
            have hcl := hc
            rw [hnlits, ← hcva] at hcl
            rw [← hcl_eq]; exact hcl
          have hcl_vals : (sa.core.arena[(ap + 3#64 + k.setWidth 64).toNat]'hk_ar).toNat <
              sa.core.vals.length := by
            have := hda.1.core_ok.vals_len; have := hda.1.core_ok.cur_vars_le; omega
          clear hc; c0_hsplit
          · c0_hsteps!; exact hJsat (true, k, ()) ma rfl
          · c0_hsteps!; exact hJks () ma rfl))
  subst ms
  refine wp_join_group (ts := [.bool, i32])
    (fun (att_ok', _k, ()) mj => AttInv (ncr.setWidth 64) mj)
    (fun _ ⟨att_ok', _k, ⟨⟩⟩ mj hmj => by c0_hsteps!; exact hJatt2 (att_ok', ()) mj hmj) ?_
  intro Jatt3 hJatt3
  c0_hsplit
  · clear hc; c0_hsteps!
    obtain ⟨hd_mg, hrefs_mg⟩ := fid_fs_markGarb_dense' hda hap_mem hap0
      (sa.core.arena_garbage + 3#64 + sz.setWidth 64)
    exact hJatt3 (att_ok, _k, ()) _
      ⟨_, hd_mg, hcva, hfla, hrepra, hala, hscra,
        by rw [hncr64_nat]; exact hnxt_bnd.2,
        by rw [hncr64_nat, hrefs_mg]; exact hncr_ref, hm⟩
  clear hc; c0_hsteps_nogrp
  let w0p := sz &&& 0x7FFFFFFF#32
  have hw0p_props := fid_w0p_sz_props hsz_ge3 hsz_lt31
  refine wp_join_group (ts := [.bool, i32])
    (fun (att_ok', _k, ()) mp =>
      ∃ sp : FullState, FullDenseInvW c F0 F_cur sp ∧
        sp.core.cur_vars = sa.core.cur_vars ∧ sp.core.fuel = sa.core.fuel ∧
        sp.core.repr = sa.core.repr ∧ sp.core.arena_len = sa.core.arena_len ∧
        sp.scratch.scratch_buf = sa.scratch.scratch_buf ∧
        fullArenaClauseRefs sp = fullArenaClauseRefs sa ∧ (FullMem c sp ⋆ R) mp)
    (fun _ ⟨att_ok', _k2, ⟨⟩⟩ mp ⟨sp, hdp, hcvp, hflp, hreprp, halp, hscrp, hrefsp, hmp⟩ => by
      c0_hsteps!
      exact hJatt3 (att_ok', _k2, ()) mp
        ⟨sp, hdp, hcvp.trans hcva, hflp.trans hfla, hreprp.trans hrepra, halp.trans hala,
          hscrp.trans hscra, by rw [hncr64_nat, halp]; exact hnxt_bnd.2,
          by rw [hncr64_nat, halp, hrefsp]; exact hncr_ref, hmp⟩)
    (fun Jps hJps => by
      refine wp_loop_inv (ts := [i32])
        (fun (k, ()) mp =>
          ∃ sp : FullState, FullDenseInvW c F0 F_cur sp ∧
            sp.core.cur_vars = sa.core.cur_vars ∧ sp.core.fuel = sa.core.fuel ∧
            sp.core.repr = sa.core.repr ∧ sp.core.arena_len = sa.core.arena_len ∧
            sp.core.arena = sa.core.arena ∧ sp.scratch.scratch_buf = sa.scratch.scratch_buf ∧
            k.toNat ≤ sz.toNat ∧ (FullMem c sp ⋆ R) mp)
        (fun (k, ()) _ => sz.toNat - k.toNat)
        (fun Jk hJk => by
          c0_hsteps!; exact hJk (0#32, ()) ma
            ⟨sa, hda, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, hma⟩)
        (fun Jk ⟨k, ⟨⟩⟩ mp
          ⟨sp, hdp, hcvp, hflp, hreprp, halp, har_p, hscrp, hk_le, hmp⟩ ihk => ?_)
      c0_hsplit; rotate_left 1
      · c0_hsteps!
        exact hJps (att_ok, k, ()) mp ⟨sp, hdp, hcvp, hflp, hreprp, halp, hscrp,
          by unfold fullArenaClauseRefs fullArenaClauseRefsCore; rw [har_p, halp], hmp⟩
      have hk_lt : k.toNat < sz.toNat := by
        have h2 : (ap.toNat + 2) % 2 ^ 64 = (ap + 2#64).toNat := by bv_omega
        have hsz_hc := congrArg BitVec.toNat
          (list_getElem_congr h2 (by rw [h2]; exact hap2) hap2)
        rw [← hsz_hc]; exact hc
      have hk_ar : (ap + 3#64 + k.setWidth 64).toNat < sp.core.arena.length := by
        rw [har_p]; have := hda.1.core_ok.arena_len_le; have := hda.1.core_ok.arena_len_arr
        bv_omega
      have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by
        have := sz.isLt; bv_omega
      have hap_lt31 : (ap.setWidth 32).toNat < 0x80000000 := by
        have := hda.1.core_ok.arena_len_le; rw [hap_w32]; omega
      have hap_ne32 : ap.setWidth 32 ≠ 0xFFFFFFFF#32 := fun h => by
        rw [h] at hap_lt31; revert hap_lt31; decide
      have hap_ref_p : (ap.setWidth 32).toNat ∈ fullArenaClauseRefs sp := by
        unfold fullArenaClauseRefs fullArenaClauseRefsCore
        rw [hap_w32, har_p, halp]; exact hap_mem
      clear hc; c0_hsteps_nogrp; c0_hcall hWatchPush
      refine ⟨c, sp, R, rfl, hdp.1, (fid_denseWatchesInv hdp).layout,
        (fun h => by cases h), (fun _ => ⟨hw0p_props.2.1, hap_ne32⟩), hmp,
        fun ok wvec' wstk' wlen' wu' wsort' mp' hlen' hlay' hoth hok_t hok_f hmp' => ?_⟩
      let sp' : FullState :=
        { sp with
          core := { sp.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          scratch := { sp.scratch with wsort := wsort' } }
      have hdp' : FullDenseInvW c F0 F_cur sp' :=
        fid_kissat_push_watch_occ_inv hdp hlen' hlay' hw0p_props.1 hw0p_props.2.2 hap_lt31
          hap_ref_p (fun l hl hne => ⟨(hoth l hl hne).1, (hoth l hl hne).2⟩)
          (fun ht => let ⟨h1, _, h3, h4, h5, h6⟩ := hok_t ht; ⟨h1, h3, h4, h5, h6 rfl⟩)
          (fun hf hl => (hok_f hf).1 hl)
      c0_hsplit
      · clear hc; c0_hsteps!
        exact ihk (k + 1#32, ()) mp' (by dsimp only; omega)
          ⟨sp', hdp', hcvp, hflp, hreprp, halp, har_p, hscrp, by omega, hmp'⟩
      · clear hc; c0_hsteps!
        exact hJps (false, k, ()) _
          ⟨_, fid_denseInvW_with_oom hdp' 0#64, hcvp, hflp, hreprp, halp, hscrp,
            by unfold fullArenaClauseRefs fullArenaClauseRefsCore; rw [har_p, halp], hm⟩)

@[expose] def fid_cong_tail_expr {V : Ty → Type} {L : List Ty → Type}
    (h tick_lim cv pTmk : V i64) (e3 : V .bool) : Expr V L [i64] :=
  let clr_tmk (k : Expr V L [i64]) : Expr V L [i64] :=
    .group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
       .let_ ⟨.cmp .ult i64 .bool rfl, (.var pi.1, (.var cv, ()))⟩ fun pc =>
       .jnz (.var pc.1)
         (.let_ ⟨.mul i64, (.var pi.1, (.imm 4, ()))⟩ fun a1 =>
          .let_ ⟨.add i64, (.var pTmk, (.var a1.1, ()))⟩ fun a2 =>
          .store (t := i32) (.imm 0) (.var a2.1)
            (.let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ())))
         (.let_ ⟨.add i64, (.var h, (.imm 1144, ()))⟩ fun s1 =>
          .store (t := i64) (.imm 0) (.var s1.1)
            (.let_ ⟨.add i64, (.var h, (.imm 1136, ()))⟩ fun s2 =>
             .store (t := i64) (.imm 0) (.var s2.1) k))) .nil)
      fun Ji => .jump Ji.1 (.imm 0, ())
  .jnz (.var e3)
    (clr_tmk (.ret (.imm 20, ())))
    (.call (as := [i64, i64]) (bs := [i64]) "kissat_congruence_forward_subsume"
       (.var h, (.var tick_lim, ())) fun r =>
     .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, (.imm 20, ()))⟩ fun cr =>
     .jnz (.var cr.1)
       (clr_tmk (.ret (.imm 20, ())))
       (clr_tmk
         (.group (sig := [[i64]]) (fun _ => .cons (fun q => .ret (.var q.1, ())) .nil) fun J =>
          .let_ ⟨.add i64, (.var h, (.imm 1024, ()))⟩ fun i1 =>
          .load i64 (.var i1.1) fun ldi =>
          .let_ ⟨.cmp .ne i64 .bool rfl, (.var ldi, (.imm 0, ()))⟩ fun ci =>
          .jnz (.var ci.1) (.jump J.1 (.imm 20, ())) (.jump J.1 (.imm 1, ())))))

theorem fid_cong_tail_wp (Γ : Env)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" fullCongFwdSubsumeSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sd : FullState} {cv0 : Nat} {fuel0 : BitVec 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {md : Mem 64}
    {h tick_lim cv pTmk : Val i64} {e3 : Val .bool}
    (hh : h = c.hdr) (hpTmk : pTmk = c.pTarjanMark)
    (hcv_val : cv = BitVec.ofNat 64 cv0) (hcv_le_max : cv0 ≤ c.max_vars)
    (hdd : FullDenseInvW c F0 F_cur sd) (hcvd : sd.core.cur_vars = cv0)
    (hfld : sd.core.fuel = fuel0) (hreprd : FullCongReprInv F_cur (2 * cv0) sd.core.repr)
    (huns_e3 : e3 = true → F0.Unsat) (hmd : (FullMem c sd ⋆ R) md)
    (hQ : ∀ r s' m', FullDenseInv c F0 s' → s'.core.cur_vars = cv0 →
      s'.core.fuel = fuel0 → (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (FullMem c s' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fid_cong_tail_expr h tick_lim cv pTmk e3) md := by
  subst hh hpTmk hcv_val
  unfold fid_cong_tail_expr
  have htmk_wp : ∀ (s : FullState) (ms : Mem 64) (hds : FullDenseInvW c F0 F_cur s)
      (hcvs : s.core.cur_vars = cv0) (hfls : s.core.fuel = fuel0) (hms : (FullMem c s ⋆ R) ms)
      (k : Expr Val Cont [i64])
      (hk : ∀ sk mk, FullDenseInvW c F0 F_cur sk → sk.core = s.core →
        sk.core.cur_vars = cv0 → sk.core.fuel = fuel0 →
        (FullMem c
          { core := sk.core,
            scratch := { sk.scratch with ant_sz := 0#64, res_sz := 0#64 } } ⋆ R) mk →
        wp Γ Q X k mk),
      wp Γ Q X (.group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var pi.1, (.var (BitVec.ofNat 64 cv0), ()))⟩ fun pc =>
        .jnz (.var pc.1)
          (.let_ ⟨.mul i64, (.var pi.1, (.imm 4, ()))⟩ fun a1 =>
           .let_ ⟨.add i64, (.var c.pTarjanMark, (.var a1.1, ()))⟩ fun a2 =>
           .store (t := i32) (.imm 0) (.var a2.1)
             (.let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ())))
          (.let_ ⟨.add i64, (.var c.hdr, (.imm 1144, ()))⟩ fun s1 =>
           .store (t := i64) (.imm 0) (.var s1.1)
             (.let_ ⟨.add i64, (.var c.hdr, (.imm 1136, ()))⟩ fun s2 =>
              .store (t := i64) (.imm 0) (.var s2.1) k))) .nil)
        fun Ji => .jump Ji.1 (.imm 0, ())) ms := by
    intro s ms hds hcvs hfls hms k hk
    refine wp_loop_inv (ts := [i64])
      (Inv := fun (i, ()) mi =>
        ∃ si, FullDenseInvW c F0 F_cur si ∧ si.core = s.core ∧ i.toNat ≤ cv0 ∧
          (FullMem c si ⋆ R) mi)
      (μ := fun (i, ()) _ => cv0 - i.toNat)
      (fun Ji hJi => by c0_hsteps!; exact hJi (0#64, ()) ms ⟨s, hds, rfl, Nat.zero_le _, hms⟩)
      (fun Ji ⟨i, ⟨⟩⟩ mi ⟨si, hdsi, hcsi, hi_le, hmi⟩ ihi => ?_)
    c0_hsplit
    · obtain ⟨hi_lt, hi_tm, hi_1, hdsi'⟩ :=
        dense_tmk_step (cv := cv0) hdsi (by rw [hcsi, hcvs]) (by assumption) hcv_le_max
      c0_hsteps!
      exact ihi (i + 1#64, ()) _
        (by dsimp only; rw [hi_1]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
        ⟨_, hdsi', hcsi, by rw [hi_1]; exact hi_lt, by assumption⟩
    c0_hsteps!
    exact hk si _ hdsi hcsi (by rw [hcsi, hcvs]) (by rw [hcsi, hfls]) (by assumption)
  c0_hsplit
  · refine htmk_wp sd md hdd hcvd hfld hmd _ (fun sk mk hdsk _ hcvk hflk hmk => ?_)
    c0_hsteps!
    exact hQ 20#64 _ mk (fullDenseInvW_to_dense (fullDenseInvW_with_antsz_ressz hdsk 0#64 0#64))
      hcvk hflk (Or.inr rfl) (fun _ => huns_e3 hc) hmk
  clear hc; c0_hstraight; c0_hcall hFwd
  refine ⟨c, F0, F_cur, sd, R, rfl, hdd, (by rw [hcvd]; exact hreprd), hmd,
    fun r6 s6 m6 hd6 hcv6 hfuel6 hrepr6 hr6 huns6 hm6 => ?_⟩
  c0_hsplit
  · have hr6_20 : r6 = 20#64 := hc
    refine htmk_wp s6 m6 hd6 (hcv6.trans hcvd) (hfuel6.trans hfld) hm6 _
      (fun sk mk hdsk _ hcvk hflk hmk => ?_)
    c0_hsteps!
    exact hQ 20#64 _ mk (fullDenseInvW_to_dense (fullDenseInvW_with_antsz_ressz hdsk 0#64 0#64))
      hcvk hflk (Or.inr rfl) (fun _ => huns6 hr6_20) hmk
  refine htmk_wp s6 m6 hd6 (hcv6.trans hcvd) (hfuel6.trans hfld) hm6 _
    (fun sk6 mk6 hdsk6 hc6 hcvk6 hflk6 hmk6 => ?_)
  c0_hstraight
  let s_end : FullState :=
    { core := sk6.core, scratch := { sk6.scratch with ant_sz := 0#64, res_sz := 0#64 } }
  have hd_end := fullDenseInvW_with_antsz_ressz hdsk6 0#64 0#64
  refine wp_join_group
    (fun (r_fin, ()) mem' =>
      (r_fin = 20#64 ∨ r_fin = 1#64) ∧ (r_fin = 20#64 → F0.Unsat) ∧ (FullMem c s_end ⋆ R) mem')
    (fun J49 ⟨r_fin, ⟨⟩⟩ m49 ⟨hr_or, huns_f, hm49⟩ => by
      c0_hsteps!
      exact hQ r_fin s_end m49 (fullDenseInvW_to_dense hd_end) hcvk6 hflk6 hr_or.symm huns_f hm49)
    (fun J49 hJ49 => ?_)
  c0_hsplit
  · have hinc : s6.core.inconsistent ≠ 0#64 := by rw [← hc6]; exact hc
    have huns_fin : F0.Unsat := hd6.2.1.ext_sound.2 (hd6.2.1.inconsistent_sound hinc)
    c0_hsteps!; exact hJ49 (20#64, ()) _ ⟨Or.inl rfl, fun _ => huns_fin, by assumption⟩
  · c0_hsteps!; exact hJ49 (1#64, ()) _ ⟨Or.inr rfl, (fun h => by cases h), by assumption⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Congruence
