/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Inv
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics

/-!
# Congruence Two-Pass Extraction WP Proof (`WpExtractFid1`)

Canonical `Func.wp` proof for `kissat_congruence_extract_gates`:
- Pass 1 scans the arena, extracting narrow AND (`≤ 64`), ternary XOR/ITE (`usz = 3`), and
  XOR-k (`k = 4..5`) gates while recording wide (`66 ≤ usz ≤ 1,000,001`) clause refs in `red_refs`.
- Pass 2 extracts wide AND gates (`≤ 1,000,000`) from the recorded `red_refs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Congruence

open Std.Sat
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open Kraken.Bedrock2.Test

open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Congruence.CongTactics

/-! ## 1. Local Guard Macros & Pure Helpers -/

local macro "ef_if " t:term : tactic =>
  `(tactic| (c0_hstraight!; c0_hsplit; rotate_left; next => c0_hstraight!; exact $t))

local macro "ef_unless " t:term : tactic =>
  `(tactic| (c0_hstraight!; c0_hsplit; next => c0_hstraight!; exact $t))

private theorem ef_join_inline {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs m', wp Γ Q X (body xs) m' → J xs m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons body Blocks.nil) entry) m :=
  wp_join_group (fun xs m' => wp Γ Q X (body xs) m') (fun _ _ _ hp => hp) h

private theorem ef_core_fields_of_tmp_lm {a b : FullCoreState}
    (h : { a with tmp := b.tmp, lit_mark := b.lit_mark } = b) :
    a.inconsistent = b.inconsistent ∧ a.arena = b.arena ∧ a.arena_len = b.arena_len ∧
    a.cur_vars = b.cur_vars ∧ a.cur_level = b.cur_level ∧ a.dense_mode = b.dense_mode ∧
    a.fuel = b.fuel ∧ a.repr = b.repr ∧
    ({ b with tmp := a.tmp, lit_mark := a.lit_mark } : FullCoreState) = a := by
  cases a; cases b; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ef_scr_fields_of_buf {a b : FullScratch}
    (h : { a with scratch_buf := b.scratch_buf } = b) :
    a.last_learned = b.last_learned ∧ a.extend_len = b.extend_len ∧ a.red_refs = b.red_refs := by
  cases a; cases b; cases h; exact ⟨rfl, rfl, rfl⟩

private theorem ef_denseInvW_of_xorK {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s s' : FullState} (hd : FullDenseInvW c F0 F_cur s)
    (hlen' : s'.LengthsOk c)
    (hce : { s'.core with tmp := s.core.tmp, lit_mark := s.core.lit_mark } = s.core)
    (hse : { s'.scratch with scratch_buf := s.scratch.scratch_buf } = s.scratch)
    (hmk' : FullLitMarksClear c s') :
    FullDenseInvW c F0 F_cur s' := by
  obtain ⟨_, har, hal, _, hcl, hdm, _, _, hkeq⟩ := ef_core_fields_of_tmp_lm hce
  obtain ⟨hll, hext, _⟩ := ef_scr_fields_of_buf hse
  have hnd' := fullArenaVarsNodup_of_eq hd.2.2.2.1 har hal
  have hext' := fullExtScratchOk_of_eq hd.2.2.2.2.1 har hal hll hext
  have hw_tm : FullWitnessInv c F0 F_cur
      { s.core with tmp := s'.core.tmp, lit_mark := s'.core.lit_mark } :=
    { hd.2.1 with
      arena := { hd.2.1.arena with len_ok := hd.2.1.arena.len_ok }
      watches := hd.2.1.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
      bcp_ok := hd.2.1.bcp_ok.with_eq rfl rfl rfl rfl rfl rfl }
  exact ⟨hlen', hkeq ▸ hw_tm, hmk', hnd', hext', hcl.trans hd.2.2.2.2.2.1, hdm ▸ hd.2.2.2.2.2.2⟩
private theorem ef_nodup_getElem_inj {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) →
      l[i]'hi = l[j]'hj → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    have hcons := List.nodup_cons.mp hnd
    have hmem : xs[j]'(by simp at hj; omega) ∈ xs := List.getElem_mem _
    have hx : x = xs[j]'(by simp at hj; omega) := by simpa using heq
    exact absurd (hx ▸ hmem) hcons.1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    have hcons := List.nodup_cons.mp hnd
    have hmem : xs[i]'(by simp at hi; omega) ∈ xs := List.getElem_mem _
    have hx : x = xs[i]'(by simp at hi; omega) := by simpa using heq.symm
    exact absurd (hx ▸ hmem) hcons.1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    have hcons := List.nodup_cons.mp hnd
    exact congrArg Nat.succ (ef_nodup_getElem_inj hcons.2 i j (by simp at hi; omega)
      (by simp at hj; omega) heq)

private theorem ef_nodup_map_on {α β : Type _} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => .nil
  | a :: xs, hnd, hinj => by
    have hcons := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ef_nodup_map_on hcons.2 fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy⟩
    rw [List.mem_map] at hmem; obtain ⟨b, hb, hfb⟩ := hmem
    have hba := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
    exact hcons.1 (hba ▸ hb)

private theorem ef_list_nodup_filter_map (f : Nat → Nat) {idxs : List Nat}
    {ar : List (BitVec 32)} {sz p : Nat}
    (hnd : ((List.range sz).map fun q => (ar[p + 3 + q]?.getD 0#32).toNat / 2).Nodup)
    (hid_nd : idxs.Nodup) (hid_lt : ∀ q ∈ idxs, q < sz)
    (hf : ∀ q, f q = (ar[p + 3 + q]?.getD 0#32).toNat / 2) :
    (idxs.map f).Nodup := by
  refine ef_nodup_map_on hid_nd fun a ha b hb hab => ?_
  rw [hf a, hf b] at hab
  have ha_s := hid_lt a ha; have hb_s := hid_lt b hb
  exact ef_nodup_getElem_inj hnd a b (by simp; omega) (by simp; omega)
    (by simpa [List.getElem_map] using hab)

private theorem ef_nat_xor1_mod2 (n : Nat) : (n ^^^ 1) % 2 = (n % 2) ^^^ 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have hlt : (n % 2) ^^^ 1 < 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    simp [Nat.testBit_succ, Nat.div_eq_of_lt hlt]

private theorem ef_bv32_bit1_ne0_mod2 {l neg_p : BitVec 32} :
    ((if (l &&& 1#32) != 0#32 then neg_p ^^^ 1#32 else neg_p) &&& 1#32).toNat =
      (neg_p &&& 1#32).toNat ^^^ (l.toNat % 2) := by
  have hl1 : (l &&& 1#32).toNat = l.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.and_one_is_mod l.toNat
  rcases Nat.mod_two_eq_zero_or_one l.toNat with hm | hm
  · have hb : (l &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq (by rw [hl1, hm]; rfl)
    simp [hb, hm]
  · have hb : (l &&& 1#32) = 1#32 := BitVec.eq_of_toNat_eq (by rw [hl1, hm]; rfl)
    have hne1 : ((1#32 : BitVec 32) != 0#32) = true := rfl
    simp only [hb, hne1, ↓reduceIte]
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_xor,
      show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.and_one_is_mod, Nat.and_one_is_mod, hm, ef_nat_xor1_mod2]

private theorem ef_clause_collect_done {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sp : FullState} {p sz_n usz_n : Nat} {ws2 : List (BitVec 32)} {idxs : List Nat}
    (hdp : FullDenseInvW c F0 F_cur sp)
    (hp_ref : p ∈ fullArenaClauseRefsCore sp.core)
    (hng : fullArenaClauseGarb sp p = false)
    (hsz_eq : fullArenaClauseSizeCore sp.core p = sz_n)
    (hbd_sz : p + 3 + sz_n ≤ sp.core.arena.length)
    (hws2_le : usz_n ≤ ws2.length)
    (hid_len : idxs.length = usz_n) (hid_nd : idxs.Nodup)
    (hid_lt : ∀ q ∈ idxs, q < sz_n)
    (hws2_map : ∀ j < usz_n, ws2[j]? = sp.core.arena[p + 3 + (idxs[j]?.getD 0)]?)
    (hcov_k : ∀ q < sz_n, q ∈ idxs ∨
      sp.core.vals[(sp.core.arena[p + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    (∀ j < usz_n, ∀ j2 < usz_n, j ≠ j2 →
      (ws2[j]?.getD 0#32).toNat / 2 ≠ (ws2[j2]?.getD 0#32).toNat / 2) ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range usz_n).map fun j => (ws2[j]?.getD 0#32).toNat)) := by
  have hcov_all : ∀ l ∈ fullArenaClauseLits sp p,
      sp.core.vals[l]?.getD 0#8 = 0xFF#8 ∨ l ∈
        ((List.range usz_n).map fun j => (ws2[j]?.getD 0#32).toNat) := by
    intro l hl
    unfold fullArenaClauseLits fullArenaClauseLitsCore at hl; rw [hsz_eq] at hl
    rw [List.mem_map] at hl; obtain ⟨bv, hbv, rfl⟩ := hl
    obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp hbv
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at hq
    have hbd_q : p + 3 + q < sp.core.arena.length := by omega
    rw [List.getElem_take, List.getElem_drop] at hget
    rcases hcov_k q hq with hin | hff
    · right; obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hin
      have hj_u : j < usz_n := by omega
      have hm_j := hws2_map j hj_u
      have hid_j : (idxs[j]?.getD 0) = q := by
        rw [List.getElem?_eq_getElem hj, Option.getD_some, hgetj]
      rw [hid_j, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem hbd_q, hget] at hm_j
      rw [List.mem_map]; refine ⟨j, List.mem_range.mpr hj_u, ?_⟩
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact congrArg BitVec.toNat (Option.some.inj hm_j)
    · left; rw [List.getElem?_eq_getElem hbd_q, Option.getD_some, hget] at hff; exact hff
  have hent_u := unassigned_clause_entails hdp.2.1 hdp.2.2.2.2.2.1 hp_ref hng hcov_all
  have hnd_u : (idxs.map fun q => (sp.core.arena[p + 3 + q]?.getD 0#32).toNat / 2).Nodup := by
    have hnd_sp := hdp.2.2.2.1 p hp_ref hng
    have har_lits : fullArenaClauseLits sp p =
        ((List.range sz_n).map fun q => (sp.core.arena[p + 3 + q]?.getD 0#32).toNat) := by
      unfold fullArenaClauseLits fullArenaClauseLitsCore; rw [hsz_eq]
      apply List.ext_getElem
      · simp only [List.length_map, List.length_take, List.length_drop, List.length_range]
        exact Nat.min_eq_left (by omega)
      · intro q hq _
        simp only [List.length_map, List.length_take, List.length_drop] at hq
        rw [Nat.min_eq_left (by omega)] at hq
        have hbd_q : p + 3 + q < sp.core.arena.length := by omega
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
        rw [List.getElem?_eq_getElem hbd_q, Option.getD_some]
    rw [har_lits, List.map_map] at hnd_sp
    exact ef_list_nodup_filter_map (fun q => (sp.core.arena[p + 3 + q]?.getD 0#32).toNat / 2)
      hnd_sp hid_nd hid_lt (fun _ => rfl)
  refine ⟨fun j hj j2 hj2 hne => ?_, hent_u⟩
  rw [hws2_map j hj, hws2_map j2 hj2]
  have hind := ef_nodup_getElem_inj hnd_u j j2 (by simp [hid_len, hj]) (by simp [hid_len, hj2])
  intro heq
  have hij1 : idxs[j]?.getD 0 = idxs[j]'(by simp [hid_len, hj]) := by
    rw [List.getElem?_eq_getElem (by simp [hid_len, hj]), Option.getD_some]
  have hij2 : idxs[j2]?.getD 0 = idxs[j2]'(by simp [hid_len, hj2]) := by
    rw [List.getElem?_eq_getElem (by simp [hid_len, hj2]), Option.getD_some]
  rw [hij1, hij2] at heq
  exact hne (hind (by simp only [List.getElem_map]; exact heq))

private theorem ef_clause_hdr_ok {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sp : FullState} {p : BitVec 64}
    (hdp : FullDenseInvW c F0 F_cur sp)
    (hp_ref : p.toNat ∈ fullArenaClauseRefsCore sp.core)
    (hp_arr : p.toNat < sp.core.arena.length)
    (hp2_n : (p + 2#64).toNat = p.toNat + 2)
    (hp2_arr : (p + 2#64).toNat < sp.core.arena.length)
    (hng_red : (sp.core.arena[p.toNat]'hp_arr &&& 0x00480000#32) = 0#32) :
    fullArenaClauseGarb sp p.toNat = false ∧
    fullArenaClauseSizeCore sp.core p.toNat =
      (sp.core.arena[(p + 2#64).toNat]'hp2_arr).toNat ∧
    p.toNat + 3 + (sp.core.arena[(p + 2#64).toNat]'hp2_arr).toNat ≤ sp.core.arena.length := by
  have hp_wf := hdp.2.1.arena.refs_wf p.toNat hp_ref
  have hng : fullArenaClauseGarb sp p.toNat = false := by
    unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore
    rw [List.getElem?_eq_getElem hp_arr, Option.getD_some]
    exact garb_false_of_and_480000 hng_red
  have hsz_p2 : sp.core.arena[(p + 2#64).toNat]'hp2_arr =
      sp.core.arena[p.toNat + 2]'(by omega) :=
    list_getElem_congr hp2_n hp2_arr (by omega)
  have hsz_eq : fullArenaClauseSizeCore sp.core p.toNat =
      (sp.core.arena[(p + 2#64).toNat]'hp2_arr).toNat := by
    unfold fullArenaClauseSizeCore
    rw [hsz_p2, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hbd : p.toNat + 3 + (sp.core.arena[(p + 2#64).toNat]'hp2_arr).toNat ≤
      sp.core.arena.length := by
    have := hp_wf.2.2.1; have := hp_wf.2.2.2.1
    have := hdp.1.core_ok.arena_len_arr; have := hdp.1.core_ok.arena_len_le; omega
  exact ⟨hng, hsz_eq, hbd⟩

private theorem ef_arena_next_ok {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s1 sp : FullState} {p : BitVec 64}
    (hd1 : FullDenseInvW c F0 F_cur s1) (hdp : FullDenseInvW c F0 F_cur sp)
    (har_p : sp.core.arena = s1.core.arena) (hal_p : sp.core.arena_len = s1.core.arena_len)
    (hp_lt : p.toNat < sp.core.arena_len)
    (hp_mem : p.toNat = s1.core.arena_len ∨ p.toNat ∈ fullArenaClauseRefsCore s1.core) :
    let np := (BitVec.ofNat 32 (fullArenaNextOff sp.core.arena sp.core.arena_len
      (p.setWidth 32).toNat)).setWidth 64
    (p.setWidth 32).toNat = p.toNat ∧ np.toNat ≤ s1.core.arena_len ∧
    (np.toNat = s1.core.arena_len ∨ np.toNat ∈ fullArenaClauseRefsCore s1.core) ∧
    p.toNat < np.toNat := by
  intro np
  have hac := c.harena; unfold dimacsBound at hac
  have hale := hdp.1.core_ok.arena_len_le
  have hp_ref : p.toNat ∈ fullArenaClauseRefsCore sp.core := by
    have hmem := hp_mem.resolve_left (by omega)
    unfold fullArenaClauseRefsCore; rw [har_p, hal_p]; exact hmem
  have hp_wf := hdp.2.1.arena.refs_wf p.toNat hp_ref
  have hp_tr : (p.setWidth 32).toNat = p.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hnp_bd := fullArenaNextOff_bounds (ar := sp.core.arena) (alen := sp.core.arena_len)
    (cref := p.toNat) hp_wf.1
  have hnp_n : np.toNat = fullArenaNextOff sp.core.arena sp.core.arena_len p.toNat := by
    dsimp only [np]; rw [hp_tr, bv_zext32_toNat, bv32_ofNat_toNat_lt (by omega)]
  refine ⟨hp_tr, by rw [hnp_n, ← hal_p]; exact hnp_bd.2, ?_, ?_⟩
  · rw [hnp_n, show fullArenaNextOff sp.core.arena sp.core.arena_len p.toNat =
      fullArenaNextOff s1.core.arena s1.core.arena_len p.toNat by rw [har_p, hal_p]]
    exact fullArenaClauseRefs_next_or_end hd1.2.1 (hp_mem.resolve_left (by omega))
  · rw [hnp_n]; have := hp_wf.2.1; have := hp_wf.2.2.1; omega

private theorem ef_arena_lit_ok {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sp : FullState} {p : BitVec 64} {sz_bv k : BitVec 32}
    (hdp : FullDenseInvW c F0 F_cur sp)
    (hp_ref : p.toNat ∈ fullArenaClauseRefsCore sp.core)
    (hng : fullArenaClauseGarb sp p.toNat = false)
    (hsz_eq : fullArenaClauseSizeCore sp.core p.toNat = sz_bv.toNat)
    (hbd_sz : p.toNat + 3 + sz_bv.toNat ≤ sp.core.arena.length)
    (hk_lt : k.toNat < sz_bv.toNat)
    (hp3k_n : (p + 3#64 + k.setWidth 64).toNat = p.toNat + 3 + k.toNat)
    (hp3k_arr : (p + 3#64 + k.setWidth 64).toNat < sp.core.arena.length) :
    let lk := sp.core.arena[(p + 3#64 + k.setWidth 64).toNat]'hp3k_arr
    lk = sp.core.arena[p.toNat + 3 + k.toNat]'(by omega) ∧
    lk.toNat < 2 * sp.core.cur_vars ∧
    (lk.setWidth 64).toNat < sp.core.vals.length ∧
    (sp.core.vals[(lk.setWidth 64).toNat]?.getD 0#8 = 0#8 ∨
     sp.core.vals[(lk.setWidth 64).toNat]?.getD 0#8 = 1#8 ∨
     sp.core.vals[(lk.setWidth 64).toNat]?.getD 0#8 = 0xFF#8) := by
  intro lk
  have hlk_eq : lk = sp.core.arena[p.toNat + 3 + k.toNat]'(by omega) :=
    list_getElem_congr hp3k_n hp3k_arr (by omega)
  have hlk_lt : lk.toNat < 2 * sp.core.cur_vars := by
    have hmem_lk : lk.toNat ∈ fullArenaClauseLits sp p.toNat := by
      unfold fullArenaClauseLits fullArenaClauseLitsCore
      simp only [List.mem_map]; refine ⟨lk, ?_, rfl⟩
      have hget : ((sp.core.arena.drop (p.toNat + 3)).take
          (fullArenaClauseSizeCore sp.core p.toNat))[k.toNat]'(by
            simp [List.length_take, List.length_drop, hsz_eq]; omega) = lk := by
        simp [List.getElem_take, List.getElem_drop, hlk_eq]
      rw [← hget]; exact List.getElem_mem _
    exact hdp.2.1.arena.lits_lt p.toNat hp_ref hng lk.toNat hmem_lk
  have hcv_le := hdp.1.core_ok.cur_vars_le
  have hvals_l := hdp.1.core_ok.vals_len
  have hlk_v : (lk.setWidth 64).toNat < sp.core.vals.length := by
    rw [bv_zext32_toNat]; omega
  refine ⟨hlk_eq, hlk_lt, hlk_v, ?_⟩
  rw [bv_zext32_toNat]; exact hdp.2.1.vals_domain lk.toNat hlk_lt

private theorem ef_collect_append_ok {sp : FullState} {p_n k_n usz_n : Nat}
    {ws2 : List (BitVec 32)} {idxs : List Nat} {lk : BitVec 32}
    (hu_ws2 : usz_n < ws2.length) (hbd_k : p_n + 3 + k_n < sp.core.arena.length)
    (hlk_eq : lk = sp.core.arena[p_n + 3 + k_n]'hbd_k)
    (hlk_lt : lk.toNat < 2 * sp.core.cur_vars)
    (hlt_u : ∀ j < usz_n, (ws2[j]?.getD 0#32).toNat < 2 * sp.core.cur_vars)
    (hid_len : idxs.length = usz_n) (hid_nd : idxs.Nodup)
    (hid_lt : ∀ q ∈ idxs, q < k_n)
    (hws2_map : ∀ j < usz_n, ws2[j]? = sp.core.arena[p_n + 3 + (idxs[j]?.getD 0)]?)
    (hcov_k : ∀ q < k_n, q ∈ idxs ∨
      sp.core.vals[(sp.core.arena[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    let ws2' := ws2.set usz_n lk
    (∀ j < usz_n + 1, (ws2'[j]?.getD 0#32).toNat < 2 * sp.core.cur_vars) ∧
    (∃ idxs' : List Nat, idxs'.length = usz_n + 1 ∧ idxs'.Nodup ∧
      (∀ q ∈ idxs', q < k_n + 1) ∧
      (∀ j < usz_n + 1, ws2'[j]? = sp.core.arena[p_n + 3 + (idxs'[j]?.getD 0)]?) ∧
      (∀ q < k_n + 1, q ∈ idxs' ∨
        sp.core.vals[(sp.core.arena[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)) := by
  intro ws2'; refine ⟨fun j hj => ?_, idxs ++ [k_n], by simp [hid_len], ?_, ?_, ?_, ?_⟩
  · dsimp only [ws2']; by_cases hju : j = usz_n
    · rw [hju, List.getElem?_set_self hu_ws2, Option.getD_some]; exact hlk_lt
    · rw [List.getElem?_set_ne (Ne.symm hju)]; exact hlt_u j (by omega)
  · rw [List.nodup_append]; refine ⟨hid_nd, by simp, fun q hq b hb _ => ?_⟩
    cases hb with
    | head => have := hid_lt q hq; omega
    | tail _ ht => cases ht
  · intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · have := hid_lt q hq; omega
    · omega
  · intro j hj; dsimp only [ws2']
    by_cases hju : j = usz_n
    · rw [hju, List.getElem?_set_self hu_ws2]
      have hid_e : (idxs ++ [k_n])[usz_n]? = some k_n := by
        rw [List.getElem?_append_right (by omega), hid_len, Nat.sub_self]; simp
      rw [hid_e, Option.getD_some, List.getElem?_eq_getElem hbd_k, hlk_eq]
    · rw [List.getElem?_set_ne (Ne.symm hju), List.getElem?_append_left (by omega)]
      exact hws2_map j (by omega)
  · intro q hq; simp only [List.mem_append, List.mem_singleton]
    by_cases hqk : q = k_n
    · rw [hqk]; exact Or.inl (Or.inr rfl)
    · rcases hcov_k q (by omega) with hin | hff
      · exact Or.inl (Or.inl hin)
      · exact Or.inr hff

private theorem ef_collect_negp_step {ws2 : List (BitVec 32)} {usz_n : Nat}
    {lk neg_p : BitVec 32} (hu_ws2 : usz_n < ws2.length)
    (hneg_u : (neg_p &&& 1#32).toNat = (List.range usz_n).foldl
      (fun acc i => acc ^^^ ((ws2[i]?.getD 0#32).toNat % 2)) 0) :
    ((if (lk &&& 1#32) != 0#32 then neg_p ^^^ 1#32 else neg_p) &&& 1#32).toNat =
      (List.range (usz_n + 1)).foldl
        (fun acc i => acc ^^^ (((ws2.set usz_n lk)[i]?.getD 0#32).toNat % 2)) 0 := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfold_eq : ∀ n ≤ usz_n,
      List.foldl (fun acc i => acc ^^^ (((ws2.set usz_n lk)[i]?.getD 0#32).toNat % 2))
        0 (List.range n) =
      List.foldl (fun acc i => acc ^^^ ((ws2[i]?.getD 0#32).toNat % 2)) 0 (List.range n) := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega)]
      congr 2; rw [List.getElem?_set_ne (by omega)]
  rw [hfold_eq usz_n (Nat.le_refl _), ← hneg_u, List.getElem?_set_self hu_ws2, Option.getD_some]
  exact ef_bv32_bit1_ne0_mod2

private theorem ef_collect_false_ok {sp : FullState} {p_n k_n : Nat} {idxs : List Nat}
    {lk : BitVec 32} (hbd_k : p_n + 3 + k_n < sp.core.arena.length)
    (hlk_eq : lk = sp.core.arena[p_n + 3 + k_n]'hbd_k)
    (hdom : sp.core.vals[(lk.setWidth 64).toNat]?.getD 0#8 = 0#8 ∨
      sp.core.vals[(lk.setWidth 64).toNat]?.getD 0#8 = 1#8 ∨
      sp.core.vals[(lk.setWidth 64).toNat]?.getD 0#8 = 0xFF#8)
    (hnsgt : ¬ (0#32 : BitVec 32).slt
      ((sp.core.vals[(lk.setWidth 64).toNat]?.getD 0#8).signExtend 32) = true)
    (hne0 : (sp.core.vals[(lk.setWidth 64).toNat]?.getD 0#8).signExtend 32 ≠ 0#32)
    (hcov_k : ∀ q < k_n, q ∈ idxs ∨
      sp.core.vals[(sp.core.arena[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    ∀ q < k_n + 1, q ∈ idxs ∨
      sp.core.vals[(sp.core.arena[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
  intro q hq
  by_cases hqk : q = k_n
  · rw [hqk]; right
    have hk_ar : sp.core.arena[p_n + 3 + k_n]?.getD 0#32 = lk := by
      rw [List.getElem?_eq_getElem hbd_k, Option.getD_some, hlk_eq]
    rw [hk_ar, ← bv_zext32_toNat lk]
    exact bv8_ne0_not_signExtend32_sgt0_eqff hdom (bv8_ne0_of_signExtend32 hdom hne0) hnsgt
  · exact hcov_k q (by omega)

private theorem ef_rr_push_ok {s1 sp : FullState} {wn p : BitVec 64}
    (hwn_rr : wn.toNat < sp.scratch.red_refs.length)
    (hp_tr : (p.setWidth 32).toNat = p.toNat)
    (hp_ref : p.toNat ∈ fullArenaClauseRefsCore s1.core)
    (hrr_p : ∀ idx < wn.toNat,
      (sp.scratch.red_refs[idx]?.getD 0#32).toNat ∈ fullArenaClauseRefsCore s1.core) :
    ∀ idx < wn.toNat + 1,
      ((sp.scratch.red_refs.set wn.toNat (p.setWidth 32))[idx]?.getD 0#32).toNat ∈
        fullArenaClauseRefsCore s1.core := by
  intro idx hidx
  by_cases hidx_w : idx = wn.toNat
  · rw [hidx_w, List.getElem?_set_self hwn_rr, Option.getD_some, hp_tr]; exact hp_ref
  · rw [List.getElem?_set_ne (Ne.symm hidx_w)]; exact hrr_p idx (by omega)

private theorem ef_capture_ws2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : FullCfg} {sp : FullState} {ws2_new ws2' : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {e : Expr Val Cont rs}
    (hm : (FullMem c { sp with scratch := { sp.scratch with work_stk2 := ws2_new } } ⋆ R) m)
    (heq : ws2_new = ws2')
    (h : ∀ m_st, (FullMem c { sp with scratch := { sp.scratch with work_stk2 := ws2' } } ⋆ R) m_st →
      wp Γ Q X e m_st) :
    wp Γ Q X e m := h m (heq ▸ hm)

private theorem ef_ws2_get {ws2 ws2' : List (BitVec 32)} {i k : Nat} {hi : i < ws2'.length}
    (h : ws2' = ws2) (hik : i = k) : ws2'[i]'hi = ws2[k]?.getD 0#32 := by
  subst h; subst hik; rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem ef_ws2_set_congr {ws2 ar : List (BitVec 32)} {u1 u2 i j : Nat}
    {hi : i < ar.length} (hj : j < ar.length) (hu : u1 = u2) (hij : i = j) :
    ws2.set u1 (ar[i]'hi) = ws2.set u2 (ar[j]'hj) := by
  rw [hu, list_getElem_congr hij hi hj]

private theorem ef_ult_eq {ar : List (BitVec 32)} {i j : Nat} {k : BitVec 32}
    {hi : i < ar.length} (hj : j < ar.length) (hij : i = j)
    (hc : k.toNat < (ar[i]'hi).toNat) : k.toNat < (ar[j]'hj).toNat := by
  rw [← list_getElem_congr hij hi hj]; exact hc

private theorem ef_nult_eq {ar : List (BitVec 32)} {i j : Nat} {k : BitVec 32}
    {hi : i < ar.length} (hj : j < ar.length) (hij : i = j)
    (hle : k.toNat ≤ (ar[j]'hj).toNat)
    (hc : ¬ k.toNat < (ar[i]'hi).toNat) : k.toNat = (ar[j]'hj).toNat := by
  rw [list_getElem_congr hij hi hj] at hc; omega

private theorem ef_arena_val_idx {ar : List (BitVec 32)} {i j : Nat}
    {hi : i < ar.length} (hj : j < ar.length) (hij : i = j) :
    (ar[i]'hi).toNat = ((ar[j]'hj).setWidth 64).toNat := by
  rw [bv_zext32_toNat, list_getElem_congr hij hi hj]

private theorem ef_bit1_true {ar : List (BitVec 32)} {i j : Nat} {hi : i < ar.length}
    (hj : j < ar.length) (hij : i = j) (hc : (ar[i]'hi &&& 1#32) ≠ 0#32) :
    ((ar[j]'hj &&& 1#32) != 0#32) = true := by
  rw [list_getElem_congr hij hi hj] at hc; exact bne_iff_ne.mpr hc

private theorem ef_bit1_false {ar : List (BitVec 32)} {i j : Nat} {hi : i < ar.length}
    (hj : j < ar.length) (hij : i = j) (hc : (ar[i]'hi &&& 1#32) = 0#32) :
    ((ar[j]'hj &&& 1#32) != 0#32) = false := by
  rw [list_getElem_congr hij hi hj] at hc; simp [hc]

private abbrev efPass1Inv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s s1 : FullState) (g_start g_cap ht_sz : BitVec 64) (R : Mem 64 → Prop)
    (p g_len wn : BitVec 64) (mp : Mem 64) : Prop :=
  ∃ sp : FullState,
    FullDenseInvW c F0 F_cur sp ∧ sp.core.cur_vars = s.core.cur_vars ∧
    sp.core.fuel = s.core.fuel ∧ sp.core.repr = s.core.repr ∧
    sp.core.inconsistent = s.core.inconsistent ∧ sp.core.arena = s1.core.arena ∧
    sp.core.arena_len = s1.core.arena_len ∧ p.toNat ≤ s1.core.arena_len ∧
    (p.toNat = s1.core.arena_len ∨ p.toNat ∈ fullArenaClauseRefsCore s1.core) ∧
    g_start.toNat ≤ g_len.toNat ∧ g_len.toNat ≤ g_cap.toNat ∧ wn.toNat ≤ c.red_cap ∧
    (∀ idx < wn.toNat, (sp.scratch.red_refs[idx]?.getD 0#32).toNat ∈
      fullArenaClauseRefsCore s1.core) ∧
    CongClHtInv c sp g_cap.toNat ht_sz.toNat ∧
    CongGateSeqOk 64 F_cur s.core.cur_vars sp.scratch.scratch_buf g_len.toNat 0 ∧
    (FullMem c sp ⋆ R) mp

private abbrev efPass1StepPost (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s s1 : FullState) (g_start g_cap ht_sz : BitVec 64) (R : Mem 64 → Prop)
    (gl' wn' : BitVec 64) (mj : Mem 64) : Prop :=
  ∃ sj : FullState,
    FullDenseInvW c F0 F_cur sj ∧ sj.core.cur_vars = s.core.cur_vars ∧
    sj.core.fuel = s.core.fuel ∧ sj.core.repr = s.core.repr ∧
    sj.core.inconsistent = s.core.inconsistent ∧ sj.core.arena = s1.core.arena ∧
    sj.core.arena_len = s1.core.arena_len ∧ g_start.toNat ≤ gl'.toNat ∧
    gl'.toNat ≤ g_cap.toNat ∧ wn'.toNat ≤ c.red_cap ∧
    (∀ idx < wn'.toNat, (sj.scratch.red_refs[idx]?.getD 0#32).toNat ∈
      fullArenaClauseRefsCore s1.core) ∧
    CongClHtInv c sj g_cap.toNat ht_sz.toNat ∧
    CongGateSeqOk 64 F_cur s.core.cur_vars sj.scratch.scratch_buf gl'.toNat 0 ∧
    (FullMem c sj ⋆ R) mj

private abbrev efNarrowPost (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s s1 sp : FullState) (ws2 : List (BitVec 32)) (g_start g_cap ht_sz : BitVec 64)
    (R : Mem 64 → Prop) (gl' : BitVec 64) (mg : Mem 64) : Prop :=
  ∃ sg : FullState,
    FullDenseInvW c F0 F_cur sg ∧ sg.core.cur_vars = s.core.cur_vars ∧
    sg.core.fuel = s.core.fuel ∧ sg.core.repr = s.core.repr ∧
    sg.core.inconsistent = s.core.inconsistent ∧ sg.core.arena = s1.core.arena ∧
    sg.core.arena_len = s1.core.arena_len ∧ sg.scratch.work_stk2 = ws2 ∧
    sg.scratch.red_refs = sp.scratch.red_refs ∧ g_start.toNat ≤ gl'.toNat ∧
    gl'.toNat ≤ g_cap.toNat ∧
    CongClHtInv c sg g_cap.toNat ht_sz.toNat ∧
    CongGateSeqOk 64 F_cur s.core.cur_vars sg.scratch.scratch_buf gl'.toNat 0 ∧
    (FullMem c sg ⋆ R) mg

private abbrev efPass2Inv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s s1 sp1 : FullState) (g_start g_cap wn : BitVec 64) (R : Mem 64 → Prop)
    (g_len wi : BitVec 64) (mp : Mem 64) : Prop :=
  ∃ sp : FullState,
    FullDenseInvW c F0 F_cur sp ∧ sp.core.cur_vars = s.core.cur_vars ∧
    sp.core.fuel = s.core.fuel ∧ sp.core.repr = s.core.repr ∧
    sp.core.inconsistent = s.core.inconsistent ∧ sp.core.arena = s1.core.arena ∧
    sp.core.arena_len = s1.core.arena_len ∧ sp.scratch.red_refs = sp1.scratch.red_refs ∧
    wi.toNat ≤ wn.toNat ∧ g_start.toNat ≤ g_len.toNat ∧ g_len.toNat ≤ g_cap.toNat ∧
    CongGateSeqOk congAndArityMax F_cur s.core.cur_vars sp.scratch.scratch_buf g_len.toNat 0 ∧
    (FullMem c sp ⋆ R) mp

private abbrev efPass2StepPost (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s s1 sp1 : FullState) (g_start g_cap : BitVec 64) (R : Mem 64 → Prop)
    (gl' : BitVec 64) (mj : Mem 64) : Prop :=
  ∃ sj : FullState,
    FullDenseInvW c F0 F_cur sj ∧ sj.core.cur_vars = s.core.cur_vars ∧
    sj.core.fuel = s.core.fuel ∧ sj.core.repr = s.core.repr ∧
    sj.core.inconsistent = s.core.inconsistent ∧ sj.core.arena = s1.core.arena ∧
    sj.core.arena_len = s1.core.arena_len ∧ sj.scratch.red_refs = sp1.scratch.red_refs ∧
    g_start.toNat ≤ gl'.toNat ∧ gl'.toNat ≤ g_cap.toNat ∧
    CongGateSeqOk congAndArityMax F_cur s.core.cur_vars sj.scratch.scratch_buf gl'.toNat 0 ∧
    (FullMem c sj ⋆ R) mj

private abbrev efCollectBase (c : FullCfg) (sp : FullState)
    (p_n sz_n : Nat) (usz k : BitVec 32) (ws2 : List (BitVec 32)) : Prop :=
  ws2.length = 2 * c.max_vars ∧ k.toNat ≤ sz_n ∧
  usz.toNat ≤ 1000001 ∧ usz.toNat ≤ k.toNat ∧ usz.toNat ≤ sp.core.cur_vars ∧
  (∀ j < usz.toNat, (ws2[j]?.getD 0#32).toNat < 2 * sp.core.cur_vars) ∧
  (∃ idxs : List Nat, idxs.length = usz.toNat ∧ idxs.Nodup ∧
    (∀ q ∈ idxs, q < k.toNat) ∧
    (∀ j < usz.toNat, ws2[j]? = sp.core.arena[p_n + 3 + (idxs[j]?.getD 0)]?) ∧
    (∀ q < k.toNat, q ∈ idxs ∨
      sp.core.vals[(sp.core.arena[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8))

private abbrev efCollectDone (F_cur : List (List Nat)) (cv : Nat) (usz : BitVec 32)
    (ws2 : List (BitVec 32)) : Prop :=
  usz.toNat ≤ 1000001 ∧ usz.toNat ≤ cv ∧
  (∀ j < usz.toNat, (ws2[j]?.getD 0#32).toNat < 2 * cv) ∧
  (∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
    (ws2[j]?.getD 0#32).toNat / 2 ≠ (ws2[j2]?.getD 0#32).toNat / 2) ∧
  (cnfOfClauses F_cur).EntailsClause (cnfClause
    ((List.range usz.toNat).map fun j => (ws2[j]?.getD 0#32).toNat))

private theorem ef_collect_init {c : FullCfg} {sp : FullState} {p_n sz_n : Nat}
    (hws2 : sp.scratch.work_stk2.length = 2 * c.max_vars) :
    efCollectBase c sp p_n sz_n 0#32 0#32 sp.scratch.work_stk2 :=
  ⟨hws2, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, (fun _ h => by cases h),
   ⟨[], rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩

private theorem ef_clHtInv_of_eq {c : FullCfg} {s s' : FullState} {ht_off ht_sz : Nat}
    (h : CongClHtInv c s ht_off ht_sz)
    (har : s'.core.arena = s.core.arena) (hal : s'.core.arena_len = s.core.arena_len)
    (hscr : ∀ idx, ht_off ≤ idx →
      s'.scratch.scratch_buf[idx]? = s.scratch.scratch_buf[idx]?) :
    CongClHtInv c s' ht_off ht_sz := by
  intro h64
  obtain ⟨hbd, hpow, ⟨e, he, hemp⟩, hrefs⟩ := h h64
  refine ⟨hbd, hpow, ⟨e, he, ?_⟩, fun idx hidx => ?_⟩
  · rw [hscr (ht_off + e) (by omega)]; exact hemp
  · dsimp only
    rw [hscr (ht_off + idx) (by omega)]
    have hr := hrefs idx hidx
    dsimp only at hr
    unfold fullArenaClauseRefs fullArenaClauseRefsCore
    rw [har, hal]
    exact hr

private theorem ef_clHtInv_of_core_eq {c : FullCfg} {s s' : FullState} {ht_off ht_sz : Nat}
    (h : CongClHtInv c s ht_off ht_sz)
    (har : s'.core.arena = s.core.arena) (hal : s'.core.arena_len = s.core.arena_len)
    (hscr : s'.scratch.scratch_buf = s.scratch.scratch_buf) :
    CongClHtInv c s' ht_off ht_sz :=
  ef_clHtInv_of_eq h har hal (fun _ _ => by rw [hscr])

private theorem ef_xorK_post {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s s1 sg sx : FullState} {g_start g_cap ht_sz wn ret : BitVec 64}
    {R : Mem 64 → Prop} {mx : Mem 64}
    (hdg : FullDenseInvW c F0 F_cur sg)
    (hcvg : sg.core.cur_vars = s.core.cur_vars) (hflg : sg.core.fuel = s.core.fuel)
    (hrepg : sg.core.repr = s.core.repr) (hincg : sg.core.inconsistent = s.core.inconsistent)
    (harg : sg.core.arena = s1.core.arena) (halg : sg.core.arena_len = s1.core.arena_len)
    (hwn_le : wn.toNat ≤ c.red_cap)
    (hrr_g_ok : ∀ idx < wn.toNat,
      (sg.scratch.red_refs[idx]?.getD 0#32).toNat ∈ fullArenaClauseRefsCore s1.core)
    (hht_g : CongClHtInv c sg g_cap.toNat ht_sz.toNat)
    (hlen_x : sx.LengthsOk c)
    (hce : { sx.core with tmp := sg.core.tmp, lit_mark := sg.core.lit_mark } = sg.core)
    (hse : { sx.scratch with scratch_buf := sg.scratch.scratch_buf } = sg.scratch)
    (hmk_x : FullLitMarksClear c sx)
    (hlo : g_start.toNat ≤ ret.toNat) (hhi : ret.toNat ≤ g_cap.toNat)
    (hhi_scr : ∀ idx, g_cap.toNat ≤ idx →
      sx.scratch.scratch_buf[idx]? = sg.scratch.scratch_buf[idx]?)
    (hseq_x : CongGateSeqOk 64 F_cur sg.core.cur_vars sx.scratch.scratch_buf ret.toNat 0)
    (hmx : (FullMem c sx ⋆ R) mx) :
    efPass1StepPost c F0 F_cur s s1 g_start g_cap ht_sz R ret wn mx := by
  have hdx := ef_denseInvW_of_xorK hdg hlen_x hce hse hmk_x
  obtain ⟨hinc_x, har_x, hal_x, hcv_x, _, _, hfu_x, hrep_x, _⟩ := ef_core_fields_of_tmp_lm hce
  obtain ⟨_, _, hrr_x⟩ := ef_scr_fields_of_buf hse
  exact ⟨sx, hdx, hcv_x.trans hcvg, hfu_x.trans hflg, hrep_x.trans hrepg, hinc_x.trans hincg,
    har_x.trans harg, hal_x.trans halg, hlo, hhi, hwn_le, by rw [hrr_x]; exact hrr_g_ok,
    ef_clHtInv_of_eq hht_g har_x hal_x hhi_scr, by rw [← hcvg]; exact hseq_x, hmx⟩

private theorem ef_vals_nsgt {vals : List (BitVec 8)} {i1 i2 : Nat}
    {hi1 : i1 < vals.length} (hi2 : i2 < vals.length) (heq : i1 = i2)
    (hc : (0#32 : BitVec 32).slt ((vals[i1]'hi1).signExtend 32) = false) :
    ¬ (0#32 : BitVec 32).slt ((vals[i2]?.getD 0#8).signExtend 32) = true := by
  subst heq; rw [List.getElem?_eq_getElem hi2, Option.getD_some, hc]; decide

private theorem ef_vals_ne0 {vals : List (BitVec 8)} {i1 i2 : Nat}
    {hi1 : i1 < vals.length} (hi2 : i2 < vals.length) (heq : i1 = i2)
    (hc : (vals[i1]'hi1).signExtend 32 ≠ 0#32) :
    (vals[i2]?.getD 0#8).signExtend 32 ≠ 0#32 := by
  subst heq; rw [List.getElem?_eq_getElem hi2, Option.getD_some]; exact hc

private theorem ef_denseInvW_with_tr {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hd : FullDenseInvW c F0 F_cur s) {tr' : List (BitVec 32)}
    (hl : tr'.length = 2 * c.max_vars) :
    FullDenseInvW c F0 F_cur
      { s with scratch := { s.scratch with tarjan_reach := tr' } } :=
  ⟨⟨hd.1.core_ok, { hd.1.scratch_ok with tarjan_reach_len := hl }⟩,
   hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩

private abbrev efHtEmptyCnt (scr : List (BitVec 32)) (ht_off ht_sz : Nat) : Nat :=
  (List.range ht_sz).countP fun idx => scr[ht_off + idx]? == some 0xFFFFFFFF#32

private theorem ef_ht_empty_init {scr : List (BitVec 32)} {ht_off ht_sz : Nat}
    (h : ∀ idx < ht_sz, scr[ht_off + idx]? = some 0xFFFFFFFF#32) :
    efHtEmptyCnt scr ht_off ht_sz = ht_sz := by
  unfold efHtEmptyCnt
  have hgo : ∀ n ≤ ht_sz,
      (List.range n).countP (fun idx => scr[ht_off + idx]? == some 0xFFFFFFFF#32) = n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.countP_append, ih (by omega), List.countP_cons, List.countP_nil]
      simp [h n (by omega)]
  exact hgo ht_sz (Nat.le_refl _)

private theorem ef_ht_empty_pos {scr : List (BitVec 32)} {ht_off ht_sz : Nat}
    (hpos : 0 < efHtEmptyCnt scr ht_off ht_sz) :
    ∃ e < ht_sz, scr[ht_off + e]? = some 0xFFFFFFFF#32 := by
  unfold efHtEmptyCnt at hpos
  obtain ⟨e, he_mem, he_pred⟩ := List.countP_pos_iff.mp hpos
  rw [List.mem_range] at he_mem
  exact ⟨e, he_mem, beq_iff_eq.mp he_pred⟩

private theorem ef_ht_empty_set {scr : List (BitVec 32)} {ht_off ht_sz slot : Nat}
    {v : BitVec 32} (hslot : slot < ht_sz) :
    efHtEmptyCnt scr ht_off ht_sz ≤ efHtEmptyCnt (scr.set (ht_off + slot) v) ht_off ht_sz + 1 := by
  unfold efHtEmptyCnt
  have hgo : ∀ n : Nat,
      (List.range n).countP (fun idx => scr[ht_off + idx]? == some 0xFFFFFFFF#32) ≤
      (List.range n).countP
        (fun idx => (scr.set (ht_off + slot) v)[ht_off + idx]? == some 0xFFFFFFFF#32) +
        (if slot < n then 1 else 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.countP_append, List.countP_append,
        List.countP_cons, List.countP_cons, List.countP_nil, List.countP_nil]
      by_cases hsn : slot = n
      · have hs_not : ¬ slot < n := by omega
        have hs_lt : slot < n + 1 := by omega
        have he : (if (scr[ht_off + n]? == some 0xFFFFFFFF#32) = true then 1 else 0) ≤ 1 := by
          split <;> decide
        simp only [hs_not, hs_lt, ↓reduceIte] at ih ⊢
        omega
      · have heq_b : ((scr.set (ht_off + slot) v)[ht_off + n]? == some 0xFFFFFFFF#32) =
            (scr[ht_off + n]? == some 0xFFFFFFFF#32) := by
          rw [List.getElem?_set_ne (by omega)]
        rw [heq_b]
        have hiff : (slot < n + 1) ↔ (slot < n) := by omega
        by_cases hlt : slot < n
        · simp only [hlt, hiff.mpr hlt, ↓reduceIte] at ih ⊢; omega
        · have hn1 : ¬ slot < n + 1 := fun h => hlt (hiff.mp h)
          simp only [hlt, hn1, ↓reduceIte] at ih ⊢; omega
  have hs_lt : slot < ht_sz := hslot
  simpa [hs_lt] using hgo ht_sz

private theorem ef_ht_lim_lt {ht_sz : BitVec 64} (h64 : 64 ≤ ht_sz.toNat)
    (hsc : ht_sz.toNat < 2 ^ 28) :
    ((ht_sz * 3#64) >>> 2#64).toNat = (ht_sz.toNat * 3) / 4 ∧
    ((ht_sz * 3#64) >>> 2#64).toNat < ht_sz.toNat := by
  have hm : (ht_sz * 3#64).toNat = ht_sz.toNat * 3 := by
    rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hs : ((ht_sz * 3#64) >>> 2#64).toNat = (ht_sz.toNat * 3) / 4 := by
    rw [show ((ht_sz * 3#64) >>> 2#64 : BitVec 64) = (ht_sz * 3#64) >>> (2 : Nat) from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm]
  exact ⟨hs, by omega⟩

private theorem ef_ht_probe_step_ok {ht_sz slot : BitVec 64} {e p : Nat}
    (_hp : 6 ≤ p) (hsz : ht_sz.toNat = 2 ^ p) (hsz_lt : ht_sz.toNat < 2 ^ 30)
    (he : e < ht_sz.toNat) (hsl : slot.toNat < ht_sz.toNat) (hne : slot.toNat ≠ e) :
    let slot' := (slot + 1#64) &&& (ht_sz - 1#64)
    slot'.toNat < ht_sz.toNat ∧
    (e + ht_sz.toNat - slot'.toNat) % ht_sz.toNat <
      (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat := by
  intro slot'
  have hmask : (ht_sz - 1#64).toNat = 2 ^ p - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      change 1 ≤ ht_sz.toNat; rw [hsz]; exact Nat.two_pow_pos p))]
    change ht_sz.toNat - 1 = 2 ^ p - 1; omega
  have hs1 : (slot + 1#64).toNat = slot.toNat + 1 := bv64_add1_lt (by omega)
  have hnx : slot'.toNat = (slot.toNat + 1) % ht_sz.toNat := by
    dsimp only [slot']
    rw [BitVec.toNat_and, hs1, hmask, Nat.and_two_pow_sub_one_eq_mod, hsz]
  refine ⟨by rw [hnx]; exact Nat.mod_lt _ (by omega), ?_⟩
  rw [hnx]
  by_cases hwrap : slot.toNat + 1 < ht_sz.toNat
  · rw [Nat.mod_eq_of_lt hwrap]
    by_cases hse : slot.toNat < e
    · have h1 : (e + ht_sz.toNat - (slot.toNat + 1)) % ht_sz.toNat = e - (slot.toNat + 1) := by
        rw [show e + ht_sz.toNat - (slot.toNat + 1) = ht_sz.toNat + (e - (slot.toNat + 1)) by
          omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat = e - slot.toNat := by
        rw [show e + ht_sz.toNat - slot.toNat = ht_sz.toNat + (e - slot.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hes : e < slot.toNat := by omega
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have hlast : slot.toNat + 1 = ht_sz.toNat := by omega
    rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt he]
    have hlt_e : e < slot.toNat := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem ef_ht_slot_lt {ht_sz hv : BitVec 64} {p : Nat}
    (_hp : 6 ≤ p) (hsz : ht_sz.toNat = 2 ^ p) :
    ((hv ^^^ (hv >>> 16#64)) &&& (ht_sz - 1#64)).toNat < ht_sz.toNat := by
  have hmask : (ht_sz - 1#64).toNat = 2 ^ p - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      change 1 ≤ ht_sz.toNat; rw [hsz]; exact Nat.two_pow_pos p))]
    change ht_sz.toNat - 1 = 2 ^ p - 1; omega
  rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hsz]
  exact Nat.mod_lt _ (Nat.two_pow_pos p)

private def efCas2 (a b : BitVec 32) : BitVec 32 × BitVec 32 :=
  if b < a then (b, a) else (a, b)

private theorem ef_cas2_perm (a b : BitVec 32) :
    [(efCas2 a b).1, (efCas2 a b).2].Perm [a, b] := by
  unfold efCas2; split
  · exact List.Perm.swap a b []
  · exact List.Perm.refl _

private theorem ef_cas2_max_right {a b : BitVec 32} (hb : b = 0xFFFFFFFF#32) :
    (efCas2 a b).2 = 0xFFFFFFFF#32 := by
  subst hb; unfold efCas2
  have hnl : ¬ (0xFFFFFFFF#32 : BitVec 32) < a := by bv_omega
  simp [hnl]

private theorem ef_cas2_max_both {a b : BitVec 32} (ha : a = 0xFFFFFFFF#32)
    (hb : b = 0xFFFFFFFF#32) : efCas2 a b = (0xFFFFFFFF#32, 0xFFFFFFFF#32) := by
  subst ha; subst hb; decide

private abbrev efCas9 (x0 x1 x2 x3 x4 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (a0, a1) := efCas2 x0 x1
  let (b3, b4) := efCas2 x3 x4
  let (c2, c4) := efCas2 x2 b4
  let (d2, d3) := efCas2 c2 b3
  let (e1, e4) := efCas2 a1 c4
  let (f0, f3) := efCas2 a0 d3
  let (g0, g2) := efCas2 f0 d2
  let (h1, h3) := efCas2 e1 f3
  let (i1, i2) := efCas2 h1 g2
  (g0, i1, i2, h3, e4)

private theorem ef_cas9_perm_max (x0 x1 x2 x3 x4 : BitVec 32) :
    let r := efCas9 x0 x1 x2 x3 x4
    [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2].Perm [x0, x1, x2, x3, x4] ∧
    (x3 = 0xFFFFFFFF#32 → x4 = 0xFFFFFFFF#32 →
      r.2.2.2.1 = 0xFFFFFFFF#32 ∧ r.2.2.2.2 = 0xFFFFFFFF#32) ∧
    (x4 = 0xFFFFFFFF#32 → r.2.2.2.2 = 0xFFFFFFFF#32) := by
  dsimp only [efCas9]
  let a := efCas2 x0 x1; let b := efCas2 x3 x4
  let c := efCas2 x2 b.2; let d := efCas2 c.1 b.1
  let e := efCas2 a.2 c.2; let f := efCas2 a.1 d.2
  let g := efCas2 f.1 d.1; let h := efCas2 e.1 f.2
  let i := efCas2 h.1 g.2
  have ha := ef_cas2_perm x0 x1; have hb := ef_cas2_perm x3 x4
  have hc := ef_cas2_perm x2 b.2; have hd := ef_cas2_perm c.1 b.1
  have he := ef_cas2_perm a.2 c.2; have hf := ef_cas2_perm a.1 d.2
  have hg := ef_cas2_perm f.1 d.1; have hh := ef_cas2_perm e.1 f.2
  have hi := ef_cas2_perm h.1 g.2
  have hperm : [g.1, i.1, i.2, h.2, e.2].Perm [x0, x1, x2, x3, x4] := by
    have p0 := (hi.append (List.Perm.refl [h.2, e.2])).cons g.1
    have p1 := ((List.Perm.swap h.2 g.2 [e.2]).cons h.1).cons g.1
    have p2 := (hh.append (List.Perm.refl [g.2, e.2])).cons g.1
    have p3 := ((List.Perm.swap g.2 f.2 [e.2]).cons e.1).cons g.1
    have p4 := (List.Perm.swap g.2 e.1 [f.2, e.2]).cons g.1
    have p5 := hg.append (List.Perm.refl [e.1, f.2, e.2])
    have p6 := ((List.Perm.swap f.2 e.1 [e.2]).cons d.1).cons f.1
    have p7 := (List.Perm.swap f.2 d.1 [e.1, e.2]).cons f.1
    have p8 := hf.append (List.Perm.refl [d.1, e.1, e.2])
    have p9 := (List.Perm.refl [a.1, d.2, d.1]).append he
    have p10 := (List.Perm.swap d.1 d.2 [a.2, c.2]).cons a.1
    have p11 := ((List.Perm.swap a.2 d.2 [c.2]).cons d.1).cons a.1
    have p12 := (List.Perm.swap a.2 d.1 [d.2, c.2]).cons a.1
    have p13 := ha.append (List.Perm.refl [d.1, d.2, c.2])
    have p14 := (List.Perm.refl [x0, x1]).append (hd.append (List.Perm.refl [c.2]))
    have p15 := (((List.Perm.swap c.2 b.1 []).cons c.1).cons x1).cons x0
    have p16 := (List.Perm.refl [x0, x1]).append (hc.append (List.Perm.refl [b.1]))
    have p17 := (List.Perm.refl [x0, x1, x2]).append ((List.Perm.swap b.1 b.2 []).trans hb)
    exact p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans
      (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans
        (p16.trans p17))))))))))))))))
  refine ⟨hperm, fun hx3 hx4 => ?_, fun hx4 => ?_⟩
  · have hb_eq : efCas2 x3 x4 = (0xFFFFFFFF#32, 0xFFFFFFFF#32) := ef_cas2_max_both hx3 hx4
    have hc4 := ef_cas2_max_right (a := x2) (congrArg Prod.snd hb_eq)
    have hd3 := ef_cas2_max_right (a := (efCas2 x2 (efCas2 x3 x4).2).1)
      (congrArg Prod.fst hb_eq)
    have he4 := ef_cas2_max_right (a := (efCas2 x0 x1).2) hc4
    have hf3 := ef_cas2_max_right (a := (efCas2 x0 x1).1) hd3
    have hh3 := ef_cas2_max_right
      (a := (efCas2 (efCas2 x0 x1).2 (efCas2 x2 (efCas2 x3 x4).2).2).1) hf3
    exact ⟨hh3, he4⟩
  · have hb4 := ef_cas2_max_right (a := x3) hx4
    have hc4 := ef_cas2_max_right (a := x2) hb4
    exact ef_cas2_max_right (a := (efCas2 x0 x1).2) hc4

private theorem ef_cas9_u32_ok {cv : Nat} (_hcv : cv < 2 ^ 29)
    {usz x0 x1 x2 x3 x4 : BitVec 32} (hu3 : 3 ≤ usz.toNat) (hu5 : usz.toNat ≤ 5)
    (hlt : ∀ r < usz.toNat, ([x0, x1, x2, x3, x4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv)
    (hc3 : usz.toNat ≤ 3 → x3 = 0xFFFFFFFF#32 ∧ x4 = 0xFFFFFFFF#32)
    (hc4 : usz.toNat ≤ 4 → x4 = 0xFFFFFFFF#32) :
    let r := efCas9 x0 x1 x2 x3 x4
    r.1.toNat < 2 * cv ∧ r.2.1.toNat < 2 * cv ∧ r.2.2.1.toNat < 2 * cv ∧
    (4 ≤ usz.toNat → r.2.2.2.1.toNat < 2 * cv) ∧
    (5 ≤ usz.toNat → r.2.2.2.2.toNat < 2 * cv) := by
  intro r
  obtain ⟨hperm, hmax3, hmax4⟩ := ef_cas9_perm_max x0 x1 x2 x3 x4
  have hmem_all : ∀ z ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2],
      z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 := fun z hz => by
    have := hperm.mem_iff.mp hz
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using this
  have hx0 : x0.toNat < 2 * cv := hlt 0 (by omega)
  have hx1 : x1.toNat < 2 * cv := hlt 1 (by omega)
  have hx2 : x2.toNat < 2 * cv := hlt 2 (by omega)
  have hlt_of_in4 : ∀ z ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2],
      z.toNat < 2 * cv ∨ z = 0xFFFFFFFF#32 := fun z hz => by
    rcases hmem_all z hz with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hx0
    · exact Or.inl hx1
    · exact Or.inl hx2
    · by_cases h4 : 4 ≤ usz.toNat
      · exact Or.inl (hlt 3 (by omega))
      · exact Or.inr (hc3 (by omega)).1
    · by_cases h5 : 5 ≤ usz.toNat
      · exact Or.inl (hlt 4 (by omega))
      · exact Or.inr (hc4 (by omega))
  by_cases h4 : 4 ≤ usz.toNat
  · by_cases h5 : 5 ≤ usz.toNat
    · have hx3 : x3.toNat < 2 * cv := hlt 3 (by omega)
      have hx4 : x4.toNat < 2 * cv := hlt 4 (by omega)
      have hall : ∀ z ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2], z.toNat < 2 * cv :=
        fun z hz => by
          rcases hmem_all z hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      exact ⟨hall _ (by simp), hall _ (by simp), hall _ (by simp),
        fun _ => hall _ (by simp), fun _ => hall _ (by simp)⟩
    · have hu4 : usz.toNat = 4 := by omega
      have he4_ff : r.2.2.2.2 = 0xFFFFFFFF#32 := hmax4 (hc4 (by omega))
      have hp4 : [r.1, r.2.1, r.2.2.1, r.2.2.2.1].Perm [x0, x1, x2, x3] := by
        have hperm' : ([r.1, r.2.1, r.2.2.1, r.2.2.2.1] ++ [0xFFFFFFFF#32]).Perm
            ([x0, x1, x2, x3] ++ [0xFFFFFFFF#32]) := by
          have hx4_ff := hc4 (by omega); subst hx4_ff
          dsimp only [r]; rw [he4_ff] at hperm
          simpa only [List.cons_append, List.nil_append] using hperm
        exact (List.perm_cons 0xFFFFFFFF#32).mp
          ((List.perm_append_singleton 0xFFFFFFFF#32
            [r.1, r.2.1, r.2.2.1, r.2.2.2.1]).symm.trans
            (hperm'.trans (List.perm_append_singleton 0xFFFFFFFF#32 [x0, x1, x2, x3])))
      have hx3 : x3.toNat < 2 * cv := hlt 3 (by omega)
      have hall4 : ∀ z ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2.1], z.toNat < 2 * cv := fun z hz => by
        rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using
          hp4.mem_iff.mp hz : z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3) with
          rfl | rfl | rfl | rfl <;> assumption
      exact ⟨hall4 _ (by simp), hall4 _ (by simp), hall4 _ (by simp),
        fun _ => hall4 _ (by simp), fun hc => absurd hc (by omega)⟩
  · have hu3_eq : usz.toNat = 3 := by omega
    obtain ⟨hx3_ff, hx4_ff⟩ := hc3 (by omega)
    obtain ⟨hh3_ff, he4_ff⟩ := hmax3 hx3_ff hx4_ff
    have hp3 : [r.1, r.2.1, r.2.2.1].Perm [x0, x1, x2] := by
      have hperm' : ([r.1, r.2.1, r.2.2.1, 0xFFFFFFFF#32] ++ [0xFFFFFFFF#32]).Perm
          ([x0, x1, x2, 0xFFFFFFFF#32] ++ [0xFFFFFFFF#32]) := by
        subst hx3_ff; subst hx4_ff
        dsimp only [r]; rw [hh3_ff, he4_ff] at hperm
        simpa only [List.cons_append, List.nil_append] using hperm
      have h4 : ([r.1, r.2.1, r.2.2.1] ++ [0xFFFFFFFF#32]).Perm
          ([x0, x1, x2] ++ [0xFFFFFFFF#32]) :=
        (List.perm_cons 0xFFFFFFFF#32).mp
          ((List.perm_append_singleton 0xFFFFFFFF#32
            [r.1, r.2.1, r.2.2.1, 0xFFFFFFFF#32]).symm.trans
            (hperm'.trans (List.perm_append_singleton 0xFFFFFFFF#32
              [x0, x1, x2, 0xFFFFFFFF#32])))
      exact (List.perm_cons 0xFFFFFFFF#32).mp
        ((List.perm_append_singleton 0xFFFFFFFF#32 [r.1, r.2.1, r.2.2.1]).symm.trans
          (h4.trans (List.perm_append_singleton 0xFFFFFFFF#32 [x0, x1, x2])))
    have hall3 : ∀ z ∈ [r.1, r.2.1, r.2.2.1], z.toNat < 2 * cv := fun z hz => by
      rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using
        hp3.mem_iff.mp hz : z = x0 ∨ z = x1 ∨ z = x2) with rfl | rfl | rfl <;> assumption
    exact ⟨hall3 _ (by simp), hall3 _ (by simp), hall3 _ (by simp),
      fun hc => absurd hc (by omega), fun hc => absurd hc (by omega)⟩

private theorem ef_cas_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64}
    (h : ∀ m_cas : Mem 64, m = m_cas → wp Γ Q X e m) : wp Γ Q X e m :=
  h m rfl

local macro "ef_cas_step" sw:term "," x:term "," y:term "," a:ident "," b:ident "," c:ident
    "," h:ident : tactic =>
  `(tactic| (
    c0_hstraight!
    refine ef_cas_with_mem fun m_cas hm_cas => ?_
    refine wp_join_group (ts := [i32, i32, i32])
      (fun (x', y', sw', ()) mc =>
        mc = m_cas ∧ (x', y') = efCas2 $x $y ∧ (x' = $x ∨ x' = $y) ∧ (y' = $x ∨ y' = $y))
      ?_
      (fun Jc hJc => by
        c0_hstraight!; c0_hsplit
        · c0_hstraight!
          have hlt : $y < $x := by bv_omega
          exact hJc ($y, $x, $x, ()) _ ⟨hm_cas, by simp [efCas2, hlt], Or.inr rfl, Or.inl rfl⟩
        · have hnlt : ¬ $y < $x := by bv_omega
          c0_hstraight!
          exact hJc ($x, $y, $sw, ()) _ ⟨hm_cas, by simp [efCas2, hnlt], Or.inl rfl, Or.inr rfl⟩)
    rintro _ ⟨$b:ident, $c:ident, $a:ident, ⟨⟩⟩ mc ⟨hmc, hxy, _, _⟩
    subst hmc; rw [← hm_cas]
    have $h : ($b, $c) = efCas2 $x $y := hxy))

private theorem ef_rr_push_step {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s s1 sb : FullState} {g_start g_cap ht_sz g_len wn p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdb : FullDenseInvW c F0 F_cur sb)
    (hcv_p : sb.core.cur_vars = s.core.cur_vars) (hfl_p : sb.core.fuel = s.core.fuel)
    (hrep_p : sb.core.repr = s.core.repr) (hinc_p : sb.core.inconsistent = s.core.inconsistent)
    (har_p : sb.core.arena = s1.core.arena) (hal_p : sb.core.arena_len = s1.core.arena_len)
    (hgl_lo : g_start.toNat ≤ g_len.toNat) (hgl_hi : g_len.toNat ≤ g_cap.toNat)
    (hwn_lt : wn.toNat < c.red_cap) (hwn1_n : (wn + 1#64).toNat = wn.toNat + 1)
    (hp_tr : (p.setWidth 32).toNat = p.toNat) (hp_ref : p.toNat ∈ fullArenaClauseRefsCore s1.core)
    (hrr_p : ∀ idx < wn.toNat,
      (sb.scratch.red_refs[idx]?.getD 0#32).toNat ∈ fullArenaClauseRefsCore s1.core)
    (hht_p : CongClHtInv c sb g_cap.toNat ht_sz.toNat)
    (hseq_p : CongGateSeqOk 64 F_cur s.core.cur_vars sb.scratch.scratch_buf g_len.toNat 0)
    (hm : (FullMem c { sb with scratch := { sb.scratch with
        red_refs := sb.scratch.red_refs.set wn.toNat (p.setWidth 32) } } ⋆ R) m) :
    efPass1StepPost c F0 F_cur s s1 g_start g_cap ht_sz R g_len (wn + 1#64) m := by
  let sb' : FullState := { sb with scratch := { sb.scratch with
    red_refs := sb.scratch.red_refs.set wn.toNat (p.setWidth 32) } }
  have hrrl := hdb.1.scratch_ok.red_refs_len
  exact ⟨sb', fullDenseInvW_with_rr hdb (by rw [List.length_set]; exact hrrl),
    hcv_p, hfl_p, hrep_p, hinc_p, har_p, hal_p, hgl_lo, hgl_hi, by omega,
    by rw [hwn1_n]; exact ef_rr_push_ok (by omega) hp_tr hp_ref hrr_p,
    ef_clHtInv_of_core_eq hht_p rfl rfl rfl, hseq_p, hm⟩

private theorem ef_extAnd_spec {maxA : Nat} {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sb : FullState} {usz : BitVec 32} {gl g_cap tk_lim rsz : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hmaxA : maxA ≤ congAndArityMax) (hdb : FullDenseInvW c F0 F_cur sb)
    (hu3 : 3 ≤ usz.toNat) (hum : usz.toNat - 1 ≤ maxA) (hucv : usz.toNat ≤ sb.core.cur_vars)
    (hgl : gl.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ c.scratch_cap)
    (hseq : CongGateSeqOk maxA F_cur sb.core.cur_vars sb.scratch.scratch_buf gl.toNat 0)
    (hlt : ∀ j < usz.toNat, (sb.scratch.work_stk2[j]?.getD 0#32).toNat < 2 * sb.core.cur_vars)
    (hdiff : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
      (sb.scratch.work_stk2[j]?.getD 0#32).toNat / 2 ≠
        (sb.scratch.work_stk2[j2]?.getD 0#32).toNat / 2)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range usz.toNat).map fun j => (sb.scratch.work_stk2[j]?.getD 0#32).toNat)))
    (hm : (FullMem c { sb with scratch := { sb.scratch with res_sz := rsz } } ⋆ R) m)
    (hK : ∀ ret tmp' lm' mclr' wsort' scr' rsz' m',
      let s' : FullState :=
        { sb with
          core := { sb.core with tmp := tmp', lit_mark := lm', min_clr := mclr' }
          scratch := { sb.scratch with wsort := wsort', scratch_buf := scr', res_sz := rsz' } }
      FullDenseInvW c F0 F_cur s' → gl.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < gl.toNat, scr'[idx]? = sb.scratch.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = sb.scratch.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur sb.core.cur_vars scr' ret.toNat 0 →
      (FullMem c s' ⋆ R) m' → Q (ret, ()) m') :
    Spec.fullCongExtractAndClauseFidSpec (c.hdr, usz, gl, g_cap, tk_lim, ()) m Q X :=
  ⟨maxA, c, F0, F_cur, { sb with scratch := { sb.scratch with res_sz := rsz } }, R, hmaxA, rfl,
   fullDenseInvW_with_rsz hdb rsz, hu3, hum, hucv, hgl, hgcap, hseq, hlt,
   fun j hj j2 hj2 hne heq => hdiff j hj j2 hj2 hne (congrArg (· / 2) heq), hent, hm, hK⟩

/-- Low 32-bit projection of a packed `(u32, u32)` pair in a `BitVec 64`. -/
private theorem ef_pack32_lo (a b : BitVec 32) :
    (a.setWidth 64 ||| (b.setWidth 64 <<< 32)).setWidth 32 = a := by
  ext i hi; simp

/-- High 32-bit projection of a packed `(u32, u32)` pair in a `BitVec 64`. -/
private theorem ef_pack32_hi (a b : BitVec 32) :
    ((a.setWidth 64 ||| (b.setWidth 64 <<< 32)) >>> 32).setWidth 32 = b := by
  ext i hi
  simp [show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, show i < 64 by omega,
    BitVec.getLsbD_eq_getElem, hi]

/-- Low 32-bit projection of a packed `(u64 < 2^32, u64 < 2^32)` pair in a `BitVec 64`. -/
private theorem ef_pack64_lo {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) :
    (a ||| (b <<< 32)) &&& 0xFFFFFFFF#64 = a := by
  have hm : ∀ j, j < 64 → Nat.testBit 4294967295 j = decide (j < 32) := by decide
  ext i hi
  have hmask : (0xFFFFFFFF#64 : BitVec 64)[i] = decide (i < 32) := by
    rw [BitVec.getElem_eq_testBit_toNat]; exact hm i hi
  by_cases h32 : i < 32
  · simp [h32, hmask]
  · simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
    rw [hmask]
    simp [h32, BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_lt_two_pow (show a.toNat < 2 ^ i from
        Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- High 32-bit projection of a packed `(u64 < 2^32, u64 < 2^32)` pair in a `BitVec 64`. -/
private theorem ef_pack64_hi {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| (b <<< 32)) >>> 32 = b := by
  ext i hi
  by_cases h32 : 32 + i < 64
  · simp [h32]
    by_cases hi32 : i < 32
    · simp [BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_lt_two_pow (show a.toNat < 2 ^ (32 + i) from
          Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]
    · omega
  · simp [BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_lt_two_pow (show a.toNat < 2 ^ (32 + i) from
        Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (show (b.toNat <<< 32 % 2 ^ 64) < 2 ^ (32 + i) from
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (show b.toNat < 2 ^ i from
        Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem ef_extractXorK_spec {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sg : FullState} {ws2 : List (BitVec 32)} {usz neg_p : BitVec 32}
    {gl g_cap ht_off ht_sz : BitVec 64}
    {R : Mem 64 → Prop} {mg : Mem 64} {Q : Post [i64]} {X : XPost} {cv : Nat}
    (hdg : FullDenseInvW c F0 F_cur sg) (hws2g : sg.scratch.work_stk2 = ws2)
    (hcv : sg.core.cur_vars = cv) (hu4 : 4 ≤ usz.toNat) (hu5 : usz.toNat ≤ 5)
    (hucv : usz.toNat ≤ cv) (hgl : gl.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ c.scratch_cap)
    (hht : CongClHtInv c sg ht_off.toNat ht_sz.toNat)
    (hseq : CongGateSeqOk 64 F_cur sg.core.cur_vars sg.scratch.scratch_buf gl.toNat 0)
    (hlt : ∀ j < usz.toNat, (ws2[j]?.getD 0#32).toNat < 2 * cv)
    (hneg : (neg_p &&& 1#32).toNat = (List.range usz.toNat).foldl
      (fun acc i => acc ^^^ ((ws2[i]?.getD 0#32).toNat % 2)) 0)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range usz.toNat).map fun j => (ws2[j]?.getD 0#32).toNat)))
    (hmg : (FullMem c sg ⋆ R) mg)
    (hK : ∀ ret sx mx, sx.LengthsOk c →
      { sx.core with tmp := sg.core.tmp, lit_mark := sg.core.lit_mark } = sg.core →
      { sx.scratch with scratch_buf := sg.scratch.scratch_buf } = sg.scratch →
      FullLitMarksClear c sx → gl.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < gl.toNat, sx.scratch.scratch_buf[idx]? = sg.scratch.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → sx.scratch.scratch_buf[idx]? = sg.scratch.scratch_buf[idx]?) →
      CongGateSeqOk 64 F_cur sg.core.cur_vars sx.scratch.scratch_buf ret.toNat 0 →
      (FullMem c sx ⋆ R) mx → Q (ret, ()) mx) :
    Spec.fullCongExtractXorKSpec (c.hdr, usz.setWidth 64 ||| (neg_p.setWidth 64 <<< 32),
      gl, g_cap, ht_off, ht_sz, ()) mg Q X := by
  dsimp only [Spec.fullCongExtractXorKSpec]
  rw [ef_pack32_lo, ef_pack32_hi]
  exact ⟨64, c, F0, F_cur, sg, R, by decide, Nat.le_refl _, rfl, hdg.1, hdg.2.1, hdg.2.2.1,
   hdg.2.2.2.1, hdg.2.2.2.2.2.1, by omega, hu5, by rw [hcv]; exact hucv, hgl, hgcap, hht, hseq,
   by rw [hws2g, hcv]; exact hlt, by rw [hws2g]; exact hneg, by rw [hws2g]; exact hent,
   hmg, hK⟩

private theorem ef_tryXorIte_spec {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sg : FullState} {ws2 : List (BitVec 32)} {usz l0 l1 l2 : BitVec 32}
    {gl g_cap ht_off ht_sz : BitVec 64}
    {R : Mem 64 → Prop} {mg : Mem 64} {Q : Post [i64]} {X : XPost} {cv : Nat}
    (hdg : FullDenseInvW c F0 F_cur sg) (hcv : sg.core.cur_vars = cv) (hu3 : usz.toNat = 3)
    (hl0 : l0 = ws2[0]?.getD 0#32) (hl1 : l1 = ws2[1]?.getD 0#32) (hl2 : l2 = ws2[2]?.getD 0#32)
    (hlt : ∀ j < usz.toNat, (ws2[j]?.getD 0#32).toNat < 2 * cv)
    (hdiff : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
      (ws2[j]?.getD 0#32).toNat / 2 ≠ (ws2[j2]?.getD 0#32).toNat / 2)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range usz.toNat).map fun j => (ws2[j]?.getD 0#32).toNat)))
    (hgl5 : gl.toNat + 5 ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ c.scratch_cap)
    (hht : CongClHtInv c sg ht_off.toNat ht_sz.toNat)
    (hseq : CongGateSeqOk 64 F_cur sg.core.cur_vars sg.scratch.scratch_buf gl.toNat 0)
    (hmg : (FullMem c sg ⋆ R) mg)
    (hK : ∀ ret sx mg', sx.LengthsOk c →
      { sx.core with tmp := sg.core.tmp, lit_mark := sg.core.lit_mark } = sg.core →
      { sx.scratch with scratch_buf := sg.scratch.scratch_buf } = sg.scratch →
      FullLitMarksClear c sx → gl.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < gl.toNat, sx.scratch.scratch_buf[idx]? = sg.scratch.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx →
        sx.scratch.scratch_buf[idx]? = sg.scratch.scratch_buf[idx]?) →
      CongGateSeqOk 64 F_cur sg.core.cur_vars sx.scratch.scratch_buf ret.toNat 0 →
      (FullMem c sx ⋆ R) mg' → Q (ret, ()) mg') :
    Spec.fullCongTryXorIteSpec (c.hdr, l0.setWidth 64 ||| (l1.setWidth 64 <<< 32), l2,
      gl ||| (g_cap <<< 32), ht_off, ht_sz, ()) mg Q X := by
  have hsc := c.hscr; unfold dimacsBound at hsc
  dsimp only [Spec.fullCongTryXorIteSpec]
  rw [ef_pack32_lo, ef_pack32_hi, ef_pack64_lo (by omega), ef_pack64_hi (by omega) (by omega)]
  subst hl0; subst hl1; subst hl2
  exact ⟨64, c, F0, F_cur, sg, R, by decide, Nat.le_refl _, rfl, hdg.1, hdg.2.1, hdg.2.2.1,
    hdg.2.2.2.1, hdg.2.2.2.2.2.1, by rw [hcv]; exact hlt 0 (by omega),
    by rw [hcv]; exact hlt 1 (by omega), by rw [hcv]; exact hlt 2 (by omega),
    hdiff 0 (by omega) 1 (by omega) (by decide), hdiff 0 (by omega) 2 (by omega) (by decide),
    hdiff 1 (by omega) 2 (by omega) (by decide),
    by simpa [hu3, List.range_succ] using hent, hgl5, hgcap, hht, hseq, hmg, hK⟩

/-! ## 2. Modular Stage Expressions & Sub-Proofs -/

private abbrev efL1 {V : Ty → Type} {L : List Ty → Type} {r s : Ty}
    (c : OpCode [r] [s]) (a : Arg V r) (k : V s → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [r], code := c, args := (a, ()) } fun (x, ()) => k x

private abbrev efL2 {V : Ty → Type} {L : List Ty → Type} {r1 r2 s : Ty}
    (c : OpCode [r1, r2] [s]) (a : Arg V r1) (b : Arg V r2)
    (k : V s → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [r1, r2], code := c, args := (a, (b, ())) } fun (x, ()) => k x

private abbrev efCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (a b : Arg V i32) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [i32, i32], code := .cmp op i32 .bool (by decide), args := (a, (b, ())) }
    fun (x, ()) => k x

private abbrev efCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (a b : Arg V i64) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [i64, i64], code := .cmp op i64 .bool (by decide), args := (a, (b, ())) }
    fun (x, ()) => k x

private abbrev efLd32Idx {V : Ty → Type} {L : List Ty → Type}
    (base idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  efL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun off =>
  efL2 (.add i64) (.var base) (.var off) fun ptr => .load i32 (.var ptr) k

private abbrev efLd8 {V : Ty → Type} {L : List Ty → Type}
    (base : V i64) (idx : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
  efL1 (.zext 32 64) (.var idx) fun i64v =>
  efL2 (.add i64) (.var base) (.var i64v) fun ptr => .load i8 (.var ptr) k

private abbrev efSgn0 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x : V i8) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  efL1 (.trunc 32 8) (.imm (0 : BitVec 32)) fun a =>
  efL1 (.sext 8 32) (.var x) fun b =>
  efL1 (.sext 8 32) (.var a) fun c => efCmp32 op (.var b) (.var c) k

private def efInitExpr {V : Ty → Type} {L : List Ty → Type}
    (h g_cap lcnt scr nlits : V i64)
    (k : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Jl => .cons (fun (li, ()) =>
    efCmp64 .ult (.var li) (.var nlits) fun cl => .jnz (.var cl) (
      efL2 (.mul i64) (.var li) (.imm (4 : BitVec 64)) fun off =>
      efL2 (.add i64) (.var lcnt) (.var off) fun ptr =>
      .store (t := i32) (.imm (0 : BitVec 32)) (.var ptr) (
      efL2 (.add i64) (.var li) (.imm (1 : BitVec 64)) fun li1 => .jump Jl.fst (.var li1, ()))) (
    .group (sig := [[i64]]) (fun _Jm => .cons (fun (ht_max, ()) =>
      .group (sig := [[i64, i64]]) (fun _Jsz => .cons k .nil) fun Js =>
      efCmp64 .uge (.var ht_max) (.imm (64 : BitVec 64)) fun c64 => .jnz (.var c64) (
        efL2 (.add i64) (.var h) (.imm (488 : BitVec 64)) fun pnir =>
        .load i64 (.var pnir) fun nir =>
        efL2 (.add i64) (.var nir) (.imm (16 : BitVec 64)) fun n16 =>
        efL2 (.mul i64) (.var n16) (.imm (3 : BitVec 64)) fun tgt =>
        .group (sig := [[i64]]) (fun Jd => .cons (fun (ht_sz, ()) =>
          .group (sig := [[]]) (fun _Jh => .cons (fun () =>
            efL2 (.mul i64) (.var ht_sz) (.imm (3 : BitVec 64)) fun sz3 =>
            efL1 (.sext 32 64) (.imm (2 : BitVec 32)) fun s2 =>
            efL2 (.lshr i64) (.var sz3) (.var s2) fun ht_lim =>
            .group (sig := [[i64]]) (fun Jhi => .cons (fun (hi, ()) =>
              efCmp64 .ult (.var hi) (.var ht_sz) fun chi => .jnz (.var chi) (
                efL2 (.add i64) (.var g_cap) (.var hi) fun hidx =>
                efL2 (.mul i64) (.var hidx) (.imm (4 : BitVec 64)) fun hoff =>
                efL2 (.add i64) (.var scr) (.var hoff) fun hptr =>
                .store (t := i32) (.imm (4294967295 : BitVec 32)) (.var hptr) (
                efL2 (.add i64) (.var hi) (.imm (1 : BitVec 64)) fun hi1 =>
                .jump Jhi.fst (.var hi1, ()))) (
              .jump Js.fst (.var ht_sz, (.var ht_lim, ())))) .nil) fun Jhi =>
            .jump Jhi.fst (.imm (0 : BitVec 64), ())) .nil) fun Jh =>
          efL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun s1 =>
          efL2 (.shl i64) (.var ht_sz) (.var s1) fun sz2 =>
          efCmp64 .ule (.var sz2) (.var ht_max) fun c1 => .jnz (.var c1) (
            efCmp64 .ult (.var ht_sz) (.var tgt) fun c2 => .jnz (.var c2) (
              efL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun s1' =>
              efL2 (.shl i64) (.var ht_sz) (.var s1') fun sz2' =>
              .jump Jd.fst (.var sz2', ())) (
            .jump Jh.fst ())) (.jump Jh.fst ())) .nil) fun Jd =>
        .jump Jd.fst (.imm (64 : BitVec 64), ())) (
      .jump Js.fst (.imm (0 : BitVec 64), (.imm (0 : BitVec 64), ())))) .nil) fun Jm =>
    efL2 (.add i64) (.var h) (.imm (928 : BitVec 64)) fun psc =>
    .load i64 (.var psc) fun scap =>
    efCmp64 .ugt (.var scap) (.var g_cap) fun cgt => .jnz (.var cgt) (
      efL2 (.add i64) (.var h) (.imm (928 : BitVec 64)) fun psc' =>
      .load i64 (.var psc') fun scap' =>
      efL2 (.sub i64) (.var scap') (.var g_cap) fun df =>
      .jump Jm.fst (.var df, ())) (
    .jump Jm.fst (.imm (0 : BitVec 64), ())))) .nil) fun Jl =>
  .jump Jl.fst (.imm (0 : BitVec 64), ())

private theorem ef_init_wp {Γ : Env} {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s1 : FullState} {g_start g_cap nlits : BitVec 64} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hd1 : FullDenseInvW c F0 F_cur s1)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ c.scratch_cap)
    (hnl : nlits.toNat = 2 * s1.core.cur_vars)
    (hseq0 : CongGateSeqOk 64 F_cur s1.core.cur_vars s1.scratch.scratch_buf g_start.toNat 0)
    (hm1 : (FullMem c s1 ⋆ R) m1)
    (hK : ∀ s2 (p_sz : Tup Val [i64, i64]) m2,
      FullDenseInvW c F0 F_cur s2 →
      s2.core.cur_vars = s1.core.cur_vars → s2.core.fuel = s1.core.fuel →
      s2.core.repr = s1.core.repr → s2.core.inconsistent = s1.core.inconsistent →
      s2.core.arena = s1.core.arena → s2.core.arena_len = s1.core.arena_len →
      s2.scratch.red_refs = s1.scratch.red_refs →
      CongClHtInv c s2 g_cap.toNat p_sz.1.toNat →
      (64 ≤ p_sz.1.toNat →
        p_sz.2.1.toNat < p_sz.1.toNat ∧
        p_sz.1.toNat ≤ efHtEmptyCnt s2.scratch.scratch_buf g_cap.toNat p_sz.1.toNat) →
      CongGateSeqOk 64 F_cur s1.core.cur_vars s2.scratch.scratch_buf g_start.toNat 0 →
      (∀ idx < g_start.toNat, s2.scratch.scratch_buf[idx]? = s1.scratch.scratch_buf[idx]?) →
      (FullMem c s2 ⋆ R) m2 → wp Γ Q X (k p_sz) m2) :
    wp Γ Q X (efInitExpr c.hdr g_cap c.pTarjanReach c.pScratchBuf nlits k) m1 := by
  have hmx := c.hmaxv; have hsc := c.hscr; unfold dimacsBound at hmx hsc
  have hcv_le := hd1.1.core_ok.cur_vars_le; have htrl := hd1.1.scratch_ok.tarjan_reach_len
  have hscrl := hd1.1.scratch_ok.scratch_buf_len
  unfold efInitExpr
  dsimp only [efL1, efL2, efCmp64]
  refine wp_loop_inv (ts := [i64])
    (fun (li, ()) ml => li.toNat ≤ 2 * s1.core.cur_vars ∧ ∃ tr' : List (BitVec 32),
      tr'.length = 2 * c.max_vars ∧
      (FullMem c { s1 with scratch := { s1.scratch with tarjan_reach := tr' } } ⋆ R) ml)
    (fun (li, ()) _ => 2 * s1.core.cur_vars - li.toNat)
    (fun Jl hJl => by
      c0_hstraight!; exact hJl (0#64, ()) m1 ⟨Nat.zero_le _, s1.scratch.tarjan_reach, htrl, hm1⟩)
    (fun Jl (li, ()) ml ⟨hli_le, tr', htrl', hml⟩ ihl => ?_)
  dsimp only [Blocks.get, Member.here]; c0_hstraight!; c0_hsplit
  · have hli_lt : li.toNat < 2 * s1.core.cur_vars := by rw [← hnl]; exact hc
    have hli_tr : li.toNat < tr'.length := by omega
    have hli1 : (li + 1#64).toNat = li.toNat + 1 := bv64_add1_lt (by omega)
    clear hc; c0_hstraight!
    exact ihl (li + 1#64, ()) _ (by dsimp only; omega)
      ⟨by omega, tr'.set li.toNat 0#32, by simp [htrl'], by assumption⟩
  · have hli_ge : ¬ li.toNat < 2 * s1.core.cur_vars := by rw [← hnl]; exact hc
    clear hc
    let s_tr : FullState := { s1 with scratch := { s1.scratch with tarjan_reach := tr' } }
    have hd_tr : FullDenseInvW c F0 F_cur s_tr := ef_denseInvW_with_tr hd1 htrl'
    c0_hstraight!
    refine wp_join_group (ts := [i64])
      (fun (ht_max, ()) mm => mm = ml ∧ ht_max.toNat = c.scratch_cap - g_cap.toNat) ?_ ?_
    · rintro _ ⟨ht_max, ⟨⟩⟩ mm ⟨hmm, hmax_eq⟩; rw [hmm]
      c0_hstraight!
      refine wp_join_group (ts := [i64, i64])
        (fun (ht_sz, ht_lim, ()) m2 => ∃ scr' : List (BitVec 32),
          scr'.length = c.scratch_cap ∧
          CongClHtInv c { s_tr with scratch := { s_tr.scratch with scratch_buf := scr' } }
            g_cap.toNat ht_sz.toNat ∧
          (64 ≤ ht_sz.toNat →
            ht_lim.toNat < ht_sz.toNat ∧
            ht_sz.toNat ≤ efHtEmptyCnt scr' g_cap.toNat ht_sz.toNat) ∧
          CongGateSeqOk 64 F_cur s1.core.cur_vars scr' g_start.toNat 0 ∧
          (∀ idx < g_start.toNat, scr'[idx]? = s_tr.scratch.scratch_buf[idx]?) ∧
          (FullMem c { s_tr with scratch := { s_tr.scratch with scratch_buf := scr' } } ⋆ R) m2)
        (fun _ ⟨ht_sz, ht_lim, ⟨⟩⟩ m2 ⟨scr', hscrl', hcl', hlim', hseq', hpref', hm2⟩ => by
          let s2 : FullState := { s_tr with scratch := { s_tr.scratch with scratch_buf := scr' } }
          exact hK s2 (ht_sz, ht_lim, ()) m2 (fullDenseInvW_with_scr hd_tr hscrl')
            rfl rfl rfl rfl rfl rfl rfl hcl' hlim' hseq' hpref' hm2) ?_
      intro Jsz hJsz; c0_hstraight!; c0_hsplit
      · have hm64 : 64 ≤ ht_max.toNat := hc
        clear hc; c0_hstraight!
        refine wp_loop_inv (ts := [i64])
          (fun (ht_sz, ()) md => md = ml ∧ 64 ≤ ht_sz.toNat ∧ ht_sz.toNat ≤ ht_max.toNat ∧
            (∃ p : Nat, 6 ≤ p ∧ ht_sz.toNat = 2 ^ p))
          (fun (ht_sz, ()) _ => ht_max.toNat - ht_sz.toNat)
          (fun Jd hJd => by
            c0_hstraight!; exact hJd (64#64, ()) ml ⟨rfl, by decide, hm64, 6, by decide, rfl⟩)
          (fun Jd (ht_sz, ()) md ⟨hmd, h64, hle, p, hp6, hp_eq⟩ ihd => ?_)
        rw [hmd]; dsimp only [Blocks.get, Member.here]
        refine wp_join_group (ts := []) (fun () mh => ml = mh) (fun _ ⟨⟩ mh hmh => by
          rw [← hmh]; c0_hstraight!
          obtain ⟨hlim_eq, hlim_lt⟩ := ef_ht_lim_lt h64 (by omega)
          refine wp_loop_inv (ts := [i64])
            (fun (hi, ()) mh => hi.toNat ≤ ht_sz.toNat ∧ ∃ scr_h : List (BitVec 32),
              scr_h.length = c.scratch_cap ∧
              (∀ idx < g_start.toNat, scr_h[idx]? = s_tr.scratch.scratch_buf[idx]?) ∧
              (∀ idx < hi.toNat, scr_h[g_cap.toNat + idx]? = some 0xFFFFFFFF#32) ∧
              (FullMem c { s_tr with scratch := { s_tr.scratch with scratch_buf := scr_h } } ⋆ R)
                mh)
            (fun (hi, ()) _ => ht_sz.toNat - hi.toNat)
            (fun Jhi hJhi => by
              c0_hstraight!; exact hJhi (0#64, ()) ml ⟨Nat.zero_le _, s_tr.scratch.scratch_buf,
                hscrl, (fun _ _ => rfl), (fun _ h => absurd h (Nat.not_lt_zero _)), hml⟩)
            (fun Jhi (hi, ()) mh ⟨hhi_le, scr_h, hshl, hpref_h, hfill_h, hmh⟩ ihhi => ?_)
          dsimp only [Blocks.get, Member.here]; c0_hstraight!; c0_hsplit
          · have hhi_lt : hi.toNat < ht_sz.toNat := hc
            have hidx_eq : (g_cap + hi).toNat = g_cap.toNat + hi.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have hidx_arr : (g_cap + hi).toNat < scr_h.length := by omega
            have hhi1 : (hi + 1#64).toNat = hi.toNat + 1 := bv64_add1_lt (by omega)
            clear hc; c0_hstraight!
            refine ihhi (hi + 1#64, ()) _ (by dsimp only; omega)
              ⟨by omega, scr_h.set (g_cap + hi).toNat 0xFFFFFFFF#32, by simp [hshl],
               fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hpref_h idx hidx,
               fun idx hidx => by
                 by_cases hcur : idx = hi.toNat
                 · subst hcur; rw [← hidx_eq, List.getElem?_set_self hidx_arr]
                 · rw [List.getElem?_set_ne (by omega)]; exact hfill_h idx (by omega),
               by assumption⟩
          · have hhi_eq : hi.toNat = ht_sz.toNat := by omega
            have hfill_all : ∀ idx < ht_sz.toNat, scr_h[g_cap.toNat + idx]? = some 0xFFFFFFFF#32 :=
              fun idx hidx => hfill_h idx (hhi_eq ▸ hidx)
            have hcnt_all : efHtEmptyCnt scr_h g_cap.toNat ht_sz.toNat = ht_sz.toNat :=
              ef_ht_empty_init hfill_all
            have hcl_ok : CongClHtInv c
                { s_tr with scratch := { s_tr.scratch with scratch_buf := scr_h } }
                g_cap.toNat ht_sz.toNat := by
              intro _
              refine ⟨by omega, ⟨p, hp6, hp_eq⟩, ⟨0, by omega, hfill_all 0 (by omega)⟩,
                fun idx hidx => by
                  dsimp only; rw [hfill_all idx hidx, Option.getD_some]; exact Or.inl rfl⟩
            have hseq' : CongGateSeqOk 64 F_cur s1.core.cur_vars scr_h g_start.toNat 0 :=
              congGateSeqOk_frame_slice (fun idx _ h => hpref_h idx h) hseq0
            clear hc; c0_hstraight!
            exact hJsz (ht_sz, ((ht_sz * 3#64) >>> 2#64), ()) mh
              ⟨scr_h, hshl, hcl_ok, fun _ => ⟨hlim_lt, by omega⟩, hseq', hpref_h, hmh⟩) ?_
        intro Jh hJh
        c0_hstraight!; c0_hsplit
        · have hsh1 : (ht_sz <<< 1#64).toNat = 2 * ht_sz.toNat := by
            change (ht_sz <<< (1 : Nat)).toNat = _
            rw [bv64_shl1_toNat, Nat.mod_eq_of_lt (by omega)]
          have h2le : 2 * ht_sz.toNat ≤ ht_max.toNat := by
            change (ht_sz <<< (1 : Nat)).toNat ≤ ht_max.toNat at hc
            rw [bv64_shl1_toNat, Nat.mod_eq_of_lt (by omega)] at hc; exact hc
          clear hc; c0_hstraight!; c0_hsplit
          · clear hc; c0_hstraight!
            exact ihd (ht_sz <<< 1#64, ()) ml
              (by dsimp only; rw [hsh1]; omega)
              ⟨rfl, by omega, by omega, p + 1, by omega,
                by rw [hsh1, hp_eq, Nat.pow_succ]; omega⟩
          · clear hc; c0_hstraight!; exact hJh () ml rfl
        · clear hc; c0_hstraight!; exact hJh () ml rfl
      · have _ := hc; clear hc; c0_hstraight!
        exact hJsz (0#64, 0#64, ()) ml ⟨s_tr.scratch.scratch_buf, hscrl,
          fun h => absurd h (by decide), fun h => absurd h (by decide), hseq0,
          (fun _ _ => rfl), hml⟩
    · intro Jm hJm; c0_hstraight!; c0_hsplit
      · clear hc; c0_hstraight!
        have hdf : (BitVec.ofNat 64 c.scratch_cap - g_cap).toNat = c.scratch_cap - g_cap.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [bv64_ofNat_toNat_lt (by omega)]; exact hgcap)), bv64_ofNat_toNat_lt (by omega)]
        exact hJm (_, ()) ml ⟨rfl, hdf⟩
      · have hle : c.scratch_cap ≤ g_cap.toNat := by
          have h1 : ¬ g_cap.toNat < (BitVec.ofNat 64 c.scratch_cap).toNat := hc
          rw [bv64_ofNat_toNat_lt (by omega)] at h1; exact Nat.le_of_not_lt h1
        clear hc; c0_hstraight!; exact hJm (0#64, ()) ml ⟨rfl, by change 0 = _; omega⟩

private abbrev efPass0C5Ok (cv : Nat) (usz : BitVec 32)
    (c0 c1 c2 c3 c4 : BitVec 32) : Prop :=
  usz.toNat ≤ 5 →
  (∀ r < usz.toNat, ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv) ∧
  (usz.toNat ≤ 3 → c3 = 0xFFFFFFFF#32 ∧ c4 = 0xFFFFFFFF#32) ∧
  (usz.toNat ≤ 4 → c4 = 0xFFFFFFFF#32)

private abbrev efPass0C5Step (cv : Nat) (usz lk c0 c1 c2 c3 c4 : BitVec 32)
    (a0 a1 a2 a3 a4 : BitVec 32) : Prop :=
  lk.toNat < 2 * cv ∧ efPass0C5Ok cv usz c0 c1 c2 c3 c4 →
  efPass0C5Ok cv (usz + 1#32) a0 a1 a2 a3 a4

private theorem ef_pass0_c5_step_upd {cv : Nat} {usz lk c0 c1 c2 c3 c4 : BitVec 32}
    (_hu_le : usz.toNat ≤ 1000001) :
    (usz = 0#32 → efPass0C5Step cv usz lk c0 c1 c2 c3 c4 lk c1 c2 c3 c4) ∧
    (usz = 1#32 → efPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 lk c2 c3 c4) ∧
    (usz = 2#32 → efPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 c1 lk c3 c4) ∧
    (usz = 3#32 → efPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 c1 c2 lk c4) ∧
    (usz = 4#32 → efPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 c1 c2 c3 lk) ∧
    (4 < usz.toNat → efPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 c1 c2 c3 c4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨_, hc3, hc4⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 1 := by simpa using hr
      rcases (by omega : r = 0) with rfl; exact hlk,
      fun _ => hc3 (by decide), fun _ => hc4 (by decide)⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨h0, hc3, hc4⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 2 := by simpa using hr
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · exact h0 0 (by decide)
      · exact hlk,
      fun _ => hc3 (by decide), fun _ => hc4 (by decide)⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨h0, hc3, hc4⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 3 := by simpa using hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · exact h0 0 (by decide)
      · exact h0 1 (by decide)
      · exact hlk,
      fun _ => hc3 (by decide), fun _ => hc4 (by decide)⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨h0, _, hc4⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 4 := by simpa using hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · exact h0 0 (by decide)
      · exact h0 1 (by decide)
      · exact h0 2 (by decide)
      · exact hlk,
      fun h => absurd h (by decide), fun _ => hc4 (by decide)⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨h0, _, _⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 5 := by simpa using hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
        rfl | rfl | rfl | rfl | rfl
      · exact h0 0 (by decide)
      · exact h0 1 (by decide)
      · exact h0 2 (by decide)
      · exact h0 3 (by decide)
      · exact hlk,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · intro hgt _ hle; have : (usz + 1#32).toNat = usz.toNat + 1 := by bv_omega
    omega

private abbrev efPass0Inv (c : FullCfg) (_F0 : CNF Nat) (F_cur : List (List Nat))
    (s1 : FullState) (g_start g_cap ht_sz ht_lim : BitVec 64) (R : Mem 64 → Prop)
    (ht_cnt p0 : BitVec 64) (mp : Mem 64) : Prop :=
  p0.toNat ≤ s1.core.arena_len ∧
  (p0.toNat = s1.core.arena_len ∨ p0.toNat ∈ fullArenaClauseRefsCore s1.core) ∧
  ∃ scr0 tr0 : List (BitVec 32),
    scr0.length = c.scratch_cap ∧ tr0.length = 2 * c.max_vars ∧
    (∀ idx < g_start.toNat, scr0[idx]? = s1.scratch.scratch_buf[idx]?) ∧
    let s0 : FullState := { s1 with scratch := { s1.scratch with
      tarjan_reach := tr0, scratch_buf := scr0 } }
    CongClHtInv c s0 g_cap.toNat ht_sz.toNat ∧
    (64 ≤ ht_sz.toNat → ht_cnt.toNat ≤ ht_lim.toNat ∧
      ht_sz.toNat ≤ ht_cnt.toNat + efHtEmptyCnt scr0 g_cap.toNat ht_sz.toNat) ∧
    CongGateSeqOk 64 F_cur s1.core.cur_vars scr0 g_start.toNat 0 ∧
    (FullMem c s0 ⋆ R) mp

private def efPass0HtExpr {V : Ty → Type} {L : List Ty → Type}
    (ht_off ht_sz p slot0 ht_cnt scr : V i64) (J : L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun (slot, ()) =>
    efL2 (.add i64) (.var ht_off) (.var slot) fun v1 =>
    efLd32Idx scr v1 fun ld =>
    efCmp32 .ne (.var ld) (.imm (4294967295 : BitVec 32)) fun v4 =>
    .jnz (.var v4) (
      efL2 (.add i64) (.var slot) (.imm (1 : BitVec 64)) fun v5 =>
      efL2 (.sub i64) (.var ht_sz) (.imm (1 : BitVec 64)) fun v6 =>
      efL2 (.and i64) (.var v5) (.var v6) fun v7 =>
      .jump Js.fst (.var v7, ())) (
      efL2 (.add i64) (.var ht_off) (.var slot) fun w1 =>
      efL2 (.mul i64) (.var w1) (.imm (4 : BitVec 64)) fun w2 =>
      efL2 (.add i64) (.var scr) (.var w2) fun w3 =>
      efL1 (.trunc 64 32) (.var p) fun p32 =>
      .store (t := i32) (.var p32) (.var w3) (
      efL2 (.add i64) (.var ht_cnt) (.imm (1 : BitVec 64)) fun hc1 =>
      .jump J (.var hc1, ())))) .nil) fun (Js, ()) => .jump Js (.var slot0, ())

private theorem ef_pass0_ht_wp {Γ : Env} {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sp0 : FullState} {g_start g_cap ht_sz p ht_cnt ht_lim slot0 : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost} {J : Cont [i64]}
    (hdp0 : FullDenseInvW c F0 F_cur sp0)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ c.scratch_cap)
    (h64 : 64 ≤ ht_sz.toNat) (hcnt_lim : ht_cnt.toNat < ht_lim.toNat)
    (hlim_sz : ht_lim.toNat < ht_sz.toNat) (hslot0 : slot0.toNat < ht_sz.toNat)
    (hp_ref : p.toNat ∈ fullArenaClauseRefs sp0)
    (hht : CongClHtInv c sp0 g_cap.toNat ht_sz.toNat)
    (hemp : ht_sz.toNat ≤
      ht_cnt.toNat + efHtEmptyCnt sp0.scratch.scratch_buf g_cap.toNat ht_sz.toNat)
    (hmp : (FullMem c sp0 ⋆ R) mp)
    (hJ : ∀ scr' m',
      scr'.length = c.scratch_cap →
      (∀ idx < g_start.toNat, scr'[idx]? = sp0.scratch.scratch_buf[idx]?) →
      CongClHtInv c { sp0 with scratch := { sp0.scratch with scratch_buf := scr' } }
        g_cap.toNat ht_sz.toNat →
      ht_sz.toNat ≤ (ht_cnt + 1#64).toNat + efHtEmptyCnt scr' g_cap.toNat ht_sz.toNat →
      (FullMem c { sp0 with scratch := { sp0.scratch with scratch_buf := scr' } } ⋆ R) m' →
      J (ht_cnt + 1#64, ()) m') :
    wp Γ Q X (efPass0HtExpr g_cap ht_sz p slot0 ht_cnt c.pScratchBuf J) mp := by
  have hsc := c.hscr; unfold dimacsBound at hsc
  have hscrl := hdp0.1.scratch_ok.scratch_buf_len
  obtain ⟨hbd, ⟨p_ht, hp6, hp_eq⟩, ⟨e, he_lt, he_empty⟩, hrefs⟩ := hht h64
  have hcnt1 : (ht_cnt + 1#64).toNat = ht_cnt.toNat + 1 := bv64_add1_lt (by omega)
  have hp_tr : (p.setWidth 32).toNat = p.toNat := by
    have hac := c.harena; unfold dimacsBound at hac
    have hare := hdp0.1.core_ok.arena_len_le
    have hwf := (hdp0.2.1.arena.refs_wf p.toNat hp_ref).1
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  unfold efPass0HtExpr; dsimp only [efL1, efL2, efCmp32, efLd32Idx]
  refine wp_loop_inv (ts := [i64])
    (fun (slot, ()) ms => ms = mp ∧ slot.toNat < ht_sz.toNat)
    (fun (slot, ()) _ => (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat)
    (fun Js hJs => by c0_hstraight!; exact hJs (slot0, ()) mp ⟨rfl, hslot0⟩)
    (fun Js (slot, ()) ms ⟨hms, hsl_lt⟩ ihs => ?_)
  subst ms; dsimp only [Blocks.get, Member.here]
  have hidx_eq : (g_cap + slot).toNat = g_cap.toNat + slot.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hidx_arr : (g_cap + slot).toNat < sp0.scratch.scratch_buf.length := by omega
  c0_hstraight!; c0_hsplit
  · have hne_e : slot.toNat ≠ e := fun heq => by
      have hget := he_empty
      rw [← heq, ← hidx_eq, List.getElem?_eq_getElem hidx_arr] at hget
      exact hc (Option.some.inj hget)
    obtain ⟨hst_lt, hst_dec⟩ :=
      ef_ht_probe_step_ok hp6 hp_eq (by omega) he_lt hsl_lt hne_e
    clear hc; c0_hstraight!; exact ihs _ mp hst_dec ⟨rfl, hst_lt⟩
  · clear hc; c0_hstraight!
    let scr' := sp0.scratch.scratch_buf.set (g_cap + slot).toNat (p.setWidth 32)
    have hscrl' : scr'.length = c.scratch_cap := by simp [scr', hscrl]
    have hpref' : ∀ idx < g_start.toNat, scr'[idx]? = sp0.scratch.scratch_buf[idx]? :=
      fun idx hidx => List.getElem?_set_ne (by omega)
    have hemp' : ht_sz.toNat ≤
        (ht_cnt + 1#64).toNat + efHtEmptyCnt scr' g_cap.toNat ht_sz.toNat := by
      have hs := ef_ht_empty_set (scr := sp0.scratch.scratch_buf) (ht_off := g_cap.toNat)
        (v := p.setWidth 32) hsl_lt
      rw [← hidx_eq] at hs; change _ ≤ efHtEmptyCnt scr' g_cap.toNat ht_sz.toNat + 1 at hs; omega
    have hpos' : 0 < efHtEmptyCnt scr' g_cap.toNat ht_sz.toNat := by omega
    have hht' : CongClHtInv c { sp0 with scratch := { sp0.scratch with scratch_buf := scr' } }
        g_cap.toNat ht_sz.toNat := by
      intro _
      refine ⟨hbd, ⟨p_ht, hp6, hp_eq⟩, ef_ht_empty_pos hpos', fun idx hidx => ?_⟩
      dsimp only [scr']; rw [hidx_eq]
      by_cases hi : idx = slot.toNat
      · subst hi; rw [List.getElem?_set_self (by omega), Option.getD_some, hp_tr]
        exact Or.inr hp_ref
      · rw [List.getElem?_set_ne (by omega)]; exact hrefs idx hidx
    exact hJ scr' _ hscrl' hpref' hht' hemp' (by assumption)

private def efPass2Expr {V : Ty → Type} {L : List Ty → Type}
    (h g_cap tick_lim ar nbc base rr vals cv g_len1 ticks1 wn : V i64) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun J2 => .cons (fun (gl2, (tk2, (wi, ()))) =>
    efCmp64 .ult (.var wi) (.var wn) fun cw => .jnz (.var cw) (
      efL2 (.add i64) (.var gl2) (.imm (4 : BitVec 64)) fun g4 =>
      efCmp64 .ule (.var g4) (.var g_cap) fun cg => .jnz (.var cg) (
        efCmp64 .ult (.var tk2) (.var tick_lim) fun ct => .jnz (.var ct) (
          efLd32Idx rr wi fun wp32 =>
          efL1 (.zext 32 64) (.var wp32) fun wp =>
          efLd32Idx ar wp fun hdr =>
          efL2 (.add i64) (.var wp) (.imm (2 : BitVec 64)) fun wp2 =>
          efLd32Idx ar wp2 fun sz =>
          efL2 (.add i64) (.var tk2) (.imm (1 : BitVec 64)) fun tk1 =>
          .group (sig := [[i64, i64]]) (fun _Jw2 => .cons (fun (gl', (tk', ())) =>
            efL2 (.add i64) (.var wi) (.imm (1 : BitVec 64)) fun wi1 =>
            .jump J2.fst (.var gl', (.var tk', (.var wi1, ())))) .nil) fun Jw2 =>
          efL2 (.or i32) (.imm (524288 : BitVec 32)) (.imm (4194304 : BitVec 32)) fun hm =>
          efL2 (.and i32) (.var hdr) (.var hm) fun hmv =>
          efCmp32 .eq (.var hmv) (.imm (0 : BitVec 32)) fun ch => .jnz (.var ch) (
            efCmp32 .uge (.var sz) (.imm (66 : BitVec 32)) fun cs => .jnz (.var cs) (
              .group (sig := [[i32, i32, i32, .bool, i32]])
                (fun _B3 => .cons (fun (usz, (mx, (mn, (sat, (_k, ()))))) =>
                .group (sig := [[i64, i64]]) (fun _Jm => .cons (fun (gl', (tk', ())) =>
                  .jump Jw2.fst (.var gl', (.var tk', ()))) .nil) fun Jm =>
                .jnz (.var sat) (.jump Jm.fst (.var gl2, (.var tk1, ()))) (
                  efCmp32 .uge (.var usz) (.imm (66 : BitVec 32)) fun u66 => .jnz (.var u66) (
                  efCmp32 .ule (.var usz) (.imm (1000001 : BitVec 32)) fun umx => .jnz (.var umx) (
                  efL1 (.zext 32 64) (.var usz) fun u64 =>
                  efCmp64 .ule (.var u64) (.var cv) fun ucv => .jnz (.var ucv) (
                    efL2 (.sub i32) (.var usz) (.imm (1 : BitVec 32)) fun arity =>
                    .group (sig := [[i64, i64]]) (fun _Jn => .cons (fun (gl', (tk', ())) =>
                      .jump Jm.fst (.var gl', (.var tk', ()))) .nil) fun Jn =>
                    efCmp32 .ugt (.var mn) (.imm (0 : BitVec 32)) fun cmn => .jnz (.var cmn) (
                      efCmp32 .uge (.var mx) (.var arity) fun cmx => .jnz (.var cmx) (
                        efL2 (.add i64) (.var h) (.imm (1144 : BitVec 64)) fun prs =>
                        .store (t := i64) (.var tk1) (.var prs) (
                        .call
                          "kissat_congruence_extract_and_clause" (as := [i64, i32, i64, i64, i64])
                          (bs := [i64]) (.var h, (.var usz, (.var gl2, (.var g_cap,
                            (.var tick_lim, ()))))) fun (ret, ()) =>
                        efL2 (.add i64) (.var h) (.imm (1144 : BitVec 64)) fun prs' =>
                        .load i64 (.var prs') fun rsz' =>
                        .jump Jn.fst (.var ret, (.var rsz', ()))))
                      (.jump Jn.fst (.var gl2, (.var tk1, ()))))
                    (.jump Jn.fst (.var gl2, (.var tk1, ()))))
                  (.jump Jm.fst (.var gl2, (.var tk1, ()))))
                  (.jump Jm.fst (.var gl2, (.var tk1, ()))))
                  (.jump Jm.fst (.var gl2, (.var tk1, ()))))) .nil) fun B3 =>
              .group (sig := [[i32, i32, i32, i32]])
                (fun L3 => .cons (fun (usz, (mx, (mn, (k, ())))) =>
                efCmp32 .ult (.var k) (.var sz) fun ck => .jnz (.var ck) (
                  efL2 (.add i64) (.var wp) (.imm (3 : BitVec 64)) fun w3 =>
                  efL1 (.zext 32 64) (.var k) fun k64 =>
                  efL2 (.add i64) (.var w3) (.var k64) fun w3k =>
                  efLd32Idx ar w3k fun l => efLd8 vals l fun lv =>
                  efSgn0 .sgt lv fun hp => .jnz (.var hp) (
                    .jump B3.fst (.var usz, (.var mx, (.var mn,
                      (.imm (true : Bool), (.var k, ())))))) (
                  .group (sig := [[i32, i32, i32, .bool]])
                    (fun _Jl => .cons (fun (u', (mx', (mn', (_sat', ())))) =>
                    efL2 (.add i32) (.var k) (.imm (1 : BitVec 32)) fun k1 =>
                    .jump L3.fst (.var u', (.var mx', (.var mn', (.var k1, ()))))) .nil) fun Jl =>
                  efSgn0 .eq lv fun hz => .jnz (.var hz) (
                    efCmp32 .uge (.var usz) (.imm (1000001 : BitVec 32)) fun u1m =>
                    .jnz (.var u1m) (.jump B3.fst (.var usz, (.var mx, (.var mn,
                      (.imm (true : Bool), (.var k, ())))))) (
                    efL1 (.zext 32 64) (.var usz) fun u64 =>
                    efCmp64 .uge (.var u64) (.var cv) fun ucv =>
                    .jnz (.var ucv) (.jump B3.fst (.var usz, (.var mx, (.var mn,
                      (.imm (true : Bool), (.var k, ())))))) (
                    efL1 (.zext 32 64) (.var usz) fun u64' =>
                    efL2 (.mul i64) (.var u64') (.imm (4 : BitVec 64)) fun uoff =>
                    efL2 (.add i64) (.var base) (.var uoff) fun bptr =>
                    .store (t := i32) (.var l) (.var bptr) (
                    efL2 (.add i32) (.var usz) (.imm (1 : BitVec 32)) fun u1 =>
                    efL1 (.zext 32 64) (.var l) fun l64 =>
                    efLd32Idx nbc l64 fun cn =>
                    .group (sig := [[i32]]) (fun _Jmx => .cons (fun (mx', ()) =>
                      .group (sig := [[i32]]) (fun _Jmn => .cons (fun (mn', ()) =>
                        .jump Jl.fst (.var u1, (.var mx', (.var mn',
                          (.imm (false : Bool), ()))))) .nil) fun Jmn =>
                      efCmp32 .ult (.var cn) (.var mn) fun clt => .jnz (.var clt)
                        (.jump Jmn.fst (.var cn, ())) (.jump Jmn.fst (.var mn, ())))
                      .nil) fun Jmx =>
                    efCmp32 .ugt (.var cn) (.var mx) fun cgt => .jnz (.var cgt)
                      (.jump Jmx.fst (.var cn, ())) (.jump Jmx.fst (.var mx, ()))))))
                  (.jump Jl.fst (.var usz, (.var mx, (.var mn, (.imm (false : Bool), ())))))))
                (.jump B3.fst
                  (.var usz, (.var mx, (.var mn, (.imm (false : Bool), (.var k, ())))))))
                .nil) fun L3 =>
              .jump L3.fst (.imm (0 : BitVec 32), (.imm (0 : BitVec 32),
                (.imm (4294967295 : BitVec 32), (.imm (0 : BitVec 32), ())))))
            (.jump Jw2.fst (.var gl2, (.var tk1, ()))))
          (.jump Jw2.fst (.var gl2, (.var tk1, ()))))
        (.ret (.var gl2, ()))) (.ret (.var gl2, ()))) (.ret (.var gl2, ()))) .nil) fun J2 =>
  .jump J2.fst (.var g_len1, (.var ticks1, (.imm (0 : BitVec 64), ())))

private theorem ef_pass2_wp {Γ : Env}
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" Spec.fullCongExtractAndClauseFidSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s s1 sp1 : FullState} {g_start g_cap tick_lim wn g_len1 ticks1 : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    (hdp : FullDenseInvW c F0 F_cur sp1)
    (hcv_p : sp1.core.cur_vars = s.core.cur_vars) (hfl_p : sp1.core.fuel = s.core.fuel)
    (hrep_p : sp1.core.repr = s.core.repr) (hinc_p : sp1.core.inconsistent = s.core.inconsistent)
    (har_p : sp1.core.arena = s1.core.arena) (hal_p : sp1.core.arena_len = s1.core.arena_len)
    (hwn_le : wn.toNat ≤ c.red_cap) (hgl_lo : g_start.toNat ≤ g_len1.toNat)
    (hgl_hi : g_len1.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ c.scratch_cap)
    (hrr_p : ∀ idx < wn.toNat,
      (sp1.scratch.red_refs[idx]?.getD 0#32).toNat ∈ fullArenaClauseRefsCore s1.core)
    (hseq_p : CongGateSeqOk 64 F_cur s.core.cur_vars sp1.scratch.scratch_buf g_len1.toNat 0)
    (hmp : (FullMem c sp1 ⋆ R) mp)
    (hQ : ∀ (ret : BitVec 64) (s' : FullState) (m' : Mem 64),
      FullDenseInvW c F0 F_cur s' →
      s'.core.cur_vars = s.core.cur_vars → s'.core.fuel = s.core.fuel →
      s'.core.repr = s.core.repr → s'.core.inconsistent = s.core.inconsistent →
      g_start.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      CongGateSeqOk congAndArityMax F_cur s.core.cur_vars
        s'.scratch.scratch_buf ret.toNat 0 →
      (FullMem c s' ⋆ R) m' → Q (ret, ()) m') :
    wp Γ Q X (efPass2Expr c.hdr g_cap tick_lim c.pArena c.pWorkStk1 c.pWorkStk2
      c.pRedRefs c.pVals (BitVec.ofNat 64 s.core.cur_vars) g_len1 ticks1 wn) mp := by
  have hmx := c.hmaxv; have hac := c.harena; have hsc := c.hscr; have hrc := c.hred
  unfold dimacsBound at hmx hac hsc hrc
  have hseq1_w : CongGateSeqOk congAndArityMax F_cur s.core.cur_vars
      sp1.scratch.scratch_buf g_len1.toNat 0 :=
    congGateSeqOk_mono (by unfold congAndArityMax; decide) hseq_p
  unfold efPass2Expr; dsimp only [efL1, efL2, efCmp32, efCmp64, efLd32Idx, efLd8, efSgn0]
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (gl, _, wi, ()) m2 => efPass2Inv c F0 F_cur s s1 sp1 g_start g_cap wn R gl wi m2)
    (fun (_, _, wi, ()) _ => wn.toNat - wi.toNat)
    (fun J2 hJ2 => by
      c0_hstraight!; exact hJ2 (g_len1, ticks1, 0#64, ()) mp
        ⟨sp1, hdp, hcv_p, hfl_p, hrep_p, hinc_p, har_p, hal_p, rfl, Nat.zero_le _, hgl_lo,
         hgl_hi, hseq1_w, hmp⟩)
    (fun J2 (gl2, tk2, wi, ()) m2
      ⟨sp2, hdp2, hcv2, hfl2, hrep2, hinc2, har2, hal2, hrr2, hwi_le, hgl2_lo, hgl2_hi,
       hseq2, hm2⟩ ih2 => ?_)
  dsimp only [Blocks.get, Member.here]
  have hq_done : Q (gl2, ()) m2 :=
    hQ gl2 sp2 m2 hdp2 hcv2 hfl2 hrep2 hinc2 hgl2_lo hgl2_hi hseq2 hm2
  have hlen2 := hdp2.1; have harl2 := hlen2.core_ok.arena_len_arr
  have hale2 := hlen2.core_ok.arena_len_le; have hcv2_le := hlen2.core_ok.cur_vars_le
  have hws1_2 := hlen2.scratch_ok.work_stk1_len; have hws2_2 := hlen2.scratch_ok.work_stk2_len
  have hrrl2 := hlen2.scratch_ok.red_refs_len
  ef_if hq_done; have hwi_lt : wi.toNat < wn.toNat := (by bv_omega); clear hc
  ef_if hq_done; clear hc; ef_if hq_done; clear hc
  have hwi_rr : wi.toNat < sp2.scratch.red_refs.length := by omega
  let wpv := (sp2.scratch.red_refs[wi.toNat]'hwi_rr).setWidth 64
  have hwp_ref : wpv.toNat ∈ fullArenaClauseRefsCore sp2.core := by
    have h1 := hrr_p wi.toNat hwi_lt
    rw [← hrr2, List.getElem?_eq_getElem hwi_rr, Option.getD_some] at h1
    unfold fullArenaClauseRefsCore; rw [har2, hal2, bv_zext32_toNat]; exact h1
  have hwp_wf := hdp2.2.1.arena.refs_wf wpv.toNat hwp_ref
  have hwp_arr : wpv.toNat < sp2.core.arena.length := by omega
  have hwp2_n : (wpv + 2#64).toNat = wpv.toNat + 2 := by bv_omega
  have hwp2_arr : (wpv + 2#64).toNat < sp2.core.arena.length := by omega
  have hwi1_n : (wi + 1#64).toNat = wi.toNat + 1 := bv64_add1_lt (by omega)
  c0_hstraight!
  refine wp_join_group (ts := [i64, i64])
    (fun (gl', _, ()) mj => efPass2StepPost c F0 F_cur s s1 sp1 g_start g_cap R gl' mj)
    (fun _ ⟨gl', tk', ⟨⟩⟩ mj ⟨sj, hdj, hcvj, hflj, hrepj, hincj, harj, halj, hrrj,
      hlo', hhi', hseqj, hmj⟩ => by
      dsimp only [Blocks.get, Member.here]; c0_hstraight!
      exact ih2 (gl', tk', wi + 1#64, ()) mj (by dsimp only; omega)
        ⟨sj, hdj, hcvj, hflj, hrepj, hincj, harj, halj, hrrj, by omega, hlo', hhi',
         hseqj, hmj⟩) ?_
  intro Jw2 hJw2
  have hjw2_same : Jw2 (gl2, tk2 + 1#64, ()) m2 :=
    hJw2 (gl2, tk2 + 1#64, ()) m2
      ⟨sp2, hdp2, hcv2, hfl2, hrep2, hinc2, har2, hal2, hrr2, hgl2_lo, hgl2_hi, hseq2, hm2⟩
  ef_if hjw2_same
  obtain ⟨hng, hsz_eq, hbd_sz⟩ := ef_clause_hdr_ok hdp2 hwp_ref hwp_arr hwp2_n hwp2_arr hc
  clear hc; ef_if hjw2_same; clear hc
  let sz_bv := sp2.core.arena[(wpv + 2#64).toNat]'hwp2_arr
  have hbd_sz : wpv.toNat + 3 + sz_bv.toNat ≤ sp2.core.arena.length := hbd_sz
  c0_hstraight!
  refine wp_loop_break_group (brkTs := [i32, i32, i32, .bool, i32])
    (lpTs := [i32, i32, i32, i32])
    (fun (usz, _, _, sat, _, ()) mb => ∃ ws2 : List (BitVec 32),
      ws2.length = 2 * c.max_vars ∧
      (sat = false → efCollectDone F_cur sp2.core.cur_vars usz ws2) ∧
      (FullMem c { sp2 with scratch := { sp2.scratch with work_stk2 := ws2 } } ⋆ R) mb)
    (fun rem (usz, _, _, k, ()) mk => ∃ ws2 : List (BitVec 32),
      rem = sz_bv.toNat - k.toNat ∧ efCollectBase c sp2 wpv.toNat sz_bv.toNat usz k ws2 ∧
      (FullMem c { sp2 with scratch := { sp2.scratch with work_stk2 := ws2 } } ⋆ R) mk)
    ?_ ?_ ?_
  · rintro _ ⟨usz, _, _, sat, _, ⟨⟩⟩ mb ⟨ws2, hws2_l, hnsat, hmb⟩
    dsimp only [Blocks.get, Member.here]
    let sb : FullState := { sp2 with scratch := { sp2.scratch with work_stk2 := ws2 } }
    have hdb : FullDenseInvW c F0 F_cur sb := fullDenseInvW_with_ws2 hdp2 hws2_l
    have hjb_same : Jw2 (gl2, tk2 + 1#64, ()) mb :=
      hJw2 (gl2, tk2 + 1#64, ()) mb
        ⟨sb, hdb, hcv2, hfl2, hrep2, hinc2, har2, hal2, hrr2, hgl2_lo, hgl2_hi, hseq2, hmb⟩
    refine ef_join_inline fun _ _ => ?_
    ef_unless hjb_same; have hsat_f : sat = false := hc; clear hc
    ef_if hjb_same; have hu66 : 66 ≤ usz.toNat := (by bv_omega); clear hc
    ef_if hjb_same; have hu_max : usz.toNat ≤ 1000001 := (by bv_omega); clear hc
    ef_if hjb_same; clear hc; obtain ⟨_, hu_cv, hlt_u, hdiff_u, hent_u⟩ := hnsat hsat_f
    c0_hstraight!; refine ef_join_inline fun _ _ => ?_
    ef_if hjb_same; clear hc; ef_if hjb_same; clear hc; c0_hstraight!
    refine wp_call_of_spec _ _ (hExtAnd _ _ _ _ ?_)
    change Spec.fullCongExtractAndClauseFidSpec (c.hdr, usz, gl2, g_cap, tick_lim, ()) _ _ _
    refine ef_extAnd_spec (Nat.le_refl _) hdb (by omega) (by unfold congAndArityMax; omega)
      hu_cv hgl2_hi hg_cap (by rw [hcv2]; exact hseq2) hlt_u hdiff_u hent_u (by assumption)
      fun ret tmp' lm' mclr' wsort' scr' rsz' m' hdw' hlo' hhi' _ _ hseq' hm' => ?_
    c0_hstraight!
    exact hJw2 (ret, rsz', ()) m' ⟨_, hdw', hcv2, hfl2, hrep2, hinc2, har2, hal2, hrr2,
      by omega, hhi', by rw [← hcv2]; exact hseq', hm'⟩
  · rintro B3 L3 rem3 ⟨usz, max_nbc, min_nbc, k, ⟨⟩⟩ mk hB3 hL3
      ⟨ws2, rfl, ⟨hws2_l, hk_le, hu_max, hu_k, hu_cv, hlt_u,
       ⟨idxs, hid_len, hid_nd, hid_lt, hws2_map, hcov_k⟩⟩, hmk⟩
    dsimp only [Blocks.get, Member.here]; c0_hstraight!; c0_hsplit
    · have hk_lt : k.toNat < sz_bv.toNat := ef_ult_eq hwp2_arr (by dsimp only [wpv]; bv_omega) hc
      have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
      have hp3k_n : (wpv + 3#64 + k.setWidth 64).toNat = wpv.toNat + 3 + k.toNat :=
        bv64_add_zext32 (k := 3) (by omega)
      have hp3k_arr : (wpv + 3#64 + k.setWidth 64).toNat < sp2.core.arena.length := by omega
      obtain ⟨hlk_eq, hlk_lt, hlk_v, hdom_lk⟩ :=
        ef_arena_lit_ok hdp2 hwp_ref hng hsz_eq hbd_sz hk_lt hp3k_n hp3k_arr
      let lk := sp2.core.arena[(wpv + 3#64 + k.setWidth 64).toNat]'hp3k_arr
      have hbrk_t : B3 (usz, max_nbc, min_nbc, true, k, ()) mk :=
        hB3 (usz, max_nbc, min_nbc, true, k, ()) mk ⟨ws2, hws2_l, (fun hf => by cases hf), hmk⟩
      clear hc; ef_unless hbrk_t
      have hnsgt := ef_vals_nsgt hlk_v (ef_arena_val_idx hp3k_arr (by dsimp only [wpv]; bv_omega))
        hc
      clear hc; c0_hstraight!; refine ef_join_inline fun _ _ => ?_
      c0_hstraight!; c0_hsplit
      · clear hc; ef_unless hbrk_t; have hu_ltm : usz.toNat < 1000001 := (by bv_omega); clear hc
        ef_unless hbrk_t
        have hu_lt_cv : usz.toNat < sp2.core.cur_vars := by rw [hcv2]; bv_omega
        have hu1_n : (usz + 1#32).toNat = usz.toNat + 1 := by bv_omega
        have hu_ws2 : usz.toNat < ws2.length := by omega
        have hu_ws2_64 : (usz.setWidth 64).toNat < ws2.length := by
          rw [bv_zext32_toNat]; exact hu_ws2
        have hlk_ws1 : (lk.setWidth 64).toNat < sp2.scratch.work_stk1.length := by
          rw [bv_zext32_toNat, hws1_2]; dsimp only [lk]; omega
        clear hc; c0_hstraight!
        let ws2' := ws2.set usz.toNat lk
        refine ef_capture_ws2 (ws2' := ws2') (by assumption)
          (ef_ws2_set_congr hp3k_arr (by bv_omega) (by dsimp only [wpv]; bv_omega))
          fun m_st hm2' => ?_
        have hstep := ef_collect_append_ok hu_ws2 (by omega) hlk_eq hlk_lt hlt_u
          hid_len hid_nd hid_lt hws2_map hcov_k
        refine wp_join_group (ts := [i32]) (fun (_, ()) mmx => mmx = m_st) ?_ ?_
        · rintro _ ⟨mx', ⟨⟩⟩ mmx hmmx; rw [hmmx]
          dsimp only [Blocks.get, Member.here]; c0_hstraight!
          refine wp_join_group (ts := [i32]) (fun (_, ()) mmn => mmn = m_st) ?_ ?_
          · rintro _ ⟨mn', ⟨⟩⟩ mmn hmmn; rw [hmmn]
            dsimp only [Blocks.get, Member.here]; c0_hstraight!
            exact hL3 (sz_bv.toNat - (k + 1#32).toNat)
              (usz + 1#32, mx', mn', k + 1#32, ()) m_st (by omega)
              ⟨ws2', rfl, ⟨by simp [ws2', hws2_l], by omega, by omega, by omega, by omega,
                by rw [hu1_n]; exact hstep.1, by rw [hu1_n, hk1_n]; exact hstep.2⟩, hm2'⟩
          · intro Jmn hJmn; c0_hstraight!; c0_hsplit <;>
              (clear hc; c0_hstraight!; exact hJmn (_, ()) m_st rfl)
        · intro Jmx hJmx; c0_hstraight!; c0_hsplit <;>
            (clear hc; c0_hstraight!; exact hJmx (_, ()) m_st rfl)
      · have hne0 := ef_vals_ne0 hlk_v (ef_arena_val_idx hp3k_arr (by dsimp only [wpv]; bv_omega))
          hc
        clear hc; c0_hstraight!
        have hcov_nx := ef_collect_false_ok (by omega) hlk_eq hdom_lk hnsgt hne0 hcov_k
        exact hL3 (sz_bv.toNat - (k + 1#32).toNat)
          (usz, max_nbc, min_nbc, k + 1#32, ()) mk (by omega)
          ⟨ws2, rfl, ⟨hws2_l, by omega, hu_max, by omega, hu_cv, hlt_u,
            ⟨idxs, hid_len, hid_nd, fun q hq => by have := hid_lt q hq; omega, hws2_map,
             by rw [hk1_n]; exact hcov_nx⟩⟩, hmk⟩
    · have hk_e : k.toNat = sz_bv.toNat :=
        ef_nult_eq hwp2_arr (by dsimp only [wpv]; bv_omega) hk_le hc
      obtain ⟨hdiff_u, hent_u⟩ := ef_clause_collect_done hdp2 hwp_ref hng hsz_eq
        hbd_sz (by omega) hid_len hid_nd (hk_e ▸ hid_lt) hws2_map (hk_e ▸ hcov_k)
      clear hc; c0_hstraight!
      exact hB3 (usz, max_nbc, min_nbc, false, k, ()) mk
        ⟨ws2, hws2_l, fun _ => ⟨hu_max, hu_cv, hlt_u, hdiff_u, hent_u⟩, hmk⟩
  · intro _ L3 _ hL3; c0_hstraight!
    exact hL3 sz_bv.toNat (0#32, 0#32, 0xFFFFFFFF#32, 0#32, ()) m2
      ⟨sp2.scratch.work_stk2, rfl, ef_collect_init hws2_2, hm2⟩

private abbrev efRrPushPost (c : FullCfg) (s1 sb : FullState) (wn : BitVec 64)
    (R : Mem 64 → Prop) (wn' : BitVec 64) (mw : Mem 64) : Prop :=
  (wn'.toNat ≤ c.red_cap ∧
    (∀ idx < wn'.toNat, (sb.scratch.red_refs[idx]?.getD 0#32).toNat ∈
      fullArenaClauseRefsCore s1.core) ∧
    (FullMem c sb ⋆ R) mw) ∨
  (∃ rr' : List (BitVec 32), rr'.length = c.red_cap ∧ wn' = wn + 1#64 ∧
    wn'.toNat ≤ c.red_cap ∧
    (∀ idx < wn'.toNat, (rr'[idx]?.getD 0#32).toNat ∈ fullArenaClauseRefsCore s1.core) ∧
    (FullMem c { sb with scratch := { sb.scratch with red_refs := rr' } } ⋆ R) mw)

private abbrev efPass0HtPost (c : FullCfg) (F_cur : List (List Nat)) (s2 s1 : FullState)
    (g_start g_cap ht_sz ht_lim : BitVec 64) (R : Mem 64 → Prop)
    (ht_cnt' : BitVec 64) (mj : Mem 64) : Prop :=
  ∃ scr1 tr1 : List (BitVec 32),
    scr1.length = c.scratch_cap ∧ tr1.length = 2 * c.max_vars ∧
    (∀ idx < g_start.toNat, scr1[idx]? = s1.scratch.scratch_buf[idx]?) ∧
    let sj : FullState := { s2 with scratch := { s2.scratch with
      tarjan_reach := tr1, scratch_buf := scr1 } }
    CongClHtInv c sj g_cap.toNat ht_sz.toNat ∧
    (64 ≤ ht_sz.toNat → ht_cnt'.toNat ≤ ht_lim.toNat ∧
      ht_sz.toNat ≤ ht_cnt'.toNat + efHtEmptyCnt scr1 g_cap.toNat ht_sz.toNat) ∧
    CongGateSeqOk 64 F_cur s2.core.cur_vars scr1 g_start.toNat 0 ∧
    (FullMem c sj ⋆ R) mj

private abbrev efSpWs2 (sp : FullState) (ws2 : List (BitVec 32)) : FullState :=
  { sp with scratch := { sp.scratch with work_stk2 := ws2 } }

private abbrev efPass0TrState (s2 : FullState) (tr scr : List (BitVec 32)) : FullState :=
  { s2 with scratch := { s2.scratch with tarjan_reach := tr, scratch_buf := scr } }

private abbrev efNegPBit (ws2 : List (BitVec 32)) (u np : BitVec 32) : Prop :=
  (np &&& 1#32).toNat = (List.range u.toNat).foldl
    (fun acc i => acc ^^^ ((ws2[i]?.getD 0#32).toNat % 2)) 0

private theorem ef_rr_push_step_fid {c : FullCfg} {s1 sb : FullState} {wn p1 : BitVec 64}
    {R : Mem 64 → Prop} {mw : Mem 64} (hwn_lt : wn.toNat < c.red_cap)
    (hrr_l : sb.scratch.red_refs.length = c.red_cap)
    (hp1_tr : (p1.setWidth 32).toNat = p1.toNat)
    (hp1_ref : p1.toNat ∈ fullArenaClauseRefsCore s1.core)
    (hrr_p : ∀ idx < wn.toNat,
      (sb.scratch.red_refs[idx]?.getD 0#32).toNat ∈ fullArenaClauseRefsCore s1.core)
    (hmw : (FullMem c { sb with scratch := { sb.scratch with
      red_refs := sb.scratch.red_refs.set wn.toNat (p1.setWidth 32) } } ⋆ R) mw) :
    efRrPushPost c s1 sb wn R (wn + 1#64) mw := by
  have hrc := c.hred; unfold dimacsBound at hrc
  have hwn1 : (wn + 1#64).toNat = wn.toNat + 1 := bv64_add1_lt (by omega)
  have hstep : ∀ idx < (wn + 1#64).toNat,
      ((sb.scratch.red_refs.set wn.toNat (p1.setWidth 32))[idx]?.getD 0#32).toNat ∈
        fullArenaClauseRefsCore s1.core := by
    rw [hwn1]; exact ef_rr_push_ok (by rw [hrr_l]; exact hwn_lt) hp1_tr hp1_ref hrr_p
  exact Or.inr ⟨_, by simp [hrr_l], rfl, by omega, hstep, hmw⟩

private theorem ef_p0_gt4_of_ne {u : BitVec 32} (h0 : u ≠ 0#32) (h1 : u ≠ 1#32)
    (h2 : u ≠ 2#32) (h3 : u ≠ 3#32) (h4 : u ≠ 4#32) : 4 < u.toNat := by bv_omega

private theorem ef_arena_np_toNat {ar : List (BitVec 32)} {alen : Nat} {p : BitVec 64}
    (hp_wf : p.toNat + 3 ≤ alen) (halen : alen < 2 ^ 32)
    (hptr : (p.setWidth 32).toNat = p.toNat) :
    ((BitVec.ofNat 32 (fullArenaNextOff ar alen (p.setWidth 32).toNat)).setWidth 64).toNat =
      fullArenaNextOff ar alen (p.setWidth 32).toNat := by
  rw [bv_zext32_toNat, hptr]
  have hbd := fullArenaNextOff_bounds (ar := ar) (alen := alen) (cref := p.toNat) hp_wf
  exact bv32_ofNat_toNat_lt (by omega)

private theorem ef_pass0_c5_init_ok (cv : Nat) :
    efPass0C5Ok cv 0#32 0xFFFFFFFF#32 0xFFFFFFFF#32 0xFFFFFFFF#32 0xFFFFFFFF#32 0xFFFFFFFF#32 :=
  fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem ef_pass0_ht_step_ok {c : FullCfg} {F_cur : List (List Nat)}
    {s2 s1 : FullState} {g_start g_cap ht_sz ht_lim ht_cnt : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr1 trB : List (BitVec 32)} {m1 : Mem 64}
    (hcnt_lim : ht_cnt.toNat < ht_lim.toNat) (hlim_sz : ht_lim.toNat < ht_sz.toNat)
    (hscr1_l : scr1.length = c.scratch_cap) (htrB : trB.length = 2 * c.max_vars)
    (hpref0 : ∀ idx < g_start.toNat, scr0[idx]? = s1.scratch.scratch_buf[idx]?)
    (hpref1 : ∀ idx < g_start.toNat, scr1[idx]? = scr0[idx]?)
    (hht1 : CongClHtInv c
      { s2 with scratch := { s2.scratch with tarjan_reach := trB, scratch_buf := scr1 } }
      g_cap.toNat ht_sz.toNat)
    (hemp1 : ht_sz.toNat ≤
      (ht_cnt + 1#64).toNat + efHtEmptyCnt scr1 g_cap.toNat ht_sz.toNat)
    (hseq0' : CongGateSeqOk 64 F_cur s2.core.cur_vars scr0 g_start.toNat 0)
    (hm1 : (FullMem c
      { s2 with scratch := { s2.scratch with tarjan_reach := trB, scratch_buf := scr1 } } ⋆ R) m1) :
    efPass0HtPost c F_cur s2 s1 g_start g_cap ht_sz ht_lim R (ht_cnt + 1#64) m1 := by
  have hcnt1 : (ht_cnt + 1#64).toNat = ht_cnt.toNat + 1 := bv64_add1_lt (by omega)
  have hemp1' : ht_sz.toNat ≤ ht_cnt.toNat + 1 + efHtEmptyCnt scr1 g_cap.toNat ht_sz.toNat :=
    hcnt1 ▸ hemp1
  refine ⟨scr1, trB, hscr1_l, htrB,
    fun idx hidx => (hpref1 idx hidx).trans (hpref0 idx hidx), hht1,
    fun _ => by rw [hcnt1]; exact ⟨by omega, hemp1'⟩,
    congGateSeqOk_frame_slice (fun idx _ h => hpref1 idx h) hseq0', hm1⟩

private abbrev efC5J (s0 : FullState) (usz : BitVec 32) (mk : Mem 64)
    (a0 a1 a2 a3 a4 : BitVec 32) (mj : Mem 64) : Prop :=
  mj = mk ∧ efPass0C5Ok s0.core.cur_vars (usz + 1#32) a0 a1 a2 a3 a4

private theorem ef_arena0_mem {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sc : FullCoreState} (hw : FullWitnessInv c F0 F_cur sc) :
    0 = sc.arena_len ∨ 0 ∈ fullArenaClauseRefsCore sc :=
  if h0 : 0 < sc.arena_len then Or.inr (fullArenaClauseRefs_zero_mem hw h0) else Or.inl (by omega)

public section

private theorem ef_ws2_lt3 {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hd : FullDenseInvW c F0 F_cur s) (hcv : 3 ≤ c.max_vars) :
    (BitVec.ofNat 64 0).toNat < s.scratch.work_stk2.length ∧
      (BitVec.ofNat 64 1).toNat < s.scratch.work_stk2.length ∧
      (BitVec.ofNat 64 2).toNat < s.scratch.work_stk2.length := by
  have hl := hd.1.scratch_ok.work_stk2_len
  simp only [BitVec.toNat_ofNat]; refine ⟨by rw [hl]; omega, by rw [hl]; omega, by rw [hl]; omega⟩

private abbrev efTrStep (tr : List (BitVec 32)) (x : BitVec 32)
    (hx : (x.setWidth 64).toNat < tr.length) : List (BitVec 32) :=
  tr.set (x.setWidth 64).toNat (tr[(x.setWidth 64).toNat]'hx + 1#32)

theorem kissat_congruence_extract_gates_wp {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    (hCountBins : Γ.Has "kissat_congruence_count_binaries" Spec.fullCongCountBinsSpec)
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" Spec.fullCongExtractAndClauseFidSpec)
    (hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" Spec.fullCongTryXorIteSpec)
    (hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" Spec.fullCongExtractXorKSpec) :
    ∀ args m Q X, Spec.fullCongExtractFromFidSpec args m Q X →
      Func.wp Γ kissat_congruence_extract_gates_body args m Q X := by
  rintro ⟨h_arg, g_start, g_cap, tick_lim, ⟨⟩⟩ m0 Q X
    ⟨c, F0, F_cur, s, R, rfl, hdense, hgs, hgcap, hseq0, hm0, hQ⟩
  have hmx := c.hmaxv; have hac := c.harena; have hsc := c.hscr; have hrc := c.hred
  unfold dimacsBound at hmx hac hsc hrc; dsimp only [Func.wp, kissat_congruence_extract_gates_body]
  c0_hstraight!; c0_hsplit; next => exfalso; bv_omega
  clear hc; c0_hstraight!; refine wp_call_of_spec _ _ (hCountBins _ _ _ _ ⟨c, s, R, rfl,
    hdense.1, (fun l hl => fullWatchBounds_of_dense hdense l hl), hm0, fun ws1' m1 hws1' hm1 => ?_⟩)
  let s1 : FullState := { s with scratch := { s.scratch with work_stk1 := ws1' } }
  have hd1 : FullDenseInvW c F0 F_cur s1 := fullDenseInvW_with_ws1 hdense hws1'
  have hal1_le := hd1.1.core_ok.arena_len_le; have hal1_arr := hd1.1.core_ok.arena_len_arr
  have hcv1_le := hd1.1.core_ok.cur_vars_le; have hvals1_l := hd1.1.core_ok.vals_len
  c0_hstraight!; have hnl1 : ((BitVec.ofNat 64 s1.core.cur_vars <<< 1, ()).fst :
      BitVec 64).toNat = 2 * s1.core.cur_vars := by
    dsimp only; rw [bv64_shl1_toNat, bv64_ofNat_toNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ef_init_wp hd1 hgs hgcap hnl1 hseq0 hm1 fun s2 p_sz m2 hd2 hcv2 hfl2 hrep2 hinc2
    har2 hal2 hrr2 hht2 hlim2 hseq2 hpref2 hm2 => ?_
  let ht_sz := p_sz.1; let ht_lim := p_sz.2.1
  have htrl2 := hd2.1.scratch_ok.tarjan_reach_len; have hscrl2 := hd2.1.scratch_ok.scratch_buf_len
  have h0_mem2 := ef_arena0_mem hd2.2.1; have h0_mem1 := ef_arena0_mem hd1.2.1
  c0_hstraight!; refine wp_loop_inv (ts := [i64, i64, i64]) (fun (ht_cnt, p0, _, ()) mp0 =>
      efPass0Inv c F0 F_cur s2 g_start g_cap ht_sz ht_lim R ht_cnt p0 mp0)
    (fun (_, p0, _, ()) _ => s2.core.arena_len - p0.toNat) (fun J0 hJ0 => by
      c0_hstraight!; exact hJ0 (0#64, 0#64, 0#64, ()) m2 ⟨Nat.zero_le _, h0_mem2,
        s2.scratch.scratch_buf, s2.scratch.tarjan_reach, hscrl2, htrl2, (fun _ _ => rfl), hht2,
        fun h64 => ⟨Nat.zero_le _, by dsimp only [ht_sz]; simpa only [show (0#64 : BitVec 64).toNat
          = 0 from rfl, Nat.zero_add] using (hlim2 h64).2⟩, by rw [hcv2]; exact hseq2, hm2⟩)
    (fun J0 (ht_cnt, p0, tk0, ()) mp0 ⟨hp0_le, hp0_mem, scr0, tr0, hscr0_l, htr0_l, hpref0, hht0,
      hlim0, hseq0', hmp0⟩ ih0 => ?_)
  · dsimp only [Blocks.get, Member.here]; let s0 := efPass0TrState s2 tr0 scr0
    have hd0 : FullDenseInvW c F0 F_cur s0 :=
      ef_denseInvW_with_tr (fullDenseInvW_with_scr hd2 hscr0_l) htr0_l
    refine wp_join_group (ts := []) (fun () m => m = mp0) ?_ ?_
    · rintro _ ⟨⟩ m hm; subst m; c0_hstraight!
      have hseq_p1 : CongGateSeqOk 64 F_cur s.core.cur_vars scr0 g_start.toNat 0 := hcv2 ▸ hseq0'
      refine wp_loop_inv (ts := [i64, i64, i64, i64]) (fun (p1, gl1, _, wn, ()) mp1 =>
          efPass1Inv c F0 F_cur s s1 g_start g_cap ht_sz R p1 gl1 wn mp1)
        (fun (p1, _, _, _, ()) _ => s1.core.arena_len - p1.toNat) (fun J1 hJ1 => by
          c0_hstraight!; exact hJ1 (0#64, g_start, tk0, 0#64, ()) mp0 ⟨s0, hd0, hcv2, hfl2, hrep2,
            hinc2, har2, hal2, Nat.zero_le _, h0_mem1, Nat.le_refl _, hgs, Nat.zero_le _,
            (fun _ h => absurd h (Nat.not_lt_zero _)), hht0, hseq_p1, hmp0⟩)
        (fun J1 (p1, gl1, tk1, wn, ()) mp1 ⟨sp, hdp, hcvp, hflp, hrepp, hincp, harp, halp, hp1_le,
          hp1_mem, hgl1_lo, hgl1_hi, hwn_le, hrr_p, hht_p, hseq_p, hmp1⟩ ih1 => ?_)
      dsimp only [Blocks.get, Member.here]
      refine wp_join_group (ts := []) (fun () m => m = mp1) (fun _ ⟨⟩ m hm => by
        subst m; c0_hstraight!
        have hpass2 := ef_pass2_wp (X := X) (tick_lim := tick_lim) (ticks1 := tk1) hExtAnd hdp
          hcvp hflp hrepp hincp harp halp hwn_le hgl1_lo hgl1_hi hgcap hrr_p hseq_p hmp1 hQ
        unfold efPass2Expr at hpass2
        dsimp only [efL1, efL2, efCmp32, efCmp64, efLd32Idx, efLd8, efSgn0] at hpass2
        exact (congrArg (fun e => wp Γ Q X e mp1) (rfl : _ = _)).mpr hpass2) fun J1ex hJ1ex => ?_
      have hlenp := hdp.1; have harlp := hlenp.core_ok.arena_len_arr
      have halep := hlenp.core_ok.arena_len_le; have hcvp_le := hlenp.core_ok.cur_vars_le
      have hws1p := hlenp.scratch_ok.work_stk1_len; have hws2p := hlenp.scratch_ok.work_stk2_len
      have hrrlp := hlenp.scratch_ok.red_refs_len
      ef_if (by clear hc; c0_hstraight!; exact hJ1ex () mp1 rfl)
      have hp1_lt : p1.toNat < s1.core.arena_len := by
        have := hc; rw [Nat.mod_eq_of_lt (by omega), halp] at this; exact this
      clear hc; iterate 2 (ef_if (by clear hc; c0_hstraight!; exact hJ1ex () mp1 rfl); clear hc)
      have hp1_ref_s1 := hp1_mem.resolve_left (by omega)
      have hp1_ref : p1.toNat ∈ fullArenaClauseRefsCore sp.core := by
        unfold fullArenaClauseRefsCore; rw [harp, halp]; exact hp1_ref_s1
      have hp1_wf := hdp.2.1.arena.refs_wf p1.toNat hp1_ref
      have hp1_arr : p1.toNat < sp.core.arena.length := by omega
      have hp12_n : (p1 + 2#64).toNat = p1.toNat + 2 := by bv_omega
      have hp12_arr : (p1 + 2#64).toNat < sp.core.arena.length := by omega
      obtain ⟨hp1_tr, hnp1_le, hnp1_mem, hp1_np1⟩ :=
        ef_arena_next_ok hd1 hdp harp halp (halp.symm ▸ hp1_lt) hp1_mem
      c0_hstraight!; c0_hcall hNext; refine ⟨c, sp, R, rfl, hlenp, hmp1, ?_⟩
      let np1 := (BitVec.ofNat 32 (fullArenaNextOff sp.core.arena sp.core.arena_len
        (p1.setWidth 32).toNat)).setWidth 64
      have hnp1_n := ef_arena_np_toNat (ar := sp.core.arena) hp1_wf.1 (by omega) hp1_tr
      c0_hstraight!; refine wp_join_group (ts := [i64, i64, i64])
        (fun (gl', _, wn', ()) mj =>
          efPass1StepPost c F0 F_cur s s1 g_start g_cap ht_sz R gl' wn' mj)
        (fun _ ⟨gl', tk', wn', ⟨⟩⟩ mj ⟨sj, hdj, hcvj, hflj, hrepj, hincj, harj, halj, hlo',
          hhi', hwnj_le, hrrj, hhtj, hseqj, hmj⟩ => by
          dsimp only [Blocks.get, Member.here]; c0_hstraight!
          exact ih1 (np1, gl', tk', wn', ()) mj (by dsimp only; rw [hnp1_n]; omega)
            ⟨sj, hdj, hcvj, hflj, hrepj, hincj, harj, halj, hnp1_le, hnp1_mem,
             hlo', hhi', hwnj_le, hrrj, hhtj, hseqj, hmj⟩) ?_
      intro J1s hJ1s; have hj1s_same := hJ1s (gl1, tk1 + 1#64, wn, ()) mp1 ⟨sp, hdp, hcvp, hflp,
        hrepp, hincp, harp, halp, hgl1_lo, hgl1_hi, hwn_le, hrr_p, hht_p, hseq_p, hmp1⟩
      ef_if hj1s_same
      obtain ⟨hng, hsz_eq, hbd_sz⟩ := ef_clause_hdr_ok hdp hp1_ref hp1_arr hp12_n hp12_arr hc
      clear hc; ef_if hj1s_same; clear hc
      let sz_bv := sp.core.arena[(p1 + 2#64).toNat]'hp12_arr
      have hbd_sz : p1.toNat + 3 + sz_bv.toNat ≤ sp.core.arena.length := hbd_sz; c0_hstraight!
      refine wp_loop_break_group (brkTs := [i32, i32, i32, i32, .bool, i32])
        (lpTs := [i32, i32, i32, i32, i32])
        (fun (usz, _, _, neg_p, sat, _, ()) mb => ∃ ws2 : List (BitVec 32),
          ws2.length = 2 * c.max_vars ∧
          (sat = false → efNegPBit ws2 usz neg_p ∧ efCollectDone F_cur sp.core.cur_vars usz ws2) ∧
          (FullMem c (efSpWs2 sp ws2) ⋆ R) mb)
        (fun rem (usz, _, _, neg_p, k, ()) mk => ∃ ws2 : List (BitVec 32),
          rem = sz_bv.toNat - k.toNat ∧ efNegPBit ws2 usz neg_p ∧
          efCollectBase c sp p1.toNat sz_bv.toNat usz k ws2 ∧
          (FullMem c (efSpWs2 sp ws2) ⋆ R) mk) ?_ ?_ ?_
      · rintro _ ⟨usz, mx, mn, neg_p, sat, _, ⟨⟩⟩ mb ⟨ws2, hws2_l, hnsat, hmb⟩
        dsimp only [Blocks.get, Member.here]; let sb := efSpWs2 sp ws2
        have hdb : FullDenseInvW c F0 F_cur sb := fullDenseInvW_with_ws2 hdp hws2_l
        have hht_b : CongClHtInv c sb g_cap.toNat ht_sz.toNat :=
          ef_clHtInv_of_core_eq hht_p rfl rfl rfl
        refine wp_join_group (ts := [i64, i64, i64]) (fun (gl', _, wn', ()) mj =>
            efPass1StepPost c F0 F_cur s s1 g_start g_cap ht_sz R gl' wn' mj)
          (fun _ ⟨gl', tk', wn', ⟨⟩⟩ mj hj => by
            c0_hstraight!; exact hJ1s (gl', tk', wn', ()) mj hj) ?_
        intro Jw hJw; refine ef_join_inline fun Jelse hJelse => ?_
        have hjw_same : Jelse () mb := hJelse () mb (by
          c0_hstraight!
          refine wp_join_group (ts := [i64]) (fun (wn', ()) mw => efRrPushPost c s1 sb wn R wn' mw)
            (fun _ ⟨wn', ⟨⟩⟩ mw hor => by
              c0_hstraight!; rcases hor with ⟨hwn', hrr', hmw⟩ | ⟨rr', hrrl', _, hwn', hrr', hmw⟩
              · exact hJw (gl1, tk1 + 1#64, wn', ()) mw ⟨sb, hdb, hcvp, hflp, hrepp, hincp,
                  harp, halp, hgl1_lo, hgl1_hi, hwn', hrr', hht_b, hseq_p, hmw⟩
              · exact hJw (gl1, tk1 + 1#64, wn', ()) mw ⟨_, fullDenseInvW_with_rr hdb hrrl',
                  hcvp, hflp, hrepp, hincp, harp, halp, hgl1_lo, hgl1_hi, hwn', hrr',
                  ef_clHtInv_of_core_eq hht_b rfl rfl rfl, hseq_p, hmw⟩) ?_
          intro Jwn hJwn; have hjwn_same := hJwn (wn, ()) mb (Or.inl ⟨hwn_le, hrr_p, hmb⟩)
          ef_unless hjwn_same; clear hc; iterate 3 (ef_if hjwn_same; clear hc)
          refine wp_join_group (ts := [i64]) (fun (wn', ()) mw => efRrPushPost c s1 sb wn R wn' mw)
            (fun _ ⟨wn', ⟨⟩⟩ mw hor => by c0_hstraight!; exact hJwn (wn', ()) mw hor) ?_
          intro Jwn2 hJwn2; have hjwn2_same := hJwn2 (wn, ()) mb (Or.inl ⟨hwn_le, hrr_p, hmb⟩)
          iterate 2 (ef_if hjwn2_same; clear hc)
          ef_if hjwn2_same; have hwn_lt : wn.toNat < c.red_cap := by bv_omega
          have hp1_rr : wn.toNat < sb.scratch.red_refs.length := by rw [hrrlp]; omega
          clear hc; c0_hstraight!
          exact hJwn2 (wn + 1#64, ()) _ (ef_rr_push_step_fid hwn_lt hdb.1.scratch_ok.red_refs_len
            hp1_tr hp1_ref_s1 hrr_p (by assumption)))
        clear hJelse; ef_unless hjw_same; have hsat_f : sat = false := hc; clear hc
        ef_if hjw_same; have hu3 : 3 ≤ usz.toNat := (by bv_omega); clear hc
        ef_if hjw_same; have hu65 : usz.toNat ≤ 65 := (by bv_omega); clear hc
        ef_if hjw_same; clear hc
        obtain ⟨hneg_u, _, hu_cv, hlt_u, hdiff_u, hent_u⟩ := hnsat hsat_f; c0_hstraight!
        refine wp_join_group (ts := [i64, i64])
          (fun (gl', _, ()) mg => efNarrowPost c F0 F_cur s s1 sb ws2 g_start g_cap ht_sz R gl' mg)
          (fun _ ⟨gl', tk', ⟨⟩⟩ mg ⟨sg, hdg, hcvg, hflg, hrepg, hincg, harg, halg, hws2g, hrrg,
            hlo', hhi', hht_g, hseq_g, hmg⟩ => by
            dsimp only [Blocks.get, Member.here]
            refine wp_join_group (ts := [i64, i64]) (fun (gl'', _, ()) mj =>
                efPass1StepPost c F0 F_cur s s1 g_start g_cap ht_sz R gl'' wn mj)
              (fun _ ⟨gl'', tk'', ⟨⟩⟩ mj hj => by
                c0_hstraight!; exact hJw (gl'', tk'', wn, ()) mj hj) fun Jxk hJxk => ?_
            have hrr_g : ∀ idx < wn.toNat, (sg.scratch.red_refs[idx]?.getD 0#32).toNat ∈
                fullArenaClauseRefsCore s1.core := by rw [hrrg]; exact hrr_p
            have hjxk_same := hJxk (gl', tk', ()) mg ⟨sg, hdg, hcvg, hflg,
              hrepg, hincg, harg, halg, hlo', hhi', hwn_le, hrr_g, hht_g, hseq_g, hmg⟩
            refine ef_join_inline fun Jek hJek => ?_
            have hjek_same : Jek () mg := hJek () mg (by
              c0_hstraight!; refine wp_join_group (ts := [i64, i64]) (fun (gl'', _, ()) mj =>
                  efPass1StepPost c F0 F_cur s s1 g_start g_cap ht_sz R gl'' wn mj)
                (fun _ ⟨gl'', tk'', ⟨⟩⟩ mj hj => by
                  dsimp only [Blocks.get, Member.here]; c0_hstraight!
                  exact hJxk (gl'', tk'', ()) mj hj) fun Jx4 hJx4 => ?_
              have hjx4_same := hJx4 (gl', tk', ()) mg ⟨sg, hdg, hcvg, hflg,
                hrepg, hincg, harg, halg, hlo', hhi', hwn_le, hrr_g, hht_g, hseq_g, hmg⟩
              ef_if hjx4_same; have hu4 : 4 ≤ usz.toNat := (by bv_omega); clear hc
              ef_if hjx4_same; have hu5 : usz.toNat ≤ 5 := (by bv_omega); clear hc
              c0_hstraight!; ef_if hjx4_same; clear hc; c0_hstraight!
              refine wp_call_of_spec _ _ (hExtractXorK _ _ _ _ ?_)
              refine ef_extractXorK_spec hdg hws2g hcvg hu4 hu5 (by rw [← hcvp]; exact hu_cv)
                hhi' hgcap hht_g (by rw [hcvg]; exact hseq_g) (by rw [← hcvp]; exact hlt_u)
                hneg_u hent_u hmg fun ret _ mx hlen_x hce hse hmk_x hlo hhi _ hhi_x hseq_x hmx =>
                by c0_hstraight!; exact hJx4 (ret, tk' + 8#64, ()) mx (ef_xorK_post hdg hcvg hflg
                    hrepg hincg harg halg hwn_le hrr_g hht_g hlen_x hce hse hmk_x
                    (Nat.le_trans hlo' hlo) hhi hhi_x hseq_x hmx))
            clear hJek
            c0_hstraight!; ef_if hjek_same; have hu3_eq : usz.toNat = 3 := (by bv_omega); clear hc
            ef_if hjek_same; have hgl12 : gl'.toNat + 12 ≤ g_cap.toNat := (by bv_omega); clear hc
            have hcvg_le : 3 ≤ sg.core.cur_vars := by rw [hcvg, ← hcvp]; omega
            have hsg_mx := hdg.1.core_ok.cur_vars_le
            obtain ⟨hws2g_0, hws2g_1, hws2g_2⟩ := ef_ws2_lt3 hdg (by omega)
            have hgl5 : gl'.toNat + 5 ≤ g_cap.toNat := by omega
            c0_hstraight!; refine wp_call_of_spec _ _ (hTryXorIte _ _ _ _ ?_)
            rw [ef_ws2_get hws2g rfl, ef_ws2_get hws2g rfl, ef_ws2_get hws2g rfl]
            refine ef_tryXorIte_spec hdg hcvg hu3_eq rfl rfl rfl (by rw [← hcvp]; exact hlt_u)
              hdiff_u hent_u hgl5 hgcap hht_g (by rw [hcvg]; exact hseq_g) hmg
              fun ret _ mx hlen_x hce hse hmk_x hlo hhi _ hhi_x hseq_x hmx => by
                c0_hstraight!; exact hJxk (ret, tk' + 4#64, ()) mx (ef_xorK_post hdg hcvg hflg
                  hrepg hincg harg halg hwn_le hrr_g hht_g hlen_x hce hse hmk_x
                  (Nat.le_trans hlo' hlo) hhi hhi_x hseq_x hmx)) fun Jn hJn => ?_
        have hjn_same := hJn (gl1, tk1 + 1#64, ()) mb ⟨sb, hdb, hcvp, hflp, hrepp, hincp, harp,
          halp, rfl, rfl, hgl1_lo, hgl1_hi, hht_b, hseq_p, hmb⟩
        ef_if hjn_same; clear hc; ef_if hjn_same; clear hc; c0_hstraight!
        refine wp_call_of_spec _ _ (hExtAnd _ _ _ _ ?_)
        change Spec.fullCongExtractAndClauseFidSpec (c.hdr, usz, gl1, g_cap, tick_lim, ()) _ _ _
        refine ef_extAnd_spec (maxA := 64) (by decide) hdb hu3 (by omega) hu_cv hgl1_hi hgcap
          (by rw [hcvp]; exact hseq_p) hlt_u hdiff_u hent_u (by assumption)
          fun ret _ _ _ _ _ rsz' m' hdw' hlo' hhi' _ hhi_x hseq' hm' => by
            c0_hstraight!; exact hJn (ret, rsz', ()) m' ⟨_, hdw', hcvp, hflp, hrepp, hincp, harp,
              halp, rfl, rfl, by omega, hhi', ef_clHtInv_of_eq hht_b rfl rfl hhi_x,
              by dsimp only; rw [← hcvp]; exact hseq', hm'⟩
      · rintro B1 L1 rem1 ⟨usz, mx, mn, neg_p, k, ⟨⟩⟩ mk hB1 hL1 ⟨ws2, rfl, hneg_u, ⟨hws2_l, hk_le,
          hu_max, hu_k, hu_cv, hlt_u, ⟨idxs, hid_len, hid_nd, hid_lt, hws2_map, hcov_k⟩⟩, hmk⟩
        dsimp only [Blocks.get, Member.here]; c0_hstraight!; c0_hsplit
        · have hk_lt : k.toNat < sz_bv.toNat := ef_ult_eq hp12_arr (by bv_omega) hc
          have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
          have hp3k_n : (p1 + 3#64 + k.setWidth 64).toNat = p1.toNat + 3 + k.toNat :=
            bv64_add_zext32 (k := 3) (by omega)
          have hp3k_arr : (p1 + 3#64 + k.setWidth 64).toNat < sp.core.arena.length := by omega
          obtain ⟨hlk_eq, hlk_lt, hlk_v, hdom_lk⟩ :=
            ef_arena_lit_ok hdp hp1_ref hng hsz_eq hbd_sz hk_lt hp3k_n hp3k_arr
          let lk := sp.core.arena[(p1 + 3#64 + k.setWidth 64).toNat]'hp3k_arr
          have hbrk_t : B1 (usz, mx, mn, neg_p, true, k, ()) mk :=
            hB1 (usz, mx, mn, neg_p, true, k, ()) mk ⟨ws2, hws2_l, (fun hf => by cases hf), hmk⟩
          clear hc; ef_unless hbrk_t
          have hnsgt := ef_vals_nsgt hlk_v (ef_arena_val_idx hp3k_arr (by bv_omega)) hc
          clear hc; c0_hstraight!
          refine wp_join_group (ts := [i32, i32, i32, i32, .bool])
            (fun (u', _, _, np', _, ()) mc' =>
              ∃ ws2' : List (BitVec 32), efNegPBit ws2' u' np' ∧ efCollectBase c sp p1.toNat
                sz_bv.toNat u' (k + 1#32) ws2' ∧ (FullMem c (efSpWs2 sp ws2') ⋆ R) mc')
            (fun _ ⟨u', mx', mn', np', _, ⟨⟩⟩ mc' ⟨ws2', hneg', hbase', hmc'⟩ => by
              dsimp only [Blocks.get, Member.here]; c0_hstraight!
              exact hL1 (sz_bv.toNat - (k + 1#32).toNat) (u', mx', mn', np', k + 1#32, ()) mc'
                (by omega) ⟨ws2', rfl, hneg', hbase', hmc'⟩) ?_
          intro Jc1 hJc1; c0_hsplit
          · clear hc; ef_unless hbrk_t; have hu_ltm : usz.toNat < 1000001 := (by bv_omega)
            clear hc; ef_unless hbrk_t
            have hu_lt_cv : usz.toNat < sp.core.cur_vars := by rw [hcvp]; bv_omega
            have hu1_n : (usz + 1#32).toNat = usz.toNat + 1 := by bv_omega
            have hu_ws2 : usz.toNat < ws2.length := by omega
            have hu_ws2_64 : (usz.setWidth 64).toNat < ws2.length := by rw [bv_zext32_toNat]; omega
            have hlk_ws1 : (lk.setWidth 64).toNat < sp.scratch.work_stk1.length := by
              rw [bv_zext32_toNat, hws1p]; dsimp only [lk]; omega
            clear hc; c0_hstraight!; let ws2' := ws2.set usz.toNat lk
            refine ef_capture_ws2 (ws2' := ws2') (by assumption)
              (ef_ws2_set_congr hp3k_arr (by bv_omega) (by bv_omega)) fun m_st hm2' => ?_
            have hstep := ef_collect_append_ok hu_ws2 (by omega) hlk_eq hlk_lt hlt_u hid_len
              hid_nd hid_lt hws2_map hcov_k
            have hneg_st := ef_collect_negp_step (lk := lk) hu_ws2 hneg_u
            refine wp_join_group (ts := [i32]) (fun (_, ()) mmx => mmx = m_st)
              (fun _ ⟨mx', ⟨⟩⟩ mmx hmmx => by
                rw [hmmx]; dsimp only [Blocks.get, Member.here]; c0_hstraight!
                refine wp_join_group (ts := [i32]) (fun (_, ()) mmn => mmn = m_st)
                  (fun _ ⟨mn', ⟨⟩⟩ mmn hmmn => by
                    rw [hmmn]; dsimp only [Blocks.get, Member.here]; c0_hstraight!
                    refine wp_join_group (ts := [i32]) (fun (np', ()) mnp =>
                        mnp = m_st ∧ efNegPBit ws2' (usz + 1#32) np')
                      (fun _ ⟨np', ⟨⟩⟩ mnp ⟨hmnp, hnp'⟩ => by
                        rw [hmnp]; dsimp only [Blocks.get, Member.here]
                        exact hJc1 (usz + 1#32, mx', mn', np', false, ()) m_st ⟨ws2', hnp', ⟨by
                          simp [ws2', hws2_l], by omega, by omega, by omega, by omega,
                          by rw [hu1_n]; exact hstep.1, by rw [hu1_n, hk1_n]; exact hstep.2⟩, hm2'⟩)
                      fun _ hJnp => by
                        have h3k64 := hp3k_n ▸ (p1 + 3#64 + k.setWidth 64).isLt
                        c0_hstraight!; c0_hsplit
                        · have hne0 : (lk &&& 1#32) ≠ 0#32 := fun h => hc (by
                            dsimp only [lk] at h; simp only [hp3k_n] at h
                            simpa [Nat.mod_eq_of_lt h3k64] using h)
                          clear hc; c0_hstraight!; exact hJnp (neg_p ^^^ 1#32, ()) m_st ⟨rfl, by
                            dsimp only [efNegPBit]; rw [hu1_n]; simpa [bne_iff_ne.mpr hne0] using
                              hneg_st⟩
                        · have heq0 : (lk &&& 1#32) = 0#32 := by
                            dsimp only [lk]; simp only [hp3k_n]
                            simpa [Nat.mod_eq_of_lt h3k64] using hc
                          clear hc; c0_hstraight!; exact hJnp (neg_p, ()) m_st ⟨rfl, by
                            dsimp only [efNegPBit]; rw [hu1_n]; simpa [heq0] using hneg_st⟩)
                  fun _ hJmn => by c0_hstraight!; c0_hsplit <;>
                    (clear hc; c0_hstraight!; exact hJmn (_, ()) m_st rfl))
              fun _ hJmx => by c0_hstraight!; c0_hsplit <;>
                (clear hc; c0_hstraight!; exact hJmx (_, ()) m_st rfl)
          · have hne0 := ef_vals_ne0 hlk_v (ef_arena_val_idx hp3k_arr (by bv_omega)) hc
            clear hc; c0_hstraight!; exact hJc1 (usz, mx, mn, neg_p, false, ()) mk ⟨ws2, hneg_u,
              ⟨hws2_l, by omega, hu_max, by omega, hu_cv, hlt_u, ⟨idxs, hid_len, hid_nd,
                (fun q hq => by have := hid_lt q hq; omega), hws2_map, by
                  rw [hk1_n]
                  exact ef_collect_false_ok (by omega) hlk_eq hdom_lk hnsgt hne0 hcov_k⟩⟩, hmk⟩
        · have hk_e : k.toNat = sz_bv.toNat := ef_nult_eq hp12_arr (by bv_omega) hk_le hc
          obtain ⟨hdiff_u, hent_u⟩ := ef_clause_collect_done hdp hp1_ref hng hsz_eq hbd_sz
            (by omega) hid_len hid_nd (hk_e ▸ hid_lt) hws2_map (hk_e ▸ hcov_k)
          clear hc; c0_hstraight!; exact hB1 (usz, mx, mn, neg_p, false, k, ()) mk
            ⟨ws2, hws2_l, fun _ => ⟨hneg_u, hu_max, hu_cv, hlt_u, hdiff_u, hent_u⟩, hmk⟩
      · intro _ L1 _ hL1; c0_hstraight!; exact hL1 sz_bv.toNat (0#32, 0#32, 0xFFFFFFFF#32, 0#32,
          0#32, ()) mp1 ⟨sp.scratch.work_stk2, rfl, rfl, ef_collect_init hws2p, hmp1⟩
    intro J0ex hJ0ex; ef_if (by clear hc; c0_hstraight!; exact hJ0ex () mp0 rfl)
    have hp0_lt : p0.toNat < s2.core.arena_len := by
      have := hc; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
    clear hc; ef_if (by clear hc; c0_hstraight!; exact hJ0ex () mp0 rfl); clear hc
    have hp0_ref : p0.toNat ∈ fullArenaClauseRefsCore s0.core := hp0_mem.resolve_left (by omega)
    have hp0_wf := hd0.2.1.arena.refs_wf p0.toNat hp0_ref
    have hp0_arr : p0.toNat < s0.core.arena.length := by
      have := hd0.1.core_ok.arena_len_arr; have := hd0.1.core_ok.arena_len_le; omega
    have hp02_n : (p0 + 2#64).toNat = p0.toNat + 2 := by bv_omega
    have hp02_arr : (p0 + 2#64).toNat < s0.core.arena.length := by
      have := hd0.1.core_ok.arena_len_arr; have := hd0.1.core_ok.arena_len_le; omega
    obtain ⟨hp0_tr, hnp0_le, hnp0_mem, hp0_np0⟩ := ef_arena_next_ok hd2 hd0 rfl rfl hp0_lt hp0_mem
    c0_hstraight!; c0_hcall hNext; refine ⟨c, s0, R, rfl, hd0.1, hmp0, ?_⟩
    let np0 := (BitVec.ofNat 32 (fullArenaNextOff s0.core.arena s0.core.arena_len
      (p0.setWidth 32).toNat)).setWidth 64
    have hnp0_n := ef_arena_np_toNat (ar := s0.core.arena) hp0_wf.1
      (by have := hd0.1.core_ok.arena_len_le; omega) hp0_tr
    c0_hstraight!; refine wp_join_group (ts := [i64]) (fun (ht_cnt', ()) mj =>
        efPass0HtPost c F_cur s2 s1 g_start g_cap ht_sz ht_lim R ht_cnt' mj)
      (fun _ ⟨ht_cnt', ⟨⟩⟩ mj ⟨scr1, tr1, hscr1_l, htr1_l, hpref1, hht1, hlim1, hseq1', hmj⟩ =>
        by dsimp only [Blocks.get, Member.here]; exact ih0 (ht_cnt', np0, tk0 + 1#64, ()) mj
            (by dsimp only; rw [hnp0_n]; omega) ⟨hnp0_le, hnp0_mem, scr1, tr1, hscr1_l, htr1_l,
              fun idx hidx => (hpref1 idx hidx).trans (hpref2 idx hidx).symm, hht1, hlim1,
              hseq1', hmj⟩) fun J0h hJ0h => ?_
    have hj0h_same : J0h (ht_cnt, ()) mp0 := hJ0h (ht_cnt, ()) mp0 ⟨scr0, tr0, hscr0_l, htr0_l,
      (fun idx hidx => (hpref0 idx hidx).trans (hpref2 idx hidx)), hht0, hlim0, hseq0', hmp0⟩
    ef_if hj0h_same
    obtain ⟨hng, hsz_eq, hbd_sz⟩ := ef_clause_hdr_ok hd0 hp0_ref hp0_arr hp02_n hp02_arr hc
    clear hc; ef_if hj0h_same; clear hc; let sz_bv := s0.core.arena[(p0 + 2#64).toNat]'hp02_arr
    have hbd_sz : p0.toNat + 3 + sz_bv.toNat ≤ s0.core.arena.length := hbd_sz; c0_hstraight!
    refine wp_loop_break_group (brkTs := [i32, i32, i32, i32, i32, i32, .bool, i32])
      (lpTs := [i32, i32, i32, i32, i32, i32, i32]) (fun (c0, c1, c2, c3, c4, usz, sat, _, ()) mb =>
        mb = mp0 ∧ (sat = false → efPass0C5Ok s0.core.cur_vars usz c0 c1 c2 c3 c4))
      (fun rem (c0, c1, c2, c3, c4, usz, k, ()) mk => mk = mp0 ∧ rem = sz_bv.toNat - k.toNat ∧
        k.toNat ≤ sz_bv.toNat ∧ usz.toNat ≤ k.toNat ∧ usz.toNat ≤ 5 ∧
        efPass0C5Ok s0.core.cur_vars usz c0 c1 c2 c3 c4) ?_ ?_ (fun _ L0 _ hL0 => by
        c0_hstraight!; exact hL0 sz_bv.toNat (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32,
          0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0#32, ()) mp0
          ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, by decide, ef_pass0_c5_init_ok _⟩)
    · rintro _ ⟨c0, c1, c2, c3, c4, usz, sat, _, ⟨⟩⟩ mb ⟨rfl, hc5⟩
      dsimp only [Blocks.get, Member.here]; refine ef_join_inline fun _ hJ0c => ?_
      ef_unless hj0h_same; have hsat_f := hc; clear hc; ef_if hj0h_same
      have hu3 : 3 ≤ usz.toNat := by bv_omega
      clear hc; ef_if hj0h_same; have hu5 : usz.toNat ≤ 5 := by bv_omega
      clear hc; ef_if hj0h_same; clear hc; obtain ⟨hlt5, hc3_ff, hc4_ff⟩ := hc5 hsat_f hu5
      c0_hstraight!
      ef_cas_step 0#32, c0, c1, a0, a1, a2, ha; ef_cas_step a0, c3, c4, b0, b3, b4, hb
      ef_cas_step b0, c2, b4, c0', c2', c4', hc; ef_cas_step c0', c2', b3, d0, d2, d3, hd
      ef_cas_step d0, a2, c4', e0, e1, e4, he; ef_cas_step e0, a1, d3, f0, f0', f3, hf
      ef_cas_step f0, f0', d2, g0, g0', g2, hg; ef_cas_step g0, e1, f3, h0, h1, h3, hh
      ef_cas_step h0, h1, g2, _i0, i1, i2, hi; have hcv_le := hd0.1.core_ok.cur_vars_le
      have hcas9 : (g0', i1, i2, h3, e4) = efCas9 c0 c1 c2 c3 c4 := by
        simp only [efCas9, ← ha, ← hb, ← hc, ← hd, ← he, ← hf, ← hg, ← hh, ← hi]
      obtain ⟨hg0, hi1, hi2, hh3, he4⟩ := ef_cas9_u32_ok (by omega) hu3 hu5 hlt5 hc3_ff hc4_ff
      rw [← hcas9] at hg0 hi1 hi2 hh3 he4; dsimp only at hg0 hi1 hi2 hh3 he4
      have hg0_tr : (g0'.setWidth 64).toNat < tr0.length := by rw [htr0_l, bv_zext32_toNat]; omega
      have hi1_tr : (i1.setWidth 64).toNat < (efTrStep tr0 g0' hg0_tr).length := by
        simp only [efTrStep, List.length_set, htr0_l, bv_zext32_toNat]; omega
      have hi2_tr : (i2.setWidth 64).toNat < (efTrStep (efTrStep tr0 g0' hg0_tr) i1 hi1_tr).length
        := by simp only [efTrStep, List.length_set, htr0_l, bv_zext32_toNat]; omega
      c0_hstraight!; refine ef_join_inline fun J4 hJ4 => ?_
      have hj4_run : ∀ trA mA, trA.length = 2 * c.max_vars → CongClHtInv c
          (efPass0TrState s2 trA scr0) g_cap.toNat ht_sz.toNat → (FullMem c (efPass0TrState s2
          trA scr0) ⋆ R) mA → J4 () mA := fun trA mA htrA hhtA hmA => by
        refine hJ4 () mA (ef_join_inline fun J5 hJ5 => ?_)
        have hj5_run : ∀ trB mB, trB.length = 2 * c.max_vars → CongClHtInv c
            (efPass0TrState s2 trB scr0) g_cap.toNat ht_sz.toNat → (FullMem c (efPass0TrState s2
            trB scr0) ⋆ R) mB → J5 () mB := fun trB mB htrB hhtB hmB => by
          refine hJ5 () mB (ef_join_inline fun Jht hJht => ?_)
          have hjht : ∀ ht' m', efPass0HtPost c F_cur s2 s1 g_start g_cap ht_sz ht_lim R ht' m' →
              Jht (ht', ()) m' := fun ht' m' hp => hJht (ht', ()) m'
            (by c0_hstraight!; exact hJ0h (ht', ()) m' hp); clear hJht hJ0c
          have hj_sameB := hjht ht_cnt mB ⟨scr0, trB, hscr0_l, htrB,
            fun idx hidx => (hpref0 idx hidx).trans (hpref2 idx hidx), hhtB, hlim0, hseq0', hmB⟩
          ef_if hj_sameB; have h64 : 64 ≤ ht_sz.toNat := hc; clear hc
          ef_if hj_sameB; have hcnt_lim : ht_cnt.toNat < ht_lim.toNat := hc; clear hc
          obtain ⟨_, ⟨p_ht, hp6, hp_eq⟩, _, _⟩ := hhtB h64; have hlim_sz := (hlim2 h64).1
          c0_hstraight!; refine ef_join_inline fun Jhv4 hJhv4 => ?_
          have hjv4 : ∀ hv4 : BitVec 64, Jhv4 (hv4, ()) mB := fun hv4 => hJhv4 (hv4, ()) mB
            (ef_join_inline fun Jhv5 hJhv5 => by
              have hjv5 : ∀ hv5 : BitVec 64, Jhv5 (hv5, ()) mB := fun hv5 =>
                hJhv5 (hv5, ()) mB (by
                  c0_hstraight!; have hslot_lt := ef_ht_slot_lt hp6 hp_eq (hv := hv5)
                  have hp0_c : p0.toNat ∈ fullArenaClauseRefs s0 := by
                    unfold fullArenaClauseRefs fullArenaClauseRefsCore; exact hp0_ref
                  exact ef_pass0_ht_wp (ef_denseInvW_with_tr (fullDenseInvW_with_scr hd2 hscr0_l)
                    htrB) hgs hgcap h64 hcnt_lim hlim_sz hslot_lt hp0_c hhtB (hlim0 h64).2 hmB
                    fun scr1 m1 hscr1_l hpref1 hht1 hemp1 hm1 => hjht (ht_cnt + 1#64) m1
                      (ef_pass0_ht_step_ok hcnt_lim hlim_sz hscr1_l htrB (fun idx hidx =>
                        (hpref0 idx hidx).trans (hpref2 idx hidx)) hpref1 hht1 hemp1 hseq0' hm1))
              clear hJhv5; c0_hstraight!; c0_hsplit <;> (clear hc; c0_hstraight!; exact hjv5 _))
          clear hJhv4; c0_hstraight!; c0_hsplit <;> (clear hc; c0_hstraight!; exact hjv4 _)
        clear hJ5; c0_hstraight!; c0_hsplit
        · have he4_tr : (e4.setWidth 64).toNat < trA.length := by
            rw [htrA, bv_zext32_toNat]; exact Nat.lt_of_lt_of_le (he4 hc) (by omega)
          clear hc; c0_hstraight!; exact hj5_run (efTrStep trA e4 he4_tr) _
            (by simp [efTrStep, htrA]) hhtA (by assumption)
        · clear hc; c0_hstraight!; exact hj5_run trA mA htrA hhtA hmA
      clear hJ4; c0_hsplit
      · have hh3_tr : (h3.setWidth 64).toNat < (efTrStep (efTrStep (efTrStep tr0 g0' hg0_tr) i1
            hi1_tr) i2 hi2_tr).length := by
          simp only [efTrStep, List.length_set, htr0_l, bv_zext32_toNat]
          exact Nat.lt_of_lt_of_le (hh3 hc) (by omega)
        clear hc; c0_hstraight!; exact hj4_run (efTrStep (efTrStep (efTrStep (efTrStep tr0
          g0' hg0_tr) i1 hi1_tr) i2 hi2_tr) h3 hh3_tr) _ (by simp [efTrStep, htr0_l]) hht0
          (by assumption)
      · clear hc; c0_hstraight!; exact hj4_run (efTrStep (efTrStep (efTrStep tr0 g0' hg0_tr)
          i1 hi1_tr) i2 hi2_tr) _ (by simp [efTrStep, htr0_l]) hht0 (by assumption)
    · rintro B0 L0 rem0 ⟨c0, c1, c2, c3, c4, usz, k, ⟨⟩⟩ mk hB0 hL0
        ⟨rfl, rfl, hk_le, hu_k, hu_le5, hc5⟩
      dsimp only [Blocks.get, Member.here]; c0_hstraight!; c0_hsplit
      · have hk_lt : k.toNat < sz_bv.toNat := ef_ult_eq hp02_arr (by bv_omega) hc
        have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
        have hp3k_n : (p0 + 3#64 + k.setWidth 64).toNat = p0.toNat + 3 + k.toNat :=
          bv64_add_zext32 (k := 3) (by omega)
        have hp3k_arr : (p0 + 3#64 + k.setWidth 64).toNat < s0.core.arena.length := by omega
        obtain ⟨hlk_eq, hlk_lt, _, _⟩ :=
          ef_arena_lit_ok hd0 hp0_ref hng hsz_eq hbd_sz hk_lt hp3k_n hp3k_arr
        let lk := s0.core.arena[(p0 + 3#64 + k.setWidth 64).toNat]'hp3k_arr
        have hbrk_t := hB0 (c0, c1, c2, c3, c4, usz, true, k, ()) mk ⟨rfl, fun hf => by cases hf⟩
        clear hc; ef_unless hbrk_t; clear hc; c0_hstraight!
        refine wp_join_group (ts := [i32, i32, i32, i32, i32, i32]) (fun (a0, a1, a2, a3, a4,
            usz', ()) mj => mj = mk ∧ usz'.toNat ≤ k.toNat + 1 ∧ usz'.toNat ≤ 5 ∧
            efPass0C5Ok s0.core.cur_vars usz' a0 a1 a2 a3 a4)
          (fun _ ⟨a0, a1, a2, a3, a4, usz', ⟨⟩⟩ mj ⟨hmj, hu', hu5', hc5'⟩ => by
            dsimp only [Blocks.get, Member.here]; c0_hstraight!; exact hL0 (sz_bv.toNat -
              (k + 1#32).toNat) (a0, a1, a2, a3, a4, usz', k + 1#32, ()) mj (by omega)
              ⟨hmj, rfl, by omega, by rw [hk1_n]; exact hu', hu5', hc5'⟩) fun Jlp hJlp => ?_
        c0_hsplit
        · clear hc; c0_hstraight!; obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := ef_pass0_c5_step_upd
            (cv := s0.core.cur_vars) (usz := usz) (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3)
            (c4 := c4) (lk := lk) (by omega)
          refine wp_join_group (ts := [i32, i32, i32, i32, i32]) (fun (a0, a1, a2, a3, a4, ())
              mj => efC5J s0 usz mk a0 a1 a2 a3 a4 mj) (fun _ ⟨a0, a1, a2, a3, a4, ⟨⟩⟩ mj
              ⟨hmj, hc5'⟩ => by
              dsimp only [Blocks.get, Member.here]; c0_hstraight!; c0_hsplit
              · exact hB0 (a0, a1, a2, a3, a4, usz + 1#32, false, k, ()) mj ⟨hmj, fun _ => hc5'⟩
              · exact hJlp (a0, a1, a2, a3, a4, usz + 1#32, ()) mj
                  ⟨hmj, by bv_omega, by bv_omega, hc5'⟩) fun J5 hJ5 => ?_
          c0_hsplit
          · exact hJ5 (lk, c1, c2, c3, c4, ()) mk ⟨rfl, hs0 (by assumption) ⟨hlk_lt, hc5⟩⟩
          · have hne0 := hc; clear hc; c0_hstraight!; refine wp_join_group (ts := [i32, i32, i32,
                i32]) (fun (a1, a2, a3, a4, ()) mj => efC5J s0 usz mk c0 a1 a2 a3 a4 mj)
              (fun _ ⟨a1, a2, a3, a4, ⟨⟩⟩ mj h => hJ5 (c0, a1, a2, a3, a4, ()) mj h)
              fun J4 hJ4 => by
              c0_hsplit
              · exact hJ4 (lk, c2, c3, c4, ()) mk ⟨rfl, hs1 (by assumption) ⟨hlk_lt, hc5⟩⟩
              · have hne1 := hc; clear hc; c0_hstraight!; refine wp_join_group (ts := [i32, i32,
                    i32]) (fun (a2, a3, a4, ()) mj => efC5J s0 usz mk c0 c1 a2 a3 a4 mj)
                  (fun _ ⟨a2, a3, a4, ⟨⟩⟩ mj h => hJ4 (c1, a2, a3, a4, ()) mj h) fun J3 hJ3 => by
                  c0_hsplit
                  · exact hJ3 (lk, c3, c4, ()) mk ⟨rfl, hs2 (by assumption) ⟨hlk_lt, hc5⟩⟩
                  · have hne2 := hc; clear hc; c0_hstraight!; refine wp_join_group (ts := [i32,
                        i32]) (fun (a3, a4, ()) mj => efC5J s0 usz mk c0 c1 c2 a3 a4 mj)
                      (fun _ ⟨a3, a4, ⟨⟩⟩ mj h => hJ3 (c2, a3, a4, ()) mj h) fun J2 hJ2 => by
                      c0_hsplit
                      · exact hJ2 (lk, c4, ()) mk ⟨rfl, hs3 (by assumption) ⟨hlk_lt, hc5⟩⟩
                      · have hne3 := hc; clear hc; c0_hstraight!; refine wp_join_group (ts := [i32])
                            (fun (a4, ()) mj => efC5J s0 usz mk c0 c1 c2 c3 a4 mj)
                            (fun _ ⟨a4, ⟨⟩⟩ mj h => hJ2 (c3, a4, ()) mj h) fun J1 hJ1 => by
                          c0_hsplit
                          · exact hJ1 (lk, ()) mk ⟨rfl, hs4 (by assumption) ⟨hlk_lt, hc5⟩⟩
                          · exact hJ1 (c4, ()) mk ⟨rfl, hs5
                              (ef_p0_gt4_of_ne hne0 hne1 hne2 hne3 hc) ⟨hlk_lt, hc5⟩⟩
        · clear hc; c0_hstraight!; exact hJlp (c0, c1, c2, c3, c4, usz, ()) mk
            ⟨rfl, by omega, hu_le5, hc5⟩
      · clear hc; c0_hstraight!; exact hB0 (c0, c1, c2, c3, c4, usz, false, k, ()) mk
          ⟨rfl, fun _ => hc5⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Congruence
