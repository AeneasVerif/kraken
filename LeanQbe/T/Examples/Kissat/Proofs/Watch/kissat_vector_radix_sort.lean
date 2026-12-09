/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_vector_radix_sort
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.SortHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_vector_radix_sort`
(`Proofs.Watch.kissat_vector_radix_sort`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
open LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas

private abbrev RadixMem (wvec_ptr ws_ptr tmp_ptr cnt_ptr : BitVec 64)
    (wvec ws tmp cnt : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws ⋆
    array (t := i32) tmp_ptr tmp ⋆ array (t := i32) cnt_ptr cnt ⋆ R

section MemFocus
variable {wp_ ws_ tp_ cp_ : BitVec 64} {wv ws tm cn : List (BitVec 32)}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem rm_wvec (hm : RadixMem wp_ ws_ tp_ cp_ wv ws tm cn R m) :
    (array (t := i32) wp_ wv ⋆ (array (t := i32) ws_ ws ⋆ array (t := i32) tp_ tm ⋆
      array (t := i32) cp_ cn ⋆ R)) m := by dsimp only [RadixMem] at hm; framecalc
private theorem rm_ws (hm : RadixMem wp_ ws_ tp_ cp_ wv ws tm cn R m) :
    (array (t := i32) ws_ ws ⋆ (array (t := i32) wp_ wv ⋆ array (t := i32) tp_ tm ⋆
      array (t := i32) cp_ cn ⋆ R)) m := by dsimp only [RadixMem] at hm; framecalc
private theorem rm_tmp (hm : RadixMem wp_ ws_ tp_ cp_ wv ws tm cn R m) :
    (array (t := i32) tp_ tm ⋆ (array (t := i32) wp_ wv ⋆ array (t := i32) ws_ ws ⋆
      array (t := i32) cp_ cn ⋆ R)) m := by dsimp only [RadixMem] at hm; framecalc
private theorem rm_of_tmp (hm : (array (t := i32) tp_ tm ⋆ (array (t := i32) wp_ wv ⋆
    array (t := i32) ws_ ws ⋆ array (t := i32) cp_ cn ⋆ R)) m) :
    RadixMem wp_ ws_ tp_ cp_ wv ws tm cn R m := by dsimp only [RadixMem]; framecalc
private theorem rm_cnt (hm : RadixMem wp_ ws_ tp_ cp_ wv ws tm cn R m) :
    (array (t := i32) cp_ cn ⋆ (array (t := i32) wp_ wv ⋆ array (t := i32) ws_ ws ⋆
      array (t := i32) tp_ tm ⋆ R)) m := by dsimp only [RadixMem] at hm; framecalc
private theorem rm_of_cnt (hm : (array (t := i32) cp_ cn ⋆ (array (t := i32) wp_ wv ⋆
    array (t := i32) ws_ ws ⋆ array (t := i32) tp_ tm ⋆ R)) m) :
    RadixMem wp_ ws_ tp_ cp_ wv ws tm cn R m := by dsimp only [RadixMem]; framecalc
private theorem rm_ws_tmp (hm : RadixMem wp_ ws_ tp_ cp_ wv ws tm cn R m) :
    (array (t := i32) ws_ ws ⋆ array (t := i32) tp_ tm ⋆
      (array (t := i32) wp_ wv ⋆ array (t := i32) cp_ cn ⋆ R)) m := by
  dsimp only [RadixMem] at hm; framecalc
private theorem rm_of_ws_tmp (hm : (array (t := i32) ws_ ws ⋆ array (t := i32) tp_ tm ⋆
    (array (t := i32) wp_ wv ⋆ array (t := i32) cp_ cn ⋆ R)) m) :
    RadixMem wp_ ws_ tp_ cp_ wv ws tm cn R m := by dsimp only [RadixMem]; framecalc

end MemFocus

private theorem vrs_load_bkt {Γ : Env} {Q : Post []} {X : XPost}
    {wvec_ptr ws_ptr tmp_ptr cnt_ptr j shift : BitVec 64}
    {wvec wsS tmpS cntS : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 32 → Tup Val [i64] → Expr Val Cont []}
    (hm : RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr wvec wsS tmpS cntS R m)
    (hj_ws : j.toNat < wsS.length) (h2_lit : 2 * wsVal wsS j.toNat < wvec.length)
    (hsh : shift.toNat < 64)
    (hk : ∀ (lit : BitVec 32) (bkt : BitVec 64),
      lit = wsS[j.toNat]'hj_ws →
      bkt.toNat = (watchOff wvec (wsVal wsS j.toNat) / 2 ^ shift.toNat) % 256 →
      bkt.toNat < 256 → wp Γ Q X (k lit (bkt, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var j, .imm 4, ())) fun p =>
       .let_ (Op.mk (.add i64) (.var ws_ptr, .var p.1, ())) fun p => .load i32 (.var p.1) fun lit =>
       .let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p1 =>
       .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p2 =>
       .let_ (Op.mk (.shl i64) (.var p1.1, .var p2.1, ())) fun p3 =>
       .let_ (Op.mk (.mul i64) (.var p3.1, .imm 4, ())) fun p4 =>
       .let_ (Op.mk (.add i64) (.var wvec_ptr, .var p4.1, ())) fun p5 =>
       .load i32 (.var p5.1) fun v => .let_ (Op.mk (.zext 32 64) (.var v, ())) fun p6 =>
       .let_ (Op.mk (.lshr i64) (.var p6.1, .var shift, ())) fun p7 =>
       .let_ (Op.mk (.and i64) (.var p7.1, .imm 255, ())) (k lit)) m := by
  refine bv_load_u32 (rm_ws hm) hj_ws <| rdx_zext_32_64 <| rdx_sext_32_64 ?_
  rw [wp_let_shl_eq]; dsimp only [Ty.hasFloat, lift2, Arg.val]
  let lit := wsS[j.toNat]'hj_ws
  let idx_wv := (lit.setWidth 64 <<< (((1#32).signExtend 64).toNat % 64)).toNat
  have hlit_val : wsVal wsS j.toNat = lit.toNat := wsVal_getElem hj_ws
  have hshl : idx_wv = 2 * lit.toNat := by
    dsimp only [idx_wv]; have h1 : ((1#32).signExtend 64).toNat % 64 = 1 := rfl; have := lit.isLt
    rw [h1, bv64_shl1_nat_toNat (by rw [bv32_zext64_toNat]; pruned_omega), bv32_zext64_toNat]
  have hwv_idx : idx_wv < wvec.length := by rw [hshl, ← hlit_val]; exact h2_lit
  refine bv_load_u32 (rm_wvec hm) hwv_idx <| rdx_zext_32_64 ?_; dsimp only [Arg.val]
  refine rdx_byte64 hsh ?_
  have hbkt_eq : (((wvec[idx_wv]'hwv_idx).setWidth 64 >>> shift.toNat) &&& 255#64).toNat =
      (watchOff wvec (wsVal wsS j.toNat) / 2 ^ shift.toNat) % 256 := by
    rw [bv64_byte_nat_toNat, bv32_zext64_toNat]
    have hv : (wvec[idx_wv]'hwv_idx).toNat = watchOff wvec (wsVal wsS j.toNat) := by
      unfold watchOff; rw [hlit_val, List.getElem?_eq_getElem (hshl ▸ hwv_idx), Option.getD_some]
      exact congrArg BitVec.toNat (by simp only [hshl])
    rw [hv]
  exact hk lit _ rfl hbkt_eq (bv64_byte_nat_lt _ _)

private theorem vrs_perm_keys {wvec wsS ws5 : List (BitVec 32)} {n max_off : Nat}
    (hn_ws : n ≤ wsS.length) (hws5 : ws5.length = wsS.length)
    (hperm : (ws5.take n).Perm (wsS.take n))
    (hkeys : ∀ j < n, 2 * wsVal wsS j + 1 < wvec.length ∧ watchOff wvec (wsVal wsS j) ≤ max_off) :
    ∀ j < n, 2 * wsVal ws5 j + 1 < wvec.length ∧ watchOff wvec (wsVal ws5 j) ≤ max_off := by
  intro j hj; have hj5 : j < ws5.length := by pruned_omega
  have h0 : (ws5.take n)[j]'(by rw [List.length_take]; pruned_omega) ∈ ws5.take n :=
    List.getElem_mem _
  have hmem : ws5[j]'hj5 ∈ wsS.take n :=
    hperm.mem_iff.mp (by simpa only [List.getElem_take] using h0)
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
  have hkn : k < n := by simp [hn_ws] at hk; exact hk
  rw [List.getElem_take] at hkeq
  have hveq : wsVal ws5 j = wsVal wsS k := by
    rw [wsVal_getElem hj5, wsVal_getElem (Nat.lt_of_lt_of_le hkn hn_ws), hkeq]
  rw [hveq]; exact hkeys k hkn

/-- FrameCalc WP soundness proof for `kissat_vector_radix_sort`. -/
public theorem kissat_vector_radix_sort_wp (Γ : Env) :
    ∀ a m Q X, vectorRadixSortSpec a m Q X →
      Func.wp Γ kissat_vector_radix_sort_body a m Q X := by
  rintro ⟨wvec_ptr, ws_ptr, tmp_ptr, cnt_ptr, n, max_off, ⟨⟩⟩ m Q X
    ⟨wvec, ws, tmp, cnt, R, hn_ws, hn_tmp, hcnt_len, hn_bd, hmax_bd, hkeys, hm, hQ⟩
  have hn32 : n.toNat < 2 ^ 32 := Nat.lt_trans hn_bd (by decide)
  unfold Func.wp kissat_vector_radix_sort_body; dsimp only
  refine wp_while_state1 (t := i64)
    (α := BitVec 64 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32))
    (·.1) (fun (shift, _) => 32 - shift.toNat)
    (fun (shift, wsS, tmpS, cntS) ms =>
      shift.toNat ≤ 32 ∧ shift.toNat % 8 = 0 ∧
      wsS.length = ws.length ∧ tmpS.length = tmp.length ∧ cntS.length = cnt.length ∧
      (wsS.take n.toNat).Perm (ws.take n.toNat) ∧
      SortedRange (fun l => watchOff wvec l % 2 ^ shift.toNat) wsS 0 n.toNat ∧
      (∀ i, n.toNat ≤ i → wsS[i]? = ws[i]?) ∧
      (∀ j < n.toNat, 2 * wsVal wsS j + 1 < wvec.length ∧
        watchOff wvec (wsVal wsS j) ≤ max_off.toNat) ∧
      RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr wvec wsS tmpS cntS R ms)
    (fun _ hJ => by
      rw [wp_jump]
      exact hJ (0#64, ws, tmp, cnt) m ⟨Nat.zero_le _, by simp, rfl, rfl, rfl, .refl _,
        fun _ _ _ _ _ => by simp [Nat.mod_one], fun _ _ => rfl, hkeys, hm⟩)
    fun _ ⟨shift, wsS, tmpS, cntS⟩ ms
      ⟨hsh_le, hsh_mod, hwsS_len, htmpS_len, hcntS_len, hpermS, hsrtS, hsufS, hkeysS, hmS⟩ ih => ?_
  rw [Blocks.get_here]; dsimp only
  have hfin (hstop : ¬ (shift.toNat < 32 ∧ (max_off >>> shift.toNat) ≠ 0#64)) : Q () ms := by
    have hsrt_full : SortedRange (watchOff wvec) wsS 0 n.toNat := fun i j _ hij hjn =>
      rdx_sorted_finish (key := fun k => watchOff wvec (wsVal wsS k)) hmax_bd
        (fun k hk => (hkeysS k hk).2) hstop hsh_le
        (fun a b hab hbn => hsrtS a b (Nat.zero_le _) hab hbn) i j hij hjn
    exact hQ wsS tmpS cntS ms hwsS_len htmpS_len hcntS_len hpermS hsrt_full hsufS hmS
  refine rdx_jnz_ult (fun hsh_lt => ?_) (fun hsh_ge => ?_)
  · change shift.toNat < 32 at hsh_lt
    have hsh64 : shift.toNat < 64 := Nat.lt_trans hsh_lt (by decide)
    rw [wp_let_lshr_eq, ite_eq_right (by decide)]
    refine rdx_jnz_ne (fun _ => ?_) (fun hzero => ?_)
    · have hn_wsS : n.toNat ≤ wsS.length := hwsS_len ▸ hn_ws
      have hn_tmpS : n.toNat ≤ tmpS.length := htmpS_len ▸ hn_tmp
      have hcntS : 256 ≤ cntS.length := hcntS_len ▸ hcnt_len
      have hkeys2 : ∀ j < n.toNat, 2 * wsVal wsS j < wvec.length := fun j hj =>
        Nat.lt_trans (Nat.lt_succ_self _) (hkeysS j hj).1
      let f : Nat → Nat := fun i => (watchOff wvec (wsVal wsS i) / 2 ^ shift.toNat) % 256
      -- Loop 1: zero cnt[0..255]
      refine rdx_zero_cnt32_wp hcntS (rm_cnt hmS) fun _ cnt1 m1 _ hlen1 hz1 hm1 => ?_
      -- Loop 2: histogram
      refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
        (·.1) (fun (j, _) => n.toNat - j.toNat)
        (fun (j, cnt2) m2 => j.toNat ≤ n.toNat ∧ cnt2.length = cntS.length ∧
          (∀ k < 256, (cnt2[k]?.getD 0#32).toNat = rdxCount f j.toNat k) ∧
          RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr wvec wsS tmpS cnt2 R m2)
        (fun _ hJ => by
          rw [wp_jump]; refine hJ (0#64, cnt1) m1 ⟨Nat.zero_le _, hlen1, fun k hk => ?_,
            rm_of_cnt hm1⟩
          rw [bv64_zero_toNat, rdxCount_zero, hz1 k hk, Option.getD_some]; rfl)
        fun _ ⟨j, cnt2⟩ m2 ⟨hj_le, hlen2, hcnt2, hm2⟩ ih2 => ?_
      rw [Blocks.get_here]; dsimp only
      refine bv_jnz_ult (fun hj_lt => ?_) (fun hj_ge => ?_)
      · have hj_ws : j.toNat < wsS.length := Nat.lt_of_lt_of_le hj_lt hn_wsS
        have hjp1 : (j + 1#64).toNat = j.toNat + 1 := by bv_arith
        refine vrs_load_bkt hm2 hj_ws (hkeys2 j.toNat hj_lt) hsh64
          fun _ bkt _ hbkt_eq hbkt_lt => ?_
        have hbkt_len : bkt.toNat < cnt2.length := by pruned_omega
        refine rdx_addr_u32 <| bv_load_u32 (rm_cnt hm2) hbkt_len ?_
        rw [wp_let_add_eq]; dsimp only
        refine rdx_store_at_u32 (rm_cnt hm2) hbkt_len fun m3 hm3 => ?_
        rw [wp_let_add_eq]; dsimp only; rw [wp_jump]
        exact ih2 (j + 1#64, cnt2.set bkt.toNat (cnt2[bkt.toNat]'hbkt_len + 1#32)) m3
          (by dsimp only; rw [hjp1]; pruned_omega)
          ⟨by rw [hjp1]; pruned_omega, by rw [List.length_set, hlen2],
           by rw [hjp1]; exact rdx_hist_step32 (by pruned_omega) hbkt_lt hbkt_len hbkt_eq hcnt2,
           rm_of_cnt hm3⟩
      · have hjeq : j.toNat = n.toNat := Nat.le_antisymm hj_le hj_ge
        -- Loop 3: prefix sums
        refine rdx_prefix_cnt32_sum64_wp hn32 (hlen2 ▸ hcntS)
          (fun k hk => hjeq ▸ hcnt2 k hk) (rm_cnt hm2) fun _ _ cnt3 m3 _ hlen3 hpref3 hm3 => ?_
        -- Loop 4: scatter to tmp
        refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
          (·.1) (fun (j, _) => n.toNat - j.toNat)
          (fun (j, tmp4, cnt4) m4 => j.toNat ≤ n.toNat ∧
            tmp4.length = tmpS.length ∧ cnt4.length = cntS.length ∧
            (∀ k < 256, (cnt4[k]?.getD 0#32).toNat =
              rdxPrefix f n.toNat k + rdxCount f j.toNat k) ∧
            (∀ i < j.toNat, tmp4[rdxPlace f n.toNat i]? = wsS[i]?) ∧
            RadixMem wvec_ptr ws_ptr tmp_ptr cnt_ptr wvec wsS tmp4 cnt4 R m4)
          (fun _ hJ => by
            rw [wp_jump]; refine hJ (0#64, tmpS, cnt3) m3
              ⟨Nat.zero_le _, rfl, hlen3.trans hlen2, fun k hk => ?_,
               fun _ h => absurd h (Nat.not_lt_zero _), rm_of_cnt hm3⟩
            rw [bv64_zero_toNat, rdxCount_zero, Nat.add_zero]; exact hpref3 k hk)
          fun _ ⟨j, tmp4, cnt4⟩ m4 ⟨hj_le4, htmp4, hcnt4, hcnt_eq, hplace, hm4⟩ ih4 => ?_
        rw [Blocks.get_here]; dsimp only
        refine bv_jnz_ult (fun hj_lt4 => ?_) (fun hj_ge4 => ?_)
        · have hj_ws : j.toNat < wsS.length := Nat.lt_of_lt_of_le hj_lt4 hn_wsS
          have hjp1 : (j + 1#64).toNat = j.toNat + 1 := by bv_arith
          refine vrs_load_bkt hm4 hj_ws (hkeys2 j.toNat hj_lt4) hsh64
            fun lit bkt hlit_eq hbkt_eq hbkt_lt => ?_
          have hbkt_len : bkt.toNat < cnt4.length := by pruned_omega
          obtain ⟨_, hp_lt_d, hcnt_next, hplace_next⟩ :=
            rdx_scatter_step32 hj_lt4 hn_wsS (htmp4 ▸ hn_tmpS) hn32 hbkt_lt hbkt_len hbkt_eq
              hcnt_eq hplace
          let p32 := cnt4[bkt.toNat]'hbkt_len
          have hp64 : (p32.setWidth 64).toNat = p32.toNat := bv32_zext64_toNat p32
          refine bv_load_u32 (rm_cnt hm4) hbkt_len <| rdx_zext_32_64 <| rdx_addr_u32 <|
            bv_add_u64 ?_
          refine rdx_trunc_64_32 ?_; dsimp only [Arg.val]
          refine rdx_store_at_u32 (rm_cnt hm4) hbkt_len fun m5 hm5 => ?_
          dsimp only [Arg.val] at hm5; rw [bv_OfNat_eq 64 1, bv32_zext64_add1_trunc32 p32] at hm5
          refine rdx_store_u32_arg (rm_tmp (rm_of_cnt hm5)) (hp64 ▸ hp_lt_d) fun m6 hm6 => ?_
          dsimp only [Arg.val] at hm6; rw [hp64, hlit_eq] at hm6
          rw [wp_let_add_eq]; dsimp only; rw [wp_jump]
          exact ih4 (j + 1#64, tmp4.set p32.toNat (wsS[j.toNat]'hj_ws),
              cnt4.set bkt.toNat (p32 + 1#32)) m6
            (by dsimp only; rw [hjp1]; pruned_omega)
            ⟨by rw [hjp1]; pruned_omega, by rw [List.length_set, htmp4],
             by rw [List.length_set, hcnt4], by rw [hjp1]; exact hcnt_next,
             by rw [hjp1]; exact hplace_next, rm_of_tmp hm6⟩
        · have hjeq4 : j.toNat = n.toNat := Nat.le_antisymm hj_le4 hj_ge4
          -- Loop 5: copy back tmp -> ws
          refine rdx_copy_u32_wp hn_wsS (htmp4 ▸ hn_tmpS) (rm_ws_tmp hm4)
            fun _ ws5 m5 _ hws5 hcp5 hsuf5 hm5 => ?_
          rw [wp_let_add_eq]; dsimp only; rw [wp_jump]
          have hsh_add : (shift + 8#64).toNat = shift.toNat + 8 :=
            bv64_add_off_toNat 8 (by pruned_omega)
          have hpost := rdx_scatter_perm_sorted 0#32 (fun x : BitVec 32 => watchOff wvec x.toNat)
            hn_wsS (htmp4 ▸ hn_tmpS) (fun i j hij hjn => hsrtS i j (Nat.zero_le _) hij hjn)
            (fun i hi => hplace i (hjeq4 ▸ hi))
          have htake5 : ws5.take n.toNat = tmp4.take n.toNat :=
            List.ext_getElem (by simp [hws5, htmp4, hn_wsS, hn_tmpS]) fun k hk1 _ => by
              have hkn : k < n.toNat := by simp [hws5, hn_wsS] at hk1; exact hk1
              have hk := hcp5 k hkn
              rw [List.getElem?_eq_getElem (by pruned_omega),
                List.getElem?_eq_getElem (by pruned_omega), Option.some.injEq] at hk
              simpa only [List.getElem_take] using hk
          have hperm5 : (ws5.take n.toNat).Perm (wsS.take n.toNat) := htake5 ▸ hpost.1
          refine ih (shift + 8#64, ws5, tmp4, cnt4) m5 (by dsimp only; rw [hsh_add]; pruned_omega)
            ⟨by rw [hsh_add]; pruned_omega, by rw [hsh_add]; omega, hws5.trans hwsS_len,
             htmp4.trans htmpS_len, hcnt4.trans hcntS_len, hperm5.trans hpermS,
             fun i j _ hij hjn => ?_, fun i hi => (hsuf5 i hi).trans (hsufS i hi),
             vrs_perm_keys hn_wsS hws5 hperm5 hkeysS, rm_of_ws_tmp hm5⟩
          rw [hsh_add]; unfold wsVal; rw [hcp5 i (Nat.lt_of_le_of_lt hij hjn), hcp5 j hjn]
          exact hpost.2 i j hij hjn
    · dsimp only [lift2, Arg.val] at hzero; rw [Nat.mod_eq_of_lt hsh64] at hzero
      rw [wp_ret]; exact hfin (fun h => h.2 hzero)
  · rw [wp_ret]; exact hfin (fun h => absurd h.1 (Nat.not_lt.mpr hsh_ge))

end LeanQbe.T.Examples.Kissat.Proofs.Watch
