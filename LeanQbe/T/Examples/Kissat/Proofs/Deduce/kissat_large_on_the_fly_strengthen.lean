/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.OtfsLargeHelpers
public import LeanQbe.T.Examples.Kissat.Src.Deduce
import LeanQbe.T.Examples.Kissat.Proofs.Deduce.OtfsLargeLoops2
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Proof of `kissat_large_on_the_fly_strengthen`
(`Proofs.Deduce.kissat_large_on_the_fly_strengthen`)

Small-footprint `FC.Head` WP proof of `kissat_large_on_the_fly_strengthen_body` against
`Spec.Deduce.largeOtfsSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem ot_lt_of_add3 {a k s n : Nat} (hk : k < s) (h : a + 3 + s ≤ n) : a + 3 + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
private theorem ot_add2_lt {a s n : Nat} (h : a + 3 + s ≤ n) : a + 2 < n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) a)
    (Nat.le_add_right _ _)) h
private theorem ot_lt30 {n cap : Nat} (h1 : n ≤ cap) (h2 : cap < 2 * dimacsBound) : n < 2 ^ 30 :=
  Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 (by decide))
private theorem ot_out_ne {c s k q : Nat} (hk : k < 3 + s) (hq : q < c ∨ c + 3 + s ≤ q) :
    c + k ≠ q :=
  hq.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right c k)))
    (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk c)
      (Nat.add_assoc c 3 s ▸ h)))
private theorem ot_ne_ff {x : BitVec 32} (h : x.toNat < 2 ^ 31) : x ≠ 0xFFFFFFFF#32 :=
  fun he => Nat.not_lt.mpr (by decide : 2 ^ 31 ≤ (0xFFFFFFFF#32 : BitVec 32).toNat) (he ▸ h)
private theorem ot_and_c0_zero {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x &&& 0xC0000000#32) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h30 : i < 30
  · rw [(by decide : ∀ j < 30, (0xC0000000#32).getLsbD j = false) i h30, Bool.and_false]
  · rw [show x.getLsbD i = false from Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h30))),
      Bool.false_and]
private theorem ot_addr_u32_add (b : BitVec 64) (c : BitVec 32) (k : Nat) :
    b + (c.setWidth 64 + BitVec.ofNat 64 k) * 4#64 =
      b + BitVec.ofNat 64 (i32.bytes * (c.toNat + k)) := by
  rw [otfs_zext64_ofNat rfl, ← BitVec.ofNat_add]; congr 1
  change BitVec.ofNat 64 (c.toNat + k) * 4#64 = BitVec.ofNat 64 (4 * (c.toNat + k))
  rw [BitVec.ofNat_mul, BitVec.mul_comm]
private theorem ot_addr_cr4 (b : BitVec 64) (c : BitVec 32) :
    b + (c.setWidth 64 + 3#64 + 1#64) * 4#64 =
      b + BitVec.ofNat 64 (i32.bytes * (c.toNat + 4)) := by
  rw [BitVec.add_assoc, show (3#64 : BitVec 64) + 1#64 = BitVec.ofNat 64 4 from rfl,
    ot_addr_u32_add]
private theorem ot_mem_al {H A L F V S W G R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A ⋆ L ⋆ F ⋆ V ⋆ S ⋆ W ⋆ G) ⋆ R) m) :
    (A ⋆ L ⋆ (H ⋆ F ⋆ V ⋆ S ⋆ W ⋆ G ⋆ R)) m := by
  simp only [sep_assoc] at hm ⊢; rw [sep_comm_l H A, sep_comm_l H L] at hm; exact hm
private theorem ot_mem_al_hdr {H A L F V S W G R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ L ⋆ (H ⋆ F ⋆ V ⋆ S ⋆ W ⋆ G ⋆ R)) m) :
    (H ⋆ A ⋆ F ⋆ G ⋆ (L ⋆ V ⋆ S ⋆ W ⋆ R)) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l L H, sep_comm_l A H, sep_comm_l L F, sep_comm_l W G, sep_comm_l S G,
    sep_comm_l V G, sep_comm_l L G] at hm; exact hm
private theorem ot_mem_hdr_a {H A L F V S W G R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A ⋆ F ⋆ G ⋆ (L ⋆ V ⋆ S ⋆ W ⋆ R)) m) :
    (A ⋆ (H ⋆ F ⋆ G ⋆ L ⋆ V ⋆ S ⋆ W ⋆ R)) m := by
  simp only [sep_assoc] at hm ⊢; rw [sep_comm_l H A] at hm; exact hm
private theorem ot_mem_a_full {H A L F V S W G R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (H ⋆ F ⋆ G ⋆ L ⋆ V ⋆ S ⋆ W ⋆ R)) m) :
    (H ⋆ (A ⋆ L ⋆ F ⋆ V ⋆ S ⋆ W ⋆ G) ⋆ R) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l A H, sep_comm_l G L, sep_comm_l F L, sep_comm_l G V, sep_comm_l G S,
    sep_comm_l G W] at hm; exact hm
private theorem ot_mem_fa {H A L F V S W G R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A ⋆ L ⋆ F ⋆ V ⋆ S ⋆ W ⋆ G) ⋆ R) m) :
    (A ⋆ (H ⋆ L ⋆ F ⋆ V ⋆ S ⋆ W ⋆ G ⋆ R)) m := by
  simp only [sep_assoc] at hm ⊢; rw [sep_comm_l H A] at hm; exact hm
private theorem ot_mem_ua {H A L F V S W G R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (H ⋆ L ⋆ F ⋆ V ⋆ S ⋆ W ⋆ G ⋆ R)) m) :
    (H ⋆ (A ⋆ L ⋆ F ⋆ V ⋆ S ⋆ W ⋆ G) ⋆ R) m := by
  simp only [sep_assoc] at hm ⊢; rw [sep_comm_l A H] at hm; exact hm
private theorem ot_ld_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m := head_wp_add rfl rfl (by
  have hsp := bytes_slice hp h.toBytes off 8 ((FullHdr.toBytes_length h).symm ▸ hoff)
    ((FullHdr.toBytes_length h).symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem ot_st_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {v0 v1 : BitVec 64}
    {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v1.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.imm v1) (.var p.fst) k) m := head_wp_add rfl rfl (by
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v1.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm')

/-! ## 1. Tail Composition & Full `kissat_large_on_the_fly_strengthen_wp` -/

private theorem otfsActCnt_eq_zero_add (lvl ar : List (BitVec 32)) (cref : Nat) :
    ∀ m, (∀ k, 2 ≤ k → k < 2 + m →
      (lvl[(ar[cref + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) →
      otfsActCnt lvl ar cref (2 + m) = 0
  | 0, _ => otfsActCnt_two lvl ar cref
  | m + 1, h => by
    have hs := otfsActCnt_succ (lvl := lvl) (arena := ar) (cref := cref) (j := 2 + m)
      (Nat.le_add_right 2 m)
    have hz := h (2 + m) (Nat.le_add_right 2 m) (Nat.lt_succ_self _)
    have ih := otfsActCnt_eq_zero_add lvl ar cref m fun k hk1 hk2 => h k hk1 (Nat.lt_succ_of_lt hk2)
    rw [show 2 + (m + 1) = (2 + m) + 1 from rfl, hs, ih, Nat.zero_add,
      ite_eq_right (by rw [hz]; exact Nat.lt_irrefl 0)]

private theorem otfs_bl_max_pos {lvl ar : List (BitVec 32)} {cref old_sz : Nat}
    {bl_max l1 : BitVec 32} (h4 : 4 ≤ old_sz)
    (hact : 3 ≤ 1 + otfsActCnt lvl ar cref old_sz)
    (hmax : OtfsMaxLvlInv ar lvl cref old_sz bl_max l1) : 0 < bl_max.toNat := by
  rcases Nat.eq_zero_or_pos bl_max.toNat with h0 | hpos
  · have hsub : 2 + (old_sz - 2) = old_sz := Nat.add_sub_of_le (Nat.le_trans (by decide : 2 ≤ 4) h4)
    have hz := otfsActCnt_eq_zero_add lvl ar cref (old_sz - 2) fun k hk1 hk2 =>
      hmax.1 (BitVec.eq_of_toNat_eq h0) k hk1 (hsub ▸ hk2)
    rw [hsub] at hz; rw [hz] at hact; exact absurd hact (by decide)
  · exact hpos

private theorem ot_ok_of_oom {h : FullHdr} {vs : ArrVals} (hok : OtfsLargeOk (h.set_oom 1#64) vs) :
    OtfsLargeOk h vs :=
  { max_vars_lt := hok.max_vars_lt, arena_cap_lt := hok.arena_cap_lt, wcap_lt := hok.wcap_lt,
    cur_vars_le := hok.cur_vars_le, trail_end_le := hok.trail_end_le,
    arena_len_le := hok.arena_len_le, wlen_le := hok.wlen_le, arena_len_arr := hok.arena_len_arr,
    level_len := hok.level_len, flags_len := hok.flags_len, watch_vec_len := hok.watch_vec_len,
    watch_stk_len := hok.watch_stk_len, wsort_len := hok.wsort_len,
    glue_used_len := hok.glue_used_len }

private theorem otfs_shrink_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u old_sz : Nat} {hp pArena pLevel : BitVec 64}
    {h h2_real : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {cref l0 uip bl_max l1 : BitVec 32}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h (h2_real.set_oom 1#64) vs vs2 cref l0 uip)
    (hact_ge : 3 ≤ 1 + otfsActCnt vs.level vs.arena cref.toNat old_sz)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip))
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hmax_inv : OtfsMaxLvlInv vs.arena vs.level cref.toNat old_sz bl_max l1)
    (hex2 : SparseWatchLargePairs0Except h2_real vs2 cref.toNat
      (fun l => l = l0.toNat ∨ l = l1.toNat))
    (har_p : pArena = h2_real.arena) (hlv_p : pLevel = h2_real.level)
    (hm2 : (Eq (h2_real.At hp) ⋆ ArrSet h2_real otfsLargeArrs vs2 ⋆ R) m2)
    (hPost : ∀ (h5 : FullHdr) (fl3 ar4 wstk5 gu3 : List (BitVec 32)) (m5 : Mem 64),
      let vs5 := { vs2 with flags := fl3, arena := ar4, watch_stk := wstk5, glue_used := gu3 }
      OtfsLargeHdrPres h2_real h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur idx_u h5 vs5 →
      SparseWatchLargePairs0 h5 vs5 →
      arenaClauseRefs h5 ar4 = arenaClauseRefs h vs.arena → gu3[23]? = vs2.glue_used[23]? →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb ar4 r = arenaClauseGarb vs.arena r) →
      cref.toNat ∈ arenaClauseRefs h5 ar4 →
      arenaClauseGarb ar4 cref.toNat = false → (∀ l ∈ arenaClauseLits ar4 cref.toNat,
        l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m5 → Q (true, ()) m5) :
    wp Γ Q X (otfsLoop2Ast pArena pLevel (cref.setWidth 64 + 3#64) (BitVec.ofNat 32 old_sz) fun p =>
      otfsHdrShrinkAst hp pArena (cref.setWidth 64 + 3#64) cref (BitVec.ofNat 32 old_sz) p.2.1 uip
        (otfsSwapBpAst pArena (cref.setWidth 64 + 3#64) p.2.2.1
          (otfsLoop4Ast hp pArena (cref.setWidth 64 + 3#64) l0 cref))) m2 := by
  have hbl_pos := otfs_bl_max_pos ctx.h4_old hact_ge hmax_inv
  obtain ⟨j_max, hj2, hj_lt, hl1_eq, hbl_eq, hmax_lt, hmax_le⟩ := hmax_inv.2 hbl_pos
  subst har_p; subst hlv_p; rw [arrSet_unpack_otfsLarge] at hm2
  refine otfs_loop2_wp (h2 := h2_real) (pArena := h2_real.arena) (pLevel := h2_real.level)
    (m := m2) ctx.hok ctx.h3o ctx.h4_old hs01 ctx.hvs2_ar ctx.hlits
    (ctx.hvs2_lvl ▸ ot_mem_al hm2) rfl rfl
    _ fun _ nsz bp bl_v ar_cur origMap m3 hinv hnsz_lt _ hbp2 hbp_inv hm3 => by
    clear hm2
    have hnsz3 : 3 ≤ nsz := hinv.hact ▸ hact_ge
    have hnsz2 : 2 ≤ nsz := Nat.le_trans (by decide : 2 ≤ 3) hnsz3
    refine otfs_hdr_wp hMark ctx rfl (m := m3) hnsz3 hnsz_lt hinv (ot_mem_al_hdr hm3) rfl _
      fun fl3 ar3 gu3 m3' hok3 hw3 hrefs3 hgu3_23 hcref3 hsz3 hng3 har3_l0 hlits3 _ hout3
        hmap3 hm3' => by
        clear hm3
        have hbp_lt : bp < arenaClauseSize ar3 cref.toNat := hsz3.symm ▸ (hbp2 hnsz2).2
        dsimp only
        refine otfs_swap_bp_wp (pArena := h2_real.arena) (m := m3') hok3 hw3 ctx.hoom2 hcref3 hng3
          (hbp2 hnsz2).1 hbp_lt (ot_mem_hdr_a hm3') rfl _
          fun ar4 m4 hok4 hw4 hrefs4 hng4 hperm4 har4_3_s har4_bp_s hout4 hm4 => by
            clear hm3'
            have hcv2 := otfs_hcv ctx.hpr2
            let vs3 := { vs2 with flags := fl3, arena := ar3, glue_used := gu3 }
            obtain ⟨jb, hjb2, hjb_map, hjb_lv, _, hjb_all⟩ := hbp_inv hnsz2
            have hjb_lt : jb < old_sz := hinv.hlt_map jb (List.mem_of_getElem? hjb_map)
            have hj_in : j_max ∈ origMap :=
              hinv.hcov j_max hj2 hj_lt (by rw [← hl1_eq, ← hbl_eq]; exact hbl_pos)
            have hbl_eq' := hl1_eq ▸ hbl_eq
            have hjb_eq_jmax : jb = j_max := by
              rcases Nat.lt_trichotomy jb j_max with hlt | heq | hgt
              · exact absurd (hjb_lv ▸ hmax_lt jb hjb2 hlt)
                  (Nat.not_lt_of_ge (hbl_eq' ▸ (hjb_all j_max hj_in hj2).2 (Nat.le_of_lt hlt)))
              · exact heq
              · exact absurd (hbl_eq' ▸ (hjb_all j_max hj_in hj2).1 hgt)
                  (Nat.not_lt_of_ge (hjb_lv ▸ hmax_le jb (Nat.le_of_lt hgt) hjb_lt))
            rw [hjb_eq_jmax] at hjb_map
            have har3_bp : ar3[cref.toNat + 3 + bp]? = some l1 := by
              rw [hmap3 bp (hbp2 hnsz2).2, hjb_map, Option.getD_some, hl1_eq,
                List.getElem?_eq_getElem (ctx.hok.arena_len_arr.symm ▸ ot_lt_of_add3 hj_lt ctx.h3o),
                Option.getD_some]
            have har4_3 : ar4[cref.toNat + 3]? = some l0 := har4_3_s.trans har3_l0
            have har4_4 : ar4[cref.toNat + 4]? = some l1 := har4_bp_s.trans har3_bp
            have hex4 := otfs_except_arena_upd ctx.hw2 rfl rfl rfl (hrefs4.trans hrefs3)
              ctx.hcref2 ctx.hng2 (fun q hq => by
                rw [ctx.hsz2] at hq
                have hq3 : q < cref.toNat ∨
                    cref.toNat + 3 + arenaClauseSize ar3 cref.toNat ≤ q := hsz3.symm ▸
                  hq.elim Or.inl fun h1 =>
                    Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnsz_lt) _) h1)
                exact (hout4 q hq3).trans (hout3 q hq)) hex2
            obtain ⟨hw4_real, hlp4⟩ := otfs_restore_after_swap_bp rfl hw4
              (fun hdm l hl => hex4 hdm l hl) har4_3 har4_4
            have hm4_full : (Eq (h2_real.At hp) ⋆ ArrSet h2_real otfsLargeArrs
                { vs3 with arena := ar4 } ⋆ R) m4 := by
              rw [arrSet_unpack_otfsLarge]; dsimp only [vs3]; rw [ctx.hvs2_lvl]
              exact ot_mem_a_full hm4
            refine otfs_loop4_wp (hp := hp) (pArena := h2_real.arena)
              (vs4 := { vs3 with arena := ar4 }) (ot_ok_of_oom hok4) hw4_real hlp4
              (by have hr := hrefs4 ▸ hcref3; unfold arenaClauseRefs at hr ⊢; exact hr) hng4
              (by change l0.toNat < 2 * (h2_real.set_oom 1#64).cur_vars.toNat
                  rw [hcv2]; exact hl0_lt)
              (by rw [har4_4, Option.getD_some]
                  change l1.toNat < 2 * (h2_real.set_oom 1#64).cur_vars.toNat
                  rw [hcv2]; exact hl1_lt)
              (fun _ => Or.inl (by rw [har4_3, Option.getD_some])) hm4_full rfl
              fun h5 wstk5 m5 hpr5 hok5 hw5 hlp5 hm5 => by
                let vs5 := { vs2 with flags := fl3, arena := ar4, watch_stk := wstk5,
                                      glue_used := gu3 }
                have hrefs5 : arenaClauseRefs h5 ar4 = arenaClauseRefs h vs.arena :=
                  (show arenaClauseRefs h5 ar4 = arenaClauseRefs (h2_real.set_oom 1#64) ar4 by
                    unfold arenaClauseRefs; rw [otfs_hal hpr5]; rfl).trans
                    ((hrefs4.trans hrefs3).trans ctx.hrefs_v12)
                have hng_oth : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
                    arenaClauseGarb ar4 r = arenaClauseGarb vs.arena r :=
                  otfs_garb_pres_of_out ctx.hw ctx.hcref fun q hq => by
                    have hsz0 : arenaClauseSize vs.arena cref.toNat = old_sz := by
                      rw [← ctx.hsz2]; unfold arenaClauseSize; rw [ctx.hvs2_ar]
                      rw [List.getElem?_set_ne (fun e => by cases Nat.add_left_cancel e),
                        List.getElem?_set_ne (fun e => by cases Nat.add_left_cancel e)]
                    rw [hsz0] at hq
                    have hq3 : q < cref.toNat ∨
                        cref.toNat + 3 + arenaClauseSize ar3 cref.toNat ≤ q := hsz3.symm ▸
                      hq.elim Or.inl fun h1 =>
                        Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnsz_lt) _) h1)
                    refine (hout4 q hq3).trans ((hout3 q hq).trans ?_)
                    have h4le : 4 < 3 + old_sz :=
                      Nat.lt_of_lt_of_le (by decide : 4 < 3 + 4) (Nat.add_le_add_left ctx.h4_old 3)
                    rw [ctx.hvs2_ar, List.getElem?_set_ne (ot_out_ne h4le hq),
                      List.getElem?_set_ne (ot_out_ne (Nat.lt_trans (by decide) h4le) hq)]
                have hok5' := otfsLargeOk_with (vs' := vs5) hok5 (otfsLargeHdrPres_refl h5)
                  hok5.wlen_le hok5.arena_len_arr hok5.level_len hok5.flags_len hok5.watch_vec_len
                  hok5.watch_stk_len hok5.wsort_len hok5.glue_used_len
                exact hPost h5 fl3 ar4 wstk5 gu3 m5 hpr5 hok5' hw5 hlp5 hrefs5 hgu3_23
                  hng_oth (hrefs5 ▸ ctx.hrefs_v12 ▸ hrefs3 ▸ hcref3) hng4
                  (fun l hl => hlits3 l (hperm4.mem_iff.mp hl)) hm5

private theorem otfs_oom_fail_witness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {hp : BitVec 64} {h h1 h_p : FullHdr} {vs vs1 : ArrVals}
    {R : Mem 64 → Prop} {cref l1 : BitVec 32} {wv2 ws2 wso2 : List (BitVec 32)}
    {Q : Post [.bool]} {m_p' : Mem 64}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu_cut : idx_u < cut)
    (hpr_hp : OtfsLargeHdrPres h h_p) (hpr1 : OtfsLargeHdrPres h h1)
    (hpr_p : OtfsLargeHdrPres h1 h_p) (hoom_p : h_p.oom = h1.oom)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h1 vs1) (hlp1 : SparseWatchLargePairs0 h1 vs1)
    (hwl2 : h_p.wlen.toNat ≤ h_p.wcap.toNat) (hwv2 : wv2.length = 4 * h1.max_vars.toNat)
    (hws2 : ws2.length = h1.wcap.toNat) (hwso2 : wso2.length = 2 * h1.max_vars.toNat)
    (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat) (hvs1_ar : vs1.arena = vs.arena)
    (hlay2_p : WatchStackLayout h_p wv2 ws2)
    (hokF_p : false = false → l1.toNat < 2 * h1.cur_vars.toNat →
      watchSize wv2 l1.toNat = watchSize vs1.watch_vec l1.toNat ∧
      ∀ k < watchSize vs1.watch_vec l1.toNat,
        ws2[watchOff wv2 l1.toNat + k]? = vs1.watch_stk[watchOff vs1.watch_vec l1.toNat + k]?)
    (hoth_p : ∀ l < 2 * h1.cur_vars.toNat, l ≠ l1.toNat →
      watchSize wv2 l = watchSize vs1.watch_vec l ∧
      ∀ k < watchSize vs1.watch_vec l,
        ws2[watchOff wv2 l + k]? = vs1.watch_stk[watchOff vs1.watch_vec l + k]?)
    (hm_p' : (Eq ((h_p.set_oom 1#64).At hp) ⋆ ArrSet (h_p.set_oom 1#64) otfsLargeArrs
      { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 } ⋆ R) m_p')
    (hPost_h : OtfsPostH F0 F_cur idx_u hp h vs R cref Q) : Q (false, ()) m_p' := by
  have hslices_f : ∀ l < 2 * h1.cur_vars.toNat,
      watchSize wv2 l = watchSize vs1.watch_vec l ∧
      ∀ k < watchSize vs1.watch_vec l,
        ws2[watchOff wv2 l + k]? = vs1.watch_stk[watchOff vs1.watch_vec l + k]? := fun l hl => by
    by_cases hll : l = l1.toNat
    · subst hll; exact hokF_p rfl (otfs_hcv hpr1 ▸ hl1_lt)
    · exact hoth_p l hl hll
  have hmw_f := sparseWatchesInv_of_defrag (hvs1_ar ▸ hw1.watches) (h' := h_p)
    (congrArg DeduceStaticHdr.cur_vars hpr_p.static)
    (congrArg DeduceStaticHdr.arena_len hpr_p.static) hlay2_p hslices_f hoom_p
  have hlp_f : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 h_p { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 } :=
    fun _ hdm l hl => by
      have hcv_p : h_p.cur_vars = h1.cur_vars := congrArg DeduceStaticHdr.cur_vars hpr_p.static
      have hal_p : h_p.arena_len = h1.arena_len := congrArg DeduceStaticHdr.arena_len hpr_p.static
      have hdm_p : h_p.dense_mode = h1.dense_mode :=
        congrArg DeduceStaticHdr.dense_mode hpr_p.static
      have hp_ := hlp1 (hdm_p ▸ hdm) l (hcv_p ▸ hl)
      rw [(hslices_f l (hcv_p ▸ hl)).1, arenaWatchLargePairs_congr_slice
        (w1 := ws2) (w2 := vs1.watch_stk) (p1 := watchOff wv2 l)
        (p2 := watchOff vs1.watch_vec l) (rem := watchSize vs1.watch_vec l)
        (hslices_f l (hcv_p ▸ hl)).2]
      exact ⟨hp_.1, fun pr hmem => ⟨hcv_p ▸ (hp_.2 pr hmem).1,
        by have hr := (hp_.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢
           rw [← hal_p, hvs1_ar] at hr; exact hr,
        fun hoom hng => hvs1_ar ▸ (hp_.2 pr hmem).2.2 hoom (hvs1_ar ▸ hng)⟩⟩
  exact otfs_oom_post hok hw hiu_cut hpr_hp hwl2 (otfs_hmv hpr1 ▸ hwv2)
    (otfs_hwc hpr1 ▸ hws2) (otfs_hmv hpr1 ▸ hwso2) hmw_f hlp_f hm_p' hPost_h

private theorem otfs_after_push_swap01 {F0 : CNF Nat} {F_cur : List (List Nat)} {cut j_max : Nat}
    {h h1 : FullHdr} {vs : ArrVals} {cref l0 l1 uip : BitVec 32}
    {wlen2 wus2 : BitVec 64} {wv1 ws1 wso1 wv2 ws2 wso2 : List (BitVec 32)}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hpr1 : OtfsLargeHdrPres h h1)
    (hok1 : OtfsLargeOk h1 { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 })
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h1
      { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 })
    (hlp1 : SparseWatchLargePairs0 h1
      { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 })
    (hj2 : 2 ≤ j_max) (hj_lt : j_max < arenaClauseSize vs.arena cref.toNat)
    (hl1_eq : l1 = vs.arena[cref.toNat + 3 + j_max]?.getD 0#32)
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip))
    (hpost_p : PushWatchPost h1 wv1 ws1 l1 (l0 &&& pwLitMask) cref 2#32
      true wlen2 wv2 ws2 wso2) :
    let vs1 := { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
    let h_p := (h1.set_wlen wlen2).set_wusable wus2
    let vs_p := { vs1 with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
    let ar1 := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip
    let vs_sw := { vs_p with arena := ar1 }
    WatchStackLayout h_p wv2 ws2 ∧ h_p.dense_mode = 0#64 ∧
    OtfsLargeOk h_p vs_sw ∧ OtfsLargeOk (h_p.set_oom 1#64) vs_p ∧
    DeduceCutCoreInvW F0 F_cur cut (h_p.set_oom 1#64) vs_sw ∧
    arenaClauseRefs (h_p.set_oom 1#64) vs_sw.arena =
      arenaClauseRefs (h_p.set_oom 1#64) vs_p.arena ∧
    arenaClauseGarb vs_sw.arena cref.toNat = false ∧
    SparseWatchLargePairs0Except h_p vs_sw cref.toNat
      (fun l => l = l0.toNat ∨ l = l1.toNat ∨ l = uip.toNat) := by
  intro vs1 h_p vs_p ar1 vs_sw
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have hcv1 := otfs_hcv hpr1
  have hcref1 : cref.toNat ∈ arenaClauseRefs h1 vs1.arena := by
    unfold arenaClauseRefs; rw [otfs_hal hpr1]; exact hcref
  obtain ⟨hwl2, hwv2, hws2, hwso2, hlay2, hoth_p, hokT_p, _⟩ := hpost_p
  have hpr_p := otfsLargeHdr_set_wlen_wusable h1 wlen2 wus2
  have hlay2_p : WatchStackLayout h_p wv2 ws2 :=
    ⟨hlay2.bounds, hlay2.pos_off, hlay2.disjoint, hlay2.no_sentinel⟩
  obtain ⟨_, _, hsz_p, hpref_p, hw0_p, hw1_p⟩ := hokT_p rfl
  have hl0_mask_lt : (l0 &&& pwLitMask).toNat < 2 * h1.cur_vars.toNat := by
    have hle : (l0 &&& pwLitMask).toNat ≤ l0.toNat := by
      rw [pwLitMask, BitVec.toNat_and,
        show (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_le _ _
    exact Nat.lt_of_le_of_lt hle (hcv1.symm ▸ hl0_lt)
  have hcr_lt31 : cref.toNat < 2 ^ 31 :=
    Nat.lt_trans (ot_lt30 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hwf.1)
      hok.arena_len_le) hok.arena_cap_lt) (by decide)
  obtain ⟨_, _, hnot_in⟩ := otfs_l1_not_watched hok1 hw1 hlp1 hcref1 hng
    hj2 hj_lt hl1_eq (hcv1.symm ▸ hl1_lt) hs01
  have hok_p := otfsLargeOk_with (vs' := vs_p) hok1 hpr_p hwl2
    hok1.arena_len_arr hok1.level_len hok1.flags_len hwv2 hws2 hwso2
  have hpairs_p := otfs_except_of_push_large (wso' := wso2) hw1.watches hlp1
    (congrArg DeduceStaticHdr.cur_vars hpr_p.static)
    (congrArg DeduceStaticHdr.arena_len hpr_p.static)
    (congrArg DeduceStaticHdr.dense_mode hpr_p.static)
    (hcv1.symm ▸ hl1_lt) hcref1 hl0_mask_lt ((bv32_lt_highbit_iff cref).mp hcr_lt31) hs01
    hnot_in hoth_p hsz_p hpref_p hw0_p (hw1_p rfl)
  let h_p_mid := h_p.set_oom 1#64
  have hpr_pmid := otfsLargeHdr_set_oom h_p 1#64
  have hcv_p1 : h_p_mid.cur_vars = h1.cur_vars := congrArg DeduceStaticHdr.cur_vars hpr_p.static
  have hal_p1 : h_p_mid.arena_len = h1.arena_len := congrArg DeduceStaticHdr.arena_len hpr_p.static
  have hmw_pmid : SparseWatchesInv F_cur h_p_mid vs_p.arena vs_p.watch_vec vs_p.watch_stk :=
    { bounds := hlay2_p.bounds, pos_off := hlay2_p.pos_off,
      disjoint := hlay2_p.disjoint, no_sentinel := hlay2_p.no_sentinel,
      slices := fun l hl => by
        rw [hcv_p1] at hl
        have hrefs_p1 : ∀ r ∈ arenaClauseRefs h1 vs_p.arena,
            r ∈ arenaClauseRefs h_p_mid vs_p.arena := fun r hr => by
          unfold arenaClauseRefs at hr ⊢; rwa [hal_p1]
        by_cases hle : l = l1.toNat
        · subst hle; rw [hsz_p]
          exact sparseWatchSliceOk_append_large
            (sparseWatchSliceOk_reloc (by rw [hcv_p1]; exact Nat.le_refl _)
              hrefs_p1 hpref_p (hw1.watches.slices l1.toNat hl))
            hw0_p (hw1_p rfl) (by simpa [pwLitMask, pwBinFlag] using bv32_and_litmask_pwBin l0)
            hcr_lt31 (hrefs_p1 _ hcref1)
        · obtain ⟨hsz', hk'⟩ := hoth_p l hl hle; rw [hsz']
          exact sparseWatchSliceOk_reloc (by rw [hcv_p1]; exact Nat.le_refl _) hrefs_p1 hk'
            (hw1.watches.slices l hl)
      srch_ok := by unfold arenaClauseRefs; rw [hal_p1]; exact hw1.watches.srch_ok
      large_pairs_ok := fun l hl => by
        rw [hcv_p1] at hl
        by_cases hle : l = l1.toNat
        · subst hle
          have hpre_s := sparseWatchSliceOk_reloc (Nat.le_refl _)
            (fun _ h0 => h0) hpref_p (hw1.watches.slices l1.toNat hl)
          have hb0 : (l0 &&& pwLitMask &&& 0x80000000#32) = 0#32 := by
            simpa [pwLitMask, pwBinFlag] using bv32_and_litmask_pwBin l0
          dsimp only [vs_p]
          rw [hsz_p, show (2#32 : BitVec 32).toNat = 2 from rfl,
            arenaWatchLargePairs_append_large hpre_s hw0_p (hw1_p rfl) hb0,
            arenaWatchLargePairs_congr_slice hpref_p]
          have hprev := hw1.watches.large_pairs_ok l1.toNat hl
          refine ⟨?_, fun pr hmem => ?_⟩
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hprev.1, by simp, fun x hx y hy heq => ?_⟩
            simp only [List.mem_singleton] at hy
            obtain ⟨pr, hpr_mem, hpr_eq⟩ := List.mem_map.mp hx
            exact hnot_in pr hpr_mem (hpr_eq.trans (heq.trans hy))
          · rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hmem | rfl
            · have hp := hprev.2 pr hmem
              exact ⟨hcv_p1 ▸ hp.1, by unfold arenaClauseRefs; rw [hal_p1]; exact hp.2.1,
                fun ho => absurd (show (1#64 : BitVec 64) = 0#64 from ho) (by decide)⟩
            · exact ⟨hcv_p1 ▸ hl0_mask_lt, by unfold arenaClauseRefs; rw [hal_p1]; exact hcref1,
                fun ho => absurd (show (1#64 : BitVec 64) = 0#64 from ho) (by decide)⟩
        · obtain ⟨hsz', hk'⟩ := hoth_p l hl hle
          dsimp only [vs_p]; rw [hsz', arenaWatchLargePairs_congr_slice hk']
          have hprev := hw1.watches.large_pairs_ok l hl
          exact ⟨hprev.1, fun pr hmem => let hp := hprev.2 pr hmem; ⟨hcv_p1 ▸ hp.1,
            by unfold arenaClauseRefs; rw [hal_p1]; exact hp.2.1,
            fun ho => absurd (show (1#64 : BitVec 64) = 0#64 from ho) (by decide)⟩⟩ }
  have hok_p_mid := otfsLargeOk_with (vs' := vs_p) hok_p hpr_pmid hok_p.wlen_le hok_p.arena_len_arr
    hok_p.level_len hok_p.flags_len hok_p.watch_vec_len hok_p.watch_stk_len hok_p.wsort_len
  have hw_p_mid := otfs_cutCore_watches (wso' := wso2) hw1
    (otfsLargeHdrPres_trans hpr_p hpr_pmid) hmw_pmid
  have hcref_pm : cref.toNat ∈ arenaClauseRefs h_p_mid vs_p.arena := by
    unfold arenaClauseRefs; rw [hal_p1]; exact hcref1
  obtain ⟨hw_sw_mid, _, hrefs_sw, _, hng_sw, _, _, _⟩ :=
    otfs_large_swap01 hok_p_mid hw_p_mid
      (show (1#64 : BitVec 64) ≠ 0#64 from by decide) hcref_pm hng hs01
  have hok_sw : OtfsLargeOk h_p vs_sw := otfsLargeOk_with (vs' := vs_sw) hok_p
    (otfsLargeHdrPres_refl h_p) hok_p.wlen_le
    (List.length_set.trans (List.length_set.trans hok_p.arena_len_arr))
    hok_p.level_len hok_p.flags_len hok_p.watch_vec_len hok_p.watch_stk_len hok_p.wsort_len
  have h4lt : 4 < 3 + arenaClauseSize vs.arena cref.toNat :=
    Nat.lt_of_lt_of_le (by decide : 4 < 3 + 3) (Nat.add_le_add_left hwf.2.1 3)
  have hpairs_sw := otfs_except_arena_upd hw_p_mid rfl rfl rfl hrefs_sw
    (by change cref.toNat ∈ arenaClauseRefs h_p vs_p.arena
        unfold arenaClauseRefs; rw [otfs_hal hpr_p]; exact hcref1) hng
    (fun q hq => by
      dsimp only [vs_sw, ar1, vs_p, vs1] at hq ⊢
      rw [List.getElem?_set_ne (ot_out_ne h4lt hq),
        List.getElem?_set_ne (ot_out_ne (Nat.lt_trans (by decide) h4lt) hq)]) hpairs_p
  exact ⟨hlay2_p, hw_p_mid.dense_zero, hok_sw, hok_p_mid, hw_sw_mid, hrefs_sw, hng_sw, hpairs_sw⟩

private theorem otfs_after_unwatch_ctx {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {h h_p : FullHdr} {vs : ArrVals} {cref l0 l1 uip : BitVec 32}
    {wv2 ws2 wso2 wv2' ws2' : List (BitVec 32)} {wus2' : BitVec 64}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat) (hiu_cut : idx_u < cut)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlu_eq : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hent_orig : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((arenaClauseLits vs.arena cref.toNat).filter fun l => decide (l ≠ uip.toNat ∧
        (0 < (vs.level[l / 2]?.getD 0#32).toNat ∨ l = (vs.arena[cref.toNat + 3]?.getD 0#32).toNat ∨
          l = (vs.arena[cref.toNat + 4]?.getD 0#32).toNat)))))
    (h3o : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ h.arena_cap.toNat)
    (h4_old : 4 ≤ arenaClauseSize vs.arena cref.toNat)
    (hlits : ∀ j < arenaClauseSize vs.arena cref.toNat,
      (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hpr_hp : OtfsLargeHdrPres h h_p) (hlay2_p : WatchStackLayout h_p wv2 ws2)
    (hdm_p0 : h_p.dense_mode = 0#64)
    (hok_p_mid : OtfsLargeOk (h_p.set_oom 1#64)
      { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 })
    (hw_sw_mid : DeduceCutCoreInvW F0 F_cur cut (h_p.set_oom 1#64)
      { vs with arena := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip,
                watch_vec := wv2, watch_stk := ws2, wsort := wso2 })
    (hrefs_sw : arenaClauseRefs (h_p.set_oom 1#64)
        ((vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip) =
      arenaClauseRefs (h_p.set_oom 1#64) vs.arena)
    (hng_sw : arenaClauseGarb ((vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip)
      cref.toNat = false)
    (hpairs_sw : SparseWatchLargePairs0Except h_p
      { vs with arena := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip,
                watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
      cref.toNat (fun l => l = l0.toNat ∨ l = l1.toNat ∨ l = uip.toNat))
    (hwv2' : wv2'.length = 4 * h_p.max_vars.toNat) (hws2' : ws2'.length = h_p.wcap.toNat)
    (hmw_u : ∀ (Fc : List (List Nat)) (ar : List (BitVec 32)),
      SparseWatchSlicesInv Fc h_p ar wv2 ws2 →
      SparseWatchSlicesInv Fc (h_p.set_wusable wus2') ar wv2' ws2')
    (hsub_u : h_p.dense_mode = 0#64 → ∀ (Fc : List (List Nat)) (ar : List (BitVec 32)),
      h_p.arena_len.toNat < 2 ^ 30 → SparseWatchSlicesInv Fc h_p ar wv2 ws2 →
      ∀ l < 2 * h_p.cur_vars.toNat,
        (arenaWatchLargePairs ws2' (watchOff wv2' l) (watchSize wv2' l)).Sublist
          (arenaWatchLargePairs ws2 (watchOff wv2 l) (watchSize wv2 l)))
    (hne_u : uip.toNat < 2 * h_p.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
      h_p.dense_mode = 0#64 → ∀ (Fc : List (List Nat)) (ar : List (BitVec 32)),
      h_p.arena_len.toNat < 2 ^ 30 → SparseWatchSlicesInv Fc h_p ar wv2 ws2 →
      ((arenaWatchLargePairs ws2 (watchOff wv2 uip.toNat)
        (watchSize wv2 uip.toNat)).map (·.2.toNat)).Nodup →
      ∀ pr ∈ arenaWatchLargePairs ws2' (watchOff wv2' uip.toNat) (watchSize wv2' uip.toNat),
        pr.2 ≠ cref) :
    let h2_real := h_p.set_wusable wus2'
    let vs2 := { vs with arena := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip,
                         watch_vec := wv2', watch_stk := ws2', wsort := wso2 }
    OtfsTailCtx F0 F_cur cut idx_u (arenaClauseSize vs.arena cref.toNat)
      h (h2_real.set_oom 1#64) vs vs2 cref l0 uip ∧
    SparseWatchLargePairs0Except h2_real vs2 cref.toNat
      (fun l => l = l0.toNat ∨ l = l1.toNat) := by
  intro h2_real vs2
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have hpr_pmid := otfsLargeHdr_set_oom h_p 1#64
  have hpr_u := otfsLargeHdr_set_wusable h_p wus2'
  let h_p_mid := h_p.set_oom 1#64
  let h2_mid := h2_real.set_oom 1#64
  have hal_hp30 : h_p.arena_len.toNat < 2 ^ 30 :=
    otfs_hal hpr_hp ▸ ot_lt30 hok.arena_len_le hok.arena_cap_lt
  have hpr_mid_u : OtfsLargeHdrPres h_p_mid h2_mid := otfsLargeHdr_set_wusable h_p_mid wus2'
  have hpr2 := otfsLargeHdrPres_trans (otfsLargeHdrPres_trans hpr_hp hpr_pmid) hpr_mid_u
  have hok2_mid := otfsLargeOk_with (vs' := vs2) hok_p_mid hpr_mid_u hok_p_mid.wlen_le
    (List.length_set.trans (List.length_set.trans hok_p_mid.arena_len_arr))
    hok_p_mid.level_len hok_p_mid.flags_len hwv2' hws2' hok_p_mid.wsort_len
  let ar1 := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip
  have hsw_slices : SparseWatchSlicesInv F_cur h_p ar1 wv2 ws2 :=
    { bounds := hlay2_p.bounds, pos_off := hlay2_p.pos_off,
      disjoint := hlay2_p.disjoint, no_sentinel := hlay2_p.no_sentinel,
      slices := fun l hl => sparseWatchSliceOk_mono (h := h_p_mid) (h' := h_p) (Nat.le_refl _)
        (fun _ hr => hr) (fun _ _ _ => rfl) (hw_sw_mid.watches.slices l hl) }
  have hmw_u_real := hmw_u F_cur ar1 hsw_slices
  have hsub_u_r := hsub_u hdm_p0 F_cur ar1 hal_hp30 hsw_slices
  have hmw2_mid : SparseWatchesInv F_cur h2_mid vs2.arena vs2.watch_vec vs2.watch_stk :=
    { bounds := hmw_u_real.bounds, pos_off := hmw_u_real.pos_off,
      disjoint := hmw_u_real.disjoint, no_sentinel := hmw_u_real.no_sentinel,
      slices := fun l hl => sparseWatchSliceOk_mono (h := h2_real) (h' := h2_mid) (Nat.le_refl _)
        (fun _ hr => hr) (fun _ _ _ => rfl) (hmw_u_real.slices l hl),
      srch_ok := hw_sw_mid.watches.srch_ok,
      large_pairs_ok := fun l hl => ⟨List.Sublist.nodup ((hsub_u_r l hl).map _)
        (hpairs_sw hdm_p0 l hl).1, fun pr hmem =>
          let hp_sw := (hpairs_sw hdm_p0 l hl).2 pr ((hsub_u_r l hl).subset hmem)
          ⟨hp_sw.1, hp_sw.2.1,
            fun ho => absurd (show (1#64 : BitVec 64) = 0#64 from ho) (by decide)⟩⟩ }
  have hw2_mid := otfs_cutCore_watches (wso' := wso2) hw_sw_mid hpr_mid_u hmw2_mid
  have hcr_30 : (cref &&& 0xC0000000#32) = 0#32 :=
    ot_and_c0_zero (ot_lt30 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hwf.1)
      hok.arena_len_le) hok.arena_cap_lt)
  have hne_u_r := hne_u (otfs_hcv hpr_hp ▸ huip_lt) hcr_30 hdm_p0 F_cur ar1 hal_hp30 hsw_slices
    (hpairs_sw hdm_p0 uip.toNat (otfs_hcv hpr_hp ▸ huip_lt)).1
  have hex2 := otfs_except_unwatch_uip (wso' := wso2) hpairs_sw
    (otfs_hcv hpr_u) (otfs_hal hpr_u) rfl hsub_u_r hne_u_r
  have hrefs_v12 : arenaClauseRefs h2_mid vs2.arena = arenaClauseRefs h vs.arena := by
    have ht := hrefs_sw; unfold arenaClauseRefs at ht ⊢
    rw [show h2_mid.arena_len = h_p_mid.arena_len from rfl, ht]
    change arenaScanRefs vs.arena h_p.arena_len.toNat 0 h_p.arena_len.toNat = _
    rw [otfs_hal hpr_hp]
  have hsz2 : arenaClauseSize vs2.arena cref.toNat = arenaClauseSize vs.arena cref.toNat := by
    unfold arenaClauseSize; dsimp only [vs2]
    rw [List.getElem?_set_ne (fun e => by cases Nat.add_left_cancel e),
      List.getElem?_set_ne (fun e => by cases Nat.add_left_cancel e)]
  exact ⟨⟨hok, hw, hok2_mid, hw2_mid, show (1#64 : BitVec 64) ≠ 0#64 from by decide,
    hpr2, hrefs_v12,
    rfl, rfl, rfl, rfl, hcref, hng, hrefs_v12 ▸ hcref, hng_sw, hsz2, hiu_cut,
    Nat.lt_of_lt_of_le hiu_cut hw.cut_le, ht_u, hr_u, hlu_eq, hent_orig, h3o, h4_old,
    huip_lt, hlits⟩, hex2⟩

public theorem kissat_large_on_the_fly_strengthen_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    ∀ a m Q X, largeOtfsSpec a m Q X → Func.wp Γ kissat_large_on_the_fly_strengthen_body a m Q X
    := by
  rintro ⟨hp, cref, uip, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, idx_u, h, vs, R, hok, hw, hlp, hcref, hng,
    huip_lt, hiu_cut, ht_u, hr_u, hlu_eq, hent_orig, hm, hPost⟩
  have hiu_te := Nat.lt_of_lt_of_le hiu_cut hw.cut_le
  let hPost_h : OtfsPostH F0 F_cur idx_u hp h vs R cref Q :=
    fun ok h' fl' ar' wv' ws' wso' m' h1 h2 h3 hlp' h4 hng_oth h5 hm' =>
      hPost ok h' fl' ar' wv' ws' wso' vs.glue_used m' h1 h2 h3 h4 rfl (hlp' hlp) hng_oth h5 hm'
  have hret_false_id := otfs_ret_false_id hok hw hiu_cut hm hPost_h
  let old_sz := arenaClauseSize vs.arena cref.toNat
  obtain ⟨h3o, hlits_all⟩ := otfs_lits_all_ok hok hw hcref hng
  have hwf := hw.arena.refs_wf cref.toNat hcref; have h3_old : 3 ≤ old_sz := hwf.2.1
  have hcr2_lt : cref.toNat + 2 < vs.arena.length := hok.arena_len_arr.symm ▸ ot_add2_lt h3o
  have hcr3_lt : cref.toNat + 3 < vs.arena.length :=
    hok.arena_len_arr.symm ▸ ot_lt_of_add3 (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3_old) h3o
  have hcr4_lt : cref.toNat + 4 < vs.arena.length :=
    hok.arena_len_arr.symm ▸ ot_lt_of_add3 (Nat.lt_of_lt_of_le (by decide : 1 < 3) h3_old) h3o
  have huip_ne : uip ≠ 0xFFFFFFFF#32 := ot_ne_ff (Nat.lt_of_lt_of_le huip_lt
    (Nat.le_trans (Nat.mul_le_mul_left 2 hok.cur_vars_le)
      (Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hok.max_vars_lt (by decide))
        (by decide)))))
  have hm_u := arrSet_unpack_otfsLarge h vs ▸ hm
  have hm_h : (Eq (h.At hp) ⋆ (ArrSet h otfsLargeArrs vs ⋆ R)) m := by
    simpa only [sep_assoc] using hm
  have hm_a := ot_mem_fa hm_u
  change wp Γ Q X (@kissat_large_on_the_fly_strengthen_body Val Cont (hp, cref, uip, ())) m
  dsimp only [kissat_large_on_the_fly_strengthen_body]
  refine ot_ld_hdr (by decide) (FullHdr.slice_arena h) hm_h <|
    ot_ld_hdr (by decide) (FullHdr.slice_level h) hm_h <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ot_addr_u32_add h.arena cref 3) hcr3_lt hm_a <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ot_addr_cr4 h.arena cref) hcr4_lt hm_a <|
    wp_join_state1 (t := i32) (fun l0 : BitVec 32 => l0) (fun l0 m1 => m1 = m ∧
      ((l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
       (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip)))
      ?_ ?_
  · intro _ l0 m1 ⟨hm1, hs01⟩; subst hm1
    have hl0_bd := hs01.elim
      (fun h0 => h0.1 ▸ hlits_all 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3_old))
      (fun h0 => h0.1 ▸ hlits_all 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) h3_old))
    have hold_eq : vs.arena[cref.toNat + 2]'hcr2_lt = BitVec.ofNat 32 old_sz := by
      have hget : vs.arena[cref.toNat + 2]'hcr2_lt = vs.arena[cref.toNat + 2]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
      rw [hget]; change vs.arena[cref.toNat + 2]?.getD 0#32 =
        BitVec.ofNat 32 (vs.arena[cref.toNat + 2]?.getD 0#32).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [Blocks.get_here]
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) (ot_addr_u32_add h.arena cref 2) hcr2_lt hm_a ?_
    rw [hold_eq]
    refine otfs_loop1_wp hok h3o h3_old (fun j hj => (hlits_all j hj).1) (ot_mem_al hm_u) _
      fun nsz_p1 _ h3_p1 => head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
        (fun _ => head_wp_ret rfl hret_false_id) fun hge => by
        have hact_ge := h3_p1 (Nat.le_of_not_lt (of_decide_eq_false hge))
        have h2act : 2 ≤ otfsActCnt vs.level vs.arena cref.toNat old_sz :=
          Nat.le_of_add_le_add_left (a := 1) hact_ge
        have h4_old : 4 ≤ old_sz := Nat.add_le_of_le_sub' (Nat.le_trans (by decide : 2 ≤ 3) h3_old)
          (Nat.le_trans h2act (otfsActCnt_le vs.level vs.arena cref.toNat old_sz))
        refine otfs_maxlvl_wp (m := m1) hok h3o h3_old huip_lt huip_ne hlits_all
          (ot_mem_al hm_u) _ fun _ bl_max l1 hl1_lt _ hmax_inv => by
          obtain ⟨j_max, hj2, hj_lt, hl1_eq, _, _, _⟩ :=
            hmax_inv.2 (otfs_bl_max_pos h4_old hact_ge hmax_inv)
          refine otfs_wstack_ensure2_wp hDefrag hok hw hiu_cut hm hPost_h _
            fun h1 wv1 ws1 wso1 m1 hpr1 hok1 hw1 hlp1_imp hm1 => by
            clear hm hm_u hm_h hm_a hret_false_id
            have hlp1 := hlp1_imp hlp
            let vs1 := { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
            have hm1_c : (Eq (h1.At hp) ⋆ ArrSet h1 defragArrs vs1 ⋆
                (ArrSet h1 (otfsLargeArrs.filter (· ∉ defragArrs)) vs1 ⋆ R)) m1 := by
              rw [arrSet_carve_sub otfsLargeArrs_nodup defragArrs_sub_otfsLarge
                defragArrs_nodup] at hm1
              simpa only [sep_assoc] using hm1
            have hcref_ne : cref ≠ 0xFFFFFFFF#32 := ot_ne_ff (Nat.lt_trans
              (ot_lt30 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hwf.1) hok.arena_len_le)
                hok.arena_cap_lt) (by decide))
            refine head_wp_and rfl rfl <| head_wp_call rfl <| hPush _ _ _ _
              ⟨h1, vs1, ArrSet h1 (otfsLargeArrs.filter (· ∉ defragArrs)) vs1 ⋆ R,
                hok1.max_vars_lt, hok1.wcap_lt, hok1.cur_vars_le, hok1.wlen_le,
                hok1.watch_vec_len, hok1.watch_stk_len, hok1.wsort_len,
                toWatchStackLayout hw1.watches, fun hc => absurd hc (by decide),
                fun _ => ⟨fun hc => by
                  have h := congrArg (fun v : BitVec 32 => v.getLsbD 31) hc; simp at h,
                  fun hc => absurd hc hcref_ne⟩, hm1_c, ?_⟩
            intro ok_p wlen2 wus2 wv2 ws2 wso2 m_p h_p vs_p hpost_p hm_p
            clear hm1 hm1_c
            have hpr_p := otfsLargeHdr_set_wlen_wusable h1 wlen2 wus2
            have hpr_hp := otfsLargeHdrPres_trans hpr1 hpr_p
            have hm_p' : (Eq (h_p.At hp) ⋆ ArrSet h_p otfsLargeArrs vs_p ⋆ R) m_p :=
              otfs_arrSet_lift (h1 := h1) (h2 := h_p) (vs1 := vs1) (vs2 := vs_p)
                defragArrs_sub_otfsLarge defragArrs_nodup hpr_p.cfg
                (fun a _ ha => by rcases a with _ | _ | _ | _ <;>
                  first | rfl | exact absurd (by decide) ha) (by rw [sep_assoc]; exact hm_p)
            clear hm_p
            refine head_wp_jnz rfl (fun hokt => ?_) (fun hokf => ?_)
            · have hokt' : ok_p = true := hokt; subst hokt'
              obtain ⟨hlay2_p, hdm_p0, hok_sw, hok_p_mid, hw_sw_mid,
                  hrefs_sw, hng_sw, hpairs_sw⟩ :=
                otfs_after_push_swap01 (wus2 := wus2) hok hw hcref hng hpr1
                  hok1 hw1 hlp1 hj2 hj_lt hl1_eq hl0_bd.1 hl1_lt hs01 hpost_p
              let vs_sw := { vs_p with
                arena := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip }
              have har_p_ptr := otfs_har hpr_hp
              have hm_pa := ot_mem_fa (har_p_ptr ▸ arrSet_unpack_otfsLarge h_p vs_p ▸ hm_p')
              refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                wp_store_array (t := i32) (by decide) (ot_addr_u32_add h.arena cref 3) hcr3_lt
                  hm_pa fun m_s1 hm_s1 =>
                head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                wp_store_array (t := i32) (by decide) (ot_addr_cr4 h.arena cref)
                  (List.length_set.symm ▸ hcr4_lt) hm_s1 fun m_s2 hm_s2 => ?_
              have hm_sw : (Eq (h_p.At hp) ⋆ ArrSet h_p unwatchArrs vs_sw ⋆
                  (ArrSet h_p (otfsLargeArrs.filter (· ∉ unwatchArrs)) vs_sw ⋆ R)) m_s2 := by
                have hfull : (Eq (h_p.At hp) ⋆ ArrSet h_p otfsLargeArrs vs_sw ⋆ R) m_s2 := by
                  rw [arrSet_unpack_otfsLarge, har_p_ptr]; exact ot_mem_ua hm_s2
                rw [arrSet_carve_sub otfsLargeArrs_nodup unwatchArrs_sub_otfsLarge
                  unwatchArrs_nodup] at hfull
                simpa only [sep_assoc] using hfull
              refine head_wp_call rfl <| hUnw _ _ _ _
                ⟨h_p, vs_sw, ArrSet h_p (otfsLargeArrs.filter (· ∉ unwatchArrs)) vs_sw ⋆ R,
                  hok_sw.max_vars_lt, hok_sw.wcap_lt, hok_sw.cur_vars_le, hok_sw.wlen_le,
                  hok_sw.watch_vec_len, hok_sw.watch_stk_len, hlay2_p, hdm_p0, hm_sw, ?_⟩
              intro wus2' wv2' ws2' m2 h2_real vs2 hwv2' hws2' _ hmw_u hsub_u hne_u hm2
              clear hm_p' hm_pa hm_s1 hm_s2 hm_sw
              have hpr_u := otfsLargeHdr_set_wusable h_p wus2'
              have hpr2_real := otfsLargeHdrPres_trans hpr_hp hpr_u
              have hm2' : (Eq (h2_real.At hp) ⋆ ArrSet h2_real otfsLargeArrs vs2 ⋆ R) m2 :=
                otfs_arrSet_lift (h1 := h_p) (h2 := h2_real) (vs1 := vs_sw) (vs2 := vs2)
                  unwatchArrs_sub_otfsLarge unwatchArrs_nodup hpr_u.cfg
                  (fun a _ ha => by rcases a with _ | _ | _ | _ <;>
                    first | rfl | exact absurd (by decide) ha) (by rw [sep_assoc]; exact hm2)
              obtain ⟨ctx, hex2⟩ := otfs_after_unwatch_ctx hok hw hcref hng huip_lt hiu_cut ht_u
                hr_u hlu_eq hent_orig h3o h4_old (fun j hj => (hlits_all j hj).1) hpr_hp hlay2_p
                hdm_p0 hok_p_mid hw_sw_mid hrefs_sw hng_sw hpairs_sw hwv2' hws2' hmw_u hsub_u hne_u
              refine otfs_shrink_tail_wp hMark ctx hact_ge hs01 hl0_bd.1 hl1_lt hmax_inv hex2
                (otfs_har hpr2_real).symm (otfs_hlv hpr2_real).symm hm2'
                fun h5 fl3 ar4 wstk5 gu3 m5 hpr5 hok5 hw5 hlp5 hrefs5 hgu5_23
                  hng_oth hcref5 hng5 hsub4 hm5 => by
                  have hpr_fin := otfsLargeHdrPres_trans hpr2_real hpr5
                  let vs5 : ArrVals := { vs2 with
                    flags := fl3, arena := ar4, watch_stk := wstk5, glue_used := gu3 }
                  have hfin := otfs_large_fin (vs' := vs5) hok hw hcref hng hiu_cut hiu_te ht_u
                    hr_u rfl rfl rfl (congrArg DeduceStaticHdr.cur_level hpr_fin.static) hsub4
                  exact hPost true h5 fl3 ar4 wv2' wstk5 wso2 gu3 m5 hpr_fin
                    hok5 hw5 hrefs5 hgu5_23 hlp5 hng_oth (fun _ => ⟨hcref5, hng5, hfin⟩) hm5
            · have hokf' : ok_p = false := hokf; subst hokf'
              obtain ⟨hwl2, hwv2, hws2, hwso2, hlay2, hoth_p, _, hokF_p⟩ := hpost_p
              have hlay2_p : WatchStackLayout h_p wv2 ws2 :=
                ⟨hlay2.bounds, hlay2.pos_off, hlay2.disjoint, hlay2.no_sentinel⟩
              rw [ArrSet.congr_hdr (otfsLargeHdr_set_oom h_p 1#64).cfg] at hm_p'
              refine ot_st_hdr (by decide) (FullHdr.slice_oom h_p)
                (FullHdr.set_oom_toBytes h_p 1#64) (by simpa only [sep_assoc] using hm_p')
                fun m_o hm_o =>
                head_wp_ret rfl <| otfs_oom_fail_witness hok hw hiu_cut hpr_hp hpr1 hpr_p
                  rfl hw1 hlp1 hwl2 hwv2 hws2 hwso2 hl1_lt rfl hlay2_p hokF_p hoth_p
                  (by rw [sep_assoc]; exact hm_o) hPost_h
  · intro _ hJs
    have hm_d : vs.arena[cref.toNat + 3]?.getD 0#32 = vs.arena[cref.toNat + 3]'hcr3_lt := by
      rw [List.getElem?_eq_getElem hcr3_lt, Option.getD_some]
    have hm_d4 : vs.arena[cref.toNat + 4]?.getD 0#32 = vs.arena[cref.toNat + 4]'hcr4_lt := by
      rw [List.getElem?_eq_getElem hcr4_lt, Option.getD_some]
    refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun heq => head_wp_jump rfl rfl <| hJs _ m ⟨rfl, Or.inr ⟨hm_d4.symm,
        hm_d.trans (beq_iff_eq.mp heq)⟩⟩)
      fun _ => head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
        (fun _ => head_wp_ret rfl hret_false_id)
        (fun heq => head_wp_jump rfl rfl <| hJs _ m ⟨rfl, Or.inl ⟨hm_d.symm,
          hm_d4.trans (bne_eq_false_iff_eq.mp heq)⟩⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
