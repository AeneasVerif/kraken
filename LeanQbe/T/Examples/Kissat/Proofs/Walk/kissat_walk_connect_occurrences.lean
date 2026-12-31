/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.ConnectLoop3Helpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_walk_connect_occurrences`
(`Proofs.Walk.kissat_walk_connect_occurrences`)

Pure `O(1)` `FC.Head` + `MemLemmas` + `ControlComb` proof.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

private theorem wc_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem wc_sep7_eq {H A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    ((H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ emp)))))))) ⋆ R) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ R) := by
  rw [sep_emp, ← sep_assoc H A1, ← sep_assoc (H ⋆ A1) A2, ← sep_assoc (H ⋆ A1 ⋆ A2) A3,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3) A4, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4) A5,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A6]

private theorem wc_open {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h walkConnectArrs vs ⋆ R) m) :
    ConnectMem h hp vs R vs.wsort vs.tarjan_mark vs.tarjan_reach vs.scratch_buf m := by
  dsimp only [walkConnectArrs, ArrSet, ArrSet.sepL, List.map, arrAtom,
    ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, ArrVals.coe_eq_get] at hm
  unfold ConnectMem; exact wc_sep7_eq ▸ hm

private theorem wc_close {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {m : Mem 64}
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    let vs' := (((vs.set .wsort ws).set .tarjan_mark tmk).set .tarjan_reach trc).set
      .scratch_buf scr
    (Eq (h.At hp) ⋆ ArrSet h walkConnectArrs vs' ⋆ R) m := by
  dsimp only [walkConnectArrs, ArrSet, ArrSet.sepL, List.map, arrAtom,
    ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.set, ArrVals.get, ArrVals.coe_eq_get]
  unfold ConnectMem at hm; exact wc_sep7_eq.symm ▸ hm

private theorem wc_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)

private theorem wc_ld_r {P : Mem 64 → Prop} {a : BitVec 64} {xs : List (BitVec 32)} {i : Nat}
    {m : Mem 64} (hi : i < xs.length) (hm : (P ⋆ array (t := i32) a xs) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (by decide) hi (sep_comm P _ ▸ hm)

private theorem wc_hdr_ld {h : FullHdr} {hp val : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1

private theorem wc_ld_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {m : Mem 64} {i : Nat} (hi : i < scr.length)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) = some (scr[i]'hi) :=
  wc_ld_l hm (wc_ld_r hi)

private theorem wc_ld_arena {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {m : Mem 64} {i : Nat} (hi : i < vs.arena.length)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  wc_ld_l hm fun a => wc_ld_l a fun a => wc_ld_l a fun a => wc_ld_l a fun a =>
    wc_ld_l a fun a => wc_ld_l a (wc_ld_r hi)

private theorem wc_bv64_add {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem wc_bv64_shl1 {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hx (by decide))]

private theorem wc_bv32_w64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem wc_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn
  refine congrArg (base + ·) (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
    show i32.bytes = 4 from rfl, Nat.mul_comm]

private theorem wc_wp_hdr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp val : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {off : Nat} {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : ConnectMem h hp vs R ws tmk trc scr m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl ⟨val, wc_ld_l hm fun a => wc_ld_l a fun a => wc_ld_l a fun a =>
    wc_ld_l a fun a => wc_ld_l a fun a => wc_ld_l a fun a => wc_ld_l a fun a =>
    wc_ld_l a (wc_hdr_ld hoff hs), hk⟩

private theorem wc_wp_ld32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base idx : BitVec 64} {n : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont [i64]}
    (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (wc_addr4 base idx hn).symm ▸ hl, hk⟩

private theorem wc_5ncl_of_not_ult {ncl scap : BitVec 64}
    (hsc : scap.toNat < 2 ^ 28) (hn : ncl.toNat ≤ scap.toNat)
    (hf : scap.ult (2200#64 + 5#64 * ncl) = false) :
    2200 + 5 * ncl.toNat ≤ scap.toNat := by
  have h5lt : 5 * ncl.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 5 hn)
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hsc (by decide)) (by decide))
  have hmul : (5#64 * ncl).toNat = 5 * ncl.toNat := by
    rw [BitVec.toNat_mul, show (5#64 : BitVec 64).toNat = 5 from rfl, Nat.mod_eq_of_lt h5lt]
  have hsum : (2200#64 + 5#64 * ncl).toNat = (2200 + 5 * ncl.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, show (2200#64 : BitVec 64).toNat = 2200 from rfl, hmul]
  exact connect_5ncl_lt hsc (hsum ▸ of_decide_eq_false hf) hn

private def wcLoop3Inv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (tmk2 trc2 : List (BitVec 32)) (m : Mem 64) : Prop :=
  ∃ ws4 scr4, ws4.length = vs.wsort.length ∧ scr4.length = vs.scratch_buf.length ∧
    WalkScrPrefixPres vs.scratch_buf scr4 ∧ ConnectMem h hp vs R ws4 tmk2 trc2 scr4 m

public theorem kissat_walk_connect_occurrences_wp (Γ : Env) :
    ∀ a m Q X, walkConnectOccsSpec a m Q X →
      Func.wp Γ kissat_walk_connect_occurrences_body a m Q X := by
  rintro ⟨hp, ncl, ⟨⟩⟩ m Q X ⟨h, vs, R, hbd, hlen, hm0, hQ⟩
  have hmx := hbd.dense.max_vars_lt; unfold dimacsBound at hmx
  have hac := hbd.dense.arena_cap_lt; unfold dimacsBound at hac
  have hsc := hbd.scratch_cap_lt; unfold dimacsBound at hsc
  have hcv_le := hbd.dense.cur_vars_le
  have hal_le := hbd.dense.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hal_le hac
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat := hlen .walk_vals (by decide)
  have hws_len : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hm := wc_open hm0; clear hm0 hlen
  have hret0 : Q (0#64, ()) m :=
    hQ vs.wsort vs.tarjan_mark vs.tarjan_reach vs.scratch_buf 0#64 m
      rfl rfl rfl rfl (walkScrPrefixPres_refl _) (Nat.zero_le _) (wc_close hm)
  refine wc_func_wp rfl <|
    wc_wp_hdr (by decide) h.slice_cur_vars hm <|
    wc_wp_hdr (by decide) h.slice_scratch_cap hm <|
    wc_wp_hdr (by decide) h.slice_arena_len hm <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    wc_wp_hdr (by decide) h.slice_max_vars hm <|
    head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hret0) fun hncl_f =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hret0) fun h5_f => ?_
  have hncl_le : ncl.toNat ≤ h.scratch_cap.toNat := Nat.le_of_not_lt (of_decide_eq_false hncl_f)
  have h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat := wc_5ncl_of_not_ult hsc hncl_le h5_f
  have h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    wc_bv64_shl1 (Nat.lt_trans (Nat.lt_of_le_of_lt hcv_le hmx) (by decide))
  have hocc_cap := connect_rem_eq hsc h5ncl
  have hsc_bv : BitVec.ofNat 64 h.scratch_cap.toNat = h.scratch_cap :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.scratch_cap.isLt])
  have hocc_cap' := hocc_cap; rw [hsc_bv] at hocc_cap'
  refine head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
    wc_wp_hdr (by decide) h.slice_values hm <|
    wc_wp_hdr (by decide) h.slice_walk_vals hm <|
    wc_wp_hdr (by decide) h.slice_arena hm <|
    wc_wp_hdr (by decide) h.slice_scratch_buf hm <|
    wc_wp_hdr (by decide) h.slice_tarjan_mark hm <|
    wc_wp_hdr (by decide) h.slice_tarjan_reach hm <|
    wc_wp_hdr (by decide) h.slice_wsort hm ?_
  refine connect_loop1_wp (hp := hp) (R := R) hsc hal_lt hcv_le hal_le hncl_le h5ncl
    hvals_len har_len hwv_len htrc_len hscr_len h2cv hm ?_
  intro ulen _cb trc1 scr1 m1 htrc1 hscr1 hpre1 hulen_le hm1
  clear hm hret0
  refine connect_loop2_hdr_wp (hp := hp) (R := R) hmx hsc hcv_le h5ncl
    hws_len htmk_len htrc_len htrc1 h2cv hocc_cap' hm1 ?_
  intro ws2 tmk2 trc2 m2 hws2 htmk2 htrc2 hm2
  clear hm1
  have h5lt : 2200 + 5 * ncl.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt h5ncl hsc) (by decide)
  refine wp_loop_inv
    (Inv := fun p m3 => p.fst.toNat ≤ ncl.toNat ∧ wcLoop3Inv h hp vs R tmk2 trc2 m3)
    (μ := fun p _ => ncl.toNat - p.fst.toNat)
    (fun _ hJ => head_wp_jump rfl rfl <|
      hJ (0#64, ()) m2 ⟨Nat.zero_le _, ws2, scr1, hws2, hscr1, hpre1, hm2⟩)
    (fun _ p m3 ⟨hcb_le, ws3, scr3, hws3, hscr3, hpre3, hm3⟩ ih3 => ?_)
  clear hm2
  let cb := p.fst
  refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl ?_ fun _ =>
    head_wp_ret rfl <| hQ ws3 tmk2 trc2 scr3 ulen m3 hws3 htmk2 htrc2 hscr3 hpre3 hulen_le
      (wc_close hm3)
  intro hcb_b
  have hcb_lt : cb.toNat < ncl.toNat := of_decide_eq_true hcb_b
  have hsh_cb : (cb <<< (1 : Nat)).toNat = 2 * cb.toNat := wc_bv64_shl1
    (Nat.lt_trans (Nat.lt_of_lt_of_le hcb_lt hncl_le) (Nat.lt_trans hsc (by decide)))
  have h2cb1 : 2200 + 2 * cb.toNat + 1 < 2200 + 5 * ncl.toNat := by
    have h1 : 2 * cb.toNat + 1 < 2 * ncl.toNat :=
      Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; exact Nat.lt_succ_self _)
        (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hcb_lt))
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 2200)
      (Nat.add_le_add_left (Nat.mul_le_mul_right ncl.toNat (by decide)) 2200)
  have hidx0 : (2200#64 + (cb <<< (1 : Nat))).toNat = 2200 + 2 * cb.toNat := by
    have h2 : (2200#64 : BitVec 64).toNat = 2200 := rfl
    rw [wc_bv64_add (by rw [h2, hsh_cb]; exact Nat.lt_trans (Nat.lt_of_succ_lt h2cb1) h5lt),
      h2, hsh_cb]
  have hidx1 : (2200#64 + (cb <<< (1 : Nat)) + 1#64).toNat = 2200 + 2 * cb.toNat + 1 := by
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [wc_bv64_add (by rw [hidx0, h1]; exact Nat.lt_trans h2cb1 h5lt), hidx0, h1]
  have hi0 : 2200 + 2 * cb.toNat < scr3.length := by
    rw [hscr3, hscr_len]; exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt h2cb1) h5ncl
  have hi1 : 2200 + 2 * cb.toNat + 1 < scr3.length := by
    rw [hscr3, hscr_len]; exact Nat.lt_of_lt_of_le h2cb1 h5ncl
  have hcb1 : (cb + 1#64).toNat = cb.toNat + 1 := by
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    have hlt : cb.toNat + 1 < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hcb_lt) hncl_le) hsc)
        (by decide)
    rw [wc_bv64_add (h1 ▸ hlt), h1]
  refine head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    head_wp_add rfl rfl <| wc_wp_ld32 hidx0 (wc_ld_scr hi0 hm3) <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_add rfl rfl <| wc_wp_ld32 hidx1 (wc_ld_scr hi1 hm3) ?_
  let w0 := scr3[2200 + 2 * cb.toNat]'hi0
  refine wp_join0 (wcLoop3Inv h hp vs R tmk2 trc2)
    (fun _ m4 hm4 => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ih3 (cb + 1#64, ()) m4
        (by dsimp only; rw [hcb1]; exact Nat.sub_lt_sub_left hcb_lt (Nat.lt_succ_self _))
        ⟨hcb1 ▸ Nat.succ_le_of_lt hcb_lt, hm4⟩)
    (fun _ hJs_c => head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl ?_ ?_)
  · intro _
    exact head_wp_and rfl rfl <|
      connect_loop3_bin_wp hmx hsc hcv_le h5ncl hvals_len hws_len hws3
        htmk_len htmk2 htrc_len htrc2 hscr_len hscr3 h2cv hpre3 hm3
        fun ws4 scr4 m4 hws4 hscr4 hpre4 hm4 => hJs_c m4 ⟨ws4, scr4, hws4, hscr4, hpre4, hm4⟩
  · intro _
    refine wp_join0 (wcLoop3Inv h hp vs R tmk2 trc2)
      (fun _ m4 hm4 => head_wp_jump rfl rfl <| hJs_c m4 hm4)
      (fun _ hJs_lg => head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl ?_
          (fun _ => head_wp_jump rfl rfl <| hJs_lg m3 ⟨ws3, scr3, hws3, hscr3, hpre3, hm3⟩))
    intro hw3_b
    have hw0_lt : w0.toNat + 3 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_right w0.isLt 3) (by decide)
    have hw03 : (w0.setWidth 64 + 3#64).toNat = w0.toNat + 3 := by
      rw [wc_bv64_add (by rw [wc_bv32_w64]; exact hw0_lt), wc_bv32_w64,
        show (3#64 : BitVec 64).toNat = 3 from rfl]
    have hw3_le : w0.toNat + 3 ≤ h.arena_len.toNat := hw03 ▸ of_decide_eq_true hw3_b
    have hw02 : (w0.setWidth 64 + 2#64).toNat = w0.toNat + 2 := by
      rw [wc_bv64_add (by rw [wc_bv32_w64]; exact Nat.lt_of_succ_lt hw0_lt), wc_bv32_w64,
        show (2#64 : BitVec 64).toNat = 2 from rfl]
    have har_csz : w0.toNat + 2 < vs.arena.length := by
      rw [har_len]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hw3_le hal_le)
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      wc_wp_ld32 hw02 (wc_ld_arena har_csz hm3) <|
      wp_join0 (wcLoop3Inv h hp vs R tmk2 trc2)
        (fun _ m4 hm4 => head_wp_jump rfl rfl <| hJs_lg m4 hm4)
        (fun _ hJs_in => head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl ?_
          (fun _ => head_wp_jump rfl rfl <| hJs_in m3 ⟨ws3, scr3, hws3, hscr3, hpre3, hm3⟩))
    intro _
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl ?_
        (fun _ => head_wp_jump rfl rfl <| hJs_in m3 ⟨ws3, scr3, hws3, hscr3, hpre3, hm3⟩)
    intro hwend_b
    exact connect_loop3_j_wp hmx hsc hcv_le hal_lt h5ncl hvals_len
      har_len hal_le hws_len hws3 htmk_len htmk2 htrc_len htrc2 hscr_len hscr3
      (of_decide_eq_true hwend_b) h2cv hpre3 hm3
      fun ws4 scr4 m4 hws4 hscr4 hpre4 hm4 => hJs_in m4 ⟨ws4, scr4, hws4, hscr4, hpre4, hm4⟩

end LeanQbe.T.Examples.Kissat.Proofs.Walk
