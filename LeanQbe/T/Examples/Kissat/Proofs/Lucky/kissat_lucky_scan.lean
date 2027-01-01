/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_lucky_scan` (`Proofs.Lucky.kissat_lucky_scan`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Learn LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Spec.Lucky LeanQbe.T.Examples.Kissat.Src.Lucky
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure Bounds, Memory Access & `O(1)` Head-Step Micro-Kit -/

private theorem ls_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem ls_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem ls_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]

private theorem ls_shl1 {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv (by decide)) (by decide))]

private theorem ls_lit_lt {l v n : Nat} (hlv : l / 2 = v) (hv : v < n) : l < 2 * n := by
  have h1 := Nat.div_add_mod l 2
  rw [hlv] at h1
  have h2 : 2 * v + l % 2 < 2 * v + 2 := Nat.add_lt_add_left (Nat.mod_lt l (by decide)) (2 * v)
  rw [h1] at h2
  exact Nat.lt_of_lt_of_le h2 (Nat.mul_succ 2 v ▸ Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hv))

private theorem ls_sub_rev {n idx : BitVec 64} (hlt : idx.toNat < n.toNat) :
    ((n - 1#64) - idx).toNat < n.toNat := by
  have hpos : 0 < n.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have h1 : (n - 1#64).toNat = n.toNat - 1 := Common.bv64_sub1_toNat hpos
  have hle : idx.toNat ≤ (n - 1#64).toNat := h1.symm ▸ Nat.le_sub_one_of_lt hlt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), h1]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos (by decide))

private theorem ls_nlvl_bounds {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {v : Nat}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) (hv_lt : v < h.cur_vars.toNat)
    (hval0 : vs.values[2 * v]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.max_vars.toNat ∧
    (h.cur_level + 1#64).toNat = h.cur_level.toNat + 1 ∧
    (h.cur_level + 1#64).toNat ≤ h.max_vars.toNat ∧
    (h.cur_level + 1#64).toNat < 2 ^ 32 ∧
    h.cur_level + 1#64 ≠ 0#64 ∧
    (h.cur_level + 1#64).toNat < vs.frame_trail.length ∧
    (h.cur_level + 1#64).toNat < vs.frame_dec.length := by
  have hmv : h.max_vars.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le hinv.lengths.max_vars_lt (by decide)
  have hcv_le := hinv.lengths.cur_vars_le
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    reduceSparse_trail_end_lt_of_unassigned hinv.core hv_lt hval0
  have hte_mv : h.trail_end.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hte_lt hcv_le
  have hcl1_le : h.cur_level.toNat + 1 ≤ h.max_vars.toNat :=
    Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hinv.core.cur_level_le hte_lt)) hcv_le
  have hcl1_32 : h.cur_level.toNat + 1 < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hcl1_le hmv) (by decide)
  have hnl : (h.cur_level + 1#64).toNat = h.cur_level.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_trans hcl1_32 (by decide))
  have hnl_mv : (h.cur_level + 1#64).toNat ≤ h.max_vars.toNat := hnl ▸ hcl1_le
  have hnl_ne : h.cur_level + 1#64 ≠ 0#64 := fun heq =>
    Nat.succ_ne_zero _ (hnl.symm.trans (congrArg BitVec.toNat heq))
  have hft : (h.cur_level + 1#64).toNat < vs.frame_trail.length := by
    rw [hinv.lengths.frame_trail_len]; exact Nat.lt_succ_of_le hnl_mv
  have hfd : (h.cur_level + 1#64).toNat < vs.frame_dec.length := by
    rw [hinv.lengths.frame_dec_len]; exact Nat.lt_succ_of_le hnl_mv
  exact ⟨hte_mv, hnl, hnl_mv, hnl ▸ hcl1_32, hnl_ne, hft, hfd⟩

private def ScanState (F : BitVec 64 → FullHdr → Mem 64 → Prop) (F0 : CNF Nat) (hp : BitVec 64)
    (h1 : FullHdr) (vs1 : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals),
    h1.CfgEq h ∧ h.cur_vars = h1.cur_vars ∧ h.fuel.toNat ≤ h1.fuel.toNat ∧
    LuckySparseInv F0 hp h ext vs ∧ vs.glue_used[23]? = vs1.glue_used[23]? ∧
    (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m

private theorem arrSet_scanRest_upd_ft (h : FullHdr) (vs : ArrVals) (ft : List (BitVec 32)) :
    ArrSet h luckyScanRestTags { vs with frame_trail := ft } =
      ArrSet h luckyScanRestTags vs :=
  ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)

private theorem arrSet_scanRest_upd_fd (h : FullHdr) (vs : ArrVals) (fd : List (BitVec 32)) :
    ArrSet h luckyScanRestTags { vs with frame_dec := fd } =
      ArrSet h luckyScanRestTags vs :=
  ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)

private theorem ls_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)

private theorem ls_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩

private theorem ls_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)

private theorem ls_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (hm : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩

private theorem ls_hdr_ld_base {hp val : BitVec 64} {h : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m1 := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1

private theorem ls_hdr_st_base {hp v0 v : BitVec 64} {h h' : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hh : h.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
    Eq (h'.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m1 := hh
  rw [hsp] at hm1; have hr := store_cell64 v hm1
  refine ⟨hr.1, ?_⟩; show bytes hp h'.toBytes _
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
  exact hr.2

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
variable {F : BitVec 64 → FullHdr → Mem 64 → Prop} {hp : BitVec 64} {h : FullHdr}
variable {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop}

private theorem ls_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (ls_ld_l hm fun h1 => ls_ld_l h1 fun h2 =>
    ls_ld_l h2 fun h3 => ls_ld_l h3 fun h4 => ls_hdr_ld_base hoff hs h4) hk

private theorem ls_st_hdr {off : Nat} {h' : FullHdr} {v0 v : BitVec 64} {va : Arg Val i64}
    {k : Expr Val Cont rs}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → F hp h1 = F hp h2)
    (hv : va.val = v) (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m) (hcfg : h.CfgEq h')
    (hcv : h'.cur_vars = h.cur_vars)
    (hk : ∀ m', (LuckyMem hp h' ext vs ⋆ F hp h' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) va (.var p.1) k) m := by
  have hst := ls_st_l hm fun h1 => ls_st_l h1 fun h2 =>
    ls_st_l h2 fun h3 => ls_st_l h3 fun h4 => ls_hdr_st_base hoff hs hupd h4
  refine head_wp_add rfl rfl <| head_wp_store hv rfl ⟨hst.1, ?_⟩ hk
  dsimp only [LuckyMem]; rw [← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg hcv]; exact hst.2

private theorem ls_ld_ord {base idx : BitVec 64} {k : Val i32 → Expr Val Cont rs}
    (hb : h.tarjan_reach = base) (hi : idx.toNat < vs.tarjan_reach.length)
    (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hk : wp Γ Q X (k (vs.tarjan_reach[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (hb ▸ ls_addr4 rfl ▸ ls_ld_l (luckyMem_carve_scan hp h ext vs ▸ hm) fun h1 =>
      ls_ld_l h1 fun h2 => ls_ld_l h2 fun h3 => ls_arr_r (by decide) hi h3) hk

private theorem ls_ld_fl {base idx : BitVec 64} {k : Val i32 → Expr Val Cont rs}
    (hb : h.flags = base) (hi : idx.toNat < vs.flags.length)
    (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m) (hk : wp Γ Q X (k (vs.flags[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (hb ▸ ls_addr4 rfl ▸ ls_ld_l (luckyMem_carve_scan hp h ext vs ▸ hm) fun h1 =>
      ls_ld_l h1 fun h2 => ls_ld_l h2 fun h3 => ls_ld_l h3 fun h4 => ls_ld_l h4 fun h5 =>
      ls_ld_l h5 fun h6 => ls_arr_r (by decide) hi h6) hk

private theorem ls_ld_vals {base idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont rs}
    (hb : h.values = base) (hn : idx.toNat = n) (hi : n < vs.values.length)
    (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m) (hk : wp Γ Q X (k (vs.values[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl
    (hb ▸ ls_addr1 hn ▸ ls_ld_l (luckyMem_carve_scan hp h ext vs ▸ hm) fun h1 =>
      ls_ld_l h1 fun h2 => ls_ld_l h2 fun h3 => ls_ld_l h3 fun h4 => ls_ld_l h4 fun h5 =>
      ls_ld_l h5 fun h6 => ls_ld_l h6 fun h7 => ls_arr_r (by decide) hi h7) hk

private theorem ls_st_ft {base idx : BitVec 64} {k : Expr Val Cont rs}
    (hb : h.frame_trail = base) (hi : idx.toNat < vs.frame_trail.length)
    (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hk : ∀ m', (LuckyMem hp h ext
        { vs with frame_trail := vs.frame_trail.set idx.toNat (h.trail_end.setWidth 32) } ⋆
        F hp h ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 144#64, ())) fun pt =>
      .load i64 (.var pt.1) fun te =>
      .let_ (Op.mk (.trunc 64 32) (.var te, ())) fun te32 =>
      .store (t := i32) (.var te32.1) (.var p.1) k) m := by
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ls_ld_hdr (by decide) h.slice_trail_end hm <| head_wp_trunc rfl (by decide) ?_
  have hst := ls_st_l (luckyMem_carve_scan hp h ext vs ▸ hm) fun h1 =>
    ls_st_l h1 fun h2 => ls_st_l h2 fun h3 => ls_st_l h3 fun h4 =>
    ls_st_l h4 fun h5 => ls_st_r (t := i32) (h.trail_end.setWidth 32) (by decide) hi h5
  refine head_wp_store rfl (hb ▸ ls_addr4 rfl) ⟨hst.1, ?_⟩ hk
  rw [luckyMem_carve_scan, arrSet_scanRest_upd_ft]; exact hst.2

private theorem ls_st_fd_at {base idx : BitVec 64} {va : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont rs} (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hb : h.frame_dec = base) (hv : va.val = val) (hi : idx.toNat < vs.frame_dec.length)
    (hk : ∀ m', (LuckyMem hp h ext { vs with frame_dec := vs.frame_dec.set idx.toNat val } ⋆
        F hp h ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) va (.var (base + idx * 4#64)) k) m := by
  have hst := ls_st_l (luckyMem_carve_scan hp h ext vs ▸ hm) fun h1 =>
    ls_st_l h1 fun h2 => ls_st_l h2 fun h3 => ls_st_l h3 fun h4 =>
    ls_st_r (t := i32) val (by decide) hi h4
  refine head_wp_store hv (hb ▸ ls_addr4 rfl) ⟨hst.1, ?_⟩ hk
  rw [luckyMem_carve_scan, arrSet_scanRest_upd_fd]; exact hst.2

private theorem ls_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF fun heq => Bool.noConfusion ((beq_iff_eq.mpr heq).symm.trans hf))

private theorem ls_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (beq_iff_eq.mp (by
      cases hq : (va == vb)
      · rw [bne, hq] at hf; exact Bool.noConfusion hf
      · exact rfl)))

private theorem ls_jnz_ult {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ls_jnz_ugt {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ls_shl1_op {v : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (v <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var v, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl hk

end HeadKit

/-! ## 1. Reusable Call Helpers -/

private theorem scan_bt0_ret_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost} {r : BitVec 64}
    (hBt : Γ.Has "kissat_backtrack" (luckyBacktrackSpecWith F))
    (hr : r = 0#64 ∨ r = 2#64) (hcfg : h0.CfgEq h) (hcv : h.cur_vars = h0.cur_vars)
    (hfl : h.fuel.toNat ≤ h0.fuel.toNat) (hotfs : LuckyOtfsInvW F0 F_cur hp h ext vs)
    (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hQ : ∀ (r' : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64), LuckyScanRes true F0 hp h0 h' ext' vs' r' →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r', ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
      (Arg.var hp, Arg.imm 0#64, ()) fun _ => Expr.ret (Arg.imm r, ())) m := by
  refine wp_call_of_spec _ _ (hBt _ m _ X ?_)
  dsimp only [luckyBacktrackSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, h, ext, vs, R, hotfs, Nat.zero_le _,
    fun hpos => Nat.lt_of_lt_of_le hpos (Nat.le_trans hotfs.core.cur_level_le
      (Nat.le_trans hotfs.lengths.trail_end_le hotfs.lengths.cur_vars_le)), hm, ?_⟩
  intro h' vs' m' hcfg' hcv' hfl' _ hcl' hl' _ _ _ hsp0 hgu23 hm'
  exact head_wp_ret rfl <| hQ r h' ext vs' m'
    { cfg_eq := hcfg.trans hcfg'
      m6 := hotfs.m6
      base_lengths := luckyLengthsOk_toBase hl'
      ret_cases := hr.elim (fun h => h ▸ Or.inl rfl) (fun h => h ▸ Or.inr (Or.inl rfl))
      fuel_le := hfl'.symm ▸ hfl
      unsat_of_20 := fun h20 => hr.elim (fun h => by cases h.symm.trans h20)
        (fun h => by cases h.symm.trans h20)
      on_02 := fun _ => ⟨⟨F_cur, hsp0 rfl⟩, hcl'⟩
      on_10 := fun _ => hl'.extend_len_le
      strong_extra := fun _ => ⟨hcv'.trans hcv, hl'.extend_len_le⟩ }
    hgu23 hm'

private theorem scan_decide_prop_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost} {lit : BitVec 32} {v : Nat}
    {k_prop : Tup Val [i64] → Expr Val Cont [i64]}
    (hAssign : Γ.Has "kissat_assign" (luckyAssignSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (luckyPropagateSpecWith F))
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) (hv_lt : v < h.cur_vars.toNat)
    (hval0 : vs.values[2 * v]?.getD 0#8 = 0#8) (hlit_v : lit.toNat / 2 = v)
    (hm :
      let nlvl : BitVec 64 := h.cur_level + 1#64
      let h_dec : FullHdr := h.set_cur_level nlvl
      let vs_dec : ArrVals :=
        { vs with
          frame_trail := vs.frame_trail.set nlvl.toNat (h.trail_end.setWidth 32)
          frame_dec := vs.frame_dec.set nlvl.toNat lit }
      (LuckyMem hp h_dec ext vs_dec ⋆ F hp h_dec ⋆ R) m)
    (hK : ∀ (r : BitVec 64) (h_asn h_p : FullHdr) (ext_p : List (BitVec 64))
      (vs_asn vs_p : ArrVals) (mp : Mem 64),
      h.CfgEq h_p → (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → h_p.cur_vars = h.cur_vars →
      h_p.cur_level = h.cur_level + 1#64 → h_p.fuel.toNat ≤ h.fuel.toNat →
      LuckySparseInvW F0 F_cur hp h_p ext_p vs_p → LuckyTrailExt h_asn h_p vs_asn vs_p →
      h.trail_end.toNat < h_asn.trail_end.toNat → vs_asn.trail[h.trail_end.toNat]? = some lit →
      vs_asn.level[v]?.getD 0#32 = BitVec.ofNat 32 (h.cur_level.toNat + 1) →
      (r = 1#64 → h_p.oom = 0#64 ∧ LearnConflictOkW F_cur h_p vs_p) →
      vs_p.glue_used[23]? = vs.glue_used[23]? →
      (LuckyMem hp h_p ext_p vs_p ⋆ F hp h_p ⋆ R) mp → wp Γ Q X (k_prop (r, ())) mp) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_assign"
      (Arg.var hp, Arg.var lit, Arg.imm 4294967295#32, ()) fun _ =>
      Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
        (Arg.var hp, ()) k_prop) m := by
  obtain ⟨hte_mv, hnlvl_toNat, _, hnlvl_lt32, hnlvl_ne0, _, _⟩ := ls_nlvl_bounds hinv hv_lt hval0
  let nlvl : BitVec 64 := h.cur_level + 1#64
  let h_dec : FullHdr := h.set_cur_level nlvl
  let vs_dec : ArrVals :=
    { vs with
      frame_trail := vs.frame_trail.set nlvl.toNat (h.trail_end.setWidth 32)
      frame_dec := vs.frame_dec.set nlvl.toNat lit }
  have hl0 := luckyLengthsOk_set_cur_level hinv.lengths nlvl
  have hl_dec : LuckyLengthsOk h_dec vs_dec :=
    ⟨⟨⟨⟨hl0.max_vars_lt, hl0.arena_cap_lt, hl0.wcap_lt, hl0.delayed_cap_lt, hl0.scratch_cap_lt,
        hl0.cur_vars_le, hl0.arena_len_le, hl0.wlen_le, hl0.trail_end_le, hl0.propagated_le,
        hl0.values_len, hl0.flags_len, hl0.level_len, hl0.reason_len, hl0.trail_len,
        hl0.trail_pos_len, List.length_set.trans hl0.frame_trail_len,
        hl0.watch_vec_len, hl0.arena_len_arr, hl0.watch_stk_len, hl0.phases_len,
        hl0.phases_target_len, hl0.phases_best_len, hl0.heap_len_arr, hl0.pos_len,
        hl0.q_prev_len, hl0.q_next_len, hl0.q_stamp_len, hl0.wsort_len, hl0.score_len,
        hl0.glue_used_len, hl0.last_learned_len, hl0.delayed_len_arr, hl0.scratch_buf_len⟩,
       hl0.red_cap_lt, hl0.extend_cap_lt, hl0.extend_len_le, hl0.mv_le_max, hl0.bva_cap_eq,
       List.length_set.trans hl0.frame_dec_len, hl0.walk_best_len,
       hl0.work_stk1_len, hl0.work_stk2_len, hl0.red_refs_len, hl0.extend_stk_len⟩,
      hl0.tmp_len_le, hl0.lit_mark_len, hl0.tmp_lits_len⟩,
     hl0.min_clr_len_le, hl0.mark_len, hl0.min_clr_len_arr, hl0.repr_len, hl0.shrink_stk_len,
     hl0.tarjan_mark_len, hl0.tarjan_reach_len⟩
  have hval_lit : vs.values[lit.toNat]?.getD 0#8 = 0#8 :=
    reduceSparse_vals_other_zero hinv.core (ls_lit_lt hlit_v hv_lt) hlit_v hval0
  refine wp_call_of_spec _ _ (hAssign _ m _ X ?_)
  dsimp only [luckyAssignSpecWith, vals, Arg.val]
  refine ⟨h_dec, ext, vs_dec, R, hinv.m6, hl_dec, hnlvl_lt32, hnlvl_ne0,
    hlit_v.symm ▸ hv_lt, hte_mv, hval_lit, hm, ?_⟩
  intro flags' phases' unass' ma hfl_len hph_len hma
  let h_asn : FullHdr := { h_dec with trail_end := h_dec.trail_end + 1#64, unassigned := unass' }
  let vs_asn : ArrVals :=
    { vs_dec with
      values := (vs_dec.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags'
      level := vs_dec.level.set (lit.toNat / 2) (h_dec.cur_level.setWidth 32)
      reason := vs_dec.reason.set (lit.toNat / 2) 4294967295#32
      trail := vs_dec.trail.set h_dec.trail_end.toNat lit
      trail_pos := vs_dec.trail_pos.set (lit.toNat / 2) (h_dec.trail_end.setWidth 32)
      phases := phases' }
  have hinv_asn : LuckySparseInvW F0 F_cur hp h_asn ext vs_asn := by
    have hpr := lucky_decide_preserves_sparseInvW hinv hv_lt hval0 hlit_v
      (unass' := unass') (unfl' := h.unflushed) hfl_len hph_len
    simpa only [h_asn, vs_asn, h_dec, vs_dec, nlvl, FullHdr.set_cur_level, hlit_v] using hpr
  refine wp_call_of_spec _ _ (hProp _ ma _ X ?_)
  dsimp only [luckyPropagateSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, h_asn, ext, vs_asn, R, hinv_asn, hma, ?_⟩
  intro r h_p ext_p vs_p mp hcfg_p hr hcv_p hcl_p _ hfl_p hinv_p htr_p hcf_p hgu23_p hmp
  have hmv : h.max_vars.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le hinv.lengths.max_vars_lt (by decide)
  have hte_asn : h.trail_end.toNat < h_asn.trail_end.toNat := by
    change h.trail_end.toNat < (h.trail_end + 1#64).toNat
    rw [bv64_add1_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hte_mv) hmv)
      (by decide))]
    exact Nat.lt_succ_self _
  have htrl_asn : vs_asn.trail[h.trail_end.toNat]? = some lit := by
    change (vs.trail.set h.trail_end.toNat lit)[h.trail_end.toNat]? = some lit
    exact List.getElem?_set_self (hinv.lengths.trail_len.symm ▸ hte_mv)
  have hlvl_asn : vs_asn.level[v]?.getD 0#32 = BitVec.ofNat 32 (h.cur_level.toNat + 1) := by
    change (vs.level.set (lit.toNat / 2) (nlvl.setWidth 32))[v]?.getD 0#32 = _
    have hv_lvl : v < vs.level.length :=
      hinv.lengths.level_len.symm ▸ Nat.lt_of_lt_of_le hv_lt hinv.lengths.cur_vars_le
    rw [hlit_v, List.getElem?_set_self hv_lvl, Option.getD_some]
    exact BitVec.eq_of_toNat_eq <| by
      rw [bv64_setWidth32_toNat hnlvl_lt32, hnlvl_toNat,
        bv32_ofNat_toNat (hnlvl_toNat ▸ hnlvl_lt32)]
  exact hK r h_asn h_p ext_p vs_asn vs_p mp hcfg_p hr hcv_p hcl_p hfl_p hinv_p
    (htr_p (Or.inl hnlvl_ne0)) hte_asn htrl_asn hlvl_asn hcf_p hgu23_p hmp

/-! ## 2. Main `kissat_lucky_scan` WP Proof -/

public theorem kissat_lucky_scan_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h')
    (hOrd : Γ.Has "kissat_lucky_order" (luckyOrderCallSpecWith F))
    (hAssign : Γ.Has "kissat_assign" (luckyAssignSpecWith F))
    (hBt : Γ.Has "kissat_backtrack" (luckyBacktrackSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (luckyPropagateSpecWith F))
    (hAna : Γ.Has "kissat_analyze" (luckyAnalyzeSpecWith F)) :
    ∀ a m Q X, luckyScanCallSpecWith true F a m Q X →
      Func.wp Γ kissat_lucky_scan_body a m Q X := by
  rintro ⟨hp, pos_mode, fwd, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hinv0, _, hm0, hQ⟩
  refine ls_func_wp rfl <| ls_ld_hdr (by decide) h0.slice_cur_vars hm0 ?_
  refine wp_call_of_spec _ _ (hOrd _ m _ X ?_)
  dsimp only [luckyOrderCallSpecWith, vals, Arg.val]
  refine ⟨F0, h0, ext0, vs0, R, hinv0, hm0, ?_⟩
  intro n h1 vs1 m1 hcfg1 hcv1 hfl1 _ hn_le hinv1 hgu1 hm1
  have hcv_le1 := hinv1.choose_spec.lengths.cur_vars_le
  have hQ1 : ∀ (r' : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64), LuckyScanRes true F0 hp h1 h' ext' vs' r' →
        vs'.glue_used[23]? = vs1.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r', ()) m' :=
    fun r' h' ext' vs' m' hres hgu' hm' => hQ r' h' ext' vs' m'
      { hres with
        cfg_eq := FullHdr.CfgEq.trans hcfg1 hres.cfg_eq
        fuel_le := hfl1 ▸ hres.fuel_le
        strong_extra := fun hs =>
          let ⟨hcv', hext'⟩ := hres.strong_extra hs; ⟨hcv'.trans hcv1, hext'⟩ }
      (hgu'.trans hgu1) hm'
  refine ls_ld_hdr (by decide) h1.slice_values hm1 <| ls_ld_hdr (by decide) h1.slice_flags hm1 <|
    ls_ld_hdr (by decide) h1.slice_frame_trail hm1 <|
    ls_ld_hdr (by decide) h1.slice_frame_dec hm1 <|
    ls_ld_hdr (by decide) h1.slice_tarjan_reach hm1 ?_
  refine wp_loop_inv (ts := [i64])
    (fun xs ml => xs.1.toNat ≤ n.toNat ∧ ScanState F F0 hp h1 vs1 R ml)
    (fun xs _ => n.toNat - xs.1.toNat)
    (fun _ hLoop => head_wp_jump rfl rfl (hLoop _ _ ⟨Nat.zero_le _, h1, ext0, vs1, rfl, rfl,
      Nat.le_refl _, hinv1, rfl, hm1⟩)) ?_
  rintro _ ⟨idx, ⟨⟩⟩ ml ⟨_, h, ext, vs, hcfg, hcv, hfl, ⟨F_cur, hinv⟩, hgu, hml⟩ hLoop
  rw [Blocks.get_here]; dsimp only
  refine ls_jnz_ult (fun hidx_lt => ?_) (fun _ => head_wp_ret rfl <| hQ1 10#64 h ext vs ml
    { cfg_eq := hcfg, m6 := hinv.m6, base_lengths := luckyLengthsOk_toBase hinv.lengths,
      ret_cases := Or.inr (Or.inr (Or.inl rfl)), fuel_le := hfl,
      unsat_of_20 := fun h20 => (by cases h20),
      on_02 := fun h02 => h02.elim (fun h => by cases h) (fun h => by cases h),
      on_10 := fun _ => hinv.lengths.extend_len_le,
      strong_extra := fun _ => ⟨hcv, hinv.lengths.extend_len_le⟩ } hgu hml)
  have hidx1 : (idx + 1#64).toNat = idx.toNat + 1 := bv64_add1_toNat_lt hidx_lt
  refine wp_join_group (ts := [i64]) (fun xs mj => mj = ml ∧ xs.1.toNat < n.toNat) ?_
    (fun _ hJ => head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ _ _ ⟨rfl, hidx_lt⟩))
      (fun _ => head_wp_sub rfl rfl <| head_wp_sub rfl rfl <|
        head_wp_jump rfl rfl (hJ _ _ ⟨rfl, ls_sub_rev hidx_lt⟩)))
  rintro _ ⟨j, ⟨⟩⟩ mj ⟨rfl, hj_lt⟩; rw [Blocks.get_here]; dsimp only
  have hmv_eq : h.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hj_tr : j.toNat < vs.tarjan_reach.length :=
    hinv.lengths.tarjan_reach_len.symm ▸ hmv_eq.symm ▸
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj_lt hn_le)
        (Nat.le_trans (hcv1.symm ▸ hcv_le1) (Nat.le_mul_of_pos_left _ (by decide)))
  refine ls_ld_ord (congrArg FullHdrCfg.tarjan_reach hcfg) hj_tr hml <|
    head_wp_zext rfl (by decide) ?_
  refine wp_join_group (ts := []) (fun _ mn => ScanState F F0 hp h1 vs1 R mn)
    (fun _ _ mn hst => by
      rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl
        (hLoop _ _ (hidx1.symm ▸ Nat.sub_lt_sub_left hidx_lt (Nat.lt_succ_self _))
          ⟨hidx1.symm ▸ Nat.succ_le_of_lt hidx_lt, hst⟩)) ?_
  intro _ hNext
  let v : BitVec 64 := (vs.tarjan_reach[j.toNat]'hj_tr).setWidth 64
  have hskip : ScanState F F0 hp h1 vs1 R mj :=
    ⟨h, ext, vs, hcfg, hcv, hfl, ⟨F_cur, hinv⟩, hgu, hml⟩
  refine ls_jnz_ult (fun hv_lt0 => ?_) (fun _ => head_wp_jump rfl rfl (hNext _ _ hskip))
  have hv_lt : v.toNat < h.cur_vars.toNat := (hcv.trans hcv1).symm ▸ hv_lt0
  have hv_mv : v.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hv_lt hinv.lengths.cur_vars_le
  have hv30 : v.toNat < 2 ^ 30 :=
    Nat.lt_trans hv_mv (Nat.lt_of_lt_of_le hinv.lengths.max_vars_lt (by decide))
  have h2v_lt : 2 * v.toNat < vs.values.length :=
    hinv.lengths.values_len.symm ▸ Nat.mul_lt_mul_of_pos_left hv_mv (by decide)
  refine ls_ld_fl (congrArg FullHdrCfg.flags hcfg) (hinv.lengths.flags_len.symm ▸ hv_mv) hml <|
    head_wp_and rfl rfl <| ls_jnz_ne rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hNext _ _ hskip))
  refine ls_shl1_op <| ls_ld_vals (congrArg FullHdrCfg.values hcfg) (ls_shl1 hv30) h2v_lt hml <|
    head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| ls_jnz_eq rfl rfl (fun hv0 => ?_)
      (fun _ => head_wp_jump rfl rfl (hNext _ _ hskip))
  have hval0 : vs.values[2 * v.toNat]?.getD 0#8 = 0#8 := by
    rw [List.getElem?_eq_getElem h2v_lt, Option.getD_some]
    exact (bv8_sext32_eq0_iff_all _).mp hv0
  refine ls_ld_hdr (by decide) h.slice_fuel hml <| ls_jnz_eq rfl rfl
    (fun _ => scan_bt0_ret_wp hBt (Or.inr rfl) hcfg hcv hfl (luckySparseInvW_toOtfs hinv) hml
      fun r' h' ext' vs' m' hres hgu' hm' => hQ1 r' h' ext' vs' m' hres (hgu'.trans hgu) hm')
    (fun hfl_ne => ?_)
  let h_f : FullHdr := h.set_fuel (h.fuel - 1#64)
  have hinv_f : LuckySparseInvW F0 F_cur hp h_f ext vs := luckySparseInvW_set_fuel hinv _
  have hfl_f : h_f.fuel.toNat ≤ h1.fuel.toNat :=
    Nat.le_trans (bv64_sub1_toNat hfl_ne ▸ Nat.sub_le _ _) hfl
  refine ls_ld_hdr (by decide) h.slice_fuel hml <| head_wp_sub rfl rfl <|
    ls_st_hdr hF rfl (by decide) h.slice_fuel (h.set_fuel_toBytes _) hml rfl rfl fun mf hmf => ?_
  refine wp_join_group (ts := [i32])
    (fun xs mlit => xs.1.toNat / 2 = v.toNat ∧ (LuckyMem hp h_f ext vs ⋆ F hp h_f ⋆ R) mlit)
    ?_ (fun _ hLit => head_wp_jnz rfl
      (fun _ => ls_shl1_op <| head_wp_trunc rfl (by decide) <| head_wp_jump rfl rfl <| hLit _ _
        ⟨(congrArg (· / 2) (bv32_lit_bv_even hv30)).trans (Nat.mul_div_right _ (by decide)), hmf⟩)
      (fun _ => ls_shl1_op <| head_wp_trunc rfl (by decide) <| head_wp_or rfl rfl <|
        head_wp_jump rfl rfl <| hLit _ _ ⟨(congrArg (· / 2) (bv32_lit_bv_odd hv30)).trans
          (by rw [Nat.mul_add_div (by decide : 0 < 2)]; rfl), hmf⟩))
  rintro _ ⟨lit, ⟨⟩⟩ mlit ⟨hlit_v, hmlit⟩; rw [Blocks.get_here]; dsimp only
  obtain ⟨_, hnl_eq, hnl_mv, hnl_32, _, hnl_ft, hnl_fd⟩ := ls_nlvl_bounds hinv_f hv_lt hval0
  refine ls_ld_hdr (by decide) h_f.slice_cur_level hmlit <| head_wp_add rfl rfl <|
    ls_ld_hdr (by decide) h_f.slice_max_vars hmlit <|
    ls_jnz_ugt rfl rfl (fun hgt => absurd hgt (Nat.not_lt.mpr hnl_mv)) (fun _ => ?_)
  have hcfg_f : h1.CfgEq h_f := hcfg
  refine ls_st_ft (congrArg FullHdrCfg.frame_trail hcfg_f) hnl_ft hmlit fun mft hmft =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ls_st_fd_at hmft (congrArg FullHdrCfg.frame_dec hcfg_f) rfl hnl_fd fun mfd hmfd =>
    ls_st_hdr hF rfl (by decide) h_f.slice_cur_level (h_f.set_cur_level_toBytes _) hmfd rfl rfl
      fun md hmd => ?_
  refine scan_decide_prop_wp hAssign hProp hinv_f hv_lt hval0 hlit_v hmd ?_
  intro r1 h_asn1 h_p1 ext1 vs_asn1 vs_p1 mp1 hcfg_p1 _ hcv_p1 hcl_p1 hfl_p1 hinv_p1 htr1
    hte1 htrl1 hlvl1 hcf_p1 hgu_p1 hmp1
  have hcfg1_p1 : h1.CfgEq h_p1 := FullHdr.CfgEq.trans hcfg hcfg_p1
  have hcv1_p1 : h_p1.cur_vars = h1.cur_vars := hcv_p1.trans hcv
  have hfl1_p1 : h_p1.fuel.toNat ≤ h1.fuel.toNat := Nat.le_trans hfl_p1 hfl_f
  have hgu1' : vs_p1.glue_used[23]? = vs1.glue_used[23]? := hgu_p1.trans hgu
  refine ls_jnz_eq rfl rfl
    (fun _ => scan_bt0_ret_wp hBt (Or.inr rfl) hcfg1_p1 hcv1_p1 hfl1_p1
      (luckySparseInvW_toOtfs hinv_p1) hmp1 fun r' h' ext' vs' m' hr hgu' hm' =>
        hQ1 r' h' ext' vs' m' hr (hgu'.trans hgu1') hm')
    (fun _ => ?_)
  refine wp_join_group (ts := [i64]) (fun _ m_a => ScanState F F0 hp h1 vs1 R m_a)
    (fun _ _ m_a hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hNext _ _ hst)) ?_
  intro _ hAfter1
  refine ls_jnz_eq rfl rfl (fun hr1_eq => ?_) (fun _ => head_wp_jump rfl rfl
    (hAfter1 _ _ ⟨h_p1, ext1, vs_p1, hcfg1_p1, hcv1_p1, hfl1_p1, ⟨F_cur, hinv_p1⟩, hgu1', hmp1⟩))
  refine wp_join_group (ts := [i64]) (fun _ m_a => ScanState F F0 hp h1 vs1 R m_a)
    (fun _ _ m_a hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hAfter1 _ _ hst)) ?_
  intro _ hJbt
  refine ls_ld_hdr (by decide) h_p1.slice_cur_level hmp1 <| ls_jnz_ugt rfl rfl
    (fun hcl_gt1 => ?_) (fun hcl_le1 => ?_)
  · refine ls_ld_hdr (by decide) h_p1.slice_cur_level hmp1 <| head_wp_sub rfl rfl ?_
    have hcl_sub : (h_p1.cur_level - 1#64).toNat = h_f.cur_level.toNat := by
      rw [hcl_p1, Common.bv64_add_sub_cancel]
    have hsub1 : (h_p1.cur_level - 1#64).toNat = h_p1.cur_level.toNat - 1 :=
      Common.bv64_sub1_toNat (Nat.lt_trans (by decide) hcl_gt1)
    refine wp_call_of_spec _ _ (hBt _ mp1 _ X ?_)
    dsimp only [luckyBacktrackSpecWith, vals, Arg.val]
    refine ⟨F0, F_cur, h_p1, ext1, vs_p1, R, luckySparseInvW_toOtfs hinv_p1,
      hsub1.symm ▸ Nat.sub_le _ _,
      fun hlt => Nat.lt_of_lt_of_le hlt (Nat.le_trans hinv_p1.core.cur_level_le
        (Nat.le_trans hinv_p1.lengths.trail_end_le hinv_p1.lengths.cur_vars_le)), hmp1, ?_⟩
    intro h_b vs_b mb hcfg_b hcv_b hfl_b _ _ _ hbv_b hsp_b _ _ hgu23_b hmb
    have hinv_b : LuckySparseInvW F0 F_cur hp h_b ext1 vs_b := hsp_b hinv_p1
    have hcfg1_b : h1.CfgEq h_b := FullHdr.CfgEq.trans hcfg1_p1 hcfg_b
    have hcv1_b : h_b.cur_vars = h1.cur_vars := hcv_b.trans hcv1_p1
    have hfl1_b : h_b.fuel.toNat ≤ h1.fuel.toNat := hfl_b.symm ▸ hfl1_p1
    have hv_lt_b : v.toNat < h_b.cur_vars.toNat := (hcv_b.trans hcv_p1).symm ▸ hv_lt
    have hgu_b : vs_b.glue_used[23]? = vs1.glue_used[23]? := hgu23_b.trans hgu1'
    have hval0_b : vs_b.values[2 * v.toNat]?.getD 0#8 = 0#8 :=
      scan_backtrack_unassigned hlit_v hte1 htrl1 hlvl1 (hnl_eq ▸ hnl_32) htr1
        (Nat.mul_lt_mul_of_pos_left (hcv_p1.symm ▸ hv_lt) (by decide))
        fun l hl => hcl_sub ▸ hbv_b l hl
    refine ls_ld_hdr (by decide) h_b.slice_fuel hmb <| ls_jnz_eq rfl rfl
      (fun _ => scan_bt0_ret_wp hBt (Or.inr rfl) hcfg1_b hcv1_b hfl1_b
        (luckySparseInvW_toOtfs hinv_b) hmb fun r' h' ext' vs' m' hr hgu' hm' =>
          hQ1 r' h' ext' vs' m' hr (hgu'.trans hgu_b) hm')
      (fun hfl_ne_b => ?_)
    let h_b1 := h_b.set_fuel (h_b.fuel - 1#64)
    have hinv_b1 : LuckySparseInvW F0 F_cur hp h_b1 ext1 vs_b := luckySparseInvW_set_fuel hinv_b _
    have hfl1_b1 : h_b1.fuel.toNat ≤ h1.fuel.toNat :=
      Nat.le_trans (bv64_sub1_toNat hfl_ne_b ▸ Nat.sub_le _ _) hfl1_b
    obtain ⟨_, _, hnl_mv_b, _, _, hnl_ft_b, hnl_fd_b⟩ := ls_nlvl_bounds hinv_b1 hv_lt_b hval0_b
    refine ls_ld_hdr (by decide) h_b.slice_fuel hmb <| head_wp_sub rfl rfl <|
      ls_st_hdr hF rfl (by decide) h_b.slice_fuel (h_b.set_fuel_toBytes _) hmb rfl rfl
        fun mb1 hmb1 => ls_ld_hdr (by decide) h_b1.slice_cur_level hmb1 <| head_wp_add rfl rfl <|
      ls_ld_hdr (by decide) h_b1.slice_max_vars hmb1 <|
      ls_jnz_ugt rfl rfl (fun hgt => absurd hgt (Nat.not_lt.mpr hnl_mv_b)) (fun _ => ?_)
    have hcfg1_b1 : h1.CfgEq h_b1 := hcfg1_b
    refine ls_st_ft (congrArg FullHdrCfg.frame_trail hcfg1_b1) hnl_ft_b hmb1 fun mft2 hmft2 =>
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_xor rfl rfl <|
      ls_st_fd_at hmft2 (congrArg FullHdrCfg.frame_dec hcfg1_b1) rfl hnl_fd_b fun mfd2 hmfd2 =>
      ls_st_hdr hF rfl (by decide) h_b1.slice_cur_level (h_b1.set_cur_level_toBytes _) hmfd2 rfl rfl
        fun md2 hmd2 => head_wp_xor rfl rfl ?_
    refine scan_decide_prop_wp hAssign hProp hinv_b1 hv_lt_b hval0_b
      ((bv32_xor1_div2 lit).trans hlit_v) hmd2 ?_
    intro r2 _ h_p2 ext2 _ vs_p2 mp2 hcfg_p2 _ hcv_p2 _ hfl_p2 hinv_p2 _ _ _ _ _ hgu23_p2 hmp2
    have hcfg1_p2 : h1.CfgEq h_p2 := FullHdr.CfgEq.trans hcfg1_b hcfg_p2
    have hcv1_p2 := hcv_p2.trans hcv1_b
    have hfl1_p2 := Nat.le_trans hfl_p2 hfl1_b1
    have hgu2' := hgu23_p2.trans hgu_b
    exact ls_jnz_eq rfl rfl
      (fun _ => scan_bt0_ret_wp hBt (Or.inr rfl) hcfg1_p2 hcv1_p2 hfl1_p2
        (luckySparseInvW_toOtfs hinv_p2) hmp2 fun r' h' ext' vs' m' hr hgu' hm' =>
          hQ1 r' h' ext' vs' m' hr (hgu'.trans hgu2') hm')
      (fun _ => ls_jnz_eq rfl rfl
        (fun _ => scan_bt0_ret_wp hBt (Or.inl rfl) hcfg1_p2 hcv1_p2 hfl1_p2
          (luckySparseInvW_toOtfs hinv_p2) hmp2 fun r' h' ext' vs' m' hr hgu' hm' =>
            hQ1 r' h' ext' vs' m' hr (hgu'.trans hgu2') hm')
        (fun _ => head_wp_jump rfl rfl (hJbt _ _
          ⟨h_p2, ext2, vs_p2, hcfg1_p2, hcv1_p2, hfl1_p2, ⟨F_cur, hinv_p2⟩, hgu2', hmp2⟩)))
  · have hcl_eq1 : h_p1.cur_level = 1#64 := BitVec.eq_of_toNat_eq <|
      Nat.le_antisymm hcl_le1 ((congrArg BitVec.toNat hcl_p1).trans hnl_eq ▸
        Nat.succ_le_succ (Nat.zero_le _))
    refine wp_call_of_spec _ _ (hAna _ mp1 _ X ?_)
    dsimp only [luckyAnalyzeSpecWith, vals, Arg.val]
    refine ⟨F0, F_cur, h_p1, ext1, vs_p1, R, hinv_p1,
      (hcf_p1 hr1_eq).1, (hcf_p1 hr1_eq).2, hmp1, ?_⟩
    intro ra h_a ext_a vs_a ma hcfg_a hra hcv_a hfl_a h20_a h0_a h1_a hgu23_a hma
    have hcfg_a1 := hcfg1_p1.trans hcfg_a
    have hcv_a1 := hcv_a.trans hcv1_p1
    have hfl_a1 := Nat.le_trans hfl_a hfl1_p1
    have hgu_a1 := hgu23_a.trans hgu1'
    refine ls_jnz_eq rfl rfl (fun hra20 => ?_) (fun hne20 => ls_jnz_ne rfl rfl (fun hne1 => ?_)
      (fun hra1 => ?_))
    · obtain ⟨huns, hotfs⟩ := h20_a hra20
      exact head_wp_ret rfl <| hQ1 20#64 h_a ext_a vs_a ma
        { cfg_eq := hcfg_a1, m6 := hotfs.m6,
          base_lengths := luckyLengthsOk_toBase hotfs.lengths,
          ret_cases := Or.inr (Or.inr (Or.inr rfl)), fuel_le := hfl_a1,
          unsat_of_20 := fun _ => huns,
          on_02 := fun h => h.elim (fun h => by cases h) (fun h => by cases h),
          on_10 := fun h => (by cases h),
          strong_extra := fun _ => ⟨hcv_a1, hotfs.lengths.extend_len_le⟩ } hgu_a1 hma
    · have hra0 : ra = 0#64 := hra.elim id fun h => h.elim (fun h => absurd h hne1)
        (fun h => absurd h hne20)
      exact scan_bt0_ret_wp hBt (Or.inr rfl) hcfg_a1 hcv_a1 hfl_a1 (h0_a hra0) hma
        fun r' h' ext' vs' m' hr hgu' hm' => hQ1 r' h' ext' vs' m' hr (hgu'.trans hgu_a1) hm'
    · obtain ⟨hinv_a, hcl_lt⟩ := h1_a hra1
      have hcl0_a : h_a.cur_level = 0#64 := BitVec.eq_of_toNat_eq <|
        Nat.le_zero.mp (Nat.le_of_lt_succ (by rw [hcl_eq1] at hcl_lt; exact hcl_lt))
      refine wp_call_of_spec _ _ (hProp _ ma _ X ?_)
      dsimp only [luckyPropagateSpecWith, vals, Arg.val]
      refine ⟨F0, F_cur, h_a, ext_a, vs_a, R, hinv_a, hma, ?_⟩
      intro r3 h3 ext3 vs3 m3 hcfg3 _ hcv3 hcl3 _ hfl3 hinv3 _ hcf3 hgu23_3 hm3
      have hcfg31 := hcfg_a1.trans hcfg3
      have hcv31 := hcv3.trans hcv_a1
      have hfl31 := Nat.le_trans hfl3 hfl_a1
      have hgu31 := hgu23_3.trans hgu_a1
      refine ls_jnz_eq rfl rfl (fun hr3_1 => ?_) (fun _ => ls_jnz_eq rfl rfl
        (fun _ => scan_bt0_ret_wp hBt (Or.inr rfl) hcfg31 hcv31 hfl31
          (luckySparseInvW_toOtfs hinv3) hm3 fun r' h' ext' vs' m' hr hgu' hm' =>
            hQ1 r' h' ext' vs' m' hr (hgu'.trans hgu31) hm')
        (fun _ => head_wp_jump rfl rfl
          (hJbt _ _ ⟨h3, ext3, vs3, hcfg31, hcv31, hfl31, ⟨F_cur, hinv3⟩, hgu31, hm3⟩)))
      have huns : F0.Unsat :=
        reduceSparse_level0_unsat_of_conflict_ok hinv3.core (hcl3.trans hcl0_a) (hcf3 hr3_1).2
      exact ls_st_hdr hF rfl (by decide) h3.slice_inconsistent (h3.set_inconsistent_toBytes _) hm3
        rfl rfl fun m3' hm3' => head_wp_ret rfl <|
        hQ1 20#64 (h3.set_inconsistent 1#64) ext3 vs3 m3'
          { cfg_eq := hcfg31, m6 := hinv3.m6,
            base_lengths := luckyLengthsOk_toBase
              (luckyLengthsOk_set_inconsistent hinv3.lengths 1#64),
            ret_cases := Or.inr (Or.inr (Or.inr rfl)), fuel_le := hfl31,
            unsat_of_20 := fun _ => huns,
            on_02 := fun h => h.elim (fun h => by cases h) (fun h => by cases h),
            on_10 := fun h => (by cases h),
            strong_extra := fun _ => ⟨hcv31, hinv3.lengths.extend_len_le⟩ } hgu31 hm3'

public theorem kissat_lucky_scan_wp (Γ : Env)
    (hOrd : Γ.Has "kissat_lucky_order" luckyOrderSpec)
    (hAssign : Γ.Has "kissat_assign" luckyAssignSpec)
    (hBt : Γ.Has "kissat_backtrack" luckyBacktrackSpec)
    (hProp : Γ.Has "kissat_search_propagate" luckyPropagateSpec)
    (hAna : Γ.Has "kissat_analyze" Spec.Analyze.analyzeSpec) :
    ∀ a m Q X, luckyScanSpec a m Q X →
      Func.wp Γ kissat_lucky_scan_body a m Q X :=
  fun a m Q X hs =>
    kissat_lucky_scan_wp_framed Γ luckyEmpFrame (fun _ _ _ _ _ => rfl)
      (fun a' m' Q' X' h' => hOrd a' m' Q' X' (luckyOrderCallSpecWith_of_spec a' m' Q' X' h'))
      hAssign hBt hProp
      (fun a' m' Q' X' h' =>
        hAna a' m' Q' X' (luckyAnalyzeSpecWith_of_spec (fun _ _ _ _ _ => rfl) a' m' Q' X' h'))
      a m Q X (luckyScanSpec_le_luckyScanCallSpecWith a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
