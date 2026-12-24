/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.FailedLitSteps1
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-! # WP Soundness Proof for `kissat_analyze_failed_literal` (`Analyze`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem fl_lt_two_mul {a b : Nat} (h : a / 2 < b) : a < 2 * b := by
  have h1 : 2 * (a / 2) + 2 ≤ 2 * b := by
    rw [show 2 * (a / 2) + 2 = 2 * (a / 2 + 1) by rw [Nat.mul_add, Nat.mul_one]]
    exact Nat.mul_le_mul_left 2 h
  rw [← Nat.div_add_mod a 2]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt a (by decide)) _) h1
private theorem fl_mul4_eq (a : BitVec 64) : a * 4#64 = BitVec.ofNat 64 (4 * a.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem fl_zext64_eq1 (v : BitVec 32) : v.setWidth 64 = BitVec.ofNat 64 (1 * v.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [bv32_setWidth64_toNat, Nat.one_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))])
private theorem fl_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) : (a - 1#64).toNat = a.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ a.toNat from h))
private theorem fl_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem fl_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem fl_hdr_sl {hp : BitVec 64} {h0 : FullHdr} {v : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hh : h0.At hp = m1) : (bytes (hp + BitVec.ofNat 64 off) (Int.toBytes 8 v.toInt) ⋆
      (bytes hp (h0.toBytes.take off) ⋆
        bytes (hp + BitVec.ofNat 64 (off + 8)) (h0.toBytes.drop (off + 8)))) m1 := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact hsp ▸ (show bytes hp h0.toBytes m1 from hh)
private theorem fl_hdr_st_base {hp : BitVec 64} {h0 h1 : FullHdr} {v0 v : BitVec 64} {off : Nat}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
    Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0; have hr := store_cell64 v (fl_hdr_sl hoff hs hh)
  refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem fl_ld_arr {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (ht : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (hm : (P ⋆ array (t := t) a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array ht hi (sep_comm P _ ▸ hm)
private theorem fl_st_arr {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {v : Val t} {m : Mem 64} (ht : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (hm : (P ⋆ array (t := t) a xs) m) : storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array (t := t) a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let hs := store_array v ht hi (sep_comm P _ ▸ hm); ⟨hs.1, sep_comm _ P ▸ hs.2⟩
private theorem fl_ld_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (hm : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := fl_ld_l hm fun h1 => fl_ld_l h1 fun h2 => fl_ld_l h2 hl
private theorem fl_st_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (hm : (A ⋆ B ⋆ C ⋆ D) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  fl_st_l hm fun h1 => fl_st_l h1 fun h2 => fl_st_l h2 hs

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hp : BitVec 64}
  {h h' : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
  {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
private theorem fl_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h'.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (FlFocusMem hp h h' ext vs ⋆ F hp h' ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (fl_ld_l hm fun h0 => fl_ld_l h0 fun h1 =>
    fl_ld_l3 h1 fun h2 => fl_ld_l3 h2 fun h3 => fl_ld_l3 h3 fun h4 =>
      fl_ld_l h4 fun h5 => fl_ld_l h5 fun h6 => loadVal_cell64 (fl_hdr_sl hoff hs h6)) hk
private theorem fl_st_mcl0 {k : Expr Val Cont rs}
    (hF0 : F hp h = F hp (h.set_min_clr_len 0#64))
    (hm : (FlFocusMem hp h h ext vs ⋆ F hp h ⋆ R) m)
    (hk : ∀ m', (FlFocusMem hp h (h.set_min_clr_len 0#64) ext vs ⋆
      F hp (h.set_min_clr_len 0#64) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 272), ())⟩ fun p =>
      .store (t := i64) (.imm 0#64) (.var p.1) k) m :=
  let hs := fl_st_l hm fun h0 => fl_st_l h0 fun h1 => fl_st_l3 h1 fun h2 =>
    fl_st_l3 h2 fun h3 => fl_st_l3 h3 fun h4 => fl_st_l h4 fun h5 => fl_st_l h5
      (fl_hdr_st_base (v := 0#64) (by decide) (FullHdr.slice_min_clr_len h)
        (FullHdr.set_min_clr_len_toBytes h 0#64))
  head_wp_add rfl rfl ⟨hs.1, hk _ (hF0 ▸ hs.2)⟩
private theorem fl_ld_fdec1 {k : Val i32 → Expr Val Cont rs} (hi : 1 < vs.frame_dec.length)
    (hm : (FlFocusMem hp h h' ext vs ⋆ F hp h' ⋆ R) m) (hk : wp Γ Q X (k (vs.frame_dec[1]'hi)) m) :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm 1#32, ())⟩ fun s =>
      .let_ ⟨.mul i64, (.var s.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var h.frame_dec, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (fl_ld_l hm fun h0 => fl_ld_l h0 fun h1 =>
      fl_ld_l3 h1 (fl_ld_arr (t := i32) (by decide) hi)) hk
private theorem fl_ld_vals {idx : BitVec 32} {k : Val i8 → Expr Val Cont rs}
    (hi : idx.toNat < vs.values.length) (hm : (FlFocusMem hp h h' ext vs ⋆ F hp h' ⋆ R) m)
    (hk : wp Γ Q X (k (vs.values[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
      .let_ ⟨.add i64, (.var h.values, .var z.1, ())⟩ fun p => .load i8 (.var p.1) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_add rfl rfl <| head_wp_load rfl
    (congrArg (h.values + ·) (fl_zext64_eq1 idx) ▸ fl_ld_l hm fun h0 => fl_ld_l h0 fun h1 =>
      fl_ld_l3 h1 fun h2 => fl_ld_l3 h2 fun h3 => fl_ld_l3 h3 (fl_ld_arr (by decide) hi)) hk
private theorem fl_ld_u32 {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (4 * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (congrArg (base + ·) (fl_bv32_zext64_mul4 idx) ▸ hl) hk
private theorem fl_ld_lvl {idx : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hi : idx.toNat < vs.level.length) (hm : (FlFocusMem hp h h' ext vs ⋆ F hp h' ⋆ R) m) :
    wp Γ Q X (k (vs.level[idx.toNat]'hi)) m → wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var h.level, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  fl_ld_u32 (fl_ld_l hm fun h0 => fl_ld_l h0 fun h1 => fl_ld_l3 h1 fun h2 =>
    fl_ld_l3 h2 fun h3 => fl_ld_l h3 (fl_ld_arr (by decide) hi))
private theorem fl_ld_rsn {idx : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hi : idx.toNat < vs.reason.length) (hm : (FlFocusMem hp h h' ext vs ⋆ F hp h' ⋆ R) m) :
    wp Γ Q X (k (vs.reason[idx.toNat]'hi)) m →
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var h.reason, .var o.1, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  fl_ld_u32 (fl_ld_l hm fun h0 => fl_ld_l h0 fun h1 => fl_ld_l3 h1 fun h2 =>
    fl_ld_l3 h2 (fl_ld_arr (by decide) hi))
private theorem fl_st_tmp {idx : BitVec 64} {v : BitVec 32} {k : Expr Val Cont rs}
    (hi : idx.toNat < vs.tmp_lits.length) (hm : (FlFocusMem hp h h' ext vs ⋆ F hp h' ⋆ R) m)
    (hk : ∀ m', (FlFocusMem hp h h' ext { vs with tmp_lits := vs.tmp_lits.set idx.toNat v } ⋆
      F hp h' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var h.tmp_lits, .var o.1, ())⟩ fun p =>
      .store (t := i32) (.var v) (.var p.1) k) m := by
  have hs := fl_st_l hm fun h0 => fl_st_l h0 fun h1 => fl_st_l3 h1 fun h2 =>
    fl_st_l h2 (fl_st_arr (t := i32) (v := v) (by decide) hi)
  have haddr := congrArg (h.tmp_lits + ·) (fl_mul4_eq idx)
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨haddr ▸ hs.1, hk _ ?_⟩
  have h2 := haddr ▸ hs.2; dsimp only [FlFocusMem] at h2 ⊢; rw [flRest_set_tmp]; exact h2
private theorem fl_jnz_eq {n : Nat} {a vb : BitVec n} {b : Arg Val (.bits n)}
    {e1 e2 : Expr Val Cont rs} (hb : b.val = vb) (h1 : a = vb → wp Γ Q X e1 m)
    (h2 : a ≠ vb → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (.var a, b, ())⟩ fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_eq (va := a) (vb := vb) rfl hb <| head_wp_jnz rfl
    (fun ht => h1 (beq_iff_eq.mp ht)) (fun hf => h2 (beq_eq_false_iff_ne.mp hf))
private theorem fl_jnz_ne {n : Nat} {a vb : BitVec n} {b : Arg Val (.bits n)}
    {e1 e2 : Expr Val Cont rs} (hb : b.val = vb) (h1 : a ≠ vb → wp Γ Q X e1 m)
    (h2 : a = vb → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (.var a, b, ())⟩ fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ne (va := a) (vb := vb) rfl hb <| head_wp_jnz rfl
    (fun ht => h1 (bne_iff_ne.mp ht)) (fun hf => h2 (bne_eq_false_iff_eq.mp hf))
private theorem fl_jnz_ult {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i64 .bool rfl, (.var a, .var b, ())⟩ fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.le_of_not_lt (of_decide_eq_false hf)))
end HeadKit

/-! ## 2. Pure Helpers for Early Exit, Unit Recording & Reason Lookup -/

private theorem fl_early_ret {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64} (hExtRefl : ∀ e, ExtRel e e)
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs)
    (hQ : ∀ r h' ext' vs' m', FailedLitPostRel ExtRel F0 F_cur hp h h' ext ext' vs vs' r →
      (FailedLitMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hm : (FlFocusMem hp h h ext vs ⋆ F hp h ⋆ R) m) : Q (0#64, ()) m :=
  hQ 0#64 h ext vs m
    { cfg_eq := rfl, m6 := hpre.m6, ext_w2a := hExtRefl ext, lengths := hpre.lengths
      ret_cases := Or.inl rfl, cur_vars_eq := rfl, arena_len_eq := rfl, wlen_eq := rfl
      fuel_eq := rfl, probing_eq := rfl, dense_mode_eq := rfl, oom_eq := rfl, extend_len_eq := rfl
      first_reducible_eq := rfl, arena_eq := rfl, frame_dec_eq := rfl, mrk_zero := hpre.mrk_zero
      cur_level_le := Nat.le_refl _, on_20 := fun h => by cases h
      on_0 := fun _ => hpre.core.toFailedLitOtfsCoreInvW, on_1 := fun h => by cases h }
    (by rwa [← flFocusMem_eq_failedLitMem rfl])
private def FlAfterUnit (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64) (h h_lp : FullHdr)
    (ext : List (BitVec 64)) (vs vs_lp : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (R : Mem 64 → Prop) (ucnt' : BitVec 64) (brk' : Bool) (m2 : Mem 64) : Prop :=
  ∃ h1 vs1, brk' = false ∧ FailedStateOk h h1 vs vs1 cut ∧ vs1.mark = vs_lp.mark ∧
    h1.min_clr_len = h_lp.min_clr_len ∧ vs1.work_stk1 = vs_lp.work_stk1 ∧
    ucnt'.toNat ≤ h.cur_vars.toNat ∧
    (∀ k < ucnt'.toNat, (vs1.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs1.tmp_lits[k]?.getD 0#32).toNat])) ∧
    (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m2
private theorem fl_unit_push_ok {F_cur : List (List Nat)} {cut : Nat} {ucnt t' : BitVec 64}
    {h h_lp : FullHdr} {vs vs_lp : ArrVals} {lit' : BitVec 32}
    (hok_lp : FailedStateOk h h_lp vs vs_lp cut) (huc_lt : ucnt.toNat < h.cur_vars.toNat)
    (huc_tmp : ucnt.toNat < vs_lp.tmp_lits.length) (hlit'_lt : lit'.toNat < 2 * h.cur_vars.toNat)
    (htrl_t' : (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat)
    (hmrk_t'_0 : vs_lp.mark[lit'.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hunres_1 : 1 = (flIdxs vs_lp.mark vs.trail (t'.toNat + 1)).length)
    (hact_t'_0 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (flLits vs_lp.mark vs.trail (t'.toNat + 1))))
    (htmp_ok : ∀ k < ucnt.toNat, (vs_lp.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_lp.tmp_lits[k]?.getD 0#32).toNat])) :
    let vs2 : ArrVals := { vs_lp with tmp_lits := vs_lp.tmp_lits.set ucnt.toNat (lit' ^^^ 1#32) }
    FailedStateOk h h_lp vs vs2 cut ∧ (ucnt + 1#64).toNat ≤ h.cur_vars.toNat ∧
    ∀ k < (ucnt + 1#64).toNat, (vs2.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs2.tmp_lits[k]?.getD 0#32).toNat]) := by
  intro vs2
  have hmv_lp : h_lp.max_vars = h.max_vars := by rw [hok_lp.hdr]; rfl
  have hunit_to : (lit' ^^^ 1#32).toNat = lit'.toNat ^^^ 1 := by rw [BitVec.toNat_xor]; rfl
  have hunit_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [(lit' ^^^ 1#32).toNat]) := by
    have hsng := flLits_eq_singleton_of_len1 (by rw [htrl_t']; exact hmrk_t'_0) hunres_1.symm
    rw [hsng, htrl_t'] at hact_t'_0; rwa [hunit_to]
  have huc1 : (ucnt + 1#64).toNat = ucnt.toNat + 1 := bv64_add1_toNat_lt huc_lt
  refine ⟨fl_stateOk_set_tmp hok_lp (tmp' := vs_lp.tmp_lits.set ucnt.toNat (lit' ^^^ 1#32))
    (by rw [List.length_set, hok_lp.len.tmp_lits_len, hmv_lp]), huc1.symm ▸ huc_lt, fun k hk => ?_⟩
  rw [huc1] at hk; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · dsimp only [vs2]; rw [List.getElem?_set_ne (Nat.ne_of_gt hlt)]; exact htmp_ok k hlt
  · dsimp only [vs2]; rw [List.getElem?_set_self huc_tmp, Option.getD_some]
    exact ⟨hunit_to.symm ▸ litNeg_lt_two_mul hlit'_lt, hunit_ent⟩
private theorem fl_nf_entails {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {failed : BitVec 32}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hfl_lt : failed.toNat < 2 * h.cur_vars.toNat) (hfl_val : failed.toNat < vs.values.length)
    (hfv_lvl : failed.toNat / 2 < vs.level.length) (hfv_rsn : failed.toNat / 2 < vs.reason.length)
    (hns : ¬ BitVec.sle ((vs.values[failed.toNat]'hfl_val).signExtend 32) 0#32 = true)
    (hlv1 : vs.level[failed.toNat / 2]'hfv_lvl = 1#32)
    (hrsn : vs.reason[failed.toNat / 2]'hfv_rsn = 0xFFFFFFFF#32) :
    (failed ^^^ 1#32).toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(failed ^^^ 1#32).toNat]) := by
  have hfl_val1 : vs.values[failed.toNat]?.getD 0#8 = 1#8 := by
    have hdom := hpre.core.vals_domain failed.toNat hfl_lt
    rw [List.getElem?_eq_getElem hfl_val, Option.getD_some] at hdom ⊢
    exact bv8_eq1_of_not_sle0 hdom hns
  have hfl_lvl1 : (vs.level[failed.toNat / 2]?.getD 0#32).toNat = 1 := by
    rw [List.getElem?_eq_getElem hfv_lvl, Option.getD_some, hlv1]; rfl
  have hfl_rsn : vs.reason[failed.toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hfv_rsn, Option.getD_some]; exact hrsn
  have hnf_to : (failed ^^^ 1#32).toNat = failed.toNat ^^^ 1 := by rw [BitVec.toNat_xor]; rfl
  rw [hnf_to]; exact ⟨litNeg_lt_two_mul hfl_lt, failedLit_not_failed_of_confl hpre.core hcl1
    hpre.conflict_ok (fl_trail_imp hpre.core hcl1 hfl_val1 hfl_lt hfl_lvl1 hfl_rsn)⟩
private theorem fl_rsn_cut_info {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {t' : BitVec 64} {lit' : BitVec 32} (hpre : FailedLitPre F0 F_cur cut hp h ext vs)
    (hok1 : FailedStateOk h h1 vs vs1 cut) (ht'_te : t'.toNat < h.trail_end.toNat)
    (htrl_t' : (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat)
    (hlit'_lt : lit'.toNat < 2 * h.cur_vars.toNat)
    (hmrk_t' : vs1.mark[lit'.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hlv_rsn : lit'.toNat / 2 < vs1.reason.length)
    (hrsn_ne_raw : vs1.reason[lit'.toNat / 2]'hlv_rsn ≠ 0xFFFFFFFF#32) :
    vs1.reason[lit'.toNat / 2]'hlv_rsn = vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 ∧
    t'.toNat < cut ∧
    (if (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then
      let ot := (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat
      ot < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [lit'.toNat, ot]) ∧
      (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t'.toNat, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
          (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[lit'.toNat / 2]?.getD 0#32).toNat)
     else
      let cref := (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat
      cref ∈ arenaClauseRefs h vs.arena ∧ arenaClauseGarb vs.arena cref = false ∧
      ∀ l ∈ arenaClauseLits vs.arena cref, l = lit'.toNat ∨
        ((vs.level[l / 2]?.getD 0#32).toNat = 0 ∧ vs.values[l]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t'.toNat, (vs.trail[m]?.getD 0#32).toNat = l ^^^ 1 ∧
          (vs.level[l / 2]?.getD 0#32).toNat ≤ (vs.level[lit'.toNat / 2]?.getD 0#32).toNat) := by
  have hrsn_eq1 : vs1.reason = vs.reason := by rw [hok1.vals]
  have hrsn_val : vs1.reason[lit'.toNat / 2]'hlv_rsn =
      vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 := by
    have h1' : lit'.toNat / 2 < vs.reason.length := by rw [← hrsn_eq1]; exact hlv_rsn
    rw [List.getElem?_eq_getElem h1', Option.getD_some]
    exact fl_list_getElem_congr hrsn_eq1 hlv_rsn h1' rfl
  have hrsn_ne : vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
    hrsn_val ▸ hrsn_ne_raw
  have ht'_cut : t'.toNat < cut := by
    obtain ⟨_, m_c, hm_cut, hm_eq'⟩ :=
      hok1.mb (lit'.toNat / 2) (Nat.div_lt_of_lt_mul hlit'_lt) hmrk_t'
    exact (hpre.core.trail_vars_nodup t'.toNat m_c ht'_te
      (Nat.lt_of_lt_of_le hm_cut hpre.core.cut_le) (by rw [htrl_t', hm_eq'])) ▸ hm_cut
  have hri := hpre.core.reason_inv_cut t'.toNat ht'_cut (by rwa [htrl_t'])
  rw [htrl_t'] at hri; exact ⟨hrsn_val, ht'_cut, hri⟩

/-! ## 3. Factored Prologue & Main Framed / Pure WP Proofs -/

private theorem fl_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem fl_prologue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (k : BitVec 64 → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (hExtRefl : ∀ e, ExtRel e e)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs)
    (hQ : ∀ r h' ext' vs' m', FailedLitPostRel ExtRel F0 F_cur hp h h' ext ext' vs vs' r →
      (FailedLitMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hm0 : (FlFocusMem hp h h ext vs ⋆ F hp h ⋆ R) m0)
    (hk : ∀ (hfd1 : 1 < vs.frame_dec.length),
      let nf := (vs.frame_dec[1]'hfd1) ^^^ 1#32
      h.cur_level.toNat = 1 → nf.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [nf.toNat]) →
      ∀ m_s0, (FlFocusMem hp h (h.set_min_clr_len 0#64) ext vs ⋆
        F hp (h.set_min_clr_len 0#64) ⋆ R) m_s0 →
      wp Γ Q X (k h.cur_vars nf h.values h.level h.reason h.mark h.trail h.tmp_lits
        h.arena h.work_stk1) m_s0) :
    let ldH (o : BitVec 64) (f : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      .let_ ⟨.add i64, (.var hp, .imm o, ())⟩ fun p => .load i64 (.var p.1) f
    let r0 : Expr Val Cont [i64] := .ret (.imm 0#64, ())
    wp Γ Q X (ldH 776#64 fun cv => ldH 160#64 fun cl =>
      .let_ ⟨.cmp .ne i64 .bool rfl, (.var cl, .imm 1#64, ())⟩ fun b0 => .jnz (.var b0.1) r0
       (.let_ ⟨.cmp .eq i64 .bool rfl, (.var cv, .imm 0#64, ())⟩ fun b1 => .jnz (.var b1.1) r0
         (ldH 840#64 fun fd => .let_ ⟨.sext 32 64, (.imm 1#32, ())⟩ fun p3s =>
          .let_ ⟨.mul i64, (.var p3s.1, .imm 4#64, ())⟩ fun p3o =>
          .let_ ⟨.add i64, (.var fd, .var p3o.1, ())⟩ fun p3 => .load i32 (.var p3.1) fun fl =>
          .let_ ⟨.lshr i32, (.var fl, .imm 1#32, ())⟩ fun fv =>
          .let_ ⟨.xor i32, (.var fl, .imm 1#32, ())⟩ fun nf =>
          .let_ ⟨.zext 32 64, (.var fv.1, ())⟩ fun zfv =>
          .let_ ⟨.cmp .uge i64 .bool rfl, (.var zfv.1, .var cv, ())⟩ fun b2 => .jnz (.var b2.1) r0
           (ldH 64#64 fun vs => ldH 80#64 fun lv => ldH 88#64 fun rs =>
            .let_ ⟨.zext 32 64, (.var fl, ())⟩ fun zfl =>
            .let_ ⟨.add i64, (.var vs, .var zfl.1, ())⟩ fun pv => .load i8 (.var pv.1) fun vf =>
            .let_ ⟨.trunc 32 8, (.imm 0#32, ())⟩ fun t0 =>
            .let_ ⟨.sext 8 32, (.var vf, ())⟩ fun sv =>
            .let_ ⟨.sext 8 32, (.var t0.1, ())⟩ fun st0 =>
            .let_ ⟨.cmp .sle i32 .bool rfl, (.var sv.1, .var st0.1, ())⟩ fun b3 =>
            .jnz (.var b3.1) r0
             (.let_ ⟨.zext 32 64, (.var fv.1, ())⟩ fun z1 =>
              .let_ ⟨.mul i64, (.var z1.1, .imm 4#64, ())⟩ fun ol =>
              .let_ ⟨.add i64, (.var lv, .var ol.1, ())⟩ fun pl => .load i32 (.var pl.1) fun lf =>
              .let_ ⟨.cmp .ne i32 .bool rfl, (.var lf, .imm 1#32, ())⟩ fun b4 => .jnz (.var b4.1) r0
               (.let_ ⟨.zext 32 64, (.var fv.1, ())⟩ fun z2 =>
                .let_ ⟨.mul i64, (.var z2.1, .imm 4#64, ())⟩ fun ors =>
                .let_ ⟨.add i64, (.var rs, .var ors.1, ())⟩ fun prs =>
                .load i32 (.var prs.1) fun rf =>
                .let_ ⟨.cmp .ne i32 .bool rfl, (.var rf, .imm 0xFFFFFFFF#32, ())⟩ fun b5 =>
                .jnz (.var b5.1) r0
                 (ldH 72#64 fun mk => ldH 96#64 fun tr => ldH 136#64 fun tm =>
                  ldH 112#64 fun ar => ldH 848#64 fun an =>
                  .let_ ⟨.add i64, (.var hp, .imm 272#64, ())⟩ fun p12 =>
                  .store (t := i64) (.imm 0#64) (.var p12.1)
                    (k cv nf.1 vs lv rs mk tr tm ar an)))))))) m0 := by
  dsimp only
  have hcv_le := hpre.lengths.cur_vars_le
  have hret : wp Γ Q X (.ret (.imm 0#64, ())) m0 :=
    head_wp_ret rfl (fl_early_ret hExtRefl hpre hQ hm0)
  refine fl_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm0 <|
    fl_ld_hdr (by decide) (FullHdr.slice_cur_level h) hm0 <|
    fl_jnz_ne (vb := 1#64) rfl (fun _ => hret) fun hcl_eq =>
    fl_jnz_eq (vb := 0#64) rfl (fun _ => hret) fun hcv_ne => ?_
  have hcl1 : h.cur_level.toNat = 1 := hcl_eq ▸ rfl
  have hcv_pos : 0 < h.cur_vars.toNat :=
    Nat.pos_of_ne_zero fun hz => hcv_ne (BitVec.eq_of_toNat_eq hz)
  have hfd1_len : 1 < vs.frame_dec.length :=
    hpre.lengths.frame_dec_len.symm ▸ Nat.add_lt_add_right (Nat.lt_of_lt_of_le hcv_pos hcv_le) 1
  let failed := vs.frame_dec[1]'hfd1_len; let fv := failed >>> (1 : Nat)
  have hfv_to : fv.toNat = failed.toNat / 2 := bv32_shr1_toNat failed
  refine fl_ld_hdr (by decide) (FullHdr.slice_frame_dec h) hm0 <| fl_ld_fdec1 hfd1_len hm0 <|
    head_wp_lshr_imm (va := failed) (c := 1) rfl rfl <|
    head_wp_xor (va := failed) (vb := 1#32) rfl rfl <| head_wp_zext (va := fv) rfl (by decide) <|
    head_wp_cmp_uge (va := fv.setWidth 64) (vb := h.cur_vars) rfl rfl <|
    head_wp_jnz rfl (fun _ => hret) fun hfv_f => ?_
  have hfv_lt : failed.toNat / 2 < h.cur_vars.toNat := by
    rw [← hfv_to, ← bv32_setWidth64_toNat fv]; exact Nat.lt_of_not_ge (of_decide_eq_false hfv_f)
  have hfl_lt : failed.toNat < 2 * h.cur_vars.toNat := fl_lt_two_mul hfv_lt
  have hfl_val : failed.toNat < vs.values.length :=
    hpre.lengths.values_len.symm ▸ Nat.lt_of_lt_of_le hfl_lt (Nat.mul_le_mul_left 2 hcv_le)
  have hfv_lvl : fv.toNat < vs.level.length :=
    hpre.lengths.level_len.symm ▸ hfv_to.symm ▸ Nat.lt_of_lt_of_le hfv_lt hcv_le
  have hfv_rsn : fv.toNat < vs.reason.length :=
    hpre.lengths.reason_len.symm ▸ hfv_to.symm ▸ Nat.lt_of_lt_of_le hfv_lt hcv_le
  refine fl_ld_hdr (by decide) (FullHdr.slice_values h) hm0 <|
    fl_ld_hdr (by decide) (FullHdr.slice_level h) hm0 <|
    fl_ld_hdr (by decide) (FullHdr.slice_reason h) hm0 <| fl_ld_vals hfl_val hm0 <|
    head_wp_trunc_lit (v := 0#8) (by decide) rfl <|
    head_wp_sext (va := vs.values[failed.toNat]'hfl_val) rfl (by decide) <|
    head_wp_sext_lit (v := 0#32) (by decide) rfl <|
    head_wp_cmp_sle (va := (vs.values[failed.toNat]'hfl_val).signExtend 32) (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun _ => hret) fun hns0 => fl_ld_lvl hfv_lvl hm0 <|
    fl_jnz_ne (vb := 1#32) rfl (fun _ => hret) fun hlv1 => fl_ld_rsn hfv_rsn hm0 <|
    fl_jnz_ne (vb := 0xFFFFFFFF#32) rfl (fun _ => hret) fun hrsn => ?_
  have hns : ¬ BitVec.sle ((vs.values[failed.toNat]'hfl_val).signExtend 32) 0#32 = true :=
    fun ht => Bool.noConfusion (hns0.symm.trans ht)
  have hfv_to' : (failed >>> (1 : Nat)).toNat = failed.toNat / 2 := hfv_to
  obtain ⟨hnf_lt, hnf_ent⟩ := fl_nf_entails hpre hcl1 hfl_lt hfl_val
    (hfv_to ▸ hfv_lvl) (hfv_to ▸ hfv_rsn) hns
    (by simpa only [hfv_to'] using hlv1) (by simpa only [hfv_to'] using hrsn)
  refine fl_ld_hdr (by decide) (FullHdr.slice_mark h) hm0 <|
    fl_ld_hdr (by decide) (FullHdr.slice_trail h) hm0 <|
    fl_ld_hdr (by decide) (FullHdr.slice_tmp_lits h) hm0 <|
    fl_ld_hdr (by decide) (FullHdr.slice_arena h) hm0 <|
    fl_ld_hdr (by decide) (FullHdr.slice_work_stk1 h) hm0 <|
    fl_st_mcl0 (hF hp h (h.set_min_clr_len 0#64) rfl rfl rfl) hm0 fun m_s0 hm_s0 =>
      hk hfd1_len hcl1 hnf_lt hnf_ent m_s0 hm_s0

/-- Parametric framed `Func.wp` proof for `Src.Analyze.kissat_analyze_failed_literal_body`. -/
public theorem kissat_analyze_failed_literal_wp_framed (Γ : Env)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {P_w : List (List Nat) → FullHdr → List (BitVec 32) → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    (hPw_hdr : ∀ F_cur h1 h2 ar, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars →
      h2.arena_len = h1.arena_len → h2.wlen = h1.wlen → h2.oom = h1.oom →
      P_w F_cur h1 ar → P_w F_cur h2 ar)
    (hReset : ∀ a m Q X, flResetSpecWith F a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X)
    (hBump : ∀ a m Q X, flBumpSpecWith F ExtRel a m Q X →
      Γ "kissat_bump_analyzed" [i64, .bool] [] a m Q X)
    (hBt : ∀ a m Q X, flBacktrack0SpecWith F P_w a m Q X →
      Γ "kissat_backtrack_without_updating_phases" [i64, i64] [] a m Q X)
    (hAssign : ∀ a m Q X, flAssign0SpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hTick : ∀ a m Q X, flHdrVoidSpecWith F [] a m Q X →
      Γ "kissat_tick_reluctant" [i64] [] a m Q X)
    (hEma : ∀ a m Q X, flHdrVoidSpecWith F [i64] a m Q X →
      Γ "kissat_update_smooth" [i64, i64] [] a m Q X) :
    ∀ a m Q X, failedLitCallSpecWith F P_w ExtRel a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_failed_literal_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, cut, h, ext, vs, R, hpre, hPw, hm0, hQ⟩
  have hmv_lt := hpre.lengths.max_vars_lt
  have hcv_le := hpre.lengths.cur_vars_le; have hte_le := hpre.lengths.trail_end_le
  rw [← flFocusMem_eq_failedLitMem rfl] at hm0
  let body (cv : BitVec 64) (nf : BitVec 32)
      (vals lvl rsns mrk trl tmp ar ana : BitVec 64) : Expr Val Cont [i64] :=
    .group (sig := [[i64, .bool]]) (fun _ => .cons (fun p =>
      .let_ ⟨.add i64, (.var hp, .imm 144#64, ())⟩ fun pt => .load i64 (.var pt.1) fun te =>
      .group (sig := [[i64, i64, .bool, i64, i32, .bool]])
        (fun _ => flPostLoopBlock hp vals tmp cv nf) fun Jexit =>
      .group (sig := [[i64, i64, .bool, i64, i32, .bool]]) (fun Jlp => .cons (fun s =>
        let jx := fun a b c d e f => Expr.jump Jexit.1 (a, b, c, d, e, f, ())
        .jnz (.var s.2.2.1)
          (jx (.var s.1) (.var s.2.1) (.var s.2.2.1) (.var s.2.2.2.1)
            (.var s.2.2.2.2.1) (.var s.2.2.2.2.2.1))
        (.jnz (.var s.2.2.2.2.2.1)
          (jx (.var s.1) (.var s.2.1) (.var s.2.2.1) (.var s.2.2.2.1)
            (.var s.2.2.2.2.1) (.var s.2.2.2.2.2.1))
        (.group (sig := [[i64, .bool, i32]]) (fun _ => .cons (fun r =>
          .jnz (.var r.2.1)
            (jx (.var s.1) (.var s.2.1) (.var s.2.2.1) (.var r.1) (.var s.2.2.2.2.1) (.imm true))
          (.let_ ⟨.cmp .eq i32 .bool rfl, (.var r.2.2.1, .imm 0xFFFFFFFF#32, ())⟩ fun bf =>
           .jnz (.var bf.1)
            (jx (.var s.1) (.var s.2.1) (.var s.2.2.1) (.var r.1) (.var s.2.2.2.2.1) (.imm true))
           (.group (sig := [[i64, i32, .bool]]) (fun _ => .cons (fun a =>
             .let_ ⟨.lshr i32, (.var r.2.2.1, .imm 1#32, ())⟩ fun lv =>
             .let_ ⟨.zext 32 64, (.var lv.1, ())⟩ fun zlv =>
             .let_ ⟨.mul i64, (.var zlv.1, .imm 4#64, ())⟩ fun ol =>
             .let_ ⟨.add i64, (.var rsns, .var ol.1, ())⟩ fun pr => .load i32 (.var pr.1) fun rsn =>
             .let_ ⟨.cmp .eq i32 .bool rfl, (.var rsn, .imm 0xFFFFFFFF#32, ())⟩ fun br =>
             .jnz (.var br.1)
              (jx (.var s.1) (.var a.1) (.var s.2.2.1) (.var r.1) (.var a.2.1) (.imm true))
             (.group (sig := [[i64, .bool, .bool]]) (fun _ => .cons (fun b =>
               .jnz (.var b.2.1)
                (jx (.var b.1) (.var a.1) (.var b.2.1) (.var r.1) (.var a.2.1) (.var b.2.2.1))
               (.jnz (.var b.2.2.1)
                (jx (.var b.1) (.var a.1) (.var b.2.1) (.var r.1) (.var a.2.1) (.var b.2.2.1))
               (.let_ ⟨.cmp .eq i64 .bool rfl, (.var b.1, .imm 0#64, ())⟩ fun bu =>
                .jnz (.var bu.1)
                  (jx (.var b.1) (.var a.1) (.var b.2.1) (.var r.1) (.var a.2.1) (.imm true))
                (.let_ ⟨.sub i64, (.var b.1, .imm 1#64, ())⟩ fun u1 =>
                 .jump Jlp.1 (.var u1.1, .var a.1, .var b.2.1,
                   .var r.1, .var a.2.1, .var b.2.2.1, ()))))) .nil) fun Jrsn =>
               .let_ ⟨.and i32, (.var rsn, .imm 0x80000000#32, ())⟩ fun ba =>
               .let_ ⟨.cmp .ne i32 .bool rfl, (.var ba.1, .imm 0#32, ())⟩ fun bn =>
               .jnz (.var bn.1)
                 (flRsnBinExpr hp mrk lvl ana cv s.1 a.1 r.1 s.2.2.1 a.2.2.1 nf a.2.1 rsn
                   Jexit.1 Jrsn.1)
                 (flRsnLargeExpr hp mrk lvl ar ana cv s.1 a.1 r.1 s.2.2.1 a.2.2.1 nf r.2.2.1 a.2.1
                   rsn Jexit.1 Jrsn.1))) .nil) fun Jafter =>
             .let_ ⟨.cmp .eq i64 .bool rfl, (.var s.1, .imm 1#64, ())⟩ fun b0 =>
             .jnz (.var b0.1)
               (.let_ ⟨.xor i32, (.var r.2.2.1, .imm 1#32, ())⟩ fun x0 =>
                .let_ ⟨.cmp .ult i64 .bool rfl, (.var s.2.1, .var cv, ())⟩ fun b1 =>
                .jnz (.var b1.1)
                  (.let_ ⟨.mul i64, (.var s.2.1, .imm 4#64, ())⟩ fun o1 =>
                   .let_ ⟨.add i64, (.var tmp, .var o1.1, ())⟩ fun p1 =>
                   .store (t := i32) (.var x0.1) (.var p1.1)
                     (.let_ ⟨.add i64, (.var s.2.1, .imm 1#64, ())⟩ fun u1 =>
                      .jump Jafter.1 (.var u1.1, .var x0.1, .var r.2.1, ())))
                  (jx (.var s.1) (.var s.2.1) (.var s.2.2.1) (.var r.1) (.var x0.1) (.imm true)))
               (.jump Jafter.1 (.var s.2.1, .var s.2.2.2.2.1, .var r.2.1, ()))))) .nil) fun Jfind =>
          flFindLitExpr mrk trl cv s.2.2.2.1 s.2.2.2.2.2.1 Jfind.1))) .nil)
      fun Jlp => .jump Jlp.1 (.var p.1, .imm 0#64, .var p.2.1, .var te, .imm 0xFFFFFFFF#32,
        .imm false, ())) .nil)
    fun Jseed =>
      .let_ ⟨.add i64, (.var hp, .imm 528#64, ())⟩ fun pc => .load i64 (.var pc.1) fun ct =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var ct, .imm 1#64, ())⟩ fun bc =>
      .jnz (.var bc.1) (flSeedBinExpr hp mrk lvl ana cv nf Jseed.1)
        (flSeedLargeExpr hp mrk lvl ar ana cv nf Jseed.1)
  refine fl_func_wp rfl <|
    fl_prologue_wp body hExtRefl hF hpre hQ hm0 fun hfd1_len hcl1 hnf_lt hnf_ent m_s0 hm_s0 => ?_
  dsimp only [body]
  let h0 := h.set_min_clr_len 0#64; clear hm0
  have hok0 : FailedStateOk h h0 vs vs cut := fl_stateOk_init hpre.lengths hpre.mrk_zero
  refine wp_join_group (ts := [i64, .bool])
    (fun p m1 => FlSeedPost F_cur cut hp h ext vs F R p.1 p.2.1 m1) ?_ fun _ hJseed =>
    fl_ld_hdr (by decide) (FullHdr.slice_confl_type h0) hm_s0 <| fl_jnz_eq (vb := 1#64) rfl
        (fun hct1 => fl_seed_bin_wp hF hpre hcl1 hct1 rfl hok0 hm_s0
          fun un dn m1 hst => hJseed (un, dn, ()) m1 hst)
        (fun hct_ne => fl_seed_large_wp hF hpre hcl1 hct_ne rfl hok0 hm_s0
          fun un dn m1 hst => hJseed (un, dn, ()) m1 hst)
  rintro _ p m_sd ⟨h_sd, vs_sd, _, hok_sd, hact_sd, hm_sd⟩; rw [Blocks.get_here]
  have hte_sd : h_sd.trail_end = h.trail_end := by rw [hok_sd.hdr]; rfl
  refine fl_ld_hdr (by decide) (hte_sd ▸ FullHdr.slice_trail_end h_sd) hm_sd <|
    wp_join_group (ts := [i64, i64, .bool, i64, i32, .bool])
      (fun q mf => FlLoopInv F_cur cut hp h ext vs F R q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2.1 mf)
      (fun _ _ m_f ⟨_, _, hok_f, _, hucnt_le, htmp_f, _, hm_f⟩ =>
        fl_post_loop_wp hExtRefl hF hPw_hdr hReset hBump hBt hAssign hTick hEma hpre hPw
          hcl1 hnf_lt hnf_ent hQ hok_f hucnt_le htmp_f hm_f) fun Jexit hJexit =>
    wp_while_state (α := BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 32 × Bool)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ()))
      (fun s => s.2.2.2.1.toNat)
      (fun s m1 => FlLoopInv F_cur cut hp h ext vs F R s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.2 m1)
      (fun _ hJlp => head_wp_jump rfl rfl <|
        hJlp (p.1, 0#64, p.2.1, h.trail_end, 0xFFFFFFFF#32, false) m_sd
          ⟨h_sd, vs_sd, hok_sd, Nat.le_refl _, Nat.zero_le _,
            fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ hnd => hact_sd hnd, hm_sd⟩) ?_
  rintro _ s m1 ⟨h_lp, vs_lp, hok_lp, ht_le, hucnt_le, htmp_ok, hact_ok, hm1⟩ hcont
  rw [Blocks.get_here]
  let unres := s.1; let ucnt := s.2.1; let done := s.2.2.1
  let t := s.2.2.2.1; let unit := s.2.2.2.2.1; let err := s.2.2.2.2.2
  have hex0 : Jexit (unres, ucnt, done, t, unit, err, ()) m1 :=
    hJexit _ m1 ⟨h_lp, vs_lp, hok_lp, ht_le, hucnt_le, htmp_ok, hact_ok, hm1⟩
  refine head_wp_jnz (vc := s.2.2.1) rfl (fun _ => head_wp_jump rfl rfl hex0) fun hdone_f =>
    head_wp_jnz (vc := s.2.2.2.2.2) rfl (fun _ => head_wp_jump rfl rfl hex0) fun herr_f => ?_
  obtain ⟨hunres_len, hact_ent⟩ := hact_ok (by rw [herr_f]; rfl) (by rw [hdone_f]; rfl)
  have hunres_bd : unres.toNat ≤ h.cur_vars.toNat :=
    Nat.le_trans (hunres_len ▸ flIdxs_length_le _ _ _) (Nat.le_trans ht_le hte_le)
  refine wp_join_group (ts := [i64, .bool, i32])
    (fun r m_f => m_f = m1 ∧ if r.2.1 then r.1.toNat ≤ t.toNat
      else r.1.toNat < t.toNat ∧ (vs.trail[r.1.toNat]?.getD 0#32).toNat = r.2.2.1.toNat ∧
        r.2.2.1.toNat < 2 * h.cur_vars.toNat ∧ vs_lp.mark[r.2.2.1.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
        unres.toNat = (flIdxs vs_lp.mark vs.trail (r.1.toNat + 1)).length ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits vs_lp.mark vs.trail (r.1.toNat + 1))))
    ?_ fun _ hJfind => fl_find_lit_wp hpre hok_lp ht_le herr_f hunres_len hact_ent hm1
      fun t' err' lit' mf heq hf => hJfind (t', err', lit', ()) mf ⟨heq, hf⟩
  rintro _ r m_f ⟨hm_eq, hfind⟩; subst m_f; rw [Blocks.get_here]
  let t' := r.1; let err' := r.2.1; let lit' := r.2.2.1
  refine head_wp_jnz (vc := r.2.1) rfl (fun he => head_wp_jump rfl rfl <|
      hJexit (unres, ucnt, done, t', unit, true, ()) m1 ⟨h_lp, vs_lp, hok_lp,
        Nat.le_trans (by rw [ite_eq_left he] at hfind; exact hfind) ht_le,
        hucnt_le, htmp_ok, fun h => Bool.noConfusion h, hm1⟩) fun he_f => ?_
  rw [ite_eq_right (he_f ▸ Bool.false_ne_true)] at hfind
  obtain ⟨ht'_lt, htrl_t', hlit'_lt, hmrk_t'_0, hunres_t'_0, hact_t'_0⟩ := hfind
  have ht'_te : t'.toNat < h.trail_end.toNat := Nat.lt_of_lt_of_le ht'_lt ht_le
  refine fl_jnz_eq (vb := 0xFFFFFFFF#32) rfl (fun hff => absurd (congrArg BitVec.toNat hff)
    (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hlit'_lt (Nat.mul_le_mul_left 2 hcv_le))
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv_lt (by decide)) (by decide))))) fun _ =>
    wp_join_group (ts := [i64, i32, .bool])
      (fun a m2 => FlAfterUnit F_cur cut hp h h_lp ext vs vs_lp F R a.1 a.2.2.1 m2) ?_
      fun _ hJafter => ?_
  · rintro _ a m2 ⟨h1, vs1, _, hok1, hmrk1_eq, _, _, hucnt'_le, htmp_ok', hm2⟩
    rw [Blocks.get_here]
    have hmv_1 : h1.max_vars = h.max_vars := by rw [hok1.hdr]; rfl
    have hmrk_t' := hmrk1_eq.symm ▸ hmrk_t'_0
    have hmrk_t'_trl : vs1.mark[(vs.trail[t'.toNat]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 :=
      htrl_t'.symm ▸ hmrk_t'
    have hunres_t' := hmrk1_eq.symm ▸ hunres_t'_0; have hact_t' := hmrk1_eq.symm ▸ hact_t'_0
    have hlv_to : (lit' >>> (1 : Nat)).toNat = lit'.toNat / 2 := bv32_shr1_toNat lit'
    have hlv_rsn : lit'.toNat / 2 < vs1.reason.length := by
      rw [hok1.len.reason_len, hmv_1]
      exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hlit'_lt) hcv_le
    let rsn32 := vs1.reason[lit'.toNat / 2]'hlv_rsn
    have hrsn_get : vs1.reason[(lit' >>> (1 : Nat)).toNat]'(hlv_to.symm ▸ hlv_rsn) = rsn32 := by
      simp only [hlv_to, rsn32]
    refine head_wp_lshr_imm (va := lit') (c := 1) rfl rfl <|
      fl_ld_rsn (hlv_to.symm ▸ hlv_rsn) hm2 <| fl_jnz_eq (vb := 0xFFFFFFFF#32) rfl
        (fun _ => head_wp_jump rfl rfl <| hJexit (unres, a.1, done, t', a.2.1, true, ()) m2
          ⟨h1, vs1, hok1, Nat.le_of_lt ht'_te, hucnt'_le, htmp_ok',
            fun h => Bool.noConfusion h, hm2⟩) fun hrsn_ne0 => ?_
    obtain ⟨hrsn_val, ht'_cut, hri⟩ :=
      fl_rsn_cut_info hpre hok1 ht'_te htrl_t' hlit'_lt hmrk_t' hlv_rsn (hrsn_get ▸ hrsn_ne0)
    have hunres_t'_s : unres.toNat = (flIdxs vs1.mark vs.trail t'.toNat).length + 1 := by
      rw [flIdxs_succ_marked hmrk_t'_trl, List.length_cons] at hunres_t'; exact hunres_t'
    refine wp_join_group (ts := [i64, .bool, .bool])
      (fun b m3 => FlRsnPost F_cur cut t'.toNat hp h ext vs vs1.tmp_lits F R b.1 b.2.1 b.2.2.1 m3)
      ?_ fun _ hJrsn => ?_
    · rintro _ b m3 ⟨h3, vs3, hok3, htmp3, hrsn_ok, hm3⟩; rw [Blocks.get_here]
      have htmp3' := htmp3.symm ▸ htmp_ok'
      refine head_wp_jnz (vc := b.2.1) rfl (fun hd => head_wp_jump rfl rfl <|
          hJexit (b.1, a.1, b.2.1, t', a.2.1, b.2.2.1, ()) m3 ⟨h3, vs3, hok3, Nat.le_of_lt ht'_te,
            hucnt'_le, htmp3', (fun _ hnd' => by dsimp only at hnd'; rw [hd] at hnd'; cases hnd'),
            hm3⟩) fun hd =>
        head_wp_jnz (vc := b.2.2.1) rfl (fun he => head_wp_jump rfl rfl <|
          hJexit (b.1, a.1, b.2.1, t', a.2.1, b.2.2.1, ()) m3 ⟨h3, vs3, hok3, Nat.le_of_lt ht'_te,
            hucnt'_le, htmp3', (fun hne' => by dsimp only at hne'; rw [he] at hne'; cases hne'),
            hm3⟩) fun he => ?_
      obtain ⟨hu', hent3⟩ := hrsn_ok (by rw [he]; rfl) (by rw [hd]; rfl)
      have hpos : 0 < b.1.toNat := hu'.symm ▸ Nat.succ_pos _
      refine fl_jnz_eq (vb := 0#64) rfl
        (fun hz => absurd (congrArg BitVec.toNat hz) (Nat.ne_of_gt hpos)) fun _ =>
        head_wp_sub (va := b.1) (vb := 1#64) rfl rfl <| head_wp_jump rfl rfl <|
        hcont (b.1 - 1#64, a.1, b.2.1, t', a.2.1, b.2.2.1) m3 ht'_lt
          ⟨h3, vs3, hok3, Nat.le_of_lt ht'_te, hucnt'_le, htmp3',
            fun _ _ => ⟨by rw [fl_sub1_toNat hpos, hu', Nat.add_sub_cancel], hent3⟩, hm3⟩
    · refine head_wp_and (va := vs1.reason[(lit' >>> (1 : Nat)).toNat]'(hlv_to.symm ▸ hlv_rsn))
        (vb := 0x80000000#32) rfl rfl <| fl_jnz_ne (vb := 0#32) rfl (fun hbin => ?_) (fun hlg => ?_)
      · rw [hrsn_get] at hbin; rw [← hrsn_val, ite_eq_left hbin] at hri
        obtain ⟨hot_lt, hent_bin, hbin_src⟩ := hri
        exact hrsn_get.symm ▸ fl_rsn_bin_wp hF hpre hcl1 hok1 ht'_te ht'_cut
          htrl_t' hmrk_t'_trl hunres_t'_s hunres_bd hact_t' hucnt'_le htmp_ok'
          ⟨hot_lt, hent_bin, hbin_src.elim Or.inl
            fun ⟨m_ot, hm_ot_lt, hm_ot_eq, _⟩ => Or.inr ⟨m_ot, hm_ot_lt, hm_ot_eq⟩⟩ hm2
          (fun u uc dn tt un er mf hst => hJexit (u, uc, dn, tt, un, er, ()) mf hst)
          (fun u' dn' er' m3 hst => hJrsn (u', dn', er', ()) m3 hst)
      · rw [hrsn_get] at hlg; rw [ite_eq_right (fun h => absurd (hrsn_val ▸ hlg) h)] at hri
        obtain ⟨href, hng, hall⟩ := hri
        exact hrsn_get.symm ▸ fl_rsn_large_wp hF hpre hcl1 hok1 ht'_te ht'_cut
          htrl_t' hmrk_t'_trl hunres_t'_s hact_t' (congrArg BitVec.toNat hrsn_val)
          href hng (fun l hl => (hall l hl).elim Or.inl fun h => h.elim
            (fun h0 => Or.inr (Or.inl h0))
            fun ⟨m', hm', heq', _⟩ => Or.inr (Or.inr ⟨m', hm', heq'⟩)) hm2
          (fun u' dn' er' m3 hst => hJrsn (u', dn', er', ()) m3 hst)
  · refine fl_jnz_eq (a := unres) (vb := 1#64) rfl
      (fun hu1 => head_wp_xor (va := lit') (vb := 1#32) rfl rfl <|
        fl_jnz_ult (fun huc_lt => ?_) (fun _ => head_wp_jump rfl rfl <|
          hJexit (unres, ucnt, done, t', lit' ^^^ 1#32, true, ()) m1
            ⟨h_lp, vs_lp, hok_lp, Nat.le_of_lt ht'_te, hucnt_le, htmp_ok,
              fun h => Bool.noConfusion h, hm1⟩))
      (fun _ => head_wp_jump rfl rfl <| hJafter (ucnt, unit, err', ()) m1
        ⟨h_lp, vs_lp, he_f, hok_lp, rfl, rfl, rfl, hucnt_le, htmp_ok, hm1⟩)
    have hmv_lp : h_lp.max_vars = h.max_vars := by rw [hok_lp.hdr]; rfl
    have huc_tmp : ucnt.toNat < vs_lp.tmp_lits.length := by
      rw [hok_lp.len.tmp_lits_len, hmv_lp]; exact Nat.lt_of_lt_of_le huc_lt hcv_le
    obtain ⟨hok2, huc2, htmp2⟩ := fl_unit_push_ok hok_lp huc_lt huc_tmp hlit'_lt htrl_t' hmrk_t'_0
      (by rw [hu1] at hunres_t'_0; exact hunres_t'_0) hact_t'_0 htmp_ok
    exact fl_st_tmp huc_tmp hm1 fun m2 hm2 => head_wp_add (va := ucnt) (vb := 1#64) rfl rfl <|
      head_wp_jump rfl rfl <| hJafter (ucnt + 1#64, lit' ^^^ 1#32, err', ()) m2
        ⟨h_lp, _, he_f, hok2, rfl, rfl, rfl, huc2, htmp2, hm2⟩

/-- Pure small-footprint `Func.wp` proof for `Src.Analyze.kissat_analyze_failed_literal_body`
against `Spec.Analyze.anaFailedLitSpec`. -/
public theorem kissat_analyze_failed_literal_wp (Γ : Env)
    (hReset : ∀ a m Q X, resetAnalyzedSpec a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X)
    (hBump : ∀ a m Q X, bumpAnalyzedSpec a m Q X →
      Γ "kissat_bump_analyzed" [i64, .bool] [] a m Q X)
    (hBt : ∀ a m Q X, Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec a m Q X →
      Γ "kissat_backtrack_without_updating_phases" [i64, i64] [] a m Q X)
    (hAssign : ∀ a m Q X, assignAtLevel0Spec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hTick : ∀ a m Q X, hdrScratchVoidSpec [] a m Q X →
      Γ "kissat_tick_reluctant" [i64] [] a m Q X)
    (hEma : ∀ a m Q X, hdrScratchVoidSpec [i64] a m Q X →
      Γ "kissat_update_smooth" [i64, i64] [] a m Q X) :
    ∀ a m Q X, anaFailedLitSpec a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_failed_literal_body a m Q X :=
  fun a m Q X hspec =>
    let rfl6 := fun _ _ _ _ _ _ => rfl
    kissat_analyze_failed_literal_wp_framed Γ (F := analyzeEmpFrame)
      (P_w := fun _ _ _ => True) (ExtRel := M6ExtW2aRel) M6ExtW2aRel.refl rfl6
      (fun _ _ _ _ _ _ _ _ _ h => h)
      (fun a m Q X hs => hReset a m Q X (flResetSpecWith_of_spec rfl6 a m Q X hs))
      (fun a m Q X hs => hBump a m Q X (flBumpSpecWith_of_spec rfl6 a m Q X hs))
      (fun a m Q X hs => hBt a m Q X (flBacktrack0SpecWith_of_rawSpec rfl6 a m Q X hs))
      (fun a m Q X hs => hAssign a m Q X (flAssign0SpecWith_of_spec rfl6 a m Q X hs))
      (fun a m Q X hs => hTick a m Q X (flHdrVoidSpecWith_of_spec rfl6 a m Q X hs))
      (fun a m Q X hs => hEma a m Q X (flHdrVoidSpecWith_of_spec rfl6 a m Q X hs))
      a m Q X (failedLitSpec_le_framed a m Q X hspec)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
