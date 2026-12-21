/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndSteps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndSteps2
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Proof of `kissat_congruence_extract_and_clause`
(`Proofs.Congruence.kissat_congruence_extract_and_clause`)

Certifies `Src.Congruence.kissat_congruence_extract_and_clause` against canonical
`Spec.Congruence.congExtractAndClauseSpec` using pure `O(1)` `FC.Head` + `MemLemmas` combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Pure Separation & `FC.Head` Micro-Kit -/

private theorem ae_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem ae_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ae_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem ae_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn
  exact congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl
private theorem ae_addr8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [ae_bv32_zext64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]

section SepKit
variable {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {tmp mclr wsort scr : List (BitVec 32)}
  {lm : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem ae_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem ae_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem ae_mid_ld {A B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C) m) (hl : ∀ {m1}, B m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ae_ld_l hm fun h1 => ae_ld_l (sep_comm A B ▸ h1) hl
private theorem ae_mid_st {A B B' C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C) m) (hs : ∀ {m1}, B m1 → storeOk m1 t a ∧ B' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ B' ⋆ C) (storeMem m t a v) :=
  ae_st_l hm fun h1 =>
    let ⟨hok, h'⟩ := ae_st_l (sep_comm A B ▸ h1) hs; ⟨hok, sep_comm B' A ▸ h'⟩
private theorem ae_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem ae_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
      (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem ae_hdr_ld_base {val : BitVec 64} {off : Nat} {m0 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : h.At hp = m0) :
    loadVal m0 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m0 := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem ae_hdr_st_base {h1 : FullHdr} {v0 v : BitVec 64} {off : Nat} {m0 : Mem 64}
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

private theorem ae_ld_ws2 {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < vs.work_stk2.length) :
    loadVal m i32 (h.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.work_stk2[i]'hi) :=
  ae_mid_ld hm fun h0 => ae_ld_l (ae_carve_emit ▸ h0) fun h1 => loadVal_array (by decide) hi h1
private theorem ae_ld_ws1 {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < vs.work_stk1.length) :
    loadVal m i32 (h.work_stk1 + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.work_stk1[i]'hi) :=
  ae_mid_ld hm fun h0 => ae_arr_r (by decide) hi (ae_mem_eq_scan ▸ h0)
private theorem ae_ld_wvec {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < vs.watch_vec.length) :
    loadVal m i32 (h.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_vec[i]'hi) :=
  ae_mid_ld hm fun h0 => ae_ld_l (ae_mem_eq_scan ▸ h0) fun h1 => ae_ld_l h1 fun h2 =>
    ae_ld_l h2 fun h3 => ae_ld_l h3 fun h4 => ae_ld_l h4 fun h5 => ae_ld_l h5 fun h6 =>
      ae_ld_l h6 (ae_arr_r (by decide) hi)
private theorem ae_ld_tmp {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < tmp.length) :
    loadVal m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) = some (tmp[i]'hi) :=
  ae_mid_ld hm fun h0 => ae_ld_l (ae_carve_sort ▸ h0) fun h1 => loadVal_array (by decide) hi h1
private theorem ae_st_tmp {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < tmp.length)
    (v : BitVec 32) : storeOk m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) ∧
      (Eq (h.At hp) ⋆ ae_mem h vs (tmp.set i v) mclr wsort scr lm ⋆ R)
        (storeMem m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ae_mid_st hm fun h0 => by
    rw [ae_carve_sort] at h0; unfold ae_sort_mem at h0
    exact And.imp_right (ae_carve_sort.symm ▸ ·) <|
      ae_st_l h0 fun h1 => store_array (t := i32) v (by decide) hi h1
private theorem ae_st_mclr {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < mclr.length)
    (v : BitVec 32) : storeOk m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) ∧
      (Eq (h.At hp) ⋆ ae_mem h vs tmp (mclr.set i v) wsort scr lm ⋆ R)
        (storeMem m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ae_mid_st hm fun h0 => by
    rw [ae_carve_sort] at h0; unfold ae_sort_mem at h0
    exact And.imp_right (ae_carve_sort.symm ▸ ·) <|
      ae_st_l h0 fun h1 => ae_st_r (t := i32) v (by decide) hi h1
private theorem ae_st_lm {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < lm.length)
    (v : BitVec 8) : storeOk m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
      (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr (lm.set i v) ⋆ R)
        (storeMem m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  ae_mid_st hm fun h0 => by
    rw [ae_carve_clr] at h0; unfold ae_clr_mem at h0
    exact And.imp_right (ae_carve_clr.symm ▸ ·) <|
      ae_st_l h0 fun h1 => ae_st_r (t := i8) v (by decide) hi h1
end SepKit

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem ae_wp_hdr {h : FullHdr} {hp val : BitVec 64} {P R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ P ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl ⟨val, ae_ld_l hm fun a => ae_ld_l a (ae_hdr_ld_base hoff hs), hk⟩
private theorem ae_wp_st_hdr {h h1 : FullHdr} {hp v0 : BitVec 64} {P R : Mem 64 → Prop}
    {off : Nat} {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h.At hp) ⋆ P ⋆ R) m) (hk : ∀ m', (Eq (h1.At hp) ⋆ P ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store v (.var p.fst) k) m :=
  head_wp_add rfl rfl <|
    let hr := ae_st_l hm fun a => ae_st_l a (ae_hdr_st_base hoff hs hu); ⟨hr.1, hk _ hr.2⟩
private theorem ae_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (ae_addr4 base idx hn).symm ▸ hl, hk⟩
private theorem ae_wp_ld32_z {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| ae_wp_ld32 (ae_bv32_zext64_toNat idx) hl hk
private theorem ae_wp_st32_z {base : BitVec 64} {idx : BitVec 32} {v : Arg Val i32}
    {P : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) v.val))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .store v (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    let ha := ae_addr4 base (idx.setWidth 64) (ae_bv32_zext64_toNat idx)
    ⟨ha.symm ▸ hs.1, hk _ (ha.symm ▸ hs.2)⟩
private theorem ae_wp_st8_z {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hs : storeOk m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) ∧
      P (storeMem m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) (v.setWidth 8)))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var base, .var p0.fst, ())⟩ fun p1 =>
      .let_ ⟨.trunc 32 8, (.imm v, ())⟩ fun p2 => .store (.var p2.fst) (.var p1.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    let ha := ae_addr8 base idx; ⟨ha.symm ▸ hs.1, hk _ (ha.symm ▸ hs.2)⟩
private theorem ae_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem ae_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem ae_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
end HeadKit

/-! ## 2. Pure Helpers & Factored Pipeline Stages -/

private theorem ae_cands_push {work_stk2 tmp1 : List (BitVec 32)} {usz ncand mi : BitVec 32}
    (hm_lt : mi.toNat < usz.toNat) (hm_ws2 : mi.toNat < work_stk2.length)
    (hnc_tl : ncand.toNat < tmp1.length)
    (hca1 : aeCandsOk work_stk2 tmp1 usz.toNat ncand.toNat) :
    aeCandsOk work_stk2 (tmp1.set ncand.toNat (work_stk2[mi.toNat]'hm_ws2))
      usz.toNat (ncand.toNat + 1) := by
  intro q hq
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
  · rw [List.getElem?_set_ne (Nat.ne_of_lt hq').symm]; exact hca1 q hq'
  · rw [List.getElem?_set_self hnc_tl]
    exact ⟨mi.toNat, hm_lt, by rw [List.getElem?_eq_getElem hm_ws2, Option.getD_some]⟩

private theorem ae_shl1_add_bounds {x : BitVec 32} {mv : Nat} (hmx : mv < 2 * 2 ^ 28)
    (hx : x.toNat < 2 * mv) :
    ((x.setWidth 64) <<< (1 : Nat)).toNat = 2 * x.toNat ∧
    (((x.setWidth 64) <<< (1 : Nat)) + 1#64).toNat = 2 * x.toNat + 1 ∧
    2 * x.toNat < 4 * mv ∧ 2 * x.toNat + 1 < 4 * mv := by
  have h1 : 2 * x.toNat + 1 < 4 * mv := by
    have hle := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hx)
    rw [Nat.mul_succ, ← Nat.mul_assoc] at hle; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle
  have h4mv : 4 * mv < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide)
  have h0 : ((x.setWidth 64) <<< (1 : Nat)).toNat = 2 * x.toNat := by
    have hlt64 := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans h1 h4mv)
    rw [ae_bv64_shl1_nat_eq (ae_bv32_zext64_toNat x ▸ hlt64), ae_bv32_zext64_toNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have h2 : (((x.setWidth 64) <<< (1 : Nat)) + 1#64).toNat = 2 * x.toNat + 1 := by
    rw [ae_add64 (b := 1#64) (h0.symm ▸ Nat.lt_trans h1 h4mv), h0]; rfl
  exact ⟨h0, h2, Nat.lt_trans (Nat.lt_succ_self _) h1, h1⟩

private theorem ae_prologue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp g_len g_cap : BitVec 64} {usz : BitVec 32} {h : FullHdr} {P R : Mem 64 → Prop} {m0 : Mem 64}
    {e0 e1 e2 e3 : Expr Val Cont [i64]}
    {k : Tup Val [i64] → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (husz3 : 3 ≤ usz.toNat) (husz_le_max : usz.toNat ≤ 1000001)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat) (hg_le : g_len.toNat ≤ g_cap.toNat)
    (hm0 : (Eq (h.At hp) ⋆ P ⋆ R) m0) (hret : Q (g_len, ()) m0)
    (hk : wp Γ Q X (k (h.cur_vars <<< 1, ()) (usz - 1#32, ()) h.scratch_buf h.work_stk1
      h.work_stk2 h.tmp_lits h.min_clr h.wsort h.watch_vec h.watch_stk h.lit_mark) m0) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm 776, ())⟩ fun p0 => .load i64 (.var p0.fst) fun cv =>
      .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s1 =>
      .let_ ⟨.shl i64, (.var cv, .var s1.fst, ())⟩ fun nl =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var usz, .imm 3, ())⟩ fun c0 => .jnz (.var c0.fst) e0
      (.let_ ⟨.cmp .ugt i32 .bool rfl, (.var usz, .imm 1000001, ())⟩ fun c1 => .jnz (.var c1.fst) e1
       (.let_ ⟨.zext 32 64, (.var usz, ())⟩ fun u64 =>
        .let_ ⟨.cmp .ugt i64 .bool rfl, (.var u64.fst, .var cv, ())⟩ fun c2 => .jnz (.var c2.fst) e2
        (.let_ ⟨.sub i32, (.var usz, .imm 1, ())⟩ fun ar =>
         .let_ ⟨.cmp .ugt i64 .bool rfl, (.var g_len, .var g_cap, ())⟩ fun c3 =>
         .jnz (.var c3.fst) e3
         (.let_ ⟨.sub i64, (.var g_cap, .var g_len, ())⟩ fun rem =>
          .let_ ⟨.zext 32 64, (.var ar.fst, ())⟩ fun ar64 =>
          .let_ ⟨.add i64, (.imm 2, .var ar64.fst, ())⟩ fun need =>
          .let_ ⟨.cmp .ult i64 .bool rfl, (.var rem.fst, .var need.fst, ())⟩ fun c4 =>
          .jnz (.var c4.fst) (.ret (.var g_len, ()))
          (.let_ ⟨.add i64, (.var hp, .imm 920, ())⟩ fun a0 => .load i64 (.var a0.fst) fun r0 =>
           .let_ ⟨.add i64, (.var hp, .imm 848, ())⟩ fun a1 => .load i64 (.var a1.fst) fun r1 =>
           .let_ ⟨.add i64, (.var hp, .imm 856, ())⟩ fun a2 => .load i64 (.var a2.fst) fun r2 =>
           .let_ ⟨.add i64, (.var hp, .imm 136, ())⟩ fun a3 => .load i64 (.var a3.fst) fun r3 =>
           .let_ ⟨.add i64, (.var hp, .imm 240, ())⟩ fun a4 => .load i64 (.var a4.fst) fun r4 =>
           .let_ ⟨.add i64, (.var hp, .imm 408, ())⟩ fun a5 => .load i64 (.var a5.fst) fun r5 =>
           .let_ ⟨.add i64, (.var hp, .imm 104, ())⟩ fun a6 => .load i64 (.var a6.fst) fun r6 =>
           .let_ ⟨.add i64, (.var hp, .imm 120, ())⟩ fun a7 => .load i64 (.var a7.fst) fun r7 =>
           .let_ ⟨.add i64, (.var hp, .imm 808, ())⟩ fun a8 => .load i64 (.var a8.fst) fun r8 =>
             k nl ar r0 r1 r2 r3 r4 r5 r6 r7 r8)))))) m0 :=
  ae_wp_hdr (by decide) h.slice_cur_vars hm0 <|
  head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl <|
  ae_jnz_ult (fun hlt => absurd hlt (Nat.not_lt.mpr husz3)) fun _ =>
  ae_jnz_ugt (fun hgt => absurd hgt (Nat.not_lt.mpr husz_le_max)) fun _ =>
  head_wp_zext rfl (by decide) <|
  ae_jnz_ugt (fun hgt =>
    absurd (ae_bv32_zext64_toNat usz ▸ hgt) (Nat.not_lt.mpr husz_cv)) fun _ =>
  head_wp_sub rfl rfl <|
  ae_jnz_ugt (fun hgt => absurd hgt (Nat.not_lt.mpr hg_le)) fun _ =>
  head_wp_sub rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
  ae_jnz_ult (fun _ => head_wp_ret rfl hret) fun _ =>
  ae_wp_hdr (by decide) h.slice_scratch_buf hm0 <| ae_wp_hdr (by decide) h.slice_work_stk1 hm0 <|
  ae_wp_hdr (by decide) h.slice_work_stk2 hm0 <| ae_wp_hdr (by decide) h.slice_tmp_lits hm0 <|
  ae_wp_hdr (by decide) h.slice_min_clr hm0 <| ae_wp_hdr (by decide) h.slice_wsort hm0 <|
  ae_wp_hdr (by decide) h.slice_watch_vec hm0 <| ae_wp_hdr (by decide) h.slice_watch_stk hm0 <|
  ae_wp_hdr (by decide) h.slice_lit_mark hm0 hk

private theorem ae_phase1_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {usz : BitVec 32} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k_after : Tup Val [i32, i32] → Expr Val Cont [i64]}
    (hwb : WatchHdrBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (hlm_clr : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm0 : (Eq (h.At hp) ⋆ ae_mem h vs vs.tmp_lits vs.min_clr vs.wsort vs.scratch_buf
      vs.lit_mark ⋆ R) m0)
    (hk_after : ∀ ncand tmp1 lm1 mclr1 m1, ncand.toNat ≤ usz.toNat →
      tmp1.length = h.max_vars.toNat → lm1.length = 2 * h.max_vars.toNat →
      mclr1.length = h.max_vars.toNat → aeMarkInv h.max_vars.toNat vs.work_stk2 usz.toNat lm1 →
      aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lm1 →
      (∀ k, k < usz.toNat → lm1[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8) →
      aeCandsOk vs.work_stk2 tmp1 usz.toNat ncand.toNat →
      (Eq (h.At hp) ⋆ ae_mem h vs tmp1 mclr1 vs.wsort vs.scratch_buf lm1 ⋆ R) m1 →
      wp Γ Q X (k_after (ncand, usz, ())) m1) :
    wp Γ Q X (.group (sig := [[i32, i32]]) (fun J1 => .cons (fun p =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.snd.fst, .var usz, ())⟩ fun cm =>
      .jnz (.var cm.fst)
        (.let_ ⟨.zext 32 64, (.var p.snd.fst, ())⟩ fun m64 =>
         .let_ ⟨.mul i64, (.var m64.fst, .imm 4, ())⟩ fun mo =>
         .let_ ⟨.add i64, (.var h.work_stk2, .var mo.fst, ())⟩ fun mp =>
         .load i32 (.var mp.fst) fun bm =>
         .let_ ⟨.xor i32, (.var bm, .imm 1, ())⟩ fun nbm =>
         .let_ ⟨.zext 32 64, (.var nbm.fst, ())⟩ fun n64 =>
         .let_ ⟨.add i64, (.var h.lit_mark, .var n64.fst, ())⟩ fun lp =>
         .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun u1 =>
         .store (t := i8) (.var u1.fst) (.var lp.fst)
           (.group (sig := [[i32]]) (fun _J2 => .cons (fun q =>
              .let_ ⟨.add i32, (.var p.snd.fst, .imm 1, ())⟩ fun m1 =>
              .jump J1.fst (.var q.fst, .var m1.fst, ())) .nil) fun J2 =>
            .let_ ⟨.zext 32 64, (.var bm, ())⟩ fun b64 =>
            .let_ ⟨.mul i64, (.var b64.fst, .imm 4, ())⟩ fun bo =>
            .let_ ⟨.add i64, (.var h.work_stk1, .var bo.fst, ())⟩ fun bp =>
            .load i32 (.var bp.fst) fun deg =>
            .let_ ⟨.cmp .uge i32 .bool rfl, (.var deg, .var (usz - 1#32), ())⟩ fun hd =>
            .jnz (.var hd.fst)
              (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun nc64 =>
               .let_ ⟨.mul i64, (.var nc64.fst, .imm 4, ())⟩ fun nco =>
               .let_ ⟨.add i64, (.var h.tmp_lits, .var nco.fst, ())⟩ fun ncp =>
               .store (t := i32) (.var bm) (.var ncp.fst)
                 (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun nc64' =>
                  .let_ ⟨.mul i64, (.var nc64'.fst, .imm 4, ())⟩ fun nco' =>
                  .let_ ⟨.add i64, (.var h.min_clr, .var nco'.fst, ())⟩ fun dp =>
                  .let_ ⟨.zext 32 64, (.var nbm.fst, ())⟩ fun a =>
                  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun b =>
                  .let_ ⟨.shl i64, (.var a.fst, .var b.fst, ())⟩ fun sh =>
                  .let_ ⟨.add i64, (.var sh.fst, .imm 1, ())⟩ fun d =>
                  .let_ ⟨.mul i64, (.var d.fst, .imm 4, ())⟩ fun wo =>
                  .let_ ⟨.add i64, (.var h.watch_vec, .var wo.fst, ())⟩ fun wp_ =>
                  .load i32 (.var wp_.fst) fun d32 =>
                  .store (t := i32) (.var d32) (.var dp.fst)
                    (.let_ ⟨.add i32, (.var p.fst, .imm 1, ())⟩ fun nc1 =>
                     .jump J2.fst (.var nc1.fst, ()))))
              (.jump J2.fst (.var p.fst, ()))))
        (k_after p)) .nil) fun J1 => .jump J1.fst (.imm 0, .imm 0, ())) m0 := by
  have hmxs := hwb.max_vars_lt; unfold dimacsBound at hmxs
  have hcv_le := hwb.cur_vars_le
  have husz_mv : usz.toNat ≤ h.max_vars.toNat := Nat.le_trans husz_cv hcv_le
  have husz_2mv : usz.toNat ≤ 2 * h.max_vars.toNat :=
    Nat.le_trans husz_mv (Nat.le_mul_of_pos_left _ (by decide))
  have hlml : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws1l : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have htl0 : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hmclrl0 : vs.min_clr.length = h.max_vars.toNat := hlen .min_clr (by decide)
  refine wp_loop_inv (ts := [i32, i32])
    (fun p m1 => aePhase1Inv hp h vs usz R p.snd.fst p.fst m1)
    (fun p _ => usz.toNat - p.snd.fst.toNat)
    (fun _ hJ1 => head_wp_jump rfl rfl <| hJ1 (0#32, 0#32, ()) m0
      ⟨Nat.zero_le _, Nat.zero_le _, vs.tmp_lits, vs.lit_mark, vs.min_clr, htl0, hlml, hmclrl0,
       fun l hl hne => absurd (hlm_clr l hl) hne,
       ⟨fun _ hh => absurd hh (Nat.not_lt_zero _), fun l hl => Or.inl (hlm_clr l hl)⟩,
       fun _ hh => absurd hh (Nat.not_lt_zero _), hm0⟩)
    (fun _ p m1 hinv ih1 => ?_)
  rcases p with ⟨ncand, mi, ⟨⟩⟩
  obtain ⟨hm_le, hnc_le, tmp1, lm1, mclr1, htl1, hlml1, hmclrl1, hmk1, hpre1, hca1, hm1⟩ := hinv
  refine ae_jnz_ult ?_ fun hm_ge => ?_
  · intro hm_lt
    have hm_ws2 : mi.toNat < vs.work_stk2.length := hws2l.symm ▸ Nat.lt_of_lt_of_le hm_lt husz_2mv
    let bm := vs.work_stk2[mi.toNat]'hm_ws2
    have hbm_lt : bm.toNat < 2 * h.cur_vars.toNat := by
      have q := hws2_lt mi.toNat hm_lt; rwa [List.getElem?_eq_getElem hm_ws2, Option.getD_some] at q
    obtain ⟨hnot_lt2, hnot_lt, hnot_eq⟩ := ae_not_idx hws2_lt hcv_le hlml1 hm_lt hm_ws2
    rw [ae_bv32_zext64_toNat] at hnot_lt hnot_eq
    have hbm_ws1 : bm.toNat < vs.work_stk1.length :=
      hws1l.symm ▸ Nat.lt_of_lt_of_le hbm_lt (Nat.mul_le_mul_left 2 hcv_le)
    obtain ⟨hmk1', hpre1'⟩ := ae_phase1_mark hlml1 hmk1 hpre1 hm_lt hnot_eq hnot_lt
    have hm1_n : (mi + 1#32).toNat = mi.toNat + 1 :=
      ae_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hm_lt) usz.isLt)
    refine ae_wp_ld32_z (ae_ld_ws2 hm1 hm_ws2) <| head_wp_xor rfl rfl <|
      ae_wp_st8_z (ae_st_lm hm1 hnot_lt 1#8) fun m_lm hm_lm =>
      wp_join_group (ts := [i32])
        (fun pn mn => pn.fst.toNat ≤ mi.toNat + 1 ∧ ∃ t' c', t'.length = h.max_vars.toNat ∧
          c'.length = h.max_vars.toNat ∧ aeCandsOk vs.work_stk2 t' usz.toNat pn.fst.toNat ∧
          (Eq (h.At hp) ⋆ ae_mem h vs t' c' vs.wsort vs.scratch_buf
            (lm1.set (bm ^^^ 1#32).toNat 1#8) ⋆ R) mn)
        (fun _ pn mn ⟨hnc', t', c', htl', hmclrl', hca', hmn⟩ =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih1 (pn.fst, mi + 1#32, ()) mn
            (by dsimp only; rw [hm1_n]; exact Nat.sub_lt_sub_left hm_lt (Nat.lt_succ_self _))
            ⟨hm1_n ▸ Nat.succ_le_of_lt hm_lt, hm1_n ▸ hnc', t', _, c', htl',
             List.length_set.trans hlml1, hmclrl', hmk1', hm1_n ▸ hpre1', hca', hmn⟩)
        fun _ hJn => ae_wp_ld32_z (ae_ld_ws1 hm_lm hbm_ws1) <|
          head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl ?_ fun _ =>
            head_wp_jump rfl rfl <| hJn (ncand, ()) m_lm
              ⟨Nat.le_succ_of_le hnc_le, tmp1, mclr1, htl1, hmclrl1, hca1, hm_lm⟩
    intro _
    have hnc_lt : ncand.toNat < h.max_vars.toNat :=
      Nat.lt_of_le_of_lt hnc_le (Nat.lt_of_lt_of_le hm_lt husz_mv)
    have hnc_tl : ncand.toNat < tmp1.length := htl1.symm ▸ hnc_lt
    have hnc_mc : ncand.toNat < mclr1.length := hmclrl1.symm ▸ hnc_lt
    have hnc1 : (ncand + 1#32).toNat = ncand.toNat + 1 :=
      ae_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hnc_le hm_lt))
        usz.isLt)
    have hsh := ae_shl1_add_bounds hmxs (Nat.lt_of_lt_of_le hnot_lt2 (Nat.mul_le_mul_left 2 hcv_le))
    have hnot_wv2 : 2 * (bm ^^^ 1#32).toNat + 1 < vs.watch_vec.length := hwvl.symm ▸ hsh.2.2.2
    refine ae_wp_st32_z (ae_st_tmp hm_lm hnc_tl bm) fun m_t hm_t =>
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl <|
      head_wp_add rfl rfl <| ae_wp_ld32 hsh.2.1 (ae_ld_wvec hm_t hnot_wv2) ?_
    have hs := ae_st_mclr hm_t hnc_mc (vs.watch_vec[2 * (bm ^^^ 1#32).toNat + 1]'hnot_wv2)
    have ha := ae_addr4 h.min_clr (ncand.setWidth 64) (ae_bv32_zext64_toNat ncand)
    exact ⟨ha.symm ▸ hs.1, head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJn (ncand + 1#32, ()) _
      ⟨hnc1 ▸ Nat.succ_le_succ hnc_le, _, _, List.length_set.trans htl1,
       List.length_set.trans hmclrl1, hnc1 ▸ ae_cands_push hm_lt hm_ws2 hnc_tl hca1,
       ha.symm ▸ hs.2⟩⟩
  · have hm_eq : mi = usz := BitVec.eq_of_toNat_eq (Nat.le_antisymm hm_le hm_ge)
    subst mi
    have hbit0_ok : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lm1 :=
      ⟨hmk1, fun k hk => by rw [hpre1.1 k hk]; decide, fun l hl => by
        rcases hpre1.2 l hl with h | h <;> rw [h] <;> decide⟩
    exact hk_after ncand tmp1 lm1 mclr1 m1 hnc_le htl1 hlml1 hmclrl1 hmk1 hbit0_ok
      (fun k hk => hpre1.1 k hk) hca1 hm1

private theorem ae_clean_and_ret_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {hp : BitVec 64} {usz : BitVec 32} {g_len g_cap ret ticks : BitVec 64} {R : Mem 64 → Prop}
    {mp : Mem 64} (hwb : WatchHdrBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hout : aeCiOut maxA hp F_cur h vs usz.toNat g_len g_cap R ret h.res_sz mp)
    (hQ : ∀ ret rsz' tmp' lm' mclr' wsort' scr' m',
      let h' := h.set_res_sz rsz'
      let vs' := ((((vs.set .tmp_lits tmp').set .lit_mark lm').set .min_clr mclr').set
        .wsort wsort').set .scratch_buf scr'
      ArrLensOk h' congExtractAndArrs vs' → CongLitMarksClear h'.max_vars.toNat lm' →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx, idx < g_len.toNat → scr'[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
      (Eq (h'.At hp) ⋆ ArrSet h' congExtractAndArrs vs' ⋆ R) m' → Q (ret, ()) m') :
    wp Γ Q X (.group (sig := [[i32]]) (fun Jc => .cons (fun pm =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var pm.fst, .var usz, ())⟩ fun cm =>
      .jnz (.var cm.fst)
        (.let_ ⟨.zext 32 64, (.var pm.fst, ())⟩ fun m64 =>
         .let_ ⟨.mul i64, (.var m64.fst, .imm 4, ())⟩ fun mo =>
         .let_ ⟨.add i64, (.var h.work_stk2, .var mo.fst, ())⟩ fun mp_ =>
         .load i32 (.var mp_.fst) fun lit =>
         .let_ ⟨.xor i32, (.var lit, .imm 1, ())⟩ fun nl =>
         .let_ ⟨.zext 32 64, (.var nl.fst, ())⟩ fun nl64 =>
         .let_ ⟨.add i64, (.var h.lit_mark, .var nl64.fst, ())⟩ fun p =>
         .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 =>
         .store (t := i8) (.var z8.fst) (.var p.fst)
           (.let_ ⟨.add i32, (.var pm.fst, .imm 1, ())⟩ fun m1 => .jump Jc.fst (.var m1.fst, ())))
        (.let_ ⟨.add i64, (.var hp, .imm 1144, ())⟩ fun pr =>
         .store (t := i64) (.var ticks) (.var pr.fst) (.ret (.var ret, ())))) .nil)
      fun Jc => .jump Jc.fst (.imm 0, ())) mp := by
  obtain ⟨hrl, hrg, tmpc, lmc, mclrc, wsortc, scrc, htc, hlmc, hmcc, hwsc, hscrc, hpre_c, hhi_c,
    hseqc, hmkc, hmc⟩ := hout
  have hcv_le := hwb.cur_vars_le
  have husz_2mv : usz.toNat ≤ 2 * h.max_vars.toNat :=
    Nat.le_trans (Nat.le_trans husz_cv hcv_le) (Nat.le_mul_of_pos_left _ (by decide))
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have h_id : h.set_res_sz h.res_sz = h := by cases h; rfl
  refine wp_loop_inv (ts := [i32])
    (fun pk mk => aeCleanInv hp h vs usz.toNat h.res_sz tmpc mclrc wsortc scrc R pk.fst mk)
    (fun pk _ => usz.toNat - pk.fst.toNat)
    (fun _ hJc => head_wp_jump rfl rfl <| hJc (0#32, ()) mp
      ⟨Nat.zero_le _, lmc, hlmc, fun _ hh => absurd hh (Nat.not_lt_zero _), hmkc, hmc⟩)
    (fun _ pk mk ⟨hkc_le, lmk, hlmk, hclr_k, hinv_k, hmk⟩ ihc => ?_)
  let kc := pk.fst; rw [h_id] at hmk
  refine ae_jnz_ult ?_ fun hkc_ge => ?_
  · intro hkc_lt
    have hk_ws2 : kc.toNat < vs.work_stk2.length := hws2l.symm ▸ Nat.lt_of_lt_of_le hkc_lt husz_2mv
    obtain ⟨_, hnot_lt, hnot_eq⟩ := ae_not_idx hws2_lt hcv_le hlmk hkc_lt hk_ws2
    have hstep := ae_clear_step hkc_lt hws2_nd hnot_eq hnot_lt hclr_k hinv_k
    rw [ae_bv32_zext64_toNat] at hnot_lt hstep
    have hkcn : (kc + 1#32).toNat = kc.toNat + 1 :=
      ae_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hkc_lt) usz.isLt)
    refine ae_wp_ld32_z (ae_ld_ws2 hmk hk_ws2) <| head_wp_xor rfl rfl <|
      ae_wp_st8_z (ae_st_lm hmk hnot_lt 0#8) fun m_pk hm_pk =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ihc (kc + 1#32, ()) m_pk
        (by dsimp only; rw [hkcn]; exact Nat.sub_lt_sub_left hkc_lt (Nat.lt_succ_self _))
        ⟨hkcn ▸ Nat.succ_le_of_lt hkc_lt, _, List.length_set.trans hlmk,
         hkcn ▸ hstep.1, hstep.2, h_id.symm ▸ hm_pk⟩
  · rw [Nat.le_antisymm hkc_le hkc_ge] at hclr_k
    refine ae_wp_st_hdr (by decide) h.slice_res_sz (h.set_res_sz_toBytes ticks) hmk
      fun m_fin hm_fin => head_wp_ret rfl <|
        hQ ret ticks tmpc lmk mclrc wsortc scrc m_fin
          (ae_arrLens_out hlen htc hlmk hmcc hwsc hscrc)
          (ae_cleanup_clear hinv_k hclr_k) hrl hrg hpre_c hhi_c hseqc
          (by rw [← ae_mem_hdr_set_res_sz (rsz := ticks)] at hm_fin; exact hm_fin)

private theorem ae_ci_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {maxA alen : Nat} {F_cur : List (List Nat)} {h : FullHdr} {ar : List (BitVec 32)}
    {vs : ArrVals} {hp tick_lim g_len g_cap : BitVec 64} {usz ncand : BitVec 32}
    {tmps mclrs : List (BitVec 32)} {lm1 : List (BitVec 8)} {R : Mem 64 → Prop} {ms : Mem 64}
    {Jp : Cont [i64, i64]}
    (hwb : WatchHdrBounds h) (hcb : CongCapBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA) (hmaxA : maxA ≤ congAndArityMax)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat) (hnc_le : ncand.toNat ≤ usz.toNat)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map (fun j => (vs.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hts : tmps.length = h.max_vars.toNat) (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hmcs : mclrs.length = h.max_vars.toNat)
    (hcas : aeCandsOk vs.work_stk2 tmps usz.toNat ncand.toNat)
    (hbit0_ok : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lm1)
    (hpre1 : ∀ k, k < usz.toNat → lm1[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hms : (Eq (h.At hp) ⋆ ae_mem h vs tmps mclrs vs.wsort vs.scratch_buf lm1 ⋆ R) ms)
    (hJp : ∀ ret tk mp, aeCiOut maxA hp F_cur h vs usz.toNat g_len g_cap R ret h.res_sz mp →
      Jp (ret, tk, ()) mp) :
    let nlits := BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64
    let arity := usz - 1#32
    wp Γ Q X (.group (sig := [[i64, i64, i32, i32]]) (fun _Bc =>
        .cons (fun pb => .jump Jp (.var pb.fst, .var pb.snd.fst, ())) .nil) fun Bc =>
      .group (sig := [[i64, i64, i32, i32]]) (fun Lc => .cons (fun pl =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var pl.snd.snd.snd.fst, .var ncand, ())⟩ fun c0 =>
        .jnz (.var c0.fst)
          (.let_ ⟨.add i64, (.var pl.fst, .imm 2, ())⟩ fun g2 =>
           .let_ ⟨.zext 32 64, (.var arity, ())⟩ fun ar64 =>
           .let_ ⟨.add i64, (.var g2.fst, .var ar64.fst, ())⟩ fun req =>
           .let_ ⟨.cmp .ule i64 .bool rfl, (.var req.fst, .var g_cap, ())⟩ fun c1 =>
           .jnz (.var c1.fst)
             (.let_ ⟨.cmp .ult i64 .bool rfl, (.var pl.snd.fst, .var tick_lim, ())⟩ fun c2 =>
              .jnz (.var c2.fst)
                (.let_ ⟨.zext 32 64, (.var pl.snd.snd.snd.fst, ())⟩ fun c64 =>
                 .let_ ⟨.mul i64, (.var c64.fst, .imm 4, ())⟩ fun co =>
                 .let_ ⟨.add i64, (.var h.tmp_lits, .var co.fst, ())⟩ fun cp =>
                 .load i32 (.var cp.fst) fun lhs =>
                 .let_ ⟨.xor i32, (.var lhs, .imm 1, ())⟩ fun nl =>
                 .group (sig := [[i64, i64, i32]]) (fun _Jn => .cons (fun pn =>
                    .let_ ⟨.add i32, (.var pl.snd.snd.snd.fst, .imm 1, ())⟩ fun ci1 =>
                    .jump Lc.fst (.var pn.fst, .var pn.snd.fst, .var pn.snd.snd.fst,
                      .var ci1.fst, ())) .nil) fun Jn =>
                 .let_ ⟨.cmp .eq i32 .bool rfl, (.var pl.snd.snd.snd.fst, .imm 0, ())⟩ fun cz =>
                 .jnz (.var cz.fst)
                   (aeLdWvec h.watch_vec nl.fst false fun off =>
                    aeLdWvec h.watch_vec nl.fst true fun wl =>
                    .let_ ⟨.add i64, (.var off, .var wl, ())⟩ fun wend =>
                    .group (sig := [[i64, i32, i64]]) (fun _Jw => .cons (fun pw =>
                      .group (sig := [[i64]]) (fun _Jg => .cons (fun pg =>
                        .jump Jn.fst (.var pg.fst, .var pw.fst, .var pw.snd.fst, ())) .nil)
                      fun Jg =>
                      .let_ ⟨.cmp .eq i32 .bool rfl, (.var pw.snd.fst, .var arity, ())⟩ fun hs =>
                      .jnz (.var hs.fst)
                        (aeEmitGateExpr pl.fst lhs arity usz h.scratch_buf h.work_stk2 Jg.fst)
                        (.jump Jg.fst (.var pl.fst, ()))) .nil) fun Jw =>
                    aeCizScanExpr pl.snd.fst tick_lim nlits off wend.fst pl.snd.snd.fst nl.fst
                      h.watch_stk h.lit_mark h.min_clr Jw.fst)
                   (.let_ ⟨.cmp .eq i32 .bool rfl, (.var pl.snd.snd.fst, .imm 0, ())⟩ fun csn =>
                    .jnz (.var csn.fst)
                      (.jump Bc.fst (.var pl.fst, .var pl.snd.fst, .var pl.snd.snd.fst,
                        .var pl.snd.snd.snd.fst, ()))
                      (aeCinzStepExpr pl.fst pl.snd.fst pl.snd.snd.fst lhs nl.fst nlits arity
                        tick_lim usz h.scratch_buf h.work_stk2 h.min_clr h.wsort h.watch_vec
                        h.watch_stk h.lit_mark Jn.fst)))
                (.jump Bc.fst (.var pl.fst, .var pl.snd.fst, .var pl.snd.snd.fst,
                  .var pl.snd.snd.snd.fst, ())))
             (.jump Bc.fst (.var pl.fst, .var pl.snd.fst, .var pl.snd.snd.fst,
               .var pl.snd.snd.snd.fst, ())))
          (.jump Bc.fst (.var pl.fst, .var pl.snd.fst, .var pl.snd.snd.fst,
            .var pl.snd.snd.snd.fst, ()))) .nil)
      fun Lc => .jump Lc.fst (.var g_len, .var h.res_sz, .imm 0, .imm 0, ())) ms := by
  have hmxs := hwb.max_vars_lt; have hscr_lt := hcb.scratch_cap_lt
  unfold dimacsBound at hmxs hscr_lt
  have hcv_le := hwb.cur_vars_le
  have husz_mv : usz.toNat ≤ h.max_vars.toNat := Nat.le_trans husz_cv hcv_le
  have husz_1m : usz.toNat - 1 ≤ 1000000 :=
    Nat.le_trans husz_maxA (by simpa only [congAndArityMax] using hmaxA)
  have husz_u31 : usz.toNat < 2 ^ 31 := by
    have h1 := Nat.add_le_add_right husz_1m 1
    rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) husz3)] at h1
    exact Nat.lt_of_le_of_lt h1 (by decide)
  have husz_2mv : usz.toNat ≤ 2 * h.max_vars.toNat :=
    Nat.le_trans husz_mv (Nat.le_mul_of_pos_left _ (by decide))
  have har_n : (usz - 1#32).toNat = usz.toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (by decide : 1 ≤ 3) husz3))
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hwsortl : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have h_id : h.set_res_sz h.res_sz = h := by cases h; rfl
  refine wp_loop_break_group (brkTs := [i64, i64, i32, i32]) (lpTs := [i64, i64, i32, i32])
    (fun pb mb => aeCiOut maxA hp F_cur h vs usz.toNat g_len g_cap R pb.fst h.res_sz mb)
    (fun rem pl mi => rem = ncand.toNat - pl.snd.snd.snd.fst.toNat ∧
      pl.snd.snd.snd.fst.toNat ≤ ncand.toNat ∧
      ∃ tmpi lmi mclri wsorti scri,
        aeStateInv maxA hp F_cur h vs usz.toNat ncand.toNat g_len g_cap R
          pl.fst pl.snd.snd.fst pl.snd.snd.snd.fst tmpi lmi mclri wsorti scri mi)
    (fun _ pb mb hmb => head_wp_jump rfl rfl <| hJp pb.fst pb.snd.fst mb hmb)
    ?_
    (fun _ _ _ hLc => head_wp_jump rfl rfl <|
      hLc ncand.toNat (g_len, h.res_sz, 0#32, 0#32, ()) ms
      ⟨rfl, Nat.zero_le _, tmps, lm1, mclrs, vs.wsort, vs.scratch_buf, Nat.le_refl _, hg_le,
       Nat.zero_le _, hts, hlml1, hmcs, hwsortl, hsl, fun _ _ => rfl, fun _ _ => rfl, hseq,
       hcas, hbit0_ok, fun _ => ⟨rfl, fun k hk => hpre1 k hk⟩,
       fun _ hh => absurd hh (Nat.not_lt_zero _), hms⟩)
  rintro Bc Lc _ ⟨g_cur, tk_i, sn, ci, ⟨⟩⟩ mi hBc hLc
    ⟨rfl, hci_le, tmpi, lmi, mclri, wsorti, scri, hg_c1, hg_c2, hsn_le,
     hti, hlmi, hmci, hwsi, hscri, hprei, hhii, hseqi, hcai, hbi, hci0, hsurvi, hmi⟩
  have hci_exit :
      wp Γ Q X (.jump Bc (Arg.var g_cur, Arg.var tk_i, Arg.var sn, Arg.var ci, ())) mi :=
    head_wp_jump rfl rfl <| hBc (g_cur, tk_i, sn, ci, ()) mi
      ⟨hg_c1, hg_c2, tmpi, lmi, mclri, wsorti, scri, hti, hlmi, hmci, hwsi, hscri, hprei,
       hhii, hseqi, hbi.1, h_id.symm ▸ hmi⟩
  refine ae_jnz_ult ?_ fun _ => hci_exit
  intro hci_lt
  have hg2_u64 : g_cur.toNat + 2 < 2 ^ 64 := Nat.lt_trans
    (Nat.add_lt_add_right (Nat.lt_of_le_of_lt (Nat.le_trans hg_c2 hg_cap) hscr_lt) 2) (by decide)
  have hg2_n : (g_cur + 2#64).toNat = g_cur.toNat + 2 := ae_add64 (b := 2#64) hg2_u64
  have hreq_u64 : (g_cur + 2#64).toNat + ((usz - 1#32).setWidth 64).toNat < 2 ^ 64 := by
    rw [hg2_n, ae_bv32_zext64_toNat, har_n]
    exact Nat.lt_trans (Nat.add_lt_add_of_lt_of_le
      (Nat.add_lt_add_right (Nat.lt_of_le_of_lt (Nat.le_trans hg_c2 hg_cap) hscr_lt) 2) husz_1m)
      (by decide)
  refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl ?_ fun _ => hci_exit
  intro hrm_b
  have hg_room_nat : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat := by
    have h1 : (g_cur + 2#64 + (usz - 1#32).setWidth 64).toNat ≤ g_cap.toNat :=
      of_decide_eq_true hrm_b
    rwa [ae_add64 hreq_u64, hg2_n, ae_bv32_zext64_toNat, har_n] at h1
  refine ae_jnz_ult ?_ fun _ => hci_exit
  intro _
  have hci_ti : ci.toNat < tmpi.length :=
    hti.symm ▸ Nat.lt_of_lt_of_le hci_lt (Nat.le_trans hnc_le husz_mv)
  obtain ⟨isel, hisel_lt, hisel_eq⟩ := hcai ci.toNat hci_lt
  have hisel_cv : isel < vs.work_stk2.length := hws2l.symm ▸ Nat.lt_of_lt_of_le hisel_lt husz_2mv
  let lhs := tmpi[ci.toNat]'hci_ti
  have hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv := by
    have h1 : tmpi[ci.toNat]? = some lhs := List.getElem?_eq_getElem hci_ti
    rw [hisel_eq, List.getElem?_eq_getElem hisel_cv] at h1; exact Option.some.inj h1.symm
  have hci1 : (ci + 1#32).toNat = ci.toNat + 1 :=
    ae_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hci_lt) ncand.isLt)
  have hlhs_lt : lhs.toNat < 2 * h.cur_vars.toNat := by
    rw [hlhs_ws]; have q := hws2_lt isel hisel_lt
    rwa [List.getElem?_eq_getElem hisel_cv, Option.getD_some] at q
  refine ae_wp_ld32_z (ae_ld_tmp hmi hci_ti) <| head_wp_xor rfl rfl <|
    wp_join_group (ts := [i64, i64, i32])
      (fun pn mn => aeCiNextInv maxA hp F_cur h vs usz.toNat g_len g_cap tmpi R
        pn.fst pn.snd.snd.fst mn)
      (fun _ pn mn ⟨hg1, hg2, hsn_n, lmn, mclrn, wsortn, scrn, hlmn, hmcn, hwsn, hscn,
        hpn, hhn, hsqn, hbn, hsvn, hmn⟩ =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hLc (ncand.toNat - (ci + 1#32).toNat)
            (pn.fst, pn.snd.fst, pn.snd.snd.fst, ci + 1#32, ()) mn
            (by rw [hci1]; exact Nat.sub_lt_sub_left hci_lt (Nat.lt_succ_self _))
            ⟨rfl, hci1 ▸ Nat.succ_le_of_lt hci_lt, tmpi, lmn, mclrn, wsortn, scrn, hg1, hg2,
             hsn_n, hti, hlmn, hmcn, hwsn, hscn, hpn, hhn, hsqn, hcai, hbn,
             (fun hz => by
               have h' := congrArg BitVec.toNat (show ci + 1#32 = 0#32 from hz)
               rw [hci1] at h'; cases h'),
             hsvn, hmn⟩)
      fun Jnext hJnext => ae_jnz_eq ?_ ?_
  · intro hci_z
    have ⟨hsn_z, hlm_all1⟩ := hci0 hci_z
    have hnl_lt := ae_not_lt hlhs_lt
    have hsh := ae_shl1_add_bounds hmxs (Nat.lt_of_lt_of_le hnl_lt (Nat.mul_le_mul_left 2 hcv_le))
    have hnl_w0 : ((lhs ^^^ 1#32).setWidth 64 <<< 1#64).toNat < vs.watch_vec.length :=
      hwvl.symm ▸ hsh.1.symm ▸ hsh.2.2.1
    have hnl_w1 : ((lhs ^^^ 1#32).setWidth 64 <<< 1#64 + 1#64).toNat < vs.watch_vec.length :=
      hwvl.symm ▸ hsh.2.1.symm ▸ hsh.2.2.2
    dsimp only [aeLdWvec, aeL1, aeL2, aeLd32Idx]
    refine head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_shl_imm rfl rfl <| ae_wp_ld32 rfl (ae_ld_wvec hmi hnl_w0) <|
      head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
      head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl <| head_wp_add rfl rfl <|
      ae_wp_ld32 rfl (ae_ld_wvec hmi hnl_w1) <| head_wp_zext rfl (by decide) <|
      head_wp_add rfl rfl <|
      wp_join_group (ts := [i64, i32, i64])
        (fun pw mw => pw.snd.fst.toNat ≤ usz.toNat - 1 ∧ ∃ lmw mclrw,
          aeScanInv hp F_cur h vs usz.toNat isel (lhs ^^^ 1#32) tmpi mclrw wsorti scri R
            pw.snd.fst lmw mw)
        ?_ ?_
    · rintro _ ⟨tkw, snw, _, ⟨⟩⟩ mw ⟨hsnw_le, lmw, mclrw, hlwm, hmcm, hbw, hsvw, hcntw, hentw, hmw⟩
      refine wp_join_group (ts := [i64])
        (fun pg mg => aeEmitPost maxA hp F_cur h vs g_len g_cap tmpi lmw mclrw wsorti R pg.fst mg)
        (fun _ pg mg ⟨hgna, hgnb, scr3, hscr3, hpre3, hhi3, hseq3, hmg⟩ =>
          head_wp_jump rfl rfl <| hJnext (pg.fst, tkw, snw, ()) mg
            ⟨hgna, hgnb, hsnw_le, lmw, mclrw, wsorti, scr3, hlwm, hmcm, hwsi, hscr3,
             hpre3, hhi3, hseq3, hbw, hsvw, hmg⟩)
        fun Jg hJg => ae_jnz_eq ?_ fun _ =>
          head_wp_jump rfl rfl <| hJg (g_cur, ()) mw
            ⟨hg_c1, hg_c2, scri, hscri, hprei, hhii, hseqi, hmw⟩
      intro hsn_eq_bv
      have hsn_eq : snw.toNat = usz.toNat - 1 := by
        rw [← har_n]; exact congrArg BitVec.toNat hsn_eq_bv
      rw [hsn_eq] at hcntw
      have hnl_nat : (lhs ^^^ 1#32).toNat = litNeg (vs.work_stk2[isel]?.getD 0#32).toNat := by
        rw [hlhs_ws, cg_bv32_xor1_eq_litNeg, List.getElem?_eq_getElem hisel_cv, Option.getD_some]
      exact ae_emit_gate_wp (Γ := Γ) (Q := Q) (X := X) hwb hcb hlen husz3 hmaxA husz_maxA husz_cv
        hg_c1 hg_room_nat hg_cap hws2_nd hws2_lt hisel_lt hisel_cv hlhs_ws hent
        (ae_all_good_m2 hisel_lt aeMarkGood hnl_nat hcntw hentw) hscri hprei hhii hseqi hmw
        fun g_nx mn hpost => head_wp_jump rfl rfl <| hJg (g_nx, ()) mn hpost
    · intro Jw hJw
      exact ae_ciz_scan_wp (Γ := Γ) (Q := Q) (X := X) (ticks := tk_i) (tick_lim := tick_lim)
        hwb hcb hlen hwt husz_u31 husz_cv hws2_nd hws2_lt hisel_lt hisel_cv hlhs_ws hlmi hmci
        hbi hsn_z hlm_all1 hmi hnl_w0 hnl_w1
        fun tkw snw wpb mw hpost => head_wp_jump rfl rfl <| hJw (tkw, snw, wpb, ()) mw hpost
  · intro _
    exact ae_jnz_eq (fun _ => hci_exit) fun _ =>
      ae_cinz_step_wp (Γ := Γ) (Q := Q) (X := X) (tick_lim := tick_lim) (ticks := tk_i) hwb hcb
        hlen hwt husz3 husz_maxA hmaxA husz_cv hg_le hg_cap hws2_nd hws2_lt hent hisel_lt hisel_cv
        hlhs_ws hg_c1 hg_c2 hg_room_nat hsn_le hti hlmi hmci hwsi hscri hprei hhii hseqi hbi hsurvi
        hmi fun g_nx tk_nx sn_nx mn hinv =>
          head_wp_jump rfl rfl <| hJnext (g_nx, tk_nx, sn_nx, ()) mn hinv

/-! ## 3. Main WP Proof -/

public theorem kissat_congruence_extract_and_clause_wp {Γ : Env} :
    ∀ args m Q X, congExtractAndClauseSpec args m Q X →
      Func.wp Γ kissat_congruence_extract_and_clause_body args m Q X := by
  rintro ⟨hp, usz, g_len, g_cap, tick_lim, ⟨⟩⟩ m0 Q X
    ⟨maxA, F_cur, h, alen, ar, vs, R, hmaxA, hwb, hcb, hlen, hwt, hlm_clr, husz3, husz_maxA,
      husz_cv, hg_le, hg_cap, hseq, hws2_lt, hws2_nd, hent, hm0, hQ⟩
  have husz_1m : usz.toNat - 1 ≤ 1000000 :=
    Nat.le_trans husz_maxA (by simpa only [congAndArityMax] using hmaxA)
  have husz_le_max : usz.toNat ≤ 1000001 := by
    have h1 := Nat.add_le_add_right husz_1m 1
    rwa [Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) husz3)] at h1
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hwsortl : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have h_id : h.set_res_sz h.res_sz = h := by cases h; rfl
  have hvs_id : (((((vs.set .tmp_lits vs.tmp_lits).set .lit_mark vs.lit_mark).set
      .min_clr vs.min_clr).set .wsort vs.wsort).set .scratch_buf vs.scratch_buf) = vs := by
    cases vs; rfl
  have hret_early : Q (g_len, ()) m0 :=
    hQ g_len h.res_sz vs.tmp_lits vs.lit_mark vs.min_clr vs.wsort vs.scratch_buf m0
      (by rw [h_id, hvs_id]; exact hlen) (by rw [h_id]; exact hlm_clr)
      (Nat.le_refl _) hg_le (fun _ _ => rfl) (fun _ _ => rfl) hseq
      (by rw [h_id, hvs_id]; exact hm0)
  have hm0_ae : (Eq (h.At hp) ⋆ ae_mem h vs vs.tmp_lits vs.min_clr vs.wsort vs.scratch_buf
      vs.lit_mark ⋆ R) m0 := ae_mem_init ▸ hm0
  refine ae_func_wp rfl <|
    ae_prologue_wp husz3 husz_le_max husz_cv hg_le hm0_ae hret_early <|
    ae_phase1_loop_wp hwb hlen hlm_clr husz_cv hws2_lt hm0_ae
      fun ncand tmp1 lm1 mclr1 m1 hnc_le htl1 hlml1 hmclrl1 hmk1 hbit0_ok hpre1 hca1 hm1 => ?_
  refine ae_wp_hdr (by decide) h.slice_res_sz hm1 <|
    wp_join_group (ts := [i64, i64])
      (fun p mp => aeCiOut maxA hp F_cur h vs usz.toNat g_len g_cap R p.fst h.res_sz mp)
      (fun _ p mp hout => ae_clean_and_ret_wp hwb hlen husz_cv hws2_lt hws2_nd hout hQ)
      fun _ hJp => ae_jnz_ugt ?_ fun _ => head_wp_jump rfl rfl <| hJp (g_len, h.res_sz, ()) m1
        ⟨Nat.le_refl _, hg_le, tmp1, lm1, mclr1, vs.wsort, vs.scratch_buf, htl1, hlml1, hmclrl1,
         hwsortl, hsl, fun _ _ => rfl, fun _ _ => rfl, hseq, hmk1, h_id.symm ▸ hm1⟩
  intro hnc_pos
  dsimp only [Arg.val]
  refine ae_shell_sort_wp (Γ := Γ) (Q := Q) (X := X) hwb husz_cv htl1 hmclrl1 hnc_pos hnc_le
    hca1 hm1 fun tmps mclrs ms hts hmcs hcas hms => ?_
  have hci := ae_ci_loop_wp (Γ := Γ) (Q := Q) (X := X) (g_cap := g_cap) (tick_lim := tick_lim)
    hwb hcb hlen hwt husz3 husz_maxA hmaxA husz_cv hnc_le hg_le hg_cap hws2_nd hws2_lt hent hseq
    hts hlml1 hmcs hcas hbit0_ok hpre1 hms fun ret tk mp hout => hJp (ret, tk, ()) mp hout
  rw [BitVec.ofNat_toNat] at hci; exact hci

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
