/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-! # Step Proofs for `kissat_congruence_extract_and_clause` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Reusable IR Expression Builders & `O(1)` Head-Step Kit -/

@[expose] public noncomputable def aeL1 {V : Ty → Type} {L : List Ty → Type} {t1 t2 : Ty}
    (op : OpCode [t1] [t2]) (x : Arg V t1) (k : V t2 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨op, (x, ())⟩ fun (z, ()) => k z

@[expose] public noncomputable def aeL2 {V : Ty → Type} {L : List Ty → Type} {t1 t2 t3 : Ty}
    (op : OpCode [t1, t2] [t3]) (x : Arg V t1) (y : Arg V t2)
    (k : V t3 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨op, (x, (y, ()))⟩ fun (z, ()) => k z

@[expose] public noncomputable def aeCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i32) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i32 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

@[expose] public noncomputable def aeCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i64) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i64 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

@[expose] public noncomputable def aeLd32Idx {V : Ty → Type} {L : List Ty → Type}
    (arr idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  aeL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun b =>
  aeL2 (.add i64) (.var arr) (.var b) fun c => .load i32 (.var c) k

@[expose] public noncomputable def aeLd32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var idx) fun a => aeLd32Idx arr a k

@[expose] public noncomputable def aeSt32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (v : Arg V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var idx) fun a =>
  aeL2 (.mul i64) (.var a) (.imm (4 : BitVec 64)) fun b =>
  aeL2 (.add i64) (.var arr) (.var b) fun c => .store (t := i32) v (.var c) k

@[expose] public noncomputable def aeSt32Idx {V : Ty → Type} {L : List Ty → Type}
    (arr idx : V i64) (v : Arg V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  aeL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun b =>
  aeL2 (.add i64) (.var arr) (.var b) fun c => .store (t := i32) v (.var c) k

@[expose] public noncomputable def aeLd8 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var idx) fun a =>
  aeL2 (.add i64) (.var arr) (.var a) fun b => .load i8 (.var b) k

@[expose] public noncomputable def aeLdWvec {V : Ty → Type} {L : List Ty → Type}
    (wvec : V i64) (sl : V i32) (isLen : Bool) (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var sl) fun a =>
  aeL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun b =>
  aeL2 (.shl i64) (.var a) (.var b) fun c =>
  match isLen with
  | true => aeL2 (.add i64) (.var c) (.imm (1 : BitVec 64)) fun d =>
      aeLd32Idx wvec d fun ld => aeL1 (.zext 32 64) (.var ld) k
  | false => aeLd32Idx wvec c fun ld => aeL1 (.zext 32 64) (.var ld) k

@[expose] public noncomputable def aeByteAndEq {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (b : V i8) (mask rhs : BitVec 32)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.trunc 32 8) (.imm mask) fun m8 =>
  aeL1 (.zext 8 32) (.var b) fun b32 =>
  aeL1 (.zext 8 32) (.var m8) fun m32 =>
  aeL2 (.and i32) (.var b32) (.var m32) fun av =>
  aeL1 (.trunc 32 8) (.imm rhs) fun r8 =>
  aeL1 (.zext 8 32) (.var r8) fun r32 => aeCmp32 op (.var av) (.var r32) k

private abbrev AeMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (tmp mclr wsort scr : List (BitVec 32)) (lm : List (BitVec 8))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R

section Kit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
  {tmp mclr wsort scr : List (BitVec 32)} {lm : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem ae_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem ae_z8_32 (x : BitVec 8) : (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ae_z8_32_inj {a b : BitVec 8} (h : a.setWidth 32 = b.setWidth 32) : a = b :=
  BitVec.eq_of_toNat_eq (by have h' := congrArg BitVec.toNat h; rwa [ae_z8_32, ae_z8_32] at h')
private theorem ae_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ae_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem ae_udiv3 (a : BitVec 32) : (a / 3#32).toNat = a.toNat / 3 := by
  rw [BitVec.toNat_udiv]; rfl
private theorem ae_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl)
private theorem ae_addr_i8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [ae_bv32_zext64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))])
private theorem ae_oi_lt {k isel usz oi : Nat} (hk : k < usz) (hisel : isel < usz)
    (hne : k ≠ isel) (hoi : oi = if k ≤ isel then k else k - 1) : oi < usz - 1 := by
  rw [hoi]; by_cases hki : k ≤ isel
  · rw [ite_eq_left hki]
    exact Nat.lt_sub_of_add_lt
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hki hne)) hisel)
  · rw [ite_eq_right hki]
    exact Nat.sub_lt_sub_right
      (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_ge hki))) hk
private theorem ae_knuth_step {gap ncand : BitVec 32} (hnc : ncand.toNat < 2 * 2 ^ 28)
    (hlt : gap.toNat < ncand.toNat / 3) :
    (3#32 * gap + 1#32).toNat = 3 * gap.toNat + 1 ∧ 1 ≤ 3 * gap.toNat + 1 ∧
      3 * gap.toNat + 1 ≤ ncand.toNat ∧ gap.toNat < 3 * gap.toNat + 1 := by
  have h3g3 : 3 * gap.toNat + 3 ≤ ncand.toNat := by
    have h1 := Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hlt))
      (Nat.mul_div_le ncand.toNat 3)
    rwa [Nat.mul_succ] at h1
  have h3g1 := Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) h3g3
  have hlt32 : 3 * gap.toNat + 1 < 2 ^ 32 := Nat.lt_trans (Nat.lt_of_le_of_lt h3g1 hnc) (by decide)
  have hm : (3#32 * gap).toNat = 3 * gap.toNat := by
    rw [BitVec.toNat_mul, show (3#32 : BitVec 32).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hlt32)]
  have ha : (3#32 * gap + 1#32).toNat = 3 * gap.toNat + 1 := by
    rw [BitVec.toNat_add, hm, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt32]
  exact ⟨ha, Nat.succ_le_succ (Nat.zero_le _), h3g1,
    Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by decide))⟩

private theorem ae_load_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem ae_store_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem ae_mid_ld {A B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C) m) (hl : ∀ {m1}, B m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ae_load_l h fun h1 => ae_load_l (sep_comm A B ▸ h1) hl
private theorem ae_mid_st {A B B' C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C) m) (hs : ∀ {m1}, B m1 → storeOk m1 t a ∧ B' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ B' ⋆ C) (storeMem m t a v) :=
  ae_store_l h fun h1 =>
    let ⟨hok, h'⟩ := ae_store_l (sep_comm A B ▸ h1) hs; ⟨hok, sep_comm B' A ▸ h'⟩
private theorem ae_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ h)
private theorem ae_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ h); ⟨h1, sep_comm _ P ▸ h2⟩

private theorem ae_mem_ld_ws2 {i : Nat} (hm : AeMem hp h vs tmp mclr wsort scr lm R m)
    (hi : i < vs.work_stk2.length) :
    loadVal m i32 (h.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.work_stk2[i]'hi) :=
  ae_mid_ld hm fun h => ae_load_l (ae_carve_emit ▸ h) fun h => loadVal_array (by decide) hi h
private theorem ae_mem_st_scr {i : Nat} (hm : AeMem hp h vs tmp mclr wsort scr lm R m)
    (hi : i < scr.length) (v : BitVec 32) :
    storeOk m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) ∧
    AeMem hp h vs tmp mclr wsort (scr.set i v) lm R
      (storeMem m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ae_mid_st hm fun h2 => by
    rw [ae_carve_emit] at h2; unfold ae_emit_mem at h2
    obtain ⟨hok, h'⟩ := ae_store_l h2 fun h3 => ae_st_r (t := i32) v (by decide) hi h3
    exact ⟨hok, ae_carve_emit.symm ▸ h'⟩
private theorem ae_mem_ld_tmp {i : Nat} (hm : AeMem hp h vs tmp mclr wsort scr lm R m)
    (hi : i < tmp.length) :
    loadVal m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) = some (tmp[i]'hi) :=
  ae_mid_ld hm fun h => ae_load_l (ae_carve_sort ▸ h) fun h => loadVal_array (by decide) hi h
private theorem ae_mem_st_tmp {i : Nat} (hm : AeMem hp h vs tmp mclr wsort scr lm R m)
    (hi : i < tmp.length) (v : BitVec 32) :
    storeOk m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) ∧
    AeMem hp h vs (tmp.set i v) mclr wsort scr lm R
      (storeMem m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ae_mid_st hm fun h2 => by
    rw [ae_carve_sort] at h2; unfold ae_sort_mem at h2
    obtain ⟨hok, h'⟩ := ae_store_l h2 fun h3 => store_array (t := i32) v (by decide) hi h3
    exact ⟨hok, ae_carve_sort.symm ▸ h'⟩
private theorem ae_mem_ld_mclr {i : Nat} (hm : AeMem hp h vs tmp mclr wsort scr lm R m)
    (hi : i < mclr.length) :
    loadVal m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) = some (mclr[i]'hi) :=
  ae_mid_ld hm fun h => ae_load_l (ae_carve_sort ▸ h) fun h => ae_arr_r (by decide) hi h
private theorem ae_mem_st_mclr {i : Nat} (hm : AeMem hp h vs tmp mclr wsort scr lm R m)
    (hi : i < mclr.length) (v : BitVec 32) :
    storeOk m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) ∧
    AeMem hp h vs tmp (mclr.set i v) wsort scr lm R
      (storeMem m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ae_mid_st hm fun h2 => by
    rw [ae_carve_sort] at h2; unfold ae_sort_mem at h2
    obtain ⟨hok, h'⟩ := ae_store_l h2 fun h3 => ae_st_r (t := i32) v (by decide) hi h3
    exact ⟨hok, ae_carve_sort.symm ▸ h'⟩
private theorem ae_mem_ld_wstk {i : Nat} (hm : AeMem hp h vs tmp mclr wsort scr lm R m)
    (hi : i < vs.watch_stk.length) :
    loadVal m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_stk[i]'hi) :=
  ae_mid_ld hm fun h => ae_load_l (ae_mem_eq_scan ▸ h) fun h => ae_load_l h fun h =>
    ae_load_l h fun h => ae_load_l h fun h => ae_load_l h fun h =>
      ae_load_l h fun h => ae_arr_r (by decide) hi h
private theorem ae_mem_ld_lm {i : Nat} (hm : AeMem hp h vs tmp mclr wsort scr lm R m)
    (hi : i < lm.length) :
    loadVal m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) = some (lm[i]'hi) :=
  ae_mid_ld hm fun h => ae_load_l (ae_mem_eq_scan ▸ h) fun h => ae_load_l h fun h =>
    ae_load_l h fun h => ae_load_l h fun h => ae_load_l h fun h => ae_arr_r (by decide) hi h
private theorem ae_mem_st_lm {i : Nat} (hm : AeMem hp h vs tmp mclr wsort scr lm R m)
    (hi : i < lm.length) (v : BitVec 8) :
    storeOk m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
    AeMem hp h vs tmp mclr wsort scr (lm.set i v) R
      (storeMem m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  ae_mid_st hm fun h2 => by
    rw [ae_mem_eq_scan] at h2; unfold ae_scan_mem at h2
    obtain ⟨hok, h'⟩ := ae_store_l h2 fun h3 => ae_store_l h3 fun h4 => ae_store_l h4 fun h5 =>
      ae_store_l h5 fun h6 => ae_store_l h6 fun h7 => ae_st_r (t := i8) v (by decide) hi h7
    exact ⟨hok, ae_mem_eq_scan.symm ▸ h'⟩

private theorem ae_wp_ld32Idx {arr idx : BitVec 64} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (aeLd32Idx (V := Val) (L := Cont) arr idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (ae_addr_u64 arr idx ▸ hl) hk
private theorem ae_wp_ld32 {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (aeLd32 (V := Val) (L := Cont) arr idx k) m :=
  head_wp_zext rfl (by decide) <| ae_wp_ld32Idx (ae_bv32_zext64_toNat idx ▸ hl) hk
private theorem ae_wp_st32Idx {arr idx : BitVec 64} {v : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont [i64]} {P : Mem 64 → Prop} (hv : v.val = val)
    (hs : storeOk m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) val))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (aeSt32Idx (V := Val) (L := Cont) arr idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨(ae_addr_u64 arr idx).symm ▸ hs.1, hk _ (hv ▸ (ae_addr_u64 arr idx).symm ▸ hs.2)⟩
private theorem ae_wp_st32 {arr : BitVec 64} {idx : BitVec 32} {v : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont [i64]} {P : Mem 64 → Prop} (hv : v.val = val)
    (hs : storeOk m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) val))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (aeSt32 (V := Val) (L := Cont) arr idx v k) m :=
  head_wp_zext rfl (by decide) <| ae_wp_st32Idx hv (ae_bv32_zext64_toNat idx ▸ hs) hk
private theorem ae_wp_ld8_eq1 {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {e₁ e₂ : Expr Val Cont [i64]}
    (hl : loadVal m i8 (arr + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hT : v = 1#8 → wp Γ Q X e₁ m) (hF : v ≠ 1#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (aeLd8 (V := Val) (L := Cont) arr idx fun lmo =>
      aeL1 (.trunc 32 8) (.imm (1 : BitVec 32)) fun u1 =>
      aeL1 (.zext 8 32) (.var lmo) fun b32 => aeL1 (.zext 8 32) (.var u1) fun u32 =>
      aeCmp32 .eq (.var b32) (.var u32) fun h1 => .jnz (.var h1) e₁ e₂) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (ae_addr_i8 arr idx ▸ hl) <| head_wp_trunc_lit (by decide) rfl <|
    head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun ht => hT (ae_z8_32_inj (beq_iff_eq.mp ht)))
      (fun hf => hF fun heq => (beq_eq_false_iff_ne.mp hf) (congrArg (BitVec.setWidth 32) heq))
private theorem ae_wp_st8_3 {arr : BitVec 64} {idx : BitVec 32} {k : Expr Val Cont [i64]}
    {P : Mem 64 → Prop}
    (hs : storeOk m i8 (arr + BitVec.ofNat 64 (i8.bytes * idx.toNat)) ∧
      P (storeMem m i8 (arr + BitVec.ofNat 64 (i8.bytes * idx.toNat)) 3#8))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (aeL1 (V := Val) (L := Cont) (.zext 32 64) (.var idx) fun o64 =>
      aeL2 (.add i64) (.var arr) (.var o64) fun p =>
      aeL1 (.trunc 32 8) (.imm (3 : BitVec 32)) fun v3 =>
      .store (t := i8) (.var v3) (.var p) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc_lit (by decide) rfl <|
    ⟨(ae_addr_i8 arr idx).symm ▸ hs.1, hk _ ((ae_addr_i8 arr idx).symm ▸ hs.2)⟩
private theorem ae_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, (b, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ae_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : ¬ va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ule (.bits n) .bool rfl, (a, (b, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))
private theorem ae_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, (b, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ae_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (a, (b, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem ae_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, (b, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ae_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, (b, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end Kit

/-! ## 2. Gate Emission Proof (`ae_emit_gate_wp`) -/

@[expose] public noncomputable def aeEmitGateExpr {V : Ty → Type} {L : List Ty → Type}
    (g_cur : V i64) (lhs arity usz : V i32) (scr base : V i64) (J9 : L [i64]) :
    Expr V L [i64] :=
  aeSt32Idx scr g_cur (.var lhs) (
  aeL2 (.add i64) (.var g_cur) (.imm (1 : BitVec 64)) fun g1 =>
  aeL2 (.mul i64) (.var g1) (.imm (4 : BitVec 64)) fun off1 =>
  aeL2 (.add i64) (.var scr) (.var off1) fun p1 =>
  .group (sig := [[i32]]) (fun (_J10, ()) => .cons (fun (mw, ()) =>
    .store (t := i32) (.var mw) (.var p1) (
    .group (sig := [[i32, i32]]) (fun (J11, ()) =>
      .cons (fun (rk, (j, ())) => aeCmp32 .ult (.var j) (.var usz) fun hj => .jnz (.var hj) (
        aeLd32 base j fun bj =>
        .group (sig := [[i32]]) (fun (_J12, ()) => .cons (fun (rk', ()) =>
          aeL2 (.add i32) (.var j) (.imm (1 : BitVec 32)) fun j1 =>
            .jump J11 (.var rk', (.var j1, ())))
          .nil) fun (J12, ()) =>
        aeCmp32 .ne (.var bj) (.var lhs) fun hne => .jnz (.var hne) (
          aeL2 (.add i64) (.var g_cur) (.imm (2 : BitVec 64)) fun g2 =>
          aeL1 (.zext 32 64) (.var rk) fun rk64 =>
          aeL2 (.add i64) (.var g2) (.var rk64) fun g2r =>
          aeL2 (.xor i32) (.var bj) (.imm (1 : BitVec 32)) fun nbj =>
          aeSt32Idx scr g2r (.var nbj) (
            aeL2 (.add i32) (.var rk) (.imm (1 : BitVec 32)) fun rk1 => .jump J12 (.var rk1, ()))
        ) (.jump J12 (.var rk, ()))
      ) (aeL2 (.add i64) (.var g_cur) (.imm (2 : BitVec 64)) fun g2 =>
        aeL1 (.zext 32 64) (.var arity) fun ar64 =>
        aeL2 (.add i64) (.var g2) (.var ar64) fun gn => .jump J9 (.var gn, ())))
      .nil) fun (J11, ()) =>
        .jump J11 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ())))) .nil) fun (J10, ()) =>
  aeCmp32 .ule (.var arity) (.imm (64 : BitVec 32)) fun hle =>
    .jnz (.var hle) (.jump J10 (.var arity, ())) (
    aeL2 (.shl i32) (.imm (3 : BitVec 32)) (.imm (28 : BitVec 32)) fun hi =>
    aeL2 (.or i32) (.var hi) (.var arity) fun mw => .jump J10 (.var mw, ())))

private abbrev aeGateWriteInv (h : FullHdr) (vs : ArrVals) (usz isel : Nat)
    (g_cur g_cap : BitVec 64) (csel mword : BitVec 32) (scr2 tmp : List (BitVec 32))
    (lmw : List (BitVec 8)) (mclr wsort : List (BitVec 32)) (hp : BitVec 64) (R : Mem 64 → Prop)
    (oi k : BitVec 32) (mk : Mem 64) : Prop :=
  k.toNat ≤ usz ∧ oi.toNat = (if k.toNat ≤ isel then k.toNat else k.toNat - 1) ∧
  ∃ scrk : List (BitVec 32), scrk.length = h.scratch_cap.toNat ∧
    (∀ idx, idx < g_cur.toNat → scrk[idx]? = scr2[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scrk[idx]? = scr2[idx]?) ∧
    scrk[g_cur.toNat]? = some csel ∧ scrk[g_cur.toNat + 1]? = some mword ∧
    (∀ j, j < k.toNat → j ≠ isel → litNeg (vs.work_stk2[j]?.getD 0#32).toNat ∈
      List.map BitVec.toNat (List.take oi.toNat (List.drop (g_cur.toNat + 2) scrk))) ∧
    (∀ t, t < oi.toNat → ∃ j, j < k.toNat ∧ j ≠ isel ∧
      scrk[g_cur.toNat + 2 + t]? = some (vs.work_stk2[j]?.getD 0#32 ^^^ 1#32)) ∧
    AeMem hp h vs tmp mclr wsort scrk lmw R mk

public theorem ae_emit_gate_wp {Γ : Env} {maxA : Nat} {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {usz : BitVec 32} {isel : Nat} {lhs : BitVec 32}
    {g_len g_cur g_cap : BitVec 64} {tmp mclr wsort scr2 : List (BitVec 32)}
    {lmw : List (BitVec 8)} {R : Mem 64 → Prop} {mg : Mem 64} {J9 : Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (hcb : CongCapBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (husz3 : 3 ≤ usz.toNat) (hmaxA : maxA ≤ congAndArityMax) (husz_maxA : usz.toNat - 1 ≤ maxA)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat) (hg_c1 : g_len.toNat ≤ g_cur.toNat)
    (hg_room : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < vs.work_stk2.length)
    (hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map (fun j => (vs.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hall_m2 : ∀ k, k < usz.toNat → k ≠ isel →
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        [litNeg (vs.work_stk2[isel]?.getD 0#32).toNat,
         litNeg (vs.work_stk2[k]?.getD 0#32).toNat]))
    (hscr2 : scr2.length = h.scratch_cap.toNat)
    (hpre2 : ∀ idx, idx < g_len.toNat → scr2[idx]? = vs.scratch_buf[idx]?)
    (hhi2 : ∀ idx, g_cap.toNat ≤ idx → scr2[idx]? = vs.scratch_buf[idx]?)
    (hseq2 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr2 g_cur.toNat 0)
    (hmg : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr2 lmw ⋆ R) mg)
    (hJ9 : ∀ g_nx mn, aeEmitPost maxA hp F_cur h vs g_len g_cap tmp lmw mclr wsort R g_nx mn →
      wp Γ Q X (.jump J9 (.var g_nx, ())) mn) :
    wp Γ Q X (aeEmitGateExpr (V := Val) (L := Cont) g_cur lhs (usz - 1#32) usz
      h.scratch_buf h.work_stk2 J9) mg := by
  have hmxs : h.max_vars.toNat < 2 * 2 ^ 28 := hwb.max_vars_lt
  have hscr_lt : h.scratch_cap.toNat < 2 ^ 28 := hcb.scratch_cap_lt
  have husz_mv : usz.toNat ≤ h.max_vars.toNat := Nat.le_trans husz_cv hwb.cur_vars_le
  have hws2_l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hg2_cap : g_cur.toNat + 2 ≤ g_cap.toNat := Nat.le_trans (Nat.le_add_right _ _) hg_room
  have hg2_scr : g_cur.toNat + 2 ≤ h.scratch_cap.toNat := Nat.le_trans hg2_cap hg_cap
  have hg_lt_cap := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hg2_cap
  have hg1_lt_cap := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hg2_cap
  have hg_lt_scr : g_cur.toNat < scr2.length :=
    hscr2.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hg2_scr
  have hg1_lt_scr := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hg2_scr
  have hg1_n : (g_cur + 1#64).toNat = g_cur.toNat + 1 :=
    ae_add64 (b := 1#64) (Nat.lt_trans (Nat.lt_trans hg1_lt_scr hscr_lt) (by decide))
  have hg2_n : (g_cur + 2#64).toNat = g_cur.toNat + 2 :=
    ae_add64 (b := 2#64) (Nat.lt_trans (Nat.lt_of_le_of_lt hg2_scr hscr_lt) (by decide))
  let mword := if (usz - 1#32).ule 64#32 then usz - 1#32 else (3#32 <<< 28) ||| (usz - 1#32)
  obtain ⟨hmok1, hmok2⟩ := ae_mword_ok husz3 (Nat.le_trans husz_maxA hmaxA)
  have hno_flag := ae_mword_no_flag husz3 (Nat.le_trans husz_maxA hmaxA)
  let scrm := scr2.set g_cur.toNat lhs
  have hscrm_len : scrm.length = h.scratch_cap.toNat := List.length_set.trans hscr2
  have hg1_scrm : g_cur.toNat + 1 < scrm.length := hscrm_len.symm ▸ hg1_lt_scr
  dsimp only [aeEmitGateExpr]
  refine ae_wp_st32Idx rfl (ae_mem_st_scr hmg hg_lt_scr lhs) fun m0 hm0 =>
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_join_group (fun p mm => p.1 = mword ∧ mm = m0) ?_ ?_
  · rintro _ ⟨mw, ⟨⟩⟩ mm ⟨rfl, rfl⟩
    obtain ⟨hok1, hm1⟩ := ae_mem_st_scr hm0 hg1_scrm mword
    have ha1 : h.scratch_buf + (g_cur + 1#64) * 4#64 =
        h.scratch_buf + BitVec.ofNat 64 (i32.bytes * (g_cur.toNat + 1)) := by
      rw [ae_addr_u64, hg1_n]
    refine ⟨ha1.symm ▸ hok1, ?_⟩
    let scrm1 := scrm.set (g_cur.toNat + 1) mword
    have hm1' : AeMem hp h vs tmp mclr wsort scrm1 lmw R _ := ha1.symm ▸ hm1
    refine wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
      (fun s => (s.1, s.2, ())) (fun s => usz.toNat - s.2.toNat)
      (fun s mk => aeGateWriteInv h vs usz.toNat isel g_cur g_cap lhs mword scr2 tmp lmw mclr
        wsort hp R s.1 s.2 mk)
      (fun _ hJ11 => head_wp_jump rfl rfl <| hJ11 (0#32, 0#32) _
        ⟨Nat.zero_le _, (ite_eq_left (Nat.zero_le isel)).symm, scrm1,
         List.length_set.trans hscrm_len,
         fun _ hi => (List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hi))).trans
           (List.getElem?_set_ne (Nat.ne_of_gt hi)),
         fun _ hi =>
           (List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hg1_lt_cap hi))).trans
             (List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hg_lt_cap hi))),
         (List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _))).trans
           (List.getElem?_set_self hg_lt_scr),
         List.getElem?_set_self hg1_scrm,
         fun _ hj => absurd hj (Nat.not_lt_zero _),
         fun _ ht => absurd ht (Nat.not_lt_zero _), hm1'⟩) ?_
    rintro J11 ⟨oi, k5⟩ mk ⟨hk5_le, hoi, scrk, hscrk, hpk, hhi_k, hgk0, hgk1, hk_has, hk_mem,
      hmk⟩ ihk
    dsimp only [Blocks.get]
    refine ae_jnz_ult (va := k5) (vb := usz) rfl rfl (fun hk5_lt => ?_) (fun hge => ?_)
    · have hk5_ws2 : k5.toNat < vs.work_stk2.length := hws2_l.symm ▸ Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le hk5_lt husz_mv) (Nat.le_mul_of_pos_left _ (by decide))
      have hk51_n : (k5 + 1#32).toNat = k5.toNat + 1 :=
        ae_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk5_lt) usz.isLt)
      refine ae_wp_ld32 (ae_mem_ld_ws2 hmk hk5_ws2) <|
        wp_join_group (fun p mk' => J11 (p.1, k5 + 1#32, ()) mk')
          (fun _ _ _ h => head_wp_add rfl rfl <| head_wp_jump rfl rfl h) fun _ hJ12 =>
        ae_jnz_ne (va := vs.work_stk2[k5.toNat]'hk5_ws2) (vb := lhs) rfl rfl
          (fun hne => ?_) (fun heq => ?_)
      · have hne_nat : k5.toNat ≠ isel := fun h => hne (h ▸ hlhs_ws.symm)
        have hoi_lt : oi.toNat < usz.toNat - 1 := ae_oi_lt hk5_lt hisel_lt hne_nat hoi
        have hg2r_lt : g_cur.toNat + 2 + oi.toNat < h.scratch_cap.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoi_lt _) (Nat.le_trans hg_room hg_cap)
        have hg2r_n : (g_cur + 2#64 + oi.setWidth 64).toNat = g_cur.toNat + 2 + oi.toNat := by
          rw [ae_add64 (by rw [hg2_n, ae_bv32_zext64_toNat]
                           exact Nat.lt_trans (Nat.lt_trans hg2r_lt hscr_lt) (by decide)),
            hg2_n, ae_bv32_zext64_toNat]
        have hg2r_scrk : (g_cur + 2#64 + oi.setWidth 64).toNat < scrk.length :=
          hg2r_n.symm ▸ hscrk.symm ▸ hg2r_lt
        have hstep := ae_gateLoop_write_step hk5_lt hisel_lt
          (Nat.le_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt husz_mv hmxs) (by decide)))
          hne_nat hoi hscrk hg_room hg_cap hk5_ws2 hpk hgk0 hgk1 hk_has hk_mem hhi_k
        refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          head_wp_xor rfl rfl <|
          ae_wp_st32Idx rfl (ae_mem_st_scr hmk hg2r_scrk _) fun m' hm' =>
            head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJ12 (oi + 1#32, ()) m' <|
            ihk (oi + 1#32, k5 + 1#32) m' (hk51_n.symm ▸ ae_sub_succ hk5_lt)
              ⟨hk51_n.symm ▸ Nat.succ_le_of_lt hk5_lt,
               by rw [hk51_n]; exact hstep.1, _, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
               hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
               by rw [hk51_n]; exact hstep.2.2.2.2.2.2.1,
               fun t ht => match hstep.2.2.2.2.2.2.2 t ht with
                 | ⟨j, hj1, hj2, hsq⟩ => ⟨j, hk51_n.symm ▸ hj1, hj2, hsq⟩,
               hg2r_n ▸ hm'⟩
      · have hk5_eq : k5.toNat = isel := Classical.byContradiction fun hne =>
          hws2_nd k5.toNat hk5_lt isel hisel_lt hne (by
            rw [List.getElem?_eq_getElem hk5_ws2, List.getElem?_eq_getElem hisel_cv,
              Option.getD_some, Option.getD_some, ← hlhs_ws, heq])
        have hoi' : oi.toNat = if (k5 + 1#32).toNat ≤ isel then (k5 + 1#32).toNat
            else (k5 + 1#32).toNat - 1 := by
          rw [hoi, hk51_n, hk5_eq, ite_eq_left (Nat.le_refl isel),
            ite_eq_right (Nat.not_succ_le_self isel), Nat.add_sub_cancel]
        exact head_wp_jump rfl rfl <| hJ12 (oi, ()) mk <|
          ihk (oi, k5 + 1#32) mk (hk51_n.symm ▸ ae_sub_succ hk5_lt)
            ⟨hk51_n.symm ▸ Nat.succ_le_of_lt hk5_lt, hoi', scrk, hscrk, hpk, hhi_k, hgk0, hgk1,
             fun j hj1 hj2 => hk_has j (Nat.lt_of_le_of_ne
               (Nat.le_of_lt_succ (hk51_n ▸ hj1 : j < k5.toNat + 1)) (hk5_eq ▸ hj2)) hj2,
             fun t ht => match hk_mem t ht with
               | ⟨j, hj1, hj2, hsq⟩ => ⟨j, hk51_n.symm ▸ Nat.lt_succ_of_lt hj1, hj2, hsq⟩, hmk⟩
    · have hk5_eq : k5.toNat = usz.toNat := Nat.le_antisymm hk5_le hge
      have hcv_bd : 2 * h.cur_vars.toNat < 0xFFFFFFFF := Nat.lt_trans
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hwb.cur_vars_le hmxs) (by decide))
        (by decide)
      have hpost := ae_gateLoop_done hisel_lt husz_maxA husz_cv hcv_bd hg_c1 hg_room hg_cap
        hscrk hws2_lt hisel_cv hent hall_m2 hmok1 hmok2 hno_flag hpre2 hhi2 hseq2 hpk hhi_k
        (hlhs_ws ▸ hgk0) hgk1 hk5_eq hoi hk_has hk_mem
      exact head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        hJ9 _ mk ⟨hpost.1, hpost.2.1, scrk, hscrk, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2, hmk⟩
  · intro _ hJ10
    exact ae_jnz_ule (va := usz - 1#32) (vb := 64#32) rfl rfl
      (fun hle => head_wp_jump rfl rfl <| hJ10 (usz - 1#32, ()) m0 ⟨ae_mword_le usz hle, rfl⟩)
      (fun hgt => head_wp_shl_imm (va := 3#32) (c := 28) rfl rfl <| head_wp_or rfl rfl <|
        head_wp_jump rfl rfl <| hJ10 (3#32 <<< 28 ||| (usz - 1#32), ()) m0
          ⟨ae_mword_gt usz hgt, rfl⟩)

/-! ## 3. Shell Sort Proof (`ae_shell_sort_wp`) -/

@[expose] public noncomputable def aeShellSortExpr {V : Ty → Type} {L : List Ty → Type}
    (ncand : V i32) (tmp mclr : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  aeL2 (.udiv 32) (.var ncand) (.imm (3 : BitVec 32)) fun n3 =>
  .group (sig := [[i32]]) (fun (J2, ()) => .cons (fun (gap, ()) =>
    aeCmp32 .ult (.var gap) (.var n3) fun hlt => .jnz (.var hlt) (
      aeL2 (.mul i32) (.imm (3 : BitVec 32)) (.var gap) fun g3 =>
      aeL2 (.add i32) (.var g3) (.imm (1 : BitVec 32)) fun g31 => .jump J2 (.var g31, ())
    ) (.group (sig := [[i32]]) (fun (J3, ()) => .cons (fun (gap, ()) =>
      aeCmp32 .ugt (.var gap) (.imm (0 : BitVec 32)) fun hpos => .jnz (.var hpos) (
        .group (sig := [[i32]]) (fun (J4, ()) => .cons (fun (si, ()) =>
          aeCmp32 .ult (.var si) (.var ncand) fun hsi => .jnz (.var hsi) (
            aeLd32 tmp si fun vc => aeLd32 mclr si fun vd =>
            .group (sig := [[i32]]) (fun (_J5, ()) => .cons (fun (sj, ()) =>
              aeSt32 tmp sj (.var vc) (aeSt32 mclr sj (.var vd) (
              aeL2 (.add i32) (.var si) (.imm (1 : BitVec 32)) fun si1 => .jump J4 (.var si1, ()))))
              .nil) fun (J5, ()) =>
            .group (sig := [[i32]]) (fun (J6, ()) => .cons (fun (sj, ()) =>
              aeCmp32 .uge (.var sj) (.var gap) fun hsj => .jnz (.var hsj) (
                aeL2 (.sub i32) (.var sj) (.var gap) fun pj =>
                aeLd32 mclr pj fun pd => aeLd32 tmp pj fun pc =>
                aeCmp32 .ult (.var pd) (.var vd) fun hpd =>
                  .jnz (.var hpd) (.jump J5 (.var sj, ())) (
                .group (sig := [[]]) (fun (_J7, ()) => .cons (fun () =>
                  aeSt32 tmp sj (.var pc) (aeSt32 mclr sj (.var pd) (.jump J6 (.var pj, ()))))
                  .nil) fun (J7, ()) =>
                aeCmp32 .eq (.var pd) (.var vd) fun heq => .jnz (.var heq) (
                  aeCmp32 .ule (.var pc) (.var vc) fun hle => .jnz (.var hle)
                    (.jump J5 (.var sj, ())) (.jump J7 ())) (.jump J7 ()))
              ) (.jump J5 (.var sj, ()))) .nil) fun (J6, ()) => .jump J6 (.var si, ())
          ) (aeL2 (.udiv 32) (.var gap) (.imm (3 : BitVec 32)) fun g' => .jump J3 (.var g', ())))
          .nil) fun (J4, ()) => .jump J4 (.var gap, ())
      ) k) .nil) fun (J3, ()) => .jump J3 (.var gap, ()))) .nil) fun (J2, ()) =>
  .jump J2 (.imm (1 : BitVec 32), ())

private abbrev aeShellInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (usz ncand : Nat)
    (lm : List (BitVec 8)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ tmp mclr : List (BitVec 32), tmp.length = h.max_vars.toNat ∧
    mclr.length = h.max_vars.toNat ∧ aeCandsOk vs.work_stk2 tmp usz ncand ∧
    AeMem hp h vs tmp mclr vs.wsort vs.scratch_buf lm R m

public theorem ae_shell_sort_wp {Γ : Env} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {usz ncand : BitVec 32} {tmp1 mclr1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {k : Expr Val Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (htl : tmp1.length = h.max_vars.toNat) (hmclrl : mclr1.length = h.max_vars.toNat)
    (hnc_pos : 0 < ncand.toNat) (hnc_le : ncand.toNat ≤ usz.toNat)
    (hca1 : aeCandsOk vs.work_stk2 tmp1 usz.toNat ncand.toNat)
    (hm1 : (Eq (h.At hp) ⋆ ae_mem h vs tmp1 mclr1 vs.wsort vs.scratch_buf lm1 ⋆ R) m1)
    (hk : ∀ tmp' mclr' m', tmp'.length = h.max_vars.toNat → mclr'.length = h.max_vars.toNat →
      aeCandsOk vs.work_stk2 tmp' usz.toNat ncand.toNat →
      (Eq (h.At hp) ⋆ ae_mem h vs tmp' mclr' vs.wsort vs.scratch_buf lm1 ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (aeShellSortExpr (V := Val) (L := Cont) ncand h.tmp_lits h.min_clr k) m1 := by
  have hmxs : h.max_vars.toNat < 2 * 2 ^ 28 := hwb.max_vars_lt
  have hnc_lt_mv : ncand.toNat ≤ h.max_vars.toNat :=
    Nat.le_trans hnc_le (Nat.le_trans husz_cv hwb.cur_vars_le)
  have hnc_lt : ncand.toNat < 2 * 2 ^ 28 := Nat.lt_of_le_of_lt hnc_lt_mv hmxs
  dsimp only [aeShellSortExpr]
  refine head_wp_udiv rfl rfl (by decide) <|
    wp_while_state_pure (ts := [i32]) (α := BitVec 32) (fun g => (g, ()))
      (fun g => (ncand / 3#32).toNat - g.toNat)
      (fun g => 1 ≤ g.toNat ∧ g.toNat ≤ ncand.toNat)
      (fun _ hJ2 => head_wp_jump rfl rfl <| hJ2 1#32 ⟨Nat.le_refl 1, hnc_pos⟩) ?_
  rintro _ gap ⟨_, hgp_le⟩ ih2; dsimp only [Blocks.get]
  refine ae_jnz_ult (va := gap) (vb := ncand / 3#32) rfl rfl (fun hlt => ?_) (fun _ => ?_)
  · have hkn := ae_knuth_step hnc_lt (ae_udiv3 ncand ▸ hlt)
    exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ih2 (3#32 * gap + 1#32) (Nat.sub_lt_sub_left hlt (hkn.1.symm ▸ hkn.2.2.2))
        ⟨hkn.1.symm ▸ hkn.2.1, hkn.1.symm ▸ hkn.2.2.1⟩
  · refine wp_while_state1 (α := BitVec 32) id (fun g => g.toNat)
      (fun g m => g.toNat ≤ ncand.toNat ∧ aeShellInv hp h vs usz.toNat ncand.toNat lm1 R m)
      (fun _ hJ3 => head_wp_jump rfl rfl <|
        hJ3 gap m1 ⟨hgp_le, tmp1, mclr1, htl, hmclrl, hca1, hm1⟩) ?_
    rintro _ gap' m3 ⟨hgp'_le, tmps, mclrs, hts, hmcs, hcas, hm3⟩ ih3; dsimp only [Blocks.get]
    refine ae_jnz_ugt (va := gap') (vb := 0#32) rfl rfl (fun hgp_pos => ?_)
      (fun _ => hk tmps mclrs m3 hts hmcs hcas hm3)
    refine wp_while_state1 (α := BitVec 32) id (fun si => ncand.toNat - si.toNat)
      (fun si m => gap'.toNat ≤ si.toNat ∧ si.toNat ≤ ncand.toNat ∧
        aeShellInv hp h vs usz.toNat ncand.toNat lm1 R m)
      (fun _ hJ4 => head_wp_jump rfl rfl <|
        hJ4 gap' m3 ⟨Nat.le_refl _, hgp'_le, tmps, mclrs, hts, hmcs, hcas, hm3⟩) ?_
    rintro _ si m4 ⟨hsi_ge, _, tmpi, mclri, hti, hmci, hcai, hm4⟩ ih4; dsimp only [Blocks.get]
    refine ae_jnz_ult (va := si) (vb := ncand) rfl rfl (fun hsi_lt => ?_) (fun _ => ?_)
    · have hsi_ti : si.toNat < tmpi.length := hti.symm ▸ Nat.lt_of_lt_of_le hsi_lt hnc_lt_mv
      have hsi_mc : si.toNat < mclri.length := hmci.symm ▸ Nat.lt_of_lt_of_le hsi_lt hnc_lt_mv
      let vc := tmpi[si.toNat]'hsi_ti; let vd := mclri[si.toNat]'hsi_mc
      have hvc_ok : ∃ i, i < usz.toNat ∧ vc = vs.work_stk2[i]?.getD 0#32 := by
        obtain ⟨i, hi, heq⟩ := hcai si.toNat hsi_lt
        exact ⟨i, hi, Option.some.inj (by rw [← heq, List.getElem?_eq_getElem hsi_ti])⟩
      have hsi1 : (si + 1#32).toNat = si.toNat + 1 :=
        ae_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hsi_lt) ncand.isLt)
      refine ae_wp_ld32 (ae_mem_ld_tmp hm4 hsi_ti) <| ae_wp_ld32 (ae_mem_ld_mclr hm4 hsi_mc) <|
        wp_join_state1 (α := BitVec 32) id
          (fun sj mj => sj.toNat < ncand.toNat ∧ aeShellInv hp h vs usz.toNat ncand.toNat lm1 R mj)
          ?_ (fun _ hJ5 => ?_)
      · rintro _ sj mj ⟨hsj_lt, tmps', mclrs', hts', hmcs', hcas', hm5⟩; dsimp only [Blocks.get]
        have hsj_t' : sj.toNat < tmps'.length := hts'.symm ▸ Nat.lt_of_lt_of_le hsj_lt hnc_lt_mv
        have hsj_m' : sj.toNat < mclrs'.length := hmcs'.symm ▸ Nat.lt_of_lt_of_le hsj_lt hnc_lt_mv
        exact ae_wp_st32 rfl (ae_mem_st_tmp hm5 hsj_t' vc) fun m' hm' =>
          ae_wp_st32 rfl (ae_mem_st_mclr hm' hsj_m' vd) fun m'' hm'' =>
            head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              ih4 (si + 1#32) m'' (hsi1.symm ▸ ae_sub_succ hsi_lt)
                ⟨hsi1.symm ▸ Nat.le_succ_of_le hsi_ge, hsi1.symm ▸ Nat.succ_le_of_lt hsi_lt,
                 tmps'.set sj.toNat vc, mclrs'.set sj.toNat vd,
                 List.length_set.trans hts', List.length_set.trans hmcs',
                 ae_cands_set hcas' hsj_t' hvc_ok, hm''⟩
      · refine wp_while_state1 (α := BitVec 32) id (fun sj => sj.toNat)
          (fun sj mj => sj.toNat < ncand.toNat ∧ aeShellInv hp h vs usz.toNat ncand.toNat lm1 R mj)
          (fun _ hJ6 => head_wp_jump rfl rfl <|
            hJ6 si m4 ⟨hsi_lt, tmpi, mclri, hti, hmci, hcai, hm4⟩) ?_
        rintro _ sj m6 ⟨hsj_lt, tmpj, mclrj, htj, hmcj, hcaj, hm6⟩ ih6; dsimp only [Blocks.get]
        have hdone : _ := hJ5 sj m6 ⟨hsj_lt, tmpj, mclrj, htj, hmcj, hcaj, hm6⟩
        refine ae_jnz_uge (va := sj) (vb := gap') rfl rfl (fun hsj_ge => ?_) (fun _ => hdone)
        have hsj_tj : sj.toNat < tmpj.length := htj.symm ▸ Nat.lt_of_lt_of_le hsj_lt hnc_lt_mv
        have hsj_mj : sj.toNat < mclrj.length := hmcj.symm ▸ Nat.lt_of_lt_of_le hsj_lt hnc_lt_mv
        have hpj_n : (sj - gap').toNat = sj.toNat - gap'.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsj_ge)
        have hpj_lt_sj : (sj - gap').toNat < sj.toNat :=
          hpj_n.symm ▸ Nat.sub_lt (Nat.lt_of_lt_of_le hgp_pos hsj_ge) hgp_pos
        have hpj_lt : (sj - gap').toNat < ncand.toNat := Nat.lt_trans hpj_lt_sj hsj_lt
        have hpj_mj : (sj - gap').toNat < mclrj.length :=
          hmcj.symm ▸ Nat.lt_of_lt_of_le hpj_lt hnc_lt_mv
        have hpj_tj : (sj - gap').toNat < tmpj.length :=
          htj.symm ▸ Nat.lt_of_lt_of_le hpj_lt hnc_lt_mv
        let pd := mclrj[(sj - gap').toNat]'hpj_mj; let pc := tmpj[(sj - gap').toNat]'hpj_tj
        have hpc_ok : ∃ i, i < usz.toNat ∧ pc = vs.work_stk2[i]?.getD 0#32 := by
          obtain ⟨i, hi, heq⟩ := hcaj (sj - gap').toNat hpj_lt
          exact ⟨i, hi, Option.some.inj (by rw [← heq, List.getElem?_eq_getElem hpj_tj])⟩
        refine head_wp_sub rfl rfl <|
          ae_wp_ld32 (ae_mem_ld_mclr hm6 hpj_mj) <| ae_wp_ld32 (ae_mem_ld_tmp hm6 hpj_tj) <|
          ae_jnz_ult (va := pd) (vb := vd) rfl rfl (fun _ => hdone) fun _ =>
          wp_join0 (fun m7 => m7 = m6)
            (fun _ _ hm7 => by
              subst hm7; dsimp only [Blocks.get]
              exact ae_wp_st32 rfl (ae_mem_st_tmp hm6 hsj_tj pc) fun m' hm' =>
                ae_wp_st32 rfl (ae_mem_st_mclr hm' hsj_mj pd) fun m'' hm'' =>
                  head_wp_jump rfl rfl <| ih6 (sj - gap') m'' hpj_lt_sj
                    ⟨hpj_lt, tmpj.set sj.toNat pc, mclrj.set sj.toNat pd,
                     List.length_set.trans htj, List.length_set.trans hmcj,
                     ae_cands_set hcaj hsj_tj hpc_ok, hm''⟩)
            (fun _ hJ7 => ae_jnz_eq (va := pd) (vb := vd) rfl rfl
              (fun _ => ae_jnz_ule (va := pc) (vb := vc) rfl rfl
                (fun _ => hdone) (fun _ => hJ7 m6 rfl)) (fun _ => hJ7 m6 rfl))
    · have hg'_lt : (gap' / 3#32).toNat < gap'.toNat :=
        ae_udiv3 gap' ▸ Nat.div_lt_self hgp_pos (by decide)
      exact head_wp_udiv rfl rfl (by decide) <| head_wp_jump rfl rfl <|
        ih3 (gap' / 3#32) m4 hg'_lt ⟨Nat.le_trans (Nat.le_of_lt hg'_lt) hgp'_le,
          tmpi, mclri, hti, hmci, hcai, hm4⟩

/-! ## 4. First-Candidate Watch Scan Proof (`ae_ciz_scan_wp`) -/

public theorem aeListGetElemCongr {α : Type _} {l : List α} {i j : Nat}
    (hij : i = j) (hi : i < l.length) (hj : j < l.length) : l[i] = l[j] := by
  subst hij; rfl

@[expose] public noncomputable def aeCizScanExpr {V : Ty → Type} {L : List Ty → Type}
    (ticks tick_lim nlits off64 wend64 : V i64) (sn not_lhs : V i32)
    (wstk lm mclr : V i64) (Jw : L [i64, i32, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i32, i64]]) (fun (J9, ()) =>
    .cons (fun (tki, (mc, (wi, ()))) => aeCmp64 .ult (.var wi) (.var wend64) fun hwi =>
      .jnz (.var hwi) (aeCmp64 .ult (.var tki) (.var tick_lim) fun htk => .jnz (.var htk) (
        aeLd32Idx wstk wi fun w0 => aeL2 (.add i64) (.var wi) (.imm (1 : BitVec 64)) fun w1 =>
        aeL2 (.add i64) (.var tki) (.imm (1 : BitVec 64)) fun t1 =>
        .group (sig := [[i32, i64]]) (fun (_J10, ()) => .cons (fun (sn', (wn, ())) =>
          .jump J9 (.var t1, (.var sn', (.var wn, ())))) .nil) fun (J10, ()) =>
        aeL2 (.and i32) (.var w0) (.imm (2147483648 : BitVec 32)) fun b =>
        aeCmp32 .ne (.var b) (.imm (0 : BitVec 32)) fun hb => .jnz (.var hb) (
          aeL2 (.and i32) (.var w0) (.imm (2147483647 : BitVec 32)) fun ot =>
          .group (sig := [[i32]]) (fun (_J11, ()) => .cons (fun (sn', ()) =>
            .jump J10 (.var sn', (.var w1, ()))) .nil) fun (J11, ()) =>
          aeL1 (.zext 32 64) (.var ot) fun ot64 =>
          aeCmp64 .ult (.var ot64) (.var nlits) fun hol => .jnz (.var hol) (
          aeCmp32 .ne (.var ot) (.var not_lhs) fun hne => .jnz (.var hne) (
            aeLd8 lm ot fun lmo => aeL1 (.trunc 32 8) (.imm (1 : BitVec 32)) fun u1 =>
            aeL1 (.zext 8 32) (.var lmo) fun b32 => aeL1 (.zext 8 32) (.var u1) fun u32 =>
            aeCmp32 .eq (.var b32) (.var u32) fun h1 => .jnz (.var h1) (
              aeL1 (.zext 32 64) (.var ot) fun o64 =>
              aeL2 (.add i64) (.var lm) (.var o64) fun p =>
              aeL1 (.trunc 32 8) (.imm (3 : BitVec 32)) fun v3 =>
              .store (t := i8) (.var v3) (.var p) (aeSt32 mclr mc (.var ot) (
                aeL2 (.add i32) (.var mc) (.imm (1 : BitVec 32)) fun mc1 =>
                .jump J11 (.var mc1, ())))
            ) (.jump J11 (.var mc, ()))
          ) (.jump J11 (.var mc, ()))) (.jump J11 (.var mc, ()))
        ) (aeCmp64 .uge (.var w1) (.var wend64) fun hge => .jnz (.var hge)
          (.jump Jw (.var t1, (.var mc, (.var w1, ()))))
          (aeL2 (.add i64) (.var w1) (.imm (1 : BitVec 64)) fun w2 =>
            .jump J10 (.var mc, (.var w2, ()))))
      ) (.jump Jw (.var tki, (.var mc, (.var wi, ())))))
      (.jump Jw (.var tki, (.var mc, (.var wi, ()))))) .nil) fun (J9, ()) =>
  .jump J9 (.var ticks, (.var sn, (.var off64, ())))

public theorem ae_ciz_scan_wp {Γ : Env} {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {alen : Nat} {ar : List (BitVec 32)} {vs : ArrVals} {usz : BitVec 32}
    {tick_lim ticks : BitVec 64} {sn lhs : BitVec 32} {isel : Nat}
    {tmpi mclri wsorti scri : List (BitVec 32)} {lmi : List (BitVec 8)}
    {R : Mem 64 → Prop} {mi : Mem 64} {Jw : Cont [i64, i32, i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (_hcb : CongCapBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (husz_u31 : usz.toNat < 2 ^ 31) (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ i, i < usz.toNat → (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < vs.work_stk2.length)
    (hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv)
    (hlmi : lmi.length = 2 * h.max_vars.toNat) (hmci : mclri.length = h.max_vars.toNat)
    (hbi : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lmi) (hsn_z : sn = 0#32)
    (hlm_all1 : ∀ k, k < usz.toNat →
      lmi[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmi : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsorti scri lmi ⋆ R) mi)
    (hnl_w0 : ((lhs ^^^ 1#32).setWidth 64 <<< 1#64).toNat < vs.watch_vec.length)
    (hnl_w1 : ((lhs ^^^ 1#32).setWidth 64 <<< 1#64 + 1#64).toNat < vs.watch_vec.length)
    (hJw : ∀ tkw snw wpb mw,
      (snw.toNat ≤ usz.toNat - 1 ∧ ∃ lmw mclrw,
        aeScanInv hp F_cur h vs usz.toNat isel (lhs ^^^ 1#32) tmpi mclrw wsorti scri R snw lmw
          mw) →
      wp Γ Q X (.jump Jw (.var tkw, (.var snw, (.var wpb, ())))) mw) :
    let off64 := BitVec.setWidth 64
      (vs.watch_vec[((lhs ^^^ 1#32).setWidth 64 <<< 1#64).toNat]'hnl_w0)
    let wend64 := off64 + BitVec.setWidth 64
      (vs.watch_vec[((lhs ^^^ 1#32).setWidth 64 <<< 1#64 + 1#64).toNat]'hnl_w1)
    wp Γ Q X (aeCizScanExpr (V := Val) (L := Cont) ticks tick_lim
      (BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64) off64 wend64 sn (lhs ^^^ 1#32)
      h.watch_stk h.lit_mark h.min_clr Jw) mi := by
  intro off64 wend64
  have hmxs : h.max_vars.toNat < 2 * 2 ^ 28 := hwb.max_vars_lt
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hwb.wcap_lt
  have hcv_le := hwb.cur_vars_le
  have hcv_lt : h.cur_vars.toNat < 2 * 2 ^ 28 := Nat.lt_of_le_of_lt hcv_le hmxs
  have hwsl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  let not_lhs := lhs ^^^ 1#32
  have hlhs_lt : lhs.toNat < 2 * h.cur_vars.toNat := by
    rw [hlhs_ws]; have q := hws2_lt isel hisel_lt
    rwa [List.getElem?_eq_getElem hisel_cv, Option.getD_some] at q
  have hnl_lt : not_lhs.toNat < 2 * h.cur_vars.toNat := ae_not_lt hlhs_lt
  have h2nl_lt : 2 * not_lhs.toNat + 1 < 2 ^ 64 := Nat.lt_trans
    (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_trans hnl_lt (Nat.mul_lt_mul_of_pos_left hcv_lt (by decide))) (by decide)))
    (by decide)
  have hnl_i0 : ((not_lhs.setWidth 64) <<< 1#64).toNat = 2 * not_lhs.toNat := by
    change ((not_lhs.setWidth 64) <<< (1 : Nat)).toNat = 2 * not_lhs.toNat
    rw [ae_bv64_shl1_nat_eq (by rw [ae_bv32_zext64_toNat]; exact Nat.lt_of_succ_lt h2nl_lt),
      ae_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt h2nl_lt)]
  have hnl_i1 : (((not_lhs.setWidth 64) <<< 1#64) + 1#64).toNat = 2 * not_lhs.toNat + 1 := by
    rw [ae_add64 (b := 1#64) (hnl_i0.symm ▸ h2nl_lt), hnl_i0]; rfl
  obtain ⟨hw_ub, hw_sl⟩ := ae_mode_slices hwb hwt hnl_lt
  have hoff_nat : off64.toNat = watchOff vs.watch_vec not_lhs.toNat := ae_wvec_off hnl_i0 hnl_w0
  have hadd_nat := ae_wvec_add_toNat hnl_i0 hnl_i1 hnl_w0 hnl_w1
  have hwend_nat : wend64.toNat = watchOff vs.watch_vec not_lhs.toNat +
      watchSize vs.watch_vec not_lhs.toNat := by
    have hlo : off64.toNat + (BitVec.setWidth 64
        (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 + 1#64).toNat]'hnl_w1)).toNat =
        watchOff vs.watch_vec not_lhs.toNat + watchSize vs.watch_vec not_lhs.toNat := by
      dsimp only [off64, not_lhs] at hadd_nat ⊢
      rw [ae_bv32_zext64_toNat, ae_bv32_zext64_toNat, hadd_nat]
    dsimp only [wend64]
    rw [ae_add64 (hlo.symm ▸ Nat.lt_trans (Nat.lt_of_le_of_lt hw_ub hwc) (by decide))]; exact hlo
  have hwend_bd : wend64.toNat ≤ h.wcap.toNat := hwend_nat.symm ▸ hw_ub
  have hwend_ge : off64.toNat ≤ wend64.toNat := by
    rw [hoff_nat, hwend_nat]; exact Nat.le_add_right _ _
  have hslice_init : aeSliceOk F_cur h alen ar vs.watch_stk not_lhs off64 wend64 := by
    rw [aeSliceOk, hoff_nat, hwend_nat, Nat.add_sub_cancel_left]; exact hw_sl
  have hnl_eq : not_lhs = (vs.work_stk2[isel]?.getD 0#32) ^^^ 1#32 := by
    dsimp only [not_lhs]; rw [hlhs_ws, List.getElem?_eq_getElem hisel_cv, Option.getD_some]
  have h2cv_lt : 2 * h.cur_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hcv_lt (by decide)) (by decide)
  let nlits := BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64
  have hnlits_eq : nlits.toNat = 2 * h.cur_vars.toNat := by
    have hc64 : (BitVec.ofNat 64 h.cur_vars.toNat).toNat = h.cur_vars.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hcv_lt (by decide))]
    change (BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat
    rw [ae_bv64_shl1_nat_eq (hc64.symm ▸ h2cv_lt), hc64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h2cv_lt]
  have hinit := ae_scan0_init_all (F_cur := F_cur) (isel := isel) hws2_lt hcv_le
    hlm_all1 hbi.1 not_lhs
  have husz_mv : usz.toNat ≤ h.max_vars.toNat := Nat.le_trans husz_cv hcv_le
  have husz_pos : 0 < usz.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hisel_lt
  change wp Γ Q X (aeCizScanExpr (V := Val) (L := Cont) ticks tick_lim nlits off64 wend64 sn
    not_lhs h.watch_stk h.lit_mark h.min_clr Jw) mi
  dsimp only [aeCizScanExpr]
  refine wp_while_state (ts := [i64, i32, i64]) (α := BitVec 64 × BitVec 32 × BitVec 64)
    (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => wend64.toNat - s.2.2.toNat)
    (fun s mw => off64.toNat ≤ s.2.2.toNat ∧ s.2.2.toNat ≤ wend64.toNat ∧
      aeSliceOk F_cur h alen ar vs.watch_stk not_lhs s.2.2 wend64 ∧
      ∃ lmw mclrw, aeScanInv hp F_cur h vs usz.toNat isel not_lhs tmpi mclrw wsorti scri R
        s.2.1 lmw mw)
    (fun _ hJ9 => head_wp_jump rfl rfl <| hJ9 (ticks, sn, off64) mi
      ⟨Nat.le_refl _, hwend_ge, hslice_init, lmi, mclri, hlmi, hmci, hbi,
       fun _ hr => absurd (hsn_z ▸ hr) (Nat.not_lt_zero _),
       by rw [hsn_z]; exact hinit.1, hinit.2, hmi⟩) ?_
  rintro J9 ⟨tkw, mcnt, w_idx⟩ mw ⟨hw_ge, hw_le, hslice, lmw, mclrw, hlmw, hmcrw, hbw, hsvw,
    hcntw, hentw, hmw⟩ ihw
  dsimp only [Blocks.get]
  have hsn_le_w : mcnt.toNat ≤ usz.toNat - 1 := by
    have hle := ae_countP_le_excl usz.toNat isel (aeMarkGood lmw vs.work_stk2)
    rw [ite_eq_left hisel_lt] at hle; exact hcntw.symm ▸ hle
  have hw_exit : wp Γ Q X (.jump Jw (.var tkw, (.var mcnt, (.var w_idx, ())))) mw :=
    hJw tkw mcnt w_idx mw ⟨hsn_le_w, lmw, mclrw, hlmw, hmcrw, hbw, hsvw, hcntw, hentw, hmw⟩
  refine ae_jnz_ult (va := w_idx) (vb := wend64) rfl rfl (fun hw_lt => ?_) (fun _ => hw_exit)
  refine ae_jnz_ult (va := tkw) (vb := tick_lim) rfl rfl (fun _ => ?_) (fun _ => hw_exit)
  obtain ⟨w0, hw0_some, hw0_cases⟩ := cg_slice_pop_step hslice (Nat.sub_pos_of_lt hw_lt)
  have hw_wstk : w_idx.toNat < vs.watch_stk.length :=
    hwsl.symm ▸ Nat.lt_of_lt_of_le hw_lt hwend_bd
  have hw0_eq : vs.watch_stk[w_idx.toNat]'hw_wstk = w0 :=
    Option.some.inj (List.getElem?_eq_getElem hw_wstk ▸ hw0_some)
  have hwi1 : (w_idx + 1#64).toNat = w_idx.toNat + 1 :=
    ae_add64 (b := 1#64) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hw_lt) wend64.isLt)
  refine ae_wp_ld32Idx (hw0_eq ▸ ae_mem_ld_wstk hmw hw_wstk) <|
    head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    wp_join_group (fun p mv => J9 (tkw + 1#64, p.1, p.2.1, ()) mv) (fun _ _ _ h => h)
      fun J10 hJ10 =>
    head_wp_and rfl rfl <|
    ae_jnz_ne (va := w0 &&& 0x80000000#32) (vb := 0#32) rfl rfl (fun hbin => ?_) (fun hnb => ?_)
  · rcases hw0_cases with ⟨_, hent_bin, hslice_nx⟩ | ⟨hzero, _⟩
    · have hst := ae_watch_step Nat.zero_lt_one hwi1 (hwi1.symm ▸ Nat.succ_le_of_lt hw_lt) hslice_nx
      refine head_wp_and rfl rfl <|
        wp_join_group (fun p mm => J10 (p.1, w_idx + 1#64, ()) mm) (fun _ _ _ h => h)
          fun J11 hJ11 => ?_
      have mkJ11 : ∀ mc_nx mm, (∃ lmv mclrv, aeScanInv hp F_cur h vs usz.toNat isel not_lhs tmpi
          mclrv wsorti scri R mc_nx lmv mm) → J11 (mc_nx, ()) mm := fun mc_nx mm ⟨lmv, mclrv, hi⟩ =>
        hJ11 (mc_nx, ()) mm <| hJ10 (mc_nx, w_idx + 1#64, ()) mm <|
          ihw (tkw + 1#64, mc_nx, w_idx + 1#64) mm (hwi1.symm ▸ ae_sub_succ hw_lt)
            ⟨Nat.le_trans hw_ge (Nat.le_of_lt hst.1), hst.2.1, hst.2.2, lmv, mclrv, hi⟩
      have hstay : J11 (mcnt, ()) mw :=
        mkJ11 mcnt mw ⟨lmw, mclrw, hlmw, hmcrw, hbw, hsvw, hcntw, hentw, hmw⟩
      let other := w0 &&& 0x7FFFFFFF#32
      refine head_wp_zext rfl (by decide) <|
        ae_jnz_ult (va := other.setWidth 64) (vb := nlits) rfl rfl
          (fun hc_ot => ?_) (fun _ => hstay)
      refine ae_jnz_ne (va := other) (vb := not_lhs) rfl rfl (fun hot_ne => ?_) (fun _ => hstay)
      have hot_lt_cv : other.toNat < 2 * h.cur_vars.toNat := by
        rw [ae_bv32_zext64_toNat, hnlits_eq] at hc_ot; exact hc_ot
      have hot_lt : other.toNat < 2 * h.max_vars.toNat :=
        Nat.lt_of_lt_of_le hot_lt_cv (Nat.mul_le_mul_left 2 hcv_le)
      have hot_lm : other.toNat < lmw.length := hlmw.symm ▸ hot_lt
      refine ae_wp_ld8_eq1 (ae_mem_ld_lm hmw hot_lm) (fun hmk1 => ?_) (fun _ => hstay)
      have hsn_mc : mcnt.toNat < mclrw.length := hmcrw.symm ▸ Nat.lt_of_le_of_lt hsn_le_w
        (Nat.lt_of_lt_of_le (Nat.sub_lt husz_pos Nat.zero_lt_one) husz_mv)
      exact ae_wp_st8_3 (ae_mem_st_lm hmw hot_lm 3#8) fun m1 hm1 =>
        ae_wp_st32 rfl (ae_mem_st_mclr hm1 hsn_mc other) fun m2 hm2 =>
          head_wp_add rfl rfl <| mkJ11 (mcnt + 1#32) m2
            ⟨_, _, (ae_scan_step_ok hisel_lt hws2_nd hlmw hmcrw hbw hsvw hcntw hnl_eq husz_u31
              husz_mv hot_lt hot_ne hot_lm hmk1 hent_bin hentw hm2).2⟩
    · exact absurd hzero hbin
  · rcases hw0_cases with ⟨hne0, _⟩ | ⟨_, hrem2, _, _, _, hslice_nx⟩
    · exact absurd hnb hne0
    · have hw2_le : w_idx.toNat + 2 ≤ wend64.toNat :=
        Nat.add_comm 2 w_idx.toNat ▸ (Nat.le_sub_iff_add_le (Nat.le_of_lt hw_lt)).mp hrem2
      refine ae_jnz_uge (va := w_idx + 1#64) (vb := wend64) rfl rfl
        (fun hge => False.elim (Nat.not_lt_of_ge (hwi1 ▸ hge)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hw2_le)))
        (fun _ => ?_)
      have hw2 : (w_idx + 1#64 + 1#64).toNat = w_idx.toNat + 2 :=
        (ae_add64 (b := 1#64) (hwi1.symm ▸ Nat.lt_of_le_of_lt hw2_le wend64.isLt)).trans
          (congrArg Nat.succ hwi1)
      have hst := ae_watch_step (by decide) hw2 (hw2.symm ▸ hw2_le) hslice_nx
      exact head_wp_add rfl rfl <| hJ10 (mcnt, w_idx + 1#64 + 1#64, ()) mw <|
        ihw (tkw + 1#64, mcnt, w_idx + 1#64 + 1#64) mw
          (Nat.sub_lt_sub_left hw_lt (hw2.symm ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self _)))
          ⟨Nat.le_trans hw_ge (Nat.le_of_lt hst.1), hst.2.1, hst.2.2, lmw, mclrw, hlmw, hmcrw,
            hbw, hsvw, hcntw, hentw, hmw⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
