/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Shared Memory, Sub-AST & Watch Helpers for `kissat_walk_enter_dense`

Zero `public section`, zero `Proof.*` imports, pure `FC.Head` + `MemLemmas` proofs.
(`Proofs.Walk.EnterDenseHelpers`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Walk LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Common LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem ed_sub_step {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem ed_2mul_le {k cap : Nat} (h : k ≤ cap / 2) : 2 * k ≤ cap :=
  Nat.le_trans (Nat.mul_le_mul_left 2 h) (Nat.mul_div_le cap 2)
private theorem ed_2mul_add1_lt {k cap : Nat} (h : k < cap / 2) : 2 * k + 1 < cap :=
  Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; exact Nat.lt_succ_self _)
    (ed_2mul_le (Nat.succ_le_of_lt h))
private theorem ed_2mul_lt {k cap : Nat} (h : k < cap / 2) : 2 * k < cap :=
  Nat.lt_of_succ_lt (ed_2mul_add1_lt h)
private theorem ed_lit_lt31 {n cv mv : Nat} (hn : n < 2 * cv) (hcv : cv ≤ mv)
    (hmx : mv < 2 * 2 ^ 28) : n + 1 < 2 ^ 31 :=
  Nat.lt_of_le_of_lt
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hn (Nat.mul_le_mul_left 2 hcv)))
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide))
private theorem ed_shl1_toNat {k : BitVec 64} {cap : Nat} (hk : k.toNat < cap / 2)
    (hcap : cap < 2 * 2 ^ 28) : (k <<< (1 : Nat)).toNat = 2 * k.toNat :=
  bv64_shl1_lt63_toNat (Nat.lt_trans (Nat.lt_of_lt_of_le hk (Nat.div_le_self _ _))
    (Nat.lt_trans hcap (by decide)))
private theorem ed_shl1_add1_toNat {k : BitVec 64} {cap : Nat} (hk : k.toNat < cap / 2)
    (hcap : cap < 2 * 2 ^ 28) : (k <<< (1 : Nat) + 1#64).toNat = 2 * k.toNat + 1 := by
  have hsh := ed_shl1_toNat hk hcap
  have hlt : (k <<< (1 : Nat)).toNat + 1 < 2 ^ 64 := by
    rw [hsh]; exact Nat.lt_trans (ed_2mul_add1_lt hk) (Nat.lt_trans hcap (by decide))
  rw [bv64_add1_toNat hlt, hsh]
private theorem ed_addr64_4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm
private theorem ed_addr32_1 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]

section SepMem
private theorem ed_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  Exists.elim (sep_extract_eq2 h) fun _ hex => loadVal_frame hex.2 (hl hex.1)
private theorem ed_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  Exists.elim (sep_extract_eq2 h) fun _ hex =>
    have hr := hs hex.1; ⟨storeOk_frame hex.2 hr.1, sep_eq_subst hr.2 (storeMem_frame hex.2 hr.1 v)⟩
private theorem ed_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ h)
private theorem ed_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
      (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  have hr := store_array v hb hi (sep_comm P (array a xs) ▸ h)
  ⟨hr.1, sep_comm (array a (xs.set i v)) P ▸ hr.2⟩
private theorem ed_hdr_st_base {h0 h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m) :
    storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh
  rw [hsp] at hm1; have hr := store_cell64 v hm1
  refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
  exact hr.2
private theorem ed_sep9_eq {H A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ emp)))))))) ⋆ R) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ R) := by
  rw [sep_emp, ← sep_assoc H A1, ← sep_assoc (H ⋆ A1) A2, ← sep_assoc (H ⋆ A1 ⋆ A2) A3,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3) A4, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4) A5,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A6, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6) A7]
private theorem ed_sep9_right {H A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ R) := by
  rw [← sep_assoc H A1, ← sep_assoc (H ⋆ A1) A2, ← sep_assoc (H ⋆ A1 ⋆ A2) A3,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3) A4, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4) A5,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A6, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6) A7,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) A8]
end SepMem

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
private theorem ed_jnz_ult {a b : Arg Val i64} {e₁ e₂ : Expr Val Cont []}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i64 Ty.bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem ed_jnz_ne32 {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont []}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i32 Ty.bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem ed_jnz_eq0_u8 {x : BitVec 8} {e₁ e₂ : Expr Val Cont []}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p0 => .let_ ⟨.zext 8 32, (.var x, ())⟩ fun p1 =>
      .let_ ⟨.zext 8 32, (.var p0.fst, ())⟩ fun p2 =>
      .let_ ⟨.cmp .eq i32 Ty.bool rfl, (.var p1.fst, .var p2.fst, ())⟩ fun p3 =>
      .jnz (.var p3.fst) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)
private theorem ed_jnz_eq0_i8 {x : BitVec 8} {e₁ e₂ : Expr Val Cont []}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p0 => .let_ ⟨.sext 8 32, (.var x, ())⟩ fun p1 =>
      .let_ ⟨.sext 8 32, (.var p0.fst, ())⟩ fun p2 =>
      .let_ ⟨.cmp .eq i32 Ty.bool rfl, (.var p1.fst, .var p2.fst, ())⟩ fun p3 =>
      .jnz (.var p3.fst) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)
private theorem ed_wp_ld32_64 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont []} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (ed_addr64_4 base idx hn).symm ▸ hl, hk⟩
private theorem ed_wp_ld8_32 {base : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont []}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var base, .var p0.fst, ())⟩ fun p1 => .load i8 (.var p1.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ⟨v, (ed_addr32_1 base idx).symm ▸ hl, hk⟩
private theorem ed_wp_st8_32 {base : BitVec 64} {idx c : BitVec 32} {P' : Mem 64 → Prop}
    {k : Expr Val Cont []}
    (hs : storeOk m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) ∧
      P' (storeMem m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) (c.setWidth 8)))
    (hk : ∀ m', P' m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var base, .var p0.fst, ())⟩ fun p1 =>
      .let_ ⟨.trunc 32 8, (.imm c, ())⟩ fun p2 => .store (.var p2.fst) (.var p1.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide)
    ⟨(ed_addr32_1 base idx).symm ▸ hs.1, hk _ ((ed_addr32_1 base idx).symm ▸ hs.2)⟩
end HeadKit

/-! ## 1. Separation & Pure Watch/Pair Helpers -/

public abbrev EnterDenseMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ ArrSet h walkEnterDenseArrs vs ⋆ R) m

public abbrev EnterDenseUnfMem (hHdr h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (lm : List (BitVec 8)) (wvec wstk scr : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (hHdr.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i8) h.lit_mark lm ⋆
    array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort vs.wsort ⋆
    array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.flags vs.flags ⋆ R) m

public theorem enterDenseMem_unfold {hHdr h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : hHdr.values = h.values ∧ hHdr.lit_mark = h.lit_mark ∧ hHdr.level = h.level ∧
      hHdr.watch_vec = h.watch_vec ∧ hHdr.watch_stk = h.watch_stk ∧
      hHdr.wsort = h.wsort ∧ hHdr.scratch_buf = h.scratch_buf ∧ hHdr.flags = h.flags)
    (hm : EnterDenseMem hHdr hp vs R m) :
    EnterDenseUnfMem hHdr h hp vs vs.lit_mark vs.watch_vec vs.watch_stk vs.scratch_buf R m := by
  dsimp only [EnterDenseMem, walkEnterDenseArrs, ArrSet, ArrSet.sepL, List.map, arrAtom] at hm
  rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2, ed_sep9_eq] at hm
  exact hm

public theorem enterDenseMem_fold {hHdr h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {lm : List (BitVec 8)} {wvec wstk scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : hHdr.values = h.values ∧ hHdr.lit_mark = h.lit_mark ∧ hHdr.level = h.level ∧
      hHdr.watch_vec = h.watch_vec ∧ hHdr.watch_stk = h.watch_stk ∧
      hHdr.wsort = h.wsort ∧ hHdr.scratch_buf = h.scratch_buf ∧ hHdr.flags = h.flags)
    (hm : EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m) :
    EnterDenseMem hHdr hp
      (((vs.set .lit_mark lm).set .watch_vec wvec).set .watch_stk wstk |>.set .scratch_buf scr)
      R m := by
  dsimp only [EnterDenseMem, walkEnterDenseArrs, ArrSet, ArrSet.sepL, List.map, arrAtom]
  dsimp only [EnterDenseUnfMem] at hm
  rw [← ha.1, ← ha.2.1, ← ha.2.2.1, ← ha.2.2.2.1, ← ha.2.2.2.2.1, ← ha.2.2.2.2.2.1,
    ← ha.2.2.2.2.2.2.1, ← ha.2.2.2.2.2.2.2] at hm
  exact ed_sep9_eq.symm ▸ hm

public theorem enterDenseUnfMem_of_right {hHdr h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {lm : List (BitVec 8)} {wvec wstk scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hHdr.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i8) h.lit_mark lm ⋆ (array (t := i32) h.level vs.level ⋆
      (array (t := i32) h.watch_vec wvec ⋆ (array (t := i32) h.watch_stk wstk ⋆
      (array (t := i32) h.wsort vs.wsort ⋆ (array (t := i32) h.scratch_buf scr ⋆
      (array (t := i32) h.flags vs.flags ⋆ R))))))))) m) :
    EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m := by
  rw [ed_sep9_right] at hm; exact hm

section UnfMemOps
variable {hHdr h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {lm : List (BitVec 8)}
  {wvec wstk scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
private theorem unf_ld_vals {i : Nat} (hi : i < vs.values.length)
    (hm : EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  ed_ld_l hm fun a => ed_ld_l a fun a => ed_ld_l a fun a => ed_ld_l a fun a =>
    ed_ld_l a fun a => ed_ld_l a fun a => ed_ld_l a fun a => ed_ld_l a (ed_ld_r (by decide) hi)
private theorem unf_ld_lm {i : Nat} (hi : i < lm.length)
    (hm : EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m) :
    loadVal m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) = some (lm[i]'hi) :=
  ed_ld_l hm fun a => ed_ld_l a fun a => ed_ld_l a fun a => ed_ld_l a fun a =>
    ed_ld_l a fun a => ed_ld_l a fun a => ed_ld_l a (ed_ld_r (by decide) hi)
private theorem unf_st_lm {i : Nat} (v : BitVec 8) (hi : i < lm.length)
    (hm : EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m) :
    storeOk m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
      EnterDenseUnfMem hHdr h hp vs (lm.set i v) wvec wstk scr R
        (storeMem m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  ed_st_l hm fun a => ed_st_l a fun a => ed_st_l a fun a => ed_st_l a fun a =>
    ed_st_l a fun a => ed_st_l a fun a => ed_st_l a (ed_st_r (t := i8) v (by decide) hi)
private theorem unf_ld_wstk {i : Nat} (hi : i < wstk.length)
    (hm : EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m) :
    loadVal m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) = some (wstk[i]'hi) :=
  ed_ld_l hm fun a => ed_ld_l a fun a => ed_ld_l a fun a => ed_ld_l a (ed_ld_r (by decide) hi)
private theorem unf_ld_scr {i : Nat} (hi : i < scr.length)
    (hm : EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) = some (scr[i]'hi) :=
  ed_ld_l hm fun a => ed_ld_l a (ed_ld_r (by decide) hi)
private theorem unf_st_scr {i : Nat} (v : BitVec 32) (hi : i < scr.length)
    (hm : EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m) :
    storeOk m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) ∧
      EnterDenseUnfMem hHdr h hp vs lm wvec wstk (scr.set i v) R
        (storeMem m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ed_st_l hm fun a => ed_st_l a (ed_st_r (t := i32) v (by decide) hi)
end UnfMemOps

@[expose] public def PairsOk (F_cur : List (List Nat)) (cv : Nat) (scr : List (BitVec 32))
    (nb : Nat) : Prop :=
  ∀ k < nb,
    let a := scr[2 * k]?.getD 0#32
    let b := scr[2 * k + 1]?.getD 0#32
    a.toNat < 2 * cv ∧ b.toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])

private theorem pairsOk_push {F_cur : List (List Nat)} {cv : Nat}
    {scr : List (BitVec 32)} {nb : Nat} {a b : BitVec 32}
    (hp : PairsOk F_cur cv scr nb) (hnb1 : 2 * nb + 1 < scr.length)
    (ha : a.toNat < 2 * cv) (hb : b.toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) :
    PairsOk F_cur cv ((scr.set (2 * nb) a).set (2 * nb + 1) b) (nb + 1) := by
  intro k hk
  by_cases hkn : k = nb
  · subst hkn
    have h0 : ((scr.set (2 * k) a).set (2 * k + 1) b)[2 * k]? = some a := by
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
        List.getElem?_set_self (Nat.lt_of_succ_lt hnb1)]
    have h1 : ((scr.set (2 * k) a).set (2 * k + 1) b)[2 * k + 1]? = some b := by
      rw [List.getElem?_set_self (by rw [List.length_set]; exact hnb1)]
    simp only [h0, h1, Option.getD_some]; exact ⟨ha, hb, hent⟩
  · have hk_lt : k < nb := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
    have h2lt : 2 * k < 2 * nb := Nat.mul_lt_mul_of_pos_left hk_lt (by decide)
    have h2lt1 : 2 * k + 1 < 2 * nb := Nat.lt_of_lt_of_le
      (by rw [Nat.mul_succ]; exact Nat.lt_succ_self _)
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hk_lt))
    have h0 : ((scr.set (2 * nb) a).set (2 * nb + 1) b)[2 * k]? = scr[2 * k]? := by
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt h2lt)),
        List.getElem?_set_ne (Nat.ne_of_gt h2lt)]
    have h1 : ((scr.set (2 * nb) a).set (2 * nb + 1) b)[2 * k + 1]? = scr[2 * k + 1]? := by
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_right h2lt 1)),
        List.getElem?_set_ne (Nat.ne_of_gt h2lt1)]
    simp only [h0, h1]; exact hp k hk_lt

public theorem binOnlyWatchSliceOk_of_watchSliceOk
    {F_cur : List (List Nat)} {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hw : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hnil : arenaWatchLargePairs wstk p rem = []) :
    BinOnlyWatchSliceOk F_cur cv wstk lit p rem := by
  induction hw with
  | empty => exact .empty
  | @bin p rem w0 h1 h2 h3 h4 h5 _ ih =>
    have hnil' : arenaWatchLargePairs wstk (p + 1) rem = [] := by
      have hs : arenaWatchLargePairs wstk p (rem + 1) =
          if (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 then
            match rem with
            | 0 => []
            | r' + 1 => (wstk[p]?.getD 0#32, wstk[p + 1]?.getD 0#32) ::
                arenaWatchLargePairs wstk (p + 2) r'
          else arenaWatchLargePairs wstk (p + 1) rem := by cases rem <;> rfl
      rw [hs, h1, Option.getD_some, ite_eq_right h2] at hnil; exact hnil
    exact .bin h1 h2 h3 h4 h5 (ih hnil')
  | @large p rem w0 cref h1 _ h3 _ _ _ _ =>
    exact absurd hnil (by simp [arenaWatchLargePairs, h1, Option.getD_some, h3])

private theorem binOnlyWatchSliceOk_at {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit p rem q : Nat}
    (hbin : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) (hpq : p ≤ q) (hqr : q < p + rem) :
    ∃ w0, wstk[q]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) := by
  induction hbin with
  | empty => exact False.elim (Nat.not_lt.mpr hpq hqr)
  | @bin p rem w0 h1 h2 h3 h4 h5 _ ih =>
    by_cases hqp : q = p
    · subst hqp; exact ⟨w0, h1, h2, h3, h4, h5⟩
    · exact ih (Nat.lt_of_le_of_ne hpq (Ne.symm hqp)) (Nat.add_right_comm p rem 1 ▸ hqr)

private theorem binOnlyWatchSliceOk_relocate {F_cur : List (List Nat)} {cv : Nat}
    {wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hsame : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    BinOnlyWatchSliceOk F_cur cv wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 h1 h2 h3 h4 h5 _ ih =>
    have h0 := (hsame 0 (Nat.zero_lt_succ rem)).trans h1; simp only [Nat.add_zero] at h0
    refine .bin h0 h2 h3 h4 h5 (ih (p' := p' + 1) fun k hk => ?_)
    have hs := hsame (k + 1) (Nat.succ_lt_succ hk)
    simpa only [Nat.add_assoc, Nat.add_comm k 1] using hs

private theorem binOnlyWatchSliceOk_append {F_cur : List (List Nat)} {cv : Nat}
    {wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hsame : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hhi : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BinOnlyWatchSliceOk F_cur cv wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => simp only [Nat.add_zero] at hw0; exact .bin hw0 hhi hne hlt hent .empty
  | @bin p rem w h1 h2 h3 h4 h5 _ ih =>
    have h0 := (hsame 0 (Nat.zero_lt_succ rem)).trans h1; simp only [Nat.add_zero] at h0
    refine .bin h0 h2 h3 h4 h5 (ih (p' := p' + 1)
      (fun k hk => by
        have hs := hsame (k + 1) (Nat.succ_lt_succ hk)
        simpa only [Nat.add_assoc, Nat.add_comm k 1] using hs)
      (by rwa [Nat.add_assoc, Nat.add_comm 1 rem]))

private theorem binOnlyWatchesInv_of_push {F_cur : List (List Nat)} {cv wl wl' : Nat}
    {wvec wstk wvec' wstk' : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hlay : WatchStackLayout cv wl' wvec' wstk') (hbin : BinOnlyWatchesInv F_cur cv wl wvec wstk)
    (hother : ∀ l < 2 * cv, l ≠ lit → watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz : watchSize wvec' lit = watchSize wvec lit + 1)
    (hsame : ∀ k < watchSize wvec lit,
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    (hw0 : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some w0)
    (hhi : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BinOnlyWatchesInv F_cur cv wl' wvec' wstk' := by
  refine ⟨hlay, fun l hl => ?_⟩
  by_cases hll : l = lit
  · subst hll; rw [hsz]
    exact binOnlyWatchSliceOk_append hsame (hbin.slices l hl) hw0 hhi hne hlt hent
  · obtain ⟨hszl, hpl⟩ := hother l hl hll
    rw [hszl]; exact binOnlyWatchSliceOk_relocate hpl (hbin.slices l hl)

private theorem binOnlyWatchesInv_of_push_fail {F_cur : List (List Nat)} {cv wl wl' : Nat}
    {wvec wstk wvec' wstk' : List (BitVec 32)} {lit : Nat}
    (hlay : WatchStackLayout cv wl' wvec' wstk') (hbin : BinOnlyWatchesInv F_cur cv wl wvec wstk)
    (hother : ∀ l < 2 * cv, l ≠ lit → watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsame_lit : lit < 2 * cv → watchSize wvec' lit = watchSize wvec lit ∧
      ∀ k < watchSize wvec lit, wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?) :
    BinOnlyWatchesInv F_cur cv wl' wvec' wstk' := by
  refine ⟨hlay, fun l hl => ?_⟩
  by_cases hll : l = lit
  · subst hll; obtain ⟨hszl, hpl⟩ := hsame_lit hl
    rw [hszl]; exact binOnlyWatchSliceOk_relocate hpl (hbin.slices l hl)
  · obtain ⟨hszl, hpl⟩ := hother l hl hll
    rw [hszl]; exact binOnlyWatchSliceOk_relocate hpl (hbin.slices l hl)

public theorem binOnlyWatchesInv_of_zero {F_cur : List (List Nat)} {cv wl : Nat}
    {wvec wstk : List (BitVec 32)} (hwl : 1 ≤ wl)
    (hzero : ∀ j < 4 * cv, wvec[j]?.getD 0#32 = 0#32) :
    BinOnlyWatchesInv F_cur cv wl wvec wstk := by
  have hz : ∀ l < 2 * cv, watchOff wvec l = 0 ∧ watchSize wvec l = 0 := fun l hl => by
    have h2 : 2 * (l + 1) ≤ 4 * cv := by
      rw [show 4 * cv = 2 * (2 * cv) by rw [← Nat.mul_assoc]]
      exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hl)
    have h1 : 2 * l + 1 < 4 * cv :=
      Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; exact Nat.lt_succ_self _) h2
    have h0 : 2 * l < 4 * cv := Nat.lt_of_succ_lt h1
    simp only [watchOff, watchSize]; rw [hzero _ h0, hzero _ h1]; exact ⟨rfl, rfl⟩
  refine ⟨⟨fun l hl => ?_, fun l hl hpos => ?_, fun l1 _ hl1 _ _ hpos1 _ => ?_,
    fun l hl _ hidx => ?_⟩, fun l hl => ?_⟩
  · obtain ⟨ho, hs⟩ := hz l hl; rw [ho, hs]; exact Nat.le_trans (Nat.zero_le 1) hwl
  · obtain ⟨_, hs⟩ := hz l hl; exact False.elim (Nat.not_lt_zero _ (hs ▸ hpos))
  · obtain ⟨_, hs⟩ := hz l1 hl1; exact False.elim (Nat.not_lt_zero _ (hs ▸ hpos1))
  · obtain ⟨_, hs⟩ := hz l hl; exact False.elim (Nat.not_lt_zero _ (hs ▸ hidx))
  · obtain ⟨_, hs⟩ := hz l hl; rw [hs]; exact .empty

private theorem bv32_bin_watch_word (x : BitVec 32) (hx : x.toNat + 1 < 2 ^ 31) :
    let w0 := (x &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32) = x := by
  have hband : x &&& 0x7FFFFFFF#32 = x := BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hx)]
  have hlo : (((x &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32) = x := by
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (0x7FFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0x7FFFFFFF#32 from rfl,
      show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero, hband]
  have hhi : (((x &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32) = 0x80000000#32 := by
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl,
      show (0x80000000#32 &&& 0x80000000#32 : BitVec 32) = 0x80000000#32 from rfl,
      BitVec.and_zero, BitVec.zero_or]
  refine ⟨by rw [hhi]; decide, fun heq => ?_, hlo⟩
  have h1 : x = 0x7FFFFFFF#32 := hlo.symm.trans (by rw [heq]; rfl)
  exact Nat.lt_irrefl (2 ^ 31) (by rw [h1] at hx; exact hx)

private theorem enterDense_oom_state {h : FullHdr} {F_cur : List (List Nat)}
    {hp wlenK wuK wlenP wuP nbP : BitVec 64} {vs vsP : ArrVals} {R : Mem 64 → Prop} {mP : Mem 64}
    {lmE : List (BitVec 8)}
    (hbdP : WalkHdrBounds (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP))
    (hlenP : ArrLensOk (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP)
      walkEnterDenseArrs vsP)
    (hunP : ∀ a, a ∉ walkEnterDenseArrs → vsP a = vs a)
    (hvaP : vsP.values = vs.values) (hlvP : vsP.level = vs.level)
    (hlmP_eq : vsP.lit_mark = lmE) (hlm_E : LitMarksClear h.max_vars.toNat lmE)
    (hbinP : BinOnlyWatchesInv F_cur
      (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP).cur_vars.toNat
      (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP).wlen.toNat
      vsP.watch_vec vsP.watch_stk)
    (hmP : EnterDenseMem
      ((pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP).set_oom 1#64)
      hp vsP R mP) :
    let hO := walkEnterDenseHdr h wlenP wuP nbP 1#64
    WalkHdrBounds hO ∧ ArrLensOk hO walkEnterDenseArrs vsP ∧
    (∀ a, a ∉ walkEnterDenseArrs → vsP a = vs a) ∧
    vsP.values = vs.values ∧ vsP.level = vs.level ∧
    LitMarksClear hO.max_vars.toNat vsP.lit_mark ∧
    BinOnlyWatchesInv F_cur hO.cur_vars.toNat hO.wlen.toNat vsP.watch_vec vsP.watch_stk ∧
    EnterDenseMem hO hp vsP R mP := by
  let hP := pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP
  have hO_eq : hP.set_oom 1#64 = walkEnterDenseHdr h wlenP wuP nbP 1#64 := by cases h; rfl
  have hcfgO : hP.CfgEq (hP.set_oom 1#64) := by cases hP; rfl
  refine ⟨?_, ?_, hunP, hvaP, hlvP, ?_, ?_, ?_⟩
  · rw [← hO_eq]
    exact walkHdrBounds_of_cfgEq hcfgO hbdP (by cases hP; rfl) (by cases hP; rfl)
      (by cases hP; rfl) (by cases hP; rfl) (by cases hP; rfl)
  · rw [← hO_eq]; exact arrLensOk_congr_hdr hcfgO hlenP
  · rw [show (walkEnterDenseHdr h wlenP wuP nbP 1#64).max_vars = h.max_vars from by cases h; rfl,
      hlmP_eq]; exact hlm_E
  · rw [← hO_eq, show (hP.set_oom 1#64).cur_vars = hP.cur_vars from by cases hP; rfl,
      show (hP.set_oom 1#64).wlen = hP.wlen from by cases hP; rfl]; exact hbinP
  · rwa [← hO_eq]

/-! ## 2. Push Binary Watches Loop (`enterDensePushExpr`) -/

public noncomputable abbrev enterDensePushExpr (hp scr_p nb : BitVec 64) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun (_ : Tup Val [i64]) => .ret ()) .nil) fun Js =>
  Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun (p : Tup Val [i64]) =>
    .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p.fst, .var nb, ())⟩ fun p_1 =>
    .jnz (.var p_1.fst)
      (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_2 =>
      .let_ ⟨.shl i64, (.var p.fst, .var p_2.fst, ())⟩ fun p_3 =>
      .let_ ⟨.mul i64, (.var p_3.fst, .imm 4, ())⟩ fun p_4 =>
      .let_ ⟨.add i64, (.var scr_p, .var p_4.fst, ())⟩ fun p_5 =>
      .load i32 (.var p_5.fst) fun ld_1 =>
      .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_6 =>
      .let_ ⟨.shl i64, (.var p.fst, .var p_6.fst, ())⟩ fun p_7 =>
      .let_ ⟨.add i64, (.var p_7.fst, .imm 1, ())⟩ fun p_8 =>
      .let_ ⟨.mul i64, (.var p_8.fst, .imm 4, ())⟩ fun p_9 =>
      .let_ ⟨.add i64, (.var scr_p, .var p_9.fst, ())⟩ fun p_10 =>
      .load i32 (.var p_10.fst) fun ld =>
      .let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p_11 =>
      .let_ ⟨.or i32, (.var p_11.fst, .imm 2147483648, ())⟩ fun p_12 =>
      .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (.var hp, .var ld_1, .var p_12.fst, .imm 0, .imm 1, ()) fun p_13 =>
      .jnz (.var p_13.fst)
        (.let_ ⟨.and i32, (.var ld_1, .imm 2147483647, ())⟩ fun p_14 =>
        .let_ ⟨.or i32, (.var p_14.fst, .imm 2147483648, ())⟩ fun p_15 =>
        .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
          (.var hp, .var ld, .var p_15.fst, .imm 0, .imm 1, ()) fun p_16 =>
        .jnz (.var p_16.fst)
          (.let_ ⟨.add i64, (.var p.fst, .imm 1, ())⟩ fun p =>
            .jump Js_1.fst (.var p.fst, ()))
          (.let_ ⟨.add i64, (.var hp, .imm 760, ())⟩ fun p_17 =>
            .store (.imm (t := i64) 1) (.var p_17.fst) (.jump Js.fst (.var p.fst, ()))))
        (.let_ ⟨.add i64, (.var hp, .imm 760, ())⟩ fun p_14 =>
          .store (.imm (t := i64) 1) (.var p_14.fst) (.jump Js.fst (.var p.fst, ()))))
      (.jump Js.fst (.var p.fst, ()))) .nil)
  fun Js => .jump Js.fst (.imm 0, ())

private theorem ed_push_one_wp {Γ : Env} {X : XPost} {Q : Post []}
    {h : FullHdr} {F_cur : List (List Nat)} {hp nb wlenK wuK k : BitVec 64}
    {lit other : BitVec 32} {vs vsK : ArrVals} {lmE : List (BitVec 8)} {scrE : List (BitVec 32)}
    {R : Mem 64 → Prop} {mK : Mem 64} {Js : Cont [i64]} {eOk : Expr Val Cont []}
    (hPush' : Γ.Has "kissat_push_watch" pushWatchEnterDenseSpec)
    (hJpush : ∀ (wlenP wuP oomP : BitVec 64) (vsP : ArrVals) (mP : Mem 64),
      let hP := walkEnterDenseHdr h wlenP wuP nb oomP
      WalkHdrBounds hP → ArrLensOk hP walkEnterDenseArrs vsP →
      (∀ a, a ∉ walkEnterDenseArrs → vsP a = vs a) → vsP.values = vs.values →
      vsP.level = vs.level → LitMarksClear hP.max_vars.toNat vsP.lit_mark →
      BinOnlyWatchesInv F_cur hP.cur_vars.toNat hP.wlen.toNat vsP.watch_vec vsP.watch_stk →
      EnterDenseMem hP hp vsP R mP → Js (k, ()) mP)
    (hbdK : WalkHdrBounds (walkEnterDenseHdr h wlenK wuK nb h.oom))
    (hlenK : ArrLensOk (walkEnterDenseHdr h wlenK wuK nb h.oom) walkEnterDenseArrs vsK)
    (hunK : ∀ a, a ∉ walkEnterDenseArrs → vsK a = vs a)
    (hvaK : vsK.values = vs.values) (hlvK : vsK.level = vs.level)
    (hlmK_eq : vsK.lit_mark = lmE) (hscrK_eq : vsK.scratch_buf = scrE)
    (hlm_E : LitMarksClear h.max_vars.toNat lmE)
    (hbinK : BinOnlyWatchesInv F_cur (walkEnterDenseHdr h wlenK wuK nb h.oom).cur_vars.toNat
      (walkEnterDenseHdr h wlenK wuK nb h.oom).wlen.toNat vsK.watch_vec vsK.watch_stk)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat) (hoth31 : other.toNat + 1 < 2 ^ 31)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, other.toNat]))
    (hmK : EnterDenseMem (walkEnterDenseHdr h wlenK wuK nb h.oom) hp vsK R mK)
    (hkOk : ∀ wlenP wuP vsP mP,
      let hP := walkEnterDenseHdr h wlenP wuP nb h.oom
      WalkHdrBounds hP → ArrLensOk hP walkEnterDenseArrs vsP →
      (∀ a, a ∉ walkEnterDenseArrs → vsP a = vs a) → vsP.values = vs.values →
      vsP.level = vs.level → vsP.lit_mark = lmE → vsP.scratch_buf = scrE →
      BinOnlyWatchesInv F_cur hP.cur_vars.toNat hP.wlen.toNat vsP.watch_vec vsP.watch_stk →
      EnterDenseMem hP hp vsP R mP → wp Γ Q X eOk mP) :
    wp Γ Q X (.let_ ⟨.and i32, (.var other, .imm 2147483647, ())⟩ fun p1 =>
      .let_ ⟨.or i32, (.var p1.fst, .imm 2147483648, ())⟩ fun p2 =>
      .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (.var hp, .var lit, .var p2.fst, .imm 0, .imm 1, ()) fun p3 =>
      .jnz (.var p3.fst) eOk
        (.let_ ⟨.add i64, (.var hp, .imm 760, ())⟩ fun p4 =>
          .store (.imm (t := i64) 1) (.var p4.fst) (.jump Js (.var k, ())))) mK := by
  have ⟨hhi, hne, hmask⟩ := bv32_bin_watch_word other hoth31
  let w0 := (other &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  refine head_wp_and rfl rfl <| head_wp_or rfl rfl <|
    head_wp_call (vs := (hp, lit, w0, 0#32, 1#32, ())) rfl <|
    hPush' _ _ _ _ ⟨walkEnterDenseHdr h wlenK wuK nb h.oom, vsK, R, hbdK, hlenK, hbinK.layout,
      fun _ => hne, fun h2 => absurd (by exact h2 : (1#32).toNat = 2) (by decide), hmK, ?_⟩
  intro ok wlenP wuP vsP mP
  dsimp only
  intro hbdP hlenP hunP hlayP hothP htrP hflP hmP
  let hP := pushWatchHdr (walkEnterDenseHdr h wlenK wuK nb h.oom) wlenP wuP
  have hP_eq : hP = walkEnterDenseHdr h wlenP wuP nb h.oom := by cases h; rfl
  have hP_cv : hP.cur_vars = (walkEnterDenseHdr h wlenK wuK nb h.oom).cur_vars := by cases h; rfl
  have hunP' : ∀ a, a ∉ walkEnterDenseArrs → vsP a = vs a := fun a ha =>
    (hunP a fun hp' => ha (watchPushArrs_sub_enterDense hp')).trans (hunK a ha)
  have hvaP : vsP.values = vs.values := (hunP .values (by decide)).trans hvaK
  have hlvP : vsP.level = vs.level := (hunP .level (by decide)).trans hlvK
  have hlmP : vsP.lit_mark = lmE := (hunP .lit_mark (by decide)).trans hlmK_eq
  have hscrP : vsP.scratch_buf = scrE := (hunP .scratch_buf (by decide)).trans hscrK_eq
  refine head_wp_jnz rfl (fun hok => ?_) fun hok => ?_
  · obtain ⟨_, _, hszP, hsameP, hw0P, _⟩ := htrP hok
    have hbinP : BinOnlyWatchesInv F_cur hP.cur_vars.toNat hP.wlen.toNat
        vsP.watch_vec vsP.watch_stk := by
      rw [hP_cv]
      exact binOnlyWatchesInv_of_push hlayP hbinK hothP hszP hsameP hw0P hhi hne
        (by rw [hmask, show (walkEnterDenseHdr h wlenK wuK nb h.oom).cur_vars = h.cur_vars from
          by cases h; rfl]; exact hoth_lt) (by rw [hmask]; exact hent)
    exact hkOk wlenP wuP vsP mP (hP_eq ▸ hbdP) (hP_eq ▸ hlenP) hunP' hvaP hlvP hlmP hscrP
      (hP_eq ▸ hbinP) (hP_eq ▸ hmP)
  · obtain ⟨hsame_lit, -⟩ := hflP hok
    have hbinP : BinOnlyWatchesInv F_cur hP.cur_vars.toNat hP.wlen.toNat
        vsP.watch_vec vsP.watch_stk :=
      hP_cv.symm ▸ binOnlyWatchesInv_of_push_fail hlayP hbinK hothP hsame_lit
    refine head_wp_add rfl rfl ?_
    have hs := ed_st_l hmP fun a => ed_st_l a
      (ed_hdr_st_base (h0 := hP) (h1 := hP.set_oom 1#64) (by decide) hP.slice_oom
        (hP.set_oom_toBytes 1#64))
    refine ⟨hs.1, head_wp_jump rfl rfl ?_⟩
    have hmO : EnterDenseMem (hP.set_oom 1#64) hp vsP R (storeMem mP i64 (hp + 760#64) 1#64) := by
      unfold EnterDenseMem; rw [← ArrSet.congr_hdr (rfl : hP.CfgEq (hP.set_oom 1#64))]; exact hs.2
    obtain ⟨hbO, hlO, huO, hvO, hlvO, hlmO, hbiO, hmO'⟩ :=
      enterDense_oom_state hbdP hlenP hunP' hvaP hlvP hlmP hlm_E hbinP hmO
    exact hJpush wlenP wuP 1#64 vsP _ hbO hlO huO hvO hlvO hlmO hbiO hmO'

public theorem walk_enter_dense_push_wp {Γ : Env} {X : XPost} {Q : Post []}
    {h : FullHdr} {F_cur : List (List Nat)} {hp nb : BitVec 64}
    {vs vs2 : ArrVals} {lmE : List (BitVec 8)} {scrE : List (BitVec 32)}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hPush' : Γ.Has "kissat_push_watch" pushWatchEnterDenseSpec)
    (hbd2 : WalkHdrBounds (walkEnterDenseHdr h 1#64 0#64 nb h.oom))
    (hlen2 : ArrLensOk (walkEnterDenseHdr h 1#64 0#64 nb h.oom) walkEnterDenseArrs vs2)
    (hun2 : ∀ a, a ∉ walkEnterDenseArrs → vs2 a = vs a)
    (hva2 : vs2.values = vs.values) (hlv2 : vs2.level = vs.level)
    (hlm2 : vs2.lit_mark = lmE) (hscr2 : vs2.scratch_buf = scrE)
    (hlm_E : LitMarksClear h.max_vars.toNat lmE)
    (hbin2 : BinOnlyWatchesInv F_cur h.cur_vars.toNat 1 vs2.watch_vec vs2.watch_stk)
    (hscrE : scrE.length = h.scratch_cap.toNat)
    (hnb_le : nb.toNat ≤ h.scratch_cap.toNat / 2)
    (hpairsE : PairsOk F_cur h.cur_vars.toNat scrE nb.toNat)
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hm2 : EnterDenseMem (walkEnterDenseHdr h 1#64 0#64 nb h.oom) hp vs2 R m2)
    (hQ : ∀ (wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := walkEnterDenseHdr h wlen' wu' nb' oom'
      WalkHdrBounds h' → ArrLensOk h' walkEnterDenseArrs vs' →
      (∀ a, a ∉ walkEnterDenseArrs → vs' a = vs a) →
      vs'.values = vs.values → vs'.level = vs.level →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk →
      EnterDenseMem h' hp vs' R m' → Q () m') :
    wp Γ Q X (enterDensePushExpr hp h.scratch_buf nb) m2 := by
  have hsc : h.scratch_cap.toNat < 2 * 2 ^ 28 := by
    have h1 := hbd2.scratch_cap_lt; unfold dimacsBound at h1
    rw [show (walkEnterDenseHdr h 1#64 0#64 nb h.oom).scratch_cap = h.scratch_cap from
      by cases h; rfl] at h1
    exact Nat.lt_trans h1 (by decide)
  refine wp_join_state1 (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × ArrVals)
    (fun s => s.1)
    (fun s mP => let hP := walkEnterDenseHdr h s.2.1 s.2.2.1 nb s.2.2.2.1
      WalkHdrBounds hP ∧ ArrLensOk hP walkEnterDenseArrs s.2.2.2.2 ∧
      (∀ a, a ∉ walkEnterDenseArrs → s.2.2.2.2 a = vs a) ∧
      s.2.2.2.2.values = vs.values ∧ s.2.2.2.2.level = vs.level ∧
      LitMarksClear hP.max_vars.toNat s.2.2.2.2.lit_mark ∧
      BinOnlyWatchesInv F_cur hP.cur_vars.toNat hP.wlen.toNat
        s.2.2.2.2.watch_vec s.2.2.2.2.watch_stk ∧ EnterDenseMem hP hp s.2.2.2.2 R mP)
    (fun _ s mP ⟨hbdP, hlenP, hunP, hvaP, hlvP, hlmP, hbinP, hmP⟩ =>
      head_wp_ret rfl <| hQ s.2.1 s.2.2.1 nb s.2.2.2.1 s.2.2.2.2 mP
        hbdP hlenP hunP hvaP hlvP hlmP hbinP hmP)
    fun Jex hJex => ?_
  refine wp_while_state (α := BitVec 64 × BitVec 64 × BitVec 64 × ArrVals) (fun s => (s.1, ()))
    (fun s => nb.toNat - s.1.toNat)
    (fun s mK => let hK := walkEnterDenseHdr h s.2.1 s.2.2.1 nb h.oom
      s.1.toNat ≤ nb.toNat ∧ WalkHdrBounds hK ∧ ArrLensOk hK walkEnterDenseArrs s.2.2.2 ∧
      (∀ a, a ∉ walkEnterDenseArrs → s.2.2.2 a = vs a) ∧
      s.2.2.2.values = vs.values ∧ s.2.2.2.level = vs.level ∧
      s.2.2.2.lit_mark = lmE ∧ s.2.2.2.scratch_buf = scrE ∧
      BinOnlyWatchesInv F_cur hK.cur_vars.toNat hK.wlen.toNat s.2.2.2.watch_vec s.2.2.2.watch_stk ∧
      EnterDenseMem hK hp s.2.2.2 R mK)
    (fun Jk hJk => head_wp_jump rfl rfl <| hJk (0#64, 1#64, 0#64, vs2) m2
      ⟨Nat.zero_le _, hbd2, hlen2, hun2, hva2, hlv2, hlm2, hscr2, by
        rw [show (walkEnterDenseHdr h 1#64 0#64 nb h.oom).cur_vars = h.cur_vars from
            by cases h; rfl,
          show (walkEnterDenseHdr h 1#64 0#64 nb h.oom).wlen = 1#64 from by cases h; rfl]
        exact hbin2, hm2⟩)
    (fun Jk s mK ⟨_, hbdK, hlenK, hunK, hvaK, hlvK, hlmK_eq, hscrK_eq, hbinK, hmK⟩ ihK => ?_)
  let (k, wlenK, wuK, vsK) := s
  refine ed_jnz_ult ?_ fun _ => head_wp_jump rfl rfl <| hJex (k, wlenK, wuK, h.oom, vsK) mK
    ⟨hbdK, hlenK, hunK, hvaK, hlvK, by
      rw [show (walkEnterDenseHdr h wlenK wuK nb h.oom).max_vars = h.max_vars from by cases h; rfl,
        hlmK_eq]; exact hlm_E, hbinK, hmK⟩
  intro hk_lt
  have hk_cap : k.toNat < h.scratch_cap.toNat / 2 := Nat.lt_of_lt_of_le hk_lt hnb_le
  have hk2_0 : 2 * k.toNat < scrE.length := hscrE.symm ▸ ed_2mul_lt hk_cap
  have hk2_1 : 2 * k.toNat + 1 < scrE.length := hscrE.symm ▸ ed_2mul_add1_lt hk_cap
  have hmKu : EnterDenseUnfMem (walkEnterDenseHdr h wlenK wuK nb h.oom) h hp vsK
      vsK.lit_mark vsK.watch_vec vsK.watch_stk scrE R mK :=
    hscrK_eq ▸ enterDenseMem_unfold (by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hmK
  have ⟨hpa_lt, hpb_lt, hent_ab⟩ := hpairsE k.toNat hk_lt
  rw [List.getElem?_eq_getElem hk2_0, Option.getD_some] at hpa_lt hent_ab
  rw [List.getElem?_eq_getElem hk2_1, Option.getD_some] at hpb_lt hent_ab
  have hJ := fun wlenP wuP oomP vsP mP hb hl hu hv hlv hlm hbi hm =>
    hJex (k, wlenP, wuP, oomP, vsP) mP ⟨hb, hl, hu, hv, hlv, hlm, hbi, hm⟩
  refine head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    ed_wp_ld32_64 (ed_shl1_toNat hk_cap hsc) (unf_ld_scr hk2_0 hmKu) <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    head_wp_add rfl rfl <| ed_wp_ld32_64 (ed_shl1_add1_toNat hk_cap hsc) (unf_ld_scr hk2_1 hmKu) <|
    ed_push_one_wp hPush' hJ hbdK hlenK hunK hvaK hlvK hlmK_eq hscrK_eq hlm_E hbinK
      hpb_lt (ed_lit_lt31 hpb_lt hcv hmx) hent_ab hmK
      fun wlenP1 wuP1 vsP1 mP1 hbdP1 hlenP1 hunP1 hvaP1 hlvP1 hlmP1 hscrP1 hbinP1 hmP1 =>
    ed_push_one_wp hPush' hJ hbdP1 hlenP1 hunP1 hvaP1 hlvP1 hlmP1 hscrP1 hlm_E hbinP1
      hpa_lt (ed_lit_lt31 hpa_lt hcv hmx) (Clause.entails_swap2 hent_ab) hmP1
      fun wlenP2 wuP2 vsP2 mP2 hbdP2 hlenP2 hunP2 hvaP2 hlvP2 hlmP2 hscrP2 hbinP2 hmP2 =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihK (k + 1#64, wlenP2, wuP2, vsP2) mP2 (bv64_add1_toNat_lt hk_lt ▸ ed_sub_step hk_lt)
        ⟨bv64_add1_toNat_lt hk_lt ▸ hk_lt, hbdP2, hlenP2, hunP2, hvaP2, hlvP2, hlmP2, hscrP2,
          hbinP2, hmP2⟩

/-! ## 3. Clear & Scan Slice Loops (`enterDenseClearSliceExpr`, `enterDenseScanSliceExpr`) -/

public noncomputable abbrev enterDenseClearSliceExpr (two_cv wstk_p lm_p end_p off64 nbA
    : BitVec 64)
    (ovfA : Bool) (Js : Tup Cont [[i64, Ty.bool]]) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun (p_2 : Tup Val [i64]) =>
    .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_2.fst, .var end_p, ())⟩ fun p_3 =>
    .jnz (.var p_3.fst)
      (.let_ ⟨.mul i64, (.var p_2.fst, .imm 4, ())⟩ fun p_4 =>
      .let_ ⟨.add i64, (.var wstk_p, .var p_4.fst, ())⟩ fun p_5 =>
      .load i32 (.var p_5.fst) fun ld =>
      .let_ ⟨.add i64, (.var p_2.fst, .imm 1, ())⟩ fun p_6 =>
      Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .jump Js_2.fst (.var p.fst, ())) .nil)
      fun Js_next =>
      .let_ ⟨.and i32, (.var ld, .imm 2147483648, ())⟩ fun p_7 =>
      .let_ ⟨.cmp .ne i32 Ty.bool rfl, (.var p_7.fst, .imm 0, ())⟩ fun p_8 =>
      .jnz (.var p_8.fst)
        (.let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun (_ : Tup Val []) => .jump Js_next.fst (.var p_6.fst, ())) .nil)
        fun Js_clear =>
        .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_9 =>
        .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_9.fst, .var two_cv, ())⟩ fun p_10 =>
        .jnz (.var p_10.fst)
          (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var lm_p, .var p.fst, ())⟩ fun p =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p_11 =>
          .store (.var p_11.fst) (.var p.fst) (.jump Js_clear.fst ()))
          (.jump Js_clear.fst ()))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons
            (fun (p : Tup Val [i64]) => .jump Js_next.fst (.var p.fst, ())) .nil)
        fun Js_skip =>
        .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_6.fst, .var end_p, ())⟩ fun p =>
        .jnz (.var p.fst)
          (.let_ ⟨.add i64, (.var p_6.fst, .imm 1, ())⟩ fun p =>
            .jump Js_skip.fst (.var p.fst, ()))
          (.jump Js_skip.fst (.var p_6.fst, ()))))
      (.jump Js.fst (.var nbA, .var ovfA, ()))) .nil)
  fun Js_2 => .jump Js_2.fst (.var off64, ())

private def EdMarksRange (mv lo hi : Nat) (wstk : List (BitVec 32)) (lm : List (BitVec 8)) : Prop :=
  ∀ j < 2 * mv,
    (∃ q, lo ≤ q ∧ q < hi ∧ (wstk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = j) ∨
      lm[j]?.getD 0#8 = 0#8

private theorem walk_enter_dense_clear_slice_wp {Γ : Env} {X : XPost} {Q : Post []}
    {Js : Tup Cont [[i64, Ty.bool]]}
    {h1 h : FullHdr} {F_cur : List (List Nat)}
    {hp two_cv end_p off64 sz64 nbA : BitVec 64} {ovfA : Bool}
    {l : Nat} {vs1 : ArrVals} {lmA : List (BitVec 8)} {scrA : List (BitVec 32)}
    {R : Mem 64 → Prop} {mA : Mem 64}
    (hJif : ∀ mB : Mem 64,
      (∃ lmB, lmB.length = 2 * h1.max_vars.toNat ∧ LitMarksClear h1.max_vars.toNat lmB ∧
        EnterDenseUnfMem h1 h hp vs1 lmB vs1.watch_vec vs1.watch_stk scrA R mB) →
      Js.fst (nbA, ovfA, ()) mB)
    (htwo_cv : two_cv.toNat = 2 * h1.cur_vars.toNat)
    (hcv : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hwc : h1.wcap.toNat < 2 * 2 ^ 28)
    (hoff64 : off64.toNat + sz64.toNat ≤ vs1.watch_stk.length)
    (hend_le : off64.toNat + sz64.toNat ≤ h1.wcap.toNat)
    (hend_eq : end_p = off64 + sz64)
    (hlmA : lmA.length = 2 * h1.max_vars.toNat)
    (hslice : BinOnlyWatchSliceOk F_cur h1.cur_vars.toNat vs1.watch_stk l off64.toNat sz64.toNat)
    (hlmA_inv : EdMarksRange h1.max_vars.toNat off64.toNat (off64.toNat + sz64.toNat)
      vs1.watch_stk lmA)
    (hmA : EnterDenseUnfMem h1 h hp vs1 lmA vs1.watch_vec vs1.watch_stk scrA R mA) :
    wp Γ Q X
      (enterDenseClearSliceExpr two_cv h.watch_stk h.lit_mark end_p off64 nbA ovfA Js) mA := by
  have hend_nat : end_p.toNat = off64.toNat + sz64.toNat :=
    hend_eq ▸ bv64_add_toNat (Nat.lt_of_le_of_lt hend_le (Nat.lt_trans hwc (by decide)))
  refine wp_while_state (α := BitVec 64 × List (BitVec 8)) (fun s => (s.1, ()))
    (fun s => off64.toNat + sz64.toNat - s.1.toNat)
    (fun s mB => s.2.length = 2 * h1.max_vars.toNat ∧ off64.toNat ≤ s.1.toNat ∧
      s.1.toNat ≤ off64.toNat + sz64.toNat ∧
      EdMarksRange h1.max_vars.toNat s.1.toNat (off64.toNat + sz64.toNat) vs1.watch_stk s.2 ∧
      EnterDenseUnfMem h1 h hp vs1 s.2 vs1.watch_vec vs1.watch_stk scrA R mB)
    (fun Jc hJc => head_wp_jump rfl rfl <| hJc (off64, lmA) mA
      ⟨hlmA, Nat.le_refl _, Nat.le_add_right _ _, hlmA_inv, hmA⟩)
    (fun Jc s mB ⟨hlmB, hpB_ge, hpB_le, hlmB_inv, hmB⟩ ihB => ?_)
  let (pB, lmB) := s
  refine ed_jnz_ult ?_ fun hge => head_wp_jump rfl rfl <| hJif mB ⟨lmB, hlmB, fun j hj =>
    (hlmB_inv j hj).elim (fun ⟨q, hq1, hq2, _⟩ =>
      False.elim (Nat.not_lt.mpr (Nat.le_trans (hend_nat ▸ hge) hq1) hq2)) id, hmB⟩
  intro hpB_lt_e
  have hpB_lt : pB.toNat < off64.toNat + sz64.toNat := hend_nat ▸ hpB_lt_e
  have hpB_ws : pB.toNat < vs1.watch_stk.length := Nat.lt_of_lt_of_le hpB_lt hoff64
  have ⟨w0, hw0_eq, hw0_hi, _, hw0_lt, _⟩ := binOnlyWatchSliceOk_at hslice hpB_ge hpB_lt
  have hw0_at : vs1.watch_stk[pB.toNat]'hpB_ws = w0 :=
    Option.some.inj ((List.getElem?_eq_getElem hpB_ws).symm.trans hw0_eq)
  have hpB1 : (pB + 1#64).toNat = pB.toNat + 1 := bv64_add1_toNat_lt hpB_lt_e
  let ot := vs1.watch_stk[pB.toNat]'hpB_ws &&& 0x7FFFFFFF#32
  have hot_lt : ot.toNat < 2 * h1.cur_vars.toNat := by dsimp only [ot]; rw [hw0_at]; exact hw0_lt
  have hot_lm : ot.toNat < lmB.length :=
    hlmB.symm ▸ Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hcv)
  refine ed_wp_ld32_64 rfl (unf_ld_wstk hpB_ws hmB) <| head_wp_add rfl rfl ?_
  refine wp_join_state1 (α := List (BitVec 8)) (fun _ => pB + 1#64)
    (fun lmN mN => lmN.length = 2 * h1.max_vars.toNat ∧
      EdMarksRange h1.max_vars.toNat (pB.toNat + 1) (off64.toNat + sz64.toNat) vs1.watch_stk lmN ∧
      EnterDenseUnfMem h1 h hp vs1 lmN vs1.watch_vec vs1.watch_stk scrA R mN)
    (fun _ lmN mN ⟨hlN, hiN, hmN⟩ => head_wp_jump rfl rfl <|
      ihB (pB + 1#64, lmN) mN (hpB1 ▸ ed_sub_step hpB_lt)
        ⟨hlN, hpB1 ▸ Nat.le_succ_of_le hpB_ge, hpB1 ▸ hpB_lt, hpB1 ▸ hiN, hmN⟩)
    fun Jn hJn => head_wp_and rfl rfl <| ed_jnz_ne32
      (fun _ => head_wp_and rfl rfl <| wp_join_state0 (α := List (BitVec 8))
        (fun lmN mC => lmN.length = 2 * h1.max_vars.toNat ∧
          EdMarksRange h1.max_vars.toNat (pB.toNat + 1) (off64.toNat + sz64.toNat)
            vs1.watch_stk lmN ∧
          EnterDenseUnfMem h1 h hp vs1 lmN vs1.watch_vec vs1.watch_stk scrA R mC)
        (fun _ lmN mC hC => head_wp_jump rfl rfl (hJn lmN mC hC))
        fun Jcl hJcl => head_wp_zext rfl (by decide) <| ed_jnz_ult
          (fun _ => ed_wp_st8_32 (unf_st_lm 0#8 hot_lm hmB) fun mC hmC =>
            head_wp_jump rfl rfl <| hJcl (lmB.set ot.toNat 0#8) mC
              ⟨by rw [List.length_set]; exact hlmB, fun j hj => by
                by_cases hjot : j = ot.toNat
                · subst hjot; right; rw [List.getElem?_set_self hot_lm]; rfl
                · rw [List.getElem?_set_ne (Ne.symm hjot)]
                  refine (hlmB_inv j hj).elim (fun ⟨q, hq1, hq2, hqj⟩ => Or.inl ⟨q, ?_, hq2, hqj⟩)
                    Or.inr
                  refine Nat.lt_of_le_of_ne hq1 fun hqp => hjot ?_
                  subst hqp; rw [List.getElem?_eq_getElem hpB_ws, Option.getD_some] at hqj
                  exact hqj.symm, hmC⟩)
          fun hge => False.elim <| Nat.not_lt.mpr hge <| by
            dsimp only [Arg.val]; rw [htwo_cv, Common.bv32_setWidth64_toNat]; exact hot_lt)
      fun heq => False.elim (hw0_hi (hw0_at ▸ heq))

public noncomputable abbrev enterDenseScanSliceExpr
    (two_cv wstk_p vals_p lm_p scr_p scap_pairs nb : BitVec 64)
    (ovf : Bool) (l off64 end_p : BitVec 64) (val_l : BitVec 8)
    (Js : Tup Cont [[i64, Ty.bool]]) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, Ty.bool, i64]])
    (fun _ => Blocks.cons (fun (p_1 : Tup Val [i64, Ty.bool, i64]) =>
      enterDenseClearSliceExpr two_cv wstk_p lm_p end_p off64 p_1.fst p_1.snd.fst Js) .nil)
  fun Js =>
  Expr.group (sig := [[i64, i64]]) (fun Js_1 => Blocks.cons (fun (p_1 : Tup Val [i64, i64]) =>
    .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_1.snd.fst, .var end_p, ())⟩ fun p_2 =>
    .jnz (.var p_2.fst)
      (.let_ ⟨.mul i64, (.var p_1.snd.fst, .imm 4, ())⟩ fun p_3 =>
      .let_ ⟨.add i64, (.var wstk_p, .var p_3.fst, ())⟩ fun p_4 =>
      .load i32 (.var p_4.fst) fun ld =>
      .let_ ⟨.add i64, (.var p_1.snd.fst, .imm 1, ())⟩ fun p_5 =>
      Expr.group (sig := [[i64, Ty.bool, i64]])
        (fun _ => Blocks.cons (fun (p : Tup Val [i64, Ty.bool, i64]) =>
          .jump Js_1.fst (.var p.fst, .var p.snd.snd.fst, ())) .nil)
      fun Js_2 =>
      .let_ ⟨.and i32, (.var ld, .imm 2147483648, ())⟩ fun p_6 =>
      .let_ ⟨.cmp .ne i32 Ty.bool rfl, (.var p_6.fst, .imm 0, ())⟩ fun p_7 =>
      .jnz (.var p_7.fst)
        (.let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p =>
        Expr.group (sig := [[i64, Ty.bool]])
          (fun _ => Blocks.cons (fun (p : Tup Val [i64, Ty.bool]) =>
            .jump Js_2.fst (.var p.fst, .var p.snd.fst, .var p_5.fst, ())) .nil)
        fun Js_3 =>
        .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_8 =>
        .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_8.fst, .var two_cv, ())⟩ fun p_9 =>
        .jnz (.var p_9.fst)
          (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_10 =>
          .let_ ⟨.add i64, (.var lm_p, .var p_10.fst, ())⟩ fun p_11 =>
          .load i8 (.var p_11.fst) fun ld =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p_12 =>
          .let_ ⟨.zext 8 32, (.var ld, ())⟩ fun p_13 =>
          .let_ ⟨.zext 8 32, (.var p_12.fst, ())⟩ fun p_14 =>
          .let_ ⟨.cmp .eq i32 Ty.bool rfl, (.var p_13.fst, .var p_14.fst, ())⟩ fun p_15 =>
          .jnz (.var p_15.fst)
            (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_16 =>
            .let_ ⟨.add i64, (.var lm_p, .var p_16.fst, ())⟩ fun p_17 =>
            .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun p_18 =>
            .store (.var p_18.fst) (.var p_17.fst)
              (Expr.group (sig := [[i64, Ty.bool]])
                (fun _ => Blocks.cons (fun (p : Tup Val [i64, Ty.bool]) =>
                  .jump Js_3.fst (.var p.fst, .var p.snd.fst, ())) .nil)
              fun Js_4 =>
              .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p_19 =>
              .let_ ⟨.sext 8 32, (.var val_l, ())⟩ fun p_20 =>
              .let_ ⟨.sext 8 32, (.var p_19.fst, ())⟩ fun p_21 =>
              .let_ ⟨.cmp .eq i32 Ty.bool rfl, (.var p_20.fst, .var p_21.fst, ())⟩ fun p_22 =>
              .jnz (.var p_22.fst)
                (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_23 =>
                .let_ ⟨.add i64, (.var vals_p, .var p_23.fst, ())⟩ fun p_24 =>
                .load i8 (.var p_24.fst) fun ld =>
                .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p_25 =>
                .let_ ⟨.sext 8 32, (.var ld, ())⟩ fun p_26 =>
                .let_ ⟨.sext 8 32, (.var p_25.fst, ())⟩ fun p_27 =>
                .let_ ⟨.cmp .eq i32 Ty.bool rfl, (.var p_26.fst, .var p_27.fst, ())⟩ fun p_28 =>
                .jnz (.var p_28.fst)
                  (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_29 =>
                    .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var l, .var p_29.fst, ())⟩ fun p_30 =>
                    .jnz (.var p_30.fst)
                      (.let_ ⟨.cmp .ult i64 Ty.bool rfl,
                          (.var p_1.fst, .var scap_pairs, ())⟩ fun p_31 =>
                    .jnz (.var p_31.fst)
                      (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_32 =>
                      .let_ ⟨.shl i64, (.var p_1.fst, .var p_32.fst, ())⟩ fun p_33 =>
                      .let_ ⟨.mul i64, (.var p_33.fst, .imm 4, ())⟩ fun p_34 =>
                      .let_ ⟨.add i64, (.var scr_p, .var p_34.fst, ())⟩ fun p_35 =>
                      .let_ ⟨.trunc 64 32, (.var l, ())⟩ fun p_36 =>
                      .store (.var p_36.fst) (.var p_35.fst)
                        (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_37 =>
                        .let_ ⟨.shl i64, (.var p_1.fst, .var p_37.fst, ())⟩ fun p_38 =>
                        .let_ ⟨.add i64, (.var p_38.fst, .imm 1, ())⟩ fun p_39 =>
                        .let_ ⟨.mul i64, (.var p_39.fst, .imm 4, ())⟩ fun p_40 =>
                        .let_ ⟨.add i64, (.var scr_p, .var p_40.fst, ())⟩ fun p_41 =>
                        .store (.var p.fst) (.var p_41.fst)
                          (.let_ ⟨.add i64, (.var p_1.fst, .imm 1, ())⟩ fun p =>
                            .jump Js_4.fst (.var p.fst, .var ovf, ()))))
                      (.jump Js.fst (.var p_1.fst, .imm true, .var p_5.fst, ())))
                    (.jump Js_4.fst (.var p_1.fst, .var ovf, ())))
                  (.jump Js_4.fst (.var p_1.fst, .var ovf, ())))
                (.jump Js_4.fst (.var p_1.fst, .var ovf, ()))))
            (.jump Js_3.fst (.var p_1.fst, .var ovf, ())))
          (.jump Js_3.fst (.var p_1.fst, .var ovf, ())))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
            .jump Js_2.fst (.var p_1.fst, .var ovf, .var p.fst, ())) .nil)
        fun Js =>
        .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_5.fst, .var end_p, ())⟩ fun p =>
        .jnz (.var p.fst)
          (.let_ ⟨.add i64, (.var p_5.fst, .imm 1, ())⟩ fun p =>
            .jump Js.fst (.var p.fst, ()))
          (.jump Js.fst (.var p_5.fst, ()))))
      (.jump Js.fst (.var p_1.fst, .var ovf, .var p_1.snd.fst, ()))) .nil)
  fun Js => .jump Js.fst (.var nb, .var off64, ())

private def EdScanSt (F_cur : List (List Nat)) (h1 h : FullHdr) (hp : BitVec 64)
    (off sz : Nat) (vs1 : ArrVals) (R : Mem 64 → Prop)
    (nbA : BitVec 64) (lmA : List (BitVec 8)) (scrA : List (BitVec 32)) (mA : Mem 64) : Prop :=
  lmA.length = 2 * h1.max_vars.toNat ∧ scrA.length = h1.scratch_cap.toNat ∧
  nbA.toNat ≤ h1.scratch_cap.toNat / 2 ∧ PairsOk F_cur h1.cur_vars.toNat scrA nbA.toNat ∧
  EdMarksRange h1.max_vars.toNat off (off + sz) vs1.watch_stk lmA ∧
  EnterDenseUnfMem h1 h hp vs1 lmA vs1.watch_vec vs1.watch_stk scrA R mA

public theorem walk_enter_dense_scan_slice_wp {Γ : Env} {X : XPost} {Q : Post []}
    {Js : Tup Cont [[i64, Ty.bool]]}
    {h1 h : FullHdr} {F_cur : List (List Nat)}
    {hp two_cv scap_pairs nb l off64 sz64 end_p : BitVec 64} {ovf : Bool} {val_l : BitVec 8}
    {vs1 : ArrVals} {lmL : List (BitVec 8)} {scrL : List (BitVec 32)}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hJif : ∀ (r : Tup Val [i64, Ty.bool]) (mB : Mem 64),
      (∃ lmB scrB, lmB.length = 2 * h1.max_vars.toNat ∧
        scrB.length = h1.scratch_cap.toNat ∧ r.1.toNat ≤ h1.scratch_cap.toNat / 2 ∧
        LitMarksClear h1.max_vars.toNat lmB ∧ PairsOk F_cur h1.cur_vars.toNat scrB r.1.toNat ∧
        EnterDenseUnfMem h1 h hp vs1 lmB vs1.watch_vec vs1.watch_stk scrB R mB) →
      Js.fst r mB)
    (htwo_cv : two_cv.toNat = 2 * h1.cur_vars.toNat)
    (hscap : scap_pairs.toNat = h1.scratch_cap.toNat / 2)
    (hcv : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hmx : h1.max_vars.toNat < 2 * 2 ^ 28)
    (hwc : h1.wcap.toNat < 2 * 2 ^ 28)
    (_hsc : h1.scratch_cap.toNat < 2 * 2 ^ 28)
    (hvals_len : vs1.values.length = 2 * h1.max_vars.toNat)
    (hws_len : vs1.watch_stk.length = h1.wcap.toNat)
    (hoff_le : off64.toNat + sz64.toNat ≤ h1.wcap.toNat)
    (hend_eq : end_p = off64 + sz64)
    (hlmL : lmL.length = 2 * h1.max_vars.toNat)
    (hscrL : scrL.length = h1.scratch_cap.toNat)
    (hl_lt : l.toNat < 2 * h1.cur_vars.toNat)
    (hnb_le : nb.toNat ≤ h1.scratch_cap.toNat / 2)
    (hlm_L : LitMarksClear h1.max_vars.toNat lmL)
    (hpairs : PairsOk F_cur h1.cur_vars.toNat scrL nb.toNat)
    (hslice : BinOnlyWatchSliceOk F_cur h1.cur_vars.toNat vs1.watch_stk l.toNat
      off64.toNat sz64.toNat)
    (hmL : EnterDenseUnfMem h1 h hp vs1 lmL vs1.watch_vec vs1.watch_stk scrL R mL) :
    wp Γ Q X
      (enterDenseScanSliceExpr two_cv h.watch_stk h.values h.lit_mark h.scratch_buf scap_pairs
        nb ovf l off64 end_p val_l Js) mL := by
  have hsc := _hsc
  have hend_nat : end_p.toNat = off64.toNat + sz64.toNat :=
    hend_eq ▸ bv64_add_toNat (Nat.lt_of_le_of_lt hoff_le (Nat.lt_trans hwc (by decide)))
  let St := EdScanSt F_cur h1 h hp off64.toNat sz64.toNat vs1 R
  refine wp_join_state (α := BitVec 64 × Bool × BitVec 64 × List (BitVec 8) × List (BitVec 32))
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s mA => St s.1 s.2.2.2.1 s.2.2.2.2 mA)
    (fun _ s mA ⟨hlmA, hscrA, hnbA, hpairsA, hlmA_inv, hmA⟩ =>
      walk_enter_dense_clear_slice_wp
        (fun mB ⟨lmB, hlmB, hlmB_clr, hmB⟩ =>
          hJif (s.1, s.2.1, ()) mB ⟨lmB, s.2.2.2.2, hlmB, hscrA, hnbA, hlmB_clr, hpairsA, hmB⟩)
        htwo_cv hcv hwc (hws_len.symm ▸ hoff_le) hoff_le hend_eq hlmA hslice hlmA_inv hmA)
    fun Jex hJex => ?_
  refine wp_while_state (α := BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => off64.toNat + sz64.toNat - s.2.1.toNat)
    (fun s mA => off64.toNat ≤ s.2.1.toNat ∧ s.2.1.toNat ≤ off64.toNat + sz64.toNat ∧
      St s.1 s.2.2.1 s.2.2.2 mA)
    (fun Jl hJl => head_wp_jump rfl rfl <| hJl (nb, off64, lmL, scrL) mL
      ⟨Nat.le_refl _, Nat.le_add_right _ _, hlmL, hscrL, hnb_le, hpairs,
        fun j hj => Or.inr (hlm_L j hj), hmL⟩)
    (fun Jl s mA ⟨hpA_ge, hpA_le, hlmA, hscrA, hnbA, hpairsA, hlmA_inv, hmA⟩ ihA => ?_)
  let (nbA, pA, lmA, scrA) := s
  refine ed_jnz_ult ?_ fun _ => head_wp_jump rfl rfl <| hJex (nbA, ovf, pA, lmA, scrA) mA
    ⟨hlmA, hscrA, hnbA, hpairsA, hlmA_inv, hmA⟩
  intro hpA_lt_e
  have hpA_lt : pA.toNat < off64.toNat + sz64.toNat := hend_nat ▸ hpA_lt_e
  have hpA_ws : pA.toNat < vs1.watch_stk.length := hws_len.symm ▸ Nat.lt_of_lt_of_le hpA_lt hoff_le
  have ⟨w0, hw0_eq, hw0_hi, _, hw0_lt, hw0_ent⟩ := binOnlyWatchSliceOk_at hslice hpA_ge hpA_lt
  have hw0_at : vs1.watch_stk[pA.toNat]'hpA_ws = w0 :=
    Option.some.inj ((List.getElem?_eq_getElem hpA_ws).symm.trans hw0_eq)
  have hpA1 : (pA + 1#64).toNat = pA.toNat + 1 := bv64_add1_toNat_lt hpA_lt_e
  let ot32 := vs1.watch_stk[pA.toNat]'hpA_ws &&& 0x7FFFFFFF#32
  have hot_cv : ot32.toNat < 2 * h1.cur_vars.toNat := by
    dsimp only [ot32]; rw [hw0_at]; exact hw0_lt
  have hot_lm : ot32.toNat < lmA.length :=
    hlmA.symm ▸ Nat.lt_of_lt_of_le hot_cv (Nat.mul_le_mul_left 2 hcv)
  have hot_vals : ot32.toNat < vs1.values.length :=
    hvals_len.symm ▸ Nat.lt_of_lt_of_le hot_cv (Nat.mul_le_mul_left 2 hcv)
  refine ed_wp_ld32_64 rfl (unf_ld_wstk hpA_ws hmA) <| head_wp_add rfl rfl ?_
  refine wp_join_state (α := BitVec 64 × Bool × List (BitVec 8) × List (BitVec 32))
    (fun u => (u.1, u.2.1, pA + 1#64, ())) (fun u mN => St u.1 u.2.2.1 u.2.2.2 mN)
    (fun _ u mN hu => head_wp_jump rfl rfl <| ihA (u.1, pA + 1#64, u.2.2.1, u.2.2.2) mN
      (hpA1 ▸ ed_sub_step hpA_lt) ⟨hpA1 ▸ Nat.le_succ_of_le hpA_ge, hpA1 ▸ hpA_lt, hu⟩)
    fun J2 hJ2 => head_wp_and rfl rfl <|
      ed_jnz_ne32 ?_ fun heq => False.elim (hw0_hi (hw0_at ▸ heq))
  intro _
  refine head_wp_and rfl rfl <| wp_join_state
    (α := BitVec 64 × Bool × List (BitVec 8) × List (BitVec 32))
    (fun u => (u.1, u.2.1, ())) (fun u mN => St u.1 u.2.2.1 u.2.2.2 mN)
    (fun _ u mN hu => head_wp_jump rfl rfl (hJ2 u mN hu)) fun J3 hJ3 => ?_
  have hSkip3 : wp Γ Q X (.jump J3 (.var nbA, .var ovf, ())) mA :=
    head_wp_jump rfl rfl <| hJ3 (nbA, ovf, lmA, scrA) mA
      ⟨hlmA, hscrA, hnbA, hpairsA, hlmA_inv, hmA⟩
  refine head_wp_zext rfl (by decide) <| ed_jnz_ult ?_ fun _ => hSkip3
  intro _
  refine ed_wp_ld8_32 (unf_ld_lm hot_lm hmA) <| ed_jnz_eq0_u8 ?_ hSkip3
  refine ed_wp_st8_32 (unf_st_lm 1#8 hot_lm hmA) fun mLm hmLm => ?_
  have hlm1_len : (lmA.set ot32.toNat 1#8).length = 2 * h1.max_vars.toNat := by
    rw [List.length_set]; exact hlmA
  have hlm1_inv : EdMarksRange h1.max_vars.toNat off64.toNat (off64.toNat + sz64.toNat)
      vs1.watch_stk (lmA.set ot32.toNat 1#8) := fun j hj => by
    by_cases hjot : j = ot32.toNat
    · subst hjot; refine Or.inl ⟨pA.toNat, hpA_ge, hpA_lt, ?_⟩
      rw [List.getElem?_eq_getElem hpA_ws, Option.getD_some]
    · exact (hlmA_inv j hj).elim Or.inl fun hz =>
        Or.inr (by rw [List.getElem?_set_ne (Ne.symm hjot)]; exact hz)
  refine wp_join_state (α := BitVec 64 × Bool × List (BitVec 8) × List (BitVec 32))
    (fun u => (u.1, u.2.1, ())) (fun u mN => St u.1 u.2.2.1 u.2.2.2 mN)
    (fun _ u mN hu => head_wp_jump rfl rfl (hJ3 u mN hu)) fun J4 hJ4 => ?_
  have hStay : wp Γ Q X (.jump J4 (.var nbA, .var ovf, ())) mLm :=
    head_wp_jump rfl rfl <| hJ4 (nbA, ovf, lmA.set ot32.toNat 1#8, scrA) mLm
      ⟨hlm1_len, hscrA, hnbA, hpairsA, hlm1_inv, hmLm⟩
  refine ed_jnz_eq0_i8 ?_ hStay
  refine ed_wp_ld8_32 (unf_ld_vals hot_vals hmLm) <| ed_jnz_eq0_i8 ?_ hStay
  refine head_wp_zext rfl (by decide) <| ed_jnz_ult ?_ fun _ => hStay
  intro _
  refine ed_jnz_ult ?_ fun _ => head_wp_jump rfl rfl <|
    hJex (nbA, true, pA + 1#64, lmA.set ot32.toNat 1#8, scrA) mLm
      ⟨hlm1_len, hscrA, hnbA, hpairsA, hlm1_inv, hmLm⟩
  intro hc_nb
  have hnbA_lt : nbA.toNat < h1.scratch_cap.toNat / 2 := hscap ▸ hc_nb
  have h2nb0 : 2 * nbA.toNat < scrA.length := hscrA.symm ▸ ed_2mul_lt hnbA_lt
  have h2nb1 : 2 * nbA.toNat + 1 < scrA.length := hscrA.symm ▸ ed_2mul_add1_lt hnbA_lt
  have h2nb1' : 2 * nbA.toNat + 1 < (scrA.set (2 * nbA.toNat) (l.setWidth 32)).length := by
    rw [List.length_set]; exact h2nb1
  have hnb1_eq : (nbA + 1#64).toNat = nbA.toNat + 1 := bv64_add1_toNat_lt hc_nb
  have hl32 : (l.setWidth 32).toNat = l.toNat := Common.bv64_setWidth32_toNat <|
    Nat.lt_trans (Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hcv))
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide))
  refine head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) ?_
  have hs1 := unf_st_scr (l.setWidth 32) h2nb0 hmLm
  have ha1 := ed_addr64_4 h.scratch_buf (nbA <<< (1 : Nat)) (ed_shl1_toNat hnbA_lt hsc)
  refine ⟨ha1.symm ▸ hs1.1, head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_⟩
  have hs2 := unf_st_scr ot32 h2nb1' (ha1.symm ▸ hs1.2)
  have ha2 := ed_addr64_4 h.scratch_buf (nbA <<< (1 : Nat) + 1#64) (ed_shl1_add1_toNat hnbA_lt hsc)
  refine ⟨ha2.symm ▸ hs2.1, head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
    hJ4 (nbA + 1#64, ovf, lmA.set ot32.toNat 1#8, _) _ ⟨hlm1_len,
      by rw [List.length_set, List.length_set]; exact hscrA, hnb1_eq ▸ hnbA_lt,
      hnb1_eq ▸ pairsOk_push hpairsA h2nb1 (hl32 ▸ hl_lt) hot_cv
        (by dsimp only [ot32]; rw [hl32, hw0_at]; exact hw0_ent), hlm1_inv, ha2.symm ▸ hs2.2⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Walk
