/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_sort_binary_watches`
(`Proofs.Watch.kissat_sort_binary_watches`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-! ## 0. Pure `Nat`, `BitVec`, `SbwMem` & Head-Step Micro-Kit -/

private theorem sbw_ofNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem sbw_add_ofNat (n k : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := (BitVec.ofNat_add n k).symm
private theorem sbw_sub1_ofNat {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 (n - 1) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [sbw_ofNat hlt]; exact h1)),
      sbw_ofNat hlt, sbw_ofNat (Nat.lt_of_le_of_lt (Nat.sub_le n 1) hlt)]; rfl)
private theorem sbw_shl1_ofNat {n : Nat} (h : 2 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< (1 : Nat) = BitVec.ofNat 64 (2 * n) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
      sbw_ofNat (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n (by decide)) h),
      Nat.mul_comm, BitVec.toNat_ofNat])
private theorem sbw_lshr1_ofNat {n : Nat} (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, sbw_ofNat h,
      sbw_ofNat (Nat.lt_of_le_of_lt (Nat.div_le_self n 2) h)])
private theorem sbw_shl1_bv {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem sbw_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem sbw_z64_eq_ofNat {x : BitVec 32} {n : Nat} (h : x.toNat = n) :
    x.setWidth 64 = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [sbw_z64, h, sbw_ofNat (h ▸ Nat.lt_trans x.isLt (by decide))])
private theorem sbw_lt29_64 {n : Nat} (h : n < 2 * 2 ^ 28) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem sbw_2lt29_64 {n : Nat} (h : n < 2 * 2 ^ 28) : 2 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem sbw_4lt29_64 {n : Nat} (h : n < 2 * 2 ^ 28) : 4 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem sbw_2l1_lt_4mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem sbw_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]; rfl)

private def SbwMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆ R))) m

private theorem sbw_sep2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sbwMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m) :
    SbwMem hp h vs.watch_vec vs.watch_stk R m := by
  simpa only [SbwMem, watchBaseArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
    sep_assoc] using hm

private theorem sbwMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wstk' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SbwMem hp h vs.watch_vec wstk' R m) :
    (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs (vs.set .watch_stk wstk') ⋆ R) m := by
  have harr : ArrSet h watchBaseArrs (vs.set .watch_stk wstk') =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk wstk') := by
    simp only [watchBaseArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
  rw [harr]; simpa only [SbwMem, sep_assoc] using hm

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hp : BitVec 64} {h : FullHdr}
  {wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem sbw_add {x y : BitVec 64} {k : K1 rs i64} (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var x, .var y, ())) k) m := head_wp_add rfl rfl hk
private theorem sbw_addi {x y : BitVec 64} {k : K1 rs i64} (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var x, .imm y, ())) k) m := head_wp_add rfl rfl hk
private theorem sbw_subi {x y : BitVec 64} {k : K1 rs i64} (hk : wp Γ Q X (k (x - y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (.var x, .imm y, ())) k) m := head_wp_sub rfl rfl hk
private theorem sbw_shl1 {x : BitVec 64} {k : K1 rs i64}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk
private theorem sbw_lshr1 {x : BitVec 64} {k : K1 rs i64}
    (hk : wp Γ Q X (k (x >>> (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.lshr i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_lshr_imm (va := x) rfl rfl hk
private theorem sbw_idx4 {base idx : BitVec 64} {k : K1 rs i64}
    (hk : wp Γ Q X (k (base + idx * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl hk

private theorem sbw_ld_hdr {val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : SbwMem hp h wvec wstk R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ R))) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem sbw_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < wvec.length) (hm : SbwMem hp h wvec wstk R m)
    (hk : wp Γ Q X (k (wvec[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sbw_addr4 hn) hlt (sbw_sep2 hm) hk

private theorem sbw_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < wstk.length) (hm : SbwMem hp h wvec wstk R m)
    (hk : wp Γ Q X (k (wstk[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sbw_addr4 hn) hlt
      (by unfold SbwMem at hm; rw [← sep_assoc] at hm; exact sbw_sep2 hm) hk

private theorem sbw_st_wstk_ptr {idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < wstk.length)
    (hm : SbwMem hp h wvec wstk R m)
    (hk : ∀ m', SbwMem hp h wvec (wstk.set n v) R m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) (.var v) (.var (h.watch_stk + idx * 4#64)) k) m :=
  wp_store_array (t := i32) (by decide) (sbw_addr4 hn) hlt
    (by unfold SbwMem at hm; rw [← sep_assoc] at hm; exact sbw_sep2 hm)
    fun m' hm' => hk m' (by have h1 := sbw_sep2 hm'; rw [sep_assoc] at h1; exact h1)

private theorem sbw_st_wstk {idx : BitVec 64} {n : Nat} {v : BitVec 32} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < wstk.length) (hm : SbwMem hp h wvec wstk R m)
    (hk : ∀ m', SbwMem hp h wvec (wstk.set n v) R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
      .store (t := i32) (.var v) (.var p.1) k) m :=
  sbw_idx4 <| sbw_st_wstk_ptr hn hlt hm hk

private theorem sbw_jnz_eq {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont rs} (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl hb <| head_wp_jnz rfl (hT ∘ beq_iff_eq.mp) (hF ∘ beq_eq_false_iff_ne.mp)
private theorem sbw_jnz_ne {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont rs} (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl hb <| head_wp_jnz rfl (hT ∘ bne_iff_ne.mp) (hF ∘ bne_eq_false_iff_eq.mp)
private theorem sbw_jnz_ult {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont rs} (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem sbw_jnz_ugt {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont rs} (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem sbw_jnz_uge {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont rs} (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

end HeadKit

/-! ## 1. Pure Permutation & Layout Helpers -/

private def SbwPrefixPerm (wstk0 wstk : List (BitVec 32)) (off bn len : Nat) : Prop :=
  wstk.length = len ∧
  (∀ i, i < off ∨ off + bn ≤ i → wstk[i]? = wstk0[i]?) ∧
  (∀ j < bn, ∃ k < bn, wstk[off + j]? = wstk0[off + k]?)

private theorem sbwPrefixPerm_refl (wstk : List (BitVec 32)) (off bn : Nat) :
    SbwPrefixPerm wstk wstk off bn wstk.length :=
  ⟨rfl, fun _ _ => rfl, fun j hj => ⟨j, hj, rfl⟩⟩

private theorem sbwPrefixPerm_swap {wstk0 wstk : List (BitVec 32)} {off bn len i j : Nat}
    (hp : SbwPrefixPerm wstk0 wstk off bn len) (hi : i < bn) (hj : j < bn) (hbd : off + bn ≤ len) :
    let hoi : off + i < wstk.length :=
      hp.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hbd
    let hoj : off + j < wstk.length :=
      hp.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) hbd
    SbwPrefixPerm wstk0 ((wstk.set (off + i) (wstk[off + j]'hoj)).set (off + j) (wstk[off + i]'hoi))
      off bn len := by
  dsimp only
  have hoi : off + i < wstk.length :=
    hp.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hbd
  have hoj : off + j < wstk.length :=
    hp.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) hbd
  refine ⟨by rw [List.length_set, List.length_set, hp.1], fun idx hidx => ?_, fun m hm => ?_⟩
  · have hne_i : off + i ≠ idx := hidx.elim
      (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right off i)))
      (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) h2))
    have hne_j : off + j ≠ idx := hidx.elim
      (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right off j)))
      (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) h2))
    rw [List.getElem?_set_ne hne_j, List.getElem?_set_ne hne_i]; exact hp.2.1 idx hidx
  · by_cases hmj : m = j
    · subst hmj; rw [List.getElem?_set_self (List.length_set.symm ▸ hoj)]
      rcases hp.2.2 i hi with ⟨k, hk, hwk⟩
      exact ⟨k, hk, by rw [← hwk, List.getElem?_eq_getElem hoi]⟩
    · rw [List.getElem?_set_ne (fun he => hmj (Nat.add_left_cancel he).symm)]
      by_cases hmi : m = i
      · subst hmi; rw [List.getElem?_set_self hoi]
        rcases hp.2.2 j hj with ⟨k, hk, hwk⟩
        exact ⟨k, hk, by rw [← hwk, List.getElem?_eq_getElem hoj]⟩
      · rw [List.getElem?_set_ne (fun he => hmi (Nat.add_left_cancel he).symm)]; exact hp.2.2 m hm

private theorem sbw_disj_out {cur_vars wlen l' l j bn : Nat} {wvec wstk : List (BitVec 32)}
    (hlay : WatchStackLayout cur_vars wlen wvec wstk) (hl' : l' < 2 * cur_vars)
    (hl : l < 2 * cur_vars) (hne : l' ≠ l) (hbn : bn ≤ watchSize wvec l)
    (hj : j < watchSize wvec l') :
    watchOff wvec l' + j < watchOff wvec l ∨ watchOff wvec l + bn ≤ watchOff wvec l' + j := by
  by_cases hsz0 : watchSize wvec l = 0
  · have hbn0 : bn = 0 := Nat.eq_zero_of_le_zero (hsz0 ▸ hbn)
    rw [hbn0, Nat.add_zero]; exact Nat.lt_or_ge _ _
  · rcases hlay.disjoint l' l hl' hl hne (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
        (Nat.pos_of_ne_zero hsz0) with h_le | h_le
    · exact Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) h_le)
    · exact Or.inr (Nat.le_trans (Nat.add_le_add_left hbn _)
        (Nat.le_trans h_le (Nat.le_add_right _ j)))

private theorem sbw_layout_of_perm {cur_vars wlen : Nat} {wvec wstk0 wstk : List (BitVec 32)}
    (hlay : WatchStackLayout cur_vars wlen wvec wstk0)
    (hperm : ∀ l < 2 * cur_vars,
      let off := watchOff wvec l; let sz := watchSize wvec l
      ∃ bn ≤ sz,
        (∀ j < bn, (wstk0[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          ∃ k < bn, wstk[off + j]? = wstk0[off + k]?) ∧
        (∀ j, bn ≤ j → j < sz → wstk[off + j]? = wstk0[off + j]?)) :
    WatchStackLayout cur_vars wlen wvec wstk := by
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, fun l hl idx hidx => ?_⟩
  rcases hperm l hl with ⟨bn, hbn, hp1, hp2⟩
  by_cases hlt : idx < bn
  · rcases (hp1 idx hlt).2 with ⟨k, hk, hwk⟩
    rw [hwk]; exact hlay.no_sentinel l hl k (Nat.lt_of_lt_of_le hk hbn)
  · rw [hp2 idx (Nat.le_of_not_lt hlt) hidx]; exact hlay.no_sentinel l hl idx hidx

/-! ## 2. Factored Heapsort Sift-Down WP Lemma -/

private theorem sbw_sift_wp {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    {Jbrk : Cont [i64]} (hp : BitVec 64) (h : FullHdr) (wvec wstk0 : List (BitVec 32))
    (R : Mem 64 → Prop) (off bn : Nat) (h_wc : h.wcap.toNat < 2 * 2 ^ 28)
    (hbn_bd : off + bn ≤ h.wcap.toNat) (bound : Nat) (h_bd : bound ≤ bn)
    (root0 : Nat) (hrt_lt : root0 < bound) (root0Arg : Arg Val i64)
    (hroot0 : root0Arg.val = BitVec.ofNat 64 root0) (brkArg : BitVec 64)
    (wstk_init : List (BitVec 32)) (m_init : Mem 64)
    (hm_init : SbwMem hp h wvec wstk_init R m_init)
    (hp_init : SbwPrefixPerm wstk0 wstk_init off bn h.wcap.toNat)
    (hJbrk : ∀ wstk' m', SbwMem hp h wvec wstk' R m' →
      SbwPrefixPerm wstk0 wstk' off bn h.wcap.toNat → Jbrk (brkArg, ()) m') :
    wp Γ Q X
      (.group (fun _ => Blocks.cons (fun (_ : Tup Val [i64]) => .jump Jbrk (.var brkArg, ())) .nil)
        fun Js =>
      .group (fun Js_1 => Blocks.cons (fun (p : Tup Val [i64]) =>
        .jnz (.imm true)
          (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_1 =>
          .let_ ⟨.shl i64, (.var p.1, .var p_1.1, ())⟩ fun p_2 =>
          .let_ ⟨.add i64, (.var p_2.1, .imm 1, ())⟩ fun p_3 =>
          .let_ ⟨.cmp .uge i64 .bool (by decide), (.var p_3.1, .var (BitVec.ofNat 64 bound), ())⟩
            fun p_4 =>
          .jnz (.var p_4.1) (.jump Js.1 (.var p.1, ()))
            (.group (fun _ => Blocks.cons (fun (p_5 : Tup Val [i64]) =>
              .group (fun _ => Blocks.cons (fun (p_6 : Tup Val [i64]) =>
                .let_ ⟨.cmp .eq i64 .bool (by decide), (.var p_6.1, .var p.1, ())⟩ fun p_7 =>
                .jnz (.var p_7.1) (.jump Js.1 (.var p.1, ()))
                  (.let_ ⟨.add i64, (.var (BitVec.ofNat 64 off), .var p.1, ())⟩ fun p_8 =>
                  .let_ ⟨.mul i64, (.var p_8.1, .imm 4, ())⟩ fun p_9 =>
                  .let_ ⟨.add i64, (.var h.watch_stk, .var p_9.1, ())⟩ fun p_10 =>
                  .load i32 (.var p_10.1) fun ld =>
                  .let_ ⟨.add i64, (.var (BitVec.ofNat 64 off), .var p.1, ())⟩ fun p_11 =>
                  .let_ ⟨.mul i64, (.var p_11.1, .imm 4, ())⟩ fun p_12 =>
                  .let_ ⟨.add i64, (.var h.watch_stk, .var p_12.1, ())⟩ fun p_13 =>
                  .let_ ⟨.add i64, (.var (BitVec.ofNat 64 off), .var p_6.1, ())⟩ fun p_14 =>
                  .let_ ⟨.mul i64, (.var p_14.1, .imm 4, ())⟩ fun p_15 =>
                  .let_ ⟨.add i64, (.var h.watch_stk, .var p_15.1, ())⟩ fun p_16 =>
                  .load i32 (.var p_16.1) fun ld_1 =>
                  .store (.var ld_1) (.var p_13.1)
                    (.let_ ⟨.add i64, (.var (BitVec.ofNat 64 off), .var p_6.1, ())⟩ fun p_17 =>
                    .let_ ⟨.mul i64, (.var p_17.1, .imm 4, ())⟩ fun p_18 =>
                    .let_ ⟨.add i64, (.var h.watch_stk, .var p_18.1, ())⟩ fun p_19 =>
                    .store (.var ld) (.var p_19.1) (.jump Js_1.1 (.var p_6.1, ()))))) .nil)
              fun Js_b2 =>
              .let_ ⟨.add i64, (.var p_3.1, .imm 1, ())⟩ fun p_ch2 =>
              .let_ ⟨.cmp .ult i64 .bool (by decide),
                (.var p_ch2.1, .var (BitVec.ofNat 64 bound), ())⟩ fun p_ult =>
              .jnz (.var p_ult.1)
                (.let_ ⟨.add i64, (.var (BitVec.ofNat 64 off), .var p_3.1, ())⟩ fun p_20 =>
                .let_ ⟨.add i64, (.var p_20.1, .imm 1, ())⟩ fun p_21 =>
                .let_ ⟨.mul i64, (.var p_21.1, .imm 4, ())⟩ fun p_22 =>
                .let_ ⟨.add i64, (.var h.watch_stk, .var p_22.1, ())⟩ fun p_23 =>
                .load i32 (.var p_23.1) fun ld =>
                .let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p_val =>
                .let_ ⟨.add i64, (.var (BitVec.ofNat 64 off), .var p_5.1, ())⟩ fun p_24 =>
                .let_ ⟨.mul i64, (.var p_24.1, .imm 4, ())⟩ fun p_25 =>
                .let_ ⟨.add i64, (.var h.watch_stk, .var p_25.1, ())⟩ fun p_26 =>
                .load i32 (.var p_26.1) fun ld =>
                .let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p_27 =>
                .let_ ⟨.cmp .ugt i32 .bool (by decide), (.var p_val.1, .var p_27.1, ())⟩ fun p_28 =>
                .jnz (.var p_28.1)
                  (.let_ ⟨.add i64, (.var p_3.1, .imm 1, ())⟩ fun p_29 =>
                    .jump Js_b2.1 (.var p_29.1, ()))
                  (.jump Js_b2.1 (.var p_5.1, ())))
                (.jump Js_b2.1 (.var p_5.1, ()))) .nil)
            fun Js_b1 =>
            .let_ ⟨.add i64, (.var (BitVec.ofNat 64 off), .var p_3.1, ())⟩ fun p_29 =>
            .let_ ⟨.mul i64, (.var p_29.1, .imm 4, ())⟩ fun p_30 =>
            .let_ ⟨.add i64, (.var h.watch_stk, .var p_30.1, ())⟩ fun p_31 =>
            .load i32 (.var p_31.1) fun ld =>
            .let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p_32 =>
            .let_ ⟨.add i64, (.var (BitVec.ofNat 64 off), .var p.1, ())⟩ fun p_33 =>
            .let_ ⟨.mul i64, (.var p_33.1, .imm 4, ())⟩ fun p_34 =>
            .let_ ⟨.add i64, (.var h.watch_stk, .var p_34.1, ())⟩ fun p_35 =>
            .load i32 (.var p_35.1) fun ld =>
            .let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p_36 =>
            .let_ ⟨.cmp .ugt i32 .bool (by decide), (.var p_32.1, .var p_36.1, ())⟩ fun p_37 =>
            .jnz (.var p_37.1) (.jump Js_b1.1 (.var p_3.1, ())) (.jump Js_b1.1 (.var p.1, ()))))
          (.jump Js.1 (.var p.1, ()))) .nil)
      fun Js_w => .jump Js_w.1 (root0Arg, ())) m_init := by
  have hbn_wc : bn ≤ h.wcap.toNat := Nat.le_trans (Nat.le_add_left bn off) hbn_bd
  have hbd_wc : bound < 2 * 2 ^ 28 := Nat.lt_of_le_of_lt (Nat.le_trans h_bd hbn_wc) h_wc
  have hbd64 : bound < 2 ^ 64 := sbw_lt29_64 hbd_wc
  have hwc64 : h.wcap.toNat < 2 ^ 64 := sbw_lt29_64 h_wc
  refine wp_join_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
    (fun st m' => SbwMem hp h wvec st.2 R m' ∧ SbwPrefixPerm wstk0 st.2 off bn h.wcap.toNat)
    (fun _ st m' ⟨hm', hp'⟩ => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJbrk st.2 m' hm' hp')) ?_
  intro Js_out hJs_out
  refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32)) (fun st => BitVec.ofNat 64 st.1)
    (fun st => bound - st.1)
    (fun st m' => st.1 < bound ∧ SbwMem hp h wvec st.2 R m' ∧
      SbwPrefixPerm wstk0 st.2 off bn h.wcap.toNat)
    (fun _ hJw => head_wp_jump rfl (congrArg (·, ()) hroot0) <|
      hJw (root0, wstk_init) m_init ⟨hrt_lt, hm_init, hp_init⟩) ?_
  rintro Jw ⟨root, wstk_r⟩ mr ⟨hrt, hmr, hpr⟩ ihr
  rw [Blocks.get_here]; dsimp only
  have hrt_wc : root < 2 * 2 ^ 28 := Nat.lt_trans hrt hbd_wc
  have h2rt_64 : 2 * root + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hrt_wc (by decide)) 1)
      (by decide)
  have hch_bv : (BitVec.ofNat 64 root <<< (1 : Nat)) + 1#64 = BitVec.ofNat 64 (2 * root + 1) := by
    rw [sbw_shl1_ofNat (sbw_2lt29_64 hrt_wc), sbw_add_ofNat]
  have hch_n : ((BitVec.ofNat 64 root <<< (1 : Nat)) + 1#64).toNat = 2 * root + 1 := by
    rw [hch_bv, sbw_ofNat h2rt_64]
  refine head_wp_jnz rfl (fun _ => ?_) (fun hf => False.elim (Bool.false_ne_true hf.symm))
  refine sbw_shl1 <| sbw_addi <|
    sbw_jnz_uge (vb := BitVec.ofNat 64 bound) rfl
      (fun _ => head_wp_jump rfl rfl <| hJs_out (BitVec.ofNat 64 root, wstk_r) mr ⟨hmr, hpr⟩)
      (fun hch_ult => ?_)
  have hch_lt : 2 * root + 1 < bound := hch_n ▸ sbw_ofNat hbd64 ▸ hch_ult
  have hrt_bn : root < bn := Nat.lt_of_lt_of_le hrt h_bd
  have hch_bn : 2 * root + 1 < bn := Nat.lt_of_lt_of_le hch_lt h_bd
  have hw_rt : off + root < wstk_r.length :=
    hpr.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrt_bn off) hbn_bd
  have hw_ch : off + (2 * root + 1) < wstk_r.length :=
    hpr.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hch_bn off) hbn_bd
  have hoff_rt_n : (BitVec.ofNat 64 off + BitVec.ofNat 64 root).toNat = off + root := by
    rw [sbw_add_ofNat, sbw_ofNat (Nat.lt_trans (hpr.1 ▸ hw_rt) hwc64)]
  have hoff_ch_n : (BitVec.ofNat 64 off + (BitVec.ofNat 64 root <<< (1 : Nat) + 1#64)).toNat =
      off + (2 * root + 1) := by
    rw [hch_bv, sbw_add_ofNat, sbw_ofNat (Nat.lt_trans (hpr.1 ▸ hw_ch) hwc64)]
  refine wp_join_state_pure (ts := [i64]) (α := Nat) (fun b => (BitVec.ofNat 64 b, ()))
    (fun b => (b = root ∨ b = 2 * root + 1) ∧ b < bound) ?_ ?_
  · rintro _ best1 ⟨hb1_eq, hb1_lt⟩
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state_pure (ts := [i64]) (α := Nat) (fun b => (BitVec.ofNat 64 b, ()))
      (fun b => (b = root ∨ b = 2 * root + 1 ∨ b = 2 * root + 2) ∧ b < bound) ?_ ?_
    · rintro _ best2 ⟨hb2_eq, hb2_lt⟩
      rw [Blocks.get_here]; dsimp only
      have hb2_bn : best2 < bn := Nat.lt_of_lt_of_le hb2_lt h_bd
      have hw_b2 : off + best2 < wstk_r.length :=
        hpr.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb2_bn off) hbn_bd
      have hoff_b2_n : (BitVec.ofNat 64 off + BitVec.ofNat 64 best2).toNat = off + best2 := by
        rw [sbw_add_ofNat, sbw_ofNat (Nat.lt_trans (hpr.1 ▸ hw_b2) hwc64)]
      refine sbw_jnz_eq (vb := BitVec.ofNat 64 root) rfl
        (fun _ => head_wp_jump rfl rfl <| hJs_out (BitVec.ofNat 64 root, wstk_r) mr ⟨hmr, hpr⟩)
        (fun hne_bv => ?_)
      have hne : best2 ≠ root := fun he => hne_bv (congrArg (BitVec.ofNat 64) he)
      have hgt : root < best2 := hb2_eq.elim (fun h1 => False.elim (hne h1)) fun h2 => h2.elim
        (fun h3 => h3 ▸ Nat.lt_succ_of_le (Nat.le_mul_of_pos_left root (by decide)))
        (fun h4 => h4 ▸ Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left root (by decide)))
          (Nat.lt_succ_self _))
      refine head_wp_add rfl rfl <| sbw_ld_wstk hoff_rt_n hw_rt hmr <|
        head_wp_add rfl rfl <| sbw_idx4 <|
        head_wp_add rfl rfl <| sbw_ld_wstk hoff_b2_n hw_b2 hmr <|
        sbw_st_wstk_ptr hoff_rt_n hw_rt hmr fun m1 hm1 =>
        head_wp_add rfl rfl <|
        sbw_st_wstk hoff_b2_n (List.length_set.symm ▸ hw_b2) hm1 fun m2 hm2 =>
        head_wp_jump rfl rfl <| ihr (best2, _) m2 (Nat.sub_lt_sub_left hrt hgt)
          ⟨hb2_lt, hm2, sbwPrefixPerm_swap hpr hrt_bn hb2_bn hbn_bd⟩
    · intro Jb2 hJb2
      have hch2_bv : BitVec.ofNat 64 root <<< (1 : Nat) + 1#64 + 1#64 =
          BitVec.ofNat 64 (2 * root + 2) := by rw [hch_bv, sbw_add_ofNat]
      have hch2_n : (BitVec.ofNat 64 root <<< (1 : Nat) + 1#64 + 1#64).toNat = 2 * root + 2 := by
        rw [hch2_bv, sbw_ofNat (Nat.lt_trans
          (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hrt_wc (by decide)) 2) (by decide))]
      refine sbw_addi <| sbw_jnz_ult (vb := BitVec.ofNat 64 bound) rfl (fun hult => ?_)
        (fun _ => head_wp_jump rfl rfl <| hJb2 best1 ⟨hb1_eq.imp id Or.inl, hb1_lt⟩)
      have hch2_lt : 2 * root + 2 < bound := hch2_n ▸ sbw_ofNat hbd64 ▸ hult
      have hw_ch2 : off + (2 * root + 2) < wstk_r.length :=
        hpr.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hch2_lt h_bd) off)
          hbn_bd
      have hw_b1 : off + best1 < wstk_r.length :=
        hpr.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hb1_lt h_bd) off)
          hbn_bd
      have hoff_ch2_n :
          (BitVec.ofNat 64 off + (BitVec.ofNat 64 root <<< (1 : Nat) + 1#64) + 1#64).toNat =
          off + (2 * root + 2) := by
        rw [hch_bv, sbw_add_ofNat, sbw_add_ofNat, Nat.add_assoc,
          sbw_ofNat (Nat.lt_trans (hpr.1 ▸ hw_ch2) hwc64)]
      have hoff_b1_n : (BitVec.ofNat 64 off + BitVec.ofNat 64 best1).toNat = off + best1 := by
        rw [sbw_add_ofNat, sbw_ofNat (Nat.lt_trans (hpr.1 ▸ hw_b1) hwc64)]
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl <| sbw_ld_wstk hoff_ch2_n hw_ch2 hmr <|
        head_wp_and rfl rfl <| head_wp_add rfl rfl <| sbw_ld_wstk hoff_b1_n hw_b1 hmr <|
        head_wp_and rfl rfl <| sbw_jnz_ugt rfl
          (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (·, ()) hch2_bv) <|
            hJb2 (2 * root + 2) ⟨Or.inr (Or.inr rfl), hch2_lt⟩)
          (fun _ => head_wp_jump rfl rfl <| hJb2 best1 ⟨hb1_eq.imp id Or.inl, hb1_lt⟩)
  · intro Jb1 hJb1
    refine head_wp_add rfl rfl <| sbw_ld_wstk hoff_ch_n hw_ch hmr <| head_wp_and rfl rfl <|
      head_wp_add rfl rfl <| sbw_ld_wstk hoff_rt_n hw_rt hmr <| head_wp_and rfl rfl <|
      sbw_jnz_ugt rfl
        (fun _ => head_wp_jump rfl (congrArg (·, ()) hch_bv) <|
          hJb1 (2 * root + 1) ⟨Or.inr rfl, hch_lt⟩)
        (fun _ => head_wp_jump rfl rfl <| hJb1 root ⟨Or.inl rfl, hrt⟩)

/-! ## 3. Main WP Soundness Theorem -/

/-- FrameCalc WP soundness proof for `kissat_sort_binary_watches` against
`Spec.Watch.sortBinaryWatchesSpec`. -/
public theorem kissat_sort_binary_watches_wp (Γ : Env) :
    ∀ a m Q X, sortBinaryWatchesSpec a m Q X →
      Func.wp Γ kissat_sort_binary_watches_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hlen, hlay, hm0, hQ⟩
  have hmem0 := sbwMem_of_arrSet hm0; clear hm0
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hb.max_vars_lt
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hb.wcap_lt
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have hwc64 : h.wcap.toNat < 2 ^ 64 := sbw_lt29_64 hwc
  have hcv29 : h.cur_vars.toNat < 2 * 2 ^ 28 := Nat.lt_of_le_of_lt hcv hmx
  have hnl64 : 2 * h.cur_vars.toNat < 2 ^ 64 := sbw_2lt29_64 hcv29
  have hnl_n : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := sbw_shl1_bv hnl64
  have hwv : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  show wp Γ Q X (@kissat_sort_binary_watches_body Val Cont (hp, ())) m0
  dsimp only [kissat_sort_binary_watches_body, Prod.fst, Prod.snd]
  refine sbw_ld_hdr (by decide) h.slice_cur_vars hmem0 <| sbw_shl1 <|
    sbw_ld_hdr (by decide) h.slice_watch_vec hmem0 <|
    sbw_ld_hdr (by decide) h.slice_watch_stk hmem0 ?_
  refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
    (fun st => BitVec.ofNat 64 st.1) (fun st => 2 * h.cur_vars.toNat - st.1)
    (fun st ml =>
      SbwMem hp h vs.watch_vec st.2 R ml ∧ st.1 ≤ 2 * h.cur_vars.toNat ∧
      st.2.length = h.wcap.toNat ∧
      (∀ l' < 2 * h.cur_vars.toNat,
        let off := watchOff vs.watch_vec l'; let sz := watchSize vs.watch_vec l'
        if l' < st.1 then
          ∃ bn ≤ sz,
            (∀ j < bn, (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
              ∃ k < bn, st.2[off + j]? = vs.watch_stk[off + k]?) ∧
            (∀ j, bn ≤ j → j < sz → st.2[off + j]? = vs.watch_stk[off + j]?)
        else ∀ j < sz, st.2[off + j]? = vs.watch_stk[off + j]?))
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (0, vs.watch_stk) m0
      ⟨hmem0, Nat.zero_le _, hwl, fun _ _ => by
        dsimp only; rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.not_lt_zero _)]
        intro _ _; rfl⟩) ?_
  rintro J ⟨l, wstk_l⟩ ml ⟨hml, hl_le, hwll, hinv_l⟩ ih
  rw [Blocks.get_here]; dsimp only at hml hl_le hwll hinv_l ⊢
  have hl_n : (BitVec.ofNat 64 l).toNat = l := sbw_ofNat (Nat.lt_of_le_of_lt hl_le hnl64)
  refine sbw_jnz_ult (vb := h.cur_vars <<< (1 : Nat)) rfl (fun hl_ult => ?_) (fun hl_uge => ?_)
  · have hl_lt : l < 2 * h.cur_vars.toNat := hl_n ▸ hnl_n ▸ hl_ult
    have hwv1 : 2 * l + 1 < vs.watch_vec.length := hwv.symm ▸ sbw_2l1_lt_4mv hl_lt hcv
    have hwv0 : 2 * l < vs.watch_vec.length := Nat.lt_trans (Nat.lt_succ_self _) hwv1
    have hbd := hlay.bounds l hl_lt
    let off := watchOff vs.watch_vec l; let sz := watchSize vs.watch_vec l
    have hoff_eq : off = (vs.watch_vec[2 * l]'hwv0).toNat := by
      unfold off watchOff; rw [List.getElem?_eq_getElem hwv0, Option.getD_some]
    have hsz_eq : sz = (vs.watch_vec[2 * l + 1]'hwv1).toNat := by
      unfold sz watchSize; rw [List.getElem?_eq_getElem hwv1, Option.getD_some]
    have h2l_64 : 2 * l + 1 < 2 ^ 64 :=
      Nat.lt_trans (sbw_2l1_lt_4mv hl_lt hcv) (sbw_4lt29_64 hmx)
    have h2l_bv : BitVec.ofNat 64 l <<< (1 : Nat) = BitVec.ofNat 64 (2 * l) :=
      sbw_shl1_ofNat (Nat.lt_trans (Nat.lt_succ_self _) h2l_64)
    have h2l_n : (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l := by
      rw [h2l_bv, sbw_ofNat (Nat.lt_trans (Nat.lt_succ_self _) h2l_64)]
    have h2l1_n : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1 := by
      rw [h2l_bv, sbw_add_ofNat, sbw_ofNat h2l_64]
    have h_off_bv_eq : (vs.watch_vec[2 * l]'hwv0).setWidth 64 = BitVec.ofNat 64 off :=
      sbw_z64_eq_ofNat hoff_eq.symm
    have h_sz_bv_eq : (vs.watch_vec[2 * l + 1]'hwv1).setWidth 64 = BitVec.ofNat 64 sz :=
      sbw_z64_eq_ofNat hsz_eq.symm
    have hsz_64 : sz < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left sz off)
      (Nat.le_trans hbd hwle)) hwc64
    have h_off_sz_wc : off + sz ≤ h.wcap.toNat := Nat.le_trans hbd hwle
    refine sbw_shl1 <| sbw_ld_wvec h2l_n hwv0 hml <| head_wp_zext rfl (by decide) <|
      sbw_shl1 <| head_wp_add rfl rfl <| sbw_ld_wvec h2l1_n hwv1 hml <|
      head_wp_zext rfl (by decide) ?_
    refine wp_join0
      (fun m' => ∃ wstk' : List (BitVec 32), SbwMem hp h vs.watch_vec wstk' R m' ∧
        ∃ bn ≤ sz, SbwPrefixPerm wstk_l wstk' off bn h.wcap.toNat ∧
          ∀ j < bn, (wstk_l[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
      (fun _ m' ⟨wstk', hm', bn, hbn_le, hp', hbin'⟩ => by
        rw [Blocks.get_here]
        refine head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (·, ()) (sbw_add_ofNat l 1)) <|
          ih (l + 1, wstk') m' (Nat.sub_lt_sub_left hl_lt (Nat.lt_succ_self l))
            ⟨hm', Nat.succ_le_of_lt hl_lt, hp'.1, fun l' hl' => ?_⟩
        dsimp only
        by_cases hlt' : l' < l
        · simp only [Nat.lt_succ_of_lt hlt', ite_true]
          have hprev := hinv_l l' hl'; simp only [hlt', ite_true] at hprev
          rcases hprev with ⟨bn', hbn'le, h1', h2'⟩
          refine ⟨bn', hbn'le, fun j hj => ⟨(h1' j hj).1, ?_⟩, fun j hj1 hj2 => ?_⟩
          · rcases (h1' j hj).2 with ⟨k, hk, hwk⟩
            exact ⟨k, hk, hwk ▸ hp'.2.1 _ (sbw_disj_out hlay hl' hl_lt (Nat.ne_of_lt hlt')
              hbn_le (Nat.lt_of_lt_of_le hj hbn'le))⟩
          · rw [← h2' j hj1 hj2]
            exact hp'.2.1 _ (sbw_disj_out hlay hl' hl_lt (Nat.ne_of_lt hlt') hbn_le hj2)
        · by_cases heq : l' = l
          · subst heq; simp only [Nat.lt_succ_self, ite_true]
            have hprev := hinv_l l' hl'; simp only [Nat.lt_irrefl, ite_false] at hprev
            refine ⟨bn, hbn_le, fun j hj => ⟨?_, ?_⟩, fun j hj1 hj2 => ?_⟩
            · have heq_j := hprev j (Nat.lt_of_lt_of_le hj hbn_le)
              have hj_w := hbin' j hj; rwa [← heq_j]
            · rcases hp'.2.2 j hj with ⟨k, hk, hwk⟩
              exact ⟨k, hk, by rw [hwk, hprev k (Nat.lt_of_lt_of_le hk hbn_le)]⟩
            · rw [hp'.2.1 _ (Or.inr (Nat.add_le_add_left hj1 off)), hprev j hj2]
          · have hge' : l + 1 ≤ l' := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt')
              (Ne.symm heq))
            simp only [Nat.not_lt.mpr hge', ite_false]
            have hprev := hinv_l l' hl'; simp only [hlt', ite_false] at hprev
            intro j hj; rw [← hprev j hj]
            exact hp'.2.1 _ (sbw_disj_out hlay hl' hl_lt heq hbn_le hj)) ?_
    intro J_sz hJ_sz
    refine sbw_jnz_ugt (vb := 1#64) rfl (fun hsz_ugt => ?_) (fun _ => head_wp_jump rfl rfl <|
      hJ_sz ml ⟨wstk_l, hml, 0, Nat.zero_le _, hwll ▸ sbwPrefixPerm_refl wstk_l off 0,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    refine wp_while_state_pure (ts := [i64]) (α := Nat) (fun bn => (BitVec.ofNat 64 bn, ()))
      (fun bn => sz - bn)
      (fun bn => bn ≤ sz ∧ ∀ j < bn, (wstk_l[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
      (fun _ hJb => head_wp_jump rfl rfl <|
        hJb 0 ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
    intro Jb bn ⟨hbn_le, hbin⟩ ihb
    rw [Blocks.get_here]; dsimp only
    have hbn64 : bn < 2 ^ 64 := Nat.lt_of_le_of_lt hbn_le hsz_64
    have hbn_n : (BitVec.ofNat 64 bn).toNat = bn := sbw_ofNat hbn64
    have hbn_bd : off + bn ≤ h.wcap.toNat :=
      Nat.le_trans (Nat.add_le_add_left hbn_le off) h_off_sz_wc
    refine wp_join0 (fun m' => ml = m') (fun _ _ hm_eq => by
      subst hm_eq; rw [Blocks.get_here]
      refine wp_join0 (fun m' => ∃ wstk' : List (BitVec 32), SbwMem hp h vs.watch_vec wstk' R m' ∧
          SbwPrefixPerm wstk_l wstk' off bn h.wcap.toNat)
        (fun _ m' ⟨wstk', hm', hp'⟩ => by
          rw [Blocks.get_here]
          exact head_wp_jump rfl rfl <| hJ_sz m' ⟨wstk', hm', bn, hbn_le, hp', hbin⟩) ?_
      intro J_bn hJ_bn
      refine sbw_jnz_ugt (vb := 1#64) rfl (fun hbn_ugt => ?_) (fun _ => head_wp_jump rfl rfl <|
        hJ_bn ml ⟨wstk_l, hml, hwll ▸ sbwPrefixPerm_refl wstk_l off bn⟩)
      have hbn_gt1 : 1 < bn := hbn_n ▸ hbn_ugt
      refine sbw_lshr1 <| wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
        (fun st => BitVec.ofNat 64 st.1) (fun st => st.1)
        (fun st m' => st.1 ≤ bn / 2 ∧ SbwMem hp h vs.watch_vec st.2 R m' ∧
          SbwPrefixPerm wstk_l st.2 off bn h.wcap.toNat)
        (fun _ hJst => head_wp_jump rfl (congrArg (·, ()) (sbw_lshr1_ofNat hbn64)) <|
          hJst (bn / 2, wstk_l) ml ⟨Nat.le_refl _, hml, hwll ▸ sbwPrefixPerm_refl wstk_l off bn⟩) ?_
      rintro Jst ⟨st, wstk_s⟩ ms ⟨hst_le, hms, hps⟩ ihs
      rw [Blocks.get_here]; dsimp only at hst_le hms hps ⊢
      have hst64 : st < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_trans hst_le (Nat.div_le_self bn 2)) hbn64
      have hst_n : (BitVec.ofNat 64 st).toNat = st := sbw_ofNat hst64
      refine sbw_jnz_ugt (vb := 0#64) rfl (fun hst_ugt => ?_) (fun _ => ?_)
      · have hst_pos : 0 < st := hst_n ▸ hst_ugt
        have hst1 : BitVec.ofNat 64 st - 1 = BitVec.ofNat 64 (st - 1) :=
          sbw_sub1_ofNat hst_pos hst64
        refine sbw_subi ?_
        dsimp only [Prod.fst, Arg.val]
        rw [hst1, h_off_bv_eq]
        exact sbw_sift_wp hp h vs.watch_vec wstk_l R off bn hwc hbn_bd bn (Nat.le_refl _) (st - 1)
          (Nat.lt_of_lt_of_le (Nat.sub_lt hst_pos (by decide))
            (Nat.le_trans hst_le (Nat.div_le_self bn 2)))
          (.var (BitVec.ofNat 64 (st - 1))) rfl (BitVec.ofNat 64 (st - 1)) wstk_s ms hms hps
          (fun wstk' m' hm' hp' => ihs (st - 1, wstk') m' (Nat.sub_lt hst_pos (by decide))
            ⟨Nat.le_trans (Nat.sub_le st 1) hst_le, hm', hp'⟩)
      · refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
          (fun st => BitVec.ofNat 64 st.1) (fun st => st.1)
          (fun st m' => 1 ≤ st.1 ∧ st.1 ≤ bn ∧ SbwMem hp h vs.watch_vec st.2 R m' ∧
            SbwPrefixPerm wstk_l st.2 off bn h.wcap.toNat)
          (fun _ hJe => head_wp_jump rfl rfl <|
            hJe (bn, wstk_s) ms ⟨Nat.le_of_lt hbn_gt1, Nat.le_refl _, hms, hps⟩) ?_
        rintro Je ⟨en, wstk_e⟩ me ⟨hen_ge, hen_le, hme, hpe⟩ ihe
        rw [Blocks.get_here]; dsimp only at hen_ge hen_le hme hpe ⊢
        have hen64 : en < 2 ^ 64 := Nat.lt_of_le_of_lt hen_le hbn64
        have hen_n : (BitVec.ofNat 64 en).toNat = en := sbw_ofNat hen64
        refine sbw_jnz_ugt (vb := 1#64) rfl (fun hen_ugt => ?_)
          (fun _ => head_wp_jump rfl rfl <| hJ_bn me ⟨wstk_e, hme, hpe⟩)
        have hen_gt1 : 1 < en := hen_n ▸ hen_ugt
        have hen1 : BitVec.ofNat 64 en - 1 = BitVec.ofNat 64 (en - 1) :=
          sbw_sub1_ofNat (Nat.le_of_lt hen_gt1) hen64
        have hen1_lt : en - 1 < bn :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_trans (by decide : 0 < 1) hen_gt1) (by decide))
            hen_le
        have hw_off : off < wstk_e.length := hpe.1.symm ▸ Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (Nat.lt_trans (by decide : 0 < 1) hbn_gt1) off) hbn_bd
        have hw_en1 : off + (en - 1) < wstk_e.length :=
          hpe.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hen1_lt off) hbn_bd
        have hoff_n : (BitVec.ofNat 64 off).toNat = off :=
          sbw_ofNat (Nat.lt_trans (hpe.1 ▸ hw_off) hwc64)
        have hoff_en1_n : (BitVec.ofNat 64 off + BitVec.ofNat 64 (en - 1)).toNat =
            off + (en - 1) := by
          rw [sbw_add_ofNat, sbw_ofNat (Nat.lt_trans (hpe.1 ▸ hw_en1) hwc64)]
        refine sbw_subi ?_
        dsimp only [Prod.fst, Arg.val]
        rw [hen1, h_off_bv_eq]
        refine sbw_ld_wstk hoff_n hw_off hme <| sbw_idx4 <| sbw_add <|
          sbw_ld_wstk hoff_en1_n hw_en1 hme <| sbw_st_wstk_ptr hoff_n hw_off hme fun m1 hm1 =>
          sbw_add <| sbw_st_wstk hoff_en1_n (List.length_set.symm ▸ hw_en1) hm1
            fun m2 hm2 => ?_
        have h_sw : SbwPrefixPerm wstk_l
            ((wstk_e.set off (wstk_e[off + (en - 1)]'hw_en1)).set (off + (en - 1))
              (wstk_e[off]'hw_off)) off bn h.wcap.toNat := by
          simpa only [Nat.add_zero] using sbwPrefixPerm_swap hpe
            (Nat.lt_trans (by decide : 0 < 1) hbn_gt1) hen1_lt hbn_bd
        exact sbw_sift_wp hp h vs.watch_vec wstk_l R off bn hwc hbn_bd (en - 1)
          (Nat.le_of_lt hen1_lt) 0 (Nat.sub_pos_of_lt hen_gt1) (.imm 0#64) rfl
          (BitVec.ofNat 64 (en - 1)) _ m2 hm2 h_sw
          (fun wstk' m' hm' hp' => ihe (en - 1, wstk') m'
            (Nat.sub_lt (Nat.lt_trans (by decide : 0 < 1) hen_gt1) (by decide))
            ⟨Nat.sub_pos_of_lt hen_gt1, Nat.le_of_lt hen1_lt, hm', hp'⟩)) ?_
    intro Js hJs
    have hsz_n : ((vs.watch_vec[2 * l + 1]'hwv1).setWidth 64).toNat = sz :=
      (sbw_z64 _).trans hsz_eq.symm
    refine sbw_jnz_ult (vb := (vs.watch_vec[2 * l + 1]'hwv1).setWidth 64) rfl (fun hbn_ult => ?_)
      (fun _ => head_wp_jump rfl rfl (hJs ml rfl))
    have hbn_lt : bn < sz := hbn_n ▸ hsz_n ▸ hbn_ult
    have h_ob : off + bn < wstk_l.length :=
      hwll.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbn_lt off) h_off_sz_wc
    have hoff_bn_n : ((vs.watch_vec[2 * l]'hwv0).setWidth 64 + BitVec.ofNat 64 bn).toNat =
        off + bn := by
      rw [h_off_bv_eq, sbw_add_ofNat, sbw_ofNat (Nat.lt_trans (hwll ▸ h_ob) hwc64)]
    refine head_wp_add rfl rfl <| sbw_ld_wstk hoff_bn_n h_ob hml <| head_wp_and rfl rfl <|
      sbw_jnz_ne (vb := 0#32) rfl (fun hne0 => ?_) (fun _ => head_wp_jump rfl rfl (hJs ml rfl))
    refine head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (·, ()) (sbw_add_ofNat bn 1)) <|
      ihb (bn + 1) (Nat.sub_lt_sub_left hbn_lt (Nat.lt_succ_self bn))
        ⟨Nat.succ_le_of_lt hbn_lt, fun j hj => ?_⟩
    by_cases hje : j = bn
    · subst hje; rw [List.getElem?_eq_getElem h_ob, Option.getD_some]; exact hne0
    · exact hbin j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hje)
  · have hl_eq : l = 2 * h.cur_vars.toNat := Nat.le_antisymm hl_le (hl_n ▸ hnl_n ▸ hl_uge)
    subst hl_eq
    have hperm_all : ∀ l' < 2 * h.cur_vars.toNat,
        let off := watchOff vs.watch_vec l'; let sz := watchSize vs.watch_vec l'
        ∃ bn ≤ sz,
          (∀ j < bn, (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
            ∃ k < bn, wstk_l[off + j]? = vs.watch_stk[off + k]?) ∧
          (∀ j, bn ≤ j → j < sz → wstk_l[off + j]? = vs.watch_stk[off + j]?) := fun l' hl' => by
      have hi := hinv_l l' hl'; simpa only [hl', ite_true] using hi
    exact head_wp_ret rfl <| hQ wstk_l ml hwll (sbw_layout_of_perm hlay hperm_all) hperm_all
      (sbwMem_to_arrSet hml)

end LeanQbe.T.Examples.Kissat.Proofs.Watch
