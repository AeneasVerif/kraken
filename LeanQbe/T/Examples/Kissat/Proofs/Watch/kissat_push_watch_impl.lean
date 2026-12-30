/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.PushDefragHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_push_watch_impl`
(`Proofs.Watch.kissat_push_watch_impl`)

Verifies `Src.Watch.kissat_push_watch_impl_body` against
`Spec.Watch.pushWatchImplSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-! ## 0. Pure `Nat`, `BitVec`, `PushFullMem` & Head-Step Micro-Kit -/

private theorem pw_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem pw_tr32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) : (x.setWidth 32).toNat = x.toNat :=
  by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem pw_tr32_z64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x :=
  BitVec.eq_of_toNat_eq (by rw [pw_tr32 (pw_z64 x ▸ x.isLt), pw_z64])
private theorem pw_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem pw_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem pw_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem pw_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]; rfl)
private theorem pw_lt32_64 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem pw_sum32_lt64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a + b < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
private theorem pw_sum3_lt64 {a b c : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) :
    a + b + c < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add ha hb) hc) (by decide)
private theorem pw_2l_lt_4mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem pw_sum_sz_cnt (a cnt : BitVec 32) :
    (a.setWidth 64).setWidth 32 + (cnt.setWidth 64).setWidth 32 =
      BitVec.ofNat 32 (a.toNat + cnt.toNat) := by
  rw [pw_tr32_z64, pw_tr32_z64]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat])
private theorem pw_cnt_eq2_of_ne1 {cnt : BitVec 32} (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hne : cnt.setWidth 64 ≠ 1#64) : cnt.toNat = 2 :=
  hc12.elim (fun h1 => False.elim (hne (BitVec.eq_of_toNat_eq ((pw_z64 cnt).trans h1)))) id
private theorem pw_cnt_eq1_of_ne2 {cnt : BitVec 32} (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hne : cnt.setWidth 64 ≠ 2#64) : cnt.toNat = 1 :=
  hc12.elim id fun h2 => False.elim (hne (BitVec.eq_of_toNat_eq ((pw_z64 cnt).trans h2)))
private theorem pw_fit_of_sub {wlen wcap : BitVec 64} {cnt : BitVec 32}
    (hwl : wlen.toNat ≤ wcap.toNat) (hle : (cnt.setWidth 64).toNat ≤ (wcap - wlen).toNat) :
    wlen.toNat + cnt.toNat ≤ wcap.toNat := by
  rw [pw_z64, pw_sub_toNat hwl] at hle; rw [Nat.add_comm]; exact Nat.add_le_of_le_sub hwl hle

private def PushFullMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))) m

private theorem pw_sep2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem pw_arrs_setWlen (h : FullHdr) (w : BitVec 64) :
    (h.set_wlen w).watch_vec = h.watch_vec ∧ (h.set_wlen w).watch_stk = h.watch_stk ∧
      (h.set_wlen w).wsort = h.wsort := by rcases h with ⟨⟨⟩⟩; exact ⟨rfl, rfl, rfl⟩
private theorem pw_arrs_setWu (h : FullHdr) (u : BitVec 64) :
    (h.set_wusable u).watch_vec = h.watch_vec ∧ (h.set_wusable u).watch_stk = h.watch_stk ∧
      (h.set_wusable u).wsort = h.wsort := by rcases h with ⟨⟨⟩⟩; exact ⟨rfl, rfl, rfl⟩
private theorem pw_to_arrSet {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals}
    {wv ws wso : List (BitVec 32)} {w u : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (heq : pushWatchHdr h w u = h')
    (hm : PushFullMem hp h' wv ws wso R m) :
    (Eq ((pushWatchHdr h w u).At hp) ⋆ ArrSet (pushWatchHdr h w u) watchPushArrs
      (wpSet vs wv ws wso) ⋆ R) m := by
  rw [heq, arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]; simp only [sep_assoc]
  simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort]; exact hm
private theorem watchOff_elem_toNat {wv : List (BitVec 32)} {i : Nat} (hi : 2 * i < wv.length) :
    (wv[2 * i]'hi).toNat = watchOff wv i := by
  unfold watchOff; rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem watchSize_elem_toNat {wv : List (BitVec 32)} {i : Nat}
    (hi : 2 * i + 1 < wv.length) : (wv[2 * i + 1]'hi).toNat = watchSize wv i := by
  unfold watchSize; rw [List.getElem?_eq_getElem hi, Option.getD_some]

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {h : FullHdr}
  {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem pw_zext {x : BitVec 32} {k : K1 [.bool] i64}
    (hk : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) hk
private theorem pw_trunc {x : BitVec 64} {k : K1 [.bool] i32}
    (hk : wp Γ Q X (k (x.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (.var x, ())) k) m := head_wp_trunc rfl (by decide) hk
private theorem pw_add {n : Nat} {x y : BitVec n} {k : K1 [.bool] (.bits n)}
    (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .var y, ())) k) m := head_wp_add rfl rfl hk
private theorem pw_addi {n : Nat} {x y : BitVec n} {k : K1 [.bool] (.bits n)}
    (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .imm y, ())) k) m := head_wp_add rfl rfl hk
private theorem pw_sub {n : Nat} {x y : BitVec n} {k : K1 [.bool] (.bits n)}
    (hk : wp Γ Q X (k (x - y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (.var x, .var y, ())) k) m := head_wp_sub rfl rfl hk
private theorem pw_shl1 {x : BitVec 64} {k : K1 [.bool] i64}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk

private theorem pw_ld_hdr {val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : PushFullMem hp h wvec wstk wsort R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem pw_st_hdr {h' : FullHdr} {v0 val : BitVec 64} {off : Nat}
    {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (harr : h'.watch_vec = h.watch_vec ∧ h'.watch_stk = h.watch_stk ∧ h'.wsort = h.wsort)
    (hm : PushFullMem hp h wvec wstk wsort R m)
    (hk : ∀ m', PushFullMem hp h' wvec wstk wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.var val) (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))) m := hm
  rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  unfold PushFullMem; rw [harr.1, harr.2.1, harr.2.2]
  show (bytes hp h'.toBytes ⋆ _) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem pw_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < wvec.length) (hm : PushFullMem hp h wvec wstk wsort R m)
    (hk : wp Γ Q X (k (wvec[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (pw_addr4 hn) hlt (pw_sep2 hm) hk

private theorem pw_idx4 {base idx : BitVec 64} {k : K1 [.bool] i64}
    (hk : wp Γ Q X (k (base + idx * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl hk
private theorem pw_st_wvec_ptr {idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < wvec.length)
    (hm : PushFullMem hp h wvec wstk wsort R m)
    (hk : ∀ m', PushFullMem hp h (wvec.set n v) wstk wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) (.var v) (.var (h.watch_vec + idx * 4#64)) k) m :=
  wp_store_array (t := i32) (by decide) (pw_addr4 hn) hlt (pw_sep2 hm)
    fun m' hm' => hk m' (pw_sep2 hm')

private theorem pw_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < wstk.length) (hm : PushFullMem hp h wvec wstk wsort R m)
    (hk : wp Γ Q X (k (wstk[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (pw_addr4 hn) hlt
      (by unfold PushFullMem at hm; rw [← sep_assoc] at hm; exact pw_sep2 hm) hk

private theorem pw_st_wstk {idx : BitVec 64} {n : Nat} {v : BitVec 32} {k : Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < wstk.length) (hm : PushFullMem hp h wvec wstk wsort R m)
    (hk : ∀ m', PushFullMem hp h wvec (wstk.set n v) wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
      .store (t := i32) (.var v) (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (pw_addr4 hn) hlt
      (by unfold PushFullMem at hm; rw [← sep_assoc] at hm; exact pw_sep2 hm)
      fun m' hm' => hk m' (by have h1 := pw_sep2 hm'; rw [sep_assoc] at h1; exact h1)

private theorem pw_jnz_eq {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl hb <| head_wp_jnz rfl (hT ∘ beq_iff_eq.mp) (hF ∘ beq_eq_false_iff_ne.mp)
private theorem pw_jnz_ne {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl hb <| head_wp_jnz rfl (hT ∘ bne_iff_ne.mp) (hF ∘ bne_eq_false_iff_eq.mp)
private theorem pw_jnz_ult {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem pw_jnz_ule {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem pw_jnz_ugt {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem pw_jnz_uge {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem pw_write_watch {pos : BitVec 64} {idx : Nat} {w0 w1 cnt : BitVec 32}
    {k : Expr Val Cont [.bool]} (hpos : pos.toNat = idx) (hlen : wstk.length = h.wcap.toNat)
    (hfit : idx + cnt.toNat ≤ h.wcap.toNat) (hwc32 : h.wcap.toNat < 2 ^ 32)
    (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2) (hm : PushFullMem hp h wvec wstk wsort R m)
    (hk : ∀ (wstk' : List (BitVec 32)) (m' : Mem 64), wstk'.length = h.wcap.toNat →
      (∀ i, i < idx ∨ idx + cnt.toNat ≤ i → wstk'[i]? = wstk[i]?) →
      wstk'[idx]? = some w0 → (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) →
      PushFullMem hp h wvec wstk' wsort R m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var pos, .imm 4#64, ())) fun o =>
       .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
       .store (t := i32) (.var w0) (.var p.1)
         (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => k) Blocks.nil) fun J =>
          .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var (cnt.setWidth 64), .imm 2#64, ())) fun c =>
          .jnz (.var c.1)
            (.let_ (Op.mk (.add i64) (.var pos, .imm 1#64, ())) fun pos1 =>
             .let_ (Op.mk (.mul i64) (.var pos1.1, .imm 4#64, ())) fun o1 =>
             .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o1.1, ())) fun p1 =>
             .store (t := i32) (.var w1) (.var p1.1) (.jump J.1 ()))
            (.jump J.1 ()))) m := by
  have hc_pos : 1 ≤ cnt.toNat := hc12.elim (fun h1 => h1 ▸ Nat.le_refl 1) (fun h2 => h2 ▸ by decide)
  have hlt0 : idx < wstk.length :=
    hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self idx)
      (Nat.add_le_add_left hc_pos idx)) hfit
  refine pw_st_wstk hpos hlt0 hm fun m1 hm1 => ?_
  refine wp_join0
    (fun m' => ∃ wstk' : List (BitVec 32), wstk'.length = h.wcap.toNat ∧
      (∀ i, i < idx ∨ idx + cnt.toNat ≤ i → wstk'[i]? = wstk[i]?) ∧
      wstk'[idx]? = some w0 ∧ (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) ∧
      PushFullMem hp h wvec wstk' wsort R m')
    (fun _ m' ⟨wstk', hl', ho', ha0, ha1, hm'⟩ => by
      rw [Blocks.get_here]; exact hk wstk' m' hl' ho' ha0 ha1 hm') ?_
  intro J hJ
  refine pw_jnz_eq (vb := 2#64) rfl (fun hc2_bv => ?_) (fun hne2_bv => ?_)
  · have hc2 : cnt.toNat = 2 := (pw_z64 cnt).symm.trans (congrArg BitVec.toNat hc2_bv)
    have hfit2 : idx + 2 ≤ h.wcap.toNat := hc2 ▸ hfit
    have hlt1 : idx + 1 < (wstk.set idx w0).length := by
      rw [List.length_set, hlen]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx + 1)) hfit2
    have hpos1 : (pos + 1#64).toNat = idx + 1 := by
      rw [pw_add_toNat (by
        rw [hpos]; exact pw_lt32_64 (Nat.lt_trans (Nat.lt_of_lt_of_le
          (Nat.lt_succ_self (idx + 1)) hfit2) hwc32)), hpos]; rfl
    refine pw_addi <| pw_st_wstk hpos1 hlt1 hm1 fun m2 hm2 =>
      head_wp_jump rfl rfl <| hJ m2 ⟨(wstk.set idx w0).set (idx + 1) w1,
        by rw [List.length_set, List.length_set, hlen],
        fun i hi => by
          rw [hc2] at hi
          have hne1 : idx + 1 ≠ i := hi.elim
            (fun h1 => Nat.ne_of_gt (Nat.lt_trans h1 (Nat.lt_succ_self idx)))
            (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx + 1)) h2))
          have hne0 : idx ≠ i := hi.elim (fun h1 => Nat.ne_of_gt h1)
            (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le
              (Nat.lt_trans (Nat.lt_succ_self idx) (Nat.lt_succ_self (idx + 1))) h2))
          rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne0],
        by rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self idx)),
          List.getElem?_set_self hlt0],
        fun _ => List.getElem?_set_self hlt1, hm2⟩
  · have hc1 : cnt.toNat = 1 := pw_cnt_eq1_of_ne2 hc12 hne2_bv
    refine head_wp_jump rfl rfl <| hJ m1 ⟨wstk.set idx w0, by rw [List.length_set, hlen],
      fun i hi => by
        rw [hc1] at hi
        exact List.getElem?_set_ne (hi.elim (fun h1 => Nat.ne_of_gt h1)
          (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) h2))),
      List.getElem?_set_self hlt0, fun h2 => absurd (hc1.symm.trans h2) (by decide), hm1⟩

end HeadKit

/-! ## 1. Main WP Soundness Theorem -/

private theorem push_impl_bounds_fail {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]} {m : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q) (hb0 : WatchHdrBounds h0)
    (hl0 : ArrLensOk h0 watchPushArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hwhy : 2 * h0.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2))
    (hm : PushFullMem hp h0 vs0.watch_vec vs0.watch_stk vs0.wsort R m) : Q (false, ()) m :=
  wpush_fail_post hQ vs0.watch_vec vs0.watch_stk vs0.wsort h0.wlen h0.wusable
    (by rw [pushWatchHdr_self]; exact hb0) (by rw [pushWatchHdr_self]; exact hl0)
    (by rw [pushWatchHdr_self]; exact hlay0) (watchPresAll_refl _ _ _)
    (hwhy.elim Or.inl (Or.inr ∘ Or.inl)) (pw_to_arrSet (pushWatchHdr_self h0) hm)

/-- FrameCalc WP soundness proof for `kissat_push_watch_impl`. -/
public theorem kissat_push_watch_impl_wp (Γ : Env)
    (hSlow : Γ.Has "kissat_push_watch_slow" pushWatchSlowSpec) :
    ∀ a m Q X, pushWatchImplSpec a m Q X → Func.wp Γ kissat_push_watch_impl_body a m Q X := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h0, vs0, R, hb0, hl0, hlay0, hw0, hw1, hm0, hQ⟩
  rw [arrSet_watchPushArrs_unfold] at hm0
  dsimp only [FullHdr.At] at hm0; simp only [sep_assoc] at hm0
  have hmem0 : PushFullMem hp h0 vs0.watch_vec vs0.watch_stk vs0.wsort R m := hm0
  have hmv_lt32 := wt_watchHdrBounds_max_vars_lt32 hb0
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb0
  have hwv_len0 := wt_arrLensOk_watch_vec hl0; have hst_len0 := wt_arrLensOk_watch_stk hl0
  have hso_len0 := wt_arrLensOk_wsort hl0
  have hcv_le := hb0.cur_vars_le; have hwl_le := hb0.wlen_le
  have hsh_cv : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
    pw_shl1_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le) hmv_lt32)
      (by decide))
  show wp Γ Q X (@kissat_push_watch_impl_body Val Cont (hp, lit, w0, w1, cnt, ())) m
  dsimp only [kissat_push_watch_impl_body, Prod.fst, Prod.snd]
  refine pw_zext <| pw_ld_hdr (by decide) h0.slice_cur_vars hmem0 <| pw_shl1 <|
    pw_jnz_uge (vb := h0.cur_vars <<< (1 : Nat)) rfl (fun hge => ?_) (fun hlt_bv => ?_)
  · refine head_wp_ret rfl <| push_impl_bounds_fail hQ hb0 hl0 hlay0
      (Or.inl (by rw [pw_z64, hsh_cv] at hge; exact hge)) hmem0
  · have hlit : lit.toNat < 2 * h0.cur_vars.toNat := by rw [pw_z64, hsh_cv] at hlt_bv; exact hlt_bv
    have hpos_off0 := hlay0.pos_off lit.toNat hlit
    refine wp_join0 (fun m' => m = m' ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2)) ?_ ?_
    · rintro _ _ ⟨rfl, hc12⟩; rw [Blocks.get_here]
      refine pw_zext <| pw_ld_hdr (by decide) h0.slice_wlen hmem0 <|
        pw_ld_hdr (by decide) h0.slice_wcap hmem0 ?_
      refine wp_join0 (fun m1 => m = m1) (fun _ _ hm1 => by
        subst hm1; rw [Blocks.get_here]
        refine pw_trunc <| head_wp_call_ret (vs := (hp, lit, w0, w1, cnt, ()))
          (by simp only [vals, Arg.val, pw_tr32_z64]) rfl ?_
        apply hSlow; refine ⟨h0, vs0, R, hb0, hl0, hlay0, hw0, hw1, ?_, hQ⟩
        rw [arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]; simp only [sep_assoc]
        exact hmem0) ?_
      intro JF hJF
      refine pw_jnz_ne (vb := 0#64) rfl (fun hwl_ne0 => ?_)
        (fun _ => head_wp_jump rfl rfl (hJF _ rfl))
      have hw1_pos : 1 ≤ h0.wlen.toNat :=
        Nat.pos_of_ne_zero fun h => hwl_ne0 (BitVec.eq_of_toNat_eq h)
      have hst0 : WatchPushState h0 h0 vs0 vs0 :=
        ⟨rfl, rfl, hb0, hl0, hlay0, watchPresAll_refl _ _ _, hw1_pos⟩
      refine wp_join0 (fun m2 => m = m2) ?_ ?_
      · rintro _ _ rfl; rw [Blocks.get_here]
        have hbd1 : 2 * lit.toNat + 1 < vs0.watch_vec.length :=
          hwv_len0.symm ▸ pw_2l_lt_4mv hlit hcv_le
        have hbd0 : 2 * lit.toNat < vs0.watch_vec.length := Nat.lt_trans (Nat.lt_succ_self _) hbd1
        have h4mv64 : 4 * h0.max_vars.toNat < 2 ^ 64 := by
          have h1 := Nat.mul_lt_mul_of_pos_left hmv_lt32 (by decide : 0 < 2)
          rw [← Nat.mul_assoc] at h1; exact Nat.lt_trans h1 (by decide)
        have hl2_n : ((lit.setWidth 64) <<< (1 : Nat)).toNat = 2 * lit.toNat := by
          rw [pw_shl1_toNat (by rw [pw_z64]; exact Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _)
            (pw_2l_lt_4mv hlit hcv_le)) h4mv64), pw_z64]
        have hl2p1_n : ((lit.setWidth 64) <<< (1 : Nat) + 1#64).toNat = 2 * lit.toNat + 1 := by
          rw [pw_add_toNat (by rw [hl2_n]; exact Nat.lt_trans (pw_2l_lt_4mv hlit hcv_le) h4mv64),
            hl2_n]; rfl
        have hoff_0 := watchOff_elem_toNat hbd0; have hsz_0 := watchSize_elem_toNat hbd1
        refine pw_zext <| pw_shl1 <| pw_ld_hdr (by decide) h0.slice_watch_vec hmem0 <|
          pw_ld_hdr (by decide) h0.slice_watch_stk hmem0 <|
          pw_ld_wvec hl2_n hbd0 hmem0 <| pw_zext <| pw_addi <|
          pw_ld_wvec hl2p1_n hbd1 hmem0 <| pw_zext <| pw_add ?_
        let endBv : BitVec 64 := (vs0.watch_vec[2 * lit.toNat]'hbd0).setWidth 64 +
          (vs0.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64
        have hend_n : endBv.toNat =
            watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat := by
          rw [pw_add_toNat (by
            rw [pw_z64, pw_z64]; exact pw_sum32_lt64 (BitVec.isLt _) (BitVec.isLt _)),
            pw_z64, pw_z64, hoff_0, hsz_0]
        refine wp_join0 (fun m3 => m = m3) (fun _ _ hm3 => by
          subst hm3; rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJF _ rfl)) ?_
        intro Jbr hJbr
        refine pw_jnz_ugt (vb := 0#64) rfl (fun hend_pos => ?_) (fun hend_le0 => ?_)
        · have hend_gt0 : 0 < watchOff vs0.watch_vec lit.toNat +
              watchSize vs0.watch_vec lit.toNat := hend_n ▸ hend_pos
          have hoff1 : 1 ≤ watchOff vs0.watch_vec lit.toNat := by
            by_cases hsz_z : watchSize vs0.watch_vec lit.toNat = 0
            · rw [hsz_z, Nat.add_zero] at hend_gt0; exact hend_gt0
            · exact hpos_off0 (Nat.pos_of_ne_zero hsz_z)
          refine wp_join0 (fun m4 => m = m4) ?_ ?_
          · rintro _ _ rfl; rw [Blocks.get_here]
            refine pw_jnz_eq (vb := h0.wlen) rfl (fun hend_bv => ?_)
              (fun _ => head_wp_jump rfl rfl (hJbr _ rfl))
            refine pw_sub <| pw_jnz_ule (vb := h0.wcap - h0.wlen) rfl
              (fun hsub_le => ?_) (fun _ => head_wp_jump rfl rfl (hJbr _ rfl))
            have hfit : h0.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat := pw_fit_of_sub hwl_le hsub_le
            have hwl' : (h0.wlen + cnt.setWidth 64).toNat = h0.wlen.toNat + cnt.toNat := by
              rw [pw_add_toNat (by
                rw [pw_z64]; exact pw_lt32_64 (Nat.lt_of_le_of_lt hfit hwc_lt32)), pw_z64]
            refine pw_write_watch (congrArg BitVec.toNat hend_bv) hst_len0 hfit hwc_lt32 hc12 hmem0
              fun wstk' _ hlen' hout ha0 ha1 hm4 =>
              pw_addi <| pw_idx4 <| pw_trunc <| pw_trunc <| pw_add <|
              pw_st_wvec_ptr hl2p1_n hbd1 hm4 fun _ hm5 => pw_add <|
              pw_st_hdr (h' := h0.set_wlen (endBv + cnt.setWidth 64)) (by decide) h0.slice_wlen
                (h0.set_wlen_toBytes (endBv + cnt.setWidth 64))
                (pw_arrs_setWlen h0 (endBv + cnt.setWidth 64)) hm5 fun _ hm6 =>
              head_wp_ret rfl <| wpush_caseB_fin hQ hst0 hlit hc12 hw0 hw1 hoff1
                (hend_n.symm.trans (congrArg BitVec.toNat hend_bv)) hfit hwl' hlen' hso_len0
                (fun i hi => hout i (Or.inl hi)) ha0 ha1 (wu' := h0.wusable) _ rfl (by
                  have hend_eq : endBv = h0.wlen := hend_bv
                  rw [hend_eq, pw_sum_sz_cnt, hsz_0] at hm6
                  exact pw_to_arrSet (by rcases h0 with ⟨⟨⟩⟩; rfl) hm6)
          · intro JB hJB
            have hendc_n : (endBv + cnt.setWidth 64).toNat =
                watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat +
                  cnt.toNat := by
              rw [pw_add_toNat (by
                rw [hend_n, pw_z64]
                exact pw_sum3_lt64 (hoff_0 ▸ BitVec.isLt _) (hsz_0 ▸ BitVec.isLt _) cnt.isLt),
                hend_n, pw_z64]
            refine pw_add <| pw_jnz_ule (vb := h0.wlen) rfl (fun hend_le_bv => ?_)
              (fun _ => head_wp_jump rfl rfl (hJB _ rfl))
            have hend_le : watchOff vs0.watch_vec lit.toNat +
                watchSize vs0.watch_vec lit.toNat + cnt.toNat ≤ h0.wlen.toNat :=
              hendc_n ▸ hend_le_bv
            have hfit_c : watchOff vs0.watch_vec lit.toNat +
                watchSize vs0.watch_vec lit.toNat + cnt.toNat ≤ h0.wcap.toNat :=
              Nat.le_trans hend_le hwl_le
            have hc_pos : 1 ≤ cnt.toNat :=
              hc12.elim (fun h1 => h1 ▸ Nat.le_refl 1) (fun h2 => h2 ▸ by decide)
            have hend_lt_stk : watchOff vs0.watch_vec lit.toNat +
                watchSize vs0.watch_vec lit.toNat < vs0.watch_stk.length :=
              hst_len0.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                (Nat.add_le_add_left hc_pos _)) hfit_c
            refine pw_ld_wstk hend_n hend_lt_stk hmem0 <| pw_jnz_eq (vb := 0xFFFFFFFF#32) rfl
              (fun hs0_eq => ?_) (fun _ => head_wp_jump rfl rfl (hJB _ rfl))
            have hsent0 : vs0.watch_stk[watchOff vs0.watch_vec lit.toNat +
                watchSize vs0.watch_vec lit.toNat]? = some 0xFFFFFFFF#32 := by
              rw [List.getElem?_eq_getElem hend_lt_stk, hs0_eq]
            refine wp_join0 (fun m5 => m = m5 ∧ ∀ k < cnt.toNat,
              vs0.watch_stk[watchOff vs0.watch_vec lit.toNat +
                watchSize vs0.watch_vec lit.toNat + k]? = some 0xFFFFFFFF#32) ?_ ?_
            · rintro _ _ ⟨rfl, hsent⟩; rw [Blocks.get_here]
              refine pw_write_watch hend_n hst_len0 hfit_c hwc_lt32 hc12 hmem0
                fun wstk' _ hlen' hout ha0 ha1 hm6 =>
                pw_addi <| pw_idx4 <| pw_trunc <| pw_trunc <| pw_add <|
                pw_st_wvec_ptr hl2p1_n hbd1 hm6 fun m7 hm7 => ?_
              refine wp_join0 (fun m8 => ∃ wu' : BitVec 64,
                PushFullMem hp (h0.set_wusable wu')
                  (vs0.watch_vec.set (2 * lit.toNat + 1)
                    (((vs0.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64).setWidth 32 +
                      (cnt.setWidth 64).setWidth 32)) wstk' vs0.wsort R m8)
                (fun _ _ ⟨wu', hm8⟩ => by
                  rw [Blocks.get_here]
                  refine head_wp_ret rfl <| wpush_caseC_fin hQ hst0 hlit hc12 hw0 hw1 hoff1 hend_le
                    hsent hlen' hso_len0 hout ha0 ha1 (wu' := wu') _ rfl ?_
                  rw [pw_sum_sz_cnt, hsz_0] at hm8
                  exact pw_to_arrSet (by rcases h0 with ⟨⟨⟩⟩; rfl) hm8) ?_
              intro JWu hJWu
              refine pw_ld_hdr (by decide) h0.slice_wusable hm7 <|
                pw_jnz_uge (vb := cnt.setWidth 64) rfl (fun _ => ?_) (fun _ => ?_)
              · refine pw_ld_hdr (by decide) h0.slice_wusable hm7 <| pw_sub <|
                  pw_st_hdr (h' := h0.set_wusable (h0.wusable - cnt.setWidth 64)) (by decide)
                    h0.slice_wusable (h0.set_wusable_toBytes (h0.wusable - cnt.setWidth 64))
                    (pw_arrs_setWu h0 (h0.wusable - cnt.setWidth 64)) hm7 fun m8 hm8 =>
                  head_wp_jump rfl rfl <| hJWu m8 ⟨h0.wusable - cnt.setWidth 64, hm8⟩
              · refine head_wp_jump rfl rfl <| hJWu m7 ⟨h0.wusable, ?_⟩
                rw [show h0.set_wusable h0.wusable = h0 by cases h0; rfl]; exact hm7
            · intro JC hJC
              refine pw_jnz_eq (vb := 1#64) rfl (fun hc1_bv => ?_) (fun hne1_bv => ?_)
              · have hc1 : cnt.toNat = 1 := (pw_z64 cnt).symm.trans (congrArg BitVec.toNat hc1_bv)
                refine head_wp_jump rfl rfl <| hJC m ⟨rfl, fun k hk => ?_⟩
                rw [hc1] at hk; cases k with
                | zero => exact hsent0
                | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk))
              · have hc2 : cnt.toNat = 2 := pw_cnt_eq2_of_ne1 hc12 hne1_bv
                have hfit_c2 : watchOff vs0.watch_vec lit.toNat +
                    watchSize vs0.watch_vec lit.toNat + 2 ≤ h0.wcap.toNat := hc2 ▸ hfit_c
                have hend1_lt : watchOff vs0.watch_vec lit.toNat +
                    watchSize vs0.watch_vec lit.toNat + 1 < vs0.watch_stk.length :=
                  hst_len0.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hfit_c2
                have hend1_n : (endBv + 1#64).toNat =
                    watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat + 1 := by
                  rw [pw_add_toNat (by
                    rw [hend_n]; exact pw_lt32_64 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                      (Nat.le_trans hfit_c2 (Nat.le_of_lt hwc_lt32)))), hend_n]; rfl
                refine pw_addi <| pw_ld_wstk hend1_n hend1_lt hmem0 <|
                  pw_jnz_eq (vb := 0xFFFFFFFF#32) rfl (fun hs1_eq => ?_)
                    (fun _ => head_wp_jump rfl rfl (hJB _ rfl))
                refine head_wp_jump rfl rfl <| hJC m ⟨rfl, fun k hk => ?_⟩
                rw [hc2] at hk; cases k with
                | zero => exact hsent0
                | succ k' =>
                  cases k' with
                  | zero => rw [List.getElem?_eq_getElem hend1_lt, hs1_eq]
                  | succ _ => exact False.elim (Nat.not_lt_zero _
                      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
        · have hend0 : watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat = 0 :=
            Nat.eq_zero_of_le_zero (hend_n ▸ hend_le0)
          have hsz0 : watchSize vs0.watch_vec lit.toNat = 0 :=
            Nat.eq_zero_of_le_zero (hend0 ▸ Nat.le_add_left _ _)
          refine pw_sub <| pw_jnz_ule (vb := h0.wcap - h0.wlen) rfl (fun hsub_le => ?_)
            (fun _ => head_wp_jump rfl rfl (hJbr _ rfl))
          have hfit : h0.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat := pw_fit_of_sub hwl_le hsub_le
          have hwl32 : h0.wlen.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hwl_le hwc_lt32
          have hwl' : (h0.wlen + cnt.setWidth 64).toNat = h0.wlen.toNat + cnt.toNat := by
            rw [pw_add_toNat (by rw [pw_z64]; exact pw_lt32_64 (Nat.lt_of_le_of_lt hfit hwc_lt32)),
              pw_z64]
          refine pw_write_watch rfl hst_len0 hfit hwc_lt32 hc12 hmem0
            fun wstk' _ hlen' hout ha0 ha1 hm4 =>
            pw_idx4 <| pw_trunc <| pw_st_wvec_ptr hl2_n hbd0 hm4 fun _ hm5 =>
            pw_addi <| pw_idx4 <| pw_trunc <|
            pw_st_wvec_ptr hl2p1_n (List.length_set.symm ▸ hbd1) hm5 fun _ hm6 => pw_add <|
            pw_st_hdr (h' := h0.set_wlen (h0.wlen + cnt.setWidth 64)) (by decide) h0.slice_wlen
              (h0.set_wlen_toBytes (h0.wlen + cnt.setWidth 64))
              (pw_arrs_setWlen h0 (h0.wlen + cnt.setWidth 64)) hm6 fun _ hm7 =>
            head_wp_ret rfl <| wpush_caseA_fin hQ hst0 hlit hc12 hw0 hw1 (Or.inr hsz0) hfit hwl'
              hlen' hso_len0 (fun i hi => hout i (Or.inl hi)) ha0 ha1 (wu' := h0.wusable) _ rfl (by
                rw [show h0.wlen.setWidth 32 = BitVec.ofNat 32 h0.wlen.toNat from
                  BitVec.eq_of_toNat_eq (by rw [pw_tr32 hwl32, wt_bv32_ofNat hwl32]),
                  pw_tr32_z64] at hm7
                exact pw_to_arrSet (by rcases h0 with ⟨⟨⟩⟩; rfl) hm7)
      · intro Jfast hJfast
        refine wp_join0 (fun m2 => m = m2) (fun _ _ hm2 => by
          subst hm2; rw [Blocks.get_here]
          refine pw_ld_hdr (by decide) h0.slice_wusable hmem0 <| head_wp_mul rfl rfl <|
            head_wp_mul rfl rfl <| pw_jnz_ult rfl
            (fun _ => head_wp_jump rfl rfl (hJfast _ rfl))
            (fun _ => head_wp_jump rfl rfl (hJF _ rfl))) ?_
        intro Js2 hJs2
        refine pw_jnz_ule rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJs2 _ rfl))
        refine head_wp_mul rfl rfl <| head_wp_mul rfl rfl <| pw_jnz_ult rfl
          (fun _ => head_wp_jump rfl rfl (hJfast _ rfl))
          (fun _ => head_wp_jump rfl rfl (hJs2 _ rfl))
    · intro J0 hJ0
      refine pw_jnz_ne (vb := 1#32) rfl (fun hne1 => ?_)
        (fun heq1 => head_wp_jump rfl rfl (hJ0 m ⟨rfl, Or.inl (congrArg BitVec.toNat heq1)⟩))
      refine pw_jnz_ne (vb := 2#32) rfl (fun hne2 => ?_)
        (fun heq2 => head_wp_jump rfl rfl (hJ0 m ⟨rfl, Or.inr (congrArg BitVec.toNat heq2)⟩))
      exact head_wp_ret rfl <| push_impl_bounds_fail hQ hb0 hl0 hlay0
        (Or.inr ⟨fun h => hne1 (BitVec.eq_of_toNat_eq h), fun h => hne2 (BitVec.eq_of_toNat_eq h)⟩)
        hmem0

end LeanQbe.T.Examples.Kissat.Proofs.Watch
