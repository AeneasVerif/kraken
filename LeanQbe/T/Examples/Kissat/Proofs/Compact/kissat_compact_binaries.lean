/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsPhases
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof for `kissat_compact_binaries` (`Proofs.Compact.kissat_compact_binaries`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem cb_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h
private theorem cb_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat :=
  Common.bv32_setWidth64_toNat x
private theorem cb_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem cb_add1 {a b : BitVec 64} (h : a.toNat < b.toNat) :
    (a + 1#64).toNat = a.toNat + 1 :=
  cb_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt)
private theorem cb_sub1 {a b : BitVec 64} (h : a.toNat < b.toNat) :
    b.toNat - (a + 1#64).toNat < b.toNat - a.toNat :=
  Nat.sub_lt_sub_left h (cb_add1 h ▸ Nat.lt_succ_self _)
private theorem cb_shl1 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem cb_shr1 (x : BitVec 64) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem cb_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem cb_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]
private theorem cb_mx_lt {mx : Nat} (hmx : mx < 2 * dimacsBound) : 4 * mx + 4 < 2 ^ 64 := by
  unfold dimacsBound at hmx
  exact Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hmx (by decide)) 4)
    (by decide)
private theorem cb_4x_lt {x mx : Nat} (hx : x < mx) :
    4 * x < 4 * mx ∧ 4 * x + 1 < 4 * mx ∧ 4 * x + 2 < 4 * mx ∧ 4 * x + 3 < 4 * mx := by
  have h4 : 4 * x + 4 ≤ 4 * mx := Nat.mul_add 4 x 1 ▸ Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hx)
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h4,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h4,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h4,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h4⟩
private theorem cb_2l_lt {l mx : Nat} (hl : l < 2 * mx) : 2 * l < 4 * mx ∧ 2 * l + 1 < 4 * mx := by
  have h2 : 2 * l + 2 ≤ 4 * mx := by
    have := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ, ← Nat.mul_assoc] at this; exact this
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h2,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h2⟩
private theorem cb_4x_add {v : BitVec 64} {mx k : Nat} (hv : v.toNat < mx)
    (hmx : mx < 2 * dimacsBound) (hk : k < 4) :
    (v <<< (2 : Nat) + BitVec.ofNat 64 k).toNat = 4 * v.toNat + k := by
  have h4m := cb_mx_lt hmx; have h4v := cb_4x_lt hv
  have hsh : (v <<< (2 : Nat)).toNat = 4 * v.toNat :=
    bv64_shl2_toNat (Nat.lt_trans h4v.1 (Nat.lt_of_le_of_lt (Nat.le_add_right _ 4) h4m))
  have hk64 : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))]
  rw [cb_add64, hsh, hk64]
  rw [hsh, hk64]; exact Nat.lt_trans (Nat.add_lt_add_left hk _)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt h4v.1) 4) h4m)
private theorem cb_kl_mul_lt {mx wc : Nat} (hmx : mx < 2 * dimacsBound)
    (hwc : wc < 2 * dimacsBound) : 2 * mx * wc < 2 ^ 60 := by
  unfold dimacsBound at hmx hwc
  have h1 : 2 * mx ≤ 2 ^ 30 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt hmx)) (by decide)
  exact Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right wc h1) (Nat.mul_lt_mul_of_pos_left hwc (by decide)))
    (by decide)

private def CbMem (hp : BitVec 64) (h0 h : FullHdr) (vals : List (BitVec 8))
    (lvl ws1 wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h0.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ R) m
private theorem cb_hdr_iff (hp : BitVec 64) (h0 h : FullHdr) (vals : List (BitVec 8))
    (lvl ws1 wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) :
    CbMem hp h0 h vals lvl ws1 wvec wstk R =
    (Eq (h0.At hp) ⋆ (array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ R)) := by funext m; simp only [CbMem, sep_assoc]
private theorem cb_vals_iff (hp : BitVec 64) (h0 h : FullHdr) (vals : List (BitVec 8))
    (lvl ws1 wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) :
    CbMem hp h0 h vals lvl ws1 wvec wstk R =
    (array (t := i8) h.values vals ⋆ (Eq (h0.At hp) ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ R)) := by
  funext m; dsimp only [CbMem]
  rw [sep_comm (Eq (h0.At hp)) (array (t := i8) h.values vals)]; simp only [sep_assoc]
private theorem cb_lvl_iff (hp : BitVec 64) (h0 h : FullHdr) (vals : List (BitVec 8))
    (lvl ws1 wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) :
    CbMem hp h0 h vals lvl ws1 wvec wstk R =
    (array (t := i32) h.level lvl ⋆ (Eq (h0.At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ R)) := by
  funext m; dsimp only [CbMem]
  rw [sep_comm (Eq (h0.At hp) ⋆ array (t := i8) h.values vals) (array (t := i32) h.level lvl)]
  simp only [sep_assoc]
private theorem cb_ws1_iff (hp : BitVec 64) (h0 h : FullHdr) (vals : List (BitVec 8))
    (lvl ws1 wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) :
    CbMem hp h0 h vals lvl ws1 wvec wstk R =
    (array (t := i32) h.work_stk1 ws1 ⋆ (Eq (h0.At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ R)) := by
  funext m; dsimp only [CbMem]
  rw [sep_comm (Eq (h0.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl)
      (array (t := i32) h.work_stk1 ws1)]; simp only [sep_assoc]
private theorem cb_wvec_iff (hp : BitVec 64) (h0 h : FullHdr) (vals : List (BitVec 8))
    (lvl ws1 wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) :
    CbMem hp h0 h vals lvl ws1 wvec wstk R =
    (array (t := i32) h.watch_vec wvec ⋆ (Eq (h0.At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.watch_stk wstk ⋆ R)) := by
  funext m; dsimp only [CbMem]
  rw [sep_comm (Eq (h0.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.work_stk1 ws1) (array (t := i32) h.watch_vec wvec)]; simp only [sep_assoc]

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
variable {hp : BitVec 64} {h0 h : FullHdr} {vals : List (BitVec 8)}
variable {lvl ws1 wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop}

private theorem cb_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem cb_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem cb_hdr_ld_base {val : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem cb_hdr_st_base {h1 : FullHdr} {v0 v : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem cb_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : CbMem hp h0 h vals lvl ws1 wvec wstk R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl
    (cb_ld_l (cb_hdr_iff hp h0 h vals lvl ws1 wvec wstk R ▸ hm) (cb_hdr_ld_base hoff hs)) hk
private theorem cb_st_hdr {h1 : FullHdr} {off : Nat} {v0 v : BitVec 64} {k : Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hm : CbMem hp h0 h vals lvl ws1 wvec wstk R m)
    (hk : ∀ m', CbMem hp h1 h vals lvl ws1 wvec wstk R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.var v) (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_store rfl rfl
    (cb_st_l (cb_hdr_iff hp h0 h vals lvl ws1 wvec wstk R ▸ hm) (cb_hdr_st_base hoff hs hupd))
    fun m' hm' => hk m' ((cb_hdr_iff hp h1 h vals lvl ws1 wvec wstk R).symm ▸ hm')
private theorem cb_ld32 {base idx : BitVec 64} {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (cb_addr4 hn) hlt hm hk
private theorem cb_st32 {base idx : BitVec 64} {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat}
    {v : Arg Val i32} {k : Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (cb_addr4 hn) hlt hm hk
private theorem cb_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < wvec.length)
    (hm : CbMem hp h0 h vals lvl ws1 wvec wstk R m) (hk : wp Γ Q X (k (wvec[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  cb_ld32 hn hlt (cb_wvec_iff hp h0 h vals lvl ws1 wvec wstk R ▸ hm) hk
private theorem cb_st_wvec {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < wvec.length)
    (hm : CbMem hp h0 h vals lvl ws1 wvec wstk R m)
    (hk : ∀ m', CbMem hp h0 h vals lvl ws1 (wvec.set n v.val) wstk R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  cb_st32 hn hlt (cb_wvec_iff hp h0 h vals lvl ws1 wvec wstk R ▸ hm) fun m' hm' =>
    hk m' ((cb_wvec_iff hp h0 h vals lvl ws1 _ wstk R).symm ▸ hm')
private theorem cb_cp_wvec {dw sw k : BitVec 64} {dn sn : Nat} {k' : Expr Val Cont rs}
    (hd : (dw + k).toNat = dn) (hs : (sw + k).toNat = sn)
    (hdlt : dn < wvec.length) (hslt : sn < wvec.length)
    (hm : CbMem hp h0 h vals lvl ws1 wvec wstk R m)
    (hk : ∀ m', CbMem hp h0 h vals lvl ws1 (wvec.set dn (wvec[sn]'hslt)) wstk R m' →
      wp Γ Q X k' m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var dw, .imm k, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, .imm 4#64, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var p.1, ())) fun dst =>
      .let_ (Op.mk (.add i64) (.var sw, .imm k, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, .imm 4#64, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var p.1, ())) fun src =>
      .load i32 (.var src.1) fun ld => .store (t := i32) (.var ld) (.var dst.1) k') m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
  wp_load_array (t := i32) (by decide) (cb_addr4 hs) hslt
    (cb_wvec_iff hp h0 h vals lvl ws1 wvec wstk R ▸ hm) <|
  wp_store_array (t := i32) (by decide) (cb_addr4 hd) hdlt
    (cb_wvec_iff hp h0 h vals lvl ws1 wvec wstk R ▸ hm)
    fun m' hm' => hk m' ((cb_wvec_iff hp h0 h vals lvl ws1 _ wstk R).symm ▸ hm')
private theorem cb_ld_ws1 {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < ws1.length)
    (hm : CbMem hp h0 h vals lvl ws1 wvec wstk R m) (hk : wp Γ Q X (k (ws1[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.work_stk1, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  cb_ld32 hn hlt (cb_ws1_iff hp h0 h vals lvl ws1 wvec wstk R ▸ hm) hk
private theorem cb_ld_lvl {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < lvl.length)
    (hm : CbMem hp h0 h vals lvl ws1 wvec wstk R m) (hk : wp Γ Q X (k (lvl[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.level, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  cb_ld32 hn hlt (cb_lvl_iff hp h0 h vals lvl ws1 wvec wstk R ▸ hm) hk
private theorem cb_ld_vals {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < vals.length)
    (hm : CbMem hp h0 h vals lvl ws1 wvec wstk R m) (hk : wp Γ Q X (k (vals[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.values, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide) (cb_addr1 hn) hlt
    (cb_vals_iff hp h0 h vals lvl ws1 wvec wstk R ▸ hm) hk
private theorem cb_z32 {x : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) hk
private theorem cb_shl_sext {x : BitVec 64} {c : Nat} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : (BitVec.signExtend 64 (BitVec.ofNat 32 c)).toNat % 64 = c)
    (hk : wp Γ Q X (k (x <<< c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm (BitVec.ofNat 32 c), ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl hc hk
private theorem cb_lshr_sext {x : BitVec 64} {c : Nat} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : (BitVec.signExtend 64 (BitVec.ofNat 32 c)).toNat % 64 = c)
    (hk : wp Γ Q X (k (x >>> c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm (BitVec.ofNat 32 c), ())) fun s =>
      .let_ (Op.mk (.lshr i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl hc hk
private theorem cb_ult {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem cb_eqI {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))
private theorem cb_neI {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Classical.byContradiction (of_decide_eq_false hf)))
private theorem cb_neV {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Classical.byContradiction (of_decide_eq_false hf)))
end HeadKit

/-! ## 2. Canonical WP Proof for `kissat_compact_binaries` -/

/-- Canonical FrameCalc WP proof for `kissat_compact_binaries`. -/
public theorem kissat_compact_binaries_wp (Γ : Env) :
    ∀ a m Q X, compactBinsSpec a m Q X →
      Func.wp Γ kissat_compact_binaries_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨h, F_cur, inv, vals, lvl, ws1, wvec, wstk, R, hok, hbij, ⟨alen, ar, hwat⟩, hm, hQ⟩
  have hmx := hok.max_vars_lt; have hwc := hok.wcap_lt
  have hcv_eq := hok.cur_vars_eq; have hcv_le := hok.cur_vars_le
  have hncv_le := hok.ncv_le; have hwl_le := hok.wlen_le
  have hvals_len := hok.vals_len; have hlvl_len := hok.lvl_len
  have hws1_len := hok.ws1_len; have hwv_len := hok.wvec_len; have hws_len := hok.wstk_len
  have hov_le : old_cv.toNat ≤ h.max_vars.toNat := hcv_eq ▸ hcv_le
  have h4mx_lt : 4 * h.max_vars.toNat + 4 < 2 ^ 64 := cb_mx_lt hmx
  have h4mx_64 : 4 * h.max_vars.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 4) h4mx_lt
  have hkl_mul_lt : 2 * h.max_vars.toNat * h.wcap.toNat < 2 ^ 60 := cb_kl_mul_lt hmx hwc
  have hm0 : CbMem hp h h vals lvl ws1 wvec wstk R m := hm
  refine cb_func_wp rfl <| cb_shl_sext (c := 1) (by decide) <|
    cb_ld_hdr (by decide) h.slice_values hm0 <| cb_ld_hdr (by decide) h.slice_level hm0 <|
    cb_ld_hdr (by decide) h.slice_work_stk1 hm0 <| cb_ld_hdr (by decide) h.slice_watch_vec hm0 <|
    cb_ld_hdr (by decide) h.slice_watch_stk hm0 ?_
  let nlits : BitVec 64 := old_cv <<< (1 : Nat)
  have hnlits : nlits.toNat = 2 * old_cv.toNat :=
    cb_shl1 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hov_le)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right h.max_vars.toNat (by decide : 2 ≤ 4)) h4mx_64))
  -- Loop 1: filter and remap binary watches
  refine wp_loop_inv (ts := [i64, i64])
    (fun xs mL =>
      xs.2.1.toNat ≤ 2 * old_cv.toNat ∧ xs.1.toNat ≤ xs.2.1.toNat * h.wcap.toNat ∧
      ∃ (wvecL wstkL : List (BitVec 32)) (wuL : BitVec 64),
        wvecL.length = 4 * h.max_vars.toNat ∧ wstkL.length = h.wcap.toNat ∧
        WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL ∧
        (∀ ol < xs.2.1.toNat, CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol
          (watchOff wvecL ol) (watchSize wvecL ol)) ∧
        (∀ ol, xs.2.1.toNat ≤ ol → ol < 2 * old_cv.toNat →
          WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol
            (watchOff wvecL ol) (watchSize wvecL ol)) ∧
        CbMem hp (h.set_wusable wuL) h vals lvl ws1 wvecL wstkL R mL)
    (fun xs _ => 2 * old_cv.toNat - xs.2.1.toNat)
    (fun J1 hJ1 => head_wp_jump rfl rfl <| hJ1 (0#64, 0#64, ()) m
      ⟨Nat.zero_le _, Nat.zero_le _, wvec, wstk, h.wusable, hwv_len, hws_len, hwat.layout,
        fun _ hlt => absurd hlt (Nat.not_lt_zero _), fun ol _ hol => hwat.slices ol hol, hm0⟩)
    (fun J1 ⟨kept, l, ⟨⟩⟩ mL
        ⟨hl_le, hkept_le, wvecL, wstkL, wuL, hwvL, hwsL, hlayL, hpreL, hwatL, hmL⟩ hstep1 => by
      rw [Blocks.get_here]; dsimp only
      refine cb_ult (fun hl_lt0 => ?_) (fun hl_ge0 => ?_)
      · have hl_lt : l.toNat < 2 * old_cv.toNat := hnlits ▸ hl_lt0
        have hl_lt_2mx : l.toNat < 2 * h.max_vars.toNat :=
          Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hov_le)
        have h2l_bds := cb_2l_lt hl_lt_2mx
        have h2l_lt_wv : 2 * l.toNat < wvecL.length := hwvL.symm ▸ h2l_bds.1
        have h2l1_lt_wv : 2 * l.toNat + 1 < wvecL.length := hwvL.symm ▸ h2l_bds.2
        have h2l_eq : (l <<< (1 : Nat)).toNat = 2 * l.toNat :=
          cb_shl1 (Nat.lt_trans h2l_bds.1 h4mx_64)
        have h2l1_eq : (l <<< (1 : Nat) + 1#64).toNat = 2 * l.toNat + 1 := by
          rw [cb_add64, h2l_eq]; rfl
          rw [h2l_eq]; exact Nat.lt_trans h2l_bds.2 h4mx_64
        have hl1_eq : (l + 1#64).toNat = l.toNat + 1 := cb_add1 hl_lt0
        let off0 := watchOff wvecL l.toNat; let sz0 := watchSize wvecL l.toNat
        have hoff_eq : (wvecL[2 * l.toNat]'h2l_lt_wv).toNat = off0 := by
          dsimp only [off0, watchOff]; rw [List.getElem?_eq_getElem h2l_lt_wv, Option.getD_some]
        have hsz_eq : (wvecL[2 * l.toNat + 1]'h2l1_lt_wv).toNat = sz0 := by
          dsimp only [sz0, watchSize]; rw [List.getElem?_eq_getElem h2l1_lt_wv, Option.getD_some]
        have hbd_l := hlayL.bounds l.toNat hl_lt
        have hslice_l := hwatL l.toNat (Nat.le_refl _) hl_lt
        refine cb_shl_sext (c := 1) (by decide) <| cb_ld_wvec h2l_eq h2l_lt_wv hmL <| cb_z32 <|
          cb_shl_sext (c := 1) (by decide) <| head_wp_add rfl rfl <|
          cb_ld_wvec h2l1_eq h2l1_lt_wv hmL <| cb_z32 <| cb_eqI (fun hsz_z => ?_) (fun hsz_nz => ?_)
        · have hsz0_zero : sz0 = 0 := by
            have := congrArg BitVec.toNat hsz_z; rw [cb_z64, hsz_eq] at this; exact this
          let wvec' := wvecL.set (2 * l.toNat) 0#32
          obtain ⟨_, hsz'_l, hne_eq, hlay'⟩ :=
            compactBins_zero_slice_layout hwvL hov_le hl_lt hsz0_zero hlayL
          refine cb_shl_sext (c := 1) (by decide) <|
            cb_st_wvec h2l_eq h2l_lt_wv hmL fun m' hm' => head_wp_add rfl rfl <|
            head_wp_jump rfl rfl <| hstep1 (kept, l + 1#64, ()) m' (hnlits ▸ cb_sub1 hl_lt0)
              ⟨hl1_eq ▸ Nat.succ_le_of_lt hl_lt,
               by rw [hl1_eq, Nat.add_mul, Nat.one_mul]
                  exact Nat.le_trans hkept_le (Nat.le_add_right _ _),
               wvec', wstkL, wuL, by rw [List.length_set, hwvL], hwsL, hlay',
               fun ol hol => ?_, fun ol hlo hol => ?_, hm'⟩
          · rw [hl1_eq] at hol
            by_cases hol_eq : ol = l.toNat
            · subst hol_eq; rw [hsz'_l]; exact .empty
            · obtain ⟨ho, hs⟩ := hne_eq ol hol_eq; rw [ho, hs]
              exact compactPreBinSliceOk_relocate (fun _ _ => rfl)
                (hpreL ol (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hol) hol_eq))
          · rw [hl1_eq] at hlo
            obtain ⟨ho, hs⟩ := hne_eq ol (Nat.ne_of_gt (Nat.lt_of_succ_le hlo)); rw [ho, hs]
            exact compact_watchSliceOk_relocate (fun _ _ => rfl)
              (hwatL ol (Nat.le_of_succ_le hlo) hol)
        · have hsz_pos : 0 < sz0 := Nat.pos_of_ne_zero fun hz =>
            hsz_nz (BitVec.eq_of_toNat_eq (by rw [cb_z64, hsz_eq, hz]; rfl))
          have hdiv_lt : l.toNat / 2 < h.max_vars.toNat := Nat.div_lt_of_lt_mul hl_lt_2mx
          have hdiv_ws1 : l.toNat / 2 < ws1.length :=
            Nat.lt_of_lt_of_le hdiv_lt (hws1_len.symm ▸ Nat.le_mul_of_pos_left _ (by decide))
          refine wp_join_group (ts := [.bool]) (fun _ mK => mL = mK)
            (fun _ ⟨keep_l, ⟨⟩⟩ mK hm_eq => by
              subst mK; rw [Blocks.get_here]; dsimp only
              refine head_wp_add rfl rfl ?_
              have hoff64 : ((wvecL[2 * l.toNat]'h2l_lt_wv).setWidth 64).toNat = off0 :=
                (cb_z64 _).trans hoff_eq
              have hsz64 : ((wvecL[2 * l.toNat + 1]'h2l1_lt_wv).setWidth 64).toNat = sz0 :=
                (cb_z64 _).trans hsz_eq
              have hend64 : ((wvecL[2 * l.toNat]'h2l_lt_wv).setWidth 64 +
                  (wvecL[2 * l.toNat + 1]'h2l1_lt_wv).setWidth 64).toNat = off0 + sz0 := by
                rw [cb_add64, hoff64, hsz64]; rw [hoff64, hsz64]
                exact Nat.lt_of_le_of_lt (Nat.le_trans hbd_l hwl_le)
                  (Nat.lt_trans hwc (by unfold dimacsBound; decide))
              exact kissat_compact_binaries_ploop rfl rfl hcv_eq hcv_le hmx hwc hwl_le
                hvals_len hlvl_len hws1_len hwvL hwsL hkl_mul_lt hbij hlayL hl_lt hkept_le
                hoff64 hend64 hnlits hbd_l hsz_pos hslice_l hpreL hwatL hmL hstep1)
            (fun Jk hJk =>
              cb_lshr_sext (c := 1) (by decide) <| cb_ld_ws1 (cb_shr1 l) hdiv_ws1 hmL <|
              cb_neI
                (fun _ => cb_lshr_sext (c := 1) (by decide) <|
                  cb_ld_lvl (cb_shr1 l) (hlvl_len.symm ▸ hdiv_lt) hmL <| cb_eqI
                    (fun _ => cb_ld_vals rfl (hvals_len.symm ▸ hl_lt_2mx) hmL <|
                      head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
                      head_wp_sext rfl (by decide) <| cb_neV
                        (fun _ => head_wp_jump rfl rfl (hJk (false, ()) mL rfl))
                        (fun _ => head_wp_jump rfl rfl (hJk (true, ()) mL rfl)))
                    (fun _ => head_wp_jump rfl rfl (hJk (true, ()) mL rfl)))
                (fun _ => head_wp_jump rfl rfl (hJk (false, ()) mL rfl)))
      · have hl_eq : l.toNat = 2 * old_cv.toNat := Nat.le_antisymm hl_le (hnlits ▸ hl_ge0)
        rw [hl_eq] at hpreL
        refine cb_lshr_sext (c := 1) (by decide) <|
          cb_st_hdr (by decide) (h.set_wusable wuL).slice_num_binary
            (FullHdr.set_num_binary_toBytes _ _) hmL fun m0 hm0' => ?_
        let h1 := (h.set_wusable wuL).set_num_binary (kept >>> (1 : Nat))
        -- Loop 2: compact watch_vec entries
        refine wp_loop_inv (ts := [i64])
          (fun xs m2 =>
            xs.1.toNat ≤ old_cv.toNat ∧
            ∃ wvec2 : List (BitVec 32), wvec2.length = 4 * h.max_vars.toNat ∧
              (∀ w, xs.1.toNat ≤ w → w < old_cv.toNat → ∀ d < 4,
                wvec2[4 * w + d]? = wvecL[4 * w + d]?) ∧
              (∀ nv < ncv.toNat, ∀ ov, (inv[nv]?.getD 0#32).toNat = ov → ov < xs.1.toNat →
                ∀ d < 4, wvec2[4 * nv + d]? = wvecL[4 * ov + d]?) ∧
              CbMem hp h1 h vals lvl ws1 wvec2 wstkL R m2)
          (fun xs _ => old_cv.toNat - xs.1.toNat)
          (fun J2 hJ2 => head_wp_jump rfl rfl <| hJ2 (0#64, ()) m0
            ⟨Nat.zero_le _, wvecL, hwvL, fun _ _ _ _ _ => rfl,
              fun _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _), hm0'⟩)
          (fun J2 ⟨v, ⟨⟩⟩ m2 ⟨hv_le, wvec2, hwv2, hhi2, hmap2, hm2⟩ hstep2 => by
            rw [Blocks.get_here]; dsimp only
            refine cb_ult (fun hv_lt => ?_) (fun hv_ge => ?_)
            · have hv_mx : v.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hv_lt hov_le
              have hv_ws1 : v.toNat < ws1.length :=
                Nat.lt_of_lt_of_le hv_mx (hws1_len.symm ▸ Nat.le_mul_of_pos_left _ (by decide))
              have hv1_eq : (v + 1#64).toNat = v.toNat + 1 := cb_add1 hv_lt
              refine cb_ld_ws1 rfl hv_ws1 hm2 <| wp_join0
                (fun m2' =>
                  ∃ wvec2' : List (BitVec 32), wvec2'.length = 4 * h.max_vars.toNat ∧
                    (∀ w, v.toNat + 1 ≤ w → w < old_cv.toNat → ∀ d < 4,
                      wvec2'[4 * w + d]? = wvecL[4 * w + d]?) ∧
                    (∀ nv < ncv.toNat, ∀ ov, (inv[nv]?.getD 0#32).toNat = ov → ov < v.toNat + 1 →
                      ∀ d < 4, wvec2'[4 * nv + d]? = wvecL[4 * ov + d]?) ∧
                    CbMem hp h1 h vals lvl ws1 wvec2' wstkL R m2')
                (fun _ m2' ⟨wvec2', hwv2', hhi2', hmap2', hm2'⟩ => by
                  rw [Blocks.get_here]
                  exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                    hstep2 (v + 1#64, ()) m2' (cb_sub1 hv_lt)
                      ⟨hv1_eq ▸ Nat.succ_le_of_lt hv_lt, wvec2', hwv2',
                       hv1_eq ▸ hhi2', hv1_eq ▸ hmap2', hm2'⟩)
                (fun Jv hJv => by
                  have h32 : old_cv.toNat < 2 ^ 32 := Nat.lt_trans hbij.old_cv_lt (by decide)
                  refine cb_neI (fun hneq_ff => ?_) (fun heq_ff => ?_)
                  · refine cb_z32 <| cb_neV (fun hne_v => ?_) (fun heq_v => ?_)
                    · rcases hbij.map_ok v.toNat hv_lt with hff | ⟨nv, hnv_lt, hnv_le, hm_v, hi_v⟩
                      · rw [List.getElem?_eq_getElem hv_ws1] at hff
                        exact absurd (Option.some.inj hff) hneq_ff
                      · have hnv_to : (ws1[v.toNat]'hv_ws1).toNat = nv := by
                          rw [List.getElem?_eq_getElem hv_ws1] at hm_v
                          have := congrArg BitVec.toNat (Option.some.inj hm_v)
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                            (Nat.lt_trans (Nat.lt_of_lt_of_le hnv_lt hncv_le) h32)] at this
                          exact this
                        have hnv_lt_v : nv < v.toNat := Nat.lt_of_le_of_ne hnv_le fun he =>
                          hne_v (BitVec.eq_of_toNat_eq (by rw [cb_z64, hnv_to, he]))
                        have hnv_mx : nv < h.max_vars.toNat := Nat.lt_trans hnv_lt_v hv_mx
                        have hs_nv : ((ws1[v.toNat]'hv_ws1).setWidth 64).toNat = nv :=
                          (cb_z64 _).trans hnv_to
                        have h4v := cb_4x_lt hv_mx; have h4nv := cb_4x_lt hnv_mx
                        have h4v0 : 4 * v.toNat < wvec2.length := hwv2.symm ▸ h4v.1
                        have h4v1 : 4 * v.toNat + 1 < wvec2.length := hwv2.symm ▸ h4v.2.1
                        have h4v2 : 4 * v.toNat + 2 < wvec2.length := hwv2.symm ▸ h4v.2.2.1
                        have h4v3 : 4 * v.toNat + 3 < wvec2.length := hwv2.symm ▸ h4v.2.2.2
                        have h4nv0 : 4 * nv < wvec2.length := hwv2.symm ▸ h4nv.1
                        have h4nv1 : 4 * nv + 1 < wvec2.length := hwv2.symm ▸ h4nv.2.1
                        have h4nv2 : 4 * nv + 2 < wvec2.length := hwv2.symm ▸ h4nv.2.2.1
                        have h4nv3 : 4 * nv + 3 < wvec2.length := hwv2.symm ▸ h4nv.2.2.2
                        have h4v_s0 := bv64_shl2_toNat (Nat.lt_trans h4v.1 h4mx_64)
                        have h4nv_s0 : (((ws1[v.toNat]'hv_ws1).setWidth 64) <<< (2 : Nat)).toNat =
                            4 * nv := by
                          rw [bv64_shl2_toNat, hs_nv]; rw [hs_nv]; exact Nat.lt_trans h4nv.1 h4mx_64
                        have hne_pair : ∀ d1 d2, d1 < 4 → d2 < 4 → 4 * nv + d1 ≠ 4 * v.toNat + d2 :=
                          fun d1 d2 hd1 _ h => Nat.not_lt.mpr (Nat.le_add_right _ d2) <| h ▸
                            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd1 _)
                              (Nat.mul_add 4 nv 1 ▸
                                Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hnv_lt_v))
                        obtain ⟨hwv2', hhi2', hmap2'⟩ := compactBins_loop2_step hbij hwv2 hv_lt
                          hov_le hncv_le hnv_lt hnv_lt_v hi_v hhi2 hmap2 h4v0 h4v1 h4v2 h4v3
                        refine cb_shl_sext (c := 2) (by decide) <| cb_z32 <|
                          cb_shl_sext (c := 2) (by decide) <| cb_ld_wvec h4v_s0 h4v0 hm2 <|
                          cb_st_wvec h4nv_s0 h4nv0 hm2 fun ma hma => ?_
                        let wa := wvec2.set (4 * nv) (wvec2[4 * v.toNat]'h4v0)
                        have hla : wa.length = wvec2.length := List.length_set
                        refine cb_cp_wvec
                          (hs_nv ▸ cb_4x_add (hs_nv.symm ▸ hnv_mx) hmx (by decide))
                          (cb_4x_add hv_mx hmx (by decide))
                          (hla.symm ▸ h4nv1) (hla.symm ▸ h4v1) hma fun mb hmb => ?_
                        let wb := wa.set (4 * nv + 1) (wa[4 * v.toNat + 1]'(hla.symm ▸ h4v1))
                        have hlb : wb.length = wvec2.length := by rw [List.length_set, hla]
                        refine cb_cp_wvec
                          (hs_nv ▸ cb_4x_add (hs_nv.symm ▸ hnv_mx) hmx (by decide))
                          (cb_4x_add hv_mx hmx (by decide))
                          (hlb.symm ▸ h4nv2) (hlb.symm ▸ h4v2) hmb fun mc hmc => ?_
                        let wc := wb.set (4 * nv + 2) (wb[4 * v.toNat + 2]'(hlb.symm ▸ h4v2))
                        have hlc : wc.length = wvec2.length := by rw [List.length_set, hlb]
                        refine cb_cp_wvec
                          (hs_nv ▸ cb_4x_add (hs_nv.symm ▸ hnv_mx) hmx (by decide))
                          (cb_4x_add hv_mx hmx (by decide))
                          (hlc.symm ▸ h4nv3) (hlc.symm ▸ h4v3) hmc fun md hmd => ?_
                        have hw1 : wa[4 * v.toNat + 1]'(hla.symm ▸ h4v1) =
                            wvec2[4 * v.toNat + 1]'h4v1 := by
                          dsimp only [wa]
                          rw [List.getElem_set_ne
                            (Nat.add_zero _ ▸ hne_pair 0 1 (by decide) (by decide))]
                        have hw2 : wb[4 * v.toNat + 2]'(hlb.symm ▸ h4v2) =
                            wvec2[4 * v.toNat + 2]'h4v2 := by
                          dsimp only [wb, wa]
                          rw [List.getElem_set_ne (hne_pair 1 2 (by decide) (by decide)),
                            List.getElem_set_ne
                              (Nat.add_zero _ ▸ hne_pair 0 2 (by decide) (by decide))]
                        have hw3 : wc[4 * v.toNat + 3]'(hlc.symm ▸ h4v3) =
                            wvec2[4 * v.toNat + 3]'h4v3 := by
                          dsimp only [wc, wb, wa]
                          rw [List.getElem_set_ne (hne_pair 2 3 (by decide) (by decide)),
                            List.getElem_set_ne (hne_pair 1 3 (by decide) (by decide)),
                            List.getElem_set_ne
                              (Nat.add_zero _ ▸ hne_pair 0 3 (by decide) (by decide))]
                        change CbMem hp h1 h vals lvl ws1
                          (wc.set (4 * nv + 3) (wc[4 * v.toNat + 3]'(hlc.symm ▸ h4v3))) wstkL R md
                          at hmd
                        rw [hw3] at hmd; dsimp only [wc] at hmd; rw [hw2] at hmd
                        dsimp only [wb] at hmd; rw [hw1] at hmd; dsimp only [wa] at hmd
                        exact head_wp_jump rfl rfl <| hJv md ⟨_, hwv2', hhi2', hmap2', hmd⟩
                    · rcases hbij.map_ok v.toNat hv_lt with hff | ⟨nv, hnv_lt, _, hm_v, hi_v⟩
                      · rw [List.getElem?_eq_getElem hv_ws1] at hff
                        exact absurd (Option.some.inj hff) hneq_ff
                      · have hnv_eq_v : nv = v.toNat := by
                          rw [List.getElem?_eq_getElem hv_ws1] at hm_v
                          have h1 := congrArg BitVec.toNat (Option.some.inj hm_v)
                          have h2 := congrArg BitVec.toNat heq_v; rw [cb_z64] at h2
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                            (Nat.lt_trans (Nat.lt_of_lt_of_le hnv_lt hncv_le) h32)] at h1
                          exact h1.symm.trans h2
                        refine head_wp_jump rfl rfl <| hJv m2 ⟨wvec2, hwv2,
                          fun w hw1 hw2 d hd => hhi2 w (Nat.le_of_succ_le hw1) hw2 d hd,
                          fun nv' hnv' ov hov1 hov2 d hd => ?_, hm2⟩
                        by_cases heq : ov = v.toNat
                        · subst heq
                          have hnv_eq : nv' = nv := compactBijOk_inv_inj hbij hnv' hnv_lt (by
                            obtain ⟨ov', hov'_lt, _, hi', _⟩ := hbij.inv_ok nv' hnv'
                            rw [hi', Option.getD_some, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (Nat.lt_trans hov'_lt h32)] at hov1
                            rw [hi', hov1, hi_v])
                          rw [hnv_eq, hnv_eq_v]; exact hhi2 v.toNat (Nat.le_refl _) hv_lt d hd
                        · exact hmap2 nv' hnv' ov hov1
                            (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hov2) heq) d hd
                  · refine head_wp_jump rfl rfl <| hJv m2 ⟨wvec2, hwv2,
                      fun w hw1 hw2 d hd => hhi2 w (Nat.le_of_succ_le hw1) hw2 d hd,
                      fun nv' hnv' ov hov1 hov2 d hd => ?_, hm2⟩
                    by_cases heq : ov = v.toNat
                    · subst heq
                      obtain ⟨ov', hov'_lt, _, hi_v, hm_v⟩ := hbij.inv_ok nv' hnv'
                      rw [hi_v, Option.getD_some, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (Nat.lt_trans hov'_lt h32)] at hov1
                      rw [hov1, List.getElem?_eq_getElem hv_ws1, heq_ff] at hm_v
                      have hff_eq := congrArg BitVec.toNat (Option.some.inj hm_v)
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                        (Nat.lt_trans (Nat.lt_of_lt_of_le hnv' hncv_le) h32)] at hff_eq
                      exact absurd (Nat.lt_trans (Nat.lt_of_lt_of_le hnv' hncv_le) hbij.old_cv_lt)
                        (Nat.not_lt.mpr (hff_eq ▸ (by decide : 2147483647 ≤ (0xFFFFFFFF#32).toNat)))
                    · exact hmap2 nv' hnv' ov hov1
                        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hov2) heq) d hd)
            · have hv_eq : v.toNat = old_cv.toNat := Nat.le_antisymm hv_le hv_ge
              rw [hv_eq] at hmap2
              -- Loop 3: zero watch_vec entries [ncv, old_cv)
              refine wp_loop_inv (ts := [i64])
                (fun xs m3 =>
                  ncv.toNat ≤ xs.1.toNat ∧ xs.1.toNat ≤ old_cv.toNat ∧
                  ∃ wvec3 : List (BitVec 32), wvec3.length = 4 * h.max_vars.toNat ∧
                    (∀ w, ncv.toNat ≤ w → w < xs.1.toNat → ∀ d < 4, wvec3[4 * w + d]? = some 0#32) ∧
                    (∀ nv < ncv.toNat, ∀ d < 4, wvec3[4 * nv + d]? = wvec2[4 * nv + d]?) ∧
                    CbMem hp h1 h vals lvl ws1 wvec3 wstkL R m3)
                (fun xs _ => old_cv.toNat - xs.1.toNat)
                (fun J3 hJ3 => head_wp_jump rfl rfl <| hJ3 (ncv, ()) m2
                  ⟨Nat.le_refl _, hncv_le, wvec2, hwv2,
                    fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1),
                    fun _ _ _ _ => rfl, hm2⟩)
                (fun J3 ⟨v3, ⟨⟩⟩ m3 ⟨hv3_ge, hv3_le, wvec3, hwv3, hzero3, hpres3, hm3⟩ hstep3 => by
                  rw [Blocks.get_here]; dsimp only
                  refine cb_ult (fun hv3_lt => ?_) (fun hv3_ge_ov => ?_)
                  · have hv3_mx : v3.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hv3_lt hov_le
                    have hv3_1 : (v3 + 1#64).toNat = v3.toNat + 1 := cb_add1 hv3_lt
                    have h4v := cb_4x_lt hv3_mx
                    have h4v0 : 4 * v3.toNat < wvec3.length := hwv3.symm ▸ h4v.1
                    have h4v1 : 4 * v3.toNat + 1 < wvec3.length := hwv3.symm ▸ h4v.2.1
                    have h4v2 : 4 * v3.toNat + 2 < wvec3.length := hwv3.symm ▸ h4v.2.2.1
                    have h4v3 : 4 * v3.toNat + 3 < wvec3.length := hwv3.symm ▸ h4v.2.2.2
                    obtain ⟨hwv3', hzero3', hpres3'⟩ :=
                      compactBins_loop3_step hwv3 hv3_ge hv3_lt hov_le hzero3 hpres3
                    refine cb_shl_sext (c := 2) (by decide) <|
                      cb_st_wvec (bv64_shl2_toNat (Nat.lt_trans h4v.1 h4mx_64)) h4v0 hm3
                        fun ma hma =>
                      head_wp_add rfl rfl <| cb_st_wvec (cb_4x_add hv3_mx hmx (by decide))
                        (by rw [List.length_set]; exact h4v1) hma fun mb hmb =>
                      head_wp_add rfl rfl <| cb_st_wvec (cb_4x_add hv3_mx hmx (by decide))
                        (by rw [List.length_set, List.length_set]; exact h4v2) hmb fun mc hmc =>
                      head_wp_add rfl rfl <| cb_st_wvec (cb_4x_add hv3_mx hmx (by decide))
                        (by rw [List.length_set, List.length_set, List.length_set]; exact h4v3) hmc
                        fun m3' hm3' =>
                      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                        hstep3 (v3 + 1#64, ()) m3' (cb_sub1 hv3_lt)
                          ⟨hv3_1 ▸ Nat.le_succ_of_le hv3_ge, hv3_1 ▸ Nat.succ_le_of_lt hv3_lt,
                            _, hwv3', hv3_1 ▸ hzero3', hpres3', hm3'⟩
                  · have hv3_eq : v3.toNat = old_cv.toNat := Nat.le_antisymm hv3_le hv3_ge_ov
                    rw [hv3_eq] at hzero3
                    obtain ⟨hhi3, hmap3⟩ := compactBins_loop3_done hzero3 hpres3 hmap2
                    have hbin3 := compactBins_finalize hbij hlayL hhi3 hmap3 hpreL
                    exact head_wp_ret rfl <| hQ wuL (kept >>> (1 : Nat)) wvec3 wstkL m3
                      (hwv3.trans hwv_len.symm) (hwsL.trans hws_len.symm) hbin3 hm3)))

end LeanQbe.T.Examples.Kissat.Proofs.Compact
