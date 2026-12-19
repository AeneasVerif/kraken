/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Proof for `kissat_watch_large_clauses` (`Proofs.Collect.kissat_watch_large_clauses`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec`, `FullHdr`, Sep & `O(1)` Head-Step Micro-Kit -/

private theorem wl_dimacs_lt32 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem wl_dimacs_lt_half {n : Nat} (h : n < 2 * dimacsBound) : n < 0x80000000 :=
  Nat.lt_trans h (by decide)
private theorem wl_dimacs_lt64 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem wl_add_lt_add3 {p k sz : Nat} (hk : k < sz) : p + 3 + k < p + 3 + sz :=
  Nat.add_lt_add_left hk (p + 3)
private theorem wl_le_add3 {p sz : Nat} : p ≤ p + 3 + sz :=
  Nat.le_trans (Nat.le_add_right p 3) (Nat.le_add_right _ _)
private theorem wl_add_k_lt_add3 {p k sz : Nat} (hk : k < 3) : p + k < p + 3 + sz :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk p) (Nat.le_add_right _ _)
private theorem wl_add4_lt_add3 {p sz : Nat} (h3 : 3 ≤ sz) : p + 4 < p + 3 + sz :=
  Nat.add_assoc p 3 1 ▸ Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 3) h3) (p + 3)
private theorem wl_add_k_lt64 {p k cap : Nat} (hpk : p + k ≤ cap)
    (hcap : cap < 2 * dimacsBound) : p + k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hpk (wl_dimacs_lt64 hcap)
private theorem wl_lit_lt_2mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)
private theorem wl_lit_div2_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l / 2 < mv :=
  Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl) hcv
private theorem wl_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem wl_bv32_add1_toNat {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem wl_addr4 {base x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    base + x * 4#64 = base + BitVec.ofNat 64 (4 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hx, Nat.mul_comm])
private theorem wl_addr_add_k {base p : BitVec 64} {k : Nat} (h64 : p.toNat + k < 2 ^ 64) :
    base + (p + BitVec.ofNat 64 k) * 4#64 = base + BitVec.ofNat 64 (4 * (p.toNat + k)) :=
  wl_addr4 (Common.bv64_add_off_toNat k h64)
private theorem wl_addr_add3_u32 (base p : BitVec 64) (idx : BitVec 32) :
    base + (p + 3#64 + BitVec.setWidth 64 idx) * 4#64 =
      base + BitVec.ofNat 64 (4 * (p.toNat + 3 + idx.toNat)) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, Common.bv32_setWidth64_toNat,
      show (3#64 : BitVec 64).toNat = 3 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mod_add_mod, Nat.mul_comm, Nat.mul_mod_mod])
private theorem wl_addr8_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + BitVec.setWidth 64 idx = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [Common.bv32_setWidth64_toNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      bv64_ofNat_toNat (Nat.lt_trans idx.isLt (by decide))])

private theorem list_splice_self {α : Type _} (xs : List α) (off len : Nat) :
    xs.take off ++ (xs.drop off).take len ++ xs.drop (off + len) = xs := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

private theorem list_splice_overwrite {α : Type _} (xs ys1 ys2 : List α) (off len : Nat)
    (hlen : off + len ≤ xs.length) (hy1 : ys1.length = len) :
    let zs := xs.take off ++ ys1 ++ xs.drop (off + len)
    zs.take off ++ ys2 ++ zs.drop (off + len) = xs.take off ++ ys2 ++ xs.drop (off + len) := by
  intro zs
  have h1 : (xs.take off).length = off :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right off len) hlen)
  have h12 : (xs.take off ++ ys1).length = off + len := by rw [List.length_append, h1, hy1]
  rw [show zs.take off = xs.take off by dsimp only [zs]; rw [List.append_assoc, List.take_left' h1],
    show zs.drop (off + len) = xs.drop (off + len) by dsimp only [zs]; exact List.drop_left' h12]

private theorem list_splice_comm {α : Type _} (xs y1 y2 : List α) (o1 l1 o2 l2 : Nat)
    (h12 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ xs.length) (hy1 : y1.length = l1) :
    let z1 := xs.take o1 ++ y1 ++ xs.drop (o1 + l1)
    let z2 := xs.take o2 ++ y2 ++ xs.drop (o2 + l2)
    z1.take o2 ++ y2 ++ z1.drop (o2 + l2) = z2.take o1 ++ y1 ++ z2.drop (o1 + l1) := by
  intro z1 z2
  have ho2_le : o2 ≤ xs.length := Nat.le_trans (Nat.le_add_right o2 l2) h2
  have ho1_le : o1 ≤ o2 := Nat.le_trans (Nat.le_add_right o1 l1) h12
  have ht1 : (xs.take o1).length = o1 := List.length_take_of_le (Nat.le_trans ho1_le ho2_le)
  have ht1y1 : (xs.take o1 ++ y1).length = o1 + l1 := by rw [List.length_append, ht1, hy1]
  have ht2 : (xs.take o2).length = o2 := List.length_take_of_le ho2_le
  have h12' : o1 + l1 ≤ o2 + l2 := Nat.le_trans h12 (Nat.le_add_right o2 l2)
  rw [show z1.take o2 = xs.take o1 ++ y1 ++ (xs.drop (o1 + l1)).take (o2 - (o1 + l1)) by
      dsimp only [z1]; rw [List.take_append, List.take_of_length_le (ht1y1.symm ▸ h12), ht1y1],
    show z1.drop (o2 + l2) = xs.drop (o2 + l2) by
      dsimp only [z1]
      rw [List.drop_append, List.drop_of_length_le (ht1y1.symm ▸ h12'), List.nil_append,
        List.drop_drop, ht1y1, Nat.add_sub_of_le h12'],
    show z2.take o1 = xs.take o1 by
      dsimp only [z2]; rw [List.append_assoc, List.take_append_of_le_length (ht2.symm ▸ ho1_le),
        List.take_take, Nat.min_eq_left ho1_le],
    show z2.drop (o1 + l1) =
        (xs.drop (o1 + l1)).take (o2 - (o1 + l1)) ++ (y2 ++ xs.drop (o2 + l2)) by
      dsimp only [z2]; rw [List.append_assoc, List.drop_append_of_le_length (ht2.symm ▸ h12),
        List.drop_take],
    List.append_assoc, List.append_assoc, List.append_assoc]

private theorem wl_hdr_comm {f1 f2 : FullHdr → FullHdr} {o1 o2 : Nat} {v1 v2 : BitVec 64}
    (h12 : o1 + 8 ≤ o2) (h2 : o2 + 8 ≤ 1152)
    (hf1 : ∀ h0 : FullHdr, h0.toBytes.take o1 ++ Int.toBytes 8 v1.toInt ++
      h0.toBytes.drop (o1 + 8) = (f1 h0).toBytes)
    (hf2 : ∀ h0 : FullHdr, h0.toBytes.take o2 ++ Int.toBytes 8 v2.toInt ++
      h0.toBytes.drop (o2 + 8) = (f2 h0).toBytes) (h : FullHdr) : f2 (f1 h) = f1 (f2 h) :=
  FullHdr.toBytes_inj (by
    rw [← hf2, ← hf1, ← hf1, ← hf2]
    exact list_splice_comm h.toBytes _ _ o1 8 o2 8 h12
      ((FullHdr.toBytes_length h).symm ▸ h2) (Int.toBytes_length _ _))

private theorem wl_hdr_over {f : FullHdr → BitVec 64 → FullHdr} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hf : ∀ (h0 : FullHdr) v, h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++
      h0.toBytes.drop (off + 8) = (f h0 v).toBytes) (h : FullHdr) (v1 v2 : BitVec 64) :
    f (f h v1) v2 = f h v2 :=
  FullHdr.toBytes_inj (by
    rw [← hf, ← hf, ← hf]
    exact list_splice_overwrite h.toBytes _ _ off 8
      ((FullHdr.toBytes_length h).symm ▸ hoff) (Int.toBytes_length _ _))

private theorem wl_hdr_self (h : FullHdr) : pushWatchHdr h h.wlen h.wusable = h := by
  have h1 : h.set_wlen h.wlen = h := FullHdr.toBytes_inj (by
    rw [← FullHdr.set_wlen_toBytes, ← FullHdr.slice_wlen]; exact list_splice_self h.toBytes 56 8)
  have h2 : h.set_wusable h.wusable = h := FullHdr.toBytes_inj (by
    rw [← FullHdr.set_wusable_toBytes, ← FullHdr.slice_wusable]
    exact list_splice_self h.toBytes 464 8)
  rw [pushWatchHdr, h1, h2]

private theorem wl_set_oom_self (h : FullHdr) (wlen' wu' : BitVec 64) :
    ((h.set_oom h.oom).set_wlen wlen').set_wusable wu' = pushWatchHdr h wlen' wu' :=
  congrArg (fun x => pushWatchHdr x wlen' wu') <| FullHdr.toBytes_inj (by
    rw [← FullHdr.set_oom_toBytes, ← FullHdr.slice_oom]; exact list_splice_self h.toBytes 760 8)

private theorem wl_set_oom_comm (h : FullHdr) (oom' wlen' wu' : BitVec 64) :
    (pushWatchHdr h wlen' wu').set_oom oom' =
      ((h.set_oom oom').set_wlen wlen').set_wusable wu' := by
  rw [pushWatchHdr,
    wl_hdr_comm (by decide) (by decide) (fun h0 => h0.set_wusable_toBytes wu')
      (fun h0 => h0.set_oom_toBytes oom'),
    wl_hdr_comm (by decide) (by decide) (fun h0 => h0.set_wlen_toBytes wlen')
      (fun h0 => h0.set_oom_toBytes oom')]

private theorem wl_pushWatchHdr_comp (h : FullHdr) (w1 u1 w2 u2 : BitVec 64) :
    pushWatchHdr (pushWatchHdr h w1 u1) w2 u2 = pushWatchHdr h w2 u2 := by
  dsimp only [pushWatchHdr]
  rw [← wl_hdr_comm (by decide) (by decide) (fun h0 => h0.set_wlen_toBytes w2)
      (fun h0 => h0.set_wusable_toBytes u1),
    wl_hdr_over (by decide) FullHdr.set_wlen_toBytes,
    wl_hdr_over (by decide) FullHdr.set_wusable_toBytes]

section Sep
variable {P A B C D W1 W2 W3 R : Mem 64 → Prop} {m : Mem 64}
private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem sep_rot2 (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem sep_rot3 (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot2) h)
private theorem sep_unrot3 (h : (C ⋆ (A ⋆ (B ⋆ R))) m) : (A ⋆ (B ⋆ (C ⋆ R))) m :=
  sep_mono_r (fun _ => sep_rot2) (sep_rot2 h)
private theorem sep_rot4 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot3) h)
private theorem sep_unrot4 (h : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m :=
  sep_mono_r (fun _ => sep_unrot3) (sep_rot2 h)
private theorem wl_rank_call_mem (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (B ⋆ C ⋆ (A ⋆ R)) m :=
  sep_u1 (sep_mono_r (fun _ => sep_rot2) (sep_rot2 h))
private theorem sep_pack_push (h : (P ⋆ (A ⋆ (B ⋆ (C ⋆ (W1 ⋆ (W2 ⋆ (W3 ⋆ R))))))) m) :
    (P ⋆ (W1 ⋆ (W2 ⋆ W3)) ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m :=
  sep_u1 <| sep_mono_r (fun _ => sep_rot4) <|
    sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r fun _ x => by
      rw [sep_assoc W1, sep_assoc W2]; exact x))) h
private theorem sep_unpack_push (h : (P ⋆ (W1 ⋆ (W2 ⋆ W3)) ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m) :
    (P ⋆ (A ⋆ (B ⋆ (C ⋆ (W1 ⋆ (W2 ⋆ (W3 ⋆ R))))))) m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r fun _ x => by
    rw [← sep_assoc W2, ← sep_assoc W1]; exact x))) (sep_mono_r (fun _ => sep_unrot4) (sep_f1 h))
end Sep

private def WLMem (hp : BitVec 64) (h hL : FullHdr) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (lvl wvec wstk wsort : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
    (array (t := i32) h.level lvl ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R))))))

private def WLRankFrame (h hL : FullHdr) (hp : BitVec 64) (wvec wstk wsort : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))

private theorem wlMem_of_spec {hp : BitVec 64} {h hL : FullHdr} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m) :
    WLMem hp h hL ar vals lvl wvec wstk wsort R m := by
  simpa only [WLMem, sep_assoc] using hm

private theorem wlMem_to_spec {hp : BitVec 64} {h hL : FullHdr} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : WLMem hp h hL ar vals lvl wvec wstk wsort R m) :
    (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m := by
  simpa only [WLMem, sep_assoc] using hm

private theorem wlRank_box {h hL : FullHdr} {hp : BitVec 64} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : WLMem hp h hL ar vals lvl wvec wstk wsort R m) :
    (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ WLRankFrame h hL hp wvec wstk wsort R))) m :=
  sep_unrot4 hm

private theorem wlRank_unbox {h hL : FullHdr} {hp : BitVec 64} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ WLRankFrame h hL hp wvec wstk wsort R))) m) :
    WLMem hp h hL ar vals lvl wvec wstk wsort R m :=
  sep_rot4 hm

private noncomputable def wlWatchVs (wvec wstk wsort : List (BitVec 32)) : ArrVals :=
  ((ArrVals.empty.set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort

private theorem wl_watchPushArrs_set (h : FullHdr) (vs : ArrVals) (wv ws wt : List (BitVec 32)) :
    ArrSet h watchPushArrs (((vs.set .watch_vec wv).set .watch_stk ws).set .wsort wt) =
      (array (t := i32) h.watch_vec wv ⋆
        (array (t := i32) h.watch_stk ws ⋆ array (t := i32) h.wsort wt)) := by
  rw [watchPushArrs, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]; rfl

private theorem wl_arrLensOk_watchPush {h : FullHdr} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl wvec wstk wsort : List (BitVec 32)}
    (hok : WatchLargeOk h ar vals lvl wvec wstk wsort) :
    ArrLensOk h watchPushArrs (wlWatchVs wvec wstk wsort) := fun a ha => by
  rcases List.mem_cons.mp ha with rfl | ha; · exact hok.wvec_len
  rcases List.mem_cons.mp ha with rfl | ha; · exact hok.wstk_len
  rcases List.mem_cons.mp ha with rfl | ha; · exact hok.wsort_len
  exact absurd ha List.not_mem_nil

private theorem wl_func_wp_congr {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem wl_blocks_here {Γ : Env} {rs ts : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (b : Tup Val ts → Expr Val Cont rs) (bs : Blocks Val Cont rs sig) (xs : Tup Val ts)
    (h : wp Γ Q X (b xs) m) : wp Γ Q X (Blocks.get (.cons b bs) .here xs) m := h

private theorem wp_while_break_pure {Γ : Env} {rs brkTs lpTs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {outerBodies : Tup Cont [brkTs] → Blocks Val Cont rs [brkTs]}
    {innerBodies : Tup Cont [brkTs] → Tup Cont [lpTs] → Blocks Val Cont rs [lpTs]}
    {innerEntry : Tup Cont [brkTs] → Tup Cont [lpTs] → Expr Val Cont rs}
    {β α : Type _} (projBrk : β → Tup Val brkTs) (BrkPost : β → Prop)
    (projLp : α → Tup Val lpTs) (μ : α → Nat) (Inv : α → Prop)
    (hafter : ∀ (B : Cont brkTs) (bst : β), BrkPost bst →
      wp Γ Q X (Blocks.get (outerBodies (B, ())) .here (projBrk bst)) m)
    (hbody : ∀ (B : Cont brkTs) (L : Cont lpTs) (st : α),
      (∀ bst, BrkPost bst → B (projBrk bst) m) →
      (∀ st', μ st' < μ st → Inv st' → L (projLp st') m) →
      Inv st → wp Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here (projLp st)) m)
    (hentry : ∀ (B : Cont brkTs) (L : Cont lpTs),
      (∀ bst, BrkPost bst → B (projBrk bst) m) →
      (∀ st, Inv st → L (projLp st) m) →
      wp Γ Q X (innerEntry (B, ()) (L, ())) m) :
    wp Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m :=
  wp_while_break_state projBrk (fun bst m' => BrkPost bst ∧ m' = m)
    projLp μ (fun st m' => Inv st ∧ m' = m)
    (fun B bst _ h => h.2 ▸ hafter B bst h.1)
    (fun B L st _ hB hL h => h.2 ▸ hbody B L st
      (fun bst hb => hB bst m ⟨hb, rfl⟩) (fun st' hlt hi' => hL st' m hlt ⟨hi', rfl⟩) h.1)
    (fun B L hB hL => hentry B L
      (fun bst hb => hB bst m ⟨hb, rfl⟩) (fun st hi => hL st m ⟨hi, rfl⟩))

private noncomputable def wlLdArK (arPtr p : BitVec 64) (c : BitVec 64)
    (k : Val i32 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var p, .imm c, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var arPtr, .var p2.fst, ())) fun pa =>
  .load i32 (.var pa.fst) k

private noncomputable def wlLdAr3I (arPtr p : BitVec 64) (idx : BitVec 32)
    (k : Val i32 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var p, .imm 3, ())) fun p1 =>
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .var p2.fst, ())) fun p3 =>
  .let_ (Op.mk (.mul i64) (.var p3.fst, .imm 4, ())) fun p4 =>
  .let_ (Op.mk (.add i64) (.var arPtr, .var p4.fst, ())) fun pa =>
  .load i32 (.var pa.fst) k

private noncomputable def wlLdValSgn0 (valsPtr : BitVec 64) (l : BitVec 32) (o : CmpOp)
    (k : Tup Val [.bool] → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var l, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var valsPtr, .var p1.fst, ())) fun pa =>
  .load i8 (.var pa.fst) fun v =>
  .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun pz =>
  .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sv =>
  .let_ (Op.mk (.sext 8 32) (.var pz.fst, ())) fun sz =>
  .let_ (Op.mk (.cmp o i32 .bool rfl) (.var sv.fst, .var sz.fst, ())) k

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

private theorem wl_hdr_slice {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m) :
    (cell64 (hp + BitVec.ofNat 64 off) val ⋆ (bytes hp (h.toBytes.take off) ⋆
      bytes (hp + BitVec.ofNat 64 (off + 8)) (h.toBytes.drop (off + 8)) ⋆ R)) m := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact hm1

private theorem wl_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (wp_load_cell64 (wl_hdr_slice hoff hslice hm) hk)

private theorem wl_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m :=
  head_wp_add rfl rfl (wp_store_cell64 (wl_hdr_slice hoff hslice hm) fun m' hm' => hk m' <| by
    have hbl := FullHdr.toBytes_length h; show (bytes hp h'.toBytes ⋆ R) m'
    rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8
      (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide)), sep_assoc]; exact hm')

private theorem wl_ld32_add_k {R : Mem 64 → Prop} {base p : BitVec 64} {xs : List (BitVec 32)}
    {c : Nat} {k : Val i32 → Expr Val Cont []}
    (h64 : p.toNat + c < 2 ^ 64) (hlt : p.toNat + c < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[p.toNat + c]'hlt)) m) :
    wp Γ Q X (wlLdArK base p (BitVec.ofNat 64 c) k) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (wl_addr_add_k h64) hlt hm hk

private theorem wl_ld32_add3_u32 {R : Mem 64 → Prop} {base p : BitVec 64} {xs : List (BitVec 32)}
    {idx : BitVec 32} {k : Val i32 → Expr Val Cont []}
    (hlt : p.toNat + 3 + idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[p.toNat + 3 + idx.toNat]'hlt)) m) :
    wp Γ Q X (wlLdAr3I base p idx k) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (wl_addr_add3_u32 base p idx) hlt hm hk

private theorem wl_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : ¬ va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))

private theorem wl_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem wl_ld_val_sgn0_val {R : Mem 64 → Prop} {valsPtr : BitVec 64}
    {vals : List (BitVec 8)} {l : BitVec 32} {o : CmpOp}
    {k : Tup Val [.bool] → Expr Val Cont []}
    (hlt : l.toNat < vals.length) (hm : (array (t := i8) valsPtr vals ⋆ R) m)
    (hk : ∀ b : Bool, wp Γ Q X (k (b, ())) m) :
    wp Γ Q X (wlLdValSgn0 valsPtr l o k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (wl_addr8_u32 valsPtr l) hlt hm <|
    head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl (hk _)

private theorem wl_ld_val_sgn0_jnz {R : Mem 64 → Prop} {valsPtr : BitVec 64}
    {vals : List (BitVec 8)} {l : BitVec 32} {o : CmpOp} {e₁ e₂ : Expr Val Cont []}
    (hlt : l.toNat < vals.length) (hm : (array (t := i8) valsPtr vals ⋆ R) m)
    (h1 : wp Γ Q X e₁ m) (h2 : wp Γ Q X e₂ m) :
    wp Γ Q X (wlLdValSgn0 valsPtr l o fun c => .jnz (.var c.fst) e₁ e₂) m :=
  wl_ld_val_sgn0_val hlt hm fun _ => head_wp_jnz rfl (fun _ => h1) (fun _ => h2)

/-- Fused 3-load entry combinator so the outer `while` AST appears once, not 3x. -/
private theorem wl_entry_hdrs {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Expr Val Cont []} {e' : Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ R) m) (he : k h.arena h.values h.level = e') (hk : wp Γ Q X e' m) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var hp, .imm 112, ())) fun p1 => .load i64 (.var p1.fst) fun ar =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 64, ())) fun p2 => .load i64 (.var p2.fst) fun vl =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 80, ())) fun p3 => .load i64 (.var p3.fst) fun lv =>
      k ar vl lv) m :=
  wl_ld_hdr (by decide) (FullHdr.slice_arena h) hm <|
  wl_ld_hdr (by decide) (FullHdr.slice_values h) hm <|
  wl_ld_hdr (by decide) (FullHdr.slice_level h) hm (he.symm ▸ hk)

/-- Fused outer-loop prelude (`ar[p]`, `ar[p+2]`, `kissat_arena_next(h, (u32)p)`). -/
private theorem wl_outer_prep {h : FullHdr} {hp p wlenL wuL : BitVec 64} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Val i32 → Val i32 → Tup Val [i64] → Expr Val Cont []} {e' : Expr Val Cont []}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) (hok : ArenaOk (pushWatchHdr h wlenL wuL) ar)
    (hp_ar : p.toNat < ar.length) (hp2_64 : p.toNat + 2 < 2 ^ 64) (hp2_ar : p.toNat + 2 < ar.length)
    (hm : WLMem hp h (pushWatchHdr h wlenL wuL) ar vals lvl wvec wstk wsort R m)
    (he : k (ar[p.toNat]'hp_ar) (ar[p.toNat + 2]'hp2_ar)
      (((BitVec.ofNat 32 (arenaNextOff ar h.arena_len.toNat (p.setWidth 32).toNat)).setWidth 64),
        ()) = e')
    (hk : wp Γ Q X e' m) :
    wp Γ Q X (
      .let_ (Op.mk (.mul i64) (.var p, .imm 4, ())) fun m1 =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var m1.fst, ())) fun a1 =>
      .load i32 (.var a1.fst) fun hdr =>
      wlLdArK h.arena p 2 fun sz =>
      .let_ (Op.mk (.trunc 64 32) (.var p, ())) fun p32 =>
      .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next" (.var hp, .var p32.fst, ())
        fun r =>
      .let_ (Op.mk (.zext 32 64) (.var r.fst, ())) fun np =>
      k hdr sz np) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
  wp_load_array (t := i32) (by decide) (wl_addr4 rfl) hp_ar (sep_rot2 hm) <|
  wl_ld32_add_k (c := 2) hp2_64 hp2_ar (sep_rot2 hm) <|
  head_wp_trunc rfl (by decide) <|
  head_wp_call rfl (hNext _ m _ X ⟨pushWatchHdr h wlenL wuL, ar, _, hok, sep_u1 hm,
    head_wp_zext rfl (by decide) (he.symm ▸ hk)⟩)

/-- Fused 3-part `if ((hdr & PH_GARB) == 0 && sz >= 3 && p + 3 + sz <= h->arena_len)` guard. -/
private theorem wl_outer_guard_step {hL : FullHdr} {hp p : BitVec 64} {hdr sz : BitVec 32}
    {R : Mem 64 → Prop} {body skip : Expr Val Cont []} (hm : (Eq (hL.At hp) ⋆ R) m)
    (hBody : (hdr &&& 0x00080000#32) = 0#32 → 3 ≤ sz.toNat → wp Γ Q X body m)
    (hSkip : wp Γ Q X skip m) :
    wp Γ Q X (
      .let_ (Op.mk (.and i32) (.var hdr, .imm 524288, ())) fun p1 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p1.fst, .imm 0, ())) fun p2 =>
      .jnz (.var p2.fst)
        (.let_ (Op.mk (.cmp .uge i32 .bool rfl) (.var sz, .imm 3, ())) fun p3 =>
        .jnz (.var p3.fst)
          (.let_ (Op.mk (.add i64) (.var p, .imm 3, ())) fun p4 =>
          .let_ (Op.mk (.zext 32 64) (.var sz, ())) fun p5 =>
          .let_ (Op.mk (.add i64) (.var p4.fst, .var p5.fst, ())) fun p6 =>
          .let_ (Op.mk (.add i64) (.var hp, .imm 48, ())) fun p7 =>
          .load i64 (.var p7.fst) fun al =>
          .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var p6.fst, .var al, ())) fun p8 =>
          .jnz (.var p8.fst) body skip) skip) skip) m :=
  head_wp_and rfl rfl <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun hg =>
    head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun hsz3 =>
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        wl_ld_hdr (by decide) (FullHdr.slice_arena_len hL) hm <|
        wl_jnz_ule rfl rfl
          (fun _ => hBody (beq_iff_eq.mp hg) (of_decide_eq_true hsz3)) (fun _ => hSkip))
      (fun _ => hSkip))
    (fun _ => hSkip)

end HeadKit

/-! ## 1. Balanced Zero-`Exists` Invariants & Pure Preservation Lemmas -/

private theorem arenaPermEq_pres_nodup {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [hperm.1] at hr; obtain ⟨_, hgb, hp⟩ := hperm.2 r hr
  exact (hp.symm.map (· / 2)).nodup (hnd r hr (by rw [← hgb]; exact hng))

private def PushWatchPost (h : FullHdr) (wvec wstk : List (BitVec 32))
    (lit w0 w1 cnt : BitVec 32) (ok : Bool) (wlen' : BitVec 64)
    (wvec' wstk' wsort' : List (BitVec 32)) : Prop :=
  ((wlen'.toNat ≤ h.wcap.toNat ∧ wvec'.length = 4 * h.max_vars.toNat) ∧
   (wstk'.length = h.wcap.toNat ∧ wsort'.length = 2 * h.max_vars.toNat)) ∧
  ((WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' ∧
    (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat → watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)) ∧
   ((ok = true → (lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2)) ∧
      (watchSize wvec' lit.toNat = watchSize wvec lit.toNat + cnt.toNat ∧
        (∀ k < watchSize wvec lit.toNat,
          wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)) ∧
      (wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0 ∧ (cnt.toNat = 2 →
        wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some w1))) ∧
    (ok = false → lit.toNat < 2 * h.cur_vars.toNat →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)))

private def WLPostQ (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (ar0 : List (BitVec 32)) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (R : Mem 64 → Prop) (Q : Post []) : Prop :=
  ∀ (oom' wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
    let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
    WatchLargeOk h' ar' vals lvl wvec' wstk' wsort' →
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
    arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
    (h'.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' oom'
        h.cur_vars.toNat l (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) →
    ArenaPermEq h.arena_len.toNat ar0 ar' →
    WLMem hp h h' ar' vals lvl wvec' wstk' wsort' R m' → Q () m'

private def WLWatchInv (h : FullHdr) (ar wvec wstk : List (BitVec 32)) (p : Nat) : Prop :=
  (ArenaVarsNodup h.arena_len.toNat ar ∧ arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar)
  ∧ ((h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) ∧
    ∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l), pr.2.toNat < p)

private def WLBase (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (ar0 : List (BitVec 32)) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (R : Mem 64 → Prop) (q : Nat) (wlenE wuE : BitVec 64)
    (arE wvecE wstkE wsortE : List (BitVec 32)) (mE : Mem 64) : Prop :=
  ((WatchLargeOk (pushWatchHdr h wlenE wuE) arE vals lvl wvecE wstkE wsortE ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arE) ∧
   (WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenE.toNat arE wvecE wstkE ∧
    WLWatchInv (pushWatchHdr h wlenE wuE) arE wvecE wstkE q)) ∧
  (ArenaPermEq h.arena_len.toNat ar0 arE ∧
    WLMem hp h (pushWatchHdr h wlenE wuE) arE vals lvl wvecE wstkE wsortE R mE)

private def WLInv (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (ar0 : List (BitVec 32)) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (R : Mem 64 → Prop) (p wlen' wu' : BitVec 64)
    (ar' wvec' wstk' wsort' : List (BitVec 32)) (ml : Mem 64) : Prop :=
  WLBase F_cur hp h ar0 vals lvl R p.toNat wlen' wu' ar' wvec' wstk' wsort' ml ∧
  (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat)

private def WLOom (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (arS : List (BitVec 32)) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (R : Mem 64 → Prop) (wlenO wuO : BitVec 64) (wvecO wstkO wsortO : List (BitVec 32))
    (mO : Mem 64) : Prop :=
  (WatchLargeOk (pushWatchHdr h wlenO wuO) arS vals lvl wvecO wstkO wsortO ∧
   WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenO.toNat arS wvecO wstkO) ∧
  ((h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs arS h.arena_len.toNat) arS h.oom
        h.cur_vars.toNat l (arenaWatchLargePairs wstkO (watchOff wvecO l) (watchSize wvecO l))) ∧
   WLMem hp h (pushWatchHdr h wlenO wuO) arS vals lvl wvecO wstkO wsortO R mO)

private def WLRankPost (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (ar0 : List (BitVec 32)) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (R : Mem 64 → Prop) (wlenL wuL : BitVec 64) (wvecL wstkL wsortL : List (BitVec 32))
    (p sz0 : Nat) (arR : List (BitVec 32)) (mR : Mem 64) : Prop :=
  ((WatchLargeOk (pushWatchHdr h wlenL wuL) arR vals lvl wvecL wstkL wsortL ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arR) ∧
   (WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat arR wvecL wstkL ∧
    WLWatchInv (pushWatchHdr h wlenL wuL) arR wvecL wstkL p)) ∧
  ((ArenaPermEq h.arena_len.toNat ar0 arR ∧ p ∈ arenaClauseRefs arR h.arena_len.toNat) ∧
   ((arenaClauseSize arR p = sz0 ∧ arenaClauseGarb arR p = false) ∧
    (array (t := i32) h.arena arR ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆
        WLRankFrame h (pushWatchHdr h wlenL wuL) hp wvecL wstkL wsortL R))) mR))

private def WLPresRes (F_cur : List (List Nat)) (h : FullHdr) (vals : List (BitVec 8))
    (ar ar0 ar' lvl wvec wstk wsort : List (BitVec 32)) (p : Nat) : Prop :=
  ((WatchLargeOk h ar' vals lvl wvec wstk wsort ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar') ∧
   (WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec wstk ∧
    WLWatchInv h ar' wvec wstk p)) ∧
  ((ArenaPermEq h.arena_len.toNat ar0 ar' ∧ p ∈ arenaClauseRefs ar' h.arena_len.toNat) ∧
   (arenaClauseSize ar' p = arenaClauseSize ar p ∧
    arenaClauseGarb ar' p = arenaClauseGarb ar p))

private theorem wlBase_mono_q {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ar0 : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {R : Mem 64 → Prop} {q1 q2 : Nat} {wl wu : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)}
    {m : Mem 64} (hle : q1 ≤ q2)
    (hb : WLBase F_cur hp h ar0 vals lvl R q1 wl wu ar wvec wstk wsort m) :
    WLBase F_cur hp h ar0 vals lvl R q2 wl wu ar wvec wstk wsort m :=
  ⟨⟨hb.1.1, ⟨hb.1.2.1, ⟨hb.1.2.2.1, ⟨hb.1.2.2.2.1, fun l hl pr hm =>
    Nat.lt_of_lt_of_le (hb.1.2.2.2.2 l hl pr hm) hle⟩⟩⟩⟩, hb.2⟩

private theorem wlBase_to_postQ {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ar0 : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {R : Mem 64 → Prop} {Q : Post []} {wl wu : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)}
    {m : Mem 64}
    (hb : WLBase F_cur hp h ar0 vals lvl R h.arena_len.toNat wl wu ar wvec wstk wsort m)
    (hQ : WLPostQ F_cur hp h ar0 vals lvl R Q) : Q () m :=
  hQ h.oom wl wu ar wvec wstk wsort m (by rw [wl_set_oom_self]; exact hb.1.1.1) hb.1.1.2
    hb.1.2.2.1.2 hb.1.2.1 (fun hdm => hb.1.2.2.2.1 hdm) hb.2.1
    (by rw [wl_set_oom_self]; exact hb.2.2)

private theorem wl_watchesInv_of_refs {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar ar' wvec wstk : List (BitVec 32)}
    (hw : WatchesInv F_cur cv al wl ar wvec wstk)
    (href : arenaClauseRefs ar' al = arenaClauseRefs ar al) :
    WatchesInv F_cur cv al wl ar' wvec wstk := ⟨hw.layout, fun l hl =>
  watchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
    (fun r hr => href.symm ▸ hr) (fun _ _ => rfl) (hw.slices l hl)⟩

private theorem wl_ar_bd {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {ar lvl wvec wstk wsort : List (BitVec 32)} {p : Nat}
    (hok : WatchLargeOk h ar vals lvl wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat) :
    p + 3 + arenaClauseSize ar p ≤ ar.length :=
  hok.ar_len.symm ▸ Nat.le_trans (ha.refs_wf p hp).2.2.1
    (Nat.le_trans (ha.refs_wf p hp).2.2.2.1 hok.arena_len_le)

private theorem wl_refs_disj {F_cur : List (List Nat)} {cv al : Nat} {ar : List (BitVec 32)}
    {r p : Nat} (ha : ArenaClausesInv F_cur cv al ar)
    (hr : r ∈ arenaClauseRefs ar al) (hp : p ∈ arenaClauseRefs ar al) (hne : r ≠ p) :
    r + 3 + arenaClauseSize ar r ≤ p ∨ p + 3 + arenaClauseSize ar p ≤ r :=
  (Nat.lt_or_gt_of_ne hne).imp
    (fun h1 => Nat.le_trans (ha.refs_wf r hr).2.2.1 (arenaScanRefs_disjoint hr hp h1))
    (fun h2 => Nat.le_trans (ha.refs_wf p hp).2.2.1 (arenaScanRefs_disjoint hp hr h2))

private theorem wl_wat_pres_before_p {F_cur : List (List Nat)} {h : FullHdr}
    {ar ar' wvec wstk : List (BitVec 32)} {p : Nat}
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (href : arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat)
    (hpre : ∀ i < p, ar'[i]? = ar[i]?)
    (hwat : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hlt_p : ∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l), pr.2.toNat < p) :
    h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := fun hdm l hl =>
  let hw := hwat hdm l hl
  ⟨hw.1, fun pr hmem =>
    let hp_r := hw.2 pr hmem
    let hlt := hlt_p l hl pr hmem
    let hle : pr.2.toNat + 3 + arenaClauseSize ar pr.2.toNat ≤ p :=
      Nat.le_trans (ha.refs_wf _ hp_r.2.1).2.2.1 (arenaScanRefs_disjoint hp_r.2.1 hp hlt)
    let h4 : pr.2.toNat + 4 < p :=
      Nat.lt_of_lt_of_le (wl_add4_lt_add3 (ha.refs_wf _ hp_r.2.1).2.1) hle
    ⟨hp_r.1, href.symm ▸ hp_r.2.1, fun hoom hng => by
      rw [hpre _ (Nat.lt_trans (Nat.lt_succ_self _) h4), hpre _ h4]
      exact hp_r.2.2 hoom (by rwa [← hpre _ hlt])⟩⟩

private theorem wl_swap_pres {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {ar ar0 lvl wvec wstk wsort : List (BitVec 32)} {p a b : Nat}
    (hok : WatchLargeOk h ar vals lvl wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hwi : WLWatchInv h ar wvec wstk p) (hperm : ArenaPermEq h.arena_len.toNat ar0 ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (ha_lt : a < arenaClauseSize ar p) (hb_lt : b < arenaClauseSize ar p) :
    let pa := p + 3 + a; let pb := p + 3 + b
    let hbd := wl_ar_bd hok ha hp
    let ha_bd := Nat.lt_of_lt_of_le (wl_add_lt_add3 ha_lt) hbd
    let hb_bd := Nat.lt_of_lt_of_le (wl_add_lt_add3 hb_lt) hbd
    WLPresRes F_cur h vals ar ar0 ((ar.set pa (ar[pb]'hb_bd)).set pb (ar[pa]'ha_bd))
      lvl wvec wstk wsort p := by
  intro pa pb hbd ha_bd hb_bd
  let ar' := (ar.set pa (ar[pb]'hb_bd)).set pb (ar[pa]'ha_bd)
  have hlen' : ar'.length = ar.length := by rw [List.length_set, List.length_set]
  have hget_ne : ∀ {i}, pa ≠ i → pb ≠ i → ar'[i]? = ar[i]? := fun hna hnb => by
    dsimp only [ar']; rw [List.getElem?_set_ne hnb, List.getElem?_set_ne hna]
  have hp1_le : p + 1 ≤ p + 3 := Nat.add_le_add_left (by decide : 1 ≤ 3) p
  have hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]? := fun i hi =>
    hi.elim
      (fun h1 => hget_ne
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_trans hp1_le (Nat.le_add_right _ _))))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_trans hp1_le (Nat.le_add_right _ _)))))
      (fun h2 => hget_ne
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (wl_add_lt_add3 ha_lt) h2))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (wl_add_lt_add3 hb_lt) h2)))
  have h2 : ar'[p + 2]? = ar[p + 2]? := hget_ne
    (Nat.ne_of_gt (wl_add_k_lt_add3 (by decide : 2 < 3)))
    (Nat.ne_of_gt (wl_add_k_lt_add3 (by decide : 2 < 3)))
  have hsz_eq : arenaClauseSize ar' p = arenaClauseSize ar p := by unfold arenaClauseSize; rw [h2]
  have hp_perm : (arenaClauseLits ar' p).Perm (arenaClauseLits ar p) := by
    unfold arenaClauseLits; rw [hsz_eq]; exact swapClauseLits_perm ha_lt hb_lt hbd
  have hmod := modifyClauseBody_preserves_arena (hok.ar_len.symm ▸ hok.arena_len_le)
    hlen' ha hp hout h2 hp_perm
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' := by
    intro r hr hng; rw [hmod.2.1] at hr
    have hr_ne : ∀ k < 3, pa ≠ r + k ∧ pb ≠ r + k := fun k hk => by
      by_cases hrp : r = p
      · subst hrp; exact ⟨Nat.ne_of_gt (wl_add_k_lt_add3 hk), Nat.ne_of_gt (wl_add_k_lt_add3 hk)⟩
      · rcases wl_refs_disj ha hr hp hrp with h1 | h2'
        · have hlt := Nat.lt_of_lt_of_le (wl_add_k_lt_add3 hk) h1
          exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt wl_le_add3),
            Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt wl_le_add3)⟩
        · exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (wl_add_lt_add3 ha_lt)
              (Nat.le_trans h2' (Nat.le_add_right r k))),
            Nat.ne_of_lt (Nat.lt_of_lt_of_le (wl_add_lt_add3 hb_lt)
              (Nat.le_trans h2' (Nat.le_add_right r k)))⟩
    have h0' : ar'[r]? = ar[r]? :=
      Nat.add_zero r ▸ hget_ne (hr_ne 0 (by decide)).1 (hr_ne 0 (by decide)).2
    rw [hget_ne (hr_ne 1 (by decide)).1 (hr_ne 1 (by decide)).2,
      hget_ne (hr_ne 2 (by decide)).1 (hr_ne 2 (by decide)).2]
    exact hwi.1.2 r hr (by rwa [← h0'])
  exact ⟨⟨⟨{ hok with ar_len := hlen'.trans hok.ar_len }, hmod.1⟩,
    ⟨wl_watchesInv_of_refs hw hmod.2.1, ⟨⟨arenaPermEq_pres_nodup hmod.2 hwi.1.1, hsrch'⟩,
      ⟨wl_wat_pres_before_p ha hp hmod.2.1 (fun i hi => hout i (Or.inl (Nat.lt_succ_of_lt hi)))
        hwi.2.1 hwi.2.2, hwi.2.2⟩⟩⟩⟩,
    ⟨⟨arenaPermEq_trans hperm hmod.2, hmod.2.1.symm ▸ hp⟩, ⟨hsz_eq, (hmod.2.2 p hp).2.1⟩⟩⟩

private theorem wl_set_search_pres {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {ar ar0 lvl wvec wstk wsort : List (BitVec 32)} {p : Nat}
    (hok : WatchLargeOk h ar vals lvl wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hwi : WLWatchInv h ar wvec wstk p) (hperm : ArenaPermEq h.arena_len.toNat ar0 ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat) :
    WLPresRes F_cur h vals ar ar0 (ar.set (p + 1) 2#32) lvl wvec wstk wsort p := by
  let ar' := ar.set (p + 1) 2#32
  have hlen' : ar'.length = ar.length := List.length_set
  have hbd : p + 3 + arenaClauseSize ar p ≤ ar.length := wl_ar_bd hok ha hp
  have hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]? := fun i hi =>
    List.getElem?_set_ne (hi.elim Nat.ne_of_gt fun h2 =>
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (wl_add_k_lt_add3 (by decide : 1 < 3)) h2))
  have h2 : ar'[p + 2]? = ar[p + 2]? :=
    List.getElem?_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 2) p))
  have hsz_eq : arenaClauseSize ar' p = arenaClauseSize ar p := by unfold arenaClauseSize; rw [h2]
  have hbd' : p + 3 + arenaClauseSize ar' p ≤ ar'.length := by rw [hsz_eq, hlen']; exact hbd
  have hlits_eq : arenaClauseLits ar' p = arenaClauseLits ar p :=
    arenaClauseLits_eq_of_hold hbd hbd' hsz_eq fun _ _ =>
      List.getElem?_set_ne (Nat.ne_of_lt (wl_add_k_lt_add3 (by decide : 1 < 3)))
  have hmod := modifyClauseBody_preserves_arena (hok.ar_len.symm ▸ hok.arena_len_le)
    hlen' ha hp hout h2 (by rw [hlits_eq])
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' := by
    intro r hr hng; rw [hmod.2.1] at hr
    by_cases hrp : r = p
    · subst hrp
      have h1' : ar'[r + 1]? = some 2#32 :=
        List.getElem?_set_self (Nat.lt_of_lt_of_le (wl_add_k_lt_add3 (by decide : 1 < 3)) hbd)
      rw [h1', h2]; exact ⟨by decide, Nat.lt_of_lt_of_le (by decide : 2 < 3) (ha.refs_wf r hr).2.1⟩
    · have hr_ne : ∀ k < 3, p + 1 ≠ r + k := fun k hk => by
        rcases wl_refs_disj ha hr hp hrp with h1 | h2'
        · exact Nat.ne_of_gt (Nat.lt_trans (Nat.lt_of_lt_of_le (wl_add_k_lt_add3 hk) h1)
            (Nat.lt_succ_self p))
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (wl_add_k_lt_add3 (by decide : 1 < 3))
            (Nat.le_trans h2' (Nat.le_add_right r k)))
      have h0' : ar'[r]? = ar[r]? := List.getElem?_set_ne (Nat.add_zero r ▸ hr_ne 0 (by decide))
      rw [List.getElem?_set_ne (hr_ne 1 (by decide)), List.getElem?_set_ne (hr_ne 2 (by decide))]
      exact hwi.1.2 r hr (by rwa [← h0'])
  exact ⟨⟨⟨{ hok with ar_len := hlen'.trans hok.ar_len }, hmod.1⟩,
    ⟨wl_watchesInv_of_refs hw hmod.2.1, ⟨⟨arenaPermEq_pres_nodup hmod.2 hwi.1.1, hsrch'⟩,
      ⟨wl_wat_pres_before_p ha hp hmod.2.1 (fun i hi => hout i (Or.inl (Nat.lt_succ_of_lt hi)))
        hwi.2.1 hwi.2.2, hwi.2.2⟩⟩⟩⟩,
    ⟨⟨arenaPermEq_trans hperm hmod.2, hmod.2.1.symm ▸ hp⟩, ⟨hsz_eq, (hmod.2.2 p hp).2.1⟩⟩⟩

private theorem wl_watchPairs_of_push {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32} {ok : Bool} {p : Nat} (B : Nat → Nat)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hwat : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hlt_p : ∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l), pr.2.toNat < B l)
    (hBlit : B lit.toNat ≤ p)
    (hpost : PushWatchPost h wvec wstk lit w0 cref 2#32 ok wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32) (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat)
    (hcref_eq : cref.toNat = p) (hcref_mem : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hlit_slot : (ar[p + 3]?.getD 0#32).toNat = lit.toNat ∨
      (ar[p + 4]?.getD 0#32).toNat = lit.toNat) :
    (h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) ∧
    (∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l),
        pr.2.toNat < (if ok = true ∧ l = lit.toNat then p + 1 else B l)) := by
  have heq_other : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
        arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := fun l hl hne =>
    let ho := hpost.2.1.2 l hl hne; ho.1.symm ▸ arenaWatchLargePairs_congr_slice ho.2
  cases ok with
  | false =>
    have heq_all : ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
          arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := fun l hl => by
      by_cases hll : l = lit.toNat
      · subst hll; have hf := hpost.2.2.2 rfl hl
        rw [hf.1]; exact arenaWatchLargePairs_congr_slice hf.2
      · exact heq_other l hl hll
    refine ⟨fun hdm l hl => heq_all l hl ▸ hwat hdm l hl, fun l hl pr hmem => ?_⟩
    rw [heq_all l hl] at hmem
    rw [ite_eq_right (fun hc : false = true ∧ l = lit.toNat => Bool.false_ne_true hc.1)]
    exact hlt_p l hl pr hmem
  | true =>
    have ht := hpost.2.2.1 rfl
    have heq_lit : arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
        (watchSize wvec' lit.toNat) =
        arenaWatchLargePairs wstk (watchOff wvec lit.toNat) (watchSize wvec lit.toNat) ++
          [(w0, cref)] := by
      have hsl' := watchSliceOk_relocate ht.2.1.2 (hw.slices lit.toNat ht.1.1)
      rw [ht.2.1.1]
      change arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
          (watchSize wvec lit.toNat + 2) = _
      rw [arenaWatchLargePairs_append_pair hsl' ht.2.2.1 (ht.2.2.2 rfl) hw0_flag,
        arenaWatchLargePairs_congr_slice ht.2.1.2]
    refine ⟨fun hdm l hl => ?_, fun l hl pr hmem => ?_⟩
    · by_cases hll : l = lit.toNat
      · subst hll; rw [heq_lit]; have ho := hwat hdm lit.toNat ht.1.1
        refine ⟨?_, fun pr hmem => ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨ho.1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
          rw [List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy
          rcases List.mem_map.mp hx with ⟨pr0, hpr0, rfl⟩
          exact Nat.ne_of_lt (hcref_eq.symm ▸
            Nat.lt_of_lt_of_le (hlt_p lit.toNat ht.1.1 pr0 hpr0) hBlit)
        · rcases List.mem_append.mp hmem with hmem_o | hmem_n
          · exact ho.2 pr hmem_o
          · rw [List.mem_singleton] at hmem_n; subst hmem_n
            exact ⟨hw0_lt, hcref_eq.symm ▸ hcref_mem, fun _ _ => hcref_eq.symm ▸ hlit_slot⟩
      · rw [heq_other l hl hll]; exact hwat hdm l hl
    · by_cases hll : l = lit.toNat
      · subst hll; rw [heq_lit] at hmem; rw [ite_eq_left ⟨rfl, rfl⟩]
        rcases List.mem_append.mp hmem with hmem_o | hmem_n
        · exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (hlt_p lit.toNat ht.1.1 pr hmem_o) hBlit)
        · rw [List.mem_singleton] at hmem_n; subst hmem_n
          exact hcref_eq.symm ▸ Nat.lt_succ_self p
      · rw [heq_other l hl hll] at hmem; rw [ite_eq_right (fun hc => hll hc.2)]
        exact hlt_p l hl pr hmem

private theorem wl_watchesInv_of_push {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32} {ok : Bool}
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 cref 2#32 ok wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32) (hcref_lt : cref.toNat < 0x80000000)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar wvec' wstk' :=
  ⟨hpost.2.1.1, fun l hl => by
    by_cases hll : l = lit.toNat
    · subst hll
      cases ok with
      | false =>
        have hf := hpost.2.2.2 rfl hl; rw [hf.1]; exact watchSliceOk_relocate hf.2 (hw.slices _ hl)
      | true =>
        have ht := hpost.2.2.1 rfl; rw [ht.2.1.1]
        exact watchSliceOk_append_large ht.2.1.2 (hw.slices _ hl) ht.2.2.1 (ht.2.2.2 rfl)
          hw0_flag hcref_lt hcref_mem
    · have ho := hpost.2.1.2 l hl hll; rw [ho.1]; exact watchSliceOk_relocate ho.2 (hw.slices l hl)⟩

private theorem wl_lit_lt_of_idx {F_cur : List (List Nat)} {h : FullHdr} {ar : List (BitVec 32)}
    {p k : Nat} (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat) (hng : arenaClauseGarb ar p = false)
    (hbd : p + 3 + arenaClauseSize ar p ≤ ar.length) (hk : k < arenaClauseSize ar p) :
    (ar[p + 3 + k]'(Nat.lt_of_lt_of_le (wl_add_lt_add3 hk) hbd)).toNat <
      2 * h.cur_vars.toNat := by
  have hlt := Nat.lt_of_lt_of_le (wl_add_lt_add3 hk) hbd
  have hmem : (ar[p + 3 + k]'hlt).toNat ∈ arenaClauseLits ar p :=
    (arenaClauseLits_mem_iff hbd).mpr
      ⟨k, hk, by rw [List.getElem?_eq_getElem hlt, Option.getD_some]⟩
  exact ha.lits_lt p hp hng _ hmem

private theorem wl_core_mk_rank
    {valsPtr lvlPtr arPtr : BitVec 64} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl : List (BitVec 32)} {Rf : Mem 64 → Prop} {m : Mem 64} {idx : Nat}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost} (hlt : idx < ar.length)
    (hvl : (ar[idx]'hlt).toNat < vals.length) (hll : (ar[idx]'hlt).toNat / 2 < lvl.length)
    (hm : (array (t := i32) arPtr ar ⋆ (array (t := i8) valsPtr vals ⋆
      (array (t := i32) lvlPtr lvl ⋆ Rf))) m)
    (hK : ∀ r : BitVec 64, Q (r, ()) m) :
    collectLitRankSpec (valsPtr, lvlPtr, ar[idx]'hlt, ()) m Q X :=
  ⟨vals, lvl, array (t := i32) arPtr ar ⋆ Rf, hvl, hll, wl_rank_call_mem hm, hK⟩

private theorem wl_rank_swap_step {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ar0 : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {R : Mem 64 → Prop} {wlenL wuL : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)}
    {m : Mem 64} {p sz0 a b : Nat}
    (hok : WatchLargeOk (pushWatchHdr h wlenL wuL) ar vals lvl wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat ar wvec wstk)
    (hwi : WLWatchInv (pushWatchHdr h wlenL wuL) ar wvec wstk p)
    (hperm : ArenaPermEq h.arena_len.toNat ar0 ar)
    (hp_mem : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hsz : arenaClauseSize ar p = sz0) (hng : arenaClauseGarb ar p = false)
    (ha_lt : a < arenaClauseSize ar p) (hb_lt : b < arenaClauseSize ar p)
    {hbd_a : p + 3 + a < ar.length} {hbd_b : p + 3 + b < ar.length}
    (hm : (array (t := i32) h.arena ((ar.set (p + 3 + a) (ar[p + 3 + b]'hbd_b)).set
      (p + 3 + b) (ar[p + 3 + a]'hbd_a)) ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆
        WLRankFrame h (pushWatchHdr h wlenL wuL) hp wvec wstk wsort R))) m) :
    WLRankPost F_cur hp h ar0 vals lvl R wlenL wuL wvec wstk wsort p sz0
      ((ar.set (p + 3 + a) (ar[p + 3 + b]'hbd_b)).set (p + 3 + b) (ar[p + 3 + a]'hbd_a)) m :=
  let hs := wl_swap_pres hok ha hw hwi hperm hp_mem ha_lt hb_lt
  ⟨hs.1, ⟨hs.2.1, ⟨⟨hs.2.2.1.trans hsz, hs.2.2.2.trans hng⟩, hm⟩⟩⟩

private theorem wl_oom_exit {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ar0 ar1 : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {R : Mem 64 → Prop} {wlen1 wu1 : BitVec 64} {wvec1 wstk1 wsort1 : List (BitVec 32)}
    {m : Mem 64} {Q : Post []}
    (hok1 : WatchLargeOk (pushWatchHdr h wlen1 wu1) ar1 vals lvl wvec1 wstk1 wsort1)
    (ha1 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat ar1 wvec1 wstk1)
    (hsrch1 : arenaLargeSrchOk (arenaClauseRefs ar1 h.arena_len.toNat) ar1)
    (hwat1 : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar1 h.arena_len.toNat) ar1 h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l)))
    (hperm1 : ArenaPermEq h.arena_len.toNat ar0 ar1)
    (hm : WLMem hp h ((pushWatchHdr h wlen1 wu1).set_oom 1#64) ar1 vals lvl wvec1 wstk1 wsort1 R m)
    (hQ : WLPostQ F_cur hp h ar0 vals lvl R Q) : Q () m :=
  let hoom_eq := wl_set_oom_comm h 1#64 wlen1 wu1
  hQ 1#64 wlen1 wu1 ar1 wvec1 wstk1 wsort1 m (by rw [← hoom_eq]; exact { hok1 with })
    ha1 hsrch1 hw1 (fun hdm l hl =>
      let hw := hwat1 hdm l hl
      ⟨hw.1, fun pr hmem =>
        let hp := hw.2 pr hmem; ⟨hp.1, hp.2.1, fun h1 => by cases h1⟩⟩)
    hperm1 (hoom_eq ▸ hm)

private theorem wl_push_pre {F_cur : List (List Nat)} {hp p : BitVec 64} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl : List (BitVec 32)} {R : Mem 64 → Prop}
    {wlen1 wu1 : BitVec 64} {arS wvec1 wstk1 wsort1 : List (BitVec 32)} {m : Mem 64}
    {lit w0 : BitVec 32} (B : Nat → Nat) {Q : Post [.bool]} {X : XPost}
    (hok1 : WatchLargeOk (pushWatchHdr h wlen1 wu1) arS vals lvl wvec1 wstk1 wsort1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat arS wvec1 wstk1)
    (hwat1 : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs arS h.arena_len.toNat) arS h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l)))
    (hlt1 : ∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l), pr.2.toNat < B l)
    (hBlit : B lit.toNat ≤ p.toNat) (hp32 : (p.setWidth 32).toNat = p.toNat)
    (hp_lt : p.toNat < 0x80000000) (hpS : p.toNat ∈ arenaClauseRefs arS h.arena_len.toNat)
    (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat)
    (hlit_slot : (arS[p.toNat + 3]?.getD 0#32).toNat = lit.toNat ∨
      (arS[p.toNat + 4]?.getD 0#32).toNat = lit.toNat)
    (hm : WLMem hp h (pushWatchHdr h wlen1 wu1) arS vals lvl wvec1 wstk1 wsort1 R m)
    (hK : ∀ (ok : Bool) (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 : List (BitVec 32))
      (m2 : Mem 64),
      WatchLargeOk (pushWatchHdr h wlen2 wu2) arS vals lvl wvec2 wstk2 wsort2 →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen2.toNat arS wvec2 wstk2 →
      (h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairsOk (arenaClauseRefs arS h.arena_len.toNat) arS h.oom
          h.cur_vars.toNat l (arenaWatchLargePairs wstk2 (watchOff wvec2 l) (watchSize wvec2 l))) →
      (∀ l < 2 * h.cur_vars.toNat,
        ∀ pr ∈ arenaWatchLargePairs wstk2 (watchOff wvec2 l) (watchSize wvec2 l),
          pr.2.toNat < (if ok = true ∧ l = lit.toNat then p.toNat + 1 else B l)) →
      WLMem hp h (pushWatchHdr h wlen2 wu2) arS vals lvl wvec2 wstk2 wsort2 R m2 →
      Q (ok, ()) m2) :
    pushWatchImplSpec
      (hp, lit, w0 &&& 0x7FFFFFFF#32, p.setWidth 32, 2#32, ()) m Q X := by
  have hp32_ne : p.setWidth 32 ≠ 0xFFFFFFFF#32 := fun heq =>
    Nat.ne_of_lt (Nat.lt_trans hp_lt (by decide : 0x80000000 < 0xFFFFFFFF))
      (hp32.symm.trans (congrArg BitVec.toNat heq))
  let h1 := pushWatchHdr h wlen1 wu1
  let vs1 := wlWatchVs wvec1 wstk1 wsort1
  let R1 := array (t := i32) h.arena arS ⋆ (array (t := i8) h.values vals ⋆
    (array (t := i32) h.level lvl ⋆ R))
  have hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 watchPushArrs vs1 ⋆ R1) m := by
    dsimp only [vs1, wlWatchVs]; rw [wl_watchPushArrs_set]; exact sep_pack_push hm
  refine ⟨h1, vs1, R1, ⟨hok1.max_vars_lt, hok1.wcap_lt, hok1.cur_vars_le, hok1.wlen_le⟩,
    wl_arrLensOk_watchPush hok1, hw1.layout, (fun hc => by cases hc),
    (fun _ => ⟨(bv32_mask_7fffffff_basic _).2, hp32_ne⟩), hm1, ?_⟩
  intro ok2 wvec2 wstk2 wsort2 wlen2 wu2 m2 h2 vs2 hb2 hlen2 hlay2 hoth hok hfail hm2
  have h2_eq : pushWatchHdr h1 wlen2 wu2 = pushWatchHdr h wlen2 wu2 :=
    wl_pushWatchHdr_comp h wlen1 wu1 wlen2 wu2
  have hpost2 : PushWatchPost h1 wvec1 wstk1 lit (w0 &&& 0x7FFFFFFF#32) (p.setWidth 32)
      2#32 ok2 wlen2 wvec2 wstk2 wsort2 :=
    ⟨⟨⟨hb2.wlen_le, hlen2 .watch_vec (by decide)⟩,
      ⟨hlen2 .watch_stk (by decide), hlen2 .wsort (by decide)⟩⟩,
     ⟨⟨hlay2, hoth⟩,
      ⟨fun ht => let x := hok ht; ⟨⟨x.1, x.2.1⟩, ⟨x.2.2.1, x.2.2.2.1⟩, x.2.2.2.2⟩,
       fun hf => (hfail hf).1⟩⟩⟩
  have hw2 := wl_watchesInv_of_push (h := h1) hw1 hpost2
    (bv32_mask_7fffffff_basic _).1 (hp32.symm ▸ hp_lt) (hp32.symm ▸ hpS)
  have hok2 : WatchLargeOk (pushWatchHdr h wlen2 wu2) arS vals lvl wvec2 wstk2 wsort2 :=
    ⟨hok1.max_vars_lt, hok1.arena_cap_lt, hok1.wcap_lt, hok1.cur_vars_le, hok1.arena_len_le,
      hpost2.1.1.1, hok1.ar_len, hok1.vals_len, hok1.lvl_len, hpost2.1.1.2, hpost2.1.2.1,
      hpost2.1.2.2, hok1.dense_zero⟩
  have hw0_m_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h1.cur_vars.toNat := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hw0_lt
  have hwp2 := wl_watchPairs_of_push (h := h1) (p := p.toNat) B
    hw1 hwat1 hlt1 hBlit hpost2 (bv32_mask_7fffffff_basic _).1 hw0_m_lt hp32 hpS hlit_slot
  dsimp only [h2, vs2] at hm2; rw [wl_watchPushArrs_set, h2_eq] at hm2
  exact hK ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hok2 hw2 hwp2.1 hwp2.2 (sep_unpack_push hm2)

/-! ## 2. Compact Modular AST Definitions & Shared Swap / Rank-Step WP Lemmas -/

private noncomputable def wlSwapAst (arPtr p slotOff : BitVec 64) (idxImm best : BitVec 32)
    (tail : Expr Val Cont []) : Expr Val Cont [] :=
  .group (fun (_ : Tup Cont [[]]) => .cons (fun _ => tail) .nil) fun Js =>
  .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var best, .imm idxImm, ())) fun c =>
  .jnz (.var c.fst)
    (wlLdArK arPtr p slotOff fun t =>
    .let_ (Op.mk (.add i64) (.var p, .imm slotOff, ())) fun p1 =>
    .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
    .let_ (Op.mk (.add i64) (.var arPtr, .var p2.fst, ())) fun pa =>
    wlLdAr3I arPtr p best fun lb =>
    .store (t := i32) (.var lb) (.var pa.fst)
      (.let_ (Op.mk (.add i64) (.var p, .imm 3, ())) fun q1 =>
      .let_ (Op.mk (.zext 32 64) (.var best, ())) fun q2 =>
      .let_ (Op.mk (.add i64) (.var q1.fst, .var q2.fst, ())) fun q3 =>
      .let_ (Op.mk (.mul i64) (.var q3.fst, .imm 4, ())) fun q4 =>
      .let_ (Op.mk (.add i64) (.var arPtr, .var q4.fst, ())) fun qb =>
      .store (t := i32) (.var t) (.var qb.fst) (.jump Js.fst ())))
    (.jump Js.fst ())

private theorem wl_swap_block_wp {Γ : Env} {Q : Post []} {X : XPost}
    {arPtr p : BitVec 64} {c_slot : Nat} {idxImm best : BitVec 32}
    {ar : List (BitVec 32)} {Rf : Mem 64 → Prop} {tail : Expr Val Cont []} {m : Mem 64}
    (h64 : p.toNat + c_slot < 2 ^ 64)
    (ha_lt : p.toNat + c_slot < ar.length) (hb_lt : p.toNat + 3 + best.toNat < ar.length)
    (hm : (array (t := i32) arPtr ar ⋆ Rf) m)
    (hTail : ∀ ar' m',
      (ar' = ar ∨ ar' = (ar.set (p.toNat + c_slot) (ar[p.toNat + 3 + best.toNat]'hb_lt)).set
        (p.toNat + 3 + best.toNat) (ar[p.toNat + c_slot]'ha_lt)) →
      (array (t := i32) arPtr ar' ⋆ Rf) m' → wp Γ Q X tail m') :
    wp Γ Q X (wlSwapAst arPtr p (BitVec.ofNat 64 c_slot) idxImm best tail) m := by
  unfold wlSwapAst
  refine wp_join_state0 (α := List (BitVec 32))
    (fun ar' m' =>
      (ar' = ar ∨ ar' = (ar.set (p.toNat + c_slot) (ar[p.toNat + 3 + best.toNat]'hb_lt)).set
        (p.toNat + 3 + best.toNat) (ar[p.toNat + c_slot]'ha_lt)) ∧
      (array (t := i32) arPtr ar' ⋆ Rf) m')
    (fun _ ar' m' h => wl_blocks_here _ _ _ (hTail ar' m' h.1 h.2))
    fun J hJ => head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ ar m ⟨Or.inl rfl, hm⟩))
  refine wl_ld32_add_k h64 ha_lt hm <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wl_ld32_add3_u32 hb_lt hm <|
    wp_store_array (t := i32) (by decide) (wl_addr_add_k h64) ha_lt hm fun m1 hm1 =>
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_store_array (t := i32) (by decide) (wl_addr_add3_u32 arPtr p best)
        (List.length_set.symm ▸ hb_lt) hm1 fun m2 hm2 =>
        head_wp_jump rfl rfl (hJ _ m2 ⟨Or.inr rfl, hm2⟩)

private noncomputable def wlRankStepAst (valsPtr lvlPtr : BitVec 64) (ld curI bestI : BitVec 32)
    (bestR : BitVec 64) (loopJ : Cont [i32, i32, i64]) : Expr Val Cont [] :=
  .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
    (.var valsPtr, .var lvlPtr, .var ld, ()) fun pr =>
  .group (fun (_ : Tup Cont [[i32, i64]]) =>
    .cons (fun p33 =>
      .let_ (Op.mk (.add i32) (.var curI, .imm 1, ())) fun pn =>
      .jump loopJ (.var pn.fst, .var p33.fst, .var p33.snd.fst, ())) .nil) fun Js =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var pr.fst, .var bestR, ())) fun c =>
  .jnz (.var c.fst)
    (.jump Js.fst (.var curI, .var pr.fst, ()))
    (.jump Js.fst (.var bestI, .var bestR, ()))

private theorem wl_rank_iter_step_wp {Γ : Env}
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {Q : Post []} {X : XPost} {arPtr valsPtr lvlPtr : BitVec 64}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {Rf : Mem 64 → Prop} {m : Mem 64} {idx : Nat} {curI bestI szv : BitVec 32} {bestR : BitVec 64}
    {loopJ : Cont [i32, i32, i64]} (hlt : idx < ar.length)
    (hvl : (ar[idx]'hlt).toNat < vals.length) (hll : (ar[idx]'hlt).toNat / 2 < lvl.length)
    (hcur : curI.toNat < szv.toNat) (hbest : bestI.toNat < szv.toNat)
    (hm : (array (t := i32) arPtr ar ⋆ (array (t := i8) valsPtr vals ⋆
      (array (t := i32) lvlPtr lvl ⋆ Rf))) m)
    (hLoop : ∀ ib r, ib.toNat < szv.toNat → loopJ (curI + 1#32, ib, r, ()) m) :
    wp Γ Q X (wlRankStepAst valsPtr lvlPtr (ar[idx]'hlt) curI bestI bestR loopJ) m := by
  unfold wlRankStepAst
  refine head_wp_call rfl (hRank _ m _ X (wl_core_mk_rank hlt hvl hll hm fun rk => ?_))
  refine wp_join_state_pure (ts := [i32, i64]) (α := BitVec 32 × BitVec 64)
    (fun s => (s.1, s.2, ())) (fun s => s.1.toNat < szv.toNat)
    (fun _ s hs => wl_blocks_here _ _ _ <| head_wp_add rfl rfl <|
      head_wp_jump rfl rfl (hLoop s.1 s.2 hs))
    fun J hJ => head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl (hJ (curI, rk) hcur))
      (fun _ => head_wp_jump rfl rfl (hJ (bestI, bestR) hbest))

/-! ## 3. Phase WP Proofs (`wl_push_clause_wp`, `wl_rank1_wp`, `wl_rank0_wp`) -/

private noncomputable def wlPushClauseAst (hp arPtr p : BitVec 64) (J : Cont []) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var p, .imm 1, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var arPtr, .var p2.fst, ())) fun pa =>
  .store (t := i32) (.imm 2) (.var pa.fst)
    (wlLdArK arPtr p 3 fun ld8 =>
    wlLdArK arPtr p 4 fun ld =>
    .group (fun (_ : Tup Cont [[]]) => .cons (fun _ =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 760, ())) fun po =>
      .store (t := i64) (.imm 1) (.var po.fst) (.ret ())) .nil) fun Js3 =>
    .let_ (Op.mk (.and i32) (.var ld, .imm 2147483647, ())) fun m1 =>
    .let_ (Op.mk (.trunc 64 32) (.var p, ())) fun p32 =>
    .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch_impl"
      (.var hp, .var ld8, .var m1.fst, .var p32.fst, .imm 2, ()) fun r1 =>
    .jnz (.var r1.fst)
      (.let_ (Op.mk (.and i32) (.var ld8, .imm 2147483647, ())) fun m2 =>
      .let_ (Op.mk (.trunc 64 32) (.var p, ())) fun p32' =>
      .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch_impl"
        (.var hp, .var ld, .var m2.fst, .var p32'.fst, .imm 2, ()) fun r2 =>
      .jnz (.var r2.fst) (.jump J ()) (.jump Js3.fst ()))
      (.jump Js3.fst ()))

private theorem wl_push_lits_ne {h : FullHdr} {arS : List (BitVec 32)} {p : Nat}
    (hnd : ArenaVarsNodup h.arena_len.toNat arS)
    (hpS : p ∈ arenaClauseRefs arS h.arena_len.toNat) (hngS : arenaClauseGarb arS p = false)
    (hsz3S : 3 ≤ arenaClauseSize arS p) (hbdS : p + 3 + arenaClauseSize arS p ≤ arS.length)
    (h3 : p + 3 < arS.length) (h4 : p + 4 < arS.length) :
    (arS[p + 4]'h4).toNat ≠ (arS[p + 3]'h3).toNat := by
  have hnd_p := hnd p hpS hngS
  have h0_lt : 0 < arenaClauseSize arS p := Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz3S
  have h1_lt : 1 < arenaClauseSize arS p := Nat.lt_of_lt_of_le (by decide : 1 < 3) hsz3S
  have h0_eq : ((arenaClauseLits arS p).map (· / 2))[0]? = some ((arS[p + 3]'h3).toNat / 2) := by
    unfold arenaClauseLits
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt h0_lt,
      List.getElem?_drop, List.getElem?_eq_getElem h3]; rfl
  have h1_eq : ((arenaClauseLits arS p).map (· / 2))[1]? = some ((arS[p + 4]'h4).toNat / 2) := by
    unfold arenaClauseLits
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt h1_lt,
      List.getElem?_drop, List.getElem?_eq_getElem h4]; rfl
  have hlen_l : 1 < ((arenaClauseLits arS p).map (· / 2)).length := by
    unfold arenaClauseLits; simp only [List.length_map, List.length_take, List.length_drop]
    rw [Nat.min_eq_left (Nat.le_sub_of_add_le' hbdS)]; exact h1_lt
  have h0_pos : 0 < ((arenaClauseLits arS p).map (· / 2)).length :=
    Nat.lt_trans Nat.zero_lt_one hlen_l
  have hnd_get := (List.pairwise_iff_getElem.mp hnd_p) 0 1 h0_pos hlen_l (by decide)
  intro heq
  have h0_g : some (((arenaClauseLits arS p).map (· / 2))[0]'h0_pos) =
      some (((arenaClauseLits arS p).map (· / 2))[1]'hlen_l) := by
    rw [← List.getElem?_eq_getElem h0_pos, ← List.getElem?_eq_getElem hlen_l, h0_eq, h1_eq, heq]
  exact hnd_get (Option.some.inj h0_g)

private theorem wl_push_clause_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec)
    (Q : Post []) (X : XPost) (F_cur : List (List Nat)) (hp p : BitVec 64)
    (h : FullHdr) (ar0 : List (BitVec 32)) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (R : Mem 64 → Prop) (wlenL wuL : BitVec 64) (arR wvecL wstkL wsortL : List (BitVec 32))
    (sz0 : Nat) (J : Cont []) (mR : Mem 64)
    (hR : WLRankPost F_cur hp h ar0 vals lvl R wlenL wuL wvecL wstkL wsortL p.toNat sz0 arR mR)
    (hJ : ∀ wlenE wuE arE wvecE wstkE wsortE m',
      WLBase F_cur hp h ar0 vals lvl R (p.toNat + 1) wlenE wuE arE wvecE wstkE wsortE m' → J () m')
    (hQ : WLPostQ F_cur hp h ar0 vals lvl R Q) :
    wp Γ Q X (wlPushClauseAst hp h.arena p J) mR := by
  have hR1 := hR.1; have hR2 := hR.2
  have hokR := hR1.1.1; have haR := hR1.1.2; have hpR := hR2.1.2
  have hac_lt : h.arena_cap.toNat < 2 * dimacsBound := hokR.arena_cap_lt
  have harR_len : arR.length = h.arena_cap.toNat := hokR.ar_len
  have hbdR : p.toNat + 3 + arenaClauseSize arR p.toNat ≤ arR.length := wl_ar_bd hokR haR hpR
  have hp_lt_half : p.toNat < 0x80000000 :=
    wl_dimacs_lt_half (Nat.lt_of_le_of_lt (Nat.le_trans wl_le_add3 (harR_len ▸ hbdR)) hac_lt)
  have hp32 : (p.setWidth 32).toNat = p.toNat :=
    bv64_setWidth32_toNat (Nat.lt_trans hp_lt_half (by decide))
  have hS := wl_set_search_pres hokR haR hR1.2.1 hR1.2.2 hR2.1.1 hpR
  have hS1 := hS.1; have hS2 := hS.2
  have hokS := hS1.1.1; have haS := hS1.1.2; have hwS := hS1.2.1; have hwiS := hS1.2.2
  have hpermS := hS2.1.1; have hpS := hS2.1.2
  have hngS' : arenaClauseGarb (arR.set (p.toNat + 1) 2#32) p.toNat = false :=
    hS2.2.2.trans hR2.2.1.2
  let arS := arR.set (p.toNat + 1) 2#32
  have hbdS : p.toNat + 3 + arenaClauseSize arS p.toNat ≤ arS.length := by
    dsimp only [arS]; rw [List.length_set, hS2.2.1]; exact hbdR
  have hsz3S : 3 ≤ arenaClauseSize arS p.toNat := (haS.refs_wf p.toNat hpS).2.1
  have hp1_ar : p.toNat + 1 < arR.length :=
    Nat.lt_of_lt_of_le (wl_add_k_lt_add3 (by decide : 1 < 3)) hbdR
  have hp3_ar : p.toNat + 3 < arS.length :=
    Nat.lt_of_lt_of_le (Nat.add_zero (p.toNat + 3) ▸
      wl_add_lt_add3 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz3S)) hbdS
  have hp4_ar : p.toNat + 4 < arS.length := Nat.lt_of_lt_of_le (wl_add4_lt_add3 hsz3S) hbdS
  have hp1_64 : p.toNat + 1 < 2 ^ 64 := wl_add_k_lt64 (Nat.le_of_lt (harR_len ▸ hp1_ar)) hac_lt
  have hp3_64 : p.toNat + 3 < 2 ^ 64 :=
    wl_add_k_lt64 (Nat.le_of_lt ((List.length_set.trans harR_len) ▸ hp3_ar)) hac_lt
  have hp4_64 : p.toNat + 4 < 2 ^ 64 :=
    wl_add_k_lt64 (Nat.le_of_lt ((List.length_set.trans harR_len) ▸ hp4_ar)) hac_lt
  let ld8 := arS[p.toNat + 3]'hp3_ar
  let ld := arS[p.toNat + 4]'hp4_ar
  have hld8_eq : arS[p.toNat + 3]?.getD 0#32 = ld8 := by
    rw [List.getElem?_eq_getElem hp3_ar, Option.getD_some]
  have hld_eq : arS[p.toNat + 4]?.getD 0#32 = ld := by
    rw [List.getElem?_eq_getElem hp4_ar, Option.getD_some]
  have hld8_lt : ld8.toNat < 2 * h.cur_vars.toNat :=
    wl_lit_lt_of_idx haS hpS hngS' hbdS (k := 0) (Nat.lt_of_lt_of_le (by decide) hsz3S)
  have hld_lt : ld.toNat < 2 * h.cur_vars.toNat :=
    wl_lit_lt_of_idx haS hpS hngS' hbdS (k := 1) (Nat.lt_of_lt_of_le (by decide) hsz3S)
  have hne_lits : ld.toNat ≠ ld8.toNat :=
    wl_push_lits_ne hwiS.1.1 hpS hngS' hsz3S hbdS hp3_ar hp4_ar
  unfold wlPushClauseAst
  refine head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (wl_addr_add_k (k := 1) hp1_64) hp1_ar
      (sep_rot2 (wlRank_unbox hR2.2.2)) fun mS hmS =>
    wl_ld32_add_k (c := 3) hp3_64 hp3_ar hmS <| wl_ld32_add_k (c := 4) hp4_64 hp4_ar hmS <|
    wp_join_state0 (α := (BitVec 64 × BitVec 64) ×
        (List (BitVec 32) × (List (BitVec 32) × List (BitVec 32))))
      (fun s mO => WLOom F_cur hp h arS vals lvl R s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2 mO)
      (fun _ s mO hO => wl_blocks_here _ _ _ <|
        wl_st_hdr (by decide) (FullHdr.slice_oom (pushWatchHdr h s.1.1 s.1.2))
          (FullHdr.set_oom_toBytes (pushWatchHdr h s.1.1 s.1.2) 1#64) hO.2.2 fun mF hmF =>
        head_wp_ret rfl (wl_oom_exit hO.1.1 haS hO.1.2 hwiS.1.2 hO.2.1 hpermS hmF hQ))
      fun JO hJO => head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
        head_wp_call (vs := (hp, ld8, ld &&& 0x7FFFFFFF#32, p.setWidth 32, 2#32, ())) rfl
          (hPush _ mS _ X <|
            wl_push_pre (R := R) (fun _ => p.toNat) hokS hwS hwiS.2.1 hwiS.2.2 (Nat.le_refl _)
              hp32 hp_lt_half hpS hld_lt (Or.inl (by rw [hld8_eq])) (sep_rot2 hmS)
              fun ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1 hok1 hw1 hwat1 hlt1 hm1 =>
            head_wp_jnz rfl (fun _ => head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
              head_wp_call (vs := (hp, ld, ld8 &&& 0x7FFFFFFF#32, p.setWidth 32, 2#32, ())) rfl
                (hPush _ m1 _ X <|
                  wl_push_pre (R := R) _ hok1 hw1 hwat1 hlt1
                    (by rw [ite_eq_right (fun hc => hne_lits hc.2)]; exact Nat.le_refl _)
                    hp32 hp_lt_half hpS hld8_lt (Or.inr (by rw [hld_eq])) hm1
                    fun ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hok2 hw2 hwat2 hlt2 hm2 =>
                  head_wp_jnz rfl
                    (fun _ => head_wp_jump rfl rfl <| hJ wlen2 wu2 arS wvec2 wstk2 wsort2 m2 ?_)
                    (fun _ => head_wp_jump rfl rfl <|
                      hJO ((wlen2, wu2), (wvec2, (wstk2, wsort2))) m2 ⟨⟨hok2, hw2⟩, ⟨hwat2, hm2⟩⟩)))
              (fun _ => head_wp_jump rfl rfl <|
                hJO ((wlen1, wu1), (wvec1, (wstk1, wsort1))) m1 ⟨⟨hok1, hw1⟩, ⟨hwat1, hm1⟩⟩))
  have hlt2' : ∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs wstk2 (watchOff wvec2 l) (watchSize wvec2 l),
        pr.2.toNat < p.toNat + 1 := fun l hl pr hmem => by
    have ht := hlt2 l hl pr hmem
    by_cases hc2 : ok2 = true ∧ l = ld.toNat
    · rwa [ite_eq_left hc2] at ht
    · rw [ite_eq_right hc2] at ht
      by_cases hc1 : ok1 = true ∧ l = ld8.toNat
      · rwa [ite_eq_left hc1] at ht
      · rw [ite_eq_right hc1] at ht; exact Nat.lt_succ_of_lt ht
  exact ⟨⟨⟨hok2, haS⟩, ⟨hw2, ⟨hwiS.1, ⟨hwat2, hlt2'⟩⟩⟩⟩, ⟨hpermS, hm2⟩⟩

private noncomputable def wlRank1Ast (arPtr valsPtr lvlPtr p : BitVec 64) (szv ii : BitVec 32)
    (tail : Expr Val Cont []) : Expr Val Cont [] :=
  wlLdArK arPtr p 3 fun ld3 =>
  wlLdValSgn0 valsPtr ld3 .sge fun psie =>
  .group (fun (_ : Tup Cont [[i32, i32]]) =>
    .cons (fun p10 => wlSwapAst arPtr p 4 1 p10.snd.fst tail) .nil) fun JsOut =>
  .group (fun (_ : Tup Cont [[]]) =>
    .cons (fun _ =>
      wlLdArK arPtr p 4 fun ld9 =>
      .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
        (.var valsPtr, .var lvlPtr, .var ld9, ()) fun pr =>
      .group (fun (_ : Tup Cont [[i32, i32, i64]]) =>
        .cons (fun pe => .jump JsOut.fst (.var pe.fst, .var pe.snd.fst, ())) .nil) fun JsExit =>
      .group (fun (Js4 : Tup Cont [[i32, i32, i64]]) =>
        .cons (fun p4 =>
          .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p4.fst, .var szv, ())) fun p26 =>
          .jnz (.var p26.fst)
            (wlLdAr3I arPtr p p4.fst fun ld =>
            .group (fun (_ : Tup Cont [[]]) =>
              .cons (fun _ => wlRankStepAst valsPtr lvlPtr ld p4.fst p4.snd.fst p4.snd.snd.fst
                Js4.fst) .nil) fun JsNb =>
            .jnz (.var psie.fst)
              (wlLdValSgn0 valsPtr ld .sge fun pge =>
              .jnz (.var pge.fst)
                (.jump JsExit.fst (.var p4.fst, .var p4.fst, .var p4.snd.snd.fst, ()))
                (.jump JsNb.fst ()))
              (.jump JsNb.fst ()))
            (.jump JsExit.fst (.var p4.fst, .var p4.snd.fst, .var p4.snd.snd.fst, ())))
          .nil) fun Js =>
      .jump Js.fst (.imm 2, .imm 1, .var pr.fst, ())) .nil) fun JsIf =>
  .jnz (.var psie.fst)
    (wlLdArK arPtr p 4 fun ld4 =>
    wlLdValSgn0 valsPtr ld4 .slt fun plt =>
    .jnz (.var plt.fst) (.jump JsIf.fst ()) (.jump JsOut.fst (.var ii, .imm 1, ())))
    (.jump JsIf.fst ())

private theorem wl_rank1_core_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {Q : Post []} {X : XPost} {arPtr valsPtr lvlPtr p : BitVec 64} {szv ii : BitVec 32}
    {ar1 : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {Rf : Mem 64 → Prop} {tail : Expr Val Cont []} {m2 : Mem 64}
    (hsz3 : 3 ≤ szv.toNat) (hbd_ar : p.toNat + 3 + szv.toNat ≤ ar1.length)
    (hp4_64 : p.toNat + 4 < 2 ^ 64)
    (hlits_v : ∀ k < szv.toNat, ∀ hk : p.toNat + 3 + k < ar1.length,
      (ar1[p.toNat + 3 + k]'hk).toNat < vals.length)
    (hlits_l : ∀ k < szv.toNat, ∀ hk : p.toNat + 3 + k < ar1.length,
      (ar1[p.toNat + 3 + k]'hk).toNat / 2 < lvl.length)
    (hm1 : (array (t := i32) arPtr ar1 ⋆ (array (t := i8) valsPtr vals ⋆
      (array (t := i32) lvlPtr lvl ⋆ Rf))) m2)
    (hPost : ∀ ar' m',
      (ar' = ar1 ∨ ∃ b : Nat, b < szv.toNat ∧
        ∃ (h1 : p.toNat + 4 < ar1.length) (hb : p.toNat + 3 + b < ar1.length),
          ar' = (ar1.set (p.toNat + 4) (ar1[p.toNat + 3 + b]'hb)).set
            (p.toNat + 3 + b) (ar1[p.toNat + 4]'h1)) →
      (array (t := i32) arPtr ar' ⋆ (array (t := i8) valsPtr vals ⋆
        (array (t := i32) lvlPtr lvl ⋆ Rf))) m' → wp Γ Q X tail m') :
    wp Γ Q X (wlRank1Ast arPtr valsPtr lvlPtr p szv ii tail) m2 := by
  have h0_sz : 0 < szv.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz3
  have h1_sz : 1 < szv.toNat := Nat.lt_of_lt_of_le (by decide : 1 < 3) hsz3
  have h2_sz : 2 ≤ szv.toNat := Nat.le_trans (by decide : 2 ≤ 3) hsz3
  have hp3_64 : p.toNat + 3 < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self (p.toNat + 3)) hp4_64
  have hp3_lt : p.toNat + 3 < ar1.length :=
    Nat.lt_of_lt_of_le (Nat.add_zero (p.toNat + 3) ▸ wl_add_lt_add3 h0_sz) hbd_ar
  have hp4_lt : p.toNat + 4 < ar1.length := Nat.lt_of_lt_of_le (wl_add4_lt_add3 hsz3) hbd_ar
  have hl0_v : (ar1[p.toNat + 3]'hp3_lt).toNat < vals.length := hlits_v 0 h0_sz hp3_lt
  have hl1_v : (ar1[p.toNat + 4]'hp4_lt).toNat < vals.length := hlits_v 1 h1_sz hp4_lt
  have hl1_l : (ar1[p.toNat + 4]'hp4_lt).toNat / 2 < lvl.length := hlits_l 1 h1_sz hp4_lt
  unfold wlRank1Ast
  refine wl_ld32_add_k (c := 3) hp3_64 hp3_lt hm1 <|
    wl_ld_val_sgn0_val hl0_v (sep_rot2 hm1) fun _ =>
    wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
      (fun s => (s.1, s.2, ())) (fun s => s.2.toNat < szv.toNat)
      (fun _ s hs => wl_blocks_here _ _ _ <|
        wl_swap_block_wp (c_slot := 4) hp4_64 hp4_lt
          (Nat.lt_of_lt_of_le (wl_add_lt_add3 hs) hbd_ar) hm1
          fun ar' m' hrel hm' => hPost ar' m'
            (hrel.imp id fun h => ⟨s.2.toNat, hs, hp4_lt,
              Nat.lt_of_lt_of_le (wl_add_lt_add3 hs) hbd_ar, h⟩) hm')
      fun JOut hJOut =>
    wp_join0 (fun m' => m' = m2)
      (fun _ mA hmEq => by
        subst mA
        exact wl_blocks_here _ _ _ <| wl_ld32_add_k (c := 4) hp4_64 hp4_lt hm1 <|
          head_wp_call rfl (hRank _ m2 _ X (wl_core_mk_rank hp4_lt hl1_v hl1_l hm1 fun r1 =>
            wp_while_break_pure
              (α := BitVec 32 × BitVec 32 × BitVec 64) (β := BitVec 32 × BitVec 32 × BitVec 64)
              (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => s.2.1.toNat < szv.toNat)
              (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => szv.toNat - s.1.toNat)
              (fun s => s.2.1.toNat < szv.toNat ∧ s.1.toNat ≤ szv.toNat)
              (fun _ s hs => wl_blocks_here _ _ _ <| head_wp_jump rfl rfl (hJOut (s.1, s.2.1) hs))
              (fun B L s hB hL hs => wl_blocks_here _ _ _ <|
                wl_jnz_ult (va := s.1) (vb := szv) rfl rfl
                  (fun hlt =>
                    have hp3j := Nat.lt_of_lt_of_le (wl_add_lt_add3 hlt) hbd_ar
                    wl_ld32_add3_u32 hp3j hm1 <|
                    wp_join0 (fun m' => m' = m2)
                      (fun _ mB hmEq2 => by
                        subst mB
                        exact wl_blocks_here _ _ _ <|
                          wl_rank_iter_step_wp hRank hp3j
                            (hlits_v s.1.toNat hlt hp3j) (hlits_l s.1.toNat hlt hp3j) hlt hs.1 hm1
                            fun ib r hib =>
                              have hnj := wl_bv32_add1_toNat hlt
                              hL (s.1 + 1#32, ib, r) (hnj.symm ▸ wl_sub_succ_lt hlt)
                                ⟨hib, hnj.symm ▸ Nat.succ_le_of_lt hlt⟩)
                      fun JNb hJNb => head_wp_jnz rfl
                        (fun _ => wl_ld_val_sgn0_jnz (hlits_v s.1.toNat hlt hp3j) (sep_rot2 hm1)
                          (head_wp_jump rfl rfl (hB (s.1, s.1, s.2.2) hlt))
                          (head_wp_jump rfl rfl (hJNb m2 rfl)))
                        (fun _ => head_wp_jump rfl rfl (hJNb m2 rfl)))
                  (fun _ => head_wp_jump rfl rfl (hB s hs.1)))
              (fun _ L _ hL => head_wp_jump rfl rfl (hL (2#32, 1#32, r1) ⟨h1_sz, h2_sz⟩)))))
      fun JIf hJIf => head_wp_jnz rfl
        (fun _ => wl_ld32_add_k (c := 4) hp4_64 hp4_lt hm1 <|
          wl_ld_val_sgn0_jnz hl1_v (sep_rot2 hm1)
            (head_wp_jump rfl rfl (hJIf m2 rfl))
            (head_wp_jump rfl rfl (hJOut (ii, 1#32) h1_sz)))
        (fun _ => head_wp_jump rfl rfl (hJIf m2 rfl))

private theorem wl_rank1_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    (Q : Post []) (X : XPost) (F_cur : List (List Nat)) (hp p : BitVec 64)
    (h : FullHdr) (ar0 : List (BitVec 32)) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (R : Mem 64 → Prop) (wlenL wuL : BitVec 64) (ar1 wvecL wstkL wsortL : List (BitVec 32))
    (szv ii : BitVec 32) (tail : Expr Val Cont []) (m2 : Mem 64)
    (hR : WLRankPost F_cur hp h ar0 vals lvl R wlenL wuL wvecL wstkL wsortL
      p.toNat szv.toNat ar1 m2)
    (hPostRank : ∀ arR m',
      WLRankPost F_cur hp h ar0 vals lvl R wlenL wuL wvecL wstkL wsortL p.toNat szv.toNat arR m' →
        wp Γ Q X tail m') :
    wp Γ Q X (wlRank1Ast h.arena h.values h.level p szv ii tail) m2 := by
  have hR1 := hR.1; have hR2 := hR.2
  have hok1 := hR1.1.1; have ha1 := hR1.1.2; have hp1 := hR2.1.2
  have hsz1 := hR2.2.1.1; have hng1 := hR2.2.1.2
  have hsz3 : 3 ≤ szv.toNat := hsz1 ▸ (ha1.refs_wf p.toNat hp1).2.1
  have hbd1 : p.toNat + 3 + arenaClauseSize ar1 p.toNat ≤ ar1.length := wl_ar_bd hok1 ha1 hp1
  have hbd_sz : p.toNat + 3 + szv.toNat ≤ ar1.length := hsz1 ▸ hbd1
  have hp4_64 : p.toNat + 4 < 2 ^ 64 := wl_add_k_lt64
    (Nat.le_of_lt (Nat.lt_of_lt_of_le (wl_add4_lt_add3 hsz3) (hok1.ar_len ▸ hbd_sz)))
    hok1.arena_cap_lt
  refine wl_rank1_core_wp Γ hRank hsz3 hbd_sz hp4_64
    (fun k hk _ => hok1.vals_len.symm ▸
      wl_lit_lt_2mv (wl_lit_lt_of_idx ha1 hp1 hng1 hbd1 (hsz1.symm ▸ hk)) hok1.cur_vars_le)
    (fun k hk _ => hok1.lvl_len.symm ▸
      wl_lit_div2_lt (wl_lit_lt_of_idx ha1 hp1 hng1 hbd1 (hsz1.symm ▸ hk)) hok1.cur_vars_le)
    hR2.2.2 fun ar' m' hrel hm' => hPostRank ar' m' ?_
  rcases hrel with h_eq | ⟨b, hb_lt, _, _, h_eq⟩
  · subst ar'; exact ⟨hR1, ⟨hR2.1, ⟨hR2.2.1, hm'⟩⟩⟩
  · subst ar'
    exact wl_rank_swap_step hok1 ha1 hR1.2.1 hR1.2.2 hR2.1.1 hp1 hsz1 hng1 (a := 1) (b := b)
      (hsz1.symm ▸ Nat.lt_of_lt_of_le (by decide : 1 < 3) hsz3) (hsz1.symm ▸ hb_lt) hm'

private noncomputable def wlRank0Ast (arPtr valsPtr lvlPtr p : BitVec 64) (szv : BitVec 32)
    (tail : BitVec 32 → Expr Val Cont []) : Expr Val Cont [] :=
  .group (fun (_ : Tup Cont [[i32]]) => .cons (fun p1 => tail p1.fst) .nil) fun JsOut =>
  wlLdArK arPtr p 3 fun ld3 =>
  wlLdValSgn0 valsPtr ld3 .ne fun pne =>
  .jnz (.var pne.fst)
    (wlLdArK arPtr p 3 fun ld0 =>
    .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
      (.var valsPtr, .var lvlPtr, .var ld0, ()) fun pr =>
    .group (fun (_ : Tup Cont [[i32, i32, i64]]) =>
      .cons (fun pe => wlSwapAst arPtr p 3 0 pe.snd.fst (.jump JsOut.fst (.var pe.fst, ())))
        .nil) fun JsExit =>
    .group (fun (Js4 : Tup Cont [[i32, i32, i64]]) =>
      .cons (fun p4 =>
        .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p4.fst, .var szv, ())) fun p26 =>
        .jnz (.var p26.fst)
          (wlLdAr3I arPtr p p4.fst fun ld =>
          wlLdValSgn0 valsPtr ld .eq fun peq =>
          .jnz (.var peq.fst)
            (.jump JsExit.fst (.var p4.fst, .var p4.fst, .var p4.snd.snd.fst, ()))
            (wlRankStepAst valsPtr lvlPtr ld p4.fst p4.snd.fst p4.snd.snd.fst Js4.fst))
          (.jump JsExit.fst (.var p4.fst, .var p4.snd.fst, .var p4.snd.snd.fst, ())))
        .nil) fun Js =>
    .jump Js.fst (.imm 1, .imm 0, .var pr.fst, ()))
    (.jump JsOut.fst (.imm 1, ()))

private theorem wl_rank0_core_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {Q : Post []} {X : XPost} {arPtr valsPtr lvlPtr p : BitVec 64} {szv : BitVec 32}
    {arL : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {Rf : Mem 64 → Prop} {tail : BitVec 32 → Expr Val Cont []} {ml : Mem 64}
    (hsz3 : 3 ≤ szv.toNat) (hbd_ar : p.toNat + 3 + szv.toNat ≤ arL.length)
    (hp3_64 : p.toNat + 3 < 2 ^ 64)
    (hlits_v : ∀ k < szv.toNat, ∀ hk : p.toNat + 3 + k < arL.length,
      (arL[p.toNat + 3 + k]'hk).toNat < vals.length)
    (hlits_l : ∀ k < szv.toNat, ∀ hk : p.toNat + 3 + k < arL.length,
      (arL[p.toNat + 3 + k]'hk).toNat / 2 < lvl.length)
    (hmL : (array (t := i32) arPtr arL ⋆ (array (t := i8) valsPtr vals ⋆
      (array (t := i32) lvlPtr lvl ⋆ Rf))) ml)
    (hPost : ∀ (ii : BitVec 32) ar' m',
      (ar' = arL ∨ ∃ b : Nat, b < szv.toNat ∧
        ∃ (h0 : p.toNat + 3 < arL.length) (hb : p.toNat + 3 + b < arL.length),
          ar' = (arL.set (p.toNat + 3) (arL[p.toNat + 3 + b]'hb)).set
            (p.toNat + 3 + b) (arL[p.toNat + 3]'h0)) →
      (array (t := i32) arPtr ar' ⋆ (array (t := i8) valsPtr vals ⋆
        (array (t := i32) lvlPtr lvl ⋆ Rf))) m' → wp Γ Q X (tail ii) m') :
    wp Γ Q X (wlRank0Ast arPtr valsPtr lvlPtr p szv tail) ml := by
  have h0_sz : 0 < szv.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz3
  have h1_sz : 1 ≤ szv.toNat := Nat.le_trans (by decide : 1 ≤ 3) hsz3
  have hp3_lt : p.toNat + 3 < arL.length :=
    Nat.lt_of_lt_of_le (Nat.add_zero (p.toNat + 3) ▸ wl_add_lt_add3 h0_sz) hbd_ar
  have hl0_v : (arL[p.toNat + 3]'hp3_lt).toNat < vals.length := hlits_v 0 h0_sz hp3_lt
  have hl0_l : (arL[p.toNat + 3]'hp3_lt).toNat / 2 < lvl.length := hlits_l 0 h0_sz hp3_lt
  unfold wlRank0Ast
  refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) Prod.fst
    (fun s m' =>
      (s.2 = arL ∨ ∃ b : Nat, b < szv.toNat ∧
        ∃ (h0 : p.toNat + 3 < arL.length) (hb : p.toNat + 3 + b < arL.length),
          s.2 = (arL.set (p.toNat + 3) (arL[p.toNat + 3 + b]'hb)).set
            (p.toNat + 3 + b) (arL[p.toNat + 3]'h0)) ∧
      (array (t := i32) arPtr s.2 ⋆ (array (t := i8) valsPtr vals ⋆
        (array (t := i32) lvlPtr lvl ⋆ Rf))) m')
    (fun _ s m' h => wl_blocks_here _ _ _ (hPost s.1 s.2 m' h.1 h.2))
    fun JOut hJOut =>
  wl_ld32_add_k (c := 3) hp3_64 hp3_lt hmL <|
    wl_ld_val_sgn0_jnz hl0_v (sep_rot2 hmL)
      (wl_ld32_add_k (c := 3) hp3_64 hp3_lt hmL <|
        head_wp_call rfl (hRank _ ml _ X (wl_core_mk_rank hp3_lt hl0_v hl0_l hmL fun r0 =>
          wp_while_break_pure
            (α := BitVec 32 × BitVec 32 × BitVec 64) (β := BitVec 32 × BitVec 32 × BitVec 64)
            (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => s.2.1.toNat < szv.toNat)
            (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => szv.toNat - s.1.toNat)
            (fun s => s.2.1.toNat < szv.toNat ∧ s.1.toNat ≤ szv.toNat)
            (fun _ s hs => wl_blocks_here _ _ _ <|
              wl_swap_block_wp (c_slot := 3) hp3_64 hp3_lt
                (Nat.lt_of_lt_of_le (wl_add_lt_add3 hs) hbd_ar) hmL
                fun ar' m' hrel hm' => head_wp_jump rfl rfl (hJOut (s.1, ar') m' ⟨
                  hrel.imp id fun h => ⟨s.2.1.toNat, hs, hp3_lt,
                    Nat.lt_of_lt_of_le (wl_add_lt_add3 hs) hbd_ar, h⟩, hm'⟩))
            (fun B L s hB hL hs => wl_blocks_here _ _ _ <|
              wl_jnz_ult (va := s.1) (vb := szv) rfl rfl
                (fun hlt =>
                  have hp3i := Nat.lt_of_lt_of_le (wl_add_lt_add3 hlt) hbd_ar
                  wl_ld32_add3_u32 hp3i hmL <|
                  wl_ld_val_sgn0_jnz (hlits_v s.1.toNat hlt hp3i) (sep_rot2 hmL)
                    (head_wp_jump rfl rfl (hB (s.1, s.1, s.2.2) hlt))
                    (wl_rank_iter_step_wp hRank hp3i
                      (hlits_v s.1.toNat hlt hp3i) (hlits_l s.1.toNat hlt hp3i) hlt hs.1 hmL
                      fun ib r hib =>
                        have hni := wl_bv32_add1_toNat hlt
                        hL (s.1 + 1#32, ib, r) (hni.symm ▸ wl_sub_succ_lt hlt)
                          ⟨hib, hni.symm ▸ Nat.succ_le_of_lt hlt⟩))
                (fun _ => head_wp_jump rfl rfl (hB s hs.1)))
            (fun _ L _ hL => head_wp_jump rfl rfl (hL (1#32, 0#32, r0) ⟨h0_sz, h1_sz⟩)))))
      (head_wp_jump rfl rfl (hJOut (1#32, arL) ml ⟨Or.inl rfl, hmL⟩))

private theorem wl_rank0_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    (Q : Post []) (X : XPost) (F_cur : List (List Nat)) (hp p : BitVec 64)
    (h : FullHdr) (ar0 : List (BitVec 32)) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (R : Mem 64 → Prop) (wlenL wuL : BitVec 64) (arL wvecL wstkL wsortL : List (BitVec 32))
    (szv : BitVec 32) (tail : BitVec 32 → Expr Val Cont []) (ml : Mem 64)
    (hB : WLBase F_cur hp h ar0 vals lvl R p.toNat wlenL wuL arL wvecL wstkL wsortL ml)
    (hpL : p.toNat ∈ arenaClauseRefs arL h.arena_len.toNat)
    (hszL : arenaClauseSize arL p.toNat = szv.toNat) (hngL : arenaClauseGarb arL p.toNat = false)
    (hPostRank : ∀ (ii : BitVec 32) ar1 m',
      WLRankPost F_cur hp h ar0 vals lvl R wlenL wuL wvecL wstkL wsortL p.toNat szv.toNat ar1 m' →
        wp Γ Q X (tail ii) m') :
    wp Γ Q X (wlRank0Ast h.arena h.values h.level p szv tail) ml := by
  have hB1 := hB.1; have hB2 := hB.2
  have hokL := hB1.1.1; have haL := hB1.1.2
  have hsz3 : 3 ≤ szv.toNat := hszL ▸ (haL.refs_wf p.toNat hpL).2.1
  have hbdL : p.toNat + 3 + arenaClauseSize arL p.toNat ≤ arL.length := wl_ar_bd hokL haL hpL
  have hbd_sz : p.toNat + 3 + szv.toNat ≤ arL.length := hszL ▸ hbdL
  have hp3_64 : p.toNat + 3 < 2 ^ 64 :=
    wl_add_k_lt64 (Nat.le_trans (Nat.le_add_right _ _) (hokL.ar_len ▸ hbd_sz)) hokL.arena_cap_lt
  refine wl_rank0_core_wp Γ hRank hsz3 hbd_sz hp3_64
    (fun k hk _ => hokL.vals_len.symm ▸
      wl_lit_lt_2mv (wl_lit_lt_of_idx haL hpL hngL hbdL (hszL.symm ▸ hk)) hokL.cur_vars_le)
    (fun k hk _ => hokL.lvl_len.symm ▸
      wl_lit_div2_lt (wl_lit_lt_of_idx haL hpL hngL hbdL (hszL.symm ▸ hk)) hokL.cur_vars_le)
    (wlRank_box hB2.2) fun ii ar' m' hrel hm' => hPostRank ii ar' m' ?_
  rcases hrel with h_eq | ⟨b, hb_lt, _, _, h_eq⟩
  · subst ar'; exact ⟨hB1, ⟨⟨hB2.1, hpL⟩, ⟨⟨hszL, hngL⟩, hm'⟩⟩⟩
  · subst ar'
    exact wl_rank_swap_step hokL haL hB1.2.1 hB1.2.2 hB2.1 hpL hszL hngL (a := 0) (b := b)
      (hszL.symm ▸ Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz3) (hszL.symm ▸ hb_lt) hm'

/-! ## 4. Folded Main AST, Loop Step & Main Theorem (`kissat_watch_large_clauses_wp`) -/

private noncomputable def wlLoopBodyAst (hp ar vals lvl p : BitVec 64)
    (Js Js1 : Cont [i64]) : Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 48, ())) fun p5 => .load i64 (.var p5.fst) fun ld3 =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p, .var ld3, ())) fun p6 =>
  .jnz (.var p6.fst)
    (.let_ (Op.mk (.mul i64) (.var p, .imm 4, ())) fun p7 =>
    .let_ (Op.mk (.add i64) (.var ar, .var p7.fst, ())) fun p8 =>
    .load i32 (.var p8.fst) fun ld4 =>
    wlLdArK ar p 2 fun ld5 =>
    .let_ (Op.mk (.trunc 64 32) (.var p, ())) fun p12 =>
    .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next" (.var hp, .var p12.fst, ())
      fun p13 =>
    .let_ (Op.mk (.zext 32 64) (.var p13.fst, ())) fun p14 =>
    .group (fun (_ : Tup Cont [[]]) =>
      .cons (fun _ =>
        .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var p14.fst, .var p, ())) fun pc =>
        .jnz (.var pc.fst) (.jump Js (.var p, ())) (.jump Js1 (.var p14.fst, ())))
        .nil) fun JsSkip =>
    .let_ (Op.mk (.and i32) (.var ld4, .imm 524288, ())) fun p15 =>
    .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p15.fst, .imm 0, ())) fun p16 =>
    .jnz (.var p16.fst)
      (.let_ (Op.mk (.cmp .uge i32 .bool rfl) (.var ld5, .imm 3, ())) fun p17 =>
      .jnz (.var p17.fst)
        (.let_ (Op.mk (.add i64) (.var p, .imm 3, ())) fun p18 =>
        .let_ (Op.mk (.zext 32 64) (.var ld5, ())) fun p19 =>
        .let_ (Op.mk (.add i64) (.var p18.fst, .var p19.fst, ())) fun p20 =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 48, ())) fun p21 =>
        .load i64 (.var p21.fst) fun ld6 =>
        .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var p20.fst, .var ld6, ())) fun p22 =>
        .jnz (.var p22.fst)
          (wlRank0Ast ar vals lvl p ld5 fun ii =>
            wlRank1Ast ar vals lvl p ld5 ii (wlPushClauseAst hp ar p JsSkip.fst))
          (.jump JsSkip.fst ()))
        (.jump JsSkip.fst ()))
      (.jump JsSkip.fst ()))
    (.jump Js (.var p, ()))

private noncomputable def wlMainAst (hp : BitVec 64) : Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 112, ())) fun p1 => .load i64 (.var p1.fst) fun ar =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 64, ())) fun p2 => .load i64 (.var p2.fst) fun vals =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 80, ())) fun p3 => .load i64 (.var p3.fst) fun lvl =>
  .group (fun (_ : Tup Cont [[i64]]) => .cons (fun _ => .ret ()) .nil) fun Js =>
  .group (fun (Js1 : Tup Cont [[i64]]) =>
    .cons (fun p4 => wlLoopBodyAst hp ar vals lvl p4.fst Js.fst Js1.fst) .nil) fun Js1 =>
  .jump Js1.fst (.imm 0, ())

private theorem wl_loop_step_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec)
    (Q : Post []) (X : XPost) (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (ar0 : List (BitVec 32)) (vals0 : List (BitVec 8)) (lvl0 : List (BitVec 32))
    (R : Mem 64 → Prop) (B L : Cont [i64]) (p wlenL wuL : BitVec 64)
    (arL wvecL wstkL wsortL : List (BitVec 32)) (ml : Mem 64)
    (hB : ∀ wlenE wuE arE wvecE wstkE wsortE mE,
      WLBase F_cur hp h ar0 vals0 lvl0 R h.arena_len.toNat wlenE wuE arE wvecE wstkE wsortE mE →
      B (p, ()) mE)
    (hL : ∀ p' wlen' wu' ar' wvec' wstk' wsort' m',
      h.arena_len.toNat - p'.toNat < h.arena_len.toNat - p.toNat →
      WLInv F_cur hp h ar0 vals0 lvl0 R p' wlen' wu' ar' wvec' wstk' wsort' m' → L (p', ()) m')
    (hInv : WLInv F_cur hp h ar0 vals0 lvl0 R p wlenL wuL arL wvecL wstkL wsortL ml)
    (hQ : WLPostQ F_cur hp h ar0 vals0 lvl0 R Q) :
    wp Γ Q X (wlLoopBodyAst hp h.arena h.values h.level p B L) ml := by
  have hB0 := hInv.1; have hpL := hInv.2
  have hokL := hB0.1.1.1; have haL := hB0.1.1.2; have hpermL := hB0.2.1; have hmL := hB0.2.2
  have hac_lt : h.arena_cap.toNat < 2 * dimacsBound := hokL.arena_cap_lt
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hokL.arena_len_le
  have harL_len : arL.length = h.arena_cap.toNat := hokL.ar_len
  unfold wlLoopBodyAst
  refine wl_ld_hdr (by decide) (FullHdr.slice_arena_len (pushWatchHdr h wlenL wuL)) hmL <|
    wl_jnz_ult rfl rfl (fun hp_lt => ?_) (fun hnot_lt => ?_)
  · have hp_mem : p.toNat ∈ arenaClauseRefs arL h.arena_len.toNat :=
      hpL.resolve_left (Nat.ne_of_lt hp_lt)
    have hpwf := haL.refs_wf p.toNat hp_mem
    have hbdL : p.toNat + 3 + arenaClauseSize arL p.toNat ≤ arL.length := wl_ar_bd hokL haL hp_mem
    have hp_ar : p.toNat < arL.length :=
      Nat.lt_of_lt_of_le (wl_add_k_lt_add3 (by decide : 0 < 3)) hbdL
    have hp2_ar : p.toNat + 2 < arL.length :=
      Nat.lt_of_lt_of_le (wl_add_k_lt_add3 (by decide : 2 < 3)) hbdL
    have hp2_64 : p.toNat + 2 < 2 ^ 64 := wl_add_k_lt64 (Nat.le_of_lt (harL_len ▸ hp2_ar)) hac_lt
    have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat
      (wl_dimacs_lt32 (Nat.lt_trans hp_lt (Nat.lt_of_le_of_lt hal_le hac_lt)))
    have hnb := arenaNextOff_bounds (ar := arL) (alen := h.arena_len.toNat) hpwf.1
    have hnp_lt32 : arenaNextOff arL h.arena_len.toNat p.toNat < 2 ^ 32 :=
      wl_dimacs_lt32 (Nat.lt_of_le_of_lt hnb.2 (Nat.lt_of_le_of_lt hal_le hac_lt))
    let np32 := BitVec.ofNat 32 (arenaNextOff arL h.arena_len.toNat p.toNat)
    have hnp_n : (np32.setWidth 64).toNat = arenaNextOff arL h.arena_len.toNat p.toNat := by
      dsimp only [np32]; rw [Common.bv32_setWidth64_toNat, bv32_ofNat_toNat hnp_lt32]
    have hnp_gt : p.toNat < (np32.setWidth 64).toNat :=
      hnp_n.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hnb.1
    have hnp_mem : (np32.setWidth 64).toNat = h.arena_len.toNat ∨
        (np32.setWidth 64).toNat ∈ arenaClauseRefs arL h.arena_len.toNat :=
      hnp_n.symm ▸ arenaClauseRefs_next_mem haL hp_mem
    have haOk : ArenaOk (pushWatchHdr h wlenL wuL) arL :=
      ⟨hal_le, harL_len, Nat.lt_trans hac_lt (by decide)⟩
    refine wl_outer_prep hNext haOk hp_ar hp2_64 hp2_ar hmL (by rw [hp32]) <|
      wp_join_state0 (α := (BitVec 64 × BitVec 64) ×
          ((List (BitVec 32) × List (BitVec 32)) × (List (BitVec 32) × List (BitVec 32))))
        (fun b mJ => WLBase F_cur hp h ar0 vals0 lvl0 R (p.toNat + 1)
          b.1.1 b.1.2 b.2.1.1 b.2.1.2 b.2.2.1 b.2.2.2 mJ)
        (fun _ b mJ hJ => wl_blocks_here _ _ _ <|
          wl_jnz_ule (va := np32.setWidth 64) (vb := p) rfl rfl
            (fun hle => absurd hle (Nat.not_le.mpr hnp_gt))
            (fun _ => head_wp_jump rfl rfl <|
              hL (np32.setWidth 64) b.1.1 b.1.2 b.2.1.1 b.2.1.2 b.2.2.1 b.2.2.2 mJ
                (Nat.sub_lt_sub_left hp_lt hnp_gt)
                ⟨wlBase_mono_q (Nat.succ_le_of_lt hnp_gt) hJ,
                  hnp_mem.imp id (fun hmr => (hJ.2.1.1.trans hpermL.1.symm).symm ▸ hmr)⟩))
        fun JSkip hSkip => wl_outer_guard_step hmL (fun hgarb0 _ => ?_)
          (head_wp_jump rfl rfl <| hSkip ((wlenL, wuL), ((arL, wvecL), (wstkL, wsortL))) ml
            (wlBase_mono_q (Nat.le_succ _) hB0))
    have hng : arenaClauseGarb arL p.toNat = false := by
      unfold arenaClauseGarb arenaHdr
      rw [List.getElem?_eq_getElem hp_ar, Option.getD_some, bne_eq_false_iff_eq]; exact hgarb0
    have hsz_eq : arenaClauseSize arL p.toNat = (arL[p.toNat + 2]'hp2_ar).toNat := by
      unfold arenaClauseSize; rw [List.getElem?_eq_getElem hp2_ar, Option.getD_some]
    exact wl_rank0_wp Γ hRank Q X F_cur hp p h ar0 vals0 lvl0 R wlenL wuL arL wvecL wstkL wsortL
      (arL[p.toNat + 2]'hp2_ar)
      (fun ii => wlRank1Ast h.arena h.values h.level p (arL[p.toNat + 2]'hp2_ar) ii
        (wlPushClauseAst hp h.arena p JSkip))
      ml hB0 hp_mem hsz_eq hng fun ii ar1 m2 hR1 =>
        wl_rank1_wp Γ hRank Q X F_cur hp p h ar0 vals0 lvl0 R wlenL wuL ar1 wvecL wstkL wsortL
          (arL[p.toNat + 2]'hp2_ar) ii (wlPushClauseAst hp h.arena p JSkip) m2 hR1
          fun arR m3 hR2 =>
            wl_push_clause_wp Γ hPush Q X F_cur hp p h ar0 vals0 lvl0 R wlenL wuL arR wvecL wstkL
              wsortL (arL[p.toNat + 2]'hp2_ar).toNat JSkip m3 hR2
              (fun wl wu ar' wv ws wt m' hb => hSkip ((wl, wu), ((ar', wv), (ws, wt))) m' hb) hQ
  · have hp_eq : p.toNat = h.arena_len.toNat := hpL.resolve_right fun hmem =>
      hnot_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
        (haL.refs_wf _ hmem).1)
    exact head_wp_jump rfl rfl <| hB wlenL wuL arL wvecL wstkL wsortL ml (hp_eq ▸ hB0)

/-- WP soundness proof for `kissat_watch_large_clauses`. -/
public theorem kissat_watch_large_clauses_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec) :
    ∀ a m Q X, watchLargeClausesSpec a m Q X →
      Func.wp Γ kissat_watch_large_clauses_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F_cur, ar0, vals0, lvl0, wvec0, wstk0, wsort0, R,
      hok0, ha0, hnd0, hsrch0, hw0, hpairs0, hm0, hQ_raw⟩
  have hQ : WLPostQ F_cur hp h ar0 vals0 lvl0 R Q :=
    fun oom' wlen' wu' ar' wvec' wstk' wsort' m' h1 h2 h3 h4 h5 h6 hm' =>
      hQ_raw oom' wlen' wu' ar' wvec' wstk' wsort' m' h1 h2 h3 h4 h5 h6 (wlMem_to_spec hm')
  have hm0' : WLMem hp h h ar0 vals0 lvl0 wvec0 wstk0 wsort0 R m := wlMem_of_spec hm0
  let BaseSt := (BitVec 64 × BitVec 64) ×
    ((List (BitVec 32) × List (BitVec 32)) × (List (BitVec 32) × List (BitVec 32)))
  refine wl_func_wp_congr (e := wlMainAst hp) rfl <| wl_entry_hdrs hm0' rfl <|
    wp_while_break_state (brkTs := [i64]) (lpTs := [i64])
      (α := BitVec 64 × BaseSt) (β := BitVec 64 × BaseSt)
      (fun s => (s.1, ()))
      (fun s mE => WLBase F_cur hp h ar0 vals0 lvl0 R h.arena_len.toNat
        s.2.1.1 s.2.1.2 s.2.2.1.1 s.2.2.1.2 s.2.2.2.1 s.2.2.2.2 mE)
      (fun s => (s.1, ())) (fun s => h.arena_len.toNat - s.1.toNat)
      (fun s ml => WLInv F_cur hp h ar0 vals0 lvl0 R
        s.1 s.2.1.1 s.2.1.2 s.2.2.1.1 s.2.2.1.2 s.2.2.2.1 s.2.2.2.2 ml)
      (fun _ _ mE hE => wl_blocks_here _ _ _ <| head_wp_ret rfl (wlBase_to_postQ hE hQ))
      (fun B L s ml hB hL hInv => wl_blocks_here _ _ _ <|
        wl_loop_step_wp Γ hNext hRank hPush Q X F_cur hp h ar0 vals0 lvl0 R B L
          s.1 s.2.1.1 s.2.1.2 s.2.2.1.1 s.2.2.1.2 s.2.2.2.1 s.2.2.2.2 ml
          (fun wl wu ar' wv ws wt mE hb => hB (s.1, ((wl, wu), ((ar', wv), (ws, wt)))) mE hb)
          (fun p' wl wu ar' wv ws wt m' hlt hi =>
            hL (p', ((wl, wu), ((ar', wv), (ws, wt)))) m' hlt hi) hInv hQ)
      (fun _ L _ hL => head_wp_jump rfl rfl <|
        hL (0#64, ((h.wlen, h.wusable), ((ar0, wvec0), (wstk0, wsort0)))) m ?_)
  have hmem0 : (0#64).toNat = h.arena_len.toNat ∨
      (0#64).toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat := by
    by_cases hz : h.arena_len.toNat = 0
    · exact Or.inl hz.symm
    · exact Or.inr (arenaClauseRefs_zero_mem ha0 (Nat.pos_of_ne_zero hz))
  have hwi0 : WLWatchInv h ar0 wvec0 wstk0 (0#64).toNat :=
    ⟨⟨hnd0, hsrch0⟩,
     ⟨fun _ l hl => by rw [hpairs0 l hl]; exact ⟨List.nodup_nil, fun _ h => nomatch h⟩,
      fun l hl _ hmem => by rw [hpairs0 l hl] at hmem; exact nomatch hmem⟩⟩
  exact ⟨⟨⟨⟨wl_hdr_self h ▸ hok0, ha0⟩, ⟨hw0, wl_hdr_self h ▸ hwi0⟩⟩,
    ⟨arenaPermEq_refl _ _, wl_hdr_self h ▸ hm0'⟩⟩, hmem0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
