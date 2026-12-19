/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.PushDefragHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_defrag_vectors_impl`
(`Proofs.Watch.kissat_defrag_vectors_impl`)

Verifies `Src.Watch.kissat_defrag_vectors_impl_body` against
`Spec.Watch.defragVectorsImplSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Src.Watch

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem dv_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem dv_lt_pred_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem dv_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem dv_le_2mv {x cv mv : Nat} (hx : x ≤ 2 * cv) (hcv : cv ≤ mv) : x ≤ 2 * mv :=
  Nat.le_trans hx (Nat.mul_le_mul_left 2 hcv)
private theorem dv_succ_lt64 {a : Nat} (ha : a < 2 ^ 32) : a + 1 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_right ha 1) (by decide)
private theorem dv_mul2_lt64 {a : Nat} (ha : a < 2 ^ 32) : 2 * a < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left ha (by decide : 0 < 2)) (by decide)
private theorem dv_2a_lt {a cv mv : Nat} (ha : a < 2 * cv) (hcv : cv ≤ mv) : 2 * a < 4 * mv :=
  (Nat.mul_assoc 2 2 mv).symm ▸
    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left 2 hcv)) (by decide)
private theorem dv_2a1_lt {a c m : Nat} (ha : a < 2 * c) (hc : c ≤ m) : 2 * a + 1 < 4 * m := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left 2 hc)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem dv_drop_take_len {α : Type _} {xs : List α} {d k : Nat} (h : d + k ≤ xs.length) :
    ((xs.drop d).take k).length = k :=
  List.length_take_of_le (by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' (Nat.add_comm d k ▸ h))
private theorem dv_bv64_mul4_eq (a : BitVec 64) : BitVec.ofNat 64 (4 * a.toNat) = a * 4#64 :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem dv_bv64_add {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem dv_shl1_add1 {a : BitVec 64} (h : a.toNat < 2 ^ 32) :
    (a <<< (1 : Nat) + 1#64).toNat = 2 * a.toNat + 1 := by
  have h1 : 2 * a.toNat + 1 < 2 ^ 64 := Nat.lt_trans
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)) 1) (by decide)
  rw [BitVec.toNat_add, wt_bv64_shl1 (Nat.lt_of_succ_lt h1),
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h1]
private theorem dv_defragHdr_self (h : FullHdr) : defragHdr h h.wlen = h.set_wusable 0#64 :=
  congrArg (·.set_wusable 0#64) (FullHdr.toBytes_inj (by
    rw [← FullHdr.set_wlen_toBytes, ← FullHdr.slice_wlen h, List.append_assoc,
      show (64 : Nat) = 56 + 8 from rfl, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]))
private theorem dv_sep_swap2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem dv_sep_rot3_in {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m :=
  dv_sep_swap2 (sep_mono_r (fun _ => dv_sep_swap2) h)
private theorem dv_sep_rot3_out {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ (B ⋆ D))) m) : (A ⋆ (B ⋆ (C ⋆ D))) m :=
  sep_mono_r (fun _ => dv_sep_swap2) (dv_sep_swap2 h)
private theorem dv_radix1_mem_in {WV WSTK S1 S2 S3 S4 T : Mem 64 → Prop} {m : Mem 64}
    (h : (WV ⋆ (WSTK ⋆ ((S1 ⋆ S2 ⋆ S3 ⋆ S4) ⋆ T))) m) :
    (WV ⋆ S1 ⋆ S2 ⋆ S3 ⋆ (WSTK ⋆ (S4 ⋆ T))) m := by
  rw [sep_assoc (S1 ⋆ S2 ⋆ S3) S4 T] at h; have h1 := sep_mono_r (fun _ => dv_sep_swap2) h
  rwa [← sep_assoc WV (S1 ⋆ S2 ⋆ S3), ← sep_assoc WV (S1 ⋆ S2) S3, ← sep_assoc WV S1 S2] at h1
private theorem dv_radix1_mem_out {WV WSTK S1 S2 S3 S4 T : Mem 64 → Prop} {m : Mem 64}
    (h : (WV ⋆ S1 ⋆ S2 ⋆ S3 ⋆ (WSTK ⋆ (S4 ⋆ T))) m) :
    (WV ⋆ (WSTK ⋆ ((S1 ⋆ S2 ⋆ S3 ⋆ S4) ⋆ T))) m := by
  rw [sep_assoc WV S1 S2, sep_assoc WV (S1 ⋆ S2) S3, sep_assoc WV (S1 ⋆ S2 ⋆ S3)] at h
  have h1 := sep_mono_r (fun _ => dv_sep_swap2) h; rwa [← sep_assoc (S1 ⋆ S2 ⋆ S3) S4 T] at h1
private theorem dv_radix2_mem_in {WV K1 K2 K3 K4 S1 S2 T : Mem 64 → Prop} {m : Mem 64}
    (h : (WV ⋆ ((K1 ⋆ K2 ⋆ K3 ⋆ K4) ⋆ ((S1 ⋆ S2) ⋆ T))) m) :
    (WV ⋆ S1 ⋆ K2 ⋆ K3 ⋆ (S2 ⋆ (K1 ⋆ (K4 ⋆ T)))) m := by
  have h0 : (WV ⋆ (S1 ⋆ (K2 ⋆ (K3 ⋆ (S2 ⋆ (K1 ⋆ (K4 ⋆ T))))))) m := sep_mono_r (fun _ h1 => by
    rw [sep_assoc (K1 ⋆ K2 ⋆ K3) K4, sep_assoc (K1 ⋆ K2) K3, sep_assoc K1 K2, sep_assoc S1 S2] at h1
    exact dv_sep_rot3_in (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
      dv_sep_rot3_in))) (sep_mono_r (fun _ => sep_mono_r (fun _ => dv_sep_rot3_in))
      (dv_sep_rot3_out h1)))) h
  rwa [← sep_assoc WV S1, ← sep_assoc (WV ⋆ S1) K2, ← sep_assoc (WV ⋆ S1 ⋆ K2) K3] at h0
private theorem dv_radix2_mem_out {WV K1 K2 K3 K4 S1 S2 T : Mem 64 → Prop} {m : Mem 64}
    (h : (WV ⋆ S1 ⋆ K2 ⋆ K3 ⋆ (S2 ⋆ (K1 ⋆ (K4 ⋆ T)))) m) :
    (WV ⋆ ((K1 ⋆ K2 ⋆ K3 ⋆ K4) ⋆ ((S1 ⋆ S2) ⋆ T))) m := by
  rw [sep_assoc (WV ⋆ S1 ⋆ K2) K3, sep_assoc (WV ⋆ S1) K2, sep_assoc WV S1] at h
  exact sep_mono_r (fun _ h1 => by
    have h5 := dv_sep_rot3_in (sep_mono_r (fun _ => sep_mono_r (fun _ => dv_sep_rot3_out))
      (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => dv_sep_rot3_out)))
        (dv_sep_rot3_out h1)))
    rwa [← sep_assoc S1 S2, ← sep_assoc K1 K2, ← sep_assoc (K1 ⋆ K2) K3,
      ← sep_assoc (K1 ⋆ K2 ⋆ K3) K4] at h5) h

private abbrev DefragFullMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))
private def DefragHdrTail (hp : BitVec 64) (h : FullHdr) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ R
private abbrev DefragNoHdrMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.watch_vec wvec ⋆ (array (t := i32) h.watch_stk wstk ⋆
    (array (t := i32) h.wsort wsort ⋆ DefragHdrTail hp h R))
private theorem defragNoHdr_of_full {hp : BitVec 64} {h : FullHdr}
    {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : DefragFullMem hp h wvec wstk wsort R m) : DefragNoHdrMem hp h wvec wstk wsort R m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ => dv_sep_swap2))
    (sep_mono_r (fun _ => dv_sep_swap2) (dv_sep_swap2 hm))
private theorem defragFull_of_noHdr {hp : BitVec 64} {h : FullHdr}
    {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : DefragNoHdrMem hp h wvec wstk wsort R m) : DefragFullMem hp h wvec wstk wsort R m :=
  dv_sep_swap2 (sep_mono_r (fun _ => dv_sep_swap2)
    (sep_mono_r (fun _ => sep_mono_r (fun _ => dv_sep_swap2)) hm))

section StepComb
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

private theorem dv_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem dv_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {off : Nat} {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem dv_st_wlen_wu_ret {h : FullHdr} {hp : BitVec 64} {v : Arg Val i64}
    {R : Mem 64 → Prop} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (((h.set_wlen v.val).set_wusable 0#64).At hp) ⋆ R) m' → Q () m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 56#64, ())) fun p1 =>
      .store (t := i64) v (.var p1.fst)
        (.let_ (Op.mk (.add i64) (.var hp, .imm 464#64, ())) fun p2 =>
          .store (t := i64) (.imm 0#64) (.var p2.fst) (.ret ()))) m :=
  dv_st_hdr (by decide) (FullHdr.slice_wlen h) (FullHdr.set_wlen_toBytes h v.val) hm fun _ hm1 =>
    dv_st_hdr (by decide) (FullHdr.slice_wusable (h.set_wlen v.val))
      (FullHdr.set_wusable_toBytes (h.set_wlen v.val) 0#64) hm1 fun _ hm2 =>
      head_wp_ret rfl (hk _ hm2)

private theorem dv_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (h : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.fst, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl h
private theorem dv_addr {base idx : BitVec 64} {n : Nat}
    {k : Tup Val [i64] → Expr Val Cont []} (hn : idx.toNat = n)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (4 * n), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <| by
      rw [← dv_bv64_mul4_eq, hn]; exact hk
private theorem dv_addr0 {base : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (4 * 0), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 0#32, ())) fun sx =>
      .let_ (Op.mk (.mul i64) (.var sx.fst, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) k) m :=
  head_wp_sext rfl (by decide) <| dv_addr rfl hk
private theorem dv_ld1 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {R : Mem 64 → Prop} {k : BitVec 32 → Expr Val Cont []} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p => .load i32 (.var p.fst) k) m :=
  dv_addr hn <| wp_load_array (t := i32) (by decide) rfl hlt hm hk
private theorem dv_ld1_zext {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont []} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k ((xs[n]'hlt).setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) fun v => .let_ (Op.mk (.zext 32 64) (.var v, ())) k) m :=
  dv_ld1 hn hlt hm <| head_wp_zext (va := xs[n]'hlt) rfl (by decide) hk
private theorem dv_st2 {A R : Mem 64 → Prop} {base : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {k : Expr Val Cont []} (hlt : n < xs.length)
    (hm : (A ⋆ (array (t := i32) base xs ⋆ R)) m)
    (hk : ∀ m', (A ⋆ (array (t := i32) base (xs.set n v.val) ⋆ R)) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (base + BitVec.ofNat 64 (4 * n))) k) m :=
  wp_store_array (t := i32) (by decide) rfl hlt (dv_sep_swap2 hm) fun m' hm' =>
    hk m' (dv_sep_swap2 hm')
private theorem dv_st3 {A B R : Mem 64 → Prop} {base : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {k : Expr Val Cont []} (hlt : n < xs.length)
    (hm : (A ⋆ (B ⋆ (array (t := i32) base xs ⋆ R))) m)
    (hk : ∀ m', (A ⋆ (B ⋆ (array (t := i32) base (xs.set n v.val) ⋆ R))) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (base + BitVec.ofNat 64 (4 * n))) k) m :=
  wp_store_array (t := i32) (by decide) rfl hlt (dv_sep_rot3_in hm) fun m' hm' =>
    hk m' (dv_sep_rot3_out hm')
private theorem dv_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m := head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem dv_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m := head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem dv_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m := head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem dv_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m := head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem dv_zext_shl1 {lit : BitVec 32} {n : Nat}
    {k : Tup Val [i64] → Expr Val Cont []} (hlit : lit.toNat = n)
    (hk : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n →
      (BitVec.ofNat 64 (2 * n) + 1#64).toNat = 2 * n + 1 →
      wp Γ Q X (k (BitVec.ofNat 64 (2 * n), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var lit, ())) fun l64 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var l64.fst, .var s.fst, ())) k) m :=
  head_wp_zext (va := lit) rfl (by decide) <| dv_shl1 <| by
    have he : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (dv_mul2_lt64 (hlit ▸ lit.isLt))]
    have ho : (BitVec.ofNat 64 (2 * n) + 1#64).toNat = 2 * n + 1 := by
      have h21 : 2 * n + 1 < 2 ^ 64 := Nat.lt_trans
        (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hlit ▸ lit.isLt) (by decide : 0 < 2)) 1)
        (by decide)
      rw [dv_bv64_add (by rw [he]; exact h21), he]; rfl
    have heq : lit.setWidth 64 <<< (1 : Nat) = BitVec.ofNat 64 (2 * n) :=
      BitVec.eq_of_toNat_eq (by
        rw [wt_bv64_shl1 (by rw [wt_bv32_setWidth64]; exact dv_mul2_lt64 lit.isLt),
          wt_bv32_setWidth64, hlit, he])
    exact heq ▸ hk he ho
private theorem dv_radix1_branch {h : FullHdr} {hp n : BitVec 64} {R : Mem 64 → Prop}
    {e₁ e₂ : Expr Val Cont []} (hb : WatchHdrBounds h) (hn_2mv : n.toNat ≤ 2 * h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ R) m) (hT : 2 * n.toNat + 256 ≤ 2 * h.max_vars.toNat → wp Γ Q X e₁ m)
    (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s1 =>
      .let_ (Op.mk (.shl i64) (.var n, .var s1.fst, ())) fun n2 =>
      .let_ (Op.mk (.add i64) (.var n2.fst, .imm 256#64, ())) fun lhs =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 768#64, ())) fun pm =>
      .load i64 (.var pm.fst) fun mv => .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s2 =>
      .let_ (Op.mk (.shl i64) (.var mv, .var s2.fst, ())) fun rhs =>
      .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var lhs.fst, .var rhs.fst, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m := by
  have hmv31 := wt_watchHdrBounds_max_vars_lt32 hb; have hn31 := Nat.lt_of_le_of_lt hn_2mv hmv31
  have h2n64 := dv_mul2_lt64 (Nat.lt_trans hn31 (by decide))
  refine dv_shl1 <| head_wp_add rfl rfl <| dv_ld_hdr (by decide) (FullHdr.slice_max_vars h) hm <|
    dv_shl1 <| dv_jnz_ule (fun hr => hT ?_) (fun _ => hF)
  change ((n <<< (1 : Nat)) + 256#64).toNat ≤ (h.max_vars <<< (1 : Nat)).toNat at hr
  rwa [dv_bv64_add (by
      rw [wt_bv64_shl1 h2n64, show (256#64 : BitVec 64).toNat = 256 from rfl]
      exact Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hn31 (by decide)) 256)
        (by decide)), wt_bv64_shl1 h2n64, show (256#64 : BitVec 64).toNat = 256 from rfl,
    wt_bv64_shl1 (Nat.lt_trans hmv31 (by decide))] at hr
private theorem dv_radix2_branch {h : FullHdr} {hp n : BitVec 64} {R : Mem 64 → Prop}
    {e₁ e₂ : Expr Val Cont []} (hb : WatchHdrBounds h) (hn32 : n.toNat < 2 ^ 32)
    (hm : (Eq (h.At hp) ⋆ R) m)
    (hT : h.wlen.toNat + n.toNat + 256 ≤ h.wcap.toNat → wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 40#64, ())) fun p1 =>
      .load i64 (.var p1.fst) fun wc =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 56#64, ())) fun p2 =>
      .load i64 (.var p2.fst) fun wl =>
      .let_ (Op.mk (.sub i64) (.var wc, .var wl, ())) fun diff =>
      .let_ (Op.mk (.add i64) (.var n, .imm 256#64, ())) fun rhs =>
      .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var diff.fst, .var rhs.fst, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m := by
  refine dv_ld_hdr (by decide) (FullHdr.slice_wcap h) hm <|
    dv_ld_hdr (by decide) (FullHdr.slice_wlen h) hm <|
    head_wp_sub rfl rfl <| head_wp_add rfl rfl <|
    head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun ht => hT ?_) (fun _ => hF)
  have hr : (n + 256#64).toNat ≤ (h.wcap - h.wlen).toNat := of_decide_eq_true ht
  rw [dv_bv64_add (Nat.lt_trans (Nat.add_lt_add_right hn32 256) (by decide)),
    show (256#64 : BitVec 64).toNat = 256 from rfl,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hb.wlen_le)] at hr
  rw [Nat.add_assoc, Nat.add_comm h.wlen.toNat]; exact (Nat.le_sub_iff_add_le hb.wlen_le).mp hr

end StepComb

/-! ## 1. Pure State Invariants & Helpers (Zero-Existential State-Indexed Loops) -/

private abbrev ScanSt :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Bool × List (BitVec 32) × List (BitVec 32)
private abbrev ListPair := List (BitVec 32) × List (BitVec 32)
private abbrev CompSt := BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)
private abbrev DefragPost (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (Q : Post []) : Prop :=
  ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
    let h' := defragHdr h wlen'; let vs' := wpSet vs wvec' wstk' wsort'
    WatchHdrBounds h' → ArrLensOk h' watchPushArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
      (∀ l < 2 * h.cur_vars.toNat, watchSize wvec' l = watchSize vs.watch_vec l ∧
        ∀ k < watchSize vs.watch_vec l,
          wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' → Q () m'

private def ScanPure (h : FullHdr) (vs : ArrVals) (n l max_off prev_off : Nat) (sorted : Bool)
    (wvec1 wsort1 : List (BitVec 32)) : Prop :=
  (l ≤ 2 * h.cur_vars.toNat ∧ n ≤ l ∧ max_off ≤ h.wcap.toNat ∧ prev_off ≤ max_off) ∧
  (wvec1.length = 4 * h.max_vars.toNat ∧ wsort1.length = 2 * h.max_vars.toNat) ∧
  ((∀ j < 2 * h.cur_vars.toNat, wvec1[2 * j + 1]? = vs.watch_vec[2 * j + 1]?) ∧
   (∀ j < 2 * h.cur_vars.toNat,
     0 < watchSize vs.watch_vec j → wvec1[2 * j]? = vs.watch_vec[2 * j]?) ∧
   (∀ j < l, watchSize vs.watch_vec j = 0 → wvec1[2 * j]? = some 0#32)) ∧
  (WsCovers wsort1 n l (watchSize vs.watch_vec) ∧
   (∀ j < n, watchOff vs.watch_vec (wsVal wsort1 j) ≤ max_off) ∧
   (sorted = true → SortedRange (watchOff vs.watch_vec) wsort1 0 n ∧
     ∀ j < n, watchOff vs.watch_vec (wsVal wsort1 j) ≤ prev_off))
private def SortPure (h : FullHdr) (vs : ArrVals) (n : Nat) (wstk2 wsort2 : List (BitVec 32)) :
    Prop :=
  (wstk2.length = h.wcap.toNat ∧ wsort2.length = 2 * h.max_vars.toNat) ∧
  (∀ i < h.wlen.toNat, wstk2[i]? = vs.watch_stk[i]?) ∧
  WsCovers wsort2 n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec) ∧
  SortedRange (watchOff vs.watch_vec) wsort2 0 n
private def HeapPure (h : FullHdr) (vs : ArrVals) (wvec1 wsB : List (BitVec 32)) (n st : Nat) :
    Prop :=
  (st ≤ n ∧ wsB.length = 2 * h.max_vars.toNat) ∧
  WsCovers wsB n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec) ∧ WsortMaxHeap wvec1 wsB st n
private def ExtractPure (h : FullHdr) (vs : ArrVals) (wvec1 wsE : List (BitVec 32)) (n e : Nat) :
    Prop :=
  (e < n ∧ wsE.length = 2 * h.max_vars.toNat) ∧
  (WsCovers wsE n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec) ∧
   WsortMaxHeap wvec1 wsE 0 (e + 1)) ∧
  (SplitLe (watchOff wvec1) wsE (e + 1) n ∧ SortedRange (watchOff wvec1) wsE (e + 1) n)
private def CompactPure (h : FullHdr) (vs : ArrVals) (wsort2 wvecC wstkC : List (BitVec 32))
    (n p i : Nat) : Prop :=
  (1 ≤ p ∧ p ≤ h.wlen.toNat ∧ i ≤ n ∧ (i < n → p ≤ watchOff vs.watch_vec (wsVal wsort2 i))) ∧
  (wvecC.length = 4 * h.max_vars.toNat ∧ wstkC.length = h.wcap.toNat) ∧
  DefragCopied h.cur_vars.toNat vs.watch_vec vs.watch_stk wvecC wstkC wsort2 p i n
private def CopyPure (h : FullHdr) (vs : ArrVals) (wsort2 wvecD wstkD : List (BitVec 32))
    (i p n : Nat) : Prop :=
  (wvecD.length = 4 * h.max_vars.toNat ∧ wstkD.length = h.wcap.toNat) ∧
  DefragCopied h.cur_vars.toNat vs.watch_vec vs.watch_stk wvecD wstkD wsort2
    (p + watchSize vs.watch_vec (wsVal wsort2 i)) (i + 1) n
private def KLoopPure (h : FullHdr) (vs : ArrVals) (wstkC wsort2 wstkK : List (BitVec 32))
    (i p k : Nat) : Prop :=
  (k ≤ watchSize vs.watch_vec (wsVal wsort2 i) ∧ wstkK.length = h.wcap.toNat) ∧
  ((∀ idx < p, wstkK[idx]? = wstkC[idx]?) ∧
   (∀ idx, watchOff vs.watch_vec (wsVal wsort2 i) + k ≤ idx → wstkK[idx]? = wstkC[idx]?)) ∧
  ((∀ r < k, wstkK[p + r]? = vs.watch_stk[watchOff vs.watch_vec (wsVal wsort2 i) + r]?) ∧
   (∀ r, k ≤ r → r < watchSize vs.watch_vec (wsVal wsort2 i) →
     wstkK[watchOff vs.watch_vec (wsVal wsort2 i) + r]? =
       vs.watch_stk[watchOff vs.watch_vec (wsVal wsort2 i) + r]?))

section DefragHelpers
variable {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}

private theorem defrag_arrset_mem {wlen' : BitVec 64} {wvec wstk wsort : List (BitVec 32)}
    {m : Mem 64} (hm : (Eq ((defragHdr h wlen').At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))) m) :
    (Eq ((defragHdr h wlen').At hp) ⋆ ArrSet (defragHdr h wlen') watchPushArrs
      (wpSet vs wvec wstk wsort) ⋆ R) m := by
  rw [wpArrSet_eq h (defragHdr h wlen') (wt_defragHdr_cfgEq h wlen') vs,
    sep_assoc, sep_assoc, sep_assoc]; exact hm
private theorem defrag_perm_take_of_suf {ws' ws : List (BitVec 32)} {lo k e : Nat}
    (hp : ws'.Perm ws) (he : e ≤ k) (hs : ∀ i, i < lo ∨ e ≤ i → ws'[i]? = ws[i]?) :
    (ws'.take k).Perm (ws.take k) :=
  list_perm_take_of_drop_eq hp (List.ext_getElem? fun i => by
    rw [List.getElem?_drop, List.getElem?_drop]
    exact hs (k + i) (Or.inr (Nat.le_trans he (Nat.le_add_right _ _))))
private theorem defrag_scan_init_pure (hl : ArrLensOk h watchPushArrs vs) :
    ScanPure h vs 0 0 0 0 true vs.watch_vec vs.wsort := by
  have hz : ∀ {P : Prop} {j : Nat}, j < 0 → P := fun hj => absurd hj (Nat.not_lt_zero _)
  exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
    ⟨wt_arrLensOk_watch_vec hl, wt_arrLensOk_wsort hl⟩,
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ hj _ => hz hj⟩,
    ⟨⟨fun _ hj => hz hj, fun _ hj => hz hj, fun _ hj _ => hz hj⟩, fun _ hj => hz hj,
     fun _ => ⟨fun _ _ _ _ hj => hz hj, fun _ hj => hz hj⟩⟩⟩
private theorem defrag_scan_zero_pure {n l max_off prev_off : BitVec 64} {sorted : Bool}
    {wvec1 wsort1 : List (BitVec 32)} (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hl_lt : l.toNat < 2 * h.cur_vars.toNat)
    (hpure : ScanPure h vs n.toNat l.toNat max_off.toNat prev_off.toNat sorted wvec1 wsort1)
    (hsz0 : watchSize vs.watch_vec l.toNat = 0) (hlp1 : (l + 1#64).toNat = l.toNat + 1) :
    ScanPure h vs n.toNat (l + 1#64).toNat max_off.toNat prev_off.toNat sorted
      (wvec1.set (2 * l.toNat) 0#32) wsort1 := by
  obtain ⟨⟨_, hn_le, hmax_le, hprev_le⟩, ⟨hwv1, hws1⟩, ⟨hsz1, hoff1, hzero1⟩,
    ⟨hcov1, hmax_elt, hsrt1⟩⟩ := hpure
  have hset := wvec_set_even_eq (wvec := wvec1) (l := l.toNat) (v := 0#32)
    (hwv1.symm ▸ dv_2a_lt hl_lt hcv_le)
  exact ⟨⟨hlp1.symm ▸ Nat.succ_le_of_lt hl_lt, hlp1.symm ▸ Nat.le_trans hn_le (Nat.le_succ _),
      hmax_le, hprev_le⟩, ⟨List.length_set.trans hwv1, hws1⟩,
    ⟨fun j hj => (hset j).1.trans (hsz1 j hj),
     fun j hj hp => ((hset j).2.1 fun heq => Nat.ne_of_gt hp (heq ▸ hsz0)).trans (hoff1 j hj hp),
     fun j hj hzj => by
       by_cases hjl : j = l.toNat
       · subst hjl; exact (hset l.toNat).2.2
       · exact ((hset j).2.1 hjl).trans (hzero1 j (dv_lt_pred_ne (hlp1 ▸ hj) hjl) hzj)⟩,
    ⟨by rw [hlp1]; exact ⟨fun i hi => ⟨Nat.lt_succ_of_lt (hcov1.1 i hi).1, (hcov1.1 i hi).2⟩,
       hcov1.2.1, fun j hj hzj => by
         by_cases hjl : j = l.toNat
         · exact absurd hzj (by rw [hjl, hsz0]; exact Nat.not_lt_zero _)
         · exact hcov1.2.2 j (dv_lt_pred_ne hj hjl) hzj⟩, hmax_elt, hsrt1⟩⟩
private theorem defrag_scan_pos_pure {n l max_off prev_off new_max off64 : BitVec 64}
    {sorted new_sorted : Bool} {wvec1 wsort1 : List (BitVec 32)}
    (hl_lt : l.toNat < 2 * h.cur_vars.toNat) (hn_ws : n.toNat < wsort1.length)
    (hpure : ScanPure h vs n.toNat l.toNat max_off.toNat prev_off.toNat sorted wvec1 wsort1)
    (hszp : 0 < watchSize vs.watch_vec l.toNat)
    (hoff64 : off64.toNat = watchOff vs.watch_vec l.toNat)
    (hlp1 : (l + 1#64).toNat = l.toNat + 1) (hnp1 : (n + 1#64).toNat = n.toNat + 1)
    (htr : (l.setWidth 32).toNat = l.toNat)
    (hnm : max_off.toNat ≤ new_max.toNat ∧ watchOff vs.watch_vec l.toNat ≤ new_max.toNat ∧
      new_max.toNat ≤ h.wcap.toNat)
    (hsrt : new_sorted = true → sorted = true ∧ prev_off.toNat ≤ watchOff vs.watch_vec l.toNat) :
    ScanPure h vs (n + 1#64).toNat (l + 1#64).toNat new_max.toNat off64.toNat new_sorted
      wvec1 (wsort1.set n.toNat (l.setWidth 32)) := by
  obtain ⟨⟨_, hn_le, _, _⟩, ⟨hwv1, hws1⟩, ⟨hsz1, hoff1, hzero1⟩, ⟨hcov1, hmax_elt, hsrt1⟩⟩ := hpure
  have hws_at : ∀ k, wsVal (wsort1.set n.toNat (l.setWidth 32)) k =
      if k = n.toNat then l.toNat else wsVal wsort1 k := fun k => by
    unfold wsVal; by_cases hk : k = n.toNat
    · subst hk; rw [List.getElem?_set_self hn_ws, Option.getD_some, htr, ite_eq_left rfl]
    · rw [List.getElem?_set_ne (Ne.symm hk), ite_eq_right hk]
  refine ⟨⟨hlp1.symm ▸ Nat.succ_le_of_lt hl_lt, hnp1.symm ▸ hlp1.symm ▸ Nat.succ_le_succ hn_le,
      hnm.2.2, hoff64.symm ▸ hnm.2.1⟩, ⟨hwv1, List.length_set.trans hws1⟩,
    ⟨hsz1, hoff1, fun j hj hzj => by
      by_cases hjl : j = l.toNat
      · exact absurd hszp (by rw [← hjl, hzj]; exact Nat.not_lt_zero _)
      · exact hzero1 j (dv_lt_pred_ne (hlp1 ▸ hj) hjl) hzj⟩,
    ⟨by rw [hlp1, hnp1]; exact defrag_scan_step_cov htr hcov1 hn_ws hszp,
     fun j hj => by
       rw [hws_at]; by_cases hjn : j = n.toNat
       · subst hjn; rw [ite_eq_left rfl]; exact hnm.2.1
       · rw [ite_eq_right hjn]
         exact Nat.le_trans (hmax_elt j (dv_lt_pred_ne (hnp1 ▸ hj) hjn)) hnm.1,
     fun hns => by
       obtain ⟨hs_old, hge_prev⟩ := hsrt hns
       rw [hnp1, hoff64]; exact defrag_scan_step_sorted htr hn_ws hsrt1 hge_prev hs_old⟩⟩
private theorem defrag_radix1_call {wvec1 wsort1 : List (BitVec 32)}
    {n max_off prev_off : BitVec 64} {sorted : Bool} {m1 : Mem 64} {Q' : Post []} {X : XPost}
    (hb : WatchHdrBounds h) (hl : ArrLensOk h watchPushArrs vs)
    (hpure : ScanPure h vs n.toNat (2 * h.cur_vars.toNat) max_off.toNat prev_off.toNat sorted
      wvec1 wsort1) (h2n_le : 2 * n.toNat + 256 ≤ 2 * h.max_vars.toNat)
    (hm1 : DefragNoHdrMem hp h wvec1 vs.watch_stk wsort1 R m1)
    (hk : ∀ st : ListPair, ∀ m', SortPure h vs n.toNat st.1 st.2 ∧
      DefragNoHdrMem hp h wvec1 st.1 st.2 R m' → Q' () m') :
    vectorRadixSortSpec (h.watch_vec, h.wsort, h.wsort + n * 4#64,
      h.wsort + (n <<< (1 : Nat)) * 4#64, n, max_off, ()) m1 Q' X := by
  obtain ⟨⟨_, hn_le, hmax_le, _⟩, ⟨hwv1, hws1⟩, ⟨_, hoff1, _⟩, ⟨hcov1, hmax_elt, _⟩⟩ := hpure
  have hmv31 := wt_watchHdrBounds_max_vars_lt32 hb; have hn_lt := dv_le_2mv hn_le hb.cur_vars_le
  have hn_ws : n.toNat ≤ wsort1.length := hws1.symm ▸ hn_lt
  have hlen_w := List.length_take_of_le hn_ws
  have hlen_t := dv_drop_take_len (xs := wsort1) (d := n.toNat) (k := n.toNat)
    (hws1.symm ▸ Nat.le_trans (Nat.le_add_right _ 256) (by rw [← Nat.two_mul]; exact h2n_le))
  have hlen_c := dv_drop_take_len (xs := wsort1) (d := 2 * n.toNat) (k := 256) (hws1.symm ▸ h2n_le)
  have hp1 := congrArg (h.wsort + ·) (dv_bv64_mul4_eq n).symm
  have hp2 : h.wsort + (n <<< (1 : Nat)) * 4#64 =
      h.wsort + BitVec.ofNat 64 (4 * (2 * n.toNat)) := by
    rw [← dv_bv64_mul4_eq, wt_bv64_shl1
      (dv_mul2_lt64 (Nat.lt_trans (Nat.lt_of_le_of_lt hn_lt hmv31) (by decide)))]
  refine ⟨wvec1, wsort1.take n.toNat, (wsort1.drop n.toNat).take n.toNat,
    (wsort1.drop (2 * n.toNat)).take 256,
    (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * n.toNat + 256)))
        (wsort1.drop (2 * n.toNat + 256)) ⋆ DefragHdrTail hp h R)),
    Nat.le_of_eq hlen_w.symm, Nat.le_of_eq hlen_t.symm, Nat.le_of_eq hlen_c.symm,
    Nat.lt_of_le_of_lt hn_lt hmv31, Nat.lt_of_le_of_lt hmax_le (wt_watchHdrBounds_wcap_lt32 hb),
    defrag_radix_keys hwv1 hb.cur_vars_le hoff1 hcov1 hmax_elt,
    by dsimp only [DefragNoHdrMem] at hm1
       rw [defrag_wsort_split4 (ws := wsort1) (hws1.symm ▸ h2n_le)] at hm1
       rw [hp1, hp2]; exact dv_radix1_mem_in hm1,
    fun ws' tmp' cnt' m' hws' htmp' hcnt' hperm' hsrt' _ hm' => ?_⟩
  rw [hp1, hp2] at hm'; have hws'_n := hws'.trans hlen_w
  rw [List.take_of_length_le (Nat.le_of_eq hws'_n),
    List.take_of_length_le (Nat.le_of_eq hlen_w)] at hperm'
  have huns := defrag_wsort_unsplit4 (p := h.wsort) hws1 h2n_le hws'_n
    (htmp'.trans hlen_t) (hcnt'.trans hlen_c)
  have hpost := defrag_sort_post_perm hoff1 hcov1 hn_ws (huns.1.symm ▸ hn_lt)
    huns.2.1 hws'_n hperm'.symm hsrt'
  exact hk (vs.watch_stk, ws' ++ tmp' ++ cnt' ++ wsort1.drop (2 * n.toNat + 256)) m'
    ⟨⟨⟨wt_arrLensOk_watch_stk hl, huns.1⟩, fun _ _ => rfl, hpost.1, hpost.2⟩, by
      dsimp only [DefragNoHdrMem]; rw [huns.2.2]; exact dv_radix1_mem_out hm'⟩
private theorem defrag_radix2_call {wvec1 wsort1 : List (BitVec 32)}
    {n max_off prev_off : BitVec 64} {sorted : Bool} {m1 : Mem 64} {Q' : Post []} {X : XPost}
    (hb : WatchHdrBounds h) (hl : ArrLensOk h watchPushArrs vs)
    (hpure : ScanPure h vs n.toNat (2 * h.cur_vars.toNat) max_off.toNat prev_off.toNat sorted
      wvec1 wsort1) (hcap_le : h.wlen.toNat + n.toNat + 256 ≤ h.wcap.toNat)
    (hm1 : DefragNoHdrMem hp h wvec1 vs.watch_stk wsort1 R m1)
    (hk : ∀ st : ListPair, ∀ m', SortPure h vs n.toNat st.1 st.2 ∧
      DefragNoHdrMem hp h wvec1 st.1 st.2 R m' → Q' () m') :
    vectorRadixSortSpec (h.watch_vec, h.wsort, h.watch_stk + h.wlen * 4#64,
      h.watch_stk + h.wlen * 4#64 + n * 4#64, n, max_off, ()) m1 Q' X := by
  obtain ⟨⟨_, hn_le, hmax_le, _⟩, ⟨hwv1, hws1⟩, ⟨_, hoff1, _⟩, ⟨hcov1, hmax_elt, _⟩⟩ := hpure
  have hst_len := wt_arrLensOk_watch_stk hl; have hn_lt := dv_le_2mv hn_le hb.cur_vars_le
  have hn_ws : n.toNat ≤ wsort1.length := hws1.symm ▸ hn_lt
  have hlen_w := List.length_take_of_le hn_ws
  have hlen_t := dv_drop_take_len (xs := vs.watch_stk) (d := h.wlen.toNat) (k := n.toNat)
    (hst_len.symm ▸ Nat.le_trans (Nat.le_add_right _ 256) hcap_le)
  have hlen_c := dv_drop_take_len (xs := vs.watch_stk) (d := h.wlen.toNat + n.toNat) (k := 256)
    (hst_len.symm ▸ hcap_le)
  have hq1 := congrArg (h.watch_stk + ·) (dv_bv64_mul4_eq h.wlen).symm
  have hq2 : h.watch_stk + h.wlen * 4#64 + n * 4#64 =
      h.watch_stk + BitVec.ofNat 64 (4 * (h.wlen.toNat + n.toNat)) := by
    rw [BitVec.add_assoc, ← dv_bv64_mul4_eq h.wlen, ← dv_bv64_mul4_eq n, ← BitVec.ofNat_add,
      ← Nat.mul_add]
  refine ⟨wvec1, wsort1.take n.toNat, (vs.watch_stk.drop h.wlen.toNat).take n.toNat,
    (vs.watch_stk.drop (h.wlen.toNat + n.toNat)).take 256,
    (array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * n.toNat)) (wsort1.drop n.toNat) ⋆
      (array (t := i32) h.watch_stk (vs.watch_stk.take h.wlen.toNat) ⋆
      (array (t := i32) (h.watch_stk + BitVec.ofNat 64 (4 * (h.wlen.toNat + n.toNat + 256)))
        (vs.watch_stk.drop (h.wlen.toNat + n.toNat + 256)) ⋆ DefragHdrTail hp h R))),
    Nat.le_of_eq hlen_w.symm, Nat.le_of_eq hlen_t.symm, Nat.le_of_eq hlen_c.symm,
    Nat.lt_of_le_of_lt hn_lt (wt_watchHdrBounds_max_vars_lt32 hb),
    Nat.lt_of_le_of_lt hmax_le (wt_watchHdrBounds_wcap_lt32 hb),
    defrag_radix_keys hwv1 hb.cur_vars_le hoff1 hcov1 hmax_elt,
    by dsimp only [DefragNoHdrMem] at hm1
       rw [defrag_wstk_split4 (p := h.watch_stk) (wstk := vs.watch_stk) (hst_len.symm ▸ hcap_le),
         array_i32_split_at (a := h.wsort) (xs := wsort1) n.toNat, hlen_w] at hm1
       rw [hq2, hq1]; exact dv_radix2_mem_in hm1,
    fun ws' tmp' cnt' m' hws' htmp' hcnt' hperm' hsrt' _ hm' => ?_⟩
  rw [hq2, hq1] at hm'; have hws'_eq := hws'.trans hlen_w
  rw [List.take_of_length_le (Nat.le_of_eq hws'_eq),
    List.take_of_length_le (Nat.le_of_eq hlen_w)] at hperm'
  have huns_st := defrag_wstk_unsplit4 (p := h.watch_stk) hst_len hcap_le
    (htmp'.trans hlen_t) (hcnt'.trans hlen_c)
  have hwso_len : (ws' ++ wsort1.drop n.toNat).length = 2 * h.max_vars.toNat := by
    rw [List.length_append, List.length_drop, hws'_eq, hws1, Nat.add_sub_of_le hn_lt]
  have hpost := defrag_sort_post_perm hoff1 hcov1 hn_ws (hwso_len.symm ▸ hn_lt)
    (by rw [List.take_append_of_le_length (Nat.le_of_eq hws'_eq.symm),
      List.take_of_length_le (Nat.le_of_eq hws'_eq)]) hws'_eq hperm'.symm hsrt'
  exact hk (_, ws' ++ wsort1.drop n.toNat) m' ⟨⟨⟨huns_st.1, hwso_len⟩, huns_st.2.1,
    hpost.1, hpost.2⟩, by
    dsimp only [DefragNoHdrMem]
    rw [huns_st.2.2, array_append, show i32.bytes = 4 from rfl, hws'_eq]
    exact dv_radix2_mem_out hm'⟩
private theorem defrag_n0_post {Q : Post []} {wvec1 wsort1 : List (BitVec 32)}
    {max_off prev_off : Nat} {sorted : Bool} {m' : Mem 64} (hb : WatchHdrBounds h)
    (hl : ArrLensOk h watchPushArrs vs) (hQ : DefragPost hp h vs R Q) (hwlen_gt1 : 1 < h.wlen.toNat)
    (hpure : ScanPure h vs 0 (2 * h.cur_vars.toNat) max_off prev_off sorted wvec1 wsort1)
    (hm' : (Eq (((h.set_wlen 1#64).set_wusable 0#64).At hp) ⋆ (array (t := i32) h.watch_vec wvec1 ⋆
      (array (t := i32) h.watch_stk (vs.watch_stk.set 0 0#32) ⋆
        (array (t := i32) h.wsort wsort1 ⋆ R)))) m') : Q () m' := by
  obtain ⟨_, ⟨hwv1, hws1⟩, ⟨hsz1, _, hzero1⟩, ⟨hcov1, _, _⟩⟩ := hpure
  have hwc_def : (defragHdr h 1#64).wcap = h.wcap := (pushWatchHdr_fields h 1#64 0#64).2.2.2.2
  have hsz0 : ∀ j < 2 * h.cur_vars.toNat, watchSize vs.watch_vec j = 0 := fun j hj =>
    Classical.byContradiction fun hne => by
      obtain ⟨_, hi, _⟩ := hcov1.2.2 j hj (Nat.pos_of_ne_zero hne)
      exact absurd hi (Nat.not_lt_zero _)
  have hzero_wv : ∀ j < 2 * h.cur_vars.toNat, watchOff wvec1 j = 0 ∧ watchSize wvec1 j = 0 :=
    fun j hj => ⟨by unfold watchOff; rw [hzero1 j hj (hsz0 j hj)]; rfl,
      by unfold watchSize; rw [hsz1 j hj]; exact hsz0 j hj⟩
  exact hQ wvec1 (vs.watch_stk.set 0 0#32) wsort1 1#64 m'
    (wt_watchHdrBounds_upd (wt_defragHdr_cfgEq h 1#64) rfl hb
      (hwc_def.symm ▸ Nat.le_trans (Nat.le_of_lt hwlen_gt1) hb.wlen_le))
    (wpArrLensOk vs hwv1 (by rw [hwc_def, List.length_set, wt_arrLensOk_watch_stk hl]) hws1)
    (watchStackLayout_reset_empty hzero_wv) (fun _ => Nat.le_refl 1)
    (fun j hj => ⟨(hzero_wv j hj).2.trans (hsz0 j hj).symm,
      fun _ hk => absurd (hsz0 j hj ▸ hk) (Nat.not_lt_zero _)⟩) (defrag_arrset_mem hm')
private theorem defrag_compact_next_pure {wsort2 wvecD wstkD : List (BitVec 32)}
    {p i : BitVec 64} {sz32 : BitVec 32} {n : Nat} (hb : WatchHdrBounds h)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcov2 : WsCovers wsort2 n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hsrt2 : SortedRange (watchOff vs.watch_vec) wsort2 0 n) (hi_lt : i.toNat < n)
    (hn_le : n ≤ 2 * h.cur_vars.toNat) (hp1 : 1 ≤ p.toNat)
    (hp_off : p.toNat ≤ watchOff vs.watch_vec (wsVal wsort2 i.toNat))
    (hsz_i : sz32.toNat = watchSize vs.watch_vec (wsVal wsort2 i.toNat))
    (hcp : CopyPure h vs wsort2 wvecD wstkD i.toNat p.toNat n) :
    CompactPure h vs wsort2 wvecD wstkD n (p + sz32.setWidth 64).toNat (i + 1#64).toNat := by
  have hps_le :=
    Nat.le_trans (Nat.add_le_add_right hp_off _) (hlay.bounds _ (hcov2.1 i.toNat hi_lt).1)
  have hip1 := wt_bv64_add1 (dv_succ_lt64 (Nat.lt_trans (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le hi_lt (dv_le_2mv hn_le hb.cur_vars_le))
    (Nat.le_of_lt (wt_watchHdrBounds_max_vars_lt32 hb))) (by decide)))
  have hpnxt : (p + sz32.setWidth 64).toNat =
      p.toNat + watchSize vs.watch_vec (wsVal wsort2 i.toNat) := by
    rw [dv_bv64_add (by
      rw [wt_bv32_setWidth64, hsz_i]
      exact Nat.lt_trans (Nat.lt_of_le_of_lt hps_le
        (Nat.lt_of_le_of_lt hb.wlen_le (wt_watchHdrBounds_wcap_lt32 hb))) (by decide)),
      wt_bv32_setWidth64, hsz_i]
  refine ⟨⟨hpnxt.symm ▸ Nat.le_trans hp1 (Nat.le_add_right _ _), hpnxt.symm ▸ hps_le,
    hip1.symm ▸ Nat.succ_le_of_lt hi_lt, fun hi1 => ?_⟩, hcp.1, hpnxt.symm ▸ hip1.symm ▸ hcp.2⟩
  rw [hpnxt, hip1]; rw [hip1] at hi1
  exact Nat.le_trans (Nat.add_le_add_right hp_off _)
    (defrag_sorted_gap hlay hcov2 hsrt2 (Nat.lt_succ_self i.toNat) hi1)
private theorem defrag_k_step_pure {wstkC wstkK wsort2 : List (BitVec 32)} {i p k : BitVec 64}
    (hb : WatchHdrBounds h)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcov_i : wsVal wsort2 i.toNat < 2 * h.cur_vars.toNat ∧
      0 < watchSize vs.watch_vec (wsVal wsort2 i.toNat))
    (hp_off : p.toNat ≤ watchOff vs.watch_vec (wsVal wsort2 i.toNat))
    (hne : watchOff vs.watch_vec (wsVal wsort2 i.toNat) ≠ p.toNat)
    (hk_lt : k.toNat < watchSize vs.watch_vec (wsVal wsort2 i.toNat))
    (hkp : KLoopPure h vs wstkC wsort2 wstkK i.toNat p.toNat k.toNat)
    {hbd_src : watchOff vs.watch_vec (wsVal wsort2 i.toNat) + k.toNat < wstkK.length} :
    KLoopPure h vs wstkC wsort2 (wstkK.set (p.toNat + k.toNat)
      (wstkK[watchOff vs.watch_vec (wsVal wsort2 i.toNat) + k.toNat]'hbd_src))
      i.toNat p.toNat (k + 1#64).toNat := by
  have hwc32 := wt_watchHdrBounds_wcap_lt32 hb
  have hok_lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _)
    (Nat.le_trans (hlay.bounds _ hcov_i.1) hb.wlen_le)
  have hpk_lt := Nat.lt_of_le_of_lt (Nat.add_le_add_right hp_off _) hok_lt
  have hkp1 := wt_bv64_add1
    (dv_succ_lt64 (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hok_lt) hwc32))
  have hpk_nat := dv_bv64_add (a := p) (b := k)
    (Nat.lt_trans (Nat.lt_trans hpk_lt hwc32) (by decide))
  have hstep := defrag_k_loop_step_inv hk_lt (Nat.lt_of_le_of_ne hp_off hne.symm) hpk_nat hkp1
    (hpk_nat.symm ▸ hkp.1.2.symm ▸ hpk_lt) hbd_src rfl hkp.2.1.1 hkp.2.1.2 hkp.2.2.1 hkp.2.2.2
  rw [← hpk_nat]
  exact ⟨⟨hkp1.symm ▸ Nat.succ_le_of_lt hk_lt, List.length_set.trans hkp.1.2⟩,
    ⟨hstep.1, hstep.2.1⟩, ⟨hstep.2.2.1, hstep.2.2.2⟩⟩
private theorem defrag_k_exit_pure {wvecC wstkC wstkK wsort2 : List (BitVec 32)}
    {i p : BitVec 64} {n : Nat} (hb : WatchHdrBounds h)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcov2 : WsCovers wsort2 n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hsrt2 : SortedRange (watchOff vs.watch_vec) wsort2 0 n) (hi_lt : i.toNat < n)
    (hp1 : 1 ≤ p.toNat) (hp_le : p.toNat ≤ h.wlen.toNat)
    (hp_off : p.toNat ≤ watchOff vs.watch_vec (wsVal wsort2 i.toNat))
    (hne : watchOff vs.watch_vec (wsVal wsort2 i.toNat) ≠ p.toNat)
    (hwvC : wvecC.length = 4 * h.max_vars.toNat)
    (hcopC : DefragCopied h.cur_vars.toNat vs.watch_vec vs.watch_stk wvecC wstkC wsort2
      p.toNat i.toNat n)
    (hkp : KLoopPure h vs wstkC wsort2 wstkK i.toNat p.toNat
      (watchSize vs.watch_vec (wsVal wsort2 i.toNat))) :
    CopyPure h vs wsort2 (wvecC.set (2 * wsVal wsort2 i.toNat) (p.setWidth 32)) wstkK
      i.toNat p.toNat n :=
  ⟨⟨List.length_set.trans hwvC, hkp.1.2⟩,
   defrag_compact_copy_inv hi_lt hp1
     (wt_bv64_setWidth32 (Nat.lt_of_le_of_lt (Nat.le_trans hp_le hb.wlen_le)
       (wt_watchHdrBounds_wcap_lt32 hb)))
     hcov2 hlay hsrt2 (Nat.lt_of_le_of_ne hp_off hne.symm) hcopC hkp.2.1.1 hkp.2.1.2 hkp.2.2.1⟩
private theorem defrag_compact_fin_post {Q : Post []} {wvecC wstkC wsort2 : List (BitVec 32)}
    {p : BitVec 64} {n : Nat} {m_fin : Mem 64} (hb : WatchHdrBounds h)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hQ : DefragPost hp h vs R Q)
    (hcov2 : WsCovers wsort2 n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hwso2 : wsort2.length = 2 * h.max_vars.toNat)
    (hcp : CompactPure h vs wsort2 wvecC wstkC n p.toNat n)
    (hm_fin : (Eq (((h.set_wlen p).set_wusable 0#64).At hp) ⋆ (array (t := i32) h.watch_vec wvecC ⋆
      (array (t := i32) h.watch_stk wstkC ⋆ (array (t := i32) h.wsort wsort2 ⋆ R)))) m_fin) :
    Q () m_fin := by
  have hfin := defrag_finalize hlay hcov2 hcp.2.2; have hpf := pushWatchHdr_fields h p 0#64
  exact hQ wvecC wstkC wsort2 p m_fin
    (wt_watchHdrBounds_upd (wt_defragHdr_cfgEq h p) rfl hb
      (by rw [defragHdr_eq_pushWatchHdr, hpf.1, hpf.2.2.2.2]
          exact Nat.le_trans hcp.1.2.1 hb.wlen_le))
    (wpArrLensOk vs hcp.2.1.1 hcp.2.1.2 hwso2) hfin.1 (fun _ => hcp.1.1) hfin.2
    (defrag_arrset_mem hm_fin)
private theorem defrag_heap_init_pure {wvec1 wsort1 : List (BitVec 32)} {n : BitVec 64}
    (hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hcov1 : WsCovers wsort1 n.toNat (2 * h.cur_vars.toNat) (watchSize vs.watch_vec)) :
    HeapPure h vs wvec1 wsort1 n.toNat (n >>> (1 : Nat)).toNat := by
  have hsh : (n >>> (1 : Nat)).toNat = n.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨⟨hsh.symm ▸ Nat.div_le_self _ _, hws1⟩, hcov1, fun i hi1 _ => ?_⟩
  rw [hsh] at hi1
  have h2i : n.toNat ≤ 2 * i + 1 := by
    have h3 := Nat.add_le_add (Nat.mul_le_mul_left 2 hi1)
      (Nat.le_of_lt_succ (Nat.mod_lt n.toNat (by decide : 0 < 2)))
    rwa [Nat.div_add_mod] at h3
  exact ⟨fun h => absurd h (Nat.not_lt.mpr h2i),
    fun h => absurd h (Nat.not_lt.mpr (Nat.le_trans h2i (Nat.le_succ _)))⟩
private theorem defrag_heap_sift_call {wvec1 wsB : List (BitVec 32)} {n st : BitVec 64}
    {mB : Mem 64} {Q' : Post []} {X : XPost} (hb : WatchHdrBounds h)
    (hwv1 : wvec1.length = 4 * h.max_vars.toNat) (hst_pos : 0 < st.toNat)
    (hn_le : n.toNat ≤ 2 * h.cur_vars.toNat) (hpB : HeapPure h vs wvec1 wsB n.toNat st.toNat)
    (hmB : DefragNoHdrMem hp h wvec1 vs.watch_stk wsB R mB)
    (hk : ∀ ws' m', HeapPure h vs wvec1 ws' n.toNat (st - 1#64).toNat ∧
      DefragNoHdrMem hp h wvec1 vs.watch_stk ws' R m' → Q' () m') :
    vectorSiftSpec (h.watch_vec, h.wsort, st - 1#64, n, ()) mB Q' X := by
  obtain ⟨⟨hst_le, hwsB⟩, hcovB, hmaxB⟩ := hpB
  have hstm1 := wt_bv64_sub1 hst_pos; have hn_2mv := dv_le_2mv hn_le hb.cur_vars_le
  refine ⟨2 * h.cur_vars.toNat, wvec1, wsB,
    (array (t := i32) h.watch_stk vs.watch_stk ⋆ DefragHdrTail hp h R),
    by rw [hwv1, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hb.cur_vars_le,
    hstm1.symm ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hst_pos Nat.zero_lt_one) hst_le,
    Nat.lt_trans (Nat.lt_of_le_of_lt hn_2mv (wt_watchHdrBounds_max_vars_lt32 hb)) (by decide),
    hwsB.symm ▸ hn_2mv, fun i hi => (hcovB.1 i hi).1,
    by rw [hstm1, Nat.sub_add_cancel hst_pos]; exact hmaxB,
    by rw [sep_assoc]; exact sep_mono_r (fun _ => dv_sep_swap2) hmB,
    fun ws' m' hws' hperm' hsuf' hmax' hm' => ?_⟩
  have hcov' := wsCovers_of_perm_suffix hcovB
    (defrag_perm_take_of_suf hperm' (Nat.le_refl _) hsuf')
    (hwsB.symm ▸ hn_2mv) (hws'.symm ▸ hwsB.symm ▸ hn_2mv)
  rw [sep_assoc] at hm'
  exact hk ws' m' ⟨⟨⟨hstm1.symm ▸ Nat.le_trans (Nat.sub_le _ _) hst_le, hws'.trans hwsB⟩,
    hcov', hstm1 ▸ hmax'⟩, sep_mono_r (fun _ => dv_sep_swap2) hm'⟩
private theorem defrag_extract_sift_call {wvec1 wsE : List (BitVec 32)} {n : Nat} {e : BitVec 64}
    {mSwap : Mem 64} {Q' : Post []} {X : XPost} (hb : WatchHdrBounds h)
    (hwv1 : wvec1.length = 4 * h.max_vars.toNat) (he_pos : 0 < e.toNat)
    (hn_le : n ≤ 2 * h.cur_vars.toNat) (hpE : ExtractPure h vs wvec1 wsE n e.toNat)
    {h0_lt : 0 < wsE.length} {he_len : e.toNat < wsE.length}
    (hmSwap : DefragNoHdrMem hp h wvec1 vs.watch_stk
      ((wsE.set 0 (wsE[e.toNat]'he_len)).set e.toNat (wsE[0]'h0_lt)) R mSwap)
    (hk : ∀ ws' m', ExtractPure h vs wvec1 ws' n (e - 1#64).toNat ∧
      DefragNoHdrMem hp h wvec1 vs.watch_stk ws' R m' → Q' () m') :
    vectorSiftSpec (h.watch_vec, h.wsort, 0#64, e, ()) mSwap Q' X := by
  obtain ⟨⟨he_lt, hwsE⟩, ⟨hcovE, hmaxE⟩, ⟨hspE, hsrtE⟩⟩ := hpE
  have hn_2mv := dv_le_2mv hn_le hb.cur_vars_le
  have hsw_step := wsort_extract_swap_step hmaxE hspE hsrtE he_pos he_lt (hwsE.symm ▸ hn_2mv)
  have hsw_cov := wsCovers_swap hcovE (i := 0) (j := e.toNat) (Nat.lt_trans he_pos he_lt)
    he_lt h0_lt he_len
  refine ⟨2 * h.cur_vars.toNat, wvec1, swapIdx wsE 0 e.toNat,
    (array (t := i32) h.watch_stk vs.watch_stk ⋆ DefragHdrTail hp h R),
    by rw [hwv1, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hb.cur_vars_le, he_pos,
    Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le he_lt hn_2mv)
      (Nat.le_of_lt (wt_watchHdrBounds_max_vars_lt32 hb))) (by decide),
    by rw [swapIdx_length]; exact Nat.le_of_lt he_len,
    fun i hi => (hsw_cov.1 i (Nat.lt_trans hi he_lt)).1, hsw_step.1,
    by rw [swapIdx_eq_set h0_lt he_len, sep_assoc]
       exact sep_mono_r (fun _ => dv_sep_swap2) hmSwap,
    fun ws' m' hws' hperm' hsuf' hmax' hm' => ?_⟩
  have hem1 := wt_bv64_sub1 he_pos
  have hlen_sw : (swapIdx wsE 0 e.toNat).length = 2 * h.max_vars.toNat := by
    rw [swapIdx_length, hwsE]
  have hn_sw : n ≤ (swapIdx wsE 0 e.toNat).length := hlen_sw.symm ▸ hn_2mv
  have he_sw := Nat.le_trans (Nat.le_of_lt he_lt) hn_sw
  have hex_post := wsort_extract_perm_post (fun i hi => hsuf' i (Or.inr hi)) hsw_step.2.1
    hsw_step.2.2 (defrag_perm_take_of_suf hperm' (Nat.le_refl _) hsuf') (hws'.symm ▸ he_sw) he_sw
  have hsub1 : (e - 1#64).toNat + 1 = e.toNat := hem1.symm ▸ Nat.sub_add_cancel he_pos
  rw [sep_assoc] at hm'
  exact hk ws' m' ⟨⟨⟨hem1.symm ▸ Nat.lt_trans (Nat.sub_lt he_pos Nat.zero_lt_one) he_lt,
    hws'.trans hlen_sw⟩, ⟨wsCovers_of_perm_suffix hsw_cov
      (defrag_perm_take_of_suf hperm' (Nat.le_of_lt he_lt) hsuf') hn_sw (hws'.symm ▸ hn_sw),
    hsub1.symm ▸ hmax'⟩, ⟨hsub1.symm ▸ hex_post.1, hsub1.symm ▸ hex_post.2⟩⟩,
    sep_mono_r (fun _ => dv_sep_swap2) hm'⟩

end DefragHelpers

/-! ## 2. Main WP Proof (`kissat_defrag_vectors_impl_wp`) -/

/-- WP soundness proof for `kissat_defrag_vectors_impl`. -/
public theorem kissat_defrag_vectors_impl_wp (Γ : Env)
    (hSift : Γ.Has "kissat_vector_sift" vectorSiftSpec)
    (hRadix : Γ.Has "kissat_vector_radix_sort" vectorRadixSortSpec) :
    ∀ a m Q X, defragVectorsImplSpec a m Q X →
      Func.wp Γ kissat_defrag_vectors_impl_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hl, hlay, hm, hQ⟩
  rw [arrSet_watchPushArrs_unfold, sep_assoc, sep_assoc, sep_assoc] at hm
  have hmv_lt31 := wt_watchHdrBounds_max_vars_lt32 hb; have hcv_le := hb.cur_vars_le
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb; have hwl_le := hb.wlen_le
  have hst_len0 := wt_arrLensOk_watch_stk hl
  have h2cv_lt31 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le) hmv_lt31
  have hnlits := wt_bv64_shl1 (x := h.cur_vars) (Nat.lt_trans h2cv_lt31 (by decide))
  dsimp only [Func.wp, kissat_defrag_vectors_impl_body]
  refine dv_ld_hdr (by decide) (FullHdr.slice_wlen h) hm <|
    dv_jnz_ule (fun _ =>
      dv_st_hdr (by decide) (FullHdr.slice_wusable h) (FullHdr.set_wusable_toBytes h 0#64) hm
        fun m' hm' => head_wp_ret rfl (hQ vs.watch_vec vs.watch_stk vs.wsort h.wlen m'
          (wt_watchHdrBounds_upd (wt_defragHdr_cfgEq h h.wlen) rfl hb hwl_le)
          (wpArrLensOk vs (wt_arrLensOk_watch_vec hl) hst_len0 (wt_arrLensOk_wsort hl))
          hlay id (fun _ _ => ⟨rfl, fun _ _ => rfl⟩)
          (defrag_arrset_mem (dv_defragHdr_self h ▸ hm')))) fun hwlen_gt1 => ?_
  refine dv_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm <| dv_shl1 <|
    dv_ld_hdr (by decide) (FullHdr.slice_watch_vec h) hm <|
    dv_ld_hdr (by decide) (FullHdr.slice_watch_stk h) hm <|
    dv_ld_hdr (by decide) (FullHdr.slice_wsort h) hm <|
    wp_while_state (ts := [i64, i64, i64, i64, .bool]) (α := ScanSt)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
      (fun s => 2 * h.cur_vars.toNat - s.2.1.toNat)
      (fun s m1 => ScanPure h vs s.1.toNat s.2.1.toNat s.2.2.1.toNat s.2.2.2.1.toNat s.2.2.2.2.1
        s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∧
        DefragFullMem hp h s.2.2.2.2.2.1 vs.watch_stk s.2.2.2.2.2.2 R m1)
      (fun J1 hJ1 => head_wp_jump rfl rfl (hJ1
        (0#64, 0#64, 0#64, 0#64, true, vs.watch_vec, vs.wsort) m ⟨defrag_scan_init_pure hl, hm⟩))
      (fun J1 s1 m1 hinv1 ih1 => ?_)
  dsimp only [Blocks.get]
  let n := s1.1; let l := s1.2.1; let max_off := s1.2.2.1; let prev_off := s1.2.2.2.1
  let sorted := s1.2.2.2.2.1; let wvec1 := s1.2.2.2.2.2.1; let wsort1 := s1.2.2.2.2.2.2
  have hpure : ScanPure h vs n.toNat l.toNat max_off.toNat prev_off.toNat sorted wvec1 wsort1 :=
    hinv1.1
  have hm1 : DefragFullMem hp h wvec1 vs.watch_stk wsort1 R m1 := hinv1.2
  have hl_le := hpure.1.1; have hn_le := hpure.1.2.1; have hmax_le := hpure.1.2.2.1
  have hwv1 := hpure.2.1.1; have hws1 := hpure.2.1.2; have hsz1 := hpure.2.2.1.1
  have hoff1 := hpure.2.2.1.2.1; have hzero1 := hpure.2.2.1.2.2
  have hcov1 := hpure.2.2.2.1; have hsrt1 := hpure.2.2.2.2.2
  refine dv_jnz_ult (fun hl_raw => ?_) (fun hl_ge => ?_)
  · dsimp only [Arg.val] at hl_raw
    have hl_lt : l.toNat < 2 * h.cur_vars.toNat := hnlits ▸ hl_raw
    have hl_lt32 : l.toNat < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans hl_lt h2cv_lt31) (by decide)
    have hl2 := wt_bv64_shl1 (dv_mul2_lt64 hl_lt32); have hl2_1 := dv_shl1_add1 hl_lt32
    have hlp1 := wt_bv64_add1 (dv_succ_lt64 hl_lt32)
    have h2l_lt : 2 * l.toNat < wvec1.length := hwv1.symm ▸ dv_2a_lt hl_lt hcv_le
    have h2l1_lt : 2 * l.toNat + 1 < wvec1.length := hwv1.symm ▸ dv_2a1_lt hl_lt hcv_le
    refine dv_shl1 <| dv_ld1_zext hl2 h2l_lt (dv_sep_swap2 hm1) <|
      wp_join_state (ts := [i64, i64, i64, .bool]) (α := ScanSt)
        (fun s => (s.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
        (fun s m' => s.2.1 = l + 1#64 ∧
          ScanPure h vs s.1.toNat s.2.1.toNat s.2.2.1.toNat s.2.2.2.1.toNat s.2.2.2.2.1
            s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∧
          DefragFullMem hp h s.2.2.2.2.2.1 vs.watch_stk s.2.2.2.2.2.2 R m')
        (fun _ s m' hPost => by
          dsimp only [Blocks.get]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hPost.1 ▸ ih1 s m' (by rw [hPost.1, hlp1]; exact dv_sub_succ_lt hl_lt) hPost.2)
        fun Js hJs => dv_shl1 <| head_wp_add rfl rfl <| dv_ld1 hl2_1 h2l1_lt (dv_sep_swap2 hm1) <|
          dv_jnz_eq (fun hsz_eq => ?_) (fun hsz_ne => ?_)
    · dsimp only [Arg.val] at hsz_eq
      have hsz0 : watchSize vs.watch_vec l.toNat = 0 := by
        unfold watchSize
        rw [← hsz1 l.toNat hl_lt, List.getElem?_eq_getElem h2l1_lt, Option.getD_some, hsz_eq]; rfl
      exact dv_shl1 <| dv_addr hl2 <| dv_st2 h2l_lt hm1 fun m' hm' => head_wp_jump rfl rfl <|
        hJs (n, l + 1#64, max_off, prev_off, sorted, wvec1.set (2 * l.toNat) 0#32, wsort1) m'
          ⟨rfl, defrag_scan_zero_pure hcv_le hl_lt hpure hsz0 hlp1, hm'⟩
    · have hszp : 0 < watchSize vs.watch_vec l.toNat := by
        unfold watchSize; rw [← hsz1 l.toNat hl_lt, List.getElem?_eq_getElem h2l1_lt,
          Option.getD_some]; exact Nat.pos_of_ne_zero fun h0 => hsz_ne (BitVec.eq_of_toNat_eq h0)
      have hoff64 : ((wvec1[2 * l.toNat]'h2l_lt).setWidth 64).toNat =
          watchOff vs.watch_vec l.toNat := by
        rw [wt_bv32_setWidth64]; unfold watchOff
        rw [← hoff1 l.toNat hl_lt hszp, List.getElem?_eq_getElem h2l_lt, Option.getD_some]
      have hoff_cap : ((wvec1[2 * l.toNat]'h2l_lt).setWidth 64).toNat ≤ h.wcap.toNat :=
        hoff64.symm ▸ Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (hlay.bounds l.toNat hl_lt) hwl_le)
      refine wp_join_state1 (t := .bool) (fun b : Bool => b)
        (fun b m_s => m_s = m1 ∧
          (b = true → sorted = true ∧ prev_off.toNat ≤ watchOff vs.watch_vec l.toNat))
        (fun _ b m_s hS => by
          dsimp only [Blocks.get]
          refine wp_join_state1 (t := i64) (fun nm : BitVec 64 => nm)
            (fun nm m_n => m_n = m1 ∧ max_off.toNat ≤ nm.toNat ∧
              watchOff vs.watch_vec l.toNat ≤ nm.toNat ∧ nm.toNat ≤ h.wcap.toNat)
            (fun _ nm m_n hN => by
              dsimp only [Blocks.get]
              have hn_ws : n.toNat < wsort1.length := hws1.symm ▸
                Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hn_le hl_lt) (Nat.mul_le_mul_left 2 hcv_le)
              have hnp1 := wt_bv64_add1 (dv_succ_lt64 (Nat.lt_of_le_of_lt hn_le hl_lt32))
              exact dv_addr rfl <| head_wp_trunc rfl (by decide) <|
                dv_st3 hn_ws (defragNoHdr_of_full (hN.1.symm ▸ hm1)) fun m' hm' =>
                  head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                    hJs (n + 1#64, l + 1#64, nm, (wvec1[2 * l.toNat]'h2l_lt).setWidth 64, b,
                      wvec1, wsort1.set n.toNat (l.setWidth 32)) m'
                      ⟨rfl, defrag_scan_pos_pure hl_lt hn_ws hpure hszp hoff64 hlp1 hnp1
                        (wt_bv64_setWidth32 hl_lt32) hN.2 hS.2, defragFull_of_noHdr hm'⟩)
            fun Js2 hJs2 => dv_jnz_ugt
              (fun hgt => head_wp_jump rfl rfl (hJs2 _ m_s
                ⟨hS.1, Nat.le_of_lt hgt, hoff64.symm ▸ Nat.le_refl _, hoff_cap⟩))
              (fun hle => head_wp_jump rfl rfl (hJs2 max_off m_s
                ⟨hS.1, Nat.le_refl _, hoff64 ▸ hle, hmax_le⟩)))
        fun Js1 hJs1 => dv_jnz_ult
          (fun _ => head_wp_jump rfl rfl (hJs1 false m1 ⟨rfl, fun h => Bool.noConfusion h⟩))
          (fun hge => head_wp_jump rfl rfl (hJs1 sorted m1 ⟨rfl, fun hs => ⟨hs, hoff64 ▸ hge⟩⟩))
  · dsimp only [Arg.val] at hl_ge
    rw [dv_eq_of_le_not_lt hl_le (Nat.not_lt.mpr (hnlits ▸ hl_ge))] at hpure hn_le hzero1 hcov1
    clear ih1 J1
    refine dv_jnz_eq (fun hn_eq => ?_) (fun hn_ne => ?_)
    · dsimp only [Arg.val] at hn_eq; rw [congrArg BitVec.toNat hn_eq] at hpure
      have h0_st : 0 < vs.watch_stk.length :=
        hst_len0.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one hwlen_gt1) hwl_le
      exact dv_addr0 <| dv_st3 h0_st hm1 fun _ hm2 =>
        dv_st_wlen_wu_ret hm2 fun _ hm4 => defrag_n0_post hb hl hQ hwlen_gt1 hpure hm4
    · have hn_pos := Nat.pos_of_ne_zero fun h0 => hn_ne (BitVec.eq_of_toNat_eq h0)
      have hn_2mv := dv_le_2mv hn_le hcv_le
      have hn_lt32 : n.toNat < 2 ^ 32 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt hn_2mv hmv_lt31) (by decide)
      refine wp_join_state0 (α := ListPair)
        (fun s m2 => SortPure h vs n.toNat s.1 s.2 ∧ DefragNoHdrMem hp h wvec1 s.1 s.2 R m2) ?_ ?_
      · intro _ s2 m2 hS2; dsimp only [Blocks.get]
        let wstk2 := s2.1; let wsort2 := s2.2
        have hws2 := hS2.1.1.1; have hwso2 := hS2.1.1.2; have hpre_stk := hS2.1.2.1
        have hcov2 := hS2.1.2.2.1; have hsrt2 := hS2.1.2.2.2; have hm2 := hS2.2
        refine wp_while_state (ts := [i64, i64]) (α := CompSt)
          (fun s => (s.1, s.2.1, ())) (fun s => n.toNat - s.2.1.toNat)
          (fun s mC => CompactPure h vs wsort2 s.2.2.1 s.2.2.2 n.toNat s.1.toNat s.2.1.toNat ∧
            DefragNoHdrMem hp h s.2.2.1 s.2.2.2 wsort2 R mC)
          (fun JC hJC => head_wp_jump rfl rfl (hJC (1#64, 0#64, wvec1, wstk2) m2
            ⟨⟨⟨Nat.le_refl 1, Nat.le_of_lt hwlen_gt1, Nat.zero_le _,
              fun h0 => hlay.pos_off _ (hcov2.1 0 h0).1 (hcov2.1 0 h0).2⟩, ⟨hwv1, hws2⟩,
              defrag_compact_init hlay hsz1 hoff1 hzero1 hpre_stk hcov2⟩, hm2⟩))
          (fun JC sC mC hC ihC => ?_)
        dsimp only [Blocks.get]
        let p := sC.1; let i := sC.2.1; let wvecC := sC.2.2.1; let wstkC := sC.2.2.2
        have hp1 := hC.1.1.1; have hp_le := hC.1.1.2.1; have hi_le := hC.1.1.2.2.1
        have hp_off := hC.1.1.2.2.2; have hwvC := hC.1.2.1.1; have hwsC := hC.1.2.1.2
        have hcopC := hC.1.2.2; have hmC := hC.2
        refine dv_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
        · have hi_ws : i.toNat < wsort2.length := hwso2.symm ▸ Nat.lt_of_lt_of_le hi_lt hn_2mv
          have hco := hcopC.2.2.2.2 i.toNat (Nat.le_refl _) hi_lt
          have hcov_i := hcov2.1 i.toNat hi_lt
          have hwi_eq : (wsort2[i.toNat]'hi_ws).toNat = wsVal wsort2 i.toNat :=
            (wsVal_getElem hi_ws).symm
          have h2wi_lt : 2 * wsVal wsort2 i.toNat < wvecC.length :=
            hwvC.symm ▸ dv_2a_lt hcov_i.1 hcv_le
          have h2wi1_lt : 2 * wsVal wsort2 i.toNat + 1 < wvecC.length :=
            hwvC.symm ▸ dv_2a1_lt hcov_i.1 hcv_le
          have hoff_i : (wvecC[2 * wsVal wsort2 i.toNat]'h2wi_lt).toNat =
              watchOff vs.watch_vec (wsVal wsort2 i.toNat) := by
            have := hco.1; rwa [List.getElem?_eq_getElem h2wi_lt, Option.getD_some] at this
          have hsz_i : (wvecC[2 * wsVal wsort2 i.toNat + 1]'h2wi1_lt).toNat =
              watchSize vs.watch_vec (wsVal wsort2 i.toNat) := by
            have := hcopC.1 (wsVal wsort2 i.toNat) hcov_i.1
            rwa [List.getElem?_eq_getElem h2wi1_lt, Option.getD_some] at this
          have hp_le_off := hp_off hi_lt; have hlay_b := hlay.bounds _ hcov_i.1
          refine dv_ld1 rfl hi_ws (dv_sep_rot3_in hmC) <|
            dv_zext_shl1 hwi_eq (fun he _ => dv_ld1_zext he h2wi_lt hmC <|
            dv_zext_shl1 hwi_eq (fun _ ho => head_wp_add rfl rfl <| dv_ld1_zext ho h2wi1_lt hmC <|
            wp_join_state0 (α := ListPair)
              (fun s mD => CopyPure h vs wsort2 s.1 s.2 i.toNat p.toNat n.toNat ∧
                DefragNoHdrMem hp h s.1 s.2 wsort2 R mD)
              (fun _ sD mD hD => by
                dsimp only [Blocks.get]
                have hip1 := wt_bv64_add1 (x := i) (dv_succ_lt64 (Nat.lt_trans hi_lt hn_lt32))
                exact head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                  ihC (_, _, sD.1, sD.2) mD (by
                    change n.toNat - (i + 1#64).toNat < _; rw [hip1]; exact dv_sub_succ_lt hi_lt)
                    ⟨defrag_compact_next_pure hb hlay hcov2 hsrt2 hi_lt hn_le hp1 hp_le_off hsz_i
                      hD.1, hD.2⟩)
              fun JD hJD => head_wp_cmp_ne rfl rfl <|
                head_wp_jnz rfl (fun hne_bv => ?_) (fun heq_bv => ?_)))
          · have hne : watchOff vs.watch_vec (wsVal wsort2 i.toNat) ≠ p.toNat := fun heq =>
              bne_iff_ne.mp hne_bv (BitVec.eq_of_toNat_eq (by
                dsimp only [Arg.val]; rw [wt_bv32_setWidth64, hoff_i]; exact heq))
            refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (·.1)
              (fun s => watchSize vs.watch_vec (wsVal wsort2 i.toNat) - s.1.toNat)
              (fun s mK => KLoopPure h vs wstkC wsort2 s.2 i.toNat p.toNat s.1.toNat ∧
                DefragNoHdrMem hp h wvecC s.2 wsort2 R mK)
              (fun JK hJK => head_wp_jump rfl rfl (hJK (0#64, wstkC) mC
                ⟨⟨⟨Nat.zero_le _, hwsC⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
                  ⟨fun _ hr => absurd hr (Nat.not_lt_zero _), fun r _ hr => hco.2 r hr⟩⟩, hmC⟩))
              (fun JK sK mK hK ihK => ?_)
            dsimp only [Blocks.get]
            let k := sK.1; let wstkK := sK.2; have hkp := hK.1; have hmK := hK.2
            refine dv_jnz_ult (fun hk_raw => ?_) (fun hk_ge => ?_)
            · dsimp only [Arg.val] at hk_raw; rw [wt_bv32_setWidth64, hsz_i] at hk_raw
              have hok_wc := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_raw _)
                (Nat.le_trans hlay_b hwl_le)
              have hpk_wc := Nat.lt_of_le_of_lt (Nat.add_le_add_right hp_le_off _) hok_wc
              have hpk_nat := dv_bv64_add (a := p) (b := k)
                (Nat.lt_trans (Nat.lt_trans hpk_wc hwc_lt32) (by decide))
              have hok_nat : ((wvecC[2 * wsVal wsort2 i.toNat]'h2wi_lt).setWidth 64 + k).toNat =
                  watchOff vs.watch_vec (wsVal wsort2 i.toNat) + k.toNat := by
                rw [dv_bv64_add (by
                  rw [wt_bv32_setWidth64, hoff_i]
                  exact Nat.lt_trans (Nat.lt_trans hok_wc hwc_lt32) (by decide)),
                  wt_bv32_setWidth64, hoff_i]
              have hkp1 := wt_bv64_add1 (dv_succ_lt64
                (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hok_wc) hwc_lt32))
              exact head_wp_add rfl rfl <| dv_addr hpk_nat <| head_wp_add rfl rfl <|
                dv_ld1 hok_nat (hkp.1.2.symm ▸ hok_wc) (dv_sep_swap2 hmK) <|
                dv_st2 (hkp.1.2.symm ▸ hpk_wc) hmK fun mK' hmK' => head_wp_add rfl rfl <|
                  head_wp_jump rfl rfl <| ihK (k + 1#64, _) mK'
                    (by dsimp only; rw [hkp1]; exact dv_sub_succ_lt hk_raw)
                    ⟨defrag_k_step_pure hb hlay hcov_i hp_le_off hne hk_raw hkp, hmK'⟩
            · dsimp only [Arg.val] at hk_ge; rw [wt_bv32_setWidth64, hsz_i] at hk_ge
              have hk_eq := dv_eq_of_le_not_lt hkp.1.1 (Nat.not_lt.mpr hk_ge)
              exact dv_zext_shl1 hwi_eq fun he _ => dv_addr he <|
                head_wp_trunc rfl (by decide) <| wp_store_array (t := i32) (by decide) rfl
                  h2wi_lt hmK fun m' hm' => head_wp_jump rfl rfl (hJD (_, wstkK) m'
                    ⟨defrag_k_exit_pure hb hlay hcov2 hsrt2 hi_lt hp1 hp_le hp_le_off hne hwvC
                      hcopC (hk_eq ▸ hkp), hm'⟩)
          · have hoff_eq_p : watchOff vs.watch_vec (wsVal wsort2 i.toNat) = p.toNat := by
              have h1 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heq_bv)
              dsimp only [Arg.val] at h1; rwa [wt_bv32_setWidth64, hoff_i] at h1
            exact head_wp_jump rfl rfl (hJD (wvecC, wstkC) mC
              ⟨⟨⟨hwvC, hwsC⟩, defrag_compact_keep_inv hp1 hi_lt hcopC hoff_eq_p⟩, hmC⟩)
        · have hi_eq := dv_eq_of_le_not_lt hi_le (Nat.not_lt.mpr hi_ge)
          exact dv_st_wlen_wu_ret (defragFull_of_noHdr hmC) fun _ hm_fin =>
            defrag_compact_fin_post hb hlay hQ hcov2 hwso2 (hi_eq ▸ hC.1) hm_fin
      · intro JS hJS
        have hm1_nh := defragNoHdr_of_full hm1
        refine head_wp_jnz rfl
          (fun hs_t => head_wp_jump rfl rfl (hJS (vs.watch_stk, wsort1) m1
            ⟨⟨⟨hst_len0, hws1⟩, fun _ _ => rfl, hcov1, (hsrt1 hs_t).1⟩, hm1_nh⟩))
          fun _ => dv_jnz_ugt (fun _ => ?_) (fun hn1 => ?_)
        · refine wp_join_state0 (α := ListPair)
            (fun s m2 => SortPure h vs n.toNat s.1 s.2 ∧ DefragNoHdrMem hp h wvec1 s.1 s.2 R m2)
            (fun _ s m2 hPost => head_wp_jump rfl rfl (hJS s m2 hPost))
            fun JS2 hJS2 => dv_radix1_branch hb hn_2mv hm1
              (fun h2n_le => head_wp_mul rfl rfl <| head_wp_add rfl rfl <| dv_shl1 <|
                head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_call rfl <|
                hRadix _ m1 _ X (defrag_radix1_call hb hl hpure h2n_le hm1_nh
                  fun s m' hPost => head_wp_jump rfl rfl (hJS2 s m' hPost))) <|
            wp_join_state0 (α := ListPair)
              (fun s m2 => SortPure h vs n.toNat s.1 s.2 ∧ DefragNoHdrMem hp h wvec1 s.1 s.2 R m2)
              (fun _ s m2 hPost => head_wp_jump rfl rfl (hJS2 s m2 hPost))
              fun JS3 hJS3 => dv_radix2_branch hb hn_lt32 hm1
                (fun hcap_le => dv_ld_hdr (by decide) (FullHdr.slice_wlen h) hm1 <|
                  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                  dv_ld_hdr (by decide) (FullHdr.slice_wlen h) hm1 <| head_wp_mul rfl rfl <|
                  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                  head_wp_call rfl <| hRadix _ m1 _ X (defrag_radix2_call hb hl hpure hcap_le
                    hm1_nh fun s m' hPost => head_wp_jump rfl rfl (hJS3 s m' hPost))) <|
            head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl rfl <|
              wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
              (·.1) (fun s => s.1.toNat)
              (fun s mB => HeapPure h vs wvec1 s.2 n.toNat s.1.toNat ∧
                DefragNoHdrMem hp h wvec1 vs.watch_stk s.2 R mB)
              (fun JB hJB => head_wp_jump rfl rfl (hJB (n >>> (1 : Nat), wsort1) m1
                ⟨defrag_heap_init_pure hws1 hcov1, hm1_nh⟩)) (fun JB sB mB hB ihB => ?_)
          dsimp only [Blocks.get]; let st := sB.1; let wsB := sB.2
          refine dv_jnz_ugt (fun hst_pos => ?_) (fun hst_le0 => ?_)
          · have hstm1 := wt_bv64_sub1 (x := st) hst_pos
            exact head_wp_sub rfl rfl <| head_wp_call rfl <| hSift _ mB _ X
              (defrag_heap_sift_call hb hwv1 hst_pos hn_le hB.1 hB.2 fun ws' m' hinv' =>
                head_wp_jump rfl rfl (ihB (st - 1#64, ws') m'
                  (by dsimp only; rw [hstm1]; exact Nat.sub_lt hst_pos Nat.zero_lt_one) hinv'))
          · have hmaxB : WsortMaxHeap wvec1 wsB 0 n.toNat :=
              Nat.eq_zero_of_le_zero hst_le0 ▸ hB.1.2.2
            have hnm1 := wt_bv64_sub1 hn_pos
            have hnm1p1 : (n - 1#64).toNat + 1 = n.toNat := hnm1.symm ▸ Nat.sub_add_cancel hn_pos
            refine head_wp_sub rfl rfl <|
              wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (·.1)
                (fun s => s.1.toNat)
                (fun s mE => ExtractPure h vs wvec1 s.2 n.toNat s.1.toNat ∧
                  DefragNoHdrMem hp h wvec1 vs.watch_stk s.2 R mE)
                (fun JE hJE => head_wp_jump rfl rfl (hJE (n - 1#64, wsB) mB
                  ⟨⟨⟨hnm1.symm ▸ Nat.sub_lt hn_pos Nat.zero_lt_one, hB.1.1.2⟩,
                    ⟨hB.1.2.1, hnm1p1 ▸ hmaxB⟩,
                    ⟨fun _ _ _ hj1 hj2 => absurd hj2 (Nat.not_lt.mpr (hnm1p1 ▸ hj1)),
                     fun _ _ hi1 hij hj =>
                       absurd hj (Nat.not_lt.mpr (Nat.le_trans (hnm1p1 ▸ hi1) hij))⟩⟩, hB.2⟩))
                (fun JE sE mE hE ihE => ?_)
            dsimp only [Blocks.get]; let e := sE.1; let wsE := sE.2
            refine dv_jnz_ugt (fun he_pos => ?_) (fun he_le0 => ?_)
            · have hem1 := wt_bv64_sub1 (x := e) he_pos
              have h0_ws : 0 < wsE.length := hE.1.1.2.symm ▸ Nat.lt_of_lt_of_le hn_pos hn_2mv
              have he_ws : e.toNat < wsE.length :=
                hE.1.1.2.symm ▸ Nat.lt_of_lt_of_le hE.1.1.1 hn_2mv
              exact dv_addr0 <| wp_load_array (t := i32) (by decide) rfl h0_ws
                (dv_sep_rot3_in hE.2) <| dv_addr0 <| dv_ld1 rfl he_ws (dv_sep_rot3_in hE.2) <|
                dv_st3 h0_ws hE.2 fun _ hm1' => dv_addr rfl <|
                dv_st3 (List.length_set.symm ▸ he_ws) hm1' fun mSwap hmSwap =>
                head_wp_call rfl <| hSift _ mSwap _ X
                  (defrag_extract_sift_call hb hwv1 he_pos hn_le hE.1 hmSwap fun ws' m' hinv =>
                    head_wp_sub rfl rfl <| head_wp_jump rfl rfl <| ihE (e - 1#64, ws') m'
                      (by dsimp only; rw [hem1]; exact Nat.sub_lt he_pos Nat.zero_lt_one) hinv)
            · have hspE := hE.1.2.2.1; have hsrtE := hE.1.2.2.2
              have he0 : e.toNat = 0 := Nat.eq_zero_of_le_zero he_le0; rw [he0] at hspE hsrtE
              exact head_wp_jump rfl rfl (hJS3 (vs.watch_stk, wsE) mE
                ⟨⟨⟨hst_len0, hE.1.1.2⟩, fun _ _ => rfl, hE.1.2.1.1,
                  defrag_extract_done hoff1 hE.1.2.1.1 hspE hsrtE⟩, hE.2⟩)
        · exact head_wp_jump rfl rfl (hJS (vs.watch_stk, wsort1) m1
            ⟨⟨⟨hst_len0, hws1⟩, fun _ _ => rfl, hcov1, fun i j _ hij hj => by
              have hj0 : j = 0 :=
                Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hn1))
              have hi0 : i = 0 := Nat.eq_zero_of_le_zero (hj0 ▸ hij)
              rw [hi0, hj0]; exact Nat.le_refl _⟩, hm1_nh⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Watch
