/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
import LeanQbe.T.Examples.GrindCheckers.BvPoly.ProofsParse
import LeanQbe.T.Examples.GrindCheckers.Common.GrindMergeSortKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.BvPoly.ProofsOps`: Polynomial Copy, Merge-Sort, Zero-Check, & Multiply WP Proofs

Proves (`<= std3`) the SoA polynomial manipulation, bottom-up merge-sort, zero-cancellation,
and SWAR multiply-accumulate functions of `bvpoly_module`:
`bvpoly_copy_range`, `bvpoly_monom_le`, `bvpoly_merge_run`, `bvpoly_merge_pass`, `bvpoly_sort`,
`bvpoly_check_zero`, `bvpoly_mul_row`, and `bvpoly_mul_acc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common hiding array64_split

/-! ## 0. Head-Only WP, Separation, & Index Helpers -/

private theorem i64_bytes_le : i64.bytes ≤ 2 ^ 64 := by decide
private theorem sep_swap2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ A ⋆ R) m := sep2_1_back (sep2_2 h)
private theorem sep_mul_acc_eq (A B C P2 W R : Mem 64 → Prop) :
    ((A ⋆ B ⋆ C) ⋆ P2 ⋆ W ⋆ R) = (B ⋆ P2 ⋆ W ⋆ (A ⋆ C ⋆ R)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) P2, sep_comm (A ⋆ C) P2,
    ← sep_assoc B P2 (A ⋆ C), sep_assoc (B ⋆ P2) (A ⋆ C) W, sep_comm (A ⋆ C) W,
    ← sep_assoc (B ⋆ P2) W (A ⋆ C), sep_assoc ((B ⋆ P2) ⋆ W) (A ⋆ C) R]
private theorem wp_jnz_any {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : wp Γ Q X t m) (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp op i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq, wp_jnz]; exact ⟨fun _ => ht, fun _ => he⟩

private theorem wp_load_a64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hm : (array (t := i64) arrBase xs ⋆ R) m) (hi : idx < xs.length)
    (hc : wp Γ Q X (cont (xs[idx]'hi)) m) :
    wp Γ Q X
      (.let_ (op2 (.mul i64) k (.imm 8#64)) fun p1 =>
       .let_ (op2 (.add i64) (.var base) (.var p1.fst)) fun p2 =>
       .load i64 (.var p2.fst) cont) m :=
  wp_step_mul_i64 (wp_step_add_i64
    (wp_load_array (t := i64) (i := idx) i64_bytes_le (by dsimp only [Arg.val]; exact ha) hi hm hc))

private theorem wp_store_a64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hm : (array (t := i64) arrBase xs ⋆ R) m) (hi : idx < xs.length)
    (hc : ∀ m', (array (t := i64) arrBase (xs.set idx v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (.let_ (op2 (.mul i64) k (.imm 8#64)) fun p1 =>
       .let_ (op2 (.add i64) (.var base) (.var p1.fst)) fun p2 =>
       .store v (.var p2.fst) cont) m :=
  wp_step_mul_i64 (wp_step_add_i64
    (wp_store_array (t := i64) (i := idx) i64_bytes_le
      (by dsimp only [Arg.val]; exact ha) hi hm hc))

private theorem wp_copy_a64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {src dst : BitVec 64} (is id : Nat) {ks kd : Arg Val i64} {ss ds : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (has : src + ks.val * 8#64 = src + BitVec.ofNat 64 (8 * is))
    (had : dst + kd.val * 8#64 = dst + BitVec.ofNat 64 (8 * id))
    (hm : (array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m)
    (his : is < ss.length) (hid : id < ds.length)
    (hc : ∀ m', (array (t := i64) src ss ⋆ array (t := i64) dst (ds.set id (ss[is]'his)) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.let_ (op2 (.mul i64) kd (.imm 8#64)) fun p1 =>
       .let_ (op2 (.add i64) (.var dst) (.var p1.fst)) fun p2 =>
       .let_ (op2 (.mul i64) ks (.imm 8#64)) fun p3 =>
       .let_ (op2 (.add i64) (.var src) (.var p3.fst)) fun p4 =>
       .load i64 (.var p4.fst) fun v => .store (.var v) (.var p2.fst) cont) m :=
  wp_mul_add (wp_mul_add (wp_load_array (t := i64) (i := is) i64_bytes_le
    (by dsimp only [Arg.val]; exact has) his (sep2_1 hm)
    (wp_store_array (t := i64) (i := id) i64_bytes_le
      (by dsimp only [Arg.val]; exact had) hid (sep2_2 hm) fun m' hm' => hc m' (sep2_2_back hm'))))

private theorem wp_copy_add_a64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {src dst : BitVec 64} (is id : Nat) {ad as_ kd ks : Arg Val i64} {ss ds : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (has : src + (as_.val + ks.val) * 8#64 = src + BitVec.ofNat 64 (8 * is))
    (had : dst + (ad.val + kd.val) * 8#64 = dst + BitVec.ofNat 64 (8 * id))
    (hm : (array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m)
    (his : is < ss.length) (hid : id < ds.length)
    (hc : ∀ m', (array (t := i64) src ss ⋆ array (t := i64) dst (ds.set id (ss[is]'his)) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.let_ (op2 (.add i64) ad kd) fun q1 =>
       .let_ (op2 (.mul i64) (.var q1.fst) (.imm 8#64)) fun p1 =>
       .let_ (op2 (.add i64) (.var dst) (.var p1.fst)) fun p2 =>
       .let_ (op2 (.add i64) as_ ks) fun q2 =>
       .let_ (op2 (.mul i64) (.var q2.fst) (.imm 8#64)) fun p3 =>
       .let_ (op2 (.add i64) (.var src) (.var p3.fst)) fun p4 =>
       .load i64 (.var p4.fst) fun v => .store (.var v) (.var p2.fst) cont) m :=
  wp_step_add_i64 (wp_mul_add (wp_step_add_i64 (wp_mul_add
    (wp_load_array (t := i64) (i := is) i64_bytes_le
      (by dsimp only [Arg.val]; exact has) his (sep2_1 hm)
      (wp_store_array (t := i64) (i := id) i64_bytes_le
        (by dsimp only [Arg.val]; exact had) hid (sep2_2 hm)
        fun m' hm' => hc m' (sep2_2_back hm'))))))

private theorem bv64_2cap (cap : BitVec 64) (hc : cap.toNat < 2 ^ 30) :
    (cap + cap).toNat = 2 * cap.toNat ∧ (2#64 * cap).toNat = 2 * cap.toNat :=
  ⟨by rw [Common.bv64_add_toNat cap cap (Nat.lt_trans (Nat.add_lt_add hc hc) (by decide)),
      Nat.two_mul],
   by rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 2)) (by decide))]⟩
private theorem addr_cap_mul8 (p cap x : BitVec 64) (hc : cap.toNat < 2 ^ 30)
    (hx : x.toNat < cap.toNat) :
    p + (cap + x) * 8 = p + BitVec.ofNat 64 (8 * (cap.toNat + x.toNat)) :=
  Common.addr_add_mul8 p cap x (Nat.lt_trans (Nat.add_lt_add hc (Nat.lt_trans hx hc)) (by decide))
private theorem addr_eq2cap_mul8 (p a cap x : BitVec 64) (ha : a.toNat = 2 * cap.toNat)
    (hc : cap.toNat < 2 ^ 30) (hx : x.toNat < cap.toNat) :
    p + (a + x) * 8 = p + BitVec.ofNat 64 (8 * (2 * cap.toNat + x.toNat)) := by
  rw [Common.addr_add_mul8 p a x (ha ▸ Nat.lt_trans
    (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 2)) (Nat.lt_trans hx hc))
    (by decide)), ha]
private theorem addr_cap2_mul8 (p cap x : BitVec 64) (hc : cap.toNat < 2 ^ 30)
    (hx : x.toNat < cap.toNat) :
    p + (cap + cap + x) * 8 = p + BitVec.ofNat 64 (8 * (2 * cap.toNat + x.toNat)) :=
  addr_eq2cap_mul8 p (cap + cap) cap x (bv64_2cap cap hc).1 hc hx
private theorem addr_2cap_mul8 (p cap x : BitVec 64) (hc : cap.toNat < 2 ^ 30)
    (hx : x.toNat < cap.toNat) :
    p + (2#64 * cap + x) * 8 = p + BitVec.ofNat 64 (8 * (2 * cap.toNat + x.toNat)) :=
  addr_eq2cap_mul8 p (2#64 * cap) cap x (bv64_2cap cap hc).2 hc hx
private theorem addr_k_3j_mul8 (p j : BitVec 64) (k : Nat) (hk : k ≤ 3) (hj : j.toNat < 2 ^ 30) :
    p + (BitVec.ofNat 64 k + 3#64 * j) * 8 = p + BitVec.ofNat 64 (8 * (k + 3 * j.toNat)) := by
  have hkN := toNat_ofNat_lt64 (Nat.lt_of_le_of_lt hk (by decide))
  have h3j : (3#64 * j).toNat = 3 * j.toNat := by
    rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hj (by decide : 0 < 3)) (by decide))]
  rw [Common.addr_add_mul8 p (BitVec.ofNat 64 k) (3#64 * j) (by
    rw [hkN, h3j]; exact Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt hk (by decide : 3 < 4))
      (Nat.mul_lt_mul_of_pos_left hj (by decide : 0 < 3))) (by decide)), hkN, h3j]
private theorem idx0_le {x c n : Nat} (hx : x < c) (hn : 3 * c ≤ n) : x < n :=
  Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.le_mul_of_pos_left c (by decide)) hn)
private theorem idx1_le {x c n : Nat} (hx : x < c) (hn : 3 * c ≤ n) : c + x < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx c)
    (Nat.le_trans (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right c (by decide)) hn)
private theorem idx2_le {x c n : Nat} (hx : x < c) (hn : 3 * c ≤ n) : 2 * c + x < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx (2 * c))
    (Nat.le_trans (by rw [← Nat.succ_mul]; exact Nat.le_refl _) hn)
private theorem copy_d_lt_cap {d dstI srcI s srcEnd cap : Nat}
    (hs1 : srcI ≤ s) (hsLt : s < srcEnd) (hdcap : dstI + (srcEnd - srcI) ≤ cap)
    (hdEq : d = dstI + (s - srcI)) : d < cap :=
  hdEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.sub_lt_sub_right hs1 hsLt) dstI) hdcap
private theorem merge_o_lt_cap {lo mid hi p q o cap : Nat}
    (_hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (hhic : hi ≤ cap) (hoEq : o = p + (q - mid)) (hlt : p < mid ∨ q < hi) : o < cap := by
  have hmh : mid ≤ hi := Nat.le_trans hmq hqh
  refine Nat.lt_of_lt_of_le (hoEq.symm ▸ hlt.elim (fun hp => ?_) fun hq => ?_) hhic
  · have h := Nat.add_lt_add_of_lt_of_le hp (Nat.sub_le_sub_right hqh mid)
    rwa [Nat.add_sub_of_le hmh] at h
  · have h := Nat.add_lt_add_of_le_of_lt hpm (Nat.sub_lt_sub_right hmq hq)
    rwa [Nat.add_sub_of_le hmh] at h
private def termsSliceOps (cap : Nat) : MergeSliceOps (List (BitVec 64)) BvTerm :=
  ⟨fun ws lo len => termsSlice ws cap lo len, fun ws i => termAt ws cap i,
   fun _ _ => rfl, fun ws lo n => termsSlice_snoc ws cap lo n,
   fun ws lo n1 n2 => termsSlice_append ws cap lo n1 n2, fun hle h => termsSlice_sub_of_eq hle h⟩
private theorem soa3_set_getD (ds ss : List (BitVec 64)) (cap d s : Nat)
    (h0 : s < ss.length) (h1 : cap + s < ss.length) (h2 : 2 * cap + s < ss.length) :
    ((ds.set d (ss[s]'h0)).set (cap + d) (ss[cap + s]'h1)).set (2 * cap + d) (ss[2 * cap + s]'h2) =
      ((ds.set d (ss.getD s 0#64)).set (cap + d) (ss.getD (cap + s) 0#64)).set
        (2 * cap + d) (ss.getD (2 * cap + s) 0#64) := by
  rw [getD0_eq_getElem ss s h0, getD0_eq_getElem ss (cap + s) h1,
    getD0_eq_getElem ss (2 * cap + s) h2]

/-! ## 1. Copy-Range & Bottom-Up Merge-Sort WP Proofs -/

/-- `bvpoly_copy_range` satisfies `copyRangeSpec`. -/
public theorem bvpoly_copy_range_wp (Γ : Env) :
    ∀ xs m Q X, copyRangeSpec xs m Q X → Func.wp Γ bvpoly_copy_range_body xs m Q X := by
  rintro ⟨src, dst, cap, srcI, srcEnd, dstI, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hsle, hsendc, hdcap, hcapLt, hQ⟩
  dsimp only [Func.wp, bvpoly_copy_range_body, op1, op2]
  have h3ss : 3 * cap.toNat ≤ ss.length := Nat.le_of_eq hsl.symm
  refine wp_step_add_i64 (wp_step_sub_i64 ?_)
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (s, d, rem, ()) ml => ∃ ds' : List (BitVec 64),
      ds'.length = ds.length ∧ srcI.toNat ≤ s.toNat ∧ s.toNat ≤ srcEnd.toNat ∧
      rem.toNat = srcEnd.toNat - s.toNat ∧
      d.toNat = dstI.toNat + (s.toNat - srcI.toNat) ∧
      termsSlice ds' cap.toNat 0 dstI.toNat = termsSlice ds cap.toNat 0 dstI.toNat ∧
      termsSlice ds' cap.toNat dstI.toNat (s.toNat - srcI.toNat) =
        termsSlice ss cap.toNat srcI.toNat (s.toNat - srcI.toNat) ∧
      (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (fun (_, _, rem, ()) _ => rem.toNat)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJ (srcI, dstI, srcEnd - srcI, ()) mem
        ⟨ds, rfl, Nat.le_refl _, hsle, BitVec.toNat_sub_of_le hsle,
          by rw [Nat.sub_self, Nat.add_zero], rfl, by rw [Nat.sub_self]; rfl, hm⟩)
    (fun J ((s : BitVec 64), (d : BitVec 64), (rem : BitVec 64), ()) ml hinv ih => ?_)
  rcases hinv with ⟨ds', hd'l, hs1, hs2, hremEq, hdEq, hpre, hcopied, hml⟩
  clear hm; dsimp only [Blocks.get_here]
  have h3ds : 3 * cap.toNat ≤ ds'.length := Nat.le_of_eq (hd'l.trans hdl).symm
  refine wp_jnz_ugt (fun hremGt0 => ?_) fun hremZ => ?_
  · dsimp only [Arg.val] at hremGt0
    have hremPos : 0 < rem.toNat := hremGt0
    have hsLt : s.toNat < srcEnd.toNat := Nat.lt_of_sub_pos (hremEq ▸ hremPos)
    have hsCap : s.toNat < cap.toNat := Nat.lt_of_lt_of_le hsLt hsendc
    have hdCap : d.toNat < cap.toNat := copy_d_lt_cap hs1 hsLt hdcap hdEq
    refine wp_copy_a64 s.toNat d.toNat (addr_mul8_var src s) (addr_mul8_var dst d) hml
      (idx0_le hsCap h3ss) (idx0_le hdCap h3ds) fun m1 hm1 => ?_
    refine wp_copy_add_a64 (cap.toNat + s.toNat) (cap.toNat + d.toNat)
      (addr_cap_mul8 src cap s hcapLt hsCap) (addr_cap_mul8 dst cap d hcapLt hdCap) hm1
      (idx1_le hsCap h3ss) (set_lt (idx1_le hdCap h3ds)) fun m2 hm2 => ?_
    refine wp_copy_add_a64 (2 * cap.toNat + s.toNat) (2 * cap.toNat + d.toNat)
      (addr_cap2_mul8 src cap s hcapLt hsCap) (addr_cap2_mul8 dst cap d hcapLt hdCap) hm2
      (idx2_le hsCap h3ss) (set_lt (set_lt (idx2_le hdCap h3ds))) fun m3 hm3 => ?_
    refine wp_step_add_i64 (wp_step_add_i64 (wp_step_sub_i64 ?_))
    rw [wp_jump]; dsimp only [vals, Arg.val]
    have hrem1 : (rem - (1 : BitVec 64)).toNat = rem.toNat - 1 := bv64_sub1_pos hremPos
    let pk := ((ds'.set d.toNat (ss[s.toNat]'(idx0_le hsCap h3ss))).set (cap.toNat + d.toNat)
      (ss[cap.toNat + s.toNat]'(idx1_le hsCap h3ss))).set (2 * cap.toNat + d.toNat)
      (ss[2 * cap.toNat + s.toNat]'(idx2_le hsCap h3ss))
    have hpk0 := soa3_set_getD ds' ss cap.toNat d.toNat s.toNat
      (idx0_le hsCap h3ss) (idx1_le hsCap h3ss) (idx2_le hsCap h3ss)
    have hr := (termsSliceOps cap.toNat).copy_step (pk := pk) hs1 hsLt hsendc
      hdcap hcapLt hremEq hdEq hpre hcopied
      (fun hlo hlt => by
        dsimp only [pk]; rw [hpk0]; exact termsSlice_write_lt _ _ _ _ _ _ _ _ hlo hlt)
      (fun hlt => by
        dsimp only [pk]; rw [hpk0, hdEq]; exact termsSlice_write_snoc _ _ _ _ _ _ _ hlt h3ds)
    exact ih (s + 1, d + 1, rem - 1, ()) m3
      (by dsimp only; rw [hrem1]; exact Nat.sub_succ_lt_self _ _ hremPos)
      ⟨pk, len_set (len_set (len_set hd'l)),
        hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, hm3⟩
  · dsimp only [Arg.val] at hremZ
    rw [wp_ret]; dsimp only [vals, Arg.val]
    have hsEq : s.toNat = srcEnd.toNat :=
      Nat.le_antisymm hs2 (Nat.le_of_sub_eq_zero ((Nat.eq_zero_of_le_zero hremZ) ▸ hremEq.symm))
    have hdRet : d = dstI + (srcEnd - srcI) := by
      apply BitVec.eq_of_toNat_eq; rw [hsEq] at hdEq
      rw [hdEq, BitVec.toNat_add, BitVec.toNat_sub_of_le hsle,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hdcap hcapLt) (by decide))]
    rw [hdRet]; exact hQ ds' ml hd'l hpre (hsEq ▸ hcopied) hml

/-- `bvpoly_monom_le` satisfies `monomLeSpec`. -/
public theorem bvpoly_monom_le_wp (Γ : Env) :
    ∀ xs m Q X, monomLeSpec xs m Q X → Func.wp Γ bvpoly_monom_le_body xs m Q X := by
  rintro ⟨am0, am1, bm0, bm1, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, bvpoly_monom_le_body, op1, op2]
  exact wp_jnz_any (hQ 1#64) (wp_jnz_any (hQ 0#64) (wp_jnz_any (hQ 1#64) (hQ 0#64)))

private theorem merge_run_drain_wp {Γ : Env} {src dst cap lo mid hi p q o : BitVec 64}
    {ss ds ds' : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hCR : Γ.Has "bvpoly_copy_range" copyRangeSpec)
    (hsl : ss.length = 3 * cap.toNat) (hdl : ds.length = 3 * cap.toNat)
    (hd'l : ds'.length = ds.length)
    (hlp : lo.toNat ≤ p.toNat) (hpm : p.toNat ≤ mid.toNat)
    (hmq : mid.toNat ≤ q.toNat) (hqh : q.toNat ≤ hi.toNat)
    (hhic : hi.toNat ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hoEq : o.toNat = p.toNat + (q.toNat - mid.toNat))
    (hpre : termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat)
    (hperm : List.Perm (termsSlice ds' cap.toNat lo.toNat (o.toNat - lo.toNat))
      (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
       termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)))
    (hml : (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (hQ : ∀ ds'' m', ds''.length = ds.length →
      termsSlice ds'' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat →
      List.Perm (termsSlice ds'' cap.toNat lo.toNat (hi.toNat - lo.toNat))
        (termsSlice ss cap.toNat lo.toNat (hi.toNat - lo.toNat)) →
      (array (t := i64) src ss ⋆ array (t := i64) dst ds'' ⋆ R) m' → Q (hi, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_copy_range"
        (.var src, .var dst, .var cap, .var p, .var mid, .var o, ()) fun p_r =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_copy_range"
        (.var src, .var dst, .var cap, .var q, .var hi, .var p_r.1, ()) fun _ =>
       .ret (.var hi, ())) ml := by
  have hmc : mid.toNat ≤ cap.toNat := Nat.le_trans hmq (Nat.le_trans hqh hhic)
  have hqc : q.toNat ≤ cap.toNat := Nat.le_trans hqh hhic
  have hoq : o.toNat + (mid.toNat - p.toNat) = q.toNat := by
    rw [hoEq, Nat.add_right_comm, Nat.add_sub_of_le hpm, Nat.add_sub_of_le hmq]
  refine call_step hCR ⟨ss, ds', R, hml, hsl, hd'l.trans hdl, hpm, hmc, hoq.symm ▸ hqc, hcapLt,
    fun ds2 ml2 hd2l hpre2 hcp2 hm2 => ?_⟩
  dsimp only [vals, Tup.map, Arg.val] at hd2l hpre2 hcp2 hm2 ⊢
  have ho2Eq : (o + (mid - p)).toNat = o.toNat + (mid.toNat - p.toNat) := by
    rw [bv64_add_toNat, BitVec.toNat_sub_of_le hpm]
    rw [BitVec.toNat_sub_of_le hpm, hoq]
    exact Nat.lt_trans (Nat.lt_of_le_of_lt hqc hcapLt) (by decide)
  refine call_step hCR ⟨ss, ds2, R, hm2, hsl, hd2l.trans (hd'l.trans hdl), hqh, hhic,
    by dsimp only [Arg.val]; rw [ho2Eq, hoq, Nat.add_sub_of_le hqh]; exact hhic, hcapLt,
    fun ds3 ml3 hd3l hpre3 hcp3 hm3 => ?_⟩
  dsimp only [vals, Tup.map, Arg.val] at hd3l hpre3 hcp3 hm3 ⊢
  rw [wp_ret]; dsimp only [vals, Arg.val]; rw [ho2Eq] at hpre3 hcp3
  obtain ⟨hlo3, hperm3⟩ := (termsSliceOps cap.toNat).drain_perm hlp hpm hmq hqh hoEq
    hpre hperm hpre2 hcp2 hpre3 hcp3
  exact hQ ds3 ml3 (hd3l.trans (hd2l.trans hd'l)) hlo3 hperm3 hm3

private theorem merge_run_write_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {src dst cap o k : BitVec 64} {ss ds' : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {cont : Expr Val Cont rs}
    (hcapLt : cap.toNat < 2 ^ 30) (hkCap : k.toNat < cap.toNat) (hoCap : o.toNat < cap.toNat)
    (h3ss : 3 * cap.toNat ≤ ss.length) (h3ds : 3 * cap.toNat ≤ ds'.length)
    (hml : (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (hk : ∀ m',
      let pk := ((ds'.set o.toNat (ss.getD k.toNat 0#64)).set
        (cap.toNat + o.toNat) (ss.getD (cap.toNat + k.toNat) 0#64)).set
        (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + k.toNat) 0#64)
      (array (t := i64) src ss ⋆ array (t := i64) dst pk ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (.let_ (op2 (.mul i64) (.var o) (.imm 8#64)) fun p1 =>
       .let_ (op2 (.add i64) (.var dst) (.var p1.fst)) fun p2 =>
       .let_ (op2 (.mul i64) (.var k) (.imm 8#64)) fun p3 =>
       .let_ (op2 (.add i64) (.var src) (.var p3.fst)) fun p4 =>
       .load i64 (.var p4.fst) fun v => .store (.var v) (.var p2.fst)
        (.let_ (op2 (.add i64) (.var cap) (.var o)) fun q1 =>
         .let_ (op2 (.mul i64) (.var q1.fst) (.imm 8#64)) fun q2 =>
         .let_ (op2 (.add i64) (.var dst) (.var q2.fst)) fun q3 =>
         .store (t := i64) (.var (ss[cap.toNat + k.toNat]'(idx1_le hkCap h3ss))) (.var q3.fst)
          (.let_ (op2 (.add i64) (.var (cap + cap)) (.var o)) fun r1 =>
           .let_ (op2 (.mul i64) (.var r1.fst) (.imm 8#64)) fun r2 =>
           .let_ (op2 (.add i64) (.var dst) (.var r2.fst)) fun r3 =>
           .store (t := i64) (.var (ss[2 * cap.toNat + k.toNat]'(idx2_le hkCap h3ss)))
             (.var r3.fst) cont))) ml := by
  refine wp_copy_a64 k.toNat o.toNat (addr_mul8_var src k) (addr_mul8_var dst o) hml
    (idx0_le hkCap h3ss) (idx0_le hoCap h3ds) fun m1 hm1 => ?_
  refine wp_step_add_i64 (wp_store_a64 (cap.toNat + o.toNat)
    (addr_cap_mul8 dst cap o hcapLt hoCap) (sep2_2 hm1)
    (set_lt (idx1_le hoCap h3ds)) fun m2 hm2 => ?_)
  refine wp_step_add_i64 (wp_store_a64 (2 * cap.toNat + o.toNat)
    (addr_cap2_mul8 dst cap o hcapLt hoCap) hm2
    (set_lt (set_lt (idx2_le hoCap h3ds))) fun m3 hm3 => ?_)
  dsimp only [Arg.val] at hm3
  rw [soa3_set_getD ds' ss cap.toNat o.toNat k.toNat
    (idx0_le hkCap h3ss) (idx1_le hkCap h3ss) (idx2_le hkCap h3ss)] at hm3
  exact hk m3 (sep2_2_back hm3)

/-- `bvpoly_merge_run` satisfies `mergeRunSpec`. -/
public theorem bvpoly_merge_run_wp (Γ : Env)
    (hML : Γ.Has "bvpoly_monom_le" monomLeSpec)
    (hCR : Γ.Has "bvpoly_copy_range" copyRangeSpec) :
    ∀ xs m Q X, mergeRunSpec xs m Q X → Func.wp Γ bvpoly_merge_run_body xs m Q X := by
  rintro ⟨src, dst, cap, lo, mid, hi, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hlom, hmhi, hhic, hcapLt, hQ⟩
  dsimp only [Func.wp, bvpoly_merge_run_body, op1, op2]
  have h3ss : 3 * cap.toNat ≤ ss.length := Nat.le_of_eq hsl.symm
  refine wp_step_add_i64 ?_
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (p, q, o, ()) ml => ∃ ds' : List (BitVec 64),
      ds'.length = ds.length ∧ lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
      mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
      o.toNat = p.toNat + (q.toNat - mid.toNat) ∧
      termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
      List.Perm (termsSlice ds' cap.toNat lo.toNat (o.toNat - lo.toNat))
        (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
         termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)) ∧
      (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (fun (p, q, _, ()) _ => (mid.toNat - p.toNat) + (hi.toNat - q.toNat))
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJ (lo, mid, lo, ()) mem
        ⟨ds, rfl, Nat.le_refl _, hlom, Nat.le_refl _, hmhi,
          (Nat.sub_self mid.toNat).symm ▸ (Nat.add_zero lo.toNat).symm, rfl,
          by rw [Nat.sub_self, Nat.sub_self]; exact List.Perm.nil, hm⟩)
    (fun J ((p : BitVec 64), (q : BitVec 64), (o : BitVec 64), ()) ml hinv ih => ?_)
  rcases hinv with ⟨ds', hd'l, hlp, hpm, hmq, hqh, hoEq, hpre, hperm, hml⟩
  clear hm; dsimp only [Blocks.get_here]
  have h3ds : 3 * cap.toNat ≤ ds'.length := Nat.le_of_eq (hd'l.trans hdl).symm
  have hloO : lo.toNat + (o.toNat - lo.toNat) = o.toNat :=
    Nat.add_sub_of_le (Nat.le_trans hlp (hoEq ▸ Nat.le_add_right p.toNat _))
  fjoin_tup (fun (_ : Tup Val []) m => m = ml)
  · rintro _ m hmEq; subst m
    exact merge_run_drain_wp hCR hsl hdl hd'l hlp hpm hmq hqh hhic hcapLt hoEq hpre hperm hml hQ
  · intro ⟨Jd, ⟨⟩⟩ hJd
    refine wp_jnz_ult (fun hpmLt => ?_) fun _ => by rw [wp_jump]; exact hJd () ml rfl
    refine wp_jnz_ult (fun hqhLt => ?_) fun _ => by rw [wp_jump]; exact hJd () ml rfl
    dsimp only [Arg.val] at hpmLt hqhLt
    have hpCap : p.toNat < cap.toNat :=
      Nat.lt_of_lt_of_le hpmLt (Nat.le_trans hmq (Nat.le_trans hqh hhic))
    have hqCap : q.toNat < cap.toNat := Nat.lt_of_lt_of_le hqhLt hhic
    have hoCap : o.toNat < cap.toNat :=
      merge_o_lt_cap hlp hpm hmq hqh hhic hoEq (Or.inl hpmLt)
    have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_lt hpCap hcapLt
    have hq1 : (q + 1).toNat = q.toNat + 1 := bv64_add1_lt hqCap hcapLt
    refine wp_step_add_i64 (wp_load_a64 (cap.toNat + p.toNat)
      (addr_cap_mul8 src cap p hcapLt hpCap) (sep2_1 hml) (idx1_le hpCap h3ss) ?_)
    refine wp_step_add_i64 (wp_load_a64 (2 * cap.toNat + p.toNat)
      (addr_cap2_mul8 src cap p hcapLt hpCap) (sep2_1 hml) (idx2_le hpCap h3ss) ?_)
    refine wp_step_add_i64 (wp_load_a64 (cap.toNat + q.toNat)
      (addr_cap_mul8 src cap q hcapLt hqCap) (sep2_1 hml) (idx1_le hqCap h3ss) ?_)
    refine wp_step_add_i64 (wp_load_a64 (2 * cap.toNat + q.toNat)
      (addr_cap2_mul8 src cap q hcapLt hqCap) (sep2_1 hml) (idx2_le hqCap h3ss) ?_)
    fjoin_tup (fun (pq : Tup Val [i64, i64]) m' => ∃ ds'' : List (BitVec 64),
      ds''.length = ds.length ∧ lo.toNat ≤ pq.1.toNat ∧ pq.1.toNat ≤ mid.toNat ∧
      mid.toNat ≤ pq.2.1.toNat ∧ pq.2.1.toNat ≤ hi.toNat ∧
      (o + (1 : BitVec 64)).toNat = pq.1.toNat + (pq.2.1.toNat - mid.toNat) ∧
      (mid.toNat - pq.1.toNat) + (hi.toNat - pq.2.1.toNat) <
        (mid.toNat - p.toNat) + (hi.toNat - q.toNat) ∧
      termsSlice ds'' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
      List.Perm (termsSlice ds'' cap.toNat lo.toNat ((o + (1 : BitVec 64)).toNat - lo.toNat))
        (termsSlice ss cap.toNat lo.toNat (pq.1.toNat - lo.toNat) ++
         termsSlice ss cap.toNat mid.toNat (pq.2.1.toNat - mid.toNat)) ∧
      (array (t := i64) src ss ⋆ array (t := i64) dst ds'' ⋆ R) m')
    · rintro ⟨p', q', ⟨⟩⟩ m'
        ⟨ds'', hd''l, hlp', hpm'', hmq', hqh'', ho', hdec, hpre', hperm', hm'⟩
      refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      exact ih (p', q', o + 1, ()) m' hdec
        ⟨ds'', hd''l, hlp', hpm'', hmq', hqh'', ho', hpre', hperm', hm'⟩
    · intro ⟨Js, ⟨⟩⟩ hJs
      refine call_step hML fun _ => wp_jnz_ne (fun _ => ?_) fun _ => ?_
      · refine merge_run_write_wp hcapLt hpCap hoCap h3ss h3ds hml fun m3 hm3 => ?_
        refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
        have hs := (termsSliceOps cap.toNat).stepP_perm hlp hpmLt hmq hqh hhic hcapLt hoEq
          hpre hperm (fun hlo hlt => termsSlice_write_lt _ _ _ _ _ _ _ _ hlo hlt)
          (fun hlt => hloO ▸ termsSlice_write_snoc ds' cap.toNat lo.toNat (o.toNat - lo.toNat)
            (ss.getD p.toNat 0#64) (ss.getD (cap.toNat + p.toNat) 0#64)
            (ss.getD (2 * cap.toNat + p.toNat) 0#64) hlt h3ds)
        exact hJs (p + 1, q, ()) m3 ⟨_, len_set (len_set (len_set hd'l)), hs.1, hs.2.1, hmq, hqh,
          hs.2.2.2.2.1, by rw [hp1]; exact Nat.add_lt_add_right (Nat.sub_succ_lt_self _ _ hpmLt) _,
          hs.2.2.2.2.2.1, hs.2.2.2.2.2.2, hm3⟩
      · refine merge_run_write_wp hcapLt hqCap hoCap h3ss h3ds hml fun m3 hm3 => ?_
        refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
        have hs := (termsSliceOps cap.toNat).stepQ_perm hlp hpm hmq hqhLt hhic hcapLt hoEq
          hpre hperm (fun hlo hlt => termsSlice_write_lt _ _ _ _ _ _ _ _ hlo hlt)
          (fun hlt => hloO ▸ termsSlice_write_snoc ds' cap.toNat lo.toNat (o.toNat - lo.toNat)
            (ss.getD q.toNat 0#64) (ss.getD (cap.toNat + q.toNat) 0#64)
            (ss.getD (2 * cap.toNat + q.toNat) 0#64) hlt h3ds)
        exact hJs (p, q + 1, ()) m3 ⟨_, len_set (len_set (len_set hd'l)), hlp, hpm, hs.2.2.1,
          hs.2.2.2.1, hs.2.2.2.2.1,
          by rw [hq1]; exact Nat.add_lt_add_left (Nat.sub_succ_lt_self _ _ hqhLt) _,
          hs.2.2.2.2.2.1, hs.2.2.2.2.2.2, hm3⟩

private theorem merge_pass_call_wp {Γ : Env} {src dst cap n lo mid hi : BitVec 64}
    {ss ds ds' : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {J : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hMR : Γ.Has "bvpoly_merge_run" mergeRunSpec)
    (hsl : ss.length = 3 * cap.toNat) (hdl : ds.length = 3 * cap.toNat)
    (hd'l : ds'.length = ds.length)
    (hncap : n.toNat ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hlom : lo.toNat ≤ mid.toNat) (hmhi : mid.toNat ≤ hi.toNat) (hhin : hi.toNat ≤ n.toNat)
    (hlohi : lo.toNat < hi.toNat)
    (hperm : List.Perm (termsSlice ds' cap.toNat 0 lo.toNat) (termsSlice ss cap.toNat 0 lo.toNat))
    (hml : (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (ih : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      n.toNat - ys.1.toNat < n.toNat - lo.toNat →
      (∃ ds2 : List (BitVec 64), ds2.length = ds.length ∧ ys.1.toNat ≤ n.toNat ∧
        List.Perm (termsSlice ds2 cap.toNat 0 ys.1.toNat)
          (termsSlice ss cap.toNat 0 ys.1.toNat) ∧
        (array (t := i64) src ss ⋆ array (t := i64) dst ds2 ⋆ R) m') → J ys m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_merge_run"
        (.var src, .var dst, .var cap, .var lo, .var mid, .var hi, ())
        fun _ => .jump J (.var hi, ())) ml := by
  refine call_step hMR ⟨ss, ds', R, hml, hsl, hd'l.trans hdl, hlom, hmhi,
    Nat.le_trans hhin hncap, hcapLt, fun ds2 ml2 hd2l hpre2 hpermRun hm2 => ?_⟩
  dsimp only [vals, Tup.map, Arg.val] at hd2l hpre2 hpermRun hm2 ⊢
  rw [wp_jump]; dsimp only [vals, Arg.val]
  exact ih (hi, ()) ml2 (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlohi hhin) hlohi)
    ⟨ds2, hd2l.trans hd'l, hhin,
      (termsSliceOps cap.toNat).pass_combine (Nat.le_of_lt hlohi)
        (by dsimp only [termsSliceOps]; rw [hpre2]; exact hperm) hpermRun, hm2⟩

/-- `bvpoly_merge_pass` satisfies `mergePassSpec`. -/
public theorem bvpoly_merge_pass_wp (Γ : Env)
    (hMR : Γ.Has "bvpoly_merge_run" mergeRunSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ bvpoly_merge_pass_body xs m Q X := by
  rintro ⟨src, dst, cap, n, width, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hncap, hwPos, hwLt, hcapLt, hQ⟩
  dsimp only [Func.wp, bvpoly_merge_pass_body, op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun (lo, ()) ml => ∃ ds' : List (BitVec 64),
      ds'.length = ds.length ∧ lo.toNat ≤ n.toNat ∧
      List.Perm (termsSlice ds' cap.toNat 0 lo.toNat) (termsSlice ss cap.toNat 0 lo.toNat) ∧
      (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (fun (lo, ()) _ => n.toNat - lo.toNat)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJ (0#64, ()) mem ⟨ds, rfl, Nat.zero_le _, List.Perm.nil, hm⟩)
    (fun J ((lo : BitVec 64), ()) ml hinv ih => ?_)
  rcases hinv with ⟨ds', hd'l, hlon, hperm, hml⟩
  dsimp only [Blocks.get_here]
  refine wp_jnz_ult (fun hltNat => ?_) fun hge => ?_
  · dsimp only [Arg.val] at hltNat
    have hrem : (n - lo).toNat = n.toNat - lo.toNat := BitVec.toNat_sub_of_le hlon
    have hloLt30 : lo.toNat < 2 ^ 30 := Nat.lt_trans (Nat.lt_of_lt_of_le hltNat hncap) hcapLt
    have hlow : (lo + width).toNat = lo.toNat + width.toNat :=
      bv64_add_toNat lo width (Nat.lt_trans (Nat.add_lt_add hloLt30 hwLt) (by decide))
    refine wp_step_sub_i64 ?_
    fjoin_tup (fun (mid : Tup Val [i64]) m1 => m1 = ml ∧ lo.toNat ≤ mid.1.toNat ∧
      mid.1.toNat ≤ n.toNat ∧ mid.1.toNat ≤ lo.toNat + width.toNat)
    · rintro ⟨mid, ⟨⟩⟩ m1 ⟨hm1, hlom, hmn, hmle⟩; subst m1
      dsimp only at hlom hmn hmle
      have hw2 : (width + width).toNat = width.toNat + width.toNat :=
        bv64_add_toNat width width (Nat.lt_trans (Nat.add_lt_add hwLt hwLt) (by decide))
      have hlow2 : (lo + (width + width)).toNat = lo.toNat + (width.toNat + width.toNat) := by
        rw [bv64_add_toNat, hw2]
        rw [hw2]; exact Nat.lt_trans (Nat.add_lt_add hloLt30 (Nat.add_lt_add hwLt hwLt)) (by decide)
      refine wp_step_add_i64 ?_
      fjoin_tup (fun (hi : Tup Val [i64]) m2 => m2 = ml ∧ mid.toNat ≤ hi.1.toNat ∧
        hi.1.toNat ≤ n.toNat ∧ lo.toNat < hi.1.toNat)
      · rintro ⟨hi, ⟨⟩⟩ m2 ⟨hm2, hmhi, hhn, hlohi⟩; subst m2
        exact merge_pass_call_wp hMR hsl hdl hd'l hncap hcapLt hlom hmhi hhn hlohi hperm hml ih
      · intro ⟨Jh, ⟨⟩⟩ hJh
        refine wp_jnz_ult
          (fun _ => by rw [wp_jump]; exact hJh (n, ()) ml ⟨rfl, hmn, Nat.le_refl _, hltNat⟩)
          fun hge2 => ?_
        dsimp only [Arg.val] at hge2; rw [hrem, hw2] at hge2
        refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJh (lo + (width + width), ()) ml ⟨rfl,
          Nat.le_trans hmle (hlow2 ▸ Nat.add_le_add_left (Nat.le_add_right _ _) _),
          hlow2 ▸ (Nat.add_sub_of_le hlon ▸ Nat.add_le_add_left hge2 lo.toNat),
          hlow2 ▸ Nat.lt_add_of_pos_right (Nat.add_pos_left hwPos _)⟩
    · intro ⟨Jm, ⟨⟩⟩ hJm
      refine wp_jnz_ult (fun hlt1 => ?_) fun hge1 => ?_
      · dsimp only [Arg.val] at hlt1; rw [hrem] at hlt1; rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJm (n, ()) ml ⟨rfl, hlon, Nat.le_refl _,
          Nat.le_of_lt (Nat.add_sub_of_le hlon ▸ Nat.add_lt_add_left hlt1 lo.toNat)⟩
      · dsimp only [Arg.val] at hge1; rw [hrem] at hge1
        refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJm (lo + width, ()) ml ⟨rfl, hlow ▸ Nat.le_add_right _ _,
          hlow ▸ (Nat.add_sub_of_le hlon ▸ Nat.add_le_add_left hge1 lo.toNat), Nat.le_of_eq hlow⟩
  · dsimp only [Arg.val] at hge; rw [wp_ret]; dsimp only [vals, Arg.val]
    exact hQ ds' ml hd'l ((Nat.le_antisymm hlon hge) ▸ hperm) hml

/-- `bvpoly_sort` satisfies `sortSpec`. -/
public theorem bvpoly_sort_wp (Γ : Env)
    (hMP : Γ.Has "bvpoly_merge_pass" mergePassSpec)
    (hCR : Γ.Has "bvpoly_copy_range" copyRangeSpec) :
    ∀ xs m Q X, sortSpec xs m Q X → Func.wp Γ bvpoly_sort_body xs m Q X := by
  rintro ⟨work, cap, n, ⟨⟩⟩ mem Q X ⟨ws, R, hm, hwl, hncap, hcapLt, hQ⟩
  dsimp only [Func.wp, bvpoly_sort_body, op1, op2]
  obtain ⟨h3le, htkL, hdrL, hmSplit, hrejoin⟩ :=
    array64_split_soa3_sort work cap ws R hwl hcapLt hm
  have h0n : 0 + n.toNat ≤ cap.toNat := Nat.zero_add _ ▸ hncap
  refine wp_step_mul_i64 (wp_mul_add ?_)
  refine wp_loop_inv (ts := [i64])
    (fun (width, ()) ml => ∃ (a b : List (BitVec 64)),
      a.length = 3 * cap.toNat ∧ b.length = 3 * cap.toNat ∧
      0 < width.toNat ∧ width.toNat < 2 ^ 31 ∧
      List.Perm (termsSlice a cap.toNat 0 n.toNat) (termsSlice ws cap.toNat 0 n.toNat) ∧
      (array (t := i64) work a ⋆ array (t := i64) (work + 3#64 * cap * 8#64) b ⋆ R) ml)
    (fun (width, ()) _ => n.toNat - width.toNat)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJ (1#64, ()) mem ⟨ws.take (3 * cap.toNat), ws.drop (3 * cap.toNat), htkL, hdrL,
        by decide, by decide, by rw [termsSlice_take_eq ws cap.toNat 0 n.toNat h0n h3le], hmSplit⟩)
    (fun J ((width : BitVec 64), ()) ml hinv ih => ?_)
  rcases hinv with ⟨a, b, hal, hbl, hwPos, hwLt, hperm, hml⟩
  dsimp only [Blocks.get_here]
  refine wp_jnz_ult (fun hwnNat => ?_) fun _ => ?_
  · dsimp only [Arg.val] at hwnNat
    have hwLt30 : width.toNat < 2 ^ 30 := Nat.lt_trans (Nat.lt_of_lt_of_le hwnNat hncap) hcapLt
    refine call_step hMP ⟨a, b, R, hml, hal, hbl, hncap, hwPos, hwLt30, hcapLt,
      fun b1 ml1 hb1l hperm1 hm1 => ?_⟩
    dsimp only [vals, Tup.map, Arg.val] at hb1l hperm1 hm1 ⊢
    have hw2Eq : (width + width).toNat = width.toNat + width.toNat :=
      bv64_add_toNat width width (Nat.lt_trans (Nat.add_lt_add hwLt30 hwLt30) (by decide))
    refine wp_step_add_i64 (wp_jnz_ult (fun hw2n => ?_) fun _ => ?_)
    · dsimp only [Arg.val] at hw2n
      have hw2Pos : 0 < (width + width).toNat := hw2Eq ▸ Nat.add_pos_left hwPos _
      have hw2Lt30 : (width + width).toNat < 2 ^ 30 :=
        Nat.lt_trans (Nat.lt_of_lt_of_le hw2n hncap) hcapLt
      refine call_step hMP ⟨b1, a, R, sep_swap2 hm1, hb1l.trans hbl, hal, hncap,
        hw2Pos, hw2Lt30, hcapLt, fun a2 ml2 ha2l hperm2 hm2 => ?_⟩
      dsimp only [vals, Tup.map, Arg.val] at ha2l hperm2 hm2 ⊢
      have hw4Eq : (width + width + (width + width)).toNat =
          (width + width).toNat + (width + width).toNat :=
        bv64_add_toNat _ _ (Nat.lt_trans (Nat.add_lt_add hw2Lt30 hw2Lt30) (by decide))
      refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      exact ih (width + width + (width + width), ()) ml2
        (by dsimp only; exact Nat.sub_lt_sub_left hwnNat (by
          rw [hw4Eq, hw2Eq]
          exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hwPos) (Nat.le_add_right _ _)))
        ⟨a2, b1, ha2l.trans hal, hb1l.trans hbl, hw4Eq ▸ Nat.add_pos_left hw2Pos _,
          hw4Eq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add hw2Lt30 hw2Lt30) (by decide),
          hperm2.trans (hperm1.trans hperm), sep_swap2 hm2⟩
    · refine call_step hCR ⟨b1, a, R, sep_swap2 hm1, hb1l.trans hbl, hal, Nat.zero_le _, hncap,
        by dsimp only [Arg.val]; rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add,
            Nat.sub_zero]; exact hncap,
        hcapLt, fun a2 ml2 ha2l _ hcopy hm2 => ?_⟩
      dsimp only [vals, Tup.map, Arg.val] at ha2l hcopy hm2 ⊢
      rw [wp_ret]; dsimp only [vals, Arg.val]
      obtain ⟨ws', hws'l, htk, hmOut⟩ :=
        hrejoin a2 b1 ml2 (ha2l.trans hal) (hb1l.trans hbl) (sep_swap2 hm2)
      have hcopy0 : termsSlice a2 cap.toNat 0 n.toNat = termsSlice b1 cap.toNat 0 n.toNat := by
        simpa only [show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] using hcopy
      exact hQ ws' ml2 hws'l (by
        rw [← termsSlice_take_eq ws' cap.toNat 0 n.toNat h0n (hws'l ▸ h3le), htk, hcopy0]
        exact hperm1.trans hperm) hmOut
  · rw [wp_ret]; dsimp only [vals, Arg.val]
    obtain ⟨ws', hws'l, htk, hmOut⟩ := hrejoin a b ml hal hbl hml
    exact hQ ws' ml hws'l (by
      rw [← termsSlice_take_eq ws' cap.toNat 0 n.toNat h0n (hws'l ▸ h3le), htk]; exact hperm) hmOut

/-! ## 2. Zero-Cancellation & SWAR Polynomial Multiplication WP Proofs -/

private theorem check_zero_reset_step {w : Nat} {ws : List (BitVec 64)}
    {cap i : BitVec 64} {mask sum km0 km1 : BitVec 64}
    (hvw : ValidWidth w) (hmask : mask = widthMask w) (hsum : (sum &&& mask) = 0#64)
    (hi1' : (i + 1).toNat = i.toNat + 1)
    (heval : ∀ env : Nat → BitVec w,
      evalPoly env (termsSlice ws cap.toNat 0 i.toNat) =
        sum.truncate w * evalMonom km0 km1 env) :
    ∀ env : Nat → BitVec w,
      evalPoly env (termsSlice ws cap.toNat 0 (i + 1).toNat) =
        (ws.getD i.toNat 0#64).truncate w *
          evalMonom (ws.getD (cap.toNat + i.toNat) 0#64)
            (ws.getD (2 * cap.toNat + i.toNat) 0#64) env := by
  intro env
  have hsum0 : sum.truncate w = 0#w := (truncate_eq_zero_iff_and_mask hvw sum).mpr (hmask ▸ hsum)
  rw [hi1', termsSlice_snoc, evalPoly_snoc, heval env, hsum0, BitVec.zero_mul, BitVec.zero_add]
  simp only [Nat.zero_add, evalTerm, termAt, BitVec.truncate]

/-- `bvpoly_check_zero` satisfies `checkZeroSpec`. -/
public theorem bvpoly_check_zero_wp (Γ : Env) :
    ∀ xs m Q X, checkZeroSpec xs m Q X → Func.wp Γ bvpoly_check_zero_body xs m Q X := by
  rintro ⟨work, cap, n, mask, ⟨⟩⟩ mem Q X ⟨ws, w, R, hm, h3, hncap, hcapLt, hvw, hmask, hQ⟩
  dsimp only [Func.wp, bvpoly_check_zero_body, op1, op2]
  have hwLe64 : w ≤ 64 := validWidth_le64 hvw
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  refine wp_jnz_eq (fun hn0 => hQ 1#64 (Or.inr rfl) fun _ env => by
    dsimp only [Arg.val] at hn0; rw [hn0]; rfl) fun hnNe => ?_
  dsimp only [Arg.val] at hnNe
  have hnPos : 0 < n.toNat := Nat.pos_of_ne_zero fun h => hnNe (BitVec.eq_of_toNat_eq h)
  have hcapPos : 0 < cap.toNat := Nat.lt_of_lt_of_le hnPos hncap
  refine wp_step_mul_i64 ?_
  refine wp_load_a64 cap.toNat (addr_mul8_var work cap) hm
    (Nat.add_zero cap.toNat ▸ idx1_le hcapPos h3) ?_
  refine wp_load_a64 (2 * cap.toNat) (addr_mul8 work (2#64 * cap) _ (bv64_2cap cap hcapLt).2) hm
    (Nat.add_zero (2 * cap.toNat) ▸ idx2_le hcapPos h3) ?_
  refine wp_load_a64 0 (addr_mul8_imm work 0) hm (idx0_le hcapPos h3) ?_
  refine wp_loop_inv (ts := [i64, i64, i64, i64])
    (fun (km0, km1, sum, i, ()) ml =>
      ml = mem ∧ 1 ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
      ∀ env : Nat → BitVec w,
        evalPoly env (termsSlice ws cap.toNat 0 i.toNat) =
          sum.truncate w * evalMonom km0 km1 env)
    (fun (_, _, _, i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      refine hJ _ mem ⟨rfl, Nat.le_refl _, hnPos, fun env => ?_⟩
      have h1 : termsSlice ws cap.toNat 0 (1 : BitVec 64).toNat = [termAt ws cap.toNat 0] := by
        simp only [show (1 : BitVec 64).toNat = 1 from rfl, termsSlice, List.range_one,
          List.map_cons, List.map_nil, Nat.add_zero]
      rw [h1]
      simp only [evalPoly, BitVec.add_zero, evalTerm, termAt, Nat.add_zero, BitVec.truncate]
      rw [getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl])
    (fun J ((km0 : BitVec 64), (km1 : BitVec 64), (sum : BitVec 64), (i : BitVec 64), ())
      ml hinv ih => ?_)
  rcases hinv with ⟨hmlEq, hi1, hile, heval⟩; subst ml
  dsimp only [Blocks.get_here]
  have hi1' : (i + 1).toNat = i.toNat + 1 := bv64_add1_le (Nat.le_trans hile hncap) hcapLt
  have h1ile : 1 ≤ (i + 1).toNat := hi1' ▸ Nat.le_add_left 1 _
  refine wp_jnz_ult (fun hiLt => ?_) fun hiGe => ?_
  · dsimp only [Arg.val] at hiLt
    have hiCap : i.toNat < cap.toNat := Nat.lt_of_lt_of_le hiLt hncap
    refine wp_step_add_i64 (wp_load_a64 (cap.toNat + i.toNat)
      (addr_cap_mul8 work cap i hcapLt hiCap) hm (idx1_le hiCap h3) ?_)
    refine wp_step_add_i64 (wp_load_a64 (2 * cap.toNat + i.toNat)
      (addr_2cap_mul8 work cap i hcapLt hiCap) hm (idx2_le hiCap h3) ?_)
    fjoin_tup (fun (k : Tup Val [i64, i64, i64]) ml' =>
      ml' = mem ∧ ∀ env : Nat → BitVec w,
        evalPoly env (termsSlice ws cap.toNat 0 (i + 1).toNat) =
          k.2.2.1.truncate w * evalMonom k.1 k.2.1 env)
    · rintro ⟨km0', km1', sum', ⟨⟩⟩ ml' ⟨hml', heval'⟩; subst ml'
      refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      exact ih (km0', km1', sum', i + 1, ()) mem
        (by dsimp only; rw [hi1']; exact Nat.sub_succ_lt_self _ _ hiLt)
        ⟨rfl, h1ile, hi1' ▸ hiLt, heval'⟩
    · intro ⟨Js, ⟨⟩⟩ hJs
      fjoin_tup (fun (_ : Tup Val []) m => m = mem)
      · rintro ⟨⟩ m hmEq; rw [hmEq]
        refine wp_step_and_i64 (wp_jnz_ne (fun _ => hret0) fun hsum0 => ?_)
        dsimp only [Arg.val] at hsum0
        refine wp_load_a64 i.toNat (addr_mul8_var work i) hm (idx0_le hiCap h3) ?_
        rw [wp_jump]; dsimp only [vals, Arg.val]
        refine hJs _ mem ⟨rfl, fun env => ?_⟩
        rw [check_zero_reset_step hvw hmask hsum0 hi1' heval env,
          getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl]
      · intro ⟨Je, ⟨⟩⟩ hJe
        refine wp_jnz_eq (fun hcm0 => ?_) fun _ => by rw [wp_jump]; exact hJe () mem rfl
        refine wp_jnz_eq (fun hcm1 => ?_) fun _ => by rw [wp_jump]; exact hJe () mem rfl
        dsimp only [Arg.val] at hcm0 hcm1
        refine wp_load_a64 i.toNat (addr_mul8_var work i) hm (idx0_le hiCap h3) ?_
        refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
        refine hJs _ mem ⟨rfl, fun env => ?_⟩
        rw [hi1', termsSlice_snoc, evalPoly_snoc, heval env]
        simp only [Nat.zero_add, evalTerm, termAt]
        rw [getD0_eq_getElem ws (cap.toNat + i.toNat) (idx1_le hiCap h3), hcm0,
          getD0_eq_getElem ws (2 * cap.toNat + i.toNat) (idx2_le hiCap h3), hcm1,
          evalTerm_add_same_monom hwLe64 env, ← getElem_eq_getD0 ws (idx0_le hiCap h3) rfl]
  · dsimp only [Arg.val] at hiGe
    refine wp_step_and_i64 (wp_jnz_ne (fun _ => hret0) fun hsum0 => ?_)
    dsimp only [Arg.val] at hsum0
    refine hQ 1#64 (Or.inr rfl) fun _ env => ?_
    have hsumZ : sum.truncate w = 0#w :=
      (truncate_eq_zero_iff_and_mask hvw sum).mpr (hmask ▸ hsum0)
    rw [← Nat.le_antisymm hile hiGe, heval env, hsumZ, BitVec.zero_mul]

private theorem decodeTermsAt_1_getElem {ws : List (BitVec 64)} {pt : List BvTerm} {i : Nat}
    (hpos : 0 < ws.length) (hpt : pt = decodeTermsAt ws 1 (ws.getD 0 0#64).toNat)
    (hi : i < ws[0].toNat) :
    pt[i]'(by rw [hpt, decodeTermsAt_length, getD0_eq_getElem _ _ hpos]; exact hi) =
      ⟨ws.getD (1 + 3 * i) 0#64, ws.getD (2 + 3 * i) 0#64, ws.getD (3 + 3 * i) 0#64⟩ := by
  subst hpt
  have hd := decodeTermsAt_getElem ws (ws.getD 0 0#64).toNat 1 i
    (by rw [getD0_eq_getElem _ _ hpos]; exact hi)
  rw [hd, show 1 + 3 * i + 1 = 2 + 3 * i by rw [Nat.add_comm (1 + 3 * i) 1, ← Nat.add_assoc],
    show 1 + 3 * i + 2 = 3 + 3 * i by rw [Nat.add_comm (1 + 3 * i) 2, ← Nat.add_assoc]]

private theorem mul_row_step_post {ts1 ws2 ws ws' pk : List (BitVec 64)}
    {pt2 : List BvTerm} {cap out0 sign out j : BitVec 64}
    (hws'l : ws'.length = ws.length) (h3cap : 3 * cap.toNat ≤ ws.length)
    (h2pos : 0 < ws2.length) (hpt2Eq : pt2 = decodeTermsAt ws2 1 (ws2.getD 0 0#64).toNat)
    (hn2Eq : ws2[0].toNat = pt2.length)
    (houtCap : out0.toNat + pt2.length ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hjLt : j.toNat < ws2[0].toNat) (houtEq : out.toNat = out0.toNat + j.toNat)
    (hmAValid : monomValid (ts1.getD 1 0#64) (ts1.getD 2 0#64))
    (hmBValid : monomValid (ws2.getD (2 + 3 * j.toNat) 0#64) (ws2.getD (3 + 3 * j.toNat) 0#64))
    (heval : ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
        evalPoly env (termsSlice ws cap.toNat 0 out0.toNat) +
        sign.truncate w *
          (evalTerm env ⟨ts1.getD 0 0#64, ts1.getD 1 0#64, ts1.getD 2 0#64⟩ *
            evalPoly env (pt2.take j.toNat)))
    (hpk0 : pk = ((ws'.set out.toNat
        (ts1.getD 0 0#64 * sign * ws2.getD (1 + 3 * j.toNat) 0#64)).set
        (cap.toNat + out.toNat) (ts1.getD 1 0#64 + ws2.getD (2 + 3 * j.toNat) 0#64)).set
        (2 * cap.toNat + out.toNat) (ts1.getD 2 0#64 + ws2.getD (3 + 3 * j.toNat) 0#64)) :
    pk.length = ws.length ∧ (j + 1).toNat ≤ ws2[0].toNat ∧
    (out + 1).toNat = out0.toNat + (j + 1).toNat ∧
    (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice pk cap.toNat 0 (out + 1).toNat) =
        evalPoly env (termsSlice ws cap.toNat 0 out0.toNat) +
        sign.truncate w *
          (evalTerm env ⟨ts1.getD 0 0#64, ts1.getD 1 0#64, ts1.getD 2 0#64⟩ *
            evalPoly env (pt2.take (j + 1).toNat))) := by
  have hjLtPt2 : j.toNat < pt2.length := hn2Eq ▸ hjLt
  have houtLt : out.toNat < cap.toNat :=
    houtEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLtPt2 _) houtCap
  have hj1 : (j + 1).toNat = j.toNat + 1 :=
    bv64_add1_lt (Nat.lt_of_lt_of_le hjLtPt2 (Nat.le_trans (Nat.le_add_left _ _) houtCap)) hcapLt
  have hout1 : (out + 1).toNat = out.toNat + 1 := bv64_add1_lt houtLt hcapLt
  refine ⟨by simp only [hpk0, List.length_set, hws'l], hj1 ▸ hjLt,
    by rw [hout1, hj1, houtEq, Nat.add_assoc], fun w hw env => ?_⟩
  rw [hout1, hj1, hpk0]
  have hwsS := termsSlice_write_snoc ws' cap.toNat 0 out.toNat
    (ts1.getD 0 0#64 * sign * ws2.getD (1 + 3 * j.toNat) 0#64)
    (ts1.getD 1 0#64 + ws2.getD (2 + 3 * j.toNat) 0#64)
    (ts1.getD 2 0#64 + ws2.getD (3 + 3 * j.toNat) 0#64)
    (Nat.zero_add _ ▸ houtLt) (hws'l ▸ h3cap)
  simp only [Nat.zero_add] at hwsS
  rw [hwsS, evalPoly_snoc, heval w hw env, evalPoly_take_snoc env pt2 j.toNat hjLtPt2,
    BitVec.mul_add, BitVec.mul_add, BitVec.add_assoc]
  congr 1; rw [decodeTermsAt_1_getElem h2pos hpt2Eq hjLt]; unfold evalTerm
  rw [truncate_mul hw, truncate_mul hw, evalMonom_add _ _ _ _ hmAValid hmBValid env]
  simp only [BitVec.truncate]
  have hmul5 : ∀ (a s b x y : BitVec w), a * s * b * (x * y) = s * (a * x * (b * y)) := by
    intro a s b x y
    rw [BitVec.mul_comm a s, BitVec.mul_assoc s a b, BitVec.mul_assoc s (a * b),
      BitVec.mul_assoc a b, ← BitVec.mul_assoc b x y, BitVec.mul_comm b x,
      BitVec.mul_assoc x b y, BitVec.mul_assoc a x]
  rw [hmul5]

private theorem ws2_k_3j_lt {len n j k : Nat} (hlen : len = 1 + 3 * n) (hj : j < n)
    (hk : k ≤ 3) : k + 3 * j < len := by
  have h4 : 4 + 3 * j ≤ len := by
    rw [hlen, show 4 + 3 * j = 1 + 3 * (j + 1) by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (3 * j) 3, ← Nat.add_assoc]]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 hj) 1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_of_le hk) (3 * j)) h4

/-- `bvpoly_mul_row` satisfies `mulRowSpec`. -/
public theorem bvpoly_mul_row_wp (Γ : Env) :
    ∀ xs m Q X, mulRowSpec xs m Q X → Func.wp Γ bvpoly_mul_row_body xs m Q X := by
  rintro ⟨t1, p2, work, cap, out0, sign, ⟨⟩⟩ mem Q X
    ⟨ts1, ws2, ws, pt2, R, hm, hts1l, hp2, hlt2, h3cap, houtCap, hcapLt, hQ⟩
  obtain ⟨h2pos, h2nt, h23, hpt2Eq, h2len⟩ := parsePolyAt_elim hp2
  have hws2Len : ws2.length = 1 + 3 * ws2[0].toNat := by rw [h2len, getD0_eq_getElem _ _ h2pos]
  have hn2Eq : ws2[0].toNat = pt2.length := by
    rw [hpt2Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h2pos]
  dsimp only [Func.wp, bvpoly_mul_row_body, op1, op2]
  have ht0 : 0 < ts1.length := hts1l ▸ by decide
  have ht1 : 1 < ts1.length := hts1l ▸ by decide
  have ht2 : 2 < ts1.length := hts1l ▸ by decide
  refine wp_load_a64 0 (addr_mul8_imm t1 0) (sep3_1 hm) ht0 (wp_step_mul_i64 ?_)
  refine wp_load_a64 1 (addr_mul8_imm t1 1) (sep3_1 hm) ht1 ?_
  refine wp_load_a64 2 (addr_mul8_imm t1 2) (sep3_1 hm) ht2 ?_
  refine wp_step_or_i64 (wp_step_and_i64 (wp_jnz_ne
    (fun _ => hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)) fun hma0 => ?_))
  dsimp only [Arg.val] at hma0
  have hmAValid : monomValid (ts1.getD 1 0#64) (ts1.getD 2 0#64) := by
    apply monomValid_of_or_and_eq_zero
    rw [← getElem_eq_getD0 ts1 ht1 rfl, ← getElem_eq_getD0 ts1 ht2 rfl]; exact hma0
  refine wp_load_a64 0 (addr_mul8_imm p2 0) (sep3_2 hm) h2pos (wp_step_add_i64 ?_)
  refine wp_loop_inv (ts := [i64, i64])
    (fun (out, j, ()) ml => ∃ ws' : List (BitVec 64),
      ws'.length = ws.length ∧ j.toNat ≤ ws2[0].toNat ∧ out.toNat = out0.toNat + j.toNat ∧
      (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
        evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
          evalPoly env (termsSlice ws cap.toNat 0 out0.toNat) +
          sign.truncate w *
            (evalTerm env ⟨ts1.getD 0 0#64, ts1.getD 1 0#64, ts1.getD 2 0#64⟩ *
              evalPoly env (pt2.take j.toNat))) ∧
      (array (t := i64) t1 ts1 ⋆ array (t := i64) p2 ws2 ⋆ array (t := i64) work ws' ⋆ R) ml)
    (fun (_, j, ()) _ => ws2[0].toNat - j.toNat)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJ (out0, 0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, (Nat.add_zero _).symm,
        fun w _ env => by simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero,
          evalPoly, BitVec.mul_zero, BitVec.add_zero], hm⟩)
    (fun J ((out : BitVec 64), (j : BitVec 64), ()) ml hinv ih => ?_)
  rcases hinv with ⟨ws', hws'l, hjLe, houtEq, heval, hml⟩
  dsimp only [Blocks.get_here]
  have hj1 : (j + 1).toNat = j.toNat + 1 :=
    bv64_add1_le (Nat.le_trans hjLe (hn2Eq ▸ Nat.le_trans (Nat.le_add_left _ _) houtCap)) hcapLt
  refine wp_jnz_ult (fun hjLt => ?_) fun hjGe => ?_
  · dsimp only [Arg.val] at hjLt
    have hjLt30 : j.toNat < 2 ^ 30 := Nat.lt_of_lt_of_le hjLt
      (hn2Eq ▸ Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) houtCap) (Nat.le_of_lt hcapLt))
    have h1j := ws2_k_3j_lt hws2Len hjLt (by decide : 1 ≤ 3)
    have h2j := ws2_k_3j_lt hws2Len hjLt (by decide : 2 ≤ 3)
    have h3j := ws2_k_3j_lt hws2Len hjLt (Nat.le_refl 3)
    refine wp_step_mul_i64 (wp_step_add_i64 (wp_load_a64 (1 + 3 * j.toNat)
      (addr_k_3j_mul8 p2 j 1 (by decide) hjLt30) (sep3_2 hml) h1j ?_))
    refine wp_step_mul_i64 (wp_step_add_i64 (wp_load_a64 (2 + 3 * j.toNat)
      (addr_k_3j_mul8 p2 j 2 (by decide) hjLt30) (sep3_2 hml) h2j ?_))
    refine wp_step_mul_i64 (wp_step_add_i64 (wp_load_a64 (3 + 3 * j.toNat)
      (addr_k_3j_mul8 p2 j 3 (Nat.le_refl 3) hjLt30) (sep3_2 hml) h3j ?_))
    refine wp_step_or_i64 (wp_step_and_i64 (wp_jnz_ne
      (fun _ => hQ 0xFFFFFFFFFFFFFFFF#64 ws' ml hws'l hml (fun h => absurd rfl h)) fun hmb0 => ?_))
    dsimp only [Arg.val] at hmb0
    have houtLt : out.toNat < cap.toNat :=
      houtEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hn2Eq ▸ hjLt) _) houtCap
    have h3ws' : 3 * cap.toNat ≤ ws'.length := hws'l ▸ h3cap
    refine wp_mul_add (wp_step_mul_i64 (wp_store_array (t := i64) (i := out.toNat) i64_bytes_le
      (by dsimp only [Arg.val]; exact addr_mul8_var work out) (idx0_le houtLt h3ws')
      (sep3_3 hml) fun m1 hm1 => ?_))
    refine wp_step_add_i64 (wp_mul_add (wp_step_add_i64 (wp_store_array (t := i64)
      (i := cap.toNat + out.toNat) i64_bytes_le
      (by dsimp only [Arg.val]; exact addr_cap_mul8 work cap out hcapLt houtLt)
      (set_lt (idx1_le houtLt h3ws')) hm1 fun m2 hm2 => ?_)))
    refine wp_step_add_i64 (wp_mul_add (wp_step_add_i64 (wp_store_array (t := i64)
      (i := 2 * cap.toNat + out.toNat) i64_bytes_le
      (by dsimp only [Arg.val]; exact addr_cap2_mul8 work cap out hcapLt houtLt)
      (set_lt (set_lt (idx2_le houtLt h3ws'))) hm2 fun m3 hm3 => ?_)))
    refine wp_step_add_i64 (wp_step_add_i64 ?_); rw [wp_jump]; dsimp only [vals, Arg.val] at hm3 ⊢
    have hmBValid : monomValid (ws2.getD (2 + 3 * j.toNat) 0#64)
        (ws2.getD (3 + 3 * j.toNat) 0#64) := by
      apply monomValid_of_or_and_eq_zero
      rw [← getElem_eq_getD0 ws2 h2j rfl, ← getElem_eq_getD0 ws2 h3j rfl]; exact hmb0
    let pk := ((ws'.set out.toNat (ts1[0]'ht0 * sign * ws2[1 + 3 * j.toNat]'h1j)).set
      (cap.toNat + out.toNat) (ts1[1]'ht1 + ws2[2 + 3 * j.toNat]'h2j)).set
      (2 * cap.toNat + out.toNat) (ts1[2]'ht2 + ws2[3 + 3 * j.toNat]'h3j)
    have hr := mul_row_step_post hws'l h3cap h2pos hpt2Eq hn2Eq houtCap hcapLt
      hjLt houtEq hmAValid hmBValid heval (pk := pk) (by
        dsimp only [pk]
        rw [getElem_eq_getD0 ts1 ht0 rfl, getElem_eq_getD0 ts1 ht1 rfl,
          getElem_eq_getD0 ts1 ht2 rfl, getElem_eq_getD0 ws2 h1j rfl,
          getElem_eq_getD0 ws2 h2j rfl, getElem_eq_getD0 ws2 h3j rfl])
    exact ih (out + 1, j + 1, ()) m3
      (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt)
      ⟨pk, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, sep3_3_back hm3⟩
  · dsimp only [Arg.val] at hjGe; rw [wp_ret]; dsimp only [vals, Arg.val]
    have hjEq : j.toNat = ws2[0].toNat := Nat.le_antisymm hjLe hjGe
    refine hQ out ws' ml hws'l hml fun _ => ⟨by rw [houtEq, hjEq, hn2Eq], fun w hw env => ?_⟩
    have h := heval w hw env; rw [hjEq, hn2Eq, List.take_length] at h; exact h

private theorem mul_acc_row_addr (p1 i : BitVec 64) (hiLt : i.toNat < 2 ^ 30) :
    p1 + BitVec.ofNat 64 (8 * (1 + 3 * i.toNat)) = p1 + 1#64 * 8#64 + 3#64 * i * 8#64 := by
  rw [BitVec.add_assoc]; congr 1; rw [← bv64_mul24_eq i hiLt]; apply BitVec.eq_of_toNat_eq
  have h8lt : 8 + 8 * (3 * i.toNat) < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 3 (Nat.le_of_lt hiLt))) 8)
    (by decide)
  have h24 : 8 * (3 * i.toNat) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ 8) h8lt
  rw [Nat.mul_add, Nat.mul_one, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (1#64 * 8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt h8lt, Nat.mod_eq_of_lt h24, Nat.mod_eq_of_lt h8lt]

private theorem mul_acc_step_post {ws1 ws'' ws' ws ws0 : List (BitVec 64)}
    {pt1 pt2 : List BvTerm} {cap accLen sign out out' i : BitVec 64} {ws2Len : Nat}
    (h1pos : 0 < ws1.length)
    (hpt1Eq : pt1 = decodeTermsAt ws1 1 (ws1.getD 0 0#64).toNat)
    (hn1Eq : ws1[0].toNat = pt1.length) (hws''l : ws''.length = ws.length)
    (hiLt1 : i.toNat < ws1[0].toNat) (hi1 : (i + 1).toNat = i.toNat + 1)
    (hout'Eq : out'.toNat = out.toNat + pt2.length)
    (houtEq : out.toNat = accLen.toNat + i.toNat * ws2Len) (hn2Len : ws2Len = pt2.length)
    (hrowEval : ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice ws'' cap.toNat 0 out'.toNat) =
        evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) +
        sign.truncate w *
          (evalTerm env ⟨((ws1.drop (1 + 3 * i.toNat)).take 3).getD 0 0#64,
            ((ws1.drop (1 + 3 * i.toNat)).take 3).getD 1 0#64,
            ((ws1.drop (1 + 3 * i.toNat)).take 3).getD 2 0#64⟩ *
           evalPoly env pt2))
    (hevalOut : ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
        evalPoly env (termsSlice ws0 cap.toNat 0 accLen.toNat) +
        sign.truncate w * (evalPoly env (pt1.take i.toNat) * evalPoly env pt2)) :
    ws''.length = ws.length ∧ (i + 1).toNat ≤ ws1[0].toNat ∧
    out'.toNat = accLen.toNat + (i + 1).toNat * ws2Len ∧
    (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice ws'' cap.toNat 0 out'.toNat) =
        evalPoly env (termsSlice ws0 cap.toNat 0 accLen.toNat) +
        sign.truncate w * (evalPoly env (pt1.take (i + 1).toNat) * evalPoly env pt2)) := by
  have hgetT : ∀ k < 3, ((ws1.drop (1 + 3 * i.toNat)).take 3).getD k 0#64 =
      ws1.getD (1 + 3 * i.toNat + k) 0#64 := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hk, List.getElem?_drop]
  refine ⟨hws''l, hi1 ▸ hiLt1,
    by rw [hi1, Nat.add_mul, Nat.one_mul, hout'Eq, houtEq, ← hn2Len, Nat.add_assoc],
    fun w hw env => ?_⟩
  rw [hi1, hrowEval w hw env, hevalOut w hw env, evalPoly_take_snoc env pt1 i.toNat (hn1Eq ▸ hiLt1),
    hgetT 0 (by decide), hgetT 1 (by decide), hgetT 2 (by decide)]
  rw [show (⟨ws1.getD (1 + 3 * i.toNat + 0) 0#64, ws1.getD (1 + 3 * i.toNat + 1) 0#64,
      ws1.getD (1 + 3 * i.toNat + 2) 0#64⟩ : BvTerm) = pt1[i.toNat]'(hn1Eq ▸ hiLt1) by
    rw [decodeTermsAt_1_getElem h1pos hpt1Eq hiLt1, Nat.add_zero,
      show 1 + 3 * i.toNat + 1 = 2 + 3 * i.toNat by
        rw [Nat.add_comm (1 + 3 * i.toNat) 1, ← Nat.add_assoc],
      show 1 + 3 * i.toNat + 2 = 3 + 3 * i.toNat by
        rw [Nat.add_comm (1 + 3 * i.toNat) 2, ← Nat.add_assoc]],
    BitVec.add_mul, BitVec.mul_add, BitVec.add_assoc]

/-- `bvpoly_mul_acc` satisfies `mulAccSpec`. -/
public theorem bvpoly_mul_acc_wp (Γ : Env)
    (hMR : Γ.Has "bvpoly_mul_row" mulRowSpec) :
    ∀ xs m Q X, mulAccSpec xs m Q X → Func.wp Γ bvpoly_mul_acc_body xs m Q X := by
  rintro ⟨p1, p2, work, cap, accLen, sign, ⟨⟩⟩ mem Q X
    ⟨ws1, ws2, ws, pt1, pt2, R, hm, hp1, hp2, hlt1, hlt2, h3cap, haccCap, hcapLt, hQ⟩
  obtain ⟨h1pos, h1nt, h13, hpt1Eq, h1len⟩ := parsePolyAt_elim hp1
  obtain ⟨h2pos, h2nt, h23, hpt2Eq, h2len⟩ := parsePolyAt_elim hp2
  have hws1Len : ws1.length = 1 + 3 * ws1[0].toNat := by rw [h1len, getD0_eq_getElem _ _ h1pos]
  have hn1Eq : ws1[0].toNat = pt1.length := by
    rw [hpt1Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h1pos]
  have hn2Eq : ws2[0].toNat = pt2.length := by
    rw [hpt2Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h2pos]
  dsimp only [Func.wp, bvpoly_mul_acc_body, op1, op2]
  have hfail : Q (0xFFFFFFFFFFFFFFFF#64, ()) mem :=
    hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
  refine wp_load_a64 0 (addr_mul8_imm p1 0) (sep3_1 hm) h1pos ?_
  refine wp_load_a64 0 (addr_mul8_imm p2 0) (sep3_2 hm) h2pos ?_
  refine wp_jnz_eq (fun hn1z => ?_) fun _ => ?_
  · dsimp only [Arg.val] at hn1z
    have hnil : pt1 = [] := List.eq_nil_of_length_eq_zero (hn1Eq ▸ congrArg BitVec.toNat hn1z)
    refine hQ accLen ws mem rfl hm fun _ => ⟨Nat.le_refl _, haccCap, fun w _ env => ?_⟩
    simp only [hnil, evalPoly, BitVec.zero_mul, BitVec.mul_zero, BitVec.add_zero]
  refine wp_jnz_eq (fun hn2z => ?_) fun _ => ?_
  · dsimp only [Arg.val] at hn2z
    have hnil : pt2 = [] := List.eq_nil_of_length_eq_zero (hn2Eq ▸ congrArg BitVec.toNat hn2z)
    refine hQ accLen ws mem rfl hm fun _ => ⟨Nat.le_refl _, haccCap, fun w _ env => ?_⟩
    simp only [hnil, evalPoly, BitVec.mul_zero, BitVec.add_zero]
  refine wp_jnz_ugt (fun _ => hfail) fun hn1LeC => wp_jnz_ugt (fun _ => hfail) fun hn2LeC => ?_
  dsimp only [Arg.val] at hn1LeC hn2LeC
  refine wp_step_mul_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hprodLe => ?_))
  dsimp only [Arg.val] at hprodLe
  have hmulLt64 : ws1[0].toNat * ws2[0].toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_of_le_of_lt hn1LeC hcapLt))
      (Nat.le_of_lt (Nat.lt_of_le_of_lt hn2LeC hcapLt))) (by decide)
  have hprodLeC : ws1[0].toNat * ws2[0].toNat ≤ cap.toNat - accLen.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hmulLt64, BitVec.toNat_sub_of_le haccCap] at hprodLe
    exact hprodLe
  refine wp_loop_inv (ts := [i64, i64])
    (fun (out, i, ()) ml => ∃ ws' : List (BitVec 64),
      ws'.length = ws.length ∧ i.toNat ≤ ws1[0].toNat ∧
      out.toNat = accLen.toNat + i.toNat * ws2[0].toNat ∧
      (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
        evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
          evalPoly env (termsSlice ws cap.toNat 0 accLen.toNat) +
          sign.truncate w * (evalPoly env (pt1.take i.toNat) * evalPoly env pt2)) ∧
      (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆ array (t := i64) work ws' ⋆ R) ml)
    (fun (_, i, ()) _ => ws1[0].toNat - i.toNat)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJ (accLen, 0#64, ()) mem ⟨ws, rfl, Nat.zero_le _,
        by show accLen.toNat = accLen.toNat + 0 * _; rw [Nat.zero_mul, Nat.add_zero],
        fun w _ env => by simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero,
          evalPoly, BitVec.zero_mul, BitVec.mul_zero, BitVec.add_zero], hm⟩)
    (fun J ((out : BitVec 64), (i : BitVec 64), ()) ml hinv ih => ?_)
  rcases hinv with ⟨ws', hws'l, hiLe, houtEq, hevalOut, hml⟩
  dsimp only [Blocks.get_here]
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_le (Nat.le_trans hiLe hn1LeC) hcapLt
  refine wp_jnz_ult (fun hiLt1 => ?_) fun hiGe1 => ?_
  · dsimp only [Arg.val] at hiLt1
    have houtCap : out.toNat + pt2.length ≤ cap.toNat := by
      have hmul : (i.toNat + 1) * ws2[0].toNat ≤ ws1[0].toNat * ws2[0].toNat :=
        Nat.mul_le_mul_right _ hiLt1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hle := Nat.add_le_add_left (Nat.le_trans hmul hprodLeC) accLen.toNat
      rw [Nat.add_sub_of_le haccCap, ← Nat.add_assoc] at hle; rwa [houtEq, ← hn2Eq]
    have h4le : 4 + 3 * i.toNat ≤ ws1.length := by
      rw [hws1Len, show 4 + 3 * i.toNat = 1 + 3 * (i.toNat + 1) by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (3 * i.toNat) 3, ← Nat.add_assoc]]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 hiLt1) 1
    have h4eq : 4 + 3 * i.toNat = (1 + 3 * i.toNat) + 3 := by
      rw [Nat.add_comm (1 + 3 * i.toNat) 3, ← Nat.add_assoc]
    have hsp1 := array64_split_slice p1 ws1 (1 + 3 * i.toNat) (4 + 3 * i.toNat)
      (Nat.add_le_add_right (by decide) _) h4le
      (nat_mul_lt_pow64 (by decide) (Nat.lt_trans hlt1 (by decide)))
    rw [h4eq, Nat.add_sub_cancel_left,
      mul_acc_row_addr p1 i (Nat.lt_trans hiLt1 (Nat.lt_of_le_of_lt hn1LeC hcapLt))] at hsp1
    have h3eq : ((ws1.drop (1 + 3 * i.toNat)).take 3).length = 3 := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left]
      exact Nat.le_sub_of_add_le' (h4eq ▸ h4le)
    refine wp_mul_add (wp_step_mul_i64 (wp_mul_add ?_))
    refine call_step hMR ⟨_, _, _, pt2, _, (sep_mul_acc_eq ..) ▸ hsp1 ▸ hml, h3eq, hp2, hlt2,
      hws'l ▸ h3cap, houtCap, hcapLt, fun out' ws'' ml' hws''l hmlOut hrowOk => ?_⟩
    dsimp only [vals, Tup.map, Arg.val] at hws''l hmlOut hrowOk ⊢
    have hmlBack := hsp1.symm ▸ (sep_mul_acc_eq ..).symm ▸ hmlOut
    refine wp_jnz_eq (fun _ => hQ 0xFFFFFFFFFFFFFFFF#64 ws'' ml' (hws''l.trans hws'l)
      hmlBack (fun h => absurd rfl h)) fun houtNe => ?_
    dsimp only [Arg.val] at houtNe
    refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
    obtain ⟨hout'Eq, hrowEval⟩ := hrowOk houtNe
    have hs := mul_acc_step_post h1pos hpt1Eq hn1Eq (hws''l.trans hws'l)
      hiLt1 hi1 hout'Eq houtEq hn2Eq hrowEval hevalOut
    exact ih (out', i + 1, ()) ml'
      (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt1)
      ⟨ws'', hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hmlBack⟩
  · dsimp only [Arg.val] at hiGe1; rw [wp_ret]; dsimp only [vals, Arg.val]
    have hiEq : i.toNat = ws1[0].toNat := Nat.le_antisymm hiLe hiGe1
    rw [hiEq] at houtEq
    have hle := Nat.add_le_add_left hprodLeC accLen.toNat; rw [Nat.add_sub_of_le haccCap] at hle
    refine hQ out ws' ml hws'l hml fun _ =>
      ⟨houtEq ▸ Nat.le_add_right _ _, houtEq ▸ hle, fun w hw env => ?_⟩
    have h := hevalOut w hw env; rw [hiEq, hn1Eq, List.take_length] at h; exact h

end LeanQbe.T.Examples.GrindCheckers.BvPoly
