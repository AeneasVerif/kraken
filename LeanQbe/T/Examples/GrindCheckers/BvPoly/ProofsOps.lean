/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
import LeanQbe.T.Examples.GrindCheckers.BvPoly.ProofsParse
import LeanQbe.T.Examples.GrindCheckers.Common.GrindMergeSortKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.BvPoly.ProofsOps`: Polynomial Copy, Merge-Sort, Zero-Check, & Multiply WP Proofs

Proves (`set_option framecalc.check true`, `<= std3`) the SoA polynomial manipulation,
bottom-up merge-sort, zero-cancellation, and SWAR multiply-accumulate functions of `bvpoly_module`:
`bvpoly_copy_range`, `bvpoly_monom_le`, `bvpoly_merge_run`, `bvpoly_merge_pass`, `bvpoly_sort`,
`bvpoly_check_zero`, `bvpoly_mul_row`, and `bvpoly_mul_acc`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Copy-Range & Bottom-Up Merge-Sort WP Proofs -/

private theorem bv64_i64_bytes : i64.bytes ≤ 2 ^ 64 := by decide

private theorem lt_of_ult64_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact decide_eq_true_eq.mp h

private theorem le_of_ult64_false {a b : BitVec 64} (h : a.ult b = false) :
    b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; exact Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

private theorem le_of_ule64_true {a b : BitVec 64} (h : a.ule b = true) :
    a.toNat ≤ b.toNat := by
  unfold BitVec.ule at h; exact decide_eq_true_eq.mp h

private theorem lt_of_ule64_false {a b : BitVec 64} (h : a.ule b = false) :
    b.toNat < a.toNat := by
  unfold BitVec.ule at h; exact Nat.not_le.mp (decide_eq_false_iff_not.mp h)

private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_cast h (by ac_rfl)

private theorem sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := sep_cast h (by ac_rfl)

private theorem sep_unswap12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := sep_cast h (by ac_rfl)

private theorem load64_step {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {P : BitVec 64 → Prop}
    (hi : i < xs.length) (hm : (array (t := i64) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (8 * i)) (hk : P xs[i]) :
    ∃ v, loadVal m i64 p = some v ∧ P v := by
  have h := loadVal_array (t := i64) bv64_i64_bytes hi hm
  change loadVal m i64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] at h
  exact ⟨xs[i], heq ▸ h, hk⟩

private theorem store64_step {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {P : Prop}
    (hi : i < xs.length) (hm : (array (t := i64) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (8 * i))
    (hk : (array (t := i64) a (xs.set i v) ⋆ R) (storeMem m i64 p v) → P) :
    storeOk m i64 p ∧ P := by
  obtain ⟨h1, h2⟩ := store_array v (t := i64) bv64_i64_bytes hi hm
  change storeOk m i64 (a + BitVec.ofNat 64 (8 * i)) at h1
  change (array (t := i64) a (xs.set i v) ⋆ R)
    (storeMem m i64 (a + BitVec.ofNat 64 (8 * i)) v) at h2
  rw [← heq] at h1 h2
  exact ⟨h1, hk h2⟩

private theorem addr_mul8_bv (p x : BitVec 64) {k : Nat}
    (hx : x.toNat = k) (hk : k < 2 ^ 60) :
    p + x * 8 = p + BitVec.ofNat 64 (8 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have h8k : 8 * k < 2 ^ 64 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hk (by decide))
    (by decide : 8 * 2 ^ 60 < 2 ^ 64)
  rw [BitVec.toNat_mul, hx, show (8 : BitVec 64).toNat = 8 from rfl,
    Common.toNat_ofNat_lt64 h8k, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact h8k), Nat.mul_comm]

private theorem addr_add_mul8_bv (p x y : BitVec 64) {a b : Nat}
    (hx : x.toNat = a) (hy : y.toNat = b) (hab : a + b < 2 ^ 60) :
    p + (x + y) * 8 = p + BitVec.ofNat 64 (8 * (a + b)) := by
  have hxy : (x + y).toNat = a + b := by
    rw [BitVec.toNat_add, hx, hy, Nat.mod_eq_of_lt (Nat.lt_trans hab (by decide : 2 ^ 60 < 2 ^ 64))]
  exact addr_mul8_bv p (x + y) hxy hab

private theorem bv64_add_toNat_self (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    (x + x).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hx hx)
    (by decide)), Nat.two_mul]

private theorem lt30_lt60 {x c : Nat} (hx : x < c) (hc : c < 2 ^ 30) : x < 2 ^ 60 :=
  Nat.lt_trans (Nat.lt_trans hx hc) (by decide)

private theorem add_lt60 {a b c : Nat} (ha : a ≤ c) (hb : b < c) (hc : c < 2 ^ 30) :
    a + b < 2 ^ 60 :=
  Nat.lt_trans
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb a) (Nat.add_le_add_right ha c))
    (Nat.lt_trans (Nat.add_lt_add hc hc) (by decide : 2 ^ 30 + 2 ^ 30 < 2 ^ 60))

private theorem bv64_add_toNat_of_lt60 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 60) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem bv64_add_2mul (x y : BitVec 64) (hx : x.toNat < 2 ^ 60) (hy : y.toNat < 2 ^ 60) :
    (x + x + y).toNat = 2 * x.toNat + y.toNat := by
  have h1 := bv64_add_toNat_self x hx
  have hlt : 2 * x.toNat + y.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hx (by decide)) hy)
      (by decide : 2 * 2 ^ 60 + 2 ^ 60 < 2 ^ 64)
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt hlt]

private theorem bv64_add1_lt60 {x : BitVec 64} (hx : x.toNat < 2 ^ 60) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hx) (by decide))]

private theorem bv64_sub1_lt60 {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - (1 : BitVec 64)).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le
    (BitVec.le_def.mpr (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; exact hx))

private theorem mul2_add_lt60 {x c : Nat} (hx : x < c) (hc : c < 2 ^ 30) :
    2 * c + x < 2 ^ 60 :=
  Nat.lt_trans
    (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hc (by decide)) (Nat.lt_trans hx hc))
    (by decide : 2 * 2 ^ 30 + 2 ^ 30 < 2 ^ 60)

private theorem idx0_lt {x c n : Nat} (hx : x < c) (hn : n = 3 * c) : x < n :=
  hn ▸ Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left c (by decide))

private theorem idx1_lt {x c n : Nat} (hx : x < c) (hn : n = 3 * c) : c + x < n :=
  hn ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx c)
    (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right c (by decide))

private theorem idx2_lt {x c n : Nat} (hx : x < c) (hn : n = 3 * c) : 2 * c + x < n :=
  hn ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx (2 * c))
    (by rw [← Nat.succ_mul]; exact Nat.le_refl _)

private theorem copy_d_lt_cap {d dstI srcI s srcEnd cap : Nat}
    (hs1 : srcI ≤ s) (hsLt : s < srcEnd) (hdcap : dstI + (srcEnd - srcI) ≤ cap)
    (hdEq : d = dstI + (s - srcI)) : d < cap := by
  have h1 : s - srcI < srcEnd - srcI := Nat.sub_lt_sub_right hs1 hsLt
  exact hdEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 dstI) hdcap

private theorem merge_o_lt_cap {lo mid hi p q o cap : Nat}
    (_hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (hhic : hi ≤ cap) (hoEq : o = p + (q - mid)) (hlt : p < mid ∨ q < hi) :
    o < cap := by
  have h1 : o < hi := by omega
  exact Nat.lt_of_lt_of_le h1 hhic

private abbrev termsSliceOps (cap : Nat) : MergeSliceOps (List (BitVec 64)) BvTerm where
  getSlice := fun ws lo len => termsSlice ws cap lo len
  atElem := fun ws i => termAt ws cap i
  slice_zero := fun _ _ => by simp [termsSlice]
  slice_snoc := fun ws lo n => termsSlice_snoc ws cap lo n
  slice_append := fun ws lo n1 n2 => termsSlice_append ws cap lo n1 n2
  slice_sub_of_eq := fun hle h => termsSlice_sub_of_eq hle h

/-- `bvpoly_copy_range` satisfies `copyRangeSpec`. -/
public theorem bvpoly_copy_range_wp (Γ : Env) :
    ∀ xs m Q X, copyRangeSpec xs m Q X → Func.wp Γ bvpoly_copy_range_body xs m Q X := by
  rintro ⟨src, dst, cap, srcI, srcEnd, dstI, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hsle, hsendc, hdcap, hcapLt, hQ⟩
  unfold Func.wp bvpoly_copy_range_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (s, d, rem, ()) ml => ∃ ds' : List (BitVec 64),
      ds'.length = ds.length ∧
      srcI.toNat ≤ s.toNat ∧ s.toNat ≤ srcEnd.toNat ∧
      rem.toNat = srcEnd.toNat - s.toNat ∧
      d.toNat = dstI.toNat + (s.toNat - srcI.toNat) ∧
      termsSlice ds' cap.toNat 0 dstI.toNat = termsSlice ds cap.toNat 0 dstI.toNat ∧
      termsSlice ds' cap.toNat dstI.toNat (s.toNat - srcI.toNat) =
        termsSlice ss cap.toNat srcI.toNat (s.toNat - srcI.toNat) ∧
      (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (fun (_, _, rem, ()) _ => rem.toNat)
    (fun J hJ => ?_) (fun J (s, d, rem, ()) ml hinv ih => ?_)
  · wp_unfold
    exact hJ (srcI, dstI, srcEnd - srcI, ()) mem
      ⟨ds, rfl, Nat.le_refl _, hsle, BitVec.toNat_sub_of_le hsle,
        by rw [Nat.sub_self, Nat.add_zero], rfl,
        by simp only [Nat.sub_self, termsSlice, List.range_zero, List.map_nil], hm⟩
  · rcases hinv with ⟨ds', hd'l, hs1, hs2, hremEq, hdEq, hpre, hcopied, hml⟩
    have h3ds : 3 * cap.toNat ≤ ds'.length := hd'l ▸ Nat.le_of_eq hdl.symm
    wp_unfold
    refine ⟨fun hremPos => ?_, fun hremZ => ?_⟩
    · have hremGt0 : 0 < rem.toNat := lt_of_ult64_true hremPos
      have hsLt : s.toNat < srcEnd.toNat := Nat.lt_of_sub_pos (hremEq ▸ hremGt0)
      have hsCap : s.toNat < cap.toNat := Nat.lt_of_lt_of_le hsLt hsendc
      have hdCap : d.toNat < cap.toNat := copy_d_lt_cap hs1 hsLt hdcap hdEq
      have hds'l3 : ds'.length = 3 * cap.toNat := hd'l.trans hdl
      have hcap60 : cap.toNat < 2 ^ 60 := Nat.lt_trans hcapLt (by decide)
      have hcs60 : cap.toNat + s.toNat < 2 ^ 60 := add_lt60 (Nat.le_refl _) hsCap hcapLt
      have hcd60 : cap.toNat + d.toNat < 2 ^ 60 := add_lt60 (Nat.le_refl _) hdCap hcapLt
      have hcsEq : (cap + s).toNat = cap.toNat + s.toNat := bv64_add_toNat_of_lt60 hcs60
      have hcdEq : (cap + d).toNat = cap.toNat + d.toNat := bv64_add_toNat_of_lt60 hcd60
      have hs60 : s.toNat < 2 ^ 60 := lt30_lt60 hsCap hcapLt
      have hd60 : d.toNat < 2 ^ 60 := lt30_lt60 hdCap hcapLt
      have hc2sEq : (cap + cap + s).toNat = 2 * cap.toNat + s.toNat :=
        bv64_add_2mul cap s hcap60 hs60
      have hc2dEq : (cap + cap + d).toNat = 2 * cap.toNat + d.toNat :=
        bv64_add_2mul cap d hcap60 hd60
      have hds1l : (ds'.set d.toNat ss[s.toNat]).length = 3 * cap.toNat :=
        (List.length_set ..).trans hds'l3
      have hds2l : ((ds'.set d.toNat ss[s.toNat]).set (cap.toNat + d.toNat)
          ss[cap.toNat + s.toNat]).length = 3 * cap.toNat := (List.length_set ..).trans hds1l
      refine load64_step (i := s.toNat) (idx0_lt hsCap hsl) (sep_assoc_r hml)
        (addr_mul8_bv src s rfl hs60) ?_
      refine store64_step (i := d.toNat) ss[s.toNat] (idx0_lt hdCap hds'l3) (sep_swap12 hml)
        (addr_mul8_bv dst d rfl hd60) (fun hm1 => ?_)
      have hm1' := sep_unswap12 hm1
      refine load64_step (i := cap.toNat + s.toNat) (idx1_lt hsCap hsl) (sep_assoc_r hm1')
        (addr_add_mul8_bv src cap s rfl rfl hcs60) ?_
      refine store64_step (i := cap.toNat + d.toNat) ss[cap.toNat + s.toNat]
        (idx1_lt hdCap hds1l) (sep_swap12 hm1')
        (addr_add_mul8_bv dst cap d rfl rfl hcd60) (fun hm2 => ?_)
      have hm2' := sep_unswap12 hm2
      refine load64_step (i := 2 * cap.toNat + s.toNat) (idx2_lt hsCap hsl) (sep_assoc_r hm2')
        (addr_mul8_bv src _ hc2sEq (mul2_add_lt60 hsCap hcapLt)) ?_
      refine store64_step (i := 2 * cap.toNat + d.toNat) ss[2 * cap.toNat + s.toNat]
        (idx2_lt hdCap hds2l) (sep_swap12 hm2')
        (addr_mul8_bv dst _ hc2dEq (mul2_add_lt60 hdCap hcapLt)) (fun hm3 => ?_)
      have hm3' := sep_unswap12 hm3
      let pk := ((ds'.set d.toNat ss[s.toNat]).set (cap.toNat + d.toNat)
        ss[cap.toNat + s.toNat]).set (2 * cap.toNat + d.toNat) ss[2 * cap.toNat + s.toNat]
      have hpk0 : pk = ((ds'.set d.toNat (ss.getD s.toNat 0#64)).set
          (cap.toNat + d.toNat) (ss.getD (cap.toNat + s.toNat) 0#64)).set
          (2 * cap.toNat + d.toNat) (ss.getD (2 * cap.toNat + s.toNat) 0#64) := by
        dsimp only [pk]
        rw [getD0_eq_getElem ss s.toNat (idx0_lt hsCap hsl),
          getD0_eq_getElem ss (cap.toNat + s.toNat) (idx1_lt hsCap hsl),
          getD0_eq_getElem ss (2 * cap.toNat + s.toNat) (idx2_lt hsCap hsl)]
      have hrem1 : (rem - (1 : BitVec 64)).toNat = rem.toNat - 1 := bv64_sub1_lt60 hremGt0
      have hr := (termsSliceOps cap.toNat).copy_step (pk := pk) hs1 hsLt hsendc
        hdcap hcapLt hremEq hdEq hpre hcopied
        (fun hlo hlt => by rw [hpk0]; exact termsSlice_write_lt _ _ _ _ _ _ _ _ hlo hlt)
        (fun hlt => by rw [hpk0, hdEq]; exact termsSlice_write_snoc _ _ _ _ _ _ _ hlt h3ds)
      refine ih (s + 1, d + 1, rem - 1, ()) _
        (by dsimp only; rw [hrem1]; exact Nat.sub_succ_lt_self _ _ hremGt0)
        ⟨pk, (List.length_set ..).trans ((List.length_set ..).trans
          ((List.length_set ..).trans hd'l)),
          hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, hm3'⟩
    · have hrem0 : rem.toNat = 0 := Nat.eq_zero_of_le_zero (le_of_ult64_false hremZ)
      have hsEq : s.toNat = srcEnd.toNat :=
        Nat.le_antisymm hs2 (Nat.le_of_sub_eq_zero (hrem0 ▸ hremEq.symm))
      have hdRet : d = dstI + (srcEnd - srcI) := by
        apply BitVec.eq_of_toNat_eq
        rw [hsEq] at hdEq
        have hdLt : dstI.toNat + (srcEnd.toNat - srcI.toNat) < 2 ^ 64 :=
          Nat.lt_trans (Nat.lt_of_le_of_lt hdcap hcapLt) (by decide)
        rw [hdEq, BitVec.toNat_add, BitVec.toNat_sub_of_le hsle, Nat.mod_eq_of_lt hdLt]
      rw [hdRet]
      exact hQ ds' ml hd'l hpre (hsEq ▸ hcopied) hml

/-- `bvpoly_monom_le` satisfies `monomLeSpec`. -/
public theorem bvpoly_monom_le_wp (Γ : Env) :
    ∀ xs m Q X, monomLeSpec xs m Q X → Func.wp Γ bvpoly_monom_le_body xs m Q X := by
  rintro ⟨am0, am1, bm0, bm1, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bvpoly_monom_le_body
  wp_unfold
  exact ⟨fun _ => hQ 1#64, fun _ => ⟨fun _ => hQ 0#64, fun _ =>
    ⟨fun _ => hQ 1#64, fun _ => hQ 0#64⟩⟩⟩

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
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_copy_range"
        (Arg.var src, Arg.var dst, Arg.var cap, Arg.var p, Arg.var mid, Arg.var o, ())
        fun (p_r : Tup Val [i64]) =>
        Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_copy_range"
          (Arg.var src, Arg.var dst, Arg.var cap, Arg.var q, Arg.var hi, Arg.var p_r.1, ())
          fun _ => Expr.ret (Arg.var hi, ()))
      ml := by
  refine ⟨fun r ml2 => r.1 = o + (mid - p) ∧ ∃ ds2 : List (BitVec 64), ds2.length = ds'.length ∧
      termsSlice ds2 cap.toNat 0 o.toNat = termsSlice ds' cap.toNat 0 o.toNat ∧
      termsSlice ds2 cap.toNat o.toNat (mid.toNat - p.toNat) =
        termsSlice ss cap.toNat p.toNat (mid.toNat - p.toNat) ∧
      (array (t := i64) src ss ⋆ array (t := i64) dst ds2 ⋆ R) ml2,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hCR
    dsimp only [copyRangeSpec, vals, Tup.map, Arg.val]
    exact ⟨ss, ds', R, hml, hsl, hd'l.trans hdl, hpm, by omega, by omega, hcapLt,
      fun ds2 m2 h2 hp2 hc2 hm2 => ⟨rfl, ds2, h2, hp2, hc2, hm2⟩⟩
  rintro ⟨_, ⟨⟩⟩ ml2 ⟨rfl, ds2, hd2l, hpre2, hcp2, hm2⟩
  dsimp only at *
  have ho2Eq : (o + (mid - p)).toNat = o.toNat + (mid.toNat - p.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le hpm, Nat.mod_eq_of_lt]
    exact Nat.lt_trans (by omega) (by decide : 2 ^ 30 < 2 ^ 64)
  refine ⟨fun _ m' => Q (hi, ()) m', X, ?_, fun _ m' h => by wp_unfold; exact h,
    fun _ _ _ _ h => h⟩
  apply hCR
  dsimp only [copyRangeSpec, vals, Tup.map, Arg.val]
  refine ⟨ss, ds2, R, hm2, hsl, hd2l.trans (hd'l.trans hdl), hqh, hhic, by omega, hcapLt,
    fun ds3 ml3 hd3l hpre3 hcp3 hm3 => ?_⟩
  rw [ho2Eq] at hpre3 hcp3
  obtain ⟨hlo3, hperm3⟩ := (termsSliceOps cap.toNat).drain_perm hlp hpm hmq hqh hoEq
    hpre hperm hpre2 hcp2 hpre3 hcp3
  exact hQ ds3 ml3 (hd3l.trans (hd2l.trans hd'l)) hlo3 hperm3 hm3

/-- `bvpoly_merge_run` satisfies `mergeRunSpec`. -/
public theorem bvpoly_merge_run_wp (Γ : Env)
    (hML : Γ.Has "bvpoly_monom_le" monomLeSpec)
    (hCR : Γ.Has "bvpoly_copy_range" copyRangeSpec) :
    ∀ xs m Q X, mergeRunSpec xs m Q X → Func.wp Γ bvpoly_merge_run_body xs m Q X := by
  rintro ⟨src, dst, cap, lo, mid, hi, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hlom, hmhi, hhic, hcapLt, hQ⟩
  unfold Func.wp bvpoly_merge_run_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (p, q, o, ()) ml => ∃ ds' : List (BitVec 64),
      ds'.length = ds.length ∧
      lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
      mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
      o.toNat = p.toNat + (q.toNat - mid.toNat) ∧
      termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
      List.Perm (termsSlice ds' cap.toNat lo.toNat (o.toNat - lo.toNat))
        (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
         termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)) ∧
      (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (fun (p, q, _, ()) _ => (mid.toNat - p.toNat) + (hi.toNat - q.toNat))
    (fun J hJ => ?_) (fun J (p, q, o, ()) ml hinv ih => ?_)
  · wp_unfold
    exact hJ (lo, mid, lo, ()) mem
      ⟨ds, rfl, Nat.le_refl _, hlom, Nat.le_refl _, hmhi,
        (Nat.sub_self mid.toNat).symm ▸ (Nat.add_zero lo.toNat).symm, rfl,
        by simp only [Nat.sub_self, termsSlice, List.range_zero, List.map_nil,
          List.append_nil]; exact List.Perm.nil, hm⟩
  · rcases hinv with ⟨ds', hd'l, hlp, hpm, hmq, hqh, hoEq, hpre, hperm, hml⟩
    have h3ds : 3 * cap.toNat ≤ ds'.length := hd'l ▸ Nat.le_of_eq hdl.symm
    have hloO : lo.toNat + (o.toNat - lo.toNat) = o.toNat := by omega
    wp_unfold
    refine gc_wp_join_tup _ _ (fun (_ : Tup Val []) m => m = ml)
      (fun _ m hm => hm ▸ merge_run_drain_wp hCR hsl hdl hd'l hlp hpm hmq hqh
        hhic hcapLt hoEq hpre hperm hml hQ)
      (fun Jd hJd => ?_)
    wp_unfold
    refine ⟨fun hpm' => ?_, fun _ => hJd () ml rfl⟩
    refine ⟨fun hqh' => ?_, fun _ => hJd () ml rfl⟩
    have hpmLt : p.toNat < mid.toNat := lt_of_ult64_true hpm'
    have hqhLt : q.toNat < hi.toNat := lt_of_ult64_true hqh'
    have hpCap : p.toNat < cap.toNat :=
      Nat.lt_of_lt_of_le hpmLt (Nat.le_trans hmq (Nat.le_trans hqh hhic))
    have hqCap : q.toNat < cap.toNat := Nat.lt_of_lt_of_le hqhLt hhic
    have hoCap : o.toNat < cap.toNat :=
      merge_o_lt_cap hlp hpm hmq hqh hhic hoEq (Or.inl hpmLt)
    have hds'l3 : ds'.length = 3 * cap.toNat := hd'l.trans hdl
    have hds1l : (ds'.set o.toNat ss[p.toNat]).length = 3 * cap.toNat :=
      (List.length_set ..).trans hds'l3
    have hds2l : ((ds'.set o.toNat ss[p.toNat]).set (cap.toNat + o.toNat)
        ss[cap.toNat + p.toNat]).length = 3 * cap.toNat := (List.length_set ..).trans hds1l
    have hds1lq : (ds'.set o.toNat ss[q.toNat]).length = 3 * cap.toNat :=
      (List.length_set ..).trans hds'l3
    have hds2lq : ((ds'.set o.toNat ss[q.toNat]).set (cap.toNat + o.toNat)
        ss[cap.toNat + q.toNat]).length = 3 * cap.toNat := (List.length_set ..).trans hds1lq
    have hcap60 : cap.toNat < 2 ^ 60 := Nat.lt_trans hcapLt (by decide)
    have hp60 : p.toNat < 2 ^ 60 := lt30_lt60 hpCap hcapLt
    have hq60 : q.toNat < 2 ^ 60 := lt30_lt60 hqCap hcapLt
    have ho60 : o.toNat < 2 ^ 60 := lt30_lt60 hoCap hcapLt
    have hcp60 : cap.toNat + p.toNat < 2 ^ 60 := add_lt60 (Nat.le_refl _) hpCap hcapLt
    have hcq60 : cap.toNat + q.toNat < 2 ^ 60 := add_lt60 (Nat.le_refl _) hqCap hcapLt
    have hco60 : cap.toNat + o.toNat < 2 ^ 60 := add_lt60 (Nat.le_refl _) hoCap hcapLt
    have hc2pEq : (cap + cap + p).toNat = 2 * cap.toNat + p.toNat :=
      bv64_add_2mul cap p hcap60 hp60
    have hc2qEq : (cap + cap + q).toNat = 2 * cap.toNat + q.toNat :=
      bv64_add_2mul cap q hcap60 hq60
    have hc2oEq : (cap + cap + o).toNat = 2 * cap.toNat + o.toNat :=
      bv64_add_2mul cap o hcap60 ho60
    refine load64_step (i := cap.toNat + p.toNat) (idx1_lt hpCap hsl) (sep_assoc_r hml)
      (addr_add_mul8_bv src cap p rfl rfl hcp60) ?_
    refine load64_step (i := 2 * cap.toNat + p.toNat) (idx2_lt hpCap hsl) (sep_assoc_r hml)
      (addr_mul8_bv src _ hc2pEq (mul2_add_lt60 hpCap hcapLt)) ?_
    refine load64_step (i := cap.toNat + q.toNat) (idx1_lt hqCap hsl) (sep_assoc_r hml)
      (addr_add_mul8_bv src cap q rfl rfl hcq60) ?_
    refine load64_step (i := 2 * cap.toNat + q.toNat) (idx2_lt hqCap hsl) (sep_assoc_r hml)
      (addr_mul8_bv src _ hc2qEq (mul2_add_lt60 hqCap hcapLt)) ?_
    have hp1 : (p + (1 : BitVec 64)).toNat = p.toNat + 1 := bv64_add1_lt60 hp60
    have hq1 : (q + (1 : BitVec 64)).toNat = q.toNat + 1 := bv64_add1_lt60 hq60
    refine gc_wp_join_tup (ts := [i64, i64]) _ _
      (fun (p', q', ()) m' => ∃ ds'' : List (BitVec 64), ds''.length = ds.length ∧
        lo.toNat ≤ p'.toNat ∧ p'.toNat ≤ mid.toNat ∧
        mid.toNat ≤ q'.toNat ∧ q'.toNat ≤ hi.toNat ∧
        (o + (1 : BitVec 64)).toNat = p'.toNat + (q'.toNat - mid.toNat) ∧
        (mid.toNat - p'.toNat) + (hi.toNat - q'.toNat) <
          (mid.toNat - p.toNat) + (hi.toNat - q.toNat) ∧
        termsSlice ds'' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
        List.Perm (termsSlice ds'' cap.toNat lo.toNat ((o + (1 : BitVec 64)).toNat - lo.toNat))
          (termsSlice ss cap.toNat lo.toNat (p'.toNat - lo.toNat) ++
           termsSlice ss cap.toNat mid.toNat (q'.toNat - mid.toNat)) ∧
        (array (t := i64) src ss ⋆ array (t := i64) dst ds'' ⋆ R) m')
      (fun (p', q', ()) m' ⟨ds'', hd''l, hlp', hpm'', hmq', hqh'', ho', hdec, hpre', hperm',
          hm'⟩ => by
        wp_unfold
        exact ih (p', q', o + 1, ()) m' hdec
          ⟨ds'', hd''l, hlp', hpm'', hmq', hqh'', ho', hpre', hperm', hm'⟩)
      (fun Js hJs => ?_)
    refine ⟨fun _ m1 => m1 = ml, X, ?_, ?_, fun _ _ _ _ h => h⟩
    · apply hML; exact fun _ => rfl
    rintro ⟨_, ⟨⟩⟩ ml1 rfl
    wp_unfold
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · refine load64_step (xs := ss) (i := p.toNat) (idx0_lt hpCap hsl) (sep_assoc_r hml)
        (addr_mul8_bv src p rfl hp60) ?_
      refine store64_step (xs := ds') (i := o.toNat) ss[p.toNat] (idx0_lt hoCap hds'l3)
        (sep_swap12 hml) (addr_mul8_bv dst o rfl ho60) (fun hm1 => ?_)
      have hm1' := sep_unswap12 hm1
      refine store64_step (i := cap.toNat + o.toNat) ss[cap.toNat + p.toNat]
        (idx1_lt hoCap hds1l) (sep_swap12 hm1')
        (addr_add_mul8_bv dst cap o rfl rfl hco60) (fun hm2 => ?_)
      have hm2' := sep_unswap12 hm2
      refine store64_step (i := 2 * cap.toNat + o.toNat) ss[2 * cap.toNat + p.toNat]
        (idx2_lt hoCap hds2l) (sep_swap12 hm2')
        (addr_mul8_bv dst _ hc2oEq (mul2_add_lt60 hoCap hcapLt)) (fun hm3 => ?_)
      have hm3' := sep_unswap12 hm3
      let pk := ((ds'.set o.toNat ss[p.toNat]).set (cap.toNat + o.toNat)
        ss[cap.toNat + p.toNat]).set (2 * cap.toNat + o.toNat) ss[2 * cap.toNat + p.toNat]
      have hpk0 : pk = ((ds'.set o.toNat (ss.getD p.toNat 0#64)).set
          (cap.toNat + o.toNat) (ss.getD (cap.toNat + p.toNat) 0#64)).set
          (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + p.toNat) 0#64) := by
        dsimp only [pk]
        rw [getD0_eq_getElem ss p.toNat (idx0_lt hpCap hsl),
          getD0_eq_getElem ss (cap.toNat + p.toNat) (idx1_lt hpCap hsl),
          getD0_eq_getElem ss (2 * cap.toNat + p.toNat) (idx2_lt hpCap hsl)]
      have hs := (termsSliceOps cap.toNat).stepP_perm (pk := pk) hlp hpmLt hmq hqh hhic hcapLt
        hoEq hpre hperm
        (fun hlo hlt => by rw [hpk0]; exact termsSlice_write_lt _ _ _ _ _ _ _ _ hlo hlt)
        (fun hlt => by
          have hws := termsSlice_write_snoc ds' cap.toNat lo.toNat (o.toNat - lo.toNat)
            (ss.getD p.toNat 0#64) (ss.getD (cap.toNat + p.toNat) 0#64)
            (ss.getD (2 * cap.toNat + p.toNat) 0#64) hlt h3ds
          rw [hloO] at hws; rw [hpk0]; exact hws)
      exact hJs (p + 1, q, ()) _ ⟨pk,
        (List.length_set ..).trans ((List.length_set ..).trans ((List.length_set ..).trans hd'l)),
        hs.1, hs.2.1, hmq, hqh, hs.2.2.2.2.1,
        by rw [hp1]; exact Nat.add_lt_add_right (Nat.sub_succ_lt_self _ _ hpmLt) _,
        hs.2.2.2.2.2.1, hs.2.2.2.2.2.2, hm3'⟩
    · refine load64_step (xs := ss) (i := q.toNat) (idx0_lt hqCap hsl) (sep_assoc_r hml)
        (addr_mul8_bv src q rfl hq60) ?_
      refine store64_step (xs := ds') (i := o.toNat) ss[q.toNat] (idx0_lt hoCap hds'l3)
        (sep_swap12 hml) (addr_mul8_bv dst o rfl ho60) (fun hm1 => ?_)
      have hm1' := sep_unswap12 hm1
      refine store64_step (i := cap.toNat + o.toNat) ss[cap.toNat + q.toNat]
        (idx1_lt hoCap hds1lq) (sep_swap12 hm1')
        (addr_add_mul8_bv dst cap o rfl rfl hco60) (fun hm2 => ?_)
      have hm2' := sep_unswap12 hm2
      refine store64_step (i := 2 * cap.toNat + o.toNat) ss[2 * cap.toNat + q.toNat]
        (idx2_lt hoCap hds2lq) (sep_swap12 hm2')
        (addr_mul8_bv dst _ hc2oEq (mul2_add_lt60 hoCap hcapLt)) (fun hm3 => ?_)
      have hm3' := sep_unswap12 hm3
      let pk := ((ds'.set o.toNat ss[q.toNat]).set (cap.toNat + o.toNat)
        ss[cap.toNat + q.toNat]).set (2 * cap.toNat + o.toNat) ss[2 * cap.toNat + q.toNat]
      have hpk0 : pk = ((ds'.set o.toNat (ss.getD q.toNat 0#64)).set
          (cap.toNat + o.toNat) (ss.getD (cap.toNat + q.toNat) 0#64)).set
          (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + q.toNat) 0#64) := by
        dsimp only [pk]
        rw [getD0_eq_getElem ss q.toNat (idx0_lt hqCap hsl),
          getD0_eq_getElem ss (cap.toNat + q.toNat) (idx1_lt hqCap hsl),
          getD0_eq_getElem ss (2 * cap.toNat + q.toNat) (idx2_lt hqCap hsl)]
      have hs := (termsSliceOps cap.toNat).stepQ_perm (pk := pk) hlp hpm hmq hqhLt hhic hcapLt
        hoEq hpre hperm
        (fun hlo hlt => by rw [hpk0]; exact termsSlice_write_lt _ _ _ _ _ _ _ _ hlo hlt)
        (fun hlt => by
          have hws := termsSlice_write_snoc ds' cap.toNat lo.toNat (o.toNat - lo.toNat)
            (ss.getD q.toNat 0#64) (ss.getD (cap.toNat + q.toNat) 0#64)
            (ss.getD (2 * cap.toNat + q.toNat) 0#64) hlt h3ds
          rw [hloO] at hws; rw [hpk0]; exact hws)
      exact hJs (p, q + 1, ()) _ ⟨pk,
        (List.length_set ..).trans ((List.length_set ..).trans ((List.length_set ..).trans hd'l)),
        hlp, hpm, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
        by rw [hq1]; exact Nat.add_lt_add_left (Nat.sub_succ_lt_self _ _ hqhLt) _,
        hs.2.2.2.2.2.1, hs.2.2.2.2.2.2, hm3'⟩

private theorem merge_pass_call_wp {Γ : Env} {src dst cap n lo mid hi : BitVec 64}
    {ss ds ds' : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {J : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hMR : Γ.Has "bvpoly_merge_run" mergeRunSpec)
    (hsl : ss.length = 3 * cap.toNat) (hdl : ds.length = 3 * cap.toNat)
    (hd'l : ds'.length = ds.length)
    (hlon : lo.toNat ≤ n.toNat) (hncap : n.toNat ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hlom : lo.toNat ≤ mid.toNat) (hmhi : mid.toNat ≤ hi.toNat) (hhin : hi.toNat ≤ n.toNat)
    (hlohi : lo.toNat < hi.toNat)
    (hperm : List.Perm (termsSlice ds' cap.toNat 0 lo.toNat) (termsSlice ss cap.toNat 0 lo.toNat))
    (hml : (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (ih : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      n.toNat - ys.1.toNat < n.toNat - lo.toNat →
      (∃ ds2 : List (BitVec 64), ds2.length = ds.length ∧ ys.1.toNat ≤ n.toNat ∧
        List.Perm (termsSlice ds2 cap.toNat 0 ys.1.toNat)
          (termsSlice ss cap.toNat 0 ys.1.toNat) ∧
        (array (t := i64) src ss ⋆ array (t := i64) dst ds2 ⋆ R) m') →
      J ys m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_merge_run"
        (Arg.var src, Arg.var dst, Arg.var cap, Arg.var lo, Arg.var mid, Arg.var hi, ())
        fun _ => Expr.jump J (Arg.var hi, ()))
      ml := by
  refine ⟨fun _ ml2 => ∃ ds2 : List (BitVec 64), ds2.length = ds'.length ∧
      termsSlice ds2 cap.toNat 0 lo.toNat = termsSlice ds' cap.toNat 0 lo.toNat ∧
      List.Perm (termsSlice ds2 cap.toNat lo.toNat (hi.toNat - lo.toNat))
        (termsSlice ss cap.toNat lo.toNat (hi.toNat - lo.toNat)) ∧
      (array (t := i64) src ss ⋆ array (t := i64) dst ds2 ⋆ R) ml2,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hMR
    dsimp only [mergeRunSpec, vals, Tup.map, Arg.val]
    exact ⟨ss, ds', R, hml, hsl, hd'l.trans hdl, hlom, hmhi, by omega, hcapLt,
      fun ds2 m2 h2 hpre2 hpermRun hm2 => ⟨ds2, h2, hpre2, hpermRun, hm2⟩⟩
  rintro ⟨_, ⟨⟩⟩ ml2 ⟨ds2, hd2l, hpre2, hpermRun, hm2⟩
  wp_unfold
  exact ih (hi, ()) ml2 (by dsimp only; omega)
    ⟨ds2, hd2l.trans hd'l, hhin,
      (termsSliceOps cap.toNat).pass_combine (Nat.le_of_lt hlohi)
        (by dsimp only [termsSliceOps]; rw [hpre2]; exact hperm) hpermRun,
      hm2⟩

/-- `bvpoly_merge_pass` satisfies `mergePassSpec`. -/
public theorem bvpoly_merge_pass_wp (Γ : Env)
    (hMR : Γ.Has "bvpoly_merge_run" mergeRunSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ bvpoly_merge_pass_body xs m Q X := by
  rintro ⟨src, dst, cap, n, width, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hncap, hwPos, hwLt, hcapLt, hQ⟩
  unfold Func.wp bvpoly_merge_pass_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (lo, ()) ml => ∃ ds' : List (BitVec 64),
      ds'.length = ds.length ∧
      lo.toNat ≤ n.toNat ∧
      List.Perm (termsSlice ds' cap.toNat 0 lo.toNat) (termsSlice ss cap.toNat 0 lo.toNat) ∧
      (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
    (fun (lo, ()) _ => n.toNat - lo.toNat)
    (fun J hJ => ?_) (fun J (lo, ()) ml hinv ih => ?_)
  · wp_unfold
    refine hJ (0#64, ()) mem
      ⟨ds, rfl, Nat.zero_le _, ?_, hm⟩
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl]
    exact by simpa only [termsSlice, List.range_zero, List.map_nil] using List.Perm.nil
  · rcases hinv with ⟨ds', hd'l, hlon, hperm, hml⟩
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hltNat : lo.toNat < n.toNat := lt_of_ult64_true hlt
      have hremEq : (n - lo).toNat = n.toNat - lo.toNat := BitVec.toNat_sub_of_le hlon
      have hw2Eq : (width + width).toNat = 2 * width.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.two_mul]
      have hlowEq : (lo + width).toNat = lo.toNat + width.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hlow2Eq : (lo + (width + width)).toNat = lo.toNat + 2 * width.toNat := by
        rw [BitVec.toNat_add, hw2Eq, Nat.mod_eq_of_lt (by omega)]
      refine gc_wp_join_tup (ts := [i64]) _ _
        (fun (mid, ()) m1 => m1 = ml ∧ lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ n.toNat ∧
          mid.toNat ≤ lo.toNat + width.toNat)
        (fun (mid, ()) m1 ⟨hm1, hlom, hmn, hmle⟩ => by
          wp_unfold
          refine gc_wp_join_tup (ts := [i64]) _ _
            (fun (hi, ()) m2 => m2 = m1 ∧ mid.toNat ≤ hi.toNat ∧ hi.toNat ≤ n.toNat ∧
              lo.toNat < hi.toNat)
            (fun (hi, ()) m2 ⟨hm2, hmhi, hhn, hlohi⟩ =>
              hm2 ▸ hm1 ▸ merge_pass_call_wp hMR hsl hdl hd'l hlon hncap hcapLt hlom hmhi
                hhn hlohi hperm hml ih)
            (fun Jh hJh => by
              wp_unfold
              refine ⟨fun h2 => hJh (n, ()) m1 ⟨rfl, hmn, Nat.le_refl _, hltNat⟩,
                fun h2 => ?_⟩
              have hw2 : 2 * width.toNat ≤ n.toNat - lo.toNat := by
                have := le_of_ult64_false h2; rwa [hremEq, hw2Eq] at this
              exact hJh (lo + (width + width), ()) m1
                ⟨rfl, by rw [hlow2Eq]; omega, by rw [hlow2Eq]; omega,
                  by rw [hlow2Eq]; omega⟩))
        (fun Jm hJm => by
          wp_unfold
          refine ⟨fun h1 => by
              have hltW : n.toNat - lo.toNat < width.toNat := by
                have := lt_of_ult64_true h1; rwa [hremEq] at this
              exact hJm (n, ()) ml ⟨rfl, hlon, Nat.le_refl _, by omega⟩,
            fun h1 => ?_⟩
          have hw1 : width.toNat ≤ n.toNat - lo.toNat := by
            have := le_of_ult64_false h1; rwa [hremEq] at this
          exact hJm (lo + width, ()) ml
            ⟨rfl, by rw [hlowEq]; omega, by rw [hlowEq]; omega, by rw [hlowEq]; omega⟩)
    · have hloEq : lo.toNat = n.toNat := Nat.le_antisymm hlon (le_of_ult64_false hge)
      exact hQ ds' ml hd'l (hloEq ▸ hperm) hml

private theorem ptr_tmp_sort_eq (work cap : BitVec 64) :
    work + (3 : BitVec 64) * cap * 8 = work + 3#64 * cap * 8#64 := rfl

private theorem sep_sort_swap {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ A ⋆ R) m := sep_cast h (by ac_rfl)

/-- `bvpoly_sort` satisfies `sortSpec`. -/
public theorem bvpoly_sort_wp (Γ : Env)
    (hMP : Γ.Has "bvpoly_merge_pass" mergePassSpec)
    (hCR : Γ.Has "bvpoly_copy_range" copyRangeSpec) :
    ∀ xs m Q X, sortSpec xs m Q X → Func.wp Γ bvpoly_sort_body xs m Q X := by
  rintro ⟨work, cap, n, ⟨⟩⟩ mem Q X ⟨ws, R, hm, hwl, hncap, hcapLt, hQ⟩
  unfold Func.wp bvpoly_sort_body
  obtain ⟨h3le, htkL, hdrL, hmSplit, hrejoin⟩ := array64_split_soa3_sort work cap ws R hwl hcapLt hm
  have h0n : 0 + n.toNat ≤ cap.toNat := Nat.zero_add _ ▸ hncap
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (width, ()) ml => ∃ (a b : List (BitVec 64)),
      a.length = 3 * cap.toNat ∧ b.length = 3 * cap.toNat ∧
      0 < width.toNat ∧ width.toNat < 2 ^ 31 ∧
      List.Perm (termsSlice a cap.toNat 0 n.toNat) (termsSlice ws cap.toNat 0 n.toNat) ∧
      (array (t := i64) work a ⋆ array (t := i64) (work + 3#64 * cap * 8#64) b ⋆ R) ml)
    (fun (width, ()) _ => n.toNat - width.toNat)
    (fun J hJ => ?_) (fun J (width, ()) ml hinv ih => ?_)
  · wp_unfold
    refine hJ (1#64, ()) mem ⟨ws.take (3 * cap.toNat), ws.drop (3 * cap.toNat),
      htkL, hdrL, by decide, by decide, ?_, hmSplit⟩
    rw [termsSlice_take_eq ws cap.toNat 0 n.toNat h0n h3le]
  · rcases hinv with ⟨a, b, hal, hbl, hwPos, hwLt, hperm, hml⟩
    wp_unfold
    refine ⟨fun hwn => ?_, fun _ => ?_⟩
    · have hwnNat : width.toNat < n.toNat := lt_of_ult64_true hwn
      have hwLt30 : width.toNat < 2 ^ 30 :=
        Nat.lt_of_lt_of_le hwnNat (Nat.le_trans hncap (Nat.le_of_lt hcapLt))
      refine ⟨fun _ ml1 => ∃ b1 : List (BitVec 64), b1.length = b.length ∧
          List.Perm (termsSlice b1 cap.toNat 0 n.toNat) (termsSlice a cap.toNat 0 n.toNat) ∧
          (array (t := i64) work a ⋆ array (t := i64) (work + 3#64 * cap * 8#64) b1 ⋆ R) ml1,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · apply hMP
        dsimp only [mergePassSpec, vals, Tup.map, Arg.val]
        exact ⟨a, b, R, hml, hal, hbl, hncap, hwPos, hwLt30, hcapLt,
          fun ds' m' hdl' hp' hm' => ⟨ds', hdl', hp', hm'⟩⟩
      rintro ⟨_, ⟨⟩⟩ ml1 ⟨b1, hb1l, hperm1, hm1⟩
      wp_unfold
      have hw2Eq : (width + width).toNat = 2 * width.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.two_mul]
      refine ⟨fun hw2n => ?_, fun _ => ?_⟩
      · have hw2nNat : 2 * width.toNat < n.toNat := by
          have := lt_of_ult64_true hw2n; rwa [hw2Eq] at this
        have hw2Lt30 : (width + width).toNat < 2 ^ 30 := by omega
        have hw4Eq : (width + width + (width + width)).toNat = 4 * width.toNat := by
          rw [BitVec.toNat_add, hw2Eq, Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨fun _ ml2 => ∃ a2 : List (BitVec 64), a2.length = a.length ∧
            List.Perm (termsSlice a2 cap.toNat 0 n.toNat) (termsSlice b1 cap.toNat 0 n.toNat) ∧
            (array (t := i64) (work + 3#64 * cap * 8#64) b1 ⋆
              array (t := i64) work a2 ⋆ R) ml2,
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · apply hMP
          dsimp only [mergePassSpec, vals, Tup.map, Arg.val]
          exact ⟨b1, a, R, sep_sort_swap hm1, hb1l.trans hbl, hal, hncap,
            by omega, hw2Lt30, hcapLt, fun ds' m' hdl' hp' hm' => ⟨ds', hdl', hp', hm'⟩⟩
        rintro ⟨_, ⟨⟩⟩ ml2 ⟨a2, ha2l, hperm2, hm2⟩
        wp_unfold
        refine ih (width + width + (width + width), ()) ml2
          (by dsimp only; rw [hw4Eq]; omega)
          ⟨a2, b1, ha2l.trans hal, hb1l.trans hbl, by rw [hw4Eq]; omega,
            by rw [hw4Eq]; omega, hperm2.trans (hperm1.trans hperm), sep_sort_swap hm2⟩
      · refine ⟨fun _ ml2 => ∃ a2 : List (BitVec 64), a2.length = a.length ∧
            termsSlice a2 cap.toNat 0 0 = termsSlice a cap.toNat 0 0 ∧
            termsSlice a2 cap.toNat 0 (n.toNat - 0) = termsSlice b1 cap.toNat 0 (n.toNat - 0) ∧
            (array (t := i64) (work + 3#64 * cap * 8#64) b1 ⋆
              array (t := i64) work a2 ⋆ R) ml2,
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · apply hCR
          dsimp only [copyRangeSpec, vals, Tup.map, Arg.val]
          refine ⟨b1, a, R, sep_sort_swap hm1, hb1l.trans hbl, hal, Nat.zero_le _, hncap,
            by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega, hcapLt,
            fun ds' m' hdl' hpre' hcp' hm' => ⟨ds', hdl', ?_, ?_, hm'⟩⟩
          · simpa [show (0 : BitVec 64).toNat = 0 from rfl] using hpre'
          · simpa [show (0 : BitVec 64).toNat = 0 from rfl] using hcp'
        rintro ⟨_, ⟨⟩⟩ ml2 ⟨a2, ha2l, _, hcopy, hm2⟩
        wp_unfold
        obtain ⟨ws', hws'l, htk, hmOut⟩ := hrejoin a2 b1 ml2 (ha2l.trans hal)
          (hb1l.trans hbl) (sep_sort_swap hm2)
        have h3ws' : 3 * cap.toNat ≤ ws'.length := hws'l ▸ h3le
        have hpermOut : List.Perm (termsSlice ws' cap.toNat 0 n.toNat)
            (termsSlice ws cap.toNat 0 n.toNat) := by
          rw [← termsSlice_take_eq ws' cap.toNat 0 n.toNat h0n h3ws', htk]
          rw [Nat.sub_zero] at hcopy
          rw [hcopy]
          exact hperm1.trans hperm
        exact hQ ws' ml2 hws'l hpermOut hmOut
    · obtain ⟨ws', hws'l, htk, hmOut⟩ := hrejoin a b ml hal hbl hml
      have h3ws' : 3 * cap.toNat ≤ ws'.length := hws'l ▸ h3le
      have hpermOut : List.Perm (termsSlice ws' cap.toNat 0 n.toNat)
          (termsSlice ws cap.toNat 0 n.toNat) := by
        rw [← termsSlice_take_eq ws' cap.toNat 0 n.toNat h0n h3ws', htk]
        exact hperm
      exact hQ ws' ml hws'l hpermOut hmOut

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
  have hsum0 : sum.truncate w = 0#w :=
    (truncate_eq_zero_iff_and_mask hvw sum).mpr (hmask ▸ hsum)
  rw [hi1', termsSlice_snoc, evalPoly_snoc, heval env, hsum0, BitVec.zero_mul, BitVec.zero_add]
  simp only [Nat.zero_add, evalTerm, termAt, BitVec.truncate]

/-- `bvpoly_check_zero` satisfies `checkZeroSpec`. -/
public theorem bvpoly_check_zero_wp (Γ : Env) :
    ∀ xs m Q X, checkZeroSpec xs m Q X → Func.wp Γ bvpoly_check_zero_body xs m Q X := by
  rintro ⟨work, cap, n, mask, ⟨⟩⟩ mem Q X ⟨ws, w, R, hm, h3, hncap, hcapLt, hvw, hmask, hQ⟩
  change BitVec 64 at work cap n mask
  unfold Func.wp bvpoly_check_zero_body
  have hwLe64 : w ≤ 64 := validWidth_le64 hvw
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inr rfl
    · tactic =>
        intro _ env
        have hn0 : n.toNat = 0 := by wnf_omega
        rw [hn0]; rfl
    · ftactic =>
        have hnPos : 0 < n.toNat := by wnf_omega
        have hcapPos : 0 < cap.toNat := Nat.lt_of_lt_of_le hnPos hncap
        have hws0 : 0 < ws.length := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hcapPos) h3
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64, i64, i64, i64])
              (fun (km0, km1, sum, i, ()) ml =>
                ml = mem ∧ 1 ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
                ∀ env : Nat → BitVec w,
                  evalPoly env (termsSlice ws cap.toNat 0 i.toNat) =
                    sum.truncate w * evalMonom km0 km1 env)
              (fun (_, _, _, i, ()) _ => n.toNat - i.toNat)
              (fun J hJ => ?_) (fun J (km0, km1, sum, i, ()) ml hinv ih => ?_)
            · have hwsCons : ws = ws[0] :: ws.drop 1 := List.drop_eq_getElem_cons hws0
              rw [hwsCons] at hm
              sym =>
                fsteps
                tactic =>
                  refine ⟨rfl, Nat.le_refl _, hnPos, fun env => ?_⟩
                  have h1 : termsSlice ws cap.toNat 0 (1 : BitVec 64).toNat =
                      [termAt ws cap.toNat 0] := by
                    simp only [show (1 : BitVec 64).toNat = 1 from rfl, termsSlice,
                      List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
                  rw [h1]
                  simp only [evalPoly, BitVec.add_zero, evalTerm, termAt, Nat.add_zero,
                    BitVec.truncate]
                  rw [getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl,
                    getElem_eq_getD0 ws _ rfl]
            · rcases hinv with ⟨rfl, hi1, hile, heval⟩
              have hi1' : (i + 1).toNat = i.toNat + 1 :=
                bv64_add1_le (Nat.le_trans hile hncap) hcapLt
              have h1ile : 1 ≤ (i + 1).toNat := hi1' ▸ Nat.le_add_left 1 _
              sym =>
                fsteps
                · tactic => rw [hi1']; exact Nat.sub_succ_lt_self _ _ (by wnf_omega)
                · tactic =>
                    have hiLt : i.toNat < n.toNat := by wnf_omega
                    have hiCap : i.toNat < cap.toNat := Nat.lt_of_lt_of_le hiLt hncap
                    refine ⟨rfl, h1ile, hi1' ▸ hiLt, fun env => ?_⟩
                    rw [hi1', termsSlice_snoc, evalPoly_snoc, heval env]
                    simp only [Nat.zero_add, evalTerm, termAt]
                    have hm0' : ws.getD (cap.toNat + i.toNat) 0#64 = km0 := by
                      rw [← getElem_eq_getD0 ws
                        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiCap cap.toNat)
                          (Nat.le_trans (Nat.le_of_eq (Nat.two_mul cap.toNat).symm)
                            (Nat.le_trans
                              (Nat.mul_le_mul_right cap.toNat (by decide : 2 ≤ 3)) h3)))
                        rfl]
                      assumption
                    have hm1' : ws.getD (2 * cap.toNat + i.toNat) 0#64 = km1 := by
                      rw [← getElem_eq_getD0 ws
                        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiCap (2 * cap.toNat))
                          (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul 2 cap.toNat).symm) h3)) rfl]
                      assumption
                    rw [hm0', hm1', evalTerm_add_same_monom hwLe64 env,
                      ← getElem_eq_getD0 ws _ rfl]
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => rw [hi1']; exact Nat.sub_succ_lt_self _ _ (by wnf_omega)
                · tactic =>
                    have hiLt : i.toNat < n.toNat := by wnf_omega
                    refine ⟨rfl, h1ile, hi1' ▸ hiLt, fun env => ?_⟩
                    rw [check_zero_reset_step hvw hmask hc hi1' heval env,
                      getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl,
                      getElem_eq_getD0 ws _ rfl]
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => rw [hi1']; exact Nat.sub_succ_lt_self _ _ (by wnf_omega)
                · tactic =>
                    have hiLt : i.toNat < n.toNat := by wnf_omega
                    refine ⟨rfl, h1ile, hi1' ▸ hiLt, fun env => ?_⟩
                    rw [check_zero_reset_step hvw hmask hc hi1' heval env,
                      getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl,
                      getElem_eq_getD0 ws _ rfl]
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => exact Or.inr rfl
                · tactic =>
                    intro _ env
                    have hiEq : i.toNat = n.toNat := by wnf_omega
                    have hsum0 : BitVec.setWidth w sum = 0#w :=
                      (truncate_eq_zero_iff_and_mask hvw sum).mpr (hmask ▸ hc)
                    rw [← hiEq, heval env, hsum0, BitVec.zero_mul]

private theorem decodeTermsAt_1_getElem {ws : List (BitVec 64)} {pt : List BvTerm} {i : Nat}
    (hpos : 0 < ws.length) (hpt : pt = decodeTermsAt ws 1 (ws.getD 0 0#64).toNat)
    (hi : i < ws[0].toNat) :
    pt[i]'(by rw [hpt, decodeTermsAt_length, getD0_eq_getElem _ _ hpos]; exact hi) =
      ⟨ws.getD (1 + 3 * i) 0#64, ws.getD (2 + 3 * i) 0#64, ws.getD (3 + 3 * i) 0#64⟩ := by
  have hd := decodeTermsAt_getElem ws (ws.getD 0 0#64).toNat 1 i
    (by rw [getD0_eq_getElem _ _ hpos]; exact hi)
  have hcast : pt[i]'(by rw [hpt, decodeTermsAt_length, getD0_eq_getElem _ _ hpos]; exact hi) =
      (decodeTermsAt ws 1 (ws.getD 0 0#64).toNat)[i]'(by
        rw [decodeTermsAt_length, getD0_eq_getElem _ _ hpos]; exact hi) := by
    cases hpt; rfl
  have ha1 : 1 + 3 * i + 1 = 2 + 3 * i := by
    rw [Nat.add_comm (1 + 3 * i) 1, ← Nat.add_assoc]
  have ha2 : 1 + 3 * i + 2 = 3 + 3 * i := by
    rw [Nat.add_comm (1 + 3 * i) 2, ← Nat.add_assoc]
  rw [hcast, hd, ha1, ha2]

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
        (cap.toNat + out.toNat)
        (ts1.getD 1 0#64 + ws2.getD (2 + 3 * j.toNat) 0#64)).set
        (2 * cap.toNat + out.toNat)
        (ts1.getD 2 0#64 + ws2.getD (3 + 3 * j.toNat) 0#64)) :
    pk.length = ws.length ∧
    (j + 1).toNat ≤ ws2[0].toNat ∧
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
  have ht2Eq : pt2[j.toNat] =
      ⟨ws2.getD (1 + 3 * j.toNat) 0#64, ws2.getD (2 + 3 * j.toNat) 0#64,
       ws2.getD (3 + 3 * j.toNat) 0#64⟩ :=
    decodeTermsAt_1_getElem h2pos hpt2Eq hjLt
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
  congr 1
  rw [ht2Eq]
  unfold evalTerm
  rw [truncate_mul hw, truncate_mul hw, evalMonom_add _ _ _ _ hmAValid hmBValid env]
  simp only [BitVec.truncate]
  ac_rfl

/-- `bvpoly_mul_row` satisfies `mulRowSpec`. -/
public theorem bvpoly_mul_row_wp (Γ : Env) :
    ∀ xs m Q X, mulRowSpec xs m Q X → Func.wp Γ bvpoly_mul_row_body xs m Q X := by
  rintro ⟨t1, p2, work, cap, out0, sign, ⟨⟩⟩ mem Q X
    ⟨ts1, ws2, ws, pt2, R, hm, hts1l, hp2, hlt2, h3cap, houtCap, hcapLt, hQ⟩
  change BitVec 64 at t1 p2 work cap out0 sign
  obtain ⟨h2pos, h2nt, h23, hpt2Eq, h2len⟩ := parsePolyAt_elim hp2
  have hws2Len : ws2.length = 1 + 3 * ws2[0].toNat := by
    rw [h2len, getD0_eq_getElem _ _ h2pos]
  have hn2Eq : ws2[0].toNat = pt2.length := by
    rw [hpt2Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h2pos]
  unfold Func.wp bvpoly_mul_row_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · ftactic =>
        have hmAValid : monomValid (ts1.getD 1 0#64) (ts1.getD 2 0#64) := by
          apply monomValid_of_or_and_eq_zero
          rw [← getElem_eq_getD0 ts1 (hts1l ▸ by decide) rfl,
            ← getElem_eq_getD0 ts1 (hts1l ▸ by decide) rfl]
          exact hc
        refine wp_loop_inv (ts := [i64, i64])
          (fun (out, j, ()) ml => ∃ ws' : List (BitVec 64),
            ws'.length = ws.length ∧
            j.toNat ≤ ws2[0].toNat ∧
            out.toNat = out0.toNat + j.toNat ∧
            (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
              evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
                evalPoly env (termsSlice ws cap.toNat 0 out0.toNat) +
                sign.truncate w *
                  (evalTerm env ⟨ts1.getD 0 0#64, ts1.getD 1 0#64, ts1.getD 2 0#64⟩ *
                    evalPoly env (pt2.take j.toNat))) ∧
            (array (t := i64) t1 ts1 ⋆ array (t := i64) p2 ws2 ⋆
              array (t := i64) work ws' ⋆ R) ml)
          (fun (_, j, ()) _ => ws2[0].toNat - j.toNat)
          (fun J hJ => ?_) (fun J (out, j, ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨ws, rfl, Nat.zero_le _, by simp only [show (0 : BitVec 64).toNat = 0 from rfl,
                Nat.add_zero], fun w _ env => ?_, hm⟩
              simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, evalPoly,
                BitVec.mul_zero, BitVec.add_zero]
        · rcases hinv with ⟨ws', hws'l, hjLe, houtEq, heval, hml⟩
          have hj1 : (j + 1).toNat = j.toNat + 1 :=
            bv64_add1_le (Nat.le_trans hjLe (hn2Eq ▸ Nat.le_trans (Nat.le_add_left _ _) houtCap))
              hcapLt
          sym =>
            fsteps_nogrp
            · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws' ml hws'l hml (fun h => absurd rfl h)
            · tactic => rw [hj1]; exact Nat.sub_succ_lt_self _ _ (by wnf_omega)
            · tactic =>
                rename_i pk1 pk1_h hpk1 _ _ pk2 pk2_h hpk2 _ _ pk pk_h hpk _
                have hjLt : j.toNat < ws2[0].toNat := by wnf_omega
                have hmBValid : monomValid (ws2.getD (2 + 3 * j.toNat) 0#64)
                    (ws2.getD (3 + 3 * j.toNat) 0#64) := by
                  apply monomValid_of_or_and_eq_zero
                  have hc' := hc
                  rw [getElem_eq_getD0 ws2 _ rfl, getElem_eq_getD0 ws2 _ rfl,
                      Nat.add_comm (3 * j.toNat) 2, Nat.add_comm (3 * j.toNat) 3] at hc'
                  exact hc'
                have hpk0 : pk = ((ws'.set out.toNat
                    (ts1.getD 0 0#64 * sign * ws2.getD (1 + 3 * j.toNat) 0#64)).set
                    (cap.toNat + out.toNat)
                    (ts1.getD 1 0#64 + ws2.getD (2 + 3 * j.toNat) 0#64)).set
                    (2 * cap.toNat + out.toNat)
                    (ts1.getD 2 0#64 + ws2.getD (3 + 3 * j.toNat) 0#64) := by
                  rw [pk_h, pk2_h, pk1_h,
                    getElem_eq_getD0 ts1 _ rfl, getElem_eq_getD0 ts1 _ rfl,
                    getElem_eq_getD0 ts1 _ rfl, getElem_eq_getD0 ws2 _ rfl,
                    getElem_eq_getD0 ws2 _ rfl, getElem_eq_getD0 ws2 _ rfl,
                    Nat.add_comm (3 * j.toNat) 1, Nat.add_comm (3 * j.toNat) 2,
                    Nat.add_comm (3 * j.toNat) 3]
                have hr := mul_row_step_post hws'l h3cap h2pos hpt2Eq hn2Eq houtCap hcapLt
                  hjLt houtEq hmAValid hmBValid heval hpk0
                exact ⟨pk, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, by framecalc⟩
            · tactic =>
                have hjEq : j.toNat = ws2[0].toNat := by wnf_omega
                have houtEq' : out.toNat = out0.toNat + pt2.length := by
                  rw [houtEq, hjEq, hn2Eq]
                refine hQ out ws' ml hws'l hml (fun _ => ⟨houtEq', fun w hw env => ?_⟩)
                have h := heval w hw env
                rw [hjEq, hn2Eq, List.take_length] at h
                exact h

private theorem mul_acc_row_addr (p1 i : BitVec 64) (hiLt : i.toNat < 2 ^ 30) :
    p1 + BitVec.ofNat 64 (8 * (1 + 3 * i.toNat)) = p1 + 1#64 * 8#64 + 3#64 * i * 8#64 := by
  rw [BitVec.add_assoc]; congr 1
  rw [← bv64_mul24_eq i hiLt]
  apply BitVec.eq_of_toNat_eq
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
    (houtEq : out.toNat = accLen.toNat + i.toNat * ws2Len)
    (hn2Len : ws2Len = pt2.length)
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
    ws''.length = ws.length ∧
    (i + 1).toNat ≤ ws1[0].toNat ∧
    out'.toNat = accLen.toNat + (i + 1).toNat * ws2Len ∧
    (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice ws'' cap.toNat 0 out'.toNat) =
        evalPoly env (termsSlice ws0 cap.toNat 0 accLen.toNat) +
        sign.truncate w * (evalPoly env (pt1.take (i + 1).toNat) * evalPoly env pt2)) := by
  have hiLtPt1 : i.toNat < pt1.length := hn1Eq ▸ hiLt1
  have hgetT : ∀ k < 3,
      ((ws1.drop (1 + 3 * i.toNat)).take 3).getD k 0#64 =
        ws1.getD (1 + 3 * i.toNat + k) 0#64 := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hk, List.getElem?_drop]
  have ht1Eq : pt1[i.toNat] =
      ⟨ws1.getD (1 + 3 * i.toNat) 0#64, ws1.getD (2 + 3 * i.toNat) 0#64,
       ws1.getD (3 + 3 * i.toNat) 0#64⟩ :=
    decodeTermsAt_1_getElem h1pos hpt1Eq hiLt1
  refine ⟨hws''l, hi1 ▸ hiLt1, ?_, fun w hw env => ?_⟩
  · rw [hi1, Nat.add_mul, Nat.one_mul, hout'Eq, houtEq, ← hn2Len, Nat.add_assoc]
  · rw [hi1, hrowEval w hw env, hevalOut w hw env,
      evalPoly_take_snoc env pt1 i.toNat hiLtPt1,
      hgetT 0 (by decide), hgetT 1 (by decide), hgetT 2 (by decide)]
    have htm : (⟨ws1.getD (1 + 3 * i.toNat + 0) 0#64,
        ws1.getD (1 + 3 * i.toNat + 1) 0#64,
        ws1.getD (1 + 3 * i.toNat + 2) 0#64⟩ : BvTerm) = pt1[i.toNat] := by
      have ha1 : 1 + 3 * i.toNat + 1 = 2 + 3 * i.toNat := by
        rw [Nat.add_comm (1 + 3 * i.toNat) 1, ← Nat.add_assoc]
      have ha2 : 1 + 3 * i.toNat + 2 = 3 + 3 * i.toNat := by
        rw [Nat.add_comm (1 + 3 * i.toNat) 2, ← Nat.add_assoc]
      rw [ht1Eq, Nat.add_zero, ha1, ha2]
    rw [htm, BitVec.add_mul, BitVec.mul_add, BitVec.add_assoc]

private theorem bv64_sub_toNat_mod (a c : Nat) (hac : a ≤ c) (hc : c < 2 ^ 64) :
    (2 ^ 64 - a + c) % 2 ^ 64 = c - a := by
  have ha : a ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt hac hc)
  have hlt : c - a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le c a) hc
  rw [← Nat.sub_add_comm ha, Nat.add_sub_assoc hac, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

/-- `bvpoly_mul_acc` satisfies `mulAccSpec`. -/
public theorem bvpoly_mul_acc_wp (Γ : Env)
    (hMR : Γ.Has "bvpoly_mul_row" mulRowSpec) :
    ∀ xs m Q X, mulAccSpec xs m Q X → Func.wp Γ bvpoly_mul_acc_body xs m Q X := by
  rintro ⟨p1, p2, work, cap, accLen, sign, ⟨⟩⟩ mem Q X
    ⟨ws1, ws2, ws, pt1, pt2, R, hm, hp1, hp2, hlt1, hlt2, h3cap, haccCap, hcapLt, hQ⟩
  change BitVec 64 at p1 p2 work cap accLen sign
  obtain ⟨h1pos, h1nt, h13, hpt1Eq, h1len⟩ := parsePolyAt_elim hp1
  obtain ⟨h2pos, h2nt, h23, hpt2Eq, h2len⟩ := parsePolyAt_elim hp2
  have hws1Len : ws1.length = 1 + 3 * ws1[0].toNat := by
    rw [h1len, getD0_eq_getElem _ _ h1pos]
  have hws2Len : ws2.length = 1 + 3 * ws2[0].toNat := by
    rw [h2len, getD0_eq_getElem _ _ h2pos]
  have hn1Eq : ws1[0].toNat = pt1.length := by
    rw [hpt1Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h1pos]
  have hn2Eq : ws2[0].toNat = pt2.length := by
    rw [hpt2Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h2pos]
  unfold Func.wp bvpoly_mul_acc_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn1z : pt1.length = 0 := by rw [← hn1Eq]; wnf_omega
        have hnil : pt1 = [] := List.eq_nil_of_length_eq_zero hn1z
        refine hQ accLen ws mem rfl hm (fun _ => ⟨Nat.le_refl _, haccCap, fun w _ env => ?_⟩)
        simp only [hnil, evalPoly, BitVec.zero_mul, BitVec.mul_zero, BitVec.add_zero]
    · tactic =>
        have hn2z : pt2.length = 0 := by rw [← hn2Eq]; wnf_omega
        have hnil : pt2 = [] := List.eq_nil_of_length_eq_zero hn2z
        refine hQ accLen ws mem rfl hm (fun _ => ⟨Nat.le_refl _, haccCap, fun w _ env => ?_⟩)
        simp only [hnil, evalPoly, BitVec.mul_zero, BitVec.add_zero]
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · ftactic =>
        rename_i hn1Ne hn2Ne hn1Le hn2Le
        have hn1LeC : ws1[0].toNat ≤ cap.toNat := by wnf_omega
        have hn2LeC : ws2[0].toNat ≤ cap.toNat := by wnf_omega
        have hmulLt64 : ws1[0].toNat * ws2[0].toNat < 2 ^ 64 := by
          have h1 : ws1[0].toNat ≤ 2 ^ 30 := Nat.le_of_lt (Nat.lt_of_le_of_lt hn1LeC hcapLt)
          have h2 : ws2[0].toNat ≤ 2 ^ 30 := Nat.le_of_lt (Nat.lt_of_le_of_lt hn2LeC hcapLt)
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by decide)
        have hprodLeC : ws1[0].toNat * ws2[0].toNat ≤ cap.toNat - accLen.toNat := by
          rw [Nat.mod_eq_of_lt hmulLt64,
            bv64_sub_toNat_mod accLen.toNat cap.toNat haccCap cap.isLt] at hc
          exact Nat.le_of_not_lt hc
        refine wp_loop_inv (ts := [i64, i64])
          (fun (out, i, ()) ml => ∃ ws' : List (BitVec 64),
            ws'.length = ws.length ∧
            i.toNat ≤ ws1[0].toNat ∧
            out.toNat = accLen.toNat + i.toNat * ws2[0].toNat ∧
            (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
              evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
                evalPoly env (termsSlice ws cap.toNat 0 accLen.toNat) +
                sign.truncate w * (evalPoly env (pt1.take i.toNat) * evalPoly env pt2)) ∧
            (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
              array (t := i64) work ws' ⋆ R) ml)
          (fun (_, i, ()) _ => ws1[0].toNat - i.toNat)
          (fun J hJ => ?_) (fun J (out, i, ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨ws, rfl, Nat.zero_le _, by simp only [show (0 : BitVec 64).toNat = 0 from rfl,
                Nat.zero_mul, Nat.add_zero], fun w _ env => ?_, hm⟩
              simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, evalPoly,
                BitVec.zero_mul, BitVec.mul_zero, BitVec.add_zero]
        · rcases hinv with ⟨ws', hws'l, hiLe, houtEq, hevalOut, hml⟩
          have hi1 : (i + 1).toNat = i.toNat + 1 :=
            bv64_add1_le (Nat.le_trans hiLe hn1LeC) hcapLt
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt1 : i.toNat < ws1[0].toNat := by wnf_omega
                have houtCap : out.toNat + pt2.length ≤ cap.toNat := by
                  have hmul : (i.toNat + 1) * ws2[0].toNat ≤ ws1[0].toNat * ws2[0].toNat :=
                    Nat.mul_le_mul_right _ hiLt1
                  rw [Nat.add_mul, Nat.one_mul] at hmul
                  have hle := Nat.add_le_add_left (Nat.le_trans hmul hprodLeC) accLen.toNat
                  rw [Nat.add_sub_of_le haccCap, ← Nat.add_assoc] at hle
                  rwa [houtEq, ← hn2Eq]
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
                  mul_acc_row_addr p1 i (Nat.lt_trans hiLt1 (Nat.lt_of_le_of_lt hn1LeC hcapLt))]
                  at hsp1
                have hml' : (array (t := i64) (p1 + 1#64 * 8#64 + 3#64 * i * 8#64)
                      ((ws1.drop (1 + 3 * i.toNat)).take 3) ⋆
                    array (t := i64) p2 ws2 ⋆ array (t := i64) work ws' ⋆
                    (array (t := i64) p1 (ws1.take (1 + 3 * i.toNat)) ⋆
                     array (t := i64) (p1 + BitVec.ofNat 64 (8 * (4 + 3 * i.toNat)))
                       (ws1.drop (4 + 3 * i.toNat)) ⋆ R)) ml := by
                  rw [hsp1] at hml
                  framecalc using hml
                have h3eq : ((ws1.drop (1 + 3 * i.toNat)).take 3).length = 3 := by
                  rw [List.length_take, List.length_drop, Nat.min_eq_left]
                  exact Nat.le_sub_of_add_le' (h4eq ▸ h4le)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec
                    apply hMR
                    dsimp only [vals, Arg.val]
                    refine ⟨_, _, _, pt2, _, hml', h3eq, hp2, hlt2, hws'l ▸ h3cap, houtCap, hcapLt,
                      fun out' ws'' ml' hws''l hmlOut hrowOk => ?_⟩
                    sym =>
                      fsteps
                      · tactic =>
                          have hmlBack : (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
                              array (t := i64) work ws'' ⋆ R) ml' := by
                            rw [hsp1]; framecalc using hmlOut
                          exact hQ 0xFFFFFFFFFFFFFFFF#64 ws'' ml' (hws''l.trans hws'l) hmlBack
                            (fun h => absurd rfl h)
                      · tactic => rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt1
                      · tactic =>
                          obtain ⟨hout'Eq, hrowEval⟩ := hrowOk hc
                          have hmlBack : (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
                              array (t := i64) work ws'' ⋆ R) ml' := by
                            rw [hsp1]; framecalc using hmlOut
                          have hs := mul_acc_step_post h1pos hpt1Eq hn1Eq (hws''l.trans hws'l)
                            hiLt1 hi1 hout'Eq houtEq hn2Eq hrowEval hevalOut
                          exact ⟨ws'', hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hmlBack⟩
            · tactic =>
                have hiEq : i.toNat = ws1[0].toNat := by wnf_omega
                rw [hiEq] at houtEq
                have houtCap : out.toNat ≤ cap.toNat := by
                  have hle := Nat.add_le_add_left hprodLeC accLen.toNat
                  rw [Nat.add_sub_of_le haccCap] at hle
                  exact houtEq ▸ hle
                have houtGe : accLen.toNat ≤ out.toNat := houtEq ▸ Nat.le_add_right _ _
                refine hQ out ws' ml hws'l hml (fun _ => ⟨houtGe, houtCap, fun w hw env => ?_⟩)
                have h := hevalOut w hw env
                rw [hiEq, hn1Eq, List.take_length] at h
                exact h

end LeanQbe.T.Examples.GrindCheckers.BvPoly
