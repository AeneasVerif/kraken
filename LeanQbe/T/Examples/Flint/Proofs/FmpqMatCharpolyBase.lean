/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqMat
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatPolyKit
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Faddeev-LeVerrier Characteristic Polynomial WP Helpers (`FmpqMatCharpolyBase.lean`)

Pure math, 7-region arena cleanup, diagonal-shift loop, Faddeev-LeVerrier loop, and
LCM loop WP helpers supporting `LeanQbe.T.Examples.Flint.Proofs.FmpqMatCharpoly`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind


public section

namespace FmpqMatCharpolyBase

theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

theorem wp_ret_store_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off v : BitVec 64} {rv : Arg Val i64}
    (h : storeOk m i64 (p + off)) (hk : Q (rv.val, ()) (storeMem m i64 (p + off) v)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm off)) fun p1 =>
      .store (t := i64) (Arg.var v) (Arg.var p1.1) (.ret (rv, ()))) m := by
  fsteps_straight; exact ⟨h, by fsteps_straight; exact hk⟩

end FmpqMatCharpolyBase

open FmpqMatCharpolyBase hiding wp_ld wp_st wp_st_imm wp_ret_store_off

/-! ## 1. Pure Math Helpers (Faddeev-LeVerrier, LCM, Denominator Clearing) -/

private theorem bi_neg_one_denotes (st : PoolState) :
    BigInt.Denotes st (18446744073709551615#64) (-1) :=
  Or.inl ⟨isInlineInt_neg_one, by decide⟩

private theorem bigRat_ofRat_neg_inv_nat {k : Nat} (hk : 2 ≤ k) :
    (BigRat.ofRat (-1 / (k : Rat))).num = -1 ∧ (BigRat.ofRat (-1 / (k : Rat))).den = k := by
  let r : BigRat := ⟨-1, k, by omega, by simp⟩
  have hr : r.toRat = -1 / (k : Rat) := by
    have hd : (-1 : Rat) / (k : Rat) = Rat.divInt (-1) (k : Int) := by
      rw [Rat.divInt_eq_div]; rfl
    rw [hd]; unfold Rat.divInt mkRat inline BigRat.toRat
    simp only [show k ≠ 0 by omega]
    unfold Rat.normalize; simp [r, Nat.gcd_one_left]
  have h1 : BigRat.ofRat (-1 / (k : Rat)) = r := by rw [← hr, BigRat.ofRat_toRat]
  rw [h1]; exact ⟨rfl, rfl⟩

theorem FmpqMatCharpolyBase.charpoly_zero_rows {M : FmpqMat} (h0 : M.rows = 0) :
    charpoly M = [1] := by
  unfold charpoly; rw [h0]
  rfl

theorem FmpqMatCharpolyBase.charpoly_pos_rows {M : FmpqMat} (hpos : 0 < M.rows) :
    charpoly M = qPolyNormalise (charpolyLoop M M.rows (M.rows - 1) M [-qMatTrace M, 1]) := by
  unfold charpoly
  cases hr : M.rows with
  | zero => omega
  | succ m => rfl

/-- Add scalar `c` to the main diagonal of an `n × n` matrix `M`. -/
private def qMatShiftDiag (n : Nat) (M : FmpqMat) (c : Rat) : FmpqMat :=
  FmpqMat.ofFn n n fun i j => M.get i j + (if i = j then c else 0)

private theorem qMatShiftDiag_zero {n : Nat} {M : FmpqMat}
    (hwf : M.Wf) (hr : M.rows = n) (hc : M.cols = n) : qMatShiftDiag n M 0 = M := by
  cases M with
  | mk mr mc entries =>
    dsimp only at hwf hr hc; subst hr; subst hc
    unfold qMatShiftDiag
    have hwf2 : (FmpqMat.ofFn mc mc fun i j =>
        FmpqMat.get ⟨mc, mc, entries⟩ i j + (if i = j then (0 : Rat) else 0)).Wf :=
      qMatOfFn_wf mc mc _
    have hlen : (FmpqMat.ofFn mc mc fun i j =>
        FmpqMat.get ⟨mc, mc, entries⟩ i j + (if i = j then (0 : Rat) else 0)).entries.length =
        entries.length := by rw [hwf2, hwf]; rfl
    have hent : (FmpqMat.ofFn mc mc fun i j =>
        FmpqMat.get ⟨mc, mc, entries⟩ i j + (if i = j then (0 : Rat) else 0)).entries = entries :=
          by
      apply List.ext_getElem hlen
      intro idx h1 h2
      have hrPos : 0 < mc := by
        cases mc with
        | zero => simp [FmpqMat.Wf] at hwf; rw [hwf] at h2; simp at h2
        | succ _ => omega
      have hrc : idx < mc * mc := by rw [← hwf]; exact h2
      have hi : idx / mc < mc := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrc)
      have hj : idx % mc < mc := Nat.mod_lt idx hrPos
      have hidx : idx = (idx / mc) * mc + idx % mc := by
        have := (Nat.div_add_mod idx mc).symm; rw [Nat.mul_comm] at this; exact this
      have hget := fm_qMatOfFn_entries_getElem mc mc
        (fun i j => FmpqMat.get ⟨mc, mc, entries⟩ i j + (if i = j then (0 : Rat) else 0))
        hi hj (by rw [← hidx]; exact h1)
      have h0 := fm_qMat_get_eq_getElem (M := ⟨mc, mc, entries⟩) hwf hi hj
      have hL : (FmpqMat.ofFn mc mc fun i j =>
            FmpqMat.get ⟨mc, mc, entries⟩ i j + (if i = j then (0 : Rat) else 0)).entries[idx]'h1 =
          (FmpqMat.ofFn mc mc fun i j =>
            FmpqMat.get ⟨mc, mc, entries⟩ i j +
              (if i = j then (0 : Rat) else 0)).entries[(idx / mc) * mc + idx % mc]'(by
                rw [← hidx]; exact h1) := by
        congr 1
      have hR : entries[(idx / mc) * mc + idx % mc]'(by rw [← hidx]; exact h2) = entries[idx]'h2 :=
        by
        congr 1; exact hidx.symm
      rw [hL, hget, h0, ← hR]; split <;> grind
    exact congrArg (FmpqMat.mk mc mc) hent

private theorem qMatShiftDiag_entries_eq {n : Nat} {M : FmpqMat} {q : Rat} {xs : List Rat}
    (hlen : xs.length = n * n)
    (hget : ∀ r c, r < n → c < n →
      xs.getD (r * n + c) 0 = M.get r c + (if r = c then q else 0)) :
    xs = (qMatShiftDiag n M q).entries := by
  have hwf : (qMatShiftDiag n M q).Wf := qMatOfFn_wf n n _
  apply List.ext_getElem (by rw [hlen, hwf]; rfl)
  intro idx h1 h2
  have hnPos : 0 < n := by
    cases n with | zero => simp [hlen] at h1 | succ _ => omega
  have hrc : idx < n * n := by rw [← hlen]; exact h1
  have hi : idx / n < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrc)
  have hj : idx % n < n := Nat.mod_lt idx hnPos
  have hidx : idx = (idx / n) * n + idx % n := by
    have := (Nat.div_add_mod idx n).symm; rw [Nat.mul_comm] at this; exact this
  have hl : xs.getD idx 0 = xs[idx]'h1 := list_getD_lt h1
  have hr := fm_qMatOfFn_entries_getElem n n
    (fun i j => M.get i j + (if i = j then q else 0)) hi hj (by rw [← hidx]; exact h2)
  have hR : (qMatShiftDiag n M q).entries[idx]'h2 =
      (qMatShiftDiag n M q).entries[(idx / n) * n + idx % n]'(by rw [← hidx]; exact h2) := by
    congr 1
  rw [← hl, hR]; conv => lhs; rw [hidx]
  rw [hget _ _ hi hj]; exact hr.symm

private theorem nat_lcm_step {d di : Nat} (hd : 0 < d) (hdi : 0 < di) :
    let q := d / Nat.gcd d di
    0 < q * di ∧ d ∣ q * di ∧ di ∣ q * di := by
  intro q
  have hgPos : 0 < Nat.gcd d di := Nat.gcd_pos_of_pos_left di hd
  have hgD : Nat.gcd d di ∣ d := Nat.gcd_dvd_left d di
  have hgDi : Nat.gcd d di ∣ di := Nat.gcd_dvd_right d di
  have hle : Nat.gcd d di ≤ d := Nat.le_of_dvd hd hgD
  have hqPos : 0 < q := Nat.div_pos hle hgPos
  refine ⟨Nat.mul_pos hqPos hdi, ?_, Nat.dvd_mul_left di q⟩
  rcases hgDi with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  show q * di = d * k
  rw [hk, ← Nat.mul_assoc, show q * Nat.gcd d di = d from Nat.div_mul_cancel hgD]

theorem FmpqMatCharpolyBase.rat_clear_den_eq {q : Rat} {d : Nat} (hd : 0 < d) (hdvd : q.den ∣ d) :
    ((q.num * ((d / q.den : Nat) : Int) : Int) : Rat) / (d : Rat) = q := by
  have hqden : q.den ≠ 0 := q.den_nz
  have hk : q.den * (d / q.den) = d := Nat.mul_div_cancel' hdvd
  have hkPos : 0 < d / q.den := by
    have hle : q.den ≤ d := Nat.le_of_dvd hd hdvd
    exact Nat.div_pos hle (Nat.pos_of_ne_zero hqden)
  have hq : (q.num : Rat) / (q.den : Rat) = q := by
    have h1 : (q.num : Rat) / (q.den : Rat) = Rat.divInt q.num (q.den : Int) := by
      rw [Rat.divInt_eq_div]; rfl
    rw [h1]; unfold Rat.divInt mkRat inline
    simp only [q.den_nz]
    unfold Rat.normalize; simp [q.reduced]
  have hcastD : (d : Rat) = (q.den : Rat) * ((d / q.den : Nat) : Rat) := by
    conv => lhs; rw [← hk, Rat.natCast_mul]
  have hcastN : ((q.num * ((d / q.den : Nat) : Int) : Int) : Rat) =
      (q.num : Rat) * ((d / q.den : Nat) : Rat) := by
    rw [Rat.intCast_mul]; rfl
  have hnz1 : ((d / q.den : Nat) : Rat) ≠ 0 := by
    intro h0
    have h0' : ((d / q.den : Nat) : Rat) = ((0 : Nat) : Rat) := h0
    have := Rat.natCast_inj.mp h0'; omega
  have hnz2 : (q.den : Rat) ≠ 0 := by
    intro h0
    have h0' : (q.den : Rat) = ((0 : Nat) : Rat) := h0
    exact hqden (Rat.natCast_inj.mp h0')
  rw [hcastN, hcastD, ← hq]; grind

theorem FmpqMatCharpolyBase.list_map_clear_den_eq {zs : List Int} {cs : List Rat} {d : Nat}
    (hlen : zs.length = cs.length)
    (hget : ∀ j, j < cs.length → ((zs.getD j 0 : Rat) / (d : Rat)) = cs.getD j 0) :
    zs.map (fun (c : Int) => (c : Rat) / (d : Rat)) = cs := by
  apply List.ext_getElem (by simp [hlen])
  intro j hj1 hj2
  rw [List.getElem_map]
  have h1 : zs[j]'(by omega) = zs.getD j 0 := (list_getD_lt (by omega)).symm
  have h2 : cs[j]'hj2 = cs.getD j 0 := (list_getD_lt hj2).symm
  rw [h1, h2]; exact hget j hj2

private theorem fm_row_col_lt {r c n : Nat} (hr : r < n) (hc : c < n) : r * n + c < n * n := by
  have h1 : (r + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem fm_row_col_inj {r1 c1 r2 c2 n : Nat} (hc1 : c1 < n) (hc2 : c2 < n)
    (heq : r1 * n + c1 = r2 * n + c2) : r1 = r2 ∧ c1 = c2 := by
  have hn : 0 < n := by omega
  have hmod : (r1 * n + c1) % n = (r2 * n + c2) % n := congrArg (· % n) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmod
  have hmul : r1 * n = r2 * n := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hn hmul, hmod⟩

private theorem nat_mul_diag_lt {n i : Nat} (hnLe : n ≤ 0x00FFFFFF) (hi : i < n) :
    i * n + i < 2 ^ 48 := by
  have h0 : i * n + i < n * n := fm_row_col_lt hi hi
  have h2 : n * n ≤ 0x00FFFFFF * 0x00FFFFFF := Nat.mul_le_mul hnLe hnLe
  have h3 : 0x00FFFFFF * 0x00FFFFFF < 2 ^ 48 := by decide
  omega

/-! ## 2. 7-Region Mark/Release Arena Cleanup Helpers -/

/-- Release the `7` scratch bump allocations (`m_cur`, `m_nxt`, `e_cur`, `e_nxt`, `c_arr`,
`tr`, `neg_inv_k`) back to `ar1.top` (works when any subset of allocations returned NULL). -/
theorem FmpqMatCharpolyBase.fmpq_mat_charpoly_release7 {arena : BitVec 64}
    {ar1 ar2 ar3 ar4 ar5 ar6 ar7 ar8 : ArenaState}
    {p1 p2 p3 p4 p5 p6 p7 : BitVec 64} {d1 d2 d3 d4 d5 d6 d7 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf8 : ar8.Wf)
    (h1 : ar2 = ar1.clearRetired.bump d1) (h2 : ar3 = ar2.bump d2)
    (h3 : ar4 = ar3.bump d3) (h4 : ar5 = ar4.bump d4) (h5 : ar6 = ar5.bump d5)
    (h6 : ar7 = ar6.bump d6) (h7 : ar8 = ar7.bump d7)
    (hp1 : d1 > 0 → p1 = ar1.bufPtr + BitVec.ofNat 64 ar1.top)
    (hp2 : d2 > 0 → p2 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + d1))
    (hp3 : d3 > 0 → p3 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + d1 + d2))
    (hp4 : d4 > 0 → p4 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + d1 + d2 + d3))
    (hp5 : d5 > 0 → p5 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + d1 + d2 + d3 + d4))
    (hp6 : d6 > 0 → p6 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + d1 + d2 + d3 + d4 + d5))
    (hp7 : d7 > 0 → p7 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + d1 + d2 + d3 + d4 + d5 + d6))
    (hm : (FlintArenaAt arena ar8 ⋆
      MemDom (inRange p1 d1) ⋆ MemDom (inRange p2 d2) ⋆ MemDom (inRange p3 d3) ⋆
      MemDom (inRange p4 d4) ⋆ MemDom (inRange p5 d5) ⋆ MemDom (inRange p6 d6) ⋆
      MemDom (inRange p7 d7) ⋆ MemDom ar1.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar1 ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
  have htop8 : ar8.top = ar1.top + d1 + d2 + d3 + d4 + d5 + d6 + d7 := by
    rw [h7, h6, h5, h4, h3, h2, h1]
    simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
  have hbuf8 : ar8.bufPtr = ar1.bufPtr := by rw [h7, h6, h5, h4, h3, h2, h1]; rfl
  have hcap8 : ar8.cap = ar1.cap := by rw [h7, h6, h5, h4, h3, h2, h1]; rfl
  have hret8 : ar8.retired = fun _ => False := by rw [h7, h6, h5, h4, h3, h2, h1]; rfl
  have m12 := memDom_merge (fperm% hm : (MemDom (inRange p1 d1) ⋆ MemDom (inRange p2 d2) ⋆ _) m)
  have m123 := memDom_merge (fperm% m12 :
    (MemDom (fun k => inRange p1 d1 k ∨ inRange p2 d2 k) ⋆ MemDom (inRange p3 d3) ⋆ _) m)
  have m1234 := memDom_merge (fperm% m123 :
    (MemDom (fun k => (inRange p1 d1 k ∨ inRange p2 d2 k) ∨ inRange p3 d3 k) ⋆
     MemDom (inRange p4 d4) ⋆ _) m)
  have m12345 := memDom_merge (fperm% m1234 :
    (MemDom (fun k => ((inRange p1 d1 k ∨ inRange p2 d2 k) ∨ inRange p3 d3 k) ∨ inRange p4 d4 k) ⋆
     MemDom (inRange p5 d5) ⋆ _) m)
  have m123456 := memDom_merge (fperm% m12345 :
    (MemDom (fun k => (((inRange p1 d1 k ∨ inRange p2 d2 k) ∨ inRange p3 d3 k) ∨
      inRange p4 d4 k) ∨ inRange p5 d5 k) ⋆ MemDom (inRange p6 d6) ⋆ _) m)
  have mAll := memDom_merge (fperm% m123456 :
    (MemDom (fun k => ((((inRange p1 d1 k ∨ inRange p2 d2 k) ∨ inRange p3 d3 k) ∨
      inRange p4 d4 k) ∨ inRange p5 d5 k) ∨ inRange p6 d6 k) ⋆ MemDom (inRange p7 d7) ⋆ _) m)
  have hsub : ar8.top - ar1.top = d1 + d2 + d3 + d4 + d5 + d6 + d7 := by omega
  have hcapLt : ar1.top + (d1 + d2 + d3 + d4 + d5 + d6 + d7) < 2 ^ 58 := by
    have := hwf8.1; have := hwf8.2.1; omega
  refine arena_release_frame (ar0 := ar1) hwf8 hbuf8 hcap8 (by omega) ?_ (fperm% mAll)
  intro k
  rw [hret8, hsub, inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
    (n1 := d1 + d2 + d3 + d4 + d5 + d6) (n2 := d7) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := d1 + d2 + d3 + d4 + d5) (n2 := d6) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := d1 + d2 + d3 + d4) (n2 := d5) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := d1 + d2 + d3) (n2 := d4) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := d1 + d2) (n2 := d3) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := d1) (n2 := d2) (by omega)]
  have hIr : ∀ {p : BitVec 64} {off d : Nat},
      (d > 0 → p = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + off)) →
      (inRange p d k ↔
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top + BitVec.ofNat 64 off) d k) := by
    intro p off d hp
    cases d with
    | zero => simp [inRange]
    | succ d' =>
      rw [hp (Nat.succ_pos _), BitVec.add_assoc, ← BitVec.ofNat_add]
  have hIr0 : inRange p1 d1 k ↔ inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) d1 k := by
    cases d1 with
    | zero => simp [inRange]
    | succ _ => rw [hp1 (Nat.succ_pos _)]
  have hIr2 := hIr (off := d1) hp2
  have hIr3 := hIr (off := d1 + d2) (by simpa [Nat.add_assoc] using hp3)
  have hIr4 := hIr (off := d1 + d2 + d3) (by simpa [Nat.add_assoc] using hp4)
  have hIr5 := hIr (off := d1 + d2 + d3 + d4) (by simpa [Nat.add_assoc] using hp5)
  have hIr6 := hIr (off := d1 + d2 + d3 + d4 + d5) (by simpa [Nat.add_assoc] using hp6)
  have hIr7 := hIr (off := d1 + d2 + d3 + d4 + d5 + d6) (by simpa [Nat.add_assoc] using hp7)
  rw [hIr0, hIr2, hIr3, hIr4, hIr5, hIr6, hIr7]; grind

/-- Release the `7` scratch allocations when `(m_cur, e_cur)` and `(m_nxt, e_nxt)` have been
packaged into `MemDom dCur` and `MemDom dNxt` (in either swapped order!). -/
theorem FmpqMatCharpolyBase.fmpq_mat_charpoly_release7_mats {arena : BitVec 64}
    {ar1 ar2 ar3 ar4 ar5 ar6 ar7 ar8 : ArenaState}
    {mCur0 mNxt0 eCur0 eNxt0 cArr tr negInvK : BitVec 64} {n : Nat}
    {dCur dNxt : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf8 : ar8.Wf)
    (h1 : ar2 = ar1.clearRetired.bump 24) (h2 : ar3 = ar2.bump 24)
    (h3 : ar4 = ar3.bump (16 * (n * n))) (h4 : ar5 = ar4.bump (16 * (n * n)))
    (h5 : ar6 = ar5.bump (16 * (n + 1))) (h6 : ar7 = ar6.bump 16) (h7 : ar8 = ar7.bump 16)
    (hp1 : mCur0 = ar1.bufPtr + BitVec.ofNat 64 ar1.top)
    (hp2 : mNxt0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24))
    (hp3 : eCur0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24))
    (hp4 : eNxt0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24 + 16 * (n * n)))
    (hp5 : cArr = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24 + 16 * (n * n) + 16 * (n * n)))
    (hp6 : tr = ar1.bufPtr + BitVec.ofNat 64
      (ar1.top + 24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1)))
    (hp7 : negInvK = ar1.bufPtr + BitVec.ofNat 64
      (ar1.top + 24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1) + 16))
    (hSwap :
      ((∀ k, dCur k ↔ inRange mCur0 24 k ∨ inRange eCur0 (16 * (n * n)) k) ∧
       (∀ k, dNxt k ↔ inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (n * n)) k)) ∨
      ((∀ k, dCur k ↔ inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (n * n)) k) ∧
       (∀ k, dNxt k ↔ inRange mCur0 24 k ∨ inRange eCur0 (16 * (n * n)) k)))
    (hm : (FlintArenaAt arena ar8 ⋆ MemDom dCur ⋆ MemDom dNxt ⋆
      MemDom (inRange cArr (16 * (n + 1))) ⋆ MemDom (inRange tr 16) ⋆
      MemDom (inRange negInvK 16) ⋆ MemDom ar1.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar1 ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
  have htop8 : ar8.top = ar1.top + 24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1) + 16 + 16 :=
    by
    rw [h7, h6, h5, h4, h3, h2, h1]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
  have hbuf8 : ar8.bufPtr = ar1.bufPtr := by rw [h7, h6, h5, h4, h3, h2, h1]; rfl
  have hcap8 : ar8.cap = ar1.cap := by rw [h7, h6, h5, h4, h3, h2, h1]; rfl
  have hret8 : ar8.retired = fun _ => False := by rw [h7, h6, h5, h4, h3, h2, h1]; rfl
  have m12 := memDom_merge (fperm% hm : (MemDom dCur ⋆ MemDom dNxt ⋆ _) m)
  have m123 := memDom_merge (fperm% m12 :
    (MemDom (fun k => dCur k ∨ dNxt k) ⋆ MemDom (inRange cArr (16 * (n + 1))) ⋆ _) m)
  have m1234 := memDom_merge (fperm% m123 :
    (MemDom (fun k => (dCur k ∨ dNxt k) ∨ inRange cArr (16 * (n + 1)) k) ⋆
     MemDom (inRange tr 16) ⋆ _) m)
  have mAll := memDom_merge (fperm% m1234 :
    (MemDom (fun k => ((dCur k ∨ dNxt k) ∨ inRange cArr (16 * (n + 1)) k) ∨ inRange tr 16 k) ⋆
     MemDom (inRange negInvK 16) ⋆ _) m)
  have hsub : ar8.top - ar1.top = 24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1) + 16 + 16 :=
    by
    omega
  have hcapLt : ar1.top + (24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1) + 16 + 16) < 2 ^ 58
    := by
    have := hwf8.1; have := hwf8.2.1; omega
  refine arena_release_frame (ar0 := ar1) hwf8 hbuf8 hcap8 (by omega) ?_ (fperm% mAll)
  intro k
  rw [hret8, hsub,
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := 24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1) + 16) (n2 := 16) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := 24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1)) (n2 := 16) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := 24 + 24 + 16 * (n * n) + 16 * (n * n)) (n2 := 16 * (n + 1)) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := 24 + 24 + 16 * (n * n)) (n2 := 16 * (n * n)) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := 24 + 24) (n2 := 16 * (n * n)) (by omega),
    inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top)
      (n1 := 24) (n2 := 24) (by omega)]
  have hP : ∀ {p : BitVec 64} {off d : Nat},
      p = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + off) →
      inRange p d k = inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top + BitVec.ofNat 64 off) d k := by
    intro p off d hp; rw [hp, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hP2 := hP (p := mNxt0) (off := 24) (d := 24) hp2
  have hP3 := hP (p := eCur0) (off := 24 + 24) (d := 16 * (n * n))
    (by simpa [Nat.add_assoc] using hp3)
  have hP4 := hP (p := eNxt0) (off := 24 + 24 + 16 * (n * n)) (d := 16 * (n * n))
    (by simpa [Nat.add_assoc] using hp4)
  have hP5 := hP (p := cArr) (off := 24 + 24 + 16 * (n * n) + 16 * (n * n)) (d := 16 * (n + 1))
    (by simpa [Nat.add_assoc] using hp5)
  have hP6 := hP (p := tr) (off := 24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1)) (d := 16)
    (by simpa [Nat.add_assoc] using hp6)
  have hP7 := hP (p := negInvK) (off := 24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1) + 16)
    (d := 16) (by simpa [Nat.add_assoc] using hp7)
  rcases hSwap with ⟨hdC, hdN⟩ | ⟨hdC, hdN⟩ <;>
  · rw [hdC k, hdN k, hp1, hP2, hP3, hP4, hP5, hP6, hP7]
    grind

/-! ## 3. Modular Diagonal-Shift Loop WP Helper (`m_cur += ck_prev * I`) -/

private theorem fmpq_mat_charpoly_diag_wp {Γ : Env}
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    {pool arena savedTop mCurPtr ckPrev : BitVec 64}
    {st st0 : PoolState} {n : Nat} {mCur : FmpqMat} {qPrev : Rat}
    {dCur : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jdone : Cont []}
    (hwf0 : st0.Wf) (hExt0 : st.Extends st0)
    (hnLe : n ≤ 0x00FFFFFF) (hrEq : mCur.rows = n) (hcEq : mCur.cols = n)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (BiPool.At pool stF ⋆ WithDom (FmpqMatSlot mCurPtr n n) dCur ⋆
       BigRat.AtRat stF ckPrev qPrev ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF)
    (hDone : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ WithDom (FmpqMatAt st' mCurPtr (qMatShiftDiag n mCur qPrev)) dCur ⋆
       BigRat.AtRat st' ckPrev qPrev ⋆ R) m' → Jdone () m')
    (hm0 : (BiPool.At pool st0 ⋆ WithDom (FmpqMatAt st0 mCurPtr mCur) dCur ⋆
      BigRat.AtRat st0 ckPrev qPrev ⋆ R) m0) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var p.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p_60 =>
        Expr.jnz (Arg.var p_60.fst)
          (Expr.load i64 (Arg.var mCurPtr) fun ld_8 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.var (BitVec.ofNat 64 n), ()))
            fun p_61 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_61.fst, Arg.var p.fst, ())) fun p_62 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_62.fst, Arg.imm 16, ())) fun p_63 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_8, Arg.var p_63.fst, ())) fun p_64 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
            (Arg.var pool, Arg.var p_64.fst, Arg.var p_64.fst, Arg.var ckPrev, ()) fun p_65 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_65.fst, Arg.imm 0, ())) fun p_66 =>
          Expr.jnz (Arg.var p_66.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
             Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
               (Expr.ret (Arg.imm 0, ())))
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
             Expr.jump Js_1.fst (Arg.var p.fst, ())))
          (Expr.jump Jdone ())) Blocks.nil) fun Js =>
        Expr.jump Js.fst (Arg.imm 0, ())) m0 := by
  obtain ⟨ePtr, hMwf, hltM, hDCur, hmUnp⟩ := fm_fmpqMatAt_withDom_unpack
    (fperm% hm0 : (WithDom (FmpqMatAt st0 mCurPtr mCur) dCur ⋆ _) m0)
  unfold FmpqMat.Wf at hMwf
  rw [hrEq, hcEq] at hMwf hltM hDCur hmUnp
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fwhile_vars (μ := fun i => n - i.toNat)
    (inv := fun i mi =>
      ∃ (stI : PoolState) (mVals : List Rat),
        stI.Wf ∧ st.Extends stI ∧ i.toNat ≤ n ∧ mVals.length = n * n ∧
        (∀ r c, r < n → c < n →
          mVals.getD (r * n + c) 0 =
            mCur.get r c + (if r = c ∧ r < i.toNat then qPrev else 0)) ∧
        (BiPool.At pool stI ⋆ cell64 mCurPtr ePtr ⋆
         cell64 (mCurPtr + 8#64) (BitVec.ofNat 64 n) ⋆
         cell64 (mCurPtr + 16#64) (BitVec.ofNat 64 n) ⋆
         BigRatArrayAt stI ePtr mVals ⋆ BigRat.AtRat stI ckPrev qPrev ⋆ R) mi)
  · rintro ⟨stI, mVals, hwfI, hExtI, hile, hlenI, hInvI, hmi⟩
    fbranch hilt hige
    · rw [hnNat] at hilt
      have hldE : loadVal mi i64 mCurPtr = some ePtr := loadVal_cell64 (fperm% hmi)
      have hidxLt : i.toNat * n + i.toNat < mVals.length := by
        rw [hlenI]; exact fm_row_col_lt hilt hilt
      have hdiagLt : i.toNat * n + i.toNat < 2 ^ 48 := nat_mul_diag_lt hnLe hilt
      have hidxBv : (i * BitVec.ofNat 64 n + i).toNat = i.toNat * n + i.toNat := by
        have hm1 : i.toNat * n < 2 ^ 48 := by
          have := Nat.mul_le_mul_right n (by omega : i.toNat ≤ n)
          have h2 : n * n ≤ 0x00FFFFFF * 0x00FFFFFF := Nat.mul_le_mul hnLe hnLe
          have h3 : 0x00FFFFFF * 0x00FFFFFF < 2 ^ 48 := by decide
          omega
        rw [BitVec.toNat_add, BitVec.toNat_mul, hnNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hptrD : ePtr + (i * BitVec.ofNat 64 n + i) * (16 : BitVec 64) =
          ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat)) := by
        change ePtr + (i * BitVec.ofNat 64 n + i) * 16#64 = _
        rw [bv64_ptr_add_mul16, hidxBv]
      have hmFoc := bigRatArrayAt_focus (i := i.toNat * n + i.toNat) hidxLt
        (fperm% hmi : (BigRatArrayAt stI ePtr mVals ⋆ _) mi)
      let qD := mVals[i.toNat * n + i.toNat]'hidxLt
      obtain ⟨hneDC, hmAddPre⟩ := bigRatBinPre_inplace_l
        (fperm% hmFoc :
          (BigRat.AtRat stI (ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat))) qD ⋆
           BigRat.AtRat stI ckPrev qPrev ⋆ _) mi)
      fsteps_straight; refine wp_ld hldE ?_; fsteps_straight; rw [hptrD]
      refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨stI, qD, qPrev, _, hwfI, fperm% hmAddPre, ?_⟩
      dsimp only; intro rc st1 m1 hrc hwf1 hExtI1
      have hExt01 := PoolState.Extends.trans hExtI hExtI1
      constructor
      · intro hrc1 hm1; subst hrc1
        have hmPost := bigRatBinPost_inplace_l hneDC
          (fperm% hm1 : (BigRatBinPost st1 _ _ ckPrev qD qPrev (qD + qPrev) ⋆ _) m1)
        have s1 := sep_mono (P' := BigRatArrayAt st1 ePtr (mVals.take (i.toNat * n + i.toNat)))
          (fun _ h => BigRatArrayAt.mono hExtI1 h)
          (fperm% hmPost : (BigRatArrayAt stI ePtr (mVals.take (i.toNat * n + i.toNat)) ⋆ _) m1)
        have s2 := sep_mono
          (P' := BigRatArrayAt st1 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat + 1)))
            (mVals.drop (i.toNat * n + i.toNat + 1)))
          (fun _ h => BigRatArrayAt.mono hExtI1 h)
          (fperm% s1 :
            (BigRatArrayAt stI (ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat + 1)))
              (mVals.drop (i.toNat * n + i.toNat + 1)) ⋆ _) m1)
        have hmUnf := bigRatArrayAt_unfocus (xs := mVals) (m := m1)
          (i := i.toNat * n + i.toNat) (q' := qD + qPrev)
          (R := BiPool.At pool st1 ⋆ cell64 mCurPtr ePtr ⋆
            cell64 (mCurPtr + 8#64) (BitVec.ofNat 64 n) ⋆
            cell64 (mCurPtr + 16#64) (BitVec.ofNat 64 n) ⋆
            BigRat.AtRat st1 ckPrev qPrev ⋆ R) hidxLt (fperm% s2)
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        fguard; fsteps_straight
        refine hBack (i + 1#64) m1 (by omega)
          ⟨st1, mVals.set (i.toNat * n + i.toNat) (qD + qPrev), hwf1, hExt01, by omega,
           by simp [hlenI], ?_, fperm% hmUnf⟩
        intro r c hr hc; rw [hi1, list_getD_set]
        by_cases hrcEq : r = i.toNat ∧ c = i.toNat
        · rcases hrcEq with ⟨rfl, rfl⟩
          have hqDEq : qD = mCur.get i.toNat i.toNat := by
            dsimp only [qD]; rw [← list_getD_lt hidxLt, hInvI i.toNat i.toNat hilt hilt]
            simp only [Nat.lt_irrefl, and_false, ↓reduceIte, Rat.add_zero]
          have hltS : i.toNat < i.toNat + 1 := Nat.lt_succ_self _
          simp only [hidxLt, hltS, and_self, ↓reduceIte, hqDEq]
        · have hne : i.toNat * n + i.toNat ≠ r * n + c :=
            fun heq => hrcEq (by
              have hq := fm_row_col_inj hilt hc heq
              exact ⟨hq.1.symm, hq.2.symm⟩)
          simp only [hne, ↓reduceIte, hInvI r c hr hc]
          have hiff : (r = c ∧ r < i.toNat) ↔ (r = c ∧ r < i.toNat + 1) := by
            constructor
            · exact fun h => ⟨h.1, by omega⟩
            · intro h; have hneI : r ≠ i.toNat := fun he => hrcEq ⟨he, h.1 ▸ he⟩
              exact ⟨h.1, by omega⟩
          simp only [hiff]
      · intro hrc0 hm1; subst hrc0
        have hmFail := bigRatBinFail_inplace_l hneDC
          (fperm% hm1 : (BigRatBinFail st1 _ _ ckPrev qD qPrev ⋆ _) m1)
        have hS1 := bigRatArrayAt_to_slotsAt_sep
          (fperm% hmFail : (BigRatArrayAt stI ePtr (mVals.take (i.toNat * n + i.toNat)) ⋆ _) m1)
        have hS2 := bigRatArrayAt_to_slotsAt_sep (fperm% hS1 :
            (BigRatArrayAt stI (ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat + 1)))
              (mVals.drop (i.toNat * n + i.toNat + 1)) ⋆ _) m1)
        have htLen : (mVals.take (i.toNat * n + i.toNat)).length = i.toNat * n + i.toNat :=
          List.length_take_of_le (by omega)
        have hdLen : (mVals.drop (i.toNat * n + i.toNat + 1)).length =
            n * n - (i.toNat * n + i.toNat + 1) := by simp [hlenI]
        rw [htLen, hdLen] at hS2
        have hSlotEq : BigRatSlotsAt ePtr (n * n) =
            (BigRatSlotsAt ePtr (i.toNat * n + i.toNat) ⋆
             BigRat.Slot (ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat))) ⋆
             BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat + 1)))
               (n * n - (i.toNat * n + i.toNat + 1))) := by
          have hs : n * n = (i.toNat * n + i.toNat) + (1 + (n * n - (i.toNat * n + i.toNat + 1))) :=
            by
            omega
          conv =>
            lhs; rw [hs, bigRatSlotsAt_add]
            arg 2; rw [bigRatSlotsAt_add]
            simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
          simp only [sep_assoc]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
        have hmSlotAll : (BigRatSlotsAt ePtr (n * n) ⋆
            (BiPool.At pool st1 ⋆ cell64 mCurPtr ePtr ⋆
             cell64 (mCurPtr + 8#64) (BitVec.ofNat 64 n) ⋆
             cell64 (mCurPtr + 16#64) (BitVec.ofNat 64 n) ⋆
             BigRat.AtRat st1 ckPrev qPrev ⋆ R)) m1 := by
          rw [hSlotEq]; fperm hS2
        have hmMatSlot := fm_fmpqMatSlot_withDom_pack (p := mCurPtr) (ePtr := ePtr) (r := n)
          (c := n) (D := dCur) (m := m1) hltM hDCur (fperm% hmSlotAll)
        fbranch h0' hne0'
        · exact hFail st1 m1 hwf1 hExt01 (fperm% hmMatSlot)
        · exact absurd rfl hne0'
    · rw [hnNat] at hige
      have hiN : i.toNat = n := by omega
      have hEntEq : mVals = (qMatShiftDiag n mCur qPrev).entries := by
        apply qMatShiftDiag_entries_eq hlenI
        intro r c hr hc
        have h := hInvI r c hr hc; rw [hiN] at h
        simpa [hr] using h
      rw [hEntEq] at hmi
      have hShWf : (qMatShiftDiag n mCur qPrev).Wf := qMatOfFn_wf n n _
      have hmPack := fm_fmpqMatAt_withDom_pack (st := stI) (p := mCurPtr) (ePtr := ePtr)
        (M := qMatShiftDiag n mCur qPrev) (D := dCur) (m := mi) hShWf hltM hDCur
        (by change (cell64 mCurPtr ePtr ⋆ cell64 (mCurPtr + 8#64) (BitVec.ofNat 64 n) ⋆
              cell64 (mCurPtr + 16#64) (BitVec.ofNat 64 n) ⋆
              BigRatArrayAt stI ePtr (qMatShiftDiag n mCur qPrev).entries ⋆ _) mi
            fperm hmi)
      fsteps_straight; exact hDone stI mi hwfI hExtI (fperm% hmPack)
  · fsteps_straight
    refine hJ 0#64 m0 ⟨st0, mCur.entries, hwf0, hExt0, Nat.zero_le _, hMwf, ?_,
      fperm% hmUnp⟩
    intro r c hr hc
    have hMwf0 : mCur.Wf := by unfold FmpqMat.Wf; rw [hrEq, hcEq]; exact hMwf
    have hget := fm_qMat_get_eq_getElem hMwf0 (by rw [hrEq]; exact hr) (by rw [hcEq]; exact hc)
    rw [hget, list_getD_lt (by rw [hMwf]; exact fm_row_col_lt hr hc)]
    simp [hcEq, Rat.add_zero]

/-! ## 4. Modular Faddeev-LeVerrier Loop WP Helper (`k = 2..n`) -/

noncomputable abbrev FmpqMatCharpolyBase.charpolyFlLoopExpr
    (ctx pool arena savedTop mat mCur0 mNxt0 cArr tr negInvK : BitVec 64)
    (n : Nat) (eAfter : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Js => Blocks.cons (fun p_54 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ule i64 Ty.bool rfl)
      (Arg.var p_54.snd.snd.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p_55 =>
    Expr.jnz (Arg.var p_55.fst)
      (Expr.let_ (Op.mk (OpCode.sub i64)
        (Arg.var (BitVec.ofNat 64 n), Arg.var p_54.snd.snd.fst, ())) fun p_56 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_56.fst, Arg.imm 1, ())) fun p_57 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_57.fst, Arg.imm 16, ())) fun p_58 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cArr, Arg.var p_58.fst, ())) fun p_59 =>
      Expr.group (sig := [[]]) (fun _Js_1 => Blocks.cons (fun _ =>
        Expr.group (sig := [[]]) (fun _Js_2 => Blocks.cons (fun _ =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
          Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
            (Expr.ret (Arg.imm 0, ()))) Blocks.nil) fun Js_2 =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_mat_mul"
          (Arg.var ctx, Arg.var p_54.snd.fst, Arg.var mat, Arg.var p_54.fst, ()) fun p_61 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var p_61.fst, Arg.imm 0, ())) fun p_62 =>
        Expr.jnz (Arg.var p_62.fst) (Expr.jump Js_2.fst ())
          (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_mat_trace"
            (Arg.var ctx, Arg.var tr, Arg.var p_54.snd.fst, ()) fun p =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p.fst, Arg.imm 0, ())) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js_2.fst ())
            (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_from_i64"
              (Arg.var pool, Arg.var p_54.snd.snd.fst, ()) fun p =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var p.fst, Arg.imm 0, ())) fun p_63 =>
            Expr.jnz (Arg.var p_63.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
               Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
                 (Expr.ret (Arg.imm 0, ())))
              (Expr.store (t := i64) (Arg.imm 18446744073709551615) (Arg.var negInvK)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var negInvK, Arg.imm 8, ())) fun p_64 =>
                Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_64.fst)
                  (Expr.let_ (Op.mk (OpCode.sub i64)
                    (Arg.var (BitVec.ofNat 64 n), Arg.var p_54.snd.snd.fst, ())) fun p =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 16, ())) fun p =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cArr, Arg.var p.fst, ())) fun p =>
                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
                    (Arg.var pool, Arg.var p.fst, Arg.var tr, Arg.var negInvK, ()) fun p =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var p.fst, Arg.imm 0, ())) fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
                     Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
                       (Expr.ret (Arg.imm 0, ())))
                    (Expr.let_ (Op.mk (OpCode.add i64)
                      (Arg.var p_54.snd.snd.fst, Arg.imm 1, ())) fun p =>
                     Expr.jump Js.fst (Arg.var p_54.snd.fst, Arg.var p_54.fst,
                       Arg.var p.fst, ())))))))) Blocks.nil) fun Js_1 =>
      Expr.load i64 (Arg.var p_59.fst) fun ld_7 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
        (Arg.var ld_7, Arg.imm 1, ())) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
            (Arg.var p.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p_60 =>
          Expr.jnz (Arg.var p_60.fst)
            (Expr.load i64 (Arg.var p_54.fst) fun ld_8 =>
            Expr.let_ (Op.mk (OpCode.mul i64)
              (Arg.var p.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p_61 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_61.fst, Arg.var p.fst, ())) fun p_62 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_62.fst, Arg.imm 16, ())) fun p_63 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_8, Arg.var p_63.fst, ())) fun p_64 =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
              (Arg.var pool, Arg.var p_64.fst, Arg.var p_64.fst, Arg.var p_59.fst, ()) fun p_65 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var p_65.fst, Arg.imm 0, ())) fun p_66 =>
            Expr.jnz (Arg.var p_66.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
               Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
                 (Expr.ret (Arg.imm 0, ())))
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
               Expr.jump Js_2.fst (Arg.var p.fst, ())))
            (Expr.jump Js_1.fst ())) Blocks.nil) fun Js_3 =>
          Expr.jump Js_3.fst (Arg.imm 0, ()))
        (Expr.jump Js_1.fst ()))
      eAfter) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var mCur0, Arg.var mNxt0, Arg.imm 2, ())

theorem FmpqMatCharpolyBase.fmpq_mat_charpoly_fl_loop_wp {Γ : Env}
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMatMul : Γ.Has "fmpq_mat_mul" fmpqMatMulPtrsSpec)
    (hMatTrace : Γ.Has "fmpq_mat_trace" fmpqMatTracePtrsSpec)
    {ctx pool arena savedTop mat mCur0 mNxt0 cArr tr negInvK : BitVec 64}
    {st : PoolState} {ar8 : ArenaState} {M : FmpqMat}
    {dM0 dN0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost} {eAfter : Expr Val Cont [i64]}
    (hwf : st.Wf) (harWf : ar8.Wf)
    (hMwf : M.Wf) (hsq : M.rows = M.cols) (hnPos : 0 < M.rows) (hnLe : M.rows ≤ 0x00FFFFFF)
    (hOom : ∀ (stF : PoolState) (dA dB : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF →
      ((dA = dM0 ∧ dB = dN0) ∨ (dA = dN0 ∧ dB = dM0)) →
      (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ MemDom dA ⋆ MemDom dB ⋆
       BigRatSlotsAt cArr (M.rows + 1) ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
       FmpqMatAt stF mat M ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF)
    (hAfter : ∀ (stF : PoolState) (cs : List Rat) (dA dB : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → cs.length = M.rows + 1 →
      cs = charpolyLoop M M.rows (M.rows - 1) M [-qMatTrace M, 1] →
      ((dA = dM0 ∧ dB = dN0) ∨ (dA = dN0 ∧ dB = dM0)) →
      (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ MemDom dA ⋆ MemDom dB ⋆
       BigRatArrayAt stF cArr cs ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
       FmpqMatAt stF mat M ⋆ R) mF → wp Γ Q X eAfter mF)
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st ar8 ⋆
      WithDom (FmpqMatAt st mCur0 M) dM0 ⋆ WithDom (FmpqMatSlot mNxt0 M.rows M.rows) dN0 ⋆
      BigRatSlotsAt cArr (M.rows - 1) ⋆
      BigRatArrayAt st (cArr + BitVec.ofNat 64 (16 * (M.rows - 1))) [-qMatTrace M, 1] ⋆
      BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt st mat M ⋆ R) m0) :
    wp Γ Q X
      (charpolyFlLoopExpr ctx pool arena savedTop mat mCur0 mNxt0 cArr tr negInvK M.rows eAfter)
      m0 := by
  let n := M.rows
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fwhile_vars (μ := fun _ _ k => n + 1 - k.toNat)
    (inv := fun mCurPtr mNxtPtr k mk =>
      ∃ (stK : PoolState) (mCur : FmpqMat) (cs : List Rat) (dCur dNxt : BitVec 64 → Prop),
        stK.Wf ∧ st.Extends stK ∧ 2 ≤ k.toNat ∧ k.toNat ≤ n + 1 ∧
        mCur.Wf ∧ mCur.rows = n ∧ mCur.cols = n ∧ cs.length = k.toNat ∧
        charpolyLoop M n (n + 1 - k.toNat) mCur cs =
          charpolyLoop M n (n - 1) M [-qMatTrace M, 1] ∧
        ((dCur = dM0 ∧ dNxt = dN0) ∨ (dCur = dN0 ∧ dNxt = dM0)) ∧
        (FlintPolyCtxPtrs ctx pool arena stK ar8 ⋆
         WithDom (FmpqMatAt stK mCurPtr mCur) dCur ⋆
         WithDom (FmpqMatSlot mNxtPtr n n) dNxt ⋆
         BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
         BigRatArrayAt stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) cs ⋆
         BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt stK mat M ⋆ R) mk)
  · rintro ⟨stK, mCur, cs, dCur, dNxt, hwfK, hExtK, hk2, hkLe, hmCurWf, hmCurR, hmCurC,
      hcsLen, hLoopInv, hSwap, hmk⟩
    fbranch hkLeN hkGtN
    · rw [hnNat] at hkLeN
      rcases cs with _ | ⟨cPrev, csTail⟩
      · simp at hcsLen; omega
      have hSubBv : (BitVec.ofNat 64 n - k).toNat = n - k.toNat := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnNat]; exact hkLeN), hnNat]
      have hSub1Bv : (BitVec.ofNat 64 n - k + 1#64).toNat = n + 1 - k.toNat := by
        rw [BitVec.toNat_add, hSubBv, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hptrPrev : cArr + (BitVec.ofNat 64 M.rows - k + (1 : BitVec 64)) * (16 : BitVec 64) =
          cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) := by
        change cArr + (BitVec.ofNat 64 n - k + 1#64) * 16#64 = _
        rw [bv64_ptr_add_mul16, hSub1Bv]
      have hptrCur : cArr + (BitVec.ofNat 64 M.rows - k) * (16 : BitVec 64) =
          cArr + BitVec.ofNat 64 (16 * (n - k.toNat)) := by
        change cArr + (BitVec.ofNat 64 n - k) * 16#64 = _
        rw [bv64_ptr_add_mul16, hSubBv]
      have hBackOuter := hBack
      have hArrSplit : BigRatArrayAt stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)))
            (cPrev :: csTail) =
          (BigRat.AtRat stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) cPrev ⋆
           BigRatArrayAt stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64) csTail) :=
        rfl
      have hSlotsMerge : ∀ (stX : PoolState) (mX : Mem 64) (P0 : Mem 64 → Prop),
          (BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
           BigRatArrayAt stX (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) (cPrev :: csTail) ⋆
           P0) mX → (BigRatSlotsAt cArr (n + 1) ⋆ P0) mX := by
        intro stX mX P0 hmX
        have hs1 := bigRatArrayAt_to_slotsAt_sep (fperm% hmX :
            (BigRatArrayAt stX (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) (cPrev :: csTail) ⋆
              _) mX)
        rw [hcsLen] at hs1
        have hmrg : (BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
            BigRatSlotsAt (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) k.toNat) =
            BigRatSlotsAt cArr (n + 1) := by
          rw [← bigRatSlotsAt_add, show (n + 1 - k.toNat) + k.toNat = n + 1 by omega]
        have hx : ((BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
            BigRatSlotsAt (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) k.toNat) ⋆ P0) mX :=
          fperm% hs1
        rwa [hmrg] at hx
      let mShift := qMatShiftDiag n mCur cPrev
      have hmShiftWf : mShift.Wf := qMatOfFn_wf n n _
      fsteps_straight; rw [hptrPrev]
      refine wp_join_state0 (α := Unit) (fun _ mS =>
        ∃ stS : PoolState, stS.Wf ∧ st.Extends stS ∧
        (FlintPolyCtxPtrs ctx pool arena stS ar8 ⋆
         WithDom (FmpqMatAt stS mCurPtr mShift) dCur ⋆
         WithDom (FmpqMatSlot mNxtPtr n n) dNxt ⋆
         BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
         BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) (cPrev :: csTail) ⋆
         BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt stS mat M ⋆ R) mS)
        (fun _ _ mS ⟨stS, hwfS, hExtS, hmS⟩ => by
          -- Step 2: `fmpq_mat_mul`, `fmpq_mat_trace`, `bi_from_i64`, `neg_inv_k`, `br_mul`, swap
          refine wp_join_state0 (α := Unit) (fun _ mF =>
            ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
            (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ MemDom dCur ⋆ MemDom dNxt ⋆
             BigRatSlotsAt cArr (n + 1) ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
             FmpqMatAt stF mat M ⋆ R) mF)
            (fun _ _ mF ⟨stF, hwfF, hExtF, hmF⟩ => hOom stF dCur dNxt mF hwfF hExtF hSwap hmF)
            (fun Jf hJf => ?_)
          refine wp_call_spec hMatMul ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, stS, ar8, M, mShift, dNxt, dCur, _, hwfS, harWf, hsq.symm,
            by change (FlintPolyCtxPtrs ctx pool arena stS ar8 ⋆
                 WithDom (FmpqMatSlot mNxtPtr M.rows n) dNxt ⋆ FmpqMatAt stS mat M ⋆
                 WithDom (FmpqMatAt stS mCurPtr mShift) dCur ⋆ _) mS
               fperm hmS, ?_⟩
          dsimp only; intro rc1 st1 m1 hrc1 hwf1 hExtS1
          have hExt01 := PoolState.Extends.trans hExtS hExtS1
          constructor
          · intro hrc1Eq hm1; subst hrc1Eq
            fbranch h0 hne0; · exact absurd h0 (by decide)
            let mNext := qMatMul M mShift
            have hmNextWf : mNext.Wf := qMatOfFn_wf n n _
            refine wp_call_spec hMatTrace ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st1, ar8, mNext, dNxt, _, hwf1, harWf, rfl,
              fperm% hm1, ?_⟩
            dsimp only; intro rc2 st2 m2 hrc2 hwf2 hExt12
            have hExt02 := PoolState.Extends.trans hExt01 hExt12
            have hExtS2 := PoolState.Extends.trans hExtS1 hExt12
            constructor
            · intro hrc2Eq hm2; subst hrc2Eq
              fbranch h0' hne0'; · exact absurd h0' (by decide)
              have hm2Ctx := fm_ctxPtrs_unpack
                (fperm% hm2 : (FlintPolyCtxPtrs ctx pool arena st2 ar8 ⋆ _) m2)
              refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, _, hwf2, fperm% hm2Ctx, ?_⟩
              dsimp only; intro kh st3 m3 hwf3 hExt23 hkh hm3
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hExtS3 := PoolState.Extends.trans hExtS2 hExt23
              fbranch hkh0 hkhNz
              · have h1 := fm_withDom_to_memDom_sep
                  (fperm% hm3 : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆ _) m3)
                have h2 := fm_withDom_to_memDom_sep
                  (fperm% h1 : (WithDom (FmpqMatAt st2 mNxtPtr mNext) dNxt ⋆ _) m3)
                have h3 := bigRat_atRat_to_slot_sep
                  (fperm% h2 : (BigRat.AtRat st2 tr (qMatTrace mNext) ⋆ _) m3)
                have h4 := sep_mono (P' := FmpqMatAt st3 mat M)
                  (fun _ h => FmpqMatAt.mono (PoolState.Extends.trans hExt12 hExt23) h)
                  (fperm% h3 : (FmpqMatAt st1 mat M ⋆ _) m3)
                have h5 := hSlotsMerge stS m3 _ (fperm% h4)
                have h6 := fm_ctxPtrs_pack (m := m3) (fperm% h5)
                exact hOom st3 dCur dNxt m3 hwf3 hExt03 hSwap (fperm% h6)
              · rcases hkh with h0'' | hkhDen
                · exact absurd h0'' hkhNz
                have hkToInt : k.toInt = (k.toNat : Int) := by
                  rw [BitVec.toInt_eq_toNat_cond]
                  have hlt63 : 2 * k.toNat < 2 ^ 64 := by omega
                  simp only [hlt63, ↓reduceIte]
                rw [hkToInt] at hkhDen
                obtain ⟨hokN1, hokN2, hmNeg⟩ := bigRat_slot_store (hn := 18446744073709551615#64)
                  (hd := kh) (fperm% hm3 : (BigRat.Slot negInvK ⋆ _) m3)
                have hNegInv := bigRat_ofRat_neg_inv_nat hk2
                have hmNegAt := bigRat_atRat_pack (st := st3) (q := -1 / (k.toNat : Rat))
                  (m := storeMem (storeMem m3 i64 negInvK 18446744073709551615#64)
                    i64 (negInvK + 8#64) kh)
                  (by rw [hNegInv.1]; exact bi_neg_one_denotes st3)
                  (by rw [hNegInv.2]; exact hkhDen) hmNeg
                have hmTr3 := sep_mono (P' := BigRat.AtRat st3 tr (qMatTrace mNext))
                  (fun _ h => BigRat.AtRat.mono hExt23 h)
                  (fperm% hmNegAt : (BigRat.AtRat st2 tr (qMatTrace mNext) ⋆ _)
                      (storeMem (storeMem m3 i64 negInvK 18446744073709551615#64)
                        i64 (negInvK + 8#64) kh))
                have hRemSplit : BigRatSlotsAt cArr (n + 1 - k.toNat) =
                    (BigRatSlotsAt cArr (n - k.toNat) ⋆
                     BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (n - k.toNat)))) := by
                  rw [show n + 1 - k.toNat = (n - k.toNat) + 1 by omega, bigRatSlotsAt_add]
                  simp only [BigRatSlotsAt, sep_emp]
                rw [hRemSplit] at hmTr3
                obtain ⟨hd1, hd2, hd3, hmMulPre⟩ := bigRatBinPre_disjoint
                  (fperm% hmTr3 : (BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (n - k.toNat))) ⋆
                     BigRat.AtRat st3 tr (qMatTrace mNext) ⋆
                     BigRat.AtRat st3 negInvK (-1 / (k.toNat : Rat)) ⋆ _)
                      (storeMem (storeMem m3 i64 negInvK 18446744073709551615#64)
                        i64 (negInvK + 8#64) kh))
                fsteps_straight; refine wp_st_imm hokN1 ?_; fsteps_straight
                refine wp_st hokN2 ?_; fsteps_straight; rw [hptrCur]
                refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
                refine ⟨st3, qMatTrace mNext, -1 / (k.toNat : Rat), _, hwf3,
                  fperm% hmMulPre, ?_⟩
                dsimp only; intro rc4 st4 m4 hrc4 hwf4 hExt34
                have hExt04 := PoolState.Extends.trans hExt03 hExt34
                have hExtS4 := PoolState.Extends.trans hExtS3 hExt34
                have hExt14 :=
                  PoolState.Extends.trans hExt12 (PoolState.Extends.trans hExt23 hExt34)
                have hExt24 := PoolState.Extends.trans hExt23 hExt34
                constructor
                · intro hrc4Eq hm4; subst hrc4Eq
                  have hm4Post := bigRatBinPost_disjoint hd1 hd2 hd3
                    (fperm% hm4 :
                      (BigRatBinPost st4 _ tr negInvK (qMatTrace mNext) (-1 / (k.toNat : Rat))
                        (qMatTrace mNext * (-1 / (k.toNat : Rat))) ⋆ _) m4)
                  have hTrS := hm4Post
                  fsep_apply [bigRat_atRat_to_slot_sep (p := tr),
                    bigRat_atRat_to_slot_sep (p := negInvK)] at hTrS
                  have hMat4 := sep_mono (P' := FmpqMatAt st4 mat M)
                    (fun _ h => FmpqMatAt.mono hExt14 h)
                    (fperm% hTrS : (FmpqMatAt st1 mat M ⋆ _) m4)
                  have hNxt4 := sep_mono (P' := WithDom (FmpqMatAt st4 mNxtPtr mNext) dNxt)
                    (fun _ h => fm_fmpqMatAt_withDom_mono hExt24 h)
                    (fperm% hMat4 : (WithDom (FmpqMatAt st2 mNxtPtr mNext) dNxt ⋆ _) m4)
                  have hCurS := sep_mono (P' := WithDom (FmpqMatSlot mCurPtr n n) dCur)
                    (fun _ h => fm_fmpqMatAt_withDom_to_slot h)
                    (fperm% hNxt4 : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆ _) m4)
                  have hCs4 := sep_mono
                    (P' := BigRatArrayAt st4 (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)))
                      (cPrev :: csTail))
                    (fun _ h => BigRatArrayAt.mono hExtS4 h)
                    (fperm% hCurS :
                      (BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)))
                        (cPrev :: csTail) ⋆ _) m4)
                  have hckEq : qMatTrace mNext * (-1 / (k.toNat : Rat)) =
                      -(qMatTrace mNext) / (k.toNat : Rat) := by grind
                  rw [hckEq] at hCs4
                  have hConsArr : BigRatArrayAt st4 (cArr + BitVec.ofNat 64 (16 * (n - k.toNat)))
                        ((-(qMatTrace mNext) / (k.toNat : Rat)) :: cPrev :: csTail) =
                      (BigRat.AtRat st4 (cArr + BitVec.ofNat 64 (16 * (n - k.toNat)))
                        (-(qMatTrace mNext) / (k.toNat : Rat)) ⋆
                       BigRatArrayAt st4 (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)))
                         (cPrev :: csTail)) := by
                    unfold BigRatArrayAt
                    have hptr1 : cArr + BitVec.ofNat 64 (16 * (n - k.toNat)) + 16#64 =
                        cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) := by
                      change cArr + BitVec.ofNat 64 (16 * (n - k.toNat)) + BitVec.ofNat 64 16 = _
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
                    rw [hptr1]; rfl
                  have hPackArr : (BigRatArrayAt st4 (cArr + BitVec.ofNat 64 (16 * (n - k.toNat)))
                        ((-(qMatTrace mNext) / (k.toNat : Rat)) :: cPrev :: csTail) ⋆
                      (FlintPolyCtxPtrs ctx pool arena st4 ar8 ⋆
                       WithDom (FmpqMatAt st4 mNxtPtr mNext) dNxt ⋆
                       WithDom (FmpqMatSlot mCurPtr n n) dCur ⋆
                       BigRatSlotsAt cArr (n - k.toNat) ⋆
                       BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt st4 mat M ⋆ R)) m4 := by
                    have hctx4 := fm_ctxPtrs_pack (m := m4) (fperm% hCs4)
                    rw [hConsArr]; fperm hctx4
                  have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  fguard; fsteps_straight
                  refine hBackOuter mNxtPtr mCurPtr (k + 1#64) m4 (by omega)
                    ⟨st4, mNext, (-(qMatTrace mNext) / (k.toNat : Rat)) :: cPrev :: csTail,
                     dNxt, dCur, hwf4, hExt04, by omega, by omega, hmNextWf, rfl, rfl,
                     by simp [hk1, hcsLen], ?_,
                     hSwap.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
                     ?_⟩
                  · rw [hk1, show n + 1 - (k.toNat + 1) = n - k.toNat by omega]
                    rw [← hLoopInv, show n + 1 - k.toNat = (n - k.toNat) + 1 by omega]
                    conv => rhs; unfold charpolyLoop
                    simp only [show n - (n - k.toNat) = k.toNat by omega, List.headD_cons]; rfl
                  · rw [hk1, show n + 1 - (k.toNat + 1) = n - k.toNat by omega]
                    fperm hPackArr
                · intro hrc4Eq hm4; subst hrc4Eq
                  have hm4Fail := bigRatBinFail_disjoint hd1 hd2 hd3
                    (fperm% hm4 :
                      (BigRatBinFail st4 _ tr negInvK (qMatTrace mNext) (-1 / (k.toNat : Rat)) ⋆
                        _) m4)
                  have h1 := fm_withDom_to_memDom_sep
                    (fperm% hm4Fail : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆
                      _) m4)
                  have h2 := fm_withDom_to_memDom_sep
                    (fperm% h1 : (WithDom (FmpqMatAt st2 mNxtPtr mNext) dNxt ⋆ _) m4)
                  have h3 := bigRat_atRat_to_slot_sep
                    (fperm% h2 : (BigRat.AtRat st4 tr (qMatTrace mNext) ⋆ _) m4)
                  have h4 := bigRat_atRat_to_slot_sep
                    (fperm% h3 : (BigRat.AtRat st4 negInvK (-1 / (k.toNat : Rat)) ⋆ _) m4)
                  have h5 := sep_mono (P' := FmpqMatAt st4 mat M)
                    (fun _ h => FmpqMatAt.mono hExt14 h)
                    (fperm% h4 : (FmpqMatAt st1 mat M ⋆ _) m4)
                  have h6 : (BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
                      (BiPool.At pool st4 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                       FlintArenaAt arena ar8 ⋆ MemDom dCur ⋆ MemDom dNxt ⋆
                       BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)))
                         (cPrev :: csTail) ⋆
                       BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt st4 mat M ⋆ R)) m4 := by
                    rw [hRemSplit]; fperm h5
                  have h7 := hSlotsMerge stS m4 _ (fperm% h6)
                  have h8 := fm_ctxPtrs_pack (m := m4) (fperm% h7)
                  fbranch h0'' hne0''
                  · exact hOom st4 dCur dNxt m4 hwf4 hExt04 hSwap (fperm% h8)
                  · exact absurd rfl hne0''
            · intro hrc2Eq hm2; subst hrc2Eq
              have h1 := fm_withDom_to_memDom_sep
                (fperm% hm2 : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆ _) m2)
              have h2 := fm_withDom_to_memDom_sep
                (fperm% h1 : (WithDom (FmpqMatAt st2 mNxtPtr mNext) dNxt ⋆ _) m2)
              have h3 := sep_mono (P' := FmpqMatAt st2 mat M)
                (fun _ h => FmpqMatAt.mono hExt12 h)
                (fperm% h2 : (FmpqMatAt st1 mat M ⋆ _) m2)
              have h4 := hSlotsMerge stS m2 _ (fperm% h3)
              fbranch h0' hne0'
              · exact hJf () m2 ⟨st2, hwf2, hExt02, fperm% h4⟩
              · exact absurd rfl hne0'
          · intro hrc1Eq hm1; subst hrc1Eq
            have h1 := fm_withDom_to_memDom_sep
              (fperm% hm1 : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆ _) m1)
            have h2 := fm_withDom_to_memDom_sep
              (fperm% h1 : (WithDom (FmpqMatSlot mNxtPtr M.rows mShift.cols) dNxt ⋆ _) m1)
            have h3 := hSlotsMerge stS m1 _ (fperm% h2)
            fbranch h0 hne0
            · exact hJf () m1 ⟨st1, hwf1, hExt01, fperm% h3⟩
            · exact absurd rfl hne0)
        (fun Jdiag hJdiag => ?_)
      -- Step 1: check `ck_prev->num != BI_ZERO` and optionally shift diagonal
      rw [hArrSplit] at hmk
      obtain ⟨cn, cd, hdcn, _, hmCP⟩ := bigRat_atRat_unpack
        (fperm% hmk :
          (BigRat.AtRat stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) cPrev ⋆ _) mk)
      have hldCN : loadVal mk i64 (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) = some cn :=
        loadVal_cell64 (fperm% hmCP)
      fsteps_straight; refine wp_ld hldCN ?_; fsteps_straight
      fbranch hcnNz hcn0
      · have hmkCtx := fm_ctxPtrs_unpack
          (fperm% hmk : (FlintPolyCtxPtrs ctx pool arena stK ar8 ⋆ _) mk)
        refine fmpq_mat_charpoly_diag_wp hBrAdd (st := stK) (savedTop := savedTop) (n := n)
          (mCur := mCur) (qPrev := cPrev) (dCur := dCur)
          (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar8 ⋆
            WithDom (FmpqMatSlot mNxtPtr n n) dNxt ⋆
            BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
            BigRatArrayAt stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64) csTail ⋆
            BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt stK mat M ⋆ R)
          hwfK (PoolState.Extends.refl stK) hnLe hmCurR hmCurC
          (fun stF mF hwfF hExtKF hmF => by
            have hExt0F := PoolState.Extends.trans hExtK hExtKF
            have h1 := fm_withDom_to_memDom_sep
              (fperm% hmF : (WithDom (FmpqMatSlot mCurPtr n n) dCur ⋆ _) mF)
            have h2 := fm_withDom_to_memDom_sep
              (fperm% h1 : (WithDom (FmpqMatSlot mNxtPtr n n) dNxt ⋆ _) mF)
            have h3 := bigRat_atRat_to_slot_sep (fperm% h2 :
                (BigRat.AtRat stF (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) cPrev ⋆ _) mF)
            have h4 := bigRatArrayAt_to_slotsAt_sep (fperm% h3 :
                (BigRatArrayAt stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64)
                  csTail ⋆ _) mF)
            have h5 : (BigRatSlotsAt cArr (n + 1) ⋆
                (BiPool.At pool stF ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 FlintArenaAt arena ar8 ⋆ MemDom dCur ⋆ MemDom dNxt ⋆
                 BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt stK mat M ⋆ R)) mF := by
              have hlenT : csTail.length = k.toNat - 1 := by simp at hcsLen; omega
              rw [hlenT] at h4
              have hsp : BigRatSlotsAt cArr (n + 1) =
                  (BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
                   BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) ⋆
                   BigRatSlotsAt (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64)
                     (k.toNat - 1)) := by
                have hsum : n + 1 = (n + 1 - k.toNat) + (1 + (k.toNat - 1)) := by omega
                conv =>
                  lhs; rw [hsum, bigRatSlotsAt_add]
                  arg 2; rw [bigRatSlotsAt_add]
                  simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
                simp only [sep_assoc]
              rw [hsp]; fperm h4
            have h6 := sep_mono (P' := FmpqMatAt stF mat M)
              (fun _ h => FmpqMatAt.mono hExtKF h)
              (fperm% h5 : (FmpqMatAt stK mat M ⋆ _) mF)
            have h7 := fm_ctxPtrs_pack (m := mF) (fperm% h6)
            exact hOom stF dCur dNxt mF hwfF hExt0F hSwap (fperm% h7))
          (fun stS mS hwfS hExtKS hmS => by
            have hExt0S := PoolState.Extends.trans hExtK hExtKS
            have h1 := sep_mono
              (P' := BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64)
                csTail)
              (fun _ h => BigRatArrayAt.mono hExtKS h)
              (fperm% hmS :
                (BigRatArrayAt stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64)
                  csTail ⋆ _) mS)
            have h2 := sep_mono (P' := FmpqMatAt stS mat M)
              (fun _ h => FmpqMatAt.mono hExtKS h)
              (fperm% h1 : (FmpqMatAt stK mat M ⋆ _) mS)
            have h3 := fm_ctxPtrs_pack (m := mS) (fperm% h2)
            have hArrS : BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)))
                  (cPrev :: csTail) =
                (BigRat.AtRat stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) cPrev ⋆
                 BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64)
                   csTail) := rfl
            refine hJdiag () mS ⟨stS, hwfS, hExt0S, ?_⟩
            rw [hArrS]; fperm h3) (fperm% hmkCtx)
      · have hc0 : cPrev = 0 := (bigRat_ofRat_num_eq_zero_iff cPrev).mp
          ((BigInt.Denotes.eq_one_iff hdcn).mp hcn0)
        have hmEq : mShift = mCur := by
          dsimp only [mShift]; rw [hc0]; exact qMatShiftDiag_zero hmCurWf hmCurR hmCurC
        rw [← hArrSplit] at hmk
        exact hJdiag () mk ⟨stK, hwfK, hExtK, by rw [hmEq]; exact hmk⟩
    · rw [hnNat] at hkGtN
      have hkEnd : k.toNat = n + 1 := by omega
      rw [hkEnd] at hcsLen
      rw [hkEnd, Nat.sub_self] at hLoopInv hmk
      simp only [charpolyLoop, BigRatSlotsAt, Nat.mul_zero, BitVec.add_zero] at hLoopInv hmk
      have h1 := fm_withDom_to_memDom_sep
        (fperm% hmk : (WithDom (FmpqMatAt stK mCurPtr mCur) dCur ⋆ _) mk)
      have h2 := fm_withDom_to_memDom_sep
        (fperm% h1 : (WithDom (FmpqMatSlot mNxtPtr n n) dNxt ⋆ _) mk)
      exact hAfter stK cs dCur dNxt mk hwfK hExtK hcsLen hLoopInv hSwap (fperm% h2)
  · fsteps_straight
    refine hJ mCur0 mNxt0 2#64 m0 ⟨st, M, [-qMatTrace M, 1], dM0, dN0, hwf,
      PoolState.Extends.refl st, by decide, by show 2 ≤ n + 1; omega, hMwf, rfl, hsq.symm,
      rfl, by simp [n], Or.inl ⟨rfl, rfl⟩, ?_⟩
    show (FlintPolyCtxPtrs ctx pool arena st ar8 ⋆ WithDom (FmpqMatAt st mCur0 M) dM0 ⋆
      WithDom (FmpqMatSlot mNxt0 n n) dN0 ⋆ BigRatSlotsAt cArr (n + 1 - 2) ⋆
      BigRatArrayAt st (cArr + BitVec.ofNat 64 (16 * (n + 1 - 2))) [-qMatTrace M, 1] ⋆
      BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt st mat M ⋆ R) m0
    rw [show n + 1 - 2 = n - 1 by omega]; exact hm0

/-! ## 5. Modular LCM Loop WP Helper (`i = 0..n`) -/

noncomputable abbrev FmpqMatCharpolyBase.charpolyLcmExpr
    (pool arena savedTop cArr : BitVec 64) (n : Nat)
    (eAfter : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p_56 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ule i64 Ty.bool rfl)
      (Arg.var p_56.snd.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p_57 =>
    Expr.jnz (Arg.var p_57.fst)
      (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_56.snd.fst, Arg.imm 16, ())) fun p =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cArr, Arg.var p.fst, ())) fun p =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 8, ())) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.group (sig := [[i64]]) (fun _Js_1 => Blocks.cons (fun p =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_56.snd.fst, Arg.imm 1, ())) fun p_58 =>
        Expr.jump Js.fst (Arg.var p.fst, Arg.var p_58.fst, ())) Blocks.nil) fun Js_1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
        (Arg.var ld, Arg.imm 3, ())) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_gcd"
          (Arg.var pool, Arg.var p_56.fst, Arg.var ld, ()) fun p =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var p.fst, Arg.imm 0, ())) fun p_58 =>
        Expr.jnz (Arg.var p_58.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
           Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
             (Expr.ret (Arg.imm 0, ())))
          (Expr.group (sig := [[i64]]) (fun _Js_2 => Blocks.cons (fun p =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var p.fst, Arg.imm 0, ())) fun p_59 =>
            Expr.jnz (Arg.var p_59.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
               Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
                 (Expr.ret (Arg.imm 0, ())))
              (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                (Arg.var pool, Arg.var p.fst, Arg.var ld, ()) fun p =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var p.fst, Arg.imm 0, ())) fun p_60 =>
              Expr.jnz (Arg.var p_60.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
                 Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
                   (Expr.ret (Arg.imm 0, ())))
                (Expr.jump Js_1.fst (Arg.var p.fst, ())))) Blocks.nil) fun Js_2 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p.fst, Arg.imm 3, ())) fun p_59 =>
          Expr.jnz (Arg.var p_59.fst) (Expr.jump Js_2.fst (Arg.var p_56.fst, ()))
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
              (Arg.var pool, Arg.var p_56.fst, Arg.var p.fst, Arg.imm 0, ()) fun p =>
            Expr.jump Js_2.fst (Arg.var p.fst, ()))))
        (Expr.jump Js_1.fst (Arg.var p_56.fst, ())))
      (eAfter p_56.fst)) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 3, Arg.imm 0, ())

theorem FmpqMatCharpolyBase.fmpq_mat_charpoly_lcm_loop_wp {Γ : Env}
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    {pool arena savedTop cArr : BitVec 64} {st : PoolState} {n : Nat} {cs : List Rat}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {eAfter : Val i64 → Expr Val Cont [i64]}
    (hwf : st.Wf) (hnLe : n ≤ 0x00FFFFFF) (hcsLen : cs.length = n + 1)
    (hOom : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (BiPool.At pool stF ⋆ BigRatArrayAt stF cArr cs ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF)
    (hAfter : ∀ (stF : PoolState) (lcmD : Val i64) (d : Nat) (mF : Mem 64),
      stF.Wf → st.Extends stF → 0 < d → BigInt.Denotes stF lcmD (d : Int) →
      (∀ j, j < n + 1 → (cs.getD j 0).den ∣ d) →
      (BiPool.At pool stF ⋆ BigRatArrayAt stF cArr cs ⋆ R) mF → wp Γ Q X (eAfter lcmD) mF)
    (hm0 : (BiPool.At pool st ⋆ BigRatArrayAt st cArr cs ⋆ R) m0) :
    wp Γ Q X (charpolyLcmExpr pool arena savedTop cArr n eAfter) m0 := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fwhile_vars (μ := fun _ i => n + 1 - i.toNat)
    (inv := fun lcmD i mi =>
      ∃ (stI : PoolState) (d : Nat),
        stI.Wf ∧ st.Extends stI ∧ i.toNat ≤ n + 1 ∧ 0 < d ∧
        BigInt.Denotes stI lcmD (d : Int) ∧
        (∀ j, j < i.toNat → (cs.getD j 0).den ∣ d) ∧
        (BiPool.At pool stI ⋆ BigRatArrayAt stI cArr cs ⋆ R) mi)
  · rintro ⟨stI, d, hwfI, hExtI, hile, hdPos, hdlcm, hdvdI, hmi⟩
    fbranch hiLeN hiGtN
    · rw [hnNat] at hiLeN
      have hiLen : i.toNat < cs.length := by omega
      have hFoc := bigRatArrayAt_focus (i := i.toNat) hiLen
        (fperm% hmi : (BigRatArrayAt stI cArr cs ⋆ _) mi)
      obtain ⟨_, di, _, hddi, hmCD⟩ := bigRat_atRat_unpack hFoc
      have hldDi : loadVal mi i64 (cArr + i * (16 : BitVec 64) + 8#64) = some di := by
        change loadVal mi i64 (cArr + i * 16#64 + 8#64) = some di
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCD)
      let qi := cs[i.toNat]'hiLen
      have hqiGet : cs.getD i.toNat 0 = qi := list_getD_lt hiLen
      have hdiPos : 0 < qi.den := Nat.pos_of_ne_zero qi.den_nz
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      fsteps_straight; refine wp_ld hldDi ?_; fsteps_straight
      fjoin_vars (inv := fun lcmN mN =>
        ∃ (stN : PoolState) (dN : Nat),
          stN.Wf ∧ st.Extends stN ∧ 0 < dN ∧ BigInt.Denotes stN lcmN (dN : Int) ∧
          (∀ j, j < i.toNat + 1 → (cs.getD j 0).den ∣ dN) ∧
          (BiPool.At pool stN ⋆ BigRatArrayAt stN cArr cs ⋆ R) mN)
      · rintro ⟨stN, dN, hwfN, hExtN, hdNPos, hdlcmN, hdvdN, hmN⟩
        fsteps_straight
        refine hBack lcmN (i + 1#64) mN (by omega)
          ⟨stN, dN, hwfN, hExtN, by omega, hdNPos, hdlcmN, by rw [hi1]; exact hdvdN, hmN⟩
      · fsteps_straight; fbranch hdiNe1 hdiEq1
        · refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
          refine ⟨stI, (d : Int), (qi.den : Int), _, hwfI, hdlcm, hddi,
            fperm% hmi, ?_⟩
          dsimp only; intro g st1 m1 hwf1 hExtI1 hg hm1
          have hExt01 := PoolState.Extends.trans hExtI hExtI1
          have hm1Arr := sep_mono (P' := BigRatArrayAt st1 cArr cs)
            (fun _ h => BigRatArrayAt.mono hExtI1 h)
            (fperm% hm1 : (BigRatArrayAt stI cArr cs ⋆ _) m1)
          fbranch hg0 hgNz
          · exact hOom st1 m1 hwf1 hExt01 (fperm% hm1Arr)
          · rcases hg with h0 | hgDen
            · exact absurd h0 hgNz
            simp only [Int.natAbs_natCast] at hgDen
            have hgPos : 0 < Nat.gcd d qi.den := Nat.gcd_pos_of_pos_left qi.den hdPos
            have hdlcm1 := BigInt.Denotes.mono hExtI1 hdlcm
            have hddi1 := BigInt.Denotes.mono hExtI1 hddi
            fjoin_vars (inv := fun qh mq =>
              ∃ stQ : PoolState, stQ.Wf ∧ st.Extends stQ ∧ st1.Extends stQ ∧
              (qh = 0#64 ∨ BigInt.Denotes stQ qh ((d / Nat.gcd d qi.den : Nat) : Int)) ∧
              (BiPool.At pool stQ ⋆ BigRatArrayAt stQ cArr cs ⋆ R) mq)
            · rintro ⟨stQ, hwfQ, hExt0Q, hExt1Q, hqRes, hmq⟩
              fbranch hq0 hqNz
              · exact hOom stQ mq hwfQ hExt0Q hmq
              · rcases hqRes with h0 | hqDen
                · exact absurd h0 hqNz
                refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                refine ⟨stQ, ((d / Nat.gcd d qi.den : Nat) : Int), (qi.den : Int), _, hwfQ,
                  hqDen, BigInt.Denotes.mono hExt1Q hddi1, fperm% hmq, ?_⟩
                dsimp only; intro lcm2 st2 m2 hwf2 hExtQ2 hlcm2 hm2
                have hExt02 := PoolState.Extends.trans hExt0Q hExtQ2
                have hm2Arr := sep_mono (P' := BigRatArrayAt st2 cArr cs)
                  (fun _ h => BigRatArrayAt.mono hExtQ2 h)
                  (fperm% hm2 : (BigRatArrayAt stQ cArr cs ⋆ _) m2)
                fbranch hl0 hlNz
                · exact hOom st2 m2 hwf2 hExt02 (fperm% hm2Arr)
                · rcases hlcm2 with h0 | hlDen
                  · exact absurd h0 hlNz
                  obtain ⟨hposN, hdDvd, hdiDvd⟩ := nat_lcm_step hdPos hdiPos
                  refine hJ lcm2 m2 ⟨st2, (d / Nat.gcd d qi.den) * qi.den, hwf2, hExt02,
                    hposN, by simpa using hlDen, fun j hj => ?_, fperm% hm2Arr⟩
                  by_cases hji : j = i.toNat
                  · subst hji; rw [hqiGet]; exact hdiDvd
                  · exact Nat.dvd_trans (hdvdI j (by omega)) hdDvd
            · fbranch hg1 hgNe1
              · have hgEq1 : Nat.gcd d qi.den = 1 := by
                  have := (BigInt.Denotes.eq_three_iff hgDen).mp hg1; omega
                exact hJ lcmD m1 ⟨st1, hwf1, hExt01, PoolState.Extends.refl st1,
                  Or.inr (by rw [hgEq1, Nat.div_one]; exact hdlcm1), fperm% hm1Arr⟩
              · refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, (d : Int), (Nat.gcd d qi.den : Int), 0#64, _, hwf1, hdlcm1, hgDen,
                  by simp only [optCell64, show ((0 : BitVec 64) =
                    0#64) ↔ True from iff_true_intro rfl,
                       ↓reduceIte, sep_emp]
                     fperm hm1Arr, ?_⟩
                dsimp only; intro qh rh stQ mQ hwfQ hExt1Q hqRes hmQ
                simp only [optCell64, show ((0 : BitVec 64) = 0#64) ↔ True from iff_true_intro rfl,
                  ↓reduceIte, sep_emp] at hmQ
                have hExt0Q := PoolState.Extends.trans hExt01 hExt1Q
                have hmQArr := sep_mono (P' := BigRatArrayAt stQ cArr cs)
                  (fun _ h => BigRatArrayAt.mono hExt1Q h)
                  (fperm% hmQ : (BigRatArrayAt st1 cArr cs ⋆ _) mQ)
                refine hJ qh mQ ⟨stQ, hwfQ, hExt0Q, hExt1Q, ?_, fperm% hmQArr⟩
                rcases hqRes with rfl | ⟨_, hqd, _⟩
                · exact Or.inl rfl
                · exact Or.inr hqd
        · have hdi1 : qi.den = 1 := by
            have h1 := (BigInt.Denotes.eq_three_iff hddi).mp hdiEq1
            change (qi.den : Int) = 1 at h1; omega
          refine hJ lcmD mi ⟨stI, d, hwfI, hExtI, hdPos, hdlcm, fun j hj => ?_, hmi⟩
          by_cases hji : j = i.toNat
          · subst hji; rw [hqiGet, hdi1]; exact Nat.one_dvd d
          · exact hdvdI j (by omega)
    · rw [hnNat] at hiGtN
      have hiEnd : i.toNat = n + 1 := by omega
      rw [hiEnd] at hdvdI
      exact hAfter stI lcmD d mi hwfI hExtI hdPos hdlcm hdvdI hmi
  · fsteps_straight
    exact hJ 3#64 0#64 m0 ⟨st, 1, hwf, PoolState.Extends.refl st, Nat.zero_le _, Nat.zero_lt_one,
      BigInt.Denotes.one st, fun j hj => by simp at hj, hm0⟩

end

end LeanQbe.T.Examples.Flint.Proofs
