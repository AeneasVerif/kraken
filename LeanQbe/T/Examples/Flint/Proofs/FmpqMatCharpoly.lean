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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Exact Faddeev-LeVerrier Characteristic Polynomial WP Proof (`Flint/Proofs/FmpqMatCharpoly.lean`)

`Γ`-parametric FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for
`fmpq_mat_charpoly` (`fmpqMatCharpolySpec`): computes `charpoly M` (`= det(xI - M)` by
`MatrixCharpolyMath.charpoly_isCharpoly`) via branch-free Faddeev-LeVerrier over `BigRat`, clears
denominators by exact LCM, canonicalizes via `fmpq_mat_poly_canonicalise`, and releases all `7`
scratch arena regions back to `saved_top`.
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

private theorem charpoly_zero_rows {M : FmpqMat} (h0 : M.rows = 0) : charpoly M = [1] := by
  unfold charpoly; rw [h0]
  rfl

private theorem charpoly_pos_rows {M : FmpqMat} (hpos : 0 < M.rows) :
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

private theorem rat_clear_den_eq {q : Rat} {d : Nat} (hd : 0 < d) (hdvd : q.den ∣ d) :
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

private theorem list_map_clear_den_eq {zs : List Int} {cs : List Rat} {d : Nat}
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
private theorem fmpq_mat_charpoly_release7 {arena : BitVec 64}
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
  have m12 := memDom_merge (by framecalc using hm :
    (MemDom (inRange p1 d1) ⋆ MemDom (inRange p2 d2) ⋆ _) m)
  have m123 := memDom_merge (by framecalc using m12 :
    (MemDom _ ⋆ MemDom (inRange p3 d3) ⋆ _) m)
  have m1234 := memDom_merge (by framecalc using m123 :
    (MemDom _ ⋆ MemDom (inRange p4 d4) ⋆ _) m)
  have m12345 := memDom_merge (by framecalc using m1234 :
    (MemDom _ ⋆ MemDom (inRange p5 d5) ⋆ _) m)
  have m123456 := memDom_merge (by framecalc using m12345 :
    (MemDom _ ⋆ MemDom (inRange p6 d6) ⋆ _) m)
  have mAll := memDom_merge (by framecalc using m123456 :
    (MemDom _ ⋆ MemDom (inRange p7 d7) ⋆ _) m)
  have hsub : ar8.top - ar1.top = d1 + d2 + d3 + d4 + d5 + d6 + d7 := by omega
  have hcapLt : ar1.top + (d1 + d2 + d3 + d4 + d5 + d6 + d7) < 2 ^ 58 := by
    have := hwf8.1; have := hwf8.2.1; omega
  refine arena_release_frame (ar0 := ar1) hwf8 hbuf8 hcap8 (by omega) ?_
    (by framecalc using mAll)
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
private theorem fmpq_mat_charpoly_release7_mats {arena : BitVec 64}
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
  have m12 := memDom_merge (by framecalc using hm : (MemDom dCur ⋆ MemDom dNxt ⋆ _) m)
  have m123 := memDom_merge (by framecalc using m12 :
    (MemDom _ ⋆ MemDom (inRange cArr (16 * (n + 1))) ⋆ _) m)
  have m1234 := memDom_merge (by framecalc using m123 :
    (MemDom _ ⋆ MemDom (inRange tr 16) ⋆ _) m)
  have mAll := memDom_merge (by framecalc using m1234 :
    (MemDom _ ⋆ MemDom (inRange negInvK 16) ⋆ _) m)
  have hsub : ar8.top - ar1.top = 24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1) + 16 + 16 :=
    by
    omega
  have hcapLt : ar1.top + (24 + 24 + 16 * (n * n) + 16 * (n * n) + 16 * (n + 1) + 16 + 16) < 2 ^ 58
    := by
    have := hwf8.1; have := hwf8.2.1; omega
  refine arena_release_frame (ar0 := ar1) hwf8 hbuf8 hcap8 (by omega) ?_
    (by framecalc using mAll)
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
    (by framecalc using hm0 : (WithDom (FmpqMatAt st0 mCurPtr mCur) dCur ⋆ _) m0)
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
      have hldE : loadVal mi i64 mCurPtr = some ePtr := loadVal_cell64 (by framecalc using hmi)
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
        (by framecalc using hmi : (BigRatArrayAt stI ePtr mVals ⋆ _) mi)
      let qD := mVals[i.toNat * n + i.toNat]'hidxLt
      obtain ⟨hneDC, hmAddPre⟩ := bigRatBinPre_inplace_l
        (by framecalc using hmFoc :
          (BigRat.AtRat stI (ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat))) qD ⋆
           BigRat.AtRat stI ckPrev qPrev ⋆ _) mi)
      wp_unfold; refine ⟨ePtr, hldE, ?_⟩; rw [hptrD]
      refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨stI, qD, qPrev, _, hwfI, by framecalc using hmAddPre, ?_⟩
      dsimp only; intro rc st1 m1 hrc hwf1 hExtI1
      have hExt01 := PoolState.Extends.trans hExtI hExtI1
      constructor
      · intro hrc1 hm1; subst hrc1
        have hmPost := bigRatBinPost_inplace_l hneDC
          (by framecalc using hm1 :
            (BigRatBinPost st1 _ _ ckPrev qD qPrev (qD + qPrev) ⋆ _) m1)
        have s1 := sep_mono (P' := BigRatArrayAt st1 ePtr (mVals.take (i.toNat * n + i.toNat)))
          (fun _ h => BigRatArrayAt.mono hExtI1 h)
          (by framecalc using hmPost :
            (BigRatArrayAt stI ePtr (mVals.take (i.toNat * n + i.toNat)) ⋆ _) m1)
        have s2 := sep_mono
          (P' := BigRatArrayAt st1 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat + 1)))
            (mVals.drop (i.toNat * n + i.toNat + 1)))
          (fun _ h => BigRatArrayAt.mono hExtI1 h)
          (by framecalc using s1 :
            (BigRatArrayAt stI (ePtr + BitVec.ofNat 64 (16 * (i.toNat * n + i.toNat + 1)))
              (mVals.drop (i.toNat * n + i.toNat + 1)) ⋆ _) m1)
        have hmUnf := bigRatArrayAt_unfocus (xs := mVals) (m := m1)
          (i := i.toNat * n + i.toNat) (q' := qD + qPrev)
          (R := BiPool.At pool st1 ⋆ cell64 mCurPtr ePtr ⋆
            cell64 (mCurPtr + 8#64) (BitVec.ofNat 64 n) ⋆
            cell64 (mCurPtr + 16#64) (BitVec.ofNat 64 n) ⋆
            BigRat.AtRat st1 ckPrev qPrev ⋆ R) hidxLt (by framecalc using s2)
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        fbranch h0 hne0
        · exact absurd h0 (by decide)
        wp_unfold
        refine hBack (i + 1#64) m1 (by omega)
          ⟨st1, mVals.set (i.toNat * n + i.toNat) (qD + qPrev), hwf1, hExt01, by omega,
           by simp [hlenI], ?_, by framecalc using hmUnf⟩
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
          (by framecalc using hm1 : (BigRatBinFail st1 _ _ ckPrev qD qPrev ⋆ _) m1)
        have hS1 := bigRatArrayAt_to_slotsAt_sep
          (by framecalc using hmFail :
            (BigRatArrayAt stI ePtr (mVals.take (i.toNat * n + i.toNat)) ⋆ _) m1)
        have hS2 := bigRatArrayAt_to_slotsAt_sep
          (by framecalc using hS1 :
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
          rw [hSlotEq]; framecalc using hS2
        have hmMatSlot := fm_fmpqMatSlot_withDom_pack (p := mCurPtr) (ePtr := ePtr) (r := n)
          (c := n) (D := dCur) (m := m1) hltM hDCur (by framecalc using hmSlotAll)
        fbranch h0' hne0'
        · exact hFail st1 m1 hwf1 hExt01 (by framecalc using hmMatSlot)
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
            framecalc using hmi)
      wp_unfold; exact hDone stI mi hwfI hExtI (by framecalc using hmPack)
  · wp_unfold
    refine hJ 0#64 m0 ⟨st0, mCur.entries, hwf0, hExt0, Nat.zero_le _, hMwf, ?_,
      by framecalc using hmUnp⟩
    intro r c hr hc
    have hMwf0 : mCur.Wf := by unfold FmpqMat.Wf; rw [hrEq, hcEq]; exact hMwf
    have hget := fm_qMat_get_eq_getElem hMwf0 (by rw [hrEq]; exact hr) (by rw [hcEq]; exact hc)
    rw [hget, list_getD_lt (by rw [hMwf]; exact fm_row_col_lt hr hc)]
    simp [hcEq, Rat.add_zero]

/-! ## 4. Modular Faddeev-LeVerrier Loop WP Helper (`k = 2..n`) -/

private abbrev charpolyFlLoopExpr (ctx pool arena savedTop mat mCur0 mNxt0 cArr tr negInvK : BitVec
  64)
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

private theorem fmpq_mat_charpoly_fl_loop_wp {Γ : Env}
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
        have hs1 := bigRatArrayAt_to_slotsAt_sep
          (by framecalc using hmX :
            (BigRatArrayAt stX (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) (cPrev :: csTail) ⋆
              _) mX)
        rw [hcsLen] at hs1
        have hmrg : (BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
            BigRatSlotsAt (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) k.toNat) =
            BigRatSlotsAt cArr (n + 1) := by
          rw [← bigRatSlotsAt_add, show (n + 1 - k.toNat) + k.toNat = n + 1 by omega]
        have hx : ((BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
            BigRatSlotsAt (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) k.toNat) ⋆ P0) mX := by
          framecalc using hs1
        rwa [hmrg] at hx
      let mShift := qMatShiftDiag n mCur cPrev
      have hmShiftWf : mShift.Wf := qMatOfFn_wf n n _
      wp_unfold; rw [hptrPrev]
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
               framecalc using hmS, ?_⟩
          dsimp only; intro rc1 st1 m1 hrc1 hwf1 hExtS1
          have hExt01 := PoolState.Extends.trans hExtS hExtS1
          constructor
          · intro hrc1Eq hm1; subst hrc1Eq
            fbranch h0 hne0
            · exact absurd h0 (by decide)
            let mNext := qMatMul M mShift
            have hmNextWf : mNext.Wf := qMatOfFn_wf n n _
            refine wp_call_spec hMatTrace ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st1, ar8, mNext, dNxt, _, hwf1, harWf, rfl,
              by framecalc using hm1, ?_⟩
            dsimp only; intro rc2 st2 m2 hrc2 hwf2 hExt12
            have hExt02 := PoolState.Extends.trans hExt01 hExt12
            have hExtS2 := PoolState.Extends.trans hExtS1 hExt12
            constructor
            · intro hrc2Eq hm2; subst hrc2Eq
              fbranch h0' hne0'
              · exact absurd h0' (by decide)
              have hm2Ctx := fm_ctxPtrs_unpack
                (by framecalc using hm2 : (FlintPolyCtxPtrs ctx pool arena st2 ar8 ⋆ _) m2)
              refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, _, hwf2, by framecalc using hm2Ctx, ?_⟩
              dsimp only; intro kh st3 m3 hwf3 hExt23 hkh hm3
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hExtS3 := PoolState.Extends.trans hExtS2 hExt23
              fbranch hkh0 hkhNz
              · have h1 := fm_withDom_to_memDom_sep
                  (by framecalc using hm3 : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆ _) m3)
                have h2 := fm_withDom_to_memDom_sep
                  (by framecalc using h1 : (WithDom (FmpqMatAt st2 mNxtPtr mNext) dNxt ⋆ _) m3)
                have h3 := bigRat_atRat_to_slot_sep
                  (by framecalc using h2 : (BigRat.AtRat st2 tr (qMatTrace mNext) ⋆ _) m3)
                have h4 := sep_mono (P' := FmpqMatAt st3 mat M)
                  (fun _ h => FmpqMatAt.mono (PoolState.Extends.trans hExt12 hExt23) h)
                  (by framecalc using h3 : (FmpqMatAt st1 mat M ⋆ _) m3)
                have h5 := hSlotsMerge stS m3 _ (by framecalc using h4)
                have h6 := fm_ctxPtrs_pack (m := m3) (by framecalc using h5)
                exact hOom st3 dCur dNxt m3 hwf3 hExt03 hSwap (by framecalc using h6)
              · rcases hkh with h0'' | hkhDen
                · exact absurd h0'' hkhNz
                have hkToInt : k.toInt = (k.toNat : Int) := by
                  rw [BitVec.toInt_eq_toNat_cond]
                  have hlt63 : 2 * k.toNat < 2 ^ 64 := by omega
                  simp only [hlt63, ↓reduceIte]
                rw [hkToInt] at hkhDen
                obtain ⟨hokN1, hokN2, hmNeg⟩ := bigRat_slot_store (hn := 18446744073709551615#64)
                  (hd := kh) (by framecalc using hm3 : (BigRat.Slot negInvK ⋆ _) m3)
                have hNegInv := bigRat_ofRat_neg_inv_nat hk2
                have hmNegAt := bigRat_atRat_pack (st := st3) (q := -1 / (k.toNat : Rat))
                  (m := storeMem (storeMem m3 i64 negInvK 18446744073709551615#64)
                    i64 (negInvK + 8#64) kh)
                  (by rw [hNegInv.1]; exact bi_neg_one_denotes st3)
                  (by rw [hNegInv.2]; exact hkhDen) hmNeg
                have hmTr3 := sep_mono (P' := BigRat.AtRat st3 tr (qMatTrace mNext))
                  (fun _ h => BigRat.AtRat.mono hExt23 h)
                  (by framecalc using hmNegAt :
                    (BigRat.AtRat st2 tr (qMatTrace mNext) ⋆ _)
                      (storeMem (storeMem m3 i64 negInvK 18446744073709551615#64)
                        i64 (negInvK + 8#64) kh))
                have hRemSplit : BigRatSlotsAt cArr (n + 1 - k.toNat) =
                    (BigRatSlotsAt cArr (n - k.toNat) ⋆
                     BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (n - k.toNat)))) := by
                  rw [show n + 1 - k.toNat = (n - k.toNat) + 1 by omega, bigRatSlotsAt_add]
                  simp only [BigRatSlotsAt, sep_emp]
                rw [hRemSplit] at hmTr3
                obtain ⟨hd1, hd2, hd3, hmMulPre⟩ := bigRatBinPre_disjoint
                  (by framecalc using hmTr3 :
                    (BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (n - k.toNat))) ⋆
                     BigRat.AtRat st3 tr (qMatTrace mNext) ⋆
                     BigRat.AtRat st3 negInvK (-1 / (k.toNat : Rat)) ⋆ _)
                      (storeMem (storeMem m3 i64 negInvK 18446744073709551615#64)
                        i64 (negInvK + 8#64) kh))
                wp_unfold; refine ⟨hokN1, hokN2, ?_⟩; rw [hptrCur]
                refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
                refine ⟨st3, qMatTrace mNext, -1 / (k.toNat : Rat), _, hwf3,
                  by framecalc using hmMulPre, ?_⟩
                dsimp only; intro rc4 st4 m4 hrc4 hwf4 hExt34
                have hExt04 := PoolState.Extends.trans hExt03 hExt34
                have hExtS4 := PoolState.Extends.trans hExtS3 hExt34
                have hExt14 :=
                  PoolState.Extends.trans hExt12 (PoolState.Extends.trans hExt23 hExt34)
                have hExt24 := PoolState.Extends.trans hExt23 hExt34
                constructor
                · intro hrc4Eq hm4; subst hrc4Eq
                  have hm4Post := bigRatBinPost_disjoint hd1 hd2 hd3
                    (by framecalc using hm4 :
                      (BigRatBinPost st4 _ tr negInvK (qMatTrace mNext) (-1 / (k.toNat : Rat))
                        (qMatTrace mNext * (-1 / (k.toNat : Rat))) ⋆ _) m4)
                  have hTrS := bigRat_atRat_to_slot_sep
                    (by framecalc using hm4Post : (BigRat.AtRat st4 tr _ ⋆ _) m4)
                  have hNegS := bigRat_atRat_to_slot_sep
                    (by framecalc using hTrS : (BigRat.AtRat st4 negInvK _ ⋆ _) m4)
                  have hMat4 := sep_mono (P' := FmpqMatAt st4 mat M)
                    (fun _ h => FmpqMatAt.mono hExt14 h)
                    (by framecalc using hNegS : (FmpqMatAt st1 mat M ⋆ _) m4)
                  have hNxt4 := sep_mono (P' := WithDom (FmpqMatAt st4 mNxtPtr mNext) dNxt)
                    (fun _ h => fm_fmpqMatAt_withDom_mono hExt24 h)
                    (by framecalc using hMat4 : (WithDom (FmpqMatAt st2 mNxtPtr mNext) dNxt ⋆ _) m4)
                  have hCurS := sep_mono (P' := WithDom (FmpqMatSlot mCurPtr n n) dCur)
                    (fun _ h => fm_fmpqMatAt_withDom_to_slot h)
                    (by framecalc using hNxt4 : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆
                      _) m4)
                  have hCs4 := sep_mono
                    (P' := BigRatArrayAt st4 (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)))
                      (cPrev :: csTail))
                    (fun _ h => BigRatArrayAt.mono hExtS4 h)
                    (by framecalc using hCurS :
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
                    have hctx4 := fm_ctxPtrs_pack (m := m4) (by framecalc using hCs4)
                    rw [hConsArr]; framecalc using hctx4
                  have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  fbranch h0'' hne0''
                  · exact absurd h0'' (by decide)
                  wp_unfold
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
                    framecalc using hPackArr
                · intro hrc4Eq hm4; subst hrc4Eq
                  have hm4Fail := bigRatBinFail_disjoint hd1 hd2 hd3
                    (by framecalc using hm4 :
                      (BigRatBinFail st4 _ tr negInvK (qMatTrace mNext) (-1 / (k.toNat : Rat)) ⋆
                        _) m4)
                  have h1 := fm_withDom_to_memDom_sep
                    (by framecalc using hm4Fail : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆
                      _) m4)
                  have h2 := fm_withDom_to_memDom_sep
                    (by framecalc using h1 : (WithDom (FmpqMatAt st2 mNxtPtr mNext) dNxt ⋆ _) m4)
                  have h3 := bigRat_atRat_to_slot_sep
                    (by framecalc using h2 : (BigRat.AtRat st4 tr (qMatTrace mNext) ⋆ _) m4)
                  have h4 := bigRat_atRat_to_slot_sep
                    (by framecalc using h3 :
                      (BigRat.AtRat st4 negInvK (-1 / (k.toNat : Rat)) ⋆ _) m4)
                  have h5 := sep_mono (P' := FmpqMatAt st4 mat M)
                    (fun _ h => FmpqMatAt.mono hExt14 h)
                    (by framecalc using h4 : (FmpqMatAt st1 mat M ⋆ _) m4)
                  have h6 : (BigRatSlotsAt cArr (n + 1 - k.toNat) ⋆
                      (BiPool.At pool st4 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                       FlintArenaAt arena ar8 ⋆ MemDom dCur ⋆ MemDom dNxt ⋆
                       BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)))
                         (cPrev :: csTail) ⋆
                       BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt st4 mat M ⋆ R)) m4 := by
                    rw [hRemSplit]; framecalc using h5
                  have h7 := hSlotsMerge stS m4 _ (by framecalc using h6)
                  have h8 := fm_ctxPtrs_pack (m := m4) (by framecalc using h7)
                  fbranch h0'' hne0''
                  · exact hOom st4 dCur dNxt m4 hwf4 hExt04 hSwap (by framecalc using h8)
                  · exact absurd rfl hne0''
            · intro hrc2Eq hm2; subst hrc2Eq
              have h1 := fm_withDom_to_memDom_sep
                (by framecalc using hm2 : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆ _) m2)
              have h2 := fm_withDom_to_memDom_sep
                (by framecalc using h1 : (WithDom (FmpqMatAt st2 mNxtPtr mNext) dNxt ⋆ _) m2)
              have h3 := sep_mono (P' := FmpqMatAt st2 mat M)
                (fun _ h => FmpqMatAt.mono hExt12 h)
                (by framecalc using h2 : (FmpqMatAt st1 mat M ⋆ _) m2)
              have h4 := hSlotsMerge stS m2 _ (by framecalc using h3)
              fbranch h0' hne0'
              · exact hJf () m2 ⟨st2, hwf2, hExt02, by framecalc using h4⟩
              · exact absurd rfl hne0'
          · intro hrc1Eq hm1; subst hrc1Eq
            have h1 := fm_withDom_to_memDom_sep
              (by framecalc using hm1 : (WithDom (FmpqMatAt st1 mCurPtr mShift) dCur ⋆ _) m1)
            have h2 := fm_withDom_to_memDom_sep
              (by framecalc using h1 :
                (WithDom (FmpqMatSlot mNxtPtr M.rows mShift.cols) dNxt ⋆ _) m1)
            have h3 := hSlotsMerge stS m1 _ (by framecalc using h2)
            fbranch h0 hne0
            · exact hJf () m1 ⟨st1, hwf1, hExt01, by framecalc using h3⟩
            · exact absurd rfl hne0)
        (fun Jdiag hJdiag => ?_)
      -- Step 1: check `ck_prev->num != BI_ZERO` and optionally shift diagonal
      rw [hArrSplit] at hmk
      obtain ⟨cn, cd, hdcn, _, hmCP⟩ := bigRat_atRat_unpack
        (by framecalc using hmk :
          (BigRat.AtRat stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) cPrev ⋆ _) mk)
      have hldCN : loadVal mk i64 (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) = some cn :=
        loadVal_cell64 (by framecalc using hmCP)
      refine ⟨cn, hldCN, ?_⟩
      fbranch hcnNz hcn0
      · have hmkCtx := fm_ctxPtrs_unpack
          (by framecalc using hmk : (FlintPolyCtxPtrs ctx pool arena stK ar8 ⋆ _) mk)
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
              (by framecalc using hmF : (WithDom (FmpqMatSlot mCurPtr n n) dCur ⋆ _) mF)
            have h2 := fm_withDom_to_memDom_sep
              (by framecalc using h1 : (WithDom (FmpqMatSlot mNxtPtr n n) dNxt ⋆ _) mF)
            have h3 := bigRat_atRat_to_slot_sep
              (by framecalc using h2 :
                (BigRat.AtRat stF (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) cPrev ⋆ _) mF)
            have h4 := bigRatArrayAt_to_slotsAt_sep
              (by framecalc using h3 :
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
              rw [hsp]; framecalc using h4
            have h6 := sep_mono (P' := FmpqMatAt stF mat M)
              (fun _ h => FmpqMatAt.mono hExtKF h)
              (by framecalc using h5 : (FmpqMatAt stK mat M ⋆ _) mF)
            have h7 := fm_ctxPtrs_pack (m := mF) (by framecalc using h6)
            exact hOom stF dCur dNxt mF hwfF hExt0F hSwap (by framecalc using h7))
          (fun stS mS hwfS hExtKS hmS => by
            have hExt0S := PoolState.Extends.trans hExtK hExtKS
            have h1 := sep_mono
              (P' := BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64)
                csTail)
              (fun _ h => BigRatArrayAt.mono hExtKS h)
              (by framecalc using hmS :
                (BigRatArrayAt stK (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64)
                  csTail ⋆ _) mS)
            have h2 := sep_mono (P' := FmpqMatAt stS mat M)
              (fun _ h => FmpqMatAt.mono hExtKS h)
              (by framecalc using h1 : (FmpqMatAt stK mat M ⋆ _) mS)
            have h3 := fm_ctxPtrs_pack (m := mS) (by framecalc using h2)
            have hArrS : BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)))
                  (cPrev :: csTail) =
                (BigRat.AtRat stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat))) cPrev ⋆
                 BigRatArrayAt stS (cArr + BitVec.ofNat 64 (16 * (n + 1 - k.toNat)) + 16#64)
                   csTail) := rfl
            refine hJdiag () mS ⟨stS, hwfS, hExt0S, ?_⟩
            rw [hArrS]; framecalc using h3)
          (by framecalc using hmkCtx)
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
        (by framecalc using hmk : (WithDom (FmpqMatAt stK mCurPtr mCur) dCur ⋆ _) mk)
      have h2 := fm_withDom_to_memDom_sep
        (by framecalc using h1 : (WithDom (FmpqMatSlot mNxtPtr n n) dNxt ⋆ _) mk)
      exact hAfter stK cs dCur dNxt mk hwfK hExtK hcsLen hLoopInv hSwap (by framecalc using h2)
  · wp_unfold
    refine hJ mCur0 mNxt0 2#64 m0 ⟨st, M, [-qMatTrace M, 1], dM0, dN0, hwf,
      PoolState.Extends.refl st, by decide, by show 2 ≤ n + 1; omega, hMwf, rfl, hsq.symm,
      rfl, by simp [n], Or.inl ⟨rfl, rfl⟩, ?_⟩
    show (FlintPolyCtxPtrs ctx pool arena st ar8 ⋆ WithDom (FmpqMatAt st mCur0 M) dM0 ⋆
      WithDom (FmpqMatSlot mNxt0 n n) dN0 ⋆ BigRatSlotsAt cArr (n + 1 - 2) ⋆
      BigRatArrayAt st (cArr + BitVec.ofNat 64 (16 * (n + 1 - 2))) [-qMatTrace M, 1] ⋆
      BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ FmpqMatAt st mat M ⋆ R) m0
    rw [show n + 1 - 2 = n - 1 by omega]; exact hm0

/-! ## 5. Modular LCM Loop WP Helper (`i = 0..n`) -/

private abbrev charpolyLcmExpr (pool arena savedTop cArr : BitVec 64) (n : Nat)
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

private theorem fmpq_mat_charpoly_lcm_loop_wp {Γ : Env}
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
        (by framecalc using hmi : (BigRatArrayAt stI cArr cs ⋆ _) mi)
      obtain ⟨_, di, _, hddi, hmCD⟩ := bigRat_atRat_unpack hFoc
      have hldDi : loadVal mi i64 (cArr + i * (16 : BitVec 64) + 8#64) = some di := by
        change loadVal mi i64 (cArr + i * 16#64 + 8#64) = some di
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (by framecalc using hmCD)
      let qi := cs[i.toNat]'hiLen
      have hqiGet : cs.getD i.toNat 0 = qi := list_getD_lt hiLen
      have hdiPos : 0 < qi.den := Nat.pos_of_ne_zero qi.den_nz
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      wp_unfold; refine ⟨di, hldDi, ?_⟩
      fjoin_vars (inv := fun lcmN mN =>
        ∃ (stN : PoolState) (dN : Nat),
          stN.Wf ∧ st.Extends stN ∧ 0 < dN ∧ BigInt.Denotes stN lcmN (dN : Int) ∧
          (∀ j, j < i.toNat + 1 → (cs.getD j 0).den ∣ dN) ∧
          (BiPool.At pool stN ⋆ BigRatArrayAt stN cArr cs ⋆ R) mN)
      · rintro ⟨stN, dN, hwfN, hExtN, hdNPos, hdlcmN, hdvdN, hmN⟩
        wp_unfold
        refine hBack lcmN (i + 1#64) mN (by omega)
          ⟨stN, dN, hwfN, hExtN, by omega, hdNPos, hdlcmN, by rw [hi1]; exact hdvdN, hmN⟩
      · fbranch hdiNe1 hdiEq1
        · refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
          refine ⟨stI, (d : Int), (qi.den : Int), _, hwfI, hdlcm, hddi,
            by framecalc using hmi, ?_⟩
          dsimp only; intro g st1 m1 hwf1 hExtI1 hg hm1
          have hExt01 := PoolState.Extends.trans hExtI hExtI1
          have hm1Arr := sep_mono (P' := BigRatArrayAt st1 cArr cs)
            (fun _ h => BigRatArrayAt.mono hExtI1 h)
            (by framecalc using hm1 : (BigRatArrayAt stI cArr cs ⋆ _) m1)
          fbranch hg0 hgNz
          · exact hOom st1 m1 hwf1 hExt01 (by framecalc using hm1Arr)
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
                  hqDen, BigInt.Denotes.mono hExt1Q hddi1, by framecalc using hmq, ?_⟩
                dsimp only; intro lcm2 st2 m2 hwf2 hExtQ2 hlcm2 hm2
                have hExt02 := PoolState.Extends.trans hExt0Q hExtQ2
                have hm2Arr := sep_mono (P' := BigRatArrayAt st2 cArr cs)
                  (fun _ h => BigRatArrayAt.mono hExtQ2 h)
                  (by framecalc using hm2 : (BigRatArrayAt stQ cArr cs ⋆ _) m2)
                fbranch hl0 hlNz
                · exact hOom st2 m2 hwf2 hExt02 (by framecalc using hm2Arr)
                · rcases hlcm2 with h0 | hlDen
                  · exact absurd h0 hlNz
                  obtain ⟨hposN, hdDvd, hdiDvd⟩ := nat_lcm_step hdPos hdiPos
                  refine hJ lcm2 m2 ⟨st2, (d / Nat.gcd d qi.den) * qi.den, hwf2, hExt02,
                    hposN, by simpa using hlDen, fun j hj => ?_, by framecalc using hm2Arr⟩
                  by_cases hji : j = i.toNat
                  · subst hji; rw [hqiGet]; exact hdiDvd
                  · exact Nat.dvd_trans (hdvdI j (by omega)) hdDvd
            · fbranch hg1 hgNe1
              · have hgEq1 : Nat.gcd d qi.den = 1 := by
                  have := (BigInt.Denotes.eq_three_iff hgDen).mp hg1; omega
                exact hJ lcmD m1 ⟨st1, hwf1, hExt01, PoolState.Extends.refl st1,
                  Or.inr (by rw [hgEq1, Nat.div_one]; exact hdlcm1), by framecalc using hm1Arr⟩
              · refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, (d : Int), (Nat.gcd d qi.den : Int), 0#64, _, hwf1, hdlcm1, hgDen,
                  by simp only [optCell64, show ((0 : BitVec 64) =
                    0#64) ↔ True from iff_true_intro rfl,
                       ↓reduceIte, sep_emp]
                     framecalc using hm1Arr, ?_⟩
                dsimp only; intro qh rh stQ mQ hwfQ hExt1Q hqRes hmQ
                simp only [optCell64, show ((0 : BitVec 64) = 0#64) ↔ True from iff_true_intro rfl,
                  ↓reduceIte, sep_emp] at hmQ
                have hExt0Q := PoolState.Extends.trans hExt01 hExt1Q
                have hmQArr := sep_mono (P' := BigRatArrayAt stQ cArr cs)
                  (fun _ h => BigRatArrayAt.mono hExt1Q h)
                  (by framecalc using hmQ : (BigRatArrayAt st1 cArr cs ⋆ _) mQ)
                refine hJ qh mQ ⟨stQ, hwfQ, hExt0Q, hExt1Q, ?_, by framecalc using hmQArr⟩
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
  · wp_unfold
    exact hJ 3#64 0#64 m0 ⟨st, 1, hwf, PoolState.Extends.refl st, Nat.zero_le _, Nat.zero_lt_one,
      BigInt.Denotes.one st, fun j hj => by simp at hj, hm0⟩

/-! ## 6. Modular Scaling + `canonicalise` + Release Tail WP Helper -/

private abbrev charpolyScaleTailExpr (pool arena savedTop cp cArr : BitVec 64) (n : Nat)
    (lcmD : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_58 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ule i64 Ty.bool rfl)
      (Arg.var p_58.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p_59 =>
    Expr.jnz (Arg.var p_59.fst)
      (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_58.fst, Arg.imm 16, ())) fun p_60 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cArr, Arg.var p_60.fst, ())) fun p_61 =>
      Expr.load i64 (Arg.var p_61.fst) fun ld =>
      Expr.group (sig := [[]]) (fun _Js_1 => Blocks.cons (fun _ =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_58.fst, Arg.imm 1, ())) fun p =>
        Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var ld, Arg.imm 1, ())) fun p_62 =>
      Expr.jnz (Arg.var p_62.fst)
        (Expr.load i64 (Arg.var cp) fun ld_c =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_58.fst, Arg.imm 8, ())) fun p =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_c, Arg.var p.fst, ())) fun p =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.jump Js_1.fst ()))
        (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_58.fst, Arg.imm 16, ())) fun p_63 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cArr, Arg.var p_63.fst, ())) fun p_64 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_64.fst, Arg.imm 8, ())) fun p_65 =>
        Expr.load i64 (Arg.var p_65.fst) fun ld_7 =>
        Expr.group (sig := [[i64]]) (fun _Js_2 => Blocks.cons (fun p_66 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_66.fst, Arg.imm 0, ())) fun p_67 =>
          Expr.jnz (Arg.var p_67.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
             Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
               (Expr.ret (Arg.imm 0, ())))
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
              (Arg.var pool, Arg.var ld, Arg.var p_66.fst, ()) fun p_68 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var p_68.fst, Arg.imm 0, ())) fun p_69 =>
            Expr.jnz (Arg.var p_69.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
               Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
                 (Expr.ret (Arg.imm 0, ())))
              (Expr.load i64 (Arg.var cp) fun ld_c =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_58.fst, Arg.imm 8, ())) fun p =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_c, Arg.var p.fst, ())) fun p =>
              Expr.store (t := i64) (Arg.var p_68.fst) (Arg.var p.fst)
                (Expr.jump Js_1.fst ())))) Blocks.nil) fun Js_2 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var ld_7, Arg.var lcmD, ())) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Js_2.fst (Arg.imm 3, ()))
          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
            (Arg.var pool, Arg.var lcmD, Arg.var ld_7, Arg.imm 0, ()) fun p =>
          Expr.jump Js_2.fst (Arg.var p.fst, ()))))
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cp, Arg.imm 8, ())) fun p_60 =>
      Expr.store (t := i64) (Arg.var lcmD) (Arg.var p_60.fst)
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (BitVec.ofNat 64 n), Arg.imm 1, ())) fun p_61 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cp, Arg.imm 16, ())) fun p_62 =>
        Expr.store (t := i64) (Arg.var p_61.fst) (Arg.var p_62.fst)
          (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_mat_poly_canonicalise"
            (Arg.var pool, Arg.var cp, ()) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p_63 =>
          Expr.store (t := i64) (Arg.var savedTop) (Arg.var p_63.fst)
            (Expr.ret (Arg.var p.fst, ())))))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())

private theorem fmpq_mat_charpoly_scale_tail_wp {Γ : Env}
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    {pool arena savedTop cp cArr lcmD : BitVec 64}
    {st : PoolState} {n d oldLen : Nat} {oldHd : BitVec 64}
    {ws : List (BitVec 64)} {cs : List Rat}
    {dCp1 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hnLe : n ≤ 0x00FFFFFF) (hcsLen : cs.length = n + 1)
    (hdPos : 0 < d) (hdlcm : BigInt.Denotes st lcmD (d : Int))
    (hdvd : ∀ j, j < n + 1 → (cs.getD j 0).den ∣ d)
    (hAllocGe : n + 1 ≤ ws.length)
    (hOom : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (BiPool.At pool stF ⋆ WithDom (FmpqPolySlotCap cp ws.length) dCp1 ⋆
       BigRatSlotsAt cArr (n + 1) ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF)
    (hFin : ∀ (ok : BitVec 64) (stF : PoolState) (mF : Mem 64),
      (ok = 0#64 ∨ ok = 1#64) → stF.Wf → st.Extends stF →
      (ok = 1#64 →
        (BiPool.At pool stF ⋆ WithDom (FmpqPolyAtCap stF cp (qPolyNormalise cs) ws.length) dCp1 ⋆
         BigRatSlotsAt cArr (n + 1) ⋆ R) mF →
        wp Γ Q X
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
           Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
             (Expr.ret (Arg.var 1#64, ()))) mF) ∧
      (ok = 0#64 →
        (BiPool.At pool stF ⋆ WithDom (FmpqPolySlotCap cp ws.length) dCp1 ⋆
         BigRatSlotsAt cArr (n + 1) ⋆ R) mF →
        wp Γ Q X
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
           Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
             (Expr.ret (Arg.var 0#64, ()))) mF))
    (hm0 : (BiPool.At pool st ⋆ WithDom (FmpqPolyBufAt cp oldLen oldHd ws) dCp1 ⋆
      BigRatArrayAt st cArr cs ⋆ R) m0) :
    wp Γ Q X (charpolyScaleTailExpr pool arena savedTop cp cArr n lcmD) m0 := by
  obtain ⟨cPtr, holdLe, hwsLt, hDCp, hmBuf⟩ := fm_fmpqPolyBufAt_withDom_unpack
    (by framecalc using hm0 : (WithDom (FmpqPolyBufAt cp oldLen oldHd ws) dCp1 ⋆ _) m0)
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPackOom : ∀ (stF : PoolState) (mF : Mem 64) (wsF : List (BitVec 64)),
      stF.Wf → st.Extends stF → wsF.length = ws.length →
      (BiPool.At pool stF ⋆ cell64 cp cPtr ⋆ cell64 (cp + 8#64) oldHd ⋆
       cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆
       cell64 (cp + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr wsF ⋆
       BigRatArrayAt stF cArr cs ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF := by
    intro stF mF wsF hwfF hExtF hlenF hmF
    have h1 := fm_fmpqPolySlotCap_withDom_pack (p := cp) (cPtr := cPtr) (hd := oldHd)
      (n := oldLen) (alloc := ws.length) (ws := wsF) (D := dCp1) (m := mF)
      holdLe hlenF hwsLt hDCp (by framecalc using hmF)
    have h2 := bigRatArrayAt_to_slotsAt_sep
      (by framecalc using h1 : (BigRatArrayAt stF cArr cs ⋆ _) mF)
    rw [hcsLen] at h2
    exact hOom stF mF hwfF hExtF (by framecalc using h2)
  fwhile_vars (μ := fun i => n + 1 - i.toNat)
    (inv := fun i mi =>
      ∃ (stI : PoolState) (hs : List (BitVec 64)) (zs : List Int),
        stI.Wf ∧ st.Extends stI ∧ i.toNat ≤ n + 1 ∧
        hs.length = i.toNat ∧ zs.length = i.toNat ∧ BigIntListDenotes stI hs zs ∧
        (∀ j, j < i.toNat → ((zs.getD j 0 : Rat) / (d : Rat)) = cs.getD j 0) ∧
        (BiPool.At pool stI ⋆ cell64 cp cPtr ⋆ cell64 (cp + 8#64) oldHd ⋆
         cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆
         cell64 (cp + 24#64) (BitVec.ofNat 64 ws.length) ⋆
         array64 cPtr (hs ++ ws.drop i.toNat) ⋆ BigRatArrayAt stI cArr cs ⋆ R) mi)
  · rintro ⟨stI, hs, zs, hwfI, hExtI, hile, hhsLen, hzsLen, hdenI, hratI, hmi⟩
    fbranch hiLeN hiGtN
    · rw [hnNat] at hiLeN
      have hiLen : i.toNat < cs.length := by omega
      have hwsLenCur : (hs ++ ws.drop i.toNat).length = ws.length := by simp [hhsLen]; omega
      have hiWsLt : i.toNat < (hs ++ ws.drop i.toNat).length := by omega
      have hFoc := bigRatArrayAt_focus (i := i.toNat) hiLen
        (by framecalc using hmi : (BigRatArrayAt stI cArr cs ⋆ _) mi)
      obtain ⟨ni, di, hdni, hddi, hmCD⟩ := bigRat_atRat_unpack hFoc
      have hldNi : loadVal mi i64 (cArr + i * (16 : BitVec 64)) = some ni := by
        change loadVal mi i64 (cArr + i * 16#64) = some ni
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (by framecalc using hmCD)
      let qi := cs[i.toNat]'hiLen
      have hqiGet : cs.getD i.toNat 0 = qi := list_getD_lt hiLen
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hSetApp : ∀ v : BitVec 64,
          (hs ++ ws.drop i.toNat).set i.toNat v = (hs ++ [v]) ++ ws.drop (i.toNat + 1) := by
        intro v
        apply List.ext_getElem (by simp [hhsLen]; omega)
        intro idx h1 h2
        by_cases hlt : idx < i.toNat
        · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by simp [hhsLen]; omega), List.getElem_append_left (by omega)]
        · by_cases heq : idx = i.toNat
          · subst heq
            rw [List.getElem_set_self, List.getElem_append_left (by simp [hhsLen]),
              List.getElem_append_right (by omega)]
            simp [hhsLen]
          · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega),
              List.getElem_append_right (by simp [hhsLen]; omega),
              List.getElem_drop, List.getElem_drop]
            congr 1; simp [hhsLen]; omega
      wp_unfold; refine ⟨ni, hldNi, ?_⟩
      refine wp_join_state0 (α := Unit) (fun _ mN =>
        ∃ (stN : PoolState) (hV : BitVec 64) (zV : Int),
          stN.Wf ∧ st.Extends stN ∧ stI.Extends stN ∧ BigInt.Denotes stN hV zV ∧
          ((zV : Rat) / (d : Rat)) = qi ∧
          (BiPool.At pool stN ⋆ cell64 cp cPtr ⋆ cell64 (cp + 8#64) oldHd ⋆
           cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆
           cell64 (cp + 24#64) (BitVec.ofNat 64 ws.length) ⋆
           array64 cPtr ((hs ++ [hV]) ++ ws.drop (i.toNat + 1)) ⋆
           BigRatArrayAt stN cArr cs ⋆ R) mN)
        (fun _ _ mN ⟨stN, hV, zV, hwfN, hExt0N, hExtIN, hdhV, hratV, hmN⟩ => by
          wp_unfold
          refine hBack (i + 1#64) mN (by omega)
            ⟨stN, hs ++ [hV], zs ++ [zV], hwfN, hExt0N, by omega, by simp [hi1, hhsLen],
             by simp [hi1, hzsLen],
             BigIntListDenotes.append (BigIntListDenotes.mono hExtIN hdenI) ⟨hdhV, trivial⟩,
             fun j hj => ?_, by rw [hi1]; exact hmN⟩
          rw [hi1] at hj
          by_cases hji : j = i.toNat
          · subst hji; rw [hqiGet]
            have hget : (zs ++ [zV]).getD i.toNat 0 = zV := by
              rw [list_getD_lt (by simp [hzsLen]), List.getElem_append_right (by omega)]
              simp [hzsLen]
            rw [hget]; exact hratV
          · have hget : (zs ++ [zV]).getD j 0 = zs.getD j 0 := by
              rw [list_getD_lt (by simp [hzsLen]; omega), list_getD_lt (by omega),
                List.getElem_append_left (by omega)]
            rw [hget]; exact hratI j (by omega))
        (fun Jnext hJnext => ?_)
      fbranch hni0 hniNz
      · have hqi0 : qi = 0 := (bigRat_ofRat_num_eq_zero_iff qi).mp
          ((BigInt.Denotes.eq_one_iff hdni).mp hni0)
        have hldCp : loadVal mi i64 cp = some cPtr := loadVal_cell64 (by framecalc using hmi)
        obtain ⟨hokSt, hmSt⟩ := fm_array64_store_idx (v := 1#64) hiWsLt
          (by framecalc using hmi : (array64 cPtr (hs ++ ws.drop i.toNat) ⋆ _) mi)
        rw [hSetApp 1#64] at hmSt
        wp_unfold; refine ⟨cPtr, hldCp, hokSt, ?_⟩
        exact hJnext () _ ⟨stI, 1#64, 0, hwfI, hExtI, PoolState.Extends.refl stI,
          BigInt.Denotes.zero stI, by rw [hqi0]; grind, by framecalc using hmSt⟩
      · have hldDi : loadVal mi i64 (cArr + i * (16 : BitVec 64) + 8#64) = some di := by
          change loadVal mi i64 (cArr + i * 16#64 + 8#64) = some di
          rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (by framecalc using hmCD)
        have hdiDvd : qi.den ∣ d := by rw [← hqiGet]; exact hdvd i.toNat (by omega)
        have hdlcmI := BigInt.Denotes.mono hExtI hdlcm
        wp_unfold; refine ⟨di, hldDi, ?_⟩
        fjoin_vars (inv := fun sc mS =>
          ∃ stS : PoolState, stS.Wf ∧ st.Extends stS ∧ stI.Extends stS ∧
          (sc = 0#64 ∨ BigInt.Denotes stS sc ((d / qi.den : Nat) : Int)) ∧
          (BiPool.At pool stS ⋆ cell64 cp cPtr ⋆ cell64 (cp + 8#64) oldHd ⋆
           cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆
           cell64 (cp + 24#64) (BitVec.ofNat 64 ws.length) ⋆
           array64 cPtr (hs ++ ws.drop i.toNat) ⋆ BigRatArrayAt stS cArr cs ⋆ R) mS)
        · rintro ⟨stS, hwfS, hExt0S, hExtIS, hscRes, hmS⟩
          fbranch hsc0 hscNz
          · exact hPackOom stS mS (hs ++ ws.drop i.toNat) hwfS hExt0S hwsLenCur hmS
          · rcases hscRes with h0 | hscDen
            · exact absurd h0 hscNz
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨stS, qi.num, ((d / qi.den : Nat) : Int), _, hwfS,
              BigInt.Denotes.mono hExtIS hdni, hscDen, by framecalc using hmS, ?_⟩
            dsimp only; intro scaled stM mM hwfM hExtSM hscM hmM
            have hExt0M := PoolState.Extends.trans hExt0S hExtSM
            have hExtIM := PoolState.Extends.trans hExtIS hExtSM
            have hmMArr := sep_mono (P' := BigRatArrayAt stM cArr cs)
              (fun _ h => BigRatArrayAt.mono hExtSM h)
              (by framecalc using hmM : (BigRatArrayAt stS cArr cs ⋆ _) mM)
            fbranch hsm0 hsmNz
            · exact hPackOom stM mM (hs ++ ws.drop i.toNat) hwfM hExt0M hwsLenCur
                (by framecalc using hmMArr)
            · rcases hscM with h0 | hsmDen
              · exact absurd h0 hsmNz
              have hldCp : loadVal mM i64 cp = some cPtr :=
                loadVal_cell64 (by framecalc using hmMArr)
              obtain ⟨hokSt, hmSt⟩ := fm_array64_store_idx (v := scaled) hiWsLt
                (by framecalc using hmMArr : (array64 cPtr (hs ++ ws.drop i.toNat) ⋆ _) mM)
              rw [hSetApp scaled] at hmSt
              wp_unfold; refine ⟨cPtr, hldCp, hokSt, ?_⟩
              exact hJnext () _ ⟨stM, scaled, qi.num * ((d / qi.den : Nat) : Int), hwfM, hExt0M,
                hExtIM, hsmDen, rat_clear_den_eq hdPos hdiDvd, by framecalc using hmSt⟩
        · fbranch hdiEqL hdiNeL
          · subst hdiEqL
            have hEqD : (qi.den : Int) = (d : Int) := BigInt.Denotes.eq_unique hddi hdlcmI
            have hEqNat : qi.den = d := by omega
            refine hJ 3#64 mi ⟨stI, hwfI, hExtI, PoolState.Extends.refl stI, Or.inr ?_, hmi⟩
            rw [hEqNat, Nat.div_self hdPos]; exact BigInt.Denotes.one stI
          · refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
            refine ⟨stI, (d : Int), (qi.den : Int), 0#64, _, hwfI, hdlcmI, hddi,
              by simp only [optCell64, show ((0 : BitVec 64) = 0#64) ↔ True from iff_true_intro rfl,
                   ↓reduceIte, sep_emp]
                 framecalc using hmi, ?_⟩
            dsimp only; intro sc _ stS mS hwfS hExtIS hscRes hmS
            simp only [optCell64, show ((0 : BitVec 64) = 0#64) ↔ True from iff_true_intro rfl,
              ↓reduceIte, sep_emp] at hmS
            have hExt0S := PoolState.Extends.trans hExtI hExtIS
            have hmSArr := sep_mono (P' := BigRatArrayAt stS cArr cs)
              (fun _ h => BigRatArrayAt.mono hExtIS h)
              (by framecalc using hmS : (BigRatArrayAt stI cArr cs ⋆ _) mS)
            refine hJ sc mS ⟨stS, hwfS, hExt0S, hExtIS, ?_, by framecalc using hmSArr⟩
            rcases hscRes with rfl | ⟨_, hsd, _⟩
            · exact Or.inl rfl
            · exact Or.inr hsd
    · rw [hnNat] at hiGtN
      have hiEnd : i.toNat = n + 1 := by omega
      rw [hiEnd] at hhsLen hzsLen hratI hmi
      obtain ⟨hokDen, hm1⟩ := store_cell64 lcmD
        (by framecalc using hmi : (cell64 (cp + 8#64) oldHd ⋆ _) mi)
      obtain ⟨hokLen, hm2⟩ := store_cell64 (BitVec.ofNat 64 n + 1#64)
        (m := storeMem mi i64 (cp + 8#64) lcmD)
        (by framecalc using hm1 : (cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆ _) _)
      have hn1Eq : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 zs.length := by
        rw [hzsLen, ← BitVec.ofNat_add]
      rw [hn1Eq] at hm2
      have hRaw := fm_fmpqPolyRawAtCap_withDom_pack (st := stI) (p := cp) (cPtr := cPtr)
        (hd := lcmD) (cs := zs) (den := (d : Int)) (hs := hs) (tail := ws.drop (n + 1))
        (alloc := ws.length) (D := dCp1)
        (m := storeMem (storeMem mi i64 (cp + 8#64) lcmD) i64 (cp + 16#64)
          (BitVec.ofNat 64 zs.length))
        (by omega) (by omega) (by simp [hhsLen]; omega) hwsLt
        hdenI (BigInt.Denotes.mono hExtI hdlcm) hDCp (by framecalc using hm2)
      wp_unfold; refine ⟨hokDen, hokLen, ?_⟩
      refine wp_call_spec hCanon ?_; dsimp only [vals, Arg.val]
      refine ⟨stI, zs, (d : Int), ws.length, dCp1, _, hwfI, by framecalc using hRaw, ?_⟩
      dsimp only; intro ok stC mC hok hwfC hExtIC
      have hExt0C := PoolState.Extends.trans hExtI hExtIC
      have hMapEq : zs.map (fun (c : Int) => (c : Rat) / ((d : Int) : Rat)) = cs :=
        list_map_clear_den_eq (by omega) (fun j hj => by rw [hcsLen] at hj; exact hratI j hj)
      constructor
      · intro hok1 hmC; subst hok1
        rw [hMapEq] at hmC
        have hSlots := bigRatArrayAt_to_slotsAt_sep
          (by framecalc using hmC : (BigRatArrayAt stI cArr cs ⋆ _) mC)
        rw [hcsLen] at hSlots
        exact (hFin 1#64 stC mC (Or.inr rfl) hwfC hExt0C).1 rfl (by framecalc using hSlots)
      · intro hok0 hmC; subst hok0
        have hSlots := bigRatArrayAt_to_slotsAt_sep
          (by framecalc using hmC : (BigRatArrayAt stI cArr cs ⋆ _) mC)
        rw [hcsLen] at hSlots
        exact (hFin 0#64 stC mC (Or.inl rfl) hwfC hExt0C).2 rfl (by framecalc using hSlots)
  · wp_unfold
    refine hJ 0#64 m0 ⟨st, [], [], hwf, PoolState.Extends.refl st, Nat.zero_le _, rfl, rfl,
      trivial, fun j hj => by simp at hj, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.nil_append, List.drop_zero]
    framecalc using hmBuf

/-! ## 7. Pure Memory Helpers & Full `fmpq_mat_charpoly_wp` (`fmpqMatCharpolySpec`) -/

private theorem fmpq_mat_charpoly_n0_mem {st : PoolState} {cp oldHd : BitVec 64}
    {oldLen : Nat} {ws1 : List (BitVec 64)} {dCp1 : BitVec 64 → Prop} {P : Mem 64 → Prop}
    {mF : Mem 64} (hge : 1 ≤ ws1.length)
    (hm : (WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆ P) mF) :
    ∃ cPtr : BitVec 64,
      loadVal mF i64 cp = some cPtr ∧
      storeOk mF i64 (cPtr + (0 : BitVec 64) * 8#64) ∧
      storeOk (storeMem mF i64 (cPtr + (0 : BitVec 64) * 8#64) 3#64) i64 (cp + 8#64) ∧
      storeOk (storeMem (storeMem mF i64 (cPtr + (0 : BitVec 64) * 8#64) 3#64) i64 (cp + 8#64) 3#64)
        i64 (cp + 16#64) ∧
      (WithDom (FmpqPolyAt st cp [1]) dCp1 ⋆ P)
        (storeMem (storeMem (storeMem mF i64 (cPtr + (0 : BitVec 64) * 8#64) 3#64)
          i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64) := by
  obtain ⟨cPtr, _, hws1Lt, hDCp1, hmU⟩ := fm_fmpqPolyBufAt_withDom_unpack hm
  have hldC0 : loadVal mF i64 cp = some cPtr := loadVal_cell64 (by framecalc using hmU)
  obtain ⟨hok0, hmS0⟩ := fm_array64_store_idx (i := 0#64) (v := 3#64)
    (by simp; omega : (0#64 : BitVec 64).toNat < ws1.length)
    (by framecalc using hmU : (array64 cPtr ws1 ⋆ _) mF)
  obtain ⟨hokD, hmS1⟩ := store_cell64 3#64 (m := storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64)
    (by framecalc using hmS0 : (cell64 (cp + 8#64) oldHd ⋆ _) _)
  obtain ⟨hokL, hmS2⟩ := store_cell64 1#64
    (m := storeMem (storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64) i64 (cp + 8#64) 3#64)
    (by framecalc using hmS1 : (cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆ _) _)
  rcases ws1 with _ | ⟨w0, wsTail⟩
  · simp at hge
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.set_cons_zero] at hmS2
  have hArr1 : (array64 cPtr ([3#64] ++ wsTail) ⋆
      (cell64 cp cPtr ⋆ cell64 (cp + 8#64) 3#64 ⋆ cell64 (cp + 16#64) 1#64 ⋆
       cell64 (cp + 24#64) (BitVec.ofNat 64 (wsTail.length + 1)) ⋆ P))
      (storeMem (storeMem (storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64)
        i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64) := by
    change ((cell64 cPtr 3#64 ⋆ array64 (cPtr + 8#64) wsTail) ⋆ _) _
    framecalc using hmS2
  have hRaw1 := fm_fmpqPolyRawAtCap_withDom_pack (st := st) (p := cp) (cPtr := cPtr)
    (hd := 3#64) (cs := [1]) (den := (1 : Int)) (hs := [3#64]) (tail := wsTail)
    (alloc := wsTail.length + 1) (D := dCp1)
    (m := storeMem (storeMem (storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64)
      i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64)
    (by decide) rfl (by simp; omega) hws1Lt
    ⟨BigInt.Denotes.one st, trivial⟩ (BigInt.Denotes.one st) hDCp1 (by framecalc using hArr1)
  have hAt1 : (WithDom (FmpqPolyAt st cp [1]) dCp1 ⋆ P)
      (storeMem (storeMem (storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64)
        i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64) :=
    withDom_mono_pred (fun _ h => fm_fmpqPolyAtCap_to_at
      ⟨[1], 1, Nat.zero_lt_one, by unfold zPolyIsNormal zPolyNormalise; decide,
       by decide, by decide,
       by unfold qPolyOfZPoly; simp only [List.map_cons, List.map_nil, qPolyNormalise]; grind,
         h⟩) hRaw1
  exact ⟨cPtr, hldC0, hok0, hokD, hokL, hAt1⟩

private theorem fmpq_mat_charpoly_init_mats_mem
    {mCur0 mNxt0 eCur0 eNxt0 cArr tr negInvK : BitVec 64} {n : Nat}
    {P : Mem 64 → Prop} {m7 : Mem 64}
    (hnnLt : n * n < 2 ^ 48) (hnLe : n ≤ 0x00FFFFFF)
    (hm : (region mCur0 24 ⋆ region mNxt0 24 ⋆ region eCur0 (16 * (n * n)) ⋆
           region eNxt0 (16 * (n * n)) ⋆ region cArr (16 * (n + 1)) ⋆
           region tr 16 ⋆ region negInvK 16 ⋆ P) m7) :
    let mA := storeMem m7 i64 mCur0 eCur0
    let mB := storeMem mA i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)
    let mC := storeMem mB i64 (mCur0 + 16#64) (BitVec.ofNat 64 n)
    let mD := storeMem mC i64 mNxt0 eNxt0
    let mE := storeMem mD i64 (mNxt0 + 8#64) (BitVec.ofNat 64 n)
    let mF := storeMem mE i64 (mNxt0 + 16#64) (BitVec.ofNat 64 n)
    storeOk m7 i64 mCur0 ∧ storeOk mA i64 (mCur0 + 8#64) ∧ storeOk mB i64 (mCur0 + 16#64) ∧
    storeOk mC i64 mNxt0 ∧ storeOk mD i64 (mNxt0 + 8#64) ∧ storeOk mE i64 (mNxt0 + 16#64) ∧
    (WithDom (FmpqMatSlot mCur0 n n)
      (fun k => inRange mCur0 24 k ∨ inRange eCur0 (16 * (n * n)) k) ⋆
     WithDom (FmpqMatSlot mNxt0 n n)
       (fun k => inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (n * n)) k) ⋆
     BigRatSlotsAt cArr (n + 1) ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ P) mF := by
  obtain ⟨c0, c1, c2, hR1⟩ :=
    fm_region_to_hdr24_sep (by framecalc using hm : (region mCur0 24 ⋆ _) m7)
  obtain ⟨n0, n1, n2, hR2⟩ :=
    fm_region_to_hdr24_sep (by framecalc using hR1 : (region mNxt0 24 ⋆ _) m7)
  have hR3 := region_to_bigRatSlotsAt_sep (n := n * n) (by omega)
    (by framecalc using hR2 : (region eCur0 (16 * (n * n)) ⋆ _) m7)
  have hR4 := region_to_bigRatSlotsAt_sep (n := n * n) (by omega)
    (by framecalc using hR3 : (region eNxt0 (16 * (n * n)) ⋆ _) m7)
  have hR5 := region_to_bigRatSlotsAt_sep (n := n + 1) (by omega)
    (by framecalc using hR4 : (region cArr (16 * (n + 1)) ⋆ _) m7)
  have hR6 := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
    (by framecalc using hR5 : (region tr 16 ⋆ _) m7)
  rw [show BigRatSlotsAt tr 1 = (BigRat.Slot tr ⋆ emp) from rfl, sep_emp] at hR6
  have hR7 := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
    (by framecalc using hR6 : (region negInvK 16 ⋆ _) m7)
  rw [show BigRatSlotsAt negInvK 1 = (BigRat.Slot negInvK ⋆ emp) from rfl, sep_emp] at hR7
  obtain ⟨okC0, hmC0⟩ := store_cell64 eCur0 (by framecalc using hR7 : (cell64 mCur0 c0 ⋆ _) m7)
  obtain ⟨okC1, hmC1⟩ := store_cell64 (BitVec.ofNat 64 n) (m := storeMem m7 i64 mCur0 eCur0)
    (by framecalc using hmC0 : (cell64 (mCur0 + 8#64) c1 ⋆ _) _)
  obtain ⟨okC2, hmC2⟩ := store_cell64 (BitVec.ofNat 64 n)
    (m := storeMem (storeMem m7 i64 mCur0 eCur0) i64 (mCur0 + 8#64) (BitVec.ofNat 64 n))
    (by framecalc using hmC1 : (cell64 (mCur0 + 16#64) c2 ⋆ _) _)
  obtain ⟨okN0, hmN0⟩ := store_cell64 eNxt0
    (m := storeMem (storeMem (storeMem m7 i64 mCur0 eCur0) i64 (mCur0 + 8#64) (BitVec.ofNat 64 n))
      i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
    (by framecalc using hmC2 : (cell64 mNxt0 n0 ⋆ _) _)
  obtain ⟨okN1, hmN1⟩ := store_cell64 (BitVec.ofNat 64 n)
    (m := storeMem (storeMem (storeMem (storeMem m7 i64 mCur0 eCur0)
      i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)) i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
      i64 mNxt0 eNxt0)
    (by framecalc using hmN0 : (cell64 (mNxt0 + 8#64) n1 ⋆ _) _)
  obtain ⟨okN2, hmN2⟩ := store_cell64 (BitVec.ofNat 64 n)
    (m := storeMem (storeMem (storeMem (storeMem (storeMem m7 i64 mCur0 eCur0)
      i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)) i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
      i64 mNxt0 eNxt0) i64 (mNxt0 + 8#64) (BitVec.ofNat 64 n))
    (by framecalc using hmN1 : (cell64 (mNxt0 + 16#64) n2 ⋆ _) _)
  have hMatCur := fm_fmpqMatSlot_withDom_pack (p := mCur0) (ePtr := eCur0) (r := n) (c := n)
    (D := fun k => inRange mCur0 24 k ∨ inRange eCur0 (16 * (n * n)) k)
    (m := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m7 i64 mCur0 eCur0)
      i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)) i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
      i64 mNxt0 eNxt0) i64 (mNxt0 + 8#64) (BitVec.ofNat 64 n))
      i64 (mNxt0 + 16#64) (BitVec.ofNat 64 n))
    (by omega) (fun _ => Iff.rfl) (by framecalc using hmN2)
  have hMatNxt := fm_fmpqMatSlot_withDom_pack (p := mNxt0) (ePtr := eNxt0) (r := n) (c := n)
    (D := fun k => inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (n * n)) k)
    (m := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m7 i64 mCur0 eCur0)
      i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)) i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
      i64 mNxt0 eNxt0) i64 (mNxt0 + 8#64) (BitVec.ofNat 64 n))
      i64 (mNxt0 + 16#64) (BitVec.ofNat 64 n))
    (by omega) (fun _ => Iff.rfl) (by framecalc using hMatCur)
  dsimp only
  exact ⟨okC0, okC1, okC2, okN0, okN1, okN2, by framecalc using hMatNxt⟩

private theorem fmpq_mat_charpoly_neg_tr_mem {st stTr stNeg : PoolState}
    {cArr tr tn td negTr : BitVec 64} {n : Nat} {qTr : Rat}
    {P : Mem 64 → Prop} {mNeg : Mem 64}
    (hnPos : 0 < n) (hExt0N : st.Extends stNeg) (hExtTN : stTr.Extends stNeg)
    (hdtn : BigInt.Denotes stTr tn (BigRat.ofRat qTr).num)
    (hdtd : BigInt.Denotes stTr td ((BigRat.ofRat qTr).den : Int))
    (hNegDen : BigInt.Denotes stNeg negTr (-(BigRat.ofRat qTr).num))
    (hm : (BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (n - 1))) ⋆
           BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * n)) 1 ⋆
           cell64 tr tn ⋆ cell64 (tr + 8#64) td ⋆ P) mNeg) :
    storeOk mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) ∧
    loadVal (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
      i64 (tr + 8#64) = some td ∧
    storeOk (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
      i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) ∧
    (BigRatArrayAt stNeg (cArr + BitVec.ofNat 64 (16 * (n - 1))) [-qTr, 1] ⋆
     BigRat.Slot tr ⋆ P)
      (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
        i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td) := by
  have hmS0 : (BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (n - 1))) ⋆
      (BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * n)) 1 ⋆
       cell64 tr tn ⋆ cell64 (tr + 8#64) td ⋆ P)) mNeg := by framecalc using hm
  rcases sep_iff.mp hmS0 with ⟨ma, mb, hu, hdisj, ⟨w0, w1, hma⟩, hmb⟩
  have hx0 : (cell64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) w0 ⋆
      (cell64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) w1 ⋆
        (BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * n)) 1 ⋆
         cell64 tr tn ⋆ cell64 (tr + 8#64) td ⋆ P))) mNeg := by
    have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) mNeg := sep_iff.mpr ⟨ma, mb, hu, hdisj, hma, hmb⟩
    framecalc using hy
  obtain ⟨hokN1, hmN1'⟩ := store_cell64 negTr hx0
  have hldTd1 : loadVal (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
      i64 (tr + 8#64) = some td := loadVal_cell64 (by framecalc using hmN1')
  obtain ⟨hokN2, hmN2'⟩ := store_cell64 td
    (m := storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
    (by framecalc using hmN1' :
      (cell64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) w1 ⋆ _) _)
  have hBrNeg := bigRat_atRat_pack (st := stNeg) (q := -qTr)
    (m := storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
      i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td)
    (by rw [bigRat_ofRat_neg qTr]; exact hNegDen)
    (by rw [bigRat_ofRat_neg qTr]; exact BigInt.Denotes.mono hExtTN hdtd)
    (by framecalc using hmN2')
  have hTrSlot : (BigRat.Slot tr ⋆ _)
      (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
        i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td) :=
    bigRat_atRat_to_slot_sep (bigRat_atRat_pack (st := stTr) (q := qTr)
      (m := storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
        i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td) hdtn hdtd
      (by framecalc using hBrNeg))
  have hCnN := sep_mono
    (P' := BigRat.AtRat stNeg (cArr + BitVec.ofNat 64 (16 * n)) 1)
    (fun _ h => BigRat.AtRat.mono hExt0N h)
    (by framecalc using hTrSlot :
      (BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * n)) 1 ⋆ _)
        (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
          i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td))
  have hEq2 : BigRatArrayAt stNeg (cArr + BitVec.ofNat 64 (16 * (n - 1))) [-qTr, 1] =
      (BigRat.AtRat stNeg (cArr + BitVec.ofNat 64 (16 * (n - 1))) (-qTr) ⋆
       BigRat.AtRat stNeg (cArr + BitVec.ofNat 64 (16 * n)) 1) := by
    simp only [BigRatArrayAt, sep_emp]
    congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine ⟨hokN1, hldTd1, hokN2, ?_⟩
  rw [hEq2]; framecalc using hCnN

private theorem fmpq_mat_charpoly_oom7_mem {ctx pool arena cp oldHd : BitVec 64}
    {mCur0 mNxt0 eCur0 eNxt0 cArr tr negInvK : BitVec 64}
    {st : PoolState} {ar1 ar2 ar3 ar4 ar5 ar6 ar7 ar8 : ArenaState}
    {oldLen d1 d2 d3 d4 d5 d6 d7 : Nat} {ws1 : List (BitVec 64)}
    {dCp1 : BitVec 64 → Prop} {P : Mem 64 → Prop} {m7 : Mem 64}
    (hwf8 : ar8.Wf)
    (h1 : ar2 = ar1.clearRetired.bump d1) (h2 : ar3 = ar2.bump d2) (h3 : ar4 = ar3.bump d3)
    (h4 : ar5 = ar4.bump d4) (h5 : ar6 = ar5.bump d5) (h6 : ar7 = ar6.bump d6)
    (h7 : ar8 = ar7.bump d7)
    (hd1Z : mCur0 = 0#64 → d1 = 0)
    (hd1Nz : mCur0 ≠ 0#64 → d1 = 24 ∧ mCur0 =
      ar1.clearRetired.bufPtr + BitVec.ofNat 64 ar1.clearRetired.top)
    (hd2Z : mNxt0 = 0#64 → d2 = 0)
    (hd2Nz : mNxt0 ≠ 0#64 → d2 = 24 ∧ mNxt0 = ar2.bufPtr + BitVec.ofNat 64 ar2.top)
    (hd3Z : eCur0 = 0#64 → d3 = 0)
    (hd3Nz : eCur0 ≠ 0#64 → d3 = d3 ∧ eCur0 = ar3.bufPtr + BitVec.ofNat 64 ar3.top)
    (hd4Z : eNxt0 = 0#64 → d4 = 0)
    (hd4Nz : eNxt0 ≠ 0#64 → d4 = d4 ∧ eNxt0 = ar4.bufPtr + BitVec.ofNat 64 ar4.top)
    (hd5Z : cArr = 0#64 → d5 = 0)
    (hd5Nz : cArr ≠ 0#64 → d5 = d5 ∧ cArr = ar5.bufPtr + BitVec.ofNat 64 ar5.top)
    (hd6Z : tr = 0#64 → d6 = 0)
    (hd6Nz : tr ≠ 0#64 → d6 = 16 ∧ tr = ar6.bufPtr + BitVec.ofNat 64 ar6.top)
    (hd7Z : negInvK = 0#64 → d7 = 0)
    (hd7Nz : negInvK ≠ 0#64 → d7 = 16 ∧ negInvK = ar7.bufPtr + BitVec.ofNat 64 ar7.top)
    (hm : (FlintArenaAt arena ar8 ⋆ region mCur0 d1 ⋆ region mNxt0 d2 ⋆ region eCur0 d3 ⋆
      region eNxt0 d4 ⋆ region cArr d5 ⋆ region tr d6 ⋆ region negInvK d7 ⋆
      MemDom ar1.retired ⋆ WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ P) m7) :
    storeOk m7 i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar1 ⋆ WithDom (FmpqPolySlot cp) dCp1 ⋆ P)
      (storeMem m7 i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
  have htop8 : ar1.top + d1 + d2 + d3 + d4 + d5 + d6 + d7 < 2 ^ 58 := by
    have := hwf8.1; have := hwf8.2.1; rw [h7, h6, h5, h4, h3, h2, h1] at *
    simp [ArenaState.bump, ArenaState.clearRetired] at *; omega
  rw [region_eq_memDom (by omega : d1 ≤ 2 ^ 64), region_eq_memDom (by omega : d2 ≤ 2 ^ 64),
    region_eq_memDom (by omega : d3 ≤ 2 ^ 64), region_eq_memDom (by omega : d4 ≤ 2 ^ 64),
    region_eq_memDom (by omega : d5 ≤ 2 ^ 64), region_eq_memDom (by omega : d6 ≤ 2 ^ 64),
    region_eq_memDom (by omega : d7 ≤ 2 ^ 64)] at hm
  obtain ⟨hokRel, hmRel⟩ := fmpq_mat_charpoly_release7
    (p1 := mCur0) (p2 := mNxt0) (p3 := eCur0) (p4 := eNxt0) (p5 := cArr) (p6 := tr)
    (p7 := negInvK) (m := m7) hwf8 h1 h2 h3 h4 h5 h6 h7
    (fun h => if h0 : mCur0 = 0#64 then absurd (hd1Z h0) (by omega) else (hd1Nz h0).2)
    (fun h => if h0 : mNxt0 =
      0#64 then absurd (hd2Z h0) (by omega) else by rw [(hd2Nz h0).2, h1]; rfl)
    (fun h => if h0 : eCur0 = 0#64 then absurd (hd3Z h0) (by omega) else by
      rw [(hd3Nz h0).2, h2, h1]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fun h => if h0 : eNxt0 = 0#64 then absurd (hd4Z h0) (by omega) else by
      rw [(hd4Nz h0).2, h3, h2, h1]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fun h => if h0 : cArr = 0#64 then absurd (hd5Z h0) (by omega) else by
      rw [(hd5Nz h0).2, h4, h3, h2, h1];
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fun h => if h0 : tr = 0#64 then absurd (hd6Z h0) (by omega) else by
      rw [(hd6Nz h0).2, h5, h4, h3, h2, h1];
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fun h => if h0 : negInvK = 0#64 then absurd (hd7Z h0) (by omega) else by
      rw [(hd7Nz h0).2, h6, h5, h4, h3, h2, h1];
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (by framecalc using hm)
  have hSlot := withDom_mono_pred
    (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
    (by framecalc using hmRel :
      (WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆ _)
        (storeMem m7 i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
  have hCtx := fm_ctxPtrs_pack
    (m := storeMem m7 i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) (by framecalc using hSlot)
  exact ⟨hokRel, by framecalc using hCtx⟩

/-- Combined post-Faddeev-LeVerrier tail: LCM loop → denominator clearing → `canonicalise` →
7-region arena release back to `ar1.top`. -/
private theorem fmpq_mat_charpoly_post_fl_wp {Γ : Env}
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    {ctx pool arena cp mat mCur0 mNxt0 eCur0 eNxt0 cArr tr negInvK oldHd : BitVec 64}
    {st stFL : PoolState} {ar ar1 ar2 ar3 ar4 ar5 ar6 ar7 ar8 : ArenaState}
    {M : FmpqMat} {cs : List Rat} {oldLen : Nat} {ws1 : List (BitVec 64)}
    {dCp dCp1 dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {mFL : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwfFL : stFL.Wf) (hExt0FL : st.Extends stFL)
    (har1Wf : ar1.Wf) (hExtAr1 : ar.Extends ar1) (hCons1 : ar.Conserves ar1 dCp dCp1)
    (hwf8 : ar8.Wf) (hnPos : 0 < M.rows) (hnLe : M.rows ≤ 0x00FFFFFF)
    (hcsLen : cs.length = M.rows + 1)
    (hcsEq : cs = charpolyLoop M M.rows (M.rows - 1) M [-qMatTrace M, 1])
    (hws1Ge : M.rows + 1 ≤ ws1.length)
    (h1 : ar2 = ar1.clearRetired.bump 24) (h2 : ar3 = ar2.bump 24)
    (h3 : ar4 = ar3.bump (16 * (M.rows * M.rows))) (h4 : ar5 = ar4.bump (16 * (M.rows * M.rows)))
    (h5 : ar6 = ar5.bump (16 * (M.rows + 1))) (h6 : ar7 = ar6.bump 16) (h7 : ar8 = ar7.bump 16)
    (hp1 : mCur0 = ar1.bufPtr + BitVec.ofNat 64 ar1.top)
    (hp2 : mNxt0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24))
    (hp3 : eCur0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24))
    (hp4 : eNxt0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24 + 16 * (M.rows * M.rows)))
    (hp5 : cArr = ar1.bufPtr + BitVec.ofNat 64
      (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows)))
    (hp6 : tr = ar1.bufPtr + BitVec.ofNat 64
      (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows) + 16 * (M.rows + 1)))
    (hp7 : negInvK = ar1.bufPtr + BitVec.ofNat 64
      (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows) +
        16 * (M.rows + 1) + 16))
    (hSw :
      ((∀ k, dA k ↔ inRange mCur0 24 k ∨ inRange eCur0 (16 * (M.rows * M.rows)) k) ∧
       (∀ k, dB k ↔ inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (M.rows * M.rows)) k)) ∨
      ((∀ k, dA k ↔ inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (M.rows * M.rows)) k) ∧
       (∀ k, dB k ↔ inRange mCur0 24 k ∨ inRange eCur0 (16 * (M.rows * M.rows)) k)))
    (hOomMats : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ MemDom dA ⋆ MemDom dB ⋆
       BigRatSlotsAt cArr (M.rows + 1) ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
       WithDom (FmpqPolySlot cp) dCp1 ⋆ FmpqMatAt stF mat M ⋆ MemDom ar1.retired ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar1.top)) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF)
    (hmFL : (FlintPolyCtxPtrs ctx pool arena stFL ar8 ⋆ MemDom dA ⋆ MemDom dB ⋆
      BigRatArrayAt stFL cArr cs ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
      FmpqMatAt stFL mat M ⋆ WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆
      MemDom ar1.retired ⋆ R) mFL)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dCp' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dCp dCp' →
      (rc = 1#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpqPolyAt st' cp (charpoly M)) dCp' ⋆ FmpqMatAt st' mat M ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpqPolySlot cp) dCp' ⋆ FmpqMatAt st' mat M ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X
      (charpolyLcmExpr pool arena (BitVec.ofNat 64 ar1.top) cArr M.rows
        (charpolyScaleTailExpr pool arena (BitVec.ofNat 64 ar1.top) cp cArr M.rows)) mFL := by
  have hmFLCtx := fm_ctxPtrs_unpack
    (by framecalc using hmFL : (FlintPolyCtxPtrs ctx pool arena stFL ar8 ⋆ _) mFL)
  refine fmpq_mat_charpoly_lcm_loop_wp hGcd hDivMod hMul
    (pool := pool) (arena := arena) (savedTop := BitVec.ofNat 64 ar1.top) (cArr := cArr)
    (st := stFL) (n := M.rows) (cs := cs) (m0 := mFL)
    (eAfter := charpolyScaleTailExpr pool arena (BitVec.ofNat 64 ar1.top) cp cArr M.rows)
    (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar8 ⋆
      MemDom dA ⋆ MemDom dB ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
      WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆
      FmpqMatAt stFL mat M ⋆ MemDom ar1.retired ⋆ R)
    (Q := Q) (X := X) hwfFL hnLe hcsLen
    (fun stF mF hwfF hExtFF hmF => by
      have hExt0F := PoolState.Extends.trans hExt0FL hExtFF
      have h1 := bigRatArrayAt_to_slotsAt_sep
        (by framecalc using hmF : (BigRatArrayAt stF cArr cs ⋆ _) mF)
      rw [hcsLen] at h1
      have h2 := sep_mono (P' := FmpqMatAt stF mat M) (fun _ h => FmpqMatAt.mono hExtFF h)
        (by framecalc using h1 : (FmpqMatAt stFL mat M ⋆ _) mF)
      have h3 := withDom_mono_pred
        (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
        (by framecalc using h2 : (WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆ _) mF)
      have h4 := fm_ctxPtrs_pack (m := mF) (by framecalc using h3)
      exact hOomMats stF mF hwfF hExt0F (by framecalc using h4))
    ?_ (by framecalc using hmFLCtx)
  intro stL lcmD d mL hwfL hExtFLL hdPos hdlcm hdvdL hmL
  have hExt0L := PoolState.Extends.trans hExt0FL hExtFLL
  have hMatL := sep_mono (P' := FmpqMatAt stL mat M) (fun _ h => FmpqMatAt.mono hExtFLL h)
    (by framecalc using hmL : (FmpqMatAt stFL mat M ⋆ _) mL)
  refine fmpq_mat_charpoly_scale_tail_wp hDivMod hMul hCanon
    (pool := pool) (arena := arena) (savedTop := BitVec.ofNat 64 ar1.top)
    (cp := cp) (cArr := cArr) (lcmD := lcmD) (st := stL) (n := M.rows) (d := d) (m0 := mL)
    (oldLen := oldLen) (oldHd := oldHd) (ws := ws1) (cs := cs) (dCp1 := dCp1)
    (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar8 ⋆
      MemDom dA ⋆ MemDom dB ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
      FmpqMatAt stL mat M ⋆ MemDom ar1.retired ⋆ R)
    (Q := Q) (X := X) hwfL hnLe hcsLen hdPos hdlcm hdvdL hws1Ge
    (fun stF mF hwfF hExtLF hmF => by
      have hExt0F := PoolState.Extends.trans hExt0L hExtLF
      have h1 := sep_mono (P' := FmpqMatAt stF mat M) (fun _ h => FmpqMatAt.mono hExtLF h)
        (by framecalc using hmF : (FmpqMatAt stL mat M ⋆ _) mF)
      have h2 := withDom_mono_pred (fun _ h => fm_fmpqPolySlotCap_to_slot h)
        (by framecalc using h1 : (WithDom (FmpqPolySlotCap cp ws1.length) dCp1 ⋆ _) mF)
      have h3 := fm_ctxPtrs_pack (m := mF) (by framecalc using h2)
      exact hOomMats stF mF hwfF hExt0F (by framecalc using h3))
    (fun ok stC mC hok hwfC hExtLC => by
      have hExt0C := PoolState.Extends.trans hExt0L hExtLC
      constructor
      · intro hok1 hmC; subst hok1
        have hMatC := sep_mono (P' := FmpqMatAt stC mat M) (fun _ h => FmpqMatAt.mono hExtLC h)
          (by framecalc using hmC : (FmpqMatAt stL mat M ⋆ _) mC)
        have hAtC := withDom_mono_pred (fun _ h => fm_fmpqPolyAtCap_to_at h)
          (by framecalc using hMatC :
            (WithDom (FmpqPolyAtCap stC cp (qPolyNormalise cs) ws1.length) dCp1 ⋆ _) mC)
        have hCpEq : qPolyNormalise cs = charpoly M := by rw [hcsEq, ← charpoly_pos_rows hnPos]
        rw [hCpEq] at hAtC
        have hD5 := bigRatSlotsAt_to_memDom_sep (by omega : 16 * (M.rows + 1) ≤ 2 ^ 64)
          (by framecalc using hAtC : (BigRatSlotsAt cArr (M.rows + 1) ⋆ _) mC)
        have hD6 := bigRatSlot_to_memDom_sep (by framecalc using hD5 : (BigRat.Slot tr ⋆ _) mC)
        have hD7 := bigRatSlot_to_memDom_sep (by framecalc using hD6 : (BigRat.Slot negInvK ⋆ _) mC)
        obtain ⟨hokRel, hmRel⟩ := fmpq_mat_charpoly_release7_mats
          (arena := arena) (dCur := dA) (dNxt := dB) (m := mC) hwf8
          h1 h2 h3 h4 h5 h6 h7 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hSw (by framecalc using hD7)
        have hCtxC := fm_ctxPtrs_pack
          (m := storeMem mC i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) (by framecalc using hmRel)
        wp_unfold; refine ⟨hokRel, ?_⟩
        exact (hQ 1#64 stC ar1 dCp1 _ (Or.inr rfl) hwfC hExt0C har1Wf hExtAr1 hCons1).1 rfl
          (by framecalc using hCtxC)
      · intro hok0 hmC; subst hok0
        have h1 := sep_mono (P' := FmpqMatAt stC mat M) (fun _ h => FmpqMatAt.mono hExtLC h)
          (by framecalc using hmC : (FmpqMatAt stL mat M ⋆ _) mC)
        have h2 := withDom_mono_pred (fun _ h => fm_fmpqPolySlotCap_to_slot h)
          (by framecalc using h1 : (WithDom (FmpqPolySlotCap cp ws1.length) dCp1 ⋆ _) mC)
        have h3 := fm_ctxPtrs_pack (m := mC) (by framecalc using h2)
        exact hOomMats stC mC hwfC hExt0C (by framecalc using h3))
    (by framecalc using hMatL)

private theorem fmpq_mat_charpoly_ptrs_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hFit : Γ.Has "fmpq_mat_poly_fit_length" fmpqMatPolyFitLengthSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    (hMatSet : Γ.Has "fmpq_mat_set" fmpqMatSetSpec)
    (hMatMul : Γ.Has "fmpq_mat_mul" fmpqMatMulPtrsSpec)
    (hMatTrace : Γ.Has "fmpq_mat_trace" fmpqMatTracePtrsSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec) (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec) (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {ctx cp mat pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {M : FmpqMat} {dCp : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hwf : st.Wf) (harWf : ar.Wf) (hsq : M.rows = M.cols)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlot cp) dCp ⋆
      FmpqMatAt st mat M ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dCp' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dCp dCp' →
      (rc = 1#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpqPolyAt st' cp (charpoly M)) dCp' ⋆ FmpqMatAt st' mat M ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpqPolySlot cp) dCp' ⋆ FmpqMatAt st' mat M ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ fmpq_mat_charpoly.body (ctx, cp, mat, ()) m Q X := by
  have hmCtx0 := fm_ctxPtrs_unpack
    (by framecalc using hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨oldLen0, oldHd0, oldWs0, hmBuf0⟩ := fm_fmpqPolySlot_withDom_to_buf
    (by framecalc using hmCtx0 : (WithDom (FmpqPolySlot cp) dCp ⋆ _) m)
  obtain ⟨eMat, hMwf, hltM, hmM⟩ := fmpqMatAt_unpack
    (by framecalc using hmBuf0 : (FmpqMatAt st mat M ⋆ _) m)
  have hnLt : M.rows < 2 ^ 28 := fm_qMat_rows_lt_of_sq hsq hltM
  have hnNat : (BitVec.ofNat 64 M.rows).toNat = M.rows := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn1Nat : (BitVec.ofNat 64 M.rows + (1 : BitVec 64)).toNat = M.rows + 1 := by
    change (BitVec.ofNat 64 M.rows + 1#64).toNat = M.rows + 1
    rw [BitVec.toNat_add, hnNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hldR : loadVal m i64 (mat + 8#64) = some (BitVec.ofNat 64 M.rows) :=
    loadVal_cell64 (by framecalc using hmM)
  have hldC : loadVal m i64 (mat + 16#64) = some (BitVec.ofNat 64 M.cols) :=
    loadVal_cell64 (by framecalc using hmM)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hmM)
  have hldArena : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (by framecalc using hmM)
  dsimp only [Func.wp, fmpq_mat_charpoly, fmpq_mat_charpoly_body]; wp_unfold
  refine ⟨BitVec.ofNat 64 M.rows, hldR, BitVec.ofNat 64 M.cols, hldC, ?_⟩
  fbranch hneRC heqRC
  · exact absurd (by rw [hsq]) hneRC
  refine ⟨BitVec.ofNat 64 M.rows, hldR, arena, hldArena, pool, hldPool, ?_⟩
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, oldLen0, oldHd0, oldWs0, dCp, _, harWf, by framecalc using hmBuf0, ?_⟩
  dsimp only; intro rcF ar1 ws1 dCp1 mF hrcF har1Wf hExtAr1 hCons1 _
  constructor
  · intro hrcF1 _ hws1Ge _ hmF; subst hrcF1
    rw [hn1Nat] at hws1Ge
    fbranch h0f hne0f
    · exact absurd h0f (by decide)
    fbranch hn0 hnNz
    · -- `n == 0`: `cp = [1] / 1`
      have h0 : M.rows = 0 := by have := bv64_eq_zero_toNat hn0; rwa [hnNat] at this
      obtain ⟨cPtr, hldC0, hok0, hokD, hokL, hAt1⟩ := fmpq_mat_charpoly_n0_mem (st := st)
        (by omega : 1 ≤ ws1.length)
        (by framecalc using hmF : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ _) mF)
      rw [← charpoly_zero_rows h0] at hAt1
      have hCtx1 := fm_ctxPtrs_pack
        (m := storeMem (storeMem (storeMem mF i64 (cPtr + (0 : BitVec 64) * 8#64) 3#64)
          i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64) (by framecalc using hAt1)
      wp_unfold; refine ⟨cPtr, hldC0, hok0, hokD, hokL, ?_⟩
      exact (hQ 1#64 st ar1 dCp1 _ (Or.inr rfl) hwf (PoolState.Extends.refl st) har1Wf
        hExtAr1 hCons1).1 rfl (by framecalc using hCtx1)
    fbranch hnBig hnSmall
    · have hSlot := withDom_mono_pred
        (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
        (by framecalc using hmF : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ _) mF)
      have hCtx1 := fm_ctxPtrs_pack (m := mF) (by framecalc using hSlot)
      exact (hQ 0#64 st ar1 dCp1 mF (Or.inl rfl) hwf (PoolState.Extends.refl st) har1Wf
        hExtAr1 hCons1).2 rfl (by framecalc using hCtx1)
    have hnLe : M.rows ≤ 0x00FFFFFF := by rw [hnNat] at hnSmall; exact hnSmall
    have hnPos : 0 < M.rows :=
      Classical.byContradiction fun h => hnNz (by rw [show M.rows = 0 by omega]; rfl)
    have hnnPos : 0 < M.rows * M.rows := Nat.mul_pos hnPos hnPos
    have hnnLt : M.rows * M.rows < 2 ^ 48 := by
      have h1 := Nat.mul_le_mul hnLe hnLe
      have h2 : 0x00FFFFFF * 0x00FFFFFF < 2 ^ 48 := by decide
      omega
    have hcntEq : BitVec.ofNat 64 M.rows * BitVec.ofNat 64 M.rows =
        BitVec.ofNat 64 (M.rows * M.rows) := (BitVec.ofNat_mul ..).symm
    have hldTop : loadVal mF i64 (arena + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
      loadVal_cell64 (by unfold FlintArenaAt at hmF; framecalc using hmF)
    refine ⟨BitVec.ofNat 64 ar1.top, hldTop, ?_⟩
    wp_unfold; rw [hcntEq]
    have hal24 : (((if (24 : BitVec 64).toNat =
      0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
        24 := by decide
    have hal16 : (((if (16 : BitVec 64).toNat =
      0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8 =
        16 := by decide
    have halNN : (((if (BitVec.ofNat 64 (M.rows * M.rows) * (16 : BitVec 64)).toNat = 0 then 8
        else (BitVec.ofNat 64 (M.rows * M.rows) * (16 : BitVec 64)).toNat) + 7) / 8) * 8 =
        16 * (M.rows * M.rows) := by
      have hb : (BitVec.ofNat 64 (M.rows * M.rows) * (16 : BitVec 64)).toNat =
          16 * (M.rows * M.rows) := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16 : BitVec 64).toNat = 16 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hb]; split <;> omega
    have halN1 : (((if ((BitVec.ofNat 64 M.rows + 1#64) * (16 : BitVec 64)).toNat = 0 then 8
        else ((BitVec.ofNat 64 M.rows + 1#64) * (16 : BitVec 64)).toNat) + 7) / 8) * 8 =
        16 * (M.rows + 1) := by
      have hb : ((BitVec.ofNat 64 M.rows + 1#64) * (16 : BitVec 64)).toNat = 16 * (M.rows + 1) := by
        change ((BitVec.ofNat 64 M.rows + (1 : BitVec 64)) * (16 : BitVec 64)).toNat =
          16 * (M.rows + 1)
        rw [BitVec.toNat_mul, hn1Nat, show (16 : BitVec 64).toNat = 16 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hb]; split <;> omega
    have hmFrame := arena_enter_frame (by framecalc using hmF : (FlintArenaAt arena ar1 ⋆ _) mF)
    -- 7 bump allocations (`mCur0`, `mNxt0`, `eCur0`, `eNxt0`, `cArr`, `tr`, `negInvK`)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar1.clearRetired, _, ArenaState.Wf.clearRetired har1Wf, by framecalc using hmFrame, ?_⟩
    dsimp only; intro mCur0 m1 hRes1
    obtain ⟨ar2, d1, hwf2, har2Eq, hd1Z, hd1Nz, hmS1⟩ :=
      fmpq_mat_arena_alloc_step (ArenaState.Wf.clearRetired har1Wf) hal24 hRes1
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar2, _, hwf2, by framecalc using hmS1, ?_⟩
    dsimp only; intro mNxt0 m2 hRes2
    obtain ⟨ar3, d2, hwf3, har3Eq, hd2Z, hd2Nz, hmS2⟩ := fmpq_mat_arena_alloc_step hwf2 hal24 hRes2
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar3, _, hwf3, by framecalc using hmS2, ?_⟩
    dsimp only; intro eCur0 m3 hRes3
    obtain ⟨ar4, d3, hwf4, har4Eq, hd3Z, hd3Nz, hmS3⟩ := fmpq_mat_arena_alloc_step hwf3 halNN hRes3
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar4, _, hwf4, by framecalc using hmS3, ?_⟩
    dsimp only; intro eNxt0 m4 hRes4
    obtain ⟨ar5, d4, hwf5, har5Eq, hd4Z, hd4Nz, hmS4⟩ := fmpq_mat_arena_alloc_step hwf4 halNN hRes4
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar5, _, hwf5, by framecalc using hmS4, ?_⟩
    dsimp only; intro cArr m5 hRes5
    obtain ⟨ar6, d5, hwf6, har6Eq, hd5Z, hd5Nz, hmS5⟩ := fmpq_mat_arena_alloc_step hwf5 halN1 hRes5
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar6, _, hwf6, by framecalc using hmS5, ?_⟩
    dsimp only; intro tr m6 hRes6
    obtain ⟨ar7, d6, hwf7, har7Eq, hd6Z, hd6Nz, hmS6⟩ := fmpq_mat_arena_alloc_step hwf6 hal16 hRes6
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar7, _, hwf7, by framecalc using hmS6, ?_⟩
    dsimp only; intro negInvK m7 hRes7
    obtain ⟨ar8, d7, hwf8, har8Eq, hd7Z, hd7Nz, hmS7⟩ := fmpq_mat_arena_alloc_step hwf7 hal16 hRes7
    have hOom7 : wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar1.top)) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) m7 := by
      obtain ⟨hokRel, hCtx⟩ := fmpq_mat_charpoly_oom7_mem
        (ctx := ctx) (pool := pool) (arena := arena) (cp := cp) (oldHd := oldHd0)
        (st := st) (oldLen := oldLen0) (ws1 := ws1) (dCp1 := dCp1)
        (P := FmpqMatAt st mat M ⋆ R) (m7 := m7) hwf8
        har2Eq har3Eq har4Eq har5Eq har6Eq har7Eq har8Eq
        hd1Z hd1Nz hd2Z hd2Nz hd3Z (fun h => ⟨rfl, (hd3Nz h).2⟩)
        hd4Z (fun h => ⟨rfl, (hd4Nz h).2⟩) hd5Z (fun h => ⟨rfl, (hd5Nz h).2⟩)
        hd6Z hd6Nz hd7Z hd7Nz (by framecalc using hmS7)
      wp_unfold; refine ⟨hokRel, ?_⟩
      exact (hQ 0#64 st ar1 dCp1 _ (Or.inl rfl) hwf (PoolState.Extends.refl st) har1Wf
        hExtAr1 hCons1).2 rfl (by framecalc using hCtx)
    refine wp_join_group (ts := []) (fun _ m' => m' = m7)
      (fun _ _ m' hm' => by subst hm'; dsimp only [Blocks.get_here]; exact hOom7)
      (fun Joom hJoom => ?_)
    fbranch h1n h1nn; · exact hJoom () m7 rfl
    fbranch h2n h2nn; · exact hJoom () m7 rfl
    fbranch h3n h3nn; · exact hJoom () m7 rfl
    fbranch h4n h4nn; · exact hJoom () m7 rfl
    fbranch h5n h5nn; · exact hJoom () m7 rfl
    fbranch h6n h6nn; · exact hJoom () m7 rfl
    fbranch h7n h7nn; · exact hJoom () m7 rfl
    obtain ⟨rfl, hmCurEq⟩ := hd1Nz h1nn; obtain ⟨rfl, hmNxtEq0⟩ := hd2Nz h2nn
    obtain ⟨rfl, heCurEq0⟩ := hd3Nz h3nn; obtain ⟨rfl, heNxtEq0⟩ := hd4Nz h4nn
    obtain ⟨rfl, hcArrEq0⟩ := hd5Nz h5nn; obtain ⟨rfl, htrEq0⟩ := hd6Nz h6nn
    obtain ⟨rfl, hnegEq0⟩ := hd7Nz h7nn
    have hmNxtEq : mNxt0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24) := by
      rw [hmNxtEq0, har2Eq]; rfl
    have heCurEq : eCur0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24) := by
      rw [heCurEq0, har3Eq, har2Eq]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    have heNxtEq : eNxt0 =
      ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24 + 16 * (M.rows * M.rows)) := by
      rw [heNxtEq0, har4Eq, har3Eq, har2Eq]
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    have hcArrEq : cArr = ar1.bufPtr + BitVec.ofNat 64
        (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows)) := by
      rw [hcArrEq0, har5Eq, har4Eq, har3Eq, har2Eq]
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    have htrEq : tr = ar1.bufPtr + BitVec.ofNat 64
        (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows) +
          16 * (M.rows + 1)) := by
      rw [htrEq0, har6Eq, har5Eq, har4Eq, har3Eq, har2Eq]
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    have hnegEq : negInvK = ar1.bufPtr + BitVec.ofNat 64
        (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows) +
          16 * (M.rows + 1) + 16) := by
      rw [hnegEq0, har7Eq, har6Eq, har5Eq, har4Eq, har3Eq, har2Eq]
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    -- Convert 7 regions and initialize `m_cur`, `m_nxt` headers
    let dM0 := fun k => inRange mCur0 24 k ∨ inRange eCur0 (16 * (M.rows * M.rows)) k
    let dN0 := fun k => inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (M.rows * M.rows)) k
    obtain ⟨okC0, okC1, okC2, okN0, okN1, okN2, hMatNxt⟩ := fmpq_mat_charpoly_init_mats_mem
      (mCur0 := mCur0) (mNxt0 := mNxt0) (eCur0 := eCur0) (eNxt0 := eNxt0)
      (cArr := cArr) (tr := tr) (negInvK := negInvK) (n := M.rows) (m7 := m7)
      hnnLt hnLe (by framecalc using hmS7)
    have hOomMats : ∀ (stF : PoolState) (dA dB : BitVec 64 → Prop) (mF : Mem 64),
        stF.Wf → st.Extends stF → ((dA = dM0 ∧ dB = dN0) ∨ (dA = dN0 ∧ dB = dM0)) →
        (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ MemDom dA ⋆ MemDom dB ⋆
         BigRatSlotsAt cArr (M.rows + 1) ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
         WithDom (FmpqPolySlot cp) dCp1 ⋆ FmpqMatAt stF mat M ⋆ MemDom ar1.retired ⋆ R) mF →
        wp Γ Q X
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
           Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar1.top)) (Arg.var p.fst)
             (Expr.ret (Arg.imm 0, ()))) mF := by
      intro stF dA dB mF hwfF hExtF hSw hmF
      have hcF :=
        fm_ctxPtrs_unpack (by framecalc using hmF : (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆
          _) mF)
      have hD5 := bigRatSlotsAt_to_memDom_sep (by omega : 16 * (M.rows + 1) ≤ 2 ^ 64)
        (by framecalc using hcF : (BigRatSlotsAt cArr (M.rows + 1) ⋆ _) mF)
      have hD6 := bigRatSlot_to_memDom_sep (by framecalc using hD5 : (BigRat.Slot tr ⋆ _) mF)
      have hD7 := bigRatSlot_to_memDom_sep (by framecalc using hD6 : (BigRat.Slot negInvK ⋆ _) mF)
      obtain ⟨hokRel, hmRel⟩ := fmpq_mat_charpoly_release7_mats
        (arena := arena) (dCur := dA) (dNxt := dB) (m := mF) hwf8
        har2Eq har3Eq har4Eq har5Eq har6Eq har7Eq har8Eq
        hmCurEq hmNxtEq heCurEq heNxtEq hcArrEq htrEq hnegEq
        (by rcases hSw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
            · exact Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩)
        (by framecalc using hD7)
      have hCtxF := fm_ctxPtrs_pack
        (m := storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) (by framecalc using hmRel)
      wp_unfold; refine ⟨hokRel, ?_⟩
      exact (hQ 0#64 stF ar1 dCp1 _ (Or.inl rfl) hwfF hExtF har1Wf hExtAr1 hCons1).2 rfl
        (by framecalc using hCtxF)
    wp_unfold; refine ⟨okC0, okC1, okC2, okN0, okN1, okN2, ?_⟩
    -- `fmpq_mat_set(m_cur, mat)`
    refine wp_call_spec hMatSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, M, M.rows, M.rows, dM0, _, hwf, by omega, by omega, by omega, by rw [← hsq]; omega,
      by framecalc using hMatNxt, ?_⟩
    dsimp only; intro rcSet mSet hrcSet
    have hrcSet1 : rcSet = 1#64 := by simpa [hsq] using hrcSet
    constructor
    · intro hrc1 hmSet; subst hrc1
      fbranch h0s hne0s; · exact absurd h0s (by decide)
      -- Split `c_arr[0..n]` into `c_arr[0..n-2]`, `c_arr[n-1]`, `c_arr[n]`
      have hcSplit : BigRatSlotsAt cArr (M.rows + 1) =
          (BigRatSlotsAt cArr (M.rows - 1) ⋆
           BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (M.rows - 1))) ⋆
           BigRat.Slot (cArr + BitVec.ofNat 64 (16 * M.rows))) := by
        have hsum : M.rows + 1 = (M.rows - 1) + (1 + 1) := by omega
        conv =>
          lhs; rw [hsum, bigRatSlotsAt_add]
          arg 2; rw [bigRatSlotsAt_add]
          simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
        simp only [sep_assoc]
        have hptrS : cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + 16#64 =
            cArr + BitVec.ofNat 64 (16 * M.rows) := by
          change cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + BitVec.ofNat 64 16 = _
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        rw [hptrS]
      rw [hcSplit] at hmSet
      obtain ⟨hokCn1, hokCn2, hmCn⟩ := bigRat_slot_store (hn := 3#64) (hd := 3#64)
        (by framecalc using hmSet : (BigRat.Slot (cArr + BitVec.ofNat 64 (16 * M.rows)) ⋆ _) mSet)
      have hCnAt := bigRat_atRat_pack (st := st) (q := (1 : Rat))
        (m := storeMem (storeMem mSet i64 (cArr + BitVec.ofNat 64 (16 * M.rows)) 3#64)
          i64 (cArr + BitVec.ofNat 64 (16 * M.rows) + 8#64) 3#64)
        (BigInt.Denotes.one st) (BigInt.Denotes.one st) hmCn
      have hptrCn : cArr + BitVec.ofNat 64 M.rows * (16 : BitVec 64) =
          cArr + BitVec.ofNat 64 (16 * M.rows) := by
        change cArr + BitVec.ofNat 64 M.rows * 16#64 = _
        rw [bv64_ptr_add_mul16, hnNat]
      have hctxTr := fm_ctxPtrs_pack
        (m := storeMem (storeMem mSet i64 (cArr + BitVec.ofNat 64 (16 * M.rows)) 3#64)
          i64 (cArr + BitVec.ofNat 64 (16 * M.rows) + 8#64) 3#64) (by framecalc using hCnAt)
      wp_unfold; rw [hptrCn]; refine ⟨hokCn1, hokCn2, ?_⟩
      -- `fmpq_mat_trace(ctx, tr, m_cur)`
      refine wp_call_spec hMatTrace ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar8, M, dM0, _, hwf, hwf8, hsq, by framecalc using hctxTr, ?_⟩
      dsimp only; intro rcTr stTr mTr hrcTr hwfTr hExtTr
      constructor
      · intro hrcTr1 hmTr; subst hrcTr1
        fbranch h0t hne0t; · exact absurd h0t (by decide)
        obtain ⟨tn, td, hdtn, hdtd, hmTrU⟩ := bigRat_atRat_unpack
          (by framecalc using hmTr : (BigRat.AtRat stTr tr (qMatTrace M) ⋆ _) mTr)
        have hldTn : loadVal mTr i64 tr = some tn := loadVal_cell64 (by framecalc using hmTrU)
        have hmTrCtx := fm_ctxPtrs_unpack
          (by framecalc using hmTrU : (FlintPolyCtxPtrs ctx pool arena stTr ar8 ⋆ _) mTr)
        wp_unfold; refine ⟨tn, hldTn, ?_⟩
        -- `bi_neg(pool, tr->num)`
        refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨stTr, (BigRat.ofRat (qMatTrace M)).num, _, hwfTr, hdtn,
          by framecalc using hmTrCtx, ?_⟩
        dsimp only; intro negTr stNeg mNeg hwfNeg hExtTN hNegRes hmNeg
        have hExt0N := PoolState.Extends.trans hExtTr hExtTN
        fbranch hneg0 hnegNz
        · have h1 := fm_withDom_to_memDom_sep
            (by framecalc using hmNeg : (WithDom (FmpqMatAt stTr mCur0 M) dM0 ⋆ _) mNeg)
          have h2 := fm_withDom_to_memDom_sep
            (by framecalc using h1 : (WithDom (FmpqMatSlot mNxt0 M.rows M.rows) dN0 ⋆ _) mNeg)
          have h3 := bigRat_atRat_to_slot_sep
            (by framecalc using h2 : (BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * M.rows)) 1 ⋆
              _) mNeg)
          have h4 : (BigRat.Slot tr ⋆ _) mNeg :=
            bigRat_atRat_to_slot_sep (bigRat_atRat_pack (st := stTr) (q := qMatTrace M) hdtn hdtd
              (by framecalc using h3 : (cell64 tr tn ⋆ cell64 (tr + 8#64) td ⋆ _) mNeg))
          have h5 : (BigRatSlotsAt cArr (M.rows + 1) ⋆
              (BigRat.Slot tr ⋆ BiPool.At pool stNeg ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               FlintArenaAt arena ar8 ⋆ MemDom dM0 ⋆ MemDom dN0 ⋆ BigRat.Slot negInvK ⋆
               WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ FmpqMatAt st mat M ⋆
               MemDom ar1.retired ⋆ R)) mNeg := by rw [hcSplit]; framecalc using h4
          have h6 := sep_mono (P' := FmpqMatAt stNeg mat M)
            (fun _ h => FmpqMatAt.mono hExt0N h)
            (by framecalc using h5 : (FmpqMatAt st mat M ⋆ _) mNeg)
          have h7 := withDom_mono_pred
            (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
            (by framecalc using h6 : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ _) mNeg)
          have h8 := fm_ctxPtrs_pack (m := mNeg) (by framecalc using h7)
          exact hOomMats stNeg dM0 dN0 mNeg hwfNeg hExt0N (Or.inl ⟨rfl, rfl⟩)
            (by framecalc using h8)
        · rcases hNegRes with h0 | hNegDen
          · exact absurd h0 hnegNz
          obtain ⟨hokN1, hldTd1, hokN2, hArrNeg⟩ := fmpq_mat_charpoly_neg_tr_mem
            (cArr := cArr) (tr := tr) (n := M.rows) (qTr := qMatTrace M) (mNeg := mNeg)
            hnPos hExt0N hExtTN hdtn hdtd hNegDen (by framecalc using hmNeg)
          have hCurN := sep_mono (P' := WithDom (FmpqMatAt stNeg mCur0 M) dM0)
            (fun _ h => fm_fmpqMatAt_withDom_mono hExtTN h)
            (by framecalc using hArrNeg :
              (WithDom (FmpqMatAt stTr mCur0 M) dM0 ⋆ _)
                (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1))) negTr)
                  i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + 8#64) td))
          have hMatN := sep_mono (P' := FmpqMatAt stNeg mat M)
            (fun _ h => FmpqMatAt.mono hExt0N h)
            (by framecalc using hCurN :
              (FmpqMatAt st mat M ⋆ _)
                (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1))) negTr)
                  i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + 8#64) td))
          have hArr2 := fm_ctxPtrs_pack
            (m := storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1))) negTr)
              i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + 8#64) td) (by framecalc using hMatN)
          have hptrNm1 : cArr + (BitVec.ofNat 64 M.rows - (1 : BitVec 64)) * (16 : BitVec 64) =
              cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) := by
            change cArr + (BitVec.ofNat 64 M.rows - 1#64) * 16#64 = _
            rw [bv64_ptr_add_mul16,
              BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnNat]; exact hnPos), hnNat]; rfl
          wp_unfold; rw [hptrNm1]; refine ⟨hokN1, td, hldTd1, hokN2, ?_⟩
          -- Chain: Faddeev-LeVerrier loop → LCM loop → Scaling + Canonicalise + Release7!
          refine fmpq_mat_charpoly_fl_loop_wp hBrAdd hBrMul hFromI64 hMatMul hMatTrace
            (ctx := ctx) (pool := pool) (arena := arena) (savedTop := BitVec.ofNat 64 ar1.top)
            (mat := mat) (mCur0 := mCur0) (mNxt0 := mNxt0) (cArr := cArr) (tr := tr)
            (negInvK := negInvK) (st := stNeg) (ar8 := ar8) (M := M) (dM0 := dM0) (dN0 := dN0)
            (R := WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ MemDom ar1.retired ⋆ R)
            (Q := Q) (X := X)
            hwfNeg hwf8 hMwf hsq hnPos hnLe
            (fun stF dA dB mF hwfF hExtNF hSw hmF => by
              have hSlot := withDom_mono_pred
                (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
                (by framecalc using hmF : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆
                  _) mF)
              exact hOomMats stF dA dB mF hwfF (PoolState.Extends.trans hExt0N hExtNF) hSw
                (by framecalc using hSlot))
            ?_ (by framecalc using hArr2)
          intro stFL cs dA dB mFL hwfFL hExtNFL hcsLen hcsEq hSw hmFL
          exact fmpq_mat_charpoly_post_fl_wp hGcd hDivMod hMul hCanon
            (ctx := ctx) (pool := pool) (arena := arena) (cp := cp) (mat := mat)
            (oldHd := oldHd0) (oldLen := oldLen0) (dA := dA) (dB := dB) (R := R) (mFL := mFL)
            hwfFL (PoolState.Extends.trans hExt0N hExtNFL) har1Wf hExtAr1 hCons1 hwf8
            hnPos hnLe hcsLen hcsEq hws1Ge
            har2Eq har3Eq har4Eq har5Eq har6Eq har7Eq har8Eq
            hmCurEq hmNxtEq heCurEq heNxtEq hcArrEq htrEq hnegEq
            (by rcases hSw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
                · exact Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩)
            (fun stF mF hwfF hExtF hmF => hOomMats stF dA dB mF hwfF hExtF hSw hmF)
            (by framecalc using hmFL) hQ
      · intro hrcTr0 hmTr; subst hrcTr0
        have h1 := fm_withDom_to_memDom_sep
          (by framecalc using hmTr : (WithDom (FmpqMatAt stTr mCur0 M) dM0 ⋆ _) mTr)
        have h2 := fm_withDom_to_memDom_sep
          (by framecalc using h1 : (WithDom (FmpqMatSlot mNxt0 M.rows M.rows) dN0 ⋆ _) mTr)
        have h3 := bigRat_atRat_to_slot_sep
          (by framecalc using h2 : (BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * M.rows)) 1 ⋆
            _) mTr)
        have h4 : (BigRatSlotsAt cArr (M.rows + 1) ⋆
            (FlintPolyCtxPtrs ctx pool arena stTr ar8 ⋆ BigRat.Slot tr ⋆ MemDom dM0 ⋆ MemDom dN0 ⋆
             BigRat.Slot negInvK ⋆ WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆
             FmpqMatAt st mat M ⋆ MemDom ar1.retired ⋆ R)) mTr := by
               rw [hcSplit]; framecalc using h3
        have h5 := sep_mono (P' := FmpqMatAt stTr mat M)
          (fun _ h => FmpqMatAt.mono hExtTr h)
          (by framecalc using h4 : (FmpqMatAt st mat M ⋆ _) mTr)
        have h6 := withDom_mono_pred
          (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
          (by framecalc using h5 : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ _) mTr)
        fbranch h0t hne0t
        · exact hOomMats stTr dM0 dN0 mTr hwfTr hExtTr (Or.inl ⟨rfl, rfl⟩) (by framecalc using h6)
        · exact absurd rfl hne0t
    · intro hrc0 _; exact absurd (hrc0.symm.trans hrcSet1) (by decide)
  · intro hrcF0 _ _ hmF; subst hrcF0
    fbranch h0f hne0f
    · have hSlot := withDom_mono_pred
        (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
        (by framecalc using hmF : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 oldWs0) dCp ⋆ _) mF)
      have hCtx := fm_ctxPtrs_pack (m := mF) (by framecalc using hSlot)
      exact (hQ 0#64 st ar dCp mF (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dCp)).2 rfl
        (by framecalc using hCtx)
    · exact absurd rfl hne0f

/-- Exact Faddeev-LeVerrier characteristic polynomial WP soundness (`fmpq_mat_charpoly`). -/
theorem fmpq_mat_charpoly_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hFit : Γ.Has "fmpq_mat_poly_fit_length" fmpqMatPolyFitLengthSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    (hMatSet : Γ.Has "fmpq_mat_set" fmpqMatSetSpec)
    (hMatMul : Γ.Has "fmpq_mat_mul" fmpqMatMulPtrsSpec)
    (hMatTrace : Γ.Has "fmpq_mat_trace" fmpqMatTracePtrsSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec) (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec) (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec) :
    ∀ xs m Q X, fmpqMatCharpolySpec xs m Q X → Func.wp Γ fmpq_mat_charpoly.body xs m Q X := by
  rintro ⟨ctx, cp, mat, ⟨⟩⟩ m Q X ⟨st, ar, M, dCp, R, hwf, harWf, hsq, hm, hQ⟩
  obtain ⟨pool, arena, hmP⟩ := fm_ctxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  refine fmpq_mat_charpoly_ptrs_wp Γ hAlloc hFit hCanon hMatSet hMatMul hMatTrace hFromI64 hNeg
    hMul hDivMod hGcd hBrAdd hBrMul (pool := pool) (arena := arena) (dCp := dCp) (R := R)
    hwf harWf hsq (by framecalc using hmP) ?_
  intro rc st' ar' dCp' m' hrc hwf' hExt har' hExtAr hCons
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · have h := fm_ctxPtrs_to_at (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
      (WithDom (FmpqPolyAt st' cp (charpoly M)) dCp' ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    exact (hQ rc st' ar' dCp' m' hrc hwf' hExt har' hExtAr hCons).1 h1 (by framecalc using h)
  · have h := fm_ctxPtrs_to_at (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
      (WithDom (FmpqPolySlot cp) dCp' ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    exact (hQ rc st' ar' dCp' m' hrc hwf' hExt har' hExtAr hCons).2 h0 (by framecalc using h)

/-- Calcium-dependency `CaPolyCtxPtrs`-preserving WP soundness for `fmpq_mat_charpoly`. -/
theorem fmpq_mat_charpoly_ca_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hFit : Γ.Has "fmpq_mat_poly_fit_length" fmpqMatPolyFitLengthSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    (hMatSet : Γ.Has "fmpq_mat_set" fmpqMatSetSpec)
    (hMatMul : Γ.Has "fmpq_mat_mul" fmpqMatMulPtrsSpec)
    (hMatTrace : Γ.Has "fmpq_mat_trace" fmpqMatTracePtrsSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec) (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec) (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec) :
    ∀ xs m Q X, CaDeps.fmpqMatCharpolyCtxSpec xs m Q X →
      Func.wp Γ fmpq_mat_charpoly.body xs m Q X := by
  rintro ⟨ctx, cp, mat, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, M, R, hwf, harWf, hMwf, hsq, hm, hQ⟩
  have hCp := charpoly_isCharpoly hMwf hsq
  change (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyEmptySlot cp ⋆
    FmpqMatAt st mat M ⋆ R) m at hm
  have hmSlot : (FmpqPolySlot cp ⋆ (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpqMatAt st mat M ⋆ R)) m :=
    sep_mono (fun _ ⟨cPtr, hd, hC⟩ => ⟨0, cPtr, hd, 0, [], Nat.le_refl _, rfl, by omega,
      by framecalc using hC⟩) (by framecalc using hm : (FmpqPolyEmptySlot cp ⋆ _) m)
  obtain ⟨dCp, hmDom⟩ := withDom_intro hmSlot
  refine fmpq_mat_charpoly_ptrs_wp Γ hAlloc hFit hCanon hMatSet hMatMul hMatTrace hFromI64 hNeg
    hMul hDivMod hGcd hBrAdd hBrMul (pool := pool) (arena := arena) (dCp := dCp) (R := R)
    hwf harWf hsq (by framecalc using hmDom) ?_
  intro rc st' ar' dCp' m' hrc hwf' hExt har' hExtAr _
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · have h := withDom_elim
      (by framecalc using hm' : (WithDom (FmpqPolyAt st' cp (charpoly M)) dCp' ⋆
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    refine (hQ rc st' ar' (charpoly M) m' hrc ⟨hwf', hExt, har', hExtAr⟩).1 h1 rfl
      hCp.2.2.1 hCp.2.2.2.1 ?_
    change (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' cp (charpoly M) ⋆
      FmpqMatAt st' mat M ⋆ R) m'; framecalc using h
  · have h := withDom_elim (by framecalc using hm' : (WithDom (FmpqPolySlot cp) dCp' ⋆
      (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    refine (hQ rc st' ar' [] m' hrc ⟨hwf', hExt, har', hExtAr⟩).2 h0 ?_
    change (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot cp ⋆
      FmpqMatAt st' mat M ⋆ R) m'; framecalc using h

#assert_std3 fmpq_mat_charpoly_wp
#assert_std3 fmpq_mat_charpoly_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
