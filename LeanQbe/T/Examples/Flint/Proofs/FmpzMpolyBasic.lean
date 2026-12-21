/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation

/-!
# FrameCalc WP Proofs for FLINT `fmpz_mpoly` Basic Ops (`Flint/Proofs/FmpzMpolyBasic.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `6` core `fmpz_mpoly` operations (`15`, `18`–`20`, `22`, `30`):
* `fmpz_mpoly_set` (aliasing-safe `res = a` ∨ `res ≠ a`, zero-realloc fast-path)
* `fmpz_mpoly_equal` (dual-mode disjoint ∨ aliased `a = b`)
* `fmpz_mpoly_content` (exact integer content `gcd_i |c_i|`, `WithDom`/`AtCap`-preserving)
* `fmpz_mpoly_scalar_divexact_fmpz` (in-place exact division by `c ≠ 0`)
* `fmpz_mpoly_neg` (aliasing-safe `res = -a`, zero-realloc when `res = a` or enough room)
* `fmpz_mpoly_primitive_part_inplace` (positive-lead primitive part `k * P' = P`).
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
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 0. Zero-Solver Arithmetic, List & Bundled-Frame Helpers -/

private def mbHdr (p c e : BitVec 64) (len alloc nv : Nat) : Mem 64 → Prop :=
  cell64 p c ⋆ cell64 (p + 8#64) e ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 len) ⋆
  cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)

private theorem mbHdr_load_c {p c e : BitVec 64} {len alloc nv : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (mbHdr p c e len alloc nv ⋆ R) m) : loadVal m i64 p = some c := by
  unfold mbHdr at h; exact loadVal_cell64 (fperm% h)

private theorem mbHdr_load_e {p c e : BitVec 64} {len alloc nv : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (mbHdr p c e len alloc nv ⋆ R) m) : loadVal m i64 (p + 8#64) = some e := by
  unfold mbHdr at h; exact loadVal_cell64 (fperm% h)

private theorem mbHdr_load_len {p c e : BitVec 64} {len alloc nv : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (mbHdr p c e len alloc nv ⋆ R) m) :
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 len) := by
  unfold mbHdr at h; exact loadVal_cell64 (fperm% h)

private theorem mbHdr_load_nv {p c e : BitVec 64} {len alloc nv : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (mbHdr p c e len alloc nv ⋆ R) m) :
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nv) := by
  unfold mbHdr at h; exact loadVal_cell64 (fperm% h)

private theorem mbHdr_store_len {p c e : BitVec 64} {len alloc nv : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (mbHdr p c e len alloc nv ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
      (cell64 p c ⋆ cell64 (p + 8#64) e ⋆ cell64 (p + 16#64) v ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R)
        (storeMem m i64 (p + 16#64) v) := by
  unfold mbHdr at h
  obtain ⟨hst, hm'⟩ := store_cell64 (m := m) v (fperm% h :
    (cell64 (p + 16#64) (BitVec.ofNat 64 len) ⋆ _) m)
  exact ⟨hst, fperm% hm'⟩

private theorem mb_len_lt58 {n m t : Nat} (h1 : m = n) (h2 : m + t < 2 ^ 56) : n < 2 ^ 58 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (h1 ▸ Nat.le_add_right m t) h2) (by decide)

private theorem mb_len_lt58_cap {n m t alloc : Nat} (h1 : m = n) (h2 : m + t = alloc)
    (h3 : alloc < 2 ^ 56) : n < 2 ^ 58 :=
  mb_len_lt58 h1 (h2.symm ▸ h3)

private theorem mb_ofNat_lt58 {n m t : Nat} (h1 : m = n) (h2 : m + t < 2 ^ 56) :
    (BitVec.ofNat 64 n).toNat = n :=
  fk_ofNat58 (mb_len_lt58 h1 h2)

private theorem mb_ofNat_cap {n m t alloc : Nat} (h1 : m = n) (h2 : m + t = alloc)
    (h3 : alloc < 2 ^ 56) : (BitVec.ofNat 64 n).toNat = n :=
  fk_ofNat58 (mb_len_lt58_cap h1 h2 h3)

private theorem mb_add1_lt58 {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 58) :
    (i + 1#64).toNat = i.toNat + 1 :=
  fk_add1_tn (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) (fk_lt64_58 hn))

private theorem mb_lt_append_left {α : Type _} {xs ys : List α} {i n : Nat}
    (hi : i < n) (h : xs.length = n) : i < (xs ++ ys).length := by
  rw [List.length_append, h]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right n ys.length)

private theorem mb_le_of_add_eq {a b c : Nat} (h : a + b = c) : a ≤ c :=
  h ▸ Nat.le_add_right a b

private theorem mb_eq_zero_of_bv64 {n : Nat} (h : (BitVec.ofNat 64 n).toNat = n)
    (hz : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  rw [← h, hz]; rfl

private theorem mb_getElem_of_drop_eq {α : Type _} {xs ys : List α} {i : Nat}
    (hx : i < xs.length) (hy : i < ys.length) (hdrop : xs.drop i = ys.drop i) :
    xs[i]'hx = ys[i]'hy := by
  have h1 := congrArg List.head? hdrop
  rw [List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy] at h1
  exact Option.some.inj h1

private theorem mb_set_drop_succ {α : Type _} {xs ys : List α} {i : Nat} {v : α}
    (hdrop : xs.drop i = ys.drop i) :
    (xs.set i v).drop (i + 1) = ys.drop (i + 1) := by
  rw [List.drop_set_of_lt (Nat.lt_succ_self i), Nat.succ_eq_add_one,
    ← List.drop_drop, ← List.drop_drop, hdrop]

private theorem mb_set_take_denotes {st st' : PoolState} {hsL : List (BitVec 64)}
    {ts : List MpolyTerm} {f : MpolyTerm → Int} {i : Nat} {qh : BitVec 64}
    (hExt : st.Extends st') (hlenL : hsL.length = ts.length) (hi : i < ts.length)
    (hpref : BigIntListDenotes st (hsL.take i) ((ts.take i).map f))
    (hdq : BigInt.Denotes st' qh (f (ts[i]'hi))) :
    BigIntListDenotes st' ((hsL.set i qh).take (i + 1)) ((ts.take (i + 1)).map f) := by
  have hiL : i < hsL.length := hlenL.symm ▸ hi
  have hiSet : i < (hsL.set i qh).length := (List.length_set).symm ▸ hiL
  rw [List.take_succ_eq_append_getElem hiSet, List.take_succ_eq_append_getElem hi,
    List.map_append, List.map_cons, List.map_nil, List.getElem_set_self,
    List.take_set_of_le (Nat.le_refl i)]
  exact BigIntListDenotes.append (BigIntListDenotes.mono hExt hpref) ⟨hdq, trivial⟩

private theorem mb_row_slice_len {es row : List (BitVec 32)} {i n nv : Nat}
    (hes : es.length = n * nv) (hi : i < n) (hrow : row.length = nv) :
    (es.take (i * nv) ++ row ++ es.drop (i * nv + nv)).length = n * nv := by
  have hle : i * nv + nv ≤ n * nv := fk_row_le hi
  have hle0 : i * nv ≤ n * nv := Nat.le_trans (Nat.le_add_right _ _) hle
  rw [List.length_append, List.length_append, List.length_take_of_le (hes.symm ▸ hle0),
    List.length_drop, hes, hrow, Nat.add_sub_of_le hle]

private theorem mb_row_slice_take_le {es enc eTail : List (BitVec 32)} {i nA nR nv : Nat}
    (hes : es.length = nR * nv) (hi : i < nA) (hnAR : nA ≤ nR) (henc : enc.length = nA * nv)
    (htk : es.take (i * nv) = enc.take (i * nv))
    (row : List (BitVec 32))
    (hrowDef : row = ((enc ++ eTail).drop (i * nv)).take nv)
    (hrowLen : row.length = nv) :
    (es.take (i * nv) ++ row ++ es.drop (i * nv + nv)).take ((i + 1) * nv) =
      enc.take ((i + 1) * nv) := by
  have hleA : i * nv + nv ≤ nA * nv := fk_row_le hi
  have hle0A : i * nv ≤ nA * nv := Nat.le_trans (Nat.le_add_right _ _) hleA
  have hleR : i * nv + nv ≤ nR * nv := fk_row_le (Nat.lt_of_lt_of_le hi hnAR)
  have hle0R : i * nv ≤ nR * nv := Nat.le_trans (Nat.le_add_right _ _) hleR
  have hprefLen : (es.take (i * nv) ++ row).length = i * nv + nv := by
    rw [List.length_append, List.length_take_of_le (hes.symm ▸ hle0R), hrowLen]
  have hrowEq : row = (enc.drop (i * nv)).take nv := by
    rw [hrowDef, List.drop_append_of_le_length (henc.symm ▸ hle0A),
      List.take_append_of_le_length
        (by rw [List.length_drop, henc]; exact Nat.le_sub_of_add_le' hleA)]
  rw [Nat.add_mul, Nat.one_mul, List.take_left' hprefLen, htk, hrowEq, ← List.take_add]

private theorem mb_conserves_retire2 {ar : ArenaState} {dRes : BitVec 64 → Prop}
    {resPtr cR eR : BitVec 64} {nC nE : Nat}
    (hDR : ∀ k, dRes k ↔ inRange resPtr 40 k ∨ inRange cR nC k ∨ inRange eR nE k) :
    ar.Conserves
      ((ar.retire (inRange cR nC)).retire (inRange eR nE)) dRes (inRange resPtr 40) := by
  intro k
  dsimp only [ArenaState.retire, ArenaState.Delta]
  rw [Nat.sub_self]
  simp only [inRange_zero, hDR k]
  constructor
  · rintro (hr | (hret | hc) | he)
    · exact Or.inl (Or.inl hr)
    · exact Or.inr (Or.inl hret)
    · exact Or.inl (Or.inr (Or.inl hc))
    · exact Or.inl (Or.inr (Or.inr he))
  · rintro ((hr | hc | he) | hret | hf)
    · exact Or.inl hr
    · exact Or.inr (Or.inl (Or.inr hc))
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl (Or.inl hret))
    · exact False.elim hf

private theorem mb_inline_neg1 {st : PoolState} :
    BigInt.Denotes st (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) (-1) :=
  Or.inl ⟨⟨by decide, by decide⟩, by decide⟩

private theorem mb_denotes_neg_abs {z : Int} (hlt : z < 0) : -z = (z.natAbs : Int) := by
  cases z with
  | ofNat n => exact absurd hlt (Int.not_lt.mpr (Int.natCast_nonneg n))
  | negSucc _ => rfl

private theorem mb_denotes_pos_abs {z : Int} (hge : 0 ≤ z) : z = (z.natAbs : Int) := by
  cases z with
  | ofNat _ => rfl
  | negSucc n => exact absurd (Int.negSucc_lt_zero n) (Int.not_lt.mpr hge)

private theorem mb_neg_lt_zero {z : Int} (h : 0 < z) : -z < 0 := by
  rw [← Int.neg_zero]; exact Int.neg_lt_neg h

private theorem mb_lead_div_neg_pos {c0 : Int} {g : Nat} (hg : 0 < g) (hc0 : c0 < 0)
    (hdvd : (-(g : Int)) ∣ c0) : 0 < c0.ediv (-(g : Int)) := by
  obtain ⟨k, hk⟩ := hdvd
  have hgPos : (0 : Int) < (g : Int) := Int.natCast_pos.mpr hg
  have hnegLt : -(g : Int) < 0 := mb_neg_lt_zero hgPos
  have hnegNe : -(g : Int) ≠ 0 := Int.ne_of_lt hnegLt
  have hq : c0.ediv (-(g : Int)) = k := by
    rw [hk]; exact Int.mul_ediv_cancel_left k hnegNe
  rw [hq]
  exact Int.lt_of_not_ge fun hle =>
    Int.not_lt.mpr (Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt hnegLt) hle) (hk ▸ hc0)

private theorem mb_lead_div_pos {c0 : Int} {g : Nat} (hg : 0 < g) (hc0 : 0 < c0)
    (hdvd : (g : Int) ∣ c0) : 0 < c0.ediv (g : Int) := by
  obtain ⟨k, hk⟩ := hdvd
  have hgPos : (0 : Int) < (g : Int) := Int.natCast_pos.mpr hg
  have hgNe : (g : Int) ≠ 0 := Int.ne_of_gt hgPos
  have hq : c0.ediv (g : Int) = k := by
    rw [hk]; exact Int.mul_ediv_cancel_left k hgNe
  rw [hq]
  exact Int.lt_of_not_ge fun hle =>
    Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hgPos) hle) (hk ▸ hc0)

private theorem mb_bi_is_neg_true {z : Int} (h : (if z < 0 then 1#64 else 0#64) ≠ 0#64) :
    z < 0 := by
  by_cases hz : z < 0
  · exact hz
  · rw [ite_eq_right hz] at h; exact absurd rfl h

private theorem mb_bi_is_neg_false {z : Int} (h : (if z < 0 then 1#64 else 0#64) = 0#64) :
    0 ≤ z := by
  by_cases hz : z < 0
  · rw [ite_eq_left hz] at h; exact absurd h (by decide)
  · exact Int.not_lt.mp hz

private theorem mb_int_pos_of_nonneg_ne {z : Int} (hge : 0 ≤ z) (hne : z ≠ 0) : 0 < z :=
  Int.lt_of_not_ge fun hle => hne (Int.le_antisymm hle hge)

private theorem mpolyContent_foldl_one : ∀ ts : List MpolyTerm,
    ts.foldl (fun g t => Nat.gcd g t.coeff.natAbs) 1 = 1
  | [] => rfl
  | _ :: ts => by simp only [List.foldl_cons, Nat.gcd_one_left, mpolyContent_foldl_one ts]

private theorem mpolyContent_foldl_step (ts : List MpolyTerm) (i : Nat) (hi : i < ts.length) :
    (ts.take (i + 1)).foldl (fun g t => Nat.gcd g t.coeff.natAbs) 0 =
      Nat.gcd ((ts.take i).foldl (fun g t => Nat.gcd g t.coeff.natAbs) 0)
        (ts[i]'hi).coeff.natAbs := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]; rfl

private theorem int_ediv_neg_one (a : Int) : a.ediv (-1) = -a := by
  have h1 : (-1 : Int) ≠ 0 := by decide
  have h2 : a = (-1) * (-a) := by rw [Int.neg_mul_neg, Int.one_mul]
  have h3 : a.ediv (-1) = ((-1 : Int) * (-a)) / (-1) := by
    change a / (-1) = ((-1 : Int) * (-a)) / (-1); rw [← h2]
  rw [h3]
  exact Int.mul_ediv_cancel_left (-a) h1

private theorem mpolyScalarDivSpec_one (P : FmpzMpoly) : mpolyScalarDivSpec P 1 = P := by
  unfold mpolyScalarDivSpec
  cases P with
  | mk nv ts =>
    dsimp only; congr 1
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.map_cons]
      cases t with
      | mk c e =>
        dsimp only
        have hc : c.ediv 1 = c := Int.ediv_one c
        rw [hc, ih]

/-! ## 2. `fmpz_mpoly_set` (`15`) & `fmpz_mpoly_equal` (`18`) -/

public section

/-- `fmpz_mpoly_set(arena, res, a) -> {0, 1}`: aliasing-safe copy `res = A`, zero-realloc when
`res = a` or `(nvRes = A.nvars ∧ A.terms.length ≤ allocRes)`. -/
theorem fmpz_mpoly_set_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolySetSpec xs m Q X → Func.wp Γ fmpz_mpoly_set.body xs m Q X := by
  rintro ⟨arena, resPtr, aPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, A, nvRes, allocRes, allocA, dRes, dA, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_set, fmpz_mpoly_set_body]
  fbranch hEqPtr hNePtr
  · subst hEqPtr
    unfold FmpzMpolyUnaryCapPre at hm
    simp only [↓reduceIte] at hm
    have hm0 : ((fun m1 =>
          nvRes = A.nvars ∧ WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes m1) ⋆
        (FlintArenaAt arena ar ⋆ R)) m := fperm% hm
    rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨_, hAt⟩, hr⟩
    have hmPost : (FlintArenaAt arena ar ⋆
        FmpzMpolyUnaryCapPost st resPtr resPtr A A allocRes allocA dRes dA ⋆ R) m := by
      unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest
      simp only [↓reduceIte]
      have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hr⟩
      fperm h12
    exact (hQ 1#64 ar allocRes dRes m (Or.inr rfl) hwfAr (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)).1 rfl hmPost
  · unfold FmpzMpolyUnaryCapPre at hm
    simp only [hNePtr, ↓reduceIte] at hm
    obtain ⟨cA, eA, hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, hltA, hetA,
      hesABytesLt, hdenA, hDA, hflatA⟩ := fmpzMpolyRawAtCap_withDom_unpack
      (by have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
            (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
              R)) m :=
            fperm% hm
          exact withDom_mono_pred (fun _ ha => ha.2) h)
    have hcanA : mpolyIsCanonical A := by
      have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
          (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
            R)) m :=
        fperm% hm
      rcases sep_iff.mp h with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have hBufRes : ∃ nR csR esR, csR.length = allocRes ∧
        (WithDom (FmpzMpolyBufAt resPtr nvRes nR csR esR) dRes ⋆
         (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m := by
      have h : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
          (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m := fperm% hm
      rcases sep_iff.mp h with ⟨m1, m2, hu, hd, ⟨⟨nR, csR, esR, hlenR, hbuf⟩, hdom⟩, hr⟩
      exact ⟨nR, csR, esR, hlenR, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hr⟩⟩
    obtain ⟨nR, csR, esR, hcsRLen, hmBufRes⟩ := hBufRes
    obtain ⟨cR, eR, hnRle, hcsRLt, hnvRLt, hesRLen, hesRBytesLt, hDR, hflatR⟩ :=
      fmpzMpolyBufAt_withDom_unpack hmBufRes
    have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := fk_ofNat64 hnvALt
    have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := fk_ofNat64 hnvRLt
    have hlenALt58 : A.terms.length < 2 ^ 58 := mb_len_lt58_cap hlenA halA hltA
    have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := fk_ofNat58 hlenALt58
    have hldNvA : loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) :=
      loadVal_cell64 (fperm% hflatA)
    have hldNvR : loadVal m i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nvRes) :=
      loadVal_cell64 (fperm% hflatR)
    refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
    refine wp_join0 (fun m1 =>
      ∃ (ar1 : ArenaState) (n1 : Nat) (cs1 : List (BitVec 64)) (es1 : List (BitVec 32))
        (dRes1 : BitVec 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
        (nvRes = A.nvars → ar1 = ar ∧ dRes1 = dRes ∧ cs1.length = allocRes) ∧
        (FlintArenaAt arena ar1 ⋆
         WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆
         WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R) m1)
      (fun _ m1 hInv1 => ?_) (fun J1 hJ1 => ?_)
    · rcases hInv1 with ⟨ar1, n1, cs1, es1, dRes1, hwf1, hExt1, hCons1, hSameNv, hm1⟩
      simp only [Blocks.get]; fsteps_straight
      obtain ⟨cA1, eA1, hsA1, cTailA1, eTailA1, _, _, _, hlenA1, halA1, _, hetA1, _, hdenA1,
        _, hflatA1⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
          have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
              (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆
                R)) m1 := fperm% hm1
          exact withDom_mono_pred (fun _ ha => ha.2) h)
      have hldLenA : loadVal m1 i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
        loadVal_cell64 (fperm% hflatA1)
      refine wp_ld hldLenA ?_; fsteps_straight
      fbranch hLenZ hLenNz
      · have hAZ : A.terms = [] :=
          List.eq_nil_of_length_eq_zero (mb_eq_zero_of_bv64 hlenANat hLenZ)
        obtain ⟨cR1, eR1, _, hcs1Lt, _, hes1Len, _, hDR1, hflatR1⟩ :=
          fmpzMpolyBufAt_withDom_unpack (fperm% hm1 :
            (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆ _) m1)
        obtain ⟨hstL, hm2⟩ := store_cell64 (m := m1) 0#64
          (fperm% hflatR1 : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) m1)
        have hpack : (WithDom (FmpzMpolyAtCap st resPtr A cs1.length) dRes1 ⋆
            (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R))
            (storeMem m1 i64 (resPtr + 16#64) 0#64) :=
          fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR1) (ePtr := eR1)
            (hs := []) (cTail := cs1) (eTail := es1) hcanA hu32A hnvALt
            (by rw [hAZ]; rfl) (Nat.zero_add cs1.length) hcs1Lt hes1Len
            (by rw [hAZ]; trivial)
            (by intro k; rw [hDR1 k, hes1Len])
            (by simp only [hAZ, List.length_nil, List.nil_append, mpolyEncodeExps_nil]
                fperm hm2)
        fsteps_straight; refine ⟨hstL, ?_⟩; fsteps_straight
        have hmPost : (FlintArenaAt arena ar1 ⋆
            FmpzMpolyUnaryCapPost st resPtr aPtr A A cs1.length allocA dRes1 dA ⋆ R)
            (storeMem m1 i64 (resPtr + 16#64) 0#64) := by
          unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest
          simp only [hNePtr, ↓reduceIte]; fperm hpack
        exact (hQ 1#64 ar1 cs1.length dRes1 _ (Or.inr rfl) hwf1 hExt1 hCons1
          (fun hcond => by
            rcases hcond with hEq | ⟨hnvEq, _⟩
            · exact absurd hEq hNePtr
            · have ⟨hA, hD, hL⟩ := hSameNv hnvEq; exact ⟨rfl, hA, hD, hL⟩)).1 rfl hmPost
      · refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, A.nvars, n1, cs1, es1, dRes1,
          WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R, hwf1, fperm% hm1, ?_⟩
        dsimp only; intro rc ar2 cs2 es2 dRes2 m2 hrc hwf2 hExt12 hCons12 hNoRealloc
        have hExt02 := ArenaState.Extends.trans hExt1 hExt12
        have hCons02 := ArenaState.Conserves.trans hExt1 hExt12 hwf2 hCons1 hCons12
        refine ⟨fun h1 hle1 hALe _ _ hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
        · subst h1
          rw [hlenANat] at hALe
          obtain ⟨cR2, eR2, _, hcs2Lt, _, hes2Len, hes2BytesLt, hDR2, hflatR2⟩ :=
            fmpzMpolyBufAt_withDom_unpack (fperm% hm2 :
              (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs2 es2) dRes2 ⋆ _) m2)
          have hStepA : (WithDom (FmpzMpolyRawAtCap st aPtr A allocA) dA ⋆
              (FlintArenaAt arena ar2 ⋆ mbHdr resPtr cR2 eR2 n1 cs2.length A.nvars ⋆
               array64 cR2 cs2 ⋆ array (t := i32) eR2 es2 ⋆ R)) m2 :=
            withDom_mono_pred (P := FmpzMpolyAtCap st aPtr A allocA) (fun _ ha => ha.2)
              (by unfold mbHdr; fperm hflatR2)
          obtain ⟨cA2, eA2, hsA2, cTailA2, eTailA2, _, _, _, hlenA2, halA2, hltA2, hetA2,
            hesA2BytesLt, hdenA2, hDA2, hflatAll⟩ := fmpzMpolyRawAtCap_withDom_unpack hStepA
          let Static := FlintArenaAt arena ar2 ⋆
            mbHdr resPtr cR2 eR2 n1 cs2.length A.nvars ⋆
            mbHdr aPtr cA2 eA2 A.terms.length allocA A.nvars ⋆
            array64 cA2 (hsA2 ++ cTailA2) ⋆ R
          have hflatBund : (Static ⋆ array64 cR2 cs2 ⋆ array (t := i32) eR2 es2 ⋆
              array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2)) m2 := by
            dsimp only [Static]; unfold mbHdr at hflatAll ⊢; fperm hflatAll
          have hlenALeAllocA : A.terms.length ≤ allocA := hlenA2 ▸ mb_le_of_add_eq halA2
          have heA2Len : (mpolyEncodeExps A.terms ++ eTailA2).length = allocA * A.nvars := by
            rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA2, ← hlenA2,
              ← Nat.add_mul, halA2]
          fguard; fsteps_straight
          fwhile_vars (μ := fun i => A.terms.length - i.toNat)
            (inv := fun i ml =>
              ∃ (csL : List (BitVec 64)) (esL : List (BitVec 32)),
                i.toNat ≤ A.terms.length ∧ csL.length = cs2.length ∧
                esL.length = cs2.length * A.nvars ∧
                csL.take i.toNat = hsA2.take i.toNat ∧
                esL.take (i.toNat * A.nvars) = (mpolyEncodeExps A.terms).take (i.toNat * A.nvars) ∧
                (Static ⋆ array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                 array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2)) ml)
          · rintro ⟨csL, esL, hile, hcsLLen, hesLLen, htkC, htkE, hml⟩
            fbranch hilt hige
            · rw [hlenANat] at hilt
              have hiHs : i.toNat < hsA2.length := hlenA2.symm ▸ hilt
              have hiCs : i.toNat < csL.length := hcsLLen.symm ▸ Nat.lt_of_lt_of_le hilt hALe
              have hldCR : loadVal ml i64 resPtr = some cR2 :=
                mbHdr_load_c (by dsimp only [Static] at hml; fperm hml)
              have hldCA : loadVal ml i64 aPtr = some cA2 :=
                mbHdr_load_c (by dsimp only [Static] at hml; fperm hml)
              have hldAi : loadVal ml i64 (cA2 + i * 8#64) = some (hsA2[i.toNat]'hiHs) := by
                have h := array64_load_idx_mp (mb_lt_append_left hilt hlenA2)
                  (by dsimp only [Static] at hml; fperm hml)
                rwa [List.getElem_append_left hiHs] at h
              obtain ⟨hstC, hml1⟩ := array64_store_idx_mp (i := i) (v := hsA2[i.toNat]'hiHs)
                hiCs (fperm% hml : (array64 cR2 csL ⋆ _) ml)
              have hcsL'Len : (csL.set i.toNat (hsA2[i.toNat]'hiHs)).length = cs2.length := by
                rw [List.length_set, hcsLLen]
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := mb_add1_lt58 hilt hlenALt58
              have htkC' : (csL.set i.toNat (hsA2[i.toNat]'hiHs)).take (i + 1#64).toNat =
                  hsA2.take (i + 1#64).toNat :=
                hi1.symm ▸ fk_set_take hiHs hiCs htkC
              fsteps_straight; refine wp_ld hldCR ?_; fsteps_straight
              refine wp_ld hldCA ?_; fsteps_straight; refine wp_ld hldAi ?_; fsteps_straight
              refine ⟨hstC, ?_⟩; fsteps_straight
              refine wp_join0 (fun ml2 =>
                ∃ esL' : List (BitVec 32),
                  esL'.length = cs2.length * A.nvars ∧
                  esL'.take ((i.toNat + 1) * A.nvars) =
                    (mpolyEncodeExps A.terms).take ((i.toNat + 1) * A.nvars) ∧
                  (Static ⋆ array64 cR2 (csL.set i.toNat (hsA2[i.toNat]'hiHs)) ⋆
                   array (t := i32) eR2 esL' ⋆
                   array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2)) ml2)
                (fun _ ml2 hInv2 => ?_) (fun J2 hJ2 => ?_)
              · rcases hInv2 with ⟨esL', hesL'Len, htkE', hml2⟩
                dsimp only [Blocks.get]; fsteps_straight
                exact hBack (i + 1#64) ml2 (hi1.symm ▸ fk_sub_dec hilt)
                  ⟨csL.set i.toNat (hsA2[i.toNat]'hiHs), esL', hi1.symm ▸ Nat.succ_le_of_lt hilt,
                    hcsL'Len, hesL'Len, htkC', hi1.symm ▸ htkE', hml2⟩
              · fbranch hnvPos hnvZero
                · have hldER : loadVal (storeMem ml i64 (cR2 + i * 8#64) (hsA2[i.toNat]'hiHs))
                      i64 (resPtr + 8#64) = some eR2 :=
                    mbHdr_load_e (by dsimp only [Static] at hml1; fperm hml1)
                  have hldEA : loadVal (storeMem ml i64 (cR2 + i * 8#64) (hsA2[i.toNat]'hiHs))
                      i64 (aPtr + 8#64) = some eA2 :=
                    mbHdr_load_e (by dsimp only [Static] at hml1; fperm hml1)
                  have hiLtR : i.toNat < cs2.length := Nat.lt_of_lt_of_le hilt hALe
                  have hiLtA : i.toNat < allocA := Nat.lt_of_lt_of_le hilt hlenALeAllocA
                  have hleR : i.toNat * A.nvars + A.nvars ≤ esL.length :=
                    hesLLen.symm ▸ fk_row_le hiLtR
                  have hleA : i.toNat * A.nvars + A.nvars ≤
                      (mpolyEncodeExps A.terms ++ eTailA2).length :=
                    heA2Len.symm ▸ fk_row_le hiLtA
                  have hptrR : eR2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                      eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) :=
                    fk_row_ptr hnvANat hiLtR (hes2Len ▸ hes2BytesLt)
                  have hptrA : eA2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                      eA2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) :=
                    fk_row_ptr hnvANat hiLtA (heA2Len ▸ hesA2BytesLt)
                  have hFocR := array32_slice_focus (a := eR2) (xs := esL)
                    (off := i.toNat * A.nvars) (len := A.nvars) hleR
                  have hFocA := array32_slice_focus (a := eA2)
                    (xs := mpolyEncodeExps A.terms ++ eTailA2)
                    (off := i.toNat * A.nvars) (len := A.nvars) hleA
                  let ExpRest := Static ⋆ array64 cR2 (csL.set i.toNat (hsA2[i.toNat]'hiHs))
                  have hmFoc : (ExpRest ⋆ array (t := i32) eR2 esL ⋆
                      array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2))
                      (storeMem ml i64 (cR2 + i * 8#64) (hsA2[i.toNat]'hiHs)) := by
                    dsimp only [ExpRest]; fperm hml1
                  rw [hFocR, hFocA] at hmFoc
                  fsteps_straight; refine wp_ld hldER ?_; fsteps_straight
                  refine wp_ld hldEA ?_; fsteps_straight
                  refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
                  rw [hptrR, hptrA]
                  have hlenSliceR : ((esL.drop (i.toNat * A.nvars)).take A.nvars).length =
                      A.nvars :=
                    List.length_take_of_le
                      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hleR)
                  have hlenSliceA :
                      (((mpolyEncodeExps A.terms ++ eTailA2).drop (i.toNat * A.nvars)).take
                        A.nvars).length = A.nvars :=
                    List.length_take_of_le
                      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hleA)
                  refine ⟨(esL.drop (i.toNat * A.nvars)).take A.nvars,
                    ((mpolyEncodeExps A.terms ++ eTailA2).drop (i.toNat * A.nvars)).take A.nvars,
                    _, hlenSliceR.trans hnvANat.symm, hlenSliceA.trans hnvANat.symm,
                    fperm% hmFoc, ?_⟩
                  intro ml2 hml2
                  let row :=
                    ((mpolyEncodeExps A.terms ++ eTailA2).drop (i.toNat * A.nvars)).take A.nvars
                  have hRepR := array32_slice_repack (a := eR2) (xs := esL) (ys := row)
                    (off := i.toNat * A.nvars) (len := A.nvars) hleR hlenSliceA
                  have hml2' : ((array (t := i32)
                        (eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars))) row ⋆
                      (array (t := i32) eR2 (esL.take (i.toNat * A.nvars)) ⋆
                       array (t := i32) (eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars + A.nvars)))
                         (esL.drop (i.toNat * A.nvars + A.nvars)))) ⋆
                      ((array (t := i32)
                          (eA2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars))) row ⋆
                        (array (t := i32) eA2
                            ((mpolyEncodeExps A.terms ++ eTailA2).take (i.toNat * A.nvars)) ⋆
                         array (t := i32)
                           (eA2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars + A.nvars)))
                           ((mpolyEncodeExps A.terms ++
                             eTailA2).drop (i.toNat * A.nvars + A.nvars)))) ⋆
                       ExpRest)) ml2 := fperm% hml2
                  rw [hRepR, ← hFocA] at hml2'
                  let esL' := esL.take (i.toNat * A.nvars) ++ row ++
                    esL.drop (i.toNat * A.nvars + A.nvars)
                  have hesL'Len : esL'.length = cs2.length * A.nvars :=
                    mb_row_slice_len hesLLen hiLtR hlenSliceA
                  have htkE' : esL'.take ((i.toNat + 1) * A.nvars) =
                      (mpolyEncodeExps A.terms).take ((i.toNat + 1) * A.nvars) :=
                    mb_row_slice_take_le hesLLen hilt hALe (mpolyEncodeExps_length hlenEA)
                      htkE row rfl hlenSliceA
                  exact hJ2 ml2
                    ⟨esL', hesL'Len, htkE', by dsimp only [ExpRest] at hml2'; fperm hml2'⟩
                · have hnvEq0 : A.nvars = 0 := Nat.eq_zero_of_le_zero (hnvANat ▸ hnvZero)
                  exact hJ2 (storeMem ml i64 (cR2 + i * 8#64) (hsA2[i.toNat]'hiHs))
                    ⟨esL, hesLLen, by rw [hnvEq0, Nat.mul_zero, List.take_zero, List.take_zero],
                      fperm% hml1⟩
            · rw [hlenANat] at hige
              have hiEq : i.toNat = A.terms.length := Nat.le_antisymm hile hige
              rw [hiEq] at htkC htkE
              rw [← hlenA2, List.take_length, hlenA2] at htkC
              rw [← mpolyEncodeExps_length hlenEA, List.take_length,
                mpolyEncodeExps_length hlenEA] at htkE
              obtain ⟨hstL, hmlEnd⟩ := mbHdr_store_len (BitVec.ofNat 64 A.terms.length)
                (by dsimp only [Static] at hml; fperm hml :
                  (mbHdr resPtr cR2 eR2 n1 cs2.length A.nvars ⋆ _) ml)
              have hcsSplit : csL = hsA2 ++ csL.drop A.terms.length := by
                rw [← htkC, List.take_append_drop]
              have hesSplit :
                esL = mpolyEncodeExps A.terms ++ esL.drop (A.terms.length * A.nvars) := by
                rw [← htkE, List.take_append_drop]
              have hpackA : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
                  (FlintArenaAt arena ar2 ⋆
                   cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                   cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                   cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                   cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                   array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆ R))
                  (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) :=
                fmpzMpolyAtCap_withDom_pack (p := aPtr) (cPtr := cA2) (ePtr := eA2)
                  (hs := hsA2) (cTail := cTailA2) (eTail := eTailA2)
                  hcanA hu32A hnvALt hlenA2 halA2 hltA2 hetA2 hdenA2 hDA2
                    (by unfold mbHdr at hmlEnd; fperm hmlEnd)
              have hpackR : (WithDom (FmpzMpolyAtCap st resPtr A cs2.length) dRes2 ⋆
                  (FlintArenaAt arena ar2 ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R))
                  (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) := by
                rw [hcsSplit, hesSplit] at hpackA
                refine fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR2) (ePtr := eR2)
                  (hs := hsA2) (cTail := csL.drop A.terms.length)
                  (eTail := esL.drop (A.terms.length * A.nvars))
                  hcanA hu32A hnvALt hlenA2
                  (by rw [List.length_drop, hcsLLen, hlenA2, Nat.add_sub_of_le hALe])
                  hcs2Lt
                  (by rw [List.length_drop, List.length_drop, hesLLen, hcsLLen, Nat.sub_mul])
                  hdenA2 (by intro k; rw [hDR2 k, hes2Len]) (fperm% hpackA)
              refine ⟨hstL, ?_⟩
              have hmPost : (FlintArenaAt arena ar2 ⋆
                  FmpzMpolyUnaryCapPost st resPtr aPtr A A cs2.length allocA dRes2 dA ⋆ R)
                  (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) := by
                unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest
                simp only [hNePtr, ↓reduceIte]; fperm hpackR
              exact (hQ 1#64 ar2 cs2.length dRes2 _ (Or.inr rfl) hwf2 hExt02 hCons02
                (fun hcond => by
                  rcases hcond with hEq | ⟨hnvEq, hleA⟩
                  · exact absurd hEq hNePtr
                  · have ⟨hA1, hD1, hL1⟩ := hSameNv hnvEq
                    have ⟨_, hA2, hD2, hC2, _⟩ := hNoRealloc (by rw [hlenANat, hL1]; exact hleA)
                    exact ⟨rfl, hA2.trans hA1, hD2.trans hD1, by rw [hC2, hL1]⟩)).1 rfl hmPost
          · fsteps_straight
            exact hJ 0#64 m2 ⟨cs2, es2, Nat.zero_le _, rfl, hes2Len, rfl,
              by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul]; rfl,
              hflatBund⟩
        · subst h0; subst hdEq
          fguard; fsteps_straight
          have hmFail : (FlintArenaAt arena ar2 ⋆
              FmpzMpolyUnaryCapFail st resPtr aPtr A cs1.length allocA dRes2 dA ⋆ R) m2 := by
            unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest
            simp only [hNePtr, ↓reduceIte]
            have hSl := withDom_mono_pred (P' := FmpzMpolySlotCap resPtr cs1.length)
              (fun _ hb => fmpzMpolySlotCapNv_to_slotCap ⟨n1, cs1, es1, rfl, hb⟩)
              (fperm% hm2 : (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes2 ⋆
                    _) m2)
            fperm hSl
          exact (hQ 0#64 ar2 cs1.length dRes2 m2 (Or.inl rfl) hwf2 hExt02 hCons02
            (fun hcond => by
              rcases hcond with hEq | ⟨hnvEq, hleA⟩
              · exact absurd hEq hNePtr
              · have ⟨_, _, hL⟩ := hSameNv hnvEq
                have ⟨hrc, _⟩ := hNoRealloc (by rw [hlenANat, hL]; exact hleA)
                exact absurd hrc (by decide))).2 rfl hmFail
    · fsteps_straight; refine wp_ld hldNvR ?_; fsteps_straight
      fbranch hnvNe hnvEq
      · let Unch := cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
          array64 cR csR ⋆ array (t := i32) eR esR ⋆
          FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R
        have hflatR' : (cell64 (resPtr + 32#64) (BitVec.ofNat 64 nvRes) ⋆
            (cell64 (resPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆
             cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆ Unch)) m := by
          dsimp only [Unch]; fperm hflatR
        obtain ⟨hs0, hmA⟩ := store_cell64 (m := m) (BitVec.ofNat 64 A.nvars) hflatR'
        obtain ⟨hs1, hmB⟩ := store_cell64
          (m := storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars)) 0#64
          (fperm% hmA : (cell64 (resPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆ _) _)
        obtain ⟨hs2, hmC⟩ := store_cell64
          (m := storeMem (storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars))
            i64 (resPtr + 24#64) 0#64) 0#64
          (fperm% hmB : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆ _) _)
        let mEnd := storeMem (storeMem (storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars))
          i64 (resPtr + 24#64) 0#64) i64 (resPtr + 16#64) 0#64
        have hmCEnd : (FlintArenaAt arena ar ⋆ array64 cR csR ⋆
            (array (t := i32) eR esR ⋆ mbHdr resPtr cR eR 0 0 A.nvars ⋆
             WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) mEnd := by
          dsimp only [mEnd, Unch] at hmC ⊢; unfold mbHdr; fperm hmC
        have hAbs1 := arena_absorb_array64
          (fk_mul8_le64 (Nat.lt_trans hcsRLt (by decide))) hmCEnd
        have hAbs2 := arena_absorb_array32 (Nat.le_of_lt hesRBytesLt)
          (fperm% hAbs1 : (FlintArenaAt arena _ ⋆ array (t := i32) eR esR ⋆ _) mEnd)
        let ar1 := (ar.retire (inRange cR (8 * csR.length))).retire (inRange eR (4 * esR.length))
        let dRes1 : BitVec 64 → Prop := inRange resPtr 40
        have hpack1 : (WithDom (FmpzMpolyBufAt resPtr A.nvars 0 [] []) dRes1 ⋆
            (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) mEnd := by
          refine fmpzMpolyBufAt_withDom_pack (p := resPtr) (cPtr := cR) (ePtr := eR)
            (nv := A.nvars) (n := 0) (cs := []) (es := []) (D := dRes1)
            (Nat.le_refl 0) (by decide) hnvALt (Nat.zero_mul A.nvars).symm
            (fun k => by simp only [dRes1, List.length_nil, Nat.mul_zero, inRange_zero, or_false])
            ?_
          rw [array64_nil, array_nil]; unfold mbHdr at hAbs2; fperm hAbs2
        have hcons1 : ar.Conserves ar1 dRes dRes1 := mb_conserves_retire2 hDR
        have hnvNeNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
        fsteps_straight; refine ⟨hs0, ?_⟩; fsteps_straight
        refine ⟨hs1, ?_⟩; fsteps_straight; refine ⟨hs2, ?_⟩; fsteps_straight
        exact hJ1 mEnd ⟨ar1, 0, [], [], dRes1, ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr),
          ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _),
          hcons1, fun h => absurd h hnvNeNat, fperm% hpack1⟩
      · have hnvEqNat : nvRes = A.nvars := by
          have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
        subst hnvEqNat
        exact hJ1 m ⟨ar, nR, csR, esR, dRes, hwfAr, ArenaState.Extends.refl ar,
          ArenaState.Conserves.refl ar dRes, fun _ => ⟨rfl, rfl, hcsRLen⟩,
          fperm% hmBufRes⟩

private theorem fmpz_mpoly_equal_disj_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSpec) :
    ∀ xs m Q X, fmpzMpolyEqualDisjSpec xs m Q X → Func.wp Γ fmpz_mpoly_equal.body xs m Q X := by
  rintro ⟨pool, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, A, B, R, hwfSt, hnvALt, hnvBLt, hm, hQ⟩
  have hmA0 : (FmpzMpolyAt st aPtr A ⋆ (BiPool.At pool st ⋆ FmpzMpolyAt st bPtr B ⋆ R)) m :=
    fperm% hm
  rcases sep_iff.mp hmA0 with ⟨mA, mR1, huA, hdA,
    ⟨cA, eA, hsA, cTailA, eTailA, hcanA, hu32A, hlenA, hltA, hetA, hdenA, hmA⟩, hmR1⟩
  have hmB0 : (FmpzMpolyAt st bPtr B ⋆ (BiPool.At pool st ⋆ R)) mR1 := fperm% hmR1
  rcases sep_iff.mp hmB0 with ⟨mB, mR2, huB, hdB,
    ⟨cB, eB, hsB, cTailB, eTailB, hcanB, hu32B, hlenB, hltB, hetB, hdenB, hmB⟩, hmR2⟩
  let Hdr := mbHdr aPtr cA eA A.terms.length (hsA.length + cTailA.length) A.nvars ⋆
    mbHdr bPtr cB eB B.terms.length (hsB.length + cTailB.length) B.nvars ⋆ R
  have hflat : (BiPool.At pool st ⋆ Hdr ⋆
      array64 cA (hsA ++ cTailA) ⋆ array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA) ⋆
      array64 cB (hsB ++ cTailB) ⋆ array (t := i32) eB (mpolyEncodeExps B.terms ++ eTailB)) m := by
    have h1 := sep_iff.mpr ⟨mA, mR1, huA, hdA, hmA, sep_iff.mpr ⟨mB, mR2, huB, hdB, hmB, hmR2⟩⟩
    dsimp only [Hdr]; unfold mbHdr; fperm h1
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := fk_ofNat64 hnvALt
  have hnvBNat : (BitVec.ofNat 64 B.nvars).toNat = B.nvars := fk_ofNat64 hnvBLt
  have hlenALt58 : A.terms.length < 2 ^ 58 := mb_len_lt58 hlenA hltA
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := fk_ofNat58 hlenALt58
  have hlenBNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length :=
    mb_ofNat_lt58 hlenB hltB
  have hldNvA : loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) :=
    mbHdr_load_nv (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldNvB : loadVal m i64 (bPtr + 32#64) = some (BitVec.ofNat 64 B.nvars) :=
    mbHdr_load_nv (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldLenA : loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
    mbHdr_load_len (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldLenB : loadVal m i64 (bPtr + 16#64) = some (BitVec.ofNat 64 B.terms.length) :=
    mbHdr_load_len (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldCA : loadVal m i64 aPtr = some cA :=
    mbHdr_load_c (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldCB : loadVal m i64 bPtr = some cB :=
    mbHdr_load_c (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldEA : loadVal m i64 (aPtr + 8#64) = some eA :=
    mbHdr_load_e (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldEB : loadVal m i64 (bPtr + 8#64) = some eB :=
    mbHdr_load_e (by dsimp only [Hdr] at hflat; fperm hflat)
  have hesALen : (mpolyEncodeExps A.terms ++ eTailA).length =
    (hsA.length + cTailA.length) * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcanA.1 t ht).2), hetA,
      ← hlenA, Nat.add_mul]
  have hesBLen : (mpolyEncodeExps B.terms ++ eTailB).length =
    (hsB.length + cTailB.length) * B.nvars := by
    rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcanB.1 t ht).2), hetB,
      ← hlenB, Nat.add_mul]
  have hesABytesLt : 4 * ((hsA.length + cTailA.length) * A.nvars) < 2 ^ 64 := by
    have hflat' : (cell64 aPtr cA ⋆ array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA) ⋆
        (cell64 (aPtr + 8#64) eA ⋆ cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
         cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA.length + cTailA.length)) ⋆
         cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
         mbHdr bPtr cB eB B.terms.length (hsB.length + cTailB.length) B.nvars ⋆
         BiPool.At pool st ⋆ array64 cA (hsA ++ cTailA) ⋆
         array64 cB (hsB ++ cTailB) ⋆ array (t := i32) eB (mpolyEncodeExps B.terms ++ eTailB) ⋆
         R)) m := by
      dsimp only [Hdr] at hflat; unfold mbHdr at hflat ⊢; fperm hflat
    have h := array32_sep_cell64_lt hflat'
    rw [hesALen] at h; exact h
  dsimp only [Func.wp, fmpz_mpoly_equal, fmpz_mpoly_equal_body]
  fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight; refine wp_ld hldNvB ?_; fsteps_straight
  fbranch hnvNe hnvEq
  · have hne : A ≠ B := fun h => hnvNe (by rw [h])
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hQ; exact hQ
  · have hnvAB : A.nvars = B.nvars := by
      have := congrArg BitVec.toNat hnvEq; rw [hnvANat, hnvBNat] at this; exact this
    fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight
    refine wp_ld hldLenB ?_; fsteps_straight
    fbranch hlenNe hlenEq
    · have hne : A ≠ B := fun h => hlenNe (by rw [h])
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hQ; exact hQ
    · have hlenAB : A.terms.length = B.terms.length := by
        have := congrArg BitVec.toNat hlenEq; rw [hlenANat, hlenBNat] at this; exact this
      fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight
      fwhile_vars (μ := fun i => A.terms.length - i.toNat)
        (inv := fun i ml =>
          ml = m ∧ ∃ hile : i.toNat ≤ A.terms.length,
          ∀ k, (hk : k < i.toNat) →
            A.terms[k]'(Nat.lt_of_lt_of_le hk hile) =
            B.terms[k]'(hlenAB ▸ Nat.lt_of_lt_of_le hk hile))
      · rintro ⟨rfl, hile, hpref⟩
        fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight
        fbranch hilt hige
        · rw [hlenANat] at hilt
          have hiltB : i.toNat < B.terms.length := hlenAB ▸ hilt
          have hiHsA : i.toNat < hsA.length := hlenA.symm ▸ hilt
          have hiHsB : i.toNat < hsB.length := hlenB.symm ▸ hiltB
          have hldAi : loadVal ml i64 (cA + i * 8#64) = some (hsA[i.toNat]'hiHsA) := by
            have h := array64_load_idx_mp (m := ml) (a := cA) (xs := hsA ++ cTailA) (i := i)
              (mb_lt_append_left hilt hlenA) (fperm% hflat)
            rwa [List.getElem_append_left hiHsA] at h
          have hldBi : loadVal ml i64 (cB + i * 8#64) = some (hsB[i.toNat]'hiHsB) := by
            have h := array64_load_idx_mp (m := ml) (a := cB) (xs := hsB ++ cTailB) (i := i)
              (mb_lt_append_left hiltB hlenB) (fperm% hflat)
            rwa [List.getElem_append_left hiHsB] at h
          have hdAi : BigInt.Denotes st (hsA[i.toNat]'hiHsA) (A.terms[i.toNat]'hilt).coeff := by
            have h := BigIntListDenotes.getElem hdenA i.toNat hiHsA
              (by rw [List.length_map]; exact hilt)
            rwa [List.getElem_map] at h
          have hdBi : BigInt.Denotes st (hsB[i.toNat]'hiHsB) (B.terms[i.toNat]'hiltB).coeff := by
            have h := BigIntListDenotes.getElem hdenB i.toNat hiHsB
              (by rw [List.length_map]; exact hiltB)
            rwa [List.getElem_map] at h
          refine ⟨cA, hldCA, hsA[i.toNat]'hiHsA, hldAi,
            cB, hldCB, hsB[i.toNat]'hiHsB, hldBi, ?_⟩
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨st, (A.terms[i.toNat]'hilt).coeff, (B.terms[i.toNat]'hiltB).coeff, _,
            hwfSt, hdAi, hdBi, fperm% hflat, ?_⟩
          fbranch hcmpNe hcmpEq
          · have hcNe : (A.terms[i.toNat]'hilt).coeff ≠ (B.terms[i.toNat]'hiltB).coeff :=
              fun h => hcmpNe ((cmpInt64_eq_zero_iff_kit _ _).mpr h)
            have hABne : A ≠ B := fun hEq => hcNe (by subst hEq; rfl)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hABne)] at hQ; exact hQ
          · have hcEq : (A.terms[i.toNat]'hilt).coeff = (B.terms[i.toNat]'hiltB).coeff :=
              (cmpInt64_eq_zero_iff_kit _ _).mp hcmpEq
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := mb_add1_lt58 hilt hlenALt58
            refine wp_join0 (fun ml' =>
                  ml' = ml ∧ A.terms[i.toNat]'hilt = B.terms[i.toNat]'hiltB)
              (fun _ ml' ⟨hmlEq, htEq⟩ => by
                rw [hmlEq]; simp only [Blocks.get]; fsteps_straight
                refine hBack (i + 1#64) ml (hi1.symm ▸ fk_sub_dec hilt)
                  ⟨rfl, hi1.symm ▸ Nat.succ_le_of_lt hilt, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k < i.toNat
                · exact hpref k hki
                · have hkeq : k = i.toNat :=
                    Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.not_lt.mp hki)
                  subst hkeq; exact htEq)
              (fun J1 hJ1 => ?_)
            fbranch hnvPos hnvZero
            · have hiLtAllocA : i.toNat < hsA.length + cTailA.length :=
                Nat.lt_of_lt_of_le hiHsA (Nat.le_add_right _ _)
              have hiLtAllocB : i.toNat < hsB.length + cTailB.length :=
                Nat.lt_of_lt_of_le hiHsB (Nat.le_add_right _ _)
              have hleA : i.toNat * A.nvars + A.nvars ≤
                  (mpolyEncodeExps A.terms ++ eTailA).length :=
                hesALen.symm ▸ fk_row_le hiLtAllocA
              have hleB : i.toNat * A.nvars + A.nvars ≤
                  (mpolyEncodeExps B.terms ++ eTailB).length :=
                (hnvAB ▸ hesBLen).symm ▸ fk_row_le hiLtAllocB
              have hptrA : eA + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                  eA + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) :=
                fk_row_ptr hnvANat hiLtAllocA hesABytesLt
              have hptrB : eB + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                  eB + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) :=
                fk_row_ptr hnvANat hiLtAllocA hesABytesLt
              have hFocA := array32_slice_focus (a := eA)
                (xs := mpolyEncodeExps A.terms ++ eTailA)
                (off := i.toNat * A.nvars) (len := A.nvars) hleA
              have hFocB := array32_slice_focus (a := eB)
                (xs := mpolyEncodeExps B.terms ++ eTailB)
                (off := i.toNat * A.nvars) (len := A.nvars) hleB
              have hmFoc := hflat
              rw [hFocA, hFocB] at hmFoc
              have hrowA :
                ((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take A.nvars =
                  (A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32) :=
                mpolyEncodeExps_row (fun t ht => (hcanA.1 t ht).2) i.toNat hilt
              have hrowB :
                ((mpolyEncodeExps B.terms ++ eTailB).drop (i.toNat * A.nvars)).take A.nvars =
                  (B.terms[i.toNat]'hiltB).exp.map (BitVec.ofNat 32) := by
                rw [hnvAB]
                exact mpolyEncodeExps_row (fun t ht => (hcanB.1 t ht).2) i.toNat hiltB
              have hdecA :
                (((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take A.nvars).map
                  BitVec.toNat = (A.terms[i.toNat]'hilt).exp := by
                rw [hrowA]; exact bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hilt))
              have hdecB :
                (((mpolyEncodeExps B.terms ++ eTailB).drop (i.toNat * A.nvars)).take A.nvars).map
                  BitVec.toNat = (B.terms[i.toNat]'hiltB).exp := by
                rw [hrowB]; exact bv32_map_ofNat_toNat (hu32B _ (List.getElem_mem hiltB))
              have hlenSliceA :
                  (((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take
                    A.nvars).length = (BitVec.ofNat 64 A.nvars).toNat := by
                rw [List.length_take_of_le
                  (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hleA), hnvANat]
              have hlenSliceB :
                  (((mpolyEncodeExps B.terms ++ eTailB).drop (i.toNat * A.nvars)).take
                    A.nvars).length = (BitVec.ofNat 64 A.nvars).toNat := by
                rw [List.length_take_of_le
                  (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hleB), hnvANat]
              fsteps_straight; refine wp_ld hldEA ?_; fsteps_straight
              refine wp_ld hldEB ?_; fsteps_straight
              refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
              rw [hptrA, hptrB]
              refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take A.nvars,
                ((mpolyEncodeExps B.terms ++ eTailB).drop (i.toNat * A.nvars)).take A.nvars, _,
                hlenSliceA, hlenSliceB, fperm% hmFoc, ?_⟩
              rw [hdecA, hdecB]
              fbranch hecmpNe hecmpEq
              · have hexpNe : (A.terms[i.toNat]'hilt).exp ≠ (B.terms[i.toNat]'hiltB).exp := by
                  intro heq; apply hecmpNe; rw [heq, mpolyExpCmp_refl]; rfl
                have hABne : A ≠ B := fun h => hexpNe (by subst h; rfl)
                rw [ite_eq_right_iff.mpr (fun h => absurd h hABne)] at hQ; exact hQ
              · have hexpEq : (A.terms[i.toNat]'hilt).exp = (B.terms[i.toNat]'hiltB).exp := by
                  apply (mpolyExpCmp_eq_iff _ _).mp
                  cases hord :
                    mpolyExpCmp (A.terms[i.toNat]'hilt).exp (B.terms[i.toNat]'hiltB).exp with
                  | eq => rfl
                  | lt => rw [hord] at hecmpEq; cases hecmpEq
                  | gt => rw [hord] at hecmpEq; cases hecmpEq
                have htEq : A.terms[i.toNat]'hilt = B.terms[i.toNat]'hiltB := by
                  cases h1 : A.terms[i.toNat]'hilt; cases h2 : B.terms[i.toNat]'hiltB
                  rw [h1, h2] at hcEq hexpEq; dsimp only at hcEq hexpEq; subst hcEq; subst hexpEq
                  rfl
                exact hJ1 ml ⟨rfl, htEq⟩
            · have hnvEq0 : A.nvars = 0 := Nat.eq_zero_of_le_zero (hnvANat ▸ hnvZero)
              have hexpA0 : (A.terms[i.toNat]'hilt).exp = [] :=
                List.eq_nil_of_length_eq_zero ((hcanA.1 _ (List.getElem_mem hilt)).2.trans hnvEq0)
              have hexpB0 : (B.terms[i.toNat]'hiltB).exp = [] :=
                List.eq_nil_of_length_eq_zero
                  ((hcanB.1 _ (List.getElem_mem hiltB)).2.trans (hnvAB.symm.trans hnvEq0))
              have htEq : A.terms[i.toNat]'hilt = B.terms[i.toNat]'hiltB := by
                cases h1 : A.terms[i.toNat]'hilt; cases h2 : B.terms[i.toNat]'hiltB
                rw [h1] at hexpA0; rw [h2] at hexpB0; rw [h1, h2] at hcEq
                dsimp only at hcEq hexpA0 hexpB0; subst hcEq; subst hexpA0; subst hexpB0; rfl
              exact hJ1 ml ⟨rfl, htEq⟩
        · rw [hlenANat] at hige
          have hiEq : i.toNat = A.terms.length := Nat.le_antisymm hile hige
          have htsEq : A.terms = B.terms :=
            List.ext_getElem hlenAB (fun k h1 _ => hpref k (hiEq.symm ▸ h1))
          have hAB : A = B := by
            cases A; cases B; dsimp only at hnvAB htsEq; subst hnvAB; subst htsEq; rfl
          rw [ite_eq_left_iff.mpr (fun h => absurd hAB h)] at hQ; exact hQ
      · fsteps_straight
        exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem fmpz_mpoly_equal_self_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSelfSpec) :
    ∀ xs m Q X, fmpzMpolyEqualSelfSpec xs m Q X → Func.wp Γ fmpz_mpoly_equal.body xs m Q X := by
  rintro ⟨pool, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, A, R, rfl, hwfSt, hnvALt, hm, hQ⟩
  have hmA0 : (FmpzMpolyAt st aPtr A ⋆ (BiPool.At pool st ⋆ R)) m := fperm% hm
  rcases sep_iff.mp hmA0 with ⟨mA, mR1, huA, hdA,
    ⟨cA, eA, hsA, cTailA, eTailA, hcanA, hu32A, hlenA, hltA, hetA, hdenA, hmA⟩, hmR1⟩
  let Hdr := mbHdr aPtr cA eA A.terms.length (hsA.length + cTailA.length) A.nvars ⋆ R
  have hflat : (BiPool.At pool st ⋆ Hdr ⋆
      array64 cA (hsA ++ cTailA) ⋆ array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA)) m := by
    have h1 := sep_iff.mpr ⟨mA, mR1, huA, hdA, hmA, hmR1⟩
    dsimp only [Hdr]; unfold mbHdr; fperm h1
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := fk_ofNat64 hnvALt
  have hlenALt58 : A.terms.length < 2 ^ 58 := mb_len_lt58 hlenA hltA
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := fk_ofNat58 hlenALt58
  have hldNvA : loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) :=
    mbHdr_load_nv (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldLenA : loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
    mbHdr_load_len (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldCA : loadVal m i64 aPtr = some cA :=
    mbHdr_load_c (by dsimp only [Hdr] at hflat; fperm hflat)
  have hldEA : loadVal m i64 (aPtr + 8#64) = some eA :=
    mbHdr_load_e (by dsimp only [Hdr] at hflat; fperm hflat)
  have hesALen : (mpolyEncodeExps A.terms ++ eTailA).length =
    (hsA.length + cTailA.length) * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcanA.1 t ht).2), hetA,
      ← hlenA, Nat.add_mul]
  have hesABytesLt : 4 * ((hsA.length + cTailA.length) * A.nvars) < 2 ^ 64 := by
    have hflat' : (cell64 aPtr cA ⋆ array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA) ⋆
        (cell64 (aPtr + 8#64) eA ⋆ cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
         cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA.length + cTailA.length)) ⋆
         cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
         BiPool.At pool st ⋆ array64 cA (hsA ++ cTailA) ⋆ R)) m := by
      dsimp only [Hdr] at hflat; unfold mbHdr at hflat; fperm hflat
    have h := array32_sep_cell64_lt hflat'
    rw [hesALen] at h; exact h
  dsimp only [Func.wp, fmpz_mpoly_equal, fmpz_mpoly_equal_body]
  fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight; refine wp_ld hldNvA ?_
  fguard; fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight; refine wp_ld hldLenA ?_
  fguard; fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight
  fwhile_vars (μ := fun i => A.terms.length - i.toNat)
    (inv := fun i ml => ml = m ∧ i.toNat ≤ A.terms.length)
  · rintro ⟨rfl, hile⟩
    fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight
    fbranch hilt hige
    · rw [hlenANat] at hilt
      have hiHsA : i.toNat < hsA.length := hlenA.symm ▸ hilt
      have hldAi : loadVal ml i64 (cA + i * 8#64) = some (hsA[i.toNat]'hiHsA) := by
        have h := array64_load_idx_mp (m := ml) (a := cA) (xs := hsA ++ cTailA) (i := i)
          (mb_lt_append_left hilt hlenA) (fperm% hflat)
        rwa [List.getElem_append_left hiHsA] at h
      have hdAi : BigInt.Denotes st (hsA[i.toNat]'hiHsA) (A.terms[i.toNat]'hilt).coeff := by
        have h := BigIntListDenotes.getElem hdenA i.toNat hiHsA
          (by rw [List.length_map]; exact hilt)
        rwa [List.getElem_map] at h
      refine wp_ld hldCA ?_; fsteps_straight; refine wp_ld hldAi ?_; fsteps_straight
      refine wp_ld hldCA ?_; fsteps_straight; refine wp_ld hldAi ?_; fsteps_straight
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st, (A.terms[i.toNat]'hilt).coeff, (A.terms[i.toNat]'hilt).coeff, _,
        hwfSt, hdAi, hdAi, fperm% hflat, ?_⟩
      fbranch hcmpNe hcmpEq
      · exact absurd ((cmpInt64_eq_zero_iff_kit _ _).mpr rfl) hcmpNe
      · have hi1 : (i + 1#64).toNat = i.toNat + 1 := mb_add1_lt58 hilt hlenALt58
        refine wp_join0 (fun ml' => ml' = ml)
          (fun _ ml' hmlEq => by
            rw [hmlEq]; simp only [Blocks.get]; fsteps_straight
            exact hBack (i + 1#64) ml (hi1.symm ▸ fk_sub_dec hilt)
              ⟨rfl, hi1.symm ▸ Nat.succ_le_of_lt hilt⟩)
          (fun J1 hJ1 => ?_)
        fbranch hnvPos hnvZero
        · have hiLtAllocA : i.toNat < hsA.length + cTailA.length :=
            Nat.lt_of_lt_of_le hiHsA (Nat.le_add_right _ _)
          have hleA : i.toNat * A.nvars + A.nvars ≤
              (mpolyEncodeExps A.terms ++ eTailA).length :=
            hesALen.symm ▸ fk_row_le hiLtAllocA
          have hptrA : eA + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
              eA + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) :=
            fk_row_ptr hnvANat hiLtAllocA hesABytesLt
          have hFocA := array32_slice_focus (a := eA)
            (xs := mpolyEncodeExps A.terms ++ eTailA)
            (off := i.toNat * A.nvars) (len := A.nvars) hleA
          have hmFoc := hflat; rw [hFocA] at hmFoc
          have hlenSliceA :
              (((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take
                A.nvars).length = (BitVec.ofNat 64 A.nvars).toNat := by
            rw [List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hleA),
              hnvANat]
          fsteps_straight; refine wp_ld hldEA ?_; fsteps_straight
          refine wp_ld hldEA ?_; fsteps_straight
          refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
          rw [hptrA]
          refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take A.nvars,
            _, rfl, hlenSliceA, fperm% hmFoc, ?_⟩
          fguard; fsteps_straight; exact hJ1 ml rfl
        · exact hJ1 ml rfl
    · exact hQ
  · fsteps_straight; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩

/-- `fmpz_mpoly_equal(pool, a, b) -> 1` iff `A = B` (dual-mode `a ≠ b` ∨ `a = b`). -/
theorem fmpz_mpoly_equal_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSpec)
    (hExpCmpSelf : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSelfSpec) :
    ∀ xs m Q X, fmpzMpolyEqualSpec xs m Q X → Func.wp Γ fmpz_mpoly_equal.body xs m Q X :=
  Spec.impl_or (fmpz_mpoly_equal_disj_wp Γ hCmp hExpCmp)
    (fmpz_mpoly_equal_self_wp Γ hCmp hExpCmpSelf)

/-! ## 3. `fmpz_mpoly_content` (`19`), `scalar_divexact_fmpz` (`20`), `neg` (`22`),
  `primitive_part_inplace` (`30`) -/

/-- `fmpz_mpoly_content(pool, p) -> h`: `BI_OOM` or handle denoting `(mpolyContentSpec P : Int)`,
preserving exact backing capacity `alloc` and domain `dP`. -/
theorem fmpz_mpoly_content_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hGcdOom : Γ.Has "bi_gcd" biGcdOomSpec) :
    ∀ xs m Q X, fmpzMpolyContentSpec xs m Q X → Func.wp Γ fmpz_mpoly_content.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, alloc, dP, R, hwfSt, hm, hQ⟩
  have hcan : mpolyIsCanonical P := by
    have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := fperm% hm
    rcases sep_iff.mp h with ⟨_, _, _, _, ⟨hp, _⟩, _⟩; exact hp.1
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
      hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
        have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := fperm% hm
        exact withDom_mono_pred (fun _ hp => hp.2) h)
  let Static := mbHdr p cPtr ePtr P.terms.length alloc P.nvars ⋆
    array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R
  have hflatB : (BiPool.At pool st ⋆ Static) m := by
    dsimp only [Static]; unfold mbHdr; fperm hflat
  have hPAt : ∀ (stl : PoolState) (ml : Mem 64), st.Extends stl →
      (BiPool.At pool stl ⋆ Static) ml →
      (BiPool.At pool stl ⋆ WithDom (FmpzMpolyAtCap stl p P alloc) dP ⋆ R) ml := by
    intro stl ml hExt hml
    have hpack : (WithDom (FmpzMpolyAtCap stl p P alloc) dP ⋆ (BiPool.At pool stl ⋆ R)) ml :=
      fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
        (hs := hs) (cTail := cTail) (eTail := eTail) hcan hu32 hnvLt hlen hal hlt het
        (BigIntListDenotes.mono hExt hden) hD
        (by dsimp only [Static] at hml; unfold mbHdr at hml; fperm hml)
    fperm hpack
  have hlenLt58 : P.terms.length < 2 ^ 58 := mb_len_lt58_cap hlen hal hlt
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := fk_ofNat58 hlenLt58
  dsimp only [Func.wp, fmpz_mpoly_content, fmpz_mpoly_content_body]
  fwhile_vars (μ := fun _ i => P.terms.length - i.toNat)
    (inv := fun g i ml =>
      ∃ (stl : PoolState),
        stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ P.terms.length ∧
        BigInt.Denotes stl g
          (((P.terms.take i.toNat).foldl (fun acc t => Nat.gcd acc t.coeff.natAbs) 0 : Nat) : Int) ∧
        (BiPool.At pool stl ⋆ Static) ml)
  · rintro ⟨stl, hwfL, hExtL, hile, hdg, hml⟩
    have hldLen : loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
      mbHdr_load_len (by dsimp only [Static] at hml; fperm hml)
    fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
    fbranch hilt hige
    · rw [hlenNat] at hilt
      have hiHs : i.toNat < hs.length := hlen.symm ▸ hilt
      have hldC : loadVal ml i64 p = some cPtr :=
        mbHdr_load_c (by dsimp only [Static] at hml; fperm hml)
      have hldCi : loadVal ml i64 (cPtr + i * 8#64) = some (hs[i.toNat]'hiHs) := by
        have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := hs ++ cTail) (i := i)
          (mb_lt_append_left hilt hlen) (by dsimp only [Static] at hml; fperm hml)
        rwa [List.getElem_append_left hiHs] at h
      have hdCi : BigInt.Denotes stl (hs[i.toNat]'hiHs) (P.terms[i.toNat]'hilt).coeff := by
        have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hden) i.toNat
          hiHs (by rw [List.length_map]; exact hilt)
        rwa [List.getElem_map] at h
      have hciNz : (P.terms[i.toNat]'hilt).coeff ≠ 0 := (hcan.1 _ (List.getElem_mem hilt)).1
      have hciNe1 : hs[i.toNat]'hiHs ≠ 1#64 :=
        fun h => hciNz ((BigInt.Denotes.eq_one_iff hdCi).mp h)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := mb_add1_lt58 hilt hlenLt58
      refine ⟨cPtr, hldC, hs[i.toNat]'hiHs, hldCi, ?_⟩
      let gNat := (P.terms.take i.toNat).foldl (fun acc t => Nat.gcd acc t.coeff.natAbs) 0
      let gNext := Nat.gcd gNat (P.terms[i.toNat]'hilt).coeff.natAbs
      have hstepEq : (P.terms.take (i.toNat + 1)).foldl (fun acc t =>
            Nat.gcd acc t.coeff.natAbs) 0 =
          gNext := mpolyContent_foldl_step P.terms i.toNat hilt
      fjoin_vars (inv := fun g' ml2 =>
        ∃ stl2 : PoolState,
          stl2.Wf ∧ st.Extends stl2 ∧
          BigInt.Denotes stl2 g' (gNext : Int) ∧
          (BiPool.At pool stl2 ⋆ Static) ml2)
      · rintro ⟨stl2, hwf2, hExt2, hdg2, hml2⟩
        fsteps_straight
        exact hBack g' (i + 1#64) ml2 (hi1.symm ▸ fk_sub_dec hilt)
          ⟨stl2, hwf2, hExt2, hi1.symm ▸ Nat.succ_le_of_lt hilt,
            by rw [hi1, hstepEq]; exact hdg2, hml2⟩
      · fbranch hne0 hEq0
        · fjoin_vars (inv := fun g1 ml1 =>
            ∃ stl1 : PoolState,
              stl1.Wf ∧ st.Extends stl1 ∧
              (g1 = 0#64 ∨ BigInt.Denotes stl1 g1 (gNext : Int)) ∧
              (BiPool.At pool stl1 ⋆ Static) ml1)
          · rintro ⟨stl1, hwf1, hExt1, hdg1, hml1⟩
            fbranch hoom hnn
            · exact hQ 0#64 stl1 ml1 hwf1 hExt1 (Or.inl rfl) (hPAt stl1 ml1 hExt1 hml1)
            · have hd1 : BigInt.Denotes stl1 g1 (gNext : Int) := by
                rcases hdg1 with h0 | hd; exact absurd h0 hnn; exact hd
              fbranch h1 hne1
              · have hgNext1 : gNext = 1 :=
                  Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hd1).mp h1)
                have hcont1 : mpolyContentSpec P = 1 := by
                  unfold mpolyContentSpec
                  have hsp : P.terms = P.terms.take (i.toNat + 1) ++ P.terms.drop (i.toNat + 1) :=
                    (List.take_append_drop _ _).symm
                  rw [hsp, List.foldl_append, hstepEq, hgNext1, mpolyContent_foldl_one]
                rw [hcont1] at hQ
                exact hQ 3#64 stl1 ml1 hwf1 hExt1 (Or.inr (BigInt.Denotes.one stl1))
                  (hPAt stl1 ml1 hExt1 hml1)
              · exact hJ g1 ml1 ⟨stl1, hwf1, hExt1, hd1, hml1⟩
          · fbranch hg0 hgNz
            · have hgNat0 : gNat = 0 := Int.ofNat.inj ((BigInt.Denotes.eq_one_iff hdg).mp hg0)
              have hgNextAbs : gNext = (P.terms[i.toNat]'hilt).coeff.natAbs := by
                dsimp only [gNext]; rw [hgNat0, Nat.gcd_zero_left]
              fjoin_vars (inv := fun g1 ml1 =>
                ∃ stl1 : PoolState,
                  stl1.Wf ∧ st.Extends stl1 ∧
                  (g1 = 0#64 ∨ BigInt.Denotes stl1 g1 (gNext : Int)) ∧
                  (BiPool.At pool stl1 ⋆ Static) ml1)
              · exact hJ g1 ml1
              · refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
                refine ⟨stl, (P.terms[i.toNat]'hilt).coeff, _, hwfL, hdCi, hml, ?_⟩
                fbranch hneg hnonneg
                · have hlt0 : (P.terms[i.toNat]'hilt).coeff < 0 := mb_bi_is_neg_true hneg
                  refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
                  refine ⟨stl, (P.terms[i.toNat]'hilt).coeff, _, hwfL, hdCi, hml, ?_⟩
                  dsimp only; intro res stl1 ml1 hwf1 hExtL1 hres hml1
                  rw [mb_denotes_neg_abs hlt0, ← hgNextAbs] at hres
                  exact hJ res ml1 ⟨stl1, hwf1, PoolState.Extends.trans hExtL hExtL1, hres, hml1⟩
                · have hge0 : 0 ≤ (P.terms[i.toNat]'hilt).coeff := mb_bi_is_neg_false hnonneg
                  have hposEq : (P.terms[i.toNat]'hilt).coeff = (gNext : Int) := by
                    rw [hgNextAbs]; exact mb_denotes_pos_abs hge0
                  exact hJ (hs[i.toNat]'hiHs) ml
                    ⟨stl, hwfL, hExtL, Or.inr (hposEq ▸ hdCi), hml⟩
            · refine wp_call_spec hGcdOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stl, (gNat : Int), (P.terms[i.toNat]'hilt).coeff, _, hwfL, hdg, hdCi,
                hml, ?_⟩
              dsimp only; intro res stl1 ml1 hwf1 hExtL1 hres hml1
              rw [Int.natAbs_natCast] at hres
              exact hJ res ml1 ⟨stl1, hwf1, PoolState.Extends.trans hExtL hExtL1, hres, hml1⟩
        · exact absurd hEq0 hciNe1
    · rw [hlenNat] at hige
      have hiEq : i.toNat = P.terms.length := Nat.le_antisymm hile hige
      rw [hiEq, List.take_length] at hdg
      exact hQ g stl ml hwfL hExtL (Or.inr hdg) (hPAt stl ml hExtL hml)
  · fsteps_straight
    exact hJ 1#64 0#64 m ⟨st, hwfSt, PoolState.Extends.refl st, Nat.zero_le _,
      by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.foldl_nil]
         exact BigInt.Denotes.zero st, hflatB⟩

/-- `fmpz_mpoly_scalar_divexact_fmpz(pool, p, c) -> {0, 1}`: in-place exact division by `c ≠ 0`. -/
theorem fmpz_mpoly_scalar_divexact_fmpz_wp (Γ : Env)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpzMpolyScalarDivexactFmpzSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_scalar_divexact_fmpz.body xs m Q X := by
  rintro ⟨pool, p, cH, ⟨⟩⟩ m Q X ⟨st, P, c, alloc, dP, R, hwfSt, hdc, hdvd, hm, hQ⟩
  have hcan : mpolyIsCanonical P := by
    have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := fperm% hm
    rcases sep_iff.mp h with ⟨_, _, _, _, ⟨hp, _⟩, _⟩; exact hp.1
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
      hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
        have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := fperm% hm
        exact withDom_mono_pred (fun _ hp => hp.2) h)
  let Hdr := mbHdr p cPtr ePtr P.terms.length alloc P.nvars ⋆
    array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R
  have hflatB : (BiPool.At pool st ⋆ array64 cPtr (hs ++ cTail) ⋆ Hdr) m := by
    dsimp only [Hdr]; unfold mbHdr; fperm hflat
  have hlenLt58 : P.terms.length < 2 ^ 58 := mb_len_lt58_cap hlen hal hlt
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := fk_ofNat58 hlenLt58
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    mbHdr_load_len (by dsimp only [Hdr] at hflatB; fperm hflatB)
  have hSlotPack : ∀ (stl : PoolState) (hsL : List (BitVec 64)) (ml : Mem 64),
      hsL.length = P.terms.length →
      (BiPool.At pool stl ⋆ array64 cPtr (hsL ++ cTail) ⋆ Hdr) ml →
      (BiPool.At pool stl ⋆ WithDom (FmpzMpolySlotCapNv p P.nvars alloc) dP ⋆ R) ml := by
    intro stl hsL ml hlenL hml
    have hAllocEq : (hsL ++ cTail).length = alloc := by
      rw [List.length_append, hlenL, ← hlen, hal]
    have hbuf : (WithDom (FmpzMpolyBufAt p P.nvars P.terms.length (hsL ++ cTail)
        (mpolyEncodeExps P.terms ++ eTail)) dP ⋆ (BiPool.At pool stl ⋆ R)) ml :=
      fmpzMpolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr) (nv := P.nvars)
        (n := P.terms.length) (cs := hsL ++ cTail) (es := mpolyEncodeExps P.terms ++ eTail)
        (D := dP) (by rw [List.length_append, hlenL]; exact Nat.le_add_right _ _)
        (hAllocEq.symm ▸ hlt) hnvLt
        (by rw [List.length_append, mpolyEncodeExps_length hlenE, het, List.length_append,
              hlenL, ← hlen, Nat.add_mul])
        (by intro k; rw [hD k]; simp only [List.length_append, hlenL, ← hlen, hal,
              mpolyEncodeExps_length hlenE, het, ← Nat.add_mul])
        (by rw [hAllocEq]; dsimp only [Hdr] at hml; unfold mbHdr at hml; fperm hml)
    have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p P.nvars alloc)
      (fun _ hb => ⟨P.terms.length, hsL ++ cTail, mpolyEncodeExps P.terms ++ eTail,
        hAllocEq, hb⟩) hbuf
    fperm hSl
  dsimp only [Func.wp, fmpz_mpoly_scalar_divexact_fmpz, fmpz_mpoly_scalar_divexact_fmpz_body]
  fbranch hc0 hcNz
  · exact (hQ 0#64 st m (Or.inl rfl) hwfSt (PoolState.Extends.refl st)).2 rfl
      (hSlotPack st hs m hlen hflatB)
  · have hcIntNz : c ≠ 0 := fun h => hcNz ((BigInt.Denotes.eq_one_iff hdc).mpr h)
    have hdvdAll : ∀ t ∈ P.terms, c ∣ t.coeff := hdvd hcIntNz
    fbranch hc1 hcNe1
    · have hcEq1 : c = 1 := (BigInt.Denotes.eq_three_iff hdc).mp hc1
      have hDiv1 : mpolyScalarDivSpec P c = P := by rw [hcEq1]; exact mpolyScalarDivSpec_one P
      rw [hDiv1] at hQ
      exact (hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl hcIntNz hm
    · fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
      fbranch hlen0 hlenNz
      · have hnil : P.terms = [] :=
          List.eq_nil_of_length_eq_zero (mb_eq_zero_of_bv64 hlenNat hlen0)
        have hDiv0 : mpolyScalarDivSpec P c = P := by
          unfold mpolyScalarDivSpec
          cases P; dsimp only at hnil ⊢; subst hnil; rfl
        rw [hDiv0] at hQ
        exact (hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl hcIntNz hm
      · fwhile_vars (μ := fun i => P.terms.length - i.toNat)
          (inv := fun i ml =>
            ∃ (stl : PoolState) (hsL : List (BitVec 64)),
              stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ P.terms.length ∧
              hsL.length = P.terms.length ∧
              BigIntListDenotes stl (hsL.take i.toNat)
                ((P.terms.take i.toNat).map fun t => t.coeff.ediv c) ∧
              hsL.drop i.toNat = hs.drop i.toNat ∧
              (BiPool.At pool stl ⋆ array64 cPtr (hsL ++ cTail) ⋆ Hdr) ml)
        · rintro ⟨stl, hsL, hwfL, hExtL, hile, hlenL, hdenPref, hdropEq, hml⟩
          have hldL : loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
            mbHdr_load_len (by dsimp only [Hdr] at hml; fperm hml)
          fsteps_straight; refine wp_ld hldL ?_; fsteps_straight
          fbranch hilt hige
          · rw [hlenNat] at hilt
            have hiHs : i.toNat < hs.length := hlen.symm ▸ hilt
            have hiHsL : i.toNat < hsL.length := hlenL.symm ▸ hilt
            have hldC : loadVal ml i64 p = some cPtr :=
              mbHdr_load_c (by dsimp only [Hdr] at hml; fperm hml)
            have hAiEq : hsL[i.toNat]'hiHsL = hs[i.toNat]'hiHs :=
              mb_getElem_of_drop_eq hiHsL hiHs hdropEq
            have hldCi : loadVal ml i64 (cPtr + i * 8#64) = some (hs[i.toNat]'hiHs) := by
              have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := hsL ++ cTail) (i := i)
                (mb_lt_append_left hilt hlenL) (fperm% hml)
              rw [List.getElem_append_left hiHsL, hAiEq] at h; exact h
            have hdCi : BigInt.Denotes stl (hs[i.toNat]'hiHs) (P.terms[i.toNat]'hilt).coeff := by
              have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hden) i.toNat
                hiHs (by rw [List.length_map]; exact hilt)
              rwa [List.getElem_map] at h
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := mb_add1_lt58 hilt hlenLt58
            fjoin_vars (inv := fun qh ml1 =>
              ∃ stl1 : PoolState,
                stl1.Wf ∧ stl.Extends stl1 ∧
                (qh = 0#64 ∨ BigInt.Denotes stl1 qh ((P.terms[i.toNat]'hilt).coeff.ediv c)) ∧
                (BiPool.At pool stl1 ⋆ array64 cPtr (hsL ++ cTail) ⋆ Hdr) ml1)
            · rintro ⟨stl1, hwf1, hExtL1, hqRes, hml1⟩
              have hExt1 := PoolState.Extends.trans hExtL hExtL1
              fbranch hq0 hqNz
              · exact (hQ 0#64 stl1 ml1 (Or.inl rfl) hwf1 hExt1).2 rfl
                  (hSlotPack stl1 hsL ml1 hlenL hml1)
              · have hdq : BigInt.Denotes stl1 qh ((P.terms[i.toNat]'hilt).coeff.ediv c) := by
                  rcases hqRes with h0 | hd; exact absurd h0 hqNz; exact hd
                have hldC1 : loadVal ml1 i64 p = some cPtr :=
                  mbHdr_load_c (by dsimp only [Hdr] at hml1; fperm hml1)
                obtain ⟨hst, hml2⟩ := array64_store_idx_mp (i := i) (v := qh)
                  (mb_lt_append_left hilt hlenL)
                  (fperm% hml1 : (array64 cPtr (hsL ++ cTail) ⋆ _) ml1)
                rw [List.set_append_left (h := hiHsL)] at hml2
                have hdenPref' : BigIntListDenotes stl1 ((hsL.set i.toNat qh).take (i + 1#64).toNat)
                    ((P.terms.take (i + 1#64).toNat).map fun t => t.coeff.ediv c) :=
                  hi1.symm ▸ mb_set_take_denotes hExtL1 hlenL hilt hdenPref hdq
                have hdrop' : (hsL.set i.toNat qh).drop (i + 1#64).toNat =
                    hs.drop (i + 1#64).toNat :=
                  hi1.symm ▸ mb_set_drop_succ hdropEq
                refine ⟨cPtr, hldC1, hst, ?_⟩
                exact hBack (i + 1#64) (storeMem ml1 i64 (cPtr + i * 8#64) qh)
                  (hi1.symm ▸ fk_sub_dec hilt)
                  ⟨stl1, hsL.set i.toNat qh, hwf1, hExt1,
                   hi1.symm ▸ Nat.succ_le_of_lt hilt, (List.length_set).trans hlenL,
                   hdenPref', hdrop', fperm% hml2⟩
            · fbranch hcNeg1 hcOther
              · have hcEqNeg1 : c = -1 := by
                  have hdcL := BigInt.Denotes.mono hExtL hdc
                  rw [hcNeg1] at hdcL
                  exact BigInt.Denotes.eq_unique hdcL mb_inline_neg1
                refine ⟨cPtr, hldC, hs[i.toNat]'hiHs, hldCi, ?_⟩
                refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
                refine ⟨stl, (P.terms[i.toNat]'hilt).coeff, _, hwfL, hdCi, fperm% hml, ?_⟩
                dsimp only; intro res stl1 ml1 hwf1 hExtL1 hres hml1
                have hed : -(P.terms[i.toNat]'hilt).coeff = (P.terms[i.toNat]'hilt).coeff.ediv c :=
                  by rw [hcEqNeg1]; exact (int_ediv_neg_one _).symm
                rw [hed] at hres
                exact hJ res ml1 ⟨stl1, hwf1, hExtL1, hres, fperm% hml1⟩
              · refine ⟨cPtr, hldC, hs[i.toNat]'hiHs, hldCi, ?_⟩
                refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
                have hopt : (BiPool.At pool stl ⋆ optCell64 0#64 0#64 ⋆
                    (array64 cPtr (hsL ++ cTail) ⋆ Hdr)) ml := by
                  unfold optCell64; simp only [↓reduceIte]; fperm hml
                refine ⟨stl, (P.terms[i.toNat]'hilt).coeff, c, 0#64, _, hwfL, hdCi,
                  BigInt.Denotes.mono hExtL hdc, hopt, ?_⟩
                dsimp only; intro qh rh stl1 ml1 hwf1 hExtL1 hqRes hml1
                unfold optCell64 at hml1
                rw [ite_eq_left (show (0 : BitVec 64) = 0#64 from rfl)] at hml1
                exact hJ qh ml1 ⟨stl1, hwf1, hExtL1,
                  hqRes.elim Or.inl (fun h => Or.inr h.2.1), fperm% hml1⟩
          · rw [hlenNat] at hige
            have hiEq : i.toNat = P.terms.length := Nat.le_antisymm hile hige
            rw [hiEq, List.take_of_length_le (Nat.le_of_eq hlenL), List.take_length] at hdenPref
            have hcanDiv : mpolyIsCanonical (mpolyScalarDivSpec P c) :=
              mpolyScalarDiv_isCanonical hcan hcIntNz hdvdAll
            have hu32Div : mpolyExpsU32 (mpolyScalarDivSpec P c).terms := by
              intro u hu; unfold mpolyScalarDivSpec at hu; simp only [List.mem_map] at hu
              rcases hu with ⟨t, ht, rfl⟩; exact hu32 t ht
            have hencDiv : mpolyEncodeExps (mpolyScalarDivSpec P c).terms =
              mpolyEncodeExps P.terms := by
              unfold mpolyScalarDivSpec mpolyEncodeExps
              rw [List.flatMap_map]
            have hlenDiv : (mpolyScalarDivSpec P c).terms.length = P.terms.length :=
              List.length_map _
            have hdenDiv : BigIntListDenotes stl hsL
                ((mpolyScalarDivSpec P c).terms.map fun t => t.coeff) := by
              unfold mpolyScalarDivSpec; rw [List.map_map]; exact hdenPref
            have hnvDiv : (mpolyScalarDivSpec P c).nvars = P.nvars := rfl
            have hpack : (WithDom (FmpzMpolyAtCap stl p (mpolyScalarDivSpec P c) alloc) dP ⋆
                (BiPool.At pool stl ⋆ R)) ml :=
              fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
                (hs := hsL) (cTail := cTail) (eTail := eTail) hcanDiv hu32Div hnvLt
                (hlenL.trans hlenDiv.symm) (by rw [hlenL, ← hlen, hal]) hlt het hdenDiv hD
                (by rw [hnvDiv, hlenDiv, hencDiv]; dsimp only [Hdr] at hml; unfold mbHdr at hml
                    fperm hml)
            exact (hQ 1#64 stl ml (Or.inr rfl) hwfL hExtL).1 rfl hcIntNz (fperm% hpack)
        · fsteps_straight
          exact hJ 0#64 m ⟨st, hs, hwfSt, PoolState.Extends.refl st, Nat.zero_le _, hlen,
            by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.take_zero]
               trivial,
            rfl, hflatB⟩

/-- `fmpz_mpoly_neg(ctx, res, a) -> {0, 1}`: aliasing-safe `res = -A`, zero-realloc when
`res = a` or `(nvRes = A.nvars ∧ A.terms.length ≤ allocRes)`. -/
theorem fmpz_mpoly_neg_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpzMpolyNegSpec xs m Q X → Func.wp Γ fmpz_mpoly_neg.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, nvRes, allocRes, allocA, dRes, dA, R, hwfSt, hwfAr, hm, hQ⟩
  have hUnp :=
    mpolyCtxPtrs_unpack (fperm% hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hUnp)
  dsimp only [Func.wp, fmpz_mpoly_neg, fmpz_mpoly_neg_body]
  fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, nvRes, allocRes, allocA, dRes, dA,
    cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
    hwfSt, hwfAr, fperm% hUnp, ?_⟩
  dsimp only; intro rc ar1 allocRes1 dRes1 m1 hrc hwfAr1 hExtAr1 hCons1 hNoRealloc
  refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1
    fguard; fsteps_straight
    unfold FmpzMpolyUnaryCapPost at hm1
    have hm1F : (WithDom (FmpzMpolyAtCap st resPtr A allocRes1) dRes1 ⋆
        (FlintArenaAt arena ar1 ⋆ FmpzMpolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m1 := fperm% hm1
    have hcanA : mpolyIsCanonical A := by
      rcases sep_iff.mp hm1F with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
        hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hm1F)
    have hldPool : loadVal m1 i64 ctx = some pool := loadVal_cell64 (fperm% hflat)
    have hlenLt58 : A.terms.length < 2 ^ 58 := mb_len_lt58_cap hlen hal hlt
    have hlenNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := fk_ofNat58 hlenLt58
    let Hdr := mbHdr resPtr cPtr ePtr A.terms.length allocRes1 A.nvars ⋆
      array (t := i32) ePtr (mpolyEncodeExps A.terms ++ eTail) ⋆ R
    refine wp_ld hldPool ?_; fsteps_straight
    fwhile_vars (μ := fun i => A.terms.length - i.toNat)
      (inv := fun i ml =>
        ∃ (stl : PoolState) (hsL : List (BitVec 64)),
          stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ A.terms.length ∧ hsL.length = A.terms.length ∧
          BigIntListDenotes stl (hsL.take i.toNat)
            ((A.terms.take i.toNat).map fun t => -t.coeff) ∧
          hsL.drop i.toNat = hs.drop i.toNat ∧
          (MpolyCtxPtrs ctx pool arena stl ar1 ⋆ array64 cPtr (hsL ++ cTail) ⋆
           FmpzMpolyUnaryCapRest stl resPtr aPtr A allocA dA ⋆ Hdr) ml)
    · rintro ⟨stl, hsL, hwfL, hExtL, hile, hlenL, hdenPref, hdropEq, hml⟩
      have hldLen : loadVal ml i64 (resPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
        mbHdr_load_len (by dsimp only [Hdr] at hml; fperm hml)
      fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
      fbranch hilt hige
      · rw [hlenNat] at hilt
        have hiHs : i.toNat < hs.length := hlen.symm ▸ hilt
        have hiHsL : i.toNat < hsL.length := hlenL.symm ▸ hilt
        have hldC : loadVal ml i64 resPtr = some cPtr :=
          mbHdr_load_c (by dsimp only [Hdr] at hml; fperm hml)
        have hAiEq : hsL[i.toNat]'hiHsL = hs[i.toNat]'hiHs :=
          mb_getElem_of_drop_eq hiHsL hiHs hdropEq
        have hldCi : loadVal ml i64 (cPtr + i * 8#64) = some (hs[i.toNat]'hiHs) := by
          have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := hsL ++ cTail) (i := i)
            (mb_lt_append_left hilt hlenL) (fperm% hml)
          rw [List.getElem_append_left hiHsL, hAiEq] at h; exact h
        have hdCi : BigInt.Denotes stl (hs[i.toNat]'hiHs) (A.terms[i.toNat]'hilt).coeff := by
          have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hden) i.toNat
            hiHs (by rw [List.length_map]; exact hilt)
          rwa [List.getElem_map] at h
        have hUnpL := mpolyCtxPtrs_unpack
          (fperm% hml : (MpolyCtxPtrs ctx pool arena stl ar1 ⋆ _) ml)
        refine ⟨cPtr, hldC, hs[i.toNat]'hiHs, hldCi, ?_⟩
        refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (A.terms[i.toNat]'hilt).coeff, _, hwfL, hdCi, fperm% hUnpL, ?_⟩
        dsimp only; intro ch stl1 ml1 hwf1 hExtL1 hcRes hml1
        have hExt01 := PoolState.Extends.trans hExtL hExtL1
        have hCtx1 := mpolyCtxPtrs_pack (fperm% hml1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl1 ⋆
           FlintArenaAt arena ar1 ⋆ _) ml1)
        have hRest1 : (MpolyCtxPtrs ctx pool arena stl1 ar1 ⋆ array64 cPtr (hsL ++ cTail) ⋆
            FmpzMpolyUnaryCapRest stl1 resPtr aPtr A allocA dA ⋆ Hdr) ml1 := by
          have h0 : (FmpzMpolyUnaryCapRest stl resPtr aPtr A allocA dA ⋆
              (MpolyCtxPtrs ctx pool arena stl1 ar1 ⋆ array64 cPtr (hsL ++ cTail) ⋆ Hdr)) ml1 :=
            fperm% hCtx1
          exact fperm% (sep_mono (fun _ hr => FmpzMpolyUnaryCapRest.mono hExtL1 hr) h0)
        fbranch hc0 hcNz
        · have hAllocEq : (hsL ++ cTail).length = allocRes1 := by
            rw [List.length_append, hlenL, ← hlen, hal]
          have hbuf : (WithDom (FmpzMpolyBufAt resPtr A.nvars A.terms.length (hsL ++ cTail)
                (mpolyEncodeExps A.terms ++ eTail)) dRes1 ⋆
                (MpolyCtxPtrs ctx pool arena stl1 ar1 ⋆
                 FmpzMpolyUnaryCapRest stl1 resPtr aPtr A allocA dA ⋆ R)) ml1 :=
            fmpzMpolyBufAt_withDom_pack (p := resPtr) (cPtr := cPtr) (ePtr := ePtr)
              (nv := A.nvars) (n := A.terms.length) (cs := hsL ++ cTail)
              (es := mpolyEncodeExps A.terms ++ eTail) (D := dRes1)
              (by rw [List.length_append, hlenL]; exact Nat.le_add_right _ _)
              (hAllocEq.symm ▸ hlt) hnvLt
              (by rw [List.length_append, mpolyEncodeExps_length hlenE, het, List.length_append,
                    hlenL, ← hlen, Nat.add_mul])
              (by intro k; rw [hD k]; simp only [List.length_append, hlenL, ← hlen, hal,
                    mpolyEncodeExps_length hlenE, het, ← Nat.add_mul])
              (by rw [hAllocEq]; dsimp only [Hdr] at hRest1; unfold mbHdr at hRest1; fperm hRest1)
          have hFail : (MpolyCtxPtrs ctx pool arena stl1 ar1 ⋆
              FmpzMpolyUnaryCapFail stl1 resPtr aPtr A allocRes1 allocA dRes1 dA ⋆ R) ml1 := by
            unfold FmpzMpolyUnaryCapFail
            have hSl := withDom_mono_pred (P' := FmpzMpolySlotCap resPtr allocRes1)
              (fun _ hb => fmpzMpolySlotCapNv_to_slotCap
                ⟨A.terms.length, hsL ++ cTail, mpolyEncodeExps A.terms ++ eTail,
                 hAllocEq, hb⟩) hbuf
            fperm hSl
          exact (hQ 0#64 stl1 ar1 allocRes1 dRes1 ml1 (Or.inl rfl) hwf1 hExt01 hwfAr1 hExtAr1
            hCons1 (fun hcond => let ⟨_, hA, hD, hL⟩ := hNoRealloc hcond; ⟨hA, hD, hL⟩)).2
            rfl hFail
        · have hdch : BigInt.Denotes stl1 ch (-(A.terms[i.toNat]'hilt).coeff) := by
            rcases hcRes with h0 | hd; exact absurd h0 hcNz; exact hd
          have hldC1 : loadVal ml1 i64 resPtr = some cPtr :=
            mbHdr_load_c (by dsimp only [Hdr] at hRest1; fperm hRest1)
          obtain ⟨hst, hml2⟩ := array64_store_idx_mp (i := i) (v := ch)
            (mb_lt_append_left hilt hlenL)
            (fperm% hRest1 : (array64 cPtr (hsL ++ cTail) ⋆ _) ml1)
          rw [List.set_append_left (h := hiHsL)] at hml2
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := mb_add1_lt58 hilt hlenLt58
          have hdenPref' : BigIntListDenotes stl1 ((hsL.set i.toNat ch).take (i + 1#64).toNat)
              ((A.terms.take (i + 1#64).toNat).map fun t => -t.coeff) :=
            hi1.symm ▸ mb_set_take_denotes hExtL1 hlenL hilt hdenPref hdch
          have hdrop' : (hsL.set i.toNat ch).drop (i + 1#64).toNat = hs.drop (i + 1#64).toNat :=
            hi1.symm ▸ mb_set_drop_succ hdropEq
          refine ⟨cPtr, hldC1, hst, ?_⟩
          exact hBack (i + 1#64) (storeMem ml1 i64 (cPtr + i * 8#64) ch)
            (hi1.symm ▸ fk_sub_dec hilt)
            ⟨stl1, hsL.set i.toNat ch, hwf1, hExt01,
             hi1.symm ▸ Nat.succ_le_of_lt hilt, (List.length_set).trans hlenL,
             hdenPref', hdrop', fperm% hml2⟩
      · rw [hlenNat] at hige
        have hiEq : i.toNat = A.terms.length := Nat.le_antisymm hile hige
        rw [hiEq, List.take_of_length_le (Nat.le_of_eq hlenL), List.take_length] at hdenPref
        have hnegEq := mpolyNeg_direct hcanA
        have hcanNeg : mpolyIsCanonical (mpolyNeg A) :=
          mpolyNeg_isCanonical (fun t ht => (hcanA.1 t ht).2)
        have hu32Neg : mpolyExpsU32 (mpolyNeg A).terms := by
          rw [hnegEq]; intro u hu; simp only [List.mem_map] at hu
          rcases hu with ⟨t, ht, rfl⟩; exact hu32 t ht
        have hencNeg : mpolyEncodeExps (mpolyNeg A).terms = mpolyEncodeExps A.terms := by
          rw [hnegEq]; unfold mpolyEncodeExps; rw [List.flatMap_map]
        have hlenNeg : (mpolyNeg A).terms.length = A.terms.length := by
          rw [hnegEq, List.length_map]
        have hdenNeg : BigIntListDenotes stl hsL ((mpolyNeg A).terms.map fun t => t.coeff) := by
          rw [hnegEq, List.map_map]; exact hdenPref
        have hnvNeg : (mpolyNeg A).nvars = A.nvars := by rw [hnegEq]
        have hpack : (WithDom (FmpzMpolyAtCap stl resPtr (mpolyNeg A) allocRes1) dRes1 ⋆
            (MpolyCtxPtrs ctx pool arena stl ar1 ⋆
             FmpzMpolyUnaryCapRest stl resPtr aPtr A allocA dA ⋆ R)) ml :=
          fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cPtr) (ePtr := ePtr)
            (hs := hsL) (cTail := cTail) (eTail := eTail) hcanNeg hu32Neg hnvLt
            (hlenL.trans hlenNeg.symm) (by rw [hlenL, ← hlen, hal]) hlt het hdenNeg hD
            (by rw [hnvNeg, hlenNeg, hencNeg]; dsimp only [Hdr] at hml; unfold mbHdr at hml
                fperm hml)
        have hmPost : (MpolyCtxPtrs ctx pool arena stl ar1 ⋆
            FmpzMpolyUnaryCapPost stl resPtr aPtr A (mpolyNeg A) allocRes1 allocA dRes1 dA ⋆
              R) ml := by
          unfold FmpzMpolyUnaryCapPost; fperm hpack
        exact (hQ 1#64 stl ar1 allocRes1 dRes1 ml (Or.inr rfl) hwfL hExtL hwfAr1 hExtAr1 hCons1
          (fun hcond => let ⟨_, hA, hD, hL⟩ := hNoRealloc hcond; ⟨hA, hD, hL⟩)).1 rfl hmPost
    · fsteps_straight
      have hCtx0 := mpolyCtxPtrs_pack (fperm% hflat :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar1 ⋆ _) m1)
      exact hJ 0#64 m1 ⟨st, hs, hwfSt, PoolState.Extends.refl st, Nat.zero_le _, hlen,
        by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.take_zero]; trivial,
        rfl, by dsimp only [Hdr]; unfold mbHdr; fperm hCtx0⟩
  · subst h0
    fguard; fsteps_straight
    have hCtx1 := mpolyCtxPtrs_pack (fperm% hm1 :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FlintArenaAt arena ar1 ⋆ _) m1)
    exact (hQ 0#64 st ar1 allocRes1 dRes1 m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
      hwfAr1 hExtAr1 hCons1
      (fun hcond => let ⟨hrc, _⟩ := hNoRealloc hcond; absurd hrc (by decide))).2
      rfl (fperm% hCtx1)

/-- `fmpz_mpoly_primitive_part_inplace(pool, p) -> {0, 1}`: positive-lead primitive part. -/
theorem fmpz_mpoly_primitive_part_inplace_wp (Γ : Env)
    (hCont : Γ.Has "fmpz_mpoly_content" fmpzMpolyContentSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hSdiv : Γ.Has "fmpz_mpoly_scalar_divexact_fmpz" fmpzMpolyScalarDivexactFmpzSpec) :
    ∀ xs m Q X, fmpzMpolyPrimitivePartInplaceSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_primitive_part_inplace.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, alloc, dP, R, hwfSt, hm, hQ⟩
  have hcan : mpolyIsCanonical P := by
    have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := fperm% hm
    rcases sep_iff.mp h with ⟨_, _, _, _, ⟨hp, _⟩, _⟩; exact hp.1
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
      hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
        have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := fperm% hm
        exact withDom_mono_pred (fun _ hp => hp.2) h)
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length :=
    mb_ofNat_cap hlen hal hlt
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpz_mpoly_primitive_part_inplace, fmpz_mpoly_primitive_part_inplace_body]
  fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
  fbranch hlen0 hlenNz
  · have hnil : P.terms = [] :=
      List.eq_nil_of_length_eq_zero (mb_eq_zero_of_bv64 hlenNat hlen0)
    have hsc1 : mpolyScaleSpec 1 P = P := by
      unfold mpolyScaleSpec; cases P; dsimp only at hnil ⊢; subst hnil; rfl
    exact (hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl P rfl (fun _ => rfl)
      (fun h => absurd hnil h) ⟨1, by decide, hsc1⟩ hm
  · have hne : P.terms ≠ [] := fun h0 => hlenNz (by rw [h0]; rfl)
    have hcontPos : 0 < mpolyContentSpec P := mpolyContent_pos_of_ne_nil hcan hne
    refine wp_call_spec hCont ?_; dsimp only [vals, Arg.val]
    refine ⟨st, P, alloc, dP, R, hwfSt, hm, ?_⟩
    dsimp only; intro cH st1 m1 hwf1 hExt1 hcRes hm1
    fbranch hc0 hcNz
    · have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p P.nvars alloc)
        (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
        (fperm% hm1 : (WithDom (FmpzMpolyAtCap st1 p P alloc) dP ⋆ _) m1)
      exact (hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hSl)
    · have hdc1 : BigInt.Denotes st1 cH (mpolyContentSpec P : Int) := by
        rcases hcRes with h0 | hd; exact absurd h0 hcNz; exact hd
      cases hts : P.terms with
      | nil => exact absurd hts hne
      | cons t0 tRest =>
        obtain ⟨cPtr1, ePtr1, hs1, cTail1, eTail1, _, _, _, hlen1, _, _, _, _, hden1, _,
            hflat1⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
              have h : (WithDom (FmpzMpolyAtCap st1 p P alloc) dP ⋆ (BiPool.At pool st1 ⋆ R)) m1 :=
                fperm% hm1
              exact withDom_mono_pred (fun _ hp => hp.2) h)
        cases hs1 with
        | nil => rw [hts] at hlen1; cases hlen1
        | cons h0 hsRest =>
          have hd0 : BigInt.Denotes st1 h0 t0.coeff := by rw [hts] at hden1; exact hden1.1
          have ht0Nz : t0.coeff ≠ 0 := (hcan.1 t0 (by rw [hts]; exact List.mem_cons_self ..)).1
          have hldC1 : loadVal m1 i64 p = some cPtr1 := loadVal_cell64 (fperm% hflat1)
          have hldH0 : loadVal m1 i64 (cPtr1 + 0#64 * 8#64) = some h0 :=
            array64_load_idx_mp (m := m1) (a := cPtr1) (xs := (h0 :: hsRest) ++ cTail1) (i := 0#64)
              (Nat.zero_lt_succ _) (fperm% hflat1)
          fjoin_vars (inv := fun cH2 m2 =>
            ∃ (st2 : PoolState) (cVal : Int),
              st2.Wf ∧ st.Extends st2 ∧
              BigInt.Denotes st2 cH2 cVal ∧
              cVal ≠ 0 ∧
              (∀ t ∈ P.terms, cVal ∣ t.coeff) ∧
              0 < t0.coeff.ediv cVal ∧
              (BiPool.At pool st2 ⋆ WithDom (FmpzMpolyAtCap st2 p P alloc) dP ⋆ R) m2)
          · rintro ⟨st2, cVal, hwf2, hExt2, hdc2, hcValNz, hdvd2, hleadPos, hm2⟩
            fsteps_straight; refine wp_call_spec hSdiv ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, P, cVal, alloc, dP, R, hwf2, hdc2, fun _ => hdvd2, hm2, ?_⟩
            dsimp only; intro rc st3 m3 hrc hwf3 hExt23
            have hExt03 := PoolState.Extends.trans hExt2 hExt23
            refine ⟨fun h1 _ hm3 => ?_, fun h0 hm3 => ?_⟩
            · subst h1
              let P' := mpolyScalarDivSpec P cVal
              have hP'Terms : P'.terms = ⟨t0.coeff.ediv cVal, t0.exp⟩ ::
                  (tRest.map fun t => ⟨t.coeff.ediv cVal, t.exp⟩) := by
                dsimp only [P', mpolyScalarDivSpec]; rw [hts]; rfl
              have hscale : mpolyScaleSpec cVal P' = P :=
                mpolyScale_scalarDiv_cancel hcan hcValNz hdvd2
              exact (hQ 1#64 st3 m3 (Or.inr rfl) hwf3 hExt03).1 rfl P' rfl
                (fun h => absurd h hne)
                (fun _ => ⟨(by rw [hP'Terms]; intro h; cases h),
                      (by rw [hP'Terms]; exact hleadPos)⟩)
                ⟨cVal, hcValNz, hscale⟩ hm3
            · subst h0
              exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl hm3
          · refine ⟨cPtr1, hldC1, h0, hldH0, ?_⟩
            refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, t0.coeff, _, hwf1, hd0, fperm% hflat1, ?_⟩
            fbranch hneg hnonneg
            · have ht0Neg : t0.coeff < 0 := mb_bi_is_neg_true hneg
              refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
              refine ⟨st1, (mpolyContentSpec P : Int), _, hwf1, hdc1, fperm% hm1, ?_⟩
              dsimp only; intro cNeg st2 m2 hwf2 hExt12 hcNegRes hm2
              have hExt02 := PoolState.Extends.trans hExt1 hExt12
              have hm2Mono : (BiPool.At pool st2 ⋆ WithDom (FmpzMpolyAtCap st2 p P alloc) dP ⋆
                    R) m2 := by
                have h := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12 ha)
                  (fperm% hm2 :
                    (WithDom (FmpzMpolyAtCap st1 p P alloc) dP ⋆ (BiPool.At pool st2 ⋆ R)) m2)
                fperm h
              fbranch hcn0 hcnNz
              · have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p P.nvars alloc)
                  (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
                  (fperm% hm2Mono : (WithDom (FmpzMpolyAtCap st2 p P alloc) dP ⋆ _) m2)
                exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl (fperm% hSl)
              · have hdcNeg : BigInt.Denotes st2 cNeg (-(mpolyContentSpec P : Int)) := by
                  rcases hcNegRes with h0 | hd; exact absurd h0 hcnNz; exact hd
                have hdvdNeg : ∀ t ∈ P.terms, (-(mpolyContentSpec P : Int)) ∣ t.coeff := by
                  intro t ht
                  have ⟨k, hk⟩ := mpolyContent_dvd ht
                  exact ⟨-k, by rw [hk, Int.neg_mul_neg]; rfl⟩
                have hleadPos : 0 < t0.coeff.ediv (-(mpolyContentSpec P : Int)) :=
                  mb_lead_div_neg_pos hcontPos ht0Neg
                    (hdvdNeg t0 (by rw [hts]; exact List.mem_cons_self ..))
                have hcNegNe : -(mpolyContentSpec P : Int) ≠ 0 :=
                  Int.ne_of_lt (mb_neg_lt_zero (Int.natCast_pos.mpr hcontPos))
                exact hJ cNeg m2 ⟨st2, -(mpolyContentSpec P : Int), hwf2, hExt02, hdcNeg,
                  hcNegNe, hdvdNeg, hleadPos, hm2Mono⟩
            · have ht0Pos : 0 < t0.coeff :=
                mb_int_pos_of_nonneg_ne (mb_bi_is_neg_false hnonneg) ht0Nz
              have hleadPos : 0 < t0.coeff.ediv (mpolyContentSpec P : Int) :=
                mb_lead_div_pos hcontPos ht0Pos
                  (mpolyContent_dvd (p := P) (t := t0) (by rw [hts]; exact List.mem_cons_self ..))
              have hcPosNe : (mpolyContentSpec P : Int) ≠ 0 :=
                Int.ne_of_gt (Int.natCast_pos.mpr hcontPos)
              exact hJ cH m1 ⟨st1, (mpolyContentSpec P : Int), hwf1, hExt1, hdc1, hcPosNe,
                fun t ht => mpolyContent_dvd ht, hleadPos, hm1⟩

end

end LeanQbe.T.Examples.Flint.Proofs
