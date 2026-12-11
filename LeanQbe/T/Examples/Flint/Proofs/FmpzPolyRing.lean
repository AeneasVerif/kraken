/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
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
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT `fmpz_poly` Ring Ops (`Flint/Proofs/FmpzPolyRing.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for aliasing-safe ring & scalar operations (`11`–`15`, `18`, `19`):
* `fmpz_poly_neg`, `fmpz_poly_add`, `fmpz_poly_sub`, `fmpz_poly_scalar_mul_fmpz`,
  `fmpz_poly_scalar_divexact_fmpz`, `fmpz_poly_primitive_part`, `fmpz_poly_derivative`.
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
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Reusable `array64` / `BigIntListDenotes` & `zPolyAddRaw` / `zPolySub` Helpers -/

theorem list_take_set_prefix {α : Type _} {xs : List α} {i : Nat} {v : α} (hi : i < xs.length) :
    (xs.set i v).take (i + 1) = xs.take i ++ [v] := by
  rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_set_self]
  congr 1
  apply List.ext_getElem (by simp)
  intro k hk1 hk2; simp at hk1
  simp only [List.getElem_take, List.getElem_set_ne (by omega : i ≠ k)]

theorem zPolyAddRaw_length (A B : FmpzPoly) : (zPolyAddRaw A B).length = max A.length B.length := by
  induction A generalizing B with
  | nil => simp [zPolyAddRaw]
  | cons a as ih =>
    cases B with
    | nil => simp [zPolyAddRaw]
    | cons b bs => simp [zPolyAddRaw, ih bs]

theorem zPolyAddRaw_getElem (A B : FmpzPoly) (k : Nat) (hk : k < max A.length B.length) :
    (zPolyAddRaw A B)[k]'(by rw [zPolyAddRaw_length]; exact hk) = A.getD k 0 + B.getD k 0 := by
  induction A generalizing B k with
  | nil => cases B with
    | nil => simp at hk
    | cons b bs =>
      have hk' : k < (b :: bs).length := by simpa using hk
      simp [zPolyAddRaw, List.getElem?_eq_getElem hk']
  | cons a as ih => cases B with
    | nil =>
      have hk' : k < (a :: as).length := by simpa using hk
      simp [zPolyAddRaw, List.getElem?_eq_getElem hk']
    | cons b bs => cases k with
      | zero => simp [zPolyAddRaw]
      | succ k' => exact ih bs k' (by simp at hk; omega)

def zPolySubRaw (A B : FmpzPoly) : FmpzPoly :=
  zPolyAddRaw A (B.map fun x => -x)

theorem zPolySubRaw_length (A B : FmpzPoly) : (zPolySubRaw A B).length = max A.length B.length := by
  simp [zPolySubRaw, zPolyAddRaw_length]

theorem zPolySubRaw_getElem (A B : FmpzPoly) (k : Nat) (hk : k < max A.length B.length) :
    (zPolySubRaw A B)[k]'(by rw [zPolySubRaw_length]; exact hk) = A.getD k 0 - B.getD k 0 := by
  have hmap : (B.map fun x => -x).getD k 0 = -(B.getD k 0) := by
    by_cases hkb : k < B.length
    · rw [list_getD_lt (by simpa using hkb), list_getD_lt hkb, List.getElem_map]
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
  have h1 : (zPolyAddRaw A (B.map fun x => -x))[k]'(by
      rw [zPolyAddRaw_length, List.length_map]; exact hk) =
      A.getD k 0 + (B.map fun x => -x).getD k 0 :=
    zPolyAddRaw_getElem A (B.map fun x => -x) k (by simpa using hk)
  change (zPolyAddRaw A (B.map fun x => -x))[k]'(by
    rw [zPolyAddRaw_length, List.length_map]; exact hk) = _
  rw [h1, hmap]; omega

theorem zPolySub_eq_normalise_subRaw (A B : FmpzPoly) :
    zPolySub A B = zPolyNormalise (zPolySubRaw A B) := by
  unfold zPolySub zPolyNeg zPolyAdd
  apply zPolyNormalise_eq_of_getD
  intro k
  have h1 := zPolyAdd_getD A (zPolyNormalise (B.map fun c => -c)) k
  unfold zPolyAdd at h1
  rw [zPolyNormalise_getD] at h1
  rw [h1, zPolyNormalise_getD]
  by_cases hk : k < max A.length B.length
  · rw [list_getD_lt (l := zPolySubRaw A B) (by rw [zPolySubRaw_length]; exact hk),
      zPolySubRaw_getElem A B k hk]
    by_cases hkb : k < B.length
    · rw [list_getD_lt (l := B.map fun c => -c) (by simpa using hkb),
        list_getD_lt (l := B) hkb, List.getElem_map]; omega
    · rw [list_getD_eq_zero_of_le (l := B.map fun c => -c) (by simp; omega),
        list_getD_eq_zero_of_le (l := B) (by omega)]; omega
  · rw [list_getD_eq_zero_of_le (l := zPolySubRaw A B) (by rw [zPolySubRaw_length]; omega),
      list_getD_eq_zero_of_le (l := A) (by omega),
      list_getD_eq_zero_of_le (l := B.map fun c => -c) (by simp; omega)]; rfl

theorem zPolyDerivAux_length (idx : Nat) (cs : FmpzPoly) :
    (zPolyDerivAux idx cs).length = cs.length := by
  induction cs generalizing idx with
  | nil => rfl
  | cons _ _ ih => simp [zPolyDerivAux, ih]

theorem zPolyDerivAux_getElem (idx : Nat) (cs : FmpzPoly) (k : Nat) (hk : k < cs.length) :
    (zPolyDerivAux idx cs)[k]'(by rw [zPolyDerivAux_length]; exact hk) =
      ((idx + k : Nat) : Int) * cs[k]'hk := by
  induction cs generalizing idx k with
  | nil => simp at hk
  | cons c rest ih =>
    cases k with
    | zero => simp [zPolyDerivAux]
    | succ k' =>
      simpa [zPolyDerivAux, Nat.add_assoc, Nat.add_comm 1 k'] using
        ih (idx + 1) k' (Nat.lt_of_succ_lt_succ hk)

theorem zPolyScale_normalise_right (c : Int) (p : FmpzPoly) :
    zPolyScale c (zPolyNormalise p) = zPolyScale c p := by
  unfold zPolyScale
  apply zPolyNormalise_eq_of_getD
  intro k
  have h1 := zPolyScale_getD c (zPolyNormalise p) k
  have h2 := zPolyScale_getD c p k
  unfold zPolyScale at h1 h2
  rw [zPolyNormalise_getD] at h1 h2
  rw [h1, h2, zPolyNormalise_getD]

theorem zPolyScale_ediv_eq {A : FmpzPoly} {c : Int} (hnorm : zPolyIsNormal A)
    (hrem : ∀ k (hk : k < A.length), (A[k]'hk).emod c = 0) :
    zPolyScale c (zPolyNormalise (A.map fun x => x.ediv c)) = A := by
  rw [zPolyScale_normalise_right]
  unfold zPolyScale
  have hmap : (A.map fun x => x.ediv c).map (fun x => c * x) = A := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map]
    have hdiv : (A[k]'h2).emod c + c * (A[k]'h2).ediv c = A[k]'h2 :=
      Int.emod_add_mul_ediv (A[k]'h2) c
    rw [hrem k h2, Int.zero_add] at hdiv
    exact hdiv
  rw [hmap, ← hnorm]

theorem zPolyPrimitivePart_eq_ediv {P : FmpzPoly} (hnorm : zPolyIsNormal P) (hne : P ≠ []) :
    let d : Int := if zPolyLead P < 0 then -(zPolyContent P : Int) else (zPolyContent P : Int)
    d ≠ 0 ∧ zPolyPrimitivePart P = zPolyNormalise (P.map fun x => x.ediv d) := by
  have hcPos : 0 < zPolyContent P := zPolyContent_pos (by rwa [← hnorm])
  intro d
  have hdNz : d ≠ 0 := by dsimp [d]; split <;> omega
  refine ⟨hdNz, ?_⟩
  unfold zPolyPrimitivePart
  rw [← hnorm]
  cases hP : P with
  | nil => exact absurd hP hne
  | cons c cs =>
    dsimp only
    rw [← hP]
    simp only [show (if zPolyLead P < 0 then -(zPolyContent P : Int)
      else (zPolyContent P : Int)) = d from rfl, hdNz, ↓reduceIte]
    congr 1
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map]
    have hkP : k < P.length := by simpa using h1
    have hdvd : (zPolyContent P : Int) ∣ P[k]'hkP := by
      have h := zPolyContent_dvd_getD P k; rwa [list_getD_lt hkP] at h
    have hdvdD : d ∣ P[k]'hkP := by
      dsimp [d]; split
      · exact Int.neg_dvd.mpr hdvd
      · exact hdvd
    obtain ⟨q, hq⟩ := hdvdD
    have he1 : (d * q).ediv d = q := Int.mul_ediv_cancel_left q hdNz
    have ht1 : (d * q).tdiv d = q := Int.mul_tdiv_cancel_left q hdNz
    rw [hq, he1, ht1]

theorem bi_denotes_eq_neg_one_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 0xFFFFFFFFFFFFFFFF#64 ↔ z = -1 := by
  have henc : encodeInline (-1) = 0xFFFFFFFFFFFFFFFF#64 := by decide
  constructor
  · intro hEq; subst hEq
    rcases hd with ⟨hi, he⟩ | ⟨_, _, hev, _⟩
    · exact encodeInline_inj hi (by unfold isInlineInt; omega) (he.symm.trans henc.symm)
    · exact absurd hev (by decide)
  · rintro rfl
    rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
    · exact henc
    · exact absurd (by unfold isInlineInt; omega) hni

theorem fmpzPolyBinPre_eq_of_alias {st : PoolState} {res a b : BitVec 64} {A B : FmpzPoly}
    {alloc : Nat} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinPre st res a b A B alloc dRes ⋆ R) m) (heq : a = b) : A = B := by
  subst heq
  rcases sep_iff.mp hm with ⟨m1, _, _, _, hpre, _⟩
  unfold FmpzPolyBinPre at hpre
  by_cases h : res = a
  · simp only [h, ↓reduceIte] at hpre; exact hpre.1
  · simp only [h, ↓reduceIte] at hpre; exact hpre.1

theorem int_mul_comm_ediv_cancel {x c : Int} (hr : x.emod c = 0) :
    c * x.ediv c = x := by
  have h : x.emod c + c * x.ediv c = x := Int.emod_add_mul_ediv x c
  rw [hr, Int.zero_add] at h; exact h

private theorem list_cons_getElem_pred {α : Type _} {x : α} {xs p : List α} (hp : p = x :: xs)
    {n : Nat} (h1 : 0 < n) (h2 : n < p.length) :
    xs[n - 1]'(by subst hp; simp at h2; omega) = p[n]'h2 := by
  subst hp; cases n with
  | zero => omega
  | succ k => rfl

private theorem arena_restore_clearRetired {arena : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arena ar.clearRetired ⋆ (MemDom ar.retired ⋆ R)) m) :
    (FlintArenaAt arena ar ⋆ R) m := by
  unfold FlintArenaAt at hm ⊢
  dsimp only [ArenaState.clearRetired] at hm
  rw [memDom_empty] at hm
  framecalc using hm

private theorem pull_sep9_8 {P1 P2 P3 P4 P5 P6 P7 P8 P9 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ R) m) :
    (P9 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ R)) m := by
  framecalc using hm

private theorem pull_cell_rem_to_release {arena remSlot remV : BitVec 64} {arF ar1 : ArenaState}
    {P1 P2 P3 P4 P5 P6 P7 P8 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P1 ⋆ P2 ⋆ P3 ⋆ FlintArenaAt arena arF ⋆ cell64 remSlot remV ⋆ MemDom ar1.retired ⋆
      P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ R) m) :
    (FlintArenaAt arena arF ⋆ MemDom (inRange remSlot 8) ⋆ MemDom ar1.retired ⋆
      (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ R)) m := by
  have hr := sep_mono (P' := MemDom (inRange remSlot 8))
    (fun _ hc => region_to_memDom (by decide) (cell64_to_region hc))
    (by framecalc using hm : (cell64 remSlot remV ⋆ _) m)
  framecalc using hr

/-! ## 2. `fmpz_poly_neg`, `fmpz_poly_add`, `fmpz_poly_sub` (`11`–`13`) -/

/-- `fmpz_poly_neg(ctx, res, a) -> {0, 1}` preserving `a`'s capacity & domain. -/
theorem fmpz_poly_neg_cap_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyNegCapSpec xs m Q X → Func.wp Γ fmpz_poly_neg.body xs m Q X := by
  rintro ⟨ctx, res, a, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, hQ⟩
  have hRd0 := fmpzPolyUnaryCapPre_reads
    (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
  rcases hRd0 with ⟨_, _, _, hnormA, _, hAle, hltA, _, _, hldLA, _, _⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_neg, fmpz_poly_neg_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA, ?_⟩
  fbranch hlen0 hlenNz
  · have hA0 : A = [] := by
      have := congrArg BitVec.toNat hlen0; rw [hANat] at this
      exact List.eq_nil_of_length_eq_zero this
    have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
        FmpzPolyUnaryCapRest st res a A allocA dA)
      (fun _ => fmpzPolyUnaryCapPre_to_res)
      (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
    obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
      (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
    refine ⟨hst, ?_⟩
    have hpost : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
        FmpzPolyUnaryCapPost st res a A (zPolyNeg A) alloc allocA dRes dA ⋆ R)
        (storeMem m i64 (res + 8#64) 0#64) := by
      unfold FmpzPolyUnaryCapPost; rw [hA0] at hm1 ⊢
      rw [show zPolyNeg [] = [] from rfl]; framecalc using hm1
    exact (hQ 1#64 st ar alloc dRes (storeMem m i64 (res + 8#64) 0#64) (Or.inr rfl) hwf
      (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl hpost
  · have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FlintArenaAt arena ar ⋆ FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ R) m := by
      unfold FlintPolyCtxPtrs at hm; framecalc using hm
    obtain ⟨n0, ws0, hsA, hws0Len, _, hlenA, hdenA, hAlias0, hbuf0⟩ :=
      fmpzPolyUnaryCapPre_to_buf (by framecalc using hctx :
        (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
    have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
      loadVal_cell64 (by framecalc using hbuf0)
    refine ⟨arena, hldAr, ?_⟩
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, n0, ws0, dRes,
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R, harWf, by framecalc using hbuf0, ?_⟩
    dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExtAr hCons hNoRe
    constructor
    · intro hrc1 _ hgeA htake0 hm1
      subst hrc1
      fbranch hrc0 hrcNz
      · exact absurd hrc0 (by decide)
      · rw [hANat] at hgeA
        have hnoR : A.length ≤ alloc → ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc := fun h => by
          obtain ⟨ha, hd, hw⟩ := hNoRe (by rw [hANat, hws0Len]; exact h)
          exact ⟨ha, hd, by rw [hw, hws0Len]⟩
        obtain ⟨cR1, hn0le, hlt1, hdNew, hflat1⟩ := fmpzPolyBufAt_withDom_unpack
          (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ _) m1)
        have hldPool : loadVal m1 i64 ctx = some pool := loadVal_cell64 (by framecalc using hflat1)
        refine ⟨pool, hldPool, ?_⟩
        dsimp only
        let csNeg := A.map fun c => -c
        refine wp_loop_vars1 (fun i => A.length - i.toNat)
          (fun i ml =>
            ∃ (stl : PoolState) (wsL : List (BitVec 64)) (hwsLLen : wsL.length = ws1.length),
              stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ A.length ∧
              BigIntListDenotes stl (wsL.take i.toNat) (csNeg.take i.toNat) ∧
              (res = a → ∀ k (hk : k < A.length), i.toNat ≤ k →
                wsL[k]'(by omega) = hsA[k]'(by omega)) ∧
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
               FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆
               cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆
               FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ R) ml) ?_ ?_
        · rintro J i ml hBack ⟨stl, wsL, hwsLLen, hwfL, hExtL, hile, hdenL, hAlL, hml⟩
          dsimp only [Blocks.get_here]
          fbranch hilt hige
          · rw [hANat] at hilt
            obtain ⟨cA, hAi, hldCA, hldAi, hdAi⟩ := unary_load_a_coeff (m := ml) (i := i) hilt hlenA
              (by omega) (BigIntListDenotes.mono hExtL hdenA)
              (fun heq => hAlL heq i.toNat hilt (Nat.le_refl _))
              (by rw [hwsLLen]; framecalc using hml)
            refine ⟨cA, hldCA, hAi, hldAi, ?_⟩
            refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, A[i.toNat]'hilt,
              cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar1 ⋆
              cell64 res cR1 ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
              cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆
              FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ R, hwfL, hdAi,
              by framecalc using hml, ?_⟩
            dsimp only; intro c st2 m2 hwf2 hExtL2 hcRes hm2
            have hExt02 := PoolState.Extends.trans hExtL hExtL2
            have hm2' := sep_mono (P' := FmpzPolyUnaryCapRest st2 res a A allocA dA)
              (fun _ => FmpzPolyUnaryCapRest.mono hExtL2)
              (by framecalc using hm2 : (FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ _) m2)
            fbranch hc0 hcNz
            · have hpackFail := fmpzPolySlotCap_withDom_pack (p := res) (cPtr := cR1) (n := n0)
                (alloc := ws1.length) (ws := wsL) (D := dNew) hn0le hwsLLen hlt1 hdNew
                (by framecalc using hm2' :
                  (cell64 res cR1 ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
                   cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆ _) m2)
              exact (hQ 0#64 st2 ar1 ws1.length dNew m2 (Or.inl rfl) hwf2 hExt02 har1 hExtAr hCons
                hnoR).2 rfl
                (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hpackFail)
            · have hcDen : BigInt.Denotes st2 c (-(A[i.toNat]'hilt)) := by
                rcases hcRes with h0 | hd
                · exact absurd h0 hcNz
                · exact hd
              have hldCR : loadVal m2 i64 res = some cR1 := loadVal_cell64 (by framecalc using hm2')
              obtain ⟨hstOk, hm3⟩ := array64_store_idx (i := i) (v := c) (by omega)
                (by framecalc using hm2' : (array64 cR1 wsL ⋆ _) m2)
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ⟨cR1, hldCR, hstOk, ?_⟩
              dsimp only [Arg.val, lift2]
              refine hBack (i + 1#64) _ (by omega) ⟨st2, wsL.set i.toNat c, by simp [hwsLLen],
                hwf2, hExt02, by omega, ?_, ?_, by framecalc using hm3⟩
              · rw [hi1, list_take_set_prefix (by omega),
                  List.take_succ_eq_append_getElem (by simp [csNeg]; exact hilt)]
                exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL2 hdenL)
                  ⟨by simpa [csNeg] using hcDen, trivial⟩
              · intro heq k hk hki
                rw [hi1] at hki
                rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                exact hAlL heq k hk (by omega)
          · rw [hANat] at hige
            have hiEq : i.toNat = A.length := by omega
            rw [hiEq, List.take_of_length_le (l := csNeg) (by simp [csNeg])] at hdenL
            obtain ⟨hstLen, hm1⟩ := store_cell64 (BitVec.ofNat 64 A.length)
              (by framecalc using hml : (cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆ _) ml)
            have hsplit : wsL = wsL.take A.length ++ wsL.drop A.length :=
              (List.take_append_drop A.length wsL).symm
            have hraw : (WithDom (FmpzPolyRawAtCap stl res csNeg ws1.length) dNew ⋆
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                 FlintArenaAt arena ar1 ⋆ FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ R))
                (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 A.length)) :=
              fmpzPolyRawAtCap_withDom_pack (cPtr := cR1) (hs := wsL.take A.length)
                (tail := wsL.drop A.length) (by simp [csNeg, hwsLLen]; omega)
                (by simp [hwsLLen]; omega) hlt1 hdenL hdNew
                (by rw [← hsplit]; simpa [csNeg] using (by framecalc using hm1 :
                  (cell64 res cR1 ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 A.length) ⋆
                   cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆ _)
                    (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 A.length))))
            refine ⟨hstLen, ?_⟩
            refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, csNeg, ws1.length, dNew, _, hwfL, hraw, ?_⟩
            dsimp only; intro mEnd hmEnd; wp_unfold
            exact (hQ 1#64 stl ar1 ws1.length dNew mEnd (Or.inr rfl) hwfL hExtL har1 hExtAr hCons
              hnoR).1 rfl
              (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPost zPolyNeg; framecalc using hmEnd)
        · intro J hJ; wp_unfold
          refine hJ 0#64 m1 ⟨st, ws1, rfl, hwf, PoolState.Extends.refl st, Nat.zero_le _,
            by simp [BigIntListDenotes], ?_, by framecalc using hflat1⟩
          intro heq k hk _
          obtain ⟨hn0Eq, htk0⟩ := hAlias0 heq
          have htk : ws1.take A.length = hsA := by rw [← hn0Eq, htake0, htk0]
          have h1 : (ws1.take A.length)[k]'(by simp; omega) = hsA[k]'(by omega) := by
            simp [htk]
          simpa [List.getElem_take] using h1
    · intro hrc0 h1 h2 hm1
      subst hrc0; subst ar1; subst dNew
      fbranch hrc0' hrcNz
      · have hsp := withDom_mono_pred (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
          (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆ _) m1)
        rw [hws0Len] at hsp
        exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
          (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hsp)
      · exact absurd rfl hrcNz

/-- `fmpz_poly_neg`: `Spec/Poly.lean` corollary + `Spec.or` bundle. -/
theorem fmpz_poly_neg_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyNegSpec xs m Q X → Func.wp Γ fmpz_poly_neg.body xs m Q X := by
  rintro ⟨ctx, res, a, ⟨⟩⟩ m Q X ⟨st, ar, A, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hptrs⟩ := flintPolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocA, dA, hcap⟩ := fmpzPolyUnaryCapPre_of_unaryPre
    (by framecalc using hptrs : (FmpzPolyUnaryPre st res a A alloc dRes ⋆ _) m)
  refine fmpz_poly_neg_cap_wp Γ hFit hNegOom hNorm (ctx, res, a, ()) m Q X
    ⟨pool, arena, st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, by framecalc using hcap, ?_⟩
  intro rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe
  constructor
  · intro h1 hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapPost at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res a A allocA dA ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).1 h1
      (by unfold FmpzPolyUnaryPost; framecalc using h2)
  · intro h0 hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapFail at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res a A allocA dA ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyUnaryFail; framecalc using h2)

theorem fmpz_poly_neg_full_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyNegFullSpec xs m Q X → Func.wp Γ fmpz_poly_neg.body xs m Q X :=
  Spec.impl_or (fmpz_poly_neg_wp Γ hFit hNegOom hNorm) (fmpz_poly_neg_cap_wp Γ hFit hNegOom hNorm)

private theorem fmpzPolyBinCapPre_to_buf {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzPoly} {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    ∃ (n0 : Nat) (ws0 hsA hsB : List (BitVec 64)),
      ws0.length = alloc ∧ zPolyIsNormal A ∧ zPolyIsNormal B ∧
      hsA.length = A.length ∧ hsB.length = B.length ∧
      BigIntListDenotes st hsA A ∧ BigIntListDenotes st hsB B ∧
      (resPtr = aPtr → n0 = A.length ∧ ws0.take n0 = hsA) ∧
      (resPtr = bPtr → n0 = B.length ∧ ws0.take n0 = hsB) ∧
      (WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes ⋆
       FmpzPolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R) m := by
  have ⟨hRdA, hRdB⟩ := fmpzPolyBinCapPre_reads hm
  rcases hRdA with ⟨_, hsA0, _, hnormA, hlenA0, _, _, hdenA0, _, _, _, _⟩
  rcases hRdB with ⟨_, hsB0, _, hnormB, hlenB0, _, _, hdenB0, _, _, _, _⟩
  unfold FmpzPolyBinCapPre at hm; unfold FmpzPolyBinCapRest
  by_cases h1 : resPtr = aPtr
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd,
        ⟨hAB, ⟨_, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hdom⟩, hm2⟩
      subst hAB
      refine ⟨A.length, hs ++ tail, hs, hs, by simp [hal], hnormA, hnormA, hlen, hlen, hden, hden,
        fun _ => ⟨rfl, by rw [← hlen, List.take_left]⟩,
        fun _ => ⟨rfl, by rw [← hlen, List.take_left]⟩, ?_⟩
      have hbuf : FmpzPolyBufAt resPtr A.length (hs ++ tail) m1 :=
        ⟨cPtr, by simp [hlen], by simp [hal, hlt], by simpa [hal] using hm1⟩
      have : (WithDom (FmpzPolyBufAt resPtr A.length (hs ++ tail)) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
      framecalc using this
    · simp only [h2, ↓reduceIte] at hm ⊢
      have hm' : (WithDom (FmpzPolyAtCap st resPtr A alloc) dRes ⋆
          (WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R)) m := by framecalc using hm
      rcases sep_iff.mp hm' with ⟨m1, m2, hu, hd,
        ⟨⟨_, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hdom⟩, hm2⟩
      refine ⟨A.length, hs ++ tail, hs, hsB0, by simp [hal], hnormA, hnormB, hlen, hlenB0, hden,
        hdenB0, fun _ => ⟨rfl, by rw [← hlen, List.take_left]⟩, False.elim, ?_⟩
      have hbuf : FmpzPolyBufAt resPtr A.length (hs ++ tail) m1 :=
        ⟨cPtr, by simp [hlen], by simp [hal, hlt], by simpa [hal] using hm1⟩
      have : (WithDom (FmpzPolyBufAt resPtr A.length (hs ++ tail)) dRes ⋆
          (WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R)) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
      framecalc using this
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = bPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      have hm' : (WithDom (FmpzPolyAtCap st resPtr B alloc) dRes ⋆
          (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ R)) m := by framecalc using hm
      rcases sep_iff.mp hm' with ⟨m1, m2, hu, hd,
        ⟨⟨_, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, hdom⟩, hm2⟩
      refine ⟨B.length, hs ++ tail, hsA0, hs, by simp [hal], hnormA, hnormB, hlenA0, hlen, hdenA0,
        hden, False.elim, fun _ => ⟨rfl, by rw [← hlen, List.take_left]⟩, ?_⟩
      have hbuf : FmpzPolyBufAt resPtr B.length (hs ++ tail) m1 :=
        ⟨cPtr, by simp [hlen], by simp [hal, hlt], by simpa [hal] using hm1⟩
      have : (WithDom (FmpzPolyBufAt resPtr B.length (hs ++ tail)) dRes ⋆
          (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ R)) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
      framecalc using this
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : aPtr = bPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hm1⟩, hm2⟩
        have hm' : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
            (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ R)) m := by
          have : ((WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
              WithDom (FmpzPolyAtCap st aPtr A allocA) dA) ⋆ R) m :=
            sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
          framecalc using this
        rcases sep_iff.mp hm' with ⟨ms, mr, hus, hds, ⟨⟨n0, ws0, hal, hbuf⟩, hdom⟩, hmr⟩
        refine ⟨n0, ws0, hsA0, hsB0, hal, hnormA, hnormB, hlenA0, hlenB0, hdenA0, hdenB0,
          False.elim, False.elim, ?_⟩
        have : (WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes ⋆
            (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ R)) m :=
          sep_iff.mpr ⟨ms, mr, hus, hds, ⟨hbuf, hdom⟩, hmr⟩
        framecalc using this
      · simp only [h3, ↓reduceIte] at hm ⊢
        have hm' : (WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆
            (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
             WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R)) m := by framecalc using hm
        rcases sep_iff.mp hm' with ⟨ms, mr, hus, hds, ⟨⟨n0, ws0, hal, hbuf⟩, hdom⟩, hmr⟩
        refine ⟨n0, ws0, hsA0, hsB0, hal, hnormA, hnormB, hlenA0, hlenB0, hdenA0, hdenB0,
          False.elim, False.elim, ?_⟩
        have : (WithDom (FmpzPolyBufAt resPtr n0 ws0) dRes ⋆
            (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
             WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R)) m :=
          sep_iff.mpr ⟨ms, mr, hus, hds, ⟨hbuf, hdom⟩, hmr⟩
        framecalc using this

/-- `fmpz_poly_add(ctx, res, a, b) -> {0, 1}`: capacity/domain-preserving exact addition `A + B`. -/
theorem fmpz_poly_add_cap_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X,
      ((fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
        ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzPoly)
          (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
          st.Wf ∧ ar.Wf ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
           FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m ∧
          ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
            (dRes' : BitVec 64 → Prop) (m' : Mem 64),
            (rc = 0#64 ∨ rc = 1#64) →
            st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
            (max A.length B.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
            (rc = 1#64 →
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
               FmpzPolyBinCapPost st' resPtr aPtr bPtr A B (zPolyAdd A B)
                 alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
            (rc = 0#64 →
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
               FmpzPolyBinCapFail st' resPtr aPtr bPtr A B
                 alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')) :
        Spec [i64, i64, i64, i64] [i64]) xs m Q X →
      Func.wp Γ fmpz_poly_add.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf, hm, hQ⟩
  have hAB : a = b → A = B := by
    intro heq; subst heq
    have hm' : (FmpzPolyBinCapPre st res a a A B alloc allocA allocB dRes dA dB ⋆
        (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R)) m := by framecalc using hm
    rcases sep_iff.mp hm' with ⟨m1, _, _, _, h1, _⟩
    unfold FmpzPolyBinCapPre at h1
    by_cases hra : res = a
    · simp only [hra, ↓reduceIte] at h1; exact h1.1
    · simp only [hra, ↓reduceIte] at h1; exact h1.1
  have ⟨hRdA0, hRdB0⟩ := fmpzPolyBinCapPre_reads
    (by framecalc using hm :
      (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
  rcases hRdA0 with ⟨_, _, _, _, _, hAle, hltA, _, _, hldLA, _, _⟩
  rcases hRdB0 with ⟨_, _, _, _, _, hBle, hltB, _, _, hldLB, _, _⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let maxl := BitVec.ofNat 64 (max A.length B.length)
  let minl := BitVec.ofNat 64 (min A.length B.length)
  have hMaxNat : maxl.toNat = max A.length B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMinNat : minl.toNat = min A.length B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_add, fmpz_poly_add_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA, BitVec.ofNat 64 B.length, hldLB, ?_⟩
  fjoin_vars (inv := fun maxv m0 => m = m0 ∧ maxv = maxl)
  · rintro ⟨rfl, rfl⟩
    fbranch hmax0 hmaxNz
    · have hM0 : max A.length B.length = 0 := by
        have := congrArg BitVec.toNat hmax0; rwa [hMaxNat] at this
      have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
          FmpzPolyBinCapRest st res a b A B allocA allocB dA dB)
        (fun _ => fmpzPolyBinCapPre_to_res)
        (by framecalc using hm :
          (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
      obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
        (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
      refine ⟨hst, ?_⟩
      exact (hQ 1#64 st ar alloc dRes (storeMem m i64 (res + 8#64) 0#64) (Or.inr rfl) hwf
        (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
        (by unfold FmpzPolyBinCapPost; rw [hA0, hB0] at hm1 ⊢
            rw [show zPolyAdd [] [] = [] from rfl]; framecalc using hm1)
    · have hctx := flintPolyCtxPtrs_unpack
        (by framecalc using hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
      obtain ⟨n0, ws0, hsA, hsB, hws0Len, _, _, hlenA, hlenB, hdenA, hdenB, hAlA0, hAlB0, hbuf0⟩ :=
        fmpzPolyBinCapPre_to_buf (by framecalc using hctx :
          (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
      have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
        loadVal_cell64 (by framecalc using hbuf0)
      refine ⟨arena, hldAr, ?_⟩
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, n0, ws0, dRes,
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FmpzPolyBinCapRest st res a b A B allocA allocB dA dB ⋆ R, harWf,
        by framecalc using hbuf0, ?_⟩
      dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExtAr hCons hNoRe
      constructor
      · intro hrc1 _ hgeMax htake0 hm1
        subst hrc1
        fbranch hrc0 hrcNz
        · exact absurd hrc0 (by decide)
        · rw [hMaxNat] at hgeMax
          have hnoR : max A.length B.length ≤ alloc →
              ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc := fun h => by
            obtain ⟨ha, hd, hw⟩ := hNoRe (by rw [hMaxNat, hws0Len]; exact h)
            exact ⟨ha, hd, by rw [hw, hws0Len]⟩
          obtain ⟨cR1, hn0le, hlt1, hdNew, hflat1⟩ := fmpzPolyBufAt_withDom_unpack
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ _) m1)
          have hldPool : loadVal m1 i64 ctx = some pool :=
            loadVal_cell64 (by framecalc using hflat1)
          refine ⟨pool, hldPool, ?_⟩
          dsimp only
          refine wp_join_vars1 (fun minv m1' => m1 = m1' ∧ minv = minl) ?_ ?_
          · rintro J minv m1' ⟨rfl, rfl⟩
            dsimp only [Blocks.get_here]
            let csSum := zPolyAddRaw A B
            have hcsLen : csSum.length = max A.length B.length := zPolyAddRaw_length A B
            let loopInv := fun (bound : Nat) (i : BitVec 64) (ml : Mem 64) =>
              ∃ (stl : PoolState) (wsL : List (BitVec 64)) (hwsLLen : wsL.length = ws1.length),
                stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ bound ∧
                BigIntListDenotes stl (wsL.take i.toNat) (csSum.take i.toNat) ∧
                (res = a → ∀ k (hk : k < A.length), i.toNat ≤ k →
                  wsL[k]'(by omega) = hsA[k]'(by omega)) ∧
                (res = b → ∀ k (hk : k < B.length), i.toNat ≤ k →
                  wsL[k]'(by omega) = hsB[k]'(by omega)) ∧
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                 FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆
                 cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆
                 FmpzPolyBinCapRest stl res a b A B allocA allocB dA dB ⋆ R) ml
            -- Loop 1: `i < minl`
            refine wp_loop_vars1 (fun i => min A.length B.length - i.toNat)
              (loopInv (min A.length B.length)) ?_ ?_
            · rintro J i ml hBack ⟨stl, wsL, hwsLLen, hwfL, hExtL, hile, hdenL, hAlAL, hAlBL, hml⟩
              dsimp only [Blocks.get_here]
              fbranch hilt hige
              · rw [hMinNat] at hilt
                have hmlR := sep_mono (P' := FmpzPolyBinRest stl res a b A B)
                  (fun _ => fmpzPolyBinCapRest_to_binRest)
                  (by framecalc using hml :
                    (FmpzPolyBinCapRest stl res a b A B allocA allocB dA dB ⋆ _) ml)
                obtain ⟨cA, hAi, hldCA, hldAi, hdAi⟩ := bin_load_a_coeff (m := ml) (i := i)
                  (by omega) hlenA (by omega) (BigIntListDenotes.mono hExtL hdenA)
                  (fun heq => hAlAL heq i.toNat (by omega) (Nat.le_refl _))
                  (by rw [hwsLLen]; framecalc using hmlR)
                obtain ⟨cB, hBi, hldCB, hldBi, hdBi⟩ := bin_load_b_coeff (m := ml) (i := i)
                  (by omega) hlenB (by omega) (BigIntListDenotes.mono hExtL hdenB) hAB
                  (fun heq => hAlBL heq i.toNat (by omega) (Nat.le_refl _))
                  (by rw [hwsLLen]; framecalc using hmlR)
                refine ⟨cA, hldCA, hAi, hldAi, cB, hldCB, hBi, hldBi, ?_⟩
                refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                refine ⟨stl, A[i.toNat]'(by omega), B[i.toNat]'(by omega), _, hwfL, hdAi, hdBi,
                  by framecalc using hml, ?_⟩
                dsimp only; intro s st2 m2 hwf2 hExtL2 hsRes hm2
                have hExt02 := PoolState.Extends.trans hExtL hExtL2
                have hm2' := sep_mono (P' := FmpzPolyBinCapRest st2 res a b A B allocA allocB dA dB)
                  (fun _ => FmpzPolyBinCapRest.mono hExtL2)
                  (by framecalc using hm2 :
                    (FmpzPolyBinCapRest stl res a b A B allocA allocB dA dB ⋆ _) m2)
                fbranch hs0 hsNz
                · have hpackFail := fmpzPolySlotCap_withDom_pack (p := res) (cPtr := cR1) (n := n0)
                    (alloc := ws1.length) (ws := wsL) (D := dNew) (m := m2) hn0le hwsLLen hlt1
                    hdNew (by framecalc using hm2')
                  have hctx2 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                    (arenaPtr := arena) (st := st2) (ar := ar1)
                    (by framecalc using hpackFail : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                      BiPool.At pool st2 ⋆ FlintArenaAt arena ar1 ⋆ _) m2)
                  exact (hQ 0#64 st2 ar1 ws1.length dNew m2 (Or.inl rfl) hwf2 hExt02 har1 hExtAr
                    hCons hnoR).2 rfl (by unfold FmpzPolyBinCapFail; framecalc using hctx2)
                · have hsDen : BigInt.Denotes st2 s
                      (A[i.toNat]'(by omega) + B[i.toNat]'(by omega)) := by
                    rcases hsRes with h0 | hd
                    · exact absurd h0 hsNz
                    · exact hd
                  have hldCR : loadVal m2 i64 res = some cR1 :=
                    loadVal_cell64 (by framecalc using hm2')
                  obtain ⟨hstOk, hm3⟩ := array64_store_idx (i := i) (v := s) (by omega)
                    (by framecalc using hm2' : (array64 cR1 wsL ⋆ _) m2)
                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  refine ⟨cR1, hldCR, hstOk, ?_⟩
                  dsimp only [Arg.val, lift2]
                  refine hBack (i + 1#64) _ (by omega) ⟨st2, wsL.set i.toNat s, by simp [hwsLLen],
                    hwf2, hExt02, by omega, ?_, ?_, ?_, by framecalc using hm3⟩
                  · rw [hi1, list_take_set_prefix (by omega),
                      List.take_succ_eq_append_getElem (by rw [hcsLen]; omega)]
                    refine BigIntListDenotes.append (BigIntListDenotes.mono hExtL2 hdenL)
                      ⟨?_, trivial⟩
                    rw [zPolyAddRaw_getElem A B i.toNat (by omega), list_getD_lt (by omega),
                      list_getD_lt (by omega)]; exact hsDen
                  · intro heq k hk hki; rw [hi1] at hki
                    rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                    exact hAlAL heq k hk (by omega)
                  · intro heq k hk hki; rw [hi1] at hki
                    rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                    exact hAlBL heq k hk (by omega)
              · rw [hMinNat] at hige
                -- Loop 2: `i < la`
                refine wp_loop_vars1 (fun i => A.length - i.toNat)
                  (fun i m2 => min A.length B.length ≤ i.toNat ∧
                    loopInv (max A.length B.length) i m2) ?_ ?_
                · rintro J i m2 hBack ⟨hgeMin2, stl2, wsL2, hwsLLen2, hwf2, hExt2, hile2, hden2,
                    hAlA2, hAlB2, hm2⟩
                  dsimp only [Blocks.get_here]
                  fbranch hiltA higeA
                  · rw [hANat] at hiltA
                    have hm2R := sep_mono (P' := FmpzPolyBinRest stl2 res a b A B)
                      (fun _ => fmpzPolyBinCapRest_to_binRest)
                      (by framecalc using hm2 :
                        (FmpzPolyBinCapRest stl2 res a b A B allocA allocB dA dB ⋆ _) m2)
                    obtain ⟨cA, hAi, hldCA, hldAi, hdAi⟩ := bin_load_a_coeff (m := m2) (i := i)
                      hiltA hlenA (by omega) (BigIntListDenotes.mono hExt2 hdenA)
                      (fun heq => hAlA2 heq i.toNat hiltA (Nat.le_refl _))
                      (by rw [hwsLLen2]; framecalc using hm2R)
                    have hldCR : loadVal m2 i64 res = some cR1 :=
                      loadVal_cell64 (by framecalc using hm2)
                    obtain ⟨hstOk, hm3⟩ := array64_store_idx (i := i) (v := hAi) (by omega)
                      (by framecalc using hm2 : (array64 cR1 wsL2 ⋆ _) m2)
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨cR1, hldCR, cA, hldCA, hAi, hldAi, hstOk, ?_⟩
                    dsimp only [Arg.val, lift2]
                    refine hBack (i + 1#64) _ (by omega) ⟨by omega, stl2, wsL2.set i.toNat hAi,
                      by simp [hwsLLen2], hwf2, hExt2, by omega, ?_, ?_, ?_,
                      by framecalc using hm3⟩
                    · rw [hi1, list_take_set_prefix (by omega),
                        List.take_succ_eq_append_getElem (by rw [hcsLen]; omega)]
                      refine BigIntListDenotes.append hden2 ⟨?_, trivial⟩
                      rw [zPolyAddRaw_getElem A B i.toNat (by omega), list_getD_lt hiltA,
                        list_getD_eq_zero_of_le (by omega), Int.add_zero]; exact hdAi
                    · intro heq k hk hki; rw [hi1] at hki
                      rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                      exact hAlA2 heq k hk (by omega)
                    · intro heq k hk hki; rw [hi1] at hki
                      rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                      exact hAlB2 heq k hk (by omega)
                  · rw [hANat] at higeA
                    -- Loop 3: `i < lb`
                    refine wp_loop_vars1 (fun i => B.length - i.toNat)
                      (fun i m3 => A.length ≤ i.toNat ∧ loopInv (max A.length B.length) i m3) ?_ ?_
                    · rintro J i m3 hBack ⟨hgeA3, stl3, wsL3, hwsLLen3, hwf3, hExt3, hile3, hden3,
                        hAlA3, hAlB3, hm3⟩
                      dsimp only [Blocks.get_here]
                      fbranch hiltB higeB
                      · rw [hBNat] at hiltB
                        have hm3R := sep_mono (P' := FmpzPolyBinRest stl3 res a b A B)
                          (fun _ => fmpzPolyBinCapRest_to_binRest)
                          (by framecalc using hm3 :
                            (FmpzPolyBinCapRest stl3 res a b A B allocA allocB dA dB ⋆ _) m3)
                        obtain ⟨cB, hBi, hldCB, hldBi, hdBi⟩ := bin_load_b_coeff (m := m3) (i := i)
                          hiltB hlenB (by omega) (BigIntListDenotes.mono hExt3 hdenB) hAB
                          (fun heq => hAlB3 heq i.toNat hiltB (Nat.le_refl _))
                          (by rw [hwsLLen3]; framecalc using hm3R)
                        have hldCR : loadVal m3 i64 res = some cR1 :=
                          loadVal_cell64 (by framecalc using hm3)
                        obtain ⟨hstOk, hm4⟩ := array64_store_idx (i := i) (v := hBi) (by omega)
                          (by framecalc using hm3 : (array64 cR1 wsL3 ⋆ _) m3)
                        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        refine ⟨cR1, hldCR, cB, hldCB, hBi, hldBi, hstOk, ?_⟩
                        dsimp only [Arg.val, lift2]
                        refine hBack (i + 1#64) _ (by omega) ⟨by omega, stl3, wsL3.set i.toNat hBi,
                          by simp [hwsLLen3], hwf3, hExt3, by omega, ?_, ?_, ?_,
                          by framecalc using hm4⟩
                        · rw [hi1, list_take_set_prefix (by omega),
                            List.take_succ_eq_append_getElem (by rw [hcsLen]; omega)]
                          refine BigIntListDenotes.append hden3 ⟨?_, trivial⟩
                          rw [zPolyAddRaw_getElem A B i.toNat (by omega),
                            list_getD_eq_zero_of_le (by omega), list_getD_lt hiltB, Int.zero_add]
                          exact hdBi
                        · intro heq k hk hki; rw [hi1] at hki
                          rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                          exact hAlA3 heq k hk (by omega)
                        · intro heq k hk hki; rw [hi1] at hki
                          rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                          exact hAlB3 heq k hk (by omega)
                      · rw [hBNat] at higeB
                        have hiEq : i.toNat = max A.length B.length := by omega
                        rw [hiEq, List.take_of_length_le (l := csSum) (by omega)] at hden3
                        obtain ⟨hstLen, hm4⟩ := store_cell64 maxl
                          (by framecalc using hm3 : (cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆ _)
                            m3)
                        have hsplit : wsL3 = wsL3.take csSum.length ++ wsL3.drop csSum.length :=
                          (List.take_append_drop csSum.length wsL3).symm
                        have hraw : (WithDom (FmpzPolyRawAtCap stl3 res csSum ws1.length) dNew ⋆
                            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆
                             FlintArenaAt arena ar1 ⋆
                             FmpzPolyBinCapRest stl3 res a b A B allocA allocB dA dB ⋆ R))
                            (storeMem m3 i64 (res + 8#64) maxl) :=
                          fmpzPolyRawAtCap_withDom_pack (cPtr := cR1) (hs := wsL3.take csSum.length)
                            (tail := wsL3.drop csSum.length) (by simp [hcsLen, hwsLLen3]; omega)
                            (by simp [hwsLLen3]; omega) hlt1 (by rw [hcsLen]; exact hden3) hdNew
                            (by rw [← hsplit]; simpa [maxl, hcsLen] using (by framecalc using hm4 :
                              (cell64 res cR1 ⋆ cell64 (res + 8#64) maxl ⋆
                               cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
                               array64 cR1 wsL3 ⋆ _) (storeMem m3 i64 (res + 8#64) maxl)))
                        refine ⟨hstLen, ?_⟩
                        refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
                        refine ⟨stl3, csSum, ws1.length, dNew, _, hwf3, hraw, ?_⟩
                        dsimp only; intro mEnd hmEnd; wp_unfold
                        have hctxE := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                          (arenaPtr := arena) (st := stl3) (ar := ar1)
                          (by framecalc using hmEnd : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                            BiPool.At pool stl3 ⋆ FlintArenaAt arena ar1 ⋆ _) mEnd)
                        exact (hQ 1#64 stl3 ar1 ws1.length dNew mEnd (Or.inr rfl) hwf3 hExt3 har1
                          hExtAr hCons hnoR).1 rfl
                          (by unfold FmpzPolyBinCapPost zPolyAdd; framecalc using hctxE)
                    · intro J hJ; wp_unfold
                      exact hJ i m2 ⟨higeA, stl2, wsL2, hwsLLen2, hwf2, hExt2, hile2, hden2, hAlA2,
                        hAlB2, hm2⟩
                · intro J hJ; wp_unfold
                  exact hJ i ml ⟨hige, stl, wsL, hwsLLen, hwfL, hExtL, by omega, hdenL, hAlAL,
                    hAlBL, hml⟩
            · intro J hJ; wp_unfold
              refine hJ 0#64 m1 ⟨st, ws1, rfl, hwf, PoolState.Extends.refl st, Nat.zero_le _,
                by simp [BigIntListDenotes], ?_, ?_, by framecalc using hflat1⟩
              · intro heq k hk _
                obtain ⟨hn0Eq, htk0⟩ := hAlA0 heq
                have htk : ws1.take A.length = hsA := by rw [← hn0Eq, htake0, htk0]
                have h1 : (ws1.take A.length)[k]'(by simp; omega) = hsA[k]'(by omega) := by
                  simp [htk]
                simpa [List.getElem_take] using h1
              · intro heq k hk _
                obtain ⟨hn0Eq, htk0⟩ := hAlB0 heq
                have htk : ws1.take B.length = hsB := by rw [← hn0Eq, htake0, htk0]
                have h1 : (ws1.take B.length)[k]'(by simp; omega) = hsB[k]'(by omega) := by
                  simp [htk]
                simpa [List.getElem_take] using h1
          · intro J hJ; fbranch hltAB hgeAB
            · rw [hANat, hBNat] at hltAB
              exact hJ (BitVec.ofNat 64 A.length) m1 ⟨rfl, by
                dsimp only [minl]; congr 1; exact (Nat.min_eq_left (by omega)).symm⟩
            · rw [hANat, hBNat] at hgeAB
              exact hJ (BitVec.ofNat 64 B.length) m1 ⟨rfl, by
                dsimp only [minl]; congr 1; exact (Nat.min_eq_right hgeAB).symm⟩
      · intro hrc0 h1 h2 hm1
        subst hrc0; subst ar1; subst dNew
        fbranch hrc0' hrcNz
        · have hsp := withDom_mono_pred (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆ _) m1)
          rw [hws0Len] at hsp
          have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := st) (ar := ar)
            (by framecalc using hsp : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
              BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ _) m1)
          exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
            (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
            (by unfold FmpzPolyBinCapFail; framecalc using hctx1)
        · exact absurd rfl hrcNz
  · fbranch hgtAB hleAB
    · rw [hANat, hBNat] at hgtAB
      exact hJ (BitVec.ofNat 64 A.length) m ⟨rfl, by
        dsimp only [maxl]; congr 1; exact (Nat.max_eq_left (by omega)).symm⟩
    · rw [hANat, hBNat] at hleAB
      exact hJ (BitVec.ofNat 64 B.length) m ⟨rfl, by
        dsimp only [maxl]; congr 1; exact (Nat.max_eq_right hleAB).symm⟩

/-- `fmpz_poly_add(ctx, res, a, b) -> {0, 1}`: aliasing-safe exact addition `A + B`. -/
theorem fmpz_poly_add_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyAddSpec xs m Q X → Func.wp Γ fmpz_poly_add.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨allocA, allocB, dA, dB, hcap⟩ := fmpzPolyBinCapPre_of_binPre
    (by framecalc using hm : (FmpzPolyBinPre st res a b A B alloc dRes ⋆ _) m)
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack
    (by framecalc using hcap : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hptrs := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := ar) (m := m) (by framecalc using hctx)
  refine fmpz_poly_add_cap_wp Γ hFit hAddOom hNorm (ctx, res, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
      by framecalc using hptrs, fun rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons
        hNoRe => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' res a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapPost at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' res a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).1 h1
      (by unfold FmpzPolyBinPost; framecalc using h2)
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' res a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapFail at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' res a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyBinFail; framecalc using h2)

/-- `fmpz_poly_sub(ctx, res, a, b) -> {0, 1}`: aliasing-safe exact subtraction `A - B`. -/
theorem fmpz_poly_sub_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolySubSpec xs m Q X → Func.wp Γ fmpz_poly_sub.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  have hAB : a = b → A = B := fmpzPolyBinPre_eq_of_alias
    (by framecalc using hm : (FmpzPolyBinPre st res a b A B alloc dRes ⋆ _) m)
  have ⟨hRdA0, hRdB0⟩ := fmpzPolyBinPre_reads
    (by framecalc using hm : (FmpzPolyBinPre st res a b A B alloc dRes ⋆ _) m)
  rcases hRdA0 with ⟨_, _, _, _, _, hAle, hltA, _, _, hldLA, _, _⟩
  rcases hRdB0 with ⟨_, _, _, _, _, hBle, hltB, _, _, hldLB, _, _⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let maxl := BitVec.ofNat 64 (max A.length B.length)
  let minl := BitVec.ofNat 64 (min A.length B.length)
  have hMaxNat : maxl.toNat = max A.length B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMinNat : minl.toNat = min A.length B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_sub, fmpz_poly_sub_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA, BitVec.ofNat 64 B.length, hldLB, ?_⟩
  fjoin_vars (inv := fun maxv m0 => m = m0 ∧ maxv = maxl)
  · rintro ⟨rfl, rfl⟩
    fbranch hmax0 hmaxNz
    · have hM0 : max A.length B.length = 0 := by
        have := congrArg BitVec.toNat hmax0; rwa [hMaxNat] at this
      have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
          FmpzPolyBinRest st res a b A B)
        (fun _ => fmpzPolyBinPre_to_res)
        (by framecalc using hm : (FmpzPolyBinPre st res a b A B alloc dRes ⋆ _) m)
      obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
        (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
      refine ⟨hst, ?_⟩
      exact (hQ 1#64 st ar alloc dRes (storeMem m i64 (res + 8#64) 0#64) (Or.inr rfl) hwf
        (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
        (by unfold FmpzPolyBinPost; rw [hA0, hB0] at hm1 ⊢
            rw [show zPolySub [] [] = [] from rfl]; framecalc using hm1)
    · obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack
        (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
      obtain ⟨n0, ws0, hsA, hsB, hws0Len, _, _, hlenA, hlenB, hdenA, hdenB, hAlA0, hAlB0, hbuf0⟩ :=
        fmpzPolyBinPre_to_buf (by framecalc using hctx :
          (FmpzPolyBinPre st res a b A B alloc dRes ⋆ _) m)
      have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
        loadVal_cell64 (by framecalc using hbuf0)
      refine ⟨arena, hldAr, ?_⟩
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, n0, ws0, dRes,
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FmpzPolyBinRest st res a b A B ⋆ R, harWf, by framecalc using hbuf0, ?_⟩
      dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExtAr hCons hNoRe
      constructor
      · intro hrc1 _ hgeMax htake0 hm1
        subst hrc1
        fbranch hrc0 hrcNz
        · exact absurd hrc0 (by decide)
        · rw [hMaxNat] at hgeMax
          have hnoR : max A.length B.length ≤ alloc →
              ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc := fun h => by
            obtain ⟨ha, hd, hw⟩ := hNoRe (by rw [hMaxNat, hws0Len]; exact h)
            exact ⟨ha, hd, by rw [hw, hws0Len]⟩
          obtain ⟨cR1, hn0le, hlt1, hdNew, hflat1⟩ := fmpzPolyBufAt_withDom_unpack
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ _) m1)
          have hldPool : loadVal m1 i64 ctx = some pool :=
            loadVal_cell64 (by framecalc using hflat1)
          refine ⟨pool, hldPool, ?_⟩
          dsimp only
          refine wp_join_vars1 (fun minv m1' => m1 = m1' ∧ minv = minl) ?_ ?_
          · rintro J minv m1' ⟨rfl, rfl⟩
            dsimp only [Blocks.get_here]
            let csSub := zPolySubRaw A B
            have hcsLen : csSub.length = max A.length B.length := zPolySubRaw_length A B
            let loopInv := fun (bound : Nat) (i : BitVec 64) (ml : Mem 64) =>
              ∃ (stl : PoolState) (wsL : List (BitVec 64)) (hwsLLen : wsL.length = ws1.length),
                stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ bound ∧
                BigIntListDenotes stl (wsL.take i.toNat) (csSub.take i.toNat) ∧
                (res = a → ∀ k (hk : k < A.length), i.toNat ≤ k →
                  wsL[k]'(by omega) = hsA[k]'(by omega)) ∧
                (res = b → ∀ k (hk : k < B.length), i.toNat ≤ k →
                  wsL[k]'(by omega) = hsB[k]'(by omega)) ∧
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                 FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆
                 cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆
                 FmpzPolyBinRest stl res a b A B ⋆ R) ml
            refine wp_loop_vars1 (fun i => min A.length B.length - i.toNat)
              (loopInv (min A.length B.length)) ?_ ?_
            · rintro J i ml hBack ⟨stl, wsL, hwsLLen, hwfL, hExtL, hile, hdenL, hAlAL, hAlBL, hml⟩
              dsimp only [Blocks.get_here]
              fbranch hilt hige
              · rw [hMinNat] at hilt
                obtain ⟨cA, hAi, hldCA, hldAi, hdAi⟩ := bin_load_a_coeff (m := ml) (i := i)
                  (by omega) hlenA (by omega) (BigIntListDenotes.mono hExtL hdenA)
                  (fun heq => hAlAL heq i.toNat (by omega) (Nat.le_refl _))
                  (by rw [hwsLLen]; framecalc using hml)
                obtain ⟨cB, hBi, hldCB, hldBi, hdBi⟩ := bin_load_b_coeff (m := ml) (i := i)
                  (by omega) hlenB (by omega) (BigIntListDenotes.mono hExtL hdenB) hAB
                  (fun heq => hAlBL heq i.toNat (by omega) (Nat.le_refl _))
                  (by rw [hwsLLen]; framecalc using hml)
                refine ⟨cA, hldCA, hAi, hldAi, cB, hldCB, hBi, hldBi, ?_⟩
                refine wp_call_spec hSubOom ?_; dsimp only [vals, Arg.val]
                refine ⟨stl, A[i.toNat]'(by omega), B[i.toNat]'(by omega), _, hwfL, hdAi, hdBi,
                  by framecalc using hml, ?_⟩
                dsimp only; intro d st2 m2 hwf2 hExtL2 hdRes hm2
                have hExt02 := PoolState.Extends.trans hExtL hExtL2
                have hm2' := sep_mono (P' := FmpzPolyBinRest st2 res a b A B)
                  (fun _ => FmpzPolyBinRest.mono hExtL2)
                  (by framecalc using hm2 : (FmpzPolyBinRest stl res a b A B ⋆ _) m2)
                fbranch hd0 hdNz
                · have hpackFail := fmpzPolySlotCap_withDom_pack (p := res) (cPtr := cR1) (n := n0)
                    (alloc := ws1.length) (ws := wsL) (D := dNew) (m := m2) hn0le hwsLLen hlt1
                    hdNew (by framecalc using hm2')
                  have hctx2 := flintPolyCtx_repack (ctxPtr := ctx) (st := st2) (ar := ar1)
                    (by framecalc using hpackFail : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                      BiPool.At pool st2 ⋆ FlintArenaAt arena ar1 ⋆ _) m2)
                  exact (hQ 0#64 st2 ar1 ws1.length dNew m2 (Or.inl rfl) hwf2 hExt02 har1 hExtAr
                    hCons hnoR).2 rfl (by unfold FmpzPolyBinFail; framecalc using hctx2)
                · have hdDen : BigInt.Denotes st2 d
                      (A[i.toNat]'(by omega) - B[i.toNat]'(by omega)) := by
                    rcases hdRes with h0 | hd
                    · exact absurd h0 hdNz
                    · exact hd
                  have hldCR : loadVal m2 i64 res = some cR1 :=
                    loadVal_cell64 (by framecalc using hm2')
                  obtain ⟨hstOk, hm3⟩ := array64_store_idx (i := i) (v := d) (by omega)
                    (by framecalc using hm2' : (array64 cR1 wsL ⋆ _) m2)
                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  refine ⟨cR1, hldCR, hstOk, ?_⟩
                  dsimp only [Arg.val, lift2]
                  refine hBack (i + 1#64) _ (by omega) ⟨st2, wsL.set i.toNat d, by simp [hwsLLen],
                    hwf2, hExt02, by omega, ?_, ?_, ?_, by framecalc using hm3⟩
                  · rw [hi1, list_take_set_prefix (by omega),
                      List.take_succ_eq_append_getElem (by rw [hcsLen]; omega)]
                    refine BigIntListDenotes.append (BigIntListDenotes.mono hExtL2 hdenL)
                      ⟨?_, trivial⟩
                    rw [zPolySubRaw_getElem A B i.toNat (by omega), list_getD_lt (by omega),
                      list_getD_lt (by omega)]; exact hdDen
                  · intro heq k hk hki; rw [hi1] at hki
                    rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                    exact hAlAL heq k hk (by omega)
                  · intro heq k hk hki; rw [hi1] at hki
                    rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                    exact hAlBL heq k hk (by omega)
              · rw [hMinNat] at hige
                refine wp_loop_vars1 (fun i => A.length - i.toNat)
                  (fun i m2 => min A.length B.length ≤ i.toNat ∧
                    loopInv (max A.length B.length) i m2) ?_ ?_
                · rintro J i m2 hBack ⟨hgeMin2, stl2, wsL2, hwsLLen2, hwf2, hExt2, hile2, hden2,
                    hAlA2, hAlB2, hm2⟩
                  dsimp only [Blocks.get_here]
                  fbranch hiltA higeA
                  · rw [hANat] at hiltA
                    obtain ⟨cA, hAi, hldCA, hldAi, hdAi⟩ := bin_load_a_coeff (m := m2) (i := i)
                      hiltA hlenA (by omega) (BigIntListDenotes.mono hExt2 hdenA)
                      (fun heq => hAlA2 heq i.toNat hiltA (Nat.le_refl _))
                      (by rw [hwsLLen2]; framecalc using hm2)
                    have hldCR : loadVal m2 i64 res = some cR1 :=
                      loadVal_cell64 (by framecalc using hm2)
                    obtain ⟨hstOk, hm3⟩ := array64_store_idx (i := i) (v := hAi) (by omega)
                      (by framecalc using hm2 : (array64 cR1 wsL2 ⋆ _) m2)
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨cR1, hldCR, cA, hldCA, hAi, hldAi, hstOk, ?_⟩
                    dsimp only [Arg.val, lift2]
                    refine hBack (i + 1#64) _ (by omega) ⟨by omega, stl2, wsL2.set i.toNat hAi,
                      by simp [hwsLLen2], hwf2, hExt2, by omega, ?_, ?_, ?_,
                      by framecalc using hm3⟩
                    · rw [hi1, list_take_set_prefix (by omega),
                        List.take_succ_eq_append_getElem (by rw [hcsLen]; omega)]
                      refine BigIntListDenotes.append hden2 ⟨?_, trivial⟩
                      rw [zPolySubRaw_getElem A B i.toNat (by omega), list_getD_lt hiltA,
                        list_getD_eq_zero_of_le (by omega), Int.sub_zero]; exact hdAi
                    · intro heq k hk hki; rw [hi1] at hki
                      rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                      exact hAlA2 heq k hk (by omega)
                    · intro heq k hk hki; rw [hi1] at hki
                      rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                      exact hAlB2 heq k hk (by omega)
                  · rw [hANat] at higeA
                    refine wp_loop_vars1 (fun i => B.length - i.toNat)
                      (fun i m3 => A.length ≤ i.toNat ∧ loopInv (max A.length B.length) i m3) ?_ ?_
                    · rintro J i m3 hBack ⟨hgeA3, stl3, wsL3, hwsLLen3, hwf3, hExt3, hile3, hden3,
                        hAlA3, hAlB3, hm3⟩
                      dsimp only [Blocks.get_here]
                      fbranch hiltB higeB
                      · rw [hBNat] at hiltB
                        obtain ⟨cB, hBi, hldCB, hldBi, hdBi⟩ := bin_load_b_coeff (m := m3) (i := i)
                          hiltB hlenB (by omega) (BigIntListDenotes.mono hExt3 hdenB) hAB
                          (fun heq => hAlB3 heq i.toNat hiltB (Nat.le_refl _))
                          (by rw [hwsLLen3]; framecalc using hm3)
                        refine ⟨cB, hldCB, hBi, hldBi, ?_⟩
                        refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
                        refine ⟨stl3, B[i.toNat]'hiltB, _, hwf3, hdBi, by framecalc using hm3, ?_⟩
                        dsimp only; intro d st4 m4 hwf4 hExt34 hdRes hm4
                        have hExt04 := PoolState.Extends.trans hExt3 hExt34
                        have hm4' := sep_mono (P' := FmpzPolyBinRest st4 res a b A B)
                          (fun _ => FmpzPolyBinRest.mono hExt34)
                          (by framecalc using hm4 : (FmpzPolyBinRest stl3 res a b A B ⋆ _) m4)
                        fbranch hd0 hdNz
                        · have hpackFail := fmpzPolySlotCap_withDom_pack (p := res) (cPtr := cR1)
                            (n := n0) (alloc := ws1.length) (ws := wsL3) (D := dNew) (m := m4)
                            hn0le hwsLLen3 hlt1 hdNew (by framecalc using hm4')
                          have hctx4 := flintPolyCtx_repack (ctxPtr := ctx) (st := st4) (ar := ar1)
                            (by framecalc using hpackFail : (cell64 ctx pool ⋆
                              cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                              FlintArenaAt arena ar1 ⋆ _) m4)
                          exact (hQ 0#64 st4 ar1 ws1.length dNew m4 (Or.inl rfl) hwf4 hExt04 har1
                            hExtAr hCons hnoR).2 rfl
                            (by unfold FmpzPolyBinFail; framecalc using hctx4)
                        · have hdDen : BigInt.Denotes st4 d (-(B[i.toNat]'hiltB)) := by
                            rcases hdRes with h0 | hd
                            · exact absurd h0 hdNz
                            · exact hd
                          have hldCR : loadVal m4 i64 res = some cR1 :=
                            loadVal_cell64 (by framecalc using hm4')
                          obtain ⟨hstOk, hm5⟩ := array64_store_idx (i := i) (v := d) (by omega)
                            (by framecalc using hm4' : (array64 cR1 wsL3 ⋆ _) m4)
                          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          refine ⟨cR1, hldCR, hstOk, ?_⟩
                          dsimp only [Arg.val, lift2]
                          refine hBack (i + 1#64) _ (by omega) ⟨by omega, st4, wsL3.set i.toNat d,
                            by simp [hwsLLen3], hwf4, hExt04, by omega, ?_, ?_, ?_,
                            by framecalc using hm5⟩
                          · rw [hi1, list_take_set_prefix (by omega),
                              List.take_succ_eq_append_getElem (by rw [hcsLen]; omega)]
                            refine BigIntListDenotes.append (BigIntListDenotes.mono hExt34 hden3)
                              ⟨?_, trivial⟩
                            rw [zPolySubRaw_getElem A B i.toNat (by omega),
                              list_getD_eq_zero_of_le (by omega), list_getD_lt hiltB, Int.zero_sub]
                            exact hdDen
                          · intro heq k hk hki; rw [hi1] at hki
                            rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                            exact hAlA3 heq k hk (by omega)
                          · intro heq k hk hki; rw [hi1] at hki
                            rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                            exact hAlB3 heq k hk (by omega)
                      · rw [hBNat] at higeB
                        have hiEq : i.toNat = max A.length B.length := by omega
                        rw [hiEq, List.take_of_length_le (l := csSub) (by omega)] at hden3
                        obtain ⟨hstLen, hm4⟩ := store_cell64 maxl
                          (by framecalc using hm3 : (cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆ _)
                            m3)
                        have hsplit : wsL3 = wsL3.take csSub.length ++ wsL3.drop csSub.length :=
                          (List.take_append_drop csSub.length wsL3).symm
                        have hraw : (WithDom (FmpzPolyRawAtCap stl3 res csSub ws1.length) dNew ⋆
                            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆
                             FlintArenaAt arena ar1 ⋆ FmpzPolyBinRest stl3 res a b A B ⋆ R))
                            (storeMem m3 i64 (res + 8#64) maxl) :=
                          fmpzPolyRawAtCap_withDom_pack (cPtr := cR1) (hs := wsL3.take csSub.length)
                            (tail := wsL3.drop csSub.length) (by simp [hcsLen, hwsLLen3]; omega)
                            (by simp [hwsLLen3]; omega) hlt1 (by rw [hcsLen]; exact hden3) hdNew
                            (by rw [← hsplit]; simpa [maxl, hcsLen] using (by framecalc using hm4 :
                              (cell64 res cR1 ⋆ cell64 (res + 8#64) maxl ⋆
                               cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
                               array64 cR1 wsL3 ⋆ _) (storeMem m3 i64 (res + 8#64) maxl)))
                        refine ⟨hstLen, ?_⟩
                        refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
                        refine ⟨stl3, csSub, ws1.length, dNew, _, hwf3, hraw, ?_⟩
                        dsimp only; intro mEnd hmEnd; wp_unfold
                        have hctxE := flintPolyCtx_repack (ctxPtr := ctx) (st := stl3) (ar := ar1)
                          (by framecalc using hmEnd : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                            BiPool.At pool stl3 ⋆ FlintArenaAt arena ar1 ⋆ _) mEnd)
                        rw [← zPolySub_eq_normalise_subRaw] at hctxE
                        exact (hQ 1#64 stl3 ar1 ws1.length dNew mEnd (Or.inr rfl) hwf3 hExt3 har1
                          hExtAr hCons hnoR).1 rfl
                          (by unfold FmpzPolyBinPost; framecalc using hctxE)
                    · intro J hJ; wp_unfold
                      exact hJ i m2 ⟨higeA, stl2, wsL2, hwsLLen2, hwf2, hExt2, hile2, hden2, hAlA2,
                        hAlB2, hm2⟩
                · intro J hJ; wp_unfold
                  exact hJ i ml ⟨hige, stl, wsL, hwsLLen, hwfL, hExtL, by omega, hdenL, hAlAL,
                    hAlBL, hml⟩
            · intro J hJ; wp_unfold
              refine hJ 0#64 m1 ⟨st, ws1, rfl, hwf, PoolState.Extends.refl st, Nat.zero_le _,
                by simp [BigIntListDenotes], ?_, ?_, by framecalc using hflat1⟩
              · intro heq k hk _
                obtain ⟨hn0Eq, htk0⟩ := hAlA0 heq
                have htk : ws1.take A.length = hsA := by rw [← hn0Eq, htake0, htk0]
                have h1 : (ws1.take A.length)[k]'(by simp; omega) = hsA[k]'(by omega) := by
                  simp [htk]
                simpa [List.getElem_take] using h1
              · intro heq k hk _
                obtain ⟨hn0Eq, htk0⟩ := hAlB0 heq
                have htk : ws1.take B.length = hsB := by rw [← hn0Eq, htake0, htk0]
                have h1 : (ws1.take B.length)[k]'(by simp; omega) = hsB[k]'(by omega) := by
                  simp [htk]
                simpa [List.getElem_take] using h1
          · intro J hJ; fbranch hltAB hgeAB
            · rw [hANat, hBNat] at hltAB
              exact hJ (BitVec.ofNat 64 A.length) m1 ⟨rfl, by
                dsimp only [minl]; congr 1; exact (Nat.min_eq_left (by omega)).symm⟩
            · rw [hANat, hBNat] at hgeAB
              exact hJ (BitVec.ofNat 64 B.length) m1 ⟨rfl, by
                dsimp only [minl]; congr 1; exact (Nat.min_eq_right hgeAB).symm⟩
      · intro hrc0 h1 h2 hm1
        subst hrc0; subst ar1; subst dNew
        fbranch hrc0' hrcNz
        · have hsp := withDom_mono_pred (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆ _) m1)
          rw [hws0Len] at hsp
          have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st) (ar := ar)
            (by framecalc using hsp : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
              BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ _) m1)
          exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
            (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
            (by unfold FmpzPolyBinFail; framecalc using hctx1)
        · exact absurd rfl hrcNz
  · fbranch hgtAB hleAB
    · rw [hANat, hBNat] at hgtAB
      exact hJ (BitVec.ofNat 64 A.length) m ⟨rfl, by
        dsimp only [maxl]; congr 1; exact (Nat.max_eq_left (by omega)).symm⟩
    · rw [hANat, hBNat] at hleAB
      exact hJ (BitVec.ofNat 64 B.length) m ⟨rfl, by
        dsimp only [maxl]; congr 1; exact (Nat.max_eq_right hleAB).symm⟩

/-! ## 3. Scalar Mul, Exact Scalar Div, Primitive Part, & Derivative (`14`, `15`, `18`, `19`) -/

/-- `fmpz_poly_scalar_mul_fmpz(ctx, res, a, c) -> {0, 1}` preserving `a`'s capacity & domain. -/
theorem fmpz_poly_scalar_mul_fmpz_cap_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyScalarMulFmpzCapSpec xs m Q X →
      Func.wp Γ fmpz_poly_scalar_mul_fmpz.body xs m Q X := by
  rintro ⟨ctx, res, a, cH, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, c, alloc, allocA, dRes, dA, R,
    hwf, harWf, hdc, hm, hQ⟩
  have hRd0 := fmpzPolyUnaryCapPre_reads
    (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
  rcases hRd0 with ⟨_, _, _, hnormA, _, hAle, hltA, _, _, hldLA, _, _⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_scalar_mul_fmpz, fmpz_poly_scalar_mul_fmpz_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA, ?_⟩
  refine wp_join0_same (A = [] ∨ c = 0) ?_ ?_
  · intro _ hzero; dsimp only [Blocks.get_here]
    have hsc0 : zPolyScale c A = [] := by
      rcases hzero with rfl | rfl
      · rfl
      · exact zPolyScale_zero A
    have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
        FmpzPolyUnaryCapRest st res a A allocA dA)
      (fun _ => fmpzPolyUnaryCapPre_to_res)
      (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
    obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
      (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
    wp_unfold; refine ⟨hst, ?_⟩
    exact (hQ 1#64 st ar alloc dRes _ (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
      (by unfold FmpzPolyUnaryCapPost; rw [hsc0]; framecalc using hm1)
  · intro J0 hJ0
    fbranch hl0 hlNz
    · have hA0 : A = [] := by
        have := congrArg BitVec.toNat hl0; rw [hANat] at this
        exact List.eq_nil_of_length_eq_zero this
      exact hJ0 (Or.inl hA0)
    · fbranch hc0 hcNz
      · exact hJ0 (Or.inr ((BigInt.Denotes.eq_one_iff hdc).mp hc0))
      · fbranch hc1 hcNe1
        · have hcEq : c = 1 := (BigInt.Denotes.eq_three_iff hdc).mp hc1
          have hsc1 : zPolyScale c A = A := by rw [hcEq, zPolyScale_one, ← hnormA]
          have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
              FlintArenaAt arena ar ⋆ FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ R) m :=
            by unfold FlintPolyCtxPtrs at hm; framecalc using hm
          have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
            loadVal_cell64 (by framecalc using hctx)
          refine ⟨arena, hldAr, ?_⟩
          refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          refine ⟨st, ar, A, alloc, allocA, dRes, dA,
            cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
            hwf, harWf, by framecalc using hctx, ?_⟩
          dsimp only; intro rc ar1 alloc1 dRes1 m1 hrc har1 hExtAr hCons hNoRe
          constructor
          · intro h1 hm1; wp_unfold
            exact (hQ rc st ar1 alloc1 dRes1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExtAr
              hCons hNoRe).1 h1 (by unfold FlintPolyCtxPtrs; rw [hsc1]; framecalc using hm1)
          · intro h0 hm1; wp_unfold
            exact (hQ rc st ar1 alloc1 dRes1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExtAr
              hCons hNoRe).2 h0 (by unfold FlintPolyCtxPtrs; framecalc using hm1)
        · fbranch hcm1 hcNeM1
          · have hcEq : c = -1 := (bi_denotes_eq_neg_one_iff hdc).mp hcm1
            have hscm1 : zPolyScale c A = zPolyNeg A := by
              rw [hcEq]; unfold zPolyScale zPolyNeg; congr 1
              apply List.map_congr_left; intro x _; omega
            refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, ?_⟩
            dsimp only; intro rc st1 ar1 alloc1 dRes1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe
            constructor
            · intro h1 hm1; wp_unfold
              exact (hQ rc st1 ar1 alloc1 dRes1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe).1 h1
                (by rw [hscm1]; exact hm1)
            · intro h0 hm1; wp_unfold
              exact (hQ rc st1 ar1 alloc1 dRes1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe).2 h0 hm1
          · have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                FlintArenaAt arena ar ⋆
                FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ R) m := by
              unfold FlintPolyCtxPtrs at hm; framecalc using hm
            obtain ⟨n0, ws0, hsA, hws0Len, _, hlenA, hdenA, hAlias0, hbuf0⟩ :=
              fmpzPolyUnaryCapPre_to_buf (by framecalc using hctx :
                (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
            have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
              loadVal_cell64 (by framecalc using hbuf0)
            refine ⟨arena, hldAr, ?_⟩
            refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
            refine ⟨ar, n0, ws0, dRes,
              cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
              FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R, harWf, by framecalc using hbuf0, ?_⟩
            dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExtAr hCons hNoRe
            constructor
            · intro hrc1 _ hgeA htake0 hm1
              subst hrc1
              fbranch hrc0 hrcNz
              · exact absurd hrc0 (by decide)
              · rw [hANat] at hgeA
                have hnoR : A.length ≤ alloc → ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc :=
                  fun h => by
                    obtain ⟨ha, hd, hw⟩ := hNoRe (by rw [hANat, hws0Len]; exact h)
                    exact ⟨ha, hd, by rw [hw, hws0Len]⟩
                obtain ⟨cR1, hn0le, hlt1, hdNew, hflat1⟩ := fmpzPolyBufAt_withDom_unpack
                  (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ _) m1)
                have hldPool : loadVal m1 i64 ctx = some pool :=
                  loadVal_cell64 (by framecalc using hflat1)
                refine ⟨pool, hldPool, ?_⟩
                dsimp only
                let csMul := A.map fun x => c * x
                refine wp_loop_vars1 (fun i => A.length - i.toNat)
                  (fun i ml =>
                    ∃ (stl : PoolState) (wsL : List (BitVec 64))
                      (hwsLLen : wsL.length = ws1.length),
                      stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ A.length ∧
                      BigIntListDenotes stl (wsL.take i.toNat) (csMul.take i.toNat) ∧
                      (res = a → ∀ k (hk : k < A.length), i.toNat ≤ k →
                        wsL[k]'(by omega) = hsA[k]'(by omega)) ∧
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                       FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆
                       cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
                       cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆
                       FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ R) ml) ?_ ?_
                · rintro J i ml hBack ⟨stl, wsL, hwsLLen, hwfL, hExtL, hile, hdenL, hAlL, hml⟩
                  dsimp only [Blocks.get_here]
                  fbranch hilt hige
                  · rw [hANat] at hilt
                    obtain ⟨cA, hAi, hldCA, hldAi, hdAi⟩ := unary_load_a_coeff (m := ml) (i := i)
                      hilt hlenA (by omega) (BigIntListDenotes.mono hExtL hdenA)
                      (fun heq => hAlL heq i.toNat hilt (Nat.le_refl _))
                      (by rw [hwsLLen]; framecalc using hml)
                    refine ⟨cA, hldCA, hAi, hldAi, ?_⟩
                    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stl, A[i.toNat]'hilt, c, _, hwfL, hdAi, BigInt.Denotes.mono hExtL hdc,
                      by framecalc using hml, ?_⟩
                    dsimp only; intro p st2 m2 hwf2 hExtL2 hpRes hm2
                    have hExt02 := PoolState.Extends.trans hExtL hExtL2
                    have hm2' := sep_mono (P' := FmpzPolyUnaryCapRest st2 res a A allocA dA)
                      (fun _ => FmpzPolyUnaryCapRest.mono hExtL2)
                      (by framecalc using hm2 : (FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ _) m2)
                    fbranch hp0 hpNz
                    · have hpackFail := fmpzPolySlotCap_withDom_pack (p := res) (cPtr := cR1)
                        (n := n0) (alloc := ws1.length) (ws := wsL) (D := dNew) hn0le hwsLLen hlt1
                        hdNew (by framecalc using hm2' :
                          (cell64 res cR1 ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
                           cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆ _)
                            m2)
                      exact (hQ 0#64 st2 ar1 ws1.length dNew m2 (Or.inl rfl) hwf2 hExt02 har1
                        hExtAr hCons hnoR).2 rfl
                        (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hpackFail)
                    · have hpDen : BigInt.Denotes st2 p (c * A[i.toNat]'hilt) := by
                        rcases hpRes with h0 | hd
                        · exact absurd h0 hpNz
                        · rwa [Int.mul_comm] at hd
                      have hldCR : loadVal m2 i64 res = some cR1 :=
                        loadVal_cell64 (by framecalc using hm2')
                      obtain ⟨hstOk, hm3⟩ := array64_store_idx (i := i) (v := p) (by omega)
                        (by framecalc using hm2' : (array64 cR1 wsL ⋆ _) m2)
                      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      refine ⟨cR1, hldCR, hstOk, ?_⟩
                      dsimp only [Arg.val, lift2]
                      refine hBack (i + 1#64) _ (by omega) ⟨st2, wsL.set i.toNat p,
                        by simp [hwsLLen], hwf2, hExt02, by omega, ?_, ?_, by framecalc using hm3⟩
                      · rw [hi1, list_take_set_prefix (by omega),
                          List.take_succ_eq_append_getElem (by simp [csMul]; exact hilt)]
                        exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL2 hdenL)
                          ⟨by simpa [csMul] using hpDen, trivial⟩
                      · intro heq k hk hki; rw [hi1] at hki
                        rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                        exact hAlL heq k hk (by omega)
                  · rw [hANat] at hige
                    have hiEq : i.toNat = A.length := by omega
                    rw [hiEq, List.take_of_length_le (l := csMul) (by simp [csMul])] at hdenL
                    obtain ⟨hstLen, hm1⟩ := store_cell64 (BitVec.ofNat 64 A.length)
                      (by framecalc using hml : (cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆ _) ml)
                    have hsplit : wsL = wsL.take A.length ++ wsL.drop A.length :=
                      (List.take_append_drop A.length wsL).symm
                    have hraw : (WithDom (FmpzPolyRawAtCap stl res csMul ws1.length) dNew ⋆
                        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                         FlintArenaAt arena ar1 ⋆ FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ R))
                        (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 A.length)) :=
                      fmpzPolyRawAtCap_withDom_pack (cPtr := cR1) (hs := wsL.take A.length)
                        (tail := wsL.drop A.length) (by simp [csMul, hwsLLen]; omega)
                        (by simp [hwsLLen]; omega) hlt1 hdenL hdNew
                        (by rw [← hsplit]; simpa [csMul] using (by framecalc using hm1 :
                          (cell64 res cR1 ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 A.length) ⋆
                           cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆ _)
                            (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 A.length))))
                    refine ⟨hstLen, ?_⟩
                    refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
                    refine ⟨stl, csMul, ws1.length, dNew, _, hwfL, hraw, ?_⟩
                    dsimp only; intro mEnd hmEnd; wp_unfold
                    exact (hQ 1#64 stl ar1 ws1.length dNew mEnd (Or.inr rfl) hwfL hExtL har1 hExtAr
                      hCons hnoR).1 rfl
                      (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPost zPolyScale
                          framecalc using hmEnd)
                · intro J hJ; wp_unfold
                  refine hJ 0#64 m1 ⟨st, ws1, rfl, hwf, PoolState.Extends.refl st, Nat.zero_le _,
                    by simp [BigIntListDenotes], ?_, by framecalc using hflat1⟩
                  intro heq k hk _
                  obtain ⟨hn0Eq, htk0⟩ := hAlias0 heq
                  have htk : ws1.take A.length = hsA := by rw [← hn0Eq, htake0, htk0]
                  have h1 : (ws1.take A.length)[k]'(by simp; omega) = hsA[k]'(by omega) := by
                    simp [htk]
                  simpa [List.getElem_take] using h1
            · intro hrc0 h1 h2 hm1
              subst hrc0; subst ar1; subst dNew
              fbranch hrc0' hrcNz
              · have hsp := withDom_mono_pred (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
                  (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆ _) m1)
                rw [hws0Len] at hsp
                exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf (PoolState.Extends.refl st)
                  harWf (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                  (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
                  (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hsp)
              · exact absurd rfl hrcNz

theorem fmpz_poly_scalar_mul_fmpz_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyScalarMulFmpzSpec xs m Q X →
      Func.wp Γ fmpz_poly_scalar_mul_fmpz.body xs m Q X := by
  rintro ⟨ctx, res, a, cH, ⟨⟩⟩ m Q X ⟨st, ar, A, c, alloc, dRes, R, hwf, harWf, hdc, hm, hQ⟩
  obtain ⟨pool, arena, hptrs⟩ := flintPolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocA, dA, hcap⟩ := fmpzPolyUnaryCapPre_of_unaryPre
    (by framecalc using hptrs : (FmpzPolyUnaryPre st res a A alloc dRes ⋆ _) m)
  refine fmpz_poly_scalar_mul_fmpz_cap_wp Γ hSet hNeg hFit hMulOom hNorm (ctx, res, a, cH, ())
    m Q X ⟨pool, arena, st, ar, A, c, alloc, allocA, dRes, dA, R, hwf, harWf, hdc,
      by framecalc using hcap, ?_⟩
  intro rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe
  constructor
  · intro h1 hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapPost at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res a A allocA dA ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).1 h1
      (by unfold FmpzPolyUnaryPost; framecalc using h2)
  · intro h0 hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapFail at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res a A allocA dA ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyUnaryFail; framecalc using h2)

theorem fmpz_poly_scalar_mul_fmpz_full_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyScalarMulFmpzFullSpec xs m Q X →
      Func.wp Γ fmpz_poly_scalar_mul_fmpz.body xs m Q X :=
  Spec.impl_or (fmpz_poly_scalar_mul_fmpz_wp Γ hSet hNeg hFit hMulOom hNorm)
    (fmpz_poly_scalar_mul_fmpz_cap_wp Γ hSet hNeg hFit hMulOom hNorm)

/-- `fmpz_poly_scalar_divexact_fmpz(ctx, res, a, c) -> {0, 1}` preserving `a`'s capacity/domain
and certifying `zPolyScale c res = A` via `*rem_slot == BI_ZERO`. -/
theorem fmpz_poly_scalar_divexact_fmpz_cap_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyScalarDivexactFmpzCapSpec xs m Q X →
      Func.wp Γ fmpz_poly_scalar_divexact_fmpz.body xs m Q X := by
  rintro ⟨ctx, res, a, cH, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, c, alloc, allocA, dRes, dA, R,
    hwf, harWf, hdc, hm, hQ⟩
  dsimp only [Func.wp, fmpz_poly_scalar_divexact_fmpz, fmpz_poly_scalar_divexact_fmpz_body]
  fbranch hc0 hcNz
  · have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
        FmpzPolyUnaryCapRest st res a A allocA dA)
      (fun _ => fmpzPolyUnaryCapPre_to_res)
      (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
    exact (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
      (by unfold FmpzPolyUnaryCapFail; framecalc using hmRes)
  · have hcIntNz : c ≠ 0 := fun h => hcNz ((BigInt.Denotes.eq_one_iff hdc).mpr h)
    have hRd0 := fmpzPolyUnaryCapPre_reads
      (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
    rcases hRd0 with ⟨_, _, _, hnormA, _, hAle, hltA, _, _, hldLA, _, _⟩
    have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨BitVec.ofNat 64 A.length, hldLA, ?_⟩
    fbranch hl0 hlNz
    · have hA0 : A = [] := by
        have := congrArg BitVec.toNat hl0; rw [hANat] at this
        exact List.eq_nil_of_length_eq_zero this
      have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
          FmpzPolyUnaryCapRest st res a A allocA dA)
        (fun _ => fmpzPolyUnaryCapPre_to_res)
        (by framecalc using hm : (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
      obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
        (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
      refine ⟨hst, ?_⟩
      exact (hQ 1#64 st ar alloc dRes (storeMem m i64 (res + 8#64) 0#64) (Or.inr rfl) hwf
        (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl hcIntNz
        (by rw [hA0]; rfl)
        (by unfold FmpzPolyUnaryCapPost; rw [hA0] at hm1 ⊢
            rw [show zPolyNormalise ([].map fun x : Int => x.ediv c) = [] from rfl]
            framecalc using hm1)
    · fbranch hc1 hcNe1
      · have hcEq : c = 1 := (BigInt.Denotes.eq_three_iff hdc).mp hc1
        have hq1 : zPolyNormalise (A.map fun x => x.ediv c) = A := by
          rw [hcEq]
          have hmap : (A.map fun x : Int => x.ediv 1) = A := by
            apply List.ext_getElem (by simp); intro k _ _
            simp only [List.getElem_map]; exact Int.ediv_one _
          rw [hmap, ← hnormA]
        have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
            FlintArenaAt arena ar ⋆ FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ R) m := by
          unfold FlintPolyCtxPtrs at hm; framecalc using hm
        have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
          loadVal_cell64 (by framecalc using hctx)
        refine ⟨arena, hldAr, ?_⟩
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨st, ar, A, alloc, allocA, dRes, dA,
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
          hwf, harWf, by framecalc using hctx, ?_⟩
        dsimp only; intro rc ar1 alloc1 dRes1 m1 hrc har1 hExtAr hCons hNoRe
        constructor
        · intro h1 hm1; wp_unfold
          exact (hQ rc st ar1 alloc1 dRes1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
            hNoRe).1 h1 hcIntNz (by rw [hq1, hcEq, zPolyScale_one, ← hnormA])
            (by unfold FlintPolyCtxPtrs; rw [hq1]; framecalc using hm1)
        · intro h0 hm1; wp_unfold
          exact (hQ rc st ar1 alloc1 dRes1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
            hNoRe).2 h0 (by unfold FlintPolyCtxPtrs; framecalc using hm1)
      · fbranch hcm1 hcNeM1
        · have hcEq : c = -1 := (bi_denotes_eq_neg_one_iff hdc).mp hcm1
          have hqm1 : zPolyNormalise (A.map fun x => x.ediv c) = zPolyNeg A := by
            rw [hcEq]; unfold zPolyNeg; congr 1
            apply List.map_congr_left; intro x _
            change x / (-1) = -x; rw [Int.ediv_neg, Int.ediv_one]
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, ?_⟩
          dsimp only; intro rc st1 ar1 alloc1 dRes1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe
          constructor
          · intro h1 hm1; wp_unfold
            have hscM1 : zPolyScale c (zPolyNeg A) = A := by
              rw [hcEq]; unfold zPolyNeg; rw [zPolyScale_normalise_right]; unfold zPolyScale
              have : (A.map fun x => -x).map (fun x => -1 * x) = A := by
                apply List.ext_getElem (by simp); intro k _ _; simp
              rw [this, ← hnormA]
            exact (hQ rc st1 ar1 alloc1 dRes1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe).1 h1
              hcIntNz (by rw [hqm1]; exact hscM1) (by rw [hqm1]; exact hm1)
          · intro h0 hm1; wp_unfold
            exact (hQ rc st1 ar1 alloc1 dRes1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe).2 h0 hm1
        · have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
              FlintArenaAt arena ar ⋆
              FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ R) m := by
            unfold FlintPolyCtxPtrs at hm; framecalc using hm
          obtain ⟨n0, ws0, hsA, hws0Len, _, hlenA, hdenA, hAlias0, hbuf0⟩ :=
            fmpzPolyUnaryCapPre_to_buf (by framecalc using hctx :
              (FmpzPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
          have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
            loadVal_cell64 (by framecalc using hbuf0)
          refine ⟨arena, hldAr, ?_⟩
          refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
          refine ⟨ar, n0, ws0, dRes,
            cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
            FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R, harWf, by framecalc using hbuf0, ?_⟩
          dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExtAr hCons hNoRe
          constructor
          · intro hrc1 _ hgeA htake0 hm1
            subst hrc1
            fbranch hrc0 hrcNz
            · exact absurd hrc0 (by decide)
            · rw [hANat] at hgeA
              have hnoR : A.length ≤ alloc → ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc :=
                fun h => by
                  obtain ⟨ha, hd, hw⟩ := hNoRe (by rw [hANat, hws0Len]; exact h)
                  exact ⟨ha, hd, by rw [hw, hws0Len]⟩
              have hldAr1 : loadVal m1 i64 (ctx + 8#64) = some arena :=
                loadVal_cell64 (by framecalc using hm1)
              have hldTop1 : loadVal m1 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
                loadVal_cell64 (by unfold FlintArenaAt at hm1; framecalc using hm1)
              have hm1Frm := arena_enter_frame (arenaPtr := arena) (ar := ar1)
                (by framecalc using hm1 : (FlintArenaAt arena ar1 ⋆ _) m1)
              refine ⟨arena, hldAr1, BitVec.ofNat 64 ar1.top, hldTop1, ?_⟩
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar1.clearRetired,
                MemDom ar1.retired ⋆ WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ cell64 ctx pool ⋆
                cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R,
                ArenaState.Wf.clearRetired har1, by framecalc using hm1Frm, ?_⟩
              dsimp only; intro remSlot m2 hAllocRes
              fbranch hrem0 hremNz
              · rcases hAllocRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
                · have hm2Restore :=
                    arena_restore_clearRetired (by simpa only [sep_assoc] using hm2)
                  have hsp := withDom_mono_pred (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
                    (by framecalc using hm2Restore :
                      (WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ _) m2)
                  exact (hQ 0#64 st ar1 ws1.length dNew m2 (Or.inl rfl) hwf
                    (PoolState.Extends.refl st) har1 hExtAr hCons hnoR).2 rfl
                    (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hsp)
                · exact absurd hrem0 hne
              · rcases hAllocRes with ⟨h0, _⟩ | ⟨hremEq, hremNe, halLe, hwfF, _, hm2⟩
                · exact absurd h0 hremNz
                have hal8 : (((if (8#64 : BitVec 64).toNat = 0 then 8 else (8#64 : BitVec 64).toNat)
                    + 7) / 8) * 8 = 8 := by decide
                rw [show (8 : BitVec 64) = 8#64 from rfl, hal8] at halLe hwfF hm2
                rcases sep_iff.mp (by framecalc using hm2 : (region remSlot 8 ⋆
                    (FlintArenaAt arena (ar1.clearRetired.bump 8) ⋆ MemDom ar1.retired ⋆
                     WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ cell64 ctx pool ⋆
                     cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                     FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R)) m2) with
                  ⟨m1', m2', hu, hd, hr, hR⟩
                obtain ⟨remInit, hv⟩ := region_to_cell64 hr
                have hremCell : (cell64 remSlot remInit ⋆
                    (FlintArenaAt arena (ar1.clearRetired.bump 8) ⋆ MemDom ar1.retired ⋆
                     WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ cell64 ctx pool ⋆
                     cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                     FmpzPolyUnaryCapRest st res a A allocA dA ⋆ R)) m2 :=
                  sep_iff.mpr ⟨m1', m2', hu, hd, hv, hR⟩
                obtain ⟨cR1, hn0le, hlt1, hdNew, hflat2⟩ := fmpzPolyBufAt_withDom_unpack
                  (by framecalc using hremCell : (WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ _) m2)
                have hldPool : loadVal m2 i64 ctx = some pool :=
                  loadVal_cell64 (by framecalc using hflat2)
                refine ⟨pool, hldPool, ?_⟩
                dsimp only
                let csDiv := A.map fun x => x.ediv c
                let arF := ar1.clearRetired.bump 8
                refine wp_loop_vars1 (fun i => A.length - i.toNat)
                  (fun i ml =>
                    ∃ (stl : PoolState) (wsL : List (BitVec 64)) (remV : BitVec 64)
                      (hwsLLen : wsL.length = ws1.length) (hile : i.toNat ≤ A.length),
                      stl.Wf ∧ st.Extends stl ∧
                      BigIntListDenotes stl (wsL.take i.toNat) (csDiv.take i.toNat) ∧
                      (∀ k (hk : k < i.toNat), (A[k]'(by omega)).emod c = 0) ∧
                      (res = a → ∀ k (hk : k < A.length), i.toNat ≤ k →
                        wsL[k]'(by omega) = hsA[k]'(by omega)) ∧
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                       FlintArenaAt arena arF ⋆ cell64 remSlot remV ⋆ MemDom ar1.retired ⋆
                       cell64 res cR1 ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
                       cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆
                       FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ R) ml) ?_ ?_
                · rintro J i ml hBack ⟨stl, wsL, remV, hwsLLen, hile, hwfL, hExtL, hdenL, hremL,
                    hAlL, hml⟩
                  dsimp only [Blocks.get_here]
                  fbranch hilt hige
                  · rw [hANat] at hilt
                    obtain ⟨cA, hAi, hldCA, hldAi, hdAi⟩ := unary_load_a_coeff (m := ml) (i := i)
                      hilt hlenA (by omega) (BigIntListDenotes.mono hExtL hdenA)
                      (fun heq => hAlL heq i.toNat hilt (Nat.le_refl _))
                      (by rw [hwsLLen]; framecalc using hml)
                    refine ⟨cA, hldCA, hAi, hldAi, ?_⟩
                    refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stl, A[i.toNat]'hilt, c, remV, _, hwfL, hdAi,
                      BigInt.Denotes.mono hExtL hdc,
                      by unfold optCell64; simp only [hremNe, ↓reduceIte]; framecalc using hml, ?_⟩
                    dsimp only; intro q rem2 st2 m3 hwf3 hExtL3 hdivRes hm3
                    have hExt03 := PoolState.Extends.trans hExtL hExtL3
                    unfold optCell64 at hm3; simp only [hremNe, ↓reduceIte] at hm3
                    have hm3' := sep_mono (P' := FmpzPolyUnaryCapRest st2 res a A allocA dA)
                      (fun _ => FmpzPolyUnaryCapRest.mono hExtL3)
                      (by framecalc using hm3 : (FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ _) m3)
                    have hldRem : loadVal m3 i64 remSlot = some rem2 :=
                      loadVal_cell64 (by framecalc using hm3')
                    have hrelFn := pull_cell_rem_to_release (arF := arF) (ar1 := ar1)
                      (by framecalc using hm3' :
                        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
                         FlintArenaAt arena arF ⋆ cell64 remSlot rem2 ⋆ MemDom ar1.retired ⋆
                         cell64 res cR1 ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
                         cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆
                         FmpzPolyUnaryCapRest st2 res a A allocA dA ⋆ R) m3)
                    have hArDom : ∀ k, inRange remSlot 8 k ∨ arF.retired k ↔
                        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arF.top - ar1.top) k := by
                      intro k
                      dsimp only [arF, ArenaState.bump, ArenaState.clearRetired] at hremEq ⊢
                      rw [hremEq, Nat.add_sub_cancel_left]; simp
                    refine wp_join0_same (q = 0#64 ∨ rem2 ≠ 1#64) ?_ ?_
                    · intro _ _; dsimp only [Blocks.get_here]
                      obtain ⟨hstTop, hm4⟩ := arena_release_frame (ar0 := ar1) (arF := arF)
                        (dDead := inRange remSlot 8) hwfF rfl rfl
                        (by dsimp [arF, ArenaState.bump, ArenaState.clearRetired]; omega)
                        hArDom hrelFn
                      have hpackFail := fmpzPolySlotCap_withDom_pack (p := res) (cPtr := cR1)
                        (n := n0) (alloc := ws1.length) (ws := wsL) (D := dNew)
                        (m := storeMem m3 i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))
                        hn0le hwsLLen hlt1 hdNew (by framecalc using hm4)
                      wp_unfold; refine ⟨hstTop, ?_⟩
                      exact (hQ 0#64 st2 ar1 ws1.length dNew _ (Or.inl rfl) hwf3 hExt03 har1 hExtAr
                        hCons hnoR).2 rfl
                        (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hpackFail)
                    · intro Jfail hJfail
                      fbranch hq0 hqNe
                      · exact hJfail (Or.inl hq0)
                      · refine ⟨rem2, hldRem, ?_⟩
                        fbranch hremBad hremEq1
                        · exact hJfail (Or.inr hremBad)
                        · have ⟨hqDen, hrDen⟩ : BigInt.Denotes st2 q ((A[i.toNat]'hilt).ediv c) ∧
                              BigInt.Denotes st2 rem2 ((A[i.toNat]'hilt).emod c) := by
                            rcases hdivRes with h0 | ⟨_, hqd, hremF⟩
                            · exact absurd h0 hqNe
                            · exact ⟨hqd, (hremF hremNe).2⟩
                          have hremZero : (A[i.toNat]'hilt).emod c = 0 :=
                            (BigInt.Denotes.eq_one_iff hrDen).mp hremEq1
                          have hldCR : loadVal m3 i64 res = some cR1 :=
                            loadVal_cell64 (by framecalc using hm3')
                          obtain ⟨hstOk, hm4⟩ := array64_store_idx (i := i) (v := q) (by omega)
                            (by framecalc using hm3' : (array64 cR1 wsL ⋆ _) m3)
                          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          refine ⟨cR1, hldCR, hstOk, ?_⟩
                          dsimp only [Arg.val, lift2]
                          refine hBack (i + 1#64) _ (by omega) ⟨st2, wsL.set i.toNat q, rem2,
                            by simp [hwsLLen], by omega, hwf3, hExt03, ?_, ?_, ?_,
                            by framecalc using hm4⟩
                          · rw [hi1, list_take_set_prefix (by omega),
                              List.take_succ_eq_append_getElem (by simp [csDiv]; exact hilt)]
                            exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL3 hdenL)
                              ⟨by simpa [csDiv] using hqDen, trivial⟩
                          · intro k hk; rw [hi1] at hk
                            by_cases hki : k = i.toNat
                            · subst hki; exact hremZero
                            · exact hremL k (by omega)
                          · intro heq k hk hki; rw [hi1] at hki
                            rw [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                            exact hAlL heq k hk (by omega)
                  · rw [hANat] at hige
                    have hiEq : i.toNat = A.length := by omega
                    rw [hiEq, List.take_of_length_le (l := csDiv) (by simp [csDiv])] at hdenL
                    have hremA : ∀ k (hk : k < A.length), (A[k]'hk).emod c = 0 :=
                      fun k hk => hremL k (by omega)
                    have hrel := pull_cell_rem_to_release (arF := arF) (ar1 := ar1) hml
                    have hArDom : ∀ k, inRange remSlot 8 k ∨ arF.retired k ↔
                        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arF.top - ar1.top) k := by
                      intro k
                      dsimp only [arF, ArenaState.bump, ArenaState.clearRetired] at hremEq ⊢
                      rw [hremEq, Nat.add_sub_cancel_left]; simp
                    obtain ⟨hstTop, hm3⟩ := arena_release_frame (ar0 := ar1) (arF := arF)
                      (dDead := inRange remSlot 8) hwfF rfl rfl
                      (by dsimp [arF, ArenaState.bump, ArenaState.clearRetired]; omega)
                      hArDom hrel
                    obtain ⟨hstLen, hm4⟩ := store_cell64 (BitVec.ofNat 64 A.length)
                      (by framecalc using hm3 :
                        (cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆ _)
                          (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
                    have hsplit : wsL = wsL.take A.length ++ wsL.drop A.length :=
                      (List.take_append_drop A.length wsL).symm
                    have hraw : (WithDom (FmpzPolyRawAtCap stl res csDiv ws1.length) dNew ⋆
                        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                         FlintArenaAt arena ar1 ⋆
                         FmpzPolyUnaryCapRest stl res a A allocA dA ⋆ R))
                        (storeMem (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))
                          i64 (res + 8#64) (BitVec.ofNat 64 A.length)) :=
                      fmpzPolyRawAtCap_withDom_pack (cPtr := cR1) (hs := wsL.take A.length)
                        (tail := wsL.drop A.length) (by simp [csDiv, hwsLLen]; omega)
                        (by simp [hwsLLen]; omega) hlt1 hdenL hdNew
                        (by rw [← hsplit]; simpa [csDiv] using (by framecalc using hm4 :
                          (cell64 res cR1 ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 A.length) ⋆
                           cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆ _)
                            (storeMem (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))
                              i64 (res + 8#64) (BitVec.ofNat 64 A.length))))
                    refine ⟨hstTop, hstLen, ?_⟩
                    refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
                    refine ⟨stl, csDiv, ws1.length, dNew, _, hwfL, hraw, ?_⟩
                    dsimp only; intro mEnd hmEnd; wp_unfold
                    exact (hQ 1#64 stl ar1 ws1.length dNew mEnd (Or.inr rfl) hwfL hExtL har1 hExtAr
                      hCons hnoR).1 rfl hcIntNz (zPolyScale_ediv_eq hnormA hremA)
                      (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPost; framecalc using hmEnd)
                · intro J hJ; wp_unfold
                  refine hJ 0#64 m2 ⟨st, ws1, remInit, rfl, Nat.zero_le _, hwf,
                    PoolState.Extends.refl st, by simp [BigIntListDenotes],
                    fun _ hk => absurd hk (Nat.not_lt_zero _), ?_, by framecalc using hflat2⟩
                  intro heq k hk _
                  obtain ⟨hn0Eq, htk0⟩ := hAlias0 heq
                  have htk : ws1.take A.length = hsA := by rw [← hn0Eq, htake0, htk0]
                  have h1 : (ws1.take A.length)[k]'(by simp; omega) = hsA[k]'(by omega) := by
                    simp [htk]
                  simpa [List.getElem_take] using h1
          · intro hrc0 h1 h2 hm1
            subst hrc0; subst ar1; subst dNew
            fbranch hrc0' hrcNz
            · have hsp := withDom_mono_pred (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
                (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆ _) m1)
              rw [hws0Len] at hsp
              exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
                (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
                (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hsp)
            · exact absurd rfl hrcNz

theorem fmpz_poly_scalar_divexact_fmpz_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyScalarDivexactFmpzSpec xs m Q X →
      Func.wp Γ fmpz_poly_scalar_divexact_fmpz.body xs m Q X := by
  rintro ⟨ctx, res, a, cH, ⟨⟩⟩ m Q X ⟨st, ar, A, c, alloc, dRes, R, hwf, harWf, hdc, hm, hQ⟩
  obtain ⟨pool, arena, hptrs⟩ := flintPolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocA, dA, hcap⟩ := fmpzPolyUnaryCapPre_of_unaryPre
    (by framecalc using hptrs : (FmpzPolyUnaryPre st res a A alloc dRes ⋆ _) m)
  refine fmpz_poly_scalar_divexact_fmpz_cap_wp Γ hSet hNeg hFit hAlloc hDivOom hNorm
    (ctx, res, a, cH, ()) m Q X
    ⟨pool, arena, st, ar, A, c, alloc, allocA, dRes, dA, R, hwf, harWf, hdc,
      by framecalc using hcap, ?_⟩
  intro rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe
  constructor
  · intro h1 hcNz; dsimp only; intro _ hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapPost at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res a A allocA dA ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).1 h1 hcNz
      (by unfold FmpzPolyUnaryPost; framecalc using h2)
  · intro h0 hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res a A)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapFail at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res a A allocA dA ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyUnaryFail; framecalc using h2)

theorem fmpz_poly_scalar_divexact_fmpz_full_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyScalarDivexactFmpzFullSpec xs m Q X →
      Func.wp Γ fmpz_poly_scalar_divexact_fmpz.body xs m Q X :=
  Spec.impl_or (fmpz_poly_scalar_divexact_fmpz_wp Γ hSet hNeg hFit hAlloc hDivOom hNorm)
    (fmpz_poly_scalar_divexact_fmpz_cap_wp Γ hSet hNeg hFit hAlloc hDivOom hNorm)

/-- `fmpz_poly_primitive_part(ctx, res, p) -> {0, 1}` preserving `p`'s capacity & domain. -/
theorem fmpz_poly_primitive_part_cap_wp (Γ : Env)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentCapSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec) :
    ∀ xs m Q X, fmpzPolyPrimitivePartCapSpec xs m Q X →
      Func.wp Γ fmpz_poly_primitive_part.body xs m Q X := by
  rintro ⟨ctx, res, p, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, P, alloc, allocP, dRes, dP, R, hwf, harWf, hm, hQ⟩
  have hRd0 := fmpzPolyUnaryCapPre_reads
    (by framecalc using hm : (FmpzPolyUnaryCapPre st res p P alloc allocP dRes dP ⋆ _) m)
  rcases hRd0 with ⟨_, _, _, hnormP, _, hPle, hltP, _, _, hldLP, _, _⟩
  have hPNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_primitive_part, fmpz_poly_primitive_part_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLP, ?_⟩
  fbranch hl0 hlNz
  · have hP0 : P = [] := by
      have := congrArg BitVec.toNat hl0; rw [hPNat] at this
      exact List.eq_nil_of_length_eq_zero this
    have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
        FmpzPolyUnaryCapRest st res p P allocP dP)
      (fun _ => fmpzPolyUnaryCapPre_to_res)
      (by framecalc using hm : (FmpzPolyUnaryCapPre st res p P alloc allocP dRes dP ⋆ _) m)
    obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
      (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
    refine ⟨hst, ?_⟩
    exact (hQ 1#64 st ar alloc dRes (storeMem m i64 (res + 8#64) 0#64) (Or.inr rfl) hwf
      (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
      (by unfold FmpzPolyUnaryCapPost; rw [hP0] at hm1 ⊢
          rw [show zPolyPrimitivePart [] = [] from rfl]; framecalc using hm1)
  · have hPne : P ≠ [] := fun h => hlNz (by rw [h]; rfl)
    have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FlintArenaAt arena ar ⋆ FmpzPolyUnaryCapPre st res p P alloc allocP dRes dP ⋆ R) m := by
      unfold FlintPolyCtxPtrs at hm; framecalc using hm
    have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hctx)
    refine ⟨pool, hldPool, ?_⟩
    -- Branch once on `res = p` to frame `WithDom (FmpzPolyAtCap st p P _) _` cleanly for `content`
    have hCallCont : ∀ (K : BitVec 64 → Mem 64 → Prop),
        (∀ c st1 m1, st1.Wf → st.Extends st1 →
          (c = biOom ∨ BigInt.Denotes st1 c (zPolyContent P : Int)) →
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
           FlintArenaAt arena ar ⋆ FmpzPolyUnaryCapPre st1 res p P alloc allocP dRes dP ⋆ R) m1 →
          K c m1) →
        fmpzPolyContentCapSpec (pool, p, ()) m (fun (c, ()) m1 => K c m1) X := by
      intro K hK
      by_cases hEq : res = p
      · subst hEq
        unfold FmpzPolyUnaryCapPre at hctx; simp only [↓reduceIte] at hctx
        refine ⟨st, P, alloc, dRes,
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆ R,
          hwf, by framecalc using hctx, ?_⟩
        dsimp only; intro c st1 m1 hwf1 hExt1 hc hm1
        exact hK c st1 m1 hwf1 hExt1 hc
          (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm1)
      · unfold FmpzPolyUnaryCapPre at hctx; simp only [hEq, ↓reduceIte] at hctx
        refine ⟨st, P, allocP, dP,
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
          WithDom (FmpzPolySlotCap res alloc) dRes ⋆ R, hwf, by framecalc using hctx, ?_⟩
        dsimp only; intro c st1 m1 hwf1 hExt1 hc hm1
        exact hK c st1 m1 hwf1 hExt1 hc
          (by unfold FmpzPolyUnaryCapPre; simp only [hEq, ↓reduceIte]; framecalc using hm1)
    refine wp_call_spec hCont (hCallCont _ fun c st1 m1 hwf1 hExt1 hcRes hm1 => ?_)
    fbranch hc0 hcNz
    · have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
          FmpzPolyUnaryCapRest st1 res p P allocP dP)
        (fun _ => fmpzPolyUnaryCapPre_to_res)
        (by framecalc using hm1 : (FmpzPolyUnaryCapPre st1 res p P alloc allocP dRes dP ⋆ _) m1)
      exact (hQ 0#64 st1 ar alloc dRes m1 (Or.inl rfl) hwf1 hExt1 harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
        (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
        (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hmRes)
    · have hcDen : BigInt.Denotes st1 c (zPolyContent P : Int) := by
        rcases hcRes with h0 | hd
        · exact absurd h0 hcNz
        · exact hd
      have hRd1 := fmpzPolyUnaryCapPre_reads
        (by framecalc using hm1 : (FmpzPolyUnaryCapPre st1 res p P alloc allocP dRes dP ⋆ _) m1)
      rcases hRd1 with ⟨cP, hsP, _, _, hlenP, _, _, hdenP, hldCP, hldLP1, _, hallP⟩
      have hPpos : 0 < P.length := by cases P with | nil => exact absurd rfl hPne | cons _ _ => simp
      have hlastIdx : (BitVec.ofNat 64 P.length - 1#64).toNat = P.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPNat]; change 1 ≤ P.length; omega),
          hPNat]; rfl
      have hldLead : loadVal m1 i64 (cP + (BitVec.ofNat 64 P.length - 1#64) * 8#64) =
          some (hsP[P.length - 1]'(by omega)) := by
        rw [Ext.bv64_ptr_add_mul8, hlastIdx]; exact hallP (P.length - 1) (by omega)
      have hdLead : BigInt.Denotes st1 (hsP[P.length - 1]'(by omega)) (zPolyLead P) := by
        rw [zPolyLead_eq_getD hnormP hPne, list_getD_lt (by omega)]
        exact BigIntListDenotes.getElem hdenP (P.length - 1) (by omega) (by omega)
      let dVal : Int := if zPolyLead P < 0 then -(zPolyContent P : Int) else (zPolyContent P : Int)
      have ⟨hdValNz, hppEq⟩ := zPolyPrimitivePart_eq_ediv hnormP hPne
      fjoin_vars (inv := fun d m2 =>
        ∃ st2 : PoolState, st2.Wf ∧ st.Extends st2 ∧ BigInt.Denotes st2 d dVal ∧
          (FlintPolyCtxPtrs ctx pool arena st2 ar ⋆
           FmpzPolyUnaryCapPre st2 res p P alloc allocP dRes dP ⋆ R) m2)
      · rintro ⟨st2, hwf2, hExt02, hdDen, hm2⟩
        refine wp_call_spec hSdiv ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, st2, ar, P, dVal, alloc, allocP, dRes, dP, R,
          hwf2, harWf, hdDen, hm2, ?_⟩
        dsimp only; intro rc st3 ar3 alloc3 dRes3 m3 hrc hwf3 hExt23 har3 hExtAr hCons hNoRe
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        constructor
        · intro h1 _ _ hm3; wp_unfold
          exact (hQ rc st3 ar3 alloc3 dRes3 m3 hrc hwf3 hExt03 har3 hExtAr hCons hNoRe).1 h1
            (by rw [hppEq]; exact hm3)
        · intro h0 hm3; wp_unfold
          exact (hQ rc st3 ar3 alloc3 dRes3 m3 hrc hwf3 hExt03 har3 hExtAr hCons hNoRe).2 h0 hm3
      · wp_unfold
        refine ⟨cP, hldCP, BitVec.ofNat 64 P.length, hldLP1,
          hsP[P.length - 1]'(by omega), hldLead, ?_⟩
        refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, zPolyLead P, _, hwf1, hdLead, by framecalc using hm1, ?_⟩
        fbranch hnegLead hnnLead
        · have hltL : zPolyLead P < 0 := by
            by_cases h : zPolyLead P < 0
            · exact h
            · simp [h] at hnegLead
          refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, (zPolyContent P : Int), _, hwf1, hcDen, by framecalc using hm1, ?_⟩
          dsimp only; intro d st2 m2 hwf2 hExt12 hdRes hm2
          have hExt02 := PoolState.Extends.trans hExt1 hExt12
          have hm2Pre : (FmpzPolyUnaryCapPre st2 res p P alloc allocP dRes dP ⋆
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
               FlintArenaAt arena ar ⋆ R)) m2 := by
            have h0 : (FmpzPolyUnaryCapPre st1 res p P alloc allocP dRes dP ⋆
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
                 FlintArenaAt arena ar ⋆ R)) m2 := by framecalc using hm2
            unfold FmpzPolyUnaryCapPre at h0 ⊢
            by_cases he : res = p
            · simp only [he, ↓reduceIte] at h0 ⊢
              exact withDom_mono_pred (fun _ h => FmpzPolyAtCap.mono hExt12 h) h0
            · simp only [he, ↓reduceIte] at h0 ⊢
              have h1 := withDom_mono_pred (fun _ h => FmpzPolyAtCap.mono hExt12 h)
                (by framecalc using h0 : (WithDom (FmpzPolyAtCap st1 p P allocP) dP ⋆ _) m2)
              framecalc using h1
          fbranch hd0 hdNz
          · have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
                FmpzPolyUnaryCapRest st2 res p P allocP dP)
              (fun _ => fmpzPolyUnaryCapPre_to_res) hm2Pre
            exact (hQ 0#64 st2 ar alloc dRes m2 (Or.inl rfl) hwf2 hExt02 harWf
              (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
              (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
              (by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hmRes)
          · have hdD : BigInt.Denotes st2 d dVal := by
              rcases hdRes with h0 | hd
              · exact absurd h0 hdNz
              · simpa [dVal, hltL] using hd
            exact hJ d m2 ⟨st2, hwf2, hExt02, hdD,
              by unfold FlintPolyCtxPtrs; framecalc using hm2Pre⟩
        · have hnn : ¬ zPolyLead P < 0 := fun h => by simp [h] at hnnLead
          exact hJ c m1 ⟨st1, hwf1, hExt1, by simpa [dVal, hnn] using hcDen,
            by unfold FlintPolyCtxPtrs; framecalc using hm1⟩

theorem fmpz_poly_primitive_part_wp (Γ : Env)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentCapSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec) :
    ∀ xs m Q X, fmpzPolyPrimitivePartSpec xs m Q X →
      Func.wp Γ fmpz_poly_primitive_part.body xs m Q X := by
  rintro ⟨ctx, res, p, ⟨⟩⟩ m Q X ⟨st, ar, P, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hptrs⟩ := flintPolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocP, dP, hcap⟩ := fmpzPolyUnaryCapPre_of_unaryPre
    (by framecalc using hptrs : (FmpzPolyUnaryPre st res p P alloc dRes ⋆ _) m)
  refine fmpz_poly_primitive_part_cap_wp Γ hCont hIsNeg hNegOom hSdiv (ctx, res, p, ()) m Q X
    ⟨pool, arena, st, ar, P, alloc, allocP, dRes, dP, R, hwf, harWf, by framecalc using hcap, ?_⟩
  intro rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe
  constructor
  · intro h1 hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res p P)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapPost at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res p P allocP dP ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).1 h1
      (by unfold FmpzPolyUnaryPost; framecalc using h2)
  · intro h0 hm'
    have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res p P)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapFail at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res p P allocP dP ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyUnaryFail; framecalc using h2)

theorem fmpz_poly_primitive_part_full_wp (Γ : Env)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentCapSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec) :
    ∀ xs m Q X, fmpzPolyPrimitivePartFullSpec xs m Q X →
      Func.wp Γ fmpz_poly_primitive_part.body xs m Q X :=
  Spec.impl_or (fmpz_poly_primitive_part_wp Γ hCont hIsNeg hNegOom hSdiv)
    (fmpz_poly_primitive_part_cap_wp Γ hCont hIsNeg hNegOom hSdiv)

/-- `fmpz_poly_derivative(ctx, res, p) -> {0, 1}`: capacity/domain-preserving formal derivative. -/
theorem fmpz_poly_derivative_cap_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X,
      ((fun (ctxPtr, resPtr, pPtr, ()) m Q _ =>
        ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzPoly)
          (alloc allocP : Nat) (dRes dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
          st.Wf ∧ ar.Wf ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
           FmpzPolyUnaryCapPre st resPtr pPtr P alloc allocP dRes dP ⋆ R) m ∧
          ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
            (dRes' : BitVec 64 → Prop) (m' : Mem 64),
            (rc = 0#64 ∨ rc = 1#64) →
            st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
            (P.length - 1 ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
            (rc = 1#64 →
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
               FmpzPolyUnaryCapPost st' resPtr pPtr P (zPolyDeriv P)
                 alloc' allocP dRes' dP ⋆ R) m' → Q (1#64, ()) m') ∧
            (rc = 0#64 →
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
               FmpzPolyUnaryCapFail st' resPtr pPtr P
                 alloc' allocP dRes' dP ⋆ R) m' → Q (0#64, ()) m')) :
        Spec [i64, i64, i64] [i64]) xs m Q X →
      Func.wp Γ fmpz_poly_derivative.body xs m Q X := by
  rintro ⟨ctx, res, p, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, P, alloc, allocP, dRes, dP, R, hwf, harWf, hmCap, hQ⟩
  have hRd0 := fmpzPolyUnaryCapPre_reads
    (by framecalc using hmCap : (FmpzPolyUnaryCapPre st res p P alloc allocP dRes dP ⋆ _) m)
  rcases hRd0 with ⟨_, _, _, _, _, hPle, hltP, _, _, hldLP, _, _⟩
  have hPNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_derivative, fmpz_poly_derivative_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLP, ?_⟩
  fbranch hle1 hgt1
  · have hP1 : P.length ≤ 1 := by
      rw [hPNat, show (1 : BitVec 64).toNat = 1 from rfl] at hle1; exact hle1
    have hd0 : zPolyDeriv P = [] := by
      cases P with
      | nil => rfl
      | cons _ tl => cases tl with | nil => rfl | cons _ _ => simp at hP1
    have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
        FmpzPolyUnaryCapRest st res p P allocP dP)
      (fun _ => fmpzPolyUnaryCapPre_to_res)
      (by framecalc using hmCap : (FmpzPolyUnaryCapPre st res p P alloc allocP dRes dP ⋆ _) m)
    obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
      (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
    refine ⟨hst, ?_⟩
    exact (hQ 1#64 st ar alloc dRes _ (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
      (by unfold FmpzPolyUnaryCapPost; rw [hd0]; framecalc using hm1)
  · have hP2 : 2 ≤ P.length := by
      rw [hPNat, show (1 : BitVec 64).toNat = 1 from rfl] at hgt1; omega
    cases hPcons : P with
    | nil => simp [hPcons] at hP2
    | cons p0 pTail =>
      have hTailLen : pTail.length = P.length - 1 := by simp [hPcons]
      have houtNat : (BitVec.ofNat 64 P.length - 1#64).toNat = P.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPNat]; change 1 ≤ P.length; omega),
          hPNat]; rfl
      have hctx := flintPolyCtxPtrs_unpack
        (by framecalc using hmCap : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
      obtain ⟨n0, ws0, hsP, hws0Len, _, hlenP, hdenP, hAlias0, hbuf0⟩ :=
        fmpzPolyUnaryCapPre_to_buf (by framecalc using hctx :
          (FmpzPolyUnaryCapPre st res p P alloc allocP dRes dP ⋆ _) m)
      have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
        loadVal_cell64 (by framecalc using hbuf0)
      refine ⟨BitVec.ofNat 64 P.length, hldLP, arena, hldAr, ?_⟩
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, n0, ws0, dRes,
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        FmpzPolyUnaryCapRest st res p P allocP dP ⋆ R, harWf, by framecalc using hbuf0, ?_⟩
      dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExtAr hCons hNoRe
      constructor
      · intro hrc1 _ hgeOut htake0 hm1
        subst hrc1
        fbranch hrc0 hrcNz
        · exact absurd hrc0 (by decide)
        · rw [show (1 : BitVec 64) = 1#64 from rfl, houtNat] at hgeOut
          have hnoR : P.length - 1 ≤ alloc → ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc :=
            fun h => by
              obtain ⟨ha, hd, hw⟩ := hNoRe (by
                rw [show (1 : BitVec 64) = 1#64 from rfl, houtNat, hws0Len]; exact h)
              exact ⟨ha, hd, by rw [hw, hws0Len]⟩
          obtain ⟨cR1, hn0le, hlt1, hdNew, hflat1⟩ := fmpzPolyBufAt_withDom_unpack
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws1) dNew ⋆ _) m1)
          have hldPool : loadVal m1 i64 ctx = some pool :=
            loadVal_cell64 (by framecalc using hflat1)
          refine ⟨pool, hldPool, ?_⟩
          dsimp only
          let csDer := zPolyDerivAux 1 pTail
          have hcsLen : csDer.length = P.length - 1 := by
            rw [zPolyDerivAux_length, hTailLen]
          refine wp_loop_vars1 (fun i => P.length - i.toNat)
            (fun i ml =>
              ∃ (stl : PoolState) (wsL : List (BitVec 64)) (hwsLLen : wsL.length = ws1.length),
                stl.Wf ∧ st.Extends stl ∧ 1 ≤ i.toNat ∧ i.toNat ≤ P.length ∧
                BigIntListDenotes stl (wsL.take (i.toNat - 1)) (csDer.take (i.toNat - 1)) ∧
                (∀ (heq : res = p) (k : Nat) (hk : k < P.length), i.toNat ≤ k →
                  wsL[k]'(by have := (hAlias0 heq).1; omega) = hsP[k]'(by omega)) ∧
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                 FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆
                 cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆
                 FmpzPolyUnaryCapRest stl res p P allocP dP ⋆ R) ml) ?_ ?_
          · rintro J i ml hBack ⟨stl, wsL, hwsLLen, hwfL, hExtL, hi1le, hile, hdenL, hAlL, hml⟩
            dsimp only [Blocks.get_here]
            have hldLenL : loadVal ml i64 (p + 8#64) = some (BitVec.ofNat 64 P.length) := by
              by_cases he : res = p
              · subst he
                have hn0Eq : n0 = P.length := (hAlias0 rfl).1
                rw [hn0Eq] at hml; exact loadVal_cell64 (by framecalc using hml)
              · have h0 := pull_sep9_8 hml
                unfold FmpzPolyUnaryCapRest at h0; simp only [he, ↓reduceIte] at h0
                rcases fmpzPolyAtCap_reads (withDom_elim h0) with
                  ⟨_, _, _, _, _, _, _, _, _, hldL, _, _⟩
                exact hldL
            wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLenL, ?_⟩
            fbranch hilt hige
            · rw [hPNat] at hilt
              have hLoadP : ∃ cP hPi : BitVec 64,
                  loadVal ml i64 p = some cP ∧ loadVal ml i64 (cP + i * 8#64) = some hPi ∧
                  BigInt.Denotes stl hPi (P[i.toNat]'hilt) := by
                by_cases he : res = p
                · subst he
                  have hPleW : P.length ≤ wsL.length := by have := (hAlias0 rfl).1; omega
                  refine ⟨cR1, wsL[i.toNat]'(by omega), loadVal_cell64 (by framecalc using hml),
                    array64_load_idx (by omega) (by framecalc using hml), ?_⟩
                  rw [hAlL rfl i.toNat hilt (Nat.le_refl _)]
                  exact BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hdenP) i.toNat
                    (by omega) hilt
                · have h0 := pull_sep9_8 hml
                  unfold FmpzPolyUnaryCapRest at h0; simp only [he, ↓reduceIte] at h0
                  rcases fmpzPolyAtCap_reads (withDom_elim h0) with
                    ⟨cP, hs', _, _, hlen', _, _, hden', h0p, _, _, hall⟩
                  refine ⟨cP, hs'[i.toNat]'(by omega), h0p, ?_,
                    BigIntListDenotes.getElem hden' i.toNat (by omega) hilt⟩
                  rw [Ext.bv64_ptr_add_mul8]; exact hall i.toNat (by omega)
              obtain ⟨cP, hPi, hldCP, hldPi, hdPi⟩ := hLoadP
              have hiSub : (i - 1#64).toNat = i.toNat - 1 := by
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ i.toNat; omega)]; rfl
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hderElem :
                  csDer[i.toNat - 1]'(by omega) = (i.toNat : Int) * P[i.toNat]'hilt := by
                dsimp only [csDer]
                rw [zPolyDerivAux_getElem 1 pTail (i.toNat - 1) (by omega)]
                have hidx : 1 + (i.toNat - 1) = i.toNat := by omega
                rw [hidx, list_cons_getElem_pred hPcons (by omega) hilt]
              refine ⟨cP, hldCP, hPi, hldPi, ?_⟩
              refine wp_join0 (fun mNext =>
                ∃ (stN : PoolState) (wsN : List (BitVec 64)) (hwsNLen : wsN.length = ws1.length),
                  stN.Wf ∧ st.Extends stN ∧
                  BigIntListDenotes stN (wsN.take i.toNat) (csDer.take i.toNat) ∧
                  (∀ (heq : res = p) (k : Nat) (hk : k < P.length), i.toNat + 1 ≤ k →
                    wsN[k]'(by have := (hAlias0 heq).1; omega) = hsP[k]'(by omega)) ∧
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stN ⋆
                   FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆
                   cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆
                   cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsN ⋆
                   FmpzPolyUnaryCapRest stN res p P allocP dP ⋆ R) mNext) ?_ ?_
              · rintro J mNext ⟨stN, wsN, hwsNLen, hwfN, hExtN, hdenN, hAlN, hmN⟩
                dsimp only [Blocks.get_here]; wp_unfold
                refine hBack (i + 1#64) mNext (by omega) ⟨stN, wsN, hwsNLen, hwfN, hExtN, by omega,
                  by omega, by rw [hi1]; simpa using hdenN,
                  fun heq k hk hki => hAlN heq k hk (by rw [hi1] at hki; exact hki), hmN⟩
              · intro J hJ; fbranch hci0 hciNz
                · have hcZero : P[i.toNat]'hilt = 0 := (BigInt.Denotes.eq_one_iff hdPi).mp hci0
                  have hldCR : loadVal ml i64 res = some cR1 :=
                    loadVal_cell64 (by framecalc using hml)
                  obtain ⟨hstOk, hm2⟩ := array64_store_idx (i := i - 1#64) (v := 1#64)
                    (by rw [hiSub]; omega) (by framecalc using hml : (array64 cR1 wsL ⋆ _) ml)
                  refine ⟨cR1, hldCR, hstOk, ?_⟩
                  dsimp only [Arg.val, lift2]
                  refine hJ _ ⟨stl, wsL.set (i.toNat - 1) 1#64, by simp [hwsLLen], hwfL, hExtL,
                    ?_, ?_, by rw [← hiSub]; framecalc using hm2⟩
                  · rw [show (wsL.set (i.toNat - 1) 1#64).take i.toNat =
                        (wsL.set (i.toNat - 1) 1#64).take ((i.toNat - 1) + 1) by congr 1; omega,
                      show csDer.take i.toNat = csDer.take ((i.toNat - 1) + 1) by congr 1; omega,
                      list_take_set_prefix (by omega),
                      List.take_succ_eq_append_getElem (by omega)]
                    exact BigIntListDenotes.append hdenL
                      ⟨by rw [hderElem, hcZero, Int.mul_zero]; exact BigInt.Denotes.zero stl,
                        trivial⟩
                  · intro heq k hk hki
                    rw [List.getElem_set_ne (by omega : i.toNat - 1 ≠ k)]
                    exact hAlL heq k hk (by omega)
                · refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
                  refine ⟨stl, _, hwfL, by framecalc using hml, ?_⟩
                  dsimp only; intro ih st2 m2 hwf2 hExtL2 hihRes hm2
                  have hExt02 := PoolState.Extends.trans hExtL hExtL2
                  have hm2' := sep_mono (P' := FmpzPolyUnaryCapRest st2 res p P allocP dP)
                    (fun _ => FmpzPolyUnaryCapRest.mono hExtL2)
                    (by framecalc using hm2 : (FmpzPolyUnaryCapRest stl res p P allocP dP ⋆ _) m2)
                  fbranch hih0 hihNz
                  · have hpackFail := fmpzPolySlotCap_withDom_pack (p := res) (cPtr := cR1)
                      (n := n0) (alloc := ws1.length) (ws := wsL) (D := dNew) (m := m2) hn0le
                      hwsLLen hlt1 hdNew (by framecalc using hm2')
                    have hctx2 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                      (arenaPtr := arena) (st := st2) (ar := ar1)
                      (by framecalc using hpackFail : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                        BiPool.At pool st2 ⋆ FlintArenaAt arena ar1 ⋆ _) m2)
                    exact (hQ 0#64 st2 ar1 ws1.length dNew m2 (Or.inl rfl) hwf2 hExt02 har1 hExtAr
                      hCons hnoR).2 rfl (by unfold FmpzPolyUnaryCapFail; framecalc using hctx2)
                  · have hihDen : BigInt.Denotes st2 ih (i.toNat : Int) := by
                      rcases hihRes with h0 | hd
                      · exact absurd h0 hihNz
                      · rwa [BitVec.toInt_eq_toNat_of_lt (by omega)] at hd
                    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨st2, P[i.toNat]'hilt, (i.toNat : Int), _, hwf2,
                      BigInt.Denotes.mono hExtL2 hdPi, hihDen, by framecalc using hm2', ?_⟩
                    dsimp only; intro prod st3 m3 hwf3 hExt23 hprodRes hm3
                    have hExt03 := PoolState.Extends.trans hExt02 hExt23
                    have hm3' := sep_mono (P' := FmpzPolyUnaryCapRest st3 res p P allocP dP)
                      (fun _ => FmpzPolyUnaryCapRest.mono hExt23)
                      (by framecalc using hm3 : (FmpzPolyUnaryCapRest st2 res p P allocP dP ⋆ _) m3)
                    fbranch hp0 hpNz
                    · have hpackFail := fmpzPolySlotCap_withDom_pack (p := res) (cPtr := cR1)
                        (n := n0) (alloc := ws1.length) (ws := wsL) (D := dNew) (m := m3) hn0le
                        hwsLLen hlt1 hdNew (by framecalc using hm3')
                      have hctx3 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                        (arenaPtr := arena) (st := st3) (ar := ar1)
                        (by framecalc using hpackFail :
                          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                            BiPool.At pool st3 ⋆ FlintArenaAt arena ar1 ⋆ _) m3)
                      exact (hQ 0#64 st3 ar1 ws1.length dNew m3 (Or.inl rfl) hwf3 hExt03 har1 hExtAr
                        hCons hnoR).2 rfl (by unfold FmpzPolyUnaryCapFail; framecalc using hctx3)
                    · have hpDen : BigInt.Denotes st3 prod ((i.toNat : Int) * P[i.toNat]'hilt) := by
                        rcases hprodRes with h0 | hd
                        · exact absurd h0 hpNz
                        · rwa [Int.mul_comm] at hd
                      have hldCR : loadVal m3 i64 res = some cR1 :=
                        loadVal_cell64 (by framecalc using hm3')
                      obtain ⟨hstOk, hm4⟩ := array64_store_idx (i := i - 1#64) (v := prod)
                        (by rw [hiSub]; omega) (by framecalc using hm3' : (array64 cR1 wsL ⋆ _) m3)
                      refine ⟨cR1, hldCR, hstOk, ?_⟩
                      dsimp only [Arg.val, lift2]
                      refine hJ _ ⟨st3, wsL.set (i.toNat - 1) prod, by simp [hwsLLen], hwf3, hExt03,
                        ?_, ?_, by rw [← hiSub]; framecalc using hm4⟩
                      · rw [show (wsL.set (i.toNat - 1) prod).take i.toNat =
                            (wsL.set (i.toNat - 1) prod).take ((i.toNat - 1) + 1) by
                              congr 1; omega,
                          show csDer.take i.toNat = csDer.take ((i.toNat - 1) + 1) by
                            congr 1; omega,
                          list_take_set_prefix (by omega),
                          List.take_succ_eq_append_getElem (by omega)]
                        exact BigIntListDenotes.append
                          (BigIntListDenotes.mono (PoolState.Extends.trans hExtL2 hExt23) hdenL)
                          ⟨by rw [hderElem]; exact hpDen, trivial⟩
                      · intro heq k hk hki
                        rw [List.getElem_set_ne (by omega : i.toNat - 1 ≠ k)]
                        exact hAlL heq k hk (by omega)
            · rw [hPNat] at hige
              have hiEq : i.toNat = P.length := by omega
              rw [hiEq, List.take_of_length_le (l := csDer) (by omega)] at hdenL
              obtain ⟨hstLen, hm1⟩ := store_cell64 (BitVec.ofNat 64 P.length - 1#64)
                (by framecalc using hml : (cell64 (res + 8#64) (BitVec.ofNat 64 n0) ⋆ _) ml)
              have hsplit : wsL = wsL.take csDer.length ++ wsL.drop csDer.length :=
                (List.take_append_drop csDer.length wsL).symm
              have houtBv : BitVec.ofNat 64 P.length - 1#64 = BitVec.ofNat 64 csDer.length :=
                BitVec.eq_of_toNat_eq (by rw [houtNat, hcsLen, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega)])
              have hraw : (WithDom (FmpzPolyRawAtCap stl res csDer ws1.length) dNew ⋆
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                   FlintArenaAt arena ar1 ⋆ FmpzPolyUnaryCapRest stl res p P allocP dP ⋆ R))
                  (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 P.length - 1#64)) :=
                fmpzPolyRawAtCap_withDom_pack (cPtr := cR1) (hs := wsL.take csDer.length)
                  (tail := wsL.drop csDer.length) (by simp [hcsLen, hwsLLen]; omega)
                  (by simp [hwsLLen]; omega) hlt1 (by rw [hcsLen]; exact hdenL) hdNew
                  (by rw [← hsplit, ← houtBv]; framecalc using hm1)
              refine ⟨hstLen, ?_⟩
              refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
              refine ⟨stl, csDer, ws1.length, dNew, _, hwfL, hraw, ?_⟩
              dsimp only; intro mEnd hmEnd; wp_unfold
              have hctxE := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := stl) (ar := ar1)
                (by framecalc using hmEnd : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                  BiPool.At pool stl ⋆ FlintArenaAt arena ar1 ⋆ _) mEnd)
              have hderEq : zPolyNormalise csDer = zPolyDeriv P := by
                rw [hPcons]; rfl
              rw [hderEq] at hctxE
              exact (hQ 1#64 stl ar1 ws1.length dNew mEnd (Or.inr rfl) hwfL hExtL har1 hExtAr hCons
                hnoR).1 rfl (by unfold FmpzPolyUnaryCapPost; framecalc using hctxE)
          · intro J hJ; wp_unfold
            refine hJ 1#64 m1 ⟨st, ws1, rfl, hwf, PoolState.Extends.refl st,
              by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
              by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
              by simp [BigIntListDenotes], ?_, by framecalc using hflat1⟩
            intro heq k hk _
            obtain ⟨hn0Eq, htk0⟩ := hAlias0 heq
            have htk : ws1.take P.length = hsP := by rw [← hn0Eq, htake0, htk0]
            have h1 : (ws1.take P.length)[k]'(by simp; omega) = hsP[k]'(by omega) := by simp [htk]
            simpa [List.getElem_take] using h1
      · intro hrc0 h1 h2 hm1
        subst hrc0; subst ar1; subst dNew
        fbranch hrc0' hrcNz
        · have hsp := withDom_mono_pred (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆ _) m1)
          rw [hws0Len] at hsp
          have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := st) (ar := ar)
            (by framecalc using hsp : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
              BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ _) m1)
          exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
            (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
            (by unfold FmpzPolyUnaryCapFail; framecalc using hctx1)
        · exact absurd rfl hrcNz

/-- `fmpz_poly_derivative(ctx, res, p) -> {0, 1}`: aliasing-safe formal derivative. -/
theorem fmpz_poly_derivative_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, fmpzPolyDerivativeSpec xs m Q X →
      Func.wp Γ fmpz_poly_derivative.body xs m Q X := by
  rintro ⟨ctx, res, p, ⟨⟩⟩ m Q X ⟨st, ar, P, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨allocP, dP, hcap⟩ := fmpzPolyUnaryCapPre_of_unaryPre
    (by framecalc using hm : (FmpzPolyUnaryPre st res p P alloc dRes ⋆ _) m)
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack
    (by framecalc using hcap : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hptrs := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := ar) (m := m) (by framecalc using hctx)
  refine fmpz_poly_derivative_cap_wp Γ hFit hFromOom hMulOom hNorm (ctx, res, p, ()) m Q X
    ⟨pool, arena, st, ar, P, alloc, allocP, dRes, dP, R, hwf, harWf, by framecalc using hptrs,
      fun rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe =>
        ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res p P)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapPost at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res p P allocP dP ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).1 h1
      (by unfold FmpzPolyUnaryPost; framecalc using h2)
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyUnaryRest st' res p P)
      (fun _ => fmpzPolyUnaryCapRest_to_unaryRest)
      (by unfold FmpzPolyUnaryCapFail at h1'; framecalc using h1' :
        (FmpzPolyUnaryCapRest st' res p P allocP dP ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyUnaryFail; framecalc using h2)

end

end LeanQbe.T.Examples.Flint.Proofs
