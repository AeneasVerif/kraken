/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySortHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly`: Multiplication WP Proof (`26`)

Weakest-precondition proof (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `26` `fmpz_mpoly_mul` — dual-mode (disjoint ∨ aliasing-safe `BinCap`) sparse product +
  `fmpz_mpoly_sort_combine` producing exact `mpolyMul A B`.
Also exports reusable `fmpzMpolySlotCapNv_zero_reset` (for `divexact`, `divrem_ideal_monic`,
and `fmpz_mpoly_q_*` zero fast paths) and `fmpzMpolyBinCapPre_focus_expAdd_ab`.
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
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Reusable Zero-Fast-Path & `BinCap` Exponent-Addition Helpers -/

/-- Reusable helper for the C0 zero-reset sequence:
`if (p->nvars != nv) { p->nvars = nv; p->alloc = 0ULL; } p->length = 0ULL;`
preserving `ar.Conserves` by retiring old buffers when `nvOld ≠ nvNew`. -/
theorem fmpzMpolySlotCapNv_zero_reset {arena p : BitVec 64} {ar : ArenaState}
    {nvOld nvNew alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfAr : ar.Wf) (hnvNewLt : nvNew < 2 ^ 64)
    (hm : (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv p nvOld alloc) dP ⋆ R) m) :
    nvOld < 2 ^ 64 ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nvOld) ∧
    (nvOld = nvNew →
      storeOk m i64 (p + 16#64) ∧
      ∀ st : PoolState,
        (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st p (mpolyZero nvNew) alloc) dP ⋆ R)
          (storeMem m i64 (p + 16#64) 0#64)) ∧
    (nvOld ≠ nvNew →
      let m1 := storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nvNew)
      let m2 := storeMem m1 i64 (p + 24#64) 0#64
      storeOk m i64 (p + 32#64) ∧ storeOk m1 i64 (p + 24#64) ∧ storeOk m2 i64 (p + 16#64) ∧
      ∃ (ar' : ArenaState) (dP' : BitVec 64 → Prop),
        ar'.Wf ∧ ar.Extends ar' ∧ ar.Conserves ar' dP dP' ∧
        ∀ st : PoolState,
          (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolyAtCap st p (mpolyZero nvNew) 0) dP' ⋆ R)
            (storeMem m2 i64 (p + 16#64) 0#64)) := by
  have hBuf : ∃ n0 cs0 es0, cs0.length = alloc ∧
      (WithDom (FmpzMpolyBufAt p nvOld n0 cs0 es0) dP ⋆ (FlintArenaAt arena ar ⋆ R)) m := by
    rcases sep_iff.mp (by framecalc using hm :
        (WithDom (FmpzMpolySlotCapNv p nvOld alloc) dP ⋆ (FlintArenaAt arena ar ⋆ R)) m)
      with ⟨m1, m2, hu, hd, ⟨⟨n0, cs0, es0, hlen0, hb0⟩, hd0⟩, h2⟩
    exact ⟨n0, cs0, es0, hlen0, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hb0, hd0⟩, h2⟩⟩
  obtain ⟨n0, cs0, es0, hcs0Len, hmBuf⟩ := hBuf
  obtain ⟨c0, e0, _, hcs0Lt, hnvOldLt, hes0Len, hes0BytesLt, hD0, hflat⟩ :=
    fmpzMpolyBufAt_withDom_unpack hmBuf
  refine ⟨hnvOldLt, loadVal_cell64 (by framecalc using hflat), fun hEq => ?_, fun _ => ?_⟩
  · subst hEq
    obtain ⟨hstL, hmL⟩ := store_cell64 (m := m) 0#64
      (by framecalc using hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 n0) ⋆ _) m)
    refine ⟨hstL, fun st => ?_⟩
    have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyZero nvOld) alloc) dP ⋆
        (FlintArenaAt arena ar ⋆ R)) (storeMem m i64 (p + 16#64) 0#64) :=
      fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := c0) (ePtr := e0)
        (hs := []) (cTail := cs0) (eTail := es0)
        ⟨(fun _ h => by cases h), trivial⟩ (fun _ h => by cases h) hnvOldLt rfl
        (by simp [hcs0Len]) (by omega) (by rw [hes0Len, hcs0Len]; rfl) trivial
        (by intro k; rw [hD0 k, hcs0Len, hes0Len, hcs0Len]; rfl)
        (by simp only [mpolyZero, List.length_nil, List.nil_append, mpolyEncodeExps_nil];
            rw [← hcs0Len]; framecalc using hmL)
    framecalc using hpack
  · obtain ⟨hs0, hm1⟩ := store_cell64 (m := m) (BitVec.ofNat 64 nvNew)
      (by framecalc using hflat : (cell64 (p + 32#64) (BitVec.ofNat 64 nvOld) ⋆ _) m)
    obtain ⟨hs1, hm2⟩ := store_cell64
      (m := storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nvNew)) 0#64
      (by framecalc using hm1 : (cell64 (p + 24#64) (BitVec.ofNat 64 cs0.length) ⋆ _) _)
    let m2 := storeMem (storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nvNew))
      i64 (p + 24#64) 0#64
    obtain ⟨hs2, hm3⟩ := store_cell64 (m := m2) 0#64
      (by dsimp only [m2]; framecalc using hm2 :
        (cell64 (p + 16#64) (BitVec.ofNat 64 n0) ⋆ _) m2)
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    have hm3' : (FlintArenaAt arena ar ⋆ array64 c0 cs0 ⋆ array (t := i32) e0 es0 ⋆
        cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆ cell64 (p + 16#64) 0#64 ⋆
        cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nvNew) ⋆ R) m3 := by
      dsimp only [m3]; framecalc using hm3
    have hAbs1 := arena_absorb_array64 (by omega : 8 * cs0.length ≤ 2 ^ 64)
      (by framecalc using hm3' : (FlintArenaAt arena ar ⋆ array64 c0 cs0 ⋆ _) m3)
    have hAbs2 := arena_absorb_array32 (Nat.le_of_lt hes0BytesLt)
      (by framecalc using hAbs1 : (FlintArenaAt arena _ ⋆ array (t := i32) e0 es0 ⋆ _) m3)
    let ar' := (ar.retire (inRange c0 (8 * cs0.length))).retire (inRange e0 (4 * es0.length))
    let dP' : BitVec 64 → Prop := inRange p 40
    have hcons : ar.Conserves ar' dP dP' := by
      intro k; have hd := hD0 k
      dsimp only [ar', dP', ArenaState.retire, ArenaState.Delta]
      simp only [Nat.sub_self, inRange_zero]; grind
    refine ⟨hs0, hs1, hs2, ar', dP',
      ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr),
      ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _),
      hcons, fun st => ?_⟩
    have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyZero nvNew) 0) dP' ⋆
        (FlintArenaAt arena ar' ⋆ R)) m3 :=
      fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := c0) (ePtr := e0)
        (hs := []) (cTail := []) (eTail := [])
        ⟨(fun _ h => by cases h), trivial⟩ (fun _ h => by cases h) hnvNewLt rfl
        (by simp) (by decide) (by simp) trivial
        (fun k => by simp [dP', inRange_zero])
        (by simp only [mpolyZero, List.length_nil, List.nil_append, mpolyEncodeExps_nil,
              array64_nil]; rw [array_nil]; framecalc using hAbs2)
    dsimp only [m3, m2] at hpack; framecalc using hpack

private theorem mpolyExpAdd_u32_of_map {a b : List (BitVec 32)}
    (hab : a.length = b.length)
    (hfit : ∀ k (hk : k < a.length), (a[k]'hk).toNat + (b[k]'(by omega)).toNat < 2 ^ 32) :
    ∀ x ∈ mpolyExpAdd (a.map BitVec.toNat) (b.map BitVec.toNat), x < 2 ^ 32 := by
  induction a generalizing b with
  | nil => intro x hx; cases b <;> simp [mpolyExpAdd] at hx
  | cons a0 ar ih =>
    cases b with
    | nil => simp at hab
    | cons b0 br =>
      simp only [List.map_cons, mpolyExpAdd, List.mem_cons]
      intro x hx
      rcases hx with rfl | hrest
      · exact hfit 0 (Nat.zero_lt_succ _)
      · exact ih (by simpa using hab)
          (fun k hk => hfit (k + 1) (Nat.succ_lt_succ hk)) x hrest

/-- Focus `mpoly_exp_add(eT + out * nv, eA + ia * nv, eB + ib * nv, nv)` across all 5 aliasing
modes of `FmpzMpolyBinCapPre`. -/
theorem fmpzMpolyBinCapPre_focus_expAdd_ab {st : PoolState}
    {resPtr aPtr bPtr eT eA eB : BitVec 64} {A B : FmpzMpoly}
    {allocRes allocA allocB capT : Nat} {dRes dA dB : BitVec 64 → Prop}
    {esT : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {out ia ib : BitVec 64}
    {Q : Post [i64]} {X : XPost}
    (hnvEq : A.nvars = B.nvars) (hnvPos : 0 < A.nvars)
    (hout : out.toNat < capT) (hia : ia.toNat < A.terms.length) (hib : ib.toNat < B.terms.length)
    (hesTLen : esT.length = capT * A.nvars) (hesTBytesLt : 4 * (capT * A.nvars) < 2 ^ 64)
    (heALd : loadVal m i64 (aPtr + 8#64) = some eA)
    (heBLd : loadVal m i64 (bPtr + 8#64) = some eB)
    (hm : (array (t := i32) eT esT ⋆
      FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m)
    (hContOk : ∀ (ds' : List (BitVec 32)) (m' : Mem 64),
      ds'.length = A.nvars →
      (∀ x ∈ mpolyExpAdd (A.terms[ia.toNat]'hia).exp (B.terms[ib.toNat]'hib).exp, x < 2 ^ 32) →
      ds' = (mpolyExpAdd (A.terms[ia.toNat]'hia).exp (B.terms[ib.toNat]'hib).exp).map
        (BitVec.ofNat 32) →
      (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
         esT.drop ((out.toNat + 1) * A.nvars)) ⋆
       FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' →
        Q (1#64, ()) m')
    (hContFail : ∀ (esT' : List (BitVec 32)) (m' : Mem 64),
      esT'.length = capT * A.nvars →
      (array (t := i32) eT esT' ⋆
       FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' →
        Q (0#64, ()) m') :
    mpolyExpAddSpec
      (eT + out * BitVec.ofNat 64 A.nvars * (4 : BitVec 64),
       eA + ia * BitVec.ofNat 64 A.nvars * (4 : BitVec 64),
       eB + ib * BitVec.ofNat 64 A.nvars * (4 : BitVec 64),
       BitVec.ofNat 64 A.nvars, ()) m Q X := by
  have hsumO : out.toNat * A.nvars + A.nvars = (out.toNat + 1) * A.nvars := by
    rw [Nat.add_mul, Nat.one_mul]
  have hbO : (out.toNat + 1) * A.nvars ≤ capT * A.nvars := Nat.mul_le_mul_right A.nvars hout
  have hrepack : ∀ (ds' : List (BitVec 32)) (m' : Mem 64) (F' : Mem 64 → Prop),
      ds'.length = A.nvars →
      (array (t := i32) eT (esT.take (out.toNat * A.nvars)) ⋆
       array (t := i32) (eT + BitVec.ofNat 64 (4 * (out.toNat * A.nvars))) ds' ⋆
       array (t := i32) (eT + BitVec.ofNat 64 (4 * ((out.toNat + 1) * A.nvars)))
         (esT.drop ((out.toNat + 1) * A.nvars)) ⋆ F') m' →
      (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
         esT.drop ((out.toNat + 1) * A.nvars)) ⋆ F') m' := by
    intro ds' m' F' hdsL hm'
    have hEq := array32_slice_repack (a := eT) (xs := esT) (off := out.toNat * A.nvars)
      (len := A.nvars) (ys := ds') (by rw [hesTLen]; omega) hdsL
    rw [hsumO] at hEq; rw [← hEq]; framecalc using hm'
  have hlenNew : ∀ ds' : List (BitVec 32), ds'.length = A.nvars →
      (esT.take (out.toNat * A.nvars) ++ ds' ++
       esT.drop ((out.toNat + 1) * A.nvars)).length = capT * A.nvars := by
    intro ds' hdsL
    rw [List.length_append, List.length_append, List.length_take_of_le (by omega), hdsL,
      List.length_drop, hesTLen]; omega
  rcases fmpzMpolyBinCapPre_view_ab (by framecalc using hm :
      (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
       (array (t := i32) eT esT ⋆ R)) m) with
      ⟨hab, hAB, alA, dA', F, hA, hRestA⟩ | ⟨_, alA, alB, dA', dB', F, hABm, hRestAB⟩
  · subst hab; subst hAB
    have hA' : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆
        (array (t := i32) eT esT ⋆ F ⋆ R)) m := by framecalc using hA
    obtain ⟨cA', eA', hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, hltA, hetA,
        hesABytesLt, hdenA, hDA', hflat⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hA')
    have hcanA : mpolyIsCanonical A := by
      rcases sep_iff.mp hA' with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have heAEq : eA = eA' :=
      Option.some.inj (heALd.symm.trans (loadVal_cell64 (by framecalc using hflat)))
    have heBEq : eB = eA' :=
      Option.some.inj (heBLd.symm.trans (loadVal_cell64 (by framecalc using hflat)))
    rw [heAEq, heBEq]
    have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
    have heLen : (mpolyEncodeExps A.terms ++ eTailA).length = alA * A.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA, ← hlenA, ← Nat.add_mul, halA]
    have hsumA : ia.toNat * A.nvars + A.nvars = (ia.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hsumB : ib.toNat * A.nvars + A.nvars = (ib.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hbA : (ia.toNat + 1) * A.nvars ≤ alA * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
    have hbB : (ib.toNat + 1) * A.nvars ≤ alA * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
    have hptrO : eT + out * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eT + BitVec.ofNat 64 (4 * (out.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : out.toNat * A.nvars < 2 ^ 64),
          Nat.mul_comm]
    have hptrA : eA' + ia * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eA' + BitVec.ofNat 64 (4 * (ia.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ia.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
    have hptrB : eA' + ib * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eA' + BitVec.ofNat 64 (4 * (ib.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ib.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
    have hdecA : (((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars).map
        BitVec.toNat = (A.terms[ia.toNat]'hia).exp := by
      rw [mpolyEncodeExps_row hlenEA ia.toNat hia];
      exact bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hia))
    have hdecB : (((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars).map
        BitVec.toNat = (A.terms[ib.toNat]'hib).exp := by
      rw [mpolyEncodeExps_row hlenEA ib.toNat hib];
      exact bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hib))
    have hFocT := array32_slice_focus (a := eT) (xs := esT) (off := out.toNat * A.nvars)
      (len := A.nvars) (by rw [hesTLen]; omega)
    rw [hsumO] at hFocT
    have hPackBack : ∀ (esT' : List (BitVec 32)) (m' : Mem 64),
        (array (t := i32) eT esT' ⋆
         cell64 aPtr cA' ⋆ cell64 (aPtr + 8#64) eA' ⋆
         cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
         cell64 (aPtr + 24#64) (BitVec.ofNat 64 alA) ⋆
         cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
         array64 cA' (hsA ++ cTailA) ⋆ array (t := i32) eA' (mpolyEncodeExps A.terms ++ eTailA) ⋆
         F ⋆ R) m' →
        (array (t := i32) eT esT' ⋆
         FmpzMpolyBinCapPre st resPtr aPtr aPtr A A allocRes allocA allocB dRes dA dB ⋆ R) m' := by
      intro esT' m' hm'
      have hApack : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆
          (F ⋆ (array (t := i32) eT esT' ⋆ R))) m' :=
        fmpzMpolyAtCap_withDom_pack (p := aPtr) (cPtr := cA') (ePtr := eA')
          (hs := hsA) (cTail := cTailA) (eTail := eTailA) hcanA hu32A hnvALt hlenA halA hltA hetA
          hdenA hDA' (by framecalc using hm')
      have hBin := hRestA m' (array (t := i32) eT esT' ⋆ R) (by framecalc using hApack)
      framecalc using hBin
    by_cases hEq : ia.toNat = ib.toNat
    · right
      have hFocA := array32_slice_focus (a := eA') (xs := mpolyEncodeExps A.terms ++ eTailA)
        (off := ib.toNat * A.nvars) (len := A.nvars) (by rw [heLen]; omega)
      have hmF := hflat; rw [hFocT, hFocA] at hmF
      rw [hptrO, hptrA, hptrB, hEq]
      refine ⟨(esT.drop (out.toNat * A.nvars)).take A.nvars,
        ((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars, _, rfl,
        by rw [List.length_take_of_le (by rw [List.length_drop, hesTLen]; omega), hnvNat],
        by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
        by framecalc using hmF, ?_⟩
      intro rc ds' m' _ hdsL
      rw [hnvNat] at hdsL
      refine ⟨fun h1 hfit hmap hm' => ?_, fun h0 hm' => ?_⟩
      · subst h1
        have hEqE : (A.terms[ia.toNat]'hia).exp = (A.terms[ib.toNat]'hib).exp := by congr 2
        have hu32 : ∀ x ∈ mpolyExpAdd (A.terms[ia.toNat]'hia).exp (A.terms[ib.toNat]'hib).exp,
            x < 2 ^ 32 := by
          rw [hEqE, ← hdecB]; exact mpolyExpAdd_u32_of_map rfl hfit
        have hdsEq : ds' = (mpolyExpAdd (A.terms[ia.toNat]'hia).exp
            (A.terms[ib.toNat]'hib).exp).map (BitVec.ofNat 32) := by
          rw [hEqE, ← hdecB, ← hmap]; apply List.ext_getElem (by simp)
          intro k hk _; simp [BitVec.ofNat_toNat]
        have hm1 : (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
            esT.drop ((out.toNat + 1) * A.nvars)) ⋆ _) m' :=
              hrepack ds' m' _ hdsL (by framecalc using hm')
        exact hContOk ds' m' hdsL hu32 hdsEq (hPackBack _ m' (by rw [hFocA]; framecalc using hm1))
      · subst h0
        have hm1 : (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
            esT.drop ((out.toNat + 1) * A.nvars)) ⋆ _) m' :=
              hrepack ds' m' _ hdsL (by framecalc using hm')
        exact hContFail _ m' (hlenNew ds' hdsL)
          (hPackBack _ m' (by rw [hFocA]; framecalc using hm1))
    · left
      rw [hptrO, hptrA, hptrB]
      by_cases hlt : ia.toNat < ib.toNat
      · have hoffLe : ia.toNat * A.nvars + A.nvars ≤ ib.toNat * A.nvars := by
          rw [hsumA]; exact Nat.mul_le_mul_right A.nvars hlt
        have hFoc2 := array32_slice_focus2 (a := eA') (xs := mpolyEncodeExps A.terms ++ eTailA)
          (off1 := ia.toNat * A.nvars) (off2 := ib.toNat * A.nvars) (len := A.nvars)
          hoffLe (by rw [heLen]; omega)
        have hmF := hflat; rw [hFocT, hFoc2] at hmF
        refine ⟨(esT.drop (out.toNat * A.nvars)).take A.nvars,
          ((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars,
          ((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars, _,
          by rw [List.length_take_of_le (by rw [List.length_drop, hesTLen]; omega), hnvNat],
          by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
          by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
          by framecalc using hmF, ?_⟩
        intro rc ds' m' _ hdsL; rw [hnvNat] at hdsL
        refine ⟨fun h1 hfit hmap hm' => ?_, fun h0 hm' => ?_⟩
        · subst h1
          have hu32 : ∀ x ∈ mpolyExpAdd (A.terms[ia.toNat]'hia).exp (A.terms[ib.toNat]'hib).exp,
              x < 2 ^ 32 := by
            rw [← hdecA, ← hdecB]
            exact mpolyExpAdd_u32_of_map
              (by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega),
                      List.length_take_of_le (by rw [List.length_drop, heLen]; omega)])
              (fun k hk => hfit k hk (by
                rw [List.length_take_of_le
                    (by rw [List.length_drop, heLen]; omega)] at hk ⊢; exact hk))
          have hdsEq : ds' = (mpolyExpAdd (A.terms[ia.toNat]'hia).exp
              (A.terms[ib.toNat]'hib).exp).map (BitVec.ofNat 32) := by
            rw [← hdecA, ← hdecB, ← hmap]; apply List.ext_getElem (by simp)
            intro k hk _; simp [BitVec.ofNat_toNat]
          have hm1 : (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
              esT.drop ((out.toNat + 1) * A.nvars)) ⋆ _) m' :=
                hrepack ds' m' _ hdsL (by framecalc using hm')
          exact hContOk ds' m' hdsL hu32 hdsEq (hPackBack _ m' (by rw [hFoc2]; framecalc using hm1))
        · subst h0
          have hm1 : (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
              esT.drop ((out.toNat + 1) * A.nvars)) ⋆ _) m' :=
                hrepack ds' m' _ hdsL (by framecalc using hm')
          exact hContFail _ m' (hlenNew ds' hdsL)
            (hPackBack _ m' (by rw [hFoc2]; framecalc using hm1))
      · have hgt : ib.toNat < ia.toNat := by omega
        have hoffLe : ib.toNat * A.nvars + A.nvars ≤ ia.toNat * A.nvars := by
          rw [hsumB]; exact Nat.mul_le_mul_right A.nvars hgt
        have hFoc2 := array32_slice_focus2 (a := eA') (xs := mpolyEncodeExps A.terms ++ eTailA)
          (off1 := ib.toNat * A.nvars) (off2 := ia.toNat * A.nvars) (len := A.nvars)
          hoffLe (by rw [heLen]; omega)
        have hmF := hflat; rw [hFocT, hFoc2] at hmF
        refine ⟨(esT.drop (out.toNat * A.nvars)).take A.nvars,
          ((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars,
          ((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars, _,
          by rw [List.length_take_of_le (by rw [List.length_drop, hesTLen]; omega), hnvNat],
          by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
          by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
          by framecalc using hmF, ?_⟩
        intro rc ds' m' _ hdsL; rw [hnvNat] at hdsL
        refine ⟨fun h1 hfit hmap hm' => ?_, fun h0 hm' => ?_⟩
        · subst h1
          have hu32 : ∀ x ∈ mpolyExpAdd (A.terms[ia.toNat]'hia).exp (A.terms[ib.toNat]'hib).exp,
              x < 2 ^ 32 := by
            rw [← hdecA, ← hdecB]
            exact mpolyExpAdd_u32_of_map
              (by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega),
                      List.length_take_of_le (by rw [List.length_drop, heLen]; omega)])
              (fun k hk => hfit k hk (by
                rw [List.length_take_of_le
                    (by rw [List.length_drop, heLen]; omega)] at hk ⊢; exact hk))
          have hdsEq : ds' = (mpolyExpAdd (A.terms[ia.toNat]'hia).exp
              (A.terms[ib.toNat]'hib).exp).map (BitVec.ofNat 32) := by
            rw [← hdecA, ← hdecB, ← hmap]; apply List.ext_getElem (by simp)
            intro k hk _; simp [BitVec.ofNat_toNat]
          have hm1 : (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
              esT.drop ((out.toNat + 1) * A.nvars)) ⋆ _) m' :=
                hrepack ds' m' _ hdsL (by framecalc using hm')
          exact hContOk ds' m' hdsL hu32 hdsEq (hPackBack _ m' (by rw [hFoc2]; framecalc using hm1))
        · subst h0
          have hm1 : (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
              esT.drop ((out.toNat + 1) * A.nvars)) ⋆ _) m' :=
                hrepack ds' m' _ hdsL (by framecalc using hm')
          exact hContFail _ m' (hlenNew ds' hdsL)
            (hPackBack _ m' (by rw [hFoc2]; framecalc using hm1))
  · left
    have hA' : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆
        (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ array (t := i32) eT esT ⋆ F ⋆ R)) m := by
      framecalc using hABm
    have hcanA : mpolyIsCanonical A := by
      rcases sep_iff.mp hA' with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨cA', eA', hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, hltA, hetA,
        hesABytesLt, hdenA, hDA', hflatA⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hA')
    have hB' : (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆
        (cell64 aPtr cA' ⋆ cell64 (aPtr + 8#64) eA' ⋆
         cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
         cell64 (aPtr + 24#64) (BitVec.ofNat 64 alA) ⋆
         cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
         array64 cA' (hsA ++ cTailA) ⋆ array (t := i32) eA' (mpolyEncodeExps A.terms ++ eTailA) ⋆
         array (t := i32) eT esT ⋆ F ⋆ R)) m := by framecalc using hflatA
    have hcanB : mpolyIsCanonical B := by
      rcases sep_iff.mp hB' with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
    obtain ⟨cB', eB', hsB, cTailB, eTailB, hlenEB, hu32B, hnvBLt, hlenB, halB, hltB, hetB,
        hesBBytesLt, hdenB, hDB', hflatAll⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2) hB')
    have heAEq : eA = eA' :=
      Option.some.inj (heALd.symm.trans (loadVal_cell64 (by framecalc using hflatAll)))
    have heBEq : eB = eB' :=
      Option.some.inj (heBLd.symm.trans (loadVal_cell64 (by framecalc using hflatAll)))
    rw [heAEq, heBEq]
    have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
    have heALen : (mpolyEncodeExps A.terms ++ eTailA).length = alA * A.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA, ← hlenA, ← Nat.add_mul, halA]
    have heBLen : (mpolyEncodeExps B.terms ++ eTailB).length = alB * A.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenEB, hetB, ← hlenB, ← Nat.add_mul, halB,
          hnvEq]
    have hsumA : ia.toNat * A.nvars + A.nvars = (ia.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hsumB : ib.toNat * A.nvars + A.nvars = (ib.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hbA : (ia.toNat + 1) * A.nvars ≤ alA * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
    have hbB : (ib.toNat + 1) * A.nvars ≤ alB * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
    have hptrO : eT + out * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eT + BitVec.ofNat 64 (4 * (out.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : out.toNat * A.nvars < 2 ^ 64),
          Nat.mul_comm]
    have hptrA : eA' + ia * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eA' + BitVec.ofNat 64 (4 * (ia.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ia.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
    have hptrB : eB' + ib * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eB' + BitVec.ofNat 64 (4 * (ib.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by rw [← hnvEq] at hesBBytesLt; omega : ib.toNat * A.nvars < 2 ^ 64),
        Nat.mul_comm]
    have hdecA : (((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars).map
        BitVec.toNat = (A.terms[ia.toNat]'hia).exp := by
      rw [mpolyEncodeExps_row hlenEA ia.toNat hia];
      exact bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hia))
    have hdecB : (((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars)).take A.nvars).map
        BitVec.toNat = (B.terms[ib.toNat]'hib).exp := by
      rw [hnvEq, mpolyEncodeExps_row hlenEB ib.toNat hib];
      exact bv32_map_ofNat_toNat (hu32B _ (List.getElem_mem hib))
    have hFocT := array32_slice_focus (a := eT) (xs := esT) (off := out.toNat * A.nvars)
      (len := A.nvars) (by rw [hesTLen]; omega)
    rw [hsumO] at hFocT
    have hFocA := array32_slice_focus (a := eA') (xs := mpolyEncodeExps A.terms ++ eTailA)
      (off := ia.toNat * A.nvars) (len := A.nvars) (by rw [heALen]; omega)
    have hFocB := array32_slice_focus (a := eB') (xs := mpolyEncodeExps B.terms ++ eTailB)
      (off := ib.toNat * A.nvars) (len := A.nvars) (by rw [heBLen]; omega)
    have hmF := hflatAll; rw [hFocT, hFocA, hFocB] at hmF
    rw [hptrO, hptrA, hptrB]
    refine ⟨(esT.drop (out.toNat * A.nvars)).take A.nvars,
      ((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars,
      ((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars)).take A.nvars, _,
      by rw [List.length_take_of_le (by rw [List.length_drop, hesTLen]; omega), hnvNat],
      by rw [List.length_take_of_le (by rw [List.length_drop, heALen]; omega), hnvNat],
      by rw [List.length_take_of_le (by rw [List.length_drop, heBLen]; omega), hnvNat],
      by framecalc using hmF, ?_⟩
    intro rc ds' m' _ hdsL; rw [hnvNat] at hdsL
    have hPackBack2 : ∀ (esT' : List (BitVec 32)) (m' : Mem 64),
        (array (t := i32) eT esT' ⋆
         cell64 aPtr cA' ⋆ cell64 (aPtr + 8#64) eA' ⋆
         cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
         cell64 (aPtr + 24#64) (BitVec.ofNat 64 alA) ⋆
         cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
         array64 cA' (hsA ++ cTailA) ⋆ array (t := i32) eA' (mpolyEncodeExps A.terms ++ eTailA) ⋆
         cell64 bPtr cB' ⋆ cell64 (bPtr + 8#64) eB' ⋆
         cell64 (bPtr + 16#64) (BitVec.ofNat 64 B.terms.length) ⋆
         cell64 (bPtr + 24#64) (BitVec.ofNat 64 alB) ⋆
         cell64 (bPtr + 32#64) (BitVec.ofNat 64 B.nvars) ⋆
         array64 cB' (hsB ++ cTailB) ⋆ array (t := i32) eB' (mpolyEncodeExps B.terms ++ eTailB) ⋆
         F ⋆ R) m' →
        (array (t := i32) eT esT' ⋆
         FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' := by
      intro esT' m' hm'
      have hApack : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ _) m' :=
        fmpzMpolyAtCap_withDom_pack (p := aPtr) (cPtr := cA') (ePtr := eA')
          (hs := hsA) (cTail := cTailA) (eTail := eTailA) hcanA hu32A hnvALt hlenA halA hltA hetA
          hdenA hDA' (by framecalc using hm')
      have hBpack : (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ _) m' :=
        fmpzMpolyAtCap_withDom_pack (p := bPtr) (cPtr := cB') (ePtr := eB')
          (hs := hsB) (cTail := cTailB) (eTail := eTailB) hcanB hu32B hnvBLt hlenB halB hltB hetB
          hdenB hDB' (by framecalc using hApack)
      have hBin := hRestAB m' (array (t := i32) eT esT' ⋆ R) (by framecalc using hBpack)
      framecalc using hBin
    refine ⟨fun h1 hfit hmap hm' => ?_, fun h0 hm' => ?_⟩
    · subst h1
      have hu32 : ∀ x ∈ mpolyExpAdd (A.terms[ia.toNat]'hia).exp (B.terms[ib.toNat]'hib).exp,
          x < 2 ^ 32 := by
        rw [← hdecA, ← hdecB]
        exact mpolyExpAdd_u32_of_map
          (by rw [List.length_take_of_le (by rw [List.length_drop, heALen]; omega),
                  List.length_take_of_le (by rw [List.length_drop, heBLen]; omega)])
          (fun k hk => hfit k hk (by
            rw [List.length_take_of_le (by rw [List.length_drop, heALen]; omega)] at hk
            rw [List.length_take_of_le (by rw [List.length_drop, heBLen]; omega)]; exact hk))
      have hdsEq : ds' = (mpolyExpAdd (A.terms[ia.toNat]'hia).exp
          (B.terms[ib.toNat]'hib).exp).map (BitVec.ofNat 32) := by
        rw [← hdecA, ← hdecB, ← hmap]; apply List.ext_getElem (by simp)
        intro k hk _; simp [BitVec.ofNat_toNat]
      have hm1 : (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
          esT.drop ((out.toNat + 1) * A.nvars)) ⋆ _) m' :=
            hrepack ds' m' _ hdsL (by framecalc using hm')
      exact hContOk ds' m' hdsL hu32 hdsEq
        (hPackBack2 _ m' (by rw [hFocA, hFocB]; framecalc using hm1))
    · subst h0
      have hm1 : (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ ds' ++
          esT.drop ((out.toNat + 1) * A.nvars)) ⋆ _) m' :=
            hrepack ds' m' _ hdsL (by framecalc using hm')
      exact hContFail _ m' (hlenNew ds' hdsL)
        (hPackBack2 _ m' (by rw [hFocA, hFocB]; framecalc using hm1))

/-! ## 2. Multiplication Loop Invariant & Pure Step Lemmas -/

private def MpolyMulInv (st : PoolState) (A B : FmpzMpoly) (cap i j out : Nat)
    (rawTs : List MpolyTerm) (csL : List (BitVec 64)) (esL : List (BitVec 32)) : Prop :=
  i ≤ A.terms.length ∧ j ≤ B.terms.length ∧
  out ≤ i * B.terms.length + j ∧ rawTs.length = out ∧
  csL.length = cap ∧ esL.length = cap * A.nvars ∧
  (∀ t ∈ rawTs, t.exp.length = A.nvars) ∧ mpolyExpsU32 rawTs ∧
  BigIntListDenotes st (csL.take out) (rawTs.map (·.coeff)) ∧
  esL.take (out * A.nvars) = mpolyEncodeExps rawTs ∧
  (∀ e, mpolyTermsCoeffAt rawTs e =
    mpolyProdCoeffAt (A.terms.take i) B.terms e +
    (if hi : i < A.terms.length then mpolyProdCoeffAt [A.terms[i]'hi] (B.terms.take j) e else 0))

private theorem mpolyMul_inv_mono {st st' : PoolState} {A B : FmpzMpoly} {cap i j out : Nat}
    {rawTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    (hExt : st.Extends st') (h : MpolyMulInv st A B cap i j out rawTs csL esL) :
    MpolyMulInv st' A B cap i j out rawTs csL esL := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hden, h10, h11⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, BigIntListDenotes.mono hExt hden, h10, h11⟩

private theorem mpolyMul_inv_init {st : PoolState} {A B : FmpzMpoly} {cap : Nat}
    {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    (hcs : csL.length = cap) (hes : esL.length = cap * A.nvars) :
    MpolyMulInv st A B cap 0 0 0 [] csL esL := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl, hcs, hes,
    (fun _ h => by cases h), (fun _ h => by cases h), by simp [BigIntListDenotes],
    by simp [mpolyEncodeExps], fun e => ?_⟩
  simp [mpolyTermsCoeffAt_nil, mpolyProdCoeffAt_nil_left, mpolyProdCoeffAt_nil_right]

private theorem mpolyMul_inv_step_zero {st : PoolState} {A B : FmpzMpoly} {cap i j out : Nat}
    {rawTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    (hi : i < A.terms.length) (hj : j < B.terms.length)
    (hc0 : (A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff = 0)
    (hInv : MpolyMulInv st A B cap i j out rawTs csL esL) :
    MpolyMulInv st A B cap i (j + 1) out rawTs csL esL := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hden, h10, hcf⟩
  refine ⟨h1, by omega, by omega, h4, h5, h6, h7, h8, hden, h10, fun e => ?_⟩
  have hc := hcf e
  simp only [hi, ↓reduceDIte] at hc ⊢
  rw [List.take_succ_eq_append_getElem hj, mpolyProdCoeffAt_append_right]
  have hz : mpolyProdCoeffAt [A.terms[i]'hi] [B.terms[j]'hj] e = 0 := by
    simp [mpolyProdCoeffAt, mpolyTermsCoeffAt, hc0]
  omega

private theorem mpolyMul_inv_step_nz {st : PoolState} {A B : FmpzMpoly} {cap i j out : Nat}
    {rawTs : List MpolyTerm} {csL : List (BitVec 64)} {esL esL' : List (BitVec 32)}
    {cH : BitVec 64}
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hcapLe : A.terms.length * B.terms.length ≤ cap)
    (hi : i < A.terms.length) (hj : j < B.terms.length)
    (hdc : BigInt.Denotes st cH ((A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff))
    (hu32New : ∀ x ∈ mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp, x < 2 ^ 32)
    (hes'L : esL'.length = cap * A.nvars)
    (hpref' : esL'.take ((out + 1) * A.nvars) =
      mpolyEncodeExps (rawTs ++ [⟨(A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff,
        mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp⟩]))
    (hInv : MpolyMulInv st A B cap i j out rawTs csL esL) :
    MpolyMulInv st A B cap i (j + 1) (out + 1)
      (rawTs ++ [⟨(A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff,
        mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp⟩])
      (csL.set out cH) esL' := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hden, _, hcf⟩
  let tNew : MpolyTerm := ⟨(A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff,
    mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp⟩
  have hleCap : out < cap := by
    have hmul : i * B.terms.length + j < A.terms.length * B.terms.length := by
      have hle : (i + 1) * B.terms.length ≤ A.terms.length * B.terms.length :=
        Nat.mul_le_mul_right B.terms.length hi
      rw [Nat.add_mul, Nat.one_mul] at hle; omega
    omega
  have hlenNew : tNew.exp.length = A.nvars := by
    have hA := (hcanA.1 _ (List.getElem_mem hi)).2
    have hB := (hcanB.1 _ (List.getElem_mem hj)).2
    rw [mpolyExpAdd_length _ _ (by omega), hA]
  refine ⟨h1, by omega, by omega, by simp [h4], by simp [h5], hes'L, ?_, ?_, ?_, hpref',
        fun e => ?_⟩
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · exact h7 u h
    · simp only [List.mem_singleton] at h; subst h; exact hlenNew
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · exact h8 u h
    · simp only [List.mem_singleton] at h; subst h; exact hu32New
  · rw [List.take_succ_eq_append_getElem (by simp [h5]; omega), List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl _), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hden ⟨hdc, trivial⟩
  · have hc := hcf e; simp only [hi, ↓reduceDIte] at hc ⊢
    rw [mpolyTermsCoeffAt_append_singleton, hc, List.take_succ_eq_append_getElem hj,
      mpolyProdCoeffAt_append_right]
    have h1term : mpolyProdCoeffAt [A.terms[i]'hi] [B.terms[j]'hj] e =
        if tNew.exp = e then tNew.coeff else 0 := by
      simp [mpolyProdCoeffAt, mpolyTermsCoeffAt, tNew]
    rw [h1term]; dsimp only [tNew];
    by_cases he : mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp = e
    · simp only [he, ↓reduceIte]; omega
    · simp only [he, ↓reduceIte]; omega

private theorem mpolyMul_inv_next_i {st : PoolState} {A B : FmpzMpoly} {cap i out : Nat}
    {rawTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    (hi : i < A.terms.length)
    (hInv : MpolyMulInv st A B cap i B.terms.length out rawTs csL esL) :
    MpolyMulInv st A B cap (i + 1) 0 out rawTs csL esL := by
  rcases hInv with ⟨_, _, h3, h4, h5, h6, h7, h8, hden, h10, hcf⟩
  refine ⟨by omega, Nat.zero_le _, by rw [Nat.add_mul, Nat.one_mul]; omega,
    h4, h5, h6, h7, h8, hden, h10, fun e => ?_⟩
  have hc := hcf e; simp only [hi, ↓reduceDIte, List.take_length] at hc
  rw [List.take_succ_eq_append_getElem hi, mpolyProdCoeffAt_append_left]
  by_cases hi1 : i + 1 < A.terms.length
  · simp only [hi1, ↓reduceDIte, List.take_zero, mpolyProdCoeffAt_nil_right, Int.add_zero]
    exact hc
  · simp only [hi1, ↓reduceDIte, Int.add_zero]; exact hc

private theorem mpolyMul_canon_eq {A B : FmpzMpoly} {rawTs : List MpolyTerm}
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hE : ∀ t ∈ rawTs, t.exp.length = A.nvars)
    (hcf : ∀ e, mpolyTermsCoeffAt rawTs e = mpolyProdCoeffAt A.terms B.terms e) :
    mpolyCanon ⟨A.nvars, rawTs⟩ = mpolyMul A B := by
  have hlenA : mpolyExpLenOk A := fun t ht => (hcanA.1 t ht).2
  have hlenB : mpolyExpLenOk B := fun t ht => (hcanB.1 t ht).2
  apply mpolyIsCanonical_ext
    (mpolyCanon_isCanonical (p := ⟨A.nvars, rawTs⟩) hE)
    (mpolyMul_isCanonical hlenA hlenB hnvEq) rfl
  intro e
  rw [mpolyCanon_coeffAt, mpolyCoeffAt_mul]
  exact hcf e

private theorem mpoly_mul_exps_append_ok {nv cap out : Nat} {esL ds' : List (BitVec 32)}
    {rawTs : List MpolyTerm} {t : MpolyTerm}
    (hout : out < cap) (hesLen : esL.length = cap * nv) (hdsLen : ds'.length = nv)
    (hdsEq : ds' = t.exp.map (BitVec.ofNat 32))
    (hpref : esL.take (out * nv) = mpolyEncodeExps rawTs) :
    (esL.take (out * nv) ++ ds' ++ esL.drop ((out + 1) * nv)).length = cap * nv ∧
    (esL.take (out * nv) ++ ds' ++ esL.drop ((out + 1) * nv)).take ((out + 1) * nv) =
      mpolyEncodeExps (rawTs ++ [t]) := by
  have hsum : out * nv + nv = (out + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hle : (out + 1) * nv ≤ cap * nv := Nat.mul_le_mul_right nv hout
  have hlen1 : (esL.take (out * nv) ++ ds').length = (out + 1) * nv := by
    rw [List.length_append, List.length_take_of_le (by omega), hdsLen, hsum]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hlen1, List.length_drop, hesLen]; omega
  · rw [List.take_left' hlen1, hpref, mpolyEncodeExps_append, hdsEq]; simp [mpolyEncodeExps]

/-! ## 3. `fmpz_mpoly_mul` (`26`) WP Proofs -/

private theorem mul_cap_alloc_fail {ctx pool arena resPtr aPtr bPtr : BitVec 64}
    {st : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]}
    (hwfF : arF.Wf)
    (hExtF : ar.clearRetired.Extends arF)
    (hCons0 : ar.clearRetired.Conserves arF (fun _ => False) (fun _ => False))
    (hm1 : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m1)
    (hQ0 : (MpolyCtxPtrs ctx pool arena st ar ⋆
      FmpzMpolyBinCapFail st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R)
        (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk m1 i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hm1E : (FlintArenaAt arena arF ⋆ MemDom (fun _ => False) ⋆ MemDom ar.retired ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R)) m1 := by
    rw [memDom_empty]; framecalc using hm1
  have hcov0 : ∀ k, (False ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
    intro k; have hc := hCons0 k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar) (arF := arF)
    (m := m1) hwfF hExtF.1 hExtF.2.1 hExtF.2.2.1 hcov0 hm1E
  have hCtx1 := mpolyCtxPtrs_pack (by framecalc using hmRel :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
     FlintArenaAt arena ar ⋆ _) (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hFail1 := fmpzMpolyBinCapPre_to_fail (by framecalc using hCtx1 :
    (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _)
      (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  exact ⟨hstTop, hQ0 (by framecalc using hFail1)⟩

private theorem mul_cap_fail_oom {ctx pool arena resPtr aPtr bPtr tmp cT eT : BitVec 64}
    {stl : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {csL : List (BitVec 64)} {esL : List (BitVec 32)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) dTmp)
    (hnvALt : A.nvars < 2 ^ 64) (hcapLt : cap < 2 ^ 56)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * A.nvars)) k)
    (hcsLL : csL.length = cap) (hesLL : esL.length = cap * A.nvars)
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml)
    (hQ0 : (MpolyCtxPtrs ctx pool arena stl ar ⋆
      FmpzMpolyBinCapFail stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R)
        (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk ml i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hbuf : (WithDom (FmpzMpolyBufAt tmp A.nvars 0 csL esL) dTmp ⋆
      (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ BiPool.At pool stl ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R)) ml :=
    fmpzMpolyBufAt_withDom_pack (p := tmp) (cPtr := cT) (ePtr := eT)
      (nv := A.nvars) (n := 0) (cs := csL) (es := esL) (D := dTmp)
      (Nat.zero_le _) (by omega) hnvALt (by rw [hcsLL, hesLL])
      (by intro k; rw [hDT k, hcsLL, hesLL])
      (by rw [hcsLL]; framecalc using hml)
  have hEmpty : (MemDom (fun _ => False) ⋆ WithDom (FmpzMpolyBufAt tmp A.nvars 0 csL esL) dTmp ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ BiPool.At pool stl ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) ml := by
    rw [memDom_empty]; framecalc using hbuf
  obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
    (dTmp := dTmp) (dDead := fun _ => False) (m := ml) hwfF hExtF
    (by intro k; simpa using hConsF k) (by framecalc using hEmpty)
  have hCtx' := mpolyCtxPtrs_pack (by framecalc using hmRel :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
     FlintArenaAt arena ar ⋆ _) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hFail' := fmpzMpolyBinCapPre_to_fail (by framecalc using hCtx' :
    (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _)
      (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  exact ⟨hstTop, hQ0 (by framecalc using hFail')⟩

private theorem mul_cap_pack_raw {ctx pool arena resPtr aPtr bPtr tmp cT eT out : BitVec 64}
    {stl : PoolState} {arF ar : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {rawTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hnvALt : A.nvars < 2 ^ 64) (hcapLt : cap < 2 ^ 56)
    (hcapLe : A.terms.length * B.terms.length ≤ cap)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * A.nvars)) k)
    (hInv : MpolyMulInv stl A B cap A.terms.length 0 out.toNat rawTs csL esL)
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml) :
    storeOk ml i64 (tmp + 16#64) ∧
    mpolyCanon ⟨A.nvars, rawTs⟩ = mpolyMul A B ∧
    (MpolyCtxPtrs ctx pool arena stl arF ⋆
     WithDom (FmpzMpolyRawAtCap stl tmp ⟨A.nvars, rawTs⟩ cap) dTmp ⋆
     (MemDom ar.retired ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R))
      (storeMem ml i64 (tmp + 16#64) out) := by
  rcases hInv with ⟨_, _, houtLe, hrawLen, hcsLL, hesLL, hrawE, hrawU, hrawDen, hrawPref, hrawCf⟩
  have houtLeCap : out.toNat ≤ cap := by simp at houtLe; omega
  have houtBv : out = BitVec.ofNat 64 rawTs.length := by
    apply BitVec.eq_of_toNat_eq; rw [hrawLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hstL, hml1⟩ := store_cell64 (m := ml) out
    (by framecalc using hml : (cell64 (tmp + 16#64) 0#64 ⋆ _) ml)
  have hcsSp : csL = csL.take out.toNat ++ csL.drop out.toNat := (List.take_append_drop _ _).symm
  have hesSp : esL = mpolyEncodeExps rawTs ++ esL.drop (out.toNat * A.nvars) := by
    rw [← hrawPref, List.take_append_drop]
  have hpackRaw : (WithDom (FmpzMpolyRawAtCap stl tmp ⟨A.nvars, rawTs⟩ cap) dTmp ⋆
      (MpolyCtxPtrs ctx pool arena stl arF ⋆ MemDom ar.retired ⋆
       FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R))
      (storeMem ml i64 (tmp + 16#64) out) := by
    have hCtxF := mpolyCtxPtrs_pack (m := storeMem ml i64 (tmp + 16#64) out)
      (by framecalc using hml1)
    refine fmpzMpolyRawAtCap_withDom_pack (p := tmp) (cPtr := cT) (ePtr := eT)
      (hs := csL.take out.toNat) (cTail := csL.drop out.toNat)
      (eTail := esL.drop (out.toNat * A.nvars)) hrawE hrawU hnvALt
      (by rw [List.length_take_of_le (by omega), hrawLen])
      (by rw [List.length_take_of_le (by omega), List.length_drop, hcsLL]; omega)
      (by omega)
      (by rw [List.length_drop, List.length_drop, hesLL, hcsLL, Nat.sub_mul])
      hrawDen hDT ?_
    rw [← houtBv, ← hcsSp, ← hesSp]; framecalc using hCtxF
  have hCanonMul : mpolyCanon ⟨A.nvars, rawTs⟩ = mpolyMul A B := by
    apply mpolyMul_canon_eq hnvEq hcanA hcanB hrawE
    intro e; have hc := hrawCf e; rw [List.take_length] at hc
    simp [Nat.lt_irrefl] at hc; exact hc
  exact ⟨hstL, hCanonMul, by framecalc using hpackRaw⟩

private theorem mul_cap_post_sort_read {ctx pool arena resPtr aPtr bPtr tmp : BitVec 64}
    {stl stlS : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mS : Mem 64}
    (hExtLS : stl.Extends stlS)
    (hmS : (MpolyCtxPtrs ctx pool arena stlS arF ⋆
      WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
      (MemDom ar.retired ⋆
       FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R)) mS) :
    ∃ nvRes : Nat,
      nvRes < 2 ^ 64 ∧ allocRes < 2 ^ 56 ∧ (mpolyMul A B).terms.length < 2 ^ 56 ∧
      loadVal mS i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nvRes) ∧
      loadVal mS i64 (resPtr + 24#64) = some (BitVec.ofNat 64 allocRes) ∧
      loadVal mS i64 (tmp + 16#64) = some (BitVec.ofNat 64 (mpolyMul A B).terms.length) ∧
      (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
       FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
       (WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
        FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mS := by
  have hUnpS := mpolyCtxPtrs_unpack (by framecalc using hmS :
    (MpolyCtxPtrs ctx pool arena stlS arF ⋆ _) mS)
  have hBinS : (FmpzMpolyBinCapPre stlS resPtr aPtr bPtr A B allocRes allocA allocB
      dRes dA dB ⋆ (WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mS := by
    have h0 : (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB
        dRes dA dB ⋆ (WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
        FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mS := by
      framecalc using hUnpS
    exact sep_mono (fun _ hb => FmpzMpolyBinCapPre.mono hExtLS hb) h0
  obtain ⟨nvRes, hExtRes⟩ := fmpzMpolyBinCapPre_extract_res hBinS
  have hBufR : ∃ nR csR esR, csR.length = allocRes ∧
      (WithDom (FmpzMpolyBufAt resPtr nvRes nR csR esR) dRes ⋆
       (FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
        WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
        FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mS := by
    rcases sep_iff.mp (by framecalc using hExtRes :
        (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
         (FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
          WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
          FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mS)
      with ⟨mA, mB, hu, hd, ⟨⟨nR, csR, esR, hlR, hbR⟩, hdR⟩, hB⟩
    exact ⟨nR, csR, esR, hlR, sep_iff.mpr ⟨mA, mB, hu, hd, ⟨hbR, hdR⟩, hB⟩⟩
  obtain ⟨nR, csR, esR, hcsRLen, hmBufR⟩ := hBufR
  obtain ⟨cR, eR, _, hcsRLt, hnvRLt, _, _, _, hflatR⟩ := fmpzMpolyBufAt_withDom_unpack hmBufR
  have hldNvR : loadVal mS i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nvRes) :=
    loadVal_cell64 (by framecalc using hflatR)
  have hldAlR : loadVal mS i64 (resPtr + 24#64) = some (BitVec.ofNat 64 allocRes) := by
    rw [hcsRLen] at hflatR; exact loadVal_cell64 (by framecalc using hflatR)
  have hMulLenLt : (mpolyMul A B).terms.length < 2 ^ 56 := by
    rcases sep_iff.mp (by framecalc using hExtRes :
        (WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆ _) mS)
      with ⟨_, _, _, _, ⟨⟨_, _, _, _, _, _, _, _, hlen, hal, hlt, _⟩, _⟩, _⟩
    omega
  have hldLenT : loadVal mS i64 (tmp + 16#64) =
      some (BitVec.ofNat 64 (mpolyMul A B).terms.length) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hflT⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
        (by framecalc using hExtRes :
          (WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆ _) mS))
    exact loadVal_cell64 (by framecalc using hflT)
  exact ⟨nvRes, hnvRLt, by omega, hMulLenLt, hldNvR, hldAlR, hldLenT, by framecalc using hExtRes⟩

private theorem mul_cap_copy_pre {ctx pool arena resPtr aPtr bPtr tmp : BitVec 64}
    {stlS : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {nvRes allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mS : Mem 64}
    (hExtRes : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
      FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
      (WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
       FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mS) :
    resPtr ≠ tmp ∧
    (FlintArenaAt arena arF ⋆
     FmpzMpolyUnaryCapPre stlS resPtr tmp (mpolyMul A B) nvRes allocRes cap dRes dTmp ⋆
     (MemDom ar.retired ⋆
      FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mS := by
  have hNeTmp : resPtr ≠ tmp := by
    have h1 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
        (WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
         (FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
          FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R))) mS := by
      framecalc using hExtRes
    have h2 := sep_mono (P' := FmpzMpolySlot resPtr)
      (fun _ hw => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1)) h1
    have h3 := sep_mono (P' := FmpzMpolyAt stlS tmp (mpolyMul A B))
      (fun _ hw => fmpzMpolyAtCap_to_at hw.1) (by framecalc using h2 :
        (WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
         (FmpzMpolySlot resPtr ⋆
          (FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
           FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R))) mS)
    exact fmpzMpolySlot_at_ne (m := mS) (by framecalc using h3)
  refine ⟨hNeTmp, ?_⟩
  unfold FmpzMpolyUnaryCapPre; simp only [hNeTmp, ↓reduceIte]; framecalc using hExtRes

private theorem mul_cap_copy_finish {ctx pool arena resPtr aPtr bPtr tmp : BitVec 64}
    {stlS : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mSet : Mem 64}
    (hNeTmp : resPtr ≠ tmp) (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) dTmp)
    (hmSet : (FlintArenaAt arena arF ⋆
      FmpzMpolyUnaryCapPost stlS resPtr tmp (mpolyMul A B) (mpolyMul A B) allocRes cap dRes dTmp ⋆
      (MemDom ar.retired ⋆
       FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mSet) :
    storeOk mSet i64 (arena + 8#64) ∧
    (MpolyCtxPtrs ctx pool arena stlS ar ⋆
     FmpzMpolyBinCapPost stlS resPtr aPtr bPtr A B (mpolyMul A B) allocRes allocA allocB
       dRes dA dB ⋆ R) (storeMem mSet i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hmSet
  simp only [hNeTmp, ↓reduceIte] at hmSet
  have hEmptySet : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom (fun _ => False) ⋆
      WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
      (WithDom (FmpzMpolyAtCap stlS resPtr (mpolyMul A B) allocRes) dRes ⋆
       FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mSet := by
    rw [memDom_empty]; framecalc using hmSet
  obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
    (dTmp := dTmp) (dDead := fun _ => False) (m := mSet)
    hwfF hExtF (by intro k; simpa using hConsF k) hEmptySet
  have hCtx' := mpolyCtxPtrs_pack (by framecalc using hmRel :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆
     FlintArenaAt arena ar ⋆ _)
      (storeMem mSet i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  refine ⟨hstTop, ?_⟩
  unfold FmpzMpolyBinCapPost; framecalc using hCtx'

private theorem mul_cap_sort_fail {ctx pool arena resPtr aPtr bPtr tmp : BitVec 64}
    {stl stlS : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mS : Mem 64}
    (hExtLS : stl.Extends stlS) (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) dTmp)
    (hmS : (MpolyCtxPtrs ctx pool arena stlS arF ⋆
      WithDom (FmpzMpolySlotCapNv tmp A.nvars cap) dTmp ⋆
      (MemDom ar.retired ⋆
       FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R)) mS) :
    storeOk mS i64 (arena + 8#64) ∧
    (MpolyCtxPtrs ctx pool arena stlS ar ⋆
     FmpzMpolyBinCapFail stlS resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R)
      (storeMem mS i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hUnpS := mpolyCtxPtrs_unpack (by framecalc using hmS :
    (MpolyCtxPtrs ctx pool arena stlS arF ⋆ _) mS)
  have hEmptyS : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom (fun _ => False) ⋆
      WithDom (FmpzMpolySlotCapNv tmp A.nvars cap) dTmp ⋆
      (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R)) mS := by
    rw [memDom_empty]; framecalc using hUnpS
  obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
    (dTmp := dTmp) (dDead := fun _ => False) (m := mS)
    hwfF hExtF (by intro k; simpa using hConsF k) hEmptyS
  let mRel := storeMem mS i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)
  have hBinF : (FmpzMpolyBinCapPre stlS resPtr aPtr bPtr A B allocRes allocA allocB
      dRes dA dB ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool stlS ⋆ FlintArenaAt arena ar ⋆ R)) mRel := by
    have h0 : (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB
        dRes dA dB ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
        BiPool.At pool stlS ⋆ FlintArenaAt arena ar ⋆ R)) mRel := by
      dsimp only [mRel]; framecalc using hmRel
    exact sep_mono (fun _ hb => FmpzMpolyBinCapPre.mono hExtLS hb) h0
  have hCtx' := mpolyCtxPtrs_pack (m := mRel) (by framecalc using hBinF)
  have hFail' := fmpzMpolyBinCapPre_to_fail (m := mRel) (by framecalc using hCtx')
  exact ⟨hstTop, by dsimp only [mRel] at hFail'; framecalc using hFail'⟩

set_option maxHeartbeats 800000 in
private theorem fmpz_mpoly_mul_cap_wp (Γ : Env)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hExpAdd : Γ.Has "mpoly_exp_add" mpolyExpAddSpec)
    (hSort : Γ.Has "fmpz_mpoly_sort_combine" fmpzMpolySortCombineSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec) :
    ∀ xs m Q X, fmpzMpolyMulCapSpec xs m Q X → Func.wp Γ fmpz_mpoly_mul.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
     hwfSt, hwfAr, hnvEq, hm, hQ⟩
  have hUnpCtx := mpolyCtxPtrs_unpack (by framecalc using hm :
    (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨hcanA, hu32A, hnvALt, hlaLt, hldLenA, hldNvA, cA, eA, hsA, hlenA, hdenA,
    hldCA, hldEA, hldAi⟩ := fmpzMpolyBinCapPre_read_a (m := m) (by framecalc using hUnpCtx)
  obtain ⟨hcanB, hu32B, hnvBLt, hlbLt, hldLenB, hldNvB, cB, eB, hsB, hlenB, hdenB,
    hldCB, hldEB, hldBi⟩ := fmpzMpolyBinCapPre_read_b (m := m) (by framecalc using hUnpCtx)
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (by framecalc using hUnpCtx)
  have hldPool : loadVal m i64 ctx = some pool :=
    loadVal_cell64 (by framecalc using hUnpCtx)
  dsimp only [Func.wp, fmpz_mpoly_mul, fmpz_mpoly_mul_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, BitVec.ofNat 64 B.nvars, hldNvB, ?_⟩
  have hnvEqBv : BitVec.ofNat 64 A.nvars = BitVec.ofNat 64 B.nvars := by rw [hnvEq]
  refine ⟨fun h => absurd hnvEqBv h, fun _ => ?_⟩
  refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, BitVec.ofNat 64 A.terms.length, hldLenA,
    BitVec.ofNat 64 B.terms.length, hldLenB, ?_⟩
  refine wp_join0_same (A.terms = [] ∨ B.terms = [])
    (fun _ hZero => ?_) (fun Jz hJz => ?_)
  · wp_unfold
    have hMulZ : mpolyMul A B = mpolyZero A.nvars := by
      rcases hZero with hA0 | hB0
      · have hAz : A = mpolyZero A.nvars := by cases A; simp at hA0; subst hA0; rfl
        rw [hAz, hnvEq, mpolyZero_mul (fun t ht => (hcanB.1 t ht).2), ← hnvEq]; rfl
      · have hBz : B = mpolyZero A.nvars := by
          cases B; simp at hB0; subst hB0; simp [mpolyZero, hnvEq]
        rw [hBz, mpolyMul_zero (fun t ht => (hcanA.1 t ht).2)]
    obtain ⟨nvRes, hExtR⟩ := fmpzMpolyBinCapPre_extract_res (by framecalc using hUnpCtx :
      (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _) m)
    obtain ⟨hnvRLt, hldNvR, hSameNv, hDiffNv⟩ := fmpzMpolySlotCapNv_zero_reset hwfAr hnvALt
      (by framecalc using hExtR :
        (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆ _) m)
    have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
    refine wp_join0 (fun m1 =>
        ∃ (ar1 : ArenaState) (alloc1 : Nat) (dRes1 : BitVec 64 → Prop),
          ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
          storeOk m1 i64 (resPtr + 16#64) ∧
          (FlintArenaAt arena ar1 ⋆
            WithDom (FmpzMpolyAtCap st resPtr (mpolyZero A.nvars) alloc1) dRes1 ⋆
           FmpzMpolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)
            (storeMem m1 i64 (resPtr + 16#64) 0#64))
      (fun _ m1 ⟨ar1, alloc1, dRes1, hwf1, hExt1, hCons1, hstL, hm2⟩ => by
        simp only [Blocks.get]; wp_unfold
        have hCtx1 := mpolyCtxPtrs_pack (m := storeMem m1 i64 (resPtr + 16#64) 0#64)
          (by framecalc using hm2)
        have hPost : (MpolyCtxPtrs ctx pool arena st ar1 ⋆
            FmpzMpolyBinCapPost st resPtr aPtr bPtr A B (mpolyMul A B) alloc1 allocA allocB
              dRes1 dA dB ⋆ R) (storeMem m1 i64 (resPtr + 16#64) 0#64) := by
          rw [hMulZ]; unfold FmpzMpolyBinCapPost; framecalc using hCtx1
        exact ⟨hstL, (hQ 1#64 st ar1 alloc1 dRes1 _ (Or.inr rfl) hwfSt
          (PoolState.Extends.refl st) hwf1 hExt1 hCons1).1 rfl hPost⟩)
      (fun J0 hJ0 => ?_)
    refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
    fbranch hnvNe hnvEqR
    · have hneNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
      obtain ⟨hs0, hs1, hs2, ar1, dRes1, hwf1, hExt1, hCons1, hmZero⟩ := hDiffNv hneNat
      have hz := hmZero st
      exact ⟨hs0, hs1,
            by wp_unfold; exact hJ0 _ ⟨ar1, 0, dRes1, hwf1, hExt1, hCons1, hs2,
                  by framecalc using hz⟩⟩
    · have heqNat : nvRes = A.nvars := by
        have := congrArg BitVec.toNat hnvEqR; rw [hnvRNat, hnvANat] at this; exact this
      obtain ⟨hs2, hmZero⟩ := hSameNv heqNat
      have hz := hmZero st
      exact hJ0 m ⟨ar, allocRes, dRes, hwfAr, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar dRes, hs2, by framecalc using hz⟩
  · fbranch hla0 hlaNz
    · exact hJz (Or.inl (List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hla0; rw [hlaNat] at this; exact this)))
    · fbranch hlb0 hlbNz
      · exact hJz (Or.inr (List.eq_nil_of_length_eq_zero (by
          have := congrArg BitVec.toNat hlb0; rw [hlbNat] at this; exact this)))
      · have hlaPos : 0 < A.terms.length := by
          have : A.terms.length ≠ 0 := fun h => hlaNz (by rw [h]; rfl); omega
        have hlbPos : 0 < B.terms.length := by
          have : B.terms.length ≠ 0 := fun h => hlbNz (by rw [h]; rfl); omega
        refine ⟨hlbNz, ?_⟩
        fbranch hovf hnoOvf
        · have hFail := fmpzMpolyBinCapPre_to_fail (by framecalc using hm :
            (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _) m)
          exact (hQ 0#64 st ar allocRes dRes m (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
            hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
            (by framecalc using hFail)
        · have hprodLe : A.terms.length * B.terms.length ≤ 0x0FFFFFFF := by
            have h1 : A.terms.length ≤ 0x0FFFFFFF / B.terms.length := by
              dsimp only [Arg.val] at hnoOvf
              rw [BitVec.toNat_udiv, hlaNat, hlbNat] at hnoOvf
              simpa using hnoOvf
            exact Nat.le_trans (Nat.mul_le_mul_right B.terms.length h1)
              (Nat.div_mul_le_self 0x0FFFFFFF B.terms.length)
          have hprodNat : (BitVec.ofNat 64 A.terms.length * BitVec.ofNat 64 B.terms.length).toNat =
              A.terms.length * B.terms.length := by
            rw [BitVec.toNat_mul, hlaNat, hlbNat, Nat.mod_eq_of_lt (by omega)]
          have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
            loadVal_cell64 (by unfold FlintArenaAt at hUnpCtx; framecalc using hUnpCtx)
          have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
            (by framecalc using hUnpCtx : (FlintArenaAt arena ar ⋆ _) m)
          refine ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
          refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
          refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired hwfAr, by framecalc using hmFrm,
                ?_⟩
          dsimp only; intro tmp arF dTmp csT0 esT0 m1 hwfF hExtF
          refine ⟨fun htmp0 hCons0 hm1 => ?_, fun htmpNz hcapLe hesT0Len hConsF hm1 => ?_⟩
          · subst htmp0
            wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            exact mul_cap_alloc_fail (m1 := m1) hwfF hExtF hCons0 (by framecalc using hm1)
              ((hQ 0#64 st ar allocRes dRes _ (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
                hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl)
          · wp_unfold; refine ⟨fun h => absurd h htmpNz, fun _ => ?_⟩
            dsimp only [lift2] at hcapLe
            rw [hprodNat] at hcapLe
            rw [hnvANat] at hesT0Len hm1
            obtain ⟨cT, eT, _, hcsT0Lt, _, _, hesT0BytesLt, hDT, hflatT⟩ :=
              fmpzMpolyBufAt_withDom_unpack (by framecalc using hm1 :
                (WithDom (FmpzMpolyBufAt tmp A.nvars 0 csT0 esT0) dTmp ⋆ _) m1)
            let cap := csT0.length
            have hcsT0Len : csT0.length = cap := rfl
            have hDT' : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
                inRange eT (4 * (cap * A.nvars)) k := by
              intro k; rw [hDT k, hcsT0Len, hesT0Len]
            have hFailOom : ∀ (stl : PoolState) (csL : List (BitVec 64)) (esL : List (BitVec 32))
                (ml : Mem 64), stl.Wf → st.Extends stl → csL.length = cap →
                esL.length = cap * A.nvars →
                (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
                 FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                 FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                 cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                 cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml →
                storeOk ml i64 (arena + 8#64) ∧
                Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
              fun stl csL esL ml hwfL hExtL hcsLL hesLL hml =>
                mul_cap_fail_oom hwfF hExtF hConsF hnvALt hcsT0Lt hDT' hcsLL hesLL hml
                  ((hQ 0#64 stl ar allocRes dRes _ (Or.inl rfl) hwfL hExtL hwfAr
                    (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl)
            let mulLoopInv := fun (i j out : BitVec 64) (ml : Mem 64) =>
              ∃ (stl : PoolState) (rawTs : List MpolyTerm)
                (csL : List (BitVec 64)) (esL : List (BitVec 32)),
                stl.Wf ∧ st.Extends stl ∧
                MpolyMulInv stl A B cap i.toNat j.toNat out.toNat rawTs csL esL ∧
                (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
                 FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                 FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                 cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                 cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml
            fwhile_vars (μ := fun _ i => A.terms.length - i.toNat)
              (inv := fun out i ml => mulLoopInv i 0#64 out ml)
            · rintro ⟨stl, rawTs, csL, esL, hwfL, hExtL, hInv, hml⟩
              have hBackOuter := hBack
              fbranch hiLt hiGe
              · rw [hlaNat] at hiLt
                have hi' : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                fwhile_vars (μ := fun _ j => B.terms.length - j.toNat)
                  (inv := fun out2 j ml2 => mulLoopInv i j out2 ml2)
                · rintro ⟨stl2, rawTs2, csL2, esL2, hwf2, hExt2, hInv2, hml2⟩
                  fbranch hjLt hjGe
                  · rw [hlbNat] at hjLt
                    have hj' : (j + 1#64).toNat = j.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have houtLtCap : out2.toNat < cap := by
                      have h1 := hInv2.2.2.1
                      have h2 : (i.toNat + 1) * B.terms.length ≤ A.terms.length * B.terms.length :=
                        Nat.mul_le_mul_right B.terms.length hiLt
                      rw [Nat.add_mul, Nat.one_mul] at h2; omega
                    have hout' : (out2 + 1#64).toNat = out2.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    obtain ⟨_, _, _, _, _, _, cA2, eA2, hsA2, hlenA2, hdenA2, hldCA2, hldEA2,
                          hldAi2⟩ :=
                      fmpzMpolyBinCapPre_read_a (m := ml2) (by framecalc using hml2)
                    obtain ⟨_, _, _, _, _, _, cB2, eB2, hsB2, hlenB2, hdenB2, hldCB2, hldEB2,
                          hldBi2⟩ :=
                      fmpzMpolyBinCapPre_read_b (m := ml2) (by framecalc using hml2)
                    have hdAi2 : BigInt.Denotes stl2 (hsA2[i.toNat]'(by omega))
                        (A.terms[i.toNat]'hiLt).coeff := by
                      have h := BigIntListDenotes.getElem hdenA2 i.toNat (by omega) (by simp [hiLt])
                      simpa [List.getElem_map] using h
                    have hdBi2 : BigInt.Denotes stl2 (hsB2[j.toNat]'(by omega))
                        (B.terms[j.toNat]'hjLt).coeff := by
                      have h := BigIntListDenotes.getElem hdenB2 j.toNat (by omega) (by simp [hjLt])
                      simpa [List.getElem_map] using h
                    refine ⟨cA2, hldCA2, hsA2[i.toNat]'(by omega), hldAi2 i hiLt,
                      cB2, hldCB2, hsB2[j.toNat]'(by omega), hldBi2 j hjLt, ?_⟩
                    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stl2, (A.terms[i.toNat]'hiLt).coeff, (B.terms[j.toNat]'hjLt).coeff, _,
                      hwf2, hdAi2, hdBi2, by framecalc using hml2, ?_⟩
                    dsimp only; intro cH stl3 ml3 hwf3 hExt23 hcRes hml3
                    have hExt03 := PoolState.Extends.trans hExt2 hExt23
                    have hBin3 :
                      (FmpzMpolyBinCapPre stl3 resPtr aPtr bPtr A B allocRes allocA allocB
                        dRes dA dB ⋆ (BiPool.At pool stl3 ⋆ array64 cT csL2 ⋆ array (t :=
                          i32) eT esL2 ⋆
                        FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                        cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                        cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                        cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml3 := by
                      have h0 : (FmpzMpolyBinCapPre stl2 resPtr aPtr bPtr A B allocRes allocA allocB
                          dRes dA dB ⋆ (BiPool.At pool stl3 ⋆ array64 cT csL2 ⋆ array (t :=
                            i32) eT esL2 ⋆
                          FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                          cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                          cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                          cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml3 := by
                        framecalc using hml3
                      exact sep_mono (fun _ hb => FmpzMpolyBinCapPre.mono hExt23 hb) h0
                    fbranch hc0 hcNz
                    · exact hFailOom stl3 csL2 esL2 ml3 hwf3 hExt03
                        hInv2.2.2.2.2.1 hInv2.2.2.2.2.2.1 (by framecalc using hBin3)
                    · have hdc : BigInt.Denotes stl3 cH
                          ((A.terms[i.toNat]'hiLt).coeff * (B.terms[j.toNat]'hjLt).coeff) :=
                        hcRes.elim (fun h => absurd h hcNz) id
                      fjoin_vars (inv := fun out3 ml4 => mulLoopInv i (j + 1#64) out3 ml4)
                      · intro hInvNext; wp_unfold
                        exact hBack out3 (j + 1#64) ml4 (by omega) hInvNext
                      · fbranch hcNe1 hcEq1
                        · have hldCT : loadVal ml3 i64 tmp = some cT :=
                            loadVal_cell64 (by framecalc using hBin3)
                          obtain ⟨hstC, hml3a⟩ := array64_store_idx_mp (i := out2) (v := cH)
                            (by have := hInv2.2.2.2.2.1; omega)
                            (by framecalc using hBin3 : (array64 cT csL2 ⋆ _) ml3)
                          let tNew : MpolyTerm :=
                            ⟨(A.terms[i.toNat]'hiLt).coeff * (B.terms[j.toNat]'hjLt).coeff,
                             mpolyExpAdd (A.terms[i.toNat]'hiLt).exp (B.terms[j.toNat]'hjLt).exp⟩
                          refine ⟨cT, hldCT, hstC, ?_⟩
                          refine wp_join0 (fun ml3b =>
                              ∃ esL3 : List (BitVec 32),
                                esL3.length = cap * A.nvars ∧
                                (∀ x ∈ tNew.exp, x < 2 ^ 32) ∧
                                esL3.take ((out2.toNat + 1) * A.nvars) =
                                  mpolyEncodeExps (rawTs2 ++ [tNew]) ∧
                                (BiPool.At pool stl3 ⋆ array64 cT (csL2.set out2.toNat cH) ⋆
                                 array (t := i32) eT esL3 ⋆
                                 FmpzMpolyBinCapPre stl3 resPtr aPtr bPtr A B allocRes allocA allocB
                                   dRes dA dB ⋆
                                 FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                                 cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆
                                   cell64 (tmp + 16#64) 0#64 ⋆
                                 cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                                 cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml3b)
                            (fun _ ml3b ⟨esL3, hesL3L, hu32New, hpref3, hml3b⟩ => by
                              simp only [Blocks.get]; wp_unfold
                              have hStep := mpolyMul_inv_step_nz hnvEq hcanA hcanB hcapLe hiLt hjLt
                                hdc hu32New hesL3L hpref3 (mpolyMul_inv_mono hExt23 hInv2)
                              exact hJ (out2 + 1#64) ml3b ⟨stl3, _, _, esL3, hwf3, hExt03,
                                by rw [hj', hout']; exact hStep, hml3b⟩)
                            (fun J1 hJ1 => ?_)
                          fbranch hnvPos hnvZero
                          · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                            have hldET : loadVal (storeMem ml3 i64 (cT + out2 * 8#64) cH)
                                i64 (tmp + 8#64) = some eT :=
                                  loadVal_cell64 (by framecalc using hml3a)
                            obtain ⟨_, _, _, _, _, _, _, eA3, _, _, _, _, hldEA3, _⟩ :=
                              fmpzMpolyBinCapPre_read_a (m :=
                                    storeMem ml3 i64 (cT + out2 * 8#64) cH)
                                (by framecalc using hml3a)
                            obtain ⟨_, _, _, _, _, _, _, eB3, _, _, _, _, hldEB3, _⟩ :=
                              fmpzMpolyBinCapPre_read_b (m :=
                                    storeMem ml3 i64 (cT + out2 * 8#64) cH)
                                (by framecalc using hml3a)
                            refine ⟨eT, hldET, eA3, hldEA3, eB3, hldEB3, ?_⟩
                            wp_unfold; refine wp_call_spec hExpAdd ?_; dsimp only [vals, Arg.val]
                            have hInvEs := hInv2.2.2.2.2.2.1
                            refine fmpzMpolyBinCapPre_focus_expAdd_ab (A := A) (B := B) (capT :=
                              cap)
                              (m := storeMem ml3 i64 (cT + out2 * 8#64) cH)
                              hnvEq hnvGt0 houtLtCap hiLt hjLt hInvEs
                              (by rw [← hcsT0Len, ← hesT0Len]; exact hesT0BytesLt)
                              hldEA3 hldEB3 (by framecalc using hml3a)
                              (fun ds' ml3b hdsL hu32New hdsEq hml3b => ?_)
                              (fun esT' ml3b hesT'L hml3b => ?_)
                            · wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                              obtain ⟨hl', hp'⟩ := mpoly_mul_exps_append_ok (t := tNew)
                                houtLtCap hInvEs hdsL hdsEq hInv2.2.2.2.2.2.2.2.2.2.1
                              exact hJ1 ml3b ⟨_, hl', hu32New, hp', by framecalc using hml3b⟩
                            · wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                              exact hFailOom stl3 (csL2.set out2.toNat cH) esT' ml3b hwf3 hExt03
                                (by simp [hInv2.2.2.2.2.1]) hesT'L (by framecalc using hml3b)
                          · have hnv0 : A.nvars = 0 := by
                              have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                              rw [hnvANat] at this; exact this
                            have htExp0 : tNew.exp = [] := by
                              have hA0 : (A.terms[i.toNat]'hiLt).exp = [] :=
                                List.eq_nil_of_length_eq_zero
                                  ((hcanA.1 _ (List.getElem_mem hiLt)).2.trans hnv0)
                              have hB0 : (B.terms[j.toNat]'hjLt).exp = [] :=
                                List.eq_nil_of_length_eq_zero
                                  (((hcanB.1 _ (List.getElem_mem hjLt)).2.trans hnvEq.symm).trans
                                    hnv0)
                              simp [tNew, hA0, hB0, mpolyExpAdd]
                            have hp0 : esL2.take ((out2.toNat + 1) * A.nvars) =
                                mpolyEncodeExps (rawTs2 ++ [tNew]) := by
                              rw [hnv0, Nat.mul_zero, List.take_zero]
                              symm; apply List.eq_nil_of_length_eq_zero
                              rw [mpolyEncodeExps_length (nv := 0), Nat.mul_zero]
                              intro u hu; rcases List.mem_append.mp hu with h | h
                              · exact (hInv2.2.2.2.2.2.2.1 u h).trans hnv0
                              · simp only [List.mem_singleton] at h; subst h; simp [htExp0]
                            exact hJ1 (storeMem ml3 i64 (cT + out2 * 8#64) cH)
                              ⟨esL2, hInv2.2.2.2.2.2.1, by simp [htExp0], hp0,
                                by framecalc using hml3a⟩
                        · have hcZero :
                            (A.terms[i.toNat]'hiLt).coeff * (B.terms[j.toNat]'hjLt).coeff = 0 :=
                            (BigInt.Denotes.eq_one_iff hdc).mp hcEq1
                          have hStep := mpolyMul_inv_step_zero hiLt hjLt hcZero
                            (mpolyMul_inv_mono hExt23 hInv2)
                          exact hJ out2 ml3 ⟨stl3, rawTs2, csL2, esL2, hwf3, hExt03,
                            by rw [hj']; exact hStep, by framecalc using hBin3⟩
                  · rw [hlbNat] at hjGe
                    have hjEq : j.toNat = B.terms.length := by have := hInv2.2.1; omega
                    rw [hjEq] at hInv2
                    exact hBackOuter out2 (i + 1#64) ml2 (by omega)
                      ⟨stl2, rawTs2, csL2, esL2, hwf2, hExt2,
                       by rw [hi']; exact mpolyMul_inv_next_i hiLt hInv2, hml2⟩
                · wp_unfold; exact hJ out 0#64 ml ⟨stl, rawTs, csL, esL, hwfL, hExtL, hInv, hml⟩
              · rw [hlaNat] at hiGe
                have hiEq : i.toNat = A.terms.length := by have := hInv.1; omega
                rw [hiEq] at hInv
                obtain ⟨hstL, hCanonMul, hpackRaw⟩ := mul_cap_pack_raw hnvEq hcanA hcanB hnvALt
                  hcsT0Lt hcapLe hDT' hInv hml
                refine ⟨hstL, ?_⟩
                refine wp_call_spec hSort ?_; dsimp only [vals, Arg.val, lift2]
                refine ⟨pool, arena, stl, arF, ⟨A.nvars, rawTs⟩, cap, dTmp,
                  MemDom ar.retired ⋆
                  FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R,
                  hwfL, hwfF, hpackRaw, ?_⟩
                dsimp only; intro rcS stlS mS hrcS hwfS hExtLS
                have hExt0S := PoolState.Extends.trans hExtL hExtLS
                refine ⟨fun h1 hmS => ?_, fun h0 hmS => ?_⟩
                · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                  rw [hCanonMul] at hmS
                  obtain ⟨nvRes, hnvRLt, hallocRLt, hMulLenLt, hldNvR, hldAlR, hldLenT, hExtRes⟩ :=
                    mul_cap_post_sort_read hExtLS hmS
                  have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
                  have hallocRNat : (BitVec.ofNat 64 allocRes).toNat = allocRes := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hMulLenNat : (BitVec.ofNat 64 (mpolyMul A B).terms.length).toNat =
                      (mpolyMul A B).terms.length := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  refine wp_join0_same (nvRes ≠ A.nvars ∨ allocRes < (mpolyMul A B).terms.length)
                    (fun _ _ => ?_) (fun Jst hJst => ?_)
                  · wp_unfold
                    have hEmpty : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom (fun _ =>
                      False) ⋆
                        WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
                        WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
                        FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆
                          R)) mS := by
                      rw [memDom_empty]; framecalc using hExtRes
                    obtain ⟨cT', eT', ar', dRes', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
                      hwf', hExt', hCons', hmPost⟩ :=
                      fmpzMpolyBinCap_steal_tmp hwfF hExtF (by intro k; simpa using hConsF k) hEmpty
                    have hMulNv : (mpolyMul A B).nvars = A.nvars := rfl
                    rw [hMulNv] at hmPost
                    have hCtx' := mpolyCtxPtrs_pack (m := storeMem (storeMem (storeMem (storeMem
                        (storeMem mS i64 resPtr cT') i64 (resPtr + 8#64) eT')
                        i64 (resPtr + 16#64) (BitVec.ofNat 64 (mpolyMul A B).terms.length))
                        i64 (resPtr + 24#64) (BitVec.ofNat 64 cap))
                        i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars))
                      (by framecalc using hmPost)
                    exact ⟨cT', h0, hs0, eT', h1, hs1,
                      BitVec.ofNat 64 (mpolyMul A B).terms.length, h2, hs2,
                      BitVec.ofNat 64 cap, h3, hs3, hs4,
                      (hQ 1#64 stlS ar' cap dRes' _ (Or.inr rfl) hwfS hExt0S hwf' hExt' hCons').1
                        rfl (by framecalc using hCtx')⟩
                  · wp_unfold; refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
                    fbranch hnvR_eq hnvR_ne
                    · have hnvREqNat : nvRes = A.nvars := by
                        have := congrArg BitVec.toNat hnvR_eq; rw [hnvRNat, hnvANat] at this;
                          exact this
                      refine ⟨BitVec.ofNat 64 allocRes, hldAlR,
                        BitVec.ofNat 64 (mpolyMul A B).terms.length, hldLenT, ?_⟩
                      fbranch halGe halLt
                      · have halGeNat : (mpolyMul A B).terms.length ≤ allocRes := by
                          rw [hallocRNat, hMulLenNat] at halGe; omega
                        obtain ⟨hNeTmp, hUnaryPre⟩ := mul_cap_copy_pre hExtRes
                        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                        refine ⟨stlS, arF, mpolyMul A B, nvRes, allocRes, cap, dRes, dTmp,
                          MemDom ar.retired ⋆
                          FmpzMpolyBinCapRest stlS resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆ R,
                          hwfS, hwfF, hUnaryPre, ?_⟩
                        dsimp only; intro rcSet arSet allocSet dResSet mSet _ _ _ _ hNoRealloc
                        have ⟨hrc1, harEq, hdEq, halEq⟩ := hNoRealloc
                          (Or.inr ⟨by dsimp [mpolyMul, mpolyCanon]; exact hnvREqNat, halGeNat⟩)
                        refine ⟨fun _ hmSet => ?_,
                              fun h0 _ => absurd (hrc1.symm.trans h0) (by decide)⟩
                        subst arSet; subst dResSet; subst allocSet
                        obtain ⟨hstTop, hPost⟩ := mul_cap_copy_finish hNeTmp hwfF hExtF hConsF hmSet
                        exact ⟨hstTop, (hQ 1#64 stlS ar allocRes dRes _ (Or.inr rfl) hwfS hExt0S
                          hwfAr (ArenaState.Extends.refl ar)
                          (ArenaState.Conserves.refl ar dRes)).1 rfl hPost⟩
                      · exact hJst (Or.inr (by rw [hallocRNat, hMulLenNat] at halLt; omega))
                    · exact hJst (Or.inl (fun h => hnvR_ne (by rw [h])))
                · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                  obtain ⟨hstTop, hFail'⟩ := mul_cap_sort_fail hExtLS hwfF hExtF hConsF hmS
                  exact ⟨hstTop, (hQ 0#64 stlS ar allocRes dRes _ (Or.inl rfl) hwfS hExt0S hwfAr
                    (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl hFail'⟩
            · wp_unfold
              exact hJ 0#64 0#64 m1 ⟨st, [], csT0, esT0, hwfSt, PoolState.Extends.refl st,
                mpolyMul_inv_init hcsT0Len (by rw [hcsT0Len] at hesT0Len; exact hesT0Len),
                by rw [hcsT0Len] at hflatT; framecalc using hflatT⟩

private theorem fmpz_mpoly_mul_disj_wp (Γ : Env)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hExpAdd : Γ.Has "mpoly_exp_add" mpolyExpAddSpec)
    (hSort : Γ.Has "fmpz_mpoly_sort_combine" fmpzMpolySortCombineSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec) :
    ∀ xs m Q X, fmpzMpolyMulDisjSpec xs m Q X → Func.wp Γ fmpz_mpoly_mul.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hnvLt, hm, hQ⟩
  obtain ⟨pool, arena,
        hm1⟩ := mpolyCtxAt_to_ptrs (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocRes, allocA, allocB, dA, dB, hNeRA, hNeRB, hNeAB, hPre⟩ :=
    fmpzMpolyBinCapPre_of_disj hnvLt (by rw [← hnvEq]; exact hnvLt)
      (by framecalc using hm1 :
        (WithDom (FmpzMpolySlot res) dRes ⋆ FmpzMpolyAt st a A ⋆ FmpzMpolyAt st b B ⋆ _) m)
  refine fmpz_mpoly_mul_cap_wp Γ hAllocTemp hMulOom hExpAdd hSort hSet (ctx, res, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
     hwfSt, hwfAr, hnvEq, by framecalc using hPre, ?_⟩
  intro rc st' ar' allocRes' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons'
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · subst h1
    unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
    simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
    have hC :=
      mpolyCtxPtrs_to_at (by framecalc using hm' : (MpolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have hR' := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
      (by framecalc using hC : (WithDom (FmpzMpolyAtCap st' res (mpolyMul A B) allocRes') dRes' ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hA' := sep_mono (P' := FmpzMpolyAt st' a A) (fun _ ha => fmpzMpolyAtCap_to_at ha.1)
      (by framecalc using hR' : (WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAt st' res (mpolyMul A B)) dRes' ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hB' := sep_mono (P' := FmpzMpolyAt st' b B) (fun _ hb => fmpzMpolyAtCap_to_at hb.1)
      (by framecalc using hA' : (WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAt st' res (mpolyMul A B)) dRes' ⋆
         FmpzMpolyAt st' a A ⋆ R)) m')
    exact (hQ 1#64 st' ar' dRes' m' (Or.inr rfl) hwfSt' hExtSt' hwfAr' hExtAr' hCons').1 rfl
      (by framecalc using hB')
  · subst h0
    unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
    simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
    have hC :=
      mpolyCtxPtrs_to_at (by framecalc using hm' : (MpolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have hR' := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
      (by framecalc using hC : (WithDom (FmpzMpolySlotCap res allocRes') dRes' ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hA' := sep_mono (P' := FmpzMpolyAt st' a A) (fun _ ha => fmpzMpolyAtCap_to_at ha.1)
      (by framecalc using hR' : (WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hB' := sep_mono (P' := FmpzMpolyAt st' b B) (fun _ hb => fmpzMpolyAtCap_to_at hb.1)
      (by framecalc using hA' : (WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆
         FmpzMpolyAt st' a A ⋆ R)) m')
    exact (hQ 0#64 st' ar' dRes' m' (Or.inl rfl) hwfSt' hExtSt' hwfAr' hExtAr' hCons').2 rfl
      (by framecalc using hB')

/-- `fmpz_mpoly_mul(ctx, res, a, b) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe `BinCap`). -/
theorem fmpz_mpoly_mul_wp (Γ : Env)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hExpAdd : Γ.Has "mpoly_exp_add" mpolyExpAddSpec)
    (hSort : Γ.Has "fmpz_mpoly_sort_combine" fmpzMpolySortCombineSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec) :
    ∀ xs m Q X, fmpzMpolyMulFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_mul.body xs m Q X :=
  fun xs m Q X h => h.elim
    (fmpz_mpoly_mul_disj_wp Γ hAllocTemp hMulOom hExpAdd hSort hSet xs m Q X)
    (fmpz_mpoly_mul_cap_wp Γ hAllocTemp hMulOom hExpAdd hSort hSet xs m Q X)

end

end LeanQbe.T.Examples.Flint.Proofs
