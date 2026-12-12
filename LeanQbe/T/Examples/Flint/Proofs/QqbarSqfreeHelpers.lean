/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarCore
public import LeanQbe.T.Examples.Flint.Proofs.QqbarFactor
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# Pure Math, Heap, & CPS Helpers for `qqbar_select_sqfree_factor` (Fn `41`)

Helper module keeping `Proofs/QqbarSqfree.lean` crisp (`<= 450` LOC/decl, `<= 100` cols/line,
`<= std3`, `0` `sorry`).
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
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Math: Radical Equivalence & Musser Squarefree Step -/

theorem sq_nonconst_of_root {P : FmpzPoly} {z : CComplex}
    (hnorm : zPolyIsNormal P) (hne : P ≠ []) (hroot : evalZPolyC P z = (0, 0)) :
    2 ≤ P.length := by
  apply Classical.byContradiction; intro hlt
  have h1 : P.length = 1 := by
    have : 1 ≤ P.length := List.length_pos_iff.mpr hne; omega
  rcases P with _ | ⟨c, _ | _⟩ <;> simp at h1
  have hcnz : c ≠ 0 := by
    have hl := zPolyIsNormal_last_ne_zero hnorm (by simp); simpa using hl
  rw [evalZPolyC_eq_evalZPolyComplex] at hroot
  have hev : evalZPolyComplex [c] z = (CReal.ofRat (c : Rat), 0) := by
    unfold evalZPolyComplex evalComplexPoly; simp
    change CComplex.cAdd (CReal.ofRat (c : Rat), 0) (CComplex.cMul z CComplex.zero) = _
    rw [CComplex.cMul_zero, CComplex.cAdd_zero]
  rw [hev] at hroot
  exact hcnz (Rat.intCast_inj.mp (CReal.ofRat_inj.mp (congrArg Prod.fst hroot)))

theorem sq_zPolyScale_ne_nil {c : Int} {P : FmpzPoly}
    (hc : c ≠ 0) (hnorm : zPolyIsNormal P) (hne : P ≠ []) :
    zPolyScale c P ≠ [] ∧ (zPolyScale c P).length = P.length := by
  have hml := (zPolyMul_lead_length (a := [c]) (b := P)
    (zPolyIsNormal_of_last_ne_zero (Or.inr (by simpa))) hnorm (by simp) hne).1
  have hP1 : 1 ≤ P.length := List.length_pos_iff.mpr hne
  have heq : zPolyScale c P = zPolyMul [c] P := by
    have h := zPolyNormalise_eq_of_eval_complex (a := zPolyScale c P) (b := zPolyMul [c] P)
      fun z => by
        rw [evalZPolyComplex_scale, evalZPolyComplex_mul]
        have h1 : evalZPolyComplex [c] z = CComplex.ofRat (c : Rat) := by
          unfold evalZPolyComplex evalComplexPoly; simp
          change CComplex.cAdd (CReal.ofRat (c : Rat), 0) (CComplex.cMul z CComplex.zero) = _
          rw [CComplex.cMul_zero, CComplex.cAdd_zero]; rfl
        rw [h1]
    have hscN : zPolyNormalise (zPolyScale c P) = zPolyScale c P := by
      unfold zPolyScale; exact zPolyNormalise_idemp _
    have hmulN : zPolyNormalise (zPolyMul [c] P) = zPolyMul [c] P := by
      unfold zPolyMul; exact zPolyNormalise_idemp _
    rw [hscN, hmulN] at h; exact h
  rw [heq]; refine ⟨fun h0 => by rw [h0] at hml; simp at hml; omega, by simp at hml; omega⟩

theorem sq_prim_len {P : FmpzPoly} (hnorm : zPolyIsNormal P) (hne : P ≠ []) :
    zPolyPrimitivePart P ≠ [] ∧ zPolyIsNormal (zPolyPrimitivePart P) ∧
      (zPolyPrimitivePart P).length = P.length := by
  have hneN : zPolyNormalise P ≠ [] := by rw [← hnorm]; exact hne
  have hpr := zPolyPrimitivePart_props hneN
  have hsc := zPolyScale_content_primitivePart P; dsimp only at hsc
  rw [← hnorm] at hsc
  let d : Int := if zPolyLead P < 0 then -(zPolyContent P : Int) else (zPolyContent P : Int)
  have hd : d ≠ 0 := by
    have hp := zPolyContent_pos hneN; dsimp only [d]; split <;> omega
  have hlen := (sq_zPolyScale_ne_nil hd hpr.1.1 hpr.1.2.1).2
  change (zPolyScale d (zPolyPrimitivePart P)).length = _ at hlen
  rw [hsc] at hlen
  exact ⟨hpr.1.2.1, hpr.1.1, hlen.symm⟩

theorem sq_div_len {A B Q : FmpzPoly}
    (hBn : zPolyIsNormal B) (hQn : zPolyIsNormal Q)
    (hAne : A ≠ []) (hBne : B ≠ []) (hmul : zPolyMul Q B = A) :
    Q ≠ [] ∧ Q.length + B.length - 1 = A.length := by
  have hQne : Q ≠ [] := fun h0 => by rw [h0, zPolyZero_mul] at hmul; exact hAne hmul.symm
  have hml := zPolyMul_lead_length hQn hBn hQne hBne
  rw [hmul] at hml
  exact ⟨hQne, hml.1.symm⟩

theorem sq_rad_root_iff {P G0 Rad0 : FmpzPoly}
    (hPnorm : zPolyIsNormal P) (hPne : P ≠ [])
    (hG0 : zPolyIsGcd G0 P (zPolyDeriv P))
    (hRad0Norm : zPolyIsNormal Rad0)
    (hRad0 : zPolyMul Rad0 (zPolyPrimitivePart G0) = P) :
    let G := zPolyPrimitivePart G0
    let Rad := zPolyPrimitivePart Rad0
    G ≠ [] ∧ zPolyIsNormal G ∧ G.length ≤ P.length ∧
    Rad ≠ [] ∧ zPolyIsNormal Rad ∧ Rad.length ≤ P.length ∧
    (∀ z : CComplex, evalZPolyC Rad z = (0, 0) ↔ evalZPolyC P z = (0, 0)) := by
  intro G Rad
  obtain ⟨Q, hQ⟩ := hG0.2.2.1
  rw [← hPnorm] at hQ
  have hG0ne : G0 ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hQ; exact hPne hQ
  obtain ⟨hGne, hGnorm, hGlenEq⟩ := sq_prim_len hG0.1 hG0ne
  have hQne : zPolyNormalise Q ≠ [] := fun h0 => by
    rw [← zPolyMul_normalise_left, h0, zPolyZero_mul] at hQ; exact hPne hQ
  have hG0len : G0.length ≤ P.length := by
    have hml := zPolyMul_lead_length (zPolyIsNormal_normalise Q) hG0.1 hQne hG0ne
    rw [zPolyMul_normalise_left, ← hQ] at hml
    have : 1 ≤ (zPolyNormalise Q).length := List.length_pos_iff.mpr hQne; omega
  obtain ⟨hRad0Ne, hRad0Len⟩ := sq_div_len hGnorm hRad0Norm hPne hGne hRad0
  obtain ⟨hRadNe, hRadNorm, hRadLenEq⟩ := sq_prim_len hRad0Norm hRad0Ne
  have hG1 : 1 ≤ G.length := List.length_pos_iff.mpr hGne
  have hGlenP : G.length ≤ P.length := by dsimp only [G]; omega
  have hRadLenP : Rad.length ≤ P.length := by
    dsimp only [Rad, G] at hRadLenEq hG1 ⊢; omega
  refine ⟨hGne, hGnorm, hGlenP, hRadNe, hRadNorm, hRadLenP, fun z => ?_⟩
  have hG0lead : 0 < zPolyLead G0 := by
    rcases hG0.2.1 with h0 | hpos; exact absurd h0 hG0ne; exact hpos
  have hsc := zPolyScale_content_primitivePart G0; dsimp only at hsc
  have hnotneg : ¬ zPolyLead G0 < 0 := by omega
  simp only [hnotneg, ↓reduceIte] at hsc; rw [← hG0.1] at hsc
  have hMulEq : zPolyMul Rad0 G = zPolyMul (zPolyScale (zPolyContent G0 : Int) Q) G := by
    rw [hRad0, hQ]
    have h := zPolyNormalise_eq_of_eval_complex
      (a := zPolyMul Q G0) (b := zPolyMul (zPolyScale (zPolyContent G0 : Int) Q) G)
      fun w => by
        rw [evalZPolyComplex_mul, evalZPolyComplex_mul, evalZPolyComplex_scale, ← hsc,
          evalZPolyComplex_scale]
        grind
    have hm1 : zPolyNormalise (zPolyMul Q G0) = zPolyMul Q G0 := by
      unfold zPolyMul; exact zPolyNormalise_idemp _
    have hm2 : zPolyNormalise (zPolyMul (zPolyScale (zPolyContent G0 : Int) Q) G) =
        zPolyMul (zPolyScale (zPolyContent G0 : Int) Q) G := by
      unfold zPolyMul; exact zPolyNormalise_idemp _
    rw [hm1, hm2] at h; exact h
  have hCanc := zPolyMul_cancel_right (by rw [← hGnorm]; exact hGne) hMulEq
  have hEqEval : evalZPolyComplex Rad0 z =
      CComplex.ofRat ((zPolyContent G0 : Int) : Rat) * evalZPolyComplex Q z := by
    rw [← evalZPolyComplex_normalise Rad0, hCanc, evalZPolyComplex_normalise,
      evalZPolyComplex_scale]
  have hcPos : 0 < zPolyContent G0 := zPolyContent_pos (by rw [← hG0.1]; exact hG0ne)
  have hcNz : CComplex.ofRat ((zPolyContent G0 : Int) : Rat) ≠ (0, 0) := fun h0 => by
    have hq := CReal.ofRat_inj.mp (congrArg Prod.fst h0)
    have hi : ((zPolyContent G0 : Int)) = 0 := Rat.intCast_inj.mp hq
    omega
  rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex, zPolyPrimitivePart_root_iff,
    hEqEval, ← zPoly_sqfree_rad_root_iff hPnorm hPne hG0 hQ.symm z]
  constructor
  · intro h0; rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
    · exact absurd h1 hcNz
    · exact h2
  · intro h0; rw [h0]; change _ * (0 : CComplex) = 0; grind

theorem sq_musser_step_math {W G Y0 Fk0 : FmpzPoly}
    (hWnorm : zPolyIsNormal W) (hWne : W ≠ [])
    (hY0 : zPolyIsGcd Y0 W G)
    (hFk0Norm : zPolyIsNormal Fk0)
    (hFk0 : zPolyMul Fk0 (zPolyPrimitivePart Y0) = W) :
    let Y := zPolyPrimitivePart Y0
    let Fk := zPolyPrimitivePart Fk0
    Y ≠ [] ∧ zPolyIsNormal Y ∧ Y.length ≤ W.length ∧
    Fk ≠ [] ∧ zPolyIsNormal Fk ∧ Fk.length ≤ W.length ∧
    Fk.length + Y.length - 1 = W.length ∧
    (∀ w : CComplex, evalZPolyC W w = (0, 0) ↔
      evalZPolyC Fk w = (0, 0) ∨ evalZPolyC Y w = (0, 0)) := by
  intro Y Fk
  obtain ⟨Qw, hQw⟩ := hY0.2.2.1
  rw [← hWnorm] at hQw
  have hY0ne : Y0 ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hQw; exact hWne hQw
  obtain ⟨hYne, hYnorm, _⟩ := sq_prim_len hY0.1 hY0ne
  obtain ⟨hFk0Ne, hFk0Len⟩ := sq_div_len hYnorm hFk0Norm hWne hYne hFk0
  obtain ⟨hFkNe, hFkNorm, hFkLenEq⟩ := sq_prim_len hFk0Norm hFk0Ne
  have hY1 : 1 ≤ Y.length := List.length_pos_iff.mpr hYne
  have hFk1 : 1 ≤ Fk.length := List.length_pos_iff.mpr hFkNe
  have hFk0Eq : Fk.length = Fk0.length := hFkLenEq
  have hSum : Fk.length + Y.length - 1 = W.length := by
    dsimp only [Y, Fk] at hFk0Eq ⊢; omega
  refine ⟨hYne, hYnorm, by omega, hFkNe, hFkNorm, by omega, hSum, fun w => ?_⟩
  rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex,
    evalZPolyC_eq_evalZPolyComplex, zPolyPrimitivePart_root_iff, ← hFk0, evalZPolyComplex_mul]
  exact CComplex.cMul_eq_zero_iff

theorem sq_biList_len {st : PoolState} {hs : List (BitVec 64)} {zs : List Int}
    (hden : BigIntListDenotes st hs zs) : hs.length = zs.length := by
  induction hs generalizing zs with
  | nil => cases zs with | nil => rfl | cons _ _ => exact False.elim hden
  | cons _ hs ih =>
    cases zs with
    | nil => exact False.elim hden
    | cons _ zs => simp [ih hden.2]

theorem sq_biList_getElem {st : PoolState} {hs : List (BitVec 64)} {zs : List Int}
    (hden : BigIntListDenotes st hs zs) (i : Nat) (hi : i < hs.length) :
    BigInt.Denotes st (hs[i]'hi) (zs[i]'(by rw [← sq_biList_len hden]; exact hi)) := by
  induction hs generalizing zs i with
  | nil => simp at hi
  | cons h hs ih =>
    cases zs with
    | nil => exact False.elim hden
    | cons z zs =>
      cases i with
      | zero => exact hden.1
      | succ j => exact ih hden.2 j (Nat.lt_of_succ_lt_succ hi)

theorem sq_biList_of_forall {st : PoolState} {ws : List (BitVec 64)} {zs : List Int}
    (hlen : ws.length = zs.length)
    (hall : ∀ i (hi : i < ws.length), BigInt.Denotes st (ws[i]'hi) (zs[i]'(by omega))) :
    BigIntListDenotes st ws zs := by
  induction ws generalizing zs with
  | nil => cases zs with | nil => trivial | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      exact ⟨hall 0 (by simp),
        ih (by simp at hlen; exact hlen) fun i hi => hall (i + 1) (by simp; omega)⟩

theorem sq_excl_root_at {Fs : List FmpzPoly} {z0 : CComplex} {idx : Nat}
    (hex : ∃ i, ∃ hi : i < Fs.length, evalZPolyC (Fs[i]'hi) z0 = (0, 0))
    (hoth : ∀ i (hi : i < Fs.length), i ≠ idx → evalZPolyC (Fs[i]'hi) z0 ≠ (0, 0))
    (hidx : idx < Fs.length) :
    evalZPolyC (Fs[idx]'hidx) z0 = (0, 0) := by
  obtain ⟨i, hi, hrt⟩ := hex
  by_cases heq : i = idx
  · subst heq; exact hrt
  · exact absurd hrt (hoth i hi heq)

/-! ## 2. Optional Arena Allocations, `FacsArrayAt`, & Aliasing-Safe Helpers -/

theorem q_sq_poly_info {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P alloc) d ⋆ R) m) :
    zPolyIsNormal P ∧ P.length ≤ alloc ∧ alloc < 2 ^ 58 ∧
      loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 P.length) := by
  obtain ⟨m1, m2, hu, hd, hL, hR⟩ := sep_iff.mp (withDom_elim hm)
  obtain ⟨hNorm, cPtr, hs, tail, hlen, hal, hlt, _, hcells⟩ := hL
  have hcells' : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hcells, hR⟩
  exact ⟨hNorm, by omega, hlt, loadVal_cell64 (by framecalc using hcells')⟩

theorem sq_poly_reads_all {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P alloc) d ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs : List (BitVec 64)),
      zPolyIsNormal P ∧ hs.length = P.length ∧ P.length ≤ alloc ∧ alloc < 2 ^ 58 ∧
      BigIntListDenotes st hs P ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 P.length) ∧
      (∀ i (hi : i < hs.length), loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * i)) = some hs[i]) := by
  have h1 := withDom_elim hm
  obtain ⟨hNorm, hle, hlt, _⟩ := q_sq_poly_info hm
  obtain ⟨cPtr, hs, _, _, hlen, _, _, hden, hldC, hldLen, _, hldE⟩ :=
    fmpzPolyAtCap_reads (m := m) h1
  exact ⟨cPtr, hs, hNorm, hlen, hle, hlt, hden, hldC, hldLen, hldE⟩

theorem sq_slot_at_ne {st : PoolState} {p q : BitVec 64} {P : FmpzPoly} {a1 a2 : Nat}
    {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p a1) d1 ⋆ WithDom (FmpzPolyAtCap st q P a2) d2 ⋆ R) m) :
    p ≠ q := by
  intro hEq; subst hEq
  have h1 := withDom_elim (by framecalc using hm : (WithDom (FmpzPolySlotCap p a1) d1 ⋆ _) m)
  have h2 := withDom_elim (by framecalc using h1 : (WithDom (FmpzPolyAtCap st p P a2) d2 ⋆ _) m)
  obtain ⟨m1, m2, hu, hd, ⟨n1, ws1, _, c1, _, _, hB⟩, hm2⟩ := sep_iff.mp
    (by framecalc using h2 : (FmpzPolySlotCap p a1 ⋆ (FmpzPolyAtCap st p P a2 ⋆ R)) m)
  have hflat : (cell64 p c1 ⋆ FmpzPolyAtCap st p P a2 ⋆
      (cell64 (p + 8#64) (BitVec.ofNat 64 n1) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
       array64 c1 ws1 ⋆ R)) m := by
    have h0 : ((cell64 p c1 ⋆ (cell64 (p + 8#64) (BitVec.ofNat 64 n1) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 c1 ws1)) ⋆
        (FmpzPolyAtCap st p P a2 ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, by framecalc using hB, hm2⟩
    framecalc using h0
  obtain ⟨c2, _, _, _, _, _, _, _, h4⟩ := fmpzPolyAtCap_unpack
    (by framecalc using hflat : (FmpzPolyAtCap st p P a2 ⋆ _) m)
  exact cell64_sep_ne (by framecalc using h4 : (cell64 p c1 ⋆ cell64 p c2 ⋆ _) m) rfl

@[expose] def SqOptZp (ptr : BitVec 64) (c : Nat) (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  if ptr = 0#64 then fun m => (∀ k, ¬ d k) ∧ emp m
  else fun m => d = inRange ptr (24 + 8 * c) ∧ ∃ ws : List (BitVec 64),
    ws.length = c ∧ WithDom (FmpzPolyBufAt ptr 0 ws) (inRange ptr (24 + 8 * c)) m

theorem sqOptZp_of_alloc {arena ptr : BitVec 64} {ar0 ar1 : ArenaState} {cap : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hRes :
      (ptr = 0#64 ∧ ar0.Conserves ar1 (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arena ar1 ⋆ R) m1) ∨
      (ptr = ar0.bufPtr + BitVec.ofNat 64 ar0.top ∧ ptr ≠ 0#64 ∧
       ar1 = ar0.bump (24 + 8 * (if cap.toNat = 0 then 1 else cap.toNat)) ∧
       ∃ ws : List (BitVec 64), ws.length = (if cap.toNat = 0 then 1 else cap.toNat) ∧
         (FlintArenaAt arena ar1 ⋆
          WithDom (FmpzPolyBufAt ptr 0 ws)
            (inRange ptr (24 + 8 * (if cap.toNat = 0 then 1 else cap.toNat))) ⋆ R) m1)) :
    let c := if cap.toNat = 0 then 1 else cap.toNat
    ∃ d : BitVec 64 → Prop,
      (∀ k, (d k ∨ ar1.retired k) ↔
        (ar0.retired k ∨ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top)
          (ar1.top - ar0.top) k)) ∧
      (FlintArenaAt arena ar1 ⋆ SqOptZp ptr c d ⋆ R) m1 := by
  let c := if cap.toNat = 0 then 1 else cap.toNat
  rcases hRes with ⟨rfl, hC, hm1⟩ | ⟨hpEq, hpNe, har1Eq, ws, hwsL, hm1⟩
  · refine ⟨fun _ => False, fun k => ?_, ?_⟩
    · have hc := hC k; simp only [false_or, ArenaState.Delta] at hc ⊢; exact hc
    · have h0 : (emp ⋆ (FlintArenaAt arena ar1 ⋆ R)) m1 := by framecalc using hm1
      have h1 := sep_mono (P' := SqOptZp 0#64 c (fun _ => False))
        (fun _ h => by dsimp only [SqOptZp]; simp only [↓reduceIte]; exact ⟨fun _ h' => h', h⟩) h0
      framecalc using h1
  · refine ⟨inRange ptr (24 + 8 * c), fun k => ?_, ?_⟩
    · rw [har1Eq, hpEq]; simp only [ArenaState.bump, Nat.add_sub_cancel_left]
      exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
    · have h1 := sep_mono (P' := SqOptZp ptr c (inRange ptr (24 + 8 * c)))
        (fun _ h => by
          dsimp only [SqOptZp]; simp only [hpNe, ↓reduceIte]; exact ⟨trivial, ws, hwsL, h⟩)
        (by framecalc using hm1 :
          (WithDom (FmpzPolyBufAt ptr 0 ws) (inRange ptr (24 + 8 * c)) ⋆ _) m1)
      framecalc using h1

theorem sqOptZp_to_memDom {ptr : BitVec 64} {c : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (SqOptZp ptr c d ⋆ R) m) : (MemDom d ⋆ R) m := by
  refine sep_mono (P' := MemDom d) (fun m1 h => ?_) hm
  unfold SqOptZp at h
  by_cases h0 : ptr = 0#64
  · simp only [h0, ↓reduceIte] at h
    have hE := q_factor_memDom_emp h.2
    intro k; rw [hE k]; exact ⟨False.elim, h.1 k⟩
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨rfl, _, _, _, hd⟩ := h; exact hd

theorem sqOptZp_unpack_ne {ptr : BitVec 64} {c : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : ptr ≠ 0#64) (hm : (SqOptZp ptr c d ⋆ R) m) :
    d = inRange ptr (24 + 8 * c) ∧ ∃ ws : List (BitVec 64), ws.length = c ∧
      (WithDom (FmpzPolyBufAt ptr 0 ws) d ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hL, hR⟩ := sep_iff.mp hm
  unfold SqOptZp at hL; simp only [hne, ↓reduceIte] at hL
  obtain ⟨rfl, ws, hwsL, hw⟩ := hL
  exact ⟨rfl, ws, hwsL, sep_iff.mpr ⟨m1, m2, hu, hd, hw, hR⟩⟩

@[expose] def SqOptReg (ptr : BitVec 64) (n : Nat) (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  if ptr = 0#64 then fun m => (∀ k, ¬ d k) ∧ emp m
  else fun m => d = inRange ptr n ∧ region ptr n m

theorem sqOptReg_of_alloc {arena ptr : BitVec 64} {ar0 : ArenaState} {al : Nat}
    {R : Mem 64 → Prop} {m1 : Mem 64} (hwf0 : ar0.Wf)
    (hRes :
      (ptr = 0#64 ∧ (FlintArenaAt arena ar0 ⋆ R) m1) ∨
      (ptr = ar0.bufPtr + BitVec.ofNat 64 ar0.top ∧ ptr ≠ 0#64 ∧ al ≤ ar0.cap - ar0.top ∧
       (ar0.bump al).Wf ∧ ar0.Extends (ar0.bump al) ∧
       (FlintArenaAt arena (ar0.bump al) ⋆ region ptr al ⋆ R) m1)) :
    ∃ (ar1 : ArenaState) (d : BitVec 64 → Prop),
      ar1.Wf ∧ ar0.Extends ar1 ∧
      (∀ k, (d k ∨ ar1.retired k) ↔
        (ar0.retired k ∨ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top)
          (ar1.top - ar0.top) k)) ∧
      (FlintArenaAt arena ar1 ⋆ SqOptReg ptr al d ⋆ R) m1 := by
  rcases hRes with ⟨rfl, hm1⟩ | ⟨hpEq, hpNe, _, hwf1, hExt1, hm1⟩
  · refine ⟨ar0, fun _ => False, hwf0, ArenaState.Extends.refl ar0, fun k => ?_, ?_⟩
    · simp only [Nat.sub_self, false_or]
      exact ⟨Or.inl, fun h => h.elim id fun h' => False.elim (by unfold inRange at h'; omega)⟩
    · have h0 : (emp ⋆ (FlintArenaAt arena ar0 ⋆ R)) m1 := by framecalc using hm1
      have h1 := sep_mono (P' := SqOptReg 0#64 al (fun _ => False))
        (fun _ h => by dsimp only [SqOptReg]; simp only [↓reduceIte]; exact ⟨fun _ h' => h', h⟩) h0
      framecalc using h1
  · refine ⟨ar0.bump al, inRange ptr al, hwf1, hExt1, fun k => ?_, ?_⟩
    · rw [hpEq]; simp only [ArenaState.bump, Nat.add_sub_cancel_left]
      exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
    · have h1 := sep_mono (P' := SqOptReg ptr al (inRange ptr al))
        (fun _ h => by dsimp only [SqOptReg]; simp only [hpNe, ↓reduceIte]; exact ⟨trivial, h⟩)
        (by framecalc using hm1 : (region ptr al ⋆ _) m1)
      framecalc using h1

theorem sqOptReg_to_memDom {ptr : BitVec 64} {n : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : n ≤ 2 ^ 64)
    (hm : (SqOptReg ptr n d ⋆ R) m) : (MemDom d ⋆ R) m := by
  refine sep_mono (P' := MemDom d) (fun m1 h => ?_) hm
  unfold SqOptReg at h
  by_cases h0 : ptr = 0#64
  · simp only [h0, ↓reduceIte] at h
    have hE := q_factor_memDom_emp h.2
    intro k; rw [hE k]; exact ⟨False.elim, h.1 k⟩
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨rfl, hreg⟩ := h; exact region_to_memDom hn hreg

theorem sqOptReg_unpack_ne {ptr : BitVec 64} {n : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : ptr ≠ 0#64) (hm : (SqOptReg ptr n d ⋆ R) m) :
    d = inRange ptr n ∧ (region ptr n ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hL, hR⟩ := sep_iff.mp hm
  unfold SqOptReg at hL; simp only [hne, ↓reduceIte] at hL
  obtain ⟨rfl, hreg⟩ := hL
  exact ⟨rfl, sep_iff.mpr ⟨m1, m2, hu, hd, hreg, hR⟩⟩

theorem sq_cov_combine {ar0 ar1 ar2 : ArenaState} {d1 d2 : BitVec 64 → Prop}
    (hwf2 : ar2.Wf) (hExt1 : ar0.Extends ar1) (hExt2 : ar1.Extends ar2)
    (hc1 : ∀ k, (d1 k ∨ ar1.retired k) ↔
      (ar0.retired k ∨ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) k))
    (hc2 : ∀ k, (d2 k ∨ ar2.retired k) ↔
      (ar1.retired k ∨ inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (ar2.top - ar1.top) k)) :
    ∀ k, ((d1 k ∨ d2 k) ∨ ar2.retired k) ↔
      (ar0.retired k ∨ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar2.top - ar0.top) k) := by
  intro k
  have h12 : ∀ x,
      (inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) x ∨
       inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (ar2.top - ar1.top) x) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar2.top - ar0.top) x := fun x => by
    have hbuf : ar1.bufPtr = ar0.bufPtr := hExt1.1
    have htop1 : ar0.top ≤ ar1.top := hExt1.2.2.1
    have htop2 : ar1.top ≤ ar2.top := hExt2.2.2.1
    have hcap1 : ar2.top ≤ ar2.cap := hwf2.1
    have hfit : ar0.bufPtr.toNat + ar2.cap < 2 ^ 64 := by
      have := hwf2.2.2.2.2; rw [hExt2.1, hExt1.1] at this; exact this
    have hsh : ar1.bufPtr + BitVec.ofNat 64 ar1.top =
        (ar0.bufPtr + BitVec.ofNat 64 ar0.top) + BitVec.ofNat 64 (ar1.top - ar0.top) := by
      rw [hbuf]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsh]
    have hadd := q_inRange_add_iff (base := ar0.bufPtr + BitVec.ofNat 64 ar0.top)
      (a := ar1.top - ar0.top) (b := ar2.top - ar1.top) (by omega) x
    rw [show (ar1.top - ar0.top) + (ar2.top - ar1.top) = ar2.top - ar0.top by omega] at hadd
    exact hadd.symm
  constructor
  · rintro ((hd1 | hd2) | hret2)
    · rcases (hc1 k).mp (Or.inl hd1) with hr0 | hr1
      · exact Or.inl hr0
      · exact Or.inr ((h12 k).mp (Or.inl hr1))
    · rcases (hc2 k).mp (Or.inl hd2) with hr1 | hr2
      · rcases (hc1 k).mp (Or.inr hr1) with hr0 | hrg1
        · exact Or.inl hr0
        · exact Or.inr ((h12 k).mp (Or.inl hrg1))
      · exact Or.inr ((h12 k).mp (Or.inr hr2))
    · rcases (hc2 k).mp (Or.inr hret2) with hr1 | hr2
      · rcases (hc1 k).mp (Or.inr hr1) with hr0 | hrg1
        · exact Or.inl hr0
        · exact Or.inr ((h12 k).mp (Or.inl hrg1))
      · exact Or.inr ((h12 k).mp (Or.inr hr2))
  · rintro (hr0 | hrg)
    · rcases (hc1 k).mpr (Or.inl hr0) with hd1 | hr1
      · exact Or.inl (Or.inl hd1)
      · rcases (hc2 k).mpr (Or.inl hr1) with hd2 | hr2
        · exact Or.inl (Or.inr hd2)
        · exact Or.inr hr2
    · rcases (h12 k).mpr hrg with hrg1 | hrg2
      · rcases (hc1 k).mpr (Or.inr hrg1) with hd1 | hr1
        · exact Or.inl (Or.inl hd1)
        · rcases (hc2 k).mpr (Or.inl hr1) with hd2 | hr2
          · exact Or.inl (Or.inr hd2)
          · exact Or.inr hr2
      · rcases (hc2 k).mpr (Or.inr hrg2) with hd2 | hr2
        · exact Or.inl (Or.inr hd2)
        · exact Or.inr hr2

@[expose] def FacsArrayAt (st : PoolState) (base : BitVec 64) :
    List FmpzPoly → (BitVec 64 → Prop) → Mem 64 → Prop
  | [], d => fun m => (∀ k, ¬ d k) ∧ emp m
  | F :: Fs, d => fun m =>
    ∃ (dHead dTail : BitVec 64 → Prop),
      (∀ k, d k ↔ dHead k ∨ dTail k) ∧
      (WithDom (FmpzPolyAtCap st base F F.length) dHead ⋆
       FacsArrayAt st (base + 24#64) Fs dTail) m

theorem facsArrayAt_mono {st st' : PoolState} {base : BitVec 64}
    {Fs : List FmpzPoly} {d : BitVec 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : FacsArrayAt st base Fs d m) :
    FacsArrayAt st' base Fs d m := by
  induction Fs generalizing base d m with
  | nil => exact hm
  | cons F Fs ih =>
    obtain ⟨dH, dT, hd, hsep⟩ := hm
    refine ⟨dH, dT, hd, ?_⟩
    have h1 := sep_mono (P' := WithDom (FmpzPolyAtCap st' base F F.length) dH)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) hsep
    have h2 := sep_mono (P' := FacsArrayAt st' (base + 24#64) Fs dT)
      (fun _ h => ih h) (by framecalc using h1 : (FacsArrayAt st (base + 24#64) Fs dT ⋆ _) m)
    framecalc using h2

theorem facsArrayAt_to_memDom {st : PoolState} {base : BitVec 64}
    {Fs : List FmpzPoly} {d : BitVec 64 → Prop} {m : Mem 64}
    (hm : FacsArrayAt st base Fs d m) : MemDom d m := by
  induction Fs generalizing base d m with
  | nil =>
    have hE := q_factor_memDom_emp hm.2
    intro k; rw [hE k]; exact ⟨False.elim, hm.1 k⟩
  | cons F Fs ih =>
    obtain ⟨dH, dT, hd, hsep⟩ := hm
    have h1 := sep_mono (P' := MemDom dH) (fun _ h => h.2) hsep
    have h2 := sep_mono (P' := MemDom dT) (fun _ h => ih h)
      (by framecalc using h1 : (FacsArrayAt st (base + 24#64) Fs dT ⋆ _) m)
    have h3 : (MemDom dH ⋆ MemDom dT ⋆ emp) m := by framecalc using h2
    have h4 := q_factor_memDom_merge h3
    rw [sep_emp] at h4
    intro k; rw [h4 k]; exact (hd k).symm

theorem facsArrayAt_append {st : PoolState} {base : BitVec 64}
    {Fs : List FmpzPoly} {F : FmpzPoly} {dFs dF : BitVec 64 → Prop} {m : Mem 64}
    (hm : (FacsArrayAt st base Fs dFs ⋆
      WithDom (FmpzPolyAtCap st (base + BitVec.ofNat 64 (24 * Fs.length)) F F.length) dF) m) :
    FacsArrayAt st base (Fs ++ [F]) (fun k => dFs k ∨ dF k) m := by
  induction Fs generalizing base dFs m with
  | nil =>
    obtain ⟨m1, m2, hu, hdisj, h1, h2⟩ := sep_iff.mp hm
    refine ⟨dF, fun _ => False, fun k => ⟨fun h => h.elim (fun hf => False.elim (h1.1 k hf))
      Or.inl, fun h => h.elim Or.inr False.elim⟩, ?_⟩
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero] at h2
    have h0 : (emp ⋆ WithDom (FmpzPolyAtCap st base F F.length) dF) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdisj, h1.2, h2⟩
    have h3 : (emp ⋆ WithDom (FmpzPolyAtCap st base F F.length) dF) m := h0
    have h4 := sep_mono (P' := FacsArrayAt st (base + 24#64) [] (fun _ => False))
      (fun _ h => ⟨fun _ h' => h', h⟩) h3
    framecalc using h4
  | cons G Gs ih =>
    obtain ⟨m1, m2, hu, hdisj, ⟨dH, dT, hd, hG⟩, hF⟩ := sep_iff.mp hm
    have haddr : base + BitVec.ofNat 64 (24 * (Gs.length + 1)) =
        (base + 24#64) + BitVec.ofNat 64 (24 * Gs.length) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [List.length_cons, haddr] at hF
    have hsep : ((FacsArrayAt st (base + 24#64) Gs dT ⋆
          WithDom (FmpzPolyAtCap st ((base + 24#64) + BitVec.ofNat 64 (24 * Gs.length))
            F F.length) dF) ⋆
        WithDom (FmpzPolyAtCap st base G G.length) dH) m := by
      have h0 : ((WithDom (FmpzPolyAtCap st base G G.length) dH ⋆
          FacsArrayAt st (base + 24#64) Gs dT) ⋆
          WithDom (FmpzPolyAtCap st ((base + 24#64) + BitVec.ofNat 64 (24 * Gs.length))
            F F.length) dF) m := sep_iff.mpr ⟨m1, m2, hu, hdisj, hG, hF⟩
      framecalc using h0
    refine ⟨dH, fun k => dT k ∨ dF k, fun k => by
      dsimp only; rw [hd k]; constructor
      · rintro ((h1 | h2) | h3); exact Or.inl h1
        exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3)
      · rintro (h1 | (h2 | h3)); exact Or.inl (Or.inl h1)
        exact Or.inl (Or.inr h2); exact Or.inr h3, ?_⟩
    have h2 := sep_mono (P' := FacsArrayAt st (base + 24#64) (Gs ++ [F])
      (fun k => dT k ∨ dF k)) (fun _ h => ih h) hsep
    framecalc using h2

theorem facsArrayAt_split_at {st : PoolState} {base : BitVec 64}
    {Fs : List FmpzPoly} {dFs : BitVec 64 → Prop} {k : Nat} {m : Mem 64}
    (hk : k < Fs.length) (hm : FacsArrayAt st base Fs dFs m) :
    ∃ (dPre dK dSuf : BitVec 64 → Prop),
      (∀ x, dFs x ↔ dPre x ∨ dK x ∨ dSuf x) ∧
      (FacsArrayAt st base (Fs.take k) dPre ⋆
       WithDom (FmpzPolyAtCap st (base + BitVec.ofNat 64 (24 * k)) (Fs[k]) (Fs[k]).length) dK ⋆
       FacsArrayAt st (base + BitVec.ofNat 64 (24 * (k + 1))) (Fs.drop (k + 1)) dSuf) m := by
  induction Fs generalizing base dFs k m with
  | nil => simp at hk
  | cons G Gs ih =>
    obtain ⟨dH, dT, hd, hsep⟩ := hm
    cases k with
    | zero =>
      refine ⟨fun _ => False, dH, dT, fun x => by
        rw [hd x]; exact ⟨Or.inr, fun h => h.elim False.elim id⟩, ?_⟩
      simp only [List.take_zero, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
        Nat.mul_zero, Nat.zero_add, Nat.mul_one, BitVec.add_zero]
      have h0 : (emp ⋆ (WithDom (FmpzPolyAtCap st base G G.length) dH ⋆
          FacsArrayAt st (base + 24#64) Gs dT)) m := by framecalc using hsep
      have h1 := sep_mono (P' := FacsArrayAt st base [] (fun _ => False))
        (fun _ h => ⟨fun _ h' => h', h⟩) h0
      framecalc using h1
    | succ j =>
      obtain ⟨m1, m2, hu, hdisj, hG, hGs⟩ := sep_iff.mp hsep
      obtain ⟨dPre', dK, dSuf, hd', hsub⟩ := ih (Nat.lt_of_succ_lt_succ hk) hGs
      have ha1 : (base + 24#64) + BitVec.ofNat 64 (24 * j) =
          base + BitVec.ofNat 64 (24 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have ha2 : (base + 24#64) + BitVec.ofNat 64 (24 * (j + 1)) =
          base + BitVec.ofNat 64 (24 * (j + 2)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha1, ha2] at hsub
      refine ⟨fun x => dH x ∨ dPre' x, dK, dSuf, fun x => by
        rw [hd x, hd' x]; constructor
        · rintro (h1 | (h2 | h3 | h4)); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2)
          exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h4)
        · rintro ((h1 | h2) | (h3 | h4)); exact Or.inl h1; exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr h4)), ?_⟩
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons]
      have htmp : (WithDom (FmpzPolyAtCap st base G G.length) dH ⋆
          (FacsArrayAt st (base + 24#64) (Gs.take j) dPre' ⋆
           WithDom (FmpzPolyAtCap st (base + BitVec.ofNat 64 (24 * (j + 1)))
             (Gs[j]'(Nat.lt_of_succ_lt_succ hk))
             (Gs[j]'(Nat.lt_of_succ_lt_succ hk)).length) dK ⋆
           FacsArrayAt st (base + BitVec.ofNat 64 (24 * (j + 2))) (Gs.drop (j + 1)) dSuf)) m :=
        sep_iff.mpr ⟨m1, m2, hu, hdisj, hG, hsub⟩
      have hjoin : ((WithDom (FmpzPolyAtCap st base G G.length) dH ⋆
          FacsArrayAt st (base + 24#64) (Gs.take j) dPre') ⋆
          (WithDom (FmpzPolyAtCap st (base + BitVec.ofNat 64 (24 * (j + 1)))
            (Gs[j]'(Nat.lt_of_succ_lt_succ hk))
            (Gs[j]'(Nat.lt_of_succ_lt_succ hk)).length) dK ⋆
          FacsArrayAt st (base + BitVec.ofNat 64 (24 * (j + 2))) (Gs.drop (j + 1)) dSuf)) m := by
        framecalc using htmp
      have hfin := sep_mono (P' := FacsArrayAt st base (G :: Gs.take j) (fun x => dH x ∨ dPre' x))
        (fun _ h => ⟨dH, dPre', fun _ => Iff.rfl, h⟩) hjoin
      framecalc using hfin

theorem facsArrayAt_split_at_sep {st : PoolState} {base : BitVec 64}
    {Fs : List FmpzPoly} {dFs : BitVec 64 → Prop} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k < Fs.length) (hm : (FacsArrayAt st base Fs dFs ⋆ R) m) :
    ∃ (dPre dK dSuf : BitVec 64 → Prop),
      (∀ x, dFs x ↔ dPre x ∨ dK x ∨ dSuf x) ∧
      (FacsArrayAt st base (Fs.take k) dPre ⋆
       WithDom (FmpzPolyAtCap st (base + BitVec.ofNat 64 (24 * k)) (Fs[k]) (Fs[k]).length) dK ⋆
       FacsArrayAt st (base + BitVec.ofNat 64 (24 * (k + 1))) (Fs.drop (k + 1)) dSuf ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hF, hR⟩ := sep_iff.mp hm
  obtain ⟨dPre, dK, dSuf, he, hsp⟩ := facsArrayAt_split_at hk hF
  exact ⟨dPre, dK, dSuf, he, by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hsp, hR⟩; framecalc using h0⟩

theorem facsArrayAt_join_at {st : PoolState} {base : BitVec 64}
    {Fs : List FmpzPoly} {dPre dK dSuf dFs : BitVec 64 → Prop} {k : Nat} {m : Mem 64}
    (hk : k < Fs.length) (hd : ∀ x, dFs x ↔ dPre x ∨ dK x ∨ dSuf x)
    (hm : (FacsArrayAt st base (Fs.take k) dPre ⋆
      WithDom (FmpzPolyAtCap st (base + BitVec.ofNat 64 (24 * k)) (Fs[k]) (Fs[k]).length) dK ⋆
      FacsArrayAt st (base + BitVec.ofNat 64 (24 * (k + 1))) (Fs.drop (k + 1)) dSuf) m) :
    FacsArrayAt st base Fs dFs m := by
  induction Fs generalizing base dPre dK dSuf dFs k m with
  | nil => simp at hk
  | cons G Gs ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
        Nat.mul_zero, Nat.zero_add, Nat.mul_one, BitVec.add_zero] at hm
      obtain ⟨m1, m2, hu, _, hPre, hRest⟩ := sep_iff.mp
        (by framecalc using hm : (FacsArrayAt st base [] dPre ⋆
          (WithDom (FmpzPolyAtCap st base G G.length) dK ⋆
           FacsArrayAt st (base + 24#64) Gs dSuf)) m)
      refine ⟨dK, dSuf, fun x => by
        rw [hd x]; exact ⟨fun h => h.elim (fun hp => False.elim (hPre.1 x hp)) id, Or.inr⟩, ?_⟩
      have h1 : (emp ⋆ (WithDom (FmpzPolyAtCap st base G G.length) dK ⋆
          FacsArrayAt st (base + 24#64) Gs dSuf)) m :=
        sep_mono (P' := emp) (fun _ h => h.2)
          (by framecalc using hm : (FacsArrayAt st base [] dPre ⋆ _) m)
      framecalc using h1
    | succ j =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons] at hm
      obtain ⟨m1, m2, hu, hdisj, ⟨dH, dT, hdP, hPre⟩, hRest⟩ := sep_iff.mp
        (by framecalc using hm : (FacsArrayAt st base (G :: Gs.take j) dPre ⋆
          (WithDom (FmpzPolyAtCap st (base + BitVec.ofNat 64 (24 * (j + 1)))
            (Gs[j]'(Nat.lt_of_succ_lt_succ hk))
            (Gs[j]'(Nat.lt_of_succ_lt_succ hk)).length) dK ⋆
           FacsArrayAt st (base + BitVec.ofNat 64 (24 * (j + 2))) (Gs.drop (j + 1)) dSuf)) m)
      have h0 : ((WithDom (FmpzPolyAtCap st base G G.length) dH ⋆
          FacsArrayAt st (base + 24#64) (Gs.take j) dT) ⋆
          (WithDom (FmpzPolyAtCap st (base + BitVec.ofNat 64 (24 * (j + 1)))
            (Gs[j]'(Nat.lt_of_succ_lt_succ hk))
            (Gs[j]'(Nat.lt_of_succ_lt_succ hk)).length) dK ⋆
           FacsArrayAt st (base + BitVec.ofNat 64 (24 * (j + 2))) (Gs.drop (j + 1)) dSuf)) m :=
        sep_iff.mpr ⟨m1, m2, hu, hdisj, hPre, hRest⟩
      have ha1 : base + BitVec.ofNat 64 (24 * (j + 1)) =
          (base + 24#64) + BitVec.ofNat 64 (24 * j) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have ha2 : base + BitVec.ofNat 64 (24 * (j + 2)) =
          (base + 24#64) + BitVec.ofNat 64 (24 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha1, ha2] at h0
      have hcomb : ((FacsArrayAt st (base + 24#64) (Gs.take j) dT ⋆
           WithDom (FmpzPolyAtCap st ((base + 24#64) + BitVec.ofNat 64 (24 * j))
             (Gs[j]'(Nat.lt_of_succ_lt_succ hk))
             (Gs[j]'(Nat.lt_of_succ_lt_succ hk)).length) dK ⋆
           FacsArrayAt st ((base + 24#64) + BitVec.ofNat 64 (24 * (j + 1)))
             (Gs.drop (j + 1)) dSuf) ⋆
          WithDom (FmpzPolyAtCap st base G G.length) dH) m := by framecalc using h0
      refine ⟨dH, fun x => dT x ∨ dK x ∨ dSuf x, fun x => by
        rw [hd x, hdP x]; constructor
        · rintro ((h1 | h2) | h3); exact Or.inl h1
          exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3)
        · rintro (h1 | (h2 | h3)); exact Or.inl (Or.inl h1)
          exact Or.inl (Or.inr h2); exact Or.inr h3, ?_⟩
      have h2 := sep_mono (P' := FacsArrayAt st (base + 24#64) Gs
        (fun x => dT x ∨ dK x ∨ dSuf x))
        (fun _ h => ih (Nat.lt_of_succ_lt_succ hk) (fun _ => Iff.rfl) h) hcomb
      framecalc using h2

theorem sq_pack_fac {st : PoolState} {p cb : BitVec 64} {F : FmpzPoly}
    {hs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hNorm : zPolyIsNormal F) (hlen : hs.length = F.length) (hlt : F.length < 2 ^ 58)
    (hden : BigIntListDenotes st hs F)
    (hm : (cell64 p cb ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 F.length) ⋆ array64 cb hs ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st p F F.length)
      (fun k => inRange p 24 k ∨ inRange cb (8 * F.length) k) ⋆ R) m := by
  have h0 : ((cell64 p cb ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 F.length) ⋆ array64 cb (hs ++ [])) ⋆ R) m := by
    rw [List.append_nil]; framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨hNorm, cb, hs, [], hlen, by simp [hlen], hlt, hden, hm1⟩,
    ?_⟩, hm2⟩
  obtain ⟨mH, mA, rfl, _, hH, hA⟩ := sep_iff.mp
    (by framecalc using hm1 : ((cell64 p cb ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 F.length)) ⋆ array64 cb (hs ++ [])) m1)
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cb, BitVec.ofNat 64 F.length, BitVec.ofNat 64 F.length] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cb (8 * F.length) mA := by
    have h0 := array64_to_region (by simp [hlen]; omega) hA
    simp only [List.append_nil, hlen] at h0; exact h0
  intro k
  rw [union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
    region_to_memDom (by omega) hAreg k]

theorem sq_unaryCapPre_extract_p {st : PoolState} {outPtr pPtr : BitVec 64} {P : FmpzPoly}
    {allocOut allocP : Nat} {dOut dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapPre st outPtr pPtr P allocOut allocP dOut dP ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st pPtr P (if outPtr = pPtr then allocOut else allocP))
      (if outPtr = pPtr then dOut else dP) ⋆
     (if outPtr = pPtr then emp else WithDom (FmpzPolySlotCap outPtr allocOut) dOut) ⋆ R) m := by
  unfold FmpzPolyUnaryCapPre at hm
  by_cases hEq : outPtr = pPtr
  · simp only [hEq, ↓reduceIte] at hm ⊢; framecalc using hm
  · simp only [hEq, ↓reduceIte] at hm ⊢; framecalc using hm

theorem sq_unaryCapPre_repack_p {st : PoolState} {outPtr pPtr : BitVec 64} {P : FmpzPoly}
    {allocOut allocP : Nat} {dOut dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st pPtr P (if outPtr = pPtr then allocOut else allocP))
      (if outPtr = pPtr then dOut else dP) ⋆
     (if outPtr = pPtr then emp else WithDom (FmpzPolySlotCap outPtr allocOut) dOut) ⋆ R) m) :
    (FmpzPolyUnaryCapPre st outPtr pPtr P allocOut allocP dOut dP ⋆ R) m := by
  unfold FmpzPolyUnaryCapPre
  by_cases hEq : outPtr = pPtr
  · simp only [hEq, ↓reduceIte] at hm ⊢; framecalc using hm
  · simp only [hEq, ↓reduceIte] at hm ⊢; framecalc using hm

theorem sq_unaryCapPre_to_fail {st : PoolState} {outPtr pPtr : BitVec 64} {P : FmpzPoly}
    {allocOut allocP : Nat} {dOut dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapPre st outPtr pPtr P allocOut allocP dOut dP ⋆ R) m) :
    (FmpzPolyUnaryCapFail st outPtr pPtr P allocOut allocP dOut dP ⋆ R) m := by
  unfold FmpzPolyUnaryCapPre at hm
  unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest
  by_cases hEq : outPtr = pPtr
  · simp only [hEq, ↓reduceIte] at hm ⊢
    have h1 := withDom_mono_pred (P' := FmpzPolySlotCap pPtr allocOut)
      (fun _ h => fmpzPolyAtCap_to_slotCap h)
      (by framecalc using hm : (WithDom (FmpzPolyAtCap st pPtr P allocOut) dOut ⋆ _) m)
    framecalc using h1
  · simp only [hEq, ↓reduceIte] at hm ⊢; framecalc using hm

theorem sq_memDom_merge6 {d1 d2 d3 d4 d5 d6 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MemDom d1 ⋆ MemDom d2 ⋆ MemDom d3 ⋆ MemDom d4 ⋆ MemDom d5 ⋆ MemDom d6 ⋆ R) m) :
    (MemDom (fun k => ((((d1 k ∨ d2 k) ∨ d3 k) ∨ d4 k) ∨ d5 k) ∨ d6 k) ⋆ R) m := by
  have h1 := q_factor_memDom_merge (by framecalc using hm : (MemDom d1 ⋆ MemDom d2 ⋆ _) m)
  have h2 := q_factor_memDom_merge
    (by framecalc using h1 : (MemDom (fun k => d1 k ∨ d2 k) ⋆ MemDom d3 ⋆ _) m)
  have h3 := q_factor_memDom_merge
    (by framecalc using h2 : (MemDom (fun k => (d1 k ∨ d2 k) ∨ d3 k) ⋆ MemDom d4 ⋆ _) m)
  have h4 := q_factor_memDom_merge
    (by framecalc using h3 : (MemDom (fun k => ((d1 k ∨ d2 k) ∨ d3 k) ∨ d4 k) ⋆ MemDom d5 ⋆ _) m)
  have h5 := q_factor_memDom_merge
    (by framecalc using h4 :
      (MemDom (fun k => (((d1 k ∨ d2 k) ∨ d3 k) ∨ d4 k) ∨ d5 k) ⋆ MemDom d6 ⋆ _) m)
  framecalc using h5

theorem sq_merge_facs_tail_memDom {st : PoolState} {facsPtr : BitVec 64}
    {Fs : List FmpzPoly} {dFs : BitVec 64 → Prop} {len : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 24 * len < 2 ^ 64) (hle : Fs.length ≤ len)
    (hm : (FacsArrayAt st facsPtr Fs dFs ⋆
      region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (len - Fs.length)) ⋆ R) m) :
    (MemDom (fun k => dFs k ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (len - Fs.length)) k) ⋆ R) m := by
  have h1 := sep_mono (P' := MemDom dFs) (fun _ h => facsArrayAt_to_memDom h)
    (by framecalc using hm : (FacsArrayAt st facsPtr Fs dFs ⋆ _) m)
  have h2 := sep_mono
    (P' := MemDom (inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (len - Fs.length))))
    (fun _ h => region_to_memDom (by omega) h)
    (by framecalc using h1 :
      (region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (len - Fs.length)) ⋆ _) m)
  have h3 := q_factor_memDom_merge
    (by framecalc using h2 :
      (MemDom dFs ⋆ MemDom (inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length))
        (24 * (len - Fs.length))) ⋆ _) m)
  framecalc using h3

theorem sq_region_split_head24 {base : BitVec 64} {n rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hrem : 1 ≤ rem) (hfit : 24 * (n + rem) < 2 ^ 64)
    (hm : (region (base + BitVec.ofNat 64 (24 * n)) (24 * rem) ⋆ R) m) :
    (region (base + BitVec.ofNat 64 (24 * n)) 24 ⋆
     region (base + BitVec.ofNat 64 (24 * (n + 1))) (24 * (rem - 1)) ⋆ R) m := by
  have hlen : 24 * rem = 24 + 24 * (rem - 1) := by omega
  rw [hlen, region_split (by omega)] at hm
  have haddr : (base + BitVec.ofNat 64 (24 * n)) + BitVec.ofNat 64 24 =
      base + BitVec.ofNat 64 (24 * (n + 1)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 24 * n < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 24 * n + 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 24 * (n + 1) < 2 ^ 64)]; omega
  rw [haddr] at hm
  framecalc using hm

theorem sq_inRange_facs_step {base : BitVec 64} {n rem : Nat}
    (hrem : 1 ≤ rem) (hfit : 24 * (n + rem) < 2 ^ 64) (k : BitVec 64) :
    inRange (base + BitVec.ofNat 64 (24 * n)) (24 * rem) k ↔
      inRange (base + BitVec.ofNat 64 (24 * n)) 24 k ∨
      inRange (base + BitVec.ofNat 64 (24 * (n + 1))) (24 * (rem - 1)) k := by
  have hlen : 24 * rem = 24 + 24 * (rem - 1) := by omega
  rw [hlen, q_inRange_add_iff (by omega)]
  have haddr : (base + BitVec.ofNat 64 (24 * n)) + BitVec.ofNat 64 24 =
      base + BitVec.ofNat 64 (24 * (n + 1)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 24 * n < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 24 * n + 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 24 * (n + 1) < 2 ^ 64)]; omega
  rw [haddr]

theorem sq_region24_to_cells3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  have h0 := sep_mono (P' := fun m' => ∃ ws : List (BitVec 64), ws.length = 3 ∧ array64 p ws m')
    (fun m' h => region_to_array64 3 (by decide) (by simpa using h)) hm
  obtain ⟨m1, m2, hu, hdisj, ⟨ws, hlen, harr⟩, hR⟩ := sep_iff.mp h0
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  unfold array64 at harr
  have h1 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdisj, by framecalc using harr, hR⟩
  exact ⟨w0, w1, w2, by framecalc using h1⟩

/-! ## 3. Release & Commit Helpers for `qqbar_select_sqfree_factor` -/

theorem sq_release_to_Q0 {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr outPtr pPtr zPtr :
    BitVec 64} {scrCap allocOut allocP : Nat} {stF : PoolState} {ar arF : ArenaState}
    {P : FmpzPoly} {dOut dP dFrame : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {Q : Post [i64]} {mF : Mem 64}
    (hwfArF : arF.Wf)
    (hbuf : arF.bufPtr = ar.bufPtr) (hcap : arF.cap = ar.cap) (htop : ar.top ≤ arF.top)
    (hcov : ∀ k, (dFrame k ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k)
    (hQ0 : ∀ m',
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar scrPtr scrCap ⋆
       FmpzPolyUnaryCapFail stF outPtr pPtr P allocOut allocP dOut dP ⋆
       AcbSlot zPtr ⋆ R) m' → Q (0#64, ()) m')
    (hmF : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
      MemDom dFrame ⋆ MemDom ar.retired ⋆
      FmpzPolyUnaryCapPre stF outPtr pPtr P allocOut allocP dOut dP ⋆ AcbSlot zPtr ⋆ R) mF) :
    storeOk mF i64 (arenaPtr + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hf := sq_unaryCapPre_to_fail
    (by framecalc using hmF :
      (FmpzPolyUnaryCapPre stF outPtr pPtr P allocOut allocP dOut dP ⋆ _) mF)
  obtain ⟨hok, hmR⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) (m := mF)
    hwfArF hbuf hcap htop hcov (by framecalc using hf)
  exact ⟨hok, hQ0 _ (by framecalc using hmR)⟩

theorem sq_commit_src_spec {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr outPtr pPtr srcPtr
    zPtr : BitVec 64} {scrCap allocOut allocP allocSrc : Nat} {st stF : PoolState}
    {ar arF : ArenaState} {P Out : FmpzPoly} {dOut dP dSrc dRest : BitVec 64 → Prop}
    {vzF : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mF : Mem 64}
    (hwfF : stF.Wf) (hExtF : st.Extends stF) (hwfAr : ar.Wf) (hwfArF : arF.Wf)
    (hbuf : arF.bufPtr = ar.bufPtr) (hcap : arF.cap = ar.cap) (htop : ar.top ≤ arF.top)
    (hcov : ∀ k, (dSrc k ∨ dRest k ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k)
    (hOutNe : Out ≠ []) (hOutRt : evalZPolyC Out z0 = (0, 0))
    (hOutImp : ∀ w : CComplex, evalZPolyC Out w = (0, 0) → evalZPolyC P w = (0, 0))
    (hCn : vzF.contains z0)
    (hUn : ∀ w : CComplex, vzF.contains w → evalZPolyC Out w = (0, 0) → w = z0)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocOut' : Nat)
        (dOut' : BitVec 64 → Prop) (vz' : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' dOut dOut' →
        (rc = 1#64 → ∀ Out' : FmpzPoly,
          Out' ≠ [] → evalZPolyC Out' z0 = (0, 0) →
          (∀ w : CComplex, evalZPolyC Out' w = (0, 0) → evalZPolyC P w = (0, 0)) →
          vz'.contains z0 →
          (∀ w : CComplex, vz'.contains w → evalZPolyC Out' w = (0, 0) → w = z0) →
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           FmpzPolyUnaryCapPost st' outPtr pPtr P Out' allocOut' allocP dOut' dP ⋆
           AcbAt st' zPtr vz' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           FmpzPolyUnaryCapFail st' outPtr pPtr P allocOut' allocP dOut' dP ⋆
           AcbSlot zPtr ⋆ R) m' → Q (0#64, ()) m'))
    (hmF : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
      FmpzPolyUnaryCapPre stF outPtr pPtr P allocOut allocP dOut dP ⋆
      WithDom (FmpzPolyAtCap stF srcPtr Out allocSrc) dSrc ⋆
      MemDom dRest ⋆ MemDom ar.retired ⋆ AcbAt stF zPtr vzF ⋆ R) mF) :
    qqbarPolyCommitFullSpec (ctx, outPtr, srcPtr, BitVec.ofNat 64 ar.top, ()) mF
      (fun r m' => Q r m') X := by
  have htopMod : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwfAr.1; have := hwfAr.2.1; omega)]
  have hSavedEq : (⟨arF.bufPtr, (BitVec.ofNat 64 ar.top).toNat, arF.cap, fun _ => False⟩ :
      ArenaState) = ar.clearRetired := by
    rw [htopMod, hbuf, hcap]; rfl
  have hSrcAt := withDom_mono_pred (P' := FmpzPolyAt stF srcPtr Out)
    (fun _ h => fmpzPolyAtCap_to_at h)
    (by framecalc using hmF : (WithDom (FmpzPolyAtCap stF srcPtr Out allocSrc) dSrc ⋆ _) mF)
  have hFailPre := sq_unaryCapPre_to_fail
    (by framecalc using hSrcAt :
      (FmpzPolyUnaryCapPre stF outPtr pPtr P allocOut allocP dOut dP ⋆ _) mF)
  unfold FmpzPolyUnaryCapFail at hFailPre
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stF, arF, Out, allocOut, dOut,
    dRest, MemDom ar.retired ⋆ FmpzPolyUnaryCapRest stF outPtr pPtr P allocP dP ⋆
      AcbAt stF zPtr vzF ⋆ R,
    hwfF, hwfArF, by rw [htopMod]; exact htop, by rw [htopMod]; exact hwfAr.2.2.1,
    Or.inl ⟨dSrc, fun k => by rw [htopMod, hbuf]; exact hcov k, by framecalc using hFailPre⟩,
    fun rcC arC allocC dOutC mC _ hwfArC hExtArC hConsC _ =>
      ⟨fun h1C hmC => ?_, fun h0C _ _ hmC => ?_⟩⟩
  · subst h1C; rw [hSavedEq] at hExtArC hConsC
    obtain ⟨hWfR, hExtR, hConsR, hRestored⟩ := q_factor_qqbarCtx_restore_retired (ar := ar)
      (m := mC) hwfArC hExtArC hConsC (by framecalc using hmC)
    exact (hQ 1#64 stF (arC.retire ar.retired) allocC dOutC vzF mC (Or.inr rfl) hwfF hExtF
      hWfR hExtR hConsR).1 rfl Out hOutNe hOutRt hOutImp hCn hUn
      (by unfold FmpzPolyUnaryCapPost; framecalc using hRestored)
  · subst h0C; rw [hSavedEq] at hmC
    obtain ⟨_, _, _, hRestored⟩ := q_factor_qqbarCtx_restore_retired (ar := ar) (m := mC)
      (ArenaState.Wf.clearRetired hwfAr) (ArenaState.Extends.refl ar.clearRetired)
      (ArenaState.Conserves.refl ar.clearRetired dOut) (by framecalc using hmC)
    have harEqR : ar.clearRetired.retire ar.retired = ar := by
      cases ar; simp [ArenaState.clearRetired, ArenaState.retire]
    rw [harEqR] at hRestored
    have hzS := q_acbAt_to_slot_sep (by framecalc using hRestored : (AcbAt stF zPtr vzF ⋆ _) mC)
    exact (hQ 0#64 stF ar allocOut dOut vzF mC (Or.inl rfl) hwfF hExtF hwfAr
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dOut)).2 rfl
      (by unfold FmpzPolyUnaryCapFail; framecalc using hzS)

theorem sq_commit_p_spec {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr outPtr pPtr zPtr :
    BitVec 64} {scrCap allocOut allocP : Nat} {st stF : PoolState} {ar arF : ArenaState}
    {P : FmpzPoly} {dOut dP dFrame : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mF : Mem 64}
    (hwfF : stF.Wf) (hExtF : st.Extends stF) (hwfAr : ar.Wf) (hwfArF : arF.Wf)
    (hbuf : arF.bufPtr = ar.bufPtr) (hcap : arF.cap = ar.cap) (htop : ar.top ≤ arF.top)
    (hcov : ∀ k, (dFrame k ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k)
    (hPne : P ≠ []) (hPrt : evalZPolyC P z0 = (0, 0)) (hCn : vz.contains z0)
    (hUn : ∀ w : CComplex, vz.contains w → evalZPolyC P w = (0, 0) → w = z0)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocOut' : Nat)
        (dOut' : BitVec 64 → Prop) (vz' : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' dOut dOut' →
        (rc = 1#64 → ∀ Out' : FmpzPoly,
          Out' ≠ [] → evalZPolyC Out' z0 = (0, 0) →
          (∀ w : CComplex, evalZPolyC Out' w = (0, 0) → evalZPolyC P w = (0, 0)) →
          vz'.contains z0 →
          (∀ w : CComplex, vz'.contains w → evalZPolyC Out' w = (0, 0) → w = z0) →
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           FmpzPolyUnaryCapPost st' outPtr pPtr P Out' allocOut' allocP dOut' dP ⋆
           AcbAt st' zPtr vz' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           FmpzPolyUnaryCapFail st' outPtr pPtr P allocOut' allocP dOut' dP ⋆
           AcbSlot zPtr ⋆ R) m' → Q (0#64, ()) m'))
    (hmF : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
      FmpzPolyUnaryCapPre stF outPtr pPtr P allocOut allocP dOut dP ⋆
      MemDom dFrame ⋆ MemDom ar.retired ⋆ AcbAt stF zPtr vz ⋆ R) mF) :
    qqbarPolyCommitFullSpec (ctx, outPtr, pPtr, BitVec.ofNat 64 ar.top, ()) mF
      (fun r m' => Q r m') X := by
  have htopMod : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwfAr.1; have := hwfAr.2.1; omega)]
  have hSavedEq : (⟨arF.bufPtr, (BitVec.ofNat 64 ar.top).toNat, arF.cap, fun _ => False⟩ :
      ArenaState) = ar.clearRetired := by
    rw [htopMod, hbuf, hcap]; rfl
  have hBr2 : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
      fun mRest => FmpzPolyReads stF mRest pPtr P ∧
        (WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆ MemDom dFrame ⋆
         (MemDom ar.retired ⋆ FmpzPolyUnaryCapRest stF outPtr pPtr P allocP dP ⋆
          AcbAt stF zPtr vz ⋆ R)) mRest) mF := by
    obtain ⟨mC, mR, hu, hdisj, hCtx, hRest⟩ := sep_iff.mp
      (by framecalc using hmF : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr
        scrCap ⋆ (FmpzPolyUnaryCapPre stF outPtr pPtr P allocOut allocP dOut dP ⋆
          MemDom dFrame ⋆ MemDom ar.retired ⋆ AcbAt stF zPtr vz ⋆ R)) mF)
    refine sep_iff.mpr ⟨mC, mR, hu, hdisj, hCtx, ?_, ?_⟩
    · unfold FmpzPolyUnaryCapPre at hRest
      by_cases hEq : outPtr = pPtr
      · simp only [hEq, ↓reduceIte] at hRest
        have h1 := withDom_elim (by framecalc using hRest :
          (WithDom (FmpzPolyAtCap stF pPtr P allocOut) dOut ⋆ _) mR)
        exact fmpzPolyAtCap_reads (m := mR) (by framecalc using h1)
      · simp only [hEq, ↓reduceIte] at hRest
        have h1 := withDom_elim (by framecalc using hRest :
          (WithDom (FmpzPolyAtCap stF pPtr P allocP) dP ⋆ _) mR)
        exact fmpzPolyAtCap_reads (m := mR) (by framecalc using h1)
    · have hFail := sq_unaryCapPre_to_fail (by framecalc using hRest :
        (FmpzPolyUnaryCapPre stF outPtr pPtr P allocOut allocP dOut dP ⋆ _) mR)
      unfold FmpzPolyUnaryCapFail at hFail
      framecalc using hFail
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stF, arF, P, allocOut, dOut,
    dFrame, MemDom ar.retired ⋆ FmpzPolyUnaryCapRest stF outPtr pPtr P allocP dP ⋆
      AcbAt stF zPtr vz ⋆ R,
    hwfF, hwfArF, by rw [htopMod]; exact htop, by rw [htopMod]; exact hwfAr.2.2.1,
    Or.inr ⟨fun k => by rw [htopMod, hbuf]; exact hcov k, hBr2⟩,
    fun rcC arC allocC dOutC mC _ hwfArC hExtArC hConsC _ =>
      ⟨fun h1C hmC => ?_, fun h0C _ _ hmC => ?_⟩⟩
  · subst h1C; rw [hSavedEq] at hExtArC hConsC
    obtain ⟨hWfR, hExtR, hConsR, hRestored⟩ := q_factor_qqbarCtx_restore_retired (ar := ar)
      (m := mC) hwfArC hExtArC hConsC (by framecalc using hmC)
    exact (hQ 1#64 stF (arC.retire ar.retired) allocC dOutC vz mC (Or.inr rfl) hwfF hExtF
      hWfR hExtR hConsR).1 rfl P hPne hPrt (fun _ h => h) hCn hUn
      (by unfold FmpzPolyUnaryCapPost; framecalc using hRestored)
  · subst h0C; rw [hSavedEq] at hmC
    obtain ⟨_, _, _, hRestored⟩ := q_factor_qqbarCtx_restore_retired (ar := ar) (m := mC)
      (ArenaState.Wf.clearRetired hwfAr) (ArenaState.Extends.refl ar.clearRetired)
      (ArenaState.Conserves.refl ar.clearRetired dOut) (by framecalc using hmC)
    have harEqR : ar.clearRetired.retire ar.retired = ar := by
      cases ar; simp [ArenaState.clearRetired, ArenaState.retire]
    rw [harEqR] at hRestored
    have hzS := q_acbAt_to_slot_sep (by framecalc using hRestored : (AcbAt stF zPtr vz ⋆ _) mC)
    exact (hQ 0#64 stF ar allocOut dOut vz mC (Or.inl rfl) hwfF hExtF hwfAr
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dOut)).2 rfl
      (by unfold FmpzPolyUnaryCapFail; framecalc using hzS)

/-! ## 4. Clean Frame Bundling & CPS Helpers for `qqbar_select_sqfree_factor` -/

/-- Bundles the 6 scratch polys (`dp, g, rad, w, y, fk`) + `facs[0..nfac)` + `facs` tail
for concise `<= 450`-LOC Musser & selection loop proofs. -/
theorem sq_cov_fac_idx_split {d6 dFs dPre dK dSuf dTail : BitVec 64 → Prop}
    {ar : ArenaState} {arB : ArenaState}
    (hcov : ∀ k, (((d6 k ∨ dFs k) ∨ dTail k) ∨ arB.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k)
    (hdFs : ∀ x, dFs x ↔ dPre x ∨ dK x ∨ dSuf x) :
    ∀ k, (dK k ∨ (((d6 k ∨ dPre k) ∨ dSuf k) ∨ dTail k) ∨ arB.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k := fun k => by
  rw [← hcov k, hdFs k]; constructor
  · rintro (h0 | ((((h1 | h2) | h3) | h4) | h5))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h0))))
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h3))))
    · exact Or.inl (Or.inr h4)
    · exact Or.inr h5
  · rintro (((h1 | (h2 | h3 | h4)) | h5) | h6)
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact Or.inl h3
    · exact Or.inr (Or.inl (Or.inl (Or.inr h4)))
    · exact Or.inr (Or.inl (Or.inr h5))
    · exact Or.inr (Or.inr h6)

theorem sq_cov_rad_split {dDp dG dRad dW dY dFk dFT : BitVec 64 → Prop}
    {ar arB : ArenaState}
    (hcov : ∀ k, (((((((dDp k ∨ dG k) ∨ dRad k) ∨ dW k) ∨ dY k) ∨ dFk k) ∨ dFT k) ∨
      arB.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k) :
    ∀ k, (dRad k ∨ (((((dDp k ∨ dG k) ∨ dW k) ∨ dY k) ∨ dFk k) ∨ dFT k) ∨ arB.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k := fun k => by
  rw [← hcov k]; constructor
  · rintro (hr | ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
    · exact Or.inl (Or.inl (Or.inr h5))
    · exact Or.inl (Or.inr h6)
    · exact Or.inr h7
  · rintro ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))))
    · exact Or.inl h3
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4)))))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h5))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr h6)))
    · exact Or.inr (Or.inl (Or.inr h7))
    · exact Or.inr (Or.inr h8)

theorem sq_cov_cb_bump {d6 dFs : BitVec 64 → Prop} {facsPtr cbPtr : BitVec 64}
    {ar arL : ArenaState} {FsLen PLen FkLen : Nat}
    (hwfArL : arL.Wf) (hbfL : arL.bufPtr = ar.bufPtr) (hcpL : arL.cap = ar.cap)
    (htpL : ar.top ≤ arL.top) (hcbEq : cbPtr = arL.bufPtr + BitVec.ofNat 64 arL.top)
    (hwfCb : (arL.bump (8 * FkLen)).Wf)
    (hFLt : FsLen < PLen) (hP58 : PLen < 2 ^ 58)
    (hcovL : ∀ k, (((d6 k ∨ dFs k) ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * FsLen)) (24 * (PLen - FsLen)) k) ∨
      arL.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arL.top - ar.top) k) :
    ∀ k, (((d6 k ∨ (dFs k ∨
      (inRange (facsPtr + BitVec.ofNat 64 (24 * FsLen)) 24 k ∨
       inRange cbPtr (8 * FkLen) k))) ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * (FsLen + 1))) (24 * (PLen - (FsLen + 1))) k) ∨
      (arL.bump (8 * FkLen)).retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top)
        ((arL.bump (8 * FkLen)).top - ar.top) k := fun k => by
  have h1 := sq_inRange_facs_step (base := facsPtr) (n := FsLen) (rem := PLen - FsLen)
    (by omega) (by omega) k
  have hsub : PLen - FsLen - 1 = PLen - (FsLen + 1) := by omega
  rw [hsub] at h1
  have h2 : inRange (ar.bufPtr + BitVec.ofNat 64 ar.top)
      ((arL.bump (8 * FkLen)).top - ar.top) k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arL.top - ar.top) k ∨
      inRange cbPtr (8 * FkLen) k := by
    simp only [ArenaState.bump]
    have hsh : cbPtr = (ar.bufPtr + BitVec.ofNat 64 ar.top) +
        BitVec.ofNat 64 (arL.top - ar.top) := by
      rw [hcbEq, hbfL]; apply BitVec.eq_of_toNat_eq
      have h1L := hwfArL.1; have h2L := hwfArL.2.1; have h5L := hwfArL.2.2.2.2
      rw [hbfL, hcpL] at h5L
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsh, show arL.top + 8 * FkLen - ar.top = (arL.top - ar.top) + 8 * FkLen by omega]
    have h1C := hwfCb.1; have h2C := hwfCb.2.1
    simp only [ArenaState.bump] at h1C h2C
    exact q_inRange_add_iff (a := arL.top - ar.top) (b := 8 * FkLen) (by omega) k
  rw [h2, ← hcovL k, h1]; simp only [ArenaState.bump]
  constructor
  · rintro ((((hA | (hB | (hC | hD))) | hE) | hF))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hA)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hB)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl hC)))
    · exact Or.inr hD
    · exact Or.inl (Or.inl (Or.inr (Or.inr hE)))
    · exact Or.inl (Or.inr hF)
  · rintro (((((hA | hB) | (hC | hE)) | hF)) | hD)
    · exact Or.inl (Or.inl (Or.inl hA))
    · exact Or.inl (Or.inl (Or.inr (Or.inl hB)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hC))))
    · exact Or.inl (Or.inr hE)
    · exact Or.inr hF
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hD))))

end

end LeanQbe.T.Examples.Flint.Proofs
