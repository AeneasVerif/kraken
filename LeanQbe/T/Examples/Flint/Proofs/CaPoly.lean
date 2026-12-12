/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaPoly
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium `CaPoly` Core (`Flint/Proofs/CaPoly.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `6` functions of `Flint/Src/CaPoly.lean` (`ca_poly_fit_length`, `ca_poly_normalise`,
`ca_poly_zero`, `ca_poly_one`, `ca_poly_set`, `ca_poly_evaluate`). The remaining `2` functions
(`ca_poly_mul`, `ca_poly_set_roots`) live in `Flint/Proofs/CaPolyOps.lean`.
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
open LeanQbe.T.Examples.Flint.Src.CaPoly
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 2. `ca_poly_fit_length_wp` (Fn 87) -/

theorem ca_poly_fit_length_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hSet : Γ.Has "ca_set" caSetFullSpec) :
    ∀ xs m Q X, caPolyFitLengthFullSpec xs m Q X →
      Func.wp Γ ca_poly_fit_length.body xs m Q X := by
  rintro ⟨ctx, p, len, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, coeffs, R, hst, har, hwfC, hm, hQ⟩
  obtain ⟨cPtr, alloc, hleAlloc, halLt, hmRaw⟩ := caPolyFullAt_to_raw
    (by framecalc using hm : (CaPolyFullAt st p coeffs ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  have halNat : (BitVec.ofNat 64 alloc).toNat = alloc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenNat : (BitVec.ofNat 64 coeffs.length).toNat = coeffs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldAlloc : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 alloc) := by
    unfold CaPolyRaw at hmRaw; exact loadVal_cell64 (by framecalc using hmRaw)
  dsimp only [Func.wp, ca_poly_fit_length, ca_poly_fit_length_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 alloc, hldAlloc, ?_⟩
  fbranch hGe hLt
  · rw [halNat] at hGe; unfold CaPolyRaw at hmRaw
    exact (hQ 1#64 ar m (Or.inr rfl) har (ArenaState.Extends.refl ar)).1 rfl
      ⟨cPtr, alloc, hleAlloc, hGe, halLt, by framecalc using hmRaw⟩
  · have hlenGt : alloc < len.toNat := by rw [halNat] at hLt; omega
    fbranch hTooBig hFitOk
    · exact (hQ 0#64 ar m (Or.inl rfl) har (ArenaState.Extends.refl ar)).2 rfl hm
    · have hlenLt : len.toNat < 2 ^ 24 := by
        rw [show (16777215 : BitVec 64).toNat = 16777215 from rfl] at hFitOk; omega
      have hbytesNat : (len * 144#64).toNat = 144 * len.toNat := by
        rw [BitVec.toNat_mul, show (144#64 : BitVec 64).toNat = 144 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      have hmCtx :
        (CaCtxFullAt L ctx st ar cs ⋆ (CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R)) m := by
        framecalc using hmRaw
      refine ⟨L.polyPtr, caCtxFullAt_load_poly hmCtx, L.arenaPtr, caCtxFullAt_load_arena hmCtx, ?_⟩
      refine wp_ca_arena_alloc (bytes := len * 144#64) (al := 144 * len.toNat) hAlloc har rfl rfl
        (by rw [hbytesNat]; split <;> omega)
        hmCtx (fun m1 hm1 => ?_) (fun nbuf ar1 m1 hnbufNe har1 hExt1 hm1 => ?_)
      · fbranch _h hne
        · wp_unfold
          have hP := caPolyRaw_to_full (m := m1) (R := CaCtxFullAt L ctx st ar cs ⋆ R)
            rfl hleAlloc halLt (by framecalc using hm1)
          exact (hQ 0#64 ar m1 (Or.inl rfl) har (ArenaState.Extends.refl ar)).2 rfl
            (by framecalc using hP)
        · exact absurd rfl hne
      · fbranch h0 _hne
        · exact absurd h0 hnbufNe
        · let Inv1 : Nat × ArenaState → Prop := fun ⟨i, ari⟩ =>
            i ≤ coeffs.length ∧ ari.Wf ∧ ar1.Extends ari
          let Mem1 : Nat × ArenaState → Mem 64 → Prop := fun ⟨i, ari⟩ =>
            CaCtxFullAt L ctx st ari cs ⋆ CaFullArrayAt st nbuf (coeffs.take i) ⋆
            region (nbuf + BitVec.ofNat 64 (144 * i)) (144 * (len.toNat - i)) ⋆
            CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R
          refine wp_while_record (α := Nat × ArenaState)
            (proj := fun s => (BitVec.ofNat 64 s.1, ()))
            (μ := fun s => coeffs.length - s.1) Inv1 Mem1 emp
            (fun J hJ => by
              wp_unfold
              exact hJ (0, ar1) m1 ⟨Nat.zero_le _, har1, ArenaState.Extends.refl ar1⟩
                (by dsimp only [Mem1]
                    simp only
                      [List.take_zero, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
                    framecalc using hm1))
            (fun J ⟨i, ari⟩ ml ⟨hiLe, hari, hExt1i⟩ hml ih => ?_)
          have hiNat : (BitVec.ofNat 64 i).toNat = i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hldLen1 : loadVal ml i64 (p + 8#64) = some (BitVec.ofNat 64 coeffs.length) :=
            caPolyRaw_load_len st p cPtr coeffs.length alloc coeffs
              (by dsimp only [Mem1] at hml; framecalc using hml)
          simp only [Blocks.get]; wp_unfold; refine ⟨BitVec.ofNat 64 coeffs.length, hldLen1, ?_⟩
          fbranch hiLt hiGe
          · have hiLtN : i < coeffs.length := by rw [hiNat, hlenNat] at hiLt; exact hiLt
            have hmlSp : (CaHdrSlot (nbuf + BitVec.ofNat 64 (144 * i)) ⋆
                (CaCtxFullAt L ctx st ari cs ⋆ CaFullArrayAt st nbuf (coeffs.take i) ⋆
                 region (nbuf + BitVec.ofNat 64 (144 * (i + 1))) (144 * (len.toNat - (i + 1))) ⋆
                 CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R)) ml := by
              dsimp only [Mem1] at hml
              rw [show 144 * (len.toNat - i) = 144 + 144 * (len.toNat - (i + 1)) by omega,
                region_split (by omega), bv64_mul_144_succ] at hml
              dsimp only [CaHdrSlot]; framecalc using hml
            refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
            rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
            refine ⟨st, _, hst, hmlSp, fun m2 hm2 => ?_⟩
            dsimp only
            have hldC : loadVal m2 i64 p = some cPtr :=
              caPolyRaw_load_coeffs st p cPtr coeffs.length alloc coeffs (by framecalc using hm2)
            wp_unfold; refine ⟨cPtr, hldC, ?_⟩
            have hUp : (CaCtxFullAt L ctx st ari cs ⋆
                CaUnaryPre L st cs (nbuf + BitVec.ofNat 64 (144 * i))
                  (cPtr + BitVec.ofNat 64 (144 * i)) (coeffs[i]'hiLtN)
                  (CaFullArrayAt st nbuf (coeffs.take i) ⋆
                   region (nbuf + BitVec.ofNat 64 (144 * (i + 1))) (144 * (len.toNat - (i + 1))) ⋆
                   CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R)) m2 := by
              have hS := sep_mono (P' := CaFullSlot (nbuf + BitVec.ofNat 64 (144 * i)))
                (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h)) hm2
              obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                (by framecalc using hS : (CaCtxFullAt L ctx st ari cs ⋆
                  (CaFullSlot (nbuf + BitVec.ofNat 64 (144 * i)) ⋆
                   (CaFullArrayAt st nbuf (coeffs.take i) ⋆
                    region (nbuf + BitVec.ofNat 64 (144 * (i + 1))) (144 * (len.toNat - (i + 1))) ⋆
                    CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R))) m2)
              exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
                caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) hB
                  (fun mR hR => caPolyRaw_getElem_reads st p cPtr coeffs.length alloc coeffs hiLtN
                    (R := CaFullArrayAt st nbuf (coeffs.take i) ⋆
                      region (nbuf + BitVec.ofNat 64 (144 * (i + 1)))
                        (144 * (len.toNat - (i + 1))) ⋆ R)
                    (by framecalc using hR))⟩
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
            rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
            refine ⟨L, st, ari, cs, coeffs[i]'hiLtN, _, hst, hari, hwfC _ (List.getElem_mem hiLtN),
              hUp, fun rc ar2 m3 hrc har2 hExt2 => ?_⟩
            dsimp only; refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
            · subst h1
              fbranch hbad _hok; · exact absurd hbad (by decide)
              wp_unfold; rw [bv64_ofNat_add_one (by omega)]
              have hArr' : (CaFullArrayAt st nbuf (coeffs.take (i + 1)) ⋆
                  (CaCtxFullAt L ctx st ar2 cs ⋆
                   region (nbuf + BitVec.ofNat 64 (144 * (i + 1))) (144 * (len.toNat - (i + 1))) ⋆
                   CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R)) m3 := by
                rw [List.take_succ_eq_append_getElem hiLtN, caFullArrayAt_append_eq,
                  List.length_take_of_le (Nat.le_of_lt hiLtN)]
                simp only [CaFullArrayAt]; framecalc using hm3
              exact ih (i + 1, ar2) m3 (by omega)
                ⟨by omega, har2, ArenaState.Extends.trans hExt1i hExt2⟩
                (by dsimp only [Mem1]; framecalc using hArr')
            · subst h0
              fbranch _hok hbad
              · wp_unfold
                obtain ⟨ar3, har3, h3, hm3a⟩ := caCtxFullAt_retire_array har2
                  (by framecalc using hm3 : (CaCtxFullAt L ctx st ar2 cs ⋆
                    CaFullArrayAt st nbuf (coeffs.take i) ⋆
                    (CaFullSlot (nbuf + BitVec.ofNat 64 (144 * i)) ⋆
                     region (nbuf + BitVec.ofNat 64 (144 * (i + 1))) (144 * (len.toNat - (i + 1))) ⋆
                     CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R)) m3)
                obtain ⟨ar4, har4, h4, hm4a⟩ := caCtxFullAt_retire_fullSlot har3
                  (by framecalc using hm3a : (CaCtxFullAt L ctx st ar3 cs ⋆
                    CaFullSlot (nbuf + BitVec.ofNat 64 (144 * i)) ⋆
                    (region (nbuf + BitVec.ofNat 64 (144 * (i + 1))) (144 * (len.toNat - (i + 1))) ⋆
                     CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R)) m3)
                obtain ⟨ar5, har5, h5, hm5a⟩ := caCtxFullAt_retire_region har4 (by omega)
                  (by framecalc using hm4a : (CaCtxFullAt L ctx st ar4 cs ⋆
                    region (nbuf + BitVec.ofNat 64 (144 * (i + 1))) (144 * (len.toNat - (i + 1))) ⋆
                    (CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R)) m3)
                have hP := caPolyRaw_to_full (m := m3) (R := CaCtxFullAt L ctx st ar5 cs ⋆ R)
                  rfl hleAlloc halLt (by framecalc using hm5a)
                have hExtAll := ArenaState.Extends.trans hExt1
                  (ArenaState.Extends.trans hExt1i (ArenaState.Extends.trans hExt2
                    (ArenaState.Extends.trans h3 (ArenaState.Extends.trans h4 h5))))
                exact (hQ 0#64 ar5 m3 (Or.inl rfl) har5 hExtAll).2 rfl (by framecalc using hP)
              · exact absurd rfl hbad
          · have hiEq : i = coeffs.length := by rw [hiNat, hlenNat] at hiGe; omega
            subst hiEq; dsimp only [Mem1] at hml; rw [List.take_length] at hml
            let Inv2 : Nat → Prop := fun j => coeffs.length ≤ j ∧ j ≤ len.toNat
            let Mem2 : Nat → Mem 64 → Prop := fun j =>
              CaCtxFullAt L ctx st ari cs ⋆ CaFullArrayAt st nbuf coeffs ⋆
              CaFullSlotsAt (nbuf + BitVec.ofNat 64 (144 * coeffs.length)) (j - coeffs.length) ⋆
              region (nbuf + BitVec.ofNat 64 (144 * j)) (144 * (len.toNat - j)) ⋆
              CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R
            refine wp_while_record (α := Nat)
              (proj := fun j => (BitVec.ofNat 64 j, ())) (μ := fun j => len.toNat - j) Inv2 Mem2 emp
              (fun J2 hJ2 => by
                wp_unfold
                exact hJ2 coeffs.length ml ⟨Nat.le_refl _, by omega⟩
                  (by dsimp only [Mem2]; simp only
                    [Nat.sub_self, CaFullSlotsAt]; framecalc using hml))
              (fun J2 j ml2 ⟨hjGe, hjLe⟩ hml2 ih2 => ?_)
            have hjNat : (BitVec.ofNat 64 j).toNat = j := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp only [Blocks.get]; wp_unfold
            fbranch hjLt hjGeL
            · have hjLtN : j < len.toNat := by rw [hjNat] at hjLt; exact hjLt
              have hmlSp2 : (CaHdrSlot (nbuf + BitVec.ofNat 64 (144 * j)) ⋆
                  (CaCtxFullAt L ctx st ari cs ⋆ CaFullArrayAt st nbuf coeffs ⋆
                   CaFullSlotsAt (nbuf + BitVec.ofNat 64 (144 * coeffs.length))
                     (j - coeffs.length) ⋆
                   region (nbuf + BitVec.ofNat 64 (144 * (j + 1))) (144 * (len.toNat - (j + 1))) ⋆
                   CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R)) ml2 := by
                dsimp only [Mem2] at hml2
                rw [show 144 * (len.toNat - j) = 144 + 144 * (len.toNat - (j + 1)) by omega,
                  region_split (by omega), bv64_mul_144_succ] at hml2
                dsimp only [CaHdrSlot]; framecalc using hml2
              refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
              rw [show BitVec.ofNat 64 j * 144 = BitVec.ofNat 64 (144 * j) from bv64_mul_144_eq j]
              refine ⟨st, _, hst, hmlSp2, fun m2 hm2 => ?_⟩
              dsimp only; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
              have hSlot2 := sep_mono (P' := CaFullSlot (nbuf + BitVec.ofNat 64 (144 * j)))
                (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h)) hm2
              have hSlots' : (CaFullSlotsAt (nbuf + BitVec.ofNat 64 (144 * coeffs.length))
                  (j + 1 - coeffs.length) ⋆
                  (CaCtxFullAt L ctx st ari cs ⋆ CaFullArrayAt st nbuf coeffs ⋆
                   region (nbuf + BitVec.ofNat 64 (144 * (j + 1))) (144 * (len.toNat - (j + 1))) ⋆
                   CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆ R)) m2 := by
                rw [show j + 1 - coeffs.length = (j - coeffs.length) + 1 by omega,
                  caFullSlotsAt_add_eq, bv64_mul_144_add,
                  show coeffs.length + (j - coeffs.length) = j by omega]
                simp only [CaFullSlotsAt]; framecalc using hSlot2
              exact ih2 (j + 1) m2 (by omega) ⟨by omega, by omega⟩
                (by dsimp only [Mem2]; framecalc using hSlots')
            · have hjEq : j = len.toNat := by rw [hjNat] at hjGeL; omega
              subst hjEq; dsimp only [Mem2] at hml2
              simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hml2
              unfold CaPolyRaw at hml2
              obtain ⟨hstC, hm3⟩ := store_cell64 (m := ml2) nbuf
                (by framecalc using hml2 : (cell64 p cPtr ⋆
                  (cell64 (p + 8#64) (BitVec.ofNat 64 coeffs.length) ⋆
                   cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaCtxFullAt L ctx st ari cs ⋆
                   CaFullArrayAt st nbuf coeffs ⋆
                   CaFullSlotsAt (nbuf + BitVec.ofNat 64 (144 * coeffs.length))
                     (len.toNat - coeffs.length) ⋆
                   CaFullArrayAt st cPtr coeffs ⋆
                   CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * coeffs.length))
                     (alloc - coeffs.length) ⋆ R)) ml2)
              let m3 := storeMem ml2 i64 p nbuf
              have hm3' : (cell64 p nbuf ⋆ _) m3 := hm3
              obtain ⟨hstA, hm4⟩ := store_cell64 (m := m3) len
                (by framecalc using hm3' : (cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
                  (cell64 p nbuf ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 coeffs.length) ⋆
                   CaCtxFullAt L ctx st ari cs ⋆ CaFullArrayAt st nbuf coeffs ⋆
                   CaFullSlotsAt (nbuf + BitVec.ofNat 64 (144 * coeffs.length))
                     (len.toNat - coeffs.length) ⋆
                   CaFullArrayAt st cPtr coeffs ⋆
                   CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * coeffs.length))
                     (alloc - coeffs.length) ⋆ R)) m3)
              let m4 := storeMem m3 i64 (p + 16#64) len
              have hm4' : (cell64 (p + 16#64) len ⋆ _) m4 := hm4
              refine ⟨hstC, hstA, ?_⟩
              obtain ⟨ar2, har2, h2, hm2a⟩ := caCtxFullAt_retire_array hari
                (by framecalc using hm4' : (CaCtxFullAt L ctx st ari cs ⋆
                  CaFullArrayAt st cPtr coeffs ⋆
                  (cell64 p nbuf ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 coeffs.length) ⋆
                   cell64 (p + 16#64) len ⋆ CaFullArrayAt st nbuf coeffs ⋆
                   CaFullSlotsAt (nbuf + BitVec.ofNat 64 (144 * coeffs.length))
                     (len.toNat - coeffs.length) ⋆
                   CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * coeffs.length))
                     (alloc - coeffs.length) ⋆ R)) m4)
              obtain ⟨ar3, har3, h3, hm3a⟩ := caCtxFullAt_retire_slots har2
                (by framecalc using hm2a : (CaCtxFullAt L ctx st ar2 cs ⋆
                  CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * coeffs.length))
                    (alloc - coeffs.length) ⋆
                  (cell64 p nbuf ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 coeffs.length) ⋆
                   cell64 (p + 16#64) len ⋆ CaFullArrayAt st nbuf coeffs ⋆
                   CaFullSlotsAt (nbuf + BitVec.ofNat 64 (144 * coeffs.length))
                     (len.toNat - coeffs.length) ⋆ R)) m4)
              have hlenBv : BitVec.ofNat 64 len.toNat = len :=
                BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              have hExtAll := ArenaState.Extends.trans hExt1
                (ArenaState.Extends.trans hExt1i (ArenaState.Extends.trans h2 h3))
              exact (hQ 1#64 ar3 m4 (Or.inr rfl) har3 hExtAll).1 rfl
                ⟨nbuf, len.toNat, by omega, Nat.le_refl _, hlenLt,
                  by rw [hlenBv]; framecalc using hm3a⟩

/-! ## 3. `ca_poly_normalise_wp` (Fn 88), `ca_poly_zero_wp` (Fn 89), `ca_poly_one_wp` (Fn 90) -/

theorem ca_poly_normalise_wp (Γ : Env) :
    ∀ xs m Q X, caPolyNormaliseFullSpec xs m Q X →
      Func.wp Γ ca_poly_normalise.body xs m Q X := by
  rintro ⟨ctx, p, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, coeffs, R, hst, har, hwfC, hm, hQ⟩
  obtain ⟨hwfCtx, _⟩ := caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaPolyFullAt st p coeffs ⋆ R)) m)
  obtain ⟨cPtr, alloc, hleAlloc, halLt, hmRaw⟩ := caPolyFullAt_to_raw
    (by framecalc using hm : (CaPolyFullAt st p coeffs ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  dsimp only [Func.wp, ca_poly_normalise, ca_poly_normalise_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 coeffs.length,
    caPolyRaw_load_len st p cPtr coeffs.length alloc coeffs hmRaw, ?_⟩
  let Inv : Nat → Prop := fun k =>
    k ≤ coeffs.length ∧
    ∀ z : CComplex, evalCaPolyD cs.toRef (coeffs.take k) z = evalCaPolyD cs.toRef coeffs z
  refine wp_while_record_break (β := Nat) (α := Nat)
    (projBrk := fun k => (BitVec.ofNat 64 k, ())) (BrkInv := Inv) (BrkMem := fun _ ml => ml = m)
    (projLp := fun k => (BitVec.ofNat 64 k, ())) (μ := id) (Inv := Inv)
    (MemPred := fun _ ml => ml = m) (R := emp)
    (hafter := fun _ k ml ⟨hkLe, hkEval⟩ hml => ?_)
    (hbody := fun B Llp k ml hB hLlp ⟨hkLe, hkEval⟩ hml => ?_)
    (hentry := fun _ Llp _ hLlp => by
      wp_unfold; exact hLlp coeffs.length m ⟨Nat.le_refl _, fun z => by rw [List.take_length]⟩
        (by rw [sep_emp]))
  · rw [sep_emp] at hml; subst ml; simp only [Blocks.get]; wp_unfold
    unfold CaPolyRaw at hmRaw
    obtain ⟨hstL, hm'⟩ := store_cell64 (m := m) (BitVec.ofNat 64 k)
      (by framecalc using hmRaw : (cell64 (p + 8#64) (BitVec.ofNat 64 coeffs.length) ⋆
        (cell64 p cPtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullArrayAt st cPtr coeffs ⋆
         CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * coeffs.length)) (alloc - coeffs.length) ⋆
         CaCtxFullAt L ctx st ar cs ⋆ R)) m)
    refine ⟨hstL, ?_⟩
    let m' := storeMem m i64 (p + 8#64) (BitVec.ofNat 64 k)
    have hm'1 : (cell64 (p + 8#64) (BitVec.ofNat 64 k) ⋆ _) m' := hm'
    have htkLen : (coeffs.take k).length = k := List.length_take_of_le hkLe
    have hPoly' : (CaPolyRaw st p cPtr (coeffs.take k).length alloc (coeffs.take k) ⋆
        (CaCtxFullAt L ctx st ar cs ⋆ R)) m' := by
      have hsp : coeffs = coeffs.take k ++ coeffs.drop k := (List.take_append_drop k coeffs).symm
      rw [hsp, caFullArrayAt_append_eq, htkLen] at hm'1
      have hS :=
        sep_mono (P' := CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * k)) (coeffs.drop k).length)
        (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
        (by framecalc using hm'1 :
          (CaFullArrayAt st (cPtr + BitVec.ofNat 64 (144 * k)) (coeffs.drop k) ⋆
          (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 k) ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullArrayAt st cPtr (coeffs.take k) ⋆
           CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * coeffs.length)) (alloc - coeffs.length) ⋆
           CaCtxFullAt L ctx st ar cs ⋆ R)) m')
      rw [List.length_drop] at hS
      unfold CaPolyRaw; rw [htkLen]
      rw [show alloc - k = (coeffs.length - k) + (alloc - coeffs.length) by omega,
        caFullSlotsAt_add_eq, bv64_mul_144_add,
          show k + (coeffs.length - k) = coeffs.length by omega]
      framecalc using hS
    have hFull := caPolyRaw_to_full rfl (by omega) halLt hPoly'
    exact hQ (coeffs.take k) m' (by rw [htkLen]) (by rw [htkLen]; exact hkLe)
      (fun c hc => hwfC c (List.mem_of_mem_take hc)) hkEval (by framecalc using hFull)
  · rw [sep_emp] at hml; subst ml
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Blocks.get]; wp_unfold
    fbranch hkPos hkZero
    · have hkPosN : 0 < k := by rw [hkNat] at hkPos; exact hkPos
      have hkm1 : k - 1 < coeffs.length := by omega
      obtain ⟨sp, fi, qn, hldSp, hldFi, hldQn, hZero⟩ :=
        caReads_zero_check hwfCtx (hwfC _ (List.getElem_mem hkm1))
          (caPolyRaw_getElem_reads st p cPtr coeffs.length alloc coeffs hkm1 hmRaw)
      refine ⟨cPtr, caPolyRaw_load_coeffs st p cPtr coeffs.length alloc coeffs hmRaw, ?_⟩
      rw [bv64_ofNat_sub_one hkPosN (by omega),
        show BitVec.ofNat 64 (k - 1) * 144 = BitVec.ofNat 64 (144 * (k - 1)) from bv64_mul_144_eq _]
      refine ⟨sp, hldSp, ?_⟩
      fbranch hsp0 hspNz
      · refine ⟨fi, hldFi, ?_⟩
        fbranch hfi0 hfiNz
        · refine ⟨qn, hldQn, ?_⟩
          fbranch hqn1 hqnNe
          · have hEval' : ∀ z : CComplex,
                evalCaPolyD cs.toRef (coeffs.take (k - 1)) z = evalCaPolyD cs.toRef coeffs z := by
              intro z
              have htk : coeffs.take k = coeffs.take (k - 1) ++ [coeffs[k - 1]'hkm1] := by
                have := List.take_succ_eq_append_getElem hkm1
                rwa [show k - 1 + 1 = k by omega] at this
              rw [← hkEval z, htk, evalCaPolyD_append_zero _ _ _ (hZero hsp0 hfi0 hqn1)]
            exact hLlp (k - 1) m (by dsimp only [id]; omega) ⟨by omega, hEval'⟩ (by rw [sep_emp])
          · exact hB k m ⟨hkLe, hkEval⟩ (by rw [sep_emp])
        · exact hB k m ⟨hkLe, hkEval⟩ (by rw [sep_emp])
      · exact hB k m ⟨hkLe, hkEval⟩ (by rw [sep_emp])
    · exact hB k m ⟨hkLe, hkEval⟩ (by rw [sep_emp])

theorem ca_poly_zero_wp (Γ : Env) :
    ∀ xs m Q X, caPolyZeroFullSpec xs m Q X → Func.wp Γ ca_poly_zero.body xs m Q X := by
  rintro ⟨ctx, p, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, coeffs, R, _, _, hm, hQ⟩
  obtain ⟨cPtr, alloc, hleAlloc, halLt, hmRaw⟩ := caPolyFullAt_to_raw
    (by framecalc using hm : (CaPolyFullAt st p coeffs ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  have hSl := caPolyRaw_to_slots hleAlloc hmRaw
  obtain ⟨hstL, hm'⟩ := store_cell64 (m := m) 0#64
    (by framecalc using hSl : (cell64 (p + 8#64) (BitVec.ofNat 64 coeffs.length) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullSlotsAt cPtr alloc ⋆
       CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  dsimp only [Func.wp, ca_poly_zero, ca_poly_zero_body]
  wp_unfold
  rw [show (8 : BitVec 64) = 8#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl]
  refine ⟨hstL, ?_⟩
  let m' := storeMem m i64 (p + 8#64) 0#64
  have hm'0 : (cell64 (p + 8#64) 0#64 ⋆
      (cell64 p cPtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullSlotsAt cPtr alloc ⋆
       CaCtxFullAt L ctx st ar cs ⋆ R)) m' := hm'
  have hm'1 : (CaPolyRaw st p cPtr ([] : List CaElemRef).length alloc [] ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ R)) m' := by
    unfold CaPolyRaw
    simp only [List.length_nil, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
    framecalc using hm'0
  have hP0 := caPolyRaw_to_full rfl (Nat.zero_le _) halLt hm'1
  exact hQ m' (by framecalc using hP0)

theorem ca_poly_one_wp (Γ : Env)
    (hFit : Γ.Has "ca_poly_fit_length" caPolyFitLengthFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec) :
    ∀ xs m Q X, caPolyOneFullSpec xs m Q X → Func.wp Γ ca_poly_one.body xs m Q X := by
  rintro ⟨ctx, p, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, coeffs, R, hst, har, hwfC, hm, hQ⟩
  dsimp only [Func.wp, ca_poly_one, ca_poly_one_body]
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, coeffs, R, hst, har, hwfC, hm, fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
  dsimp only; refine ⟨fun h1 ⟨cPtr, alloc, hleAlloc, h1Le, halLt, hm1⟩ => ?_, fun h0 hm1 => ?_⟩
  · subst h1
    fbranch hbad _hok; · exact absurd hbad (by decide)
    have h1LeN : 1 ≤ alloc := by simpa using h1Le
    have hRaw1 : (CaPolyRaw st p cPtr coeffs.length alloc coeffs ⋆
        (CaCtxFullAt L ctx st ar1 cs ⋆ R)) m1 := by unfold CaPolyRaw; framecalc using hm1
    have hSl1 := caPolyRaw_to_slots hleAlloc hRaw1
    rw [show alloc = 1 + (alloc - 1) by omega, caFullSlotsAt_add_eq] at hSl1
    simp only [CaFullSlotsAt, Nat.mul_one] at hSl1
    wp_unfold; refine ⟨cPtr, loadVal_cell64 (by framecalc using hm1), ?_⟩
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    rw [show cPtr + (0 : BitVec 64) * 144 = cPtr by bv_normalize]
    refine ⟨L, st, ar1, cs, cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 coeffs.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (1 + (alloc - 1))) ⋆
      CaFullSlotsAt (cPtr + 144#64) (alloc - 1) ⋆ R, hst, har1, by framecalc using hSl1,
      fun ar2 m2 har2 hExt2 hm2 => ?_⟩
    dsimp only
    rw [show 1 + (alloc - 1) = alloc by omega] at hm2
    obtain ⟨hstL, hm3⟩ := store_cell64 (m := m2) 1#64
      (by framecalc using hm2 : (cell64 (p + 8#64) (BitVec.ofNat 64 coeffs.length) ⋆
        (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullAt st cPtr (.rat 1) ⋆ cell64 p cPtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullSlotsAt (cPtr + 144#64) (alloc - 1) ⋆
           R)) m2)
    wp_unfold
    rw [show (8 : BitVec 64) = 8#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl]
    refine ⟨hstL, ?_⟩
    let m3 := storeMem m2 i64 (p + 8#64) 1#64
    have hm3a : (cell64 (p + 8#64) 1#64 ⋆
        (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullAt st cPtr (.rat 1) ⋆ cell64 p cPtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullSlotsAt (cPtr + 144#64) (alloc - 1) ⋆
           R)) m3 := hm3
    have hm3' : (CaPolyRaw st p cPtr ([.rat 1] : List CaElemRef).length alloc [.rat 1] ⋆
        (CaCtxFullAt L ctx st ar2 cs ⋆ R)) m3 := by
      unfold CaPolyRaw; simp only [List.length_singleton, CaFullArrayAt, Nat.mul_one]
      framecalc using hm3a
    have hP1 := caPolyRaw_to_full rfl h1LeN halLt hm3'
    exact (hQ 1#64 ar2 m3 (Or.inr rfl) har2 (ArenaState.Extends.trans hExt1 hExt2)).1 rfl
      (by framecalc using hP1)
  · subst h0
    fbranch _hok hbad
    · wp_unfold; exact (hQ 0#64 ar1 m1 (Or.inl rfl) har1 hExt1).2 rfl hm1
    · exact absurd rfl hbad

/-! ## 4. `ca_poly_set_wp` (Fn 91) & `ca_poly_evaluate_wp` (Fn 94) -/

theorem ca_poly_set_wp (Γ : Env)
    (hFit : Γ.Has "ca_poly_fit_length" caPolyFitLengthFullSpec)
    (hSet : Γ.Has "ca_set" caSetFullSpec) :
    ∀ xs m Q X, caPolySetFullSpec xs m Q X → Func.wp Γ ca_poly_set.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, csRes, csA, R, hst, har, hwfR, hwfA, hm, hQ⟩
  dsimp only [Func.wp, ca_poly_set, ca_poly_set_body]
  fbranch hEqPtr hNePtr
  · subst hEqPtr; simp only [↓reduceIte] at hm
    obtain ⟨mA, mRest, hu, hd, ⟨_, hPoly⟩, hRest⟩ := sep_iff.mp
      (by framecalc using hm : ((fun m0 => csRes = csA ∧ CaPolyFullAt st resPtr csA m0) ⋆
        (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
    have hTot := sep_iff.mpr ⟨mA, mRest, hu, hd, hPoly, hRest⟩
    exact (hQ 1#64 ar m (Or.inr rfl) har (ArenaState.Extends.refl ar)).1 rfl
      (by simp only [↓reduceIte]; framecalc using hTot)
  · simp only [hNePtr, ↓reduceIte] at hm
    obtain ⟨cA, allocA, hleA, hltA, hmRawA⟩ := caPolyFullAt_to_raw
      (by framecalc using hm :
        (CaPolyFullAt st aPtr csA ⋆ (CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st resPtr csRes ⋆ R))
          m)
    have hlenANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨BitVec.ofNat 64 csA.length,
      caPolyRaw_load_len st aPtr cA csA.length allocA csA hmRawA, ?_⟩
    fbranch hLenZ hLenNz
    · have hA0 : csA = [] := by
        have := congrArg BitVec.toNat hLenZ; rw [hlenANat] at this
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      subst hA0
      obtain ⟨cR, allocR, hleR, hltR, hmRawR⟩ := caPolyFullAt_to_raw
        (by framecalc using hm :
          (CaPolyFullAt st resPtr csRes ⋆
            (CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st aPtr [] ⋆ R)) m)
      have hSlR := caPolyRaw_to_slots hleR hmRawR
      obtain ⟨hstL, hm'⟩ := store_cell64 (m := m) 0#64
        (by framecalc using hSlR : (cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
          (cell64 resPtr cR ⋆ cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
           CaFullSlotsAt cR allocR ⋆ CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st aPtr [] ⋆ R)) m)
      rw [show (8 : BitVec 64) = 8#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl]
      refine ⟨hstL, ?_⟩
      let m' := storeMem m i64 (resPtr + 8#64) 0#64
      have hm'0 : (cell64 (resPtr + 8#64) 0#64 ⋆
          (cell64 resPtr cR ⋆ cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
           CaFullSlotsAt cR allocR ⋆ CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st aPtr [] ⋆
             R)) m' := hm'
      have hm'1 : (CaPolyRaw st resPtr cR ([] : List CaElemRef).length allocR [] ⋆
          (CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st aPtr [] ⋆ R)) m' := by
        unfold CaPolyRaw
        simp only [List.length_nil, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
        framecalc using hm'0
      have hP0 := caPolyRaw_to_full rfl (Nat.zero_le _) hltR hm'1
      exact (hQ 1#64 ar m' (Or.inr rfl) har (ArenaState.Extends.refl ar)).1 rfl
        (by simp only [hNePtr, ↓reduceIte]; framecalc using hP0)
    · refine ⟨BitVec.ofNat 64 csA.length,
        caPolyRaw_load_len st aPtr cA csA.length allocA csA hmRawA, ?_⟩
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ar, cs, csRes, CaPolyFullAt st aPtr csA ⋆ R, hst, har, hwfR,
        by framecalc using hm, fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
      dsimp only; refine ⟨fun h1 ⟨cR, allocR, hleR, hALeR, hltR, hm1⟩ => ?_, fun h0 hm1 => ?_⟩
      · subst h1
        fbranch hbad _hok; · exact absurd hbad (by decide)
        rw [hlenANat] at hALeR
        have hRawR1 : (CaPolyRaw st resPtr cR csRes.length allocR csRes ⋆
            (CaCtxFullAt L ctx st ar1 cs ⋆ CaPolyFullAt st aPtr csA ⋆ R)) m1 := by
          unfold CaPolyRaw; framecalc using hm1
        have hSlR1 := caPolyRaw_to_slots hleR hRawR1
        obtain ⟨cA1, allocA1, hleA1, hltA1, hm1RawA⟩ := caPolyFullAt_to_raw
          (by framecalc using hSlR1 : (CaPolyFullAt st aPtr csA ⋆
            (CaCtxFullAt L ctx st ar1 cs ⋆ cell64 resPtr cR ⋆
             cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
             cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR allocR ⋆ R)) m1)
        let Inv : Nat × ArenaState → Prop := fun ⟨i, ari⟩ =>
          i ≤ csA.length ∧ ari.Wf ∧ ar1.Extends ari
        let MemL : Nat × ArenaState → Mem 64 → Prop := fun ⟨i, ari⟩ =>
          CaCtxFullAt L ctx st ari cs ⋆
          CaPolyRaw st resPtr cR csRes.length allocR (csA.take i) ⋆
          CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R
        refine wp_while_record (α := Nat × ArenaState)
          (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => csA.length - s.1) Inv MemL emp
          (fun J hJ => by
            wp_unfold
            exact hJ (0, ar1) m1 ⟨Nat.zero_le _, har1, ArenaState.Extends.refl ar1⟩
              (by dsimp only [MemL]
                  have h1 : (CaPolyRaw st resPtr cR csRes.length allocR [] ⋆
                      (CaCtxFullAt L ctx st ar1 cs ⋆ CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆
                        R)) m1 := by
                    obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
                      (by framecalc using hm1RawA :
                        ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                          cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                            CaFullSlotsAt cR allocR) ⋆
                         (CaCtxFullAt L ctx st ar1 cs ⋆
                          CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R)) m1)
                    have hPR : CaPolyRaw st resPtr cR csRes.length allocR [] mP := by
                      unfold CaPolyRaw; simp only [List.length_nil, CaFullArrayAt, Nat.mul_zero,
                        Nat.sub_zero, BitVec.add_zero]; framecalc using hP
                    exact sep_iff.mpr ⟨mP, mO, hu, hd, hPR, hO⟩
                  rw [List.take_zero]; framecalc using h1))
          (fun J ⟨i, ari⟩ ml ⟨hiLe, hari, hExt1i⟩ hml ih => ?_)
        have hiNat : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hldLenAl : loadVal ml i64 (aPtr + 8#64) = some (BitVec.ofNat 64 csA.length) :=
          caPolyRaw_load_len st aPtr cA1 csA.length allocA1 csA
            (by dsimp only [MemL] at hml; framecalc using hml)
        simp only [Blocks.get]; wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLenAl, ?_⟩
        fbranch hiLt hiGe
        · have hiLtN : i < csA.length := by rw [hiNat, hlenANat] at hiLt; exact hiLt
          have hldCR : loadVal ml i64 resPtr = some cR :=
            caPolyRaw_load_coeffs st resPtr cR csRes.length allocR (csA.take i)
              (by dsimp only [MemL] at hml; framecalc using hml)
          have hldCA : loadVal ml i64 aPtr = some cA1 :=
            caPolyRaw_load_coeffs st aPtr cA1 csA.length allocA1 csA
              (by dsimp only [MemL] at hml; framecalc using hml)
          refine ⟨cR, hldCR, cA1, hldCA, ?_⟩
          have hPeel : (CaCtxFullAt L ctx st ari cs ⋆
              CaFullSlot (cR + BitVec.ofNat 64 (144 * i)) ⋆
              (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
               CaFullArrayAt st cR (csA.take i) ⋆
               CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (i + 1))) (allocR - (i + 1)) ⋆
               CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R)) ml := by
            dsimp only [MemL] at hml
            have h1 : (CaPolyRaw st resPtr cR csRes.length allocR (csA.take i) ⋆
                (CaCtxFullAt L ctx st ari cs ⋆ CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R))
                  ml := by
              framecalc using hml
            obtain ⟨mR0, mO0, hu0, hd0, hR0, hO0⟩ := sep_iff.mp h1
            unfold CaPolyRaw at hR0
            rw [List.length_take_of_le (Nat.le_of_lt hiLtN),
              show allocR - i = 1 + (allocR - (i + 1)) by omega, caFullSlotsAt_add_eq,
              show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hR0
            simp only [CaFullSlotsAt] at hR0
            have hTot := sep_iff.mpr ⟨mR0, mO0, hu0, hd0, hR0, hO0⟩; framecalc using hTot
          have hUp : (CaCtxFullAt L ctx st ari cs ⋆
              CaUnaryPre L st cs (cR + BitVec.ofNat 64 (144 * i))
                (cA1 + BitVec.ofNat 64 (144 * i)) (csA[i]'hiLtN)
                (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                 cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                 CaFullArrayAt st cR (csA.take i) ⋆
                 CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (i + 1))) (allocR - (i + 1)) ⋆
                 CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R)) ml := by
            obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
              (by framecalc using hPeel : (CaCtxFullAt L ctx st ari cs ⋆
                (CaFullSlot (cR + BitVec.ofNat 64 (144 * i)) ⋆
                 (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                  cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                  CaFullArrayAt st cR (csA.take i) ⋆
                  CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (i + 1))) (allocR - (i + 1)) ⋆
                  CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R))) ml)
            exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
              caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) hB
                (fun mR hR => caPolyRaw_getElem_reads st aPtr cA1 csA.length allocA1 csA hiLtN
                  (R := cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                    cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                    CaFullArrayAt st cR (csA.take i) ⋆
                    CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (i + 1))) (allocR - (i + 1)) ⋆ R)
                  (by framecalc using hR))⟩
          refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
          refine ⟨L, st, ari, cs, csA[i]'hiLtN, _, hst, hari, hwfA _ (List.getElem_mem hiLtN), hUp,
            fun rc ar2 m2 hrc har2 hExt2 => ?_⟩
          dsimp only; refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
          · subst h1
            fbranch hbad _hok; · exact absurd hbad (by decide)
            wp_unfold; rw [bv64_ofNat_add_one (by omega)]
            have hArr' : (MemL (i + 1, ar2) ⋆ emp) m2 := by
              obtain ⟨mP, mRest2, hu2, hd2, hP, hRest2⟩ := sep_iff.mp
                (by framecalc using hm2 :
                  ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                    cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                      CaFullArrayAt st cR (csA.take i) ⋆
                    CaFullAt st (cR + BitVec.ofNat 64 (144 * i)) (csA[i]'hiLtN) ⋆
                    CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (i + 1))) (allocR - (i + 1))) ⋆
                   (CaCtxFullAt L ctx st ar2 cs ⋆ CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R))
                     m2)
              have hPR : CaPolyRaw st resPtr cR csRes.length allocR (csA.take (i + 1)) mP := by
                unfold CaPolyRaw
                rw [List.length_take_of_le (by omega : i + 1 ≤ csA.length),
                  List.take_succ_eq_append_getElem hiLtN, caFullArrayAt_append_eq,
                  List.length_take_of_le (Nat.le_of_lt hiLtN)]
                simp only [CaFullArrayAt]; framecalc using hP
              have hTot := sep_iff.mpr ⟨mP, mRest2, hu2, hd2, hPR, hRest2⟩
              dsimp only [MemL]; framecalc using hTot
            exact ih (i + 1, ar2) m2 (by omega)
              ⟨by omega, har2, ArenaState.Extends.trans hExt1i hExt2⟩ hArr'
          · subst h0
            fbranch _hok hbad
            · wp_unfold
              have hS := sep_mono (P' := CaFullSlotsAt cR (csA.take i).length)
                (fun _ hx => caFullArrayAt_to_caFullSlotsAt hx)
                (by framecalc using hm2 : (CaFullArrayAt st cR (csA.take i) ⋆
                  (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullSlot (cR + BitVec.ofNat 64 (144 * i)) ⋆
                   cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                   cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                   CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (i + 1))) (allocR - (i + 1)) ⋆
                   CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R)) m2)
              rw [List.length_take_of_le (Nat.le_of_lt hiLtN)] at hS
              have hSlotR : (CaPolySlot resPtr ⋆
                  (CaCtxFullAt L ctx st ar2 cs ⋆ CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R))
                    m2 := by
                obtain ⟨mP, mRest2, hu2, hd2, hP, hRest2⟩ := sep_iff.mp
                  (by framecalc using hS :
                    ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                      cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                      CaFullSlotsAt cR i ⋆ CaFullSlot (cR + BitVec.ofNat 64 (144 * i)) ⋆
                      CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (i + 1))) (allocR - (i + 1))) ⋆
                     (CaCtxFullAt L ctx st ar2 cs ⋆
                      CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R)) m2)
                have hSlot : CaPolySlot resPtr mP := by
                  refine ⟨cR, csRes.length, allocR, hleR, hltR, ?_⟩
                  rw [show allocR = i + (1 + (allocR - (i + 1))) by omega,
                    caFullSlotsAt_add_eq, caFullSlotsAt_add_eq,
                    show 144 * 1 = 144 by decide, bv64_mul_144_succ]
                  simp only [CaFullSlotsAt]; framecalc using hP
                exact sep_iff.mpr ⟨mP, mRest2, hu2, hd2, hSlot, hRest2⟩
              have hPolyA := caPolyRaw_to_full (m := m2)
                (R := CaCtxFullAt L ctx st ar2 cs ⋆ CaPolySlot resPtr ⋆ R)
                rfl hleA1 hltA1 (by framecalc using hSlotR)
              exact (hQ 0#64 ar2 m2 (Or.inl rfl) har2
                (ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt1i hExt2))).2 rfl
                (by simp only [hNePtr, ↓reduceIte]; framecalc using hPolyA)
            · exact absurd rfl hbad
        · have hiEq : i = csA.length := by rw [hiNat, hlenANat] at hiGe; omega
          subst hiEq; dsimp only [MemL] at hml; rw [List.take_length] at hml
          have h1 : (CaPolyRaw st resPtr cR csRes.length allocR csA ⋆
              (CaCtxFullAt L ctx st ari cs ⋆ CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R))
                ml := by
            framecalc using hml
          obtain ⟨mR0, mO0, hu0, hd0, hR0, hO0⟩ := sep_iff.mp h1
          unfold CaPolyRaw at hR0
          have hFlat0 := sep_iff.mpr ⟨mR0, mO0, hu0, hd0, hR0, hO0⟩
          obtain ⟨hstL, hm'⟩ := store_cell64 (m := ml) (BitVec.ofNat 64 csA.length)
            (by framecalc using hFlat0 : (cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
              (CaCtxFullAt L ctx st ari cs ⋆ cell64 resPtr cR ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR csA ⋆
               CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * csA.length)) (allocR - csA.length) ⋆
               CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R)) ml)
          refine ⟨BitVec.ofNat 64 csA.length, hldLenAl, hstL, ?_⟩
          let m' := storeMem ml i64 (resPtr + 8#64) (BitVec.ofNat 64 csA.length)
          have hm'0 : (cell64 (resPtr + 8#64) (BitVec.ofNat 64 csA.length) ⋆
              (CaCtxFullAt L ctx st ari cs ⋆ cell64 resPtr cR ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR csA ⋆
               CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * csA.length)) (allocR - csA.length) ⋆
               CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R)) m' := hm'
          have hm'1 : (CaPolyRaw st resPtr cR csA.length allocR csA ⋆
              (CaCtxFullAt L ctx st ari cs ⋆ CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R))
                m' := by
            obtain ⟨mP, mRest2, hu2, hd2, hP, hRest2⟩ := sep_iff.mp
              (by framecalc using hm'0 :
                ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csA.length) ⋆
                  cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR csA ⋆
                  CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * csA.length)) (allocR - csA.length)) ⋆
                 (CaCtxFullAt L ctx st ari cs ⋆ CaPolyRaw st aPtr cA1 csA.length allocA1 csA ⋆ R))
                   m')
            exact sep_iff.mpr ⟨mP, mRest2, hu2, hd2, hP, hRest2⟩
          have hP1 := caPolyRaw_to_full rfl hALeR hltR hm'1
          have hP2 := caPolyRaw_to_full (m := m')
            (R := CaCtxFullAt L ctx st ari cs ⋆ CaPolyFullAt st resPtr csA ⋆ R)
            rfl hleA1 hltA1 (by framecalc using hP1)
          exact (hQ 1#64 ari m' (Or.inr rfl) hari (ArenaState.Extends.trans hExt1 hExt1i)).1 rfl
            (by simp only [hNePtr, ↓reduceIte]; framecalc using hP2)
      · subst h0
        fbranch _hok hbad
        · wp_unfold
          have hSlot :=
            sep_mono (P' := CaPolySlot resPtr) (fun _ hx => caPolyFullAt_to_caPolySlot hx)
            (by framecalc using hm1 : (CaPolyFullAt st resPtr csRes ⋆
              (CaCtxFullAt L ctx st ar1 cs ⋆ CaPolyFullAt st aPtr csA ⋆ R)) m1)
          exact (hQ 0#64 ar1 m1 (Or.inl rfl) har1 hExt1).2 rfl
            (by simp only [hNePtr, ↓reduceIte]; framecalc using hSlot)
        · exact absurd rfl hbad

private theorem horner_drop_step (p : List CComplex) (z : CComplex) {i : Nat} (hi : i < p.length) :
    ((p.drop i).reverse.foldl (fun acc c => CComplex.cAdd (CComplex.cMul acc z) c) (0, 0)) =
      CComplex.cAdd
        (CComplex.cMul
          ((p.drop (i + 1)).reverse.foldl (fun acc c => CComplex.cAdd (CComplex.cMul acc z) c)
            (0, 0)) z)
        (p[i]'hi) := by
  rw [List.drop_eq_getElem_cons hi, List.reverse_cons, List.foldl_append]; rfl

theorem ca_poly_evaluate_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hSet : Γ.Has "ca_set" caSetFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec) :
    ∀ xs m Q X, caPolyEvaluateFullSpec xs m Q X →
      Func.wp Γ ca_poly_evaluate.body xs m Q X := by
  rintro ⟨ctx, resPtr, pPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, coeffs, x, R, hst, har, hwfC, hwfX, hscC, hscX, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆
      (CaPolyFullAt st pPtr coeffs ⋆ CaUnaryPre L st cs resPtr xPtr x R)) m)).1
  obtain ⟨cPtr, alloc, hleAlloc, halLt, hmRaw⟩ := caPolyFullAt_to_raw
    (by framecalc using hm : (CaPolyFullAt st pPtr coeffs ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R)) m)
  have hlenNat : (BitVec.ofNat 64 coeffs.length).toNat = coeffs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, ca_poly_evaluate, ca_poly_evaluate_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 coeffs.length,
    caPolyRaw_load_len st pPtr cPtr coeffs.length alloc coeffs hmRaw, ?_⟩
  fbranch hLenZ hLenNz
  · have hC0 : coeffs = [] := by
      have := congrArg BitVec.toNat hLenZ; rw [hlenNat] at this
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    subst hC0
    have hSlot := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ hx => caUnaryPre_to_caFullSlot hx)
      (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr x R ⋆
        (CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st pPtr [])) m)
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, CaPolyFullAt st pPtr [] ⋆ R, hst, har, by framecalc using hSlot,
      fun ar1 m1 har1 hExt1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact
      (hQ 1#64 st ar1 cs (.rat 0) m1 (Or.inr rfl) (CaStep.of_arena hst har1 hExt1)).1 rfl trivial
      (fun _ _ _ => by simp [caDen, evalCaPolyD, CReal.ofRat_zero]) (by framecalc using hm1)
  · have hLenPos : 0 < coeffs.length := by
      cases hlen : coeffs.length with
      | zero => exact absurd (by rw [hlen]; rfl) hLenNz
      | succ _ => exact Nat.zero_lt_succ _
    have hmCtx : (CaCtxFullAt L ctx st ar cs ⋆
        (CaPolyRaw st pPtr cPtr coeffs.length alloc coeffs ⋆
         CaUnaryPre L st cs resPtr xPtr x R)) m := by framecalc using hmRaw
    refine ⟨L.polyPtr, caCtxFullAt_load_poly hmCtx, L.arenaPtr, caCtxFullAt_load_arena hmCtx, ?_⟩
    refine wp_ca_arena_alloc (bytes := 144#64) (al := 144) hAlloc har rfl rfl (by decide) hmCtx
      (fun m1 hm1 => ?_) (fun acc ar1 m1 haccNe har1 hExt1 hm1 => ?_)
    · fbranch _h hne
      · wp_unfold
        have hP := caPolyRaw_to_full (m := m1)
          (R := CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R)
          rfl hleAlloc halLt (by framecalc using hm1)
        have hS := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ hx => caUnaryPre_to_caFullSlot hx)
          (by framecalc using hP : (CaUnaryPre L st cs resPtr xPtr x R ⋆
            (CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st pPtr coeffs)) m1)
        exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
          (by framecalc using hS)
      · exact absurd rfl hne
    · fbranch h0 _hne
      · exact absurd h0 haccNe
      · have htopIdx : coeffs.length - 1 < coeffs.length := by omega
        refine ⟨BitVec.ofNat 64 coeffs.length,
          caPolyRaw_load_len st pPtr cPtr coeffs.length alloc coeffs (by framecalc using hm1), ?_⟩
        wp_unfold
        refine ⟨cPtr, caPolyRaw_load_coeffs st pPtr cPtr coeffs.length alloc coeffs
          (by framecalc using hm1), ?_⟩
        rw [bv64_ofNat_sub_one hLenPos (by omega),
          show BitVec.ofNat 64 (coeffs.length - 1) * 144 =
            BitVec.ofNat 64 (144 * (coeffs.length - 1)) from bv64_mul_144_eq _]
        have hAccPre : (CaCtxFullAt L ctx st ar1 cs ⋆
            CaUnaryPre L st cs acc (cPtr + BitVec.ofNat 64 (144 * (coeffs.length - 1)))
              (coeffs[coeffs.length - 1]'htopIdx)
              (CaPolyRaw st pPtr cPtr coeffs.length alloc coeffs ⋆
               CaUnaryPre L st cs resPtr xPtr x R)) m1 := by
          have hS := sep_mono (P' := CaFullSlot acc) (fun _ hx => caHdrSlot_to_caFullSlot hx)
            (by framecalc using hm1 : (region acc 144 ⋆
              (CaCtxFullAt L ctx st ar1 cs ⋆ CaPolyRaw st pPtr cPtr coeffs.length alloc coeffs ⋆
               CaUnaryPre L st cs resPtr xPtr x R)) m1)
          obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
            (by framecalc using hS : (CaCtxFullAt L ctx st ar1 cs ⋆ (CaFullSlot acc ⋆ _)) m1)
          exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
            caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) hB
              (fun mR hR => caPolyRaw_getElem_reads st pPtr cPtr coeffs.length alloc coeffs htopIdx
                (R := CaUnaryPre L st cs resPtr xPtr x R) (by framecalc using hR))⟩
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar1, cs, coeffs[coeffs.length - 1]'htopIdx, _, hst, har1,
          hwfC _ (List.getElem_mem htopIdx), hAccPre, fun rc ar2 m2 hrc har2 hExt2 => ?_⟩
        dsimp only; refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
        · subst h1
          fbranch hbad _hok; · exact absurd hbad (by decide)
          let Inv : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Prop :=
            fun ⟨i, sti, ari, csi, accE⟩ =>
              i < coeffs.length ∧ CaStep st sti ar1 ari cs csi ∧
              CaElemWf csi accE ∧ caFieldScale csi (caElemFieldIdx accE) = 1 ∧
              (∀ zx : CComplex, caDen cs.toRef x = some zx →
                (∀ c ∈ coeffs, ∃ v, caDen cs.toRef c = some v) →
                caDen csi.toRef accE = some
                  (((coeffs.map fun c => (caDen cs.toRef c).getD (0, 0)).drop i).reverse.foldl
                    (fun a c => CComplex.cAdd (CComplex.cMul a zx) c) (0, 0)))
          let MemL : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Mem 64 → Prop :=
            fun ⟨_, sti, ari, csi, accE⟩ =>
              CaCtxFullAt L ctx sti ari csi ⋆ CaFullAt sti acc accE ⋆
              CaPolyRaw sti pPtr cPtr coeffs.length alloc coeffs ⋆
              CaUnaryPre L sti csi resPtr xPtr x R
          refine wp_while_record
            (α := Nat × PoolState × ArenaState × CaCtxState × CaElemRef)
            (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => s.1) Inv MemL emp
            (fun J hJ => by
              wp_unfold
              refine hJ (coeffs.length - 1, st, ar2, cs, coeffs[coeffs.length - 1]'htopIdx) m2
                ⟨htopIdx, CaStep.of_arena hst har2 hExt2, hwfC _ (List.getElem_mem htopIdx),
                 hscC _ (List.getElem_mem htopIdx), fun zx _ hAll => ?_⟩
                (by dsimp only [MemL]; framecalc using hm2)
              obtain ⟨v, hv⟩ := hAll _ (List.getElem_mem htopIdx)
              have hdrop : (coeffs.map fun c => (caDen cs.toRef c).getD (0, 0)).drop
                  (coeffs.length - 1) = [v] := by
                have hltM : coeffs.length - 1 <
                    (coeffs.map fun c => (caDen cs.toRef c).getD (0, 0)).length := by simp; omega
                rw [List.drop_eq_getElem_cons hltM,
                  List.drop_of_length_le (by simp; omega)]; simp [hv]
              rw [hdrop, hv]; simp only [List.reverse_singleton, List.foldl_cons, List.foldl_nil]
              congr 1; change v = (0 : CComplex) * zx + v; grind)
            (fun J ⟨i, sti, ari, csi, accE⟩ ml ⟨hiLt, hStepI, hwfAcc, hscAcc, hDenAcc⟩ hml ih => ?_)
          have hiNat : (BitVec.ofNat 64 i).toNat = i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simp only [Blocks.get]; wp_unfold
          fbranch hiPos hiZero
          · have hiPosN : 0 < i := by rw [hiNat] at hiPos; exact hiPos
            have him1 : i - 1 < coeffs.length := by omega
            have hMulPre : (CaCtxFullAt L ctx sti ari csi ⋆
                CaBinPre L sti csi acc acc xPtr accE x
                  (CaPolyRaw sti pPtr cPtr coeffs.length alloc coeffs ⋆
                   CaUnaryPre L sti csi resPtr xPtr x R)) ml := by
              refine caFullAt_to_binPre_self_ctx (by dsimp only [MemL] at hml; framecalc using hml)
                (fun mR hR => ?_)
              obtain ⟨_, mU, rfl, _, _, hU⟩ := sep_iff.mp hR
              exact CaReadable.mono_mem memSub_union_right (caUnaryPre_to_readable hU)
            have hwfX_i := caElemWf_mono_ctx hStepI.2.2.2.2.1 hwfX
            have hscX_i : caFieldScale csi (caElemFieldIdx x) = 1 := by
              rw [caFieldScale_elem_mono hcsWf hStepI.2.2.2.2.1 hwfX]; exact hscX
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨L, sti, ari, csi, accE, x, _, hStepI.1, hStepI.2.2.1, hwfAcc, hwfX_i, hMulPre,
              fun rc st2 ar2 cs2 acc2 m2 hrc hStep2 => ?_⟩
            dsimp only; refine ⟨fun h1 hwfAcc2 hscAcc2 hDen2 _ hm2 => ?_, fun h0 hm2 => ?_⟩
            · subst h1
              fbranch hbad _hok; · exact absurd hbad (by decide)
              have hscAcc2' := hscAcc2 hscAcc hscX_i
              refine ⟨cPtr, caPolyRaw_load_coeffs sti pPtr cPtr coeffs.length alloc coeffs
                (by framecalc using hm2), ?_⟩
              dsimp only; wp_unfold
              rw [bv64_ofNat_sub_one hiPosN (by omega),
                show BitVec.ofNat 64 (i - 1) * 144 =
                  BitVec.ofNat 64 (144 * (i - 1)) from bv64_mul_144_eq _]
              have hPoly2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullAt st2 acc acc2 ⋆
                  CaPolyRaw st2 pPtr cPtr coeffs.length alloc coeffs ⋆
                  CaUnaryPre L st2 cs2 resPtr xPtr x R) m2 := by
                have h1 := sep_mono (P' := CaPolyRaw st2 pPtr cPtr coeffs.length alloc coeffs)
                  (fun _ hx => CaPolyRaw.mono hStep2.2.1 hx)
                  (by framecalc using hm2 : (CaPolyRaw sti pPtr cPtr coeffs.length alloc coeffs ⋆
                    (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullAt st2 acc acc2 ⋆
                     CaUnaryPre L sti csi resPtr xPtr x R)) m2)
                have h2 := sep_mono (P' := CaUnaryPre L st2 cs2 resPtr xPtr x R)
                  (fun _ hx => caUnaryPre_mono hStep2.2.1 hStep2.2.2.2.2.1 hx)
                  (by framecalc using h1 : (CaUnaryPre L sti csi resPtr xPtr x R ⋆
                    (CaPolyRaw st2 pPtr cPtr coeffs.length alloc coeffs ⋆
                     CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullAt st2 acc acc2)) m2)
                framecalc using h2
              have hAddPre : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
                  CaBinPre L st2 cs2 acc acc (cPtr + BitVec.ofNat 64 (144 * (i - 1)))
                    acc2 (coeffs[i - 1]'him1)
                    (CaPolyRaw st2 pPtr cPtr coeffs.length alloc coeffs ⋆
                     CaUnaryPre L st2 cs2 resPtr xPtr x R)) m2 := by
                obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                  (by framecalc using hPoly2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
                    (CaFullAt st2 acc acc2 ⋆ _)) m2)
                exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
                  caFullAt_caReads_to_binPre_self (L := L) (st := st2) (cs := cs2) hB
                    (fun mR hR => caPolyRaw_getElem_reads st2 pPtr cPtr coeffs.length alloc coeffs
                      him1 (R := CaUnaryPre L st2 cs2 resPtr xPtr x R) (by framecalc using hR))⟩
              have hStep02 := CaStep.trans hStepI hStep2
              have hwfCi := caElemWf_mono_ctx hStep02.2.2.2.2.1 (hwfC _ (List.getElem_mem him1))
              have hscCi : caFieldScale cs2 (caElemFieldIdx (coeffs[i - 1]'him1)) = 1 := by
                rw [caFieldScale_elem_mono hcsWf hStep02.2.2.2.2.1 (hwfC _ (List.getElem_mem him1))]
                exact hscC _ (List.getElem_mem him1)
              refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st2, ar2, cs2, acc2, coeffs[i - 1]'him1, _, hStep2.1, hStep2.2.2.1,
                hwfAcc2, hwfCi, hAddPre, fun rc3 st3 ar3 cs3 acc3 m3 hrc3 hStep3 => ?_⟩
              dsimp only; refine ⟨fun h1' hwfAcc3 hscAcc3 hDen3 _ hm3 => ?_, fun h0' hm3 => ?_⟩
              · subst h1'
                fbranch hbad' _hok'; · exact absurd hbad' (by decide)
                wp_unfold
                have hPoly3 : (MemL (i - 1, st3, ar3, cs3, acc3) ⋆ emp) m3 := by
                  have h1 := sep_mono (P' := CaPolyRaw st3 pPtr cPtr coeffs.length alloc coeffs)
                    (fun _ hx => CaPolyRaw.mono hStep3.2.1 hx)
                    (by framecalc using hm3 : (CaPolyRaw st2 pPtr cPtr coeffs.length alloc coeffs ⋆
                      (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullAt st3 acc acc3 ⋆
                       CaUnaryPre L st2 cs2 resPtr xPtr x R)) m3)
                  have h2 := sep_mono (P' := CaUnaryPre L st3 cs3 resPtr xPtr x R)
                    (fun _ hx => caUnaryPre_mono hStep3.2.1 hStep3.2.2.2.2.1 hx)
                    (by framecalc using h1 : (CaUnaryPre L st2 cs2 resPtr xPtr x R ⋆
                      (CaPolyRaw st3 pPtr cPtr coeffs.length alloc coeffs ⋆
                       CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullAt st3 acc acc3)) m3)
                  dsimp only [MemL]; framecalc using h2
                refine ih (i - 1, st3, ar3, cs3, acc3) m3 (by omega)
                  ⟨him1, CaStep.trans hStep02 hStep3, hwfAcc3, hscAcc3 hscAcc2' hscCi,
                   fun zx hzx hAll => ?_⟩ hPoly3
                have hzx_i := caDen_mono_ctx hcsWf hStepI.2.2.2.2.1 hzx
                have hMulVal := (hDen2 (caFieldCompatible_of_scale_one hscAcc hscX_i)).1
                  _ _ (hDenAcc zx hzx hAll) hzx_i
                obtain ⟨vc, hvc⟩ := hAll _ (List.getElem_mem him1)
                have hvc2 := caDen_mono_ctx hcsWf hStep02.2.2.2.2.1 hvc
                rw [hDen3 (caFieldCompatible_of_scale_one hscAcc2' hscCi) _ _ hMulVal hvc2 trivial]
                congr 1
                have hstep := horner_drop_step
                  (coeffs.map fun c => (caDen cs.toRef c).getD (0, 0)) zx (i := i - 1)
                    (by simp; omega)
                rw [show i - 1 + 1 = i by omega] at hstep; rw [hstep]; congr 1; simp [hvc]
              · subst h0'
                fbranch _hok' hbad'
                · wp_unfold
                  have h1 := sep_mono (P' := CaPolyRaw st3 pPtr cPtr coeffs.length alloc coeffs)
                    (fun _ hx => CaPolyRaw.mono hStep3.2.1 hx)
                    (by framecalc using hm3 : (CaPolyRaw st2 pPtr cPtr coeffs.length alloc coeffs ⋆
                      (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullSlot acc ⋆
                       CaUnaryPre L st2 cs2 resPtr xPtr x R)) m3)
                  have h2 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                    (fun _ hx => caUnaryPre_to_caFullSlot hx)
                    (by framecalc using h1 : (CaUnaryPre L st2 cs2 resPtr xPtr x R ⋆
                      (CaPolyRaw st3 pPtr cPtr coeffs.length alloc coeffs ⋆
                       CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullSlot acc)) m3)
                  have h3 := caPolyRaw_to_full (m := m3)
                    (R := CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullSlot acc ⋆ CaFullSlot resPtr ⋆ R)
                    rfl hleAlloc halLt (by framecalc using h2)
                  obtain ⟨ar4, har4, h4, hm4⟩ := caCtxFullAt_retire_fullSlot hStep3.2.2.1
                    (by framecalc using h3 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullSlot acc ⋆
                      (CaPolyFullAt st3 pPtr coeffs ⋆ CaFullSlot resPtr ⋆ R)) m3)
                  exact (hQ 0#64 st3 ar4 cs3 (.rat 0) m3 (Or.inl rfl)
                    (CaStep.trans (CaStep.of_arena hst har1 hExt1)
                      (CaStep.trans (CaStep.trans hStep02 hStep3)
                        (CaStep.of_arena hStep3.1 har4 h4)))).2 rfl (by framecalc using hm4)
                · exact absurd rfl hbad'
            · subst h0
              fbranch _hok hbad
              · wp_unfold
                have h1 := sep_mono (P' := CaPolyRaw st2 pPtr cPtr coeffs.length alloc coeffs)
                  (fun _ hx => CaPolyRaw.mono hStep2.2.1 hx)
                  (by framecalc using hm2 : (CaPolyRaw sti pPtr cPtr coeffs.length alloc coeffs ⋆
                    (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullSlot acc ⋆
                     CaUnaryPre L sti csi resPtr xPtr x R)) m2)
                have h2 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                  (fun _ hx => caUnaryPre_to_caFullSlot hx)
                  (by framecalc using h1 : (CaUnaryPre L sti csi resPtr xPtr x R ⋆
                    (CaPolyRaw st2 pPtr cPtr coeffs.length alloc coeffs ⋆
                     CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullSlot acc)) m2)
                have h3 := caPolyRaw_to_full (m := m2)
                  (R := CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullSlot acc ⋆ CaFullSlot resPtr ⋆ R)
                  rfl hleAlloc halLt (by framecalc using h2)
                obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_fullSlot hStep2.2.2.1
                  (by framecalc using h3 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullSlot acc ⋆
                    (CaPolyFullAt st2 pPtr coeffs ⋆ CaFullSlot resPtr ⋆ R)) m2)
                exact (hQ 0#64 st2 ar3 cs2 (.rat 0) m2 (Or.inl rfl)
                  (CaStep.trans (CaStep.of_arena hst har1 hExt1)
                    (CaStep.trans (CaStep.trans hStepI hStep2)
                      (CaStep.of_arena hStep2.1 har3 h3)))).2 rfl (by framecalc using hm3)
              · exact absurd rfl hbad
          · have hi0 : i = 0 := by
              rw [hiNat, show (0 : BitVec 64).toNat = 0 from rfl] at hiZero; omega
            subst hi0
            have hResPre : (CaCtxFullAt L ctx sti ari csi ⋆
                CaUnaryPre L sti csi resPtr acc accE
                  (CaFullAt sti acc accE ⋆ CaPolyFullAt sti pPtr coeffs ⋆ R)) ml := by
              have hP := caPolyRaw_to_full (m := ml)
                (R := CaCtxFullAt L ctx sti ari csi ⋆ CaFullAt sti acc accE ⋆
                  CaUnaryPre L sti csi resPtr xPtr x R)
                rfl hleAlloc halLt (by dsimp only [MemL] at hml; framecalc using hml)
              have hS := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                (fun _ hx => caUnaryPre_to_caFullSlot hx)
                (by framecalc using hP : (CaUnaryPre L sti csi resPtr xPtr x R ⋆
                  (CaCtxFullAt L ctx sti ari csi ⋆ CaFullAt sti acc accE ⋆
                   CaPolyFullAt sti pPtr coeffs)) ml)
              obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                (by framecalc using hS : (CaCtxFullAt L ctx sti ari csi ⋆ (CaFullSlot resPtr ⋆
                  (CaFullAt sti acc accE ⋆ CaPolyFullAt sti pPtr coeffs ⋆ R))) ml)
              exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
                caFullSlot_caReads_to_unaryPre (L := L) (st := sti) (cs := csi) hB
                  (fun mR hR => caFullAt_to_caReads (by framecalc using hR :
                    (CaFullAt sti acc accE ⋆ (CaPolyFullAt sti pPtr coeffs ⋆ R)) mR))⟩
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
            refine ⟨L, sti, ari, csi, accE, _, hStepI.1, hStepI.2.2.1, hwfAcc, hResPre,
              fun rc ar2 m2 hrc har2 hExt2 => ?_⟩
            dsimp only; refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
            · subst h1
              obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_fullAt har2
                (by framecalc using hm2 : (CaCtxFullAt L ctx sti ar2 csi ⋆ CaFullAt sti acc accE ⋆
                  (CaFullAt sti resPtr accE ⋆ CaPolyFullAt sti pPtr coeffs ⋆ R)) m2)
              refine (hQ 1#64 sti ar3 csi accE m2 (Or.inr rfl)
                (CaStep.trans (CaStep.of_arena hst har1 hExt1)
                  (CaStep.trans hStepI
                    (CaStep.of_arena hStepI.1 har3 (ArenaState.Extends.trans hExt2 h3))))).1
                rfl hwfAcc (fun zx hzx hAll => ?_) (by framecalc using hm3)
              have hd0 := hDenAcc zx hzx hAll
              rwa [List.drop_zero, evalCPoly_horner_down, ← evalCaPolyD_eq_evalCPoly] at hd0
            · subst h0
              obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_fullAt har2
                (by framecalc using hm2 : (CaCtxFullAt L ctx sti ar2 csi ⋆ CaFullAt sti acc accE ⋆
                  (CaFullSlot resPtr ⋆ CaPolyFullAt sti pPtr coeffs ⋆ R)) m2)
              exact (hQ 0#64 sti ar3 csi (.rat 0) m2 (Or.inl rfl)
                (CaStep.trans (CaStep.of_arena hst har1 hExt1)
                  (CaStep.trans hStepI
                    (CaStep.of_arena hStepI.1 har3 (ArenaState.Extends.trans hExt2 h3))))).2
                rfl (by framecalc using hm3)
        · subst h0
          fbranch _hok hbad
          · wp_unfold
            have hP := caPolyRaw_to_full (m := m2)
              (R := CaCtxFullAt L ctx st ar2 cs ⋆ CaFullSlot acc ⋆
                CaUnaryPre L st cs resPtr xPtr x R)
              rfl hleAlloc halLt (by framecalc using hm2)
            have hS := sep_mono (P' := CaFullSlot resPtr ⋆ R)
              (fun _ hx => caUnaryPre_to_caFullSlot hx)
              (by framecalc using hP : (CaUnaryPre L st cs resPtr xPtr x R ⋆
                (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullSlot acc ⋆ CaPolyFullAt st pPtr coeffs)) m2)
            obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_fullSlot har2
              (by framecalc using hS : (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullSlot acc ⋆
                (CaPolyFullAt st pPtr coeffs ⋆ CaFullSlot resPtr ⋆ R)) m2)
            exact (hQ 0#64 st ar3 cs (.rat 0) m2 (Or.inl rfl)
              (CaStep.of_arena hst har3 (ArenaState.Extends.trans hExt1
                (ArenaState.Extends.trans hExt2 h3)))).2 rfl (by framecalc using hm3)
          · exact absurd rfl hbad


#assert_std3 ca_poly_fit_length_wp
#assert_std3 ca_poly_normalise_wp
#assert_std3 ca_poly_zero_wp
#assert_std3 ca_poly_one_wp
#assert_std3 ca_poly_set_wp
#assert_std3 ca_poly_evaluate_wp

end

end LeanQbe.T.Examples.Flint.Proofs
