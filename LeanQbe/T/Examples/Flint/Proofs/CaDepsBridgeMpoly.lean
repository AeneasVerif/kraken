/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyModule
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdeal
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanon
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyBase
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyAddSub
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyMulDiv
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyQCanon
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyQ
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
import LeanQbe.T.Examples.Flint.Proofs.CaMath
import LeanQbe.T.Examples.Flint.Proofs.CaHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanonHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQMulDivInv
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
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
import Init.Omega

/-!
# Calcium Dependency Bridge Umbrella & `43`-Row `flintFmpzMpolyCaSegCert`

Re-exports all `19` Calcium `fmpz_mpoly*` / `fmpz_mpoly_q*` bridges (including direct proofs of
`fmpz_mpoly_fit_length_ca_wp`, `fmpz_mpoly_q_set_ca_wp`, `fmpz_mpoly_q_inv_ca_wp`) and packages
the closed `43`-row segment certificate `flintFmpzMpolyCaSegCert : SegCert bigNumOomSpecs
flintFmpzMpoly_fns flintFmpzMpolyCaSpecs` (`<= std3`, `0` `sorry`).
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

@[expose] public section

/-- Extended `43`-row `SpecEntry` table extending `flintFmpzMpolyFullSpecs` with every `CaDeps`
and internal `Reads`-mode contract for `fmpz_mpoly_*` and `fmpz_mpoly_q_*`. -/
def flintFmpzMpolyCaSpecs : List SpecEntry :=
  [ ⟨"fmpz_mpoly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩
  , ⟨"mpoly_exp_cmp", [i64, i64, i64], [i64],
      mpolyExpCmpFullSpec.or mpolyExpCmpReadsSpec, false⟩
  , ⟨"mpoly_exp_copy", [i64, i64, i64], [], mpolyExpCopySpec, false⟩
  , ⟨"mpoly_exp_zero", [i64, i64], [], mpolyExpZeroSpec, false⟩
  , ⟨"mpoly_exp_is_zero", [i64, i64], [i64], mpolyExpIsZeroSpec, false⟩
  , ⟨"mpoly_exp_divides", [i64, i64, i64], [i64], mpolyExpDividesSpec, false⟩
  , ⟨"mpoly_exp_add", [i64, i64, i64, i64], [i64],
      mpolyExpAddSpec.or mpolyExpAddReadsSpec, false⟩
  , ⟨"mpoly_exp_sub", [i64, i64, i64, i64], [], mpolyExpSubSpec, false⟩
  , ⟨"fmpz_mpoly_fit_length", [i64, i64, i64], [i64],
      fmpzMpolyFitLengthSpec.or CaDeps.fmpzMpolyFitLengthSpec, false⟩
  , ⟨"fmpz_mpoly_alloc_temp", [i64, i64, i64], [i64], fmpzMpolyAllocTempSpec, false⟩
  , ⟨"fmpz_mpoly_push_term", [i64, i64, i64, i64], [i64], fmpzMpolyPushTermSpec, false⟩
  , ⟨"fmpz_mpoly_zero", [i64], [], fmpzMpolyZeroSpec, false⟩
  , ⟨"fmpz_mpoly_one", [i64, i64], [i64], fmpzMpolyOneSpec, false⟩
  , ⟨"fmpz_mpoly_set_si", [i64, i64, i64], [i64], fmpzMpolySetSiSpec, false⟩
  , ⟨"fmpz_mpoly_set", [i64, i64, i64], [i64],
      fmpzMpolySetSpec.or (fmpzMpolySetReadsDomSpec.or fmpzMpolySetReadsCaSpec), false⟩
  , ⟨"fmpz_mpoly_is_zero", [i64], [i64], fmpzMpolyIsZeroSpec, false⟩
  , ⟨"fmpz_mpoly_is_one", [i64, i64], [i64], fmpzMpolyIsOneSpec, false⟩
  , ⟨"fmpz_mpoly_equal", [i64, i64, i64], [i64],
      fmpzMpolyEqualSpec.or CaDeps.fmpzMpolyEqualReadsSpec, false⟩
  , ⟨"fmpz_mpoly_content", [i64, i64], [i64], fmpzMpolyContentSpec, false⟩
  , ⟨"fmpz_mpoly_scalar_divexact_fmpz", [i64, i64, i64], [i64],
      fmpzMpolyScalarDivexactFmpzSpec, false⟩
  , ⟨"fmpz_mpoly_sort_combine", [i64, i64], [i64], fmpzMpolySortCombineSpec, false⟩
  , ⟨"fmpz_mpoly_neg", [i64, i64, i64], [i64],
      fmpzMpolyNegSpec.or (fmpzMpolyNegReadsDomSpec.or fmpzMpolyNegCaSpec), false⟩
  , ⟨"fmpz_mpoly_addsub", [i64, i64, i64, i64, i64], [i64],
      fmpzMpolyAddsubSpec.or fmpzMpolyAddsubReadsSpec, false⟩
  , ⟨"fmpz_mpoly_add", [i64, i64, i64, i64], [i64],
      fmpzMpolyAddFullSpec.or fmpzMpolyAddCaSpec, false⟩
  , ⟨"fmpz_mpoly_sub", [i64, i64, i64, i64], [i64],
      fmpzMpolySubFullSpec.or fmpzMpolySubCaSpec, false⟩
  , ⟨"fmpz_mpoly_mul", [i64, i64, i64, i64], [i64],
      fmpzMpolyMulFullSpec.or (fmpzMpolyMulReadsSpec.or fmpzMpolyMulCaSpec), false⟩
  , ⟨"fmpz_mpoly_mul_term", [i64, i64, i64, i64, i64], [i64],
      fmpzMpolyMulTermSpec.or (fmpzMpolyMulTermReadsDomSpec.or CaDeps.fmpzMpolyMulTermSpec),
      false⟩
  , ⟨"fmpz_mpoly_divexact", [i64, i64, i64, i64], [i64],
      fmpzMpolyDivexactSpec.or fmpzMpolyDivexactReadsSpec, false⟩
  , ⟨"fmpz_mpoly_divrem_ideal_monic", [i64, i64, i64, i64, i64, i64], [i64],
      fmpzMpolyDivremIdealMonicFullSpec.or CaDeps.fmpzMpolyDivremIdealSpec, false⟩
  , ⟨"fmpz_mpoly_primitive_part_inplace", [i64, i64], [i64],
      fmpzMpolyPrimitivePartInplaceSpec, false⟩
  , ⟨"fmpz_mpoly_gcd_univar", [i64, i64, i64, i64], [i64], fmpzMpolyGcdUnivarSpec, false⟩
  , ⟨"fmpz_mpoly_q_is_zero", [i64], [i64], fmpzMpolyQIsZeroSpec, false⟩
  , ⟨"fmpz_mpoly_q_zero", [i64, i64], [i64], fmpzMpolyQZeroSpec, false⟩
  , ⟨"fmpz_mpoly_q_one", [i64, i64], [i64], fmpzMpolyQOneSpec, false⟩
  , ⟨"fmpz_mpoly_q_set", [i64, i64, i64], [i64],
      fmpzMpolyQSetSpec.or CaDeps.fmpzMpolyQSetReadsSpec, false⟩
  , ⟨"fmpz_mpoly_q_canonicalise", [i64, i64], [i64],
      fmpzMpolyQCanonicaliseFullSpec.or CaDeps.fmpzMpolyQCanonSpec, false⟩
  , ⟨"fmpz_mpoly_q_alloc_temp", [i64, i64], [i64], fmpzMpolyQAllocTempSpec, false⟩
  , ⟨"fmpz_mpoly_q_addsub", [i64, i64, i64, i64, i64], [i64],
      fmpzMpolyQAddsubSpec.or fmpzMpolyQAddsubReadsSpec, false⟩
  , ⟨"fmpz_mpoly_q_add", [i64, i64, i64, i64], [i64],
      fmpzMpolyQAddFullSpec.or CaDeps.fmpzMpolyQAddSpec, false⟩
  , ⟨"fmpz_mpoly_q_sub", [i64, i64, i64, i64], [i64],
      fmpzMpolyQSubFullSpec.or CaDeps.fmpzMpolyQSubSpec, false⟩
  , ⟨"fmpz_mpoly_q_mul", [i64, i64, i64, i64], [i64],
      fmpzMpolyQMulFullSpec.or CaDeps.fmpzMpolyQMulSpec, false⟩
  , ⟨"fmpz_mpoly_q_inv", [i64, i64, i64], [i64],
      fmpzMpolyQInvFullSpec.or CaDeps.fmpzMpolyQInvSpec, false⟩
  , ⟨"fmpz_mpoly_q_div", [i64, i64, i64, i64], [i64],
      fmpzMpolyQDivFullSpec.or CaDeps.fmpzMpolyQDivSpec, false⟩
  ]

end

public section

/-! ## 1. `fmpz_mpoly_fit_length` (`9`), `fmpz_mpoly_q_set` (`35`), `fmpz_mpoly_q_inv` (`42`) -/

private theorem hdr5_memDom_40 {p w0 w1 w2 w3 w4 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) m) :
    MemDom (inRange p 40) m := by
  have ha : array64 p [w0, w1, w2, w3, w4] m := by
    simp only [array64]
    have ha1 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha1, ha2, ha3]; framecalc using hm
  rw [array64_eq_array] at ha
  have hle : 8 * ([w0, w1, w2, w3, w4] : List (BitVec 64)).length ≤ 2 ^ 64 := by simp
  have hreg := array_bits_to_region (b := 8) hle ha
  simpa using region_to_memDom hle hreg

private theorem hdr5_to_slot_withDom {p c0 e0 : BitVec 64} {nv : Nat} {dP : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hDP : ∀ k, dP k ↔ inRange p 40 k)
    (hm : (cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R) m) :
    (WithDom (FmpzMpolySlot p) dP ⋆ R) m := by
  rcases sep_iff.mp (by framecalc using hm :
      ((cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆ cell64 (p + 16#64) 0#64 ⋆
        cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) ⋆ R) m)
    with ⟨mP, mR, hu, hd, hP, hR⟩
  have hSl : FmpzMpolySlot p mP :=
    ⟨0, c0, e0, BitVec.ofNat 64 nv, 0, [], [], Nat.le_refl 0, rfl, by decide, by simp,
      by rw [array64_nil, array_nil]; framecalc using hP⟩
  have h40 := hdr5_memDom_40 hP
  have hDom : MemDom dP mP := fun k => by rw [hDP k, ← h40 k]
  exact sep_iff.mpr ⟨mP, mR, hu, hd, ⟨hSl, hDom⟩, hR⟩

/-- Calcium-dependency WP proof for `fmpz_mpoly_fit_length` (`alloc < 2 ^ 28` from
`p->alloc = 0`). -/
theorem fmpz_mpoly_fit_length_ca_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyFitLengthSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_fit_length.body xs m Q X := by
  rintro ⟨arena, p, len, ⟨⟩⟩ m Q X ⟨ar, nv, dP, R, hwf, hnvLt, hm, hQ⟩
  rcases sep_iff.mp (by framecalc using hm :
      (WithDom (fun m0 => ∃ c e : BitVec 64,
        (cell64 p c ⋆ cell64 (p + 8#64) e ⋆ cell64 (p + 16#64) 0#64 ⋆
         cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) m0) dP ⋆
       (FlintArenaAt arena ar ⋆ R)) m)
    with ⟨mP, mRest, hu, hd, ⟨⟨c0, e0, hmP⟩, hdomP⟩, hRest⟩
  have hflat : (cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      FlintArenaAt arena ar ⋆ R) m := by
    have h1 := sep_iff.mpr ⟨mP, mRest, hu, hd, hmP, hRest⟩; framecalc using h1
  have hDP : ∀ k, dP k ↔ inRange p 40 k := by
    have h40 := hdr5_memDom_40 hmP
    intro k; rw [← hdomP k, h40 k]
  have hFail0 : ∀ m', (FlintArenaAt arena ar ⋆ cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆
      cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64 ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R) m' → Q (0#64, ()) m' := fun m' hm' => by
    have hSl := hdr5_to_slot_withDom hDP (by framecalc using hm' :
      (cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆ cell64 (p + 16#64) 0#64 ⋆
       cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
       (FlintArenaAt arena ar ⋆ R)) m')
    exact (hQ 0#64 ar dP c0 e0 0 [] [] m' (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dP)).2 rfl (by framecalc using hSl)
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldAlloc : loadVal m i64 (p + 24#64) = some 0#64 :=
    loadVal_cell64 (by framecalc using hflat)
  have hldNv : loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nv) :=
    loadVal_cell64 (by framecalc using hflat)
  dsimp only [Func.wp, fmpz_mpoly_fit_length, fmpz_mpoly_fit_length_body]
  wp_unfold; refine ⟨0#64, hldAlloc, ?_⟩
  fbranch hge hltLen
  · have hlen0 : len.toNat = 0 := by
      have : len.toNat ≤ (0#64 : BitVec 64).toNat := hge; simpa using this
    have hOk0 : (FlintArenaAt arena ar ⋆ WithDom (cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆
        cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64 ⋆
        cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 c0 [] ⋆
        array (t := i32) e0 []) dP ⋆ R) m := by
      have h1 : (WithDom (cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆ cell64 (p + 16#64) 0#64 ⋆
          cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 c0 [] ⋆
          array (t := i32) e0 []) dP ⋆ (FlintArenaAt arena ar ⋆ R)) m :=
        sep_iff.mpr ⟨mP, mRest, hu, hd, ⟨by
          rw [array64_nil, array_nil]; framecalc using hmP, hdomP⟩, hRest⟩
      framecalc using h1
    exact (hQ 1#64 ar dP c0 e0 0 [] [] m (Or.inr rfl) hwf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dP)).1 rfl (by omega) (by decide) rfl (by simp) hOk0
  · have hlenPos : 0 < len.toNat := by simpa using hltLen
    fbranch hbig hsmall
    · exact hFail0 m (by framecalc using hflat)
    · have hlenLe : len.toNat ≤ 0x0FFFFFFF := hsmall
      refine ⟨BitVec.ofNat 64 nv, hldNv, ?_⟩
      refine wp_join0_same (len.toNat * nv ≤ 0x0FFFFFFF) (fun _ hProdLe => ?_) (fun J hJ => ?_)
      · simp only [Blocks.get]; wp_unfold
        have hncBytes : (len * 8#64).toNat = 8 * len.toNat := by
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        have hncAl : ((if (len * 8 : BitVec 64).toNat = 0 then 8 else (len * 8 : BitVec 64).toNat) +
            7) / 8 * 8 = 8 * len.toNat := by
          change ((if (len * 8#64).toNat = 0 then 8 else (len * 8#64).toNat) + 7) / 8 * 8 = _
          rw [hncBytes]; split <;> omega
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar, _, hwf, by framecalc using hflat, ?_⟩
        dsimp only; intro nc m1 hAlloc1
        fbranch hncNull hncNn
        · rcases hAlloc1 with ⟨_, hm1⟩ | ⟨_, hne, _⟩
          · exact hFail0 m1 (by framecalc using hm1)
          · exact absurd hncNull hne
        · rcases hAlloc1 with ⟨h0, _⟩ | ⟨hncEq, _, hncLe, hwf1, hExt1, hm1⟩
          · exact absurd h0 hncNn
          rw [hncAl] at hncLe hwf1 hExt1 hm1
          obtain ⟨csInit, hcsInitLen, hm1Arr⟩ :=
            region_to_array64_sep_mp (n := len.toNat) (by omega)
              (by framecalc using hm1 : (region nc (8 * len.toNat) ⋆ _) m1)
          let ar1 := ar.bump (8 * len.toNat)
          fjoin_vars (inv := fun ne m2 =>
            ∃ (ar2 : ArenaState) (esInit : List (BitVec 32)),
              ar2.Wf ∧ ar1.Extends ar2 ∧ esInit.length = len.toNat * nv ∧
              (∀ k, (inRange ne (4 * (len.toNat * nv)) k ∨ ar2.retired k) ↔
                (ar1.retired k ∨ ar1.Delta ar2 k)) ∧
              (FlintArenaAt arena ar2 ⋆ array64 nc csInit ⋆ array (t := i32) ne esInit ⋆
               cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆ cell64 (p + 16#64) 0#64 ⋆
               cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R) m2)
          · rintro ⟨ar2, esInit, hwf2, hExt12, hesInitLen, hDomNe, hm2⟩
            have hExt02 := ArenaState.Extends.trans hExt1 hExt12
            fwhile_vars (μ := fun _ => 0) (inv := fun i ml => i = 0#64 ∧ ml = m2)
            · rintro ⟨rfl, hmlEq⟩; rcases hmlEq.symm with rfl
              have hldL : loadVal m2 i64 (p + 16#64) = some 0#64 :=
                loadVal_cell64 (by framecalc using hm2)
              wp_unfold; refine ⟨0#64, hldL, ?_⟩
              fbranch hilt hige
              · simp at hilt
              · obtain ⟨hs0, hmA⟩ := store_cell64 (m := m2) nc
                  (by framecalc using hm2 : (cell64 p c0 ⋆ _) m2)
                obtain ⟨hs1, hmB⟩ := store_cell64 (m := storeMem m2 i64 p nc) ne
                  (by framecalc using hmA : (cell64 (p + 8#64) e0 ⋆ _) _)
                obtain ⟨hs2, hmC⟩ := store_cell64
                  (m := storeMem (storeMem m2 i64 p nc) i64 (p + 8#64) ne) len
                  (by framecalc using hmB : (cell64 (p + 24#64) 0#64 ⋆ _) _)
                let dP' : BitVec 64 → Prop :=
                  fun k => inRange p 40 k ∨ inRange nc (8 * len.toNat) k ∨
                    inRange ne (4 * (len.toNat * nv)) k
                have hCons : ar.Conserves ar2 dP dP' := by
                  intro k
                  have h1 := hDomNe k
                  have h2 := ArenaState.Delta.trans hExt1 hExt12 hwf2 k
                  have h3 := hDP k
                  dsimp only [ar1, dP', ArenaState.bump, ArenaState.Delta] at h1 h2 ⊢
                  rw [Nat.add_sub_cancel_left, ← hncEq] at h2
                  grind
                have hlenBv : BitVec.ofNat 64 len.toNat = len := by
                  apply BitVec.eq_of_toNat_eq; simp
                have hPack : (FlintArenaAt arena ar2 ⋆
                    WithDom (cell64 p nc ⋆ cell64 (p + 8#64) ne ⋆ cell64 (p + 16#64) 0#64 ⋆
                      cell64 (p + 24#64) (BitVec.ofNat 64 len.toNat) ⋆
                      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                      array64 nc csInit ⋆ array (t := i32) ne esInit) dP' ⋆ R)
                    (storeMem (storeMem (storeMem m2 i64 p nc) i64 (p + 8#64) ne)
                      i64 (p + 24#64) len) := by
                  have hmC' : ((cell64 p nc ⋆ cell64 (p + 8#64) ne ⋆ cell64 (p + 16#64) 0#64 ⋆
                      cell64 (p + 24#64) (BitVec.ofNat 64 len.toNat) ⋆
                      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                      array64 nc csInit ⋆ array (t := i32) ne esInit) ⋆
                      (FlintArenaAt arena ar2 ⋆ R))
                      (storeMem (storeMem (storeMem m2 i64 p nc) i64 (p + 8#64) ne)
                        i64 (p + 24#64) len) := by rw [hlenBv]; framecalc using hmC
                  rcases sep_iff.mp hmC' with ⟨mP', mR', hu', hd', hP', hR'⟩
                  have hDomP' : MemDom dP' mP' := by
                    rcases sep_iff.mp (by framecalc using hP' :
                        ((cell64 p nc ⋆ cell64 (p + 8#64) ne ⋆ cell64 (p + 16#64) 0#64 ⋆
                          cell64 (p + 24#64) (BitVec.ofNat 64 len.toNat) ⋆
                          cell64 (p + 32#64) (BitVec.ofNat 64 nv)) ⋆
                         (array64 nc csInit ⋆ array (t := i32) ne esInit)) mP')
                      with ⟨mHdr, mArrs, huA, _, hHdr, hArrs⟩
                    rcases sep_iff.mp hArrs with ⟨mC, mE, huCE, _, hC, hE⟩
                    have hHdr40 : MemDom (inRange p 40) mHdr := hdr5_memDom_40 hHdr
                    have hCDom : MemDom (inRange nc (8 * len.toNat)) mC := by
                      rw [array64_eq_array] at hC
                      have hreg := array_bits_to_region (b := 8) (by omega) hC
                      rw [hcsInitLen] at hreg
                      exact region_to_memDom (by omega) hreg
                    have hEDom : MemDom (inRange ne (4 * (len.toNat * nv))) mE := by
                      have hreg := array_bits_to_region (b := 4) (by omega) hE
                      rw [hesInitLen] at hreg
                      exact region_to_memDom (by omega) hreg
                    intro k
                    rw [← huA, union_eq, mem_union_iff, ← huCE, union_eq, mem_union_iff,
                      hHdr40 k, hCDom k, hEDom k]
                  have h1 : (WithDom (cell64 p nc ⋆ cell64 (p + 8#64) ne ⋆ cell64 (p + 16#64) 0#64 ⋆
                      cell64 (p + 24#64) (BitVec.ofNat 64 len.toNat) ⋆
                      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                      array64 nc csInit ⋆ array (t := i32) ne esInit) dP' ⋆
                      (FlintArenaAt arena ar2 ⋆ R))
                      (storeMem (storeMem (storeMem m2 i64 p nc) i64 (p + 8#64) ne)
                        i64 (p + 24#64) len) :=
                    sep_iff.mpr ⟨mP', mR', hu', hd', ⟨hP', hDomP'⟩, hR'⟩
                  framecalc using h1
                exact ⟨hs0, hs1, hs2, (hQ 1#64 ar2 dP' nc ne len.toNat csInit esInit _
                  (Or.inr rfl) hwf2 hExt02 hCons).1 rfl (Nat.le_refl _) (by omega) hcsInitLen
                  hesInitLen hPack⟩
            · wp_unfold; exact hJ 0#64 m2 ⟨rfl, rfl⟩
          · fbranch hnvPos hnvZero
            · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
              have hneBytes : (len * BitVec.ofNat 64 nv * 4#64).toNat = 4 * (len.toNat * nv) := by
                rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
                  show (4#64 : BitVec 64).toNat = 4 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              let reqE := 4 * (len.toNat * nv)
              let alE := ((reqE + 7) / 8) * 8
              have hneAl : ((if (len * BitVec.ofNat 64 nv * 4#64).toNat = 0 then 8
                  else (len * BitVec.ofNat 64 nv * 4#64).toNat) + 7) / 8 * 8 = alE := by
                rw [hneBytes]
                have hpos : 0 < 4 * (len.toNat * nv) :=
                  Nat.mul_pos (by decide) (Nat.mul_pos hlenPos hnvGt0)
                simp [alE, reqE, Nat.ne_of_gt hpos]
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar1, _, hwf1, by framecalc using hm1Arr, ?_⟩
              dsimp only; intro ne m2 hAlloc2
              fbranch hneNull hneNn
              · rcases hAlloc2 with ⟨_, hm2⟩ | ⟨_, hne, _⟩
                · have hAbs := arena_absorb_array64 (by omega : 8 * csInit.length ≤ 2 ^ 64)
                    (by framecalc using hm2 : (FlintArenaAt arena ar1 ⋆ array64 nc csInit ⋆ _) m2)
                  let arF := ar1.retire (inRange nc (8 * csInit.length))
                  have hConsF : ar.Conserves arF dP dP := by
                    intro k; dsimp only [arF, ar1, ArenaState.retire, ArenaState.bump,
                      ArenaState.Delta]
                    rw [hcsInitLen, Nat.add_sub_cancel_left, ← hncEq]
                  have hSlF : (FlintArenaAt arena arF ⋆ WithDom (FmpzMpolySlot p) dP ⋆ R) m2 := by
                    have hSl := hdr5_to_slot_withDom hDP (by framecalc using hAbs :
                      (cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆ cell64 (p + 16#64) 0#64 ⋆
                       cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                       (FlintArenaAt arena arF ⋆ R)) m2)
                    framecalc using hSl
                  exact (hQ 0#64 arF dP c0 e0 0 [] [] m2 (Or.inl rfl)
                    (ArenaState.Wf.retire hwf1)
                    (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire _ _)) hConsF).2
                    rfl hSlF
                · exact absurd hneNull hne
              · rcases hAlloc2 with ⟨h0, _⟩ | ⟨hneEq, _, hneLe, hwf2a, hExt12a, hm2⟩
                · exact absurd h0 hneNn
                generalize hSzDef : ((if BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2)
                    (fun x1 x2 => x1 && x2) i64 (lift2 (fun {n} x1 x2 => x1 * x2)
                      (fun x1 x2 => x1 && x2) i64 len (BitVec.ofNat 64 nv)) 4) = 0 then 8
                  else BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2)
                    (fun x1 x2 => x1 && x2) i64 (lift2 (fun {n} x1 x2 => x1 * x2)
                      (fun x1 x2 => x1 && x2) i64 len (BitVec.ofNat 64 nv)) 4)) + 7) / 8 * 8 =
                    neAlSz at hneLe hwf2a hExt12a hm2
                have hSzEq : neAlSz = alE := by
                  rw [← hSzDef]
                  change ((if (len * BitVec.ofNat 64 nv * 4#64).toNat = 0 then 8
                    else (len * BitVec.ofNat 64 nv * 4#64).toNat) + 7) / 8 * 8 = alE
                  exact hneAl
                subst hSzEq
                have hpadLe : reqE ≤ alE := by dsimp [alE, reqE]; omega
                have hsp := region_split (a := ne) (n1 := reqE) (n2 := alE - reqE) (by omega)
                rw [show alE = reqE + (alE - reqE) by omega, hsp] at hm2
                obtain ⟨esInit, hesInitLen, hm2Arr⟩ := region_to_array32_sep (n := len.toNat * nv)
                  (by dsimp [reqE]; omega)
                  (by framecalc using hm2 : (region ne reqE ⋆ _) m2)
                have hmAbs := arena_absorb_region
                  (by dsimp [alE, reqE]; omega : alE - reqE ≤ 2 ^ 64)
                  (by framecalc using hm2Arr :
                    (FlintArenaAt arena (ar1.bump alE) ⋆
                     region (ne + BitVec.ofNat 64 reqE) (alE - reqE) ⋆ _) m2)
                let ar2 := (ar1.bump alE).retire (inRange (ne + BitVec.ofNat 64 reqE) (alE - reqE))
                have hDom2 : ∀ k, (inRange ne (4 * (len.toNat * nv)) k ∨ ar2.retired k) ↔
                    (ar1.retired k ∨ ar1.Delta ar2 k) := by
                  intro k; dsimp only [ar2, ArenaState.retire, ArenaState.bump, ArenaState.Delta]
                  rw [Nat.add_sub_cancel_left, ← hneEq]
                  have hadd := inRange_add_iff (a := ne) (n1 := reqE) (n2 := alE - reqE)
                    (by dsimp [alE, reqE]; omega) (k := k)
                  rw [show reqE + (alE - reqE) = alE by omega] at hadd
                  dsimp only [reqE] at hadd ⊢; grind
                exact hJ ne m2 ⟨ar2, esInit, ArenaState.Wf.retire hwf2a,
                  ArenaState.Extends.trans hExt12a (ArenaState.Extends.retire _ _),
                  hesInitLen, hDom2, by framecalc using hmAbs⟩
            · have hnv0 : nv = 0 := by
                have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
                rw [hnvNat] at this; exact this
              wp_unfold
              exact hJ 0#64 m1 ⟨ar1, [], hwf1, ArenaState.Extends.refl ar1, by simp [hnv0],
                fun k => by simp [hnv0, inRange_zero, ArenaState.Delta],
                by rw [array_nil]; framecalc using hm1Arr⟩
      · fbranch hnvPos hnvZero
        · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
          have hdivBv : (0x0FFFFFFF#64 / BitVec.ofNat 64 nv).toNat = 0x0FFFFFFF / nv := by
            rw [BitVec.toNat_udiv, hnvNat,
              show (0x0FFFFFFF#64 : BitVec 64).toNat = 0x0FFFFFFF from rfl]
          have hnvBvNz : BitVec.ofNat 64 nv ≠ 0#64 := fun h => by
            have := congrArg BitVec.toNat h; rw [hnvNat] at this; simp at this; omega
          wp_unfold; refine ⟨hnvBvNz, ?_⟩
          fbranch hgtDiv hleDiv
          · exact hFail0 m (by framecalc using hflat)
          · have hleNat : len.toNat ≤ 0x0FFFFFFF / nv := by rw [← hdivBv]; exact hleDiv
            have hmul : len.toNat * nv ≤ 0x0FFFFFFF := by
              calc len.toNat * nv ≤ (0x0FFFFFFF / nv) * nv := Nat.mul_le_mul_right nv hleNat
                _ ≤ 0x0FFFFFFF := Nat.div_mul_le_self _ _
            wp_unfold; exact hJ hmul
        · have hnv0 : nv = 0 := by
            have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
            rw [hnvNat] at this; exact this
          wp_unfold; exact hJ (by simp [hnv0])

private theorem ca_mpolyReads_of_memSub {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64}
    {P : FmpzMpoly} (hsub : memSub m1 m2) (h : FmpzMpolyReads st m1 p P) :
    FmpzMpolyReads st m2 p P := by
  rcases h with ⟨ms, hs, ha⟩; exact ⟨ms, memSub_trans hs hsub, ha⟩

private theorem ca_mpolyQReads_nvars_lt {st : PoolState} {m : Mem 64} {p : BitVec 64}
    {Q : FmpzMpolyQ} (h : FmpzMpolyQReads st m p Q) :
    4 * Q.num.nvars < 2 ^ 64 ∧ Q.num.nvars < 2 ^ 64 := by
  have h1 := fmpzMpolyReads_nvars_lt_of_ne_nil h.1.2.2.2.1 h.2.2
  rw [← h.1.1] at h1; exact h1

private theorem ca_slot_ne_reads {st : PoolState} {p q : BitVec 64} {A : FmpzMpoly}
    {mR0 m : Mem 64} {F : Mem 64 → Prop}
    (hRa : FmpzMpolyReads st mR0 q A) (hm : (FmpzMpolySlot p ⋆ Eq mR0 ⋆ F) m) : p ≠ q := by
  rcases sep_iff.mp (by framecalc using hm : (Eq mR0 ⋆ (FmpzMpolySlot p ⋆ F)) m)
    with ⟨mR, mO, hu, hd, rfl, hO⟩
  rcases sep_iff.mp hO with ⟨mSl, mF, huO, _, hSl, _⟩
  rcases hRa with ⟨mSub, hsub, hAt⟩
  obtain ⟨mRest, huSub, _⟩ := memSub_split hsub
  have hSlAt : (FmpzMpolySlot p ⋆ FmpzMpolyAt st q A) (mSl.union mSub) := by
    refine sep_iff.mpr ⟨mSl, mSub, rfl, ?_, hSl, hAt⟩
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have h1 : k ∈ mO := by rw [← huO, union_eq, mem_union_iff]; exact Or.inl hk.1
    have h2 : k ∈ mR0 := by rw [huSub, union_eq, mem_union_iff]; exact Or.inl hk.2
    have h3 : k ∈ mR0.inter mO := by rw [inter_eq, mem_inter_iff]; exact ⟨h2, h1⟩
    rw [hd] at h3; exact Std.ExtHashMap.not_mem_empty h3
  exact fmpzMpolySlot_at_ne (R := emp) (m := mSl.union mSub) (by rw [sep_emp]; exact hSlAt)

private theorem ca_sep_eq_mR0_restore {P R : Mem 64 → Prop} {mR0 m : Mem 64}
    (hR : R mR0) (hm : (P ⋆ Eq mR0) m) : (P ⋆ R) m :=
  sep_mono_r (fun _ heq => heq ▸ hR) hm

/-- Calcium-dependency WP proof for `fmpz_mpoly_q_set` (`Reads` mode). -/
theorem fmpz_mpoly_q_set_ca_wp (Γ : Env)
    (hSetReads : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsCaSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyQSetReadsSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_set.body xs m Q X := by
  rintro ⟨arena, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, R, hwfSt, hwfAr, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mMut, mR0, hu0, hd0, hMut, hRaQ, hR0⟩
  have hmEq : (FlintArenaAt arena ar ⋆ FmpzMpolySlot resPtr ⋆ FmpzMpolySlot (resPtr + 40#64) ⋆
      Eq mR0) m := by
    have h1 : ((FlintArenaAt arena ar ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mMut, mR0, hu0, hd0, hMut, rfl⟩
    unfold FmpzMpolyQSlot at h1; framecalc using h1
  have hNe : resPtr ≠ aPtr := ca_slot_ne_reads (m := m) hRaQ.2.1 (by framecalc using hmEq)
  have hnvA : A.num.nvars < 2 ^ 64 := (ca_mpolyQReads_nvars_lt hRaQ).2
  have hnvAD : A.den.nvars < 2 ^ 64 := by rw [← hRaQ.1.1]; exact hnvA
  dsimp only [Func.wp, fmpz_mpoly_q_set, fmpz_mpoly_q_set_body]
  fbranch hEq hNe'
  · exact absurd hEq hNe
  · have hPreN : (FlintArenaAt arena ar ⋆ FmpzMpolySlot resPtr ⋆
        (fun mR => FmpzMpolyReads st mR aPtr A.num ∧
          (FmpzMpolySlot (resPtr + 40#64) ⋆ Eq mR0) mR)) m := by
      have h0 : ((FlintArenaAt arena ar ⋆ FmpzMpolySlot resPtr) ⋆
          (FmpzMpolySlot (resPtr + 40#64) ⋆ Eq mR0)) m := by framecalc using hmEq
      exact sep_mono_r (fun mR hmR =>
        ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
            exact ca_mpolyReads_of_memSub memSub_union_right hRaQ.2.1, hmR⟩) h0
    refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, A.num, FmpzMpolySlot (resPtr + 40#64) ⋆ Eq mR0, hwfSt, hwfAr, hnvA, hPreN, ?_⟩
    dsimp only; intro rc1 ar1 m1 _ hwf1 hExt01
    refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hPreD : (FlintArenaAt arena ar1 ⋆ FmpzMpolySlot (resPtr + 40#64) ⋆
          (fun mR => FmpzMpolyReads st mR (aPtr + 40#64) A.den ∧
            (FmpzMpolyAt st resPtr A.num ⋆ Eq mR0) mR)) m1 := by
        have h0 : ((FlintArenaAt arena ar1 ⋆ FmpzMpolySlot (resPtr + 40#64)) ⋆
            (FmpzMpolyAt st resPtr A.num ⋆ Eq mR0)) m1 := by framecalc using hm1
        exact sep_mono_r (fun mR hmR =>
          ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
              exact ca_mpolyReads_of_memSub memSub_union_right hRaQ.2.2, hmR⟩) h0
      refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨st, ar1, A.den, FmpzMpolyAt st resPtr A.num ⋆ Eq mR0, hwfSt, hwf1, hnvAD, hPreD, ?_⟩
      dsimp only; intro rc2 ar2 m2 _ hwf2 hExt12
      have hExt02 := ArenaState.Extends.trans hExt01 hExt12
      refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
      · subst h1
        have hQAt : (FlintArenaAt arena ar2 ⋆ FmpzMpolyQAt st resPtr A ⋆ Eq mR0) m2 := by
          have h0 : ((FmpzMpolyAt st resPtr A.num ⋆ FmpzMpolyAt st (resPtr + 40#64) A.den) ⋆
              (FlintArenaAt arena ar2 ⋆ Eq mR0)) m2 := by framecalc using hm2
          have h1 := sep_mono (P' := FmpzMpolyQAt st resPtr A) (fun _ h => ⟨hRaQ.1, h⟩) h0
          framecalc using h1
        have hFin := ca_sep_eq_mR0_restore hR0 (by framecalc using hQAt :
          ((FlintArenaAt arena ar2 ⋆ FmpzMpolyQAt st resPtr A) ⋆ Eq mR0) m2)
        exact (hQ 1#64 ar2 m2 (Or.inr rfl) hwf2 hExt02).1 rfl (by framecalc using hFin)
      · subst h0
        have hRN := sep_mono (P' := FmpzMpolySlot resPtr) (fun _ h => fmpzMpolyAt_to_slot h)
          (by framecalc using hm2 : (FmpzMpolyAt st resPtr A.num ⋆ _) m2)
        have hFin := ca_sep_eq_mR0_restore hR0 (by
          unfold FmpzMpolyQSlot; framecalc using hRN :
          ((FlintArenaAt arena ar2 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m2)
        exact (hQ 0#64 ar2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl (by framecalc using hFin)
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have hFin := ca_sep_eq_mR0_restore hR0 (by
        unfold FmpzMpolyQSlot; framecalc using hm1 :
        ((FlintArenaAt arena ar1 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m1)
      exact (hQ 0#64 ar1 m1 (Or.inl rfl) hwf1 hExt01).2 rfl (by framecalc using hFin)

/-- Calcium-dependency WP proof for `fmpz_mpoly_q_inv` (`Reads` mode, pole-preserving). -/
theorem fmpz_mpoly_q_inv_ca_wp (Γ : Env)
    (hSetReads : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsCaSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyQInvSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_inv.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, R, hwfSt, hwfAr, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mMut, mR0, hu0, hd0, hMut, hRaQ, hR0⟩
  have hmEq : (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m := by
    have h1 : ((MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mMut, mR0, hu0, hd0, hMut, rfl⟩
    framecalc using h1
  have hcanA := hRaQ.1
  have hnvA : A.num.nvars < 2 ^ 64 := (ca_mpolyQReads_nvars_lt hRaQ).2
  have hnvAD : A.den.nvars < 2 ^ 64 := by rw [← hcanA.1]; exact hnvA
  have hNe : resPtr ≠ aPtr := by
    have h : (FmpzMpolySlot resPtr ⋆ Eq mR0 ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolySlot (resPtr + 40#64))) m := by
      unfold FmpzMpolyQSlot at hmEq; framecalc using hmEq
    exact ca_slot_ne_reads (m := m) hRaQ.2.1 h
  obtain ⟨_, _, hANLt, _, _, _, _, _, _, _, hldAN0, _, _, _⟩ := fmpzMpolyReads_unpack hRaQ.2.1
  obtain ⟨_, _, hADLt, _, _, _, _, _, _, _, hldAD0, _, _, _⟩ := fmpzMpolyReads_unpack hRaQ.2.2
  have hldAN := loadVal_of_sep_eq_right (m := m) hldAN0 (by framecalc using hmEq)
  have hldAD : loadVal m i64 (aPtr + 56#64) = some (BitVec.ofNat 64 A.den.terms.length) := by
    have hp : aPtr + 40#64 + 16#64 = aPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [← hp]; exact loadVal_of_sep_eq_right (m := m) hldAD0 (by framecalc using hmEq)
  have hADNe0 : BitVec.ofNat 64 A.den.terms.length ≠ 0#64 := fun h => hcanA.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hUnp0 := mpolyCtxPtrs_unpack (m := m) (by framecalc using hmEq)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hUnp0)
  dsimp only [Func.wp, fmpz_mpoly_q_inv, fmpz_mpoly_q_inv_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.num.terms.length, hldAN, ?_⟩
  fbranch hA0 hANz
  · have hFin := ca_sep_eq_mR0_restore hR0 (by framecalc using hmEq :
      ((MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m)
    exact (hQ 0#64 st ar A m (Or.inl rfl)
      ⟨hwfSt, PoolState.Extends.refl st, hwfAr, ArenaState.Extends.refl ar⟩).2 rfl
      (by change (MpolyCtxPtrs ctx pool arena st ar ⋆ _ ⋆ R) m; framecalc using hFin)
  · have hANe : A.num.terms ≠ [] := fun h => hANz (by rw [h]; rfl)
    refine ⟨BitVec.ofNat 64 A.den.terms.length, hldAD, fun h => absurd h hADNe0, fun _ => ?_⟩
    refine wp_join0 (fun m1 =>
        ∃ ar1 : ArenaState, ar1.Wf ∧ ar.Extends ar1 ∧
          (MpolyCtxPtrs ctx pool arena st ar1 ⋆
           FmpzMpolyAt st resPtr A.den ⋆ FmpzMpolyAt st (resPtr + 40#64) A.num ⋆ Eq mR0) m1)
      (fun _ m1 ⟨ar1, hwf1, hExt01, hm1⟩ => ?_) (fun Jsw hJsw => ?_)
    · wp_unfold
      have hUnp1 := mpolyCtxPtrs_unpack (m := m1) (by framecalc using hm1)
      have hldPool1 : loadVal m1 i64 ctx = some pool := loadVal_cell64 (by framecalc using hUnp1)
      rcases sep_iff.mp (by framecalc using hUnp1 :
          (FmpzMpolyAt st resPtr A.den ⋆ (FmpzMpolyAt st (resPtr + 40#64) A.num ⋆
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena ar1 ⋆ Eq mR0))) m1)
        with ⟨mN, mRest1, huN, hdN, hAtN, hRest1⟩
      rcases sep_iff.mp hRest1 with ⟨mD, mRest2, huD, hdD, hAtD, hRest2⟩
      obtain ⟨alN1, hCapN1⟩ := fmpzMpolyAt_to_atCap_a hnvAD hAtN
      obtain ⟨alD1, hCapD1⟩ := fmpzMpolyAt_to_atCap_a hnvA hAtD
      let dN1 : BitVec 64 → Prop := fun k => k ∈ mN
      let dD1 : BitVec 64 → Prop := fun k => k ∈ mD
      have hWd1 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
          FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyAtCap st resPtr A.den alN1) dN1 ⋆
          WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1 ⋆ Eq mR0) m1 := by
        have h1 : (WithDom (FmpzMpolyAtCap st resPtr A.den alN1) dN1 ⋆
            (WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1 ⋆
             (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
              FlintArenaAt arena ar1 ⋆ Eq mR0))) m1 :=
          sep_iff.mpr ⟨mN, mRest1, huN, hdN, ⟨hCapN1, fun _ => Iff.rfl⟩,
            sep_iff.mpr ⟨mD, mRest2, huD, hdD, ⟨hCapD1, fun _ => Iff.rfl⟩, hRest2⟩⟩
        framecalc using h1
      obtain ⟨cD, _, hsD, cTailD, _, _, _, _, hlenD, _, hltD, _, _, hdenD, _, hflD⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hWd1 : (WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1 ⋆
            _) m1))
      rcases hANHead : A.num.terms with _ | ⟨t0, tRest⟩
      · exact absurd hANHead hANe
      have hldCD : loadVal m1 i64 (resPtr + 40#64) = some cD :=
        loadVal_cell64 (by framecalc using hflD)
      have hldD0 : loadVal m1 i64 (cD + 0#64 * 8#64) =
          some (hsD[0]'(by rw [hlenD, hANHead]; simp)) := by
        have h := array64_load_idx_mp (m := m1) (a := cD) (xs := hsD ++ cTailD) (i := 0#64)
          (by rw [List.length_append, hlenD, hANHead]; simp; omega) (by framecalc using hflD)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod,
          List.getElem_append_left (by rw [hlenD, hANHead]; simp : 0 < hsD.length)] at h; exact h
      have hdT0 : BigInt.Denotes st (hsD[0]'(by rw [hlenD, hANHead]; simp)) t0.coeff := by
        have h := BigIntListDenotes.getElem hdenD 0 (by rw [hlenD, hANHead]; simp)
          (by simp [hANHead])
        simpa [hANHead, List.getElem_map] using h
      have hEvalInv : ∀ Out : FmpzMpolyQ, mpolyQEvalRel Out ⟨A.den, A.num⟩ →
          Out.num.nvars = A.num.nvars ∧
          (∀ v, evalMpolyC A.den v ≠ (0, 0) → evalMpolyC A.num v ≠ (0, 0) →
            evalMpolyC Out.den v ≠ (0, 0) ∧
            caComplexDiv (evalMpolyC Out.num v) (evalMpolyC Out.den v) =
              caComplexInv (caComplexDiv (evalMpolyC A.num v) (evalMpolyC A.den v))) ∧
          (∀ v, evalMpolyC A.den v ≠ (0, 0) → evalMpolyC A.num v = (0, 0) →
            evalMpolyC Out.num v ≠ (0, 0) ∧ evalMpolyC Out.den v = (0, 0)) := by
        intro Out hRel
        refine ⟨hRel.1.trans hcanA.1.symm, fun v hDv hNv => ?_, fun v hDv hNv =>
          hRel.2.2.2 v hDv hNv⟩
        obtain ⟨hOD, hEq⟩ := hRel.2.2.1 v hNv
        exact ⟨hOD, hEq.trans (cComplex_cInv_cDiv hNv hDv).symm⟩
      refine wp_join0 (fun m2 => Q (1#64, ()) m2)
        (fun _ _ h => by simp only [Blocks.get]; wp_unfold; exact h) (fun Jret hJret => ?_)
      refine ⟨pool, hldPool1, cD, hldCD, hsD[0]'(by rw [hlenD, hANHead]; simp), hldD0, ?_⟩
      refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, t0.coeff, _, hwfSt, hdT0, by framecalc using hWd1, ?_⟩
      fbranch hNegT hPosT
      · have ht0Neg : t0.coeff < 0 := by by_cases h : t0.coeff < 0 <;> simp [h] at hNegT; exact h
        have hCtx1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hWd1)
        have hNegPreN0 := fmpzMpolyUnaryCapPre_self_q (m := m1) (by framecalc using hCtx1 :
          (WithDom (FmpzMpolyAtCap st resPtr A.den alN1) dN1 ⋆ _) m1)
        refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, st, ar1, A.den, A.den.nvars, alN1, alN1, dN1, dN1, _,
          hwfSt, hwf1, by framecalc using hNegPreN0, ?_⟩
        dsimp only; intro rcN st2 ar2 alN2 dN2 m2 _ hwfSt2 hExt02 hwfAr2 hExt12 _ _
        have hExtAr02 := ArenaState.Extends.trans hExt01 hExt12
        refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hm2a := fmpzMpolyUnaryCapPost_self_q (m := m2) (by framecalc using hm2)
          have hDM2 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt02 ha)
            (by framecalc using hm2a :
              (WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1 ⋆ _) m2)
          have hNegPreD := fmpzMpolyUnaryCapPre_self_q (m := m2) (by framecalc using hDM2 :
            (WithDom (FmpzMpolyAtCap st2 (resPtr + 40#64) A.num alD1) dD1 ⋆ _) m2)
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨pool, arena, st2, ar2, A.num, A.num.nvars, alD1, alD1, dD1, dD1, _,
            hwfSt2, hwfAr2, by framecalc using hNegPreD, ?_⟩
          dsimp only; intro rcD st3 ar3 alD3 dD3 m3 _ hwfSt3 hExt23 hwfAr3 hExt23a _ _
          have hExtSt03 := PoolState.Extends.trans hExt02 hExt23
          have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23a
          refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hm3a := fmpzMpolyUnaryCapPost_self_q (m := m3) (by framecalc using hm3)
            have hNM3 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt23 ha)
              (by framecalc using hm3a :
                (WithDom (FmpzMpolyAtCap st2 resPtr (mpolyNeg A.den) alN2) dN2 ⋆ _) m3)
            have hCanNeg := mpolyQIsCanonical_neg_of_neg_lead hcanA.1.symm hcanA.2.2.1 hcanA.2.1
              hcanA.2.2.2.1 hANe (by rw [hANHead]; exact ht0Neg)
            have hNAt := sep_mono (P' := FmpzMpolyAt st3 resPtr (mpolyNeg A.den))
              (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
              (by framecalc using hNM3 :
                (WithDom (FmpzMpolyAtCap st3 resPtr (mpolyNeg A.den) alN2) dN2 ⋆ _) m3)
            have hDAt := sep_mono (P' := FmpzMpolyAt st3 (resPtr + 40#64) (mpolyNeg A.num))
              (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
              (by framecalc using hNAt :
                (WithDom (FmpzMpolyAtCap st3 (resPtr + 40#64) (mpolyNeg A.num) alD3) dD3 ⋆ _) m3)
            have hQAt : (MpolyCtxPtrs ctx pool arena st3 ar3 ⋆
                FmpzMpolyQAt st3 resPtr ⟨mpolyNeg A.den, mpolyNeg A.num⟩ ⋆ Eq mR0) m3 := by
              have h0 : ((FmpzMpolyAt st3 resPtr (mpolyNeg A.den) ⋆
                  FmpzMpolyAt st3 (resPtr + 40#64) (mpolyNeg A.num)) ⋆
                  (MpolyCtxPtrs ctx pool arena st3 ar3 ⋆ Eq mR0)) m3 := by framecalc using hDAt
              have h1 := sep_mono (P' := FmpzMpolyQAt st3 resPtr ⟨mpolyNeg A.den, mpolyNeg A.num⟩)
                (fun _ h => ⟨hCanNeg, h⟩) h0
              framecalc using h1
            have hFin := ca_sep_eq_mR0_restore hR0 (by framecalc using hQAt :
              ((MpolyCtxPtrs ctx pool arena st3 ar3 ⋆
                FmpzMpolyQAt st3 resPtr ⟨mpolyNeg A.den, mpolyNeg A.num⟩) ⋆ Eq mR0) m3)
            have hRelNeg : mpolyQEvalRel ⟨mpolyNeg A.den, mpolyNeg A.num⟩ ⟨A.den, A.num⟩ := by
              have hneg : ∀ z : CComplex,
                  z = CComplex.cMul (caCNeg z) (CReal.ofRat (-1 : Rat), 0) := fun z => by
                have h1 : CComplex.cMul (caCNeg z) (CReal.ofRat (-1 : Rat), 0) =
                    CComplex.cMul (CComplex.cNeg z) (CComplex.cNeg (1, 0)) := by
                  congr 1; exact CComplex.ofRat_neg 1
                rw [h1, CComplex.cMul_cNeg, CComplex.cNeg_cMul, cMul_one_pair]
                rcases z with ⟨re, im⟩; simp [CComplex.cNeg, CReal.neg_neg]
              exact mpolyQEvalRel_of_factor rfl rfl fun v =>
                ⟨(CReal.ofRat (-1 : Rat), 0), by rw [evalMpolyC_neg]; exact hneg _,
                 by rw [evalMpolyC_neg]; exact hneg _⟩
            obtain ⟨hnvO, hValO, hPoleO⟩ := hEvalInv _ hRelNeg
            exact hJret m3 ((hQ 1#64 st3 ar3 _ m3 (Or.inr rfl)
              ⟨hwfSt3, hExtSt03, hwfAr3, hExtAr03⟩).1 rfl hnvO hValO hPoleO
              (by change (MpolyCtxPtrs ctx pool arena st3 ar3 ⋆ _ ⋆ R) m3; framecalc using hFin))
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hm3a := fmpzMpolyUnaryCapFail_self_q (m := m3) (by framecalc using hm3)
            have hSlN := sep_mono (P' := FmpzMpolySlot resPtr)
              (fun _ hw => fmpzMpolyAt_to_slot (fmpzMpolyAtCap_to_at hw.1))
              (by framecalc using hm3a :
                (WithDom (FmpzMpolyAtCap st2 resPtr (mpolyNeg A.den) alN2) dN2 ⋆ _) m3)
            have hSlD := sep_mono (P' := FmpzMpolySlot (resPtr + 40#64))
              (fun _ hw => fmpzMpolySlotCap_to_slot hw.1)
              (by framecalc using hSlN :
                (WithDom (FmpzMpolySlotCap (resPtr + 40#64) alD3) dD3 ⋆ _) m3)
            have hFin := ca_sep_eq_mR0_restore hR0 (by
              unfold FmpzMpolyQSlot; framecalc using hSlD :
              ((MpolyCtxPtrs ctx pool arena st3 ar3 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m3)
            exact (hQ 0#64 st3 ar3 A m3 (Or.inl rfl) ⟨hwfSt3, hExtSt03, hwfAr3, hExtAr03⟩).2
              rfl (by change (MpolyCtxPtrs ctx pool arena st3 ar3 ⋆ _ ⋆ R) m3; framecalc using hFin)
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hm2a := fmpzMpolyUnaryCapFail_self_q (m := m2) (by framecalc using hm2)
          have hSlN := sep_mono (P' := FmpzMpolySlot resPtr)
            (fun _ hw => fmpzMpolySlotCap_to_slot hw.1)
            (by framecalc using hm2a : (WithDom (FmpzMpolySlotCap resPtr alN2) dN2 ⋆ _) m2)
          have hSlD := sep_mono (P' := FmpzMpolySlot (resPtr + 40#64))
            (fun _ hw => fmpzMpolyAt_to_slot (fmpzMpolyAtCap_to_at hw.1))
            (by framecalc using hSlN :
              (WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1 ⋆ _) m2)
          have hFin := ca_sep_eq_mR0_restore hR0 (by
            unfold FmpzMpolyQSlot; framecalc using hSlD :
            ((MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m2)
          exact (hQ 0#64 st2 ar2 A m2 (Or.inl rfl) ⟨hwfSt2, hExt02, hwfAr2, hExtAr02⟩).2
            rfl (by change (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ _ ⋆ R) m2; framecalc using hFin)
      · have ht0Pos : 0 < t0.coeff := by
          have hnz := (hcanA.2.1.1 t0 (by rw [hANHead]; exact List.mem_cons_self ..)).1
          have hnot : ¬ (t0.coeff < 0) := by
            by_cases h : t0.coeff < 0 <;> simp [h] at hPosT; exact h
          omega
        have hCanPos := mpolyQIsCanonical_of_pos_lead hcanA.1.symm hcanA.2.2.1 hcanA.2.1
          hcanA.2.2.2.1 hANe (by rw [hANHead]; exact ht0Pos)
        have hQAt : (MpolyCtxPtrs ctx pool arena st ar1 ⋆
            FmpzMpolyQAt st resPtr ⟨A.den, A.num⟩ ⋆ Eq mR0) m1 := by
          have h0 : ((FmpzMpolyAt st resPtr A.den ⋆ FmpzMpolyAt st (resPtr + 40#64) A.num) ⋆
              (MpolyCtxPtrs ctx pool arena st ar1 ⋆ Eq mR0)) m1 := by framecalc using hm1
          have h1 := sep_mono (P' := FmpzMpolyQAt st resPtr ⟨A.den, A.num⟩)
            (fun _ h => ⟨hCanPos, h⟩) h0
          framecalc using h1
        have hFin := ca_sep_eq_mR0_restore hR0 (by framecalc using hQAt :
          ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ FmpzMpolyQAt st resPtr ⟨A.den, A.num⟩) ⋆
            Eq mR0) m1)
        obtain ⟨hnvO, hValO, hPoleO⟩ := hEvalInv _ (mpolyQEvalRel_refl ⟨A.den, A.num⟩)
        exact hJret m1 ((hQ 1#64 st ar1 _ m1 (Or.inr rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt01⟩).1 rfl hnvO hValO hPoleO
          (by change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _ ⋆ R) m1; framecalc using hFin))
    · fbranch hEq hNe'
      · exact absurd hEq hNe
      · have hPreN : (FlintArenaAt arena ar ⋆ FmpzMpolySlot resPtr ⋆
            (fun mR => FmpzMpolyReads st mR (aPtr + 40#64) A.den ∧
              (FmpzMpolySlot (resPtr + 40#64) ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               BiPool.At pool st ⋆ Eq mR0) mR)) m := by
          have h0 : ((FlintArenaAt arena ar ⋆ FmpzMpolySlot resPtr) ⋆
              (FmpzMpolySlot (resPtr + 40#64) ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               BiPool.At pool st ⋆ Eq mR0)) m := by
            unfold FmpzMpolyQSlot at hUnp0; framecalc using hUnp0
          exact sep_mono_r (fun mR hmR =>
            ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                exact ca_mpolyReads_of_memSub memSub_union_right hRaQ.2.2, hmR⟩) h0
        refine ⟨arena, hldAr, ?_⟩
        refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨st, ar, A.den, _, hwfSt, hwfAr, hnvAD, hPreN, ?_⟩
        dsimp only; intro rc1 ar1 m1 _ hwf1 hExt01
        refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hldAr1 : loadVal m1 i64 (ctx + 8#64) = some arena :=
            loadVal_cell64 (by framecalc using hm1)
          have hPreD : (FlintArenaAt arena ar1 ⋆ FmpzMpolySlot (resPtr + 40#64) ⋆
              (fun mR => FmpzMpolyReads st mR aPtr A.num ∧
                (FmpzMpolyAt st resPtr A.den ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 BiPool.At pool st ⋆ Eq mR0) mR)) m1 := by
            have h0 : ((FlintArenaAt arena ar1 ⋆ FmpzMpolySlot (resPtr + 40#64)) ⋆
                (FmpzMpolyAt st resPtr A.den ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 BiPool.At pool st ⋆ Eq mR0)) m1 := by framecalc using hm1
            exact sep_mono_r (fun mR hmR =>
              ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                  exact ca_mpolyReads_of_memSub memSub_union_right hRaQ.2.1, hmR⟩) h0
          refine ⟨arena, hldAr1, ?_⟩
          refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨st, ar1, A.num, _, hwfSt, hwf1, hnvA, hPreD, ?_⟩
          dsimp only; intro rc2 ar2 m2 _ hwf2 hExt12
          have hExt02 := ArenaState.Extends.trans hExt01 hExt12
          refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hCtx2 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2) (by framecalc using hm2)
            exact hJsw m2 ⟨ar2, hwf2, hExt02, by framecalc using hCtx2⟩
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hCtx2 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2) (by framecalc using hm2)
            have hRN := sep_mono (P' := FmpzMpolySlot resPtr) (fun _ h => fmpzMpolyAt_to_slot h)
              (by framecalc using hCtx2 : (FmpzMpolyAt st resPtr A.den ⋆ _) m2)
            have hFin := ca_sep_eq_mR0_restore hR0 (by
              unfold FmpzMpolyQSlot; framecalc using hRN :
              ((MpolyCtxPtrs ctx pool arena st ar2 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m2)
            exact (hQ 0#64 st ar2 A m2 (Or.inl rfl)
              ⟨hwfSt, PoolState.Extends.refl st, hwf2, hExt02⟩).2 rfl
              (by change (MpolyCtxPtrs ctx pool arena st ar2 ⋆ _ ⋆ R) m2; framecalc using hFin)
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hCtx1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hm1)
          have hFin := ca_sep_eq_mR0_restore hR0 (by
            unfold FmpzMpolyQSlot; framecalc using hCtx1 :
            ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m1)
          exact (hQ 0#64 st ar1 A m1 (Or.inl rfl)
            ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt01⟩).2 rfl
            (by change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _ ⋆ R) m1; framecalc using hFin)

/-! ## 2. Closed `43`-Row `flintFmpzMpolyCaSegCert` -/

theorem flintFmpzMpolyCaSpecs_sigs :
    flintFmpzMpolyCaSpecs.map SpecEntry.sig = flintFmpzMpoly_fns.map Fn.sig := rfl

private theorem sat_or_left {Γ : Env} {specs : List SpecEntry} {nm : String}
    {as rs : List Ty} {S : Spec as rs} (h : Γ.Sat specs)
    (hm : ∃ T : Spec as rs, ⟨nm, as, rs, S.or T, false⟩ ∈ specs) :
    Γ.Has nm (SpecEntry.eff ⟨nm, as, rs, S, false⟩) :=
  let ⟨_, hm'⟩ := hm
  (Env.Sat.has_of_noExit_false h hm' rfl).of_le Spec.le_or_left

theorem sat_fmpzMpolyFullSpecs_of_ca {Γ : Env} (h : Γ.Sat flintFmpzMpolyCaSpecs) :
    Γ.Sat flintFmpzMpolyFullSpecs := by
  intro e he
  simp only [flintFmpzMpolyFullSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals
    first
    | (refine h _ ?_; simp [flintFmpzMpolyCaSpecs]; done)
    | (apply sat_or_left h; simp [flintFmpzMpolyCaSpecs]; try exact ⟨_, rfl⟩; done)

/-- Closed unconditional `43/43`-row segment certificate for `flintFmpzMpoly_fns` over
`bigNumOomSpecs` discharging all `flintFmpzMpolyFullSpecs` plus all `19` Calcium `fmpz_mpoly*` /
`fmpz_mpoly_q*` contracts (`<= std3`). -/
theorem flintFmpzMpolyCaSegCert :
    SegCert bigNumOomSpecs flintFmpzMpoly_fns flintFmpzMpolyCaSpecs := by
  intro Γ hBn hOwn
  have hBnOrig : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBn
  have hBi := sat_biSpecs_of_bigNumSpecs hBnOrig
  have hFull : Γ.Sat flintFmpzMpolyFullSpecs := sat_fmpzMpolyFullSpecs_of_ca hOwn
  have hBase := flintFmpzMpolySegCert Γ hBn hFull
  have hIsNeg := has_bi_is_neg hBi
  have hCmp := has_bi_cmp hBi
  have hNegOom := has_bi_neg_oom hBn
  have hAddOom := has_bi_add_oom hBn
  have hSubOom := has_bi_sub_oom hBn
  have hMulOom := has_bi_mul_oom hBn
  have hDivOom := has_bi_divmod_oom hBn
  have hGcdOom := has_bi_gcd_oom hBn
  have hAlloc := has_fmpz_mpoly_arena_alloc hFull
  have hExpCopyFull := has_mpoly_exp_copy_full hFull
  have hExpCopyDisj := has_mpoly_exp_copy_disj hFull
  have hExpZero := has_mpoly_exp_zero hFull
  have hExpIsZero := has_mpoly_exp_is_zero hFull
  have hExpDiv := has_mpoly_exp_divides hFull
  have hExpAddDisj := has_mpoly_exp_add_disj hFull
  have hExpSub := has_mpoly_exp_sub hFull
  have hFit := has_fmpz_mpoly_fit_length hFull
  have hAllocTemp := has_fmpz_mpoly_alloc_temp hFull
  have hPush := has_fmpz_mpoly_push_term hFull
  have hOne := has_fmpz_mpoly_one hFull
  have hSet := has_fmpz_mpoly_set hFull
  have hIsOne := has_fmpz_mpoly_is_one hFull
  have hCont := has_fmpz_mpoly_content hFull
  have hSdiv := has_fmpz_mpoly_scalar_divexact_fmpz hFull
  have hSort := has_fmpz_mpoly_sort_combine hFull
  have hNeg := has_fmpz_mpoly_neg hFull
  have hSubCap := has_fmpz_mpoly_sub_cap hFull
  have hMulTerm := has_fmpz_mpoly_mul_term hFull
  have hDivexact := has_fmpz_mpoly_divexact hFull
  have hGcdUnivar := has_fmpz_mpoly_gcd_univar hFull
  have hQZero := has_fmpz_mpoly_q_zero hFull
  have hQSet := has_fmpz_mpoly_q_set hFull
  have hQAlloc := has_fmpz_mpoly_q_alloc_temp hFull
  have hExpCmpReads : Γ.Has "mpoly_exp_cmp" mpolyExpCmpReadsSpec :=
    (Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"mpoly_exp_cmp", [i64, i64, i64], [i64],
        mpolyExpCmpFullSpec.or mpolyExpCmpReadsSpec, false⟩ ∈ flintFmpzMpolyCaSpecs) rfl).of_le
      Spec.le_or_right
  have hExpAddReads : Γ.Has "mpoly_exp_add" mpolyExpAddReadsSpec :=
    (Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"mpoly_exp_add", [i64, i64, i64, i64], [i64],
        mpolyExpAddSpec.or mpolyExpAddReadsSpec, false⟩ ∈ flintFmpzMpolyCaSpecs) rfl).of_le
      Spec.le_or_right
  have hSetReadsDom : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsDomSpec :=
    ((Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_set", [i64, i64, i64], [i64],
        fmpzMpolySetSpec.or (fmpzMpolySetReadsDomSpec.or fmpzMpolySetReadsCaSpec), false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right).of_le Spec.le_or_left
  have hSetReadsCa : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsCaSpec :=
    ((Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_set", [i64, i64, i64], [i64],
        fmpzMpolySetSpec.or (fmpzMpolySetReadsDomSpec.or fmpzMpolySetReadsCaSpec), false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right).of_le Spec.le_or_right
  have hEqualReads : Γ.Has "fmpz_mpoly_equal" CaDeps.fmpzMpolyEqualReadsSpec :=
    (Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_equal", [i64, i64, i64], [i64],
        fmpzMpolyEqualSpec.or CaDeps.fmpzMpolyEqualReadsSpec, false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right
  have hNegReadsDom : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegReadsDomSpec :=
    ((Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_neg", [i64, i64, i64], [i64],
        fmpzMpolyNegSpec.or (fmpzMpolyNegReadsDomSpec.or fmpzMpolyNegCaSpec), false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right).of_le Spec.le_or_left
  have hAddsubReads : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubReadsSpec :=
    (Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_addsub", [i64, i64, i64, i64, i64], [i64],
        fmpzMpolyAddsubSpec.or fmpzMpolyAddsubReadsSpec, false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right
  have hMulReads : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulReadsSpec :=
    ((Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_mul", [i64, i64, i64, i64], [i64],
        fmpzMpolyMulFullSpec.or (fmpzMpolyMulReadsSpec.or fmpzMpolyMulCaSpec), false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right).of_le Spec.le_or_left
  have hMulTermReadsDom : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermReadsDomSpec :=
    ((Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_mul_term", [i64, i64, i64, i64, i64], [i64],
        fmpzMpolyMulTermSpec.or (fmpzMpolyMulTermReadsDomSpec.or CaDeps.fmpzMpolyMulTermSpec),
        false⟩ ∈ flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right).of_le Spec.le_or_left
  have hDivexactReads : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactReadsSpec :=
    (Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_divexact", [i64, i64, i64, i64], [i64],
        fmpzMpolyDivexactSpec.or fmpzMpolyDivexactReadsSpec, false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right
  have hQSetReads : Γ.Has "fmpz_mpoly_q_set" CaDeps.fmpzMpolyQSetReadsSpec :=
    (Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_q_set", [i64, i64, i64], [i64],
        fmpzMpolyQSetSpec.or CaDeps.fmpzMpolyQSetReadsSpec, false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right
  have hQCanonCa : Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec :=
    (Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_q_canonicalise", [i64, i64], [i64],
        fmpzMpolyQCanonicaliseFullSpec.or CaDeps.fmpzMpolyQCanonSpec, false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right
  have hQAddsubReads : Γ.Has "fmpz_mpoly_q_addsub" fmpzMpolyQAddsubReadsSpec :=
    (Env.Sat.has_of_noExit_false hOwn (by simp [flintFmpzMpolyCaSpecs] :
      ⟨"fmpz_mpoly_q_addsub", [i64, i64, i64, i64, i64], [i64],
        fmpzMpolyQAddsubSpec.or fmpzMpolyQAddsubReadsSpec, false⟩ ∈
        flintFmpzMpolyCaSpecs) rfl).of_le Spec.le_or_right
  simp only [TableImpl, flintFmpzMpoly_fns, flintFmpzMpolyFullSpecs] at hBase
  rcases hBase with
    ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     h37, h38, h39, h40, h41, h42, h43, _⟩
  simp only [TableImpl, flintFmpzMpoly_fns, flintFmpzMpolyCaSpecs]
  exact ⟨h01,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h02.2 (mpoly_exp_cmp_reads_wp Γ)⟩,
    h03, h04, h05, h06,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h07.2 (mpoly_exp_add_reads_wp Γ)⟩,
    h08,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h09.2 (fmpz_mpoly_fit_length_ca_wp Γ hAlloc)⟩,
    h10, h11, h12, h13, h14,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h15.2 (Spec.impl_or
      (fmpz_mpoly_set_reads_dom_wp Γ hFit hExpCopyDisj)
      (fmpz_mpoly_set_ca_wp Γ hFit hExpCopyDisj))⟩,
    h16, h17,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h18.2 (fmpz_mpoly_equal_ca_wp Γ hCmp hExpCmpReads)⟩,
    h19, h20, h21,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h22.2 (Spec.impl_or
      (fmpz_mpoly_neg_reads_dom_wp Γ hSet hSetReadsDom hNegOom)
      (fmpz_mpoly_neg_ca_wp Γ hSet hSetReadsDom hNegOom))⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h23.2 (fmpz_mpoly_addsub_reads_wp Γ hAllocTemp hSet hSetReadsDom
      hNegReadsDom hNegOom hAddOom hSubOom hExpCmpReads hExpCopyDisj)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h24.2 (fmpz_mpoly_add_ca_wp Γ hAddsubReads)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h25.2 (fmpz_mpoly_sub_ca_wp Γ hAddsubReads)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h26.2 (Spec.impl_or
      (fmpz_mpoly_mul_reads_wp Γ hAllocTemp hMulOom hExpAddReads hSort hSet)
      (fmpz_mpoly_mul_ca_wp Γ hAllocTemp hMulOom hExpAddReads hSort hSet))⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h27.2 (Spec.impl_or
      (fmpz_mpoly_mul_term_reads_dom_wp Γ hFit hMulOom hExpAddDisj)
      (fmpz_mpoly_mul_term_ca_wp Γ hFit hMulOom hExpAddDisj))⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h28.2 (fmpz_mpoly_divexact_reads_wp Γ hAlloc hAllocTemp hSet
      hSetReadsDom hExpDiv hDivOom hExpSub hPush hMulTermReadsDom hSubCap)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h29.2 (fmpz_mpoly_divrem_ideal_ca_wp Γ hCmp hAlloc hAllocTemp
      hSet hExpDiv hExpSub hPush hMulTerm hSubCap hExpCopyFull)⟩,
    h30, h31, h32, h33, h34,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h35.2 (fmpz_mpoly_q_set_ca_wp Γ hSetReadsCa)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h36.2 (fmpz_mpoly_q_canonicalise_ca_wp Γ hOne hIsNeg hNeg hCont
      hGcdOom hSdiv hDivOom hIsOne hExpIsZero hAllocTemp hSet hDivexact hMulOom hFit hExpZero
      hGcdUnivar)⟩,
    h37,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h38.2 (fmpz_mpoly_q_addsub_reads_wp Γ hQSetReads hQSet hNeg
      hQAlloc hEqualReads hAddsubReads hSetReadsDom hAllocTemp hDivexactReads hMulReads
      hQCanonCa)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h39.2 (fmpz_mpoly_q_add_ca_wp Γ hQAddsubReads)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h40.2 (fmpz_mpoly_q_sub_ca_wp Γ hQAddsubReads)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h41.2 (fmpz_mpoly_q_mul_ca_wp Γ hQZero hQAlloc hMulReads
      hQCanonCa hQSet)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h42.2 (fmpz_mpoly_q_inv_ca_wp Γ hSetReadsCa hIsNeg hNeg)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h43.2 (fmpz_mpoly_q_div_ca_wp Γ hQZero hQAlloc hMulReads
      hQCanonCa hQSet)⟩,
    trivial⟩

#assert_std3 fmpz_mpoly_fit_length_ca_wp
#assert_std3 fmpz_mpoly_q_set_ca_wp
#assert_std3 fmpz_mpoly_q_inv_ca_wp
#assert_std3 flintFmpzMpolyCaSegCert

end

end LeanQbe.T.Examples.Flint.Proofs
