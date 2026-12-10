/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyDiv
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
# Shared Arena-Frame & Loop Helpers for FLINT `gcd_modular` (`FmpzPolyGcdHelpers.lean`)

Reusable mark/release `ArenaFrameInv` / `arena_alloc_track` / `arena_release_*` combinators,
modular GCD degree-bound bridge (`gcd_modular_deg_bound_from_nmod`), and Miller-pattern WP
helpers for every inner phase of `fmpz_poly_gcd_modular` (`26`).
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

/-! ## 1. Reusable Arena-Frame Allocation Tracker & Modular Witness Bridge -/

/-- Exact invariant of a bump-arena scratch frame anchored at `ar0`. -/
@[expose] def ArenaFrameInv (ar0 arCur : ArenaState) (dCur : BitVec 64 → Prop) : Prop :=
  arCur.Wf ∧ arCur.bufPtr = ar0.bufPtr ∧ arCur.cap = ar0.cap ∧ ar0.top ≤ arCur.top ∧
  arCur.retired = (fun _ => False) ∧
  ∀ k, dCur k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arCur.top - ar0.top) k

theorem arenaFrameInv_init {ar0 : ArenaState} (hwf : ar0.Wf) :
    ArenaFrameInv ar0 ar0.clearRetired (fun _ => False) :=
  ⟨ArenaState.Wf.clearRetired hwf, rfl, rfl, Nat.le_refl _, rfl,
   fun k => by simp [ArenaState.clearRetired, inRange]⟩

/-- Advance `ArenaFrameInv` across one `fmpz_poly_arena_alloc(arena, bytes)` result (`0` or bump),
splitting out `MemDom dStep` alongside `MemDom dCur` while tracking their union `dCur ∨ dStep`. -/
theorem arena_alloc_track {arenaPtr : BitVec 64} {ar0 arCur : ArenaState}
    {dCur : BitVec 64 → Prop} {R : Mem 64 → Prop} {bytes ptr : BitVec 64} {m : Mem 64}
    (hInv : ArenaFrameInv ar0 arCur dCur)
    (hRes :
      let req := if bytes.toNat = 0 then 8 else bytes.toNat
      let al := ((req + 7) / 8) * 8
      (ptr = 0#64 ∧ (FlintArenaAt arenaPtr arCur ⋆ MemDom dCur ⋆ R) m) ∨
      (ptr = arCur.bufPtr + BitVec.ofNat 64 arCur.top ∧ ptr ≠ 0#64 ∧ al ≤ arCur.cap - arCur.top ∧
       (arCur.bump al).Wf ∧ arCur.Extends (arCur.bump al) ∧
       (FlintArenaAt arenaPtr (arCur.bump al) ⋆ region ptr al ⋆ MemDom dCur ⋆ R) m)) :
    let req := if bytes.toNat = 0 then 8 else bytes.toNat
    let al := ((req + 7) / 8) * 8
    let dStep : BitVec 64 → Prop := if ptr = 0#64 then fun _ => False else inRange ptr al
    let arNext := if ptr = 0#64 then arCur else arCur.bump al
    ArenaFrameInv ar0 arNext (fun k => dCur k ∨ dStep k) ∧
    (FlintArenaAt arenaPtr arNext ⋆ MemDom dCur ⋆ MemDom dStep ⋆ R) m := by
  obtain ⟨hwfC, hbuf, hcap, htop, hret, hcov⟩ := hInv
  dsimp only at hRes ⊢
  rcases hRes with ⟨rfl, hm⟩ | ⟨hptrEq, hptrNe, halLe, hwfN, _, hm⟩
  · refine ⟨⟨hwfC, hbuf, hcap, htop, hret, fun k => by simp [hcov k]⟩, ?_⟩
    simp only [↓reduceIte, memDom_empty]; framecalc using hm
  · have halFit : ((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8 ≤ 2 ^ 64 := by
      have := hwfC.2.1; omega
    refine ⟨⟨by simp only [hptrNe, ↓reduceIte]; exact hwfN,
      by simp only [hptrNe, ↓reduceIte]; exact hbuf,
      by simp only [hptrNe, ↓reduceIte]; exact hcap,
      by simp only [hptrNe, ↓reduceIte, ArenaState.bump]; omega,
      by simp only [hptrNe, ↓reduceIte, ArenaState.bump]; exact hret,
      fun k => ?_⟩, ?_⟩
    · simp only [hptrNe, ↓reduceIte, ArenaState.bump]
      have h1 := hcov k
      let al := ((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8
      have hsum : (arCur.top - ar0.top) + al = arCur.top + al - ar0.top := by omega
      have hptr : ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 (arCur.top - ar0.top) =
          arCur.bufPtr + BitVec.ofNat 64 arCur.top := by
        rw [hbuf, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      have hfit2 : (arCur.top - ar0.top) + al ≤ 2 ^ 64 := by
        have := hwfC.2.1; have := hwfC.1; omega
      rw [← hsum, inRange_add_iff hfit2, hptr, ← hptrEq]
      exact ⟨fun h => by rcases h with h | h; exact Or.inl (h1.mp h); exact Or.inr h,
             fun h => by rcases h with h | h; exact Or.inl (h1.mpr h); exact Or.inr h⟩
    · simp only [hptrNe, ↓reduceIte]
      rw [region_eq_memDom halFit] at hm; framecalc using hm

/-- Release a complete arena frame `ArenaFrameInv ar0 arF dDead` via `arena->top = saved_top`. -/
theorem arena_release_of_inv {arenaPtr : BitVec 64} {ar0 arF : ArenaState}
    {dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hInv : ArenaFrameInv ar0 arF dDead)
    (hm : (FlintArenaAt arenaPtr arF ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (FlintArenaAt arenaPtr ar0 ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  obtain ⟨hwfF, hbuf, hcap, htop, hret, hcov⟩ := hInv
  exact arena_release_frame hwfF hbuf hcap htop (fun k => by rw [hret]; simpa using hcov k) hm

/-- Release 3 `WithDom`-tracked scratch polys (`d1, d2, d3`) back into `FlintPolyCtxPtrs`. -/
theorem arena_release_3polys {ctx pool arena : BitVec 64} {st : PoolState}
    {ar0 arF : ArenaState} {P1 P2 P3 R : Mem 64 → Prop} {d1 d2 d3 : BitVec 64 → Prop} {m : Mem 64}
    (hInv : ArenaFrameInv ar0 arF (fun k => d1 k ∨ d2 k ∨ d3 k))
    (hm : (FlintPolyCtxPtrs ctx pool arena st arF ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
      WithDom P3 d3 ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar0 ⋆ R)
      (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  unfold FlintPolyCtxPtrs at hm ⊢
  have hm1 := withDom_toMemDom (by framecalc using hm : (WithDom P1 d1 ⋆ _) m)
  have hm2 := withDom_toMemDom (by framecalc using hm1 : (WithDom P2 d2 ⋆ _) m)
  have hm3 := withDom_toMemDom (by framecalc using hm2 : (WithDom P3 d3 ⋆ _) m)
  have hm4 := memDom_merge (by framecalc using hm3 : (MemDom d2 ⋆ MemDom d3 ⋆ _) m)
  have hm5 := memDom_merge (by framecalc using hm4 :
    (MemDom d1 ⋆ MemDom (fun k => d2 k ∨ d3 k) ⋆ _) m)
  obtain ⟨hst, hmRel⟩ := arena_release_of_inv (arenaPtr := arena) (m := m) hInv
    (by framecalc using hm5 : (FlintArenaAt arena arF ⋆ MemDom (fun k => d1 k ∨ d2 k ∨ d3 k) ⋆
      MemDom ar0.retired ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆ R)) m)
  exact ⟨hst, by framecalc using hmRel⟩

/-- Release 3 `WithDom`-tracked scratch polys + 8-byte `remP` region back into `ar0`. -/
theorem arena_release_3polys_rem {ctx pool arena remP : BitVec 64} {st : PoolState}
    {ar0 arF : ArenaState} {P1 P2 P3 R : Mem 64 → Prop} {d1 d2 d3 : BitVec 64 → Prop} {m : Mem 64}
    (hInv : ArenaFrameInv ar0 arF (fun k => d1 k ∨ d2 k ∨ d3 k ∨ inRange remP 8 k))
    (hm : (FlintPolyCtxPtrs ctx pool arena st arF ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
      WithDom P3 d3 ⋆ region remP 8 ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar0 ⋆ R)
      (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  unfold FlintPolyCtxPtrs at hm ⊢
  have hm1 := withDom_toMemDom (by framecalc using hm : (WithDom P1 d1 ⋆ _) m)
  have hm2 := withDom_toMemDom (by framecalc using hm1 : (WithDom P2 d2 ⋆ _) m)
  have hm3 := withDom_toMemDom (by framecalc using hm2 : (WithDom P3 d3 ⋆ _) m)
  have hm4 := sep_mono (P' := MemDom (inRange remP 8)) (fun _ hr => region_to_memDom (by decide) hr)
    (by framecalc using hm3 : (region remP 8 ⋆ _) m)
  have hm5 := memDom_merge (by framecalc using hm4 :
    (MemDom d3 ⋆ MemDom (inRange remP 8) ⋆ _) m)
  have hm6 := memDom_merge (by framecalc using hm5 :
    (MemDom d2 ⋆ MemDom (fun k => d3 k ∨ inRange remP 8 k) ⋆ _) m)
  have hm7 := memDom_merge (by framecalc using hm6 :
    (MemDom d1 ⋆ MemDom (fun k => d2 k ∨ d3 k ∨ inRange remP 8 k) ⋆ _) m)
  obtain ⟨hst, hmRel⟩ := arena_release_of_inv (arenaPtr := arena) (m := m) hInv
    (by framecalc using hm7 : (FlintArenaAt arena arF ⋆
      MemDom (fun k => d1 k ∨ d2 k ∨ d3 k ∨ inRange remP 8 k) ⋆ MemDom ar0.retired ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m)
  exact ⟨hst, by framecalc using hmRel⟩

/-- Release 3 `WithDom`-tracked scratch polys + 8-byte `cell64 remP remV` back into `ar0`. -/
theorem arena_release_3polys_cell {ctx pool arena remP remV : BitVec 64} {st : PoolState}
    {ar0 arF : ArenaState} {P1 P2 P3 R : Mem 64 → Prop} {d1 d2 d3 : BitVec 64 → Prop} {m : Mem 64}
    (hInv : ArenaFrameInv ar0 arF (fun k => d1 k ∨ d2 k ∨ d3 k ∨ inRange remP 8 k))
    (hm : (FlintPolyCtxPtrs ctx pool arena st arF ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
      WithDom P3 d3 ⋆ cell64 remP remV ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar0 ⋆ R)
      (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  have hmR := sep_mono (P' := region remP 8) (fun _ hc => cell64_to_region hc)
    (by framecalc using hm : (cell64 remP remV ⋆ _) m)
  exact arena_release_3polys_rem hInv (by framecalc using hmR :
    (FlintPolyCtxPtrs ctx pool arena st arF ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆
     region remP 8 ⋆ MemDom ar0.retired ⋆ R) m)

/-- Modular degree bound bridge from `fmpz_poly_nmod_gcd` postcondition to `modular_gcd_deg_bound`.
-/
theorem gcd_modular_deg_bound_from_nmod {p : Nat} {U V : FmpzPoly}
    {aWs' : List (BitVec 64)} {glen invU : Nat}
    (hp : 1 < p) (huNorm : zPolyIsNormal U) (hUne : U ≠ [])
    (hunit : (U.getD (U.length - 1) 0).emod (p : Int) * (invU : Int) % (p : Int) = 1)
    (hglenPos : 0 < glen) (hglenLe : glen ≤ aWs'.length)
    (hmonic : (aWs'.take glen)[glen - 1]! = 1#64)
    (hbez : ∃ S T : FmpzPoly, ∀ i : Nat,
      (((aWs'.take glen).map fun w => (w.toNat : Int)).getD i 0).emod (p : Int) =
        ((zPolyAdd (zPolyMul S (U.map fun c => c.emod (p : Int)))
          (zPolyMul T (V.map fun c => c.emod (p : Int)))).getD i 0).emod (p : Int)) :
    ∀ D : FmpzPoly, zPolyIsNormal D → zPolyDivides D U → zPolyDivides D V → D.length ≤ glen := by
  intro D hD hDU hDV
  let g : FmpzPoly := (aWs'.take glen).map fun w => (w.toNat : Int)
  have hgLen : g.length = glen := by simp [g]; omega
  have hunitU : (zPolyLead U * (invU : Int)).emod (p : Int) = 1 := by
    rw [zPolyLead_eq_getD huNorm hUne]
    change (U.getD (U.length - 1) 0 * (invU : Int)) % (p : Int) = 1
    change (U.getD (U.length - 1) 0 % (p : Int)) * (invU : Int) % (p : Int) = 1 at hunit
    have h1 : ((U.getD (U.length - 1) 0 % (p : Int)) * (invU : Int)) % (p : Int) =
        (U.getD (U.length - 1) 0 * (invU : Int)) % (p : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [← h1]; exact hunit
  have hgMonic : (g.getD (g.length - 1) 0).emod (p : Int) = 1 := by
    rw [hgLen, list_getD_lt (by omega)]; simp only [g, List.getElem_map]
    have h1 : (aWs'.take glen)[glen - 1]'(by simp; omega) = 1#64 := by
      have hm := hmonic
      rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_take]; omega)] at hm
      exact hm
    rw [h1]; change ((1 : Int)).emod (p : Int) = 1
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hgAbove : ∀ i, g.length ≤ i → (g.getD i 0).emod (p : Int) = 0 := by
    intro i hi; rw [list_getD_eq_zero_of_le hi]; change (0 : Int) % (p : Int) = 0
    exact Int.zero_emod _
  obtain ⟨S, T, hST⟩ := hbez
  have hUmod : zPolyModCongr p (U.map fun c => c.emod (p : Int)) U := by
    intro i; by_cases hi : i < U.length
    · rw [list_getD_lt (by simpa using hi), list_getD_lt hi, List.getElem_map]
      change (U[i] % (p : Int)) % (p : Int) = U[i] % (p : Int); exact Int.emod_emod _ _
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]
  have hVmod : zPolyModCongr p (V.map fun c => c.emod (p : Int)) V := by
    intro i; by_cases hi : i < V.length
    · rw [list_getD_lt (by simpa using hi), list_getD_lt hi, List.getElem_map]
      change (V[i] % (p : Int)) % (p : Int) = V[i] % (p : Int); exact Int.emod_emod _ _
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]
  have hbezUV : zPolyModCongr p g (zPolyAdd (zPolyMul S U) (zPolyMul T V)) := by
    intro i; rw [hST i]
    exact zPolyModCongr_add (zPolyModCongr_mul (zPolyModCongr_refl p S) hUmod)
      (zPolyModCongr_mul (zPolyModCongr_refl p T) hVmod) i
  have hle := modular_gcd_deg_bound hp huNorm hUne hD hunitU (by omega) hgMonic hgAbove hbezUV
    hDU hDV
  rwa [hgLen] at hle

/-! ## 2. `gcd_modular` Scratch Frame Memory Helpers -/

/-- Release all 6 scratch buffers of `fmpz_poly_gcd_modular` (`up, vp, crt, remSlot, cand, qchk`)
back into `ar` via `arena->top = saved_top`. -/
theorem gcd_mod_release_scratch_m {ctx pool arena up vp crt remSlot cand qchk remV : BitVec 64}
    {st : PoolState} {ar arF : ArenaState} {lu lv : Nat}
    {dCand dQchk : BitVec 64 → Prop} {upWs vpWs crtWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hluFit : 8 * lu ≤ 2 ^ 64) (hlvFit : 8 * lv ≤ 2 ^ 64)
    (hupLen : upWs.length = lu) (hvpLen : vpWs.length = lv) (hcrtLen : crtWs.length = lv)
    (hInv : ArenaFrameInv ar arF (fun k =>
      inRange up (8 * lu) k ∨ inRange vp (8 * lv) k ∨ inRange crt (8 * lv) k ∨
      inRange remSlot 8 k ∨ dCand k ∨ dQchk k))
    (hm : (FlintPolyCtxPtrs ctx pool arena st arF ⋆ array64 up upWs ⋆ array64 vp vpWs ⋆
      array64 crt crtWs ⋆ cell64 remSlot remV ⋆ WithDom (FmpzPolySlotCap cand lv) dCand ⋆
      WithDom (FmpzPolySlotCap qchk lu) dQchk ⋆ MemDom ar.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R)
      (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  unfold FlintPolyCtxPtrs at hm ⊢
  have h1 := sep_mono (P' := MemDom (inRange up (8 * upWs.length)))
    (fun _ h => region_to_memDom (by omega) (array64_to_region (by omega) h))
    (by framecalc using hm : (array64 up upWs ⋆ _) m)
  rw [hupLen] at h1
  have h2 := sep_mono (P' := MemDom (inRange vp (8 * vpWs.length)))
    (fun _ h => region_to_memDom (by omega) (array64_to_region (by omega) h))
    (by framecalc using h1 : (array64 vp vpWs ⋆ _) m)
  rw [hvpLen] at h2
  have h3 := sep_mono (P' := MemDom (inRange crt (8 * crtWs.length)))
    (fun _ h => region_to_memDom (by omega) (array64_to_region (by omega) h))
    (by framecalc using h2 : (array64 crt crtWs ⋆ _) m)
  rw [hcrtLen] at h3
  have h4 := sep_mono (P' := MemDom (inRange remSlot 8))
    (fun _ h => region_to_memDom (by decide) (cell64_to_region h))
    (by framecalc using h3 : (cell64 remSlot remV ⋆ _) m)
  have h5 := withDom_toMemDom (by framecalc using h4 :
    (WithDom (FmpzPolySlotCap cand lv) dCand ⋆ _) m)
  have h6 := withDom_toMemDom (by framecalc using h5 :
    (WithDom (FmpzPolySlotCap qchk lu) dQchk ⋆ _) m)
  have hmA := memDom_merge (by framecalc using h6 : (MemDom dCand ⋆ MemDom dQchk ⋆ _) m)
  have hmB := memDom_merge (by framecalc using hmA :
    (MemDom (inRange remSlot 8) ⋆ MemDom (fun k => dCand k ∨ dQchk k) ⋆ _) m)
  have hmC := memDom_merge (by framecalc using hmB :
    (MemDom (inRange crt (8 * lv)) ⋆
     MemDom (fun k => inRange remSlot 8 k ∨ dCand k ∨ dQchk k) ⋆ _) m)
  have hmD := memDom_merge (by framecalc using hmC :
    (MemDom (inRange vp (8 * lv)) ⋆
     MemDom (fun k => inRange crt (8 * lv) k ∨ inRange remSlot 8 k ∨ dCand k ∨ dQchk k) ⋆ _) m)
  have hmE := memDom_merge (by framecalc using hmD :
    (MemDom (inRange up (8 * lu)) ⋆ MemDom (fun k => inRange vp (8 * lv) k ∨
      inRange crt (8 * lv) k ∨ inRange remSlot 8 k ∨ dCand k ∨ dQchk k) ⋆ _) m)
  obtain ⟨hst, hmRel⟩ := arena_release_of_inv (arenaPtr := arena) (m := m) hInv
    (by framecalc using hmE : (FlintArenaAt arena arF ⋆ MemDom (fun k =>
      inRange up (8 * lu) k ∨ inRange vp (8 * lv) k ∨ inRange crt (8 * lv) k ∨
      inRange remSlot 8 k ∨ dCand k ∨ dQchk k) ⋆ MemDom ar.retired ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m)
  exact ⟨hst, by framecalc using hmRel⟩

/-- Unpack an 8-region scratch slab into `array64`s, `cell64 remSlot`, and 2 header/buffer pairs. -/
theorem gcd_mod_unpack8_m {up vp crt remSlot cand qchk cbuf qbuf : BitVec 64} {lu lv : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlu : lu < 2 ^ 58) (hlv : lv < 2 ^ 58)
    (hm : (region up (8 * lu) ⋆ region vp (8 * lv) ⋆ region crt (8 * lv) ⋆ region remSlot 8 ⋆
      region cand 24 ⋆ region qchk 24 ⋆ region cbuf (8 * lv) ⋆ region qbuf (8 * lu) ⋆ R) m) :
    ∃ (upWs vpWs crtWs cWs qWs : List (BitVec 64)) (remV c0 c1 c2 q0 q1 q2 : BitVec 64),
      upWs.length = lu ∧ vpWs.length = lv ∧ crtWs.length = lv ∧
      cWs.length = lv ∧ qWs.length = lu ∧
      (array64 up upWs ⋆ array64 vp vpWs ⋆ array64 crt crtWs ⋆ cell64 remSlot remV ⋆
       cell64 cand c0 ⋆ cell64 (cand + 8#64) c1 ⋆ cell64 (cand + 16#64) c2 ⋆
       cell64 qchk q0 ⋆ cell64 (qchk + 8#64) q1 ⋆ cell64 (qchk + 16#64) q2 ⋆
       array64 cbuf cWs ⋆ array64 qbuf qWs ⋆ R) m := by
  obtain ⟨upWs, h1, hm1⟩ := region_to_array64_sep (n := lu) (by omega)
    (by framecalc using hm : (region up (8 * lu) ⋆ _) m)
  obtain ⟨vpWs, h2, hm2⟩ := region_to_array64_sep (n := lv) (by omega)
    (by framecalc using hm1 : (region vp (8 * lv) ⋆ _) m)
  obtain ⟨crtWs, h3, hm3⟩ := region_to_array64_sep (n := lv) (by omega)
    (by framecalc using hm2 : (region crt (8 * lv) ⋆ _) m)
  obtain ⟨cWs, h4, hm4⟩ := region_to_array64_sep (n := lv) (by omega)
    (by framecalc using hm3 : (region cbuf (8 * lv) ⋆ _) m)
  obtain ⟨qWs, h5, hm5⟩ := region_to_array64_sep (n := lu) (by omega)
    (by framecalc using hm4 : (region qbuf (8 * lu) ⋆ _) m)
  obtain ⟨remV, hm6⟩ : ∃ v, (cell64 remSlot v ⋆ (array64 up upWs ⋆ array64 vp vpWs ⋆
      array64 crt crtWs ⋆ array64 cbuf cWs ⋆ array64 qbuf qWs ⋆
      region cand 24 ⋆ region qchk 24 ⋆ R)) m := by
    rcases sep_iff.mp (by framecalc using hm5 : (region remSlot 8 ⋆ _) m) with
      ⟨m1, m2, hu, hd, hr, hR⟩
    obtain ⟨v, hv⟩ := region_to_cell64 hr
    have ht : (cell64 remSlot v ⋆ _) m := sep_iff.mpr ⟨m1, m2, hu, hd, hv, hR⟩
    exact ⟨v, by framecalc using ht⟩
  obtain ⟨c0, c1, c2, hm7⟩ : ∃ v0 v1 v2, (cell64 cand v0 ⋆ cell64 (cand + 8#64) v1 ⋆
      cell64 (cand + 16#64) v2 ⋆ (cell64 remSlot remV ⋆ array64 up upWs ⋆ array64 vp vpWs ⋆
      array64 crt crtWs ⋆ array64 cbuf cWs ⋆ array64 qbuf qWs ⋆ region qchk 24 ⋆ R)) m := by
    obtain ⟨xs, hxLen, hmA⟩ := region_to_array64_sep (n := 3) (by decide)
      (by framecalc using hm6 : (region cand (8 * 3) ⋆ _) m)
    match xs, hxLen with
    | [v0, v1, v2], _ =>
      simp only [array64, BitVec.add_assoc] at hmA
      exact ⟨v0, v1, v2, by framecalc using hmA⟩
  obtain ⟨q0, q1, q2, hm8⟩ : ∃ v0 v1 v2, (cell64 qchk v0 ⋆ cell64 (qchk + 8#64) v1 ⋆
      cell64 (qchk + 16#64) v2 ⋆ (cell64 cand c0 ⋆ cell64 (cand + 8#64) c1 ⋆
      cell64 (cand + 16#64) c2 ⋆ cell64 remSlot remV ⋆ array64 up upWs ⋆ array64 vp vpWs ⋆
      array64 crt crtWs ⋆ array64 cbuf cWs ⋆ array64 qbuf qWs ⋆ R)) m := by
    obtain ⟨xs, hxLen, hmA⟩ := region_to_array64_sep (n := 3) (by decide)
      (by framecalc using hm7 : (region qchk (8 * 3) ⋆ _) m)
    match xs, hxLen with
    | [v0, v1, v2], _ =>
      simp only [array64, BitVec.add_assoc] at hmA
      exact ⟨v0, v1, v2, by framecalc using hmA⟩
  exact ⟨upWs, vpWs, crtWs, cWs, qWs, remV, c0, c1, c2, q0, q1, q2, h1, h2, h3, h4, h5,
    by framecalc using hm8⟩

/-- Pack an initialized `fmpz_poly_t` header `(cPtr, 0, cap)` + backing array into
`WithDom (FmpzPolySlotCap pPtr cap) (inRange pPtr 24 ∨ inRange cPtr (8 * cap))`. -/
theorem gcd_mod_pack_slot_withDom {pPtr cPtr : BitVec 64} {cap : Nat} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : ws.length = cap) (hlt : cap < 2 ^ 58)
    (hm : (cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) 0#64 ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpzPolySlotCap pPtr cap)
      (fun k => inRange pPtr 24 k ∨ inRange cPtr (8 * cap) k) ⋆ R) m :=
  fmpzPolySlotCap_withDom_pack (p := pPtr) (cPtr := cPtr) (n := 0) (ws := ws) (alloc := cap)
    (D := fun k => inRange pPtr 24 k ∨ inRange cPtr (8 * cap) k) (m := m)
    (Nat.zero_le _) hlen hlt (fun _ => Iff.rfl) hm

theorem fmpzPolyAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P alloc) D ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)),
      zPolyIsNormal P ∧ hs.length = P.length ∧ P.length ≤ alloc ∧ alloc < 2 ^ 58 ∧
      hs.length + tail.length = alloc ∧ BigIntListDenotes st hs P ∧
      (∀ k, D k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨hnorm, hraw⟩, hdom⟩, hR⟩
  have hmRaw : (WithDom (FmpzPolyRawAtCap st p P alloc) D ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hraw, hdom⟩, hR⟩
  obtain ⟨cPtr, hs, tail, hlen, hsum, hlt, hden, hd', hmem⟩ :=
    fmpzPolyRawAtCap_withDom_unpack hmRaw
  exact ⟨cPtr, hs, tail, hnorm, hlen, by omega, hlt, hsum, hden, hd', hmem⟩

theorem cell64_ne_of_sep {p1 p2 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  rcases sep_iff.mp (by framecalc using h : (cell64 p1 v1 ⋆ (cell64 p1 v2 ⋆ R)) m) with
    ⟨m1, m2, _, hd, h1, h2⟩
  rcases sep_iff.mp h2 with ⟨m2a, m2b, hu2, _, h2a, _⟩
  have hmem1 : p1 ∈ m1 :=
    (region_to_memDom (by decide) (cell64_to_region h1) p1).mpr (by simp [inRange])
  have hmem2a : p1 ∈ m2a :=
    (region_to_memDom (by decide) (cell64_to_region h2a) p1).mpr (by simp [inRange])
  have hmem2 : p1 ∈ m2 := hu2 ▸ (Std.ExtHashMap.mem_union_iff.mpr (Or.inl hmem2a))
  have hcontra : p1 ∈ m1.inter m2 := Std.ExtHashMap.mem_inter_iff.mpr ⟨hmem1, hmem2⟩
  rw [hd] at hcontra; simp at hcontra

theorem slotCap_ne_of_sep {p1 p2 : BitVec 64} {a1 a2 : Nat} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (WithDom (FmpzPolySlotCap p1 a1) d1 ⋆ WithDom (FmpzPolySlotCap p2 a2) d2 ⋆ R) m) :
    p1 ≠ p2 := by
  obtain ⟨c1, _, _, _, _, _, _, h1⟩ := fmpzPolySlotCap_withDom_unpack
    (by framecalc using h : (WithDom (FmpzPolySlotCap p1 a1) d1 ⋆ _) m)
  obtain ⟨c2, _, _, _, _, _, _, h2⟩ := fmpzPolySlotCap_withDom_unpack
    (by framecalc using h1 : (WithDom (FmpzPolySlotCap p2 a2) d2 ⋆ _) m)
  exact cell64_ne_of_sep (m := m) (by framecalc using h2)

private theorem list_take_set_of_lt {α : Type} {l : List α} {n i : Nat} {v : α} (hi : i < n) :
    (l.set i v).take n = (l.take n).set i v := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  by_cases hke : k = i
  · subst hke; simp
  · simp [List.getElem_set_ne (Ne.symm hke)]

/-! ## 3. Miller-Pattern Sub-Phase `Expr` Builders & WP Helpers for `gcd_modular` -/

end

@[expose] public section

/-- C0 loop `i = 0; while (i < glen) { up[i] = (up[i] * glcP) % p; i++; }` followed by
`onDone p`. -/
abbrev gcdModScaleUpExpr (up glen glcP p : BitVec 64)
    (onDone : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun pi =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var pi.1, Arg.var glen, ()) } fun p1 =>
    .jnz (Arg.var p1.1)
      (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pi.1, Arg.imm 8, ()) }
        fun p2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var up, Arg.var p2.1, ()) }
        fun p3 =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pi.1, Arg.imm 8, ()) }
        fun p4 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var up, Arg.var p4.1, ()) }
        fun p5 =>
       .load i64 (Arg.var p5.1) fun ld =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld, Arg.var glcP, ()) }
        fun p6 =>
       .let_ { sig := [i64, i64], code := OpCode.urem 64, args := (Arg.var p6.1, Arg.var p, ()) }
        fun p7 =>
       .store (Arg.var p7.1) (Arg.var p3.1)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pi.1, Arg.imm 1, ()) } fun pN =>
          .jump Js.1 (Arg.var pN.1, ())))
      (onDone pi)) .nil) fun Js => .jump Js.1 (Arg.imm 0, ())

/-- C0 CRT-init block: lifts `up[0..glen)` symmetrically into `crt[0..glen)` via `bi_from_i64`,
jumping to `jExit` on OOM or `jNext` on success. -/
abbrev gcdModCrtInitExpr (pool up crt glen p pBi primes1 : BitVec 64)
    (jExit : Cont [i64, i64, i64, i64, i64]) (jNext : Cont [i64, i64, i64, i64]) :
    Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.lshr i64, args := (Arg.var p, Arg.imm 1, ()) }
    fun ph =>
  .group (sig := [[i64, i64]]) (fun _ => .cons (fun pr =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var pr.2.1, Arg.imm 0, ()) } fun p0 =>
    .jnz (Arg.var p0.1)
      (.jump jExit (Arg.var pBi, Arg.var glen, Arg.var p, Arg.var primes1, Arg.imm 0, ()))
      (.jump jNext (Arg.var pBi, Arg.var glen, Arg.imm 0, Arg.var pr.1, ()))) .nil) fun jAfter =>
  .group (sig := [[i64]]) (fun jLoop => .cons (fun pi =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var pi.1, Arg.var glen, ()) } fun plt =>
    .jnz (Arg.var plt.1)
      (.group (sig := [[i64]]) (fun _ => .cons (fun psv =>
        .call (as := [i64, i64]) (bs := [i64]) "bi_from_i64"
          (Arg.var pool, Arg.var psv.1, ()) fun pbi =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var pbi.1, Arg.imm 0, ()) } fun poom =>
        .jnz (Arg.var poom.1)
          (.jump jAfter.1 (Arg.var pi.1, Arg.imm 0, ()))
          (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var pi.1, Arg.imm 8, ()) } fun p1 =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var crt, Arg.var p1.1, ()) } fun p2 =>
           .store (Arg.var (t := i64) pbi.1) (Arg.var p2.1)
             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pi.1, Arg.imm 1, ()) } fun pN =>
              .jump jLoop.1 (Arg.var pN.1, ())))) .nil) fun jSv =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pi.1, Arg.imm 8, ()) }
        fun p1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var up, Arg.var p1.1, ()) }
        fun p2 =>
       .load i64 (Arg.var p2.1) fun ld =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
               args := (Arg.var ld, Arg.var ph.1, ()) } fun pgt =>
       .jnz (Arg.var pgt.1)
         (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var pi.1, Arg.imm 8, ()) } fun q1 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var up, Arg.var q1.1, ()) } fun q2 =>
          .load i64 (Arg.var q2.1) fun ld2 =>
          .let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var ld2, Arg.var p, ()) } fun q3 =>
          .jump jSv.1 (Arg.var q3.1, ()))
         (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var pi.1, Arg.imm 8, ()) } fun q1 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var up, Arg.var q1.1, ()) } fun q2 =>
          .load i64 (Arg.var q2.1) fun ld2 =>
          .jump jSv.1 (Arg.var ld2, ())))
      (.jump jAfter.1 (Arg.var pi.1, Arg.imm 1, ()))) .nil) fun jLoop =>
    .jump jLoop.1 (Arg.imm 0, ())

/-- C0 loop checking `crt[i] % p == up[i]` for `i < crtLen`, passing `(i, same, chkOk)` to
`onDone`. -/
abbrev gcdModCheckSameExpr (pool remSlot up crt crtLen p pBi : BitVec 64)
    (onDone : Tup Val [i64, i64, i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun _ => .cons onDone .nil) fun jAfter =>
  .group (sig := [[i64, i64]]) (fun jLoop => .cons (fun ps =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var ps.1, Arg.var crtLen, ()) } fun plt =>
    .jnz (Arg.var plt.1)
      (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ps.1, Arg.imm 8, ()) }
        fun p1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var crt, Arg.var p1.1, ()) }
        fun p2 =>
       .load i64 (Arg.var p2.1) fun ldC =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_bi_mod_p"
         (Arg.var pool, Arg.var remSlot, Arg.var ldC, Arg.var p, Arg.var pBi, ()) fun pcm =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var pcm.1, Arg.var p, ()) } fun poom =>
       .jnz (Arg.var poom.1)
         (.jump jAfter.1 (Arg.var ps.1, Arg.var ps.2.1, Arg.imm 0, ()))
         (.group (sig := [[i64]]) (fun _ => .cons (fun psame =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ps.1, Arg.imm 1, ()) } fun pN =>
           .jump jLoop.1 (Arg.var pN.1, Arg.var psame.1, ())) .nil) fun jSame =>
          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var ps.1, Arg.imm 8, ()) } fun p3 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var up, Arg.var p3.1, ()) } fun p4 =>
          .load i64 (Arg.var p4.1) fun ldU =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var pcm.1, Arg.var ldU, ()) } fun pne =>
          .jnz (Arg.var pne.1)
            (.jump jSame.1 (Arg.imm 0, ()))
            (.jump jSame.1 (Arg.var ps.2.1, ()))))
      (.jump jAfter.1 (Arg.var ps.1, Arg.var ps.2.1, Arg.imm 1, ()))) .nil) fun jLoop =>
    .jump jLoop.1 (Arg.imm 0, Arg.imm 1, ())

/-- C0 check-the-witness branch (`if (same != 0)`) of `fmpz_poly_gcd_modular`:
copies `crt -> cand`, normalises, tests `cand->len == crtLen ∧ prim ∧ divexact(u, cand) ∧
divexact(v, cand)`, copies `cand -> out` & jumps to `jExit` (`done = 1`), or multiplies `modM`
by `pBi` and jumps to `jExit` (OOM) or `jNext`. -/
abbrev gcdModVerifyCandExpr (ctx pool out u v crt cand qchk modM crtLen p pBi primes1 : BitVec 64)
    (jExit : Cont [i64, i64, i64, i64, i64]) (jNext : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun jCp1 => .cons (fun pi =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var pi.1, Arg.var crtLen, ()) } fun plt =>
    .jnz (Arg.var plt.1)
      (.load i64 (Arg.var cand) fun ldC =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pi.1, Arg.imm 8, ()) }
        fun p1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ldC, Arg.var p1.1, ()) }
        fun p2 =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pi.1, Arg.imm 8, ()) }
        fun p3 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var crt, Arg.var p3.1, ()) }
        fun p4 =>
       .load i64 (Arg.var p4.1) fun ldV =>
       .store (Arg.var ldV) (Arg.var p2.1)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pi.1, Arg.imm 1, ()) } fun pN =>
          .jump jCp1.1 (Arg.var pN.1, ())))
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cand, Arg.imm 8, ()) }
        fun plen =>
       .store (Arg.var (t := i64) crtLen) (Arg.var plen.1)
         (.call (as := [i64]) (bs := []) "fmpz_poly_normalise" (Arg.var cand, ()) fun _ =>
          .group (sig := [[]]) (fun _ => .cons (fun _ =>
            .call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
              (Arg.var pool, Arg.var modM, Arg.var pBi, ()) fun pm =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var pm.1, Arg.imm 0, ()) } fun poom =>
            .jnz (Arg.var poom.1)
              (.jump jExit (Arg.var pm.1, Arg.var crtLen, Arg.var p, Arg.var primes1,
                Arg.imm 0, ()))
              (.jump jNext (Arg.var pm.1, Arg.imm 0, Arg.var pi.1, ()))) .nil) fun jFail =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var cand, Arg.imm 8, ()) } fun pl2 =>
          .load i64 (Arg.var pl2.1) fun ldL =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var ldL, Arg.var crtLen, ()) } fun peq =>
          .jnz (Arg.var peq.1)
            (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
               (Arg.var ctx, Arg.var cand, Arg.var cand, ()) fun r1 =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                     args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
             .jnz (Arg.var b1.1)
               (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
                  (Arg.var ctx, Arg.var qchk, Arg.var u, Arg.var cand, ()) fun r2 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                        args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
                .jnz (Arg.var b2.1)
                  (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
                     (Arg.var ctx, Arg.var qchk, Arg.var v, Arg.var cand, ()) fun r3 =>
                   .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                           args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
                   .jnz (Arg.var b3.1)
                     (.group (sig := [[i64]]) (fun jCp2 => .cons (fun pj =>
                       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                               args := (Arg.var pj.1, Arg.var crtLen, ()) } fun plt2 =>
                       .jnz (Arg.var plt2.1)
                         (.load i64 (Arg.var out) fun ldO =>
                          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var pj.1, Arg.imm 8, ()) } fun q1 =>
                          .let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var ldO, Arg.var q1.1, ()) } fun q2 =>
                          .load i64 (Arg.var cand) fun ldC2 =>
                          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var pj.1, Arg.imm 8, ()) } fun q3 =>
                          .let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var ldC2, Arg.var q3.1, ()) } fun q4 =>
                          .load i64 (Arg.var q4.1) fun ldV2 =>
                          .store (Arg.var ldV2) (Arg.var q2.1)
                            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var pj.1, Arg.imm 1, ()) } fun qN =>
                             .jump jCp2.1 (Arg.var qN.1, ())))
                         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var out, Arg.imm 8, ()) } fun qo =>
                          .store (Arg.var (t := i64) crtLen) (Arg.var qo.1)
                            (.jump jExit (Arg.var modM, Arg.var crtLen, Arg.var p,
                              Arg.var primes1, Arg.imm 1, ())))) .nil) fun jCp2 =>
                      .jump jCp2.1 (Arg.imm 0, ()))
                     (.jump jFail.1 ()))
                  (.jump jFail.1 ()))
               (.jump jFail.1 ()))
            (.jump jFail.1 ())))) .nil) fun jCp1 => .jump jCp1.1 (Arg.imm 0, ())

/-- C0 Garner CRT-update branch (`else` of `if (same != 0)`) of `fmpz_poly_gcd_modular`:
pure memory-safety / `BigIntListDenotes` preservation, jumping to `jExit` (OOM) or `jNext`. -/
abbrev gcdModCrtUpdateExpr (pool remSlot up crt modM crtLen p pBi primes1 : BitVec 64)
    (jExit : Cont [i64, i64, i64, i64, i64]) (jNext : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_bi_mod_p"
    (Arg.var pool, Arg.var remSlot, Arg.var modM, Arg.var p, Arg.var pBi, ()) fun pmp =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var pmp.1, Arg.var p, ()) } fun pe1 =>
  .jnz (Arg.var pe1.1)
    (.jump jExit (Arg.var modM, Arg.var crtLen, Arg.var p, Arg.var primes1, Arg.imm 0, ()))
    (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
              args := (Arg.var pmp.1, Arg.imm 0, ()) } fun pe2 =>
     .jnz (Arg.var pe2.1)
       (.jump jExit (Arg.var modM, Arg.var crtLen, Arg.var p, Arg.var primes1, Arg.imm 0, ()))
       (.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p, Arg.imm 2, ()) }
         fun p2 =>
        .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_nmod_pow"
          (Arg.var pmp.1, Arg.var p2.1, Arg.var p, ()) fun pminv =>
        .let_ { sig := [i64, i64], code := OpCode.lshr i64, args := (Arg.var p, Arg.imm 1, ()) }
         fun ph =>
        .group (sig := [[i64, i64]]) (fun _ => .cons (fun pr =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var pr.2.1, Arg.imm 0, ()) } fun p0 =>
          .jnz (Arg.var p0.1)
            (.jump jExit (Arg.var modM, Arg.var crtLen, Arg.var p, Arg.var primes1, Arg.imm 0, ()))
            (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
               (Arg.var pool, Arg.var modM, Arg.var pBi, ()) fun pm =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var pm.1, Arg.imm 0, ()) } fun poom =>
             .jnz (Arg.var poom.1)
               (.jump jExit (Arg.var pm.1, Arg.var crtLen, Arg.var p, Arg.var primes1,
                 Arg.imm 0, ()))
               (.jump jNext (Arg.var pm.1, Arg.imm 0, Arg.var pr.1, ())))) .nil) fun jAfter =>
        .group (sig := [[i64]]) (fun jLoop => .cons (fun pi =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var pi.1, Arg.var crtLen, ()) } fun plt =>
          .jnz (Arg.var plt.1)
            (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var pi.1, Arg.imm 8, ()) } fun q1 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var crt, Arg.var q1.1, ()) } fun q2 =>
             .load i64 (Arg.var q2.1) fun ldC =>
             .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_bi_mod_p"
               (Arg.var pool, Arg.var remSlot, Arg.var ldC, Arg.var p, Arg.var pBi, ()) fun pcm =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var pcm.1, Arg.var p, ()) } fun poom =>
             .jnz (Arg.var poom.1)
               (.jump jAfter.1 (Arg.var pi.1, Arg.imm 0, ()))
               (.group (sig := [[i64]]) (fun _ => .cons (fun pdiff =>
                 .let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var pdiff.1, Arg.var pminv.1, ()) } fun pt1 =>
                 .let_ { sig := [i64, i64], code := OpCode.urem 64,
                         args := (Arg.var pt1.1, Arg.var p, ()) } fun pt =>
                 .group (sig := [[i64]]) (fun _ => .cons (fun _ =>
                   .let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pi.1, Arg.imm 1, ()) } fun pN =>
                   .jump jLoop.1 (Arg.var pN.1, ())) .nil) fun jStep =>
                 .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                         args := (Arg.var pt.1, Arg.imm 0, ()) } fun pnz =>
                 .jnz (Arg.var pnz.1)
                   (.group (sig := [[i64]]) (fun _ => .cons (fun pts =>
                     .call (as := [i64, i64]) (bs := [i64]) "bi_from_i64"
                       (Arg.var pool, Arg.var pts.1, ()) fun ptb =>
                     .group (sig := [[i64]]) (fun _ => .cons (fun padd =>
                       .group (sig := [[i64]]) (fun _ => .cons (fun pnxt =>
                         .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                 args := (Arg.var pnxt.1, Arg.imm 0, ()) } fun po =>
                         .jnz (Arg.var po.1)
                           (.jump jAfter.1 (Arg.var pi.1, Arg.imm 0, ()))
                           (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var pi.1, Arg.imm 8, ()) } fun s1 =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var crt, Arg.var s1.1, ()) } fun s2 =>
                            .store (Arg.var (t := i64) pnxt.1) (Arg.var s2.1)
                              (.jump jStep.1 (Arg.imm 1, ())))) .nil) fun jNxt =>
                       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                               args := (Arg.var padd.1, Arg.imm 0, ()) } fun pa0 =>
                       .jnz (Arg.var pa0.1) (.jump jNxt.1 (Arg.imm 0, ()))
                         (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var pi.1, Arg.imm 8, ()) } fun r1 =>
                          .let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var crt, Arg.var r1.1, ()) } fun r2 =>
                          .load i64 (Arg.var r2.1) fun ldC2 =>
                          .call (as := [i64, i64, i64]) (bs := [i64]) "bi_add"
                            (Arg.var pool, Arg.var ldC2, Arg.var padd.1, ()) fun psum =>
                          .jump jNxt.1 (Arg.var psum.1, ()))) .nil) fun jAdd =>
                     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                             args := (Arg.var ptb.1, Arg.imm 0, ()) } fun pb0 =>
                     .jnz (Arg.var pb0.1) (.jump jAdd.1 (Arg.imm 0, ()))
                       (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                          (Arg.var pool, Arg.var ptb.1, Arg.var modM, ()) fun pmul =>
                        .jump jAdd.1 (Arg.var pmul.1, ()))) .nil) fun jTs =>
                    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                            args := (Arg.var pt.1, Arg.var ph.1, ()) } fun pgt =>
                    .jnz (Arg.var pgt.1)
                      (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                               args := (Arg.var pt.1, Arg.var p, ()) } fun ps =>
                       .jump jTs.1 (Arg.var ps.1, ()))
                      (.jump jTs.1 (Arg.var pt.1, ())))
                   (.jump jStep.1 (Arg.imm 1, ()))) .nil) fun jDiff =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var pi.1, Arg.imm 8, ()) } fun d1 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var up, Arg.var d1.1, ()) } fun d2 =>
                .load i64 (Arg.var d2.1) fun ldU =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                        args := (Arg.var ldU, Arg.var pcm.1, ()) } fun pge =>
                .jnz (Arg.var pge.1)
                  (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var pi.1, Arg.imm 8, ()) } fun u1 =>
                   .let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var up, Arg.var u1.1, ()) } fun u2 =>
                   .load i64 (Arg.var u2.1) fun ldU2 =>
                   .let_ { sig := [i64, i64], code := OpCode.sub i64,
                           args := (Arg.var ldU2, Arg.var pcm.1, ()) } fun u3 =>
                   .jump jDiff.1 (Arg.var u3.1, ()))
                  (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var pi.1, Arg.imm 8, ()) } fun u1 =>
                   .let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var up, Arg.var u1.1, ()) } fun u2 =>
                   .load i64 (Arg.var u2.1) fun ldU2 =>
                   .let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ldU2, Arg.var p, ()) } fun u3 =>
                   .let_ { sig := [i64, i64], code := OpCode.sub i64,
                           args := (Arg.var u3.1, Arg.var pcm.1, ()) } fun u4 =>
                   .jump jDiff.1 (Arg.var u4.1, ()))))
            (.jump jAfter.1 (Arg.var pi.1, Arg.imm 1, ()))) .nil) fun jLoop =>
          .jump jLoop.1 (Arg.imm 0, ())))

end

public section

theorem gcd_mod_scale_up_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {up glen glcP p : BitVec 64} {upWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {onDone : Tup Val [i64] → Expr Val Cont [i64]}
    (hpNz : p ≠ 0#64) (hglenLe : glen.toNat ≤ upWs.length)
    (hm : (array64 up upWs ⋆ R) m)
    (hCont : ∀ (i : BitVec 64) (upWs' : List (BitVec 64)) (m' : Mem 64),
      upWs'.length = upWs.length → (array64 up upWs' ⋆ R) m' → wp Γ Q X (onDone (i, ())) m') :
    wp Γ Q X (gcdModScaleUpExpr up glen glcP p onDone) m := by
  unfold gcdModScaleUpExpr
  refine wp_loop_vars1 (fun i => glen.toNat - i.toNat)
    (fun i ml => ∃ ws : List (BitVec 64), i.toNat ≤ glen.toNat ∧ ws.length = upWs.length ∧
      (array64 up ws ⋆ R) ml) ?_ ?_
  · rintro _ i ml hBack ⟨ws, hile, hlen, hml⟩; dsimp only [Blocks.get_here]
    fbranch hilt hige
    · have hld : loadVal ml i64 (up + i * 8#64) = some (ws[i.toNat]'(by omega)) :=
        array64_load_idx (by omega) hml
      refine ⟨ws[i.toNat]'(by omega), hld, ?_⟩; wp_unfold
      refine wp_urem_of hpNz ?_
      obtain ⟨hst, hm2⟩ := array64_store_idx (i := i) (v := (ws[i.toNat]'(by omega) * glcP) % p)
        (by omega) hml
      have hi1 := bv64_add1_nat hilt (by omega)
      refine ⟨hst, ?_⟩; dsimp only [Arg.val, lift2]
      exact hBack (i + 1#64) _ (by omega) ⟨ws.set i.toNat _, by omega, by simp [hlen], hm2⟩
    · exact hCont i ws ml hlen hml
  · intro J hJ; wp_unfold; exact hJ 0#64 m ⟨upWs, Nat.zero_le _, rfl, hm⟩

theorem gcd_mod_crt_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    {pool up crt glen p pBi primes1 : BitVec 64} {st0 : PoolState}
    {upWs crtWs : List (BitVec 64)} {P : PoolState → Mem 64 → Prop} {m0 : Mem 64}
    {jExit : Cont [i64, i64, i64, i64, i64]} {jNext : Cont [i64, i64, i64, i64]}
    (hwf0 : st0.Wf) (hglenUp : glen.toNat ≤ upWs.length) (hglenCrt : glen.toNat ≤ crtWs.length)
    (hPmono : ∀ {s1 s2 m}, s1.Extends s2 → P s1 m → P s2 m)
    (hm0 : (BiPool.At pool st0 ⋆ array64 up upWs ⋆ array64 crt crtWs ⋆ P st0) m0)
    (hExit : ∀ (stF : PoolState) (crtWsF : List (BitVec 64)) (mF : Mem 64),
      stF.Wf → st0.Extends stF → crtWsF.length = crtWs.length →
      (BiPool.At pool stF ⋆ array64 up upWs ⋆ array64 crt crtWsF ⋆ P stF) mF →
      jExit (pBi, glen, p, primes1, 0#64, ()) mF)
    (hNext : ∀ (iF : BitVec 64) (stF : PoolState) (crtWsF : List (BitVec 64)) (crtZs : List Int)
      (mF : Mem 64), stF.Wf → st0.Extends stF → crtWsF.length = crtWs.length →
      crtZs.length = glen.toNat → BigIntListDenotes stF (crtWsF.take glen.toNat) crtZs →
      (BiPool.At pool stF ⋆ array64 up upWs ⋆ array64 crt crtWsF ⋆ P stF) mF →
      jNext (pBi, glen, 0#64, iF, ()) mF) :
    wp Γ Q X (gcdModCrtInitExpr pool up crt glen p pBi primes1 jExit jNext) m0 := by
  unfold gcdModCrtInitExpr; wp_unfold
  refine wp_join_vars2 (t1 := i64) (t2 := i64)
    (fun iF okF mF => ∃ (stF : PoolState) (crtWsF : List (BitVec 64)),
      stF.Wf ∧ st0.Extends stF ∧ crtWsF.length = crtWs.length ∧
      (okF ≠ 0#64 → ∃ crtZs : List Int, crtZs.length = glen.toNat ∧
        BigIntListDenotes stF (crtWsF.take glen.toNat) crtZs) ∧
      (BiPool.At pool stF ⋆ array64 up upWs ⋆ array64 crt crtWsF ⋆ P stF) mF) ?_ ?_
  · rintro _ iF okF mF ⟨stF, crtWsF, hwfF, hExtF, hlenF, hokF, hmF⟩
    dsimp only [Blocks.get_here]
    fbranch h0 hnz
    · exact hExit stF crtWsF mF hwfF hExtF hlenF hmF
    · obtain ⟨crtZs, hzLen, hden⟩ := hokF hnz
      exact hNext iF stF crtWsF crtZs mF hwfF hExtF hlenF hzLen hden hmF
  · intro jAfter hjAfter
    refine wp_loop_vars1 (fun i => glen.toNat - i.toNat)
      (fun i ml => ∃ (stl : PoolState) (cWs : List (BitVec 64)) (cZs : List Int),
        stl.Wf ∧ st0.Extends stl ∧ i.toNat ≤ glen.toNat ∧ cWs.length = crtWs.length ∧
        cZs.length = i.toNat ∧ BigIntListDenotes stl (cWs.take i.toNat) cZs ∧
        (BiPool.At pool stl ⋆ array64 up upWs ⋆ array64 crt cWs ⋆ P stl) ml) ?_ ?_
    · rintro _ i ml hBack ⟨stl, cWs, cZs, hwfL, hExtL, hile, hlen, hzLen, hden, hml⟩
      dsimp only [Blocks.get_here]
      fbranch hilt hige
      · refine wp_join_vars1 (t1 := i64) (fun sv ms => ms = ml) ?_ ?_
        · rintro _ sv ms rfl; dsimp only [Blocks.get_here]
          refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, array64 up upWs ⋆ array64 crt cWs ⋆ P stl, hwfL,
            by framecalc using hml, ?_⟩
          dsimp only; intro h stN mN hwfN hExtLN hRes hmN
          have hExt0N := PoolState.Extends.trans hExtL hExtLN
          have hmN' := sep_mono (P' := P stN) (fun _ => hPmono hExtLN)
            (by framecalc using hmN : (P stl ⋆ _) mN)
          fbranch h0 hnz
          · exact hjAfter i 0#64 mN ⟨stN, cWs, hwfN, hExt0N, hlen, fun hc => absurd rfl hc,
              by framecalc using hmN'⟩
          · have hDen : BigInt.Denotes stN h sv.toInt := by
              rcases hRes with h0 | hd
              · exact absurd h0 hnz
              · exact hd
            obtain ⟨hst, hm2⟩ := array64_store_idx (i := i) (v := h) (by omega)
              (by framecalc using hmN' :
                (array64 crt cWs ⋆ (BiPool.At pool stN ⋆ array64 up upWs ⋆ P stN)) mN)
            have hi1 := bv64_add1_nat hilt (by omega)
            refine ⟨hst, ?_⟩; dsimp only [Arg.val, lift2]
            refine hBack (i + 1#64) _ (by omega) ⟨stN, cWs.set i.toNat h, cZs ++ [sv.toInt],
              hwfN, hExt0N, by omega, by simp [hlen], by simp [hzLen, hi1], ?_,
              by framecalc using hm2⟩
            rw [hi1, list_take_set_prefix (by omega)]
            exact BigIntListDenotes.append (BigIntListDenotes.mono hExtLN hden) ⟨hDen, trivial⟩
        · intro jSv hjSv; wp_unfold
          have hld : loadVal ml i64 (up + i * 8#64) = some (upWs[i.toNat]'(by omega)) :=
            array64_load_idx (by omega) (by framecalc using hml)
          refine ⟨upWs[i.toNat]'(by omega), hld, ?_⟩
          fbranch hgt hle
          · exact ⟨upWs[i.toNat]'(by omega), hld, hjSv _ ml rfl⟩
          · exact ⟨upWs[i.toNat]'(by omega), hld, hjSv _ ml rfl⟩
      · have hiEq : i.toNat = glen.toNat := by omega
        rw [hiEq] at hzLen hden
        exact hjAfter i 1#64 ml ⟨stl, cWs, hwfL, hExtL, hlen, fun _ => ⟨cZs, hzLen, hden⟩, hml⟩
    · intro jL hjL; wp_unfold
      exact hjL 0#64 m0 ⟨st0, crtWs, [], hwf0, PoolState.Extends.refl st0, Nat.zero_le _, rfl, rfl,
        by simp [BigIntListDenotes], hm0⟩

theorem gcd_mod_check_same_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hModP : Γ.Has "fmpz_poly_bi_mod_p" fmpzPolyBiModPSpec)
    {pool remSlot up crt crtLen p pBi remV0 : BitVec 64} {st0 : PoolState}
    {upWs crtWs : List (BitVec 64)} {crtZs : List Int} {P : PoolState → Mem 64 → Prop}
    {m0 : Mem 64} {onDone : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hremNe : remSlot ≠ 0#64) (hp1 : 1 < p.toNat) (hp31 : p.toNat < 2 ^ 31)
    (hpBi : BigInt.Denotes st0 pBi (p.toNat : Int))
    (hclUp : crtLen.toNat ≤ upWs.length) (hclCrt : crtLen.toNat ≤ crtWs.length)
    (hzLen : crtZs.length = crtLen.toNat)
    (hden : BigIntListDenotes st0 (crtWs.take crtLen.toNat) crtZs)
    (hPmono : ∀ {s1 s2 m}, s1.Extends s2 → P s1 m → P s2 m)
    (hm0 : (BiPool.At pool st0 ⋆ cell64 remSlot remV0 ⋆ array64 up upWs ⋆ array64 crt crtWs ⋆
      P st0) m0)
    (hCont : ∀ (iF sameF okF remVF : BitVec 64) (stF : PoolState) (mF : Mem 64),
      stF.Wf → st0.Extends stF →
      (BiPool.At pool stF ⋆ cell64 remSlot remVF ⋆ array64 up upWs ⋆ array64 crt crtWs ⋆ P stF) mF →
      wp Γ Q X (onDone (iF, sameF, okF, ())) mF) :
    wp Γ Q X (gcdModCheckSameExpr pool remSlot up crt crtLen p pBi onDone) m0 := by
  unfold gcdModCheckSameExpr
  refine wp_join_vars3 (t1 := i64) (t2 := i64) (t3 := i64)
    (fun iF sameF okF mF => ∃ (stF : PoolState) (remVF : BitVec 64), stF.Wf ∧ st0.Extends stF ∧
      (BiPool.At pool stF ⋆ cell64 remSlot remVF ⋆ array64 up upWs ⋆ array64 crt crtWs ⋆ P stF) mF)
    ?_ ?_
  · rintro _ iF sameF okF mF ⟨stF, remVF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]
    exact hCont iF sameF okF remVF stF mF hwfF hExtF hmF
  · intro jAfter hjAfter
    refine wp_loop_vars2 (t1 := i64) (t2 := i64) (fun i _ => crtLen.toNat - i.toNat)
      (fun i _ ml => ∃ (stl : PoolState) (remVL : BitVec 64), stl.Wf ∧ st0.Extends stl ∧
        i.toNat ≤ crtLen.toNat ∧
        (BiPool.At pool stl ⋆ cell64 remSlot remVL ⋆ array64 up upWs ⋆ array64 crt crtWs ⋆
         P stl) ml) ?_ ?_
    · rintro _ i same ml hBack ⟨stl, remVL, hwfL, hExtL, hile, hml⟩; dsimp only [Blocks.get_here]
      fbranch hilt hige
      · have hldC : loadVal ml i64 (crt + i * 8#64) = some (crtWs[i.toNat]'(by omega)) :=
          array64_load_idx (by omega) (by framecalc using hml)
        have hdC : BigInt.Denotes stl (crtWs[i.toNat]'(by omega)) (crtZs[i.toNat]'(by omega)) := by
          have h1 := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hden) i.toNat
            (by simp; omega) (by omega)
          simpa [List.getElem_take] using h1
        refine ⟨crtWs[i.toNat]'(by omega), hldC, ?_⟩
        refine wp_call_spec hModP ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, crtZs[i.toNat]'(by omega), remVL, array64 up upWs ⋆ array64 crt crtWs ⋆ P stl,
          hwfL, hremNe, hp1, hp31, hdC, BigInt.Denotes.mono hExtL hpBi, by framecalc using hml, ?_⟩
        dsimp only; intro cm remN stN mN hwfN hExtLN _ hmN
        have hExt0N := PoolState.Extends.trans hExtL hExtLN
        have hmN' := sep_mono (P' := P stN) (fun _ => hPmono hExtLN)
          (by framecalc using hmN : (P stl ⋆ _) mN)
        fbranch hoom hok
        · exact hjAfter i same 0#64 mN ⟨stN, remN, hwfN, hExt0N, by framecalc using hmN'⟩
        · have hi1 := bv64_add1_nat hilt (by omega)
          refine wp_join_vars1 (t1 := i64) (fun _ ms => mN = ms) ?_ ?_
          · rintro _ sameN ms rfl; dsimp only [Blocks.get_here]; wp_unfold
            exact hBack (i + 1#64) sameN mN (by omega)
              ⟨stN, remN, hwfN, hExt0N, by omega, by framecalc using hmN'⟩
          · intro jSame hjSame; wp_unfold
            have hldU : loadVal mN i64 (up + i * 8#64) = some (upWs[i.toNat]'(by omega)) :=
              array64_load_idx (by omega) (by framecalc using hmN')
            refine ⟨upWs[i.toNat]'(by omega), hldU, ?_⟩
            fbranch hne heq
            · exact hjSame 0#64 mN rfl
            · exact hjSame same mN rfl
      · exact hjAfter i same 1#64 ml ⟨stl, remVL, hwfL, hExtL, hml⟩
    · intro jL hjL; wp_unfold
      exact hjL 0#64 1#64 m0 ⟨st0, remV0, hwf0, PoolState.Extends.refl st0, Nat.zero_le _, hm0⟩

set_option maxHeartbeats 600000 in
theorem gcd_mod_verify_cand_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    {ctx pool arena out u v crt cand qchk modM crtLen p pBi primes1 : BitVec 64}
    {st0 : PoolState} {arF : ArenaState} {U V : FmpzPoly} {modZ : Int}
    {cap allocU allocV : Nat} {dOut dU dV dCand dQchk : BitVec 64 → Prop}
    {crtWs : List (BitVec 64)} {crtZs : List Int} {R : Mem 64 → Prop} {m0 : Mem 64}
    {jExit : Cont [i64, i64, i64, i64, i64]} {jNext : Cont [i64, i64, i64]}
    (hwf0 : st0.Wf) (harF : arF.Wf) (hPrimU : zPolyIsPrimitive U) (hPrimV : zPolyIsPrimitive V)
    (hUVge : V.length ≤ U.length) (hcapGeV : V.length ≤ cap)
    (hclPos : 1 ≤ crtLen.toNat) (hclLeV : crtLen.toNat ≤ V.length)
    (hclCrt : crtLen.toNat ≤ crtWs.length)
    (hcrtLt : crtWs.length < 2 ^ 58) (hzLen : crtZs.length = crtLen.toNat)
    (hdenCrt : BigIntListDenotes st0 (crtWs.take crtLen.toNat) crtZs)
    (hmodM : BigInt.Denotes st0 modM modZ) (hpBi : BigInt.Denotes st0 pBi (p.toNat : Int))
    (hbound : ∀ D : FmpzPoly, zPolyIsNormal D → zPolyDivides D U → zPolyDivides D V →
      D.length ≤ crtLen.toNat)
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
      WithDom (FmpzPolyAtCap st0 u U allocU) dU ⋆ WithDom (FmpzPolyAtCap st0 v V allocV) dV ⋆
      WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
      WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R) m0)
    (hExitDone : ∀ (stF : PoolState) (G : FmpzPoly) (mF : Mem 64),
      stF.Wf → st0.Extends stF → zPolyIsGcd G U V → G.length ≤ V.length →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆ WithDom (FmpzPolyAtCap stF out G cap) dOut ⋆
       WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆
       WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
       WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R) mF →
      jExit (modM, crtLen, p, primes1, 1#64, ()) mF)
    (hExitOom : ∀ (modM' : BitVec 64) (stF : PoolState) (mF : Mem 64),
      stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
       WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆
       WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
       WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R) mF →
      jExit (modM', crtLen, p, primes1, 0#64, ()) mF)
    (hNext : ∀ (modM' iF : BitVec 64) (modZ' : Int) (stF : PoolState) (mF : Mem 64),
      stF.Wf → st0.Extends stF → BigInt.Denotes stF modM' modZ' →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
       WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆
       WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
       WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R) mF →
      jNext (modM', 0#64, iF, ()) mF) :
    wp Γ Q X (gcdModVerifyCandExpr ctx pool out u v crt cand qchk modM crtLen p pBi primes1
      jExit jNext) m0 := by
  obtain ⟨cCand, nCand, wsCand, _, hwsCandLen, hltCand, hdCand, hflatCand⟩ :=
    fmpzPolySlotCap_withDom_unpack (by framecalc using hm0 :
      (WithDom (FmpzPolySlotCap cand V.length) dCand ⋆ _) m0)
  unfold gcdModVerifyCandExpr
  refine wp_loop_vars1 (fun i => crtLen.toNat - i.toNat)
    (fun i ml => ∃ wsC : List (BitVec 64), i.toNat ≤ crtLen.toNat ∧ wsC.length = V.length ∧
      wsC.take i.toNat = crtWs.take i.toNat ∧
      (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
       WithDom (FmpzPolyAtCap st0 u U allocU) dU ⋆ WithDom (FmpzPolyAtCap st0 v V allocV) dV ⋆
       cell64 cand cCand ⋆ cell64 (cand + 8#64) (BitVec.ofNat 64 nCand) ⋆
       cell64 (cand + 16#64) (BitVec.ofNat 64 V.length) ⋆ array64 cCand wsC ⋆
       WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R) ml) ?_ ?_
  · rintro _ i ml hBack1 ⟨wsC, hile, hlenC, htkC, hml⟩; dsimp only [Blocks.get_here]
    fbranch hilt hige
    · have hldC : loadVal ml i64 cand = some cCand := loadVal_cell64 (by framecalc using hml)
      have hldV : loadVal ml i64 (crt + i * 8#64) = some (crtWs[i.toNat]'(by omega)) :=
        array64_load_idx (by omega) (by framecalc using hml)
      obtain ⟨hst, hm2⟩ := array64_store_idx (i := i) (v := crtWs[i.toNat]'(by omega)) (by omega)
        (by framecalc using hml : (array64 cCand wsC ⋆ _) ml)
      have hi1 := bv64_add1_nat hilt (by omega)
      refine ⟨cCand, hldC, crtWs[i.toNat]'(by omega), hldV, hst, ?_⟩; dsimp only [Arg.val, lift2]
      refine hBack1 (i + 1#64) _ (by omega) ⟨wsC.set i.toNat _, by omega, by simp [hlenC], ?_,
        by framecalc using hm2⟩
      rw [hi1, list_take_set_prefix (by omega), htkC, List.take_succ_eq_append_getElem (by omega)]
    · have hiEq : i.toNat = crtLen.toNat := by omega
      rw [hiEq] at htkC
      obtain ⟨hstL, hm1⟩ := store_cell64 crtLen
        (by framecalc using hml : (cell64 (cand + 8#64) (BitVec.ofNat 64 nCand) ⋆ _) ml)
      have hsplit : wsC = wsC.take crtLen.toNat ++ wsC.drop crtLen.toNat :=
        (List.take_append_drop crtLen.toNat wsC).symm
      have hclBv : crtLen = BitVec.ofNat 64 crtZs.length := bv64_eq_ofNat_of_toNat hzLen.symm
      have hraw : (WithDom (FmpzPolyRawAtCap st0 cand crtZs V.length) dCand ⋆
          (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
           WithDom (FmpzPolyAtCap st0 u U allocU) dU ⋆ WithDom (FmpzPolyAtCap st0 v V allocV) dV ⋆
           WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R))
          (storeMem ml i64 (cand + 8#64) crtLen) :=
        fmpzPolyRawAtCap_withDom_pack (st := st0) (p := cand) (cPtr := cCand) (cs := crtZs)
          (hs := wsC.take crtLen.toNat) (tail := wsC.drop crtLen.toNat) (alloc := V.length)
          (D := dCand) (m := storeMem ml i64 (cand + 8#64) crtLen) (by simp [hlenC, hzLen]; omega)
          (by simp [hlenC]; omega) hltCand (by rw [htkC]; exact hdenCrt) hdCand
          (by rw [← hsplit, ← hclBv]; framecalc using hm1)
      refine ⟨hstL, ?_⟩; dsimp only [Arg.val, lift2]
      refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
      refine ⟨st0, crtZs, V.length, dCand, _, hwf0, hraw, ?_⟩
      intro m2 hm2
      -- Shared fail/continue continuation: `modM = bi_mul(pool, modM, pBi)`
      refine wp_join0 (fun mF => ∃ (stF : PoolState), stF.Wf ∧ st0.Extends stF ∧
        (FlintPolyCtxPtrs ctx pool arena stF arF ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
         WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆
         WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
         WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R) mF) ?_ ?_
      · rintro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]
        have hmFU : (BiPool.At pool stF ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
            FlintArenaAt arena arF ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
            WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆
            WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
            WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R)) mF := by
          unfold FlintPolyCtxPtrs at hmF; framecalc using hmF
        refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stF, modZ, (p.toNat : Int), _, hwfF, BigInt.Denotes.mono hExtF hmodM,
          BigInt.Denotes.mono hExtF hpBi, hmFU, ?_⟩
        dsimp only; intro modM' stN mN hwfN hExtFN hRes hmN
        have hExt0N := PoolState.Extends.trans hExtF hExtFN
        have hmN1 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExtFN)
          (by framecalc using hmN : (WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆ _) mN)
        have hmN2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExtFN)
          (by framecalc using hmN1 : (WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆ _) mN)
        have hmN3 : (FlintPolyCtxPtrs ctx pool arena stN arF ⋆
            WithDom (FmpzPolySlotCap out cap) dOut ⋆ WithDom (FmpzPolyAtCap stN u U allocU) dU ⋆
            WithDom (FmpzPolyAtCap stN v V allocV) dV ⋆
            WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
            WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R) mN := by
          unfold FlintPolyCtxPtrs; framecalc using hmN2
        fbranch h0 hnz
        · exact hExitOom modM' stN mN hwfN hExt0N hmN3
        · have hdM : BigInt.Denotes stN modM' (modZ * (p.toNat : Int)) := by
            rcases hRes with h0 | hd
            · exact absurd h0 hnz
            · exact hd
          exact hNext modM' i (modZ * (p.toNat : Int)) stN mN hwfN hExt0N hdM hmN3
      · intro jFail hjFail
        have hRdN := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm2 :
          (WithDom (FmpzPolyAtCap st0 cand (zPolyNormalise crtZs) V.length) dCand ⋆ _) m2))
        rcases hRdN with ⟨_, _, _, _, _, hNle, hNlt, _, _, hldLN, _, _⟩
        refine ⟨BitVec.ofNat 64 (zPolyNormalise crtZs).length, hldLN, ?_⟩
        fbranch hlenEq hlenNe
        · have hNlenEq : (zPolyNormalise crtZs).length = crtLen.toNat := by
            have := congrArg BitVec.toNat hlenEq
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st0, arF, zPolyNormalise crtZs, V.length, V.length, dCand, dCand,
            _, hwf0, harF, by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]
                              framecalc using hm2, ?_⟩
          dsimp only; intro rc1 st1 ar1 al1 dC1 m3 hrc1 hwf1 hExt01 har1 hExtAr1 hCons1 hNoRe1
          rcases hNoRe1 (by omega) with ⟨har1Eq, hdC1Eq, hal1Eq⟩
          subst ar1; subst dC1; subst al1
          constructor
          · intro rfl hm3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            have hm3' : (FlintPolyCtxPtrs ctx pool arena st1 arF ⋆
                WithDom (FmpzPolyAtCap st1 cand (zPolyPrimitivePart (zPolyNormalise crtZs))
                  V.length) dCand ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
                WithDom (FmpzPolyAtCap st1 u U allocU) dU ⋆
                WithDom (FmpzPolyAtCap st1 v V allocV) dV ⋆
                WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ array64 crt crtWs ⋆ R) m3 := by
              unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm3
              simp only [↓reduceIte, sep_emp] at hm3
              have h1 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExt01)
                (by framecalc using hm3 : (WithDom (FmpzPolyAtCap st0 u U allocU) dU ⋆ _) m3)
              have h2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExt01)
                (by framecalc using h1 : (WithDom (FmpzPolyAtCap st0 v V allocV) dV ⋆ _) m3)
              framecalc using h2
            let H := zPolyPrimitivePart (zPolyNormalise crtZs)
            have hNne : zPolyNormalise (zPolyNormalise crtZs) ≠ [] := by
              rw [← zPolyIsNormal_normalise crtZs]; intro h0; rw [h0] at hNlenEq; simp at hNlenEq
              omega
            obtain ⟨hHprim, hHlen0⟩ := zPolyPrimitivePart_props hNne
            have hHlen : H.length = crtLen.toNat := by
              dsimp only [H]; rw [hHlen0, ← zPolyIsNormal_normalise crtZs, hNlenEq]
            have hqchkNeU : qchk ≠ u := slotCap_ne_of_sep (m := m3) (by
              have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                (by framecalc using hm3' : (WithDom (FmpzPolyAtCap st1 u U allocU) dU ⋆ _) m3)
              framecalc using h1)
            have hqchkNeC : qchk ≠ cand := slotCap_ne_of_sep (m := m3) (by
              have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                (by framecalc using hm3' :
                  (WithDom (FmpzPolyAtCap st1 cand H V.length) dCand ⋆ _) m3)
              framecalc using h1)
            have huNeC : u ≠ cand := slotCap_ne_of_sep (m := m3) (by
              have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                (by framecalc using hm3' : (WithDom (FmpzPolyAtCap st1 u U allocU) dU ⋆ _) m3)
              have h2 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                (by framecalc using h1 :
                  (WithDom (FmpzPolyAtCap st1 cand H V.length) dCand ⋆ _) m3)
              framecalc using h2)
            refine wp_call_spec hDivex ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st1, arF, U, H, U.length, allocU, V.length, dQchk, dU, dCand, _,
              hwf1, harF, by unfold FmpzPolyBinCapPre; simp only [hqchkNeU, hqchkNeC, huNeC,
                ↓reduceIte]; framecalc using hm3', ?_⟩
            dsimp only; intro rc2 st2 ar2 al2 dQ2 m4 hrc2 hwf2 hExt12 har2 hExtAr2 hCons2 hNoRe2
            rcases hNoRe2 (by split <;> omega) with ⟨har2Eq, hdQ2Eq, hal2Eq⟩
            subst ar2; subst dQ2; subst al2
            have hExt02 := PoolState.Extends.trans hExt01 hExt12
            constructor
            · intro rfl Q1 hHne hQ1 hm4; wp_unfold
              refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              have hm4' : (FlintPolyCtxPtrs ctx pool arena st2 arF ⋆
                  WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆
                  WithDom (FmpzPolyAtCap st2 u U allocU) dU ⋆
                  WithDom (FmpzPolyAtCap st2 v V allocV) dV ⋆
                  WithDom (FmpzPolyAtCap st2 cand H V.length) dCand ⋆
                  WithDom (FmpzPolySlotCap out cap) dOut ⋆ array64 crt crtWs ⋆ R) m4 := by
                unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm4
                simp only [hqchkNeU, hqchkNeC, huNeC, ↓reduceIte] at hm4
                have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                  (by framecalc using hm4 : (WithDom (FmpzPolyAtCap st2 qchk Q1 U.length) dQchk ⋆
                    _) m4)
                have h2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExt12)
                  (by framecalc using h1 : (WithDom (FmpzPolyAtCap st1 v V allocV) dV ⋆ _) m4)
                framecalc using h2
              have hqchkNeV : qchk ≠ v := slotCap_ne_of_sep (m := m4) (by
                have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                  (by framecalc using hm4' : (WithDom (FmpzPolyAtCap st2 v V allocV) dV ⋆ _) m4)
                framecalc using h1)
              have hvNeC : v ≠ cand := slotCap_ne_of_sep (m := m4) (by
                have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                  (by framecalc using hm4' : (WithDom (FmpzPolyAtCap st2 v V allocV) dV ⋆ _) m4)
                have h2 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                  (by framecalc using h1 :
                    (WithDom (FmpzPolyAtCap st2 cand H V.length) dCand ⋆ _) m4)
                framecalc using h2)
              refine wp_call_spec hDivex ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, st2, arF, V, H, U.length, allocV, V.length, dQchk, dV, dCand, _,
                hwf2, harF, by unfold FmpzPolyBinCapPre; simp only [hqchkNeV, hqchkNeC, hvNeC,
                  ↓reduceIte]; framecalc using hm4', ?_⟩
              dsimp only; intro rc3 st3 ar3 al3 dQ3 m5 hrc3 hwf3 hExt23 har3 hExtAr3 hCons3 hNoRe3
              rcases hNoRe3 (by split <;> omega) with ⟨har3Eq, hdQ3Eq, hal3Eq⟩
              subst ar3; subst dQ3; subst al3
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              constructor
              · intro rfl Q2 _ hQ2 hm5; wp_unfold
                refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                have hm5' : (FlintPolyCtxPtrs ctx pool arena st3 arF ⋆
                    WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆
                    WithDom (FmpzPolyAtCap st3 u U allocU) dU ⋆
                    WithDom (FmpzPolyAtCap st3 v V allocV) dV ⋆
                    WithDom (FmpzPolyAtCap st3 cand H V.length) dCand ⋆
                    WithDom (FmpzPolySlotCap out cap) dOut ⋆ array64 crt crtWs ⋆ R) m5 := by
                  unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm5
                  simp only [hqchkNeV, hqchkNeC, hvNeC, ↓reduceIte] at hm5
                  have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                    (by framecalc using hm5 : (WithDom (FmpzPolyAtCap st3 qchk Q2 U.length) dQchk ⋆
                      _) m5)
                  have h2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExt23)
                    (by framecalc using h1 : (WithDom (FmpzPolyAtCap st2 u U allocU) dU ⋆ _) m5)
                  framecalc using h2
                -- Exact GCD proved by check-the-witness!
                have hGcd : zPolyIsGcd H U V :=
                  (zPolyIsGcd_of_modular_witness hPrimU hPrimV hbound).2 H hHprim hHlen
                    ⟨Q1, by rw [← hPrimU.1]; exact hQ1.symm⟩
                    ⟨Q2, by rw [← hPrimV.1]; exact hQ2.symm⟩
                obtain ⟨cO, nO, wsO, _, hwsOLen, hltO, hdO, hflO⟩ :=
                  fmpzPolySlotCap_withDom_unpack (by framecalc using hm5' :
                    (WithDom (FmpzPolySlotCap out cap) dOut ⋆ _) m5)
                obtain ⟨cH, hsH, tH, hnormH, hhsLen, hHle, hltH, hsumH, hdenH, hdH, hflH⟩ :=
                  fmpzPolyAtCap_withDom_unpack (by framecalc using hflO :
                    (WithDom (FmpzPolyAtCap st3 cand H V.length) dCand ⋆ _) m5)
                refine wp_loop_vars1 (fun j => crtLen.toNat - j.toNat)
                  (fun j ml2 => ∃ wsC2 : List (BitVec 64), j.toNat ≤ crtLen.toNat ∧
                    wsC2.length = cap ∧ wsC2.take j.toNat = hsH.take j.toNat ∧
                    (FlintPolyCtxPtrs ctx pool arena st3 arF ⋆
                     cell64 out cO ⋆ cell64 (out + 8#64) (BitVec.ofNat 64 nO) ⋆
                     cell64 (out + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cO wsC2 ⋆
                     cell64 cand cH ⋆ cell64 (cand + 8#64) (BitVec.ofNat 64 H.length) ⋆
                     cell64 (cand + 16#64) (BitVec.ofNat 64 V.length) ⋆
                     array64 cH (hsH ++ tH) ⋆ WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆
                     WithDom (FmpzPolyAtCap st3 u U allocU) dU ⋆
                     WithDom (FmpzPolyAtCap st3 v V allocV) dV ⋆ array64 crt crtWs ⋆ R) ml2) ?_ ?_
                · rintro _ j ml2 hBack2 ⟨wsC2, hjle, hlen2, htk2, hml2⟩
                  dsimp only [Blocks.get_here]
                  fbranch hjlt hjge
                  · have hldO : loadVal ml2 i64 out = some cO :=
                      loadVal_cell64 (by framecalc using hml2)
                    have hldC2 : loadVal ml2 i64 cand = some cH :=
                      loadVal_cell64 (by framecalc using hml2)
                    have hldV2 : loadVal ml2 i64 (cH + j * 8#64) =
                        some (hsH[j.toNat]'(by omega)) := by
                      have h1 : loadVal ml2 i64 (cH + j * 8#64) =
                          some ((hsH ++ tH)[j.toNat]'(by simp; omega)) :=
                        array64_load_idx (by simp; omega) (by framecalc using hml2)
                      rwa [List.getElem_append_left (by omega)] at h1
                    obtain ⟨hst, hm6⟩ := array64_store_idx (i := j) (v := hsH[j.toNat]'(by omega))
                      (by omega) (by framecalc using hml2 : (array64 cO wsC2 ⋆ _) ml2)
                    have hj1 := bv64_add1_nat hjlt (by omega)
                    refine ⟨cO, hldO, cH, hldC2, hsH[j.toNat]'(by omega), hldV2, hst, ?_⟩
                    dsimp only [Arg.val, lift2]
                    refine hBack2 (j + 1#64) _ (by omega) ⟨wsC2.set j.toNat _, by omega,
                      by simp [hlen2], ?_, by framecalc using hm6⟩
                    rw [hj1, list_take_set_prefix (by omega), htk2,
                      List.take_succ_eq_append_getElem (by omega)]
                  · have hjEq : j.toNat = crtLen.toNat := by omega
                    rw [hjEq, List.take_of_length_le (l := hsH) (by omega)] at htk2
                    obtain ⟨hstOL, hm6⟩ := store_cell64 crtLen
                      (by framecalc using hml2 : (cell64 (out + 8#64) _ ⋆ _) ml2)
                    have hsplitO : wsC2 = wsC2.take crtLen.toNat ++ wsC2.drop crtLen.toNat :=
                      (List.take_append_drop crtLen.toNat wsC2).symm
                    have hclH : crtLen = BitVec.ofNat 64 H.length :=
                      bv64_eq_ofNat_of_toNat hHlen.symm
                    have hpOut := fmpzPolyAtCap_withDom_pack (st := st3) (p := out) (cPtr := cO)
                      (P := H) (hs := wsC2.take crtLen.toNat) (tail := wsC2.drop crtLen.toNat)
                      (alloc := cap) (D := dOut) (m := storeMem ml2 i64 (out + 8#64) crtLen)
                      hnormH (by simp [hlen2, hHlen]; omega) (by simp [hlen2]; omega) hltO
                      (by rw [htk2]; exact hdenH) hdO
                      (by rw [← hsplitO, ← hclH]; framecalc using hm6)
                    have hpCand := fmpzPolySlotCap_withDom_pack (p := cand) (cPtr := cH)
                      (n := H.length) (ws := hsH ++ tH) (alloc := V.length) (D := dCand)
                      (m := storeMem ml2 i64 (out + 8#64) crtLen) (by omega)
                      (by simp [hhsLen]; omega) hltH hdH (by framecalc using hpOut)
                    refine ⟨hstOL, ?_⟩; dsimp only [Arg.val, lift2]
                    exact hExitDone st3 H _ hwf3 hExt03 hGcd (by omega) (by framecalc using hpCand)
                · intro j2 hj2; wp_unfold
                  exact hj2 0#64 m5 ⟨wsO, Nat.zero_le _, hwsOLen, by simp, by framecalc using hflH⟩
              · intro rfl hm5; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm5
                simp only [hqchkNeV, hqchkNeC, hvNeC, ↓reduceIte] at hm5
                have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                  (by framecalc using hm5 : (WithDom (FmpzPolyAtCap st3 cand H V.length) dCand ⋆
                    _) m5)
                have h2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExt23)
                  (by framecalc using h1 : (WithDom (FmpzPolyAtCap st2 u U allocU) dU ⋆ _) m5)
                exact hjFail m5 ⟨st3, hwf3, hExt03, by framecalc using h2⟩
            · intro rfl hm4; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm4
              simp only [hqchkNeU, hqchkNeC, huNeC, ↓reduceIte] at hm4
              have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
                (by framecalc using hm4 :
                  (WithDom (FmpzPolyAtCap st2 cand H V.length) dCand ⋆ _) m4)
              have h2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExt12)
                (by framecalc using h1 : (WithDom (FmpzPolyAtCap st1 v V allocV) dV ⋆ _) m4)
              exact hjFail m4 ⟨st2, hwf2, hExt02, by framecalc using h2⟩
          · intro rfl hm3; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm3
            simp only [↓reduceIte, sep_emp] at hm3
            have h1 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExt01)
              (by framecalc using hm3 : (WithDom (FmpzPolyAtCap st0 u U allocU) dU ⋆ _) m3)
            have h2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExt01)
              (by framecalc using h1 : (WithDom (FmpzPolyAtCap st0 v V allocV) dV ⋆ _) m3)
            exact hjFail m3 ⟨st1, hwf1, hExt01, by framecalc using h2⟩
        · have h1 := withDom_mono_pred (fun _ => fmpzPolyAtCap_to_slotCap)
            (by framecalc using hm2 : (WithDom (FmpzPolyAtCap st0 cand (zPolyNormalise crtZs)
              V.length) dCand ⋆ _) m2)
          exact hjFail m2 ⟨st0, hwf0, PoolState.Extends.refl st0, by framecalc using h1⟩
  · intro j1 hj1; wp_unfold
    exact hj1 0#64 m0 ⟨wsCand, Nat.zero_le _, hwsCandLen, by simp, by framecalc using hflatCand⟩

set_option maxHeartbeats 600000 in
theorem gcd_mod_crt_update_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hModP : Γ.Has "fmpz_poly_bi_mod_p" fmpzPolyBiModPSpec)
    (hNpow : Γ.Has "fmpz_poly_nmod_pow" fmpzPolyNmodPowSpec)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    {pool remSlot up crt modM crtLen p pBi primes1 remV0 : BitVec 64}
    {st0 : PoolState} {modZ : Int} {upWs crtWs : List (BitVec 64)} {crtZs : List Int}
    {P : PoolState → Mem 64 → Prop} {m0 : Mem 64}
    {jExit : Cont [i64, i64, i64, i64, i64]} {jNext : Cont [i64, i64, i64]}
    (hwf0 : st0.Wf) (hremNe : remSlot ≠ 0#64) (hp1 : 1 < p.toNat) (hp31 : p.toNat < 2 ^ 31)
    (hmodM : BigInt.Denotes st0 modM modZ) (hpBi : BigInt.Denotes st0 pBi (p.toNat : Int))
    (hclUp : crtLen.toNat ≤ upWs.length) (hclCrt : crtLen.toNat ≤ crtWs.length)
    (hzLen : crtZs.length = crtLen.toNat)
    (hden0 : BigIntListDenotes st0 (crtWs.take crtLen.toNat) crtZs)
    (hPmono : ∀ {s1 s2 m}, s1.Extends s2 → P s1 m → P s2 m)
    (hm0 : (BiPool.At pool st0 ⋆ cell64 remSlot remV0 ⋆ array64 up upWs ⋆ array64 crt crtWs ⋆
      P st0) m0)
    (hExit : ∀ (modM' remVF : BitVec 64) (stF : PoolState) (crtWsF : List (BitVec 64))
      (mF : Mem 64), stF.Wf → st0.Extends stF → crtWsF.length = crtWs.length →
      (BiPool.At pool stF ⋆ cell64 remSlot remVF ⋆ array64 up upWs ⋆ array64 crt crtWsF ⋆
       P stF) mF → jExit (modM', crtLen, p, primes1, 0#64, ()) mF)
    (hNext : ∀ (modM' iF remVF : BitVec 64) (modZ' : Int) (stF : PoolState)
      (crtWsF : List (BitVec 64)) (crtZsF : List Int) (mF : Mem 64),
      stF.Wf → st0.Extends stF → BigInt.Denotes stF modM' modZ' →
      crtWsF.length = crtWs.length → crtZsF.length = crtLen.toNat →
      BigIntListDenotes stF (crtWsF.take crtLen.toNat) crtZsF →
      (BiPool.At pool stF ⋆ cell64 remSlot remVF ⋆ array64 up upWs ⋆ array64 crt crtWsF ⋆
       P stF) mF → jNext (modM', 0#64, iF, ()) mF) :
    wp Γ Q X (gcdModCrtUpdateExpr pool remSlot up crt modM crtLen p pBi primes1 jExit jNext)
      m0 := by
  have hpNz : p ≠ 0#64 := fun h => by subst h; simp at hp1
  unfold gcdModCrtUpdateExpr
  refine wp_call_spec hModP ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, modZ, remV0, array64 up upWs ⋆ array64 crt crtWs ⋆ P st0, hwf0, hremNe, hp1, hp31,
    hmodM, hpBi, by framecalc using hm0, ?_⟩
  dsimp only; intro mp rem1 st1 m1 hwf1 hExt01 _ hm1
  have hm1' := sep_mono (P' := P st1) (fun _ => hPmono hExt01)
    (by framecalc using hm1 : (P st0 ⋆ _) m1)
  fbranch hmpP hmpNeP
  · exact hExit modM rem1 st1 crtWs m1 hwf1 hExt01 rfl (by framecalc using hm1')
  · fbranch hmp0 hmpNz
    · exact hExit modM rem1 st1 crtWs m1 hwf1 hExt01 rfl (by framecalc using hm1')
    · refine wp_call_spec hNpow ?_; dsimp only [vals, Arg.val]
      refine ⟨hp1, by omega, ?_⟩; wp_unfold
      refine wp_join_vars2 (t1 := i64) (t2 := i64)
        (fun iF okF mF => ∃ (stF : PoolState) (remVF : BitVec 64) (cWsF : List (BitVec 64))
          (cZsF : List Int), stF.Wf ∧ st0.Extends stF ∧ cWsF.length = crtWs.length ∧
          cZsF.length = crtLen.toNat ∧ BigIntListDenotes stF (cWsF.take crtLen.toNat) cZsF ∧
          (BiPool.At pool stF ⋆ cell64 remSlot remVF ⋆ array64 up upWs ⋆ array64 crt cWsF ⋆
           P stF) mF) ?_ ?_
      · rintro _ iF okF mF ⟨stF, remVF, cWsF, cZsF, hwfF, hExtF, hlenF, hzLenF, hdenF, hmF⟩
        dsimp only [Blocks.get_here]
        fbranch h0 hnz
        · exact hExit modM remVF stF cWsF mF hwfF hExtF hlenF hmF
        · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stF, modZ, (p.toNat : Int),
            cell64 remSlot remVF ⋆ array64 up upWs ⋆ array64 crt cWsF ⋆ P stF,
            hwfF, BigInt.Denotes.mono hExtF hmodM, BigInt.Denotes.mono hExtF hpBi,
            by framecalc using hmF, ?_⟩
          dsimp only; intro modM' stN mN hwfN hExtFN hRes hmN
          have hExt0N := PoolState.Extends.trans hExtF hExtFN
          have hmN' := sep_mono (P' := P stN) (fun _ => hPmono hExtFN)
            (by framecalc using hmN : (P stF ⋆ _) mN)
          fbranch hm0' hmnz'
          · exact hExit modM' remVF stN cWsF mN hwfN hExt0N hlenF (by framecalc using hmN')
          · have hdM : BigInt.Denotes stN modM' (modZ * (p.toNat : Int)) := by
              rcases hRes with h0 | hd
              · exact absurd h0 hmnz'
              · exact hd
            exact hNext modM' iF remVF (modZ * (p.toNat : Int)) stN cWsF cZsF mN hwfN hExt0N
              hdM hlenF hzLenF (BigIntListDenotes.mono hExtFN hdenF) (by framecalc using hmN')
      · intro jAfter hjAfter
        refine wp_loop_vars1 (fun i => crtLen.toNat - i.toNat)
          (fun i ml => ∃ (stl : PoolState) (remVL : BitVec 64) (cWs : List (BitVec 64))
            (cZs : List Int), stl.Wf ∧ st0.Extends stl ∧ i.toNat ≤ crtLen.toNat ∧
            cWs.length = crtWs.length ∧ cZs.length = crtLen.toNat ∧
            BigIntListDenotes stl (cWs.take crtLen.toNat) cZs ∧
            (BiPool.At pool stl ⋆ cell64 remSlot remVL ⋆ array64 up upWs ⋆ array64 crt cWs ⋆
             P stl) ml) ?_ ?_
        · rintro _ i ml hBack ⟨stl, remVL, cWs, cZs, hwfL, hExtL, hile, hlen, hzL, hdenL, hml⟩
          dsimp only [Blocks.get_here]
          fbranch hilt hige
          · have hldC : loadVal ml i64 (crt + i * 8#64) = some (cWs[i.toNat]'(by omega)) :=
              array64_load_idx (by omega) (by framecalc using hml)
            have hdC : BigInt.Denotes stl (cWs[i.toNat]'(by omega)) (cZs[i.toNat]'(by omega)) := by
              have h1 := BigIntListDenotes.getElem hdenL i.toNat (by simp; omega) (by omega)
              simpa [List.getElem_take] using h1
            refine ⟨cWs[i.toNat]'(by omega), hldC, ?_⟩
            refine wp_call_spec hModP ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, cZs[i.toNat]'(by omega), remVL,
              array64 up upWs ⋆ array64 crt cWs ⋆ P stl, hwfL, hremNe, hp1, hp31, hdC,
              BigInt.Denotes.mono hExtL hpBi, by framecalc using hml, ?_⟩
            dsimp only; intro cm rem2 st2 m2 hwf2 hExtL2 _ hm2
            have hExt02 := PoolState.Extends.trans hExtL hExtL2
            have hm2' := sep_mono (P' := P st2) (fun _ => hPmono hExtL2)
              (by framecalc using hm2 : (P stl ⋆ _) m2)
            fbranch hoom hok
            · exact hjAfter i 0#64 m2 ⟨st2, rem2, cWs, cZs, hwf2, hExt02, hlen, hzL,
                BigIntListDenotes.mono hExtL2 hdenL, by framecalc using hm2'⟩
            · have hi1 := bv64_add1_nat hilt (by omega)
              refine wp_join_vars1 (t1 := i64) (fun _ md => m2 = md) ?_ ?_
              · rintro _ diff md rfl; dsimp only [Blocks.get_here]; wp_unfold
                refine wp_urem_of hpNz ?_
                refine wp_join_vars1 (t1 := i64) (fun _ ms =>
                  ∃ (stS : PoolState) (cWsS : List (BitVec 64)) (cZsS : List Int),
                    stS.Wf ∧ st0.Extends stS ∧ cWsS.length = crtWs.length ∧
                    cZsS.length = crtLen.toNat ∧
                    BigIntListDenotes stS (cWsS.take crtLen.toNat) cZsS ∧
                    (BiPool.At pool stS ⋆ cell64 remSlot rem2 ⋆ array64 up upWs ⋆
                     array64 crt cWsS ⋆ P stS) ms) ?_ ?_
                · rintro _ _ ms ⟨stS, cWsS, cZsS, hwfS, hExtS, hlS, hzS, hdS, hmS⟩
                  dsimp only [Blocks.get_here]; wp_unfold
                  exact hBack (i + 1#64) ms (by omega) ⟨stS, rem2, cWsS, cZsS, hwfS, hExtS,
                    by omega, hlS, hzS, hdS, hmS⟩
                · intro jStep hjStep
                  fbranch htNz ht0
                  · refine wp_join_vars1 (t1 := i64) (fun _ mts => m2 = mts) ?_ ?_
                    · rintro _ ts mts rfl; dsimp only [Blocks.get_here]
                      refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
                      refine ⟨st2, cell64 remSlot rem2 ⋆ array64 up upWs ⋆ array64 crt cWs ⋆
                        P st2, hwf2, by framecalc using hm2', ?_⟩
                      dsimp only; intro tBi st3 m3 hwf3 hExt23 hRes3 hm3
                      have hExt03 := PoolState.Extends.trans hExt02 hExt23
                      have hm3' := sep_mono (P' := P st3) (fun _ => hPmono hExt23)
                        (by framecalc using hm3 : (P st2 ⋆ _) m3)
                      refine wp_join_vars1 (t1 := i64) (fun addT mA =>
                        ∃ (stA : PoolState) (addZ : Int), stA.Wf ∧ st0.Extends stA ∧
                          st2.Extends stA ∧ (addT = 0#64 ∨ BigInt.Denotes stA addT addZ) ∧
                          (BiPool.At pool stA ⋆ cell64 remSlot rem2 ⋆ array64 up upWs ⋆
                           array64 crt cWs ⋆ P stA) mA) ?_ ?_
                      · rintro _ addT mA ⟨stA, addZ, hwfA, hExt0A, hExt2A, hResA, hmA⟩
                        dsimp only [Blocks.get_here]
                        refine wp_join_vars1 (t1 := i64) (fun nxtC mB =>
                          ∃ (stB : PoolState) (nxtZ : Int), stB.Wf ∧ st0.Extends stB ∧
                            st2.Extends stB ∧ (nxtC = 0#64 ∨ BigInt.Denotes stB nxtC nxtZ) ∧
                            (BiPool.At pool stB ⋆ cell64 remSlot rem2 ⋆ array64 up upWs ⋆
                             array64 crt cWs ⋆ P stB) mB) ?_ ?_
                        · rintro _ nxtC mB ⟨stB, nxtZ, hwfB, hExt0B, hExt2B, hResB, hmB⟩
                          dsimp only [Blocks.get_here]
                          fbranch hn0 hnnz
                          · exact hjAfter i 0#64 mB ⟨stB, rem2, cWs, cZs, hwfB, hExt0B, hlen, hzL,
                              BigIntListDenotes.mono (PoolState.Extends.trans hExtL2 hExt2B) hdenL,
                              hmB⟩
                          · have hdNxt : BigInt.Denotes stB nxtC nxtZ := by
                              rcases hResB with h0 | hd
                              · exact absurd h0 hnnz
                              · exact hd
                            obtain ⟨hst, hmS⟩ := array64_store_idx (i := i) (v := nxtC) (by omega)
                              (by framecalc using hmB : (array64 crt cWs ⋆
                                (BiPool.At pool stB ⋆ cell64 remSlot rem2 ⋆ array64 up upWs ⋆
                                 P stB)) mB)
                            refine ⟨hst, ?_⟩; dsimp only [Arg.val, lift2]
                            refine hjStep 1#64 _ ⟨stB, cWs.set i.toNat nxtC, cZs.set i.toNat nxtZ,
                              hwfB, hExt0B, by simp [hlen], by simp [hzL], ?_,
                              by framecalc using hmS⟩
                            rw [list_take_set_of_lt (by omega)]
                            exact div_set_denotes (PoolState.Extends.trans hExtL2 hExt2B)
                              (by simp [hlen, hzL]; omega) hdenL hdNxt
                        · intro jNxt hjNxt; fbranch ha0 hanz
                          · exact hjNxt 0#64 mA ⟨stA, 0, hwfA, hExt0A, hExt2A, Or.inl rfl, hmA⟩
                          · have hdA : BigInt.Denotes stA addT addZ := by
                              rcases hResA with h0 | hd
                              · exact absurd h0 hanz
                              · exact hd
                            have hldC2 : loadVal mA i64 (crt + i * 8#64) =
                                some (cWs[i.toNat]'(by omega)) :=
                              array64_load_idx (by omega) (by framecalc using hmA)
                            refine ⟨cWs[i.toNat]'(by omega), hldC2, ?_⟩
                            refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                            refine ⟨stA, cZs[i.toNat]'(by omega), addZ,
                              cell64 remSlot rem2 ⋆ array64 up upWs ⋆ array64 crt cWs ⋆ P stA,
                              hwfA, BigInt.Denotes.mono (PoolState.Extends.trans hExtL2 hExt2A) hdC,
                              hdA, by framecalc using hmA, ?_⟩
                            dsimp only; intro sumC stB mB hwfB hExtAB hResB hmB
                            have hmB' := sep_mono (P' := P stB) (fun _ => hPmono hExtAB)
                              (by framecalc using hmB : (P stA ⋆ _) mB)
                            exact hjNxt sumC mB ⟨stB, cZs[i.toNat]'(by omega) + addZ, hwfB,
                              PoolState.Extends.trans hExt0A hExtAB,
                              PoolState.Extends.trans hExt2A hExtAB, hResB,
                              by framecalc using hmB'⟩
                      · intro jAdd hjAdd; fbranch hb0 hbnz
                        · exact hjAdd 0#64 m3 ⟨st3, 0, hwf3, hExt03, hExt23, Or.inl rfl,
                            by framecalc using hm3'⟩
                        · have hdB : BigInt.Denotes st3 tBi ts.toInt := by
                            rcases hRes3 with h0 | hd
                            · exact absurd h0 hbnz
                            · exact hd
                          refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                          refine ⟨st3, ts.toInt, modZ,
                            cell64 remSlot rem2 ⋆ array64 up upWs ⋆ array64 crt cWs ⋆ P st3,
                            hwf3, hdB, BigInt.Denotes.mono hExt03 hmodM,
                            by framecalc using hm3', ?_⟩
                          dsimp only; intro mulT stA mA hwfA hExt3A hResA hmA
                          have hmA' := sep_mono (P' := P stA) (fun _ => hPmono hExt3A)
                            (by framecalc using hmA : (P st3 ⋆ _) mA)
                          exact hjAdd mulT mA ⟨stA, ts.toInt * modZ, hwfA,
                            PoolState.Extends.trans hExt03 hExt3A,
                            PoolState.Extends.trans hExt23 hExt3A, hResA, by framecalc using hmA'⟩
                    · intro jTs hjTs; fbranch hgt hle
                      · exact hjTs _ m2 rfl
                      · exact hjTs _ m2 rfl
                  · exact hjStep 1#64 m2 ⟨st2, cWs, cZs, hwf2, hExt02, hlen, hzL,
                      BigIntListDenotes.mono hExtL2 hdenL, by framecalc using hm2'⟩
              · intro jDiff hjDiff; wp_unfold
                have hldU : loadVal m2 i64 (up + i * 8#64) = some (upWs[i.toNat]'(by omega)) :=
                  array64_load_idx (by omega) (by framecalc using hm2')
                refine ⟨upWs[i.toNat]'(by omega), hldU, ?_⟩
                fbranch hge hlt
                · exact ⟨upWs[i.toNat]'(by omega), hldU, hjDiff _ m2 rfl⟩
                · exact ⟨upWs[i.toNat]'(by omega), hldU, hjDiff _ m2 rfl⟩
          · exact hjAfter i 1#64 ml ⟨stl, remVL, cWs, cZs, hwfL, hExtL, hlen, hzL, hdenL, hml⟩
        · intro jL hjL; wp_unfold
          exact hjL 0#64 m1 ⟨st1, rem1, crtWs, crtZs, hwf1, hExt01, Nat.zero_le _, rfl, hzLen,
            BigIntListDenotes.mono hExt01 hden0, by framecalc using hm1'⟩

end

end LeanQbe.T.Examples.Flint.Proofs
