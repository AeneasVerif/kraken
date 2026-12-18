/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.BivPoly
public import LeanQbe.T.Examples.BRep.Spec.BivPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Proofs.NumFieldMath
import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import Init.Omega

/-!
# FrameCalc V2.10b WP Proofs — Bivariate Zero Test & Certified BKS Horizontal Box-Wall Non-Vanishing
  (`BRep/Proofs/BivPolyWallWp.lean`)

`Γ`-parametric `FrameCalc` V2.10b (`<= std3`, `0 sorry`, `#assert_std3`) WP proofs for:
* `brep_biv_is_zero_wp` (`3`)
* `brep_biv_bks_wall_nonzero_wp` (`12`): returning `1` with `*nz_out = 1` unconditionally certifies
  `∀ s : CReal, ArbVal.contains s sBox → evalZPolyCReal P s ≠ 0` — the exact BKS horizontal box-wall
  non-crossing certificate!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.BivPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit (region24_to_cells wp_ld64 wp_st64_imm)

namespace BivPolyWallKit

open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Spec LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit
open scoped LeanQbe.T.FC

public theorem arena_retire_pred {arenaPtr : BitVec 64} {ar : ArenaState}
    {P R : Mem 64 → Prop} {m : Mem 64} (hArWf : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ P ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ R) m := by
  obtain ⟨D, hD⟩ := withDom_intro (by fperm hm : (P ⋆ (FlintArenaAt arenaPtr ar ⋆ R)) m)
  exact ⟨ar.retire D, ArenaState.Wf.retire hArWf, ArenaState.Extends.retire ar D,
    arena_absorb_memDom (by fperm (withDom_toMemDom hD))⟩
public theorem bivPolyEmptySlot_pack {p c l a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p c ⋆ cell64 (p + 8#64) l ⋆ cell64 (p + 16#64) a ⋆ R) m) :
    (BivPolyEmptySlot p ⋆ R) m := by
  have h0 : ((cell64 p c ⋆ cell64 (p + 8#64) l ⋆ cell64 (p + 16#64) a) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨c, l, a, hm1⟩, hm2⟩
public theorem flintArena_retire_array64_m {arPtr a : BitVec 64} {ar : ArenaState}
    {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * ws.length ≤ 2 ^ 64)
    (hm : (FlintArenaAt arPtr ar ⋆ array64 a ws ⋆ R) m) :
    (FlintArenaAt arPtr (ar.retire (inRange a (8 * ws.length))) ⋆ R) m := by
  have h1 : (array64 a ws ⋆ (FlintArenaAt arPtr ar ⋆ R)) m := by fperm hm
  have h2 : (MemDom (inRange a (8 * ws.length)) ⋆ (FlintArenaAt arPtr ar ⋆ R)) m :=
    sep_mono (fun _ ha => region_to_memDom hfit (array64_to_region hfit ha)) h1
  unfold FlintArenaAt at h2 ⊢
  unfold ArenaState.retire
  have h3 : ((MemDom ar.retired ⋆ MemDom (inRange a (8 * ws.length))) ⋆
      (cell64 arPtr ar.bufPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆ R)) m := by fperm h2
  have h4 : (MemDom (fun k => ar.retired k ∨ inRange a (8 * ws.length) k) ⋆
      (cell64 arPtr ar.bufPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
       cell64 (arPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆ R)) m :=
    sep_mono (fun _ hu => by
      rcases sep_iff.mp hu with ⟨m1, m2, rfl, _, hm1, hm2⟩
      intro k; rw [union_eq, mem_union_iff, hm1 k, hm2 k]) h3
  fperm h4
public theorem fmpzPolyArrayAt_append {st : PoolState} (p : BitVec 64) (A B : BivZPoly) :
    FmpzPolyArrayAt st p (A ++ B) =
      (FmpzPolyArrayAt st p A ⋆ FmpzPolyArrayAt st (p + BitVec.ofNat 64 (24 * A.length)) B) := by
  induction A generalizing p with
  | nil =>
    funext m; apply propext
    simp only [List.nil_append, List.length_nil, bv24_zero, FmpzPolyArrayAt]
    constructor <;> intro h <;> fperm h
  | cons c cs ih =>
    funext m; apply propext
    simp only [List.cons_append, List.length_cons, FmpzPolyArrayAt, ih (p + 24#64)]
    have hp : p + 24#64 + BitVec.ofNat 64 (24 * cs.length) =
        p + BitVec.ofNat 64 (24 * (cs.length + 1)) := by
      have := bv24_add p 1 cs.length; simpa [Nat.add_comm] using this
    rw [hp]; constructor <;> intro h <;> fperm h
public theorem fmpzPolyArrayAt_mono_sep {st st' : PoolState} {p : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (FmpzPolyArrayAt st p F ⋆ R) m) : (FmpzPolyArrayAt st' p F ⋆ R) m := by
  have go : ∀ {p : BitVec 64} {F : BivZPoly} {m : Mem 64},
      FmpzPolyArrayAt st p F m → FmpzPolyArrayAt st' p F m := by
    intro p F
    induction F generalizing p with
    | nil => intro m h; exact h
    | cons c cs ih =>
      intro m h
      rcases sep_iff.mp h with ⟨m1, m2, hu, hd, h1, h2⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpzPolyAt.mono hExt h1, ih h2⟩
  exact sep_mono (fun _ ha => go ha) hm
public theorem fmpzPolyAt_to_withDom_slotCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (al : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolySlotCap p al) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hP, hm2⟩
  obtain ⟨al, hcap⟩ := fmpzPolyAt_to_atCap hP
  obtain ⟨D, hD⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyAtCap_to_slotCap hcap, hm2⟩)
  exact ⟨al, D, hD⟩
public theorem fmpzPolyEmptySlot_to_slot_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyEmptySlot p ⋆ R) m) : (FmpzPolySlot p ⋆ R) m :=
  sep_mono (fun _ h => fmpzPolyEmptySlot_to_slot h) hm
public theorem fmpzPolySlot_to_withDom_slotCap {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolySlot p ⋆ R) m) :
    ∃ (al : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolySlotCap p al) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨al, hcap⟩, hm2⟩
  obtain ⟨D, hD⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨al, D, hD⟩
public theorem nfp_arbAt_to_slot {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ArbSlot p m := by
  rcases hm with ⟨_, _, _, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, _, h1⟩, ⟨m0, e0, _, _, h2⟩⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1⟩, ⟨m0, e0, h2⟩⟩
public theorem nfp_arfAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArfVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : ArfAt st p v m) : ArfAt st' p v m := by
  rcases hm with ⟨mant, exp, spec, hwf, hcells⟩
  refine ⟨mant, exp, spec, ?_, hcells⟩
  cases v with
  | finite q =>
    rcases hwf with ⟨hspec, z, hden, hz0, hlo, hhi, hq⟩
    exact ⟨hspec, z, BigInt.Denotes.mono hExt hden, hz0, hlo, hhi, hq⟩
  | posInf => exact hwf
  | negInf => exact hwf
  | nan => exact hwf
public theorem nfp_ctxAt_to_ptrs {ctx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxAt ctx st ar ⋆ R) m) :
    ∃ pool arena : BitVec 64, (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨pool, arena, hm1⟩, hm2⟩
  refine ⟨pool, arena, ?_⟩
  unfold FlintPolyCtxPtrs
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
public theorem nfp_ctxPtrs_to_at {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨pool, arena, hm1⟩, hm2⟩
public theorem nfp_fmpzPolyAt_to_withDom_atCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hAt, hm2⟩
  obtain ⟨alloc, hCap⟩ := fmpzPolyAt_to_atCap hAt
  obtain ⟨D, hDom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hCap, hm2⟩)
  exact ⟨alloc, D, hDom⟩
public theorem nfp_hdr32_memDom {p w0 w1 w2 w3 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3) m) : MemDom (inRange p 32) m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆
      (cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3)) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m01, m23, hu, hd, h01, h23⟩
  rcases sep_iff.mp h01 with ⟨m0, m1, hu0, hd0, hc0, hc1⟩
  rcases sep_iff.mp h23 with ⟨m2, m3, hu2, hd2, hc2, hc3⟩
  have hr01 : region p 16 m01 := by
    rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨m0, m1, hu0, hd0, cell64_to_region hc0, cell64_to_region hc1⟩
  have hr23 : region (p + 16#64) 16 m23 := by
    have ha : p + 16#64 + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide), ha]
    exact sep_iff.mpr ⟨m2, m3, hu2, hd2, cell64_to_region hc2, cell64_to_region hc3⟩
  have hr : region p 32 m := by
    rw [show (32 : Nat) = 16 + 16 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨m01, m23, hu, hd, hr01, hr23⟩
  exact region_to_memDom (by decide) hr
public theorem nfp_inRange_eq_base_eq {a b : BitVec 64} {n : Nat}
    (hpos : 0 < n) (hfit : 2 * n < 2 ^ 64)
    (heq : ∀ k : BitVec 64, inRange a n k ↔ inRange b n k) : a = b := by
  have h1 : (a - b).toNat < n := (heq a).mp (by simp [inRange, hpos])
  let k : BitVec 64 := a + BitVec.ofNat 64 (n - 1)
  have hka : inRange a n k := by
    unfold inRange k
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hkb : inRange b n k := (heq k).mp hka
  unfold inRange at hkb
  have hsub : k - b = (a - b) + BitVec.ofNat 64 (n - 1) := by
    dsimp only [k]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 (n - 1)), ← BitVec.add_assoc]
  rw [hsub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hkb
  have hd0 : (a - b).toNat = 0 := by omega
  have hab0 : a - b = 0#64 := BitVec.eq_of_toNat_eq hd0
  have := congrArg (· + b) hab0
  simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this
public theorem region24_init_slot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 0#64) i64 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) ∧
    (FmpzPolySlot p ⋆ R)
      (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hr, hm2⟩
  obtain ⟨w0, w1, w2, hcells⟩ := region24_to_cells hr
  have hflat : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hcells, hm2⟩; fperm h0
  obtain ⟨hst0, hm1⟩ := store_cell64 0#64 (fperm% hflat : (cell64 p w0 ⋆ _) m)
  let m1' := storeMem m i64 p 0#64
  obtain ⟨hst1, hm2'⟩ := store_cell64 0#64 (fperm% hm1 : (cell64 (p + 8#64) w1 ⋆ _) m1')
  let m2' := storeMem m1' i64 (p + 8#64) 0#64
  obtain ⟨hst2, hm3⟩ := store_cell64 0#64 (fperm% hm2' : (cell64 (p + 16#64) w2 ⋆ _) m2')
  let m3' := storeMem m2' i64 (p + 16#64) 0#64
  refine ⟨hst0, hst1, hst2, ?_⟩
  have h0 : ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64) ⋆ R) m3' := by
    fperm hm3
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, fmpzPolyEmptySlot_to_slot ⟨0#64, hma⟩, hmb⟩
public theorem wall_arbReads_of_arbAt {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : ArbReads st m p v := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hsep⟩, hm2⟩
  rcases sep_iff.mp hsep with ⟨mA, mM, huA, hdA, ⟨mant, exp, spec, hwf, hcells⟩, hMag⟩
  have hFlat : (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆
      MagAt (p + 24#64) rv ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mA, mM, huA, hdA, hcells, hMag⟩, hm2⟩
    fperm h0
  exact ⟨mv, rv, hrel,
    ⟨mant, exp, spec, hwf,
      loadVal_cell64 (fperm% hFlat),
      loadVal_cell64 (fperm% hFlat),
      loadVal_cell64 (fperm% hFlat)⟩,
    ⟨cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆ R, fperm% hFlat⟩⟩
public theorem wall_cells24_to_region {p w0 w1 w2 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m) : region p 24 m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ cell64 (p + 16#64) w2) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m01, m2, hu, hd, h01, h2⟩
  rcases sep_iff.mp h01 with ⟨m0, m1, hu0, hd0, hc0, hc1⟩
  have hr01 : region p 16 m01 := by
    rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨m0, m1, hu0, hd0, cell64_to_region hc0, cell64_to_region hc1⟩
  rw [show (24 : Nat) = 16 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m01, m2, hu, hd, hr01, cell64_to_region h2⟩
public theorem wall_magSlot_to_region16 {p : BitVec 64} {m : Mem 64} (hm : MagSlot p m) :
    region p 16 m := by
  rcases hm with ⟨w0, w1, hcells⟩
  rcases sep_iff.mp hcells with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region h1, cell64_to_region h2⟩
public theorem wall_region16_to_magSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) :
    MagSlot p m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 2 (by decide) hm
  match xs, hlen with
  | [w0, w1], _ =>
    simp only [array64] at hxs
    exact ⟨w0, w1, by fperm hxs⟩
public theorem withDom_atCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {al : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P al) D ⋆ R) m) : (FmpzPolyAt st p P ⋆ R) m :=
  sep_mono (fun _ h => fmpzPolyAtCap_to_at h) (withDom_elim hm)
public theorem withDom_slotCap_to_slot {p : BitVec 64} {al : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p al) D ⋆ R) m) : (FmpzPolySlot p ⋆ R) m :=
  sep_mono (fun _ h => fmpzPolySlotCap_to_slot h) (withDom_elim hm)
public theorem ctx_retire_pred {ctxPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {P R : Mem 64 → Prop} {m : Mem 64} (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ P ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintPolyCtxAt ctxPtr st ar' ⋆ R) m := by
  obtain ⟨poolPtr, arenaPtr, hUnp⟩ := flintPolyCtx_unpack
    (by fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆ (P ⋆ R)) m)
  obtain ⟨ar', hAr'Wf, hExt, hRet⟩ := arena_retire_pred hArWf (by
    fperm hUnp : (FlintArenaAt arenaPtr ar ⋆ P ⋆
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆ R)) m)
  exact ⟨ar', hAr'Wf, hExt,
    flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (by fperm hRet)⟩
public theorem fmpzPolyArrayAt_snoc {st : PoolState} (p : BitVec 64) (A : BivZPoly)
    (c : FmpzPoly) :
    FmpzPolyArrayAt st p (A ++ [c]) =
      (FmpzPolyArrayAt st p A ⋆ FmpzPolyAt st (p + BitVec.ofNat 64 (24 * A.length)) c) := by
  rw [fmpzPolyArrayAt_append]; funext m; apply propext; simp only [FmpzPolyArrayAt]
  constructor <;> intro h <;> fperm h
public theorem fmpzPolyArrayAt_split_idx {st : PoolState} (p : BitVec 64) {F : BivZPoly}
    {i : Nat} (hi : i < F.length) :
    FmpzPolyArrayAt st p F =
      (FmpzPolyArrayAt st p (F.take i) ⋆
       FmpzPolyAt st (p + BitVec.ofNat 64 (24 * i)) (F[i]'hi) ⋆
       FmpzPolyArrayAt st (p + BitVec.ofNat 64 (24 * (i + 1))) (F.drop (i + 1))) := by
  have hsp : F = F.take i ++ (F[i]'hi :: F.drop (i + 1)) := by
    have h1 := (List.take_append_drop i F).symm
    rw [List.drop_eq_getElem_cons hi] at h1; exact h1
  have h1 := congrArg (FmpzPolyArrayAt st p) hsp
  rw [h1, fmpzPolyArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)]
  funext m; apply propext; simp only [FmpzPolyArrayAt, bv24_step]
  constructor <;> intro h <;> fperm h
public theorem bivPolyAt_mono {st st' : PoolState} {p : BitVec 64} {F : BivZPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : BivPolyAt st p F m) : BivPolyAt st' p F m := by
  rcases hm with ⟨hN, cPtr, alloc, hLe, h56, hB⟩
  refine ⟨hN, cPtr, alloc, hLe, h56, ?_⟩
  have h1 := fmpzPolyArrayAt_mono_sep hExt (fperm% hB : (FmpzPolyArrayAt st cPtr F ⋆ _) m)
  fperm h1
public theorem wall_acbAt_to_acbSlot {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : AcbSlot p m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nfp_arbAt_to_slot h1, nfp_arbAt_to_slot h2⟩
public theorem wall_arbAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : ArbAt st p v m) : ArbAt st' p v m := by
  rcases hm with ⟨mv, rv, hrel, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨mv, rv, hrel, sep_iff.mpr ⟨m1, m2, hu, hd, nfp_arfAt_mono hExt h1, h2⟩⟩
public theorem wall_acbAt_to_arbReads_re {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : ArbReads st m p v.1 := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, hm2⟩
  rcases sep_iff.mp h1 with ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩
  have h0 : (ArbAt st p v.1 ⋆ (ArbAt st (p + 40#64) v.2 ⋆ R)) m := by
    have h := sep_iff.mpr
      ⟨m1a.union m1b, m2, hu, hd, sep_iff.mpr ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩, hm2⟩
    fperm h
  exact wall_arbReads_of_arbAt h0
public theorem wall_arbSlot_to_region40 {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    region p 40 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1⟩, h2⟩
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, wall_cells24_to_region h1, wall_magSlot_to_region16 h2⟩
public theorem wall_region40_to_arbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, region24_to_cells h1, wall_region16_to_magSlot h2⟩
public theorem bivPolyAt_retire_to_empty {ctxPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {F : BivZPoly} {R : Mem 64 → Prop} {m : Mem 64} (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyAt st p F ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (FlintPolyCtxAt ctxPtr st ar' ⋆ BivPolyEmptySlot p ⋆ R) m := by
  have h1 : (BivPolyAt st p F ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆ R)) m := by fperm hm
  rcases sep_iff.mp h1 with ⟨mB, mR, hu, hd, ⟨_, cPtr, alloc, _, _, hB⟩, hmR⟩
  have hFlat : (FlintPolyCtxAt ctxPtr st ar ⋆
      (FmpzPolyArrayAt st cPtr F ⋆
       FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length)) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mB, mR, hu, hd, hB, hmR⟩; fperm h0
  obtain ⟨ar', hAr'Wf, hExt, hRet⟩ := ctx_retire_pred hArWf hFlat
  have hEm := bivPolyEmptySlot_pack (by
    fperm hRet : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ _) m)
  exact ⟨ar', hAr'Wf, hExt, by fperm hEm⟩
public theorem biv_pack_split_idx {st : PoolState} {fPtr fcL : BitVec 64} {F : BivZPoly}
    {faL i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hFnorm : bivIsNormal F) (hLe : F.length ≤ faL) (h56 : faL < 2 ^ 56) (hi : i < F.length)
    (hm : (cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆
      FmpzPolyArrayAt st fcL (F.take i) ⋆
      FmpzPolyAt st (fcL + BitVec.ofNat 64 (24 * i)) (F[i]'hi) ⋆
      FmpzPolyArrayAt st (fcL + BitVec.ofNat 64 (24 * (i + 1))) (F.drop (i + 1)) ⋆
      FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆ R) m) :
    (BivPolyAt st fPtr F ⋆ R) m := by
  have h0 : ((cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆ FmpzPolyArrayAt st fcL F ⋆
      FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length)) ⋆ R) m := by
    rw [fmpzPolyArrayAt_split_idx fcL hi]; fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨hFnorm, fcL, faL, hLe, h56, hma⟩, hmb⟩
public theorem nfp_sgn_store_slots {st1 : PoolState} {enc ev sgnPtr oldSgn : BitVec 64}
    {vEnc vEv : AcbVal} {R1 : Mem 64 → Prop} {mEv : Mem 64} (v32 : BitVec 32)
    (hm : (AcbAt st1 enc vEnc ⋆ AcbAt st1 ev vEv ⋆ cell64 sgnPtr oldSgn ⋆ R1) mEv) :
    storeOk mEv i64 sgnPtr ∧
    (AcbSlot enc ⋆ AcbSlot ev ⋆ cell64 sgnPtr (BitVec.signExtend 64 v32) ⋆ R1)
      (storeMem mEv i64 sgnPtr (BitVec.signExtend 64 v32)) := by
  obtain ⟨hst, hmSgn⟩ := store_cell64 (BitVec.signExtend 64 v32)
    (by fperm hm : (cell64 sgnPtr oldSgn ⋆ _) mEv)
  fsep_apply [* wall_acbAt_to_acbSlot] at hmSgn
  exact ⟨hst, fperm% hmSgn⟩
public theorem nfp_acbAt_mono {st st' : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : AcbAt st p v m) : AcbAt st' p v m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, wall_arbAt_mono hExt h1, wall_arbAt_mono hExt h2⟩
public theorem wall_acbSlot_to_region80 {a : BitVec 64} {m : Mem 64}
    (hm : AcbSlot a m) : region a 80 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, wall_arbSlot_to_region40 h1, wall_arbSlot_to_region40 h2⟩
public theorem wall_region80_to_acbSlot {a : BitVec 64} {m : Mem 64}
    (hm : region a 80 m) : AcbSlot a m := by
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, wall_region40_to_arbSlot h1, wall_region40_to_arbSlot h2⟩
public theorem nfp_qqbarIsoAt_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {z : CComplex} {m : Mem 64} (hExt : st.Extends st') (hm : QqbarIsoAt st p P z m) :
    QqbarIsoAt st' p P z m := by
  rcases hm with ⟨enc, hne, hev, hcon, huniq, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨enc, hne, hev, hcon, huniq,
    sep_iff.mpr ⟨m1, m2, hu, hd, FmpzPolyAt.mono hExt h1, nfp_acbAt_mono hExt h2⟩⟩

end BivPolyWallKit

open LeanQbe.T.Examples.BRep.Proofs.BivPolyWallKit (wall_acbAt_to_acbSlot wall_acbAt_to_arbReads_re
  wall_acbSlot_to_region80 wall_arbAt_mono wall_arbReads_of_arbAt wall_arbSlot_to_region40
  wall_cells24_to_region wall_magSlot_to_region16 wall_region16_to_magSlot wall_region40_to_arbSlot
  wall_region80_to_acbSlot)

/-! ## Private Math, WP, & Heap Helpers -/

private theorem evalZPolyCReal_eq_evalZPolyReal (P : FmpzPoly) (x : CReal) :
    evalZPolyCReal P x = evalZPolyReal P x := by
  induction P with
  | nil => rfl
  | cons c rest ih =>
    simp only [evalZPolyCReal, evalZPolyReal, ih]
    rfl

private theorem evalZPolyC_re_of_real (P : FmpzPoly) (x : CReal) :
    (evalZPolyC P (x, (0 : CReal))).1 = evalZPolyCReal P x := by
  have h1 := evalZPolyC_eq_evalZPolyComplex P (x, (0 : CReal))
  have h2 := evalZPolyComplex_ofReal P x
  have h3 : (x, (0 : CReal)) = CComplex.ofReal x := rfl
  rw [h3] at h1
  rw [h3, h1, h2]
  exact (evalZPolyCReal_eq_evalZPolyReal P x).symm

private def wallOptRegion (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else region p n

private theorem wall_arena_absorb_optRegion {arenaPtr p : BitVec 64} {n : Nat}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ 2 ^ 64) (hArWf : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ wallOptRegion p n ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ R) m := by
  by_cases hp : p = 0#64
  · refine ⟨ar, hArWf, ArenaState.Extends.refl ar, ?_⟩
    unfold wallOptRegion at hm; simp only [hp, ↓reduceIte] at hm; fperm hm
  · unfold wallOptRegion at hm; simp only [hp, ↓reduceIte] at hm
    refine ⟨ar.retire (inRange p n), ArenaState.Wf.retire hArWf, ArenaState.Extends.retire ar _, ?_⟩
    exact arena_absorb_region hn (fperm% hm)

private theorem wp_wall_alloc80 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {arenaPtr : BitVec 64} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) (hArWf : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ R) m)
    (hCont : ∀ p ar' m', ar'.Wf → ar.Extends ar' →
      (FlintArenaAt arenaPtr ar' ⋆ wallOptRegion p 80 ⋆ R) m' → wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) "fmpz_poly_arena_alloc"
      (Arg.var arenaPtr, Arg.imm 80, ()) k) m := by
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar, R, hArWf, hm, ?_⟩
  dsimp only; intro p m' hAl
  have hal80 :
      (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := rfl
  rw [hal80] at hAl
  rcases hAl with ⟨rfl, hm'⟩ | ⟨_, hNe, _, hWf', hExt', hm'⟩
  · exact hCont 0#64 ar m' hArWf (ArenaState.Extends.refl ar)
      (by unfold wallOptRegion; simp only [↓reduceIte]; fperm hm')
  · exact hCont p (ar.bump 80) m' hWf' hExt'
      (by unfold wallOptRegion; simp only [hNe, ↓reduceIte]; fperm hm')

/-! ## 1. `brep_biv_is_zero_wp` (`3`) -/

public theorem brep_biv_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, brepBivIsZeroSpec xs m Q X → Func.wp Γ brep_biv_is_zero.body xs m Q X := by
  dsimp [brep_biv_is_zero]
  rintro ⟨pPtr, ⟨⟩⟩ m Q X ⟨st, F, R, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mB, mR, hu, hd, ⟨_, cPtr, alloc, hLe, h56, hB⟩, hmR⟩
  have hflat : (cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆
      FmpzPolyArrayAt st cPtr F ⋆
      FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length) ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mB, mR, hu, hd, hB, hmR⟩; fperm h0
  unfold Func.wp brep_biv_is_zero_body
  intro ⟨J, ⟨⟩⟩ hCl
  fsteps_straight
  apply wp_ld64; · fperm hflat
  fsteps_straight
  fguard => hEq hNe
  · fsteps_straight
    apply hCl.1 (1#64, ()) m
    have hF0 : F = [] := by
      have h1 := congrArg BitVec.toNat hEq
      have hlt : F.length < 2 ^ 64 := Nat.lt_of_le_of_lt hLe (Nat.lt_trans h56 (by decide))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
      exact List.eq_nil_of_length_eq_zero h1
    simpa [hF0] using hQ
  · fsteps_straight
    apply hCl.1 (0#64, ()) m
    have hFne : F ≠ [] := fun h0 => hNe (by simp [h0])
    simpa [hFne] using hQ

#assert_std3 brep_biv_is_zero_wp

/-! ## 2. `brep_biv_bks_wall_nonzero_wp` (`12`) -/

public theorem brep_biv_bks_wall_nonzero_wp (Γ : Env)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAcbSetArb : Γ.Has "acb_set_arb" acbSetArbFullSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hNonzero : Γ.Has "arb_is_nonzero" arbIsNonzeroFullSpec) :
    ∀ xs m Q X, brepBivBksWallNonzeroSpec xs m Q X →
      Func.wp Γ brep_biv_bks_wall_nonzero.body xs m Q X := by
  dsimp [brep_biv_bks_wall_nonzero]
  rintro ⟨qctxPtr, nzPtr, pPtr, sBoxPtr, prec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, oldNz, P, sBox, R, hStWf, hArWf, hScrPos, hScrEnd, hm, hQ⟩
  unfold Func.wp brep_biv_bks_wall_nonzero_body
  -- Store *nz_out = 0ULL
  obtain ⟨hst0, hm0⟩ := store_cell64 0#64 (fperm% hm : (cell64 nzPtr oldNz ⋆ _) m)
  let m0 := storeMem m i64 nzPtr 0#64
  fsteps_straight; refine wp_st64_imm hst0 ?_; fsteps_straight
  -- Call fmpz_poly_is_zero(p_s)
  apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
  refine ⟨st, P, QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ cell64 nzPtr 0#64 ⋆
    ArbAt st sBoxPtr sBox ⋆ R, hStWf, fperm% hm0, ?_⟩
  by_cases hPnil : P = []
  · simp only [hPnil, ↓reduceIte]; fguard; fsteps_straight
    exact hQ 1#64 0#64 st ar m0 (Or.inr rfl) (Or.inl rfl)
      hStWf (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
      (fun _ h1 => absurd h1 (by decide)) (fperm% hm0)
  · simp only [hPnil, ↓reduceIte]; fguard; fsteps_straight
    -- Unpack QqbarCtxAt qctxPtr st ar scrPtr scrCap
    have hmCtx : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆
        (cell64 nzPtr 0#64 ⋆ FmpzPolyAt st pPtr P ⋆ ArbAt st sBoxPtr sBox ⋆ R)) m0 := fperm% hm0
    rcases sep_iff.mp hmCtx with
      ⟨mC, mRest, huC, hdC, ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScr58, hC⟩, hmRest⟩
    have hFlat0 : (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
        cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆
        cell64 nzPtr 0#64 ⋆ FmpzPolyAt st pPtr P ⋆ ArbAt st sBoxPtr sBox ⋆ R) m0 := by
      have h0 := sep_iff.mpr ⟨mC, mRest, huC, hdC, hC, hmRest⟩; fperm h0
    have hPackCtx : ∀ {st' : PoolState} {ar' : ArenaState} {m' : Mem 64} {R' : Mem 64 → Prop},
        (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
         BiPool.At poolPtr st' ⋆ FlintArenaAt arenaPtr ar' ⋆ region scrPtr scrCap ⋆ R') m' →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ R') m' := by
      intro st' ar' m' R' hm'
      have h1 : ((cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
          cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
          BiPool.At poolPtr st' ⋆ FlintArenaAt arenaPtr ar' ⋆ region scrPtr scrCap) ⋆ R') m' :=
        fperm% hm'
      rcases sep_iff.mp h1 with ⟨ma, mb, hua, hda, hma, hmb⟩
      exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScr58, hma⟩, hmb⟩
    apply wp_ld64; · fperm hFlat0
    fsteps_straight
    apply wp_ld64; · fperm hFlat0
    fsteps_straight
    -- 1st & 2nd arena allocs: zbox (80 B) and ev (80 B)
    refine wp_wall_alloc80 hAlloc hArWf (fperm% hFlat0) fun zbox ar1 m1 hAr1Wf hArExt1 hm1 => ?_
    fsteps_straight
    refine wp_wall_alloc80 hAlloc hAr1Wf (fperm% hm1) fun ev ar2 m2 hAr2Wf hArExt12 hm2 => ?_
    have hArExt2 := ArenaState.Extends.trans hArExt1 hArExt12
    have hEarlyOom : Q (0#64, ()) m2 := by
      obtain ⟨ar3, hAr3Wf, hArExt23, h3⟩ := wall_arena_absorb_optRegion (by decide) hAr2Wf
        (fperm% hm2 : (FlintArenaAt arenaPtr ar2 ⋆ wallOptRegion ev 80 ⋆ _) m2)
      obtain ⟨ar4, hAr4Wf, hArExt34, h4⟩ := wall_arena_absorb_optRegion (by decide) hAr3Wf
        (fperm% h3 : (FlintArenaAt arenaPtr ar3 ⋆ wallOptRegion zbox 80 ⋆ _) m2)
      have hExt04 := ArenaState.Extends.trans hArExt2 (ArenaState.Extends.trans hArExt23 hArExt34)
      have h5 := hPackCtx (m' := m2) (fperm% h4)
      exact hQ 0#64 0#64 st ar4 m2 (Or.inl rfl) (Or.inl rfl)
        hStWf (PoolState.Extends.refl st) hAr4Wf hExt04
        (fun h => absurd h (by decide)) (fperm% h5)
    fsteps_straight
    fguard_ok hEarlyOom => hZbNe
    fguard_ok hEarlyOom => hEvNe
    fsteps_straight
    unfold wallOptRegion at hm2
    simp only [hZbNe, hEvNe, ↓reduceIte] at hm2
    fsep_apply [* wall_region80_to_acbSlot] at hm2
    -- Call acb_set_arb(zbox, s_box)
    apply wp_call_of_spec; apply hAcbSetArb; dsimp only [vals, Arg.val]
    refine ⟨st, sBox, _, hStWf, fperm% hm2, ?_⟩
    intro m3 hm3
    -- Lift FmpzPolyAt st pPtr P -> WithDom (FmpzPolyAtCap st pPtr P allocP) dP
    have hmPDom0 : (FmpzPolyAt st pPtr P ⋆ _) m3 := fperm% hm3
    rcases sep_iff.mp hmPDom0 with ⟨mP, mR3, huP, hdP, ⟨hPn, cP, hsP, tP, hLP, hAP, hDP, hMP⟩, hmR3⟩
    have hCapP : FmpzPolyAtCap st pPtr P (hsP.length + tP.length) mP :=
      ⟨hPn, cP, hsP, tP, hLP, rfl, hAP, hDP, hMP⟩
    obtain ⟨dP, hmPDom⟩ := withDom_intro (sep_iff.mpr ⟨mP, mR3, huP, hdP, hCapP, hmR3⟩)
    -- Pack ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap
    have hLiftArbCtx : ∀ m', (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap) m' →
        ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap m' :=
      fun _ hm' => ⟨hScr58, hScrPos, hScrEnd, fperm% hm'⟩
    have hmArbCtx : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆
        AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st pPtr P (hsP.length + tP.length)) dP ⋆
        AcbAt st zbox (sBox, .ball (RatBall.point 0)) ⋆
        (ArbAt st sBoxPtr sBox ⋆ FlintArenaAt arenaPtr ar2 ⋆
         cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         cell64 nzPtr 0#64 ⋆ R)) m3 := by
      have h1 : ((cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
          cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
          BiPool.At poolPtr st ⋆ region scrPtr scrCap) ⋆ _) m3 := fperm% hmPDom
      have h2 := sep_mono hLiftArbCtx h1; fperm h2
    fsteps_straight
    apply wp_ld64; · fperm hmArbCtx
    fsteps_straight
    -- Call qqbar_eval_poly_acb(qctx->arb, ev, p_s, zbox, prec)
    apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, st, P, hsP.length + tP.length, dP,
      (sBox, .ball (RatBall.point 0)), _, hStWf, hmArbCtx, ?_⟩
    intro rcE st1 vEv m4 hrcE hSt1Wf hStExt1
    have hRetireFinish : ∀ (rcOut nzOut : BitVec 64) (mFin : Mem 64),
        (rcOut = 0#64 ∨ rcOut = 1#64) → (nzOut = 0#64 ∨ nzOut = 1#64) →
        (rcOut = 1#64 → nzOut = 1#64 →
          ∀ s : CReal, ArbVal.contains s sBox → evalZPolyCReal P s ≠ (0 : CReal)) →
        (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆
         AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st1 pPtr P (hsP.length + tP.length)) dP ⋆
         AcbAt st1 zbox (sBox, .ball (RatBall.point 0)) ⋆
         ArbAt st sBoxPtr sBox ⋆ FlintArenaAt arenaPtr ar2 ⋆
         cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         cell64 nzPtr nzOut ⋆ R) mFin →
        Q (rcOut, ()) mFin := by
      intro rcOut nzOut mFin hrcO hnzO hSound hmFin
      have hCapToAt : ∀ {m' : Mem 64},
          FmpzPolyAtCap st1 pPtr P (hsP.length + tP.length) m' → FmpzPolyAt st1 pPtr P m' := by
        rintro _ ⟨h1, c1, hs1, t1, hL1, hA1, hB1, hD1, hM1⟩
        exact ⟨h1, c1, hs1, t1, hL1, hA1.symm ▸ hB1, hD1, by simpa [hA1] using hM1⟩
      have h1 := withDom_elim (fperm% hmFin :
        (WithDom (FmpzPolyAtCap st1 pPtr P (hsP.length + tP.length)) dP ⋆ _) mFin)
      fsep_apply [hCapToAt, wall_arbAt_mono hStExt1, wall_acbAt_to_acbSlot,
        * wall_acbSlot_to_region80] at h1
      have hUnp : (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) mFin := fperm% h1
      rcases sep_iff.mp hUnp with ⟨ma, mb, hua, hda, ⟨_, _, _, hma⟩, hmb⟩
      have hUnpAc := sep_iff.mpr ⟨ma, mb, hua, hda, hma, hmb⟩
      have hOpt1 : (FlintArenaAt arenaPtr ar2 ⋆ wallOptRegion ev 80 ⋆
          (wallOptRegion zbox 80 ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
           BiPool.At poolPtr st1 ⋆ region scrPtr scrCap ⋆
           ArbAt st1 sBoxPtr sBox ⋆ FmpzPolyAt st1 pPtr P ⋆
           cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
           cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
           cell64 nzPtr nzOut ⋆ R)) mFin := by
        unfold wallOptRegion; simp only [hEvNe, hZbNe, ↓reduceIte]; fperm hUnpAc
      obtain ⟨ar3, hAr3Wf, hArExt23, h3⟩ :=
        wall_arena_absorb_optRegion (by decide) hAr2Wf hOpt1
      obtain ⟨ar4, hAr4Wf, hArExt34, h4⟩ :=
        wall_arena_absorb_optRegion (by decide) hAr3Wf
          (fperm% h3 : (FlintArenaAt arenaPtr ar3 ⋆ wallOptRegion zbox 80 ⋆ _) mFin)
      have hExt04 := ArenaState.Extends.trans hArExt2 (ArenaState.Extends.trans hArExt23 hArExt34)
      have hPacked := hPackCtx (st' := st1) (ar' := ar4) (m' := mFin) (fperm% h4)
      exact hQ rcOut nzOut st1 ar4 mFin hrcO hnzO hSt1Wf hStExt1 hAr4Wf hExt04 hSound
        (fperm% hPacked)
    constructor
    · intro hOkE hEvEnc hm4
      fsteps_straight; fguard; fsteps_straight
      -- Unpack ArbCtxPtrs to read poolPtr and call arb_is_nonzero(qctx->poly->pool, &ev->real)
      have hm4Ac : (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) m4 := fperm% hm4
      rcases sep_iff.mp hm4Ac with ⟨mA4, mR4, hu4, hd4, ⟨_, _, _, hA4⟩, hmR4⟩
      have hFlat4 := sep_iff.mpr ⟨mA4, mR4, hu4, hd4, hA4, hmR4⟩
      have hArbReadsEv : ArbReads st1 m4 ev vEv.1 :=
        wall_acbAt_to_arbReads_re (fperm% hFlat4 : (AcbAt st1 ev vEv ⋆ _) m4)
      intro ⟨J, ⟨⟩⟩ hCl
      have hJ : ∀ mFin, Q (1#64, ()) mFin → J () mFin := fun mFin hq => hCl.1 () mFin hq
      fsteps_straight
      apply wp_ld64; · fperm hFlat4
      fsteps_straight
      apply wp_ld64; · fperm hFlat4
      fsteps_straight
      apply wp_call_of_spec; apply hNonzero; dsimp only [vals, Arg.val]
      refine ⟨st1, vEv.1, _, hSt1Wf, hArbReadsEv, fperm% hFlat4, ?_⟩
      intro rcNz hrcNz hNzIff
      have hm4Slot := hm4
      fsep_apply [wall_acbAt_to_acbSlot] at hm4Slot
      rcases hrcNz with rfl | rfl
      · -- arb_is_nonzero returned 0 -> keep *nz_out = 0 and return BREP_OK (1)
        fsteps_straight; fguard; fsteps_straight
        exact hJ m4 (hRetireFinish 1#64 0#64 m4 (Or.inr rfl) (Or.inl rfl)
          (fun _ h1 => absurd h1 (by decide)) (fperm% hm4Slot))
      · -- arb_is_nonzero returned 1 -> store *nz_out = 1 and certify ∀ s ∈ sBox, P(s) ≠ 0!
        have hZeroNotIn : ¬ vEv.1.contains (0 : CReal) := hNzIff.mp rfl
        have hWallSound : ∀ s : CReal, ArbVal.contains s sBox →
            evalZPolyCReal P s ≠ (0 : CReal) := by
          intro s hs hEq0
          have hInZ : AcbVal.contains (s, (0 : CReal)) (sBox, .ball (RatBall.point 0)) := by
            refine ⟨hs, ?_⟩
            unfold ArbVal.contains RatBall.point CReal.inBall; dsimp only
            rw [CReal.ofRat_sub, CReal.ofRat_add]
            have h0 : CReal.ofRat (0 : Rat) = (0 : CReal) := rfl
            rw [h0, CReal.sub_zero, CReal.add_zero]
            exact ⟨CReal.le_refl _, CReal.le_refl _⟩
          have hInEv := hEvEnc (s, (0 : CReal)) hInZ
          have hRe : (evalZPolyC P (s, (0 : CReal))).1 = (0 : CReal) := by
            rw [evalZPolyC_re_of_real, hEq0]
          exact hZeroNotIn (hRe ▸ hInEv.1)
        obtain ⟨hst1, hm5⟩ := store_cell64 1#64 (fperm% hm4Slot : (cell64 nzPtr 0#64 ⋆ _) m4)
        fsteps_straight; fguard; fsteps_straight
        refine wp_st64_imm hst1 ?_; fsteps_straight
        exact hJ _ (hRetireFinish 1#64 1#64 _ (Or.inr rfl) (Or.inr rfl)
          (fun _ _ => hWallSound) (fperm% hm5))
    · intro hOomE hm4
      fsteps_straight; fguard; fsteps_straight
      exact hRetireFinish 0#64 0#64 m4 (Or.inl rfl) (Or.inl rfl)
        (fun h => absurd h (by decide)) (fperm% hm4)

#assert_std3 brep_biv_is_zero_wp
#assert_std3 brep_biv_bks_wall_nonzero_wp

end LeanQbe.T.Examples.BRep.Proofs
