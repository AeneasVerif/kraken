/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NumField
public import LeanQbe.T.Examples.BRep.Spec.NumField
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Proofs.NumFieldMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — Canonical Real Primitive Number Field `ℚ(θ)`
  (`BRep/Proofs/NumFieldWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`sym => fsteps`, `floop_inv`, `fperm`,
`set_option framecalc.check true`, `set_option framecalc.foldPk true`, `<= std3`, `0 sorry`)
WP proofs for all `8` operations in `BRep/Src/NumField.lean` against `BRep/Spec/NumField.lean`:
1. `brep_nf_is_zero_wp`
2. `brep_nf_equal_wp`
3. `brep_nf_add_wp`
4. `brep_nf_sub_wp`
5. `brep_nf_neg_wp`
6. `brep_nf_mul_wp`
7. `brep_nf_inv_wp`
8. `brep_nf_sgn_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.NumField
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Heap, Monotonicity, Region, & Exact-Domain Helpers -/

private theorem nf_sep_lift_l {P P' R : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m0, P m0 → P' m0) (hm : (P ⋆ R) m) : (P' ⋆ R) m :=
  sep_mono h hm

private theorem nf_arfAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArfVal} {m : Mem 64}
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

private theorem nf_arbAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : ArbAt st p v m) : ArbAt st' p v m := by
  rcases hm with ⟨mv, rv, hrel, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨mv, rv, hrel, sep_iff.mpr ⟨m1, m2, hu, hd, nf_arfAt_mono hExt h1, h2⟩⟩

private theorem nf_acbAt_mono {st st' : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : AcbAt st p v m) : AcbAt st' p v m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nf_arbAt_mono hExt h1, nf_arbAt_mono hExt h2⟩

private theorem nf_qqbarIsoAt_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {z : CComplex} {m : Mem 64} (hExt : st.Extends st') (hm : QqbarIsoAt st p P z m) :
    QqbarIsoAt st' p P z m := by
  rcases hm with ⟨enc, hne, hev, hcon, huniq, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨enc, hne, hev, hcon, huniq,
    sep_iff.mpr ⟨m1, m2, hu, hd, FmpzPolyAt.mono hExt h1, nf_acbAt_mono hExt h2⟩⟩

private theorem nf_numFieldAt_mono {st st' : PoolState} {p : BitVec 64} {F : NumFieldRef}
    {m : Mem 64} (hExt : st.Extends st') (hm : NumFieldAt st p F m) :
    NumFieldAt st' p F m := by
  rcases hm with ⟨Pz, hIrred, hDegLt, hsep⟩
  refine ⟨Pz, hIrred, hDegLt, ?_⟩
  have h1 : (FmpqPolyAt st p F.minPoly ⋆
      (QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
       cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)))) m := by fperm hsep
  have h2 := FmpqPolyAt.mono_sep hExt h1
  have h3 : (QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      (FmpqPolyAt st' p F.minPoly ⋆
       cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)))) m := by fperm h2
  have h4 := nf_sep_lift_l (fun _ h => nf_qqbarIsoAt_mono hExt h) h3
  fperm h4

private theorem nf_ctxAt_to_ptrs {ctx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxAt ctx st ar ⋆ R) m) :
    ∃ pool arena : BitVec 64, (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨pool, arena, hm1⟩, hm2⟩
  refine ⟨pool, arena, ?_⟩
  unfold FlintPolyCtxPtrs
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩

private theorem nf_ctxPtrs_to_at {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨pool, arena, hm1⟩, hm2⟩

private theorem nf_fmpqPolyAt_to_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {m : Mem 64} (hm : FmpqPolyAt st p P m) : ∃ alloc, FmpqPolyAtCap st p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail,
    hdnz, hlen, hlt, hden, hdd, hmem⟩
  exact ⟨hs.length + tail.length, cs, den, hd, hn, hz, hg, hP,
    cPtr, hdH, hs, tail, hdnz, hlen, rfl, hlt, hden, hdd, hmem⟩

private theorem nf_fmpqPolyAtCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolyAt st p P m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt, hden,
    hdd, hmem⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, by omega, hden, hdd,
    by simpa [hal] using hmem⟩

private theorem nf_at_to_withDom_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqPolyAt st p P ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hat, hm2⟩
  obtain ⟨alloc, hcap⟩ := nf_fmpqPolyAt_to_atCap hat
  obtain ⟨D, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨alloc, D, hdom⟩

private theorem nf_withDom_atCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) : (FmpqPolyAt st p P ⋆ R) m :=
  nf_sep_lift_l (fun _ h => nf_fmpqPolyAtCap_to_at h) (withDom_elim hm)

private theorem nf_slot_to_withDom_slotCap {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpqPolySlot p ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨alloc, hcap⟩, hm2⟩
  obtain ⟨D, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨alloc, D, hdom⟩

private theorem nf_withDom_slotCap_to_slot {p : BitVec 64} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m) : (FmpqPolySlot p ⋆ R) m :=
  nf_sep_lift_l (fun _ h => ⟨alloc, h⟩) (withDom_elim hm)

private theorem nf_fmpqPolyAtCap_mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hExt : st.Extends st') (hm : FmpqPolyAtCap st p P alloc m) :
    FmpqPolyAtCap st' p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt, hden,
    hdd, hmem⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt,
    BigIntListDenotes.mono hExt hden, BigInt.Denotes.mono hExt hdd, hmem⟩

private theorem nf_withDom_atCap_mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpqPolyAtCap st' p P alloc) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => nf_fmpqPolyAtCap_mono hExt h) hm

private theorem nf_slotCap_atCap_ne {st : PoolState} {p q : BitVec 64} {al1 al2 : Nat}
    {P : FmpqPoly} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p al1) d1 ⋆ WithDom (FmpqPolyAtCap st q P al2) d2 ⋆ R) m) :
    p ≠ q := by
  have h1 : (WithDom (FmpqPolySlotCap p al1) d1 ⋆
      (WithDom (FmpqPolyAtCap st q P al2) d2 ⋆ R)) m := by
    fperm hm
  have h2 := withDom_elim h1
  rcases sep_iff.mp h2 with ⟨m1, m2, hu1, hd1, ⟨c1, hdH1, n1, ws1, _, _, _, h1m⟩, hm2⟩
  have h3 : (WithDom (FmpqPolyAtCap st q P al2) d2 ⋆ (cell64 p c1 ⋆
      cell64 (p + 8#64) hdH1 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n1) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 al1) ⋆ array64 c1 ws1 ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu1, hd1, h1m, hm2⟩
    fperm h0
  have h4 := withDom_elim h3
  rcases sep_iff.mp h4 with ⟨m3, m4, hu2, hd2,
    ⟨_, _, _, _, _, _, _, c2, _, _, _, _, _, _, _, _, _, h3m⟩, hm4⟩
  have h0 := sep_iff.mpr ⟨m3, m4, hu2, hd2, h3m, hm4⟩
  exact cell64_sep_ne (by framecalc using h0 : (cell64 p c1 ⋆ cell64 q c2 ⋆ _) m)

private theorem nf_region32_to_hdr {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 32 ⋆ R) m) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      (cell64 a w0 ⋆ cell64 (a + 8#64) w1 ⋆ cell64 (a + 16#64) w2 ⋆
       cell64 (a + 24#64) w3 ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hr, hm2⟩
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 4 (by decide) hr
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, w3, ?_⟩
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hxs, hm2⟩
  simp only [array64] at h0
  have h1 : a + 8 = a + 8#64 := rfl
  have h2 : a + 8 + 8 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : a + 8 + 8 + 8 = a + 24#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [h3, h2, h1] at h0
  fperm h0

private theorem nf_hdr32_memDom {p w0 w1 w2 w3 : BitVec 64} {m : Mem 64}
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

private theorem nf_fmpqPolySlotCap0_pack {p cPtr hd : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p 0) (inRange p 32) ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd0, hm1, hm2⟩
  have hdom : MemDom (inRange p 32) m1 := nf_hdr32_memDom hm1
  have hcap : FmpqPolySlotCap p 0 m1 := by
    refine ⟨cPtr, hd, 0, [], Nat.le_refl 0, rfl, by decide, ?_⟩
    unfold array64
    fperm hm1
  exact sep_iff.mpr ⟨m1, m2, hu, hd0, ⟨hcap, hdom⟩, hm2⟩

private theorem nf_region32_init_fmpqSlot0 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 32 ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 0#64) i64 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64) i64 (p + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64) i64 (p + 16#64) 0#64)
      i64 (p + 24#64) ∧
    (WithDom (FmpqPolySlotCap p 0) (inRange p 32) ⋆ R)
      (storeMem (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64)
        i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64) := by
  obtain ⟨w0, w1, w2, w3, hmHdr⟩ := nf_region32_to_hdr hm
  obtain ⟨hst0, hm2⟩ := store_cell64 0#64 (by framecalc using hmHdr : (cell64 p w0 ⋆ _) m)
  obtain ⟨hst1, hm3⟩ := store_cell64 3#64
    (by framecalc using hm2 : (cell64 (p + 8#64) w1 ⋆ _) (storeMem m i64 p 0#64))
  obtain ⟨hst2, hm4⟩ := store_cell64 0#64
    (by framecalc using hm3 :
      (cell64 (p + 16#64) w2 ⋆ _) (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64))
  obtain ⟨hst3, hm5⟩ := store_cell64 0#64
    (by framecalc using hm4 :
      (cell64 (p + 24#64) w3 ⋆ _)
        (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64) i64 (p + 16#64) 0#64))
  refine ⟨hst0, hst1, hst2, hst3,
    nf_fmpqPolySlotCap0_pack (cPtr := 0#64) (hd := 3#64) (by fperm hm5)⟩

private theorem nf_fmpqPolyAtCap_load_len {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    P.length < 2 ^ 58 ∧ loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.length) := by
  have h1 := withDom_elim hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd,
    ⟨cs, den, hdp, hn, _, _, hP, cPtr, hdH, hs, tail, _, hlen, hal, hlt, _, _, hm1⟩, hm2⟩
  have hPlen : P.length = cs.length := by rw [hP, qPolyOfZPoly_length hn hdp]
  refine ⟨by omega, ?_⟩
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  rw [← hPlen] at h0
  exact loadVal_cell64 (by
    framecalc using h0 : (cell64 (p + 16#64) (BitVec.ofNat 64 P.length) ⋆ _) m)

private theorem nf_retire_withDom {arena : BitVec 64} {P : Mem 64 → Prop} {D : BitVec 64 → Prop}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arena ar ⋆ WithDom P D ⋆ R) m) :
    (FlintArenaAt arena (ar.retire D) ⋆ R) m := by
  have h1 : (WithDom P D ⋆ (FlintArenaAt arena ar ⋆ R)) m := by fperm hm
  have h2 := withDom_toMemDom h1
  exact arena_absorb_memDom (by fperm h2)

private theorem nf_ctxPtrs_retire_withDom {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {P : Mem 64 → Prop} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom P D ⋆ R) m) :
    (FlintPolyCtxAt ctx st (ar.retire D) ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm
  have h1 := nf_retire_withDom (by fperm hm :
    (FlintArenaAt arena ar ⋆ WithDom P D ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m)
  exact nf_ctxPtrs_to_at (ctx := ctx) (pool := pool) (arena := arena)
    (by unfold FlintPolyCtxPtrs; fperm h1)

/-! ## 2. Exact Zero, Equality, Addition, Subtraction, & Negation (`1`–`5`) -/

public theorem brep_nf_is_zero_wp (Γ : Env)
    (hIsZero : Γ.Has "fmpq_poly_is_zero" fmpqPolyIsZeroSpec) :
    ∀ xs m Q X, brepNfIsZeroSpec xs m Q X → Func.wp Γ brep_nf_is_zero.body xs m Q X := by
  dsimp [brep_nf_is_zero]
  rintro ⟨aPtr, ⟨⟩⟩ m Q X ⟨st, F, A, R, hStWf, hIrred, hAWf, hm, hQ⟩
  unfold Func.wp brep_nf_is_zero_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
      refine ⟨st, A, R, hStWf, hm, ?_⟩
      by_cases hA : A = []
      · simp only [hA, ↓reduceIte]
        exact hQ 1#64 (Or.inr rfl) ⟨fun _ => by subst hA; rfl, fun _ => rfl⟩
      · simp only [hA, ↓reduceIte]
        exact hQ 0#64 (Or.inl rfl)
          ⟨fun h0 => absurd h0 (by decide),
           fun hev => absurd ((nf_eval_eq_zero_iff hIrred hAWf).mp hev) hA⟩

public theorem brep_nf_equal_wp (Γ : Env)
    (hEqual : Γ.Has "fmpq_poly_equal" fmpqPolyEqualSpec) :
    ∀ xs m Q X, brepNfEqualSpec xs m Q X → Func.wp Γ brep_nf_equal.body xs m Q X := by
  dsimp [brep_nf_equal]
  rintro ⟨poolPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, F, A, B, R, hStWf, hIrred, hAWf, hBWf, hm, hQ⟩
  unfold Func.wp brep_nf_equal_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hEqual; dsimp only [vals, Arg.val]
      refine ⟨st, A, B, R, hStWf, hm, ?_⟩
      by_cases hAB : A = B
      · simp only [hAB, ↓reduceIte]
        exact hQ 1#64 (Or.inr rfl) ⟨fun _ => by subst hAB; rfl, fun _ => rfl⟩
      · simp only [hAB, ↓reduceIte]
        exact hQ 0#64 (Or.inl rfl)
          ⟨fun h0 => absurd h0 (by decide),
           fun hev => absurd ((nf_eval_eq_iff hIrred hAWf hBWf).mp hev) hAB⟩

public theorem brep_nf_add_wp (Γ : Env)
    (hAdd : Γ.Has "fmpq_poly_add" fmpqPolyAddSpec) :
    ∀ xs m Q X, brepNfAddSpec xs m Q X → Func.wp Γ brep_nf_add.body xs m Q X := by
  dsimp [brep_nf_add]
  rintro ⟨ctxPtr, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, B, R, hStWf, hArWf, _hIrred, hAWf, hBWf, hm, hQ⟩
  obtain ⟨dRes, hmDom⟩ := withDom_intro
    (by fperm hm : (FmpqPolySlot resPtr ⋆
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R)) m)
  unfold Func.wp brep_nf_add_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val]
      refine ⟨st, ar, A, B, dRes, R, hStWf, hArWf, by fperm hmDom, ?_⟩
      intro rc st' ar' dRes' m' _ hStWf' hStExt hArWf' hArExt _
      constructor
      · intro _ hm'
        have hmOut := withDom_elim (by
          fperm hm' : (WithDom (FmpqPolyAt st' resPtr (qPolyAdd A B)) dRes' ⋆
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' aPtr A ⋆
             FmpqPolyAt st' bPtr B ⋆ R)) m')
        exact (hQ 1#64 st' ar' (qPolyAdd A B) m' (Or.inr rfl) hStWf' hStExt hArWf' hArExt).1
          rfl (nf_add_wf hAWf hBWf) (evalNumFieldElem_add F A B) (by fperm hmOut)
      · intro _ hm'
        have hmOut := withDom_elim (by fperm hm' : (WithDom (FmpqPolySlot resPtr) dRes' ⋆
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R)) m')
        exact (hQ 0#64 st' ar' [] m' (Or.inl rfl) hStWf' hStExt hArWf' hArExt).2
          rfl (by fperm hmOut)

public theorem brep_nf_sub_wp (Γ : Env)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubSpec) :
    ∀ xs m Q X, brepNfSubSpec xs m Q X → Func.wp Γ brep_nf_sub.body xs m Q X := by
  dsimp [brep_nf_sub]
  rintro ⟨ctxPtr, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, B, R, hStWf, hArWf, _hIrred, hAWf, hBWf, hm, hQ⟩
  obtain ⟨dRes, hmDom⟩ := withDom_intro
    (by fperm hm : (FmpqPolySlot resPtr ⋆
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R)) m)
  unfold Func.wp brep_nf_sub_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val]
      refine ⟨st, ar, A, B, dRes, R, hStWf, hArWf, by fperm hmDom, ?_⟩
      intro rc st' ar' dRes' m' _ hStWf' hStExt hArWf' hArExt _
      constructor
      · intro _ hm'
        have hmOut := withDom_elim (by
          fperm hm' : (WithDom (FmpqPolyAt st' resPtr (qPolySub A B)) dRes' ⋆
            (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' aPtr A ⋆
             FmpqPolyAt st' bPtr B ⋆ R)) m')
        exact (hQ 1#64 st' ar' (qPolySub A B) m' (Or.inr rfl) hStWf' hStExt hArWf' hArExt).1
          rfl (nf_sub_wf hAWf hBWf) (evalNumFieldElem_sub F A B) (by fperm hmOut)
      · intro _ hm'
        have hmOut := withDom_elim (by fperm hm' : (WithDom (FmpqPolySlot resPtr) dRes' ⋆
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R)) m')
        exact (hQ 0#64 st' ar' [] m' (Or.inl rfl) hStWf' hStExt hArWf' hArExt).2
          rfl (by fperm hmOut)

public theorem brep_nf_neg_wp (Γ : Env)
    (hNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec) :
    ∀ xs m Q X, brepNfNegSpec xs m Q X → Func.wp Γ brep_nf_neg.body xs m Q X := by
  dsimp [brep_nf_neg]
  rintro ⟨ctxPtr, resPtr, aPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, R, hStWf, hArWf, _hIrred, hAWf, hm, hQ⟩
  obtain ⟨poolPtr, arenaPtr, h1⟩ := nf_ctxAt_to_ptrs (by
    fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆
      (FmpqPolySlot resPtr ⋆ FmpqPolyAt st aPtr A ⋆ R)) m)
  obtain ⟨allocRes, dRes, h2⟩ := nf_slot_to_withDom_slotCap (by
    fperm h1 : (FmpqPolySlot resPtr ⋆
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ FmpqPolyAt st aPtr A ⋆ R)) m)
  obtain ⟨allocA, dA, h3⟩ := nf_at_to_withDom_atCap (by
    fperm h2 : (FmpqPolyAt st aPtr A ⋆
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ R)) m)
  have hne : resPtr ≠ aPtr := nf_slotCap_atCap_ne
    (by fperm h3 : (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R)) m)
  unfold Func.wp brep_nf_neg_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hNeg; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, arenaPtr, st, ar, A, allocRes, allocA, dRes, dA, R, hStWf, hArWf, ?_, ?_⟩
      · unfold FmpqPolyUnaryCapPre; simp only [hne, ↓reduceIte]; fperm h3
      · intro rc st' ar' alloc' dRes' m' _ hStWf' hStExt hArWf' hArExt _ _
        constructor
        · intro _ hm'
          unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm'
          simp only [hne, ↓reduceIte] at hm'
          have h4 := nf_ctxPtrs_to_at (by
            framecalc using hm' : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ _) m')
          have h5 := nf_withDom_atCap_to_at (by
            framecalc using h4 :
              (WithDom (FmpqPolyAtCap st' resPtr (qPolyNeg A) alloc') dRes' ⋆ _) m')
          have h6 := nf_withDom_atCap_to_at (by
            framecalc using h5 : (WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆ _) m')
          exact (hQ 1#64 st' ar' (qPolyNeg A) m' (Or.inr rfl) hStWf' hStExt hArWf' hArExt).1
            rfl (nf_neg_wf hAWf) (evalNumFieldElem_neg F A) (by fperm h6)
        · intro _ hm'
          unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm'
          simp only [hne, ↓reduceIte] at hm'
          have h4 := nf_ctxPtrs_to_at (by
            framecalc using hm' : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ _) m')
          have h5 := nf_withDom_slotCap_to_slot (by
            framecalc using h4 : (WithDom (FmpqPolySlotCap resPtr alloc') dRes' ⋆ _) m')
          have h6 := nf_withDom_atCap_to_at (by
            framecalc using h5 : (WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆ _) m')
          exact (hQ 0#64 st' ar' [] m' (Or.inl rfl) hStWf' hStExt hArWf' hArExt).2
            rfl (by fperm h6)

/-! ## 3. Exact Field Multiplication & Inversion (`6`–`7`) -/

public theorem brep_nf_mul_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec) :
    ∀ xs m Q X, brepNfMulSpec xs m Q X → Func.wp Γ brep_nf_mul.body xs m Q X := by
  dsimp [brep_nf_mul]
  rintro ⟨ctxPtr, nfPtr, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, B, R, hStWf, hArWf, hResNe, hAWf, hBWf, hm, hQ⟩
  have hmNf : (NumFieldAt st nfPtr F ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolySlot resPtr ⋆
      FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmNf with ⟨mNf, mR0, huNf, hdNf, ⟨Pz, hIrred, hDegLt, hmNfBody⟩, hmR0⟩
  have hMge2 : 2 ≤ F.minPoly.length := hIrred.2.1
  have hDegToNat : (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat = F.minPoly.length - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmFlat0 : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolySlot resPtr ⋆
      FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆
      FmpqPolyAt st nfPtr F.minPoly ⋆ QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mNf, mR0, huNf, hdNf, hmNfBody, hmR0⟩
    fperm h0
  obtain ⟨poolPtr, arenaPtr, hCtx⟩ := nf_ctxAt_to_ptrs
    (by framecalc using hmFlat0 : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  obtain ⟨allocRes, dRes, hRes⟩ := nf_slot_to_withDom_slotCap
    (by framecalc using hCtx : (FmpqPolySlot resPtr ⋆ _) m)
  obtain ⟨allocA, dA, hA⟩ := nf_at_to_withDom_atCap
    (by framecalc using hRes : (FmpqPolyAt st aPtr A ⋆ _) m)
  obtain ⟨allocB, dB, hB⟩ := nf_at_to_withDom_atCap
    (by framecalc using hA : (FmpqPolyAt st bPtr B ⋆ _) m)
  obtain ⟨allocM, dM, hM⟩ := nf_at_to_withDom_atCap
    (by framecalc using hB : (FmpqPolyAt st nfPtr F.minPoly ⋆ _) m)
  have hRepackNf : ∀ {st1 : PoolState} {m1 : Mem 64} {R1 : Mem 64 → Prop},
      st.Extends st1 →
      (WithDom (FmpqPolyAtCap st1 nfPtr F.minPoly allocM) dM ⋆
       QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
       cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R1) m1 →
      (NumFieldAt st1 nfPtr F ⋆ R1) m1 := by
    intro st1 m1 R1 hExt hm1
    have h1 := nf_withDom_atCap_to_at (by framecalc using hm1 :
      (WithDom (FmpqPolyAtCap st1 nfPtr F.minPoly allocM) dM ⋆ _) m1)
    have h2 : (QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        (FmpqPolyAt st1 nfPtr F.minPoly ⋆
         cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R1)) m1 := by fperm h1
    have h3 := nf_sep_lift_l (fun _ h => nf_qqbarIsoAt_mono hExt h) h2
    have h4 : ((FmpqPolyAt st1 nfPtr F.minPoly ⋆
        QqbarIsoAt st1 (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆ R1) m1 := by fperm h3
    exact nf_sep_lift_l (fun _ h => ⟨Pz, hIrred, hDegLt, h⟩) h4
  have hLdDeg : loadVal m i64 (nfPtr + 136#64) = some (BitVec.ofNat 64 (F.minPoly.length - 1)) :=
    loadVal_cell64 (by framecalc using hM : (cell64 (nfPtr + 136#64) _ ⋆ _) m)
  unfold Func.wp brep_nf_mul_body
  wp_unfold
  refine ⟨BitVec.ofNat 64 (F.minPoly.length - 1), hLdDeg, ?_⟩
  constructor
  · -- Fast path: `nf->deg <= 1`, so `F.minPoly.length = 2` and `deg(a * b) < 1`.
    intro hdegLe1
    have hMle2 : F.minPoly.length ≤ 2 := by
      have h1 : (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat ≤ 1 := by c0_grind
      rw [hDegToNat] at h1; omega
    apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB,
      WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
      QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
      hStWf, hArWf, by fperm hM, ?_⟩
    dsimp only
    intro rc st1 ar1 allocRes' dRes' m1 _ hSt1Wf hStExt1 hAr1Wf hArExt1 _ _
    constructor
    · intro _ hm1
      wp_unfold
      have h1 := nf_ctxPtrs_to_at (by
        framecalc using hm1 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ _) m1)
      have h2 := nf_withDom_atCap_to_at (by
        framecalc using h1 :
          (WithDom (FmpqPolyAtCap st1 resPtr (qPolyMul A B) allocRes') dRes' ⋆ _) m1)
      have h3 := nf_withDom_atCap_to_at (by
        framecalc using h2 : (WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆ _) m1)
      have h4 := nf_withDom_atCap_to_at (by
        framecalc using h3 : (WithDom (FmpqPolyAtCap st1 bPtr B allocB) dB ⋆ _) m1)
      have h5 := nf_withDom_atCap_mono_sep hStExt1
        (by framecalc using h4 : (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m1)
      have h6 := hRepackNf (m1 := m1) hStExt1 (by framecalc using h5)
      exact (hQ 1#64 st1 ar1 (qPolyMul A B) m1 (Or.inr rfl) hSt1Wf hStExt1 hAr1Wf hArExt1).1
        rfl (nf_mul_deg1_wf hIrred hMle2 hAWf hBWf) (evalNumFieldElem_mul F A B) (by fperm h6)
    · intro _ hm1
      wp_unfold
      have h1 := nf_ctxPtrs_to_at (by
        framecalc using hm1 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ _) m1)
      have h2 := nf_withDom_slotCap_to_slot (by
        framecalc using h1 : (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m1)
      have h3 := nf_withDom_atCap_to_at (by
        framecalc using h2 : (WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆ _) m1)
      have h4 := nf_withDom_atCap_to_at (by
        framecalc using h3 : (WithDom (FmpqPolyAtCap st1 bPtr B allocB) dB ⋆ _) m1)
      have h5 := nf_withDom_atCap_mono_sep hStExt1
        (by framecalc using h4 : (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m1)
      have h6 := hRepackNf (m1 := m1) hStExt1 (by framecalc using h5)
      exact (hQ 0#64 st1 ar1 [] m1 (Or.inl rfl) hSt1Wf hStExt1 hAr1Wf hArExt1).2
        rfl (by fperm h6)
  · -- General case: `nf->deg >= 2`, allocate temporary `prod` from `ctx->arena`.
    intro _hdegGt1
    have hUnpCtx : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
        WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
        WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆
        WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m := by
      unfold FlintPolyCtxPtrs at hM; fperm hM
    have hLdAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
      loadVal_cell64 (by framecalc using hUnpCtx)
    refine ⟨arenaPtr, hLdAr, ?_⟩
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
    refine ⟨ar, cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆
      WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
      QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
      hArWf, by fperm hUnpCtx, ?_⟩
    dsimp only
    intro prod m1 hAllocRes
    have hal32 :
        (((if (32 : BitVec 64).toNat = 0 then 8 else (32 : BitVec 64).toNat) + 7) / 8) * 8 =
        32 := rfl
    rw [hal32] at hAllocRes
    rcases hAllocRes with ⟨rfl, hm1⟩ | ⟨_, hProdNe, _, hAr1Wf, hArExt1, hm1⟩
    · -- `prod == 0`: OOM immediately
      wp_unfold
      refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      have h1 := nf_ctxPtrs_to_at (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr)
        (by unfold FlintPolyCtxPtrs; framecalc using hm1 :
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m1)
      have h2 := nf_withDom_slotCap_to_slot (by
        framecalc using h1 : (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m1)
      have h3 := nf_withDom_atCap_to_at (by
        framecalc using h2 : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m1)
      have h4 := nf_withDom_atCap_to_at (by
        framecalc using h3 : (WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆ _) m1)
      have h5 := hRepackNf (m1 := m1) (PoolState.Extends.refl st) (by framecalc using h4)
      exact (hQ 0#64 st ar [] m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hArWf
        (ArenaState.Extends.refl ar)).2 rfl (by fperm h5)
    · -- `prod != 0`: initialize `prod = {0, 3, 0, 0}` and call `fmpq_poly_mul(ctx, prod, a, b)`
      let ar1 := ar.bump 32
      obtain ⟨hst0, hst1, hst2, hst3, hmProdSlot⟩ := nf_region32_init_fmpqSlot0
        (by framecalc using hm1 : (region prod 32 ⋆ _) m1)
      wp_unfold
      refine ⟨fun h0 => absurd h0 hProdNe, fun _ => ⟨hst0, hst1, hst2, hst3, ?_⟩⟩
      apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, arenaPtr, st, ar1, A, B, 0, allocA, allocB, inRange prod 32, dA, dB,
        WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
        WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
        hStWf, hAr1Wf, by unfold FlintPolyCtxPtrs; framecalc using hmProdSlot, ?_⟩
      dsimp only
      intro rcMul st2 ar2 allocP dProd' m6 _ hSt2Wf hStExt2 hAr2Wf hArExt2 _ _
      have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt2
      constructor
      · intro _ hm6
        -- `fmpq_poly_mul` succeeded: `P = qPolyMul A B` in `prod`
        let P := qPolyMul A B
        obtain ⟨hPLt, hLdPLen⟩ := nf_fmpqPolyAtCap_load_len
          (by framecalc using hm6 : (WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆ _) m6)
        have hLdDeg6 : loadVal m6 i64 (nfPtr + 136#64) =
            some (BitVec.ofNat 64 (F.minPoly.length - 1)) :=
          loadVal_cell64 (by framecalc using hm6 : (cell64 (nfPtr + 136#64) _ ⋆ _) m6)
        wp_unfold
        refine ⟨fun h0 => absurd h0 (by decide), fun _ =>
          ⟨BitVec.ofNat 64 P.length, hLdPLen,
           BitVec.ofNat 64 (F.minPoly.length - 1), hLdDeg6, ?_⟩⟩
        constructor
        · -- `prod->length <= nf->deg`: call `fmpq_poly_set(ctx->arena, res, prod)`
          intro hPLeDeg
          have hPLtM : P.length < F.minPoly.length := by
            have h1 : (BitVec.ofNat 64 P.length).toNat ≤
                (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat := by c0_grind
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hDegToNat] at h1
            omega
          have hUnp6 : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
              BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr ar2 ⋆
              WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆
              WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
              WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
              WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆
              WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
              QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
              cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m6 := by
            unfold FlintPolyCtxPtrs at hm6; fperm hm6
          have hLdAr6 : loadVal m6 i64 (ctxPtr + 8#64) = some arenaPtr :=
            loadVal_cell64 (by framecalc using hUnp6)
          have hResNeProd : resPtr ≠ prod := nf_slotCap_atCap_ne
            (by framecalc using hUnp6 : (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
              WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆ _) m6)
          refine ⟨arenaPtr, hLdAr6, ?_⟩
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
          refine ⟨st2, ar2, P, allocRes, allocP, dRes, dProd',
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
            WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
            WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆
            WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
            QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
            cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
            hSt2Wf, hAr2Wf, ?_, ?_⟩
          · unfold FmpqPolyUnaryCapPre; simp only [hResNeProd, ↓reduceIte]; fperm hUnp6
          · dsimp only
            intro rcSet ar3 allocRes' dRes' m7 _ hAr3Wf hArExt3 _ _
            let arRet := ar3.retire dProd'
            have hArRetWf : arRet.Wf := ArenaState.Wf.retire hAr3Wf
            have hArRetExt : ar.Extends arRet :=
              ArenaState.Extends.trans hArExt02
                (ArenaState.Extends.trans hArExt3 (ArenaState.Extends.retire ar3 dProd'))
            constructor
            · intro _ hm7
              wp_unfold
              unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm7
              simp only [hResNeProd, ↓reduceIte] at hm7
              have hRet := nf_retire_withDom (by
                framecalc using hm7 :
                  (FlintArenaAt arenaPtr ar3 ⋆
                   WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆ _) m7)
              have h1 := nf_ctxPtrs_to_at (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr)
                (by unfold FlintPolyCtxPtrs; framecalc using hRet :
                  (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st2 arRet ⋆ _) m7)
              have h2 := nf_withDom_atCap_to_at (by framecalc using h1 :
                (WithDom (FmpqPolyAtCap st2 resPtr P allocRes') dRes' ⋆ _) m7)
              have h3 := nf_withDom_atCap_to_at (by framecalc using h2 :
                (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m7)
              have h4 := nf_withDom_atCap_to_at (by framecalc using h3 :
                (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m7)
              have h5 := nf_withDom_atCap_mono_sep hStExt2 (by
                framecalc using h4 : (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m7)
              have h6 := hRepackNf (m1 := m7) hStExt2 (by framecalc using h5)
              exact (hQ 1#64 st2 arRet P m7 (Or.inr rfl) hSt2Wf hStExt2 hArRetWf hArRetExt).1
                rfl ⟨qPolyIsNormal_mul A B, hPLtM⟩ (evalNumFieldElem_mul F A B) (by fperm h6)
            · intro _ hm7
              wp_unfold
              unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm7
              simp only [hResNeProd, ↓reduceIte] at hm7
              have hRet := nf_retire_withDom (by
                framecalc using hm7 :
                  (FlintArenaAt arenaPtr ar3 ⋆
                   WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆ _) m7)
              have h1 := nf_ctxPtrs_to_at (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr)
                (by unfold FlintPolyCtxPtrs; framecalc using hRet :
                  (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st2 arRet ⋆ _) m7)
              have h2 := nf_withDom_slotCap_to_slot (by framecalc using h1 :
                (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m7)
              have h3 := nf_withDom_atCap_to_at (by framecalc using h2 :
                (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m7)
              have h4 := nf_withDom_atCap_to_at (by framecalc using h3 :
                (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m7)
              have h5 := nf_withDom_atCap_mono_sep hStExt2 (by
                framecalc using h4 : (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m7)
              have h6 := hRepackNf (m1 := m7) hStExt2 (by framecalc using h5)
              exact (hQ 0#64 st2 arRet [] m7 (Or.inl rfl) hSt2Wf hStExt2 hArRetWf hArRetExt).2
                rfl (by fperm h6)
        · -- `prod->length > nf->deg`: call `fmpq_poly_rem(ctx, res, prod, &nf->min_poly)`
          intro _hPGtDeg
          have hm6M := nf_withDom_atCap_mono_sep hStExt2
            (by framecalc using hm6 : (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m6)
          apply wp_call_of_spec; apply hRem; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, arenaPtr, st2, ar2, P, F.minPoly,
            allocRes, allocP, allocM, dRes, dProd', dM,
            WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
            WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆
            QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
            cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
            hSt2Wf, hAr2Wf, hResNe, by fperm hm6M, ?_⟩
          dsimp only
          intro rcRem st3 ar3 allocRes' dRes' m7 _ hSt3Wf hStExt23 hAr3Wf hArExt23 _ _
          have hStExt03 := PoolState.Extends.trans hStExt2 hStExt23
          let arRet := ar3.retire dProd'
          have hArRetWf : arRet.Wf := ArenaState.Wf.retire hAr3Wf
          have hArRetExt : ar.Extends arRet :=
            ArenaState.Extends.trans hArExt02
              (ArenaState.Extends.trans hArExt23 (ArenaState.Extends.retire ar3 dProd'))
          constructor
          · intro _ Rp ⟨Qp, hdiv⟩ hm7
            wp_unfold
            have h1 := nf_ctxPtrs_retire_withDom (by framecalc using hm7 :
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆
               WithDom (FmpqPolyAtCap st3 prod P allocP) dProd' ⋆ _) m7)
            have h2 := nf_withDom_atCap_to_at (by framecalc using h1 :
              (WithDom (FmpqPolyAtCap st3 resPtr Rp allocRes') dRes' ⋆ _) m7)
            have h3 := nf_withDom_atCap_mono_sep hStExt23
              (by framecalc using h2 : (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m7)
            have h4 := nf_withDom_atCap_to_at h3
            have h5 := nf_withDom_atCap_mono_sep hStExt23
              (by framecalc using h4 : (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m7)
            have h6 := nf_withDom_atCap_to_at h5
            have h7 := hRepackNf (m1 := m7) hStExt03 (by framecalc using h6)
            obtain ⟨hRwf, hRev⟩ := nf_mul_rem_sound hIrred hdiv
            exact (hQ 1#64 st3 arRet Rp m7 (Or.inr rfl) hSt3Wf hStExt03 hArRetWf hArRetExt).1
              rfl hRwf hRev (by fperm h7)
          · intro _ hm7
            wp_unfold
            have h1 := nf_ctxPtrs_retire_withDom (by framecalc using hm7 :
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆
               WithDom (FmpqPolyAtCap st3 prod P allocP) dProd' ⋆ _) m7)
            have h2 := nf_withDom_slotCap_to_slot (by framecalc using h1 :
              (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m7)
            have h3 := nf_withDom_atCap_mono_sep hStExt23
              (by framecalc using h2 : (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m7)
            have h4 := nf_withDom_atCap_to_at h3
            have h5 := nf_withDom_atCap_mono_sep hStExt23
              (by framecalc using h4 : (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m7)
            have h6 := nf_withDom_atCap_to_at h5
            have h7 := hRepackNf (m1 := m7) hStExt03 (by framecalc using h6)
            exact (hQ 0#64 st3 arRet [] m7 (Or.inl rfl) hSt3Wf hStExt03 hArRetWf hArRetExt).2
              rfl (by fperm h7)
      · intro _ hm6
        -- `fmpq_poly_mul` returned OOM: retire `dProd'` into `ar2` and return `0#64`.
        let arRet := ar2.retire dProd'
        have hArRetWf : arRet.Wf := ArenaState.Wf.retire hAr2Wf
        have hArRetExt : ar.Extends arRet :=
          ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dProd')
        wp_unfold
        refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
        have h1 := nf_ctxPtrs_retire_withDom (by framecalc using hm6 :
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆
           WithDom (FmpqPolySlotCap prod allocP) dProd' ⋆ _) m6)
        have h2 := nf_withDom_slotCap_to_slot (by framecalc using h1 :
          (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m6)
        have h3 := nf_withDom_atCap_to_at (by framecalc using h2 :
          (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m6)
        have h4 := nf_withDom_atCap_to_at (by framecalc using h3 :
          (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m6)
        have h5 := nf_withDom_atCap_mono_sep hStExt2
          (by framecalc using h4 : (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m6)
        have h6 := hRepackNf (m1 := m6) hStExt2 (by framecalc using h5)
        exact (hQ 0#64 st2 arRet [] m6 (Or.inl rfl) hSt2Wf hStExt2 hArRetWf hArRetExt).2
          rfl (by fperm h6)

public theorem brep_nf_inv_wp (Γ : Env)
    (hIsZero : Γ.Has "fmpq_poly_is_zero" fmpqPolyIsZeroSpec)
    (hInvmod : Γ.Has "fmpq_poly_invmod" fmpqPolyInvmodCapSpec) :
    ∀ xs m Q X, brepNfInvSpec xs m Q X → Func.wp Γ brep_nf_inv.body xs m Q X := by
  dsimp [brep_nf_inv]
  rintro ⟨ctxPtr, nfPtr, resPtr, aPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, R, hStWf, hArWf, hResNe, hAWf, hm, hQ⟩
  unfold Func.wp brep_nf_inv_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
      refine ⟨st, A, FlintPolyCtxAt ctxPtr st ar ⋆ NumFieldAt st nfPtr F ⋆ FmpqPolySlot resPtr ⋆ R,
        hStWf, by fperm hm, ?_⟩
      wp_unfold
      by_cases hA : A = []
      · simp only [hA, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h0 => absurd h0 (by decide)⟩
        exact (hQ 3#64 st ar [] m (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st)
          hArWf (ArenaState.Extends.refl ar) (fun _ => by subst hA; rfl)).2
          (by decide) hm
      · simp only [hA, ↓reduceIte]
        refine ⟨fun hne => absurd rfl hne, fun _ => ?_⟩
        have hmNf : (NumFieldAt st nfPtr F ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolySlot resPtr ⋆
            FmpqPolyAt st aPtr A ⋆ R)) m := by fperm hm
        rcases sep_iff.mp hmNf with ⟨mNf, mR0, huNf, hdNf, ⟨Pz, hIrred, hDegLt, hmNfBody⟩, hmR0⟩
        have hmFlat : (FmpqPolySlot resPtr ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆
            FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆
            QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
            cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R)) m := by
          have h0 := sep_iff.mpr ⟨mNf, mR0, huNf, hdNf, hmNfBody, hmR0⟩
          fperm h0
        obtain ⟨dRes, hmDom⟩ := withDom_intro hmFlat
        apply wp_call_of_spec; apply hInvmod; dsimp only [vals, Arg.val]
        refine ⟨hResNe, st, ar, A, F.minPoly, dRes,
          QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
          cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
          hStWf, hArWf, by fperm hmDom, ?_⟩
        intro rc st' ar' dRes' m' _ hStWf' hStExt hArWf' hArExt _
        have hPackNf : ∀ {R1 : Mem 64 → Prop},
            (FmpqPolyAt st' nfPtr F.minPoly ⋆
             QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
             cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R1) m' →
            (NumFieldAt st' nfPtr F ⋆ R1) m' := by
          intro R1 hm1
          have h1 : (QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
              (FmpqPolyAt st' nfPtr F.minPoly ⋆
               cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R1)) m' := by
            fperm hm1
          have h2 := nf_sep_lift_l (fun _ h => nf_qqbarIsoAt_mono hStExt h) h1
          have h3 : ((FmpqPolyAt st' nfPtr F.minPoly ⋆
              QqbarIsoAt st' (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
              cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆ R1) m' := by
            fperm h2
          exact nf_sep_lift_l (fun _ h => ⟨Pz, hIrred, hDegLt, h⟩) h3
        constructor
        · intro _ Inv hInv hm'
          have h1 := withDom_elim (by
            framecalc using hm' : (WithDom (FmpqPolyAt st' resPtr Inv) dRes' ⋆ _) m')
          have h2 := hPackNf (by framecalc using h1)
          obtain ⟨hIwf, hIev⟩ := nf_invmod_sound hIrred hInv
          exact (hQ 1#64 st' ar' Inv m' (Or.inr (Or.inl rfl)) hStWf' hStExt hArWf' hArExt
            (fun h => absurd h (by decide))).1 rfl hIwf hIev (by fperm h2)
        · intro _ hm'
          have h1 := withDom_elim (by
            framecalc using hm' : (WithDom (FmpqPolySlot resPtr) dRes' ⋆ _) m')
          have h2 := hPackNf (by framecalc using h1)
          exact (hQ 0#64 st' ar' [] m' (Or.inl rfl) hStWf' hStExt hArWf' hArExt
            (fun h => absurd h (by decide))).2 (by decide) (by fperm h2)

/-! ## 4. Exact Certified Sign (`8`: `brep_nf_sgn_wp`) & Segment Certificate -/

private theorem nf_inRange_eq_base_eq {a b : BitVec 64} {n : Nat}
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

private theorem nf_region16_to_magSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) :
    MagSlot p m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 2 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, ?_⟩
  simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  rw [h1] at hxs
  fperm hxs

private theorem nf_magSlot_to_region16 {p : BitVec 64} {m : Mem 64} (hm : MagSlot p m) :
    region p 16 m := by
  rcases hm with ⟨w0, w1, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region h1, cell64_to_region h2⟩

private theorem nf_region24_to_cells {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩
  simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  have h2 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h1] at hxs
  fperm hxs

private theorem nf_cells24_to_region {p w0 w1 w2 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m) : region p 24 m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ cell64 (p + 16#64) w2) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m01, m2, hu, hd, h01, h2⟩
  rcases sep_iff.mp h01 with ⟨m0, m1, hu0, hd0, hc0, hc1⟩
  have hr01 : region p 16 m01 := by
    rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨m0, m1, hu0, hd0, cell64_to_region hc0, cell64_to_region hc1⟩
  rw [show (24 : Nat) = 16 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m01, m2, hu, hd, hr01, cell64_to_region h2⟩

private theorem nf_region40_to_arbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nf_region24_to_cells h1, nf_region16_to_magSlot h2⟩

private theorem nf_arbSlot_to_region40 {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    region p 40 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1⟩, h2⟩
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nf_cells24_to_region h1, nf_magSlot_to_region16 h2⟩

private theorem nf_region80_to_acbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 80 m) :
    AcbSlot p m := by
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nf_region40_to_arbSlot h1, nf_region40_to_arbSlot h2⟩

private theorem nf_acbSlot_to_region80 {p : BitVec 64} {m : Mem 64} (hm : AcbSlot p m) :
    region p 80 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nf_arbSlot_to_region40 h1, nf_arbSlot_to_region40 h2⟩

private theorem nf_arbAt_to_slot {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ArbSlot p m := by
  rcases hm with ⟨_, _, _, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, _, h1⟩, ⟨m0, e0, _, _, h2⟩⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1⟩, ⟨m0, e0, h2⟩⟩

private theorem nf_acbAt_to_slot {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : AcbSlot p m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nf_arbAt_to_slot h1, nf_arbAt_to_slot h2⟩

private theorem nf_arbReads_of_arbAt {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : ArbReads st m p v := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hsep⟩, hm2⟩
  rcases sep_iff.mp hsep with ⟨mA, mM, huA, hdA, ⟨mant, exp, spec, hwf, hcells⟩, hMag⟩
  have hFlat : (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆
      MagAt (p + 24#64) rv ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mA, mM, huA, hdA, hcells, hMag⟩, hm2⟩
    fperm h0
  exact ⟨mv, rv, hrel,
    ⟨mant, exp, spec, hwf,
      loadVal_cell64 (by framecalc using hFlat),
      loadVal_cell64 (by framecalc using hFlat),
      loadVal_cell64 (by framecalc using hFlat)⟩,
    ⟨cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆ R, by fperm hFlat⟩⟩

private theorem nf_arbReads_of_acbAt_fst {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : ArbReads st m p v.1 := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, hm2⟩
  rcases sep_iff.mp h1 with ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩
  have h0 : (ArbAt st p v.1 ⋆ (ArbAt st (p + 40#64) v.2 ⋆ R)) m := by
    have h := sep_iff.mpr
      ⟨m1a.union m1b, m2, hu, hd, sep_iff.mpr ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩, hm2⟩
    fperm h
  exact nf_arbReads_of_arbAt h0

private theorem nf_numFieldAt_unpack {st : PoolState} {p : BitVec 64} {F : NumFieldRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (NumFieldAt st p F ⋆ R) m) :
    ∃ (Pz : FmpzPoly) (enc0 : AcbVal),
      NumFieldIrred F ∧ F.minPoly.length - 1 < 2 ^ 56 ∧
      Pz ≠ [] ∧ evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0) ∧
      enc0.contains (F.theta, (0 : CReal)) ∧
      (∀ w : CComplex, enc0.contains w → evalZPolyC Pz w = (0, 0) → w = (F.theta, (0 : CReal))) ∧
      (FmpzPolyAt st (p + 32#64) Pz ⋆ AcbAt st (p + 56#64) enc0 ⋆
       FmpqPolyAt st p F.minPoly ⋆
       cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mNf, mR0, huNf, hdNf, ⟨Pz, hIrred, hDegLt, hmNfBody⟩, hmR0⟩
  have hmQq : (QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      (FmpqPolyAt st p F.minPoly ⋆
       cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mNf, mR0, huNf, hdNf, hmNfBody, hmR0⟩
    fperm h0
  rcases sep_iff.mp hmQq with ⟨mQq, mR1, huQq, hdQq,
    ⟨enc0, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, hmQqBody⟩, hmR1⟩
  have h56 : (p + 32#64) + 24#64 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [h56] at hmQqBody
  refine ⟨Pz, enc0, hIrred, hDegLt, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, ?_⟩
  have h0 := sep_iff.mpr ⟨mQq, mR1, huQq, hdQq, hmQqBody, hmR1⟩
  fperm h0

private theorem nf_fmpzPolyAt_to_withDom_atCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hAt, hm2⟩
  obtain ⟨alloc, hCap⟩ := fmpzPolyAt_to_atCap hAt
  obtain ⟨D, hDom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hCap, hm2⟩)
  exact ⟨alloc, D, hDom⟩

private theorem nf_withDom_fmpzAtCap_mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (WithDom (FmpzPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st' p P alloc) D ⋆ R) m :=
  withDom_mono_pred (P' := FmpzPolyAtCap st' p P alloc) (fun _ h => FmpzPolyAtCap.mono hExt h) hm

private def nfOptRegion (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else region p n

private theorem nf_arena_absorb_optRegion {arena p : BitVec 64} {n : Nat} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : n ≤ 2 ^ 64) (hArWf : ar.Wf)
    (hm : (FlintArenaAt arena ar ⋆ nfOptRegion p n ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arena ar' ⋆ R) m := by
  unfold nfOptRegion at hm
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm
    exact ⟨ar, hArWf, ArenaState.Extends.refl ar, by fperm hm⟩
  · simp only [hp, ↓reduceIte] at hm
    exact ⟨ar.retire (inRange p n), ArenaState.Wf.retire hArWf,
      ArenaState.Extends.retire ar _, arena_absorb_region hn hm⟩

private theorem nf_borrow_num_view {st : PoolState} {numView aPtr cPtr : BitVec 64} {cs : FmpzPoly}
    {hs tail : List (BitVec 64)} {allocA : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hNorm : zPolyIsNormal cs) (hHsLen : hs.length = cs.length)
    (hAllocEq : hs.length + tail.length = allocA) (hAllocLt : allocA < 2 ^ 58)
    (hDen : BigIntListDenotes st hs cs)
    (hm : (region numView 24 ⋆ array64 cPtr (hs ++ tail) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R) m) :
    storeOk m i64 numView ∧
    storeOk (storeMem m i64 numView cPtr) i64 (numView + 8#64) ∧
    loadVal (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
      (BitVec.ofNat 64 cs.length)) i64 (aPtr + 24#64) = some (BitVec.ofNat 64 allocA) ∧
    storeOk (storeMem (storeMem m i64 numView cPtr)
      i64 (numView + 8#64) (BitVec.ofNat 64 cs.length))
      i64 (numView + 16#64) ∧
    (∀ k : BitVec 64, ¬ (inRange numView 24 k ∧ inRange cPtr (8 * allocA) k)) ∧
    (WithDom (FmpzPolyAtCap st numView cs allocA)
      (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)
      (storeMem (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
        (BitVec.ofNat 64 cs.length)) i64 (numView + 16#64) (BitVec.ofNat 64 allocA)) := by
  have hPair : ((region numView 24 ⋆ array64 cPtr (hs ++ tail)) ⋆
      (cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hPair with ⟨mV0, mR, huV0, hdV0, hV0, hmR⟩
  rcases sep_iff.mp hV0 with ⟨mHdr0, mArr0, huHA, hdHA, hHdr0, hArr0⟩
  have hDisj : ∀ k : BitVec 64, ¬ (inRange numView 24 k ∧ inRange cPtr (8 * allocA) k) := by
    intro k ⟨hk1, hk2⟩
    have hm1 : k ∈ mHdr0 := (region_to_memDom (by decide) hHdr0 k).mpr hk1
    have hArrReg : region cPtr (8 * allocA) mArr0 := by
      have hlen : (hs ++ tail).length = allocA := by simp [hAllocEq]
      simpa [hlen] using array64_to_region (by simp [hAllocEq]; omega) hArr0
    have hm2 : k ∈ mArr0 := (region_to_memDom (by omega) hArrReg k).mpr hk2
    have hmem := eq_empty_iff_forall_not_mem.mp hdHA k
    exact hmem (by rw [inter_eq, mem_inter_iff]; exact ⟨hm1, hm2⟩)
  obtain ⟨w0, w1, w2, hCells0⟩ := nf_region24_to_cells hHdr0
  have hFlat : (cell64 numView w0 ⋆ cell64 (numView + 8#64) w1 ⋆ cell64 (numView + 16#64) w2 ⋆
      array64 cPtr (hs ++ tail) ⋆ cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R) m := by
    have h0 := sep_iff.mpr
      ⟨mV0, mR, huV0, hdV0, sep_iff.mpr ⟨mHdr0, mArr0, huHA, hdHA, hCells0, hArr0⟩, hmR⟩
    fperm h0
  obtain ⟨hst0, hm1⟩ := store_cell64 cPtr (by framecalc using hFlat : (cell64 numView w0 ⋆ _) m)
  obtain ⟨hst1, hm2⟩ := store_cell64 (BitVec.ofNat 64 cs.length)
    (by framecalc using hm1 : (cell64 (numView + 8#64) w1 ⋆ _) (storeMem m i64 numView cPtr))
  have hLdAlloc : loadVal (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
      (BitVec.ofNat 64 cs.length)) i64 (aPtr + 24#64) = some (BitVec.ofNat 64 allocA) :=
    loadVal_cell64 (by framecalc using hm2 : (cell64 (aPtr + 24#64) _ ⋆ _)
      (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64) (BitVec.ofNat 64 cs.length)))
  obtain ⟨hst2, hm3⟩ := store_cell64 (BitVec.ofNat 64 allocA)
    (by framecalc using hm2 : (cell64 (numView + 16#64) w2 ⋆ _)
      (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64) (BitVec.ofNat 64 cs.length)))
  refine ⟨hst0, hst1, hLdAlloc, hst2, hDisj, ?_⟩
  let m3 := storeMem (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
    (BitVec.ofNat 64 cs.length)) i64 (numView + 16#64) (BitVec.ofNat 64 allocA)
  have hGroup : (((cell64 numView cPtr ⋆ cell64 (numView + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (numView + 16#64) (BitVec.ofNat 64 allocA)) ⋆ array64 cPtr (hs ++ tail)) ⋆
      (cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) m3 := by
    fperm hm3
  rcases sep_iff.mp hGroup with ⟨mV, mR', huV, hdV, hV, hmR'⟩
  rcases sep_iff.mp hV with ⟨mH, mA, rfl, hdHA', hH, hA⟩
  have hDomH : MemDom (inRange numView 24) mH :=
    region_to_memDom (by decide) (nf_cells24_to_region hH)
  have hDomA : MemDom (inRange cPtr (8 * allocA)) mA := by
    have hlen : (hs ++ tail).length = allocA := by simp [hAllocEq]
    have hr : region cPtr (8 * allocA) mA := by
      simpa [hlen] using array64_to_region (by simp [hAllocEq]; omega) hA
    exact region_to_memDom (by omega) hr
  have hDomV : MemDom (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) (mH.union mA) :=
    fun k => by rw [union_eq, mem_union_iff, hDomH k, hDomA k]
  have hAtCap : FmpzPolyAtCap st numView cs allocA (mH.union mA) := by
    refine ⟨hNorm, cPtr, hs, tail, hHsLen, hAllocEq, hAllocLt, hDen, ?_⟩
    have h0 := sep_iff.mpr ⟨mH, mA, rfl, hdHA', hH, hA⟩
    fperm h0
  have hWD : WithDom (FmpzPolyAtCap st numView cs allocA)
      (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) (mH.union mA) :=
    ⟨hAtCap, hDomV⟩
  have hOut : (WithDom (FmpzPolyAtCap st numView cs allocA)
      (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) ⋆
      (cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) m3 :=
    sep_iff.mpr ⟨mH.union mA, mR', huV, hdV, hWD, hmR'⟩
  fperm hOut

private theorem nf_restore_num_view {st st' : PoolState} {numView aPtr cPtr hd : BitVec 64}
    {cs : FmpzPoly} {den allocA : Nat} {A : FmpqPoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hDenPos : 0 < den) (hNorm : zPolyIsNormal cs)
    (hZero : cs = [] → den = 1) (hGcd : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1)
    (hA : A = qPolyOfZPoly cs den) (hDenHd : BigInt.Denotes st hd (den : Int))
    (hAllocPos : 0 < allocA) (hAllocLt : allocA < 2 ^ 58)
    (hDisj : ∀ k : BitVec 64, ¬ (inRange numView 24 k ∧ inRange cPtr (8 * allocA) k))
    (hm : (WithDom (FmpzPolyAtCap st' numView cs allocA)
        (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) ⋆
      cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R) m) :
    (region numView 24 ⋆ FmpqPolyAt st' aPtr A ⋆ R) m := by
  have hSplit : (WithDom (FmpzPolyAtCap st' numView cs allocA)
      (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) ⋆
      (cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
       cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hSplit with ⟨mV, mRest, huV, hdV,
    ⟨⟨_, cPtr', hs', tail', hLen', hAlloc', hLt', hDen', hVCells⟩, hDomV⟩, hmRest⟩
  have hVGroup : ((cell64 numView cPtr' ⋆ cell64 (numView + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (numView + 16#64) (BitVec.ofNat 64 allocA)) ⋆ array64 cPtr' (hs' ++ tail')) mV := by
    fperm hVCells
  rcases sep_iff.mp hVGroup with ⟨mH, mA, rfl, hdHA', hH, hAarr⟩
  have hRegH : region numView 24 mH := nf_cells24_to_region hH
  have hDomH : MemDom (inRange numView 24) mH := region_to_memDom (by decide) hRegH
  have hRegA : region cPtr' (8 * allocA) mA := by
    have hlen : (hs' ++ tail').length = allocA := by simp [hAlloc']
    simpa [hlen] using array64_to_region (by simp [hAlloc']; omega) hAarr
  have hDomA : MemDom (inRange cPtr' (8 * allocA)) mA := region_to_memDom (by omega) hRegA
  have hDisj' : ∀ k : BitVec 64, ¬ (inRange numView 24 k ∧ inRange cPtr' (8 * allocA) k) := by
    intro k ⟨hk1, hk2⟩
    have hmem := eq_empty_iff_forall_not_mem.mp hdHA' k
    exact hmem (by rw [inter_eq, mem_inter_iff]; exact ⟨(hDomH k).mpr hk1, (hDomA k).mpr hk2⟩)
  have hRangeEq : ∀ k : BitVec 64, inRange cPtr' (8 * allocA) k ↔ inRange cPtr (8 * allocA) k := by
    intro k
    have hk := hDomV k
    rw [union_eq, mem_union_iff, hDomH k, hDomA k] at hk
    have hd1 := hDisj k
    have hd2 := hDisj' k
    grind
  have hcEq : cPtr' = cPtr := nf_inRange_eq_base_eq (by omega) (by omega) hRangeEq
  subst hcEq
  have hFlat : (region numView 24 ⋆
      (cell64 aPtr cPtr' ⋆ cell64 (aPtr + 8#64) hd ⋆
       cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hs'.length + tail'.length)) ⋆
       array64 cPtr' (hs' ++ tail')) ⋆ R) m := by
    rw [hAlloc']
    have h0 := sep_iff.mpr ⟨mH.union mA, mRest, huV, hdV,
      sep_iff.mpr ⟨mH, mA, rfl, hdHA', hRegH, hAarr⟩, hmRest⟩
    fperm h0
  have hFmpq : ∀ m0, (cell64 aPtr cPtr' ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hs'.length + tail'.length)) ⋆
      array64 cPtr' (hs' ++ tail')) m0 → FmpqPolyAt st' aPtr A m0 := by
    intro m0 hm0
    exact ⟨cs, den, hDenPos, hNorm, hZero, hGcd, hA,
      cPtr', hd, hs', tail', by omega, hLen', by omega, hDen',
      BigInt.Denotes.mono hExt hDenHd, hm0⟩
  have h1 : ((cell64 aPtr cPtr' ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hs'.length + tail'.length)) ⋆
      array64 cPtr' (hs' ++ tail')) ⋆ (region numView 24 ⋆ R)) m := by fperm hFlat
  have h2 := nf_sep_lift_l hFmpq h1
  fperm h2

private theorem nf_sgn_exit_pack
    {st stCur : PoolState} {ar ar3 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr sgnPtr aPtr
      numView enc ev cPtr hd : BitVec 64}
    {scrCap den allocA allocPz : Nat} {F : NumFieldRef} {A : FmpqPoly} {cs Pz : FmpzPoly}
    {enc0 : AcbVal} {sgnVal : BitVec 64} {dPz : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mCur : Mem 64}
    (hAr3Wf : ar3.Wf) (hArExt3 : ar.Extends ar3) (hScrCapLt : scrCap < 2 ^ 58)
    (hExtCur : st.Extends stCur) (hDenPos : 0 < den) (hCsNorm : zPolyIsNormal cs)
    (hCsZero : cs = [] → den = 1) (hCsGcd : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1)
    (hAeq : A = qPolyOfZPoly cs den) (hHdDen : BigInt.Denotes st hd (den : Int))
    (hAllocPos : 0 < allocA) (hAllocLt : allocA < 2 ^ 58)
    (hDisjNv : ∀ k : BitVec 64, ¬ (inRange numView 24 k ∧ inRange cPtr (8 * allocA) k))
    (hIrred : NumFieldIrred F) (hDegLt : F.minPoly.length - 1 < 2 ^ 56)
    (hPzNe : Pz ≠ []) (hPzEv : evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0))
    (hEnc0Con : enc0.contains (F.theta, (0 : CReal)))
    (hEnc0Uniq : ∀ w : CComplex, enc0.contains w → evalZPolyC Pz w = (0, 0) →
      w = (F.theta, (0 : CReal)))
    (hmCur : (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆
      AcbSlot enc ⋆ AcbSlot ev ⋆
      WithDom (FmpzPolyAtCap stCur numView cs allocA)
        (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) ⋆
      WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
      cell64 sgnPtr sgnVal ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      (cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       FlintArenaAt arenaPtr ar3 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
       cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
       cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) mCur) :
    ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ NumFieldAt stCur nfPtr F ⋆
       cell64 sgnPtr sgnVal ⋆ FmpqPolyAt stCur aPtr A ⋆ R) mCur := by
  let dView : BitVec 64 → Prop := fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k
  have hmCurA : (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆
      (AcbSlot enc ⋆ AcbSlot ev ⋆
       WithDom (FmpzPolyAtCap stCur numView cs allocA) dView ⋆
       WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
       cell64 sgnPtr sgnVal ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
       cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       FlintArenaAt arenaPtr ar3 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
       cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
       cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) mCur := by fperm hmCur
  rcases sep_iff.mp hmCurA with ⟨mArb, mRest, huArb, hdArb, ⟨_, _, _, hArbCells⟩, hmRest⟩
  have hFlatC : (AcbSlot enc ⋆ AcbSlot ev ⋆
      WithDom (FmpzPolyAtCap stCur numView cs allocA) dView ⋆
      WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
      cell64 sgnPtr sgnVal ⋆
      cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr stCur ⋆ region scrPtr scrCap ⋆
      FlintArenaAt arenaPtr ar3 ⋆
      FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
      cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R) mCur := by
    have h0 := sep_iff.mpr ⟨mArb, mRest, huArb, hdArb, hArbCells, hmRest⟩
    fperm h0
  have hRegEnc := nf_sep_lift_l (P' := region enc 80) (fun _ h => nf_acbSlot_to_region80 h)
    (by framecalc using hFlatC : (AcbSlot enc ⋆ _) mCur)
  have hRegEv := nf_sep_lift_l (P' := region ev 80) (fun _ h => nf_acbSlot_to_region80 h)
    (by framecalc using hRegEnc : (AcbSlot ev ⋆ _) mCur)
  have hRestA := nf_restore_num_view hExtCur hDenPos hCsNorm hCsZero hCsGcd hAeq
    hHdDen hAllocPos hAllocLt hDisjNv
    (by framecalc using hRegEv :
      (WithDom (FmpzPolyAtCap stCur numView cs allocA) dView ⋆
       cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
       cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ _) mCur)
  have hRet1 := arena_absorb_region (by decide : 24 ≤ 2 ^ 64)
    (by framecalc using hRestA : (FlintArenaAt arenaPtr ar3 ⋆ region numView 24 ⋆ _) mCur)
  have hRet2 := arena_absorb_region (by decide : 80 ≤ 2 ^ 64)
    (by framecalc using hRet1 :
      (FlintArenaAt arenaPtr (ar3.retire (inRange numView 24)) ⋆ region enc 80 ⋆ _) mCur)
  have hRet3 := arena_absorb_region (by decide : 80 ≤ 2 ^ 64)
    (by framecalc using hRet2 :
      (FlintArenaAt arenaPtr ((ar3.retire (inRange numView 24)).retire (inRange enc 80)) ⋆
       region ev 80 ⋆ _) mCur)
  let arRet := ((ar3.retire (inRange numView 24)).retire (inRange enc 80)).retire (inRange ev 80)
  have hArRetWf : arRet.Wf :=
    ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire hAr3Wf))
  have hArRetExt : ar.Extends arRet :=
    ArenaState.Extends.trans hArExt3
      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
        (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
          (ArenaState.Extends.retire _ _)))
  have hCtxGrp : ((cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr stCur ⋆ FlintArenaAt arenaPtr arRet ⋆ region scrPtr scrCap) ⋆
      (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
       FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
       cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 sgnPtr sgnVal ⋆ FmpqPolyAt stCur aPtr A ⋆ R)) mCur := by fperm hRet3
  have hCtxBack := nf_sep_lift_l (P' := QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap)
    (fun _ h => ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, h⟩) hCtxGrp
  have hPzBack := nf_sep_lift_l (P' := FmpzPolyAt stCur (nfPtr + 32#64) Pz)
    (fun _ h => fmpzPolyAtCap_to_at h)
    (withDom_elim (by framecalc using hCtxBack :
      (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mCur))
  have hMinBack := FmpqPolyAt.mono_sep hExtCur
    (by framecalc using hPzBack : (FmpqPolyAt st nfPtr F.minPoly ⋆ _) mCur)
  have hEnc0Back := nf_sep_lift_l (P' := AcbAt stCur (nfPtr + 56#64) enc0)
    (fun _ h => nf_acbAt_mono hExtCur h)
    (by framecalc using hMinBack : (AcbAt st (nfPtr + 56#64) enc0 ⋆ _) mCur)
  have hQqPack : ((FmpzPolyAt stCur (nfPtr + 32#64) Pz ⋆
      AcbAt stCur ((nfPtr + 32#64) + 24#64) enc0) ⋆
      (FmpqPolyAt stCur nfPtr F.minPoly ⋆
       cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆
       cell64 sgnPtr sgnVal ⋆ FmpqPolyAt stCur aPtr A ⋆ R)) mCur := by
    have h56 : (nfPtr + 32#64) + 24#64 = nfPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [h56]; fperm hEnc0Back
  have hQqIso := nf_sep_lift_l (P' := QqbarIsoAt stCur (nfPtr + 32#64) Pz (F.theta, (0 : CReal)))
    (fun _ h => ⟨enc0, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, h⟩) hQqPack
  have hNfPack : ((FmpqPolyAt stCur nfPtr F.minPoly ⋆
      QqbarIsoAt stCur (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆
       cell64 sgnPtr sgnVal ⋆ FmpqPolyAt stCur aPtr A ⋆ R)) mCur := by fperm hQqIso
  have hNf := nf_sep_lift_l (P' := NumFieldAt stCur nfPtr F)
    (fun _ h => ⟨Pz, hIrred, hDegLt, h⟩) hNfPack
  exact ⟨arRet, hArRetWf, hArRetExt, by fperm hNf⟩

private theorem nf_alloc_opt_step {arenaPtr ptr : BitVec 64} {n : Nat}
    {ar0 arCur : ArenaState} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hCurWf : arCur.Wf) (hExt0 : ar0.Extends arCur)
    (hRes : (ptr = 0#64 ∧ (FlintArenaAt arenaPtr arCur ⋆ Rest) m) ∨
      (ptr = arCur.bufPtr + BitVec.ofNat 64 arCur.top ∧ ptr ≠ 0#64 ∧
       n ≤ arCur.cap - arCur.top ∧
       (arCur.bump n).Wf ∧ arCur.Extends (arCur.bump n) ∧
       (FlintArenaAt arenaPtr (arCur.bump n) ⋆ region ptr n ⋆ Rest) m)) :
    ∃ arNext : ArenaState, arNext.Wf ∧ ar0.Extends arNext ∧
      (FlintArenaAt arenaPtr arNext ⋆ nfOptRegion ptr n ⋆ Rest) m := by
  rcases hRes with ⟨rfl, hm⟩ | ⟨_, hNe, _, hWf1, hExt1, hm⟩
  · exact ⟨arCur, hCurWf, hExt0, by unfold nfOptRegion; simp; fperm hm⟩
  · exact ⟨arCur.bump n, hWf1, ArenaState.Extends.trans hExt0 hExt1,
      by unfold nfOptRegion; simp only [hNe, ↓reduceIte]; fperm hm⟩

private theorem nf_sgn_early_oom_retire
    {st : PoolState} {ar ar3 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr sgnPtr aPtr
      numView enc ev cPtr hd oldSgn : BitVec 64}
    {scrCap den allocA : Nat} {F : NumFieldRef} {A : FmpqPoly} {cs : FmpzPoly}
    {hs tail : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAr3Wf : ar3.Wf) (hArExt3 : ar.Extends ar3) (hScrCapLt : scrCap < 2 ^ 58)
    (hDenPos : 0 < den) (hCsNorm : zPolyIsNormal cs) (hCsZero : cs = [] → den = 1)
    (hCsGcd : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) (hAeq : A = qPolyOfZPoly cs den)
    (hHsLen : hs.length = cs.length) (hAllocEq : hs.length + tail.length = allocA)
    (hAllocLt : allocA < 2 ^ 58)
    (hHsDen : BigIntListDenotes st hs cs) (hHdDen : BigInt.Denotes st hd (den : Int))
    (hm3 : (FlintArenaAt arenaPtr ar3 ⋆ nfOptRegion ev 80 ⋆ nfOptRegion enc 80 ⋆
      nfOptRegion numView 24 ⋆ cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
      NumFieldAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
      cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
      array64 cPtr (hs ++ tail) ⋆ R) m3) :
    ∃ ar6 : ArenaState, ar6.Wf ∧ ar.Extends ar6 ∧
      (QqbarCtxAt qctxPtr st ar6 scrPtr scrCap ⋆ NumFieldAt st nfPtr F ⋆
       cell64 sgnPtr oldSgn ⋆ FmpqPolyAt st aPtr A ⋆ R) m3 := by
  obtain ⟨ar4, hAr4Wf, hArExt34, h4⟩ := nf_arena_absorb_optRegion (by decide) hAr3Wf
    (by framecalc using hm3 : (FlintArenaAt arenaPtr ar3 ⋆ nfOptRegion ev 80 ⋆ _) m3)
  obtain ⟨ar5, hAr5Wf, hArExt45, h5⟩ := nf_arena_absorb_optRegion (by decide) hAr4Wf
    (by framecalc using h4 : (FlintArenaAt arenaPtr ar4 ⋆ nfOptRegion enc 80 ⋆ _) m3)
  obtain ⟨ar6, hAr6Wf, hArExt56, h6⟩ := nf_arena_absorb_optRegion (by decide) hAr5Wf
    (by framecalc using h5 : (FlintArenaAt arenaPtr ar5 ⋆ nfOptRegion numView 24 ⋆ _) m3)
  have hArExt06 := ArenaState.Extends.trans hArExt3
    (ArenaState.Extends.trans hArExt34 (ArenaState.Extends.trans hArExt45 hArExt56))
  have hCtxGrp : ((cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar6 ⋆ region scrPtr scrCap) ⋆
      (NumFieldAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
       cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
       cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
       array64 cPtr (hs ++ tail) ⋆ R)) m3 := by fperm h6
  have h7 := nf_sep_lift_l (P' := QqbarCtxAt qctxPtr st ar6 scrPtr scrCap)
    (fun _ h => ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, h⟩) hCtxGrp
  have hAback : ∀ m0, (cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
      array64 cPtr (hs ++ tail)) m0 → FmpqPolyAt st aPtr A m0 :=
    fun _ hm0 => ⟨cs, den, hDenPos, hCsNorm, hCsZero, hCsGcd, hAeq,
      cPtr, hd, hs, tail, by omega, hHsLen, by omega, hHsDen, hHdDen,
      by rw [hAllocEq]; exact hm0⟩
  have h8 : ((cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
      array64 cPtr (hs ++ tail)) ⋆
      (QqbarCtxAt qctxPtr st ar6 scrPtr scrCap ⋆ NumFieldAt st nfPtr F ⋆
       cell64 sgnPtr oldSgn ⋆ R)) m3 := by fperm h7
  exact ⟨ar6, hAr6Wf, hArExt06, by have h9 := nf_sep_lift_l hAback h8; fperm h9⟩

private theorem nf_sgn_store_slots {st1 : PoolState} {enc ev sgnPtr oldSgn : BitVec 64}
    {vEnc vEv : AcbVal} {R1 : Mem 64 → Prop} {mEv : Mem 64} (v32 : BitVec 32)
    (hm : (AcbAt st1 enc vEnc ⋆ AcbAt st1 ev vEv ⋆ cell64 sgnPtr oldSgn ⋆ R1) mEv) :
    storeOk mEv i64 sgnPtr ∧
    (AcbSlot enc ⋆ AcbSlot ev ⋆ cell64 sgnPtr (BitVec.signExtend 64 v32) ⋆ R1)
      (storeMem mEv i64 sgnPtr (BitVec.signExtend 64 v32)) := by
  obtain ⟨hst, hmSgn⟩ := store_cell64 (BitVec.signExtend 64 v32)
    (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) mEv)
  have h1 := nf_sep_lift_l (P' := AcbSlot enc) (fun _ h => nf_acbAt_to_slot h)
    (by framecalc using hmSgn :
      (AcbAt st1 enc vEnc ⋆ _) (storeMem mEv i64 sgnPtr (BitVec.signExtend 64 v32)))
  have h2 := nf_sep_lift_l (P' := AcbSlot ev) (fun _ h => nf_acbAt_to_slot h)
    (by framecalc using h1 :
      (AcbAt st1 ev vEv ⋆ _) (storeMem mEv i64 sgnPtr (BitVec.signExtend 64 v32)))
  exact ⟨hst, by fperm h2⟩

private theorem nf_prec_double_bounds {prec lim' : BitVec 64}
    (hPrecPos : 0 < prec.toNat) (hLimHi : lim'.toNat ≤ 2 ^ 62)
    (hNotGt : ¬ (lim' >>> (1 : BitVec 64)).toNat < prec.toNat) :
    (prec <<< (1 : BitVec 64)).toNat = 2 * prec.toNat ∧
    0 < (prec <<< (1 : BitVec 64)).toNat ∧
    (prec <<< (1 : BitVec 64)).toNat < 2 ^ 63 ∧
    2 ^ 63 - (prec <<< (1 : BitVec 64)).toNat < 2 ^ 63 - prec.toNat := by
  have hShr : (lim' >>> (1 : BitVec 64)).toNat = lim'.toNat / 2 := by
    change (lim' >>> (1 : Nat)).toNat = lim'.toNat / 2
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hShr] at hNotGt
  have hEq : (prec <<< (1 : BitVec 64)).toNat = 2 * prec.toNat := by
    change (prec <<< (1 : Nat)).toNat = 2 * prec.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hEq, by omega, by omega, by omega⟩

public theorem brep_nf_sgn_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hArbPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hArbNeg : Γ.Has "arb_is_negative" arbIsNegativeFullSpec)
    (hEvalAcb : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, brepNfSgnSpec xs m Q X → Func.wp Γ brep_nf_sgn.body xs m Q X := by
  dsimp [brep_nf_sgn]
  rintro ⟨qctxPtr, nfPtr, sgnPtr, aPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, A, oldSgn, R, hStWf, hArWf, hScrPos, hScrFit, hAWf, hm, hQ⟩
  have hmA0 : (FmpqPolyAt st aPtr A ⋆ (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆
      NumFieldAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmA0 with ⟨mA, mR0, huA, hdA,
    ⟨cs, den, hDenPos, hCsNorm, hCsZero, hCsGcd, hAeq,
     cPtr, hd, hs, tail, _, hHsLen, hAllocLt, hHsDen, hHdDen, hmACells⟩, hmR0⟩
  have hmQ0 : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆
      (NumFieldAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
       cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
       cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
       array64 cPtr (hs ++ tail) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mA, mR0, huA, hdA, hmACells, hmR0⟩; fperm h0
  rcases sep_iff.mp hmQ0 with ⟨mQ, mR1, huQ, hdQ,
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hmQCells⟩, hmR1⟩
  have hFlat0 : (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆
      NumFieldAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
      cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail) ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mQ, mR1, huQ, hdQ, hmQCells, hmR1⟩; fperm h0
  have hCsLenLt : cs.length < 2 ^ 58 := by omega
  have hCsLenNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLdLen : loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (by framecalc using hFlat0)
  unfold Func.wp brep_nf_sgn_body
  wp_unfold
  refine ⟨BitVec.ofNat 64 cs.length, hLdLen, ?_⟩
  constructor
  · intro hLen0
    have hCsNil : cs = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hLen0; rw [hCsLenNat] at this; exact this)
    have hAnil : A = [] := by rw [hAeq, hCsNil]; rfl
    have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    obtain ⟨hstSgn, hmSgn⟩ := store_cell64 0#64
      (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
    refine ⟨hstSgn, hQ 1#64 0#64 st ar _ (Or.inr (Or.inl rfl)) hStWf
      (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
      (fun _ => nf_sgn_tri_zero (by rw [hAnil]; rfl)) (by rw [hSext0]; fperm hmSgn)⟩
  · intro hLenNz
    have hCsPos : 0 < cs.length := Classical.byContradiction fun h0 =>
      hLenNz (by simp [show cs.length = 0 by omega])
    refine ⟨polyPtr, loadVal_cell64 (by framecalc using hFlat0),
      poolPtr, loadVal_cell64 (by framecalc using hFlat0), ?_⟩
    constructor
    · intro hLen1
      have hCsLen1 : cs.length = 1 := by
        have := congrArg BitVec.toNat hLen1; rw [hCsLenNat] at this; exact this
      rcases cs with _ | ⟨c0, _ | _⟩
      · simp at hCsLen1
      · rcases hs with _ | ⟨h0, _ | _⟩
        · simp at hHsLen
        · have hc0Ne : c0 ≠ 0 := by
            intro hc; subst hc; simp [zPolyIsNormal, zPolyNormalise] at hCsNorm
          have hh0Den : BigInt.Denotes st h0 c0 := hHsDen.1
          have hLdC0 : loadVal m i64 (cPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8) =
              some h0 := by
            rw [show cPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8 = cPtr by simp]
            have hF := hFlat0
            simp only [List.cons_append, List.nil_append, array64] at hF
            exact loadVal_cell64 (by framecalc using hF)
          refine ⟨cPtr, loadVal_cell64 (by framecalc using hFlat0), h0, hLdC0, ?_⟩
          have hSgnC0 := nf_sgn_const_of_int (F := F) hDenPos hc0Ne
          refine wp_join_state_pure (α := BitVec 32) (fun v => (v, ()))
            (fun v => (c0 < 0 → v = -(1 : BitVec 32)) ∧ (¬ c0 < 0 → v = (1 : BitVec 32)))
            (fun _ v hv => ?_) (fun _ hJ => ?_)
          · wp_unfold
            by_cases hcNeg : c0 < 0
            · have hvEq := hv.1 hcNeg; subst hvEq
              have hSext : BitVec.signExtend 64 (-(1 : BitVec 32)) = BitVec.ofInt 64 (-1) := by
                decide
              obtain ⟨hstSgn, hmSgn⟩ := store_cell64 (BitVec.signExtend 64 (-(1 : BitVec 32)))
                (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
              rw [hSext] at hmSgn
              exact ⟨hstSgn, hQ 1#64 (BitVec.ofInt 64 (-1)) st ar _ (Or.inr (Or.inl rfl))
                hStWf (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
                (fun _ => nf_sgn_tri_neg (hAeq ▸ hSgnC0.1 hcNeg)) (by rw [hSext]; fperm hmSgn)⟩
            · have hvEq := hv.2 hcNeg; subst hvEq
              have hSext : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
              obtain ⟨hstSgn, hmSgn⟩ := store_cell64 (BitVec.signExtend 64 (1 : BitVec 32))
                (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
              rw [hSext] at hmSgn
              exact ⟨hstSgn, hQ 1#64 1#64 st ar _ (Or.inr (Or.inl rfl))
                hStWf (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
                (fun _ => nf_sgn_tri_pos (hAeq ▸ hSgnC0.2 hcNeg)) (by rw [hSext]; fperm hmSgn)⟩
          · apply wp_call_of_spec; apply hIsNeg; dsimp only [vals, Arg.val]
            refine ⟨st, c0, cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
              cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
              cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
              cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
              FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆
              NumFieldAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
              cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
              cell64 (aPtr + 16#64) (BitVec.ofNat 64 [c0].length) ⋆
              cell64 (aPtr + 24#64) (BitVec.ofNat 64 ([h0].length + tail.length)) ⋆
              array64 cPtr ([h0] ++ tail) ⋆ R, hStWf, hh0Den, by fperm hFlat0, ?_⟩
            wp_unfold
            by_cases hcNeg : c0 < 0
            · simp only [hcNeg, ↓reduceIte]
              exact ⟨fun _ => hJ (-(1 : BitVec 32)) ⟨fun _ => rfl, fun h => absurd hcNeg h⟩,
                fun h => absurd h (by decide)⟩
            · simp only [hcNeg, ↓reduceIte]
              exact ⟨fun h => absurd rfl h,
                fun _ => hJ (1 : BitVec 32) ⟨fun h => absurd h hcNeg, fun _ => rfl⟩⟩
        · simp at hHsLen
      · simp at hCsLen1
    · intro hLenNe1
      have hCsGe2 : 2 ≤ cs.length := by
        have hne1 : cs.length ≠ 1 := fun h1 => hLenNe1 (by simp [h1]); omega
      let allocA := hs.length + tail.length
      have hAllocPos : 0 < allocA := by omega
      let Rbase : Mem 64 → Prop :=
        cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
        cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
        NumFieldAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
        cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
        cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ array64 cPtr (hs ++ tail) ⋆ R
      refine ⟨polyPtr, loadVal_cell64 (by framecalc using hFlat0),
        arenaPtr, loadVal_cell64 (by framecalc using hFlat0), ?_⟩
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar, Rbase, hArWf, by dsimp only [Rbase]; fperm hFlat0, ?_⟩
      dsimp only; intro numView m1 hAl1
      have hal24 :
          (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
          24 := rfl
      rw [hal24] at hAl1
      obtain ⟨ar1, hAr1Wf, hArExt1, hm1⟩ :=
        nf_alloc_opt_step hArWf (ArenaState.Extends.refl ar) hAl1
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar1, nfOptRegion numView 24 ⋆ Rbase, hAr1Wf, by fperm hm1, ?_⟩
      dsimp only; intro enc m2 hAl2
      have hal80 :
          (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 =
          80 := rfl
      rw [hal80] at hAl2
      obtain ⟨ar2, hAr2Wf, hArExt2, hm2⟩ := nf_alloc_opt_step hAr1Wf hArExt1 hAl2
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar2, nfOptRegion enc 80 ⋆ nfOptRegion numView 24 ⋆ Rbase,
        hAr2Wf, by fperm hm2, ?_⟩
      dsimp only; intro ev m3 hAl3
      rw [hal80] at hAl3
      obtain ⟨ar3, hAr3Wf, hArExt3, hm3⟩ := nf_alloc_opt_step hAr2Wf hArExt2 hAl3
      dsimp only [Rbase] at hm3
      have hEarlyOom : Q (0#64, ()) m3 := by
        obtain ⟨ar6, hAr6Wf, hArExt06, h9⟩ := nf_sgn_early_oom_retire
          (numView := numView) (enc := enc) (ev := ev) (R := R) hAr3Wf hArExt3 hScrCapLt
          hDenPos hCsNorm hCsZero hCsGcd hAeq hHsLen rfl hAllocLt hHsDen hHdDen (by fperm hm3)
        exact hQ 0#64 oldSgn st ar6 m3 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
          hAr6Wf hArExt06 (fun h => absurd h (by decide)) h9
      wp_unfold
      refine ⟨fun _ => hEarlyOom, fun hNvNe =>
        ⟨fun _ => hEarlyOom, fun hEncNe => ⟨fun _ => hEarlyOom, fun hEvNe => ?_⟩⟩⟩
      have hNvNe' : numView ≠ 0#64 := hNvNe
      have hEncNe' : enc ≠ 0#64 := hEncNe
      have hEvNe' : ev ≠ 0#64 := hEvNe
      unfold nfOptRegion at hm3; simp only [hNvNe', hEncNe', hEvNe', ↓reduceIte] at hm3
      have hLdCptr3 : loadVal m3 i64 aPtr = some cPtr := loadVal_cell64 (by framecalc using hm3)
      obtain ⟨hstNv0, hstNv1, hLdAlloc3, hstNv2, hDisjNv, hm4⟩ := nf_borrow_num_view
        hCsNorm hHsLen rfl hAllocLt hHsDen
        (by framecalc using hm3 : (region numView 24 ⋆ array64 cPtr (hs ++ tail) ⋆
          cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ _) m3)
      let dView : BitVec 64 → Prop := fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k
      let m4 : Mem 64 := storeMem (storeMem (storeMem m3 i64 numView cPtr) i64 (numView + 8#64)
        (BitVec.ofNat 64 cs.length)) i64 (numView + 16#64) (BitVec.ofNat 64 allocA)
      obtain ⟨Pz, enc0, hIrred, hDegLt, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, hmPz0⟩ :=
        nf_numFieldAt_unpack (by dsimp only [m4, dView]; framecalc using hm4 :
          (NumFieldAt st nfPtr F ⋆ _) m4)
      obtain ⟨allocPz, dPz, hmPzDom⟩ := nf_fmpzPolyAt_to_withDom_atCap
        (by framecalc using hmPz0 : (FmpzPolyAt st (nfPtr + 32#64) Pz ⋆ _) m4)
      have hmEncSlot := nf_sep_lift_l (P' := AcbSlot enc) (fun _ h => nf_region80_to_acbSlot h)
        (by framecalc using hmPzDom : (region enc 80 ⋆ _) m4)
      have hmEvSlot := nf_sep_lift_l (P' := AcbSlot ev) (fun _ h => nf_region80_to_acbSlot h)
        (by framecalc using hmEncSlot : (region ev 80 ⋆ _) m4)
      refine ⟨cPtr, hLdCptr3, hstNv0, hstNv1, BitVec.ofNat 64 allocA, hLdAlloc3, hstNv2, ?_⟩
      apply wp_call_of_spec; apply hAcbSet; dsimp only [vals, Arg.val]
      have h56n : nfPtr + 56 = nfPtr + 56#64 := rfl
      refine ⟨st, enc0,
        AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
        FmpqPolyAt st nfPtr F.minPoly ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
        WithDom (FmpzPolyAtCap st numView cs allocA) dView ⋆ FlintArenaAt arenaPtr ar3 ⋆
        cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
        cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
        region scrPtr scrCap ⋆ cell64 sgnPtr oldSgn ⋆ cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
        cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R,
        hStWf, by rw [h56n]; fperm hmEvSlot, ?_⟩
      dsimp only; intro m5 hm5; rw [h56n] at hm5
      let tailFrame : Mem 64 → Prop :=
        cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        FlintArenaAt arenaPtr ar3 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
        cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
        cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R
      have hm5Pack : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
          WithDom (FmpzPolyAtCap st numView cs allocA) dView ⋆
          WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
          cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame) m5 := by
        have h0 : ((cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
            cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
            BiPool.At poolPtr st ⋆ region scrPtr scrCap) ⋆
            (AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
             WithDom (FmpzPolyAtCap st numView cs allocA) dView ⋆
             WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
             cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame)) m5 := by
          dsimp only [tailFrame]; fperm hm5
        have h1 := nf_sep_lift_l (P' := ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap)
          (fun _ h => ⟨hScrCapLt, hScrPos, hScrFit, h⟩) h0
        fperm h1
      have hExitPack : ∀ {stCur : PoolState} {sgnVal : BitVec 64} {mCur : Mem 64},
          st.Extends stCur →
          (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbSlot enc ⋆ AcbSlot ev ⋆
           WithDom (FmpzPolyAtCap stCur numView cs allocA) dView ⋆
           WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
           cell64 sgnPtr sgnVal ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame) mCur →
          ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
            (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ NumFieldAt stCur nfPtr F ⋆
             cell64 sgnPtr sgnVal ⋆ FmpqPolyAt stCur aPtr A ⋆ R) mCur :=
        fun hExtCur hmCur => nf_sgn_exit_pack hAr3Wf hArExt3 hScrCapLt hExtCur hDenPos hCsNorm
          hCsZero hCsGcd hAeq hHdDen hAllocPos hAllocLt hDisjNv hIrred hDegLt hPzNe hPzEv
          hEnc0Con hEnc0Uniq hmCur
      generalize tailFrame = Rtail at hm5Pack hExitPack
      refine wp_join_state_pure (α := BitVec 64) (fun lim => (lim, ()))
        (fun lim => 64 ≤ lim.toNat) (fun _ lim hLimLo => ?_) (fun _ hJLim => ?_)
      · refine wp_join_state_pure (α := BitVec 64) (fun lim' => (lim', ()))
          (fun lim' => 64 ≤ lim'.toNat ∧ lim'.toNat ≤ 2 ^ 62)
          (fun _ lim' ⟨hLimLo', hLimHi'⟩ => ?_) (fun _ hJLim2 => ?_)
        · refine wp_loop_inv
            (fun (prec, ()) ml =>
              0 < prec.toNat ∧ prec.toNat < 2 ^ 63 ∧
              ∃ (stCur : PoolState) (vEnc : AcbVal),
                stCur.Wf ∧ st.Extends stCur ∧ vEnc.contains (F.theta, (0 : CReal)) ∧
                (∀ w : CComplex, vEnc.contains w → evalZPolyC Pz w = (0, 0) →
                  w = (F.theta, (0 : CReal))) ∧
                (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbAt stCur enc vEnc ⋆
                 AcbSlot ev ⋆ WithDom (FmpzPolyAtCap stCur numView cs allocA) dView ⋆
                 WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
                 cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail) ml)
            (fun (prec, ()) _ => 2 ^ 63 - prec.toNat)
            (fun _ hJ => by
              wp_unfold
              exact hJ (64#64, ()) m5 ⟨by decide, by decide, st, enc0, hStWf,
                PoolState.Extends.refl st, hEnc0Con, hEnc0Uniq, hm5Pack⟩)
            (fun _ ⟨prec, ⟨⟩⟩ ml ⟨hPrecPos, hPrecLt, stCur, vEnc, hStCurWf, hStExtCur,
              hVEncCon, hVEncUniq, hmL⟩ ih => ?_)
          wp_unfold; constructor
          · intro _hPrecLeLim
            refine ⟨arbPtr, loadVal_cell64 (by framecalc using hmL), ?_⟩
            apply wp_call_of_spec; apply hEvalAcb; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, scrPtr, scrCap, stCur, cs, allocA, dView, vEnc,
              WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
              cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail,
              hStCurWf, by fperm hmL, ?_⟩
            dsimp only; intro rcEv st1 vEv mEv _ hSt1Wf hStExtStep
            have hStExt1 := PoolState.Extends.trans hStExtCur hStExtStep
            constructor
            · intro _ hEvCon hmEv
              have hEvVal : vEv.1.contains (evalZPolyC cs (F.theta, (0 : CReal))).1 :=
                (hEvCon (F.theta, (0 : CReal)) hVEncCon).1
              have hmEvPz := nf_withDom_fmpzAtCap_mono_sep hStExtStep (by
                framecalc using hmEv :
                  (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mEv)
              have hEvReads : ArbReads st1 mEv ev vEv.1 := nf_arbReads_of_acbAt_fst
                (by framecalc using hmEvPz : (AcbAt st1 ev vEv ⋆ _) mEv)
              have hmEvArb : (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆
                  (AcbAt st1 ev vEv ⋆ WithDom (FmpzPolyAtCap st1 numView cs allocA) dView ⋆
                   AcbAt st1 enc vEnc ⋆
                   WithDom (FmpzPolyAtCap st1 (nfPtr + 32#64) Pz allocPz) dPz ⋆
                   cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail)) mEv := by
                fperm hmEvPz
              rcases sep_iff.mp hmEvArb with ⟨mArb1, mR1, huA1, hdA1, ⟨_, _, _, hArb1⟩, hmR1⟩
              have hmEvPool : (BiPool.At poolPtr st1 ⋆
                  (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
                   cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
                   AcbAt st1 ev vEv ⋆ WithDom (FmpzPolyAtCap st1 numView cs allocA) dView ⋆
                   AcbAt st1 enc vEnc ⋆
                   WithDom (FmpzPolyAtCap st1 (nfPtr + 32#64) Pz allocPz) dPz ⋆
                   cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail)) mEv := by
                have h0 := sep_iff.mpr ⟨mArb1, mR1, huA1, hdA1, hArb1, hmR1⟩; fperm h0
              wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
              apply wp_call_of_spec; apply hArbPos; dsimp only [vals, Arg.val]
              refine ⟨st1, vEv.1, _, hSt1Wf, hEvReads, hmEvPool, ?_⟩
              intro rcPos hRcPos _ hPosSound; wp_unfold; constructor
              · intro hRcPosNz
                have hRcPos1 : rcPos = 1#64 := by
                  rcases hRcPos with rfl | rfl; exact absurd rfl hRcPosNz; rfl
                have hElemPos : (0 : CReal) < evalNumFieldElem F A :=
                  hAeq ▸ nf_sgn_of_pos_num hDenPos (hPosSound hRcPos1 _ hEvVal)
                obtain ⟨hstSgn, hSl⟩ := nf_sgn_store_slots (1 : BitVec 32)
                  (by framecalc using hmEvPz :
                    (AcbAt st1 enc vEnc ⋆ AcbAt st1 ev vEv ⋆ cell64 sgnPtr oldSgn ⋆ _) mEv)
                have hSext1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
                rw [hSext1] at hSl ⊢
                obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                  hExitPack (sgnVal := 1#64) (mCur := storeMem mEv i64 sgnPtr 1#64)
                    hStExt1 (by framecalc using hSl)
                exact ⟨hstSgn, hQ 1#64 1#64 st1 arRet _ (Or.inr (Or.inl rfl)) hSt1Wf hStExt1
                  hArRetWf hArRetExt (fun _ => nf_sgn_tri_pos hElemPos) hmRet⟩
              · intro _hRcPos0
                apply wp_call_of_spec; apply hArbNeg; dsimp only [vals, Arg.val]
                refine ⟨st1, vEv.1, _, hSt1Wf, hEvReads, hmEvPool, ?_⟩
                intro rcNeg hRcNeg _ hNegSound; wp_unfold; constructor
                · intro hRcNegNz
                  have hRcNeg1 : rcNeg = 1#64 := by
                    rcases hRcNeg with rfl | rfl; exact absurd rfl hRcNegNz; rfl
                  have hElemNeg : evalNumFieldElem F A < (0 : CReal) :=
                    hAeq ▸ nf_sgn_of_neg_num hDenPos (hNegSound hRcNeg1 _ hEvVal)
                  obtain ⟨hstSgn, hSl⟩ := nf_sgn_store_slots (-(1 : BitVec 32))
                    (by framecalc using hmEvPz :
                      (AcbAt st1 enc vEnc ⋆ AcbAt st1 ev vEv ⋆ cell64 sgnPtr oldSgn ⋆ _) mEv)
                  have hSextM1 : BitVec.signExtend 64 (-(1 : BitVec 32)) =
                      BitVec.ofInt 64 (-1) := by decide
                  rw [hSextM1] at hSl ⊢
                  obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                    hExitPack (sgnVal := BitVec.ofInt 64 (-1))
                      (mCur := storeMem mEv i64 sgnPtr (BitVec.ofInt 64 (-1)))
                      hStExt1 (by framecalc using hSl)
                  exact ⟨hstSgn, hQ 1#64 (BitVec.ofInt 64 (-1)) st1 arRet _ (Or.inr (Or.inl rfl))
                    hSt1Wf hStExt1 hArRetWf hArRetExt (fun _ => nf_sgn_tri_neg hElemNeg) hmRet⟩
                · intro _hRcNeg0
                  have hmEvSlot1 := nf_sep_lift_l (P' := AcbSlot ev)
                    (fun _ h => nf_acbAt_to_slot h)
                    (by framecalc using hmEvPz : (AcbAt st1 ev vEv ⋆ _) mEv)
                  constructor
                  · intro _hGtHalf
                    have hmEncSl1 := nf_sep_lift_l (P' := AcbSlot enc)
                      (fun _ h => nf_acbAt_to_slot h)
                      (by framecalc using hmEvSlot1 : (AcbAt st1 enc vEnc ⋆ _) mEv)
                    obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                      hExitPack (sgnVal := oldSgn) (mCur := mEv) hStExt1
                        (by framecalc using hmEncSl1)
                    exact hQ 2#64 oldSgn st1 arRet mEv (Or.inr (Or.inr rfl)) hSt1Wf hStExt1
                      hArRetWf hArRetExt (fun h => absurd h (by decide)) hmRet
                  · intro hNotGtHalf
                    have hNotGt' : ¬ (lim' >>> (1 : BitVec 64)).toNat < prec.toNat := by c0_grind
                    obtain ⟨_, hP2Pos, hP2Lt, hP2Dec⟩ :=
                      nf_prec_double_bounds hPrecPos hLimHi' hNotGt'
                    refine ⟨arbPtr, loadVal_cell64 (by framecalc using hmEvSlot1), ?_⟩
                    apply wp_call_of_spec; apply hRefine; dsimp only [vals, Arg.val]
                    refine ⟨poolPtr, scrPtr, scrCap, st1, Pz, allocPz, dPz, vEnc,
                      (F.theta, (0 : CReal)),
                      AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st1 numView cs allocA) dView ⋆
                      cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail,
                      hSt1Wf, hPzNe, hPzEv, hVEncCon, hVEncUniq,
                      by framecalc using hmEvSlot1, ?_⟩
                    dsimp only; intro rcRef st2 vEnc' mRef _ hSt2Wf hStExt12
                    have hStExt2 := PoolState.Extends.trans hStExt1 hStExt12
                    constructor
                    · intro _ hVEnc'Con hVEnc'Uniq hmRef
                      wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                      have hmRefNv := nf_withDom_fmpzAtCap_mono_sep hStExt12 (by
                        framecalc using hmRef :
                          (WithDom (FmpzPolyAtCap st1 numView cs allocA) dView ⋆ _) mRef)
                      exact ih (prec <<< (1 : BitVec 64), ()) mRef hP2Dec
                        ⟨hP2Pos, hP2Lt, st2, vEnc', hSt2Wf, hStExt2, hVEnc'Con, hVEnc'Uniq,
                         by framecalc using hmRefNv⟩
                    · intro _ hmRef
                      wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                      have hmRefNv := nf_withDom_fmpzAtCap_mono_sep hStExt12 (by
                        framecalc using hmRef :
                          (WithDom (FmpzPolyAtCap st1 numView cs allocA) dView ⋆ _) mRef)
                      obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                        hExitPack (sgnVal := oldSgn) (mCur := mRef) hStExt2
                          (by framecalc using hmRefNv)
                      exact hQ 0#64 oldSgn st2 arRet mRef (Or.inl rfl) hSt2Wf hStExt2
                        hArRetWf hArRetExt (fun h => absurd h (by decide)) hmRet
            · intro _ hmEv
              wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
              have hmEvPz := nf_withDom_fmpzAtCap_mono_sep hStExtStep (by
                framecalc using hmEv :
                  (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mEv)
              have hmEncSl1 := nf_sep_lift_l (P' := AcbSlot enc) (fun _ h => nf_acbAt_to_slot h)
                (by framecalc using hmEvPz : (AcbAt st1 enc vEnc ⋆ _) mEv)
              obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                hExitPack (sgnVal := oldSgn) (mCur := mEv) hStExt1 (by framecalc using hmEncSl1)
              exact hQ 0#64 oldSgn st1 arRet mEv (Or.inl rfl) hSt1Wf hStExt1
                hArRetWf hArRetExt (fun h => absurd h (by decide)) hmRet
          · intro _hPrecGtLim
            have hmEncSl := nf_sep_lift_l (P' := AcbSlot enc) (fun _ h => nf_acbAt_to_slot h)
              (by framecalc using hmL : (AcbAt stCur enc vEnc ⋆ _) ml)
            obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
              hExitPack (sgnVal := oldSgn) (mCur := ml) hStExtCur (by framecalc using hmEncSl)
            exact hQ 2#64 oldSgn stCur arRet ml (Or.inr (Or.inr rfl)) hStCurWf hStExtCur
              hArRetWf hArRetExt (fun h => absurd h (by decide)) hmRet
        · wp_unfold; constructor
          · intro _; exact hJLim2 0x4000000000000000#64 ⟨by decide, by decide⟩
          · intro hLe; exact hJLim2 lim ⟨hLimLo, by c0_grind⟩
      · wp_unfold; constructor
        · intro _; exact hJLim 64#64 (by decide)
        · intro hGe; exact hJLim maxPrec (by c0_grind)

public theorem brepNumField_allFns_wf : AllFns Fn.Wf brepNumField_fns := by
  simp only [AllFns, brepNumField_fns]
  exact ⟨brep_nf_is_zero_wf, brep_nf_equal_wf, brep_nf_add_wf, brep_nf_sub_wf,
    brep_nf_neg_wf, brep_nf_mul_wf, brep_nf_inv_wf, brep_nf_sgn_wf, trivial⟩

public theorem brepNumFieldSpecs_sigs :
    brepNumFieldSpecs.map SpecEntry.sig = brepNumField_fns.map Fn.sig := rfl

public theorem brepNumFieldSegCert :
    SegCert
      (bigNumSpecs ++ flintFmpzPolyFullSpecs ++ flintFmpqPolyFullSpecs ++
       flintArbFullSpecs ++ flintAcbFullSpecs ++ flintQqbarFullSpecs)
      brepNumField_fns brepNumFieldSpecs := by
  intro Γ hDeps _hOwn
  have hBn : Γ.Sat bigNumSpecs := fun e he => hDeps e (by simp [he])
  have hZp : Γ.Sat flintFmpzPolyFullSpecs := fun e he => hDeps e (by simp [he])
  have hQp : Γ.Sat flintFmpqPolyFullSpecs := fun e he => hDeps e (by simp [he])
  have hArb : Γ.Sat flintArbFullSpecs := fun e he => hDeps e (by simp [he])
  have hAcb : Γ.Sat flintAcbFullSpecs := fun e he => hDeps e (by simp [he])
  have hQq : Γ.Sat flintQqbarFullSpecs := fun e he => hDeps e (by simp [he])
  have hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec :=
    has_bi_is_neg (fun e he => hBn e (List.mem_append_left _ he))
  have hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec :=
    has_fmpz_poly_arena_alloc hZp
  have hIsZero : Γ.Has "fmpq_poly_is_zero" fmpqPolyIsZeroSpec :=
    Env.Sat.has_of_noExit_false
      (e := ⟨"fmpq_poly_is_zero", [i64], [i64], fmpqPolyIsZeroSpec, false⟩)
      hQp (by simp [flintFmpqPolyFullSpecs]) rfl
  have hEqual : Γ.Has "fmpq_poly_equal" fmpqPolyEqualSpec :=
    Env.Sat.has_of_noExit_false
      (e := ⟨"fmpq_poly_equal", [i64, i64, i64], [i64], fmpqPolyEqualSpec, false⟩)
      hQp (by simp [flintFmpqPolyFullSpecs]) rfl
  have hAdd := has_fmpq_poly_add hQp
  have hSub := has_fmpq_poly_sub hQp
  have hNeg := has_fmpq_poly_neg hQp
  have hSet := has_fmpq_poly_set hQp
  have hMul := has_fmpq_poly_mul_cap hQp
  have hRem := has_fmpq_poly_rem_cap hQp
  have hInvmod := has_fmpq_poly_invmod_cap hQp
  have hAcbSet := has_acb_set_disj hAcb
  have hArbPos := has_arb_is_positive hArb
  have hArbNeg := has_arb_is_negative hArb
  have hEvalAcb := has_qqbar_eval_poly_acb hQq
  have hRefine := has_qqbar_refine_enclosure hQq
  simp only [TableImpl, brepNumField_fns, brepNumFieldSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_nf_is_zero_wp Γ hIsZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nf_equal_wp Γ hEqual⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nf_add_wp Γ hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nf_sub_wp Γ hSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nf_neg_wp Γ hNeg⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nf_mul_wp Γ hAlloc hSet hMul hRem⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nf_inv_wp Γ hIsZero hInvmod⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nf_sgn_wp Γ hIsNeg hAlloc hAcbSet hArbPos hArbNeg hEvalAcb hRefine⟩,
    trivial⟩

#assert_std3 brep_nf_is_zero_wp
#assert_std3 brep_nf_equal_wp
#assert_std3 brep_nf_add_wp
#assert_std3 brep_nf_sub_wp
#assert_std3 brep_nf_neg_wp
#assert_std3 brep_nf_mul_wp
#assert_std3 brep_nf_inv_wp
#assert_std3 brep_nf_sgn_wp
#assert_std3 brepNumField_allFns_wf
#assert_std3 brepNumFieldSpecs_sigs
#assert_std3 brepNumFieldSegCert

end LeanQbe.T.Examples.BRep.Proofs
