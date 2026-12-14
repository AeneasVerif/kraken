/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.RurCheck
public import LeanQbe.T.Examples.BRep.Query.Spec.RurCheck
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckMath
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
# FrameCalc V2.8 WP Proofs — IVT Bracket & Shared Heap Lemmas (`Fns 1–3`)
  (`BRep/Query/Proofs/RurCheckSignWp.lean`)

`Γ`-parametric FrameCalc V2.8 (`fperm`, `framecalc using`, `wp_loop_inv`, `c0_grind`,
`set_option framecalc.check true`, `set_option framecalc.foldPk true`, `<= std3`, `0 sorry`)
shared heap-framing lemmas plus WP proofs for Functions `1`–`3` of `BRep/Query/Src/RurCheck.lean`
(Functions `4`–`6` live in `RurCheckD5Wp.lean`, Functions `7`–`13` in `RurCheckWp.lean`):
1. `brep_rur_br_cmp_wp`: unbudgeted exact rational comparison.
2. `brep_rur_eval_fmpq_poly_rat_wp`: exact rational evaluation `p(x)` over `ℚ[t]`.
3. `brep_rur_check_ivt_wp`: exact IVT root bracket verification (`RurBracketOk M lo hi`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Query.Src.RurCheck
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared Heap, Monotonicity, Region, Borrow, & Context Helpers -/

public theorem rur_sep_lift_l {P P' R : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m0, P m0 → P' m0) (hm : (P ⋆ R) m) : (P' ⋆ R) m :=
  sep_mono h hm

private theorem rur_arfAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArfVal} {m : Mem 64}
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

private theorem rur_arbAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : ArbAt st p v m) : ArbAt st' p v m := by
  rcases hm with ⟨mv, rv, hrel, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨mv, rv, hrel, sep_iff.mpr ⟨m1, m2, hu, hd, rur_arfAt_mono hExt h1, h2⟩⟩

private theorem rur_acbAt_mono {st st' : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : AcbAt st p v m) : AcbAt st' p v m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, rur_arbAt_mono hExt h1, rur_arbAt_mono hExt h2⟩

public theorem rur_qqbarIsoAt_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {z : CComplex} {m : Mem 64} (hExt : st.Extends st') (hm : QqbarIsoAt st p P z m) :
    QqbarIsoAt st' p P z m := by
  rcases hm with ⟨enc, hne, hev, hcon, huniq, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨enc, hne, hev, hcon, huniq,
    sep_iff.mpr ⟨m1, m2, hu, hd, FmpzPolyAt.mono hExt h1, rur_acbAt_mono hExt h2⟩⟩

private theorem rur_bigRatAtRat_mono {st st' : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (hExt : st.Extends st') (hm : BigRat.AtRat st p q m) : BigRat.AtRat st' p q m :=
  BigRat.At.mono hExt hm

public theorem rur_bigRatAtRat_mono_sep {st st' : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (BigRat.AtRat st p q ⋆ R) m) : (BigRat.AtRat st' p q ⋆ R) m :=
  rur_sep_lift_l (fun _ h => rur_bigRatAtRat_mono hExt h) hm

private theorem rur_fieldAt_mono {st st' : PoolState} {p : BitVec 64} {F : RurFieldModel}
    {m : Mem 64} (hExt : st.Extends st') (hm : BrepRurFieldAt st p F m) :
    BrepRurFieldAt st' p F m := by
  rcases hm with ⟨Pz, hWf, hsep⟩
  have h1 := FmpqPolyAt.mono_sep hExt (by framecalc using hsep : (FmpqPolyAt st p F.minPoly ⋆ _) m)
  have h2 := rur_sep_lift_l (fun _ h => rur_qqbarIsoAt_mono hExt h)
    (by framecalc using h1 : (QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆ _) m)
  have h3 := rur_bigRatAtRat_mono_sep hExt
    (by framecalc using h2 : (BigRat.AtRat st (p + 136#64) F.lo ⋆ _) m)
  have h4 := rur_bigRatAtRat_mono_sep hExt
    (by framecalc using h3 : (BigRat.AtRat st (p + 152#64) F.hi ⋆ _) m)
  exact ⟨Pz, hWf, by fperm h4⟩

private theorem rur_fieldAt_mono_sep {st st' : PoolState} {p : BitVec 64} {F : RurFieldModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (BrepRurFieldAt st p F ⋆ R) m) : (BrepRurFieldAt st' p F ⋆ R) m :=
  rur_sep_lift_l (fun _ h => rur_fieldAt_mono hExt h) hm

private theorem rur_ctxAt_to_ptrs {ctx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxAt ctx st ar ⋆ R) m) :
    ∃ pool arena : BitVec 64, (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨pool, arena, hm1⟩, hm2⟩
  refine ⟨pool, arena, ?_⟩
  unfold FlintPolyCtxPtrs
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩

private theorem rur_ctxPtrs_to_at {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨pool, arena, hm1⟩, hm2⟩

private theorem rur_fmpqPolyAt_to_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {m : Mem 64} (hm : FmpqPolyAt st p P m) : ∃ alloc, FmpqPolyAtCap st p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail,
    hdnz, hlen, hlt, hden, hdd, hmem⟩
  exact ⟨hs.length + tail.length, cs, den, hd, hn, hz, hg, hP,
    cPtr, hdH, hs, tail, hdnz, hlen, rfl, hlt, hden, hdd, hmem⟩

private theorem rur_fmpqPolyAtCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolyAt st p P m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt, hden,
    hdd, hmem⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, by omega, hden, hdd,
    by simpa [hal] using hmem⟩

private theorem rur_fmpqPolyAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolySlotCap p alloc m := by
  rcases hm with ⟨cs, _, _, _, _, _, _, cPtr, hdH, hs, tail, _, hlen, hal, hlt, _, _, hmem⟩
  exact ⟨cPtr, hdH, cs.length, hs ++ tail, by simp [hlen], by simp [hal], hlt, hmem⟩

public theorem rur_at_to_withDom_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqPolyAt st p P ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hat, hm2⟩
  obtain ⟨alloc, hcap⟩ := rur_fmpqPolyAt_to_atCap hat
  obtain ⟨D, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨alloc, D, hdom⟩

public theorem rur_withDom_at_to_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAt st p P) D ⋆ R) m) :
    ∃ alloc : Nat, (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hat, hdom⟩, hm2⟩
  obtain ⟨alloc, hcap⟩ := rur_fmpqPolyAt_to_atCap hat
  exact ⟨alloc, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hcap, hdom⟩, hm2⟩⟩

public theorem rur_withDom_slot_to_slotCap {p : BitVec 64} {D : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (FmpqPolySlot p) D ⋆ R) m) :
    ∃ alloc : Nat, (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨alloc, hcap⟩, hdom⟩, hm2⟩
  exact ⟨alloc, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hcap, hdom⟩, hm2⟩⟩

public theorem rur_withDom_atCap_to_withDom_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpqPolyAt st p P) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => rur_fmpqPolyAtCap_to_at h) hm

public theorem rur_withDom_slotCap_to_withDom_slot {p : BitVec 64} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m) :
    (WithDom (FmpqPolySlot p) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => ⟨alloc, h⟩) hm

public theorem rur_withDom_atCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) : (FmpqPolyAt st p P ⋆ R) m :=
  rur_sep_lift_l (fun _ h => rur_fmpqPolyAtCap_to_at h) (withDom_elim hm)

public theorem rur_withDom_atCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => rur_fmpqPolyAtCap_to_slotCap h) hm

public theorem rur_withDom_at_to_slot {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAt st p P) D ⋆ R) m) : (WithDom (FmpqPolySlot p) D ⋆ R) m := by
  obtain ⟨alloc, hc⟩ := rur_withDom_at_to_atCap hm
  exact rur_withDom_slotCap_to_withDom_slot (rur_withDom_atCap_to_slotCap hc)

private theorem rur_fmpqPolyAtCap_mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hExt : st.Extends st') (hm : FmpqPolyAtCap st p P alloc m) :
    FmpqPolyAtCap st' p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt, hden,
    hdd, hmem⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt,
    BigIntListDenotes.mono hExt hden, BigInt.Denotes.mono hExt hdd, hmem⟩

public theorem rur_withDom_atCap_mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpqPolyAtCap st' p P alloc) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => rur_fmpqPolyAtCap_mono hExt h) hm

public theorem rur_withDom_at_mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (WithDom (FmpqPolyAt st p P) D ⋆ R) m) :
    (WithDom (FmpqPolyAt st' p P) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => FmpqPolyAt.mono hExt h) hm

public theorem rur_slotCap_atCap_ne {st : PoolState} {p q : BitVec 64} {al1 al2 : Nat}
    {P : FmpqPoly} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p al1) d1 ⋆ WithDom (FmpqPolyAtCap st q P al2) d2 ⋆ R) m) :
    p ≠ q := by
  have h1 : (WithDom (FmpqPolySlotCap p al1) d1 ⋆
      (WithDom (FmpqPolyAtCap st q P al2) d2 ⋆ R)) m := by fperm hm
  rcases sep_iff.mp (withDom_elim h1) with ⟨m1, m2, hu1, hd1,
    ⟨c1, hdH1, n1, ws1, _, _, _, h1m⟩, hm2⟩
  have h3 : (WithDom (FmpqPolyAtCap st q P al2) d2 ⋆ (cell64 p c1 ⋆
      cell64 (p + 8#64) hdH1 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n1) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 al1) ⋆ array64 c1 ws1 ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu1, hd1, h1m, hm2⟩; fperm h0
  rcases sep_iff.mp (withDom_elim h3) with ⟨m3, m4, hu2, hd2,
    ⟨_, _, _, _, _, _, _, c2, _, _, _, _, _, _, _, _, _, h3m⟩, hm4⟩
  have h0 := sep_iff.mpr ⟨m3, m4, hu2, hd2, h3m, hm4⟩
  exact cell64_sep_ne (by framecalc using h0 : (cell64 p c1 ⋆ cell64 q c2 ⋆ _) m)

public theorem rur_fmpqPolyAtCap_load_len {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    P.length < 2 ^ 58 ∧ loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.length) := by
  rcases sep_iff.mp (withDom_elim hm) with ⟨m1, m2, hu, hd,
    ⟨cs, den, hdp, hn, _, _, hP, cPtr, hdH, hs, tail, _, hlen, hal, hlt, _, _, hm1⟩, hm2⟩
  have hPlen : P.length = cs.length := by rw [hP, qPolyOfZPoly_length hn hdp]
  refine ⟨by omega, ?_⟩
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  rw [← hPlen] at h0
  exact loadVal_cell64 (by
    framecalc using h0 : (cell64 (p + 16#64) (BitVec.ofNat 64 P.length) ⋆ _) m)

public theorem rur_fmpqPolyAt_load_len {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqPolyAt st p P ⋆ R) m) :
    P.length < 2 ^ 58 ∧ loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.length) := by
  obtain ⟨alloc, D, hdom⟩ := rur_at_to_withDom_atCap hm
  exact rur_fmpqPolyAtCap_load_len hdom

public theorem rur_retire_withDom {arena : BitVec 64} {P : Mem 64 → Prop} {D : BitVec 64 → Prop}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arena ar ⋆ WithDom P D ⋆ R) m) :
    (FlintArenaAt arena (ar.retire D) ⋆ R) m := by
  have h1 : (WithDom P D ⋆ (FlintArenaAt arena ar ⋆ R)) m := by fperm hm
  exact arena_absorb_memDom (by fperm (withDom_toMemDom h1))

public theorem rur_ctxPtrs_retire_withDom {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {P : Mem 64 → Prop} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom P D ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st (ar.retire D) ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm ⊢
  have h1 := rur_retire_withDom (by fperm hm :
    (FlintArenaAt arena ar ⋆ WithDom P D ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m)
  fperm h1

public theorem rur_qqbarCtx_unpack_ptrs {qctxPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ R) m) :
    ∃ polyPtr arbPtr poolPtr arenaPtr : BitVec 64,
      scrCap < 2 ^ 58 ∧
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
       cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
       cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
       region scrPtr scrCap ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mQ, mR, huQ, hdQ, ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hLt, hmQ⟩, hmR⟩
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hLt, ?_⟩
  unfold FlintPolyCtxPtrs
  have h0 := sep_iff.mpr ⟨mQ, mR, huQ, hdQ, hmQ, hmR⟩; fperm h0

public theorem rur_qqbarCtx_repack_ptrs {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hLt : scrCap < 2 ^ 58)
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ R) m) :
    (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm
  have h0 : ((cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap) ⋆ R) m := by fperm hm
  exact rur_sep_lift_l (fun _ h => ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hLt, h⟩) h0

public theorem rur_qqbarCtx_retire_withDom {qctxPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {P : Mem 64 → Prop} {D : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ WithDom P D ⋆ R) m) :
    (QqbarCtxAt qctxPtr st (ar.retire D) scrPtr scrCap ⋆ R) m := by
  obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hLt, h1⟩ := rur_qqbarCtx_unpack_ptrs
    (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  have h2 := rur_ctxPtrs_retire_withDom (by framecalc using h1 :
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆ WithDom P D ⋆ _) m)
  have h3 := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := st) (ar := ar.retire D) (m := m) hLt (by framecalc using h2)
  fperm h3

public theorem rur_qqbarCtx_retire_region {qctxPtr scrPtr p : BitVec 64} {scrCap n : Nat}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ 2 ^ 64)
    (hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ region p n ⋆ R) m) :
    (QqbarCtxAt qctxPtr st (ar.retire (inRange p n)) scrPtr scrCap ⋆ R) m := by
  obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hLt, h1⟩ := rur_qqbarCtx_unpack_ptrs
    (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  unfold FlintPolyCtxPtrs at h1
  have h2 := arena_absorb_region hn (by framecalc using h1 :
    (FlintArenaAt arenaPtr ar ⋆ region p n ⋆ _) m)
  have h3 := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := st) (ar := ar.retire (inRange p n)) (m := m) hLt
    (by unfold FlintPolyCtxPtrs; framecalc using h2)
  fperm h3

private theorem rur_region16_to_brSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) :
    BigRat.Slot p m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 2 (by decide) hm
  match xs, hlen with
  | [w0, w1], _ =>
    simp only [array64] at hxs
    exact ⟨w0, w1, by fperm hxs⟩

private theorem rur_brSlot_to_region16 {p : BitVec 64} {m : Mem 64} (hm : BigRat.Slot p m) :
    region p 16 m := by
  rcases hm with ⟨w0, w1, hcells⟩
  rcases sep_iff.mp hcells with ⟨m0, m1, rfl, hd, h0, h1⟩
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m0, m1, rfl, hd, cell64_to_region h0, cell64_to_region h1⟩

private theorem rur_brAtRat_to_region16 {st : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (hm : BigRat.AtRat st p q m) : region p 16 m := by
  rcases hm with ⟨hn, hd, hcells, _, _⟩
  exact rur_brSlot_to_region16 ⟨hn, hd, hcells⟩

public theorem rur_region8_to_cell64 {p : BitVec 64} {m : Mem 64} (hm : region p 8 m) :
    ∃ w : BitVec 64, cell64 p w m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 1 (by decide) hm
  match xs, hlen with
  | [w0], _ =>
    simp only [array64] at hxs
    exact ⟨w0, by fperm hxs⟩

private theorem rur_hdr32_memDom {p w0 w1 w2 w3 : BitVec 64} {m : Mem 64}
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

private theorem rur_inRange_eq_base_eq {a b : BitVec 64} {n : Nat}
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

private theorem rur_region24_to_cells {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hm
  match xs, hlen with
  | [w0, w1, w2], _ =>
    simp only [array64] at hxs
    have h8 : p + 8 = p + 8#64 := rfl
    have h16 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [h16, h8] at hxs
    exact ⟨w0, w1, w2, by fperm hxs⟩

private theorem rur_cells24_to_region {p w0 w1 w2 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m) :
    region p 24 m := by
  have h0 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2)) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m0, m12, rfl, hd0, hc0, hc12⟩
  rcases sep_iff.mp hc12 with ⟨m1, m2, rfl, hd1, hc1, hc2⟩
  have h8 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hr12 : region (p + 8#64) 16 (m1.union m2) := by
    rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide), h8]
    exact sep_iff.mpr ⟨m1, m2, rfl, hd1, cell64_to_region hc1, cell64_to_region hc2⟩
  rw [show (24 : Nat) = 8 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m0, m1.union m2, rfl, hd0, cell64_to_region hc0, hr12⟩

private theorem rur_region16_to_magSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) :
    MagSlot p m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 2 (by decide) hm
  match xs, hlen with
  | [w0, w1], _ =>
    simp only [array64] at hxs
    exact ⟨w0, w1, by fperm hxs⟩

private theorem rur_region40_to_arbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨w0, w1, w2, h1'⟩ := rur_region24_to_cells h1
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1'⟩, rur_region16_to_magSlot h2⟩

public theorem rur_region80_to_acbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 80 m) :
    AcbSlot p m := by
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, rur_region40_to_arbSlot h1, rur_region40_to_arbSlot h2⟩

private theorem rur_arbSlot_to_region40 {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    region p 40 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1⟩, ⟨m0, e0, h2⟩⟩
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, rur_cells24_to_region h1, rur_brSlot_to_region16 ⟨m0, e0, h2⟩⟩

private theorem rur_acbSlot_to_region80 {p : BitVec 64} {m : Mem 64} (hm : AcbSlot p m) :
    region p 80 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, rur_arbSlot_to_region40 h1, rur_arbSlot_to_region40 h2⟩

private theorem rur_arbAt_to_slot {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ArbSlot p m := by
  rcases hm with ⟨_, _, _, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, _, h1⟩, ⟨m0, e0, _, _, h2⟩⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1⟩, ⟨m0, e0, h2⟩⟩

public theorem rur_acbAt_to_slot {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : AcbSlot p m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, rur_arbAt_to_slot h1, rur_arbAt_to_slot h2⟩

private theorem rur_arbReads_of_arbAt {st : PoolState} {p : BitVec 64} {v : ArbVal}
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

public theorem rur_arbReads_of_acbAt_fst {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : ArbReads st m p v.1 := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, hm2⟩
  rcases sep_iff.mp h1 with ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩
  have h0 : (ArbAt st p v.1 ⋆ (ArbAt st (p + 40#64) v.2 ⋆ R)) m := by
    have h := sep_iff.mpr
      ⟨m1a.union m1b, m2, hu, hd, sep_iff.mpr ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩, hm2⟩
    fperm h
  exact rur_arbReads_of_arbAt h0

public theorem rur_arb_pool_unpack {arbPtr poolPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ R) m) :
    (BiPool.At poolPtr st ⋆
      (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R)) m := by
  rcases sep_iff.mp hm with ⟨mA, mR, hu, hd, ⟨_, _, _, hA⟩, hmR⟩
  have h0 := sep_iff.mpr ⟨mA, mR, hu, hd, hA, hmR⟩
  fperm h0

public theorem rur_fmpzPolyAt_to_withDom_atCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hAt, hm2⟩
  obtain ⟨alloc, hCap⟩ := fmpzPolyAt_to_atCap hAt
  obtain ⟨D, hDom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hCap, hm2⟩)
  exact ⟨alloc, D, hDom⟩

public theorem rur_withDom_fmpzAtCap_mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (WithDom (FmpzPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st' p P alloc) D ⋆ R) m :=
  withDom_mono_pred (P' := FmpzPolyAtCap st' p P alloc) (fun _ h => FmpzPolyAtCap.mono hExt h) hm

@[expose] public def rurOptRegion (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else region p n

public theorem rur_arena_absorb_optRegion {arena p : BitVec 64} {n : Nat} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : n ≤ 2 ^ 64) (hArWf : ar.Wf)
    (hm : (FlintArenaAt arena ar ⋆ rurOptRegion p n ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arena ar' ⋆ R) m := by
  unfold rurOptRegion at hm
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm
    exact ⟨ar, hArWf, ArenaState.Extends.refl ar, by fperm hm⟩
  · simp only [hp, ↓reduceIte] at hm
    exact ⟨ar.retire (inRange p n), ArenaState.Wf.retire hArWf,
      ArenaState.Extends.retire ar _, arena_absorb_region hn hm⟩

public theorem rur_alloc_opt_step {arenaPtr ptr : BitVec 64} {n : Nat}
    {ar0 arCur : ArenaState} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hCurWf : arCur.Wf) (hExt0 : ar0.Extends arCur)
    (hRes : (ptr = 0#64 ∧ (FlintArenaAt arenaPtr arCur ⋆ Rest) m) ∨
      (ptr = arCur.bufPtr + BitVec.ofNat 64 arCur.top ∧ ptr ≠ 0#64 ∧
       n ≤ arCur.cap - arCur.top ∧
       (arCur.bump n).Wf ∧ arCur.Extends (arCur.bump n) ∧
       (FlintArenaAt arenaPtr (arCur.bump n) ⋆ region ptr n ⋆ Rest) m)) :
    ∃ arNext : ArenaState, arNext.Wf ∧ ar0.Extends arNext ∧
      (FlintArenaAt arenaPtr arNext ⋆ rurOptRegion ptr n ⋆ Rest) m := by
  rcases hRes with ⟨rfl, hm⟩ | ⟨_, hNe, _, hWf1, hExt1, hm⟩
  · exact ⟨arCur, hCurWf, hExt0, by unfold rurOptRegion; simp; fperm hm⟩
  · exact ⟨arCur.bump n, hWf1, ArenaState.Extends.trans hExt0 hExt1,
      by unfold rurOptRegion; simp only [hNe, ↓reduceIte]; fperm hm⟩

public theorem rur_prec_double_bounds {prec lim' : BitVec 64}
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

public theorem rur_unpack_withDom_fmpqAt {st : PoolState} {p : BitVec 64} {A : FmpqPoly}
    {dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAt st p A) dA ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
      0 < den ∧ zPolyIsNormal cs ∧ (cs = [] → den = 1) ∧
      (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧
      A = qPolyOfZPoly cs den ∧ hs.length = cs.length ∧
      hs.length + tail.length < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧ BigInt.Denotes st hd (den : Int) ∧
      (∀ k : BitVec 64, dA k ↔
        inRange p 32 k ∨ inRange cPtr (8 * (hs.length + tail.length)) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
       array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mA, mR, huA, hdA,
    ⟨⟨cs, den, hdp, hzn, hcz, hcg, hAeq, cPtr, hd, hs, tail, _, hhl, hallt, hhd, hdd, hcells⟩,
     hdom⟩, hmR⟩
  have hGrp : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + tail.length))) ⋆
      array64 cPtr (hs ++ tail)) mA := by fperm hcells
  rcases sep_iff.mp hGrp with ⟨mH, mArr, rfl, _, hH, hArr⟩
  have hDomH : MemDom (inRange p 32) mH := rur_hdr32_memDom hH
  have hDomArr : MemDom (inRange cPtr (8 * (hs.length + tail.length))) mArr := by
    have hlen : (hs ++ tail).length = hs.length + tail.length := by simp
    have hr : region cPtr (8 * (hs.length + tail.length)) mArr := by
      simpa [hlen] using array64_to_region (by simp; omega) hArr
    exact region_to_memDom (by omega) hr
  have hDomEq : ∀ k : BitVec 64, dA k ↔
      inRange p 32 k ∨ inRange cPtr (8 * (hs.length + tail.length)) k := by
    intro k
    have hk := (hdom k).symm
    rw [union_eq, mem_union_iff, hDomH k, hDomArr k] at hk
    exact hk
  refine ⟨cs, den, cPtr, hd, hs, tail, hdp, hzn, hcz, hcg, hAeq, hhl, hallt, hhd, hdd, hDomEq, ?_⟩
  have h0 := sep_iff.mpr ⟨mH.union mArr, mR, huA, hdA, hcells, hmR⟩; fperm h0

public theorem rur_borrow_num_view {st : PoolState} {numView aPtr cPtr : BitVec 64} {cs : FmpzPoly}
    {hs tail : List (BitVec 64)} {allocA : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hNorm : zPolyIsNormal cs) (hHsLen : hs.length = cs.length)
    (hAllocEq : hs.length + tail.length = allocA) (hAllocLt : allocA < 2 ^ 58)
    (hDen : BigIntListDenotes st hs cs)
    (hm : (region numView 24 ⋆ array64 cPtr (hs ++ tail) ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R) m) :
    storeOk m i64 numView ∧
    loadVal (storeMem m i64 numView cPtr) i64 (aPtr + 16#64) =
      some (BitVec.ofNat 64 cs.length) ∧
    storeOk (storeMem m i64 numView cPtr) i64 (numView + 8#64) ∧
    loadVal (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
      (BitVec.ofNat 64 cs.length)) i64 (aPtr + 24#64) = some (BitVec.ofNat 64 allocA) ∧
    storeOk (storeMem (storeMem m i64 numView cPtr)
      i64 (numView + 8#64) (BitVec.ofNat 64 cs.length))
      i64 (numView + 16#64) ∧
    (∀ k : BitVec 64, ¬ (inRange numView 24 k ∧ inRange cPtr (8 * allocA) k)) ∧
    (WithDom (FmpzPolyAtCap st numView cs allocA)
      (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)
      (storeMem (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
        (BitVec.ofNat 64 cs.length)) i64 (numView + 16#64) (BitVec.ofNat 64 allocA)) := by
  have hPair : ((region numView 24 ⋆ array64 cPtr (hs ++ tail)) ⋆
      (cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) m := by fperm hm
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
  obtain ⟨w0, w1, w2, hCells0⟩ := rur_region24_to_cells hHdr0
  have hFlat : (cell64 numView w0 ⋆ cell64 (numView + 8#64) w1 ⋆ cell64 (numView + 16#64) w2 ⋆
      array64 cPtr (hs ++ tail) ⋆ cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R) m := by
    have h0 := sep_iff.mpr
      ⟨mV0, mR, huV0, hdV0, sep_iff.mpr ⟨mHdr0, mArr0, huHA, hdHA, hCells0, hArr0⟩, hmR⟩
    fperm h0
  obtain ⟨hst0, hm1⟩ := store_cell64 cPtr (by framecalc using hFlat : (cell64 numView w0 ⋆ _) m)
  have hLdLen : loadVal (storeMem m i64 numView cPtr) i64 (aPtr + 16#64) =
      some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (by framecalc using hm1 :
      (cell64 (aPtr + 16#64) _ ⋆ _) (storeMem m i64 numView cPtr))
  obtain ⟨hst1, hm2⟩ := store_cell64 (BitVec.ofNat 64 cs.length)
    (by framecalc using hm1 : (cell64 (numView + 8#64) w1 ⋆ _) (storeMem m i64 numView cPtr))
  have hLdAlloc : loadVal (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
      (BitVec.ofNat 64 cs.length)) i64 (aPtr + 24#64) = some (BitVec.ofNat 64 allocA) :=
    loadVal_cell64 (by framecalc using hm2 : (cell64 (aPtr + 24#64) _ ⋆ _)
      (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64) (BitVec.ofNat 64 cs.length)))
  obtain ⟨hst2, hm3⟩ := store_cell64 (BitVec.ofNat 64 allocA)
    (by framecalc using hm2 : (cell64 (numView + 16#64) w2 ⋆ _)
      (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64) (BitVec.ofNat 64 cs.length)))
  refine ⟨hst0, hLdLen, hst1, hLdAlloc, hst2, hDisj, ?_⟩
  let m3 := storeMem (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
    (BitVec.ofNat 64 cs.length)) i64 (numView + 16#64) (BitVec.ofNat 64 allocA)
  have hGroup : (((cell64 numView cPtr ⋆ cell64 (numView + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (numView + 16#64) (BitVec.ofNat 64 allocA)) ⋆ array64 cPtr (hs ++ tail)) ⋆
      (cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) m3 := by fperm hm3
  rcases sep_iff.mp hGroup with ⟨mV, mR', huV, hdV, hV, hmR'⟩
  rcases sep_iff.mp hV with ⟨mH, mA, rfl, hdHA', hH, hA⟩
  have hDomH : MemDom (inRange numView 24) mH :=
    region_to_memDom (by decide) (rur_cells24_to_region hH)
  have hDomA : MemDom (inRange cPtr (8 * allocA)) mA := by
    have hlen : (hs ++ tail).length = allocA := by simp [hAllocEq]
    have hr : region cPtr (8 * allocA) mA := by
      simpa [hlen] using array64_to_region (by simp [hAllocEq]; omega) hA
    exact region_to_memDom (by omega) hr
  have hDomV : MemDom (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) (mH.union mA) :=
    fun k => by rw [union_eq, mem_union_iff, hDomH k, hDomA k]
  have hAtCap : FmpzPolyAtCap st numView cs allocA (mH.union mA) := by
    refine ⟨hNorm, cPtr, hs, tail, hHsLen, hAllocEq, hAllocLt, hDen, ?_⟩
    have h0 := sep_iff.mpr ⟨mH, mA, rfl, hdHA', hH, hA⟩; fperm h0
  have hOut : (WithDom (FmpzPolyAtCap st numView cs allocA)
      (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) ⋆
      (cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) m3 :=
    sep_iff.mpr ⟨mH.union mA, mR', huV, hdV, ⟨hAtCap, hDomV⟩, hmR'⟩
  fperm hOut

public theorem rur_restore_num_view_dom {st st' : PoolState} {numView aPtr cPtr hd : BitVec 64}
    {cs : FmpzPoly} {den allocA : Nat} {A : FmpqPoly} {dA : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hDenPos : 0 < den) (hNorm : zPolyIsNormal cs)
    (hZero : cs = [] → den = 1) (hGcd : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1)
    (hA : A = qPolyOfZPoly cs den) (hDenHd : BigInt.Denotes st hd (den : Int))
    (hAllocPos : 0 < allocA) (hAllocLt : allocA < 2 ^ 58)
    (hDomEq : ∀ k : BitVec 64, dA k ↔ inRange aPtr 32 k ∨ inRange cPtr (8 * allocA) k)
    (hDisj : ∀ k : BitVec 64, ¬ (inRange numView 24 k ∧ inRange cPtr (8 * allocA) k))
    (hm : (WithDom (FmpzPolyAtCap st' numView cs allocA)
        (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) ⋆
      cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R) m) :
    (region numView 24 ⋆ WithDom (FmpqPolyAt st' aPtr A) dA ⋆ R) m := by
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
  have hRegH : region numView 24 mH := rur_cells24_to_region hH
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
    have hd1 := hDisj k; have hd2 := hDisj' k; grind
  have hcEq : cPtr' = cPtr := rur_inRange_eq_base_eq (by omega) (by omega) hRangeEq
  subst hcEq
  have hFlat : (((cell64 aPtr cPtr' ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hs'.length + tail'.length))) ⋆
      array64 cPtr' (hs' ++ tail')) ⋆ (region numView 24 ⋆ R)) m := by
    rw [hAlloc']
    have h0 := sep_iff.mpr ⟨mH.union mA, mRest, huV, hdV,
      sep_iff.mpr ⟨mH, mA, rfl, hdHA', hRegH, hAarr⟩, hmRest⟩
    fperm h0
  have hFmpqDom : ∀ m0, ((cell64 aPtr cPtr' ⋆ cell64 (aPtr + 8#64) hd ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hs'.length + tail'.length))) ⋆
      array64 cPtr' (hs' ++ tail')) m0 → WithDom (FmpqPolyAt st' aPtr A) dA m0 := by
    intro m0 hm0
    rcases sep_iff.mp hm0 with ⟨mHd0, mAr0, rfl, hd0, hHd0, hAr0⟩
    have hAt : FmpqPolyAt st' aPtr A (mHd0.union mAr0) :=
      ⟨cs, den, hDenPos, hNorm, hZero, hGcd, hA, cPtr', hd, hs', tail', by omega, hLen',
        by omega, hDen', BigInt.Denotes.mono hExt hDenHd,
        by have h := sep_iff.mpr ⟨mHd0, mAr0, rfl, hd0, hHd0, hAr0⟩; fperm h⟩
    have hDomHd0 : MemDom (inRange aPtr 32) mHd0 := rur_hdr32_memDom hHd0
    have hDomAr0 : MemDom (inRange cPtr' (8 * allocA)) mAr0 := by
      have hlen : (hs' ++ tail').length = allocA := by simp [hAlloc']
      have hr : region cPtr' (8 * allocA) mAr0 := by
        simpa [hlen] using array64_to_region (by simp [hAlloc']; omega) hAr0
      exact region_to_memDom (by omega) hr
    exact ⟨hAt, fun k => by rw [union_eq, mem_union_iff, hDomHd0 k, hDomAr0 k, ← hDomEq k]⟩
  have hOut := rur_sep_lift_l hFmpqDom hFlat
  fperm hOut

public theorem rur_fieldAt_unpack_full {st : PoolState} {p : BitVec 64} {F : RurFieldModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BrepRurFieldAt st p F ⋆ R) m) :
    ∃ (Pz : FmpzPoly) (enc0 : AcbVal),
      RurFieldAlgebraWf F ∧
      Pz ≠ [] ∧ evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0) ∧
      enc0.contains (F.theta, (0 : CReal)) ∧
      (∀ w : CComplex, enc0.contains w → evalZPolyC Pz w = (0, 0) → w = (F.theta, (0 : CReal))) ∧
      (FmpzPolyAt st (p + 32#64) Pz ⋆ AcbAt st (p + 56#64) enc0 ⋆
       FmpqPolyAt st p F.minPoly ⋆
       BigRat.AtRat st (p + 136#64) F.lo ⋆
       BigRat.AtRat st (p + 152#64) F.hi ⋆
       cell64 (p + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mNf, mR0, huNf, hdNf, ⟨Pz, hWf, hmNfBody⟩, hmR0⟩
  have hmQq : (QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      (FmpqPolyAt st p F.minPoly ⋆ BigRat.AtRat st (p + 136#64) F.lo ⋆
       BigRat.AtRat st (p + 152#64) F.hi ⋆
       cell64 (p + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mNf, mR0, huNf, hdNf, hmNfBody, hmR0⟩; fperm h0
  rcases sep_iff.mp hmQq with ⟨mQq, mR1, huQq, hdQq,
    ⟨enc0, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, hmQqBody⟩, hmR1⟩
  have h56 : (p + 32#64) + 24#64 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [h56] at hmQqBody
  refine ⟨Pz, enc0, hWf, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, ?_⟩
  have h0 := sep_iff.mpr ⟨mQq, mR1, huQq, hdQq, hmQqBody, hmR1⟩; fperm h0

public theorem rur_fieldAt_unpack_minPoly {st : PoolState} {p : BitVec 64} {F : RurFieldModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BrepRurFieldAt st p F ⋆ R) m) :
    ∃ (Pz : FmpzPoly) (allocM : Nat) (dM : BitVec 64 → Prop),
      RurFieldAlgebraWf F ∧
      (WithDom (FmpqPolyAtCap st p F.minPoly allocM) dM ⋆
       QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
       BigRat.AtRat st (p + 136#64) F.lo ⋆
       BigRat.AtRat st (p + 152#64) F.hi ⋆
       cell64 (p + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mNf, mR0, huNf, hdNf, ⟨Pz, hWf, hmNfBody⟩, hmR0⟩
  have h0 : (FmpqPolyAt st p F.minPoly ⋆
      (QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
       BigRat.AtRat st (p + 136#64) F.lo ⋆
       BigRat.AtRat st (p + 152#64) F.hi ⋆
       cell64 (p + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R)) m := by
    have h := sep_iff.mpr ⟨mNf, mR0, huNf, hdNf, hmNfBody, hmR0⟩; fperm h
  obtain ⟨allocM, dM, hM⟩ := rur_at_to_withDom_atCap h0
  exact ⟨Pz, allocM, dM, hWf, by fperm hM⟩

public theorem rur_fieldAt_repack_minPoly {st st1 : PoolState} {p : BitVec 64}
    {F : RurFieldModel} {Pz : FmpzPoly} {allocM : Nat} {dM : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hWf : RurFieldAlgebraWf F) (hExt : st.Extends st1)
    (hm : (WithDom (FmpqPolyAtCap st1 p F.minPoly allocM) dM ⋆
      QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      BigRat.AtRat st (p + 136#64) F.lo ⋆
      BigRat.AtRat st (p + 152#64) F.hi ⋆
      cell64 (p + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m) :
    (BrepRurFieldAt st1 p F ⋆ R) m := by
  have h1 := rur_withDom_atCap_to_at (by framecalc using hm :
    (WithDom (FmpqPolyAtCap st1 p F.minPoly allocM) dM ⋆ _) m)
  have h2 := rur_sep_lift_l (fun _ h => rur_qqbarIsoAt_mono hExt h)
    (by framecalc using h1 : (QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆ _) m)
  have h3 := rur_bigRatAtRat_mono_sep hExt
    (by framecalc using h2 : (BigRat.AtRat st (p + 136#64) F.lo ⋆ _) m)
  have h4 := rur_bigRatAtRat_mono_sep hExt
    (by framecalc using h3 : (BigRat.AtRat st (p + 152#64) F.hi ⋆ _) m)
  have h5 : ((FmpqPolyAt st1 p F.minPoly ⋆
      QqbarIsoAt st1 (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      BigRat.AtRat st1 (p + 136#64) F.lo ⋆
      BigRat.AtRat st1 (p + 152#64) F.hi ⋆
      cell64 (p + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆ R) m := by fperm h4
  exact rur_sep_lift_l (fun _ h => ⟨Pz, hWf, h⟩) h5

public theorem rur_arb_nf_repack
    {st stCur : PoolState} {ar arCur : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr enc ev : BitVec 64}
    {scrCap allocPz : Nat} {F : RurFieldModel} {Pz : FmpzPoly} {enc0 : AcbVal}
    {dPz : BitVec 64 → Prop} {R1 : Mem 64 → Prop} {mCur : Mem 64}
    (hArCurWf : arCur.Wf) (hArExtCur : ar.Extends arCur) (hScrCapLt : scrCap < 2 ^ 58)
    (hExtCur : st.Extends stCur) (hWf : RurFieldAlgebraWf F)
    (hPzNe : Pz ≠ []) (hPzEv : evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0))
    (hEnc0Con : enc0.contains (F.theta, (0 : CReal)))
    (hEnc0Uniq : ∀ w : CComplex, enc0.contains w → evalZPolyC Pz w = (0, 0) →
      w = (F.theta, (0 : CReal)))
    (hmCur : (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbSlot enc ⋆ AcbSlot ev ⋆
      WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
      cell64 (qctxPtr + 8#64) arbPtr ⋆ cell64 qctxPtr polyPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      FlintArenaAt arenaPtr arCur ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆
      AcbAt st (nfPtr + 56#64) enc0 ⋆
      BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
      cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R1) mCur) :
    ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ BrepRurFieldAt stCur nfPtr F ⋆ R1) mCur := by
  have hArbUnp := rur_arb_pool_unpack (by framecalc using hmCur :
    (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ _) mCur)
  have hEncReg := rur_sep_lift_l (P' := region enc 80) (fun _ h => rur_acbSlot_to_region80 h)
    (by framecalc using hArbUnp : (AcbSlot enc ⋆ _) mCur)
  have hEvReg := rur_sep_lift_l (P' := region ev 80) (fun _ h => rur_acbSlot_to_region80 h)
    (by framecalc using hEncReg : (AcbSlot ev ⋆ _) mCur)
  have hRet1 := arena_absorb_region (by decide : 80 ≤ 2 ^ 64)
    (by framecalc using hEvReg : (FlintArenaAt arenaPtr arCur ⋆ region enc 80 ⋆ _) mCur)
  have hRet2 := arena_absorb_region (by decide : 80 ≤ 2 ^ 64)
    (by framecalc using hRet1 : (FlintArenaAt arenaPtr _ ⋆ region ev 80 ⋆ _) mCur)
  let arRet := (arCur.retire (inRange enc 80)).retire (inRange ev 80)
  have hArRetWf : arRet.Wf := ArenaState.Wf.retire (ArenaState.Wf.retire hArCurWf)
  have hArRetExt : ar.Extends arRet := ArenaState.Extends.trans hArExtCur
    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _))
  have hCtx := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := stCur) (ar := arRet) (m := mCur) hScrCapLt
    (by unfold FlintPolyCtxPtrs; framecalc using hRet2)
  have hPzBack := rur_sep_lift_l (P' := FmpzPolyAt stCur (nfPtr + 32#64) Pz)
    (fun _ h => fmpzPolyAtCap_to_at h) (withDom_elim (by framecalc using hCtx :
      (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mCur))
  have hMinBack := FmpqPolyAt.mono_sep hExtCur
    (by framecalc using hPzBack : (FmpqPolyAt st nfPtr F.minPoly ⋆ _) mCur)
  have hEnc0Back := rur_sep_lift_l (P' := AcbAt stCur (nfPtr + 56#64) enc0)
    (fun _ h => rur_acbAt_mono hExtCur h)
    (by framecalc using hMinBack : (AcbAt st (nfPtr + 56#64) enc0 ⋆ _) mCur)
  have hLoBack := rur_bigRatAtRat_mono_sep hExtCur
    (by framecalc using hEnc0Back : (BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ _) mCur)
  have hHiBack := rur_bigRatAtRat_mono_sep hExtCur
    (by framecalc using hLoBack : (BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆ _) mCur)
  have hQqPack : ((FmpzPolyAt stCur (nfPtr + 32#64) Pz ⋆
      AcbAt stCur ((nfPtr + 32#64) + 24#64) enc0) ⋆
      (FmpqPolyAt stCur nfPtr F.minPoly ⋆
       BigRat.AtRat stCur (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat stCur (nfPtr + 152#64) F.hi ⋆
       cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ R1)) mCur := by
    have h56 : (nfPtr + 32#64) + 24#64 = nfPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [h56]; fperm hHiBack
  have hQqIso := rur_sep_lift_l (P' := QqbarIsoAt stCur (nfPtr + 32#64) Pz (F.theta, (0 : CReal)))
    (fun _ h => ⟨enc0, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, h⟩) hQqPack
  have hNfPack : ((FmpqPolyAt stCur nfPtr F.minPoly ⋆
      QqbarIsoAt stCur (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      BigRat.AtRat stCur (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat stCur (nfPtr + 152#64) F.hi ⋆
      cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ R1)) mCur := by fperm hQqIso
  have hNf := rur_sep_lift_l (P' := BrepRurFieldAt stCur nfPtr F) (fun _ h => ⟨Pz, hWf, h⟩) hNfPack
  exact ⟨arRet, hArRetWf, hArRetExt, by fperm hNf⟩

/-! ## 2. Function 1: `brep_rur_br_cmp_wp` -/

public theorem brep_rur_br_cmp_wp (Γ : Env)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, brepRurBrCmpSpec xs m Q X → Func.wp Γ brep_rur_br_cmp.body xs m Q X := by
  dsimp [brep_rur_br_cmp]
  rintro ⟨poolPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hStWf, hm, hQ⟩
  rcases sep_iff.mp (by framecalc using hm : (BigRat.AtRat st aPtr qa ⋆ _) m) with
    ⟨mA, mRA, huA, hdA, ⟨haN, haD, hAcells, hDenAN, hDenAD⟩, hmRA⟩
  have hmAflat : (BigRat.AtRat st bPtr qb ⋆ (cell64 aPtr haN ⋆ cell64 (aPtr + 8#64) haD ⋆
      BiPool.At poolPtr st ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mA, mRA, huA, hdA, hAcells, hmRA⟩; fperm h0
  rcases sep_iff.mp hmAflat with
    ⟨mB, mRB, huB, hdB, ⟨hbN, hbD, hBcells, hDenBN, hDenBD⟩, hmRB⟩
  have hFlat : (BiPool.At poolPtr st ⋆ cell64 aPtr haN ⋆ cell64 (aPtr + 8#64) haD ⋆
      cell64 bPtr hbN ⋆ cell64 (bPtr + 8#64) hbD ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mB, mRB, huB, hdB, hBcells, hmRB⟩; fperm h0
  have hRepack : ∀ {st' : PoolState} {m' : Mem 64}, st.Extends st' →
      (BiPool.At poolPtr st' ⋆ cell64 aPtr haN ⋆ cell64 (aPtr + 8#64) haD ⋆
       cell64 bPtr hbN ⋆ cell64 (bPtr + 8#64) hbD ⋆ R) m' →
      (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' aPtr qa ⋆ BigRat.AtRat st' bPtr qb ⋆ R) m' := by
    intro st' m' hExt hm'
    have hA' := rur_sep_lift_l (P' := BigRat.AtRat st' aPtr qa)
      (fun _ h => ⟨haN, haD, h, BigInt.Denotes.mono hExt hDenAN, BigInt.Denotes.mono hExt hDenAD⟩)
      (by fperm hm' : ((cell64 aPtr haN ⋆ cell64 (aPtr + 8#64) haD) ⋆
        (BiPool.At poolPtr st' ⋆ cell64 bPtr hbN ⋆ cell64 (bPtr + 8#64) hbD ⋆ R)) m')
    have hB' := rur_sep_lift_l (P' := BigRat.AtRat st' bPtr qb)
      (fun _ h => ⟨hbN, hbD, h, BigInt.Denotes.mono hExt hDenBN, BigInt.Denotes.mono hExt hDenBD⟩)
      (by fperm hA' : ((cell64 bPtr hbN ⋆ cell64 (bPtr + 8#64) hbD) ⋆
        (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' aPtr qa ⋆ R)) m')
    fperm hB'
  unfold Func.wp brep_rur_br_cmp_body; wp_unfold
  refine ⟨haN, loadVal_cell64 (by framecalc using hFlat),
    hbD, loadVal_cell64 (by framecalc using hFlat), ?_⟩
  apply wp_call_of_spec; apply hBiMul; dsimp only [vals, Arg.val]
  refine ⟨st, (BigRat.ofRat qa).num, ((BigRat.ofRat qb).den : Int),
    cell64 aPtr haN ⋆ cell64 (aPtr + 8#64) haD ⋆ cell64 bPtr hbN ⋆ cell64 (bPtr + 8#64) hbD ⋆ R,
    hStWf, hDenAN, hDenBD, by fperm hFlat, ?_⟩
  dsimp only; intro lhs st1 m1 hSt1Wf hStExt1 hLhs hm1
  wp_unfold; constructor
  · intro _
    exact hQ 3#64 st1 m1 (Or.inr (Or.inr (Or.inr rfl))) hSt1Wf hStExt1
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (hRepack hStExt1 (by fperm hm1))
  · intro hLhsNe
    have hDenLhs : BigInt.Denotes st1 lhs ((BigRat.ofRat qa).num * ((BigRat.ofRat qb).den : Int)) :=
      hLhs.resolve_left hLhsNe
    refine ⟨hbN, loadVal_cell64 (by framecalc using hm1),
      haD, loadVal_cell64 (by framecalc using hm1), ?_⟩
    apply wp_call_of_spec; apply hBiMul; dsimp only [vals, Arg.val]
    refine ⟨st1, (BigRat.ofRat qb).num, ((BigRat.ofRat qa).den : Int),
      cell64 aPtr haN ⋆ cell64 (aPtr + 8#64) haD ⋆ cell64 bPtr hbN ⋆ cell64 (bPtr + 8#64) hbD ⋆ R,
      hSt1Wf, BigInt.Denotes.mono hStExt1 hDenBN, BigInt.Denotes.mono hStExt1 hDenAD, hm1, ?_⟩
    dsimp only; intro rhs st2 m2 hSt2Wf hStExt12 hRhs hm2
    have hStExt02 := PoolState.Extends.trans hStExt1 hStExt12
    wp_unfold; constructor
    · intro _
      exact hQ 3#64 st2 m2 (Or.inr (Or.inr (Or.inr rfl))) hSt2Wf hStExt02
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (hRepack hStExt02 (by fperm hm2))
    · intro hRhsNe
      have hDenRhs :
          BigInt.Denotes st2 rhs ((BigRat.ofRat qb).num * ((BigRat.ofRat qa).den : Int)) :=
        hRhs.resolve_left hRhsNe
      apply wp_call_of_spec; apply hBiCmp; dsimp only [vals, Arg.val]
      refine ⟨st2, (BigRat.ofRat qa).num * ((BigRat.ofRat qb).den : Int),
        (BigRat.ofRat qb).num * ((BigRat.ofRat qa).den : Int),
        cell64 aPtr haN ⋆ cell64 (aPtr + 8#64) haD ⋆ cell64 bPtr hbN ⋆ cell64 (bPtr + 8#64) hbD ⋆ R,
        hSt2Wf, BigInt.Denotes.mono hStExt12 hDenLhs, hDenRhs, hm2, ?_⟩
      dsimp only; wp_unfold
      let za := (BigRat.ofRat qa).num * ((BigRat.ofRat qb).den : Int)
      let zb := (BigRat.ofRat qb).num * ((BigRat.ofRat qa).den : Int)
      have hPack2 := hRepack hStExt02 (by fperm hm2)
      by_cases hlt : za < zb
      · have hcmp : cmpInt64 za zb = -1#64 := by unfold cmpInt64; simp [hlt]
        rw [show cmpInt64 ((BigRat.ofRat qa).num * ((BigRat.ofRat qb).den : Int))
            ((BigRat.ofRat qb).num * ((BigRat.ofRat qa).den : Int)) = -1#64 from hcmp]
        constructor
        · intro _
          have hqaLt : qa < qb := by
            have := rur_br_cmp_lt hlt
            simpa [BigRat.toRat_ofRat] using this
          exact hQ 0#64 st2 m2 (Or.inl rfl) hSt2Wf hStExt02 (fun _ => hqaLt)
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hPack2
        · intro hge; exact absurd hge (by decide)
      · by_cases hgt : zb < za
        · have hcmp : cmpInt64 za zb = 1#64 := by unfold cmpInt64; simp [hlt, hgt]
          rw [show cmpInt64 ((BigRat.ofRat qa).num * ((BigRat.ofRat qb).den : Int))
              ((BigRat.ofRat qb).num * ((BigRat.ofRat qa).den : Int)) = 1#64 from hcmp]
          constructor
          · intro hlt'; exact absurd hlt' (by decide)
          · intro _; constructor
            · intro h0; exact absurd h0 (by decide)
            · intro _
              have hqbLt : qb < qa := by
                have := rur_br_cmp_lt hgt
                simpa [BigRat.toRat_ofRat] using this
              exact hQ 2#64 st2 m2 (Or.inr (Or.inr (Or.inl rfl))) hSt2Wf hStExt02
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                (fun _ => hqbLt) hPack2
        · have heqZ : za = zb := by omega
          have hcmp : cmpInt64 za zb = 0#64 := by unfold cmpInt64; simp [hlt, hgt]
          rw [show cmpInt64 ((BigRat.ofRat qa).num * ((BigRat.ofRat qb).den : Int))
              ((BigRat.ofRat qb).num * ((BigRat.ofRat qa).den : Int)) = 0#64 from hcmp]
          constructor
          · intro hlt'; exact absurd hlt' (by decide)
          · intro _; constructor
            · intro _
              have hqaEq : qa = qb := by
                have := rur_br_cmp_eq heqZ
                simpa [BigRat.toRat_ofRat] using this
              exact hQ 1#64 st2 m2 (Or.inr (Or.inl rfl)) hSt2Wf hStExt02
                (fun h => absurd h (by decide)) (fun _ => hqaEq)
                (fun h => absurd h (by decide)) hPack2
            · intro hne; exact absurd rfl hne

/-! ## 3. Function 2: `brep_rur_eval_fmpq_poly_rat_wp` -/

public theorem brep_rur_eval_fmpq_poly_rat_wp (Γ : Env)
    (hBrFromI64 : Γ.Has "br_from_i64" brFromI64OomSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hEvalFmpq : Γ.Has "fmpz_poly_evaluate_fmpq" QqbarRootsDeps.fmpzPolyEvaluateFmpqCapSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, brepRurEvalFmpqPolyRatSpec xs m Q X →
      Func.wp Γ brep_rur_eval_fmpq_poly_rat.body xs m Q X := by
  dsimp [brep_rur_eval_fmpq_poly_rat]
  rintro ⟨ctxPtr, outPtr, pPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, P, x, R, hStWf, hArWf, hCtx, hQ⟩
  obtain ⟨dP, hDomP⟩ := withDom_intro (by framecalc using hCtx : (FmpqPolyAt st pPtr P ⋆ _) m)
  obtain ⟨cs, den, cPtr, hd, hs, tail, hDenPos, hCsNorm, hCsZero, hCsGcd, hPeq, hHsLen, hAllocLt,
    hHsDen, hHdDen, hDomPEq, hUnpP⟩ := rur_unpack_withDom_fmpqAt hDomP
  let allocP := hs.length + tail.length
  have hPlen : P.length = cs.length := by rw [hPeq, qPolyOfZPoly_length hCsNorm hDenPos]
  have hUnp : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ BigRat.Slot outPtr ⋆
      BigRat.AtRat st xPtr x ⋆ cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) hd ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 allocP) ⋆
      array64 cPtr (hs ++ tail) ⋆ R) m := by
    unfold FlintPolyCtxPtrs at hUnpP; fperm hUnpP
  unfold Func.wp brep_rur_eval_fmpq_poly_rat_body; wp_unfold
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hUnp),
    BitVec.ofNat 64 cs.length, loadVal_cell64 (by framecalc using hUnp), ?_⟩
  constructor
  · intro hLen0
    have hCsNil : cs = [] := List.eq_nil_of_length_eq_zero (by
      have h1 := congrArg BitVec.toNat hLen0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1)
    have hPnil : P = [] := by rw [hPeq, hCsNil]; rfl
    have hmOrig : (BiPool.At poolPtr st ⋆ BigRat.Slot outPtr ⋆
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
         FmpqPolyAt st pPtr P ⋆ BigRat.AtRat st xPtr x ⋆ R)) m := by
      unfold FlintPolyCtxPtrs at hCtx; fperm hCtx
    apply wp_call_of_spec; apply hBrFromI64; dsimp only [vals, Arg.val]
    refine ⟨st, cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
      FmpqPolyAt st pPtr P ⋆ BigRat.AtRat st xPtr x ⋆ R, hStWf, by fperm hmOrig, ?_⟩
    dsimp only; intro rc st1 m1 hRc hSt1Wf hStExt1
    constructor
    · intro _ hm1; wp_unfold
      have h2 := FmpqPolyAt.mono_sep hStExt1
        (by framecalc using hm1 : (FmpqPolyAt st pPtr P ⋆ _) m1)
      have h3 := rur_bigRatAtRat_mono_sep hStExt1
        (by framecalc using h2 : (BigRat.AtRat st xPtr x ⋆ _) m1)
      have hEv0 : (IntCast.intCast (BitVec.signExtend 64 (0 : BitVec 32)).toInt : Rat) =
          evalQPoly P x := by rw [hPnil]; rfl
      rw [hEv0] at h3
      exact (hQ 1#64 st1 ar m1 (Or.inr rfl) hSt1Wf hStExt1 hArWf (ArenaState.Extends.refl ar)).1
        rfl (by unfold FlintPolyCtxPtrs; framecalc using h3)
    · intro _ hm1; wp_unfold
      have h2 := FmpqPolyAt.mono_sep hStExt1
        (by framecalc using hm1 : (FmpqPolyAt st pPtr P ⋆ _) m1)
      have h3 := rur_bigRatAtRat_mono_sep hStExt1
        (by framecalc using h2 : (BigRat.AtRat st xPtr x ⋆ _) m1)
      exact (hQ 0#64 st1 ar m1 (Or.inl rfl) hSt1Wf hStExt1 hArWf (ArenaState.Extends.refl ar)).2
        rfl (by unfold FlintPolyCtxPtrs; framecalc using h3)
  · intro hLenNe
    have hCsPos : 0 < cs.length := by
      apply Classical.byContradiction; intro h0
      have hcs0 : cs.length = 0 := by omega
      exact hLenNe (by rw [hcs0]; rfl)
    have hAllocPos : 0 < allocP := by omega
    refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hUnp), ?_⟩
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
    refine ⟨ar, cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      BigRat.Slot outPtr ⋆ BigRat.AtRat st xPtr x ⋆
      cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) hd ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 allocP) ⋆ array64 cPtr (hs ++ tail) ⋆ R,
      hArWf, by fperm hUnp, ?_⟩
    dsimp only; intro viewPtr m1 hAl1
    have hal24 : (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8
        = 24 := rfl
    rw [hal24] at hAl1
    rcases hAl1 with ⟨rfl, hm1⟩ | ⟨_, hVne, _, hAr1Wf, hArExt1, hm1⟩
    · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      have hPback : (FmpqPolyAt st pPtr P ⋆ (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
          BigRat.Slot outPtr ⋆ BigRat.AtRat st xPtr x ⋆ R)) m1 := by
        have hGrp : ((cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) hd ⋆
            cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
            cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
            array64 cPtr (hs ++ tail)) ⋆ (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
            BigRat.Slot outPtr ⋆ BigRat.AtRat st xPtr x ⋆ R)) m1 := by
          unfold FlintPolyCtxPtrs; fperm hm1
        exact rur_sep_lift_l (fun _ h => ⟨cs, den, hDenPos, hCsNorm, hCsZero, hCsGcd, hPeq,
          cPtr, hd, hs, tail, by omega, hHsLen, hAllocLt, hHsDen, hHdDen, h⟩) hGrp
      exact (hQ 0#64 st ar m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
        hArWf (ArenaState.Extends.refl ar)).2 rfl (by fperm hPback)
    · wp_unfold; refine ⟨fun h0 => absurd h0 hVne, fun _ => ?_⟩
      let ar1 := ar.bump 24
      have hLdCptr : loadVal m1 i64 pPtr = some cPtr :=
        loadVal_cell64 (by framecalc using hm1)
      obtain ⟨hst0, _, hst1, hLdAlloc, hst2, hDisj, hm2⟩ :=
        rur_borrow_num_view (allocA := allocP) hCsNorm hHsLen rfl hAllocLt hHsDen
          (by framecalc using hm1 : (region viewPtr 24 ⋆ array64 cPtr (hs ++ tail) ⋆
            cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
            cell64 (pPtr + 24#64) (BitVec.ofNat 64 allocP) ⋆ _) m1)
      let dV : BitVec 64 → Prop := fun k => inRange viewPtr 24 k ∨ inRange cPtr (8 * allocP) k
      refine ⟨cPtr, hLdCptr, hst0, hst1, BitVec.ofNat 64 allocP, hLdAlloc, hst2, ?_⟩
      apply wp_call_of_spec; apply hEvalFmpq; dsimp only [vals, Arg.val]
      refine ⟨st, cs, allocP, dV, x,
        cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
        cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) hd ⋆
        cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (pPtr + 24#64) (BitVec.ofNat 64 allocP) ⋆ R,
        hStWf, by dsimp only [ar1, dV]; fperm hm2, ?_⟩
      dsimp only; intro rcEv st2 m2 _ hSt2Wf hStExt2
      have hFinish : ∀ {stF : PoolState} {mF : Mem 64} {OutP : Mem 64 → Prop},
          st.Extends stF →
          (BiPool.At poolPtr stF ⋆ OutP ⋆
           WithDom (FmpzPolyAtCap stF viewPtr cs allocP) dV ⋆
           BigRat.AtRat stF xPtr x ⋆ cell64 ctxPtr poolPtr ⋆
           cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
           cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) hd ⋆
           cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
           cell64 (pPtr + 24#64) (BitVec.ofNat 64 allocP) ⋆ R) mF →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF (ar1.retire (inRange viewPtr 24)) ⋆ OutP ⋆
           FmpqPolyAt stF pPtr P ⋆ BigRat.AtRat stF xPtr x ⋆ R) mF := by
        intro stF mF OutP hExtF hmF
        have hRest := rur_restore_num_view_dom (m := mF) hExtF hDenPos hCsNorm hCsZero hCsGcd hPeq
          hHdDen hAllocPos hAllocLt hDomPEq hDisj (by dsimp only [dV] at hmF; framecalc using hmF)
        have hRet := arena_absorb_region (by decide : 24 ≤ 2 ^ 64)
          (by framecalc using hRest : (FlintArenaAt arenaPtr ar1 ⋆ region viewPtr 24 ⋆ _) mF)
        have hAt := withDom_elim (by framecalc using hRet :
          (WithDom (FmpqPolyAt stF pPtr P) dP ⋆ _) mF)
        unfold FlintPolyCtxPtrs; fperm hAt
      let arRet := ar1.retire (inRange viewPtr 24)
      have hArRetWf : arRet.Wf := ArenaState.Wf.retire hAr1Wf
      have hArRetExt : ar.Extends arRet :=
        ArenaState.Extends.trans hArExt1 (ArenaState.Extends.retire ar1 _)
      constructor
      · intro _ hm2'; wp_unfold
        refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
        have hClean2 := hFinish hStExt2 (OutP := BigRat.AtRat st2 outPtr (evalZPoly cs x))
          (by fperm hm2')
        have hFlat2 : (BigRat.AtRat st2 outPtr (evalZPoly cs x) ⋆ (BiPool.At poolPtr st2 ⋆
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arRet ⋆
            FmpqPolyAt st2 pPtr P ⋆ BigRat.AtRat st2 xPtr x ⋆ R)) m2 := by
          unfold FlintPolyCtxPtrs at hClean2; fperm hClean2
        rcases sep_iff.mp hFlat2 with
          ⟨mOut, mROut, huO, hdO, ⟨hNum, hDen0, hOcells, hDenNum, hDenD0⟩, hmROut⟩
        have hFlatO : (BiPool.At poolPtr st2 ⋆ cell64 outPtr hNum ⋆ cell64 (outPtr + 8#64) hDen0 ⋆
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arRet ⋆
            FmpqPolyAt st2 pPtr P ⋆ BigRat.AtRat st2 xPtr x ⋆ R) m2 := by
          have h0 := sep_iff.mpr ⟨mOut, mROut, huO, hdO, hOcells, hmROut⟩; fperm h0
        have hHd2 : loadVal m2 i64 (pPtr + 8#64) = some hd :=
          loadVal_cell64 (by framecalc using hm2')
        refine ⟨hNum, loadVal_cell64 (by framecalc using hFlatO),
          hDen0, loadVal_cell64 (by framecalc using hFlatO),
          hd, hHd2, ?_⟩
        let vRat := BigRat.ofRat (evalZPoly cs x)
        apply wp_call_of_spec; apply hBiMul; dsimp only [vals, Arg.val]
        refine ⟨st2, (vRat.den : Int), (den : Int),
          cell64 outPtr hNum ⋆ cell64 (outPtr + 8#64) hDen0 ⋆
          cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arRet ⋆
          FmpqPolyAt st2 pPtr P ⋆ BigRat.AtRat st2 xPtr x ⋆ R,
          hSt2Wf, hDenD0, BigInt.Denotes.mono hStExt2 hHdDen, by fperm hFlatO, ?_⟩
        dsimp only; intro denH st3 m3 hSt3Wf hStExt23 hDenH hm3
        have hStExt03 := PoolState.Extends.trans hStExt2 hStExt23
        have hSlot3 : (BiPool.At poolPtr st3 ⋆ BigRat.Slot outPtr ⋆
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arRet ⋆
            FmpqPolyAt st2 pPtr P ⋆ BigRat.AtRat st2 xPtr x ⋆ R) m3 := by
          have hGrp : ((cell64 outPtr hNum ⋆ cell64 (outPtr + 8#64) hDen0) ⋆
              (BiPool.At poolPtr st3 ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
               FlintArenaAt arenaPtr arRet ⋆ FmpqPolyAt st2 pPtr P ⋆
               BigRat.AtRat st2 xPtr x ⋆ R)) m3 := by fperm hm3
          have hS := rur_sep_lift_l (P' := BigRat.Slot outPtr) (fun _ h => ⟨hNum, hDen0, h⟩) hGrp
          fperm hS
        wp_unfold; constructor
        · intro _
          have h2 := FmpqPolyAt.mono_sep hStExt23
            (by framecalc using hSlot3 : (FmpqPolyAt st2 pPtr P ⋆ _) m3)
          have h3 := rur_bigRatAtRat_mono_sep hStExt23
            (by framecalc using h2 : (BigRat.AtRat st2 xPtr x ⋆ _) m3)
          exact (hQ 0#64 st3 arRet m3 (Or.inl rfl) hSt3Wf hStExt03 hArRetWf hArRetExt).2
            rfl (by unfold FlintPolyCtxPtrs; framecalc using h3)
        · intro hDenNe
          have hDenProd : BigInt.Denotes st3 denH ((vRat.den : Int) * (den : Int)) :=
            hDenH.resolve_left hDenNe
          apply wp_call_of_spec; apply hBrNorm; dsimp only [vals, Arg.val]
          refine ⟨st3, vRat.num, (vRat.den : Int) * (den : Int),
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arRet ⋆
            FmpqPolyAt st2 pPtr P ⋆ BigRat.AtRat st2 xPtr x ⋆ R,
            hSt3Wf, BigInt.Denotes.mono hStExt23 hDenNum, hDenProd, by fperm hSlot3, ?_⟩
          dsimp only; intro rcN st4 m4 _ hSt4Wf hStExt34
          have hStExt04 := PoolState.Extends.trans hStExt03 hStExt34
          have hStExt24 := PoolState.Extends.trans hStExt23 hStExt34
          constructor
          · intro _ hDz hm4; wp_unfold
            have hEqRat : (BigRat.mkNorm vRat.num ((vRat.den : Int) * (den : Int)) hDz).toRat =
                evalQPoly P x := by
              rw [hPeq]
              exact rur_mkNorm_evalQPoly cs den hDenPos x vRat (BigRat.toRat_ofRat _) hDz
            have hAt4 : (BigRat.AtRat st4 outPtr (evalQPoly P x) ⋆
                (BiPool.At poolPtr st4 ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                 FlintArenaAt arenaPtr arRet ⋆ FmpqPolyAt st2 pPtr P ⋆
                 BigRat.AtRat st2 xPtr x ⋆ R)) m4 := by
              have hOf : BigRat.AtRat st4 outPtr (evalQPoly P x) =
                  BigRat.At st4 outPtr
                    (BigRat.mkNorm vRat.num ((vRat.den : Int) * (den : Int)) hDz) := by
                unfold BigRat.AtRat; rw [← hEqRat, BigRat.ofRat_toRat]
              rw [hOf]; fperm hm4
            have h2 := FmpqPolyAt.mono_sep hStExt24
              (by framecalc using hAt4 : (FmpqPolyAt st2 pPtr P ⋆ _) m4)
            have h3 := rur_bigRatAtRat_mono_sep hStExt24
              (by framecalc using h2 : (BigRat.AtRat st2 xPtr x ⋆ _) m4)
            exact (hQ 1#64 st4 arRet m4 (Or.inr rfl) hSt4Wf hStExt04 hArRetWf hArRetExt).1
              rfl (by unfold FlintPolyCtxPtrs; framecalc using h3)
          · intro _ hm4; wp_unfold
            have h2 := FmpqPolyAt.mono_sep hStExt24
              (by framecalc using hm4 : (FmpqPolyAt st2 pPtr P ⋆ _) m4)
            have h3 := rur_bigRatAtRat_mono_sep hStExt24
              (by framecalc using h2 : (BigRat.AtRat st2 xPtr x ⋆ _) m4)
            exact (hQ 0#64 st4 arRet m4 (Or.inl rfl) hSt4Wf hStExt04 hArRetWf hArRetExt).2
              rfl (by unfold FlintPolyCtxPtrs; framecalc using h3)
      · intro _ hm2'; wp_unfold
        refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
        have hClean2 := hFinish hStExt2 (OutP := BigRat.Slot outPtr) (by fperm hm2')
        exact (hQ 0#64 st2 arRet m2 (Or.inl rfl) hSt2Wf hStExt2 hArRetWf hArRetExt).2
          rfl hClean2

/-! ## 4. Function 3: `brep_rur_check_ivt_wp` -/

public theorem brep_rur_check_ivt_wp (Γ : Env)
    (hBrCmp : Γ.Has "brep_rur_br_cmp" brepRurBrCmpSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hEvalRat : Γ.Has "brep_rur_eval_fmpq_poly_rat" brepRurEvalFmpqPolyRatSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec) :
    ∀ xs m Q X, brepRurCheckIvtSpec xs m Q X → Func.wp Γ brep_rur_check_ivt.body xs m Q X := by
  dsimp [brep_rur_check_ivt]
  rintro ⟨ctxPtr, nfPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, M, lo, hi, deg, R, hStWf, hArWf, hm, hQ⟩
  obtain ⟨hMLt, hLdMLen⟩ := rur_fmpqPolyAt_load_len
    (by framecalc using hm : (FmpqPolyAt st nfPtr M ⋆ _) m)
  have hMLenNat : (BitVec.ofNat 64 M.length).toNat = M.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_rur_check_ivt_body; wp_unfold
  refine ⟨deg, loadVal_cell64 (by framecalc using hm),
    BitVec.ofNat 64 M.length, hLdMLen, ?_⟩
  constructor
  · intro _
    exact hQ 0#64 st ar m (Or.inl rfl) hStWf (PoolState.Extends.refl st) hArWf
      (ArenaState.Extends.refl ar) (fun h => absurd h (by decide)) hm
  · intro hDegGe1
    have hDegPos : 1 ≤ deg.toNat := by c0_grind
    constructor
    · intro _
      exact hQ 0#64 st ar m (Or.inl rfl) hStWf (PoolState.Extends.refl st) hArWf
        (ArenaState.Extends.refl ar) (fun h => absurd h (by decide)) hm
    · intro hMGe2Bv
      have hMGe2 : 2 ≤ M.length := by
        have h1 : 2 ≤ (BitVec.ofNat 64 M.length).toNat := by c0_grind
        omega
      constructor
      · intro _
        exact hQ 0#64 st ar m (Or.inl rfl) hStWf (PoolState.Extends.refl st) hArWf
          (ArenaState.Extends.refl ar) (fun h => absurd h (by decide)) hm
      · intro hLenEqBv
        have hMlenEq : M.length = deg.toNat + 1 := by
          have h1 := congrArg BitVec.toNat hLenEqBv
          rw [hMLenNat, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl] at h1
          by_cases hwrap : deg.toNat + 1 < 2 ^ 64
          · rw [Nat.mod_eq_of_lt hwrap] at h1; exact h1
          · have hmax : deg.toNat + 1 = 2 ^ 64 := by have := deg.isLt; omega
            rw [hmax, Nat.mod_self] at h1; omega
        have h136 : nfPtr + 136 = nfPtr + 136#64 := rfl
        have h152 : nfPtr + 152 = nfPtr + 152#64 := rfl
        have hFlat0 : (BiPool.At poolPtr st ⋆ BigRat.AtRat st (nfPtr + 136#64) lo ⋆
            BigRat.AtRat st (nfPtr + 152#64) hi ⋆
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
            FmpqPolyAt st nfPtr M ⋆ cell64 (nfPtr + 168#64) deg ⋆ R) m := by
          unfold FlintPolyCtxPtrs at hm; fperm hm
        refine ⟨poolPtr, loadVal_cell64 (by framecalc using hFlat0), ?_⟩
        apply wp_call_of_spec; apply hBrCmp; dsimp only [vals, Arg.val]
        refine ⟨st, lo, hi,
          cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
          FmpqPolyAt st nfPtr M ⋆ cell64 (nfPtr + 168#64) deg ⋆ R,
          hStWf, by rw [h136, h152]; fperm hFlat0, ?_⟩
        dsimp only; intro cmp st1 m1 hCmp hSt1Wf hStExt1 hLt hEq hGt hm1
        rw [h136, h152] at hm1
        have hPack1 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar ⋆ FmpqPolyAt st1 nfPtr M ⋆
            BigRat.AtRat st1 (nfPtr + 136#64) lo ⋆ BigRat.AtRat st1 (nfPtr + 152#64) hi ⋆
            cell64 (nfPtr + 168#64) deg ⋆ R) m1 := by
          have h2 := FmpqPolyAt.mono_sep hStExt1
            (by framecalc using hm1 : (FmpqPolyAt st nfPtr M ⋆ _) m1)
          unfold FlintPolyCtxPtrs; fperm h2
        wp_unfold; constructor
        · intro _
          exact hQ 2#64 st1 ar m1 (Or.inr (Or.inr rfl)) hSt1Wf hStExt1 hArWf
            (ArenaState.Extends.refl ar) (fun h => absurd h (by decide)) hPack1
        · intro hCmpNe3; constructor
          · intro _
            exact hQ 0#64 st1 ar m1 (Or.inl rfl) hSt1Wf hStExt1 hArWf
              (ArenaState.Extends.refl ar) (fun h => absurd h (by decide)) hPack1
          · intro hCmpNe2
            have hCmp01 : cmp = 0#64 ∨ cmp = 1#64 := by
              rcases hCmp with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd rfl hCmpNe2
              · exact absurd rfl hCmpNe3
            have hal16 :
                (((if (16 : BitVec 64).toNat = 0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8
                  = 16 := rfl
            refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hm1), ?_⟩
            apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
            refine ⟨ar, cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
              BiPool.At poolPtr st1 ⋆ BigRat.AtRat st1 (nfPtr + 136#64) lo ⋆
              BigRat.AtRat st1 (nfPtr + 152#64) hi ⋆ FmpqPolyAt st nfPtr M ⋆
              cell64 (nfPtr + 168#64) deg ⋆ R, hArWf, by fperm hm1, ?_⟩
            dsimp only; intro vLo m2 hAlLo; rw [hal16] at hAlLo
            rcases hAlLo with ⟨rfl, hm2⟩ | ⟨_, hVloNe, _, hAr2Wf, hArExt2, hm2⟩
            · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
              have h2 := FmpqPolyAt.mono_sep hStExt1
                (by framecalc using hm2 : (FmpqPolyAt st nfPtr M ⋆ _) m2)
              exact hQ 2#64 st1 ar m2 (Or.inr (Or.inr rfl)) hSt1Wf hStExt1 hArWf
                (ArenaState.Extends.refl ar) (fun h => absurd h (by decide))
                (by unfold FlintPolyCtxPtrs; framecalc using h2)
            · wp_unfold; refine ⟨fun h0 => absurd h0 hVloNe, fun _ => ?_⟩
              let ar2 := ar.bump 16
              have hSlotLo := rur_sep_lift_l (P' := BigRat.Slot vLo)
                (fun _ h => rur_region16_to_brSlot h)
                (by framecalc using hm2 : (region vLo 16 ⋆ _) m2)
              have hM2 := FmpqPolyAt.mono_sep hStExt1
                (by framecalc using hSlotLo : (FmpqPolyAt st nfPtr M ⋆ _) m2)
              apply wp_call_of_spec; apply hEvalRat; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, arenaPtr, st1, ar2, M, lo,
                BigRat.AtRat st1 (nfPtr + 152#64) hi ⋆ cell64 (nfPtr + 168#64) deg ⋆ R,
                hSt1Wf, hAr2Wf, by unfold FlintPolyCtxPtrs; rw [h136]; fperm hM2, ?_⟩
              dsimp only; intro rcLo st3 ar3 m3 _ hSt3Wf hStExt13 hAr3Wf hArExt23
              have hStExt03 := PoolState.Extends.trans hStExt1 hStExt13
              have hArExt03 := ArenaState.Extends.trans hArExt2 hArExt23
              have hRetLo : ∀ {stX : PoolState} {arX : ArenaState} {mX : Mem 64},
                  arX.Wf → ar.Extends arX →
                  (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stX arX ⋆ region vLo 16 ⋆
                   FmpqPolyAt stX nfPtr M ⋆ BigRat.AtRat stX (nfPtr + 136#64) lo ⋆
                   BigRat.AtRat stX (nfPtr + 152#64) hi ⋆ cell64 (nfPtr + 168#64) deg ⋆ R) mX →
                  ∃ arF : ArenaState, arF.Wf ∧ ar.Extends arF ∧
                    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stX arF ⋆ FmpqPolyAt stX nfPtr M ⋆
                     BigRat.AtRat stX (nfPtr + 136#64) lo ⋆ BigRat.AtRat stX (nfPtr + 152#64) hi ⋆
                     cell64 (nfPtr + 168#64) deg ⋆ R) mX := by
                intro stX arX mX hAW hAE hmX
                unfold FlintPolyCtxPtrs at hmX ⊢
                have hA := arena_absorb_region (by decide : 16 ≤ 2 ^ 64)
                  (by framecalc using hmX : (FlintArenaAt arenaPtr arX ⋆ region vLo 16 ⋆ _) mX)
                exact ⟨arX.retire (inRange vLo 16), ArenaState.Wf.retire hAW,
                  ArenaState.Extends.trans hAE (ArenaState.Extends.retire arX _), by fperm hA⟩
              constructor
              · intro _ hm3; rw [h136] at hm3; wp_unfold
                refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                have hHi3 := rur_bigRatAtRat_mono_sep hStExt13
                  (by framecalc using hm3 : (BigRat.AtRat st1 (nfPtr + 152#64) hi ⋆ _) m3)
                rcases sep_iff.mp (by framecalc using hHi3 :
                    (BigRat.AtRat st3 vLo (evalQPoly M lo) ⋆ _) m3) with
                  ⟨mVL, mRVL, huVL, hdVL, ⟨hvLoN, hvLoD, hvLoCells, hDenLoN, _⟩, hmRVL⟩
                have hLdVloN : loadVal m3 i64 vLo = some hvLoN := by
                  have h0 := sep_iff.mpr ⟨mVL, mRVL, huVL, hdVL, hvLoCells, hmRVL⟩
                  exact loadVal_cell64 (by framecalc using h0)
                have hRegLo3 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆ region vLo 16 ⋆
                    FmpqPolyAt st3 nfPtr M ⋆ BigRat.AtRat st3 (nfPtr + 136#64) lo ⋆
                    BigRat.AtRat st3 (nfPtr + 152#64) hi ⋆ cell64 (nfPtr + 168#64) deg ⋆ R) m3 := by
                  have h1 := rur_sep_lift_l (P' := region vLo 16)
                    (fun _ h => rur_brAtRat_to_region16 h)
                    (by framecalc using hHi3 : (BigRat.AtRat st3 vLo (evalQPoly M lo) ⋆ _) m3)
                  fperm h1
                constructor
                · intro hCmpEq1
                  have hLoEqHi : lo = hi := hEq hCmpEq1
                  refine ⟨hvLoN, hLdVloN, ?_⟩
                  obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hRetLo hAr3Wf hArExt03 hRegLo3
                  constructor
                  · intro hVloZ
                    have hNum0 : (BigRat.ofRat (evalQPoly M lo)).num = 0 :=
                      (rur_bi_denotes_zero_iff hDenLoN).mp hVloZ
                    have hEv0 : evalQPoly M lo = 0 := by
                      have := (rur_bigRat_num_zero_iff (BigRat.ofRat (evalQPoly M lo))).mp hNum0
                      simpa [BigRat.toRat_ofRat] using this
                    exact hQ 1#64 st3 arF m3 (Or.inr (Or.inl rfl)) hSt3Wf hStExt03 hArFWf hArFExt
                      (fun _ => ⟨hDegPos, hMlenEq, Or.inr ⟨hLoEqHi, hEv0⟩⟩) hFin
                  · intro _
                    exact hQ 0#64 st3 arF m3 (Or.inl rfl) hSt3Wf hStExt03 hArFWf hArFExt
                      (fun h => absurd h (by decide)) hFin
                · intro hCmpNe1
                  have hCmp0 : cmp = 0#64 := hCmp01.resolve_right hCmpNe1
                  have hLoLtHi : lo < hi := hLt hCmp0
                  refine ⟨hvLoN, hLdVloN, ?_⟩
                  constructor
                  · intro _
                    obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hRetLo hAr3Wf hArExt03 hRegLo3
                    exact hQ 0#64 st3 arF m3 (Or.inl rfl) hSt3Wf hStExt03 hArFWf hArFExt
                      (fun h => absurd h (by decide)) hFin
                  · intro hVloNz
                    have hEvLoNe : evalQPoly M lo ≠ 0 := by
                      intro h0
                      have hNum0 : (BigRat.ofRat (evalQPoly M lo)).num = 0 :=
                        (rur_bigRat_num_zero_iff (BigRat.ofRat (evalQPoly M lo))).mpr
                          (by simpa [BigRat.toRat_ofRat] using h0)
                      exact hVloNz ((rur_bi_denotes_zero_iff hDenLoN).mpr hNum0)
                    have hUnp3 : (FlintArenaAt arenaPtr ar3 ⋆ cell64 ctxPtr poolPtr ⋆
                        cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st3 ⋆
                        BigRat.AtRat st3 vLo (evalQPoly M lo) ⋆ FmpqPolyAt st3 nfPtr M ⋆
                        BigRat.AtRat st3 (nfPtr + 136#64) lo ⋆
                        BigRat.AtRat st3 (nfPtr + 152#64) hi ⋆
                        cell64 (nfPtr + 168#64) deg ⋆ R) m3 := by
                      unfold FlintPolyCtxPtrs at hHi3; fperm hHi3
                    refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hUnp3), ?_⟩
                    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
                    refine ⟨ar3, cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                      BiPool.At poolPtr st3 ⋆ BigRat.AtRat st3 vLo (evalQPoly M lo) ⋆
                      FmpqPolyAt st3 nfPtr M ⋆ BigRat.AtRat st3 (nfPtr + 136#64) lo ⋆
                      BigRat.AtRat st3 (nfPtr + 152#64) hi ⋆ cell64 (nfPtr + 168#64) deg ⋆ R,
                      hAr3Wf, by fperm hUnp3, ?_⟩
                    dsimp only; intro vHi m4 hAlHi; rw [hal16] at hAlHi
                    rcases hAlHi with ⟨rfl, hm4⟩ | ⟨_, hVhiNe, _, hAr4Wf, hArExt34, hm4⟩
                    · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                      have hRegLo4 := rur_sep_lift_l (P' := region vLo 16)
                        (fun _ h => rur_brAtRat_to_region16 h)
                        (by framecalc using hm4 : (BigRat.AtRat st3 vLo (evalQPoly M lo) ⋆ _) m4)
                      obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hRetLo (mX := m4) hAr3Wf hArExt03
                        (by unfold FlintPolyCtxPtrs; framecalc using hRegLo4)
                      exact hQ 2#64 st3 arF m4 (Or.inr (Or.inr rfl)) hSt3Wf hStExt03 hArFWf hArFExt
                        (fun h => absurd h (by decide)) hFin
                    · wp_unfold; refine ⟨fun h0 => absurd h0 hVhiNe, fun _ => ?_⟩
                      let ar4 := ar3.bump 16
                      have hArExt04 := ArenaState.Extends.trans hArExt03 hArExt34
                      have hSlotHi := rur_sep_lift_l (P' := BigRat.Slot vHi)
                        (fun _ h => rur_region16_to_brSlot h)
                        (by framecalc using hm4 : (region vHi 16 ⋆ _) m4)
                      apply wp_call_of_spec; apply hEvalRat; dsimp only [vals, Arg.val]
                      refine ⟨poolPtr, arenaPtr, st3, ar4, M, hi,
                        BigRat.AtRat st3 vLo (evalQPoly M lo) ⋆
                        BigRat.AtRat st3 (nfPtr + 136#64) lo ⋆ cell64 (nfPtr + 168#64) deg ⋆ R,
                        hSt3Wf, hAr4Wf, by unfold FlintPolyCtxPtrs; rw [h152]; fperm hSlotHi, ?_⟩
                      dsimp only; intro rcHi st5 ar5 m5 _ hSt5Wf hStExt35 hAr5Wf hArExt45
                      have hStExt05 := PoolState.Extends.trans hStExt03 hStExt35
                      have hArExt05 := ArenaState.Extends.trans hArExt04 hArExt45
                      have hRetBoth : ∀ {mX : Mem 64},
                          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st5 ar5 ⋆ region vLo 16 ⋆
                           region vHi 16 ⋆ FmpqPolyAt st5 nfPtr M ⋆
                           BigRat.AtRat st5 (nfPtr + 136#64) lo ⋆
                           BigRat.AtRat st5 (nfPtr + 152#64) hi ⋆
                           cell64 (nfPtr + 168#64) deg ⋆ R) mX →
                          ∃ arF : ArenaState, arF.Wf ∧ ar.Extends arF ∧
                            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st5 arF ⋆
                             FmpqPolyAt st5 nfPtr M ⋆ BigRat.AtRat st5 (nfPtr + 136#64) lo ⋆
                             BigRat.AtRat st5 (nfPtr + 152#64) hi ⋆
                             cell64 (nfPtr + 168#64) deg ⋆ R) mX := by
                        intro mX hmX
                        unfold FlintPolyCtxPtrs at hmX ⊢
                        have hA1 := arena_absorb_region (by decide : 16 ≤ 2 ^ 64)
                          (by framecalc using hmX :
                            (FlintArenaAt arenaPtr ar5 ⋆ region vLo 16 ⋆ _) mX)
                        have hA2 := arena_absorb_region (by decide : 16 ≤ 2 ^ 64)
                          (by framecalc using hA1 :
                            (FlintArenaAt arenaPtr _ ⋆ region vHi 16 ⋆ _) mX)
                        exact ⟨(ar5.retire (inRange vLo 16)).retire (inRange vHi 16),
                          ArenaState.Wf.retire (ArenaState.Wf.retire hAr5Wf),
                          ArenaState.Extends.trans hArExt05 (ArenaState.Extends.trans
                            (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)),
                          by fperm hA2⟩
                      constructor
                      · intro _ hm5; rw [h152] at hm5; wp_unfold
                        refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                        have hLo5 := rur_bigRatAtRat_mono_sep hStExt35
                          (by framecalc using hm5 : (BigRat.AtRat st3 (nfPtr + 136#64) lo ⋆ _) m5)
                        have hVlo5 := rur_bigRatAtRat_mono_sep hStExt35
                          (by framecalc using hLo5 : (BigRat.AtRat st3 vLo (evalQPoly M lo) ⋆ _) m5)
                        rcases sep_iff.mp (by framecalc using hVlo5 :
                            (BigRat.AtRat st5 vHi (evalQPoly M hi) ⋆ _) m5) with
                          ⟨mVH, mRVH, huVH, hdVH, ⟨hvHiN, hvHiD, hvHiCells, hDenHiN, _⟩, hmRVH⟩
                        have hLdVhiN : loadVal m5 i64 vHi = some hvHiN := by
                          have h0 := sep_iff.mpr ⟨mVH, mRVH, huVH, hdVH, hvHiCells, hmRVH⟩
                          exact loadVal_cell64 (by framecalc using h0)
                        have hRegBoth5 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st5 ar5 ⋆
                            region vLo 16 ⋆ region vHi 16 ⋆ FmpqPolyAt st5 nfPtr M ⋆
                            BigRat.AtRat st5 (nfPtr + 136#64) lo ⋆
                            BigRat.AtRat st5 (nfPtr + 152#64) hi ⋆
                            cell64 (nfPtr + 168#64) deg ⋆ R) m5 := by
                          have h1 := rur_sep_lift_l (P' := region vLo 16)
                            (fun _ h => rur_brAtRat_to_region16 h)
                            (by framecalc using hVlo5 :
                              (BigRat.AtRat st5 vLo (evalQPoly M lo) ⋆ _) m5)
                          have h2 := rur_sep_lift_l (P' := region vHi 16)
                            (fun _ h => rur_brAtRat_to_region16 h)
                            (by framecalc using h1 :
                              (BigRat.AtRat st5 vHi (evalQPoly M hi) ⋆ _) m5)
                          fperm h2
                        obtain ⟨arF, hArFWf, hArFExt, hFin5⟩ := hRetBoth hRegBoth5
                        refine ⟨hvHiN, hLdVhiN, ?_⟩
                        constructor
                        · intro _
                          exact hQ 0#64 st5 arF m5 (Or.inl rfl) hSt5Wf hStExt05 hArFWf hArFExt
                            (fun h => absurd h (by decide)) hFin5
                        · intro hVhiNz
                          have hEvHiNe : evalQPoly M hi ≠ 0 := by
                            intro h0
                            have hNum0 : (BigRat.ofRat (evalQPoly M hi)).num = 0 :=
                              (rur_bigRat_num_zero_iff (BigRat.ofRat (evalQPoly M hi))).mpr
                                (by simpa [BigRat.toRat_ofRat] using h0)
                            exact hVhiNz ((rur_bi_denotes_zero_iff hDenHiN).mpr hNum0)
                          have hFlat5 : (BiPool.At poolPtr st5 ⋆ cell64 ctxPtr poolPtr ⋆
                              cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar5 ⋆
                              BigRat.AtRat st5 vLo (evalQPoly M lo) ⋆
                              BigRat.AtRat st5 vHi (evalQPoly M hi) ⋆ FmpqPolyAt st5 nfPtr M ⋆
                              BigRat.AtRat st5 (nfPtr + 136#64) lo ⋆
                              BigRat.AtRat st5 (nfPtr + 152#64) hi ⋆
                              cell64 (nfPtr + 168#64) deg ⋆ R) m5 := by
                            unfold FlintPolyCtxPtrs at hVlo5; fperm hVlo5
                          rcases sep_iff.mp (by framecalc using hVlo5 :
                              (BigRat.AtRat st5 vLo (evalQPoly M lo) ⋆ _) m5) with
                            ⟨mVL5, mRVL5, huVL5, hdVL5,
                              ⟨hvLoN5, _, hvLoCells5, hDenLoN5, _⟩, hmRVL5⟩
                          have hLdVloN5 : loadVal m5 i64 vLo = some hvLoN5 := by
                            have h0 := sep_iff.mpr ⟨mVL5, mRVL5, huVL5, hdVL5, hvLoCells5, hmRVL5⟩
                            exact loadVal_cell64 (by framecalc using h0)
                          refine ⟨poolPtr, loadVal_cell64 (by framecalc using hFlat5),
                            hvLoN5, hLdVloN5, ?_⟩
                          apply wp_call_of_spec; apply hIsNeg; dsimp only [vals, Arg.val]
                          refine ⟨st5, (BigRat.ofRat (evalQPoly M lo)).num, _, hSt5Wf, hDenLoN5,
                            by fperm hFlat5, ?_⟩
                          dsimp only
                          refine ⟨hvHiN, hLdVhiN, ?_⟩
                          apply wp_call_of_spec; apply hIsNeg; dsimp only [vals, Arg.val]
                          refine ⟨st5, (BigRat.ofRat (evalQPoly M hi)).num, _, hSt5Wf, hDenHiN,
                            by fperm hFlat5, ?_⟩
                          dsimp only; wp_unfold; constructor
                          · intro hNegNe
                            have hOpp : (evalQPoly M lo < 0) ≠ (evalQPoly M hi < 0) := by
                              intro hEqProp
                              have h1 : (BigRat.ofRat (evalQPoly M lo)).num < 0 ↔
                                  (BigRat.ofRat (evalQPoly M hi)).num < 0 := by
                                rw [rur_bigRat_num_neg_iff, rur_bigRat_num_neg_iff,
                                  BigRat.toRat_ofRat, BigRat.toRat_ofRat, hEqProp]
                              by_cases hA : (BigRat.ofRat (evalQPoly M lo)).num < 0
                              · have hB := h1.mp hA; simp [hA, hB] at hNegNe
                              · have hB : ¬ (BigRat.ofRat (evalQPoly M hi)).num < 0 :=
                                  fun h => hA (h1.mpr h)
                                simp [hA, hB] at hNegNe
                            have hProdNeg : evalQPoly M lo * evalQPoly M hi < 0 :=
                              rur_rat_mul_neg_of_opp_sign hEvLoNe hEvHiNe hOpp
                            exact hQ 1#64 st5 arF m5 (Or.inr (Or.inl rfl)) hSt5Wf hStExt05 hArFWf
                              hArFExt (fun _ => ⟨hDegPos, hMlenEq, Or.inl ⟨hLoLtHi, hProdNeg⟩⟩)
                              hFin5
                          · intro _
                            exact hQ 0#64 st5 arF m5 (Or.inl rfl) hSt5Wf hStExt05 hArFWf hArFExt
                              (fun h => absurd h (by decide)) hFin5
                      · intro _ hm5; rw [h152] at hm5; wp_unfold
                        refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                        have hLo5 := rur_bigRatAtRat_mono_sep hStExt35
                          (by framecalc using hm5 : (BigRat.AtRat st3 (nfPtr + 136#64) lo ⋆ _) m5)
                        have hVlo5 := rur_bigRatAtRat_mono_sep hStExt35
                          (by framecalc using hLo5 : (BigRat.AtRat st3 vLo (evalQPoly M lo) ⋆ _) m5)
                        have h1 := rur_sep_lift_l (P' := region vLo 16)
                          (fun _ h => rur_brAtRat_to_region16 h)
                          (by framecalc using hVlo5 :
                            (BigRat.AtRat st5 vLo (evalQPoly M lo) ⋆ _) m5)
                        have h2 := rur_sep_lift_l (P' := region vHi 16)
                          (fun _ h => rur_brSlot_to_region16 h)
                          (by framecalc using h1 : (BigRat.Slot vHi ⋆ _) m5)
                        obtain ⟨arF, hArFWf, hArFExt, hFin5⟩ := hRetBoth (by fperm h2)
                        exact hQ 2#64 st5 arF m5 (Or.inr (Or.inr rfl)) hSt5Wf hStExt05 hArFWf
                          hArFExt (fun h => absurd h (by decide)) hFin5
              · intro _ hm3; rw [h136] at hm3; wp_unfold
                refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                have hHi3 := rur_bigRatAtRat_mono_sep hStExt13
                  (by framecalc using hm3 : (BigRat.AtRat st1 (nfPtr + 152#64) hi ⋆ _) m3)
                have h1 := rur_sep_lift_l (P' := region vLo 16)
                  (fun _ h => rur_brSlot_to_region16 h)
                  (by framecalc using hHi3 : (BigRat.Slot vLo ⋆ _) m3)
                obtain ⟨arF, hArFWf, hArFExt, hFin⟩ := hRetLo hAr3Wf hArExt03 (by fperm h1)
                exact hQ 2#64 st3 arF m3 (Or.inr (Or.inr rfl)) hSt3Wf hStExt03 hArFWf hArFExt
                  (fun h => absurd h (by decide)) hFin

#assert_std3 rur_sep_lift_l
#assert_std3 rur_qqbarIsoAt_mono
#assert_std3 rur_bigRatAtRat_mono_sep
#assert_std3 rur_at_to_withDom_atCap
#assert_std3 rur_withDom_at_to_atCap
#assert_std3 rur_withDom_slot_to_slotCap
#assert_std3 rur_withDom_atCap_to_withDom_at
#assert_std3 rur_withDom_slotCap_to_withDom_slot
#assert_std3 rur_withDom_atCap_to_at
#assert_std3 rur_withDom_atCap_to_slotCap
#assert_std3 rur_withDom_at_to_slot
#assert_std3 rur_withDom_atCap_mono_sep
#assert_std3 rur_withDom_at_mono_sep
#assert_std3 rur_slotCap_atCap_ne
#assert_std3 rur_fmpqPolyAtCap_load_len
#assert_std3 rur_fmpqPolyAt_load_len
#assert_std3 rur_retire_withDom
#assert_std3 rur_ctxPtrs_retire_withDom
#assert_std3 rur_qqbarCtx_unpack_ptrs
#assert_std3 rur_qqbarCtx_repack_ptrs
#assert_std3 rur_qqbarCtx_retire_withDom
#assert_std3 rur_qqbarCtx_retire_region
#assert_std3 rur_region8_to_cell64
#assert_std3 rur_region80_to_acbSlot
#assert_std3 rur_acbAt_to_slot
#assert_std3 rur_arbReads_of_acbAt_fst
#assert_std3 rur_arb_pool_unpack
#assert_std3 rur_fmpzPolyAt_to_withDom_atCap
#assert_std3 rur_withDom_fmpzAtCap_mono_sep
#assert_std3 rur_arena_absorb_optRegion
#assert_std3 rur_alloc_opt_step
#assert_std3 rur_prec_double_bounds
#assert_std3 rur_unpack_withDom_fmpqAt
#assert_std3 rur_borrow_num_view
#assert_std3 rur_restore_num_view_dom
#assert_std3 rur_fieldAt_unpack_full
#assert_std3 rur_fieldAt_unpack_minPoly
#assert_std3 rur_fieldAt_repack_minPoly
#assert_std3 rur_arb_nf_repack
#assert_std3 brep_rur_br_cmp_wp
#assert_std3 brep_rur_eval_fmpq_poly_rat_wp
#assert_std3 brep_rur_check_ivt_wp

end LeanQbe.T.Examples.BRep.Query.Proofs
