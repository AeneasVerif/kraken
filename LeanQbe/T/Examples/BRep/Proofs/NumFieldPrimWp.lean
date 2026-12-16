/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NumFieldPrim
public import LeanQbe.T.Examples.BRep.Spec.NumFieldPrim
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Proofs.NumFieldMath
import LeanQbe.T.Examples.BRep.Proofs.NumFieldPrimMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10b WP Proofs — `BREP_NF_PRIMITIVE` & D5 Dynamic Splitting
  (`BRep/Proofs/NumFieldPrimWp.lean`)

`Γ`-parametric `FrameCalc` V2.10b (`fsteps_straight`, `fguard`, `fperm`, `fsep_apply`,
`wp_loop_inv`, `<= std3`, `0 sorry`) WP proofs for `BRep/Src/NumFieldPrim.lean` against
`BRep/Spec/NumFieldPrim.lean`:
1. `brep_nfp_check_deg_wp`
2. `brep_nfp_reduce_wp`
3. `brep_nfp_add_wp`
4. `brep_nfp_sub_wp`
5. `brep_nfp_neg_wp`
6. `brep_nfp_mul_wp`
7. `brep_nfp_d5_decide_factor_wp`
8. `brep_nfp_eval_sgn_wp`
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
open LeanQbe.T.Examples.BRep.Src.NumFieldPrim
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Private WP, Arithmetic, Heap, Monotonicity, Region, & Exact-Domain Helpers -/

private theorem wp_ld64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (h : (cell64 p v ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, loadVal_cell64 h, hk⟩

private theorem wp_ld64_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st64_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : Val i64} {p : BitVec 64} {k : Expr Val Cont rs}
    (hs : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (Arg.var v) (Arg.var p) k) m := ⟨hs, hk⟩

private theorem bv_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem n_mul8_le64 {n : Nat} (h : n < 2 ^ 58) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide))

private theorem nfp_sep_lift_l {P P' R : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m0, P m0 → P' m0) (hm : (P ⋆ R) m) : (P' ⋆ R) m :=
  sep_mono h hm

private theorem nfp_arfAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArfVal} {m : Mem 64}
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

private theorem nfp_arbAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : ArbAt st p v m) : ArbAt st' p v m := by
  rcases hm with ⟨mv, rv, hrel, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨mv, rv, hrel, sep_iff.mpr ⟨m1, m2, hu, hd, nfp_arfAt_mono hExt h1, h2⟩⟩

private theorem nfp_acbAt_mono {st st' : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : AcbAt st p v m) : AcbAt st' p v m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nfp_arbAt_mono hExt h1, nfp_arbAt_mono hExt h2⟩

private theorem nfp_qqbarIsoAt_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {z : CComplex} {m : Mem 64} (hExt : st.Extends st') (hm : QqbarIsoAt st p P z m) :
    QqbarIsoAt st' p P z m := by
  rcases hm with ⟨enc, hne, hev, hcon, huniq, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  exact ⟨enc, hne, hev, hcon, huniq,
    sep_iff.mpr ⟨m1, m2, hu, hd, FmpzPolyAt.mono hExt h1, nfp_acbAt_mono hExt h2⟩⟩

private theorem nfp_ctxAt_to_ptrs {ctx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxAt ctx st ar ⋆ R) m) :
    ∃ pool arena : BitVec 64, (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨pool, arena, hm1⟩, hm2⟩
  refine ⟨pool, arena, ?_⟩
  unfold FlintPolyCtxPtrs
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩

private theorem nfp_ctxPtrs_to_at {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨pool, arena, hm1⟩, hm2⟩

private theorem nfp_fmpqPolyAt_to_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {m : Mem 64} (hm : FmpqPolyAt st p P m) : ∃ alloc, FmpqPolyAtCap st p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail,
    hdnz, hlen, hlt, hden, hdd, hmem⟩
  exact ⟨hs.length + tail.length, cs, den, hd, hn, hz, hg, hP,
    cPtr, hdH, hs, tail, hdnz, hlen, rfl, hlt, hden, hdd, hmem⟩

private theorem nfp_fmpqPolyAtCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolyAt st p P m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt, hden,
    hdd, hmem⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal.symm ▸ hlt, hden, hdd,
    by simpa [hal] using hmem⟩

private theorem nfp_fmpqPolyAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolySlotCap p alloc m := by
  rcases hm with ⟨cs, _, _, _, _, _, _, cPtr, hdH, hs, tail, _, hlen, hal, hlt, _, _, hmem⟩
  exact ⟨cPtr, hdH, cs.length, hs ++ tail, by simp [hlen], by simp [hal], hlt, hmem⟩

public theorem nfp_at_to_withDom_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqPolyAt st p P ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hat, hm2⟩
  obtain ⟨alloc, hcap⟩ := nfp_fmpqPolyAt_to_atCap hat
  obtain ⟨D, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨alloc, D, hdom⟩

public theorem nfp_withDom_at_to_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAt st p P) D ⋆ R) m) :
    ∃ alloc : Nat, (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hat, hdom⟩, hm2⟩
  obtain ⟨alloc, hcap⟩ := nfp_fmpqPolyAt_to_atCap hat
  exact ⟨alloc, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hcap, hdom⟩, hm2⟩⟩

public theorem nfp_withDom_atCap_to_withDom_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpqPolyAt st p P) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => nfp_fmpqPolyAtCap_to_at h) hm

public theorem nfp_withDom_atCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) : (FmpqPolyAt st p P ⋆ R) m :=
  nfp_sep_lift_l (fun _ h => nfp_fmpqPolyAtCap_to_at h) (withDom_elim hm)

public theorem nfp_withDom_atCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => nfp_fmpqPolyAtCap_to_slotCap h) hm

public theorem nfp_slot_to_withDom_slotCap {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpqPolySlot p ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨alloc, hcap⟩, hm2⟩
  obtain ⟨D, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨alloc, D, hdom⟩

public theorem nfp_withDom_slotCap_to_slot {p : BitVec 64} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m) : (FmpqPolySlot p ⋆ R) m :=
  nfp_sep_lift_l (fun _ h => ⟨alloc, h⟩) (withDom_elim hm)

private theorem nfp_fmpqPolyAtCap_mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hExt : st.Extends st') (hm : FmpqPolyAtCap st p P alloc m) :
    FmpqPolyAtCap st' p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt, hden,
    hdd, hmem⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt,
    BigIntListDenotes.mono hExt hden, BigInt.Denotes.mono hExt hdd, hmem⟩

public theorem nfp_withDom_atCap_mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpqPolyAtCap st' p P alloc) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => nfp_fmpqPolyAtCap_mono hExt h) hm

private theorem nfp_slotCap_atCap_ne {st : PoolState} {p q : BitVec 64} {al1 al2 : Nat}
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
  exact cell64_sep_ne (fperm% h0 : (cell64 p c1 ⋆ cell64 q c2 ⋆ _) m)

public theorem nfp_fmpqPolyAtCap_load_len {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    P.length < 2 ^ 58 ∧ loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.length) := by
  rcases sep_iff.mp (withDom_elim hm) with ⟨m1, m2, hu, hd,
    ⟨cs, den, hdp, hn, _, _, hP, cPtr, hdH, hs, tail, _, hlen, hal, hlt, _, _, hm1⟩, hm2⟩
  have hPlen : P.length = cs.length := by rw [hP, qPolyOfZPoly_length hn hdp]
  have hLeAl : cs.length ≤ alloc := hal ▸ hlen ▸ Nat.le_add_right hs.length tail.length
  refine ⟨hPlen.symm ▸ Nat.lt_of_le_of_lt hLeAl hlt, ?_⟩
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  rw [← hPlen] at h0
  exact loadVal_cell64 (fperm% h0 : (cell64 (p + 16#64) (BitVec.ofNat 64 P.length) ⋆ _) m)

public theorem nfp_fmpqPolyAt_load_len {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqPolyAt st p P ⋆ R) m) :
    P.length < 2 ^ 58 ∧ loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.length) := by
  obtain ⟨alloc, D, hdom⟩ := nfp_at_to_withDom_atCap hm
  exact nfp_fmpqPolyAtCap_load_len hdom

public theorem nfp_retire_withDom {arena : BitVec 64} {P : Mem 64 → Prop} {D : BitVec 64 → Prop}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arena ar ⋆ WithDom P D ⋆ R) m) :
    (FlintArenaAt arena (ar.retire D) ⋆ R) m := by
  have h1 : (WithDom P D ⋆ (FlintArenaAt arena ar ⋆ R)) m := by fperm hm
  exact arena_absorb_memDom (by fperm (withDom_toMemDom h1))

public theorem nfp_ctxPtrs_retire_withDom {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {P : Mem 64 → Prop} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom P D ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st (ar.retire D) ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm ⊢
  have h1 := nfp_retire_withDom (by fperm hm :
    (FlintArenaAt arena ar ⋆ WithDom P D ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m)
  fperm h1

private theorem nfp_hdr32_memDom {p w0 w1 w2 w3 : BitVec 64} {m : Mem 64}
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

private theorem nfp_inRange_eq_base_eq {a b : BitVec 64} {n : Nat}
    (hpos : 0 < n) (hfit : 2 * n < 2 ^ 64)
    (heq : ∀ k : BitVec 64, inRange a n k ↔ inRange b n k) : a = b := by
  have h1 : (a - b).toNat < n := (heq a).mp (by simp [inRange, hpos])
  have hn1lt : n - 1 < n := Nat.sub_lt hpos Nat.zero_lt_one
  have hnlt64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n (by decide)) hfit
  have hn1lt64 : n - 1 < 2 ^ 64 := Nat.lt_trans hn1lt hnlt64
  have hsumlt64 : (a - b).toNat + (n - 1) < 2 ^ 64 := by
    have hsum : (a - b).toNat + (n - 1) < n + n := Nat.add_lt_add h1 hn1lt
    rw [← Nat.two_mul] at hsum; exact Nat.lt_trans hsum hfit
  let k : BitVec 64 := a + BitVec.ofNat 64 (n - 1)
  have hka : inRange a n k := by
    unfold inRange k
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, bv_ofNat_toNat_lt hn1lt64]; exact hn1lt
  have hkb : inRange b n k := (heq k).mp hka
  unfold inRange at hkb
  have hsub : k - b = (a - b) + BitVec.ofNat 64 (n - 1) := by
    dsimp only [k]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 (n - 1)), ← BitVec.add_assoc]
  rw [hsub, BitVec.toNat_add, bv_ofNat_toNat_lt hn1lt64, Nat.mod_eq_of_lt hsumlt64] at hkb
  have hd0 : (a - b).toNat = 0 := Classical.byContradiction fun hne => by
    have hgeN : n ≤ (a - b).toNat + (n - 1) := by
      have := Nat.add_le_add_right (Nat.pos_of_ne_zero hne) (n - 1)
      rwa [Nat.add_comm 1, Nat.sub_add_cancel hpos] at this
    exact Nat.not_lt_of_ge hgeN hkb
  have hab0 : a - b = 0#64 := BitVec.eq_of_toNat_eq hd0
  have := congrArg (· + b) hab0
  simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this

private theorem nfp_region16_to_magSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) :
    MagSlot p m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 2 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, ?_⟩
  simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  rw [h1] at hxs; fperm hxs

private theorem nfp_magSlot_to_region16 {p : BitVec 64} {m : Mem 64} (hm : MagSlot p m) :
    region p 16 m := by
  rcases hm with ⟨w0, w1, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region h1, cell64_to_region h2⟩

private theorem nfp_region24_to_cells {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩
  simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  have h2 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h1] at hxs; fperm hxs

private theorem nfp_cells24_to_region {p w0 w1 w2 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m) : region p 24 m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ cell64 (p + 16#64) w2) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m01, m2, hu, hd, h01, h2⟩
  rcases sep_iff.mp h01 with ⟨m0, m1, hu0, hd0, hc0, hc1⟩
  have hr01 : region p 16 m01 := by
    rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨m0, m1, hu0, hd0, cell64_to_region hc0, cell64_to_region hc1⟩
  rw [show (24 : Nat) = 16 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m01, m2, hu, hd, hr01, cell64_to_region h2⟩

private theorem nfp_region40_to_arbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nfp_region24_to_cells h1, nfp_region16_to_magSlot h2⟩

private theorem nfp_arbSlot_to_region40 {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    region p 40 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1⟩, h2⟩
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nfp_cells24_to_region h1, nfp_magSlot_to_region16 h2⟩

private theorem nfp_region80_to_acbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 80 m) :
    AcbSlot p m := by
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nfp_region40_to_arbSlot h1, nfp_region40_to_arbSlot h2⟩

private theorem nfp_acbSlot_to_region80 {p : BitVec 64} {m : Mem 64} (hm : AcbSlot p m) :
    region p 80 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nfp_arbSlot_to_region40 h1, nfp_arbSlot_to_region40 h2⟩

private theorem nfp_arbAt_to_slot {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ArbSlot p m := by
  rcases hm with ⟨_, _, _, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, _, h1⟩, ⟨m0, e0, _, _, h2⟩⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1⟩, ⟨m0, e0, h2⟩⟩

private theorem nfp_acbAt_to_slot {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : AcbSlot p m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, nfp_arbAt_to_slot h1, nfp_arbAt_to_slot h2⟩

private theorem nfp_arbReads_of_arbAt {st : PoolState} {p : BitVec 64} {v : ArbVal}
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

private theorem nfp_arbReads_of_acbAt_fst {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : ArbReads st m p v.1 := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, hm2⟩
  rcases sep_iff.mp h1 with ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩
  have h0 : (ArbAt st p v.1 ⋆ (ArbAt st (p + 40#64) v.2 ⋆ R)) m := by
    have h := sep_iff.mpr
      ⟨m1a.union m1b, m2, hu, hd, sep_iff.mpr ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩, hm2⟩
    fperm h
  exact nfp_arbReads_of_arbAt h0

private theorem nfp_fmpzPolyAt_to_withDom_atCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hAt, hm2⟩
  obtain ⟨alloc, hCap⟩ := fmpzPolyAt_to_atCap hAt
  obtain ⟨D, hDom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hCap, hm2⟩)
  exact ⟨alloc, D, hDom⟩

private theorem nfp_withDom_fmpzAtCap_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : WithDom (FmpzPolyAtCap st p P alloc) D m) :
    WithDom (FmpzPolyAtCap st' p P alloc) D m :=
  ⟨FmpzPolyAtCap.mono hExt hm.1, hm.2⟩

private def nfpOptRegion (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else region p n

private theorem nfp_arena_absorb_optRegion {arena p : BitVec 64} {n : Nat} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : n ≤ 2 ^ 64) (hArWf : ar.Wf)
    (hm : (FlintArenaAt arena ar ⋆ nfpOptRegion p n ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arena ar' ⋆ R) m := by
  unfold nfpOptRegion at hm
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm
    exact ⟨ar, hArWf, ArenaState.Extends.refl ar, by fperm hm⟩
  · simp only [hp, ↓reduceIte] at hm
    exact ⟨ar.retire (inRange p n), ArenaState.Wf.retire hArWf,
      ArenaState.Extends.retire ar _, arena_absorb_region hn hm⟩

private theorem nfp_alloc_opt_step {arenaPtr ptr : BitVec 64} {n : Nat}
    {ar0 arCur : ArenaState} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hCurWf : arCur.Wf) (hExt0 : ar0.Extends arCur)
    (hRes : (ptr = 0#64 ∧ (FlintArenaAt arenaPtr arCur ⋆ Rest) m) ∨
      (ptr = arCur.bufPtr + BitVec.ofNat 64 arCur.top ∧ ptr ≠ 0#64 ∧
       n ≤ arCur.cap - arCur.top ∧
       (arCur.bump n).Wf ∧ arCur.Extends (arCur.bump n) ∧
       (FlintArenaAt arenaPtr (arCur.bump n) ⋆ region ptr n ⋆ Rest) m)) :
    ∃ arNext : ArenaState, arNext.Wf ∧ ar0.Extends arNext ∧
      (FlintArenaAt arenaPtr arNext ⋆ nfpOptRegion ptr n ⋆ Rest) m := by
  rcases hRes with ⟨rfl, hm⟩ | ⟨_, hNe, _, hWf1, hExt1, hm⟩
  · exact ⟨arCur, hCurWf, hExt0, by unfold nfpOptRegion; simp; fperm hm⟩
  · exact ⟨arCur.bump n, hWf1, ArenaState.Extends.trans hExt0 hExt1,
      by unfold nfpOptRegion; simp only [hNe, ↓reduceIte]; fperm hm⟩

private theorem nfp_prec_double_bounds {prec lim' : BitVec 64}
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
  have hLeHalf : prec.toNat ≤ lim'.toNat / 2 := Nat.le_of_not_lt hNotGt
  have h2pLe : 2 * prec.toNat ≤ 2 ^ 62 :=
    Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left 2 hLeHalf) (Nat.mul_div_le lim'.toNat 2)) hLimHi
  have h2pLt63 : 2 * prec.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt h2pLe (by decide)
  have hEq : (prec <<< (1 : BitVec 64)).toNat = 2 * prec.toNat := by
    change (prec <<< (1 : Nat)).toNat = 2 * prec.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans h2pLt63 (by decide))]
  have hPLt2P : prec.toNat < 2 * prec.toNat := by
    rw [Nat.two_mul]; exact Nat.lt_add_of_pos_left hPrecPos
  refine ⟨hEq, hEq ▸ Nat.mul_pos (by decide) hPrecPos, hEq ▸ h2pLt63, ?_⟩
  rw [hEq]; exact Nat.sub_lt_sub_left (Nat.lt_trans hPLt2P h2pLt63) hPLt2P

private theorem nfp_numFieldPrimAt_unpack_full {st : PoolState} {p : BitVec 64} {F : NumFieldRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (NumFieldPrimAt st p F ⋆ R) m) :
    ∃ (Pz : FmpzPoly) (enc0 : AcbVal),
      NumFieldPrimWf F ∧
      Pz ≠ [] ∧ evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0) ∧
      enc0.contains (F.theta, (0 : CReal)) ∧
      (∀ w : CComplex, enc0.contains w → evalZPolyC Pz w = (0, 0) → w = (F.theta, (0 : CReal))) ∧
      (FmpzPolyAt st (p + 32#64) Pz ⋆ AcbAt st (p + 56#64) enc0 ⋆
       FmpqPolyAt st p F.minPoly ⋆
       cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mNf, mR0, huNf, hdNf, ⟨Pz, hWf, hmNfBody⟩, hmR0⟩
  have hmQq : (QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      (FmpqPolyAt st p F.minPoly ⋆
       cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mNf, mR0, huNf, hdNf, hmNfBody, hmR0⟩; fperm h0
  rcases sep_iff.mp hmQq with ⟨mQq, mR1, huQq, hdQq,
    ⟨enc0, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, hmQqBody⟩, hmR1⟩
  have h56 : (p + 32#64) + 24#64 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [h56] at hmQqBody
  refine ⟨Pz, enc0, hWf, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, ?_⟩
  have h0 := sep_iff.mpr ⟨mQq, mR1, huQq, hdQq, hmQqBody, hmR1⟩; fperm h0

public theorem nfp_numFieldPrimAt_unpack_minPoly {st : PoolState} {p : BitVec 64}
    {F : NumFieldRef} {R : Mem 64 → Prop} {m : Mem 64} (hm : (NumFieldPrimAt st p F ⋆ R) m) :
    ∃ (Pz : FmpzPoly) (allocM : Nat) (dM : BitVec 64 → Prop),
      NumFieldPrimWf F ∧
      (WithDom (FmpqPolyAtCap st p F.minPoly allocM) dM ⋆
       QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
       cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mNf, mR0, huNf, hdNf, ⟨Pz, hWf, hmNfBody⟩, hmR0⟩
  have h0 : (FmpqPolyAt st p F.minPoly ⋆
      (QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
       cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R)) m := by
    have h := sep_iff.mpr ⟨mNf, mR0, huNf, hdNf, hmNfBody, hmR0⟩; fperm h
  obtain ⟨allocM, dM, hM⟩ := nfp_at_to_withDom_atCap h0
  exact ⟨Pz, allocM, dM, hWf, by fperm hM⟩

public theorem nfp_numFieldPrimAt_repack_minPoly {st st1 : PoolState} {p : BitVec 64}
    {F : NumFieldRef} {Pz : FmpzPoly} {allocM : Nat} {dM : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hWf : NumFieldPrimWf F) (hExt : st.Extends st1)
    (hm : (WithDom (FmpqPolyAtCap st1 p F.minPoly allocM) dM ⋆
      QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m) :
    (NumFieldPrimAt st1 p F ⋆ R) m := by
  have h1 := nfp_withDom_atCap_to_at (by fperm hm :
    (WithDom (FmpqPolyAtCap st1 p F.minPoly allocM) dM ⋆ _) m)
  fsep_apply [nfp_qqbarIsoAt_mono hExt] at h1
  have h4 : ((FmpqPolyAt st1 p F.minPoly ⋆
      QqbarIsoAt st1 (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆ R) m := fperm% h1
  exact nfp_sep_lift_l (fun _ h => ⟨Pz, hWf, h⟩) h4

public theorem nfp_qqbarCtx_unpack_ptrs {qctxPtr scrPtr : BitVec 64} {scrCap : Nat}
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

public theorem nfp_qqbarCtx_repack_ptrs {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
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
  exact nfp_sep_lift_l (fun _ h => ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hLt, h⟩) h0

private theorem nfp_unpack_withDom_fmpqAt {st : PoolState} {p : BitVec 64} {A : FmpqPoly}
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
  have hDomH : MemDom (inRange p 32) mH := nfp_hdr32_memDom hH
  have hDomArr : MemDom (inRange cPtr (8 * (hs.length + tail.length))) mArr := by
    have h8le : 8 * (hs.length + tail.length) ≤ 2 ^ 64 := n_mul8_le64 hallt
    have hlen : (hs ++ tail).length = hs.length + tail.length := List.length_append
    have hr : region cPtr (8 * (hs.length + tail.length)) mArr := by
      simpa [hlen] using array64_to_region (hlen.symm ▸ h8le) hArr
    exact region_to_memDom h8le hr
  have hDomEq : ∀ k : BitVec 64, dA k ↔
      inRange p 32 k ∨ inRange cPtr (8 * (hs.length + tail.length)) k := by
    intro k
    have hk := (hdom k).symm
    rw [union_eq, mem_union_iff, hDomH k, hDomArr k] at hk
    exact hk
  refine ⟨cs, den, cPtr, hd, hs, tail, hdp, hzn, hcz, hcg, hAeq, hhl, hallt, hhd, hdd, hDomEq, ?_⟩
  have h0 := sep_iff.mpr ⟨mH.union mArr, mR, huA, hdA, hcells, hmR⟩; fperm h0

private theorem nfp_borrow_num_view {st : PoolState} {numView aPtr cPtr : BitVec 64} {cs : FmpzPoly}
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
    have h8le : 8 * allocA ≤ 2 ^ 64 := n_mul8_le64 hAllocLt
    have hArrReg : region cPtr (8 * allocA) mArr0 := by
      have hlen : (hs ++ tail).length = allocA := by simp [hAllocEq]
      simpa [hlen] using array64_to_region (hlen.symm ▸ h8le) hArr0
    have hm2 : k ∈ mArr0 := (region_to_memDom h8le hArrReg k).mpr hk2
    have hmem := eq_empty_iff_forall_not_mem.mp hdHA k
    exact hmem (by rw [inter_eq, mem_inter_iff]; exact ⟨hm1, hm2⟩)
  obtain ⟨w0, w1, w2, hCells0⟩ := nfp_region24_to_cells hHdr0
  have hFlat : (cell64 numView w0 ⋆ cell64 (numView + 8#64) w1 ⋆ cell64 (numView + 16#64) w2 ⋆
      array64 cPtr (hs ++ tail) ⋆ cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R) m := by
    have h0 := sep_iff.mpr
      ⟨mV0, mR, huV0, hdV0, sep_iff.mpr ⟨mHdr0, mArr0, huHA, hdHA, hCells0, hArr0⟩, hmR⟩
    fperm h0
  obtain ⟨hst0, hm1⟩ := store_cell64 cPtr (fperm% hFlat : (cell64 numView w0 ⋆ _) m)
  have hLdLen : loadVal (storeMem m i64 numView cPtr) i64 (aPtr + 16#64) =
      some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (fperm% hm1 : (cell64 (aPtr + 16#64) _ ⋆ _) (storeMem m i64 numView cPtr))
  obtain ⟨hst1, hm2⟩ := store_cell64 (BitVec.ofNat 64 cs.length)
    (fperm% hm1 : (cell64 (numView + 8#64) w1 ⋆ _) (storeMem m i64 numView cPtr))
  have hLdAlloc : loadVal (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
      (BitVec.ofNat 64 cs.length)) i64 (aPtr + 24#64) = some (BitVec.ofNat 64 allocA) :=
    loadVal_cell64 (fperm% hm2 : (cell64 (aPtr + 24#64) _ ⋆ _)
      (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64) (BitVec.ofNat 64 cs.length)))
  obtain ⟨hst2, hm3⟩ := store_cell64 (BitVec.ofNat 64 allocA)
    (fperm% hm2 : (cell64 (numView + 16#64) w2 ⋆ _)
      (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64) (BitVec.ofNat 64 cs.length)))
  refine ⟨hst0, hLdLen, hst1, hLdAlloc, hst2, hDisj, ?_⟩
  let m3 := storeMem (storeMem (storeMem m i64 numView cPtr) i64 (numView + 8#64)
    (BitVec.ofNat 64 cs.length)) i64 (numView + 16#64) (BitVec.ofNat 64 allocA)
  have hGroup : (((cell64 numView cPtr ⋆ cell64 (numView + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (numView + 16#64) (BitVec.ofNat 64 allocA)) ⋆ array64 cPtr (hs ++ tail)) ⋆
      (cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) m3 := fperm% hm3
  rcases sep_iff.mp hGroup with ⟨mV, mR', huV, hdV, hV, hmR'⟩
  rcases sep_iff.mp hV with ⟨mH, mA, rfl, hdHA', hH, hA⟩
  have hDomH : MemDom (inRange numView 24) mH :=
    region_to_memDom (by decide) (nfp_cells24_to_region hH)
  have hDomA : MemDom (inRange cPtr (8 * allocA)) mA := by
    have h8le : 8 * allocA ≤ 2 ^ 64 := n_mul8_le64 hAllocLt
    have hlen : (hs ++ tail).length = allocA := by simp [hAllocEq]
    have hr : region cPtr (8 * allocA) mA := by
      simpa [hlen] using array64_to_region (hlen.symm ▸ h8le) hA
    exact region_to_memDom h8le hr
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

private theorem nfp_restore_num_view_dom {st st' : PoolState} {numView aPtr cPtr hd : BitVec 64}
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
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) m := fperm% hm
  rcases sep_iff.mp hSplit with ⟨mV, mRest, huV, hdV,
    ⟨⟨_, cPtr', hs', tail', hLen', hAlloc', hLt', hDen', hVCells⟩, hDomV⟩, hmRest⟩
  have hVGroup : ((cell64 numView cPtr' ⋆ cell64 (numView + 8#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (numView + 16#64) (BitVec.ofNat 64 allocA)) ⋆ array64 cPtr' (hs' ++ tail')) mV :=
    fperm% hVCells
  rcases sep_iff.mp hVGroup with ⟨mH, mA, rfl, hdHA', hH, hAarr⟩
  have hRegH : region numView 24 mH := nfp_cells24_to_region hH
  have hDomH : MemDom (inRange numView 24) mH := region_to_memDom (by decide) hRegH
  have h8le : 8 * allocA ≤ 2 ^ 64 := n_mul8_le64 hAllocLt
  have hRegA : region cPtr' (8 * allocA) mA := by
    have hlen : (hs' ++ tail').length = allocA := by simp [hAlloc']
    simpa [hlen] using array64_to_region (hlen.symm ▸ h8le) hAarr
  have hDomA : MemDom (inRange cPtr' (8 * allocA)) mA := region_to_memDom h8le hRegA
  have hDisj' : ∀ k : BitVec 64, ¬ (inRange numView 24 k ∧ inRange cPtr' (8 * allocA) k) := by
    intro k ⟨hk1, hk2⟩
    have hmem := eq_empty_iff_forall_not_mem.mp hdHA' k
    exact hmem (by rw [inter_eq, mem_inter_iff]; exact ⟨(hDomH k).mpr hk1, (hDomA k).mpr hk2⟩)
  have hRangeEq : ∀ k : BitVec 64, inRange cPtr' (8 * allocA) k ↔ inRange cPtr (8 * allocA) k := by
    intro k
    have hk := hDomV k
    rw [union_eq, mem_union_iff, hDomH k, hDomA k] at hk
    constructor
    · intro h; exact (hk.mp (Or.inr h)).resolve_left fun hn => hDisj' k ⟨hn, h⟩
    · intro h; exact (hk.mpr (Or.inr h)).resolve_left fun hn => hDisj k ⟨hn, h⟩
  have h2mul8 : 2 * (8 * allocA) < 2 ^ 64 := by
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hAllocLt (by decide)) (by decide)
  have hcEq : cPtr' = cPtr :=
    nfp_inRange_eq_base_eq (Nat.mul_pos (by decide) hAllocPos) h2mul8 hRangeEq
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
      ⟨cs, den, hDenPos, hNorm, hZero, hGcd, hA, cPtr', hd, hs', tail',
        Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hDenPos), hLen', hAlloc' ▸ hLt', hDen',
        BigInt.Denotes.mono hExt hDenHd,
        by have h := sep_iff.mpr ⟨mHd0, mAr0, rfl, hd0, hHd0, hAr0⟩; fperm h⟩
    have hDomHd0 : MemDom (inRange aPtr 32) mHd0 := nfp_hdr32_memDom hHd0
    have hDomAr0 : MemDom (inRange cPtr' (8 * allocA)) mAr0 := by
      have hlen : (hs' ++ tail').length = allocA := by simp [hAlloc']
      have hr : region cPtr' (8 * allocA) mAr0 := by
        simpa [hlen] using array64_to_region (hlen.symm ▸ h8le) hAr0
      exact region_to_memDom h8le hr
    refine ⟨hAt, fun k => ?_⟩
    rw [union_eq, mem_union_iff, hDomHd0 k, hDomAr0 k, hDomEq k]
  exact by have h2 := nfp_sep_lift_l hFmpqDom hFlat; fperm h2

/-! ## 2. Validation & Arbitrary-Degree Ring Operations (`1`–`6`) -/

public theorem brep_nfp_check_deg_wp (Γ : Env) :
    ∀ xs m Q X, brepNfpCheckDegSpec xs m Q X → Func.wp Γ brep_nfp_check_deg.body xs m Q X := by
  dsimp [brep_nfp_check_deg]
  rintro ⟨nfPtr, ⟨⟩⟩ m Q X ⟨st, M, d, R, _hStWf, hm, hQ⟩
  have hLdDeg : loadVal m i64 (nfPtr + 136#64) = some d := loadVal_cell64 (fperm% hm)
  obtain ⟨hMLt, hLdLen⟩ := nfp_fmpqPolyAt_load_len (by fperm hm : (FmpqPolyAt st nfPtr M ⋆ _) m)
  have hMLenNat : (BitVec.ofNat 64 M.length).toNat = M.length :=
    bv_ofNat_toNat_lt (Nat.lt_trans hMLt (by decide))
  unfold Func.wp brep_nfp_check_deg_body
  fsteps_straight
  refine wp_ld64_eq hLdDeg ?_; fsteps_straight
  fguard => hd0 hdGe1
  · fsteps_straight
    exact hQ 0#64 (Or.inl rfl) ⟨fun h => absurd h (by decide),
      fun ⟨h1, _, _⟩ => absurd hd0 (Nat.not_lt_of_ge h1)⟩
  · fguard => hdGt hdLe16
    · fsteps_straight
      exact hQ 0#64 (Or.inl rfl) ⟨fun h => absurd h (by decide),
        fun ⟨_, h16, _⟩ => absurd hdGt (Nat.not_lt_of_ge h16)⟩
    · fsteps_straight
      refine wp_ld64_eq hLdLen ?_; fsteps_straight
      have hD1Nat : (d + 1#64).toNat = d.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hdLe16 1) (by decide))]
      fguard => hNe hEq
      · fsteps_straight
        have hMne : M.length ≠ d.toNat + 1 := fun heq => hNe (by
          apply BitVec.eq_of_toNat_eq; rw [hMLenNat, hD1Nat, heq])
        exact hQ 0#64 (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, heq⟩ => absurd heq hMne⟩
      · fsteps_straight
        have hMeq : M.length = d.toNat + 1 := by
          have := congrArg BitVec.toNat hEq; rwa [hMLenNat, hD1Nat] at this
        exact hQ 1#64 (Or.inr rfl) ⟨fun _ => ⟨hdGe1, hdLe16, hMeq⟩, fun _ => rfl⟩

public theorem brep_nfp_reduce_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec) :
    ∀ xs m Q X, brepNfpReduceSpec xs m Q X → Func.wp Γ brep_nfp_reduce.body xs m Q X := by
  dsimp [brep_nfp_reduce]
  rintro ⟨ctxPtr, resPtr, aPtr, nfPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, R, hStWf, hArWf, hResNe, hAnorm, hm, hQ⟩
  obtain ⟨Pz, allocM, dM, hWf, hNf⟩ := nfp_numFieldPrimAt_unpack_minPoly
    (by fperm hm : (NumFieldPrimAt st nfPtr F ⋆ _) m)
  obtain ⟨poolPtr, arenaPtr, hCtx⟩ := nfp_ctxAt_to_ptrs
    (by fperm hNf : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  obtain ⟨allocRes, dRes, hRes⟩ := nfp_slot_to_withDom_slotCap
    (by fperm hCtx : (FmpqPolySlot resPtr ⋆ _) m)
  obtain ⟨allocA, dA, hA⟩ := nfp_at_to_withDom_atCap
    (by fperm hRes : (FmpqPolyAt st aPtr A ⋆ _) m)
  obtain ⟨hALt, hLdALen⟩ := nfp_fmpqPolyAtCap_load_len
    (by fperm hA : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m)
  have hMge2 : 2 ≤ F.minPoly.length := hWf.2.1
  have hMle17 : F.minPoly.length ≤ 17 := hWf.2.2.1
  have hDegNat : (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat = F.minPoly.length - 1 :=
    bv_ofNat_toNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hMle17 (by decide)))
  unfold Func.wp brep_nfp_reduce_body
  fsteps_straight
  refine wp_ld64_eq hLdALen ?_; fsteps_straight
  apply wp_ld64; · fperm hA
  fsteps_straight
  fguard => hALeDeg _hAGtDeg
  · fsteps_straight
    have hALtM : A.length < F.minPoly.length := by
      rw [bv_ofNat_toNat_lt (Nat.lt_trans hALt (by decide)), hDegNat] at hALeDeg
      exact Nat.lt_of_le_of_lt hALeDeg
        (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hMge2) Nat.zero_lt_one)
    have hUnp : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
        WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
        WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m := by
      unfold FlintPolyCtxPtrs at hA; fperm hA
    have hResNeA : resPtr ≠ aPtr := nfp_slotCap_atCap_ne (by fperm hUnp :
      (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
        WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m)
    apply wp_ld64; · fperm hUnp
    fsteps_straight
    apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
    refine ⟨st, ar, A, allocRes, allocA, dRes, dA,
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
      QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
      hStWf, hArWf, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre; simp only [hResNeA, ↓reduceIte]; fperm hUnp
    · dsimp only; intro rcSet ar1 allocRes' dRes' m1 _ hAr1Wf hArExt1 _ _
      constructor
      · intro _ hm1; fsteps_straight
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1
        simp only [hResNeA, ↓reduceIte] at hm1
        have h1 := nfp_ctxPtrs_to_at (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr)
          (m := m1) (by unfold FlintPolyCtxPtrs; fperm hm1)
        have h2 := nfp_withDom_atCap_to_at (by fperm h1 :
          (WithDom (FmpqPolyAtCap st resPtr A allocRes') dRes' ⋆ _) m1)
        have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
          (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m1)
        have h4 := nfp_numFieldPrimAt_repack_minPoly hWf (PoolState.Extends.refl st) (m := m1)
          (by fperm h3)
        exact (hQ 1#64 st ar1 A m1 (Or.inr rfl) hStWf (PoolState.Extends.refl st) hAr1Wf hArExt1).1
          rfl ⟨hAnorm, hALtM⟩ rfl (fperm% h4)
      · intro _ hm1; fsteps_straight
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1
        simp only [hResNeA, ↓reduceIte] at hm1
        have h1 := nfp_ctxPtrs_to_at (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr)
          (m := m1) (by unfold FlintPolyCtxPtrs; fperm hm1)
        have h2 := nfp_withDom_slotCap_to_slot (by fperm h1 :
          (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m1)
        have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
          (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m1)
        have h4 := nfp_numFieldPrimAt_repack_minPoly hWf (PoolState.Extends.refl st) (m := m1)
          (by fperm h3)
        exact (hQ 0#64 st ar1 [] m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr1Wf hArExt1).2
          rfl (fperm% h4)
  · fsteps_straight
    apply wp_call_of_spec; apply hRem; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, ar, A, F.minPoly, allocRes, allocA, allocM, dRes, dA, dM,
      QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
      hStWf, hArWf, hResNe, fperm% hA, ?_⟩
    dsimp only; intro rcRem st1 ar1 allocRes' dRes' m1 _ hSt1Wf hStExt1 hAr1Wf hArExt1 _ _
    constructor
    · intro _ Rp ⟨Qp, hdiv⟩ hm1; fsteps_straight
      have h1 := nfp_ctxPtrs_to_at (by fperm hm1 :
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ _) m1)
      have h2 := nfp_withDom_atCap_to_at (by fperm h1 :
        (WithDom (FmpqPolyAtCap st1 resPtr Rp allocRes') dRes' ⋆ _) m1)
      have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
        (WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆ _) m1)
      have h4 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt1 (m := m1) (by fperm h3)
      obtain ⟨hRwf, hRev⟩ := nfp_rem_sound hWf hdiv
      exact (hQ 1#64 st1 ar1 Rp m1 (Or.inr rfl) hSt1Wf hStExt1 hAr1Wf hArExt1).1
        rfl hRwf hRev (fperm% h4)
    · intro _ hm1; fsteps_straight
      have h1 := nfp_ctxPtrs_to_at (by fperm hm1 :
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ _) m1)
      have h2 := nfp_withDom_slotCap_to_slot (by fperm h1 :
        (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m1)
      have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
        (WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆ _) m1)
      have h4 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt1 (m := m1) (by fperm h3)
      exact (hQ 0#64 st1 ar1 [] m1 (Or.inl rfl) hSt1Wf hStExt1 hAr1Wf hArExt1).2 rfl (fperm% h4)

public theorem brep_nfp_add_wp (Γ : Env)
    (hAdd : Γ.Has "fmpq_poly_add" fmpqPolyAddSpec) :
    ∀ xs m Q X, brepNfpAddSpec xs m Q X → Func.wp Γ brep_nfp_add.body xs m Q X := by
  dsimp [brep_nfp_add]
  rintro ⟨ctxPtr, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, B, R, hStWf, hArWf, _hWf, hAWf, hBWf, hm, hQ⟩
  obtain ⟨dRes, hmDom⟩ := withDom_intro
    (fperm% hm : (FmpqPolySlot resPtr ⋆
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R)) m)
  unfold Func.wp brep_nfp_add_body; fsteps_straight
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, B, dRes, R, hStWf, hArWf, fperm% hmDom, ?_⟩
  intro rc st' ar' dRes' m' _ hStWf' hStExt hArWf' hArExt _
  constructor
  · intro _ hm'; fsteps_straight
    have hmOut := withDom_elim (fperm% hm' : (WithDom (FmpqPolyAt st' resPtr (qPolyAdd A B)) dRes' ⋆
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R)) m')
    exact (hQ 1#64 st' ar' (qPolyAdd A B) m' (Or.inr rfl) hStWf' hStExt hArWf' hArExt).1
      rfl (nfp_add_wf hAWf hBWf) (evalNumFieldElem_add F A B) (fperm% hmOut)
  · intro _ hm'; fsteps_straight
    have hmOut := withDom_elim (fperm% hm' : (WithDom (FmpqPolySlot resPtr) dRes' ⋆
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R)) m')
    exact (hQ 0#64 st' ar' [] m' (Or.inl rfl) hStWf' hStExt hArWf' hArExt).2 rfl (fperm% hmOut)

public theorem brep_nfp_sub_wp (Γ : Env)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubSpec) :
    ∀ xs m Q X, brepNfpSubSpec xs m Q X → Func.wp Γ brep_nfp_sub.body xs m Q X := by
  dsimp [brep_nfp_sub]
  rintro ⟨ctxPtr, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, B, R, hStWf, hArWf, _hWf, hAWf, hBWf, hm, hQ⟩
  obtain ⟨dRes, hmDom⟩ := withDom_intro
    (fperm% hm : (FmpqPolySlot resPtr ⋆
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R)) m)
  unfold Func.wp brep_nfp_sub_body; fsteps_straight
  apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, B, dRes, R, hStWf, hArWf, fperm% hmDom, ?_⟩
  intro rc st' ar' dRes' m' _ hStWf' hStExt hArWf' hArExt _
  constructor
  · intro _ hm'; fsteps_straight
    have hmOut := withDom_elim (fperm% hm' : (WithDom (FmpqPolyAt st' resPtr (qPolySub A B)) dRes' ⋆
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R)) m')
    exact (hQ 1#64 st' ar' (qPolySub A B) m' (Or.inr rfl) hStWf' hStExt hArWf' hArExt).1
      rfl (nfp_sub_wf hAWf hBWf) (evalNumFieldElem_sub F A B) (fperm% hmOut)
  · intro _ hm'; fsteps_straight
    have hmOut := withDom_elim (fperm% hm' : (WithDom (FmpqPolySlot resPtr) dRes' ⋆
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R)) m')
    exact (hQ 0#64 st' ar' [] m' (Or.inl rfl) hStWf' hStExt hArWf' hArExt).2 rfl (fperm% hmOut)

public theorem brep_nfp_neg_wp (Γ : Env)
    (hNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec) :
    ∀ xs m Q X, brepNfpNegSpec xs m Q X → Func.wp Γ brep_nfp_neg.body xs m Q X := by
  dsimp [brep_nfp_neg]
  rintro ⟨ctxPtr, resPtr, aPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, R, hStWf, hArWf, _hWf, hAWf, hm, hQ⟩
  obtain ⟨poolPtr, arenaPtr, h1⟩ := nfp_ctxAt_to_ptrs (fperm% hm :
    (FlintPolyCtxAt ctxPtr st ar ⋆ (FmpqPolySlot resPtr ⋆ FmpqPolyAt st aPtr A ⋆ R)) m)
  obtain ⟨allocRes, dRes, h2⟩ := nfp_slot_to_withDom_slotCap (fperm% h1 :
    (FmpqPolySlot resPtr ⋆
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ FmpqPolyAt st aPtr A ⋆ R)) m)
  obtain ⟨allocA, dA, h3⟩ := nfp_at_to_withDom_atCap (fperm% h2 :
    (FmpqPolyAt st aPtr A ⋆
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ R)) m)
  have hne : resPtr ≠ aPtr := nfp_slotCap_atCap_ne (fperm% h3 :
    (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R)) m)
  unfold Func.wp brep_nfp_neg_body; fsteps_straight
  apply wp_call_of_spec; apply hNeg; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, allocRes, allocA, dRes, dA, R, hStWf, hArWf, ?_, ?_⟩
  · unfold FmpqPolyUnaryCapPre; simp only [hne, ↓reduceIte]; fperm h3
  · intro rc st' ar' alloc' dRes' m' _ hStWf' hStExt hArWf' hArExt _ _
    constructor
    · intro _ hm'; fsteps_straight
      unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm'
      simp only [hne, ↓reduceIte] at hm'
      have h4 := nfp_ctxPtrs_to_at (by fperm hm' :
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ _) m')
      have h5 := nfp_withDom_atCap_to_at (by fperm h4 :
        (WithDom (FmpqPolyAtCap st' resPtr (qPolyNeg A) alloc') dRes' ⋆ _) m')
      have h6 := nfp_withDom_atCap_to_at (by fperm h5 :
        (WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆ _) m')
      exact (hQ 1#64 st' ar' (qPolyNeg A) m' (Or.inr rfl) hStWf' hStExt hArWf' hArExt).1
        rfl (nfp_neg_wf hAWf) (evalNumFieldElem_neg F A) (fperm% h6)
    · intro _ hm'; fsteps_straight
      unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm'
      simp only [hne, ↓reduceIte] at hm'
      have h4 := nfp_ctxPtrs_to_at (by fperm hm' :
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ _) m')
      have h5 := nfp_withDom_slotCap_to_slot (by fperm h4 :
        (WithDom (FmpqPolySlotCap resPtr alloc') dRes' ⋆ _) m')
      have h6 := nfp_withDom_atCap_to_at (by fperm h5 :
        (WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆ _) m')
      exact (hQ 0#64 st' ar' [] m' (Or.inl rfl) hStWf' hStExt hArWf' hArExt).2 rfl (fperm% h6)

public theorem brep_nfp_mul_wp (Γ : Env)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec) :
    ∀ xs m Q X, brepNfpMulSpec xs m Q X → Func.wp Γ brep_nfp_mul.body xs m Q X := by
  dsimp [brep_nfp_mul]
  rintro ⟨ctxPtr, nfPtr, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, F, A, B, R, hStWf, hArWf, hResNe, hAWf, hBWf, hm, hQ⟩
  obtain ⟨Pz, allocM, dM, hWf, hNf⟩ := nfp_numFieldPrimAt_unpack_minPoly
    (by fperm hm : (NumFieldPrimAt st nfPtr F ⋆ _) m)
  obtain ⟨poolPtr, arenaPtr, hCtx⟩ := nfp_ctxAt_to_ptrs
    (by fperm hNf : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  obtain ⟨allocRes, dRes, hRes⟩ := nfp_slot_to_withDom_slotCap
    (by fperm hCtx : (FmpqPolySlot resPtr ⋆ _) m)
  obtain ⟨allocA, dA, hA⟩ := nfp_at_to_withDom_atCap
    (by fperm hRes : (FmpqPolyAt st aPtr A ⋆ _) m)
  obtain ⟨allocB, dB, hB⟩ := nfp_at_to_withDom_atCap
    (by fperm hA : (FmpqPolyAt st bPtr B ⋆ _) m)
  have hMge2 : 2 ≤ F.minPoly.length := hWf.2.1
  have hMle17 : F.minPoly.length ≤ 17 := hWf.2.2.1
  have hDegNat : (BitVec.ofNat 64 (F.minPoly.length - 1)).toNat = F.minPoly.length - 1 :=
    bv_ofNat_toNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hMle17 (by decide)))
  unfold Func.wp brep_nfp_mul_body
  fsteps_straight
  apply wp_ld64; · fperm hB
  fsteps_straight
  fguard => hDegLe1 _hDegGt1
  · fsteps_straight
    have hMle2 : F.minPoly.length ≤ 2 := by
      rw [hDegNat] at hDegLe1
      have := Nat.add_le_add_right hDegLe1 1
      rwa [Nat.sub_add_cancel (Nat.le_trans (by decide) hMge2)] at this
    apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB,
      WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
      QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
      hStWf, hArWf, fperm% hB, ?_⟩
    dsimp only; intro rc st1 ar1 allocRes' dRes' m1 _ hSt1Wf hStExt1 hAr1Wf hArExt1 _ _
    constructor
    · intro _ hm1; fsteps_straight
      have h1 := nfp_ctxPtrs_to_at (by fperm hm1 :
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ _) m1)
      have h2 := nfp_withDom_atCap_to_at (by fperm h1 :
        (WithDom (FmpqPolyAtCap st1 resPtr (qPolyMul A B) allocRes') dRes' ⋆ _) m1)
      have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
        (WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆ _) m1)
      have h4 := nfp_withDom_atCap_to_at (by fperm h3 :
        (WithDom (FmpqPolyAtCap st1 bPtr B allocB) dB ⋆ _) m1)
      have h5 := nfp_withDom_atCap_mono_sep hStExt1 (by fperm h4 :
        (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m1)
      have h6 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt1 (m := m1) (by fperm h5)
      exact (hQ 1#64 st1 ar1 (qPolyMul A B) m1 (Or.inr rfl) hSt1Wf hStExt1 hAr1Wf hArExt1).1
        rfl (nfp_mul_deg1_wf hMle2 hAWf hBWf) (evalNumFieldElem_mul F A B) (fperm% h6)
    · intro _ hm1; fsteps_straight
      have h1 := nfp_ctxPtrs_to_at (by fperm hm1 :
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st1 ar1 ⋆ _) m1)
      have h2 := nfp_withDom_slotCap_to_slot (by fperm h1 :
        (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m1)
      have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
        (WithDom (FmpqPolyAtCap st1 aPtr A allocA) dA ⋆ _) m1)
      have h4 := nfp_withDom_atCap_to_at (by fperm h3 :
        (WithDom (FmpqPolyAtCap st1 bPtr B allocB) dB ⋆ _) m1)
      have h5 := nfp_withDom_atCap_mono_sep hStExt1 (by fperm h4 :
        (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m1)
      have h6 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt1 (m := m1) (by fperm h5)
      exact (hQ 0#64 st1 ar1 [] m1 (Or.inl rfl) hSt1Wf hStExt1 hAr1Wf hArExt1).2 rfl (fperm% h6)
  · fsteps_straight
    have hUnpCtx : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
        WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
        WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆
        WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m := by
      unfold FlintPolyCtxPtrs at hB; fperm hB
    have hDeg1Pos : 1 ≤ F.minPoly.length - 1 := Nat.le_sub_of_add_le hMge2
    have hDeg1Le16 : F.minPoly.length - 1 ≤ 16 := Nat.sub_le_of_le_add hMle17
    have hSumLe32 : (F.minPoly.length - 1) + (F.minPoly.length - 1) ≤ 32 :=
      Nat.add_le_add hDeg1Le16 hDeg1Le16
    have hCap2 : 1 ≤ (BitVec.ofNat 64 (F.minPoly.length - 1) +
        BitVec.ofNat 64 (F.minPoly.length - 1)).toNat ∧
        (BitVec.ofNat 64 (F.minPoly.length - 1) +
        BitVec.ofNat 64 (F.minPoly.length - 1)).toNat < 2 ^ 60 := by
      rw [BitVec.toNat_add, hDegNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hSumLe32 (by decide))]
      exact ⟨Nat.le_trans hDeg1Pos (Nat.le_add_right _ _),
        Nat.lt_of_le_of_lt hSumLe32 (by decide)⟩
    apply wp_ld64; · fperm hUnpCtx
    fsteps_straight
    apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
    refine ⟨ar, cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
      WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆
      WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
      QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
      hArWf, hCap2.1, hCap2.2, fperm% hUnpCtx, ?_⟩
    dsimp only; intro prod ar1 m1 hAr1Wf hArExt1 hAlRes
    rcases hAlRes with ⟨rfl, _, hm1⟩ | ⟨_, hProdNe, _, hm1⟩
    · fguard; fsteps_straight
      have h1 := nfp_ctxPtrs_to_at (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr) (m := m1)
        (by unfold FlintPolyCtxPtrs; fperm hm1)
      have h2 := nfp_withDom_slotCap_to_slot (by fperm h1 :
        (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m1)
      have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
        (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m1)
      have h4 := nfp_withDom_atCap_to_at (by fperm h3 :
        (WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆ _) m1)
      have h5 := nfp_numFieldPrimAt_repack_minPoly hWf (PoolState.Extends.refl st) (m := m1)
        (by fperm h4)
      exact (hQ 0#64 st ar1 [] m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr1Wf hArExt1).2
        rfl (fperm% h5)
    · fguard; fsteps_straight
      apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, arenaPtr, st, ar1, A, B, _, allocA, allocB, _, dA, dB,
        WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
        WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
        hStWf, hAr1Wf, by unfold FlintPolyCtxPtrs; fperm hm1, ?_⟩
      dsimp only; intro rcMul st2 ar2 allocP dProd' m2 _ hSt2Wf hStExt2 hAr2Wf hArExt2 _ _
      have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt2
      constructor
      · intro _ hm2
        let P := qPolyMul A B
        obtain ⟨hPLt, hLdPLen⟩ := nfp_fmpqPolyAtCap_load_len (by fperm hm2 :
          (WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆ _) m2)
        fguard; fsteps_straight
        refine wp_ld64_eq hLdPLen ?_; fsteps_straight
        fguard => hPLeDeg _hPGtDeg
        · fsteps_straight
          have hPLtM : P.length < F.minPoly.length := by
            rw [bv_ofNat_toNat_lt (Nat.lt_trans hPLt (by decide)), hDegNat] at hPLeDeg
            exact Nat.lt_of_le_of_lt hPLeDeg
              (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hMge2) Nat.zero_lt_one)
          have hUnp2 : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
              BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr ar2 ⋆
              WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆
              WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
              WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
              WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆
              WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
              QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
              cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R) m2 := by
            unfold FlintPolyCtxPtrs at hm2; fperm hm2
          have hResNeP : resPtr ≠ prod := nfp_slotCap_atCap_ne (by fperm hUnp2 :
            (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
             WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆ _) m2)
          apply wp_ld64; · fperm hUnp2
          fsteps_straight
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
          refine ⟨st2, ar2, P, allocRes, allocP, dRes, dProd',
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
            WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
            WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆
            WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
            QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
            cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
            hSt2Wf, hAr2Wf, ?_, ?_⟩
          · unfold FmpqPolyUnaryCapPre; simp only [hResNeP, ↓reduceIte]; fperm hUnp2
          · dsimp only; intro rcSet ar3 allocRes' dRes' m3 _ hAr3Wf hArExt3 _ _
            let arRet := ar3.retire dProd'
            have hArRetWf : arRet.Wf := ArenaState.Wf.retire hAr3Wf
            have hArRetExt : ar.Extends arRet := ArenaState.Extends.trans hArExt02
              (ArenaState.Extends.trans hArExt3 (ArenaState.Extends.retire ar3 dProd'))
            constructor
            · intro _ hm3; fsteps_straight
              unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm3
              simp only [hResNeP, ↓reduceIte] at hm3
              have hRet := nfp_retire_withDom (by fperm hm3 :
                (FlintArenaAt arenaPtr ar3 ⋆
                 WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆ _) m3)
              have h1 := nfp_ctxPtrs_to_at (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr)
                (m := m3) (by unfold FlintPolyCtxPtrs; fperm hRet)
              have h2 := nfp_withDom_atCap_to_at (by fperm h1 :
                (WithDom (FmpqPolyAtCap st2 resPtr P allocRes') dRes' ⋆ _) m3)
              have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
                (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m3)
              have h4 := nfp_withDom_atCap_to_at (by fperm h3 :
                (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m3)
              have h5 := nfp_withDom_atCap_mono_sep hStExt2 (by fperm h4 :
                (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m3)
              have h6 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt2 (m := m3) (by fperm h5)
              exact (hQ 1#64 st2 arRet P m3 (Or.inr rfl) hSt2Wf hStExt2 hArRetWf hArRetExt).1
                rfl ⟨qPolyIsNormal_mul A B, hPLtM⟩ (evalNumFieldElem_mul F A B) (fperm% h6)
            · intro _ hm3; fsteps_straight
              unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm3
              simp only [hResNeP, ↓reduceIte] at hm3
              have hRet := nfp_retire_withDom (by fperm hm3 :
                (FlintArenaAt arenaPtr ar3 ⋆
                 WithDom (FmpqPolyAtCap st2 prod P allocP) dProd' ⋆ _) m3)
              have h1 := nfp_ctxPtrs_to_at (ctx := ctxPtr) (pool := poolPtr) (arena := arenaPtr)
                (m := m3) (by unfold FlintPolyCtxPtrs; fperm hRet)
              have h2 := nfp_withDom_slotCap_to_slot (by fperm h1 :
                (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m3)
              have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
                (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m3)
              have h4 := nfp_withDom_atCap_to_at (by fperm h3 :
                (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m3)
              have h5 := nfp_withDom_atCap_mono_sep hStExt2 (by fperm h4 :
                (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m3)
              have h6 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt2 (m := m3) (by fperm h5)
              exact (hQ 0#64 st2 arRet [] m3 (Or.inl rfl) hSt2Wf hStExt2 hArRetWf hArRetExt).2
                rfl (fperm% h6)
        · fsteps_straight
          have hm2M := nfp_withDom_atCap_mono_sep hStExt2 (by fperm hm2 :
            (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m2)
          apply wp_call_of_spec; apply hRem; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, arenaPtr, st2, ar2, P, F.minPoly, allocRes, allocP, allocM,
            dRes, dProd', dM,
            WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆
            WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆
            QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
            cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R,
            hSt2Wf, hAr2Wf, hResNe, fperm% hm2M, ?_⟩
          dsimp only; intro rcRem st3 ar3 allocRes' dRes' m3 _ hSt3Wf hStExt23 hAr3Wf hArExt23 _ _
          have hStExt03 := PoolState.Extends.trans hStExt2 hStExt23
          let arRet := ar3.retire dProd'
          have hArRetWf : arRet.Wf := ArenaState.Wf.retire hAr3Wf
          have hArRetExt : ar.Extends arRet := ArenaState.Extends.trans hArExt02
            (ArenaState.Extends.trans hArExt23 (ArenaState.Extends.retire ar3 dProd'))
          constructor
          · intro _ Rp ⟨Qp, hdiv⟩ hm3; fsteps_straight
            have h1 := nfp_ctxPtrs_to_at (nfp_ctxPtrs_retire_withDom (by fperm hm3 :
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆
               WithDom (FmpqPolyAtCap st3 prod P allocP) dProd' ⋆ _) m3))
            have h2 := nfp_withDom_atCap_to_at (by fperm h1 :
              (WithDom (FmpqPolyAtCap st3 resPtr Rp allocRes') dRes' ⋆ _) m3)
            have h3 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt23
              (by fperm h2 : (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m3))
            have h4 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt23
              (by fperm h3 : (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m3))
            have h5 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt03 (m := m3) (by fperm h4)
            obtain ⟨hRwf, hRev⟩ := nfp_mul_rem_sound hWf hdiv
            exact (hQ 1#64 st3 arRet Rp m3 (Or.inr rfl) hSt3Wf hStExt03 hArRetWf hArRetExt).1
              rfl hRwf hRev (fperm% h5)
          · intro _ hm3; fsteps_straight
            have h1 := nfp_ctxPtrs_to_at (nfp_ctxPtrs_retire_withDom (by fperm hm3 :
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆
               WithDom (FmpqPolyAtCap st3 prod P allocP) dProd' ⋆ _) m3))
            have h2 := nfp_withDom_slotCap_to_slot (by fperm h1 :
              (WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆ _) m3)
            have h3 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt23
              (by fperm h2 : (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m3))
            have h4 := nfp_withDom_atCap_to_at (nfp_withDom_atCap_mono_sep hStExt23
              (by fperm h3 : (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m3))
            have h5 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt03 (m := m3) (by fperm h4)
            exact (hQ 0#64 st3 arRet [] m3 (Or.inl rfl) hSt3Wf hStExt03 hArRetWf hArRetExt).2
              rfl (fperm% h5)
      · intro _ hm2
        let arRet := ar2.retire dProd'
        have hArRetWf : arRet.Wf := ArenaState.Wf.retire hAr2Wf
        have hArRetExt : ar.Extends arRet :=
          ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dProd')
        fguard; fsteps_straight
        have h1 := nfp_ctxPtrs_to_at (nfp_ctxPtrs_retire_withDom (by fperm hm2 :
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆
           WithDom (FmpqPolySlotCap prod allocP) dProd' ⋆ _) m2))
        have h2 := nfp_withDom_slotCap_to_slot (by fperm h1 :
          (WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆ _) m2)
        have h3 := nfp_withDom_atCap_to_at (by fperm h2 :
          (WithDom (FmpqPolyAtCap st2 aPtr A allocA) dA ⋆ _) m2)
        have h4 := nfp_withDom_atCap_to_at (by fperm h3 :
          (WithDom (FmpqPolyAtCap st2 bPtr B allocB) dB ⋆ _) m2)
        have h5 := nfp_withDom_atCap_mono_sep hStExt2 (by fperm h4 :
          (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m2)
        have h6 := nfp_numFieldPrimAt_repack_minPoly hWf hStExt2 (m := m2) (by fperm h5)
        exact (hQ 0#64 st2 arRet [] m2 (Or.inl rfl) hSt2Wf hStExt2 hArRetWf hArRetExt).2
          rfl (fperm% h6)

/-! ## 3. D5 Factor Decision (`7`: `brep_nfp_d5_decide_factor_wp`) -/

private theorem nfp_decide_early_oom_retire
    {st : PoolState} {ar ar4 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr gPtr qPtr
      gView qView enc ev : BitVec 64}
    {scrCap : Nat} {F : NumFieldRef} {G Qp : FmpqPoly} {dG dQ : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hAr4Wf : ar4.Wf) (hArExt4 : ar.Extends ar4) (hScrCapLt : scrCap < 2 ^ 58)
    (hm4 : (FlintArenaAt arenaPtr ar4 ⋆ nfpOptRegion ev 80 ⋆ nfpOptRegion enc 80 ⋆
      nfpOptRegion qView 24 ⋆ nfpOptRegion gView 24 ⋆
      cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
      NumFieldPrimAt st nfPtr F ⋆
      WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R) m4) :
    ∃ ar8 : ArenaState, ar8.Wf ∧ ar.Extends ar8 ∧
      (QqbarCtxAt qctxPtr st ar8 scrPtr scrCap ⋆ NumFieldPrimAt st nfPtr F ⋆
       WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R) m4 := by
  obtain ⟨ar5, h5W, h5E, h5⟩ := nfp_arena_absorb_optRegion (n := 80) (by decide) hAr4Wf
    (by fperm hm4 : (FlintArenaAt arenaPtr ar4 ⋆ nfpOptRegion ev 80 ⋆ _) m4)
  obtain ⟨ar6, h6W, h6E, h6⟩ := nfp_arena_absorb_optRegion (n := 80) (by decide) h5W
    (by fperm h5 : (FlintArenaAt arenaPtr ar5 ⋆ nfpOptRegion enc 80 ⋆ _) m4)
  obtain ⟨ar7, h7W, h7E, h7⟩ := nfp_arena_absorb_optRegion (n := 24) (by decide) h6W
    (by fperm h6 : (FlintArenaAt arenaPtr ar6 ⋆ nfpOptRegion qView 24 ⋆ _) m4)
  obtain ⟨ar8, h8W, h8E, h8⟩ := nfp_arena_absorb_optRegion (n := 24) (by decide) h7W
    (by fperm h7 : (FlintArenaAt arenaPtr ar7 ⋆ nfpOptRegion gView 24 ⋆ _) m4)
  have hExt08 := ArenaState.Extends.trans hArExt4
    (ArenaState.Extends.trans h5E (ArenaState.Extends.trans h6E (ArenaState.Extends.trans h7E h8E)))
  have hCtx := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := st) (ar := ar8) (m := m4) hScrCapLt (by unfold FlintPolyCtxPtrs; fperm h8)
  exact ⟨ar8, h8W, hExt08, fperm% hCtx⟩

private theorem nfp_arb_pool_unpack {arbPtr poolPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ R) m) :
    (BiPool.At poolPtr st ⋆ (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R)) m := by
  rcases sep_iff.mp hm with ⟨mA, mR, hu, hd, ⟨_, _, _, hA⟩, hR⟩
  have h0 := sep_iff.mpr ⟨mA, mR, hu, hd, hA, hR⟩; fperm h0

private theorem nfp_arb_nf_repack
    {st stCur : PoolState} {ar arCur : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr enc ev : BitVec 64}
    {scrCap allocPz : Nat} {F : NumFieldRef} {Pz : FmpzPoly} {enc0 : AcbVal}
    {dPz : BitVec 64 → Prop} {R1 : Mem 64 → Prop} {mCur : Mem 64}
    (hArWf : arCur.Wf) (hArExt : ar.Extends arCur) (hScrCapLt : scrCap < 2 ^ 58)
    (hExtCur : st.Extends stCur) (hWf : NumFieldPrimWf F) (hPzNe : Pz ≠ [])
    (hPzEv : evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0))
    (hEnc0Con : enc0.contains (F.theta, (0 : CReal)))
    (hEnc0Uniq : ∀ w : CComplex, enc0.contains w → evalZPolyC Pz w = (0, 0) →
      w = (F.theta, (0 : CReal)))
    (hmCur : (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbSlot enc ⋆ AcbSlot ev ⋆
      WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
      cell64 (qctxPtr + 8#64) arbPtr ⋆ cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arCur ⋆
      FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆ R1) mCur) :
    ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ NumFieldPrimAt stCur nfPtr F ⋆ R1) mCur := by
  have hFlat := nfp_arb_pool_unpack (by fperm hmCur :
    (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ _) mCur)
  fsep_apply [* nfp_acbSlot_to_region80] at hFlat
  have hRet1 := arena_absorb_region (by decide : 80 ≤ 2 ^ 64)
    (by fperm hFlat : (FlintArenaAt arenaPtr arCur ⋆ region enc 80 ⋆ _) mCur)
  have hRet2 := arena_absorb_region (by decide : 80 ≤ 2 ^ 64)
    (by fperm hRet1 : (FlintArenaAt arenaPtr _ ⋆ region ev 80 ⋆ _) mCur)
  let arRet := (arCur.retire (inRange enc 80)).retire (inRange ev 80)
  have hArRetWf : arRet.Wf := ArenaState.Wf.retire (ArenaState.Wf.retire hArWf)
  have hArRetExt : ar.Extends arRet := ArenaState.Extends.trans hArExt
    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _))
  have hCtx := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := stCur) (ar := arRet) (m := mCur) hScrCapLt (by unfold FlintPolyCtxPtrs; fperm hRet2)
  have hPzBack := withDom_elim (by fperm hCtx :
    (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mCur)
  fsep_apply [fmpzPolyAtCap_to_at, FmpqPolyAt.mono hExtCur, nfp_acbAt_mono hExtCur] at hPzBack
  have hQqPack : ((FmpzPolyAt stCur (nfPtr + 32#64) Pz ⋆
      AcbAt stCur ((nfPtr + 32#64) + 24#64) enc0) ⋆
      (FmpqPolyAt stCur nfPtr F.minPoly ⋆
       cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ R1)) mCur := by
    have h56 : (nfPtr + 32#64) + 24#64 = nfPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [h56]; fperm hPzBack
  have hQqIso := nfp_sep_lift_l (P' := QqbarIsoAt stCur (nfPtr + 32#64) Pz (F.theta, (0 : CReal)))
    (fun _ h => ⟨enc0, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, h⟩) hQqPack
  have hNfPack : ((FmpqPolyAt stCur nfPtr F.minPoly ⋆
      QqbarIsoAt stCur (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) ⋆
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ R1)) mCur := fperm% hQqIso
  have hNf := nfp_sep_lift_l (P' := NumFieldPrimAt stCur nfPtr F) (fun _ h => ⟨Pz, hWf, h⟩) hNfPack
  exact ⟨arRet, hArRetWf, hArRetExt, fperm% hNf⟩

private theorem nfp_decide_exit_pack
    {st stCur : PoolState} {ar ar4 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr gPtr qPtr
      gView qView enc ev cPtrG hdG cPtrQ hdQ : BitVec 64}
    {scrCap denG allocG denQ allocQ allocPz : Nat}
    {F : NumFieldRef} {G Qp : FmpqPoly} {csG csQ Pz : FmpzPoly} {enc0 : AcbVal}
    {dG dQ dPz : BitVec 64 → Prop} {R : Mem 64 → Prop} {mCur : Mem 64}
    (hAr4Wf : ar4.Wf) (hArExt4 : ar.Extends ar4) (hScrCapLt : scrCap < 2 ^ 58)
    (hExtCur : st.Extends stCur)
    (hDenGPos : 0 < denG) (hCsGNorm : zPolyIsNormal csG)
    (hCsGZero : csG = [] → denG = 1) (hCsGGcd : csG ≠ [] → Nat.gcd (zPolyContent csG) denG = 1)
    (hGeq : G = qPolyOfZPoly csG denG) (hHdGDen : BigInt.Denotes st hdG (denG : Int))
    (hAllocGPos : 0 < allocG) (hAllocGLt : allocG < 2 ^ 58)
    (hDomGEq : ∀ k, dG k ↔ inRange gPtr 32 k ∨ inRange cPtrG (8 * allocG) k)
    (hDisjG : ∀ k, ¬ (inRange gView 24 k ∧ inRange cPtrG (8 * allocG) k))
    (hDenQPos : 0 < denQ) (hCsQNorm : zPolyIsNormal csQ)
    (hCsQZero : csQ = [] → denQ = 1) (hCsQGcd : csQ ≠ [] → Nat.gcd (zPolyContent csQ) denQ = 1)
    (hQeq : Qp = qPolyOfZPoly csQ denQ) (hHdQDen : BigInt.Denotes st hdQ (denQ : Int))
    (hAllocQPos : 0 < allocQ) (hAllocQLt : allocQ < 2 ^ 58)
    (hDomQEq : ∀ k, dQ k ↔ inRange qPtr 32 k ∨ inRange cPtrQ (8 * allocQ) k)
    (hDisjQ : ∀ k, ¬ (inRange qView 24 k ∧ inRange cPtrQ (8 * allocQ) k))
    (hWf : NumFieldPrimWf F) (hPzNe : Pz ≠ [])
    (hPzEv : evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0))
    (hEnc0Con : enc0.contains (F.theta, (0 : CReal)))
    (hEnc0Uniq : ∀ w : CComplex, enc0.contains w → evalZPolyC Pz w = (0, 0) →
      w = (F.theta, (0 : CReal)))
    (hmCur : (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆
      AcbSlot enc ⋆ AcbSlot ev ⋆
      WithDom (FmpzPolyAtCap stCur gView csG allocG)
        (fun k => inRange gView 24 k ∨ inRange cPtrG (8 * allocG) k) ⋆
      WithDom (FmpzPolyAtCap stCur qView csQ allocQ)
        (fun k => inRange qView 24 k ∨ inRange cPtrQ (8 * allocQ) k) ⋆
      WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
      cell64 (qctxPtr + 8#64) arbPtr ⋆
      (cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       FlintArenaAt arenaPtr ar4 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
       cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 gPtr cPtrG ⋆ cell64 (gPtr + 8#64) hdG ⋆
       cell64 (gPtr + 16#64) (BitVec.ofNat 64 csG.length) ⋆
       cell64 (gPtr + 24#64) (BitVec.ofNat 64 allocG) ⋆
       cell64 qPtr cPtrQ ⋆ cell64 (qPtr + 8#64) hdQ ⋆
       cell64 (qPtr + 16#64) (BitVec.ofNat 64 csQ.length) ⋆
       cell64 (qPtr + 24#64) (BitVec.ofNat 64 allocQ) ⋆ R)) mCur) :
    ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ NumFieldPrimAt stCur nfPtr F ⋆
       WithDom (FmpqPolyAt stCur gPtr G) dG ⋆ WithDom (FmpqPolyAt stCur qPtr Qp) dQ ⋆ R) mCur := by
  have hRestG := nfp_restore_num_view_dom hExtCur hDenGPos hCsGNorm hCsGZero hCsGGcd hGeq
    hHdGDen hAllocGPos hAllocGLt hDomGEq hDisjG (m := mCur) (by fperm hmCur)
  have hRestQ := nfp_restore_num_view_dom hExtCur hDenQPos hCsQNorm hCsQZero hCsQGcd hQeq
    hHdQDen hAllocQPos hAllocQLt hDomQEq hDisjQ (m := mCur) (by fperm hRestG)
  have hRet1 := arena_absorb_region (by decide : 24 ≤ 2 ^ 64)
    (by fperm hRestQ : (FlintArenaAt arenaPtr ar4 ⋆ region gView 24 ⋆ _) mCur)
  have hRet2 := arena_absorb_region (by decide : 24 ≤ 2 ^ 64)
    (by fperm hRet1 : (FlintArenaAt arenaPtr _ ⋆ region qView 24 ⋆ _) mCur)
  obtain ⟨arRet, hW, hE, hPack⟩ := nfp_arb_nf_repack
    (qctxPtr := qctxPtr) (nfPtr := nfPtr) (scrPtr := scrPtr) (enc := enc) (ev := ev)
    (ar := ar) (arCur := (ar4.retire (inRange gView 24)).retire (inRange qView 24))
    (mCur := mCur) (ArenaState.Wf.retire (ArenaState.Wf.retire hAr4Wf))
    (ArenaState.Extends.trans hArExt4
      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))
    hScrCapLt hExtCur hWf hPzNe hPzEv hEnc0Con hEnc0Uniq (by fperm hRet2)
  exact ⟨arRet, hW, hE, fperm% hPack⟩

public theorem brep_nfp_d5_decide_factor_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hArbPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hArbNeg : Γ.Has "arb_is_negative" arbIsNegativeFullSpec)
    (hEvalAcb : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, brepNfpD5DecideFactorSpec xs m Q X →
      Func.wp Γ brep_nfp_d5_decide_factor.body xs m Q X := by
  dsimp [brep_nfp_d5_decide_factor]
  rintro ⟨qctxPtr, nfPtr, gPtr, qPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, G, Qp, dG, dQ, R,
     hStWf, hArWf, hScrPos, hScrFit, _hGnorm, _hQnorm, hMulEq, hm, hQ⟩
  obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hFlatQ⟩ := nfp_qqbarCtx_unpack_ptrs
    (by fperm hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  have hFlat0 : (FlintArenaAt arenaPtr ar ⋆
      (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
       BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
       NumFieldPrimAt st nfPtr F ⋆
       WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R)) m := by
    unfold FlintPolyCtxPtrs at hFlatQ; fperm hFlatQ
  let Rbase : Mem 64 → Prop :=
    cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
    cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
    BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
    NumFieldPrimAt st nfPtr F ⋆
    WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R
  have hal24 :
      (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 = 24 := rfl
  have hal80 :
      (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := rfl
  unfold Func.wp brep_nfp_d5_decide_factor_body; fsteps_straight
  apply wp_ld64; · fperm hFlat0
  fsteps_straight; apply wp_ld64; · fperm hFlat0
  fsteps_straight; apply wp_ld64; · fperm hFlat0
  fsteps_straight
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar, Rbase, hArWf, by dsimp only [Rbase]; fperm hFlat0, ?_⟩
  dsimp only; intro gView m1 hAl1; rw [hal24] at hAl1; fsteps_straight
  obtain ⟨ar1, hAr1Wf, hArExt1, hm1⟩ := nfp_alloc_opt_step hArWf (ArenaState.Extends.refl ar) hAl1
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar1, nfpOptRegion gView 24 ⋆ Rbase, hAr1Wf, fperm% hm1, ?_⟩
  dsimp only; intro qView m2 hAl2; rw [hal24] at hAl2; fsteps_straight
  obtain ⟨ar2, hAr2Wf, hArExt2, hm2⟩ := nfp_alloc_opt_step hAr1Wf hArExt1 hAl2
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar2, nfpOptRegion qView 24 ⋆ nfpOptRegion gView 24 ⋆ Rbase, hAr2Wf, fperm% hm2, ?_⟩
  dsimp only; intro enc m3 hAl3; rw [hal80] at hAl3; fsteps_straight
  obtain ⟨ar3, hAr3Wf, hArExt3, hm3⟩ := nfp_alloc_opt_step hAr2Wf hArExt2 hAl3
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar3, nfpOptRegion enc 80 ⋆ nfpOptRegion qView 24 ⋆ nfpOptRegion gView 24 ⋆ Rbase,
    hAr3Wf, fperm% hm3, ?_⟩
  dsimp only; intro ev m4 hAl4; rw [hal80] at hAl4
  obtain ⟨ar4, hAr4Wf, hArExt4, hm4⟩ := nfp_alloc_opt_step hAr3Wf hArExt3 hAl4
  dsimp only [Rbase] at hm4
  have hEarlyOom : Q (3#64, ()) m4 := by
    obtain ⟨ar8, hAr8Wf, hArExt08, h8⟩ := nfp_decide_early_oom_retire
      (gPtr := gPtr) (qPtr := qPtr) (G := G) (Qp := Qp) (dG := dG) (dQ := dQ)
      (gView := gView) (qView := qView) (enc := enc) (ev := ev) (R := R)
      hAr4Wf hArExt4 hScrCapLt (fperm% hm4)
    exact hQ 3#64 st ar8 m4 (Or.inr (Or.inr (Or.inr rfl))) hStWf (PoolState.Extends.refl st)
      hAr8Wf hArExt08 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) h8
  fguard_ok hEarlyOom => hGvNe'
  fguard_ok hEarlyOom => hQvNe'
  fguard_ok hEarlyOom => hEncNe'
  fguard_ok hEarlyOom => hEvNe'
  fsteps_straight
  unfold nfpOptRegion at hm4; simp only [hGvNe', hQvNe', hEncNe', hEvNe', ↓reduceIte] at hm4
  obtain ⟨csG, denG, cPtrG, hdG, hsG, tailG, hDenGPos, hCsGNorm, hCsGZero, hCsGGcd, hGeq,
    hHsGLen, hAllocGLt, hHsGDen, hHdGDen, hDomGEq, hmG⟩ := nfp_unpack_withDom_fmpqAt
    (by fperm hm4 : (WithDom (FmpqPolyAt st gPtr G) dG ⋆ _) m4)
  obtain ⟨csQ, denQ, cPtrQ, hdQ, hsQ, tailQ, hDenQPos, hCsQNorm, hCsQZero, hCsQGcd, hQeq,
    hHsQLen, hAllocQLt, hHsQDen, hHdQDen, hDomQEq, hmQ⟩ := nfp_unpack_withDom_fmpqAt
    (by fperm hmG : (WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ _) m4)
  let allocG := hsG.length + tailG.length
  let allocQ := hsQ.length + tailQ.length
  obtain ⟨Pz, enc0, hWf, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, hmNf⟩ := nfp_numFieldPrimAt_unpack_full
    (by fperm hmQ : (NumFieldPrimAt st nfPtr F ⋆ _) m4)
  obtain ⟨hGne, hQne⟩ := nfp_d5_nonzero_of_mul_eq_minPoly hWf hMulEq
  have hAllocGPos : 0 < allocG := by
    have hcsNe : csG ≠ [] := fun h0 => hGne (by rw [hGeq, h0]; rfl)
    cases h : csG with
    | nil => exact absurd h hcsNe
    | cons _ _ =>
      have hPos : 0 < hsG.length := by rw [hHsGLen, h]; exact Nat.succ_pos _
      exact Nat.lt_of_lt_of_le hPos (Nat.le_add_right _ _)
  have hAllocQPos : 0 < allocQ := by
    have hcsNe : csQ ≠ [] := fun h0 => hQne (by rw [hQeq, h0]; rfl)
    cases h : csQ with
    | nil => exact absurd h hcsNe
    | cons _ _ =>
      have hPos : 0 < hsQ.length := by rw [hHsQLen, h]; exact Nat.succ_pos _
      exact Nat.lt_of_lt_of_le hPos (Nat.le_add_right _ _)
  have hLdCptrG : loadVal m4 i64 gPtr = some cPtrG := loadVal_cell64 (fperm% hmNf)
  obtain ⟨hstG0, hLdLenG, hstG1, hLdAlG, hstG2, hDisjG, hm5⟩ :=
    nfp_borrow_num_view (allocA := allocG)
      hCsGNorm hHsGLen rfl hAllocGLt hHsGDen (by fperm hmNf :
        (region gView 24 ⋆ array64 cPtrG (hsG ++ tailG) ⋆
         cell64 (gPtr + 16#64) (BitVec.ofNat 64 csG.length) ⋆
         cell64 (gPtr + 24#64) (BitVec.ofNat 64 allocG) ⋆ _) m4)
  let m5 := storeMem (storeMem (storeMem m4 i64 gView cPtrG) i64 (gView + 8#64)
    (BitVec.ofNat 64 csG.length)) i64 (gView + 16#64) (BitVec.ofNat 64 allocG)
  have hLdCptrQ : loadVal m5 i64 qPtr = some cPtrQ :=
    loadVal_cell64 (by dsimp only [m5]; fperm hm5)
  obtain ⟨hstQ0, hLdLenQ, hstQ1, hLdAlQ, hstQ2, hDisjQ, hm6⟩ :=
    nfp_borrow_num_view (allocA := allocQ)
      hCsQNorm hHsQLen rfl hAllocQLt hHsQDen (by dsimp only [m5]; fperm hm5 :
        (region qView 24 ⋆ array64 cPtrQ (hsQ ++ tailQ) ⋆
         cell64 (qPtr + 16#64) (BitVec.ofNat 64 csQ.length) ⋆
         cell64 (qPtr + 24#64) (BitVec.ofNat 64 allocQ) ⋆ _) m5)
  let m6 := storeMem (storeMem (storeMem m5 i64 qView cPtrQ) i64 (qView + 8#64)
    (BitVec.ofNat 64 csQ.length)) i64 (qView + 16#64) (BitVec.ofNat 64 allocQ)
  let dVG : BitVec 64 → Prop := fun k => inRange gView 24 k ∨ inRange cPtrG (8 * allocG) k
  let dVQ : BitVec 64 → Prop := fun k => inRange qView 24 k ∨ inRange cPtrQ (8 * allocQ) k
  obtain ⟨allocPz, dPz, hmPzDom⟩ := nfp_fmpzPolyAt_to_withDom_atCap (by
    dsimp only [m6, dVG, dVQ]; fperm hm6 : (FmpzPolyAt st (nfPtr + 32#64) Pz ⋆ _) m6)
  fsep_apply [* nfp_region80_to_acbSlot] at hmPzDom
  refine wp_ld64_eq hLdCptrG ?_; fsteps_straight
  refine wp_st64_var hstG0 ?_; fsteps_straight
  refine wp_ld64_eq hLdLenG ?_; fsteps_straight
  refine wp_st64_var hstG1 ?_; fsteps_straight
  refine wp_ld64_eq hLdAlG ?_; fsteps_straight
  refine wp_st64_var hstG2 ?_; fsteps_straight
  refine wp_ld64_eq hLdCptrQ ?_; fsteps_straight
  refine wp_st64_var hstQ0 ?_; fsteps_straight
  refine wp_ld64_eq hLdLenQ ?_; fsteps_straight
  refine wp_st64_var hstQ1 ?_; fsteps_straight
  refine wp_ld64_eq hLdAlQ ?_; fsteps_straight
  refine wp_st64_var hstQ2 ?_; fsteps_straight
  apply wp_call_of_spec; apply hAcbSet; dsimp only [vals, Arg.val]
  have h56n : nfPtr + 56 = nfPtr + 56#64 := rfl
  refine ⟨st, enc0,
    AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
    FmpqPolyAt st nfPtr F.minPoly ⋆
    cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
    WithDom (FmpzPolyAtCap st gView csG allocG) dVG ⋆
    WithDom (FmpzPolyAtCap st qView csQ allocQ) dVQ ⋆ FlintArenaAt arenaPtr ar4 ⋆
    cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
    cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
    region scrPtr scrCap ⋆
    cell64 gPtr cPtrG ⋆ cell64 (gPtr + 8#64) hdG ⋆
    cell64 (gPtr + 16#64) (BitVec.ofNat 64 csG.length) ⋆
    cell64 (gPtr + 24#64) (BitVec.ofNat 64 allocG) ⋆
    cell64 qPtr cPtrQ ⋆ cell64 (qPtr + 8#64) hdQ ⋆
    cell64 (qPtr + 16#64) (BitVec.ofNat 64 csQ.length) ⋆
    cell64 (qPtr + 24#64) (BitVec.ofNat 64 allocQ) ⋆ R,
    hStWf, by rw [h56n]; fperm hmPzDom, ?_⟩
  dsimp only; intro m7 hm7; rw [h56n] at hm7
  let tailFrame : Mem 64 → Prop :=
    cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar4 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
    cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
    cell64 gPtr cPtrG ⋆ cell64 (gPtr + 8#64) hdG ⋆
    cell64 (gPtr + 16#64) (BitVec.ofNat 64 csG.length) ⋆
    cell64 (gPtr + 24#64) (BitVec.ofNat 64 allocG) ⋆
    cell64 qPtr cPtrQ ⋆ cell64 (qPtr + 8#64) hdQ ⋆
    cell64 (qPtr + 16#64) (BitVec.ofNat 64 csQ.length) ⋆
    cell64 (qPtr + 24#64) (BitVec.ofNat 64 allocQ) ⋆ R
  have hm7Pack : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
      WithDom (FmpzPolyAtCap st gView csG allocG) dVG ⋆
      WithDom (FmpzPolyAtCap st qView csQ allocQ) dVQ ⋆
      WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
      cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame) m7 := by
    have h0 : ((cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap) ⋆
        (AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
         WithDom (FmpzPolyAtCap st gView csG allocG) dVG ⋆
         WithDom (FmpzPolyAtCap st qView csQ allocQ) dVQ ⋆
         WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
         cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame)) m7 := by
      dsimp only [tailFrame]; fperm hm7
    have h1 := nfp_sep_lift_l (P' := ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap)
      (fun _ h => ⟨hScrCapLt, hScrPos, hScrFit, h⟩) h0
    fperm h1
  have hExitPack : ∀ {stCur : PoolState} {mCur : Mem 64}, st.Extends stCur →
      (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbSlot enc ⋆ AcbSlot ev ⋆
       WithDom (FmpzPolyAtCap stCur gView csG allocG) dVG ⋆
       WithDom (FmpzPolyAtCap stCur qView csQ allocQ) dVQ ⋆
       WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
       cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame) mCur →
      ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
        (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ NumFieldPrimAt stCur nfPtr F ⋆
         WithDom (FmpqPolyAt stCur gPtr G) dG ⋆ WithDom (FmpqPolyAt stCur qPtr Qp) dQ ⋆ R) mCur :=
    fun hExtCur hmCur => nfp_decide_exit_pack hAr4Wf hArExt4 hScrCapLt hExtCur
      hDenGPos hCsGNorm hCsGZero hCsGGcd hGeq hHdGDen hAllocGPos hAllocGLt hDomGEq hDisjG
      hDenQPos hCsQNorm hCsQZero hCsQGcd hQeq hHdQDen hAllocQPos hAllocQLt hDomQEq hDisjQ
      hWf hPzNe hPzEv hEnc0Con hEnc0Uniq hmCur
  have hSplitEval := nfp_d5_factor_split_eval hWf hMulEq
  generalize tailFrame = Rtail at hm7Pack hExitPack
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
            (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbAt stCur enc vEnc ⋆ AcbSlot ev ⋆
             WithDom (FmpzPolyAtCap stCur gView csG allocG) dVG ⋆
             WithDom (FmpzPolyAtCap stCur qView csQ allocQ) dVQ ⋆
             WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
             cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail) ml)
        (fun (prec, ()) _ => 2 ^ 63 - prec.toNat)
        (fun _ hJ => by
          fsteps_straight; exact hJ (64#64, ()) m7 ⟨by decide, by decide, st, enc0, hStWf,
            PoolState.Extends.refl st, hEnc0Con, hEnc0Uniq, hm7Pack⟩)
        (fun _ ⟨prec, ⟨⟩⟩ ml ⟨hPrecPos, hPrecLt, stCur, vEnc, hStCurWf, hStExtCur,
          hVEncCon, hVEncUniq, hmL⟩ ih => ?_)
      fguard => _hPrecLeLim _hPrecGtLim
      · fsteps_straight; apply wp_ld64; · fperm hmL
        fsteps_straight
        apply wp_call_of_spec; apply hEvalAcb; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr, scrCap, stCur, csG, allocG, dVG, vEnc,
          WithDom (FmpzPolyAtCap stCur qView csQ allocQ) dVQ ⋆
          WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
          cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail,
          hStCurWf, fperm% hmL, ?_⟩
        dsimp only; intro rcEvG st1 vEvG mEvG _ hSt1Wf hStExtG
        have hStExt1 := PoolState.Extends.trans hStExtCur hStExtG
        constructor
        · intro _ hEvGCon hmEvG; fguard; fsteps_straight
          have hEvGVal : vEvG.1.contains (evalZPolyC csG (F.theta, (0 : CReal))).1 :=
            (hEvGCon (F.theta, (0 : CReal)) hVEncCon).1
          fsep_apply [* nfp_withDom_fmpzAtCap_mono hStExtG] at hmEvG
          have hEvGReads : ArbReads st1 mEvG ev vEvG.1 := nfp_arbReads_of_acbAt_fst
            (fperm% hmEvG : (AcbAt st1 ev vEvG ⋆ _) mEvG)
          have hmEvGPool := nfp_arb_pool_unpack (by fperm hmEvG :
            (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) mEvG)
          have hRetGNe : evalNumFieldElem F G ≠ (0 : CReal) → Q (0#64, ()) mEvG := by
            intro hGneEv
            have hSl := hmEvG; fsep_apply [* nfp_acbAt_to_slot] at hSl
            obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
              hExitPack (mCur := mEvG) hStExt1 (fperm% hSl)
            exact hQ 0#64 st1 arRet mEvG (Or.inl rfl) hSt1Wf hStExt1 hArRetWf hArRetExt
              (fun _ => ⟨hGneEv, hSplitEval.1 hGneEv⟩) (fun h => absurd h (by decide)) hmRet
          apply wp_call_of_spec; apply hArbPos; dsimp only [vals, Arg.val]
          refine ⟨st1, vEvG.1, _, hSt1Wf, hEvGReads, hmEvGPool, ?_⟩
          intro rcPosG hRcPosG _ hPosGSound; fguard => hNz _
          · fsteps_straight
            have h1 : rcPosG = 1#64 := by rcases hRcPosG with rfl | rfl; exact absurd rfl hNz; rfl
            exact hRetGNe (hGeq ▸ nfp_d5_eval_pos_ne_zero hDenGPos (hPosGSound h1 _ hEvGVal))
          · fsteps_straight
            apply wp_call_of_spec; apply hArbNeg; dsimp only [vals, Arg.val]
            refine ⟨st1, vEvG.1, _, hSt1Wf, hEvGReads, hmEvGPool, ?_⟩
            intro rcNegG hRcNegG _ hNegGSound; fguard => hNz _
            · fsteps_straight
              have h1 : rcNegG = 1#64 := by
                rcases hRcNegG with rfl | rfl; exact absurd rfl hNz; rfl
              exact hRetGNe (hGeq ▸ nfp_d5_eval_neg_ne_zero hDenGPos (hNegGSound h1 _ hEvGVal))
            · fsteps_straight
              fsep_apply [nfp_acbAt_to_slot (p := ev)] at hmEvG
              apply wp_ld64; · fperm hmEvG
              fsteps_straight
              apply wp_call_of_spec; apply hEvalAcb; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, scrPtr, scrCap, st1, csQ, allocQ, dVQ, vEnc,
                WithDom (FmpzPolyAtCap st1 gView csG allocG) dVG ⋆
                WithDom (FmpzPolyAtCap st1 (nfPtr + 32#64) Pz allocPz) dPz ⋆
                cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail,
                hSt1Wf, fperm% hmEvG, ?_⟩
              dsimp only; intro rcEvQ st2 vEvQ mEvQ _ hSt2Wf hStExtQ
              have hStExt2 := PoolState.Extends.trans hStExt1 hStExtQ
              constructor
              · intro _ hEvQCon hmEvQ; fguard; fsteps_straight
                have hEvQVal : vEvQ.1.contains (evalZPolyC csQ (F.theta, (0 : CReal))).1 :=
                  (hEvQCon (F.theta, (0 : CReal)) hVEncCon).1
                fsep_apply [* nfp_withDom_fmpzAtCap_mono hStExtQ] at hmEvQ
                have hEvQReads : ArbReads st2 mEvQ ev vEvQ.1 := nfp_arbReads_of_acbAt_fst
                  (fperm% hmEvQ : (AcbAt st2 ev vEvQ ⋆ _) mEvQ)
                have hmEvQPool := nfp_arb_pool_unpack (by fperm hmEvQ :
                  (ArbCtxPtrs arbPtr poolPtr st2 scrPtr scrCap ⋆ _) mEvQ)
                have hRetQNe : evalNumFieldElem F Qp ≠ (0 : CReal) → Q (1#64, ()) mEvQ := by
                  intro hQneEv
                  have hSl := hmEvQ; fsep_apply [* nfp_acbAt_to_slot] at hSl
                  obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                    hExitPack (mCur := mEvQ) hStExt2 (fperm% hSl)
                  exact hQ 1#64 st2 arRet mEvQ (Or.inr (Or.inl rfl)) hSt2Wf hStExt2
                    hArRetWf hArRetExt (fun h => absurd h (by decide))
                    (fun _ => ⟨hQneEv, hSplitEval.2 hQneEv⟩) hmRet
                apply wp_call_of_spec; apply hArbPos; dsimp only [vals, Arg.val]
                refine ⟨st2, vEvQ.1, _, hSt2Wf, hEvQReads, hmEvQPool, ?_⟩
                intro rcPosQ hRcPosQ _ hPosQSound; fguard => hNz _
                · fsteps_straight
                  have h1 : rcPosQ = 1#64 := by
                    rcases hRcPosQ with rfl | rfl; exact absurd rfl hNz; rfl
                  exact hRetQNe (hQeq ▸ nfp_d5_eval_pos_ne_zero hDenQPos (hPosQSound h1 _ hEvQVal))
                · fsteps_straight
                  apply wp_call_of_spec; apply hArbNeg; dsimp only [vals, Arg.val]
                  refine ⟨st2, vEvQ.1, _, hSt2Wf, hEvQReads, hmEvQPool, ?_⟩
                  intro rcNegQ hRcNegQ _ hNegQSound; fguard => hNz _
                  · fsteps_straight
                    have h1 : rcNegQ = 1#64 := by
                      rcases hRcNegQ with rfl | rfl; exact absurd rfl hNz; rfl
                    exact hRetQNe
                      (hQeq ▸ nfp_d5_eval_neg_ne_zero hDenQPos (hNegQSound h1 _ hEvQVal))
                  · fsteps_straight
                    fsep_apply [nfp_acbAt_to_slot (p := ev)] at hmEvQ
                    fguard => _hGtHalf hNotGtHalf
                    · fsteps_straight
                      fsep_apply [nfp_acbAt_to_slot (p := enc)] at hmEvQ
                      obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                        hExitPack (mCur := mEvQ) hStExt2 (fperm% hmEvQ)
                      exact hQ 2#64 st2 arRet mEvQ (Or.inr (Or.inr (Or.inl rfl))) hSt2Wf hStExt2
                        hArRetWf hArRetExt (fun h => absurd h (by decide))
                        (fun h => absurd h (by decide)) hmRet
                    · fsteps_straight
                      have hNotGt' : ¬ (lim' >>> (1 : BitVec 64)).toNat < prec.toNat :=
                        Nat.not_lt_of_ge hNotGtHalf
                      obtain ⟨_, hP2Pos, hP2Lt, hP2Dec⟩ :=
                        nfp_prec_double_bounds hPrecPos hLimHi' hNotGt'
                      apply wp_ld64; · fperm hmEvQ
                      fsteps_straight
                      apply wp_call_of_spec; apply hRefine; dsimp only [vals, Arg.val]
                      refine ⟨poolPtr, scrPtr, scrCap, st2, Pz, allocPz, dPz, vEnc,
                        (F.theta, (0 : CReal)),
                        AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st2 gView csG allocG) dVG ⋆
                        WithDom (FmpzPolyAtCap st2 qView csQ allocQ) dVQ ⋆
                        cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail,
                        hSt2Wf, hPzNe, hPzEv, hVEncCon, hVEncUniq, fperm% hmEvQ, ?_⟩
                      dsimp only; intro rcRef st3 vEnc' mRef _ hSt3Wf hStExt23
                      have hStExt3 := PoolState.Extends.trans hStExt2 hStExt23
                      constructor
                      · intro _ hVEnc'Con hVEnc'Uniq hmRef; fguard; fsteps_straight
                        fsep_apply [* nfp_withDom_fmpzAtCap_mono hStExt23] at hmRef
                        exact ih (prec <<< (1 : BitVec 64), ()) mRef hP2Dec
                          ⟨hP2Pos, hP2Lt, st3, vEnc', hSt3Wf, hStExt3, hVEnc'Con, hVEnc'Uniq,
                           fperm% hmRef⟩
                      · intro _ hmRef; fguard; fsteps_straight
                        fsep_apply [* nfp_withDom_fmpzAtCap_mono hStExt23] at hmRef
                        obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                          hExitPack (mCur := mRef) hStExt3 (fperm% hmRef)
                        exact hQ 3#64 st3 arRet mRef (Or.inr (Or.inr (Or.inr rfl))) hSt3Wf hStExt3
                          hArRetWf hArRetExt (fun h => absurd h (by decide))
                          (fun h => absurd h (by decide)) hmRet
              · intro _ hmEvQ; fguard; fsteps_straight
                fsep_apply [* nfp_withDom_fmpzAtCap_mono hStExtQ, nfp_acbAt_to_slot (p := enc)] at
                  hmEvQ
                obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                  hExitPack (mCur := mEvQ) hStExt2 (fperm% hmEvQ)
                exact hQ 3#64 st2 arRet mEvQ (Or.inr (Or.inr (Or.inr rfl))) hSt2Wf hStExt2
                  hArRetWf hArRetExt (fun h => absurd h (by decide))
                  (fun h => absurd h (by decide)) hmRet
        · intro _ hmEvG; fguard; fsteps_straight
          fsep_apply [* nfp_withDom_fmpzAtCap_mono hStExtG, nfp_acbAt_to_slot (p := enc)] at hmEvG
          obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
            hExitPack (mCur := mEvG) hStExt1 (fperm% hmEvG)
          exact hQ 3#64 st1 arRet mEvG (Or.inr (Or.inr (Or.inr rfl))) hSt1Wf hStExt1
            hArRetWf hArRetExt (fun h => absurd h (by decide))
            (fun h => absurd h (by decide)) hmRet
      · fsteps_straight
        have hSl := hmL; fsep_apply [nfp_acbAt_to_slot (p := enc)] at hSl
        obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
          hExitPack (mCur := ml) hStExtCur (fperm% hSl)
        exact hQ 2#64 stCur arRet ml (Or.inr (Or.inr (Or.inl rfl))) hStCurWf hStExtCur
          hArRetWf hArRetExt (fun h => absurd h (by decide))
          (fun h => absurd h (by decide)) hmRet
    · fguard => _ hLe
      · fsteps_straight; exact hJLim2 0x4000000000000000#64 ⟨by decide, by decide⟩
      · fsteps_straight; exact hJLim2 lim ⟨hLimLo, hLe⟩
  · fguard => _ hGe
    · fsteps_straight; exact hJLim 64#64 (by decide)
    · fsteps_straight; exact hJLim maxPrec hGe

/-! ## 4. Certified Adaptive Sign Evaluator (`8`: `brep_nfp_eval_sgn_wp`) -/

private theorem nfp_eval_sgn_early_oom_retire
    {st : PoolState} {ar ar3 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr sgnPtr aPtr
      numView enc ev oldSgn : BitVec 64}
    {scrCap : Nat} {F : NumFieldRef} {A : FmpqPoly} {dA : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAr3Wf : ar3.Wf) (hArExt3 : ar.Extends ar3) (hScrCapLt : scrCap < 2 ^ 58)
    (hm3 : (FlintArenaAt arenaPtr ar3 ⋆ nfpOptRegion ev 80 ⋆ nfpOptRegion enc 80 ⋆
      nfpOptRegion numView 24 ⋆
      cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
      NumFieldPrimAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
      WithDom (FmpqPolyAt st aPtr A) dA ⋆ R) m3) :
    ∃ ar6 : ArenaState, ar6.Wf ∧ ar.Extends ar6 ∧
      (QqbarCtxAt qctxPtr st ar6 scrPtr scrCap ⋆ NumFieldPrimAt st nfPtr F ⋆
       cell64 sgnPtr oldSgn ⋆ FmpqPolyAt st aPtr A ⋆ R) m3 := by
  obtain ⟨ar4, h4W, h4E, h4⟩ := nfp_arena_absorb_optRegion (n := 80) (by decide) hAr3Wf
    (by fperm hm3 : (FlintArenaAt arenaPtr ar3 ⋆ nfpOptRegion ev 80 ⋆ _) m3)
  obtain ⟨ar5, h5W, h5E, h5⟩ := nfp_arena_absorb_optRegion (n := 80) (by decide) h4W
    (by fperm h4 : (FlintArenaAt arenaPtr ar4 ⋆ nfpOptRegion enc 80 ⋆ _) m3)
  obtain ⟨ar6, h6W, h6E, h6⟩ := nfp_arena_absorb_optRegion (n := 24) (by decide) h5W
    (by fperm h5 : (FlintArenaAt arenaPtr ar5 ⋆ nfpOptRegion numView 24 ⋆ _) m3)
  have hExt06 := ArenaState.Extends.trans hArExt3
    (ArenaState.Extends.trans h4E (ArenaState.Extends.trans h5E h6E))
  have hCtx := nfp_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := st) (ar := ar6) (m := m3) hScrCapLt
    (by unfold FlintPolyCtxPtrs; fperm h6)
  have hA := withDom_elim (by fperm hCtx : (WithDom (FmpqPolyAt st aPtr A) dA ⋆ _) m3)
  exact ⟨ar6, h6W, hExt06, fperm% hA⟩

private theorem nfp_eval_sgn_exit_pack
    {st stCur : PoolState} {ar ar3 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr sgnPtr aPtr
      numView enc ev cPtr hd sgnVal : BitVec 64}
    {scrCap den allocA allocPz : Nat} {F : NumFieldRef} {A : FmpqPoly} {cs Pz : FmpzPoly}
    {enc0 : AcbVal} {dA dPz : BitVec 64 → Prop} {R : Mem 64 → Prop} {mCur : Mem 64}
    (hAr3Wf : ar3.Wf) (hArExt3 : ar.Extends ar3) (hScrCapLt : scrCap < 2 ^ 58)
    (hExtCur : st.Extends stCur) (hDenPos : 0 < den) (hCsNorm : zPolyIsNormal cs)
    (hCsZero : cs = [] → den = 1) (hCsGcd : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1)
    (hAeq : A = qPolyOfZPoly cs den) (hHdDen : BigInt.Denotes st hd (den : Int))
    (hAllocPos : 0 < allocA) (hAllocLt : allocA < 2 ^ 58)
    (hDomEq : ∀ k, dA k ↔ inRange aPtr 32 k ∨ inRange cPtr (8 * allocA) k)
    (hDisjNv : ∀ k, ¬ (inRange numView 24 k ∧ inRange cPtr (8 * allocA) k))
    (hWf : NumFieldPrimWf F) (hPzNe : Pz ≠ [])
    (hPzEv : evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0))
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
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ NumFieldPrimAt stCur nfPtr F ⋆
       cell64 sgnPtr sgnVal ⋆ FmpqPolyAt stCur aPtr A ⋆ R) mCur := by
  have hRestA := nfp_restore_num_view_dom hExtCur hDenPos hCsNorm hCsZero hCsGcd hAeq
    hHdDen hAllocPos hAllocLt hDomEq hDisjNv (m := mCur) (by fperm hmCur)
  have hRet1 := arena_absorb_region (by decide : 24 ≤ 2 ^ 64)
    (by fperm hRestA : (FlintArenaAt arenaPtr ar3 ⋆ region numView 24 ⋆ _) mCur)
  obtain ⟨arRet, hW, hE, hPack⟩ := nfp_arb_nf_repack
    (qctxPtr := qctxPtr) (nfPtr := nfPtr) (scrPtr := scrPtr) (enc := enc) (ev := ev)
    (ar := ar) (arCur := ar3.retire (inRange numView 24)) (mCur := mCur)
    (ArenaState.Wf.retire hAr3Wf)
    (ArenaState.Extends.trans hArExt3 (ArenaState.Extends.retire _ _))
    hScrCapLt hExtCur hWf hPzNe hPzEv hEnc0Con hEnc0Uniq (by fperm hRet1)
  have hA := withDom_elim (by fperm hPack : (WithDom (FmpqPolyAt stCur aPtr A) dA ⋆ _) mCur)
  exact ⟨arRet, hW, hE, fperm% hA⟩

private theorem nfp_sgn_store_slots {st1 : PoolState} {enc ev sgnPtr oldSgn : BitVec 64}
    {vEnc vEv : AcbVal} {R1 : Mem 64 → Prop} {mEv : Mem 64} (v32 : BitVec 32)
    (hm : (AcbAt st1 enc vEnc ⋆ AcbAt st1 ev vEv ⋆ cell64 sgnPtr oldSgn ⋆ R1) mEv) :
    storeOk mEv i64 sgnPtr ∧
    (AcbSlot enc ⋆ AcbSlot ev ⋆ cell64 sgnPtr (BitVec.signExtend 64 v32) ⋆ R1)
      (storeMem mEv i64 sgnPtr (BitVec.signExtend 64 v32)) := by
  obtain ⟨hst, hmSgn⟩ := store_cell64 (BitVec.signExtend 64 v32)
    (by fperm hm : (cell64 sgnPtr oldSgn ⋆ _) mEv)
  fsep_apply [* nfp_acbAt_to_slot] at hmSgn
  exact ⟨hst, fperm% hmSgn⟩

public theorem brep_nfp_eval_sgn_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hArbPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hArbNeg : Γ.Has "arb_is_negative" arbIsNegativeFullSpec)
    (hEvalAcb : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, brepNfpEvalSgnSpec xs m Q X → Func.wp Γ brep_nfp_eval_sgn.body xs m Q X := by
  dsimp [brep_nfp_eval_sgn]
  rintro ⟨qctxPtr, nfPtr, sgnPtr, aPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, A, oldSgn, R, hStWf, hArWf, hScrPos, hScrFit, _hAnorm, hm, hQ⟩
  obtain ⟨dA, hmADom⟩ := withDom_intro (by fperm hm : (FmpqPolyAt st aPtr A ⋆ _) m)
  obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hFlatQ⟩ := nfp_qqbarCtx_unpack_ptrs
    (by fperm hmADom : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  have hFlat0 : (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆
      NumFieldPrimAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
      WithDom (FmpqPolyAt st aPtr A) dA ⋆ R) m := by unfold FlintPolyCtxPtrs at hFlatQ; fperm hFlatQ
  obtain ⟨cs, den, cPtr, hd, hs, tail, hDenPos, hCsNorm, hCsZero, hCsGcd, hAeq,
    hHsLen, hAllocLt, hHsDen, hHdDen, hDomEq, hFlat1⟩ := nfp_unpack_withDom_fmpqAt
    (by fperm hFlat0 : (WithDom (FmpqPolyAt st aPtr A) dA ⋆ _) m)
  have hCsLenNat : (BitVec.ofNat 64 cs.length).toNat = cs.length :=
    bv_ofNat_toNat_lt (Nat.lt_trans
      (Nat.lt_of_le_of_lt (hHsLen ▸ Nat.le_add_right hs.length tail.length) hAllocLt) (by decide))
  unfold Func.wp brep_nfp_eval_sgn_body; fsteps_straight
  apply wp_ld64; · fperm hFlat1
  fguard => hLen0 hLenNz
  · fsteps_straight
    have hCsNil : cs = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hLen0; rw [hCsLenNat] at this; exact this)
    have hAnil : A = [] := by rw [hAeq, hCsNil]; rfl
    obtain ⟨hstSgn, hmSgn⟩ := store_cell64 0#64 (by fperm hm : (cell64 sgnPtr oldSgn ⋆ _) m)
    refine wp_st64_var hstSgn ?_; fsteps_straight
    exact hQ 1#64 0#64 st ar _ (Or.inr (Or.inl rfl)) hStWf (PoolState.Extends.refl st)
      hArWf (ArenaState.Extends.refl ar) (fun _ => nf_sgn_tri_zero (by rw [hAnil]; rfl))
      (fperm% hmSgn)
  · fsteps_straight
    have hCsPos : 0 < cs.length := Nat.pos_of_ne_zero fun h0 => hLenNz (by simp [h0])
    apply wp_ld64; · fperm hFlat1
    fsteps_straight; apply wp_ld64; · fperm hFlat1
    fguard => hLen1 _hLenNe1
    · fsteps_straight
      have hCsLen1 : cs.length = 1 := by
        have := congrArg BitVec.toNat hLen1; rw [hCsLenNat] at this; exact this
      rcases cs with _ | ⟨c0, _ | _⟩
      · simp at hCsLen1
      · rcases hs with _ | ⟨h0, _ | _⟩
        · simp at hHsLen
        · have hc0Ne : c0 ≠ 0 := by
            intro hc; subst hc; simp [zPolyIsNormal, zPolyNormalise] at hCsNorm
          have hh0Den : BigInt.Denotes st h0 c0 := hHsDen.1
          have hLdC0 : loadVal m i64 (cPtr + 0#64 * 8) = some h0 := by
            rw [show cPtr + 0#64 * 8 = cPtr by simp]
            have hF := hFlat1; simp only [List.cons_append, List.nil_append, array64] at hF
            exact loadVal_cell64 (fperm% hF)
          apply wp_ld64; · fperm hFlat1
          fsteps_straight; refine wp_ld64_eq hLdC0 ?_; fsteps_straight
          have hSgnC0 := nf_sgn_const_of_int (F := F) hDenPos hc0Ne
          refine wp_join_state_pure (α := BitVec 32) (fun v => (v, ()))
            (fun v => (c0 < 0 → v = -(1 : BitVec 32)) ∧ (¬ c0 < 0 → v = (1 : BitVec 32)))
            (fun _ v hv => ?_) (fun _ hJ => ?_)
          · by_cases hcNeg : c0 < 0
            · have hvEq := hv.1 hcNeg; subst hvEq; fsteps_straight
              have hSext : BitVec.signExtend 64 (-(1 : BitVec 32)) = BitVec.ofInt 64 (-1) := by
                decide
              obtain ⟨hstSgn, hmSgn⟩ := store_cell64 (BitVec.signExtend 64 (-(1 : BitVec 32)))
                (by fperm hm : (cell64 sgnPtr oldSgn ⋆ _) m)
              rw [hSext] at hmSgn
              refine wp_st64_var hstSgn ?_; fsteps_straight; rw [hSext]
              exact hQ 1#64 (BitVec.ofInt 64 (-1)) st ar _ (Or.inr (Or.inl rfl))
                hStWf (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
                (fun _ => nf_sgn_tri_neg (hAeq ▸ hSgnC0.1 hcNeg)) (fperm% hmSgn)
            · have hvEq := hv.2 hcNeg; subst hvEq; fsteps_straight
              have hSext : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
              obtain ⟨hstSgn, hmSgn⟩ := store_cell64 (BitVec.signExtend 64 (1 : BitVec 32))
                (by fperm hm : (cell64 sgnPtr oldSgn ⋆ _) m)
              rw [hSext] at hmSgn
              refine wp_st64_var hstSgn ?_; fsteps_straight
              exact hQ 1#64 1#64 st ar _ (Or.inr (Or.inl rfl))
                hStWf (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
                (fun _ => nf_sgn_tri_pos (hAeq ▸ hSgnC0.2 hcNeg)) (fperm% hmSgn)
          · apply wp_call_of_spec; apply hIsNeg; dsimp only [vals, Arg.val]
            refine ⟨st, c0, _, hStWf, hh0Den, fperm% hFlat1, ?_⟩
            by_cases hcNeg : c0 < 0
            · simp only [hcNeg, ↓reduceIte]; fguard; fsteps_straight
              exact hJ (-(1 : BitVec 32)) ⟨fun _ => rfl, fun h => absurd hcNeg h⟩
            · simp only [hcNeg, ↓reduceIte]; fguard; fsteps_straight
              exact hJ (1 : BitVec 32) ⟨fun h => absurd h hcNeg, fun _ => rfl⟩
        · simp at hHsLen
      · simp at hCsLen1
    · fsteps_straight
      let Rbase : Mem 64 → Prop :=
        cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
        cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
        NumFieldPrimAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
        WithDom (FmpqPolyAt st aPtr A) dA ⋆ R
      have hal24 :
          (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
          24 := rfl
      have hal80 :
          (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 =
          80 := rfl
      apply wp_ld64; · fperm hFlat0
      fsteps_straight
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar, Rbase, hArWf, by dsimp only [Rbase]; fperm hFlat0, ?_⟩
      dsimp only; intro numView m1 hAl1; rw [hal24] at hAl1; fsteps_straight
      obtain ⟨ar1, hAr1Wf, hArExt1, hm1⟩ :=
        nfp_alloc_opt_step hArWf (ArenaState.Extends.refl ar) hAl1
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar1, nfpOptRegion numView 24 ⋆ Rbase, hAr1Wf, fperm% hm1, ?_⟩
      dsimp only; intro enc m2 hAl2; rw [hal80] at hAl2; fsteps_straight
      obtain ⟨ar2, hAr2Wf, hArExt2, hm2⟩ := nfp_alloc_opt_step hAr1Wf hArExt1 hAl2
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar2, nfpOptRegion enc 80 ⋆ nfpOptRegion numView 24 ⋆ Rbase, hAr2Wf, fperm% hm2, ?_⟩
      dsimp only; intro ev m3 hAl3; rw [hal80] at hAl3
      obtain ⟨ar3, hAr3Wf, hArExt3, hm3⟩ := nfp_alloc_opt_step hAr2Wf hArExt2 hAl3
      dsimp only [Rbase] at hm3
      have hEarlyOom : Q (0#64, ()) m3 := by
        obtain ⟨ar6, hAr6Wf, hArExt06, h6⟩ := nfp_eval_sgn_early_oom_retire
          (numView := numView) (enc := enc) (ev := ev) (R := R)
          hAr3Wf hArExt3 hScrCapLt (fperm% hm3)
        exact hQ 0#64 oldSgn st ar6 m3 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
          hAr6Wf hArExt06 (fun h => absurd h (by decide)) h6
      fguard_ok hEarlyOom => hNvNe'
      fguard_ok hEarlyOom => hEncNe'
      fguard_ok hEarlyOom => hEvNe'
      fsteps_straight
      unfold nfpOptRegion at hm3; simp only [hNvNe', hEncNe', hEvNe', ↓reduceIte] at hm3
      obtain ⟨cs2, den2, cPtr2, hd2, hs2, tail2, hDen2Pos, hCs2Norm, hCs2Zero, hCs2Gcd, hA2eq,
        hHs2Len, hAlloc2Lt, hHs2Den, hHd2Den, hDom2Eq, hm3A⟩ := nfp_unpack_withDom_fmpqAt
        (by fperm hm3 : (WithDom (FmpqPolyAt st aPtr A) dA ⋆ _) m3)
      have hCs2Eq : cs = cs2 ∧ den = den2 := fmpq_poly_canon_unique hDenPos hDen2Pos
        hCsNorm hCs2Norm hCsZero hCs2Zero hCsGcd hCs2Gcd (hAeq.symm.trans hA2eq)
      rcases hCs2Eq with ⟨rfl, rfl⟩
      let allocA2 := hs2.length + tail2.length
      have hAlloc2Pos : 0 < allocA2 :=
        Nat.lt_of_lt_of_le (hHs2Len.symm ▸ hCsPos) (Nat.le_add_right _ _)
      have hLdCptr3 : loadVal m3 i64 aPtr = some cPtr2 := loadVal_cell64 (fperm% hm3A)
      obtain ⟨hstNv0, _, hstNv1, hLdAlloc3, hstNv2, hDisjNv, hm4⟩ := nfp_borrow_num_view
        (allocA := allocA2) hCsNorm hHs2Len rfl hAlloc2Lt hHs2Den (by fperm hm3A :
          (region numView 24 ⋆ array64 cPtr2 (hs2 ++ tail2) ⋆
           cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
           cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA2) ⋆ _) m3)
      let dView : BitVec 64 → Prop := fun k => inRange numView 24 k ∨ inRange cPtr2 (8 * allocA2) k
      let m4 : Mem 64 := storeMem (storeMem (storeMem m3 i64 numView cPtr2) i64 (numView + 8#64)
        (BitVec.ofNat 64 cs.length)) i64 (numView + 16#64) (BitVec.ofNat 64 allocA2)
      obtain ⟨Pz, enc0, hWf, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, hmPz0⟩ :=
        nfp_numFieldPrimAt_unpack_full (by dsimp only [m4, dView]; fperm hm4 :
          (NumFieldPrimAt st nfPtr F ⋆ _) m4)
      obtain ⟨allocPz, dPz, hmPzDom⟩ := nfp_fmpzPolyAt_to_withDom_atCap
        (by fperm hmPz0 : (FmpzPolyAt st (nfPtr + 32#64) Pz ⋆ _) m4)
      fsep_apply [* nfp_region80_to_acbSlot] at hmPzDom
      refine wp_ld64_eq hLdCptr3 ?_; fsteps_straight
      refine wp_st64_var hstNv0 ?_; fsteps_straight
      refine wp_st64_var hstNv1 ?_; fsteps_straight
      refine wp_ld64_eq hLdAlloc3 ?_; fsteps_straight
      refine wp_st64_var hstNv2 ?_; fsteps_straight
      apply wp_call_of_spec; apply hAcbSet; dsimp only [vals, Arg.val]
      have h56n : nfPtr + 56 = nfPtr + 56#64 := rfl
      refine ⟨st, enc0,
        AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
        FmpqPolyAt st nfPtr F.minPoly ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
        WithDom (FmpzPolyAtCap st numView cs allocA2) dView ⋆ FlintArenaAt arenaPtr ar3 ⋆
        cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
        cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
        region scrPtr scrCap ⋆ cell64 sgnPtr oldSgn ⋆ cell64 aPtr cPtr2 ⋆
        cell64 (aPtr + 8#64) hd2 ⋆ cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA2) ⋆ R,
        hStWf, by rw [h56n]; fperm hmPzDom, ?_⟩
      dsimp only; intro m5 hm5; rw [h56n] at hm5
      let tailFrame : Mem 64 → Prop :=
        cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        FlintArenaAt arenaPtr ar3 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
        cell64 (nfPtr + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
        cell64 aPtr cPtr2 ⋆ cell64 (aPtr + 8#64) hd2 ⋆
        cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA2) ⋆ R
      have hm5Pack : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
          WithDom (FmpzPolyAtCap st numView cs allocA2) dView ⋆
          WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
          cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame) m5 := by
        have h0 : ((cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
            cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
            BiPool.At poolPtr st ⋆ region scrPtr scrCap) ⋆
            (AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
             WithDom (FmpzPolyAtCap st numView cs allocA2) dView ⋆
             WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
             cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame)) m5 := by
          dsimp only [tailFrame]; fperm hm5
        have h1 := nfp_sep_lift_l (P' := ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap)
          (fun _ h => ⟨hScrCapLt, hScrPos, hScrFit, h⟩) h0
        fperm h1
      have hExitPack : ∀ {stCur : PoolState} {sgnVal : BitVec 64} {mCur : Mem 64},
          st.Extends stCur →
          (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbSlot enc ⋆ AcbSlot ev ⋆
           WithDom (FmpzPolyAtCap stCur numView cs allocA2) dView ⋆
           WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
           cell64 sgnPtr sgnVal ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame) mCur →
          ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
            (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ NumFieldPrimAt stCur nfPtr F ⋆
             cell64 sgnPtr sgnVal ⋆ FmpqPolyAt stCur aPtr A ⋆ R) mCur :=
        fun hExtCur hmCur => nfp_eval_sgn_exit_pack hAr3Wf hArExt3 hScrCapLt hExtCur hDenPos
          hCsNorm hCsZero hCsGcd hAeq hHd2Den hAlloc2Pos hAlloc2Lt hDom2Eq hDisjNv hWf
          hPzNe hPzEv hEnc0Con hEnc0Uniq hmCur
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
                 AcbSlot ev ⋆ WithDom (FmpzPolyAtCap stCur numView cs allocA2) dView ⋆
                 WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
                 cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail) ml)
            (fun (prec, ()) _ => 2 ^ 63 - prec.toNat)
            (fun _ hJ => by
              fsteps_straight; exact hJ (64#64, ()) m5 ⟨by decide, by decide, st, enc0, hStWf,
                PoolState.Extends.refl st, hEnc0Con, hEnc0Uniq, hm5Pack⟩)
            (fun _ ⟨prec, ⟨⟩⟩ ml ⟨hPrecPos, hPrecLt, stCur, vEnc, hStCurWf, hStExtCur,
              hVEncCon, hVEncUniq, hmL⟩ ih => ?_)
          fguard => _hPrecLeLim _hPrecGtLim
          · fsteps_straight; apply wp_ld64; · fperm hmL
            fsteps_straight
            apply wp_call_of_spec; apply hEvalAcb; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, scrPtr, scrCap, stCur, cs, allocA2, dView, vEnc,
              WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
              cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail,
              hStCurWf, fperm% hmL, ?_⟩
            dsimp only; intro rcEv st1 vEv mEv _ hSt1Wf hStExtStep
            have hStExt1 := PoolState.Extends.trans hStExtCur hStExtStep
            constructor
            · intro _ hEvCon hmEv; fguard; fsteps_straight
              have hEvVal : vEv.1.contains (evalZPolyC cs (F.theta, (0 : CReal))).1 :=
                (hEvCon (F.theta, (0 : CReal)) hVEncCon).1
              fsep_apply [nfp_withDom_fmpzAtCap_mono hStExtStep] at hmEv
              have hEvReads : ArbReads st1 mEv ev vEv.1 := nfp_arbReads_of_acbAt_fst
                (fperm% hmEv : (AcbAt st1 ev vEv ⋆ _) mEv)
              have hmEvPool := nfp_arb_pool_unpack (by fperm hmEv :
                (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) mEv)
              apply wp_call_of_spec; apply hArbPos; dsimp only [vals, Arg.val]
              refine ⟨st1, vEv.1, _, hSt1Wf, hEvReads, hmEvPool, ?_⟩
              intro rcPos hRcPos _ hPosSound; fguard => hRcPosNz _hRcPos0
              · fsteps_straight
                have hRcPos1 : rcPos = 1#64 := by
                  rcases hRcPos with rfl | rfl; exact absurd rfl hRcPosNz; rfl
                have hElemPos : (0 : CReal) < evalNumFieldElem F A :=
                  hAeq ▸ nf_sgn_of_pos_num hDenPos (hPosSound hRcPos1 _ hEvVal)
                obtain ⟨hstSgn, hSl⟩ := nfp_sgn_store_slots (1 : BitVec 32)
                  (by fperm hmEv :
                    (AcbAt st1 enc vEnc ⋆ AcbAt st1 ev vEv ⋆ cell64 sgnPtr oldSgn ⋆ _) mEv)
                have hSext1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
                refine wp_st64_var hstSgn ?_; fsteps_straight
                rw [hSext1] at hSl
                obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                  hExitPack (sgnVal := 1#64) (mCur := storeMem mEv i64 sgnPtr 1#64)
                    hStExt1 (fperm% hSl)
                exact hQ 1#64 1#64 st1 arRet _ (Or.inr (Or.inl rfl)) hSt1Wf hStExt1
                  hArRetWf hArRetExt (fun _ => nf_sgn_tri_pos hElemPos) hmRet
              · fsteps_straight
                apply wp_call_of_spec; apply hArbNeg; dsimp only [vals, Arg.val]
                refine ⟨st1, vEv.1, _, hSt1Wf, hEvReads, hmEvPool, ?_⟩
                intro rcNeg hRcNeg _ hNegSound; fguard => hRcNegNz _hRcNeg0
                · fsteps_straight
                  have hRcNeg1 : rcNeg = 1#64 := by
                    rcases hRcNeg with rfl | rfl; exact absurd rfl hRcNegNz; rfl
                  have hElemNeg : evalNumFieldElem F A < (0 : CReal) :=
                    hAeq ▸ nf_sgn_of_neg_num hDenPos (hNegSound hRcNeg1 _ hEvVal)
                  obtain ⟨hstSgn, hSl⟩ := nfp_sgn_store_slots (-(1 : BitVec 32))
                    (by fperm hmEv :
                      (AcbAt st1 enc vEnc ⋆ AcbAt st1 ev vEv ⋆ cell64 sgnPtr oldSgn ⋆ _) mEv)
                  have hSextM1 : BitVec.signExtend 64 (-(1 : BitVec 32)) =
                      BitVec.ofInt 64 (-1) := by decide
                  refine wp_st64_var hstSgn ?_; fsteps_straight
                  rw [hSextM1] at hSl
                  obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                    hExitPack (sgnVal := BitVec.ofInt 64 (-1))
                      (mCur := storeMem mEv i64 sgnPtr (BitVec.ofInt 64 (-1)))
                      hStExt1 (fperm% hSl)
                  exact hQ 1#64 (BitVec.ofInt 64 (-1)) st1 arRet _ (Or.inr (Or.inl rfl))
                    hSt1Wf hStExt1 hArRetWf hArRetExt (fun _ => nf_sgn_tri_neg hElemNeg) hmRet
                · fsteps_straight
                  fsep_apply [nfp_acbAt_to_slot (p := ev)] at hmEv
                  fguard => _hGtHalf hNotGtHalf
                  · fsteps_straight
                    fsep_apply [nfp_acbAt_to_slot (p := enc)] at hmEv
                    obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                      hExitPack (sgnVal := oldSgn) (mCur := mEv) hStExt1 (fperm% hmEv)
                    exact hQ 2#64 oldSgn st1 arRet mEv (Or.inr (Or.inr rfl)) hSt1Wf hStExt1
                      hArRetWf hArRetExt (fun h => absurd h (by decide)) hmRet
                  · fsteps_straight
                    have hNotGt' : ¬ (lim' >>> (1 : BitVec 64)).toNat < prec.toNat :=
                      Nat.not_lt_of_ge hNotGtHalf
                    obtain ⟨_, hP2Pos, hP2Lt, hP2Dec⟩ :=
                      nfp_prec_double_bounds hPrecPos hLimHi' hNotGt'
                    apply wp_ld64; · fperm hmEv
                    fsteps_straight
                    apply wp_call_of_spec; apply hRefine; dsimp only [vals, Arg.val]
                    refine ⟨poolPtr, scrPtr, scrCap, st1, Pz, allocPz, dPz, vEnc,
                      (F.theta, (0 : CReal)),
                      AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st1 numView cs allocA2) dView ⋆
                      cell64 sgnPtr oldSgn ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail,
                      hSt1Wf, hPzNe, hPzEv, hVEncCon, hVEncUniq, fperm% hmEv, ?_⟩
                    dsimp only; intro rcRef st2 vEnc' mRef _ hSt2Wf hStExt12
                    have hStExt2 := PoolState.Extends.trans hStExt1 hStExt12
                    constructor
                    · intro _ hVEnc'Con hVEnc'Uniq hmRef; fguard; fsteps_straight
                      fsep_apply [nfp_withDom_fmpzAtCap_mono hStExt12] at hmRef
                      exact ih (prec <<< (1 : BitVec 64), ()) mRef hP2Dec
                        ⟨hP2Pos, hP2Lt, st2, vEnc', hSt2Wf, hStExt2, hVEnc'Con, hVEnc'Uniq,
                         fperm% hmRef⟩
                    · intro _ hmRef; fguard; fsteps_straight
                      fsep_apply [nfp_withDom_fmpzAtCap_mono hStExt12] at hmRef
                      obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                        hExitPack (sgnVal := oldSgn) (mCur := mRef) hStExt2 (fperm% hmRef)
                      exact hQ 0#64 oldSgn st2 arRet mRef (Or.inl rfl) hSt2Wf hStExt2
                        hArRetWf hArRetExt (fun h => absurd h (by decide)) hmRet
            · intro _ hmEv; fguard; fsteps_straight
              fsep_apply [nfp_withDom_fmpzAtCap_mono hStExtStep, nfp_acbAt_to_slot (p := enc)] at
                hmEv
              obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                hExitPack (sgnVal := oldSgn) (mCur := mEv) hStExt1 (fperm% hmEv)
              exact hQ 0#64 oldSgn st1 arRet mEv (Or.inl rfl) hSt1Wf hStExt1
                hArRetWf hArRetExt (fun h => absurd h (by decide)) hmRet
          · fsteps_straight
            have hmEncSl := hmL; fsep_apply [nfp_acbAt_to_slot (p := enc)] at hmEncSl
            obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
              hExitPack (sgnVal := oldSgn) (mCur := ml) hStExtCur (fperm% hmEncSl)
            exact hQ 2#64 oldSgn stCur arRet ml (Or.inr (Or.inr rfl)) hStCurWf hStExtCur
              hArRetWf hArRetExt (fun h => absurd h (by decide)) hmRet
        · fguard => _ hLe
          · fsteps_straight; exact hJLim2 0x4000000000000000#64 ⟨by decide, by decide⟩
          · fsteps_straight; exact hJLim2 lim ⟨hLimLo, hLe⟩
      · fguard => _ hGe
        · fsteps_straight; exact hJLim 64#64 (by decide)
        · fsteps_straight; exact hJLim maxPrec hGe

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 nfp_at_to_withDom_atCap
#assert_std3 nfp_withDom_at_to_atCap
#assert_std3 nfp_withDom_atCap_to_withDom_at
#assert_std3 nfp_withDom_atCap_to_at
#assert_std3 nfp_withDom_atCap_to_slotCap
#assert_std3 nfp_slot_to_withDom_slotCap
#assert_std3 nfp_withDom_slotCap_to_slot
#assert_std3 nfp_withDom_atCap_mono_sep
#assert_std3 nfp_fmpqPolyAtCap_load_len
#assert_std3 nfp_fmpqPolyAt_load_len
#assert_std3 nfp_retire_withDom
#assert_std3 nfp_ctxPtrs_retire_withDom
#assert_std3 nfp_numFieldPrimAt_unpack_minPoly
#assert_std3 nfp_numFieldPrimAt_repack_minPoly
#assert_std3 nfp_qqbarCtx_unpack_ptrs
#assert_std3 nfp_qqbarCtx_repack_ptrs
#assert_std3 brep_nfp_check_deg_wp
#assert_std3 brep_nfp_reduce_wp
#assert_std3 brep_nfp_add_wp
#assert_std3 brep_nfp_sub_wp
#assert_std3 brep_nfp_neg_wp
#assert_std3 brep_nfp_mul_wp
#assert_std3 brep_nfp_d5_decide_factor_wp
#assert_std3 brep_nfp_eval_sgn_wp

end LeanQbe.T.Examples.BRep.Proofs
