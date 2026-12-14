/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmBuildBody
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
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
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind

/-!
# Sturm Chain Builder FrameCalc WP Proof (`Proofs/QqbarRootsSturmBuild.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 5: `qqbar_sturm_build` (builds a certified Sturm sequence `IsSturmChain sturmPolys P`
  with exact `ar.Conserves ar' dSturm dSturm'` arena accounting on both success and OOM).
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
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section


private theorem sb_arena_alloc_opt_wp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    {arenaPtr szBv : BitVec 64} {al : Nat} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (har : ar.Wf)
    (hal : (((if szBv.toNat = 0 then 8 else szBv.toNat) + 7) / 8) * 8 = al)
    (hm : (FlintArenaAt arenaPtr ar ⋆ R) m)
    (hk : ∀ ptr ar' (d : BitVec 64 → Prop) (P : Mem 64 → Prop) m',
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' (fun _ => False) d →
      (ptr ≠ 0#64 → P = region ptr al ∧ d = inRange ptr al) →
      (ptr = 0#64 → P = emp ∧ d = fun _ => False) →
      (FlintArenaAt arenaPtr ar' ⋆ P ⋆ R) m' → wp Γ Q X (k (ptr, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
      (Arg.var arenaPtr, Arg.var szBv, ()) k) m := by
  refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, R, har, hm, fun ptr m' hRes => ?_⟩
  dsimp only; rw [hal] at hRes
  rcases hRes with ⟨h0, hm'⟩ | ⟨hEq, hNe, _, har', hExt', hm'⟩
  · exact hk ptr ar (fun _ => False) emp m' har (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar _) (fun h => absurd h0 h) (fun _ => ⟨rfl, rfl⟩) (by fperm hm')
  · exact hk ptr (ar.bump al) (inRange ptr al) (region ptr al) m' har' hExt'
      (sb_conserves_bump (fun k0 => by rw [hEq])) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h hNe)
      (by fperm hm')

private theorem sb_alloc_qp_opt_wp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    (hAllocQp : Γ.Has "qqbar_alloc_qp" qqbarAllocQpSpec)
    {arenaPtr lenBv : BitVec 64} {n : Nat} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (har : ar.Wf) (hnLt : n < 2 ^ 54) (hnNe : n ≠ 0) (hlenBv : lenBv.toNat = n)
    (hm : (FlintArenaAt arenaPtr ar ⋆ R) m)
    (hk : ∀ ptr ar' (d : BitVec 64 → Prop) (P : Mem 64 → Prop) m',
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' (fun _ => False) d →
      (ptr ≠ 0#64 → P = WithDom (FmpqPolySlotCap ptr n) d) →
      (ptr = 0#64 → P = emp ∧ d = fun _ => False) →
      (FlintArenaAt arenaPtr ar' ⋆ P ⋆ R) m' → wp Γ Q X (k (ptr, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_alloc_qp"
      (Arg.var arenaPtr, Arg.var lenBv, ()) k) m := by
  refine wp_call_spec hAllocQp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, R, har, by omega, hm, fun ptr ar' m' har' hExt' hRes => ?_⟩
  dsimp only; rw [hlenBv] at hRes; simp only [hnNe, ↓reduceIte] at hRes
  rcases hRes with ⟨h0, hcons, hm'⟩ | ⟨hEq, hNe, harEq, hm'⟩
  · exact hk ptr ar' (fun _ => False) emp m' har' hExt' hcons
      (fun h => absurd h0 h) (fun _ => ⟨rfl, rfl⟩) (by fperm hm')
  · exact hk ptr ar' (inRange ptr (32 + 8 * n))
      (WithDom (FmpqPolySlotCap ptr n) (inRange ptr (32 + 8 * n))) m' har' hExt'
      (by rw [harEq]; exact sb_conserves_bump (fun k0 => by rw [hEq]))
      (fun _ => rfl) (fun h => absurd h hNe) (by fperm hm')

private theorem sb_opt_region_to_memDom {ptr : BitVec 64} {n : Nat}
    {d : BitVec 64 → Prop} {P R : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ 2 ^ 64)
    (hT : ptr ≠ 0#64 → P = region ptr n ∧ d = inRange ptr n)
    (hF : ptr = 0#64 → P = emp ∧ d = fun _ => False)
    (hm : (P ⋆ R) m) : (MemDom d ⋆ R) m := by
  by_cases hb : ptr = 0#64
  · rw [(hF hb).1] at hm; rw [(hF hb).2, memDom_empty]; exact hm
  · rw [(hT hb).1] at hm; rw [(hT hb).2]
    exact sep_mono (fun _ hr => region_to_memDom hn hr) hm

private theorem sb_opt_withDom_to_memDom {ptr : BitVec 64}
    {d : BitVec 64 → Prop} {S P R : Mem 64 → Prop} {m : Mem 64}
    (hT : ptr ≠ 0#64 → P = WithDom S d)
    (hF : ptr = 0#64 → P = emp ∧ d = fun _ => False)
    (hm : (P ⋆ R) m) : (MemDom d ⋆ R) m := by
  by_cases hb : ptr = 0#64
  · rw [(hF hb).1] at hm; rw [(hF hb).2, memDom_empty]; exact hm
  · rw [hT hb] at hm; exact withDom_toMemDom hm

private theorem sb_store_cell64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {v0 addr val : BitVec 64} {v a : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hm : (cell64 addr v0 ⋆ R) m)
    (hk : ∀ m', (cell64 addr val ⋆ R) m' → wp Γ Q X k m')
    (ha : a.val = addr := by rfl) (hv : v.val = val := by rfl) :
    wp Γ Q X (.store v a k) m := by
  subst ha; subst hv
  let ⟨hok, hm'⟩ := store_cell64 v.val hm
  exact ⟨hok, hk _ hm'⟩

theorem qqbar_sturm_build_wp (Γ : Env)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAllocQp : Γ.Has "qqbar_alloc_qp" qqbarAllocQpSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetFullSpec)
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeCapSpec)
    (hQRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    (hQNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentFullSpec)
    (hScalarDiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzFullSpec) :
    ∀ xs m Q X, qqbarSturmBuildSpec xs m Q X → Func.wp Γ qqbar_sturm_build.body xs m Q X := by
  rintro ⟨ctxPtr, sturmPtr, pSfPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, P, allocP, dSturm, dP, R, hwf, har, hPge2, hPlenLt, hm, hQ⟩
  dsimp only [Func.wp, qqbar_sturm_build, qqbar_sturm_build_body]
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hldAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
    flintPolyCtxPtrs_load_arena (by fperm hm)
  have hldPool : loadVal m i64 ctxPtr = some poolPtr :=
    flintPolyCtxPtrs_load_pool (by fperm hm)
  obtain ⟨_, _, _, hPnorm, _, _, _, _, hPflat⟩ := fmpzPolyAtCap_unpack
    (withDom_elim (by fperm hm : (WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ _) m))
  have hldLen : loadVal m i64 (pSfPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_cell64 (by fperm hPflat)
  have hlen8 : BitVec.ofNat 64 P.length * 8 = BitVec.ofNat 64 (8 * P.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have halLen8 :
      (((if (BitVec.ofNat 64 P.length * 8).toNat = 0 then 8
         else (BitVec.ofNat 64 P.length * 8).toNat) + 7) / 8) * 8 = 8 * P.length := by
    rw [hlen8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnz : 8 * P.length ≠ 0 := by omega
    simp only [hnz, ↓reduceIte]; omega
  have hPlenBv : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPne0 : P.length ≠ 0 := by omega
  fsteps_straight; refine ⟨arenaPtr, hldAr, ?_⟩
  fsteps_straight; refine ⟨poolPtr, hldPool, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩; fsteps_straight
  refine sb_arena_alloc_opt_wp hArenaAlloc har halLen8 (by fperm [FlintPolyCtxPtrs] hm)
    fun b0 ar1 d0 PB0 m1 har1 hExt01 hCons01 hB0T hB0F hm1 => ?_
  fsteps_straight
  refine sb_arena_alloc_opt_wp hArenaAlloc har1 halLen8 (by fperm hm1)
    fun b1 ar2 d1 PB1 m2 har2 hExt12 hCons12 hB1T hB1F hm2 => ?_
  refine sb_alloc_qp_opt_wp hAllocQp har2 (by omega) hPne0 hPlenBv (by fperm hm2)
    fun qa ar3 dQa PQa m3 har3 hExt23 hCons23 hQaT hQaF hm3 => ?_
  refine sb_alloc_qp_opt_wp hAllocQp har3 (by omega) hPne0 hPlenBv (by fperm hm3)
    fun qb ar4 dQb PQb m4 har4 hExt34 hCons34 hQbT hQbF hm4 => ?_
  refine sb_alloc_qp_opt_wp hAllocQp har4 (by omega) hPne0 hPlenBv (by fperm hm4)
    fun qr ar5 dQr PQr m5 har5 hExt45 hCons45 hQrT hQrF hm5 => ?_
  have hm5 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar5 ⋆ PB0 ⋆ PB1 ⋆ PQa ⋆ PQb ⋆ PQr ⋆
      WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
      WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m5 := by
    fperm [FlintPolyCtxPtrs] hm5
  have hExt02 := ArenaState.Extends.trans hExt01 hExt12
  have hExt03 := ArenaState.Extends.trans hExt02 hExt23
  have hExt04 := ArenaState.Extends.trans hExt03 hExt34
  have hExt05 := ArenaState.Extends.trans hExt04 hExt45
  have hC02 := sb_conserves_merge har2 hExt01 hExt12 hCons01 hCons12
  have hC03 := sb_conserves_merge har3 hExt02 hExt23 hC02 hCons23
  have hC04 := sb_conserves_merge har4 hExt03 hExt34 hC03 hCons34
  have hC05 := sb_conserves_merge har5 hExt04 hExt45 hC04 hCons45
  have hFail5 : Q (0#64, ()) m5 := by
    have ha0 := sb_opt_region_to_memDom (by omega) hB0T hB0F (by fperm hm5)
    have ha1 := sb_opt_region_to_memDom (by omega) hB1T hB1F (by fperm ha0)
    have ha2 := sb_opt_withDom_to_memDom hQaT hQaF (by fperm ha1)
    have ha3 := sb_opt_withDom_to_memDom hQbT hQbF (by fperm ha2)
    have ha4 := sb_opt_withDom_to_memDom hQrT hQrF (by fperm ha3)
    have hmA := memDom_merge (by fperm ha4 : (MemDom d0 ⋆ MemDom d1 ⋆ _) m5)
    have hmB := memDom_merge (by fperm hmA : (MemDom (fun k => d0 k ∨ d1 k) ⋆ MemDom dQa ⋆ _) m5)
    have hmC := memDom_merge (by
      fperm hmB : (MemDom (fun k => (d0 k ∨ d1 k) ∨ dQa k) ⋆ MemDom dQb ⋆ _) m5)
    have hmD := memDom_merge (by
      fperm hmC : (MemDom (fun k => ((d0 k ∨ d1 k) ∨ dQa k) ∨ dQb k) ⋆ MemDom dQr ⋆ _) m5)
    let dDrop : BitVec 64 → Prop := fun k => (((d0 k ∨ d1 k) ∨ dQa k) ∨ dQb k) ∨ dQr k
    have hAbs := sb_absorb_memDom (by
      fperm hmD : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar5 ⋆ MemDom dDrop ⋆ _) m5)
    have hExtAbs : ar.Extends { ar5 with retired := fun k => ar5.retired k ∨ dDrop k } :=
      ⟨hExt05.1, hExt05.2.1, hExt05.2.2.1, fun k hk => Or.inl (hExt05.2.2.2 k hk)⟩
    have hConsAbs : ar.Conserves { ar5 with retired := fun k => ar5.retired k ∨ dDrop k }
        dSturm dSturm := by
      intro k; have hc := hC05 k; unfold ArenaState.Delta at hc ⊢; dsimp only [dDrop] at hc ⊢; grind
    exact (hQ 0#64 st { ar5 with retired := fun k => ar5.retired k ∨ dDrop k } dSturm m5
      hwf (PoolState.Extends.refl st) har5 hExtAbs hConsAbs).1 rfl (by fperm hAbs)
  fguard_ok hFail5 => hb0nz
  fguard_ok hFail5 => hb1nz
  fguard_ok hFail5 => hqanz
  fguard_ok hFail5 => hqbnz
  fguard_ok hFail5 => hqrnz
  rw [(hB0T hb0nz).1, (hB1T hb1nz).1, hQaT hqanz, hQbT hqbnz, hQrT hqrnz] at hm5
  have hd0Eq := (hB0T hb0nz).2; have hd1Eq := (hB1T hb1nz).2
  obtain ⟨dH0, dH1, dHtail0, hdSturm0, hmS1⟩ := sb_hdrSlots_split2 (by omega)
    (by fperm hm5 : (WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆ _) m5)
  obtain ⟨w00, w01, w02, hdH0, hmU0⟩ := sb_hdrSlot_unpack
    (by fperm hmS1 : (WithDom (FmpzPolyHdrSlot sturmPtr) dH0 ⋆ _) m5)
  obtain ⟨w10, w11, w12, hdH1, hmU1⟩ := sb_hdrSlot_unpack
    (by fperm hmU0 : (WithDom (FmpzPolyHdrSlot (sturmPtr + 24#64)) dH1 ⋆ _) m5)
  obtain ⟨ws0, hws0Len, hmArr0⟩ := sb_region_to_array64_sep P.length b0 (by omega) (by fperm hmU1)
  obtain ⟨ws1, hws1Len, hmArr1⟩ := sb_region_to_array64_sep P.length b1 (by omega) (by fperm hmArr0)
  have hA0 : sturmPtr + (0 : BitVec 64) * 24 = sturmPtr := by simp
  have hA1 : sturmPtr + (1 : BitVec 64) * 24 = sturmPtr + 24#64 := by simp
  have hA1_8 : sturmPtr + 24#64 + 8 = sturmPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hA1_16 : sturmPtr + 24#64 + 16 = sturmPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hA1_8' : sturmPtr + 24#64 + 8#64 = sturmPtr + 32#64 := hA1_8
  have hA1_16' : sturmPtr + 24#64 + 16#64 = sturmPtr + 40#64 := hA1_16
  fsteps_straight; rw [hA0]
  refine sb_store_cell64 (val := b0) (by fperm hmArr1 : (cell64 sturmPtr w00 ⋆ _) m5)
    fun mem6a m6a => ?_
  fsteps_straight; rw [hA0]
  refine sb_store_cell64 (val := 0#64) (by fperm m6a : (cell64 (sturmPtr + 8#64) w01 ⋆ _) mem6a)
    fun mem6b m6b => ?_
  fsteps_straight; rw [hA0]
  refine sb_store_cell64 (val := BitVec.ofNat 64 P.length)
    (by fperm m6b : (cell64 (sturmPtr + 16#64) w02 ⋆ _) mem6b) fun mem6c m6c => ?_
  fsteps_straight; rw [hA1]
  refine sb_store_cell64 (val := b1) (by fperm m6c : (cell64 (sturmPtr + 24#64) w10 ⋆ _) mem6c)
    fun mem6d m6d => ?_
  fsteps_straight; rw [hA1, hA1_8]
  refine sb_store_cell64 (val := 0#64)
    (by rw [hA1_8'] at m6d; fperm m6d : (cell64 (sturmPtr + 32#64) w11 ⋆ _) mem6d)
    fun mem6e m6e => ?_
  fsteps_straight; rw [hA1, hA1_16]
  refine sb_store_cell64 (val := BitVec.ofNat 64 P.length)
    (by rw [hA1_16'] at m6e; fperm m6e : (cell64 (sturmPtr + 40#64) w12 ⋆ _) mem6e)
    fun mem6f m6f => ?_
  fsteps_straight
  have hSl0 := sb_hdrSlot_pack_slotCap hws0Len (by omega) hdH0
    (by fperm m6f : (cell64 sturmPtr b0 ⋆ cell64 (sturmPtr + 8#64) 0#64 ⋆
      cell64 (sturmPtr + 16#64) (BitVec.ofNat 64 P.length) ⋆ array64 b0 ws0 ⋆ _) mem6f)
  have hSl1 :=
    sb_hdrSlot_pack_slotCap (p := sturmPtr + 24#64) (m := mem6f) hws1Len (by omega) hdH1
    (by rw [hA1_8', hA1_16']; fperm hSl0)
  have hne0P : sturmPtr ≠ pSfPtr := sb_fmpzPoly_ne_of_sep (m := mem6f) (by fperm hSl1)
  rw [hA0]
  refine wp_call_spec hSet (Or.inr ?_); dsimp only [vals, Arg.val]
  refine ⟨st, ar5, P, P.length, allocP, fun k => dH0 k ∨ inRange b0 (8 * P.length) k, dP,
    _, hwf, har5,
    by unfold FmpzPolyUnaryCapPre; simp only [hne0P, ↓reduceIte]; fperm [FlintPolyCtxPtrs] hSl1,
    fun rcS arS allocS dS mS _ _ _ _ hNoS => ⟨?_, ?_⟩⟩
  · rintro rfl hmS
    obtain ⟨rfl, rfl, rfl⟩ := hNoS (Nat.le_refl _)
    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS
    simp only [hne0P, ↓reduceIte] at hmS
    fguard
    have hne1P : sturmPtr + 24#64 ≠ pSfPtr := sb_fmpzPoly_ne_of_sep (m := mS) (by fperm hmS)
    fsteps_straight; rw [hA1]
    refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, arS, P, P.length, allocP,
      fun k => dH1 k ∨ inRange b1 (8 * P.length) k, dP, _, hwf, har5,
      by unfold FmpzPolyUnaryCapPre; simp only [hne1P, ↓reduceIte]; fperm [FlintPolyCtxPtrs] hmS,
      fun rcD stD arD allocD dD mD _ hwfD hExtD _ _ _ hNoD => ⟨?_, ?_⟩⟩
    · rintro rfl hmD
      obtain ⟨rfl, rfl, rfl⟩ := hNoD (by omega)
      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmD
      simp only [hne1P, ↓reduceIte] at hmD
      fguard
      have hSt0D := sep_mono (P' := WithDom (FmpzPolyAt stD sturmPtr P) (fun k => dH0 k ∨ d0 k))
        (fun _ h => ⟨fmpzPolyAtCap_to_at (FmpzPolyAtCap.mono hExtD h.1), by rw [hd0Eq]; exact h.2⟩)
        (by fperm hmD : (WithDom (FmpzPolyAtCap st sturmPtr P P.length)
          (fun k => dH0 k ∨ inRange b0 (8 * P.length) k) ⋆ _) mD)
      have hSt1D :=
        sep_mono (P' := WithDom (FmpzPolyAt stD (sturmPtr + 24#64) (zPolyDeriv P))
          (fun k => dH1 k ∨ d1 k))
        (fun _ h => ⟨fmpzPolyAtCap_to_at h.1, by rw [hd1Eq]; exact h.2⟩)
        (by fperm hSt0D : (WithDom (FmpzPolyAtCap stD (sturmPtr + 24#64) (zPolyDeriv P) P.length)
          (fun k => dH1 k ∨ inRange b1 (8 * P.length) k) ⋆ _) mD)
      have hArr2 := sb_withDom_sep_pack (by fperm hSt1D :
        (WithDom (FmpzPolyAt stD sturmPtr P) (fun k => dH0 k ∨ d0 k) ⋆
         WithDom (FmpzPolyAt stD (sturmPtr + 24#64) (zPolyDeriv P)) (fun k => dH1 k ∨ d1 k) ⋆ _) mD)
      have hArr2' := sep_mono (P' := WithDom (FmpzPolyArrayAt stD sturmPtr [P, zPolyDeriv P])
          (fun k => (dH0 k ∨ d0 k) ∨ dH1 k ∨ d1 k))
        (fun _ h => ⟨by have h1 := h.1; simp only [FmpzPolyArrayAt]; fperm h1, h.2⟩) hArr2
      obtain ⟨hDn, hDne, hDlen⟩ := sb_zPolyDeriv_props hPnorm hPge2
      refine wp_join_vars1 (fun cntE mE =>
        ∃ (stE : PoolState) (arE : ArenaState) (SE : List FmpzPoly)
          (dArrE dTailE : BitVec 64 → Prop),
          cntE ≠ 0#64 ∧ SE.length = cntE.toNat ∧ cntE.toNat ≤ P.length ∧
          IsSturmChain SE P ∧ stE.Wf ∧ st.Extends stE ∧ arE.Wf ∧ ar.Extends arE ∧
          ar.Conserves arE dSturm (fun k => (dArrE k ∨ dTailE k) ∨ dQa k ∨ dQb k ∨ dQr k) ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stE arE ⋆
           WithDom (FmpzPolyArrayAt stE sturmPtr SE) dArrE ⋆
           WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cntE.toNat))
             (P.length + 1 - cntE.toNat)) dTailE ⋆
           MemDom dQa ⋆ MemDom dQb ⋆ MemDom dQr ⋆
           WithDom (FmpzPolyAtCap stE pSfPtr P allocP) dP ⋆ R) mE) ?_ ?_
      · rintro _ cntE mE ⟨stE, arE, SE, dArrE, dTailE, hnzE, hlenE, hleE, hChE, hwfE, hExtE,
          harE, hExtArE, hConsE, hmE⟩
        fsteps_straight
        exact sb_finish_sturm hnzE hlenE hleE hChE hwfE hExtE harE hExtArE hConsE hmE hQ
      · intro _ hBrk
        exact sb_sturm_main_loop_wp (dH0 := dH0) (d0 := d0) (dH1 := dH1) (d1 := d1)
          (dHtail0 := dHtail0) hArenaAlloc hQRem hQNeg hCont hScalarDiv
          hPge2 hPlenLt hPnorm hPne hqrnz hPlenBv hDn hDne (by omega) hwfD hExtD
          har5 hExt05
          (by intro k; have hc := hC05 k; have hs := hdSturm0 k; unfold ArenaState.Delta at hc ⊢
              grind)
          (by fperm hArr2') hBrk hQ
    · rintro rfl hmD
      obtain ⟨rfl, rfl, rfl⟩ := hNoD (by omega)
      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmD
      simp only [hne1P, ↓reduceIte] at hmD
      fguard; fsteps_straight
      exact sb_fail_init (qa := qa) (qb := qb) (qr := qr) hPge2 hwfD hExtD har5 hExt05 hdSturm0
        hC05 (by
          have h0sl := sep_mono (P' := WithDom (FmpzPolySlotCap sturmPtr P.length)
              (fun k => dH0 k ∨ d0 k))
            (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, by rw [hd0Eq]; exact h.2⟩)
            (by fperm hmD : (WithDom (FmpzPolyAtCap st sturmPtr P P.length)
              (fun k => dH0 k ∨ inRange b0 (8 * P.length) k) ⋆ _) mD)
          rw [← hd1Eq] at h0sl; fperm h0sl) hQ
  · rintro rfl hmS
    obtain ⟨rfl, rfl, rfl⟩ := hNoS (Nat.le_refl _)
    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmS
    simp only [hne0P, ↓reduceIte] at hmS
    fguard; fsteps_straight
    exact sb_fail_init (qa := qa) (qb := qb) (qr := qr) hPge2 hwf (PoolState.Extends.refl st) har5
      hExt05 hdSturm0 hC05
      (by rw [← hd0Eq, ← hd1Eq] at hmS; fperm [FlintPolyCtxPtrs] hmS) hQ

end

end LeanQbe.T.Examples.Flint.Proofs
