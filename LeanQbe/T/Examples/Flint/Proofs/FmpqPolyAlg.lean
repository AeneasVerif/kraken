/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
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
# FrameCalc WP Proofs for FLINT `fmpq_poly` Ring Ops (`Flint/Proofs/FmpqPolyAlg.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/FmpqPoly.lean` ring & scratch operations (`13`–`15`, `18`, `20`):
* `fmpq_poly_add`, `fmpq_poly_sub`, `fmpq_poly_mul`, `fmpq_poly_alloc_temp`,
  `fmpq_poly_scale_frac`.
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
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Reusable `Spec/Poly.lean` Lift Helpers & `fmpq_poly_alloc_temp` (`18`) -/

theorem qp_slot_withDom_to_cap {p : BitVec 64} {D : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (WithDom (FmpqPolySlot p) D ⋆ R) m) :
    ∃ alloc, (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨alloc, hcap⟩, hdom⟩, hm2⟩
  exact ⟨alloc, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hcap, hdom⟩, hm2⟩⟩

theorem qp_at_to_withDom_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqPolyAt st p P ⋆ R) m) :
    ∃ (alloc : Nat) (D : BitVec 64 → Prop), (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hat, hm2⟩
  obtain ⟨alloc, hcap⟩ := fmpqPolyAt_to_atCap hat
  obtain ⟨D, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨alloc, D, hdom⟩

theorem qp_withDom_atCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) : (FmpqPolyAt st p P ⋆ R) m :=
  sep_mono (P' := FmpqPolyAt st p P) (fun _ h => fmpqPolyAtCap_to_at h) (withDom_elim hm)

theorem qp_withDom_atCap_to_withDom_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    (WithDom (FmpqPolyAt st p P) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_at h) hm

theorem qp_withDom_slotCap_to_withDom_slot {p : BitVec 64} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m) :
    (WithDom (FmpqPolySlot p) D ⋆ R) m :=
  withDom_mono_pred (fun _ h => fmpqPolySlotCap_to_slot h) hm

theorem qp_slotCap_atCap_ne {st : PoolState} {p q : BitVec 64} {al1 al2 : Nat} {P : FmpqPoly}
    {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p al1) d1 ⋆ WithDom (FmpqPolyAtCap st q P al2) d2 ⋆ R) m) :
    p ≠ q := by
  obtain ⟨c1, _, _, _, _, _, _, _, h1⟩ := fmpqPolySlotCap_withDom_unpack
    (by framecalc using hm : (WithDom (FmpqPolySlotCap p al1) d1 ⋆ _) m)
  obtain ⟨_, _, c2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using h1 : (WithDom (FmpqPolyAtCap st q P al2) d2 ⋆ _) m)
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p c1 ⋆ cell64 q c2 ⋆ _) m)

/-- `fmpq_poly_alloc_temp(arena, cap) -> ptr`: bump-allocates a 32-byte zero-length `fmpq_poly_t`
header plus `cap` coefficient words (`1 ≤ cap < 2^54`). -/
theorem fmpq_poly_alloc_temp_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec) :
    ∀ xs m Q X, fmpqPolyAllocTempSpec xs m Q X →
      Func.wp Γ fmpq_poly_alloc_temp.body xs m Q X := by
  rintro ⟨arena, cap, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hcapPos, hcapLt, hm, hQ⟩
  have hbytesNat : (cap * 8).toNat = 8 * cap.toNat := by
    rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have halCap : (((if (cap * 8).toNat = 0 then 8 else (cap * 8).toNat) + 7) / 8) * 8 =
      8 * cap.toNat := by rw [hbytesNat]; split <;> omega
  dsimp only [Func.wp, fmpq_poly_alloc_temp, fmpq_poly_alloc_temp_body]
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, R, hwf, hm, ?_⟩
  dsimp only; intro p m1 hpRes
  have hp32 : (((if (32 : BitVec 64).toNat = 0 then 8 else (32 : BitVec 64).toNat) + 7) / 8) * 8 =
      32 := rfl
  rcases hpRes with ⟨rfl, hm1⟩ | ⟨hpEq, hpNe, hpLe, hwf1, hExt1, hm1⟩
  · -- p = 0; still calls arena_alloc(arena, cap * 8)
    wp_unfold
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, R, hwf, hm1, ?_⟩
    dsimp only; intro buf m2 hbufRes
    fbranch hp0 hpNz
    · rcases hbufRes with ⟨_, hm2⟩ | ⟨hbufEq, _, hbufLe, hwf2, hExt2, hm2⟩
      · exact hQ 0#64 ar m2 hwf (ArenaState.Extends.refl ar)
          (Or.inl ⟨rfl, ArenaState.Conserves.refl ar _, hm2⟩)
      · rw [halCap] at hbufLe hwf2 hExt2 hm2
        have hAbs := arena_absorb_region (by omega : 8 * cap.toNat ≤ 2 ^ 64)
          (by framecalc using hm2 : (FlintArenaAt arena (ar.bump (8 * cap.toNat)) ⋆
            region buf (8 * cap.toNat) ⋆ R) m2)
        let ar' := (ar.bump (8 * cap.toNat)).retire (inRange buf (8 * cap.toNat))
        refine hQ 0#64 ar' m2 (ArenaState.Wf.retire hwf2)
          (ArenaState.Extends.trans hExt2 (ArenaState.Extends.retire _ _)) (Or.inl ⟨rfl, ?_, hAbs⟩)
        intro k
        have hd : ar.Delta ar' k ↔ inRange buf (8 * cap.toNat) k := by
          rw [hbufEq]; simp [ar', ArenaState.Delta, ArenaState.retire, ArenaState.bump]
        dsimp only [ar', ArenaState.retire, ArenaState.bump] at hd ⊢; grind
    · exact absurd rfl hpNz
  · -- p ≠ 0; ar1 = ar.bump 32
    rw [hp32] at hpLe hwf1 hExt1 hm1
    wp_unfold
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar.bump 32, region p 32 ⋆ R, hwf1, by framecalc using hm1, ?_⟩
    dsimp only; intro buf m2 hbufRes
    fbranch hp0 hpNz
    · exact absurd hp0 hpNe
    · fbranch hbuf0 hbufNz
      · rcases hbufRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
        · have hAbs := arena_absorb_region (by decide : 32 ≤ 2 ^ 64)
            (by framecalc using hm2 : (FlintArenaAt arena (ar.bump 32) ⋆ region p 32 ⋆ R) m2)
          let ar' := (ar.bump 32).retire (inRange p 32)
          refine hQ 0#64 ar' m2 (ArenaState.Wf.retire hwf1)
            (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire _ _))
            (Or.inl ⟨rfl, ?_, hAbs⟩)
          intro k
          have hd : ar.Delta ar' k ↔ inRange p 32 k := by
            rw [hpEq]; simp [ar', ArenaState.Delta, ArenaState.retire, ArenaState.bump]
          dsimp only [ar', ArenaState.retire, ArenaState.bump] at hd ⊢; grind
        · exact absurd hbuf0 hne
      · rcases hbufRes with ⟨h0, _⟩ | ⟨hbufEq, _, hbufLe, hwf2, hExt2, hm2⟩
        · exact absurd h0 hbufNz
        rw [halCap] at hbufLe hwf2 hExt2 hm2
        obtain ⟨w0, w1, w2, w3, hm2Hdr⟩ := qp_region_to_hdr_sep
          (by framecalc using hm2 : (region p 32 ⋆ _) m2)
        obtain ⟨ws, hwsLen, hm2Arr⟩ := qp_region_to_array64_sep (n := cap.toNat) (by omega)
          (by framecalc using hm2Hdr : (region buf (8 * cap.toNat) ⋆ _) m2)
        obtain ⟨hst0, hm3⟩ := store_cell64 buf (by framecalc using hm2Arr : (cell64 p w0 ⋆ _) m2)
        obtain ⟨hst1, hm4⟩ := store_cell64 3#64
          (by framecalc using hm3 : (cell64 (p + 8#64) w1 ⋆ _) (storeMem m2 i64 p buf))
        obtain ⟨hst2, hm5⟩ := store_cell64 0#64
          (by framecalc using hm4 :
            (cell64 (p + 16#64) w2 ⋆ _) (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 3#64))
        obtain ⟨hst3, hm6⟩ := store_cell64 cap
          (by framecalc using hm5 :
            (cell64 (p + 24#64) w3 ⋆ _) (storeMem (storeMem (storeMem m2 i64 p buf)
              i64 (p + 8#64) 3#64) i64 (p + 16#64) 0#64))
        have hcapBv : cap = BitVec.ofNat 64 cap.toNat :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        have hbufPtr : buf = p + BitVec.ofNat 64 32 := by
          rw [hbufEq, hpEq]; dsimp [ArenaState.bump]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hdom : ∀ k, inRange p (32 + 8 * cap.toNat) k ↔
            inRange p 32 k ∨ inRange buf (8 * cap.toNat) k := by
          intro k; rw [hbufPtr]; exact inRange_add_iff (by omega)
        have hbumpEq : (ar.bump 32).bump (8 * cap.toNat) = ar.bump (32 + 8 * cap.toNat) := by
          simp [ArenaState.bump, Nat.add_assoc]
        have hpack : (WithDom (FmpqPolySlotCap p cap.toNat) (inRange p (32 + 8 * cap.toNat)) ⋆
            (FlintArenaAt arena (ar.bump (32 + 8 * cap.toNat)) ⋆ R))
              (storeMem (storeMem (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 3#64)
                i64 (p + 16#64) 0#64) i64 (p + 24#64) cap) :=
          fmpqPolySlotCap_withDom_pack (p := p) (cPtr := buf) (hd := 3#64) (n := 0)
            (alloc := cap.toNat) (ws := ws) (D := inRange p (32 + 8 * cap.toNat))
            (Nat.zero_le _) hwsLen
            (by have := hwf.2.1; dsimp [ArenaState.bump] at hbufLe; omega) hdom
            (by rw [← hcapBv, ← hbumpEq]; framecalc using hm6)
        wp_unfold; refine ⟨hst0, hst1, hst2, hst3, ?_⟩
        exact hQ p (ar.bump (32 + 8 * cap.toNat)) _ (hbumpEq ▸ hwf2)
          (ArenaState.Extends.bump ar _) (Or.inr ⟨hpEq, hpNe, rfl, by framecalc using hpack⟩)

/-! ## 2. `fmpq_poly_scale_frac` (`20`) -/

/-- `fmpq_poly_scale_frac(pool, p, num, den) -> {0, 1}`: in-place `p *= num/den`. -/
theorem fmpq_poly_scale_frac_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyScaleFracSpec xs m Q X →
      Func.wp Γ fmpq_poly_scale_frac.body xs m Q X := by
  rintro ⟨pool, p, numH, denH, ⟨⟩⟩ m Q X
    ⟨st, P, zn, zd, alloc, dP, R, hwf, hdn, hdd, hm, hQ⟩
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, hz, hg, hP, hPl, hlen, hal, hlt,
    hden, hddP, hdP, hflat⟩ := fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ _) m)
  have hcsNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_scale_frac, fmpq_poly_scale_frac_body]
  fbranch hden0 hdenNz
  · have hslot : (BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap p alloc) dP ⋆ R) m := by
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
        (by framecalc using hm : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ _) m)
      framecalc using hsp
    exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hslot
  have hzdNz : zd ≠ 0 := fun h0 => hdenNz ((BigInt.Denotes.eq_one_iff hdd).mpr h0)
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (by framecalc using hflat)
  refine wp_join_state0 (α := Unit) (fun _ m0 => m0 = m ∧ (cs = [] ∨ zn = 0))
    (fun _ _ m0 ⟨rfl, hzeroCase⟩ => ?_) (fun Jz hJz => ?_)
  · have hsc0 : qPolyScale ((zn : Rat) / (zd : Rat)) P = qPolyZero := by
      rcases hzeroCase with hnil | hzn0
      · rw [hP, hnil]; rfl
      · rw [hzn0]
        apply qPoly_eq_of_normal_getD (qPolyIsNormal_scale _ _) qPolyIsNormal_nil
        intro i; rw [qPolyScale_getD]
        change (((0 : Int) : Rat) / (zd : Rat)) * P.getD i 0 = 0; grind
    have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m0 :=
      withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
        (by framecalc using hm : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ _) m0)
    wp_unfold
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dP, BiPool.At pool st ⋆ R, hwf, hslot, ?_⟩
    dsimp only; intro m1 hm1
    wp_unfold; rw [← hsc0] at hm1
    exact (hQ 1#64 st m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl hzdNz
      (by framecalc using hm1)
  · wp_unfold; refine ⟨BitVec.ofNat 64 cs.length, hldLen, ?_⟩
    fbranch hlen0 hlenNz
    · have hnil : cs = [] := List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat hlen0; rwa [hcsNat] at this)
      exact hJz () m ⟨rfl, Or.inl hnil⟩
    · fbranch hnum0 hnumNz
      · exact hJz () m ⟨rfl, Or.inr ((BigInt.Denotes.eq_one_iff hdn).mp hnum0)⟩
      · -- Multiply each nonzero coeff by numH
        let csScaled := cs.map (· * zn)
        fwhile_vars (μ := fun i => cs.length - i.toNat)
          (inv := fun i mi =>
            ∃ (sti : PoolState) (hsI : List (BitVec 64)),
              sti.Wf ∧ st.Extends sti ∧ i.toNat ≤ cs.length ∧ hsI.length = cs.length ∧
              BigIntListDenotes sti (hsI.take i.toNat) (csScaled.take i.toNat) ∧
              hsI.drop i.toNat = hs.drop i.toNat ∧
              (BiPool.At pool sti ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
               cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
               cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
               array64 cPtr (hsI ++ tail) ⋆ R) mi)
        · rintro ⟨sti, hsI, hwfI, hExtI, hile, hhsILen, hdenI, hdropI, hmi⟩
          have hldL : loadVal mi i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) :=
            loadVal_cell64 (by framecalc using hmi)
          wp_unfold; refine ⟨BitVec.ofNat 64 cs.length, hldL, ?_⟩
          fbranch hilt hige
          · rw [hcsNat] at hilt
            have hldP : loadVal mi i64 p = some cPtr := loadVal_cell64 (by framecalc using hmi)
            have hltArr : i.toNat < (hsI ++ tail).length := by simp [hhsILen]; omega
            have hldCi : loadVal mi i64 (cPtr + i * 8#64) =
                some ((hsI ++ tail)[i.toNat]'hltArr) :=
              qp_array64_load_idx hltArr (by framecalc using hmi)
            have hgetI : (hsI ++ tail)[i.toNat]'hltArr = hs[i.toNat]'(by omega) := by
              rw [List.getElem_append_left (by omega)]
              have h1 : (hsI.drop i.toNat)[0]'(by simp [hhsILen]; omega) =
                  (hs.drop i.toNat)[0]'(by simp [hlen]; omega) := by simp [hdropI]
              simpa using h1
            have hciDen : BigInt.Denotes sti (hs[i.toNat]'(by omega)) (cs[i.toNat]'hilt) :=
              BigIntListDenotes.getElem (BigIntListDenotes.mono hExtI hden) i.toNat (by omega) hilt
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine wp_join_state0 (α := Unit) (fun _ mN =>
              ∃ (stN : PoolState) (hsN : List (BitVec 64)),
                stN.Wf ∧ st.Extends stN ∧ hsN.length = cs.length ∧
                BigIntListDenotes stN (hsN.take (i.toNat + 1)) (csScaled.take (i.toNat + 1)) ∧
                hsN.drop (i.toNat + 1) = hs.drop (i.toNat + 1) ∧
                (BiPool.At pool stN ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
                 cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                 cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                 array64 cPtr (hsN ++ tail) ⋆ R) mN)
              (fun _ _ mN ⟨stN, hsN, hwfN, hExtN, hhsNLen, hdenN, hdropN, hmN'⟩ => by
                wp_unfold
                exact hBack (i + 1#64) mN (by omega)
                  ⟨stN, hsN, hwfN, hExtN, by omega, hhsNLen,
                   by rw [hi1]; exact hdenN, by rw [hi1]; exact hdropN, hmN'⟩)
              (fun J2 hJ2 => ?_)
            wp_unfold; refine ⟨cPtr, hldP, (hsI ++ tail)[i.toNat]'hltArr, hldCi, ?_⟩
            fbranch hciNz hciZero
            · rw [hgetI] at hciNz
              refine ⟨cPtr, hldP, (hsI ++ tail)[i.toNat]'hltArr, hldCi, ?_⟩
              rw [hgetI]
              refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
              refine ⟨sti, cs[i.toNat]'hilt, zn, _, hwfI, hciDen, BigInt.Denotes.mono hExtI hdn,
                by framecalc using hmi, ?_⟩
              dsimp only; intro cH st2 m2 hwf2 hExtI2 hcRes hm2
              have hExt02 := PoolState.Extends.trans hExtI hExtI2
              fbranch hcOom hcOk
              · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st2 ⋆ R)) m2 :=
                  fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd)
                    (n := cs.length) (alloc := alloc) (ws := hsI ++ tail) (D := dP)
                    (by omega) (by simp [hhsILen]; omega) hlt hdP (by framecalc using hm2)
                exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl (by framecalc using hslot)
              · have hcDen : BigInt.Denotes st2 cH (cs[i.toNat]'hilt * zn) :=
                  hcRes.resolve_left hcOk
                have hldP2 : loadVal m2 i64 p = some cPtr := loadVal_cell64 (by framecalc using hm2)
                obtain ⟨hstC, hm3⟩ := qp_array64_store_idx (i := i) (v := cH) hltArr
                  (by framecalc using hm2 : (array64 cPtr (hsI ++ tail) ⋆ _) m2)
                have hsetApp : (hsI ++ tail).set i.toNat cH = hsI.set i.toNat cH ++ tail :=
                  List.set_append_left i.toNat cH (by omega)
                rw [hsetApp] at hm3
                wp_unfold; refine ⟨cPtr, hldP2, hstC, ?_⟩
                refine hJ2 () _ ⟨st2, hsI.set i.toNat cH, hwf2, hExt02, by simp [hhsILen],
                  ?_, ?_, by framecalc using hm3⟩
                · rw [List.take_succ_eq_append_getElem (by simp [hhsILen]; omega),
                      List.take_succ_eq_append_getElem (by simp [csScaled]; omega),
                      List.getElem_set_self]
                  have htk : (hsI.set i.toNat cH).take i.toNat = hsI.take i.toNat := by
                    apply List.ext_getElem (by simp [hhsILen])
                    intro k hk1 hk2
                    simp only [List.length_take, List.length_set] at hk1
                    simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                  rw [htk]
                  exact BigIntListDenotes.append (BigIntListDenotes.mono hExtI2 hdenI)
                    ⟨by simpa [csScaled] using hcDen, trivial⟩
                · apply List.ext_getElem (by simp [hhsILen, hlen])
                  intro k hk1 hk2
                  have hk1' : k < hsI.length - (i.toNat + 1) := by
                    simpa [List.length_drop, hhsILen] using hk1
                  simp only [List.getElem_drop]
                  rw [List.getElem_set_ne (by omega : i.toNat ≠ i.toNat + 1 + k)]
                  have h1 : (hsI.drop i.toNat)[k + 1]'(by simp [hhsILen]; omega) =
                      (hs.drop i.toNat)[k + 1]'(by simp [hlen]; omega) := by simp [hdropI]
                  simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1
            · rw [hgetI] at hciZero
              have hci0 : cs[i.toNat]'hilt = 0 := (BigInt.Denotes.eq_one_iff hciDen).mp hciZero
              refine hJ2 () mi ⟨sti, hsI, hwfI, hExtI, hhsILen, ?_, ?_, hmi⟩
              · rw [List.take_succ_eq_append_getElem (by omega),
                    List.take_succ_eq_append_getElem (by simp [csScaled]; omega)]
                have hgetI' : hsI[i.toNat]'(by omega) = 1#64 := by
                  have h1 : (hsI.drop i.toNat)[0]'(by simp [hhsILen]; omega) =
                      (hs.drop i.toNat)[0]'(by simp [hlen]; omega) := by simp [hdropI]
                  simpa [hciZero] using h1
                rw [hgetI']
                refine BigIntListDenotes.append hdenI ⟨?_, trivial⟩
                simp only [csScaled, List.getElem_map, hci0, Int.zero_mul]
                exact BigInt.Denotes.zero sti
              · have := congrArg (List.drop 1) hdropI
                simpa [List.drop_drop, Nat.add_comm] using this
          · rw [hcsNat] at hige
            have hiEq : i.toNat = cs.length := by omega
            rw [hiEq, List.take_of_length_le (by omega),
                List.take_of_length_le (by simp [csScaled])] at hdenI
            have hldD : loadVal mi i64 (p + 8#64) = some hd :=
              loadVal_cell64 (by framecalc using hmi)
            refine ⟨hd, hldD, ?_⟩
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨sti, (den : Int), zd, _, hwfI, BigInt.Denotes.mono hExtI hddP,
              BigInt.Denotes.mono hExtI hdd, by framecalc using hmi, ?_⟩
            dsimp only; intro ndH st2 m2 hwf2 hExtI2 hndRes hm2
            have hExt02 := PoolState.Extends.trans hExtI hExtI2
            fbranch hndOom hndOk
            · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st2 ⋆ R)) m2 :=
                fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd)
                  (n := cs.length) (alloc := alloc) (ws := hsI ++ tail) (D := dP)
                  (by omega) (by simp [hhsILen]; omega) hlt hdP (by framecalc using hm2)
              exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl (by framecalc using hslot)
            · have hndDen : BigInt.Denotes st2 ndH ((den : Int) * zd) :=
                hndRes.resolve_left hndOk
              obtain ⟨hstD, hm3⟩ := store_cell64 ndH
                (by framecalc using hm2 : (cell64 (p + 8#64) hd ⋆ _) m2)
              have hsc := fmpq_poly_scale_frac_raw (cs := cs) hdp hzdNz (zn := zn)
              have hraw : (WithDom (FmpqPolyRawAtCap st2 p csScaled ((den : Int) * zd) alloc) dP ⋆
                  (BiPool.At pool st2 ⋆ R)) (storeMem m2 i64 (p + 8#64) ndH) :=
                fmpqPolyRawAtCap_withDom_pack (st := st2) (p := p) (cPtr := cPtr) (hd := ndH)
                  (cs := csScaled) (den := (den : Int) * zd) (hs := hsI) (tail := tail)
                  (alloc := alloc) (D := dP) hsc.1 (by simp [csScaled, hhsILen]) (by omega) hlt
                  (BigIntListDenotes.mono hExtI2 hdenI) hndDen hdP
                  (by
                    have hm3' : (cell64 p cPtr ⋆ cell64 (p + 8#64) ndH ⋆
                      cell64 (p + 16#64) (BitVec.ofNat 64 csScaled.length) ⋆
                      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                      array64 cPtr (hsI ++ tail) ⋆ (BiPool.At pool st2 ⋆ R))
                        (storeMem m2 i64 (p + 8#64) ndH) := by
                      simp only [csScaled, List.length_map]; framecalc using hm3
                    exact hm3')
              wp_unfold; refine ⟨hstD, ?_⟩
              refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, csScaled, (den : Int) * zd, alloc, dP, R, hwf2,
                by framecalc using hraw, ?_⟩
              dsimp only; intro rc st3 m3 hrc hwf3 hExt23
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              constructor
              · intro _ hm3'
                rw [hsc.2, ← hP] at hm3'
                exact (hQ 1#64 st3 m3 (Or.inr rfl) hwf3 hExt03).1 rfl hzdNz hm3'
              · intro _ hm3'
                exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl hm3'
        · wp_unfold
          exact hJ 0#64 m ⟨st, hs, hwf, PoolState.Extends.refl st, Nat.zero_le _, hlen,
            by simp [BigIntListDenotes], by simp, by framecalc using hflat⟩

/-! ## 3. Addition & Subtraction (`fmpq_poly_add`, `fmpq_poly_sub` — `13`–`14`) -/

private theorem qp_alg_load_coeff {st st' : PoolState} {p idx : BitVec 64} {P : FmpqPoly}
    {cs : FmpzPoly} {d allocP : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hd : 0 < d) (hn : zPolyIsNormal cs)
    (hz : cs = [] → d = 1) (hg : cs ≠ [] → (zPolyContent cs).gcd d = 1)
    (hP : P = qPolyOfZPoly cs d) (hilt : idx.toNat < cs.length)
    (hm : (WithDom (FmpqPolyAtCap st p P allocP) dP ⋆ R) m) :
    ∃ cPtr vH : BitVec 64,
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (cPtr + idx * 8#64) = some vH ∧
      BigInt.Denotes st' vH (cs.getD idx.toNat 0) := by
  obtain ⟨cs', d', cP', _, hs', tail', hd', hn', hz', hg', hP', _, hlen', _, _, hden',
      _, _, hflat'⟩ :=
    fmpqPolyAtCap_withDom_unpack hm
  have hU := fmpq_poly_canon_unique hd hd' hn hn' hz hz' hg hg' (hP.symm.trans hP')
  have hlt' : idx.toNat < (hs' ++ tail').length := by simp [hlen', ← hU.1]; omega
  refine ⟨cP', (hs' ++ tail')[idx.toNat]'hlt', loadVal_cell64 (by framecalc using hflat'),
    qp_array64_load_idx hlt' (by framecalc using hflat'), ?_⟩
  rw [List.getElem_append_left (by rw [hlen', ← hU.1]; exact hilt), list_getD_lt hilt]
  have h1 := BigIntListDenotes.getElem (BigIntListDenotes.mono hExt hden') idx.toNat
    (by rw [hlen', ← hU.1]; exact hilt) (by rw [← hU.1]; exact hilt)
  simpa [hU.1] using h1

private theorem qp_alg_take_set_step {st st' : PoolState} {ws : List (BitVec 64)} {csR : FmpzPoly}
    {idx : Nat} {vH : BitVec 64} (hExt : st.Extends st') (hws : idx < ws.length)
    (hcs : idx < csR.length) (hden : BigIntListDenotes st (ws.take idx) (csR.take idx))
    (hv : BigInt.Denotes st' vH (csR[idx]'hcs)) :
    BigIntListDenotes st' ((ws.set idx vH).take (idx + 1)) (csR.take (idx + 1)) := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hws),
      List.take_succ_eq_append_getElem hcs, List.getElem_set_self]
  have htk : (ws.set idx vH).take idx = ws.take idx := by
    apply List.ext_getElem (by simp)
    intro k hk1 _; simp only [List.length_take, List.length_set] at hk1
    simp [List.getElem_set_ne (by omega : idx ≠ k)]
  rw [htk]
  exact BigIntListDenotes.append (BigIntListDenotes.mono hExt hden) ⟨hv, trivial⟩

private theorem qp_alg_post_can_pack {ctx pool arena a b : BitVec 64} {st stF : PoolState}
    {ar1 : ArenaState} {A B : FmpqPoly} {allocA allocB : Nat}
    {dA dB : BitVec 64 → Prop} {PRes R : Mem 64 → Prop} {mF : Mem 64}
    (hExt : st.Extends stF)
    (hmF : (BiPool.At pool stF ⋆ PRes ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF) :
    (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆ PRes ⋆ WithDom (FmpqPolyAtCap stF a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ R) mF := by
  have hmFA := sep_mono (P' := WithDom (FmpqPolyAtCap stF a A allocA) dA)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt h.1, h.2⟩)
    (by framecalc using hmF : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mF)
  have hmFB := sep_mono (P' := WithDom (FmpqPolyAtCap stF b B allocB) dB)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt h.1, h.2⟩)
    (by framecalc using hmFA : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) mF)
  have hctxF := qp_ctxPtrs_pack (by framecalc using hmFB :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
     FlintArenaAt arena ar1 ⋆ _) mF)
  framecalc using hctxF

private theorem qp_alg_fail_slot_pack {ctx pool arena res cRes1 hdRes0 a b : BitVec 64}
    {st stF : PoolState} {ar1 : ArenaState} {A B : FmpqPoly} {n0 alloc allocA allocB : Nat}
    {wsF : List (BitVec 64)} {dNew dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64}
    (hExt : st.Extends stF) (hn : n0 ≤ alloc) (hws : wsF.length = alloc) (hlt : alloc < 2 ^ 58)
    (hdNew : ∀ k, dNew k ↔ inRange res 32 k ∨ inRange cRes1 (8 * alloc) k)
    (hmF : (BiPool.At pool stF ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cRes1 wsF ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF) :
    (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆ WithDom (FmpqPolySlotCap res alloc) dNew ⋆
      WithDom (FmpqPolyAtCap stF a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ R) mF := by
  have hslot := fmpqPolySlotCap_withDom_pack (p := res) (cPtr := cRes1) (hd := hdRes0) (n := n0)
    (alloc := alloc) (ws := wsF) (D := dNew) (m := mF) hn hws hlt hdNew (by framecalc using hmF)
  exact qp_alg_post_can_pack hExt (by framecalc using hslot)

private theorem qp_alg_pack_raw {ctx pool arena res cRes1 hdRes0 ndH maxl a b : BitVec 64}
    {st sti : PoolState} {ar1 : ArenaState} {A B : FmpqPoly} {csR : FmpzPoly}
    {n0 maxlN denN alloc allocA allocB : Nat} {wsI : List (BitVec 64)}
    {dNew dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {mi : Mem 64}
    (hdenPos : 0 < denN) (hcsRLen : csR.length = maxlN) (hmaxlEq : maxl.toNat = maxlN)
    (hge : maxlN ≤ alloc) (hwsILen : wsI.length = alloc) (hlt : alloc < 2 ^ 58)
    (hdenI : BigIntListDenotes sti (wsI.take maxlN) csR)
    (hndDen : BigInt.Denotes sti ndH (denN : Int))
    (hdNew : ∀ k, dNew k ↔ inRange res 32 k ∨ inRange cRes1 (8 * alloc) k)
    (hmi : (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cRes1 wsI ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mi) :
    storeOk mi i64 (res + 8#64) ∧
    storeOk (storeMem mi i64 (res + 8#64) ndH) i64 (res + 16#64) ∧
    (WithDom (FmpqPolyRawAtCap sti res csR (denN : Int) alloc) dNew ⋆
      (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R))
      (storeMem (storeMem mi i64 (res + 8#64) ndH) i64 (res + 16#64) maxl) := by
  obtain ⟨hstD, hm6⟩ := store_cell64 ndH
    (by framecalc using hmi : (cell64 (res + 8#64) hdRes0 ⋆ _) mi)
  obtain ⟨hstL, hm7⟩ := store_cell64 maxl (by framecalc using hm6 :
    (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) (storeMem mi i64 (res + 8#64) ndH))
  have hmaxlBv : maxl = BitVec.ofNat 64 csR.length := BitVec.eq_of_toNat_eq
    (by rw [hcsRLen, hmaxlEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hsplit : wsI = wsI.take maxlN ++ wsI.drop maxlN := (List.take_append_drop maxlN wsI).symm
  exact ⟨hstD, hstL, fmpqPolyRawAtCap_withDom_pack (st := sti) (p := res) (cPtr := cRes1)
    (hd := ndH) (cs := csR) (den := (denN : Int)) (hs := wsI.take maxlN)
    (tail := wsI.drop maxlN) (alloc := alloc) (D := dNew)
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hdenPos))
    (by rw [List.length_take_of_le (by omega), hcsRLen]) (by simp [hwsILen]; omega) hlt hdenI
    hndDen hdNew (by rw [← hsplit, ← hmaxlBv]; framecalc using hm7)⟩

/-- `fmpq_poly_add(ctx, res, a, b) -> {0, 1}` (capacity-and-`ctx`-pointer-preserving mode). -/
theorem fmpq_poly_add_cap_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAdd : Γ.Has "bi_add" biAddOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyAddCapSpec xs m Q X → Func.wp Γ fmpq_poly_add.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf, hm, hQ⟩
  have hneResA : res ≠ a := qp_slotCap_atCap_ne (by framecalc using hm :
    (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  have hneResB : res ≠ b := qp_slotCap_atCap_ne (by framecalc using hm :
    (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  obtain ⟨csA, da, cA, hdA, hsA, tailA, hda, hnA, hzA, hgA, hPA, hPlA, hlenA, halA, hltA,
    hdenA, hddA, hdA', hflatA⟩ := fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  obtain ⟨csB, db, cB, hdB, hsB, tailB, hdb, hnB, hzB, hgB, hPB, hPlB, hlenB, halB, hltB,
    hdenB, hddB, hdB', hflatAB⟩ := fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  have hctxFlat := qp_ctxPtrs_unpack (by framecalc using hm :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldLa : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    loadVal_cell64 (by framecalc using hflatA)
  have hldLb : loadVal m i64 (b + 16#64) = some (BitVec.ofNat 64 csB.length) :=
    loadVal_cell64 (by framecalc using hflatAB)
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_add, fmpq_poly_add_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLa, BitVec.ofNat 64 csB.length, hldLb, ?_⟩
  fbranch hla0 hlaNz
  · have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hla0; rw [hlaNat] at this; omega)
    have hadd0 : qPolyAdd A B = B := by
      rw [hA0]; unfold qPolyAdd qPolyAddRaw; rw [hPB]; exact (qPolyOfZPoly_isNormal csB db).symm
    have hldArena : loadVal m i64 (ctx + 8#64) = some arena :=
      loadVal_cell64 (by framecalc using hctxFlat)
    refine ⟨arena, hldArena, ?_⟩
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, B, alloc, allocB, dRes, dB,
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R,
      hwf, harWf, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre; simp only [hneResB, ↓reduceIte]; framecalc using hctxFlat
    · dsimp only; intro rc ar1 alloc1 dRes1 m1 hrc har1 hExt1 hCons1 hNoR
      constructor
      · intro _ hm1
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1
        simp only [hneResB, ↓reduceIte] at hm1
        have hctx1 := qp_ctxPtrs_pack (by framecalc using hm1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar1 ⋆ _) m1)
        rw [← hadd0] at hctx1
        exact (hQ 1#64 st ar1 alloc1 dRes1 m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) har1
          hExt1 hCons1 (fun h => hNoR (by rw [hA0] at h; simpa using h))).1 rfl
          (by framecalc using hctx1)
      · intro _ hm1
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1
        simp only [hneResB, ↓reduceIte] at hm1
        have hctx1 := qp_ctxPtrs_pack (by framecalc using hm1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar1 ⋆ _) m1)
        exact (hQ 0#64 st ar1 alloc1 dRes1 m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) har1
          hExt1 hCons1 (fun h => hNoR (by rw [hA0] at h; simpa using h))).2 rfl
          (by framecalc using hctx1)
  fbranch hlb0 hlbNz
  · have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlb0; rw [hlbNat] at this; omega)
    have hadd0 : qPolyAdd A B = A := by
      rw [hB0]; unfold qPolyAdd qPolyAddRaw
      cases hA : A with | nil => rfl | cons _ _ =>
        have : qPolyNormalise A = A := by rw [hPA]; exact (qPolyOfZPoly_isNormal csA da).symm
        simpa [hA] using this
    have hldArena : loadVal m i64 (ctx + 8#64) = some arena :=
      loadVal_cell64 (by framecalc using hctxFlat)
    refine ⟨arena, hldArena, ?_⟩
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, A, alloc, allocA, dRes, dA,
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R,
      hwf, harWf, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre; simp only [hneResA, ↓reduceIte]; framecalc using hctxFlat
    · dsimp only; intro rc ar1 alloc1 dRes1 m1 hrc har1 hExt1 hCons1 hNoR
      constructor
      · intro _ hm1
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1
        simp only [hneResA, ↓reduceIte] at hm1
        have hctx1 := qp_ctxPtrs_pack (by framecalc using hm1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar1 ⋆ _) m1)
        rw [← hadd0] at hctx1
        exact (hQ 1#64 st ar1 alloc1 dRes1 m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) har1
          hExt1 hCons1 (fun h => hNoR (by rw [hB0] at h; simpa using h))).1 rfl
          (by framecalc using hctx1)
      · intro _ hm1
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1
        simp only [hneResA, ↓reduceIte] at hm1
        have hctx1 := qp_ctxPtrs_pack (by framecalc using hm1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar1 ⋆ _) m1)
        exact (hQ 0#64 st ar1 alloc1 dRes1 m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) har1
          hExt1 hCons1 (fun h => hNoR (by rw [hB0] at h; simpa using h))).2 rfl
          (by framecalc using hctx1)
  -- Both la > 0 and lb > 0
  obtain ⟨maxlN, hmaxlDef⟩ : ∃ x : Nat, x = max csA.length csB.length := ⟨_, rfl⟩
  refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun maxl m0 => m0 = m ∧ maxl.toNat = maxlN)
    (fun _ maxl m0 hM0 => ?_) (fun Jmax hJmax => ?_)
  · rcases hM0 with ⟨rfl, hmaxlEq⟩
    have hldDa : loadVal m0 i64 (a + 8#64) = some hdA := loadVal_cell64 (by framecalc using hflatA)
    have hldDb : loadVal m0 i64 (b + 8#64) = some hdB := loadVal_cell64 (by framecalc using hflatAB)
    have hldArena : loadVal m0 i64 (ctx + 8#64) = some arena :=
      loadVal_cell64 (by framecalc using hctxFlat)
    obtain ⟨cRes0, hdRes0, n0, ws0, hn0le, hws0Len, hltRes0, hdomRes0, hflatRes⟩ :=
      fmpqPolySlotCap_withDom_unpack
        (by framecalc using hctxFlat : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ _) m0)
    have hbuf : (FlintArenaAt arena ar ⋆ WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dRes ⋆
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) m0 := by
      have hb := fmpqPolyBufAt_withDom_pack (p := res) (cPtr := cRes0) (hd := hdRes0) (n := n0)
        (ws := ws0) (D := dRes) (by omega) (by omega) (by simpa [hws0Len] using hdomRes0)
        (by simpa [hws0Len] using hflatRes)
      framecalc using hb
    wp_unfold; refine ⟨hdA, hldDa, hdB, hldDb, arena, hldArena, ?_⟩
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, n0, hdRes0, ws0, dRes, _, harWf, hbuf, ?_⟩
    dsimp only; intro rc1 ar1 ws1 dNew m1 hrc1 har1 hExt1 hCons1 hNoR
    constructor
    · intro _ hgeOld hgeMax _ hm1
      fbranch hfit0 hfitNz
      · exact absurd hfit0 (by decide)
      · rw [hmaxlEq] at hgeMax
        have hNoR' : max A.length B.length ≤ alloc →
            ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc := by
          intro hle
          obtain ⟨rfl, rfl, hwsEq⟩ := hNoR (by rw [hmaxlEq, hmaxlDef]; omega)
          exact ⟨rfl, rfl, by rw [hwsEq, hws0Len]⟩
        have hldPool : loadVal m1 i64 ctx = some pool := loadVal_cell64 (by framecalc using hm1)
        obtain ⟨cRes1, _, hltRes1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
          (by framecalc using hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws1) dNew ⋆ _) m1)
        refine ⟨pool, hldPool, ?_⟩
        refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (da : Int), (db : Int), _, hwf, hddA, hddB, by framecalc using hflat1, ?_⟩
        dsimp only; intro gH st2 m2 hwf2 hExt02 hgRes hm2
        fbranch hgOom hgOk
        · exact (hQ 0#64 st2 ar1 ws1.length dNew m2 (Or.inl rfl) hwf2 hExt02 har1 hExt1 hCons1
            hNoR').2 rfl (qp_alg_fail_slot_pack (n0 := n0) (wsF := ws1) (mF := m2)
              hExt02 (by omega) rfl hltRes1 hdNew (by framecalc using hm2))
        · have hgPos : 0 < Nat.gcd da db :=
            Nat.pos_of_ne_zero fun h => (by omega : da ≠ 0) (Nat.gcd_eq_zero_iff.mp h).1
          have hgDen : BigInt.Denotes st2 gH ((Nat.gcd da db : Nat) : Int) := by
            have h := hgRes.resolve_left hgOk
            simpa [Int.natAbs_natCast] using h
          -- Compute sa = db / g (or db if g = 1)
          refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun saH m3 =>
            ∃ st3 : PoolState, st3.Wf ∧ st2.Extends st3 ∧
              (saH = 0#64 ∨ BigInt.Denotes st3 saH ((db / Nat.gcd da db : Nat) : Int)) ∧
              (BiPool.At pool st3 ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
               cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 ws1 ⋆
               WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m3)
            (fun _ saH m3 hSa => ?_) (fun J hJ => ?_)
          · rcases hSa with ⟨st3, hwf3, hExt23, hsaRes, hm3⟩
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            -- Compute sb = da / g (or da if g = 1)
            refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun sbH m4 =>
              ∃ st4 : PoolState, st4.Wf ∧ st3.Extends st4 ∧
                (sbH = 0#64 ∨ BigInt.Denotes st4 sbH ((da / Nat.gcd da db : Nat) : Int)) ∧
                (BiPool.At pool st4 ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                 cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                 cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 ws1 ⋆
                 WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                 WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m4)
              (fun _ sbH m4 hSb => ?_) (fun J2 hJ2 => ?_)
            · rcases hSb with ⟨st4, hwf4, hExt34, hsbRes, hm4⟩
              have hgDef : Nat.gcd da db = Nat.gcd da db := rfl
              let g := Nat.gcd da db
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              have hFail4 : ∀ {stF : PoolState} {wsF : List (BitVec 64)} {mF : Mem 64},
                  stF.Wf → st.Extends stF → wsF.length = ws1.length →
                  (BiPool.At pool stF ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                   cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                   cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                   cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsF ⋆
                   WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                   WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF →
                  Q (0#64, ()) mF := by
                intro stF wsF mF hwfF hExtF hwsFL hmF
                exact (hQ 0#64 stF ar1 ws1.length dNew mF (Or.inl rfl) hwfF hExtF har1 hExt1 hCons1
                  hNoR').2 rfl (qp_alg_fail_slot_pack (n0 := n0) (wsF := wsF) (mF := mF)
                    hExtF (by omega) hwsFL hltRes1 hdNew hmF)
              wp_unfold
              fbranch hsaOom hsaOk
              · exact hFail4 hwf4 hExt04 rfl hm4
              fbranch hsbOom hsbOk
              · exact hFail4 hwf4 hExt04 rfl hm4
              have hsaDen : BigInt.Denotes st4 saH ((db / g : Nat) : Int) :=
                BigInt.Denotes.mono hExt34 (hsaRes.resolve_left hsaOk)
              have hsbDen : BigInt.Denotes st4 sbH ((da / g : Nat) : Int) :=
                hsbRes.resolve_left hsbOk
              refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
              refine ⟨st4, ((da / g : Nat) : Int), (db : Int), _, hwf4, hsbDen,
                BigInt.Denotes.mono hExt04 hddB, by framecalc using hm4, ?_⟩
              dsimp only; intro ndH st5 m5 hwf5 hExt45 hndRes hm5
              have hExt05 := PoolState.Extends.trans hExt04 hExt45
              fbranch hndOom hndOk
              · exact hFail4 hwf5 hExt05 rfl (by framecalc using hm5)
              have hndDen : BigInt.Denotes st5 ndH (((da / g) * db : Nat) : Int) := by
                have h := hndRes.resolve_left hndOk
                have : ((da / g : Nat) : Int) * (db : Int) = (((da / g) * db : Nat) : Int) := by
                  omega
                rwa [this] at h
              obtain ⟨csR, hcsRDef⟩ : ∃ x : FmpzPoly, x = (List.range maxlN).map fun i =>
                  csA.getD i 0 * ((db / g : Nat) : Int) + csB.getD i 0 * ((da / g : Nat) : Int) :=
                ⟨_, rfl⟩
              have hcsRLen : csR.length = maxlN := by rw [hcsRDef]; simp
              have hcsRGet : ∀ i, i < csR.length →
                  csR.getD i 0 = csA.getD i 0 * ((db / g : Nat) : Int) +
                    csB.getD i 0 * ((da / g : Nat) : Int) := by
                intro i hi; rw [list_getD_lt hi]
                simp only [hcsRDef, List.getElem_map, List.getElem_range]
              refine wp_loop_group (fun n xs mi =>
                ∃ (i : BitVec 64) (sti : PoolState) (wsI : List (BitVec 64)),
                  xs = (i, ()) ∧ maxlN - i.toNat = n ∧
                  sti.Wf ∧ st5.Extends sti ∧ i.toNat ≤ maxlN ∧ wsI.length = ws1.length ∧
                  BigIntListDenotes sti (wsI.take i.toNat) (csR.take i.toNat) ∧
                  (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                   cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                   cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                   cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
                   WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                   WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mi) ?_ ?_
              · intro Jloop n xs mi ih
                rcases xs with ⟨i, ⟨⟩⟩
                rintro ⟨i', sti, wsI, hxsEq, hnEq, hwfI, hExt5I, hile, hwsILen, hdenI, hmi⟩
                have hiEq' : i = i' := congrArg Prod.fst hxsEq; subst hiEq'
                have hBack : ∀ (iNext : BitVec 64) (mNext : Mem 64),
                    maxlN - iNext.toNat < maxlN - i.toNat →
                    (∃ (stN : PoolState) (wsN : List (BitVec 64)),
                      stN.Wf ∧ st5.Extends stN ∧ iNext.toNat ≤ maxlN ∧ wsN.length = ws1.length ∧
                      BigIntListDenotes stN (wsN.take iNext.toNat) (csR.take iNext.toNat) ∧
                      (BiPool.At pool stN ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                       cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                       cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                       cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsN ⋆
                       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mNext) →
                    Jloop (iNext, ()) mNext := fun iNext mNext hlt ⟨stN, wsN, hInv⟩ =>
                  ih (maxlN - iNext.toNat) (iNext, ()) mNext (hnEq ▸ hlt)
                    ⟨iNext, stN, wsN, rfl, rfl, hInv⟩
                have hExt0I := PoolState.Extends.trans hExt05 hExt5I
                have hExt4I := PoolState.Extends.trans hExt45 hExt5I
                wp_unfold
                fbranch hilt hige
                · rw [hmaxlEq] at hilt
                  -- Compute ta
                  refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun taH mA =>
                    ∃ stA : PoolState, stA.Wf ∧ sti.Extends stA ∧
                      (taH = 0#64 ∨ BigInt.Denotes stA taH
                        (csA.getD i.toNat 0 * ((db / Nat.gcd da db : Nat) : Int))) ∧
                      (BiPool.At pool stA ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                       cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                       cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                       cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
                       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mA)
                    (fun _ taH mA hTa => ?_) (fun Jta hJta => ?_)
                  · rcases hTa with ⟨stA, hwfA, hExtIA, htaRes, hmA⟩
                    have hExt0A := PoolState.Extends.trans hExt0I hExtIA
                    have hExt4A := PoolState.Extends.trans hExt4I hExtIA
                    -- Compute tb
                    refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun tbH mB =>
                      ∃ stB : PoolState, stB.Wf ∧ stA.Extends stB ∧
                        (tbH = 0#64 ∨ BigInt.Denotes stB tbH
                          (csB.getD i.toNat 0 * ((da / Nat.gcd da db : Nat) : Int))) ∧
                        (BiPool.At pool stB ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                         cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                         cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                         cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
                         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mB)
                      (fun _ tbH mB hTb => ?_) (fun Jtb hJtb => ?_)
                    · rcases hTb with ⟨stB, hwfB, hExtAB, htbRes, hmB⟩
                      have hExt0B := PoolState.Extends.trans hExt0A hExtAB
                      have hExt5B :=
                        PoolState.Extends.trans hExt5I (PoolState.Extends.trans hExtIA hExtAB)
                      wp_unfold
                      fbranch htaOom htaOk
                      · exact hFail4 hwfB hExt0B hwsILen hmB
                      fbranch htbOom htbOk
                      · exact hFail4 hwfB hExt0B hwsILen hmB
                      have htaDen := BigInt.Denotes.mono hExtAB (htaRes.resolve_left htaOk)
                      have htbDen := htbRes.resolve_left htbOk
                      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
                      refine ⟨stB, csA.getD i.toNat 0 * ((db / g : Nat) : Int),
                        csB.getD i.toNat 0 * ((da / g : Nat) : Int), _, hwfB, htaDen, htbDen,
                        by framecalc using hmB, ?_⟩
                      dsimp only; intro sH stC mC hwfC hExtBC hsRes hmC
                      have hExt0C := PoolState.Extends.trans hExt0B hExtBC
                      have hExt5C := PoolState.Extends.trans hExt5B hExtBC
                      fbranch hsOom hsOk
                      · exact hFail4 hwfC hExt0C hwsILen (by framecalc using hmC)
                      have hsDen := hsRes.resolve_left hsOk
                      have hldPRes : loadVal mC i64 res = some cRes1 :=
                        loadVal_cell64 (by framecalc using hmC)
                      obtain ⟨hstI, hmD⟩ := qp_array64_store_idx (i := i) (v := sH) (by omega)
                        (by framecalc using hmC : (array64 cRes1 wsI ⋆ _) mC)
                      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      wp_unfold; refine ⟨cRes1, hldPRes, hstI, ?_⟩
                      refine hBack (i + 1#64) _ (by omega) ⟨stC, wsI.set i.toNat sH, hwfC, hExt5C,
                        by omega, by simp [hwsILen], ?_, by framecalc using hmD⟩
                      rw [hi1]
                      exact qp_alg_take_set_step
                        (PoolState.Extends.trans hExtIA (PoolState.Extends.trans hExtAB hExtBC))
                        (by omega) (by rw [hcsRLen]; exact hilt) hdenI
                        (by simp only [hcsRDef, List.getElem_map, List.getElem_range]; exact hsDen)
                    · -- Compute tb = (i < lb) ? bi_mul(pool, b->coeffs[i], sb) : BI_ZERO
                      fbranch hiLtB hiGeB
                      · rw [hlbNat] at hiLtB
                        obtain ⟨cB', vB, hldPB, hldBi, hBiDen⟩ :=
                          qp_alg_load_coeff hExt0A hdb hnB hzB hgB hPB hiLtB
                            (by framecalc using hmA :
                              (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) mA)
                        refine ⟨cB', hldPB, vB, hldBi, ?_⟩
                        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                        refine ⟨stA, csB.getD i.toNat 0, ((da / g : Nat) : Int), _, hwfA, hBiDen,
                          BigInt.Denotes.mono hExt4A hsbDen, by framecalc using hmA, ?_⟩
                        dsimp only; intro tbH stB mB hwfB hExtAB htbRes hmB
                        exact hJtb tbH mB ⟨stB, hwfB, hExtAB, htbRes, by framecalc using hmB⟩
                      · rw [hlbNat] at hiGeB
                        refine hJtb 1#64 mA ⟨stA, hwfA, PoolState.Extends.refl stA, Or.inr ?_, hmA⟩
                        rw [list_getD_eq_zero_of_le hiGeB, Int.zero_mul]
                        exact BigInt.Denotes.zero stA
                  · -- Compute ta = (i < la) ? bi_mul(pool, a->coeffs[i], sa) : BI_ZERO
                    fbranch hiLtA hiGeA
                    · rw [hlaNat] at hiLtA
                      obtain ⟨cA', vA, hldPA, hldAi, hAiDen⟩ :=
                        qp_alg_load_coeff hExt0I hda hnA hzA hgA hPA hiLtA
                          (by framecalc using hmi :
                            (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mi)
                      refine ⟨cA', hldPA, vA, hldAi, ?_⟩
                      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                      refine ⟨sti, csA.getD i.toNat 0, ((db / g : Nat) : Int), _, hwfI, hAiDen,
                        BigInt.Denotes.mono hExt4I hsaDen, by framecalc using hmi, ?_⟩
                      dsimp only; intro taH stA mA hwfA hExtIA htaRes hmA
                      exact hJta taH mA ⟨stA, hwfA, hExtIA, htaRes, by framecalc using hmA⟩
                    · rw [hlaNat] at hiGeA
                      refine hJta 1#64 mi ⟨sti, hwfI, PoolState.Extends.refl sti, Or.inr ?_, hmi⟩
                      rw [list_getD_eq_zero_of_le hiGeA, Int.zero_mul]
                      exact BigInt.Denotes.zero sti
                · -- Loop exit: store den = new_den, length = maxl, call canonicalise
                  rw [hmaxlEq] at hige
                  have hiEq : i.toNat = maxlN := by omega
                  rw [hiEq, show csR.take maxlN = csR from
                    List.take_of_length_le (by omega)] at hdenI
                  have haddMath := fmpq_poly_add_raw (csA := csA) (csB := csB) hda hdb
                    (by rw [hcsRLen, hmaxlDef]) hcsRGet
                  obtain ⟨hstD, hstL, hraw⟩ := qp_alg_pack_raw haddMath.1 hcsRLen hmaxlEq
                    (by omega) hwsILen hltRes1 hdenI (BigInt.Denotes.mono hExt5I hndDen) hdNew hmi
                  refine ⟨hstD, hstL, ?_⟩
                  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
                  refine ⟨sti, csR, (((da / g) * db : Nat) : Int), ws1.length, dNew, _, hwfI,
                    by framecalc using hraw, ?_⟩
                  dsimp only; intro rc2 stF mF hrc2 hwfF hExtIF
                  have hExt0F := PoolState.Extends.trans hExt0I hExtIF
                  constructor
                  · intro _ hmF
                    have hPeq : qPolyNormalise (csR.map fun c : Int =>
                        (c : Rat) / ((((da / g) * db : Nat) : Int) : Rat)) = qPolyAdd A B := by
                      have hfn : (fun c : Int =>
                          (c : Rat) / ((((da / g) * db : Nat) : Int) : Rat)) =
                          (fun c : Int =>
                          (c : Rat) / (((da / Nat.gcd da db) * db : Nat) : Rat)) := by
                        funext c; rw [rat_intCast_natCast]
                      rw [hfn, hPA, hPB]; exact haddMath.2
                    rw [hPeq] at hmF
                    exact (hQ 1#64 stF ar1 ws1.length dNew mF (Or.inr rfl) hwfF hExt0F har1 hExt1
                      hCons1 hNoR').1 rfl (qp_alg_post_can_pack hExt0F (by framecalc using hmF))
                  · intro _ hmF
                    exact (hQ 0#64 stF ar1 ws1.length dNew mF (Or.inl rfl) hwfF hExt0F har1 hExt1
                      hCons1 hNoR').2 rfl (qp_alg_post_can_pack hExt0F (by framecalc using hmF))
              · intro Jloop hJloop; wp_unfold
                exact hJloop (maxlN - (0#64).toNat) (0#64, ()) m5 ⟨0#64, st5, ws1, rfl, rfl, hwf5,
                  PoolState.Extends.refl st5, Nat.zero_le _, rfl,
                  by simp [BigIntListDenotes], by framecalc using hm5⟩
            · -- Compute sb = (g == BI_ONE) ? da : bi_divmod(pool, da, g, NULL)
              fbranch hg1 hgNe1
              · have hgEq1 : Nat.gcd da db = 1 := by
                  have := (BigInt.Denotes.eq_three_iff (BigInt.Denotes.mono hExt23 hgDen)).mp hg1
                  omega
                refine hJ2 hdA m3 ⟨st3, hwf3, PoolState.Extends.refl st3, Or.inr ?_, hm3⟩
                rw [hgEq1, Nat.div_one]; exact BigInt.Denotes.mono hExt03 hddA
              · refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
                refine ⟨st3, (da : Int), ((Nat.gcd da db : Nat) : Int), 0#64, _, hwf3,
                  BigInt.Denotes.mono hExt03 hddA, BigInt.Denotes.mono hExt23 hgDen,
                  by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte];
                     framecalc using hm3, ?_⟩
                dsimp only; intro sbH _ st4 m4 hwf4 hExt34 hdivRes hm4
                simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm4
                refine hJ2 sbH m4 ⟨st4, hwf4, hExt34, ?_, by framecalc using hm4⟩
                rcases hdivRes with h | ⟨_, hqd, _⟩
                · exact Or.inl h
                · exact Or.inr hqd
          · -- Compute sa = (g == BI_ONE) ? db : bi_divmod(pool, db, g, NULL)
            fbranch hg1 hgNe1
            · have hgEq1 : Nat.gcd da db = 1 := by
                have := (BigInt.Denotes.eq_three_iff hgDen).mp hg1; omega
              refine hJ hdB m2
                ⟨st2, hwf2, PoolState.Extends.refl st2, Or.inr ?_, by framecalc using hm2⟩
              rw [hgEq1, Nat.div_one]; exact BigInt.Denotes.mono hExt02 hddB
            · refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, (db : Int), ((Nat.gcd da db : Nat) : Int), 0#64, _, hwf2,
                BigInt.Denotes.mono hExt02 hddB, hgDen,
                by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte];
                   framecalc using hm2, ?_⟩
              dsimp only; intro saH _ st3 m3 hwf3 hExt23 hdivRes hm3
              simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm3
              refine hJ saH m3 ⟨st3, hwf3, hExt23, ?_, by framecalc using hm3⟩
              rcases hdivRes with h | ⟨_, hqd, _⟩
              · exact Or.inl h
              · exact Or.inr hqd
    · intro _ harEq hdEq hm1
      subst harEq; subst hdEq
      fbranch hfit0 hfitNz
      · have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
          (by framecalc using hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dNew ⋆ _) m1)
        rw [hws0Len] at hsp
        have hctx1 := qp_ctxPtrs_pack (by framecalc using hsp :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar1 ⋆ _) m1)
        exact (hQ 0#64 st ar1 alloc dNew m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
          (ArenaState.Extends.refl ar1) (ArenaState.Conserves.refl ar1 dNew)
          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (by framecalc using hctx1)
      · exact absurd rfl hfitNz
  · -- Compute maxl = (la > lb) ? la : lb
    fbranch hgt hle
    · rw [hlaNat, hlbNat] at hgt
      exact hJmax (BitVec.ofNat 64 csA.length) m ⟨rfl, by rw [hlaNat, hmaxlDef]; omega⟩
    · rw [hlaNat, hlbNat] at hle
      exact hJmax (BitVec.ofNat 64 csB.length) m ⟨rfl, by rw [hlbNat, hmaxlDef]; omega⟩

/-- `fmpq_poly_add`: `Spec/Poly.lean` corollary. -/
theorem fmpq_poly_add_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAdd : Γ.Has "bi_add" biAddOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyAddSpec xs m Q X → Func.wp Γ fmpq_poly_add.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, h1⟩ :=
    qp_ctxAt_to_ptrs (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨alloc, h2⟩ := qp_slot_withDom_to_cap
    (by framecalc using h1 : (WithDom (FmpqPolySlot res) dRes ⋆ _) m)
  obtain ⟨allocA, dA, h3⟩ := qp_at_to_withDom_atCap
    (by framecalc using h2 : (FmpqPolyAt st a A ⋆ _) m)
  obtain ⟨allocB, dB, h4⟩ := qp_at_to_withDom_atCap
    (by framecalc using h3 : (FmpqPolyAt st b B ⋆ _) m)
  exact fmpq_poly_add_cap_wp Γ hSet hFit hGcd hDiv hMul hAdd hCan (ctx, res, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
     by framecalc using h4, fun rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hAExt hCons _ =>
      ⟨fun h1' hm' => (hQ rc st' ar' dRes' m' hrc hwf' hExt har' hAExt hCons).1 h1'
        (by
          have m1 := qp_ctxPtrs_to_at
            (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
          have m2 := qp_withDom_atCap_to_withDom_at
            (by framecalc using m1 : (WithDom (FmpqPolyAtCap st' res _ alloc') dRes' ⋆ _) m')
          have m3 := qp_withDom_atCap_to_at
            (by framecalc using m2 : (WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆ _) m')
          have m4 := qp_withDom_atCap_to_at
            (by framecalc using m3 : (WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ _) m')
          framecalc using m4),
       fun h0' hm' => (hQ rc st' ar' dRes' m' hrc hwf' hExt har' hAExt hCons).2 h0'
        (by
          have m1 := qp_ctxPtrs_to_at
            (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
          have m2 := qp_withDom_slotCap_to_withDom_slot
            (by framecalc using m1 : (WithDom (FmpqPolySlotCap res alloc') dRes' ⋆ _) m')
          have m3 := qp_withDom_atCap_to_at
            (by framecalc using m2 : (WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆ _) m')
          have m4 := qp_withDom_atCap_to_at
            (by framecalc using m3 : (WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ _) m')
          framecalc using m4)⟩⟩

theorem fmpq_poly_add_full_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAdd : Γ.Has "bi_add" biAddOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyAddFullSpec xs m Q X → Func.wp Γ fmpq_poly_add.body xs m Q X :=
  Spec.impl_or (fmpq_poly_add_wp Γ hSet hFit hGcd hDiv hMul hAdd hCan)
    (fmpq_poly_add_cap_wp Γ hSet hFit hGcd hDiv hMul hAdd hCan)

/-- `fmpq_poly_sub(ctx, res, a, b) -> {0, 1}` (capacity-and-`ctx`-pointer-preserving mode). -/
theorem fmpq_poly_sub_cap_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hSub : Γ.Has "bi_sub" biSubOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolySubCapSpec xs m Q X → Func.wp Γ fmpq_poly_sub.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf, hm, hQ⟩
  have hneResA : res ≠ a := qp_slotCap_atCap_ne (by framecalc using hm :
    (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  have hneResB : res ≠ b := qp_slotCap_atCap_ne (by framecalc using hm :
    (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  obtain ⟨csA, da, cA, hdA, hsA, tailA, hda, hnA, hzA, hgA, hPA, hPlA, hlenA, halA, hltA,
    hdenA, hddA, hdA', hflatA⟩ := fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  obtain ⟨csB, db, cB, hdB, hsB, tailB, hdb, hnB, hzB, hgB, hPB, hPlB, hlenB, halB, hltB,
    hdenB, hddB, hdB', hflatAB⟩ := fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  have hctxFlat := qp_ctxPtrs_unpack (by framecalc using hm :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldLa : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    loadVal_cell64 (by framecalc using hflatA)
  have hldLb : loadVal m i64 (b + 16#64) = some (BitVec.ofNat 64 csB.length) :=
    loadVal_cell64 (by framecalc using hflatAB)
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_sub, fmpq_poly_sub_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLa, BitVec.ofNat 64 csB.length, hldLb, ?_⟩
  fbranch hlb0 hlbNz
  · have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlb0; rw [hlbNat] at this; omega)
    have hsub0 : qPolySub A B = A := by
      rw [hB0]; unfold qPolySub qPolyNeg qPolyAdd qPolyAddRaw
      simp only [List.map_nil, qPolyNormalise]
      cases hA : A with | nil => rfl | cons _ _ =>
        have : qPolyNormalise A = A := by rw [hPA]; exact (qPolyOfZPoly_isNormal csA da).symm
        simpa [hA] using this
    have hldArena : loadVal m i64 (ctx + 8#64) = some arena :=
      loadVal_cell64 (by framecalc using hctxFlat)
    refine ⟨arena, hldArena, ?_⟩
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, A, alloc, allocA, dRes, dA,
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R,
      hwf, harWf, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre; simp only [hneResA, ↓reduceIte]; framecalc using hctxFlat
    · dsimp only; intro rc ar1 alloc1 dRes1 m1 hrc har1 hExt1 hCons1 hNoR
      constructor
      · intro _ hm1
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1
        simp only [hneResA, ↓reduceIte] at hm1
        have hctx1 := qp_ctxPtrs_pack (by framecalc using hm1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar1 ⋆ _) m1)
        rw [← hsub0] at hctx1
        exact (hQ 1#64 st ar1 alloc1 dRes1 m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) har1
          hExt1 hCons1 (fun h => hNoR (by rw [hB0] at h; simpa using h))).1 rfl
          (by framecalc using hctx1)
      · intro _ hm1
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1
        simp only [hneResA, ↓reduceIte] at hm1
        have hctx1 := qp_ctxPtrs_pack (by framecalc using hm1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar1 ⋆ _) m1)
        exact (hQ 0#64 st ar1 alloc1 dRes1 m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) har1
          hExt1 hCons1 (fun h => hNoR (by rw [hB0] at h; simpa using h))).2 rfl
          (by framecalc using hctx1)
  fbranch hla0 hlaNz
  · have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hla0; rw [hlaNat] at this; omega)
    have hsub0 : qPolySub A B = qPolyNeg B := by
      rw [hA0]; unfold qPolySub qPolyAdd qPolyAddRaw; exact (qPolyIsNormal_neg B).symm
    refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st, ar, B, alloc, allocB, dRes, dB,
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R, hwf, harWf, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre; simp only [hneResB, ↓reduceIte]; framecalc using hm
    · dsimp only; intro rc st1 ar1 alloc1 dRes1 m1 hrc hwf1 hExt1 har1 hAExt1 hCons1 hNoR
      constructor
      · intro _ hm1
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1
        simp only [hneResB, ↓reduceIte] at hm1
        rw [← hsub0] at hm1
        have hm1A := sep_mono (P' := WithDom (FmpqPolyAtCap st1 a A allocA) dA)
          (fun _ h => ⟨FmpqPolyAtCap.mono hExt1 h.1, h.2⟩)
          (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m1)
        exact (hQ 1#64 st1 ar1 alloc1 dRes1 m1 (Or.inr rfl) hwf1 hExt1 har1 hAExt1 hCons1
          (fun h => hNoR (by rw [hA0] at h; simpa using h))).1 rfl (by framecalc using hm1A)
      · intro _ hm1
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1
        simp only [hneResB, ↓reduceIte] at hm1
        have hm1A := sep_mono (P' := WithDom (FmpqPolyAtCap st1 a A allocA) dA)
          (fun _ h => ⟨FmpqPolyAtCap.mono hExt1 h.1, h.2⟩)
          (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m1)
        exact (hQ 0#64 st1 ar1 alloc1 dRes1 m1 (Or.inl rfl) hwf1 hExt1 har1 hAExt1 hCons1
          (fun h => hNoR (by rw [hA0] at h; simpa using h))).2 rfl (by framecalc using hm1A)
  -- Both la > 0 and lb > 0 (mirror of fmpq_poly_add with bi_sub)
  obtain ⟨maxlN, hmaxlDef⟩ : ∃ x : Nat, x = max csA.length csB.length := ⟨_, rfl⟩
  refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun maxl m0 => m0 = m ∧ maxl.toNat = maxlN)
    (fun _ maxl m0 hM0 => ?_) (fun Jmax hJmax => ?_)
  · rcases hM0 with ⟨rfl, hmaxlEq⟩
    have hldDa : loadVal m0 i64 (a + 8#64) = some hdA := loadVal_cell64 (by framecalc using hflatA)
    have hldDb : loadVal m0 i64 (b + 8#64) = some hdB := loadVal_cell64 (by framecalc using hflatAB)
    have hldArena : loadVal m0 i64 (ctx + 8#64) = some arena :=
      loadVal_cell64 (by framecalc using hctxFlat)
    obtain ⟨cRes0, hdRes0, n0, ws0, hn0le, hws0Len, hltRes0, hdomRes0, hflatRes⟩ :=
      fmpqPolySlotCap_withDom_unpack
        (by framecalc using hctxFlat : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ _) m0)
    have hbuf : (FlintArenaAt arena ar ⋆ WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dRes ⋆
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) m0 := by
      have hb := fmpqPolyBufAt_withDom_pack (p := res) (cPtr := cRes0) (hd := hdRes0) (n := n0)
        (ws := ws0) (D := dRes) (by omega) (by omega) (by simpa [hws0Len] using hdomRes0)
        (by simpa [hws0Len] using hflatRes)
      framecalc using hb
    wp_unfold; refine ⟨hdA, hldDa, hdB, hldDb, arena, hldArena, ?_⟩
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, n0, hdRes0, ws0, dRes, _, harWf, hbuf, ?_⟩
    dsimp only; intro rc1 ar1 ws1 dNew m1 hrc1 har1 hExt1 hCons1 hNoR
    constructor
    · intro _ hgeOld hgeMax _ hm1
      fbranch hfit0 hfitNz
      · exact absurd hfit0 (by decide)
      · rw [hmaxlEq] at hgeMax
        have hNoR' : max A.length B.length ≤ alloc →
            ar1 = ar ∧ dNew = dRes ∧ ws1.length = alloc := by
          intro hle
          obtain ⟨rfl, rfl, hwsEq⟩ := hNoR (by rw [hmaxlEq, hmaxlDef]; omega)
          exact ⟨rfl, rfl, by rw [hwsEq, hws0Len]⟩
        have hldPool : loadVal m1 i64 ctx = some pool := loadVal_cell64 (by framecalc using hm1)
        obtain ⟨cRes1, _, hltRes1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
          (by framecalc using hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws1) dNew ⋆ _) m1)
        refine ⟨pool, hldPool, ?_⟩
        refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (da : Int), (db : Int), _, hwf, hddA, hddB, by framecalc using hflat1, ?_⟩
        dsimp only; intro gH st2 m2 hwf2 hExt02 hgRes hm2
        fbranch hgOom hgOk
        · exact (hQ 0#64 st2 ar1 ws1.length dNew m2 (Or.inl rfl) hwf2 hExt02 har1 hExt1 hCons1
            hNoR').2 rfl (qp_alg_fail_slot_pack (n0 := n0) (wsF := ws1) (mF := m2)
              hExt02 (by omega) rfl hltRes1 hdNew (by framecalc using hm2))
        · have hgPos : 0 < Nat.gcd da db :=
            Nat.pos_of_ne_zero fun h => (by omega : da ≠ 0) (Nat.gcd_eq_zero_iff.mp h).1
          have hgDen : BigInt.Denotes st2 gH ((Nat.gcd da db : Nat) : Int) := by
            have h := hgRes.resolve_left hgOk
            simpa [Int.natAbs_natCast] using h
          refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun saH m3 =>
            ∃ st3 : PoolState, st3.Wf ∧ st2.Extends st3 ∧
              (saH = 0#64 ∨ BigInt.Denotes st3 saH ((db / Nat.gcd da db : Nat) : Int)) ∧
              (BiPool.At pool st3 ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
               cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 ws1 ⋆
               WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m3)
            (fun _ saH m3 hSa => ?_) (fun J hJ => ?_)
          · rcases hSa with ⟨st3, hwf3, hExt23, hsaRes, hm3⟩
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun sbH m4 =>
              ∃ st4 : PoolState, st4.Wf ∧ st3.Extends st4 ∧
                (sbH = 0#64 ∨ BigInt.Denotes st4 sbH ((da / Nat.gcd da db : Nat) : Int)) ∧
                (BiPool.At pool st4 ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                 cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                 cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 ws1 ⋆
                 WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                 WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m4)
              (fun _ sbH m4 hSb => ?_) (fun J2 hJ2 => ?_)
            · rcases hSb with ⟨st4, hwf4, hExt34, hsbRes, hm4⟩
              have hgDef : Nat.gcd da db = Nat.gcd da db := rfl
              let g := Nat.gcd da db
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              have hFail4 : ∀ {stF : PoolState} {wsF : List (BitVec 64)} {mF : Mem 64},
                  stF.Wf → st.Extends stF → wsF.length = ws1.length →
                  (BiPool.At pool stF ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                   cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                   cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                   cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsF ⋆
                   WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                   WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF →
                  Q (0#64, ()) mF := by
                intro stF wsF mF hwfF hExtF hwsFL hmF
                exact (hQ 0#64 stF ar1 ws1.length dNew mF (Or.inl rfl) hwfF hExtF har1 hExt1 hCons1
                  hNoR').2 rfl (qp_alg_fail_slot_pack (n0 := n0) (wsF := wsF) (mF := mF)
                    hExtF (by omega) hwsFL hltRes1 hdNew hmF)
              wp_unfold
              fbranch hsaOom hsaOk
              · exact hFail4 hwf4 hExt04 rfl hm4
              fbranch hsbOom hsbOk
              · exact hFail4 hwf4 hExt04 rfl hm4
              have hsaDen : BigInt.Denotes st4 saH ((db / g : Nat) : Int) :=
                BigInt.Denotes.mono hExt34 (hsaRes.resolve_left hsaOk)
              have hsbDen : BigInt.Denotes st4 sbH ((da / g : Nat) : Int) :=
                hsbRes.resolve_left hsbOk
              refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
              refine ⟨st4, ((da / g : Nat) : Int), (db : Int), _, hwf4, hsbDen,
                BigInt.Denotes.mono hExt04 hddB, by framecalc using hm4, ?_⟩
              dsimp only; intro ndH st5 m5 hwf5 hExt45 hndRes hm5
              have hExt05 := PoolState.Extends.trans hExt04 hExt45
              fbranch hndOom hndOk
              · exact hFail4 hwf5 hExt05 rfl (by framecalc using hm5)
              have hndDen : BigInt.Denotes st5 ndH (((da / g) * db : Nat) : Int) := by
                have h := hndRes.resolve_left hndOk
                have : ((da / g : Nat) : Int) * (db : Int) = (((da / g) * db : Nat) : Int) := by
                  omega
                rwa [this] at h
              obtain ⟨csR, hcsRDef⟩ : ∃ x : FmpzPoly, x = (List.range maxlN).map fun i =>
                  csA.getD i 0 * ((db / g : Nat) : Int) - csB.getD i 0 * ((da / g : Nat) : Int) :=
                ⟨_, rfl⟩
              have hcsRLen : csR.length = maxlN := by rw [hcsRDef]; simp
              have hcsRGet : ∀ i, i < csR.length →
                  csR.getD i 0 = csA.getD i 0 * ((db / g : Nat) : Int) -
                    csB.getD i 0 * ((da / g : Nat) : Int) := by
                intro i hi; rw [list_getD_lt hi]
                simp only [hcsRDef, List.getElem_map, List.getElem_range]
              refine wp_loop_group (fun n xs mi =>
                ∃ (i : BitVec 64) (sti : PoolState) (wsI : List (BitVec 64)),
                  xs = (i, ()) ∧ maxlN - i.toNat = n ∧
                  sti.Wf ∧ st5.Extends sti ∧ i.toNat ≤ maxlN ∧ wsI.length = ws1.length ∧
                  BigIntListDenotes sti (wsI.take i.toNat) (csR.take i.toNat) ∧
                  (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                   cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                   cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                   cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
                   WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                   WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mi) ?_ ?_
              · intro Jloop n xs mi ih
                rcases xs with ⟨i, ⟨⟩⟩
                rintro ⟨i', sti, wsI, hxsEq, hnEq, hwfI, hExt5I, hile, hwsILen, hdenI, hmi⟩
                have hiEq' : i = i' := congrArg Prod.fst hxsEq; subst hiEq'
                have hBack : ∀ (iNext : BitVec 64) (mNext : Mem 64),
                    maxlN - iNext.toNat < maxlN - i.toNat →
                    (∃ (stN : PoolState) (wsN : List (BitVec 64)),
                      stN.Wf ∧ st5.Extends stN ∧ iNext.toNat ≤ maxlN ∧ wsN.length = ws1.length ∧
                      BigIntListDenotes stN (wsN.take iNext.toNat) (csR.take iNext.toNat) ∧
                      (BiPool.At pool stN ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                       cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                       cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                       cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsN ⋆
                       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mNext) →
                    Jloop (iNext, ()) mNext := fun iNext mNext hlt ⟨stN, wsN, hInv⟩ =>
                  ih (maxlN - iNext.toNat) (iNext, ()) mNext (hnEq ▸ hlt)
                    ⟨iNext, stN, wsN, rfl, rfl, hInv⟩
                have hExt0I := PoolState.Extends.trans hExt05 hExt5I
                have hExt4I := PoolState.Extends.trans hExt45 hExt5I
                wp_unfold
                fbranch hilt hige
                · rw [hmaxlEq] at hilt
                  refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun taH mA =>
                    ∃ stA : PoolState, stA.Wf ∧ sti.Extends stA ∧
                      (taH = 0#64 ∨ BigInt.Denotes stA taH
                        (csA.getD i.toNat 0 * ((db / Nat.gcd da db : Nat) : Int))) ∧
                      (BiPool.At pool stA ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                       cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                       cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                       cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
                       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mA)
                    (fun _ taH mA hTa => ?_) (fun Jta hJta => ?_)
                  · rcases hTa with ⟨stA, hwfA, hExtIA, htaRes, hmA⟩
                    have hExt0A := PoolState.Extends.trans hExt0I hExtIA
                    have hExt4A := PoolState.Extends.trans hExt4I hExtIA
                    refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun tbH mB =>
                      ∃ stB : PoolState, stB.Wf ∧ stA.Extends stB ∧
                        (tbH = 0#64 ∨ BigInt.Denotes stB tbH
                          (csB.getD i.toNat 0 * ((da / Nat.gcd da db : Nat) : Int))) ∧
                        (BiPool.At pool stB ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                         cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                         cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                         cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
                         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mB)
                      (fun _ tbH mB hTb => ?_) (fun Jtb hJtb => ?_)
                    · rcases hTb with ⟨stB, hwfB, hExtAB, htbRes, hmB⟩
                      have hExt0B := PoolState.Extends.trans hExt0A hExtAB
                      have hExt5B :=
                        PoolState.Extends.trans hExt5I (PoolState.Extends.trans hExtIA hExtAB)
                      wp_unfold
                      fbranch htaOom htaOk
                      · exact hFail4 hwfB hExt0B hwsILen hmB
                      fbranch htbOom htbOk
                      · exact hFail4 hwfB hExt0B hwsILen hmB
                      have htaDen := BigInt.Denotes.mono hExtAB (htaRes.resolve_left htaOk)
                      have htbDen := htbRes.resolve_left htbOk
                      refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
                      refine ⟨stB, csA.getD i.toNat 0 * ((db / g : Nat) : Int),
                        csB.getD i.toNat 0 * ((da / g : Nat) : Int), _, hwfB, htaDen, htbDen,
                        by framecalc using hmB, ?_⟩
                      dsimp only; intro dH stC mC hwfC hExtBC hdRes hmC
                      have hExt0C := PoolState.Extends.trans hExt0B hExtBC
                      have hExt5C := PoolState.Extends.trans hExt5B hExtBC
                      fbranch hdOom hdOk
                      · exact hFail4 hwfC hExt0C hwsILen (by framecalc using hmC)
                      have hdDen := hdRes.resolve_left hdOk
                      have hldPRes : loadVal mC i64 res = some cRes1 :=
                        loadVal_cell64 (by framecalc using hmC)
                      obtain ⟨hstI, hmD⟩ := qp_array64_store_idx (i := i) (v := dH) (by omega)
                        (by framecalc using hmC : (array64 cRes1 wsI ⋆ _) mC)
                      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      wp_unfold; refine ⟨cRes1, hldPRes, hstI, ?_⟩
                      refine hBack (i + 1#64) _ (by omega) ⟨stC, wsI.set i.toNat dH, hwfC, hExt5C,
                        by omega, by simp [hwsILen], ?_, by framecalc using hmD⟩
                      rw [hi1]
                      exact qp_alg_take_set_step
                        (PoolState.Extends.trans hExtIA (PoolState.Extends.trans hExtAB hExtBC))
                        (by omega) (by rw [hcsRLen]; exact hilt) hdenI
                        (by simp only [hcsRDef, List.getElem_map, List.getElem_range]; exact hdDen)
                    · fbranch hiLtB hiGeB
                      · rw [hlbNat] at hiLtB
                        obtain ⟨cB', vB, hldPB, hldBi, hBiDen⟩ :=
                          qp_alg_load_coeff hExt0A hdb hnB hzB hgB hPB hiLtB
                            (by framecalc using hmA :
                              (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) mA)
                        refine ⟨cB', hldPB, vB, hldBi, ?_⟩
                        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                        refine ⟨stA, csB.getD i.toNat 0, ((da / g : Nat) : Int), _, hwfA, hBiDen,
                          BigInt.Denotes.mono hExt4A hsbDen, by framecalc using hmA, ?_⟩
                        dsimp only; intro tbH stB mB hwfB hExtAB htbRes hmB
                        exact hJtb tbH mB ⟨stB, hwfB, hExtAB, htbRes, by framecalc using hmB⟩
                      · rw [hlbNat] at hiGeB
                        refine hJtb 1#64 mA ⟨stA, hwfA, PoolState.Extends.refl stA, Or.inr ?_, hmA⟩
                        rw [list_getD_eq_zero_of_le hiGeB, Int.zero_mul]
                        exact BigInt.Denotes.zero stA
                  · fbranch hiLtA hiGeA
                    · rw [hlaNat] at hiLtA
                      obtain ⟨cA', vA, hldPA, hldAi, hAiDen⟩ :=
                        qp_alg_load_coeff hExt0I hda hnA hzA hgA hPA hiLtA
                          (by framecalc using hmi :
                            (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mi)
                      refine ⟨cA', hldPA, vA, hldAi, ?_⟩
                      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                      refine ⟨sti, csA.getD i.toNat 0, ((db / g : Nat) : Int), _, hwfI, hAiDen,
                        BigInt.Denotes.mono hExt4I hsaDen, by framecalc using hmi, ?_⟩
                      dsimp only; intro taH stA mA hwfA hExtIA htaRes hmA
                      exact hJta taH mA ⟨stA, hwfA, hExtIA, htaRes, by framecalc using hmA⟩
                    · rw [hlaNat] at hiGeA
                      refine hJta 1#64 mi ⟨sti, hwfI, PoolState.Extends.refl sti, Or.inr ?_, hmi⟩
                      rw [list_getD_eq_zero_of_le hiGeA, Int.zero_mul]
                      exact BigInt.Denotes.zero sti
                · rw [hmaxlEq] at hige
                  have hiEq : i.toNat = maxlN := by omega
                  rw [hiEq, show csR.take maxlN = csR from
                    List.take_of_length_le (by omega)] at hdenI
                  have hsubMath := fmpq_poly_sub_raw (csA := csA) (csB := csB) hda hdb
                    (by rw [hcsRLen, hmaxlDef]) hcsRGet
                  obtain ⟨hstD, hstL, hraw⟩ := qp_alg_pack_raw hsubMath.1 hcsRLen hmaxlEq
                    (by omega) hwsILen hltRes1 hdenI (BigInt.Denotes.mono hExt5I hndDen) hdNew hmi
                  refine ⟨hstD, hstL, ?_⟩
                  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
                  refine ⟨sti, csR, (((da / g) * db : Nat) : Int), ws1.length, dNew, _, hwfI,
                    by framecalc using hraw, ?_⟩
                  dsimp only; intro rc2 stF mF hrc2 hwfF hExtIF
                  have hExt0F := PoolState.Extends.trans hExt0I hExtIF
                  constructor
                  · intro _ hmF
                    have hPeq : qPolyNormalise (csR.map fun c : Int =>
                        (c : Rat) / ((((da / g) * db : Nat) : Int) : Rat)) = qPolySub A B := by
                      have hfn : (fun c : Int =>
                          (c : Rat) / ((((da / g) * db : Nat) : Int) : Rat)) =
                          (fun c : Int =>
                          (c : Rat) / (((da / Nat.gcd da db) * db : Nat) : Rat)) := by
                        funext c; rw [rat_intCast_natCast]
                      rw [hfn, hPA, hPB]; exact hsubMath.2
                    rw [hPeq] at hmF
                    exact (hQ 1#64 stF ar1 ws1.length dNew mF (Or.inr rfl) hwfF hExt0F har1 hExt1
                      hCons1 hNoR').1 rfl (qp_alg_post_can_pack hExt0F (by framecalc using hmF))
                  · intro _ hmF
                    exact (hQ 0#64 stF ar1 ws1.length dNew mF (Or.inl rfl) hwfF hExt0F har1 hExt1
                      hCons1 hNoR').2 rfl (qp_alg_post_can_pack hExt0F (by framecalc using hmF))
              · intro Jloop hJloop; wp_unfold
                exact hJloop (maxlN - (0#64).toNat) (0#64, ()) m5 ⟨0#64, st5, ws1, rfl, rfl, hwf5,
                  PoolState.Extends.refl st5, Nat.zero_le _, rfl,
                  by simp [BigIntListDenotes], by framecalc using hm5⟩
            · fbranch hg1 hgNe1
              · have hgEq1 : Nat.gcd da db = 1 := by
                  have := (BigInt.Denotes.eq_three_iff (BigInt.Denotes.mono hExt23 hgDen)).mp hg1
                  omega
                refine hJ2 hdA m3 ⟨st3, hwf3, PoolState.Extends.refl st3, Or.inr ?_, hm3⟩
                rw [hgEq1, Nat.div_one]; exact BigInt.Denotes.mono hExt03 hddA
              · refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
                refine ⟨st3, (da : Int), ((Nat.gcd da db : Nat) : Int), 0#64, _, hwf3,
                  BigInt.Denotes.mono hExt03 hddA, BigInt.Denotes.mono hExt23 hgDen,
                  by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte];
                     framecalc using hm3, ?_⟩
                dsimp only; intro sbH _ st4 m4 hwf4 hExt34 hdivRes hm4
                simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm4
                refine hJ2 sbH m4 ⟨st4, hwf4, hExt34, ?_, by framecalc using hm4⟩
                rcases hdivRes with h | ⟨_, hqd, _⟩
                · exact Or.inl h
                · exact Or.inr hqd
          · fbranch hg1 hgNe1
            · have hgEq1 : Nat.gcd da db = 1 := by
                have := (BigInt.Denotes.eq_three_iff hgDen).mp hg1; omega
              refine hJ hdB m2
                ⟨st2, hwf2, PoolState.Extends.refl st2, Or.inr ?_, by framecalc using hm2⟩
              rw [hgEq1, Nat.div_one]; exact BigInt.Denotes.mono hExt02 hddB
            · refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, (db : Int), ((Nat.gcd da db : Nat) : Int), 0#64, _, hwf2,
                BigInt.Denotes.mono hExt02 hddB, hgDen,
                by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte];
                   framecalc using hm2, ?_⟩
              dsimp only; intro saH _ st3 m3 hwf3 hExt23 hdivRes hm3
              simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm3
              refine hJ saH m3 ⟨st3, hwf3, hExt23, ?_, by framecalc using hm3⟩
              rcases hdivRes with h | ⟨_, hqd, _⟩
              · exact Or.inl h
              · exact Or.inr hqd
    · intro _ harEq hdEq hm1
      subst harEq; subst hdEq
      fbranch hfit0 hfitNz
      · have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
          (by framecalc using hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dNew ⋆ _) m1)
        rw [hws0Len] at hsp
        have hctx1 := qp_ctxPtrs_pack (by framecalc using hsp :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar1 ⋆ _) m1)
        exact (hQ 0#64 st ar1 alloc dNew m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
          (ArenaState.Extends.refl ar1) (ArenaState.Conserves.refl ar1 dNew)
          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (by framecalc using hctx1)
      · exact absurd rfl hfitNz
  · fbranch hgt hle
    · rw [hlaNat, hlbNat] at hgt
      exact hJmax (BitVec.ofNat 64 csA.length) m ⟨rfl, by rw [hlaNat, hmaxlDef]; omega⟩
    · rw [hlaNat, hlbNat] at hle
      exact hJmax (BitVec.ofNat 64 csB.length) m ⟨rfl, by rw [hlbNat, hmaxlDef]; omega⟩

/-- `fmpq_poly_sub`: `Spec/Poly.lean` corollary. -/
theorem fmpq_poly_sub_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hSub : Γ.Has "bi_sub" biSubOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolySubSpec xs m Q X → Func.wp Γ fmpq_poly_sub.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, h1⟩ :=
    qp_ctxAt_to_ptrs (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨alloc, h2⟩ := qp_slot_withDom_to_cap
    (by framecalc using h1 : (WithDom (FmpqPolySlot res) dRes ⋆ _) m)
  obtain ⟨allocA, dA, h3⟩ := qp_at_to_withDom_atCap
    (by framecalc using h2 : (FmpqPolyAt st a A ⋆ _) m)
  obtain ⟨allocB, dB, h4⟩ := qp_at_to_withDom_atCap
    (by framecalc using h3 : (FmpqPolyAt st b B ⋆ _) m)
  exact fmpq_poly_sub_cap_wp Γ hSet hNeg hFit hGcd hDiv hMul hSub hCan (ctx, res, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
     by framecalc using h4, fun rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hAExt hCons _ =>
      ⟨fun h1' hm' => (hQ rc st' ar' dRes' m' hrc hwf' hExt har' hAExt hCons).1 h1'
        (by
          have m1 := qp_ctxPtrs_to_at
            (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
          have m2 := qp_withDom_atCap_to_withDom_at
            (by framecalc using m1 : (WithDom (FmpqPolyAtCap st' res _ alloc') dRes' ⋆ _) m')
          have m3 := qp_withDom_atCap_to_at
            (by framecalc using m2 : (WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆ _) m')
          have m4 := qp_withDom_atCap_to_at
            (by framecalc using m3 : (WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ _) m')
          framecalc using m4),
       fun h0' hm' => (hQ rc st' ar' dRes' m' hrc hwf' hExt har' hAExt hCons).2 h0'
        (by
          have m1 := qp_ctxPtrs_to_at
            (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
          have m2 := qp_withDom_slotCap_to_withDom_slot
            (by framecalc using m1 : (WithDom (FmpqPolySlotCap res alloc') dRes' ⋆ _) m')
          have m3 := qp_withDom_atCap_to_at
            (by framecalc using m2 : (WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆ _) m')
          have m4 := qp_withDom_atCap_to_at
            (by framecalc using m3 : (WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ _) m')
          framecalc using m4)⟩⟩

theorem fmpq_poly_sub_full_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hSub : Γ.Has "bi_sub" biSubOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolySubFullSpec xs m Q X → Func.wp Γ fmpq_poly_sub.body xs m Q X :=
  Spec.impl_or (fmpq_poly_sub_wp Γ hSet hNeg hFit hGcd hDiv hMul hSub hCan)
    (fmpq_poly_sub_cap_wp Γ hSet hNeg hFit hGcd hDiv hMul hSub hCan)

end

end LeanQbe.T.Examples.Flint.Proofs
