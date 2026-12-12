/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldEval
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldOps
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Soundness Proofs for Calcium Field Reduce / Lift / Join
(`Flint/Proofs/CaFieldJoinBody.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` (`flintCaField_fns` Fns 21–23):
* `ca_reduce_in_field` (reduction modulo `nf_mod` / monic lex GB + constant demotion to `ℚ`)
* `ca_lift_to_field` (lifting `ℚ → any`, `NF → MPOLY`, `MPOLY → MPOLY`)
* `ca_field_join` (common extension field join).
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
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Shared Helpers -/

private theorem caField_nonqq_len_pos {L : CaCtxLayout} {cs : CaCtxState} {fi : Nat}
    {f : CaFieldEntry} (hwf : cs.Wf L) (hfi : cs.fields[fi]? = some f) (hne0 : fi ≠ 0) :
    0 < f.extIdxs.length ∧ f.extIdxs.length < 2 ^ 24 ∧ ∀ e ∈ f.extIdxs, e < cs.exts.length := by
  have hfWf : f.Wf cs.exts := hwf.2.2.2.2.2.2.1 f (List.mem_of_getElem? hfi)
  cases f with
  | qq => exact absurd (hwf.2.2.2.2.2.2.2.2 fi hfi) hne0
  | nf eIdx nfMod =>
    obtain ⟨_, P, z, ent, hent, _, _, _⟩ := hfWf
    have heLt : eIdx < cs.exts.length := by
      cases h : decide (eIdx < cs.exts.length)
      · rw [List.getElem?_eq_none (by simp at h; omega)] at hent; cases hent
      · simpa using h
    refine ⟨by simp [CaFieldEntry.extIdxs], by simp [CaFieldEntry.extIdxs], fun e he => ?_⟩
    simp only [CaFieldEntry.extIdxs, List.mem_singleton] at he; subst he; exact heLt
  | mpoly es ideal iv s vp =>
    obtain ⟨_, hBnd, hLt24, _, _, _, hPos, _⟩ := hfWf
    exact ⟨hPos, hLt24, hBnd⟩

private theorem caCtxFullAt_load_field_len_j {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfi : cs.fields[fi]? = some f)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) =
      some (BitVec.ofNat 64 f.extIdxs.length) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  have hlt : fi < cs.fields.length := by
    cases h : decide (fi < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
    · simpa using h
  have hfeq : cs.fields[fi]'hlt = f :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hfi)
  obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hlt
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hfeq] at hsp
  exact caFieldFullAt_load_len (m := m) (by framecalc using hsp)

private theorem caCtxFullAt_load_field_extIdx_j {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfi : cs.fields[fi]? = some f)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ extPtr : BitVec 64,
      loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) = some extPtr ∧
      f.extIdxs.length ≤ 2 ^ 61 ∧
      ∀ (k : Nat) (hk : k < f.extIdxs.length),
        loadVal m i64 (extPtr + BitVec.ofNat 64 k * 8#64) =
          some (BitVec.ofNat 64 (f.extIdxs[k]'hk)) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  have hlt : fi < cs.fields.length := by
    cases h : decide (fi < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
    · simpa using h
  have hfeq : cs.fields[fi]'hlt = f :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hfi)
  obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hlt
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hfeq] at hsp
  exact caFieldFullAt_load_extIdx (m := m) (by framecalc using hsp)

private theorem inRange_or_join {a : BitVec 64} {n1 n2 : Nat} (h : n1 + n2 < 2 ^ 64)
    (x : BitVec 64) :
    (inRange a n1 x ∨ inRange (a + BitVec.ofNat 64 n1) n2 x) ↔ inRange a (n1 + n2) x := by
  simp only [inRange]
  have hsub : x - (a + BitVec.ofNat 64 n1) = (x - a) - BitVec.ofNat 64 n1 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [hsub]
  have hn1 : (BitVec.ofNat 64 n1).toNat = n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : (x - a).toNat < n1
  · have hge : ¬ ((x - a) - BitVec.ofNat 64 n1).toNat < n2 := by
      rw [BitVec.toNat_sub, hn1]; omega
    constructor
    · intro _; omega
    · intro _; exact Or.inl hlt
  · have hle : BitVec.ofNat 64 n1 ≤ x - a := by rw [BitVec.le_def, hn1]; omega
    rw [BitVec.toNat_sub_of_le hle, hn1]
    constructor
    · rintro (h1 | h2) <;> omega
    · intro h1; exact Or.inr (by omega)

/-! ## 23. `ca_field_join_wp` (Fn 23) -/

private theorem ca_field_join_cov_all {ar ar' : ArenaState} {buf : BitVec 64} {n : Nat}
    (har : ar.Wf) (har' : ar'.Wf) (hc1 : ar'.cap = ar.cap)
    (hBufPtr' : buf = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (ht1 : ar.top + 8 * n ≤ ar'.top)
    (hCons0 : (ar.clearRetired.bump (8 * n)).Conserves ar' (fun _ => False) (fun _ => False)) :
    ∀ x, (inRange buf (8 * n) x ∨ ar'.retired x) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar'.top - ar.top) x := fun x => by
  have hc := hCons0 x
  dsimp only [ArenaState.clearRetired, ArenaState.bump, ArenaState.Delta] at hc
  have hret : ar'.retired x ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * n)) (ar'.top - (ar.top + 8 * n)) x := by
    simpa using hc
  rw [hret, hBufPtr']
  have hp : ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * n) =
      ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (8 * n) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hp]
  have hsub : 8 * n + (ar'.top - (ar.top + 8 * n)) = ar'.top - ar.top := by omega
  rw [← hsub]
  exact inRange_or_join (by have := har.2.1; have := har'.1; omega) x

theorem ca_field_join_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hMpolyFromExts : Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec) :
    ∀ xs m Q X, caFieldJoinFullSpec xs m Q X →
      Func.wp Γ ca_field_join.body xs m Q X := by
  rintro ⟨ctx, fidxOut, f1, f2, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, wOld, R, hst, har, hf1Lt, hf2Lt, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have h1Eq : cs.fields[f1.toNat]? = some (cs.fields[f1.toNat]'hf1Lt) :=
    List.getElem?_eq_getElem hf1Lt
  have h2Eq : cs.fields[f2.toNat]? = some (cs.fields[f2.toNat]'hf2Lt) :=
    List.getElem?_eq_getElem hf2Lt
  dsimp only [Func.wp, ca_field_join, ca_field_join_body]
  wp_unfold
  fbranch hEq12 hNe12
  · -- f1 == f2
    subst hEq12
    obtain ⟨hok, hm'⟩ := store_cell64 f1 (by framecalc using hm : (cell64 fidxOut wOld ⋆ _) m)
    refine ⟨hok, ?_⟩
    refine (hQ 1#64 st ar cs f1.toNat _ (Or.inr rfl) (CaStep.refl cs hst har)).1 rfl
      ⟨cs.fields[f1.toNat]'hf1Lt, h1Eq, fun hne hqq => ?_, fun hs _ => ?_,
       fun _ => ⟨Or.inl rfl, Or.inl rfl⟩,
       fun fa hfa e he => by cases Option.some.inj (hfa.symm.trans h1Eq); exact he,
       fun fb hfb e he => by cases Option.some.inj (hfb.symm.trans h1Eq); exact he⟩
      (by rw [bv64_ofNat_toNat_eq]; framecalc using hm')
    · have h0 := hctxWf.2.2.2.2.2.2.2.2 f1.toNat (h1Eq.trans (congrArg some hqq))
      have hf1z : f1 = 0#64 := BitVec.eq_of_toNat_eq h0
      rcases hne with h | h <;> exact h hf1z
    · simpa [caFieldScale, h1Eq] using hs
  · fbranch h1Z h1Nz
    · -- f1 == 0
      subst h1Z
      obtain ⟨hok, hm'⟩ := store_cell64 f2 (by framecalc using hm : (cell64 fidxOut wOld ⋆ _) m)
      refine ⟨hok, ?_⟩
      refine (hQ 1#64 st ar cs f2.toNat _ (Or.inr rfl) (CaStep.refl cs hst har)).1 rfl
        ⟨cs.fields[f2.toNat]'hf2Lt, h2Eq, fun _ hqq => ?_, fun _ hs => ?_,
         fun _ => ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩,
         fun fa hfa e he => by
           have hq : fa = .qq := Option.some.inj (hfa.symm.trans hctxWf.2.2.2.2.1)
           subst hq; simp [CaFieldEntry.extIdxs] at he,
         fun fb hfb e he => by cases Option.some.inj (hfb.symm.trans h2Eq); exact he⟩
        (by rw [bv64_ofNat_toNat_eq]; framecalc using hm')
      · have h0 := hctxWf.2.2.2.2.2.2.2.2 f2.toNat (h2Eq.trans (congrArg some hqq))
        exact hNe12 (BitVec.eq_of_toNat_eq h0).symm
      · simpa [caFieldScale, h2Eq] using hs
    · fbranch h2Z h2Nz
      · -- f2 == 0
        subst h2Z
        obtain ⟨hok, hm'⟩ := store_cell64 f1 (by framecalc using hm : (cell64 fidxOut wOld ⋆ _) m)
        refine ⟨hok, ?_⟩
        refine (hQ 1#64 st ar cs f1.toNat _ (Or.inr rfl) (CaStep.refl cs hst har)).1 rfl
          ⟨cs.fields[f1.toNat]'hf1Lt, h1Eq, fun _ hqq => ?_, fun hs _ => ?_,
           fun _ => ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩,
           fun fa hfa e he => by cases Option.some.inj (hfa.symm.trans h1Eq); exact he,
           fun fb hfb e he => by
             have hq : fb = .qq := Option.some.inj (hfb.symm.trans hctxWf.2.2.2.2.1)
             subst hq; simp [CaFieldEntry.extIdxs] at he⟩
          (by rw [bv64_ofNat_toNat_eq]; framecalc using hm')
        · have h0 := hctxWf.2.2.2.2.2.2.2.2 f1.toNat (h1Eq.trans (congrArg some hqq))
          exact h1Nz (BitVec.eq_of_toNat_eq h0)
        · simpa [caFieldScale, h1Eq] using hs
      · -- f1 != 0, f2 != 0, f1 != f2
        have hf1Ne0 : f1.toNat ≠ 0 := fun h => h1Nz (BitVec.eq_of_toNat_eq h)
        have hf2Ne0 : f2.toNat ≠ 0 := fun h => h2Nz (BitVec.eq_of_toNat_eq h)
        let fa := cs.fields[f1.toNat]'hf1Lt
        let fb := cs.fields[f2.toNat]'hf2Lt
        obtain ⟨haPos, haLt24, haBnd⟩ := caField_nonqq_len_pos hctxWf h1Eq hf1Ne0
        obtain ⟨hbPos, hbLt24, hbBnd⟩ := caField_nonqq_len_pos hctxWf h2Eq hf2Ne0
        have hTotPos : 0 < fa.extIdxs.length + fb.extIdxs.length := by dsimp only [fa, fb]; omega
        have hTotLt25 : fa.extIdxs.length + fb.extIdxs.length < 2 ^ 25 := by
          dsimp only [fa, fb]; omega
        have hBytesLt : 8 * (fa.extIdxs.length + fb.extIdxs.length) < 2 ^ 64 := by omega
        have hldFields :=
          caCtxFullAt_load_fields (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
        have hldPoly :=
          caCtxFullAt_load_poly (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
        have hldArena :=
          caCtxFullAt_load_arena (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
        have hFaAddr : L.fieldsPtr + f1 * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * f1.toNat) :=
          by
          rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, bv64_ofNat_toNat_eq, BitVec.mul_comm]
        have hFbAddr : L.fieldsPtr + f2 * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * f2.toNat) :=
          by
          rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, bv64_ofNat_toNat_eq, BitVec.mul_comm]
        have hldALen : loadVal m i64 (L.fieldsPtr + f1 * 96#64 + 8#64) =
            some (BitVec.ofNat 64 fa.extIdxs.length) := by
          simpa [hFaAddr] using caCtxFullAt_load_field_len_j (m := m) h1Eq (by framecalc using hm)
        have hldBLen : loadVal m i64 (L.fieldsPtr + f2 * 96#64 + 8#64) =
            some (BitVec.ofNat 64 fb.extIdxs.length) := by
          simpa [hFbAddr] using caCtxFullAt_load_field_len_j (m := m) h2Eq (by framecalc using hm)
        obtain ⟨aExtPtr, hldAExtPtr0, _, hldAExtIdx⟩ :=
          caCtxFullAt_load_field_extIdx_j (m := m) h1Eq (by framecalc using hm)
        obtain ⟨bExtPtr, hldBExtPtr0, _, hldBExtIdx⟩ :=
          caCtxFullAt_load_field_extIdx_j (m := m) h2Eq (by framecalc using hm)
        have hldAExtPtr : loadVal m i64 (L.fieldsPtr + f1 * 96#64 + 16#64) = some aExtPtr := by
          simpa [hFaAddr] using hldAExtPtr0
        have hldBExtPtr : loadVal m i64 (L.fieldsPtr + f2 * 96#64 + 16#64) = some bExtPtr := by
          simpa [hFbAddr] using hldBExtPtr0
        obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (by framecalc using hm :
          (CaCtxFullAt L ctx st ar cs ⋆ _) m)
        have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
          unfold FlintArenaAt at hSpA; exact loadVal_cell64 (by framecalc using hSpA)
        have hmEnter : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 0) ⋆
            region (ar.bufPtr + BitVec.ofNat 64 ar.top) 0 ⋆ MemDom ar.retired ⋆
            (FA ⋆ cell64 fidxOut wOld ⋆ R)) m := by
          have h1 :=
            arena_enter_frame (by framecalc using hSpA : (FlintArenaAt L.arenaPtr ar ⋆ _) m)
          have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
            simp [ArenaState.bump, ArenaState.clearRetired]
          rw [hb0, region_zero]; framecalc using h1
        have hTotBV : BitVec.ofNat 64 fa.extIdxs.length + BitVec.ofNat 64 fb.extIdxs.length =
            BitVec.ofNat 64 (fa.extIdxs.length + fb.extIdxs.length) := by
          rw [BitVec.ofNat_add]
        have hBytesBV : (BitVec.ofNat 64 fa.extIdxs.length + BitVec.ofNat 64 fb.extIdxs.length) *
          8#64 =
            BitVec.ofNat 64 (8 * (fa.extIdxs.length + fb.extIdxs.length)) := by
          rw [hTotBV, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul,
              Nat.mul_comm]
        refine ⟨L.fieldsPtr, hldFields, L.fieldsPtr, hldFields, L.polyPtr, hldPoly,
          L.arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop,
          BitVec.ofNat 64 fa.extIdxs.length, hldALen,
          BitVec.ofNat 64 fb.extIdxs.length, hldBLen, ?_⟩
        -- Call ca_field_arena_alloc(arena, total * 8)
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        have hwfC : ar.clearRetired.Wf := ArenaState.Wf.clearRetired har
        have hAlEq : ((if ((BitVec.ofNat 64 fa.extIdxs.length +
            BitVec.ofNat 64 fb.extIdxs.length) * (8 : BitVec 64)).toNat = 0 then 8
            else ((BitVec.ofNat 64 fa.extIdxs.length +
            BitVec.ofNat 64 fb.extIdxs.length) * (8 : BitVec 64)).toNat) + 7) / 8 * 8 =
            8 * (fa.extIdxs.length + fb.extIdxs.length) := by
          rw [show (8 : BitVec 64) = 8#64 from rfl, hBytesBV, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hBytesLt]
          have hnz : 8 * (fa.extIdxs.length + fb.extIdxs.length) ≠ 0 := by omega
          simp only [hnz, ↓reduceIte]; omega
        refine ⟨ar.clearRetired, MemDom ar.retired ⋆ FA ⋆ cell64 fidxOut wOld ⋆ R, hwfC,
          by have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
               simp [ArenaState.bump, ArenaState.clearRetired]
             rw [hb0, region_zero] at hmEnter; framecalc using hmEnter, ?_⟩
        dsimp only
        rintro buf m1 (⟨rfl, hm1⟩ | ⟨hBufPtr, hBufNe, hCapB, harB, hExtB, hm1⟩)
        · -- buf == 0: OOM
          wp_unfold; fbranch _h hbad
          · have hm1A : (FlintArenaAt L.arenaPtr ar ⋆ (FA ⋆ cell64 fidxOut wOld ⋆ R)) m1 := by
              unfold FlintArenaAt at hm1 ⊢; dsimp only [ArenaState.clearRetired] at hm1
              rw [memDom_empty] at hm1; framecalc using hm1
            have hm1C := hReA ar (cell64 fidxOut wOld ⋆ R) m1 (by framecalc using hm1A)
            exact (hQ 0#64 st ar cs 0 m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
              (by framecalc using hm1C)
          · exact absurd rfl hbad
        -- buf != 0: convert region buf (8*total) to array64 buf ws0, copy fa & fb, call
        -- mpoly_from_exts
        ·
          change _ ≤ _ at hCapB
          rw [hAlEq] at hCapB harB hExtB hm1
          wp_unfold; fbranch hbad _h; · exact absurd hbad hBufNe
          have hBufPtr' : buf = ar.bufPtr + BitVec.ofNat 64 ar.top := hBufPtr
          have hm1Ctx :
            (CaCtxFullAt L ctx st
              (ar.clearRetired.bump (8 * (fa.extIdxs.length + fb.extIdxs.length))) cs ⋆
              region buf (8 * (fa.extIdxs.length + fb.extIdxs.length)) ⋆ MemDom ar.retired ⋆
              cell64 fidxOut wOld ⋆ R) m1 := by
            have h0 := hReA (ar.clearRetired.bump (8 * (fa.extIdxs.length + fb.extIdxs.length)))
              (region buf (8 * (fa.extIdxs.length + fb.extIdxs.length)) ⋆ MemDom ar.retired ⋆
               cell64 fidxOut wOld ⋆ R) m1 (by framecalc using hm1)
            framecalc using h0
          obtain ⟨mB, mRestB, hEqB, hdB, hRegB, hRestB⟩ := sep_iff.mp
            (by framecalc using hm1Ctx :
              (region buf (8 * (fa.extIdxs.length + fb.extIdxs.length)) ⋆
               (CaCtxFullAt L ctx st
                 (ar.clearRetired.bump (8 * (fa.extIdxs.length + fb.extIdxs.length))) cs ⋆
                MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ R)) m1)
          obtain ⟨ws0, hws0Len, hArr0⟩ := region_to_array64C
            (fa.extIdxs.length + fb.extIdxs.length) buf (by omega) hRegB
          have hm1Arr : (CaCtxFullAt L ctx st
                (ar.clearRetired.bump (8 * (fa.extIdxs.length + fb.extIdxs.length))) cs ⋆
              array64 buf ws0 ⋆ MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ R) m1 := by
            have h0 := sep_iff.mpr ⟨mB, mRestB, hEqB, hdB, hArr0, hRestB⟩
            framecalc using h0
          have haLenNat : (BitVec.ofNat 64 fa.extIdxs.length).toNat = fa.extIdxs.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hbLenNat : (BitVec.ofNat 64 fb.extIdxs.length).toNat = fb.extIdxs.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          -- Loop 1: copy a->ext_idxs[0..a->len) into buf[0..a->len)
          fwhile_vars (μ := fun iv => fa.extIdxs.length - iv.toNat)
            (inv := fun iv ml => ∃ (ws : List (BitVec 64))
              (hwsLen : ws.length = fa.extIdxs.length + fb.extIdxs.length)
              (hiLe : iv.toNat ≤ fa.extIdxs.length),
              (∀ (k : Nat) (hk : k < iv.toNat),
                ws[k]'(by omega) = BitVec.ofNat 64 (fa.extIdxs[k]'(by omega))) ∧
              (CaCtxFullAt L ctx st
                (ar.clearRetired.bump (8 * (fa.extIdxs.length + fb.extIdxs.length))) cs ⋆
               array64 buf ws ⋆ MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ R) ml)
          · rintro ⟨ws, hwsLen, hiLe, hPrevA, hml⟩
            have hldAL := caCtxFullAt_load_field_len_j (m := ml) h1Eq (by framecalc using hml)
            wp_unfold
            refine ⟨BitVec.ofNat 64 fa.extIdxs.length, by simpa [hFaAddr] using hldAL, ?_⟩
            fbranch hilt hige
            · rw [haLenNat] at hilt
              obtain ⟨aPtrL, hldAPtrL, _, hldAIdxL⟩ :=
                caCtxFullAt_load_field_extIdx_j (m := ml) h1Eq (by framecalc using hml)
              have hldAi : loadVal ml i64 (aPtrL + iv * 8#64) =
                  some (BitVec.ofNat 64 (fa.extIdxs[iv.toNat]'hilt)) := by
                simpa [bv64_ofNat_toNat_eq] using hldAIdxL iv.toNat hilt
              obtain ⟨hok, hml'⟩ := array64_store_idxC ws buf _ ml (by framecalc using hml)
                iv.toNat (by omega) (BitVec.ofNat 64 (fa.extIdxs[iv.toNat]'hilt))
              rw [bv64_ofNat_toNat_eq] at hok hml'
              have hi1 : (iv + 1#64).toNat = iv.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
              refine ⟨aPtrL, by simpa [hFaAddr] using hldAPtrL,
                BitVec.ofNat 64 (fa.extIdxs[iv.toNat]'hilt), hldAi, hok, ?_⟩
              refine hBack (iv + 1#64) _ (by omega)
                ⟨ws.set iv.toNat (BitVec.ofNat 64 (fa.extIdxs[iv.toNat]'hilt)),
                 by simp [hwsLen], by omega, fun k hk => ?_, by framecalc using hml'⟩
              by_cases hki : k = iv.toNat
              · subst hki; rw [List.getElem_set_self]
              · rw [List.getElem_set_ne (by omega)]; exact hPrevA k (by omega)
            · -- Loop 1 done! Now Loop 2: copy b->ext_idxs[0..b->len) into buf[a->len..total)
              rw [haLenNat] at hige
              have hAllA : ∀ (k : Nat) (hk : k < fa.extIdxs.length),
                  ws[k]'(by omega) = BitVec.ofNat 64 (fa.extIdxs[k]'hk) := fun k hk =>
                hPrevA k (by omega)
              fwhile_vars (μ := fun jv => fb.extIdxs.length - jv.toNat)
                (inv := fun jv mj => ∃ (ws2 : List (BitVec 64))
                  (hws2Len : ws2.length = fa.extIdxs.length + fb.extIdxs.length)
                  (hjLe : jv.toNat ≤ fb.extIdxs.length),
                  (∀ (k : Nat) (hk : k < fa.extIdxs.length),
                    ws2[k]'(by omega) = BitVec.ofNat 64 (fa.extIdxs[k]'hk)) ∧
                  (∀ (k : Nat) (hk : k < jv.toNat),
                    ws2[fa.extIdxs.length + k]'(by omega) =
                      BitVec.ofNat 64 (fb.extIdxs[k]'(by omega))) ∧
                  (CaCtxFullAt L ctx st
                    (ar.clearRetired.bump (8 * (fa.extIdxs.length + fb.extIdxs.length))) cs ⋆
                   array64 buf ws2 ⋆ MemDom ar.retired ⋆ cell64 fidxOut wOld ⋆ R) mj)
              · rintro ⟨ws2, hws2Len, hjLe, hKeepA, hPrevB, hmj⟩
                have hldBL := caCtxFullAt_load_field_len_j (m := mj) h2Eq (by framecalc using hmj)
                wp_unfold
                refine ⟨BitVec.ofNat 64 fb.extIdxs.length, by simpa [hFbAddr] using hldBL, ?_⟩
                fbranch hjlt hjge
                · rw [hbLenNat] at hjlt
                  have hldAL2 :=
                    caCtxFullAt_load_field_len_j (m := mj) h1Eq (by framecalc using hmj)
                  obtain ⟨bPtrL, hldBPtrL, _, hldBIdxL⟩ :=
                    caCtxFullAt_load_field_extIdx_j (m := mj) h2Eq (by framecalc using hmj)
                  have hldBj : loadVal mj i64 (bPtrL + jv * 8#64) =
                      some (BitVec.ofNat 64 (fb.extIdxs[jv.toNat]'hjlt)) := by
                    simpa [bv64_ofNat_toNat_eq] using hldBIdxL jv.toNat hjlt
                  obtain ⟨hok, hmj'⟩ := array64_store_idxC ws2 buf _ mj (by framecalc using hmj)
                    (fa.extIdxs.length + jv.toNat) (by omega)
                    (BitVec.ofNat 64 (fb.extIdxs[jv.toNat]'hjlt))
                  have hIdxBV : BitVec.ofNat 64 (fa.extIdxs.length + jv.toNat) =
                      BitVec.ofNat 64 fa.extIdxs.length + jv := by
                    rw [BitVec.ofNat_add, bv64_ofNat_toNat_eq]
                  rw [hIdxBV] at hok hmj'
                  have hj1 : (jv + 1#64).toNat = jv.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                  refine ⟨BitVec.ofNat 64 fa.extIdxs.length, by simpa [hFaAddr] using hldAL2,
                    bPtrL, by simpa [hFbAddr] using hldBPtrL,
                    BitVec.ofNat 64 (fb.extIdxs[jv.toNat]'hjlt), hldBj, hok, ?_⟩
                  refine hBack (jv + 1#64) _ (by omega)
                    ⟨ws2.set (fa.extIdxs.length + jv.toNat)
                      (BitVec.ofNat 64 (fb.extIdxs[jv.toNat]'hjlt)),
                     by simp [hws2Len], by omega, fun k hk => ?_, fun k hk => ?_,
                     by framecalc using hmj'⟩
                  · rw [List.getElem_set_ne (by omega)]; exact hKeepA k hk
                  · by_cases hkj : k = jv.toNat
                    · subst hkj; rw [List.getElem_set_self]
                    · rw [List.getElem_set_ne (by omega)]; exact hPrevB k (by omega)
                -- Both copy loops done! Call ca_ctx_field_mpoly_from_exts(ctx, fidx_out, buf,
                -- total)
                ·
                  rw [hbLenNat] at hjge
                  have hWsEq : ws2 = (fa.extIdxs ++ fb.extIdxs).map (BitVec.ofNat 64) := by
                    apply List.ext_getElem (by simp [hws2Len])
                    intro k hk1 hk2
                    rw [List.getElem_map]
                    by_cases hka : k < fa.extIdxs.length
                    · rw [List.getElem_append_left hka]; exact hKeepA k hka
                    · rw [List.getElem_append_right (by omega)]
                      have h := hPrevB (k - fa.extIdxs.length) (by omega)
                      simpa [show fa.extIdxs.length + (k - fa.extIdxs.length) = k by omega] using h
                  have hTotToNat : (BitVec.ofNat 64 fa.extIdxs.length +
                      BitVec.ofNat 64 fb.extIdxs.length).toNat =
                      fa.extIdxs.length + fb.extIdxs.length := by
                    rw [hTotBV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hWsBnd : ∀ w ∈ ws2, w.toNat < cs.exts.length := by
                    intro w hw; rw [hWsEq] at hw
                    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
                    have heLt : e < cs.exts.length := by
                      rcases List.mem_append.mp he with ha | hb
                      · exact haBnd e ha
                      · exact hbBnd e hb
                    have hExtLt : cs.exts.length < 2 ^ 64 := by
                      have := hctxWf.2.1; have := hctxWf.1.2.2.2.2.1; omega
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact heLt
                  refine wp_call_spec hMpolyFromExts ?_; dsimp only [vals, Arg.val]
                  refine ⟨L, st, ar.clearRetired.bump (8 * (fa.extIdxs.length + fb.extIdxs.length)),
                    cs, wOld, ws2, MemDom ar.retired ⋆ R, hst, harB, by omega, hWsBnd,
                    by framecalc using hmj,
                    fun rc st' ar' cs' fi m2 hrc hStepM hExtsEq =>
                      ⟨fun _ ⟨f, hfi', hFsc, hFcov⟩ hm2 => ?_, fun _ hCons0 hCsEq hm2 => ?_⟩⟩
                  · -- ok == 1: retire buf + ar.retired into ar' and return 1!
                    refine wp_join_group (fun _ mr => m2 = mr)
                      (fun _ _ mr hEq => by
                        subst hEq; wp_unfold
                        have hReg2 : (region buf (8 * (fa.extIdxs.length + fb.extIdxs.length)) ⋆
                            (CaCtxFullAt L ctx st' ar' cs' ⋆ cell64 fidxOut (BitVec.ofNat 64 fi) ⋆
                             MemDom ar.retired ⋆ R)) m2 :=
                          sep_mono (P := array64 buf ws2)
                            (P' := region buf (8 * (fa.extIdxs.length + fb.extIdxs.length)))
                            (fun _ h => by rw [← hws2Len]; exact array64_to_region (by omega) h)
                            (by framecalc using hm2 : (array64 buf ws2 ⋆ _) m2)
                        obtain ⟨F1, hSp1, hRe1⟩ := caCtxFullAt_split_arena
                          (by framecalc using hReg2 : (CaCtxFullAt L ctx st' ar' cs' ⋆ _) m2)
                        have hAbs1 := arena_absorb_region (by omega)
                          (by framecalc using hSp1 : (FlintArenaAt L.arenaPtr ar' ⋆
                            region buf (8 * (fa.extIdxs.length + fb.extIdxs.length)) ⋆ _) m2)
                        have hAbs2 : (FlintArenaAt L.arenaPtr
                            ((ar'.retire
                              (inRange buf (8 * (fa.extIdxs.length + fb.extIdxs.length)))).retire
                              ar.retired) ⋆ (F1 ⋆ cell64 fidxOut (BitVec.ofNat 64 fi) ⋆ R)) m2 := by
                          unfold FlintArenaAt ArenaState.retire at hAbs1 ⊢
                          have hmD := memDom_merge (by framecalc using hAbs1 :
                            (MemDom _ ⋆ MemDom ar.retired ⋆ _) m2)
                          framecalc using hmD
                        let ar2 :=
                          (ar'.retire
                            (inRange buf (8 * (fa.extIdxs.length + fb.extIdxs.length)))).retire
                          ar.retired
                        have hAr2Wf : ar2.Wf := hStepM.2.2.1
                        have hAr2Ext : ar.Extends ar2 := by
                          obtain ⟨hb1, hc1, ht1, hr1⟩ := hStepM.2.2.2.1
                          dsimp only [ArenaState.clearRetired, ArenaState.bump] at hb1 hc1 ht1 hr1
                          refine ⟨hb1, hc1, by dsimp only [ar2, ArenaState.retire]; omega,
                            fun x hx => Or.inr hx⟩
                        have hm2C := hRe1 ar2 (cell64 fidxOut (BitVec.ofNat 64 fi) ⋆ R) m2
                          (by framecalc using hAbs2)
                        have hInFa : ∀ e ∈ fa.extIdxs, e ∈ f.extIdxs := fun e he => by
                          have hw : BitVec.ofNat 64 e ∈ ws2 := by
                            rw [hWsEq]; exact List.mem_map.mpr
                                          ⟨e, List.mem_append.mpr (Or.inl he), rfl⟩
                          have h := hFcov (BitVec.ofNat 64 e) hw
                          have heLt : e < 2 ^ 64 := by
                            have := haBnd e he; have := hctxWf.2.1; have :=
                                                                      hctxWf.1.2.2.2.2.1; omega
                          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt heLt] using h
                        have hInFb : ∀ e ∈ fb.extIdxs, e ∈ f.extIdxs := fun e he => by
                          have hw : BitVec.ofNat 64 e ∈ ws2 := by
                            rw [hWsEq]; exact List.mem_map.mpr
                                          ⟨e, List.mem_append.mpr (Or.inr he), rfl⟩
                          have h := hFcov (BitVec.ofNat 64 e) hw
                          have heLt : e < 2 ^ 64 := by
                            have := hbBnd e he; have := hctxWf.2.1; have :=
                                                                      hctxWf.1.2.2.2.2.1; omega
                          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt heLt] using h
                        have hFneQq : f ≠ .qq := by
                          intro hqq; subst hqq
                          have hne : fa.extIdxs ≠ [] := List.ne_nil_of_length_pos haPos
                          obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil fa.extIdxs hne
                          have := hInFa e0 he0
                          simp [CaFieldEntry.extIdxs] at this
                        refine (hQ 1#64 st' ar2 cs' fi m2 (Or.inr rfl)
                          ⟨hStepM.1, hStepM.2.1, hAr2Wf, hAr2Ext, hStepM.2.2.2.2.1,
                           hStepM.2.2.2.2.2.1, hStepM.2.2.2.2.2.2⟩).1 rfl
                          ⟨f, hfi', fun _ => hFneQq, fun _ _ => hFsc, fun hComp => ?_,
                           fun fa' hfa' e he =>
                             by cases Option.some.inj (hfa'.symm.trans h1Eq); exact hInFa e he,
                           fun fb' hfb' e he =>
                             by cases Option.some.inj (hfb'.symm.trans h2Eq); exact hInFb e he⟩
                          (by framecalc using hm2C)
                        rcases hComp with h | h | h | ⟨hs1, hs2⟩
                        · exact absurd (BitVec.eq_of_toNat_eq h) hNe12
                        · exact absurd h hf1Ne0
                        · exact absurd h hf2Ne0
                        · have hscFi : caFieldScale cs' fi = 1 := by simp [caFieldScale, hfi', hFsc]
                          exact
                            ⟨Or.inr
                              (Or.inr
                                (Or.inr
                                  ⟨by rw [caFieldScale_mono_ctx hStepM.2.2.2.2.1 hf1Lt]; exact hs1,
                                    hscFi⟩)),
                                 Or.inr
                                   (Or.inr
                                     (Or.inr
                                       ⟨by rw
                                         [caFieldScale_mono_ctx hStepM.2.2.2.2.1 hf2Lt]; exact hs2,
                                           hscFi⟩))⟩)
                      (fun _ hJRet => by
                        wp_unfold; fbranch hbad _h; · exact absurd hbad (by decide)
                        exact hJRet () m2 rfl)
                  · -- ok == 0: arena->top = saved_top; return 0!
                    subst hCsEq
                    have hReg2 : (region buf (8 * (fa.extIdxs.length + fb.extIdxs.length)) ⋆
                        (CaCtxFullAt L ctx st' ar' cs' ⋆ cell64 fidxOut wOld ⋆
                         MemDom ar.retired ⋆ R)) m2 :=
                      sep_mono (P := array64 buf ws2)
                        (P' := region buf (8 * (fa.extIdxs.length + fb.extIdxs.length)))
                        (fun _ h => by rw [← hws2Len]; exact array64_to_region (by omega) h)
                        (by framecalc using hm2 : (array64 buf ws2 ⋆ _) m2)
                    obtain ⟨F1, hSp1, hRe1⟩ := caCtxFullAt_split_arena
                      (by framecalc using hReg2 : (CaCtxFullAt L ctx st' ar' cs' ⋆ _) m2)
                    have hDead : (FlintArenaAt L.arenaPtr ar' ⋆
                        MemDom (inRange buf (8 * (fa.extIdxs.length + fb.extIdxs.length))) ⋆
                        MemDom ar.retired ⋆ (F1 ⋆ cell64 fidxOut wOld ⋆ R)) m2 := by
                      rw [region_eq_memDom (by omega)] at hSp1; framecalc using hSp1
                    obtain ⟨hb1, hc1, ht1, _⟩ := hStepM.2.2.2.1
                    dsimp only [ArenaState.clearRetired, ArenaState.bump] at hb1 hc1 ht1
                    have hcovAll :=
                      ca_field_join_cov_all har hStepM.2.2.1 hc1 hBufPtr' ht1 hCons0
                    obtain ⟨hok, hm3⟩ := arena_release_frame hStepM.2.2.1 hb1 hc1 (by omega)
                      hcovAll hDead
                    have hm3C := hRe1 ar (cell64 fidxOut wOld ⋆ R)
                      (storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))
                      (by framecalc using hm3)
                    refine wp_join_group
                      (fun _ mr =>
                        storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = mr)
                      (fun _ _ mr hEq => by
                        subst hEq; wp_unfold
                        exact (hQ 0#64 st' ar cs' 0 _ (Or.inl rfl)
                          (CaStep.of_pool ⟨hStepM.1, hStepM.2.1⟩ har)).2 rfl
                          (by framecalc using hm3C))
                      (fun _ hJRet => by
                        wp_unfold; fbranch _h0 hbad0
                        · refine ⟨hok, ?_⟩; exact hJRet () _ rfl
                        · exact absurd rfl hbad0)
              · wp_unfold; exact hJ 0#64 ml ⟨ws, hwsLen, Nat.zero_le _, hAllA,
                  fun _ h => absurd h (Nat.not_lt_zero _), hml⟩
          · wp_unfold; exact hJ 0#64 m1 ⟨ws0, hws0Len, Nat.zero_le _,
              fun _ h => absurd h (Nat.not_lt_zero _), hm1Arr⟩

#assert_std3 ca_field_join_wp

end

end LeanQbe.T.Examples.Flint.Proofs
