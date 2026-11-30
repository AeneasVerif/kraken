/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Limits
import LeanQbe.T.Logic.MemLemmas

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Limits.Shim

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Proofs.Limits
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

private theorem fullArrs_with_rel (c : FullCfg) (s : FullState) (a b d e f g : BitVec 64) :
    FullArrs c { core := s.core, scratch := { s.scratch with
      rel_period := a, rel_limit := b, rel_wait := d, rel_u := e, rel_v := f,
      rel_trigger := g } } = FullArrs c s := by
  rcases s with ⟨kc, ⟨⟩⟩; rfl

private theorem scratchLengths_with_rel (c : FullCfg) (sc : FullScratch) (a b d e f g : BitVec 64)
    (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with
      rel_period := a, rel_limit := b, rel_wait := d, rel_u := e, rel_v := f,
      rel_trigger := g } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_rel (c : FullCfg) (s : FullState) (a b d e f g : BitVec 64) :
    toFullHdr c { core := s.core, scratch := { s.scratch with
      rel_period := a, rel_limit := b, rel_wait := d, rel_u := e, rel_v := f,
      rel_trigger := g } } =
      ((((((toFullHdr c s).set_rel_period a).set_rel_limit b).set_rel_wait d).set_rel_u
        e).set_rel_v f).set_rel_trigger g := by
  rcases s with ⟨kc, ⟨⟩⟩
  unfold toFullHdr FullHdr.set_rel_trigger FullHdr.set_rel_v FullHdr.set_rel_u
    FullHdr.set_rel_wait FullHdr.set_rel_limit FullHdr.set_rel_period
  rfl

private theorem fullHdr_set_rel_id (h : FullHdr) :
    (((((h.set_rel_period h.rel_period).set_rel_limit h.rel_limit).set_rel_wait
      h.rel_wait).set_rel_u h.rel_u).set_rel_v h.rel_v).set_rel_trigger h.rel_trigger = h := by
  cases h
  unfold FullHdr.set_rel_trigger FullHdr.set_rel_v FullHdr.set_rel_u FullHdr.set_rel_wait
    FullHdr.set_rel_limit FullHdr.set_rel_period
  rfl

private theorem fullHdr_set_rel_w (h : FullHdr) (w : BitVec 64) :
    let h' := h.set_rel_wait w
    (((((h.set_rel_period h'.rel_period).set_rel_limit h'.rel_limit).set_rel_wait
      h'.rel_wait).set_rel_u h'.rel_u).set_rel_v h'.rel_v).set_rel_trigger h'.rel_trigger =
      h' := by
  cases h
  unfold FullHdr.set_rel_trigger FullHdr.set_rel_v FullHdr.set_rel_u FullHdr.set_rel_wait
    FullHdr.set_rel_limit FullHdr.set_rel_period
  rfl

private theorem fullHdr_set_rel_4 (h : FullHdr) (t w u v : BitVec 64) :
    let h' := (((h.set_rel_trigger t).set_rel_wait w).set_rel_u u).set_rel_v v
    (((((h.set_rel_period h'.rel_period).set_rel_limit h'.rel_limit).set_rel_wait
      h'.rel_wait).set_rel_u h'.rel_u).set_rel_v h'.rel_v).set_rel_trigger h'.rel_trigger =
      h' := by
  cases h
  unfold FullHdr.set_rel_trigger FullHdr.set_rel_v FullHdr.set_rel_u FullHdr.set_rel_wait
    FullHdr.set_rel_limit FullHdr.set_rel_period
  rfl

private theorem tickReluctantHdr_set (h : FullHdr) :
    let h' := tickReluctantHdr h
    ((((((h.set_rel_period h'.rel_period).set_rel_limit h'.rel_limit).set_rel_wait
      h'.rel_wait).set_rel_u h'.rel_u).set_rel_v h'.rel_v).set_rel_trigger h'.rel_trigger) =
      h' := by
  unfold tickReluctantHdr
  split
  · exact fullHdr_set_rel_id h
  · dsimp only
    split
    · split
      · exact fullHdr_set_rel_w h _
      · exact fullHdr_set_rel_4 h _ _ _ _
    · exact fullHdr_set_rel_4 h _ _ _ _

private theorem tickReluctantHdr_eq (c : FullCfg) (s : FullState) :
    let h' := tickReluctantHdr (toFullHdr c s)
    toFullHdr c { core := s.core, scratch := { s.scratch with
      rel_period := h'.rel_period, rel_limit := h'.rel_limit,
      rel_wait := h'.rel_wait, rel_u := h'.rel_u,
      rel_v := h'.rel_v, rel_trigger := h'.rel_trigger } } = h' := by
  dsimp only
  rw [toFullHdr_with_rel, tickReluctantHdr_set]

private theorem fullArrs_with_ema (c : FullCfg) (s : FullState) (fb fe sb se : BitVec 64) :
    FullArrs c { core := s.core, scratch := { s.scratch with
      ema_fast_biased := fb, ema_fast_exp := fe, ema_slow_biased := sb,
      ema_slow_exp := se } } = FullArrs c s := by
  rcases s with ⟨kc, ⟨⟩⟩; rfl

private theorem scratchLengths_with_ema (c : FullCfg) (sc : FullScratch) (fb fe sb se : BitVec 64)
    (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with
      ema_fast_biased := fb, ema_fast_exp := fe, ema_slow_biased := sb,
      ema_slow_exp := se } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_ema (c : FullCfg) (s : FullState) (fb fe sb se : BitVec 64) :
    toFullHdr c { core := s.core, scratch := { s.scratch with
      ema_fast_biased := fb, ema_fast_exp := fe, ema_slow_biased := sb,
      ema_slow_exp := se } } =
      ((((toFullHdr c s).set_ema_fast_biased fb).set_ema_fast_exp fe).set_ema_slow_biased
        sb).set_ema_slow_exp se := by
  rcases s with ⟨kc, ⟨⟩⟩
  unfold toFullHdr FullHdr.set_ema_slow_exp FullHdr.set_ema_slow_biased
    FullHdr.set_ema_fast_exp FullHdr.set_ema_fast_biased
  rfl

private theorem fullArrs_with_rng (c : FullCfg) (s : FullState) (v : BitVec 64) :
    FullArrs c { core := s.core, scratch := { s.scratch with rng_state := v } } =
      FullArrs c s := by
  rcases s with ⟨kc, ⟨⟩⟩; rfl

private theorem toFullHdr_with_rng (c : FullCfg) (s : FullState) (v : BitVec 64) :
    toFullHdr c { core := s.core, scratch := { s.scratch with rng_state := v } } =
      (toFullHdr c s).set_rng_state v := by
  rcases s with ⟨kc, ⟨⟩⟩
  unfold toFullHdr FullHdr.set_rng_state
  rfl

public theorem tickReluctant_legacy_le :
    Spec.Le Proof.Spec.fullTickRelSpec tickReluctantSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice] at hlen hm
  have hm' : (Eq ((toFullHdr c s).At c.hdr) ⋆ (FullArrs c s ⋆ R)) m := by
    rw [fullMem_eq_hdr, sep_assoc] at hm; exact hm
  refine ⟨toFullHdr c s, FullArrs c s ⋆ R, hm', fun m' hm_out => ?_⟩
  let h' := tickReluctantHdr (toFullHdr c s)
  let s' : FullState := { core := s.core, scratch := { s.scratch with
    rel_period := h'.rel_period, rel_limit := h'.rel_limit,
    rel_wait := h'.rel_wait, rel_u := h'.rel_u,
    rel_v := h'.rel_v, rel_trigger := h'.rel_trigger } }
  have hmem' : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_eq_hdr, tickReluctantHdr_eq, fullArrs_with_rel, sep_assoc]; exact hm_out
  exact hQ () s' m' rfl
    ⟨hlen.core_ok, scratchLengths_with_rel c s.scratch _ _ _ _ _ _ hlen.scratch_ok⟩
    ⟨⟨rfl, rfl⟩, by repeat' first | refine ⟨rfl, ?_⟩ | rfl⟩ hmem'

public theorem scaleDeltaProbe_legacy_le :
    Spec.Le Proof.Limits.Spec.schedScaleDeltaSpec scaleDeltaProbeSpec := by
  rintro ⟨hp, _d, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  refine ⟨toFullHdr c s, FullArrs c s ⋆ R, ?_, fun r => hQ r⟩
  rw [fullMem_eq_hdr, sep_assoc] at hm; exact hm

public theorem updateSmooth_legacy_le :
    Spec.Le Proof.Spec.fullEmaUpdateSpec updateSmoothSpec := by
  rintro ⟨hp, _v, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice] at hlen hm
  have hm' : (Eq ((toFullHdr c s).At c.hdr) ⋆ (FullArrs c s ⋆ R)) m := by
    rw [fullMem_eq_hdr, sep_assoc] at hm; exact hm
  refine ⟨toFullHdr c s, FullArrs c s ⋆ R, hm', ?_⟩
  by_cases hst : (toFullHdr c s).stable ≠ 0#64
  · rw [ite_eq_left hst]
    exact hQ () s m rfl hlen ⟨⟨rfl, rfl⟩, by repeat' first | refine ⟨rfl, ?_⟩ | rfl⟩ hm
  · rw [ite_eq_right hst]
    intro fb fe sb se m' h_ema hm_out
    dsimp only [h_ema] at hm_out
    let s' : FullState := { core := s.core, scratch := { s.scratch with
      ema_fast_biased := fb, ema_fast_exp := fe,
      ema_slow_biased := sb, ema_slow_exp := se } }
    have hmem' : (FullMem c s' ⋆ R) m' := by
      rw [fullMem_eq_hdr, toFullHdr_with_ema, fullArrs_with_ema, sep_assoc]; exact hm_out
    exact hQ () s' m' rfl
      ⟨hlen.core_ok, scratchLengths_with_ema c s.scratch fb fe sb se hlen.scratch_ok⟩
      ⟨⟨rfl, rfl⟩, by repeat' first | refine ⟨rfl, ?_⟩ | rfl⟩ hmem'

public theorem scaleDelta_legacy_le :
    Spec.Le Proof.Limits.Spec.schedScaleDeltaSpec scaleDeltaSpec := by
  rintro ⟨hp, _d, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  refine ⟨toFullHdr c s, FullArrs c s ⋆ R, ?_, fun r => hQ r⟩
  rw [fullMem_eq_hdr, sep_assoc] at hm; exact hm

public theorem elimDeltaTicks_legacy_le :
    Spec.Le Proof.Limits.Spec.schedElimDticksSpec elimDeltaTicksSpec := by
  rintro ⟨hp, _s, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  refine ⟨toFullHdr c s, FullArrs c s ⋆ R, ?_, hQ _⟩
  rw [fullMem_eq_hdr, sep_assoc] at hm; exact hm

public theorem lcgNext_legacy_le :
    Spec.Le Proof.Limits.Spec.m7LcgNextSpec lcgNextSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  have hm' : (Eq ((toFullHdr c s).At c.hdr) ⋆ (FullArrs c s ⋆ R)) m := by
    rw [fullMem_eq_hdr, sep_assoc] at hm; exact hm
  refine ⟨toFullHdr c s, FullArrs c s ⋆ R, hm', fun m' hm_out => ?_⟩
  let s' : FullState := { core := s.core, scratch := { s.scratch with
    rng_state := Proof.Limits.Spec.m7LcgNextVal s.scratch.rng_state } }
  have hval : lcgNextVal (toFullHdr c s).rng_state =
      Proof.Limits.Spec.m7LcgNextVal s.scratch.rng_state := by
    unfold lcgNextVal Proof.Limits.Spec.m7LcgNextVal; rfl
  have hmem' : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_eq_hdr, toFullHdr_with_rng, fullArrs_with_rng, ← hval, sep_assoc]; exact hm_out
  exact hQ m' hmem'

private theorem hole_with_glueUsed (c : FullCfg) (s : FullState) (gu : List (BitVec 32)) :
    hole c { core := s.core, scratch := { s.scratch with glue_used := gu } } [.glue_used] =
      hole c s [.glue_used] :=
  hole_congr fun a ha => by
    cases a <;> first | rfl | exact absurd (by simp : ArrayField.glue_used ∈ [.glue_used]) ha

private theorem extGet64Val_eq_m7 (gu : List (BitVec 32)) (i : Nat) :
    extGet64Val gu i = Proof.Limits.Spec.m7Get64Val gu i := by
  unfold extGet64Val Proof.Limits.Spec.m7Get64Val; rfl

private theorem extSet64List_eq_m7 (gu : List (BitVec 32)) (i : Nat) (v : BitVec 64) :
    extSet64List gu i v = Proof.Limits.Spec.m7Set64List gu i v := by
  unfold extSet64List Proof.Limits.Spec.m7Set64List; rfl

public theorem extGet64_legacy_le :
    Spec.Le Proof.Limits.Spec.m7Get64Spec extGet64Spec := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  have hgl : s.scratch.glue_used.length = 64 := hlen.scratch_ok.glue_used_len
  refine ⟨toFullHdr c s, s.scratch.glue_used, hole c s [.glue_used] ⋆ R, hgl, ?_, ?_⟩
  · rw [fullMem_open c s [.glue_used] (by decide) R] at hm
    dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
      ArrayField.elemTy] at hm
    rw [← sep_assoc] at hm
    exact hm
  · simp only [extGet64Val_eq_m7]; exact hQ

public theorem extSet64_legacy_le :
    Spec.Le Proof.Limits.Spec.m7Set64Spec extSet64Spec := by
  rintro ⟨hp, idx, val, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  have hgl : s.scratch.glue_used.length = 64 := hlen.scratch_ok.glue_used_len
  refine ⟨toFullHdr c s, s.scratch.glue_used, hole c s [.glue_used] ⋆ R, hgl, ?_,
    fun m' hm_out => ?_⟩
  · rw [fullMem_open c s [.glue_used] (by decide) R] at hm
    dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
      ArrayField.elemTy] at hm
    rw [← sep_assoc] at hm
    exact hm
  · let gu' := if idx.toNat < 63 then extSet64List s.scratch.glue_used idx.toNat val
      else s.scratch.glue_used
    let s' : FullState := { core := s.core, scratch := { s.scratch with glue_used := gu' } }
    have hhdr' : toFullHdr c s' = toFullHdr c s := by rcases s with ⟨kc, ⟨⟩⟩; rfl
    have hmem_leg : (FullMem c s' ⋆ R) m' := by
      rw [fullMem_open c s' [.glue_used] (by decide) R]
      dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
        ArrayField.elemTy, s']
      rw [hhdr', hole_with_glueUsed, ← sep_assoc]
      exact hm_out
    have hmem_leg' : (FullMem c { core := s.core, scratch := { s.scratch with
        glue_used := if idx.toNat < 63 then
          Proof.Limits.Spec.m7Set64List s.scratch.glue_used idx.toNat val
        else s.scratch.glue_used } } ⋆ R) m' := by
      simpa only [← extSet64List_eq_m7] using hmem_leg
    exact hQ m' hmem_leg'

private theorem scratchLengths_with_glueUsed (c : FullCfg) (sc : FullScratch)
    (gu : List (BitVec 32)) (hgu : gu.length = 64) (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with glue_used := gu } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_glueUsed (c : FullCfg) (s : FullState) (gu : List (BitVec 32)) :
    toFullHdr c { core := s.core, scratch := { s.scratch with glue_used := gu } } =
      toFullHdr c s := by
  rcases s with ⟨kc, ⟨⟩⟩; rfl

private theorem scratchLengths_with_stable (c : FullCfg) (sc : FullScratch) (v : BitVec 64)
    (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with stable := v } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_stable (c : FullCfg) (s : FullState) (v : BitVec 64) :
    toFullHdr c { core := s.core, scratch := { s.scratch with stable := v } } =
      (toFullHdr c s).set_stable v := by
  rcases s with ⟨kc, ⟨⟩⟩; unfold toFullHdr FullHdr.set_stable; rfl

private theorem hole_with_stable (c : FullCfg) (s : FullState) (v : BitVec 64) :
    hole c { core := s.core, scratch := { s.scratch with stable := v } } [.glue_used] =
      hole c s [.glue_used] :=
  hole_congr fun a ha => by
    cases a <;> first | rfl | exact absurd (by simp : ArrayField.glue_used ∈ [.glue_used]) ha

private theorem scratchLengths_with_fb (c : FullCfg) (sc : FullScratch) (v : BitVec 64)
    (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with ema_fast_biased := v } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_fb (c : FullCfg) (s : FullState) (v : BitVec 64) :
    toFullHdr c { core := s.core, scratch := { s.scratch with ema_fast_biased := v } } =
      (toFullHdr c s).set_ema_fast_biased v := by
  rcases s with ⟨kc, ⟨⟩⟩; unfold toFullHdr FullHdr.set_ema_fast_biased; rfl

private theorem hole_with_fb (c : FullCfg) (s : FullState) (v : BitVec 64) :
    hole c { core := s.core, scratch := { s.scratch with ema_fast_biased := v } } [.glue_used] =
      hole c s [.glue_used] :=
  hole_congr fun a ha => by
    cases a <;> first | rfl | exact absurd (by simp : ArrayField.glue_used ∈ [.glue_used]) ha

private theorem scratchLengths_with_fe (c : FullCfg) (sc : FullScratch) (v : BitVec 64)
    (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with ema_fast_exp := v } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_fe (c : FullCfg) (s : FullState) (v : BitVec 64) :
    toFullHdr c { core := s.core, scratch := { s.scratch with ema_fast_exp := v } } =
      (toFullHdr c s).set_ema_fast_exp v := by
  rcases s with ⟨kc, ⟨⟩⟩; unfold toFullHdr FullHdr.set_ema_fast_exp; rfl

private theorem hole_with_fe (c : FullCfg) (s : FullState) (v : BitVec 64) :
    hole c { core := s.core, scratch := { s.scratch with ema_fast_exp := v } } [.glue_used] =
      hole c s [.glue_used] :=
  hole_congr fun a ha => by
    cases a <;> first | rfl | exact absurd (by simp : ArrayField.glue_used ∈ [.glue_used]) ha

private theorem scratchLengths_with_sb (c : FullCfg) (sc : FullScratch) (v : BitVec 64)
    (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with ema_slow_biased := v } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_sb (c : FullCfg) (s : FullState) (v : BitVec 64) :
    toFullHdr c { core := s.core, scratch := { s.scratch with ema_slow_biased := v } } =
      (toFullHdr c s).set_ema_slow_biased v := by
  rcases s with ⟨kc, ⟨⟩⟩; unfold toFullHdr FullHdr.set_ema_slow_biased; rfl

private theorem hole_with_sb (c : FullCfg) (s : FullState) (v : BitVec 64) :
    hole c { core := s.core, scratch := { s.scratch with ema_slow_biased := v } } [.glue_used] =
      hole c s [.glue_used] :=
  hole_congr fun a ha => by
    cases a <;> first | rfl | exact absurd (by simp : ArrayField.glue_used ∈ [.glue_used]) ha

private theorem scratchLengths_with_se (c : FullCfg) (sc : FullScratch) (v : BitVec 64)
    (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with ema_slow_exp := v } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_se (c : FullCfg) (s : FullState) (v : BitVec 64) :
    toFullHdr c { core := s.core, scratch := { s.scratch with ema_slow_exp := v } } =
      (toFullHdr c s).set_ema_slow_exp v := by
  rcases s with ⟨kc, ⟨⟩⟩; unfold toFullHdr FullHdr.set_ema_slow_exp; rfl

private theorem hole_with_se (c : FullCfg) (s : FullState) (v : BitVec 64) :
    hole c { core := s.core, scratch := { s.scratch with ema_slow_exp := v } } [.glue_used] =
      hole c s [.glue_used] :=
  hole_congr fun a ha => by
    cases a <;> first | rfl | exact absurd (by simp : ArrayField.glue_used ∈ [.glue_used]) ha

private theorem scratchLengths_with_swap (c : FullCfg) (sc : FullScratch)
    (st fb fe sb se : BitVec 64) (gu : List (BitVec 32)) (hgu : gu.length = 64)
    (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with
      stable := st, ema_fast_biased := fb, ema_fast_exp := fe,
      ema_slow_biased := sb, ema_slow_exp := se, glue_used := gu } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_swap (c : FullCfg) (s : FullState) (st fb fe sb se : BitVec 64)
    (gu : List (BitVec 32)) :
    toFullHdr c { core := s.core, scratch := { s.scratch with
      stable := st, ema_fast_biased := fb, ema_fast_exp := fe,
      ema_slow_biased := sb, ema_slow_exp := se, glue_used := gu } } =
      (((((toFullHdr c s).set_stable st).set_ema_fast_biased fb).set_ema_fast_exp
        fe).set_ema_slow_biased sb).set_ema_slow_exp se := by
  rcases s with ⟨kc, ⟨⟩⟩
  unfold toFullHdr FullHdr.set_ema_slow_exp FullHdr.set_ema_slow_biased
    FullHdr.set_ema_fast_exp FullHdr.set_ema_fast_biased FullHdr.set_stable
  rfl

private theorem hole_with_swap (c : FullCfg) (s : FullState) (st fb fe sb se : BitVec 64)
    (gu : List (BitVec 32)) :
    hole c { core := s.core, scratch := { s.scratch with
      stable := st, ema_fast_biased := fb, ema_fast_exp := fe,
      ema_slow_biased := sb, ema_slow_exp := se, glue_used := gu } } [.glue_used] =
      hole c s [.glue_used] :=
  hole_congr fun a ha => by
    cases a <;> first | rfl | exact absurd (by simp : ArrayField.glue_used ∈ [.glue_used]) ha

private theorem guMagicIdx_eq : guMagicIdx = Proof.Limits.Spec.m7GuMagicIdx := rfl

private theorem searchMagic_eq : searchMagic = Proof.Limits.Spec.m7SearchMagic := rfl

public theorem modeStateInit_legacy_le :
    Spec.Le Proof.Limits.Spec.step13M7StateInitSpec modeStateInitSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice] at hlen hm
  have hgl : s.scratch.glue_used.length = 64 := hlen.scratch_ok.glue_used_len
  refine ⟨toFullHdr c s, s.scratch.glue_used, hole c s [.glue_used] ⋆ R, hgl, ?_,
    fun gu' m' hpre hok hm' => ?_⟩
  · rw [fullMem_open c s [.glue_used] (by decide) R] at hm
    dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
      ArrayField.elemTy] at hm
    rw [← sep_assoc] at hm
    exact hm
  · let s' : FullState := { core := s.core, scratch := { s.scratch with glue_used := gu' } }
    have hlen' : s'.LengthsOk c :=
      ⟨hlen.core_ok, scratchLengths_with_glueUsed c s.scratch gu' hok.1 hlen.scratch_ok⟩
    have hmem' : (FullMem c s' ⋆ R) m' := by
      rw [fullMem_open c s' [.glue_used] (by decide) R]
      dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
        ArrayField.elemTy, s']
      rw [toFullHdr_with_glueUsed, hole_with_glueUsed, ← sep_assoc]
      exact hm'
    have hinit : Proof.Limits.Spec.M7StateInitOk gu' :=
      ⟨hok.1, by simpa only [← extGet64Val_eq_m7, ← guMagicIdx_eq, ← searchMagic_eq] using hok.2⟩
    exact hQ () s' m' rfl hlen' ⟨⟨rfl, rfl⟩, hpre, hinit⟩ hmem'

public theorem swapAverages_legacy_le :
    Spec.Le Proof.Limits.Spec.step13EmaSwapSpec swapAveragesSpec := by
  rintro ⟨hp, _old_m, new_m, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice] at hlen hm
  have hgl : s.scratch.glue_used.length = 64 := hlen.scratch_ok.glue_used_len
  refine ⟨toFullHdr c s, s.scratch.glue_used, hole c s [.glue_used] ⋆ R, hgl, ?_,
    fun fb fe sb se gu' m' hpre hok hm' => ?_⟩
  · rw [fullMem_open c s [.glue_used] (by decide) R] at hm
    dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
      ArrayField.elemTy] at hm
    rw [← sep_assoc] at hm
    exact hm
  · let st' : BitVec 64 := if new_m ≠ 0#64 then 1#64 else 0#64
    let s' : FullState := { core := s.core, scratch := { s.scratch with
      stable := st', ema_fast_biased := fb, ema_fast_exp := fe,
      ema_slow_biased := sb, ema_slow_exp := se, glue_used := gu' } }
    have hlen' : s'.LengthsOk c :=
      ⟨hlen.core_ok, scratchLengths_with_swap c s.scratch st' fb fe sb se gu' hok.1
        hlen.scratch_ok⟩
    have hmem' : (FullMem c s' ⋆ R) m' := by
      rw [fullMem_open c s' [.glue_used] (by decide) R]
      dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
        ArrayField.elemTy, s']
      rw [toFullHdr_with_swap, hole_with_swap, ← sep_assoc]
      exact hm'
    have hinit : Proof.Limits.Spec.M7StateInitOk gu' :=
      ⟨hok.1, by simpa only [← extGet64Val_eq_m7, ← guMagicIdx_eq, ← searchMagic_eq] using hok.2⟩
    exact hQ () s' m' rfl hlen' ⟨⟨rfl, rfl⟩, hpre, hinit⟩ hmem'

public theorem limits_specRowsLe :
    SpecRowsLe Proof.Limits.Spec.specs Spec.Limits.specs :=
  .cons (SpecEntryLe.of_same fun _ _ _ _ h => h) <|
  .cons (SpecEntryLe.of_same fun _ _ _ _ h => h) <|
  .cons (SpecEntryLe.of_same tickReluctant_legacy_le) <|
  .cons (SpecEntryLe.of_same scaleDeltaProbe_legacy_le) <|
  .cons (SpecEntryLe.of_same updateSmooth_legacy_le) <|
  .cons (SpecEntryLe.of_same scaleDelta_legacy_le) <|
  .cons (SpecEntryLe.of_same fun _ _ _ _ h => h) <|
  .cons (SpecEntryLe.of_same fun _ _ _ _ h => h) <|
  .cons (SpecEntryLe.of_same fun _ _ _ _ h => h) <|
  .cons (SpecEntryLe.of_same elimDeltaTicks_legacy_le) <|
  .cons (SpecEntryLe.of_same lcgNext_legacy_le) <|
  .cons (SpecEntryLe.of_same extGet64_legacy_le) <|
  .cons (SpecEntryLe.of_same extSet64_legacy_le) <|
  .cons (SpecEntryLe.of_same modeStateInit_legacy_le) <|
  .cons (SpecEntryLe.of_same swapAverages_legacy_le) .nil

private def LegacySwapInv (c : FullCfg) (s0 : FullState) (hp : BitVec 64) (h : FullHdr)
    (Fr : Mem 64 → Prop) : Prop :=
  hp = c.hdr ∧
  ∃ s : FullState,
    h = toFullHdr c s ∧ s.core = s0.core ∧ s.LengthsOk c ∧
    FullExtScratchPres s0 s ∧ Fr = hole c s [.glue_used]

private theorem legacySwapInv_st (c : FullCfg) (s0 : FullState) :
    ∀ hp h Fr v, LegacySwapInv c s0 hp h Fr → LegacySwapInv c s0 hp (h.set_stable v) Fr := by
  rintro hp h Fr v ⟨rfl, s, rfl, hcore, hlen, hext, rfl⟩
  let s' : FullState := { core := s.core, scratch := { s.scratch with stable := v } }
  exact ⟨rfl, s', (toFullHdr_with_stable c s v).symm, hcore,
    ⟨hlen.core_ok, scratchLengths_with_stable c s.scratch v hlen.scratch_ok⟩,
    hext, (hole_with_stable c s v).symm⟩

private theorem legacySwapInv_fb (c : FullCfg) (s0 : FullState) :
    ∀ hp h Fr v, LegacySwapInv c s0 hp h Fr →
      LegacySwapInv c s0 hp (h.set_ema_fast_biased v) Fr := by
  rintro hp h Fr v ⟨rfl, s, rfl, hcore, hlen, hext, rfl⟩
  let s' : FullState := { core := s.core, scratch := { s.scratch with ema_fast_biased := v } }
  exact ⟨rfl, s', (toFullHdr_with_fb c s v).symm, hcore,
    ⟨hlen.core_ok, scratchLengths_with_fb c s.scratch v hlen.scratch_ok⟩,
    hext, (hole_with_fb c s v).symm⟩

private theorem legacySwapInv_fe (c : FullCfg) (s0 : FullState) :
    ∀ hp h Fr v, LegacySwapInv c s0 hp h Fr →
      LegacySwapInv c s0 hp (h.set_ema_fast_exp v) Fr := by
  rintro hp h Fr v ⟨rfl, s, rfl, hcore, hlen, hext, rfl⟩
  let s' : FullState := { core := s.core, scratch := { s.scratch with ema_fast_exp := v } }
  exact ⟨rfl, s', (toFullHdr_with_fe c s v).symm, hcore,
    ⟨hlen.core_ok, scratchLengths_with_fe c s.scratch v hlen.scratch_ok⟩,
    hext, (hole_with_fe c s v).symm⟩

private theorem legacySwapInv_sb (c : FullCfg) (s0 : FullState) :
    ∀ hp h Fr v, LegacySwapInv c s0 hp h Fr →
      LegacySwapInv c s0 hp (h.set_ema_slow_biased v) Fr := by
  rintro hp h Fr v ⟨rfl, s, rfl, hcore, hlen, hext, rfl⟩
  let s' : FullState := { core := s.core, scratch := { s.scratch with ema_slow_biased := v } }
  exact ⟨rfl, s', (toFullHdr_with_sb c s v).symm, hcore,
    ⟨hlen.core_ok, scratchLengths_with_sb c s.scratch v hlen.scratch_ok⟩,
    hext, (hole_with_sb c s v).symm⟩

private theorem legacySwapInv_se (c : FullCfg) (s0 : FullState) :
    ∀ hp h Fr v, LegacySwapInv c s0 hp h Fr →
      LegacySwapInv c s0 hp (h.set_ema_slow_exp v) Fr := by
  rintro hp h Fr v ⟨rfl, s, rfl, hcore, hlen, hext, rfl⟩
  let s' : FullState := { core := s.core, scratch := { s.scratch with ema_slow_exp := v } }
  exact ⟨rfl, s', (toFullHdr_with_se c s v).symm, hcore,
    ⟨hlen.core_ok, scratchLengths_with_se c s.scratch v hlen.scratch_ok⟩,
    hext, (hole_with_se c s v).symm⟩

private theorem adapt_extGet64 {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hGet : Γ.Has "kissat_ext_get64" Proof.Limits.Spec.m7Get64Spec) :
    Γ.Has "kissat_ext_get64" (extGet64SpecWith (LegacySwapInv c s0)) := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨h0, gu, Fr, R, ⟨rfl, s, rfl, _hc, hlen, _hext, rfl⟩, hgl, hm, hQ⟩
  let s_in : FullState := { core := s.core, scratch := { s.scratch with glue_used := gu } }
  have hgu_s : (toFullHdr c s).glue_used = c.pGlueUsed := rfl
  have hlen_in : s_in.LengthsOk c :=
    ⟨hlen.core_ok, scratchLengths_with_glueUsed c s.scratch gu hgl hlen.scratch_ok⟩
  have hmem_in : (FullMem c s_in ⋆ R) m := by
    rw [fullMem_open c s_in [.glue_used] (by decide) R]
    dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
      ArrayField.elemTy, s_in]
    rw [toFullHdr_with_glueUsed, hole_with_glueUsed, ← hgu_s, ← sep_assoc, ← sep_assoc]
    exact hm
  refine hGet (c.hdr, idx, ()) m Q X ⟨c, s_in, R, rfl, hlen_in, hmem_in, ?_⟩
  simpa only [extGet64Val_eq_m7] using hQ

private theorem adapt_extSet64 {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hSet : Γ.Has "kissat_ext_set64" Proof.Limits.Spec.m7Set64Spec) :
    Γ.Has "kissat_ext_set64" (extSet64SpecWith (LegacySwapInv c s0)) := by
  rintro ⟨hp, idx, val, ⟨⟩⟩ m Q X
    ⟨h0, gu, Fr, R, ⟨rfl, s, rfl, _hc, hlen, _hext, rfl⟩, hgl, hm, hQ⟩
  let s_in : FullState := { core := s.core, scratch := { s.scratch with glue_used := gu } }
  have hgu_s : (toFullHdr c s).glue_used = c.pGlueUsed := rfl
  have hlen_in : s_in.LengthsOk c :=
    ⟨hlen.core_ok, scratchLengths_with_glueUsed c s.scratch gu hgl hlen.scratch_ok⟩
  have hmem_in : (FullMem c s_in ⋆ R) m := by
    rw [fullMem_open c s_in [.glue_used] (by decide) R]
    dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
      ArrayField.elemTy, s_in]
    rw [toFullHdr_with_glueUsed, hole_with_glueUsed, ← hgu_s, ← sep_assoc, ← sep_assoc]
    exact hm
  refine hSet (c.hdr, idx, val, ()) m Q X ⟨c, s_in, R, rfl, hlen_in, hmem_in, fun m' hm' => ?_⟩
  rw [fullMem_open c _ [.glue_used] (by decide) R] at hm'
  dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get, ArrayField.elemTy] at hm'
  rw [toFullHdr_with_glueUsed, toFullHdr_with_glueUsed, hole_with_glueUsed, hole_with_glueUsed,
    ← hgu_s, ← sep_assoc, ← sep_assoc] at hm'
  exact hQ m' (by simpa only [← extSet64List_eq_m7] using hm')

private theorem adapt_modeStateInit {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hInit : Γ.Has "kissat_mode_state_init" Proof.Limits.Spec.step13M7StateInitSpec) :
    Γ.Has "kissat_mode_state_init"
      (modeStateInitSpecWith (LegacySwapInv c s0) (fun _ _ => True)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h0, gu, Fr, R, ⟨rfl, s, rfl, hcore, hlen, hext, rfl⟩, hgl, hm, hQ⟩
  let s_in : FullState := { core := s.core, scratch := { s.scratch with glue_used := gu } }
  have hgu_s : (toFullHdr c s).glue_used = c.pGlueUsed := rfl
  have hlen_in : s_in.LengthsOk c :=
    ⟨hlen.core_ok, scratchLengths_with_glueUsed c s.scratch gu hgl hlen.scratch_ok⟩
  have hmem_in : (FullMem c s_in ⋆ R) m := by
    rw [fullMem_open c s_in [.glue_used] (by decide) R]
    dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
      ArrayField.elemTy, s_in]
    rw [toFullHdr_with_glueUsed, hole_with_glueUsed, ← hgu_s, ← sep_assoc, ← sep_assoc]
    exact hm
  refine hInit (c.hdr, ()) m Q X
    ⟨c, s_in, R, rfl, hlen_in, hmem_in, fun _ s' m' hcore' hlen' ⟨hext', hpre', hok'⟩ hm' => ?_⟩
  dsimp only [fullSafetySlice] at hlen' hm'
  rw [fullMem_open c s' [.glue_used] (by decide) R] at hm'
  dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get, ArrayField.elemTy] at hm'
  rw [← hgu_s, ← sep_assoc, ← sep_assoc] at hm'
  have hext_s' : FullExtScratchPres s0 s' := ⟨hext'.1.trans hext.1, hext'.2.trans hext.2⟩
  have hinit_s' : ModeStateInitOk s'.scratch.glue_used :=
    ⟨hok'.1, by simpa only [extGet64Val_eq_m7, ← guMagicIdx_eq, ← searchMagic_eq] using hok'.2⟩
  have hcore_s' : s'.core = s0.core := by
    have hs' : s'.core = s_in.core := hcore'
    exact hs'.trans hcore
  exact hQ (toFullHdr c s') s'.scratch.glue_used (hole c s' [.glue_used]) m' trivial
    ⟨rfl, s', rfl, hcore_s', hlen', hext_s', rfl⟩ rfl hpre' hinit_s' hm'

public theorem cert :
    SegCert Proof.Float64.Spec.specs Src.Limits.fns Proof.Limits.Spec.specs := by
  intro Γ hdeps hrows
  have hAdd : Γ.Has "f64u_add" Spec.Float64.f64uAddSpec :=
    Env.Sat.has hdeps (List.getElem_mem (l := Proof.Float64.Spec.specs) (n := 3) (by decide))
      Proof.Float64.Spec.f64uPure2Spec_xfree
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec :=
    Env.Sat.has hdeps (List.getElem_mem (l := Proof.Float64.Spec.specs) (n := 4) (by decide))
      Proof.Float64.Spec.f64uPure2Spec_xfree
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec :=
    Env.Sat.has hdeps (List.getElem_mem (l := Proof.Float64.Spec.specs) (n := 5) (by decide))
      Proof.Float64.Spec.f64uPure2Spec_xfree
  have hFrom : Γ.Has "f64u_from_u64" Spec.Float64.f64uFromU64Spec :=
    Env.Sat.has hdeps (List.getElem_mem (l := Proof.Float64.Spec.specs) (n := 8) (by decide))
      Proof.Float64.Spec.f64uPure1Spec_xfree
  have hTo : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    Env.Sat.has hdeps (List.getElem_mem (l := Proof.Float64.Spec.specs) (n := 9) (by decide))
      Proof.Float64.Spec.f64uPure1Spec_xfree
  have hLog : Γ.Has "f64u_log10_u64" Spec.Float64.f64uLog10U64Spec :=
    Env.Sat.has hdeps (List.getElem_mem (l := Proof.Float64.Spec.specs) (n := 11) (by decide))
      Proof.Float64.Spec.f64uPure1Spec_xfree
  have hMaxL : Γ.Has "kissat_max_u64" Proof.Limits.Spec.schedMaxU64Spec :=
    Env.Sat.has hrows (List.getElem_mem (l := Proof.Limits.Spec.specs) (n := 8) (by decide))
      Proof.Limits.Spec.schedMaxU64Spec_xfree
  have hGetL : Γ.Has "kissat_ext_get64" Proof.Limits.Spec.m7Get64Spec :=
    Env.Sat.has hrows (List.getElem_mem (l := Proof.Limits.Spec.specs) (n := 11) (by decide))
      Proof.Limits.Spec.m7Get64Spec_xfree
  have hSetL : Γ.Has "kissat_ext_set64" Proof.Limits.Spec.m7Set64Spec :=
    Env.Sat.has hrows (List.getElem_mem (l := Proof.Limits.Spec.specs) (n := 12) (by decide))
      Proof.Limits.Spec.m7Set64Spec_xfree
  have hInitL : Γ.Has "kissat_mode_state_init" Proof.Limits.Spec.step13M7StateInitSpec :=
    Env.Sat.has hrows (List.getElem_mem (l := Proof.Limits.Spec.specs) (n := 13) (by decide))
      Proof.Limits.Spec.step13M7StateInitSpec_xfree
  have hMax : Γ.Has "kissat_max_u64" maxU64Spec := fun a m Q X h => hMaxL a m Q X h
  exact
    ⟨ SpecEntry.Impl.of (kissat_isqrt_wp Γ)
    , SpecEntry.Impl.of (kissat_ilog10_wp Γ)
    , SpecEntry.Impl.of (fun a m Q X h =>
        kissat_tick_reluctant_wp Γ a m Q X (tickReluctant_legacy_le a m Q X h))
    , SpecEntry.Impl.of (fun a m Q X h =>
        kissat_scale_delta_probe_wp Γ hLog hSub hMul hAdd hFrom hTo a m Q X
          (scaleDeltaProbe_legacy_le a m Q X h))
    , SpecEntry.Impl.of (fun a m Q X h =>
        kissat_update_smooth_wp Γ hFrom hSub hMul hAdd a m Q X
          (updateSmooth_legacy_le a m Q X h))
    , SpecEntry.Impl.of (fun a m Q X h =>
        kissat_scale_delta_wp Γ hLog hSub hMul hAdd hFrom hTo a m Q X
          (scaleDelta_legacy_le a m Q X h))
    , SpecEntry.Impl.of (kissat_fill_u64_wp Γ)
    , SpecEntry.Impl.of (kissat_sort_u32_wp Γ)
    , SpecEntry.Impl.of (kissat_max_u64_wp Γ)
    , SpecEntry.Impl.of (fun a m Q X h =>
        kissat_elim_delta_ticks_wp Γ hMax a m Q X (elimDeltaTicks_legacy_le a m Q X h))
    , SpecEntry.Impl.of (fun a m Q X h =>
        kissat_lcg_next_wp Γ a m Q X (lcgNext_legacy_le a m Q X h))
    , SpecEntry.Impl.of (fun a m Q X h =>
        kissat_ext_get64_wp Γ a m Q X (extGet64_legacy_le a m Q X h))
    , SpecEntry.Impl.of (fun a m Q X h =>
        kissat_ext_set64_wp Γ a m Q X (extSet64_legacy_le a m Q X h))
    , SpecEntry.Impl.of (by
        rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s0, R, rfl, hlen0, hm0, hQ0⟩
        dsimp only [fullSafetySlice] at hlen0 hm0
        have hgl0 : s0.scratch.glue_used.length = 64 := hlen0.scratch_ok.glue_used_len
        have hgu0 : (toFullHdr c s0).glue_used = c.pGlueUsed := rfl
        have hmem0 : (Eq ((toFullHdr c s0).At c.hdr) ⋆
            array (t := i32) (toFullHdr c s0).glue_used s0.scratch.glue_used ⋆
            hole c s0 [.glue_used] ⋆ R) m := by
          rw [fullMem_open c s0 [.glue_used] (by decide) R] at hm0
          dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
            ArrayField.elemTy] at hm0
          rw [← hgu0, ← sep_assoc, ← sep_assoc] at hm0
          exact hm0
        refine kissat_mode_state_init_wp_framed (fun _ _ => True) (fun _ => trivial) Γ
          (adapt_extGet64 c s0 hGetL) (adapt_extSet64 c s0 hSetL) (c.hdr, ()) m Q X
          ⟨toFullHdr c s0, s0.scratch.glue_used, hole c s0 [.glue_used], R,
            ⟨rfl, s0, rfl, rfl, hlen0, ⟨rfl, rfl⟩, rfl⟩, hgl0, hmem0, ?_⟩
        rintro _ gu' Fr' m' _ ⟨_, s_b, rfl, hcore_b, hlen_b, hext_b, rfl⟩ _ hpre hok hm'
        let s' : FullState := { core := s_b.core, scratch := { s_b.scratch with glue_used := gu' } }
        have hlen' : s'.LengthsOk c :=
          ⟨hlen_b.core_ok, scratchLengths_with_glueUsed c s_b.scratch gu' hok.1 hlen_b.scratch_ok⟩
        have hmem' : (FullMem c s' ⋆ R) m' := by
          rw [fullMem_open c s' [.glue_used] (by decide) R]
          dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
            ArrayField.elemTy, s']
          rw [toFullHdr_with_glueUsed, hole_with_glueUsed, ← hgu0, ← sep_assoc, ← sep_assoc]
          exact hm'
        have hinit : Proof.Limits.Spec.M7StateInitOk gu' :=
          ⟨hok.1, by
            simpa only [← extGet64Val_eq_m7, ← guMagicIdx_eq, ← searchMagic_eq] using hok.2⟩
        exact hQ0 () s' m' hcore_b hlen' ⟨hext_b, hpre, hinit⟩ hmem')
    , SpecEntry.Impl.of (by
        rintro ⟨hp, old_m, new_m, ⟨⟩⟩ m Q X ⟨c, s0, R, rfl, hlen0, hm0, hQ0⟩
        dsimp only [fullSafetySlice] at hlen0 hm0
        have hgl0 : s0.scratch.glue_used.length = 64 := hlen0.scratch_ok.glue_used_len
        have hgu0 : (toFullHdr c s0).glue_used = c.pGlueUsed := rfl
        have hmem0 : (Eq ((toFullHdr c s0).At c.hdr) ⋆
            array (t := i32) (toFullHdr c s0).glue_used s0.scratch.glue_used ⋆
            hole c s0 [.glue_used] ⋆ R) m := by
          rw [fullMem_open c s0 [.glue_used] (by decide) R] at hm0
          dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
            ArrayField.elemTy] at hm0
          rw [← hgu0, ← sep_assoc, ← sep_assoc] at hm0
          exact hm0
        refine kissat_swap_averages_wp_framed (fun _ _ => True)
          (legacySwapInv_st c s0) (legacySwapInv_fb c s0) (legacySwapInv_fe c s0)
          (legacySwapInv_sb c s0) (legacySwapInv_se c s0)
          (fun _ h0 h_mid Fr _ _ hInv _ hgu => ⟨h_mid, trivial, hInv, hgu, rfl⟩)
          Γ (adapt_modeStateInit c s0 hInitL) (adapt_extGet64 c s0 hGetL)
          (adapt_extSet64 c s0 hSetL) (c.hdr, old_m, new_m, ()) m Q X
          ⟨toFullHdr c s0, s0.scratch.glue_used, hole c s0 [.glue_used], R,
            ⟨rfl, s0, rfl, rfl, hlen0, ⟨rfl, rfl⟩, rfl⟩, hgl0, hmem0, ?_⟩
        rintro h_b fb fe sb se gu' Fr' m' _st' _h' _
          ⟨_, s_b, rfl, hcore_b, hlen_b, hext_b, rfl⟩ _ hpre hok hm'
        let st' : BitVec 64 := if new_m ≠ 0#64 then 1#64 else 0#64
        let s' : FullState := { core := s_b.core, scratch := { s_b.scratch with
          stable := st', ema_fast_biased := fb, ema_fast_exp := fe,
          ema_slow_biased := sb, ema_slow_exp := se, glue_used := gu' } }
        have hlen' : s'.LengthsOk c :=
          ⟨hlen_b.core_ok, scratchLengths_with_swap c s_b.scratch st' fb fe sb se gu' hok.1
            hlen_b.scratch_ok⟩
        have hmem' : (FullMem c s' ⋆ R) m' := by
          rw [fullMem_open c s' [.glue_used] (by decide) R]
          dsimp only [List.map, sepL_with, arrAt, ArrayField.ptr, ArrayField.get,
            ArrayField.elemTy, s']
          rw [toFullHdr_with_swap, hole_with_swap, ← hgu0, ← sep_assoc, ← sep_assoc]
          exact hm'
        have hinit : Proof.Limits.Spec.M7StateInitOk gu' :=
          ⟨hok.1, by
            simpa only [← extGet64Val_eq_m7, ← guMagicIdx_eq, ← searchMagic_eq] using hok.2⟩
        exact hQ0 () s' m' hcore_b hlen' ⟨hext_b, hpre, hinit⟩ hmem')
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Limits.Shim
