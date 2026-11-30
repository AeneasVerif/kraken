/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Reduce.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Reduce
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Spec Adapters for `Kissat.Proof.Reduce` R1 Leaves (`Proof.Reduce.ShimR1`)

Proves `oldSpec.Le newSpec` via `LegacyBridge` for the `3` R1 leaf functions of `Src.Reduce.fns`
(`kissat_reducible_less`, `kissat_reducible_sift`, `kissat_sort_reducibles`), keeping existing
`Proof/Reduce/*` files untouched.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Reduce

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Reduce.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

private theorem sortRedsOk_of_legacy {c : FullCfg} {s : FullState} {n : BitVec 64}
    (hlen : s.LengthsOk c) (hn_cap : n.toNat ≤ c.red_cap)
    (hrefs : ∀ k < n.toNat, (s.scratch.red_refs[k]?.getD 0#32).toNat + 2 < c.arena_cap) :
    SortRedsOk (toFullHdr c s) s.core.arena s.scratch.red_refs s.scratch.scratch_buf n := by
  have hred : c.red_cap < 2 * Ref.dimacsBound := c.hred
  have hscr : c.scratch_cap < Ref.dimacsBound := c.hscr
  unfold Ref.dimacsBound at hred hscr
  have hrr := hlen.scratch_ok.red_refs_len
  have hsb := hlen.scratch_ok.scratch_buf_len
  have har := hlen.core_ok.arena_len_arr
  have hcap_nat : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := by
    dsimp only [toFullHdr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, by omega, by omega, fun k hk => ?_⟩
  rw [har]
  exact hrefs k hk

private theorem lengthsOk_upd_red_scratch (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c)
    (rr' sb' : List (BitVec 32))
    (hrr : rr'.length = s.scratch.red_refs.length)
    (hsb : sb'.length = s.scratch.scratch_buf.length) :
    ({ s with scratch :=
        { s.scratch with red_refs := rr', scratch_buf := sb' } } : FullState).LengthsOk c :=
  LengthsOk.of_set hlen fun a => by cases a <;> first | exact hrr | exact hsb | rfl

private theorem scratchModifies_red_scratch (s : FullState) (rr' sb' : List (BitVec 32)) :
    ScratchModifies [.red_refs, .scratch_buf] s
      { s with scratch := { s.scratch with red_refs := rr', scratch_buf := sb' } } := by
  intro f hf
  cases f <;> first | (exfalso; exact hf (by decide)) | rfl

/-- Row refinement `redLessSpec.Le reducibleLessSpec`. -/
public theorem reducibleLess_legacy_le : redLessSpec.Le reducibleLessSpec := by
  rintro ⟨arp, a, b, ⟨⟩⟩ m Q X ⟨ar, R, ⟨ha, hb⟩, hm, hQ⟩
  exact ⟨ar, R, ha, hb, hm, hQ (reducibleLess ar a b, ()) () m trivial hm⟩

/-- Row refinement `redSiftSpec.Le reducibleSiftSpec`. -/
public theorem reducibleSift_legacy_le : redSiftSpec.Le reducibleSiftSpec := by
  rintro ⟨arp, rrp, start, n, ⟨⟩⟩ m Q X ⟨⟨ar, rr⟩, R, ⟨hs, hn, hn62, hrefs⟩, hm, hQ⟩
  refine ⟨ar, rr, R, hs, hn, hn62, hrefs, by simp only [sep_assoc] at hm ⊢; exact hm, ?_⟩
  intro rr' m' hlen' hout' hsub' hm'
  exact hQ () rr' m' ⟨hlen', hout', hsub'⟩ (by simp only [sep_assoc] at hm' ⊢; exact hm')

/-- Row refinement `sortRedsSpec.Le sortReduciblesSpec`. -/
public theorem sortReducibles_legacy_le : sortRedsSpec.Le sortReduciblesSpec := by
  rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨c, s, ⟨⟩, R, rfl, hlen, ⟨hn_cap, hrefs⟩, hm, hQ⟩
  have hok := sortRedsOk_of_legacy hlen hn_cap hrefs
  legacy_open [.arena, .red_refs, .scratch_buf] at hm
  refine ⟨toFullHdr c s, s.core.arena, s.scratch.red_refs, s.scratch.scratch_buf,
    hole c s [.arena, .red_refs, .scratch_buf] ⋆ R, hok, ?_, ?_⟩
  · dsimp only [SortRedsMem]
    simp only [sep_assoc] at hm ⊢
    exact hm
  · intro rr' sb' m' hrr' hsb' hsub' hm'
    let s' : FullState :=
      { s with scratch := { s.scratch with red_refs := rr', scratch_buf := sb' } }
    have hlen' : s'.LengthsOk c := lengthsOk_upd_red_scratch c s hlen rr' sb' hrr' hsb'
    refine hQ () s' m' hlen' ⟨rfl, scratchModifies_red_scratch s rr' sb', hsub'⟩ ?_
    dsimp only [SortRedsMem] at hm'
    legacy_close [.arena, .red_refs, .scratch_buf] (s := s') at hm'

/-- Table-length check for `Spec.Reduce.specs`. -/
public theorem reduce_specs_length : Spec.Reduce.specs.length = 5 := rfl

/-- Exact 1:1 signature and row-order parity between `Spec.Reduce.specs` and
`Proof.Reduce.Spec.specs`. -/
public theorem reduce_specs_sigs :
    Spec.Reduce.specs.map SpecEntry.sig = Proof.Reduce.Spec.specs.map SpecEntry.sig := rfl

end LeanQbe.T.Examples.Kissat.Proof.Reduce
