/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proofs.Arena.Basic

/-!
# Canonical Specification Table & Legacy Flip-the-Table Shim for `Arena` (`Proof.Arena.Spec`)

Flips `specs` to the small-footprint `Spec.Arena.specs` contracts while preserving the legacy
`has_kissat_arena_next` / `has_kissat_allocate_clause` signatures via `.of_le` and
`Proof.Spec.LegacyBridge` so all `15` unported caller subsystems compile with `0` edits.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Arena.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Arena
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src

private theorem arenaSkipShrk_eq (ar : List (BitVec 32)) (alen : Nat) :
    ∀ (p fuel : Nat),
      LeanQbe.T.Examples.Kissat.Spec.Arena.arenaSkipShrk ar alen p fuel =
        fullArenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold LeanQbe.T.Examples.Kissat.Spec.Arena.arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq ar alen (p + 1) fuel
      · rfl
    · rfl

private theorem arenaNextOff_eq (ar : List (BitVec 32)) (alen cref : Nat) :
    LeanQbe.T.Examples.Kissat.Spec.Arena.arenaNextOff ar alen cref =
      fullArenaNextOff ar alen cref := by
  unfold LeanQbe.T.Examples.Kissat.Spec.Arena.arenaNextOff fullArenaNextOff
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · exact arenaSkipShrk_eq _ _ _ _
      · rfl

private theorem bv64_arena_len_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : (BitVec.ofNat 64 s.core.arena_len).toNat = s.core.arena_len := by
  have h1 := hlen.core_ok.arena_len_le; have h2 := c.harena; unfold dimacsBound at h2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_arena_cap_toNat {c : FullCfg} :
    (BitVec.ofNat 64 c.arena_cap).toNat = c.arena_cap := by
  have h2 := c.harena; unfold dimacsBound at h2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      omega)]

private theorem bv64_arena_cap_lt62 {c : FullCfg} :
    (BitVec.ofNat 64 c.arena_cap).toNat < 2 ^ 62 := by
  rw [bv64_arena_cap_toNat]; have h2 := c.harena; unfold dimacsBound at h2; omega

public section

theorem fullArenaNextSpec_xfree : Spec.XFree fullArenaNextSpec := by xfree

theorem fullAllocClSpec_xfree : Spec.XFree fullAllocClSpec := by xfree

/-- Canonical `SpecEntry` table flipped to `Spec.Arena.specs`, matching `Src.Arena.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  LeanQbe.T.Examples.Kissat.Spec.Arena.specs

theorem specs_sigs : specs.map SpecEntry.sig = Arena.fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup :=
  LeanQbe.T.Examples.Kissat.Spec.Arena.specs_nodup

theorem specs_noExit : specs.all SpecEntry.noExit = true :=
  LeanQbe.T.Examples.Kissat.Spec.Arena.specs_noExit

/-- Legacy `FullMem` refinement into small-footprint `Spec.Arena.arenaNextSpec`. -/
theorem arenaNext_legacy_le :
    fullArenaNextSpec.Le LeanQbe.T.Examples.Kissat.Spec.Arena.arenaNextSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q _ ⟨c, s, R, rfl, hlen, hm, hQ⟩
  legacy_open [.arena] at hm
  have hlen_nat := bv64_arena_len_toNat hlen
  have hcap_nat := bv64_arena_cap_toNat (c := c)
  refine ⟨toFullHdr c s, s.core.arena, hole c s [.arena] ⋆ R,
    ⟨by dsimp only [toFullHdr]; rw [hlen_nat, hcap_nat]; exact hlen.core_ok.arena_len_le,
     by dsimp only [toFullHdr]; rw [hcap_nat]; exact hlen.core_ok.arena_len_arr,
     bv64_arena_cap_lt62⟩,
    ?_, ?_⟩
  · rw [Std.ExtHashMap.sep_assoc]
    exact hm
  dsimp only [toFullHdr]
  rwa [hlen_nat, arenaNextOff_eq]

/-- Legacy `FullMem` refinement into small-footprint `Spec.Arena.allocClauseSpec`. -/
theorem allocCl_legacy_le :
    fullAllocClSpec.Le LeanQbe.T.Examples.Kissat.Spec.Arena.allocClauseSpec := by
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q _ ⟨c, s, R, rfl, hlen, hm, hQ⟩
  legacy_open [.arena] at hm
  have hlen_nat := bv64_arena_len_toNat hlen
  have hcap_nat := bv64_arena_cap_toNat (c := c)
  have hcap_bd : c.arena_cap < 2 * dimacsBound := c.harena
  have hlen_le : s.core.arena_len ≤ c.arena_cap := hlen.core_ok.arena_len_le
  have hlen_arr : s.core.arena.length = c.arena_cap := hlen.core_ok.arena_len_arr
  have hsz_lt : sz.toNat < 2 ^ 32 := sz.isLt
  unfold dimacsBound at hcap_bd
  refine ⟨toFullHdr c s, s.core.arena, hole c s [.arena] ⋆ R,
    ⟨by dsimp only [toFullHdr]; rw [hlen_nat, hcap_nat]; exact hlen_le,
     by dsimp only [toFullHdr]; rw [hcap_nat]; exact hlen_arr,
     bv64_arena_cap_lt62⟩,
    ?_, ?_⟩
  · rw [Std.ExtHashMap.sep_assoc]
    exact hm
  have hcond :
      ((toFullHdr c s).arena_cap.toNat - (toFullHdr c s).arena_len.toNat < 3 + sz.toNat) ↔
        (c.arena_cap - s.core.arena_len < 3 + sz.toNat) := by
    change (BitVec.ofNat 64 c.arena_cap).toNat - (BitVec.ofNat 64 s.core.arena_len).toNat <
      3 + sz.toNat ↔ _
    rw [hlen_nat, hcap_nat]
  by_cases hoom : c.arena_cap - s.core.arena_len < 3 + sz.toNat
  · have hoom' :
        (toFullHdr c s).arena_cap.toNat - (toFullHdr c s).arena_len.toNat < 3 + sz.toNat :=
      hcond.mpr hoom
    rw [ite_eq_left hoom] at hQ
    rw [ite_eq_left hoom']
    exact hQ
  · have hoom' :
        ¬ ((toFullHdr c s).arena_cap.toNat - (toFullHdr c s).arena_len.toNat < 3 + sz.toNat) :=
      fun h => hoom (hcond.mp h)
    rw [ite_eq_right hoom] at hQ
    rw [ite_eq_right hoom']
    intro m' hm'
    have hfit : s.core.arena_len + 3 + sz.toNat ≤ c.arena_cap := by omega
    let arena' :=
      ((s.core.arena.set s.core.arena_len
        (LeanQbe.T.Examples.Kissat.Spec.Arena.arenaHdrWord glue red)).set
        (s.core.arena_len + 1) 2#32).set (s.core.arena_len + 2) sz
    let s' : FullState :=
      { s with core := { s.core with
        arena_len := s.core.arena_len + 3 + sz.toNat, arena := arena' } }
    have hlen' : s'.LengthsOk c :=
      ⟨{ hlen.core_ok with
          arena_len_arr := by simp [s', arena', hlen_arr]
          arena_len_le := hfit }, hlen.scratch_ok⟩
    have hpres : ∀ i < s.core.arena_len, arena'[i]? = s.core.arena[i]? := fun i hi => by
      dsimp only [arena']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
    have h0_eq : arena'[s.core.arena_len]?.getD 0#32 =
        LeanQbe.T.Examples.Kissat.Spec.Arena.arenaHdrWord glue red := by
      dsimp only [arena']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega), Option.getD_some]
    have hns : (arena'[s.core.arena_len]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
      rw [h0_eq]; exact arenaHdrWord_and_shrk_zero glue red
    have hng : (arena'[s.core.arena_len]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
      rw [h0_eq]; exact arenaHdrWord_and_garb_zero glue red
    have hred : (arena'[s.core.arena_len]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ↔ red = true := by
      rw [h0_eq]; exact arenaHdrWord_and_red_iff glue red
    have hsr : (arena'[s.core.arena_len + 1]?.getD 0#32).toNat = 2 := by
      dsimp only [arena']; rw [List.getElem?_set_ne (by
          omega), List.getElem?_set_self (by simp [hlen_arr]; omega)]; rfl
    have hsz : (arena'[s.core.arena_len + 2]?.getD 0#32).toNat = sz.toNat := by
      dsimp only [arena']
      rw [List.getElem?_set_self (by simp [hlen_arr]; omega), Option.getD_some]
    have hhdr :
        (toFullHdr c s).set_arena_len ((toFullHdr c s).arena_len + 3#64 + sz.setWidth 64) =
          toFullHdr c s' := by
      have hbv : (toFullHdr c s).arena_len + 3#64 + sz.setWidth 64 =
          BitVec.ofNat 64 (s.core.arena_len + 3 + sz.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have hsw64 : sz.setWidth 64 = BitVec.ofNat 64 sz.toNat := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        change (BitVec.ofNat 64 s.core.arena_len + 3#64 + sz.setWidth 64).toNat = _
        rw [hsw64]; bv_omega
      rw [hbv]
      have hsw := toFullHdr_setWord .arena_len rfl c s
        (BitVec.ofNat 64 (s.core.arena_len + 3 + sz.toNat))
      dsimp only [Kissat.Spec.FullHdr.setWord, HdrWordField.set] at hsw
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hsw
      exact hsw
    have har_eq :
        ((s.core.arena.set (toFullHdr c s).arena_len.toNat
          (LeanQbe.T.Examples.Kissat.Spec.Arena.arenaHdrWord glue red)).set
          ((toFullHdr c s).arena_len.toNat + 1) 2#32).set
          ((toFullHdr c s).arena_len.toNat + 2) sz = arena' := by
      change ((s.core.arena.set (BitVec.ofNat 64 s.core.arena_len).toNat _).set
        ((BitVec.ofNat 64 s.core.arena_len).toNat + 1) _).set
        ((BitVec.ofNat 64 s.core.arena_len).toNat + 2) sz = arena'
      rw [hlen_nat]
    have hhm' : (FullMem c s' ⋆ R) m' := by
      rw [hhdr, show (toFullHdr c s).arena = c.pArena from rfl, har_eq] at hm'
      legacy_close [.arena] (s := s') at hm'
    exact hQ arena' m' hlen' hpres hns hng hred hsr hsz hhm'

theorem has_kissat_arena_next {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_arena_next" fullArenaNextSpec :=
  (LeanQbe.T.Examples.Kissat.Spec.Arena.has_kissat_arena_next h).of_le arenaNext_legacy_le

theorem has_kissat_allocate_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_allocate_clause" fullAllocClSpec :=
  (LeanQbe.T.Examples.Kissat.Spec.Arena.has_kissat_allocate_clause h).of_le allocCl_legacy_le

end

end LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
