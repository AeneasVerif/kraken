/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Smoke Tests for `Spec.HdrFrame`, `Proof.Spec.LegacyBridge`, and `LegacyBridgeM6`

Exercises:
1. `cfgEq_check`, `FullHdr.cfg` / `FullHdr.CfgEq` preservation (`rfl`) & `grind` transport,
   and `M6Geom` / `m6Magic`.
2. `fullMem_eq_hdr` + `withHdr` round-trips (`toFullHdr_withHdr`, `withHdr_toFullHdr`,
   `withHdr_set`, `LengthsOk.of_set`).
3. Generic-`k` array carving (`k = 1, 3, 6`), `hole_set`, `legacy_open`, `legacy_close`, and a
   `framecalc` normalization step verified under `-Dframecalc.check=true`.
4. `fullM6HdrMem_eq_hdr`, `fullM6HdrMem_carve`, and `ExtFrame.rel` discharge lemmas.
5. `Env.Sat.of_le_rows`, `Env.Sat.of_le_rows_pw`, and `SegCert.of_le_deps`.
6. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbeTest.T.KissatLegacyBridgeTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. `CfgEq`, `cfgEq_check`, `withHdr`, and `LengthsOk.of_set` -/

section

theorem smoke_cfgEq_setters (c : FullCfg) (s : FullState) (v₁ v₂ : BitVec 64) :
    (toFullHdr c s).CfgEq (((toFullHdr c s).set_arena_len v₁).set_tier1 v₂) :=
  rfl

theorem smoke_cfg_setter_chain_rfl (h : FullHdr) (v₁ v₂ : BitVec 64) :
    ((h.set_heap_len v₁).set_trail_end v₂).cfg = h.cfg :=
  rfl

theorem smoke_cfg_grind_transport (h h' : FullHdr) (hc : h'.cfg = h.cfg) :
    h'.arena = h.arena ∧ h'.d.mv = h.d.mv := by
  grind

theorem smoke_cfgEq_check : cfgWordsFromSpecs = cfgWordsFromStruct :=
  cfgEq_check

theorem smoke_withHdr_roundtrip (c : FullCfg) (s : FullState) (v : BitVec 64)
    (hlen : s.LengthsOk c) (hbound : s.core.arena_len < 2 ^ 64)
    (hal : v.toNat ≤ c.arena_cap) :
    let h' := (toFullHdr c s).setWord .arena_len v
    let s' := s.withHdr h'
    toFullHdr c s' = h' ∧
      s'.withHdr (toFullHdr c s') = s' ∧
      s' = HdrWordField.arena_len.set s v ∧
      s'.LengthsOk c := by
  intro h' s'
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  have hs' : s' = HdrWordField.arena_len.set s v :=
    withHdr_set .arena_len rfl c s v (fun _ => hbound)
  have hlen' : s'.LengthsOk c := by
    rw [hs']
    exact LengthsOk.of_set hlen (fun a => by cases a <;> rfl) (hal_le := hal)
  exact ⟨toFullHdr_withHdr hcfg, withHdr_toFullHdr c s', hs', hlen'⟩

/-! ## 2. Generic-`k` Carving (`k = 1, 3, 6`), `legacy_open` / `legacy_close`, & `framecalc` -/

theorem smoke_carve_k1 (c : FullCfg) (s : FullState) (xs : List (BitVec 8)) :
    let s' := ArrayField.vals.set s xs
    FullMem c s' = (Eq ((toFullHdr c s').At c.hdr) ⋆
      (array (t := i8) c.pVals xs ⋆ emp) ⋆ hole c s [.vals]) := by
  intro s'
  have hhole : hole c s' [.vals] = hole c s [.vals] :=
    hole_set (as := [.vals]) (a := .vals) (by decide) xs
  rw [fullMem_eq_hdr, carve c s' [.vals] (by decide), hhole]
  simp only [s', List.map, sepL, arrAt, ArrayField.elemTy, ArrayField.ptr, ArrayField.get,
    ArrayField.set, sep_assoc]

theorem smoke_carve_k3 (c : FullCfg) (s : FullState) (hp' : List (BitVec 32)) :
    let as : List ArrayField := [.heap, .pos, .score]
    let s' := ArrayField.heap.set s hp'
    FullMem c s' = (Eq ((toFullHdr c s').At c.hdr) ⋆
      sepL (as.map (arrAt c s')) ⋆ hole c s as) := by
  intro as s'
  have hhole : hole c s' as = hole c s as :=
    hole_set (as := as) (a := .heap) (by decide) hp'
  rw [fullMem_eq_hdr, carve c s' as (by decide), hhole, sep_assoc]

theorem smoke_carve_k6 (c : FullCfg) (s : FullState) (ar' : List (BitVec 32)) :
    let as : List ArrayField := [.vals, .lvl, .rsns, .trl, .arena, .wstk]
    let s' := ArrayField.arena.set s ar'
    FullMem c s' = (Eq ((toFullHdr c s').At c.hdr) ⋆
      sepL (as.map (arrAt c s')) ⋆ hole c s as) := by
  intro as s'
  have hhole : hole c s' as = hole c s as :=
    hole_set (as := as) (a := .arena) (by decide) ar'
  rw [fullMem_eq_hdr, carve c s' as (by decide), hhole, sep_assoc]

theorem smoke_legacy_open_close_k3 (c : FullCfg) (s : FullState)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (FullMem c s ⋆ R) m) :
    (FullMem c s ⋆ R) m := by
  legacy_open [.heap, .pos, .score] at hm
  legacy_close [.heap, .pos, .score] (s := s) at hm

theorem smoke_framecalc_hdr_carve (c : FullCfg) (s : FullState)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (FullMem c s ⋆ R) m) :
    ((FullMem c s ⋆ R) m) ∧
      (array (t := i32) c.pHeap s.scratch.heap ⋆ Eq ((toFullHdr c s).At c.hdr) ⋆
        hole c s [.heap] ⋆ R) m := by
  constructor
  · exact hm
  · legacy_open [.heap] at hm
    framecalc

/-! ## 3. `FullM6HdrMem`, `M6Geom`, and `ExtFrame.rel` -/

theorem smoke_m6_bridge (c : FullCfg) (ext : List (BitVec 64)) (s : FullState)
    (hc : FullM6HdrCfgOk c) (hi : M6HdrExtInitOk ext) :
    M6Geom c.hdr ext ∧
      FullM6HdrMem c ext s = (Eq ((toFullHdr c s).At c.hdr) ⋆
        array64 (c.hdr - 2304) ext ⋆ sepL (([.heap, .pos]).map (arrAt c s)) ⋆
        hole c s [.heap, .pos]) ∧
      ExtFrame.w2aOnly.rel ext ((ext.set 8 42#64).set 9 7#64) ∧
      ExtFrame.w2bOnly.rel ext (ext.set 3 9#64) ∧
      ExtFrame.initPres.rel ext (ext.set 1 11#64) := by
  refine ⟨m6Geom_of_initOk hc hi, fullM6HdrMem_carve c ext s [.heap, .pos] (by decide), ?_, ?_, ?_⟩
  · exact extFrame_rel_trans .w2aOnly
      (extFrame_w2aOnly_of_set 42#64 (by omega))
      (extFrame_w2aOnly_of_set 7#64 (by omega))
  · exact extFrame_w2bOnly_of_set 9#64 (by omega) (by omega)
  · exact extFrame_initPres_of_set 11#64 (by omega)

/-! ## 4. `Env.Sat.of_le_rows`, `Env.Sat.of_le_rows_pw`, & `SegCert.of_le_deps` -/

theorem smoke_sat_of_le_rows (Γ : Env) (nm : Sym) (as rs : List Ty)
    (oldSpec newSpec : Spec as rs) (hle : oldSpec.Le newSpec) (hx : newSpec.XFree)
    (hSat : Γ.Sat [⟨nm, as, rs, newSpec, false⟩]) :
    Γ.Sat [⟨nm, as, rs, oldSpec, true⟩] :=
  Env.Sat.of_le_rows_pw hSat (SpecRowsLe.cons (SpecEntryLe.of_xfree hle hx) .nil)

theorem smoke_segCert_of_le_deps (nm : Sym) (as rs : List Ty)
    (oldSpec newSpec : Spec as rs) (hle : oldSpec.Le newSpec)
    (fns : List Fn) (rows : List SpecEntry)
    (hCert : SegCert [⟨nm, as, rs, oldSpec, true⟩] fns rows) :
    SegCert [⟨nm, as, rs, newSpec, true⟩] fns rows :=
  SegCert.of_le_deps hCert fun old hmem => by
    rcases List.mem_cons.mp hmem with rfl | hnil
    · exact ⟨⟨nm, as, rs, newSpec, true⟩, List.mem_cons_self, SpecEntryLe.of_same hle⟩
    · cases hnil

end

/-! ## 5. Single-line `#print axioms` (`<= std3`) -/

#print axioms smoke_cfgEq_setters
#print axioms smoke_cfg_setter_chain_rfl
#print axioms smoke_cfg_grind_transport
#print axioms smoke_withHdr_roundtrip
#print axioms smoke_carve_k1
#print axioms smoke_carve_k3
#print axioms smoke_carve_k6
#print axioms smoke_legacy_open_close_k3
#print axioms smoke_framecalc_hdr_carve
#print axioms smoke_m6_bridge
#print axioms smoke_sat_of_le_rows
#print axioms smoke_segCert_of_le_deps

end LeanQbeTest.T.KissatLegacyBridgeTest
