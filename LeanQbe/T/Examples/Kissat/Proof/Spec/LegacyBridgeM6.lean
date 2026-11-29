/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Header
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Core
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Kissat Legacy `FullM6HdrMem` ↔ `FullHdr` & `M6HdrExt` Bridge (`Proof.Spec.LegacyBridgeM6`)

Extends `Proof.Spec.LegacyBridge` to the `2,304`-byte (`288`-word) `M6HdrExt` prefix preceding
`c.hdr` (`c.hdr - 2304`):
1. Alignment between `Spec.HdrFrame` (`M6Geom`, `m6Magic`) and legacy `FullM6HdrCfgOk` /
   `M6HdrExtOk` / `fullM6HdrMagic`.
2. `fullM6HdrMem_eq_hdr`, `fullM6HdrMem_carve`, `fullM6HdrMem_open`, and
   `fullM6HdrMem_open_noFrame` for FrameCalc proofs over `FullM6HdrContract` / `M6HdrContract`.
3. `ExtFrame.rel` discharge lemmas (`rel_refl`, `rel_trans`, `w2aOnly_of_set`, `w2bOnly_of_set`,
   `initPres_of_set`, and elementwise `_of_eq` / monotonicity adapters).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-! ## 1. `M6Geom`, `m6Magic` & Legacy M6 Geometry Alignment -/

/-- Exact equality between legacy `fullM6HdrMagic` and `Spec.HdrFrame.m6Magic`. -/
public theorem m6Magic_eq : fullM6HdrMagic = m6Magic := rfl

/-- Exact equality between `m6ExtAddr hdr` and `hdr - 2304`. -/
public theorem m6ExtAddr_eq_sub (hdr : BitVec 64) : m6ExtAddr hdr = hdr - 2304 := rfl

/-- Convert legacy `FullM6HdrCfgOk` + `M6HdrExtOk` into `Spec.M6Geom`. -/
public theorem m6Geom_of_legacy {c : FullCfg} {ext : List (BitVec 64)}
    (hc : FullM6HdrCfgOk c) (he : M6HdrExtOk ext) : M6Geom c.hdr ext :=
  ⟨hc, he⟩

/-- Extract `FullM6HdrCfgOk c` from `M6Geom c.hdr ext`. -/
public theorem fullM6HdrCfgOk_of_m6Geom {c : FullCfg} {ext : List (BitVec 64)}
    (hg : M6Geom c.hdr ext) : FullM6HdrCfgOk c :=
  hg.cfg

/-- Extract `M6HdrExtOk ext` from `M6Geom c.hdr ext`. -/
public theorem m6HdrExtOk_of_m6Geom {c : FullCfg} {ext : List (BitVec 64)}
    (hg : M6Geom c.hdr ext) : M6HdrExtOk ext :=
  hg.len

/-- Bidirectional equivalence between `M6Geom c.hdr ext` and `FullM6HdrCfgOk c ∧ M6HdrExtOk ext`. -/
public theorem m6Geom_iff (c : FullCfg) (ext : List (BitVec 64)) :
    M6Geom c.hdr ext ↔ FullM6HdrCfgOk c ∧ M6HdrExtOk ext :=
  ⟨fun h => ⟨h.cfg, h.len⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Definitional unfolding of `M6HdrExtInitOk` against `288` and `m6Magic`. -/
public theorem m6HdrExtInitOk_iff (ext : List (BitVec 64)) :
    M6HdrExtInitOk ext ↔ ext.length = 288 ∧ ext[0]? = some m6Magic :=
  Iff.rfl

/-- Derive `M6Geom` from `2304 ≤ hp.toNat` and `M6HdrExtInitOk`. -/
public theorem m6Geom_of_initOk {hp : BitVec 64} {ext : List (BitVec 64)}
    (hc : 2304 ≤ hp.toNat) (hi : M6HdrExtInitOk ext) : M6Geom hp ext :=
  ⟨hc, hi.1⟩

/-! ## 2. `FullM6HdrMem` Unpacking & Generic-`k` Carving -/

/-- Exact unpacking of `FullM6HdrMem c ext s` into `Eq ((toFullHdr c s).At c.hdr)`, the
`288`-word `M6HdrExt` array at `c.hdr - 2304`, and `FullArrs c s`. -/
public theorem fullM6HdrMem_eq_hdr (c : FullCfg) (ext : List (BitVec 64)) (s : FullState) :
    FullM6HdrMem c ext s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304) ext ⋆ FullArrs c s) := by
  unfold FullM6HdrMem m6ExtMem m6ExtAddr
  rw [fullMem_eq_hdr]
  have heq : (array64 (c.hdr - 2304) ext ⋆ (Eq ((toFullHdr c s).At c.hdr) ⋆ FullArrs c s)) =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ (array64 (c.hdr - 2304) ext ⋆ FullArrs c s)) := by
    funext m; exact propext ⟨sep_swap_l, sep_swap_l⟩
  simpa only [sep_assoc] using heq

/-- Framed version of `fullM6HdrMem_eq_hdr` keeping an opaque remainder `R`. -/
public theorem fullM6HdrMem_hdr_ext (c : FullCfg) (ext : List (BitVec 64)) (s : FullState)
    (R : Mem 64 → Prop) :
    (FullM6HdrMem c ext s ⋆ R) =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304) ext ⋆ (FullArrs c s ⋆ R)) := by
  rw [fullM6HdrMem_eq_hdr, sep_assoc, sep_assoc]

/-- Carve `Eq ((toFullHdr c s).At c.hdr)`, `array64 (c.hdr - 2304) ext`, and any `Nodup` subset
`as` of the `41` `ArrayField`s out of `FullM6HdrMem c ext s`. -/
public theorem fullM6HdrMem_carve (c : FullCfg) (ext : List (BitVec 64)) (s : FullState)
    (as : List ArrayField) (hnd : as.Nodup) :
    FullM6HdrMem c ext s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304) ext ⋆
        sepL (as.map (arrAt c s)) ⋆ hole c s as) := by
  rw [fullM6HdrMem_eq_hdr, carve c s as hnd]
  simp only [sep_assoc]

/-- Open `(FullM6HdrMem c ext s ⋆ R)` exposing `Eq ((toFullHdr c s).At c.hdr)`, `ext`, `as` in
order, and `hole c s as ⋆ R`. -/
public theorem fullM6HdrMem_open (c : FullCfg) (ext : List (BitVec 64)) (s : FullState)
    (as : List ArrayField) (hnd : as.Nodup) (R : Mem 64 → Prop) :
    (FullM6HdrMem c ext s ⋆ R) =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304) ext ⋆
        sepL_with (as.map (arrAt c s)) (hole c s as ⋆ R)) := by
  rw [fullM6HdrMem_eq_hdr, carve c s as hnd]
  simp only [sep_assoc]
  rw [sepL_sep_eq_sepL_with]

/-- Unframed version of `fullM6HdrMem_open`. -/
public theorem fullM6HdrMem_open_noFrame (c : FullCfg) (ext : List (BitVec 64)) (s : FullState)
    (as : List ArrayField) (hnd : as.Nodup) :
    FullM6HdrMem c ext s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304) ext ⋆
        sepL_with (as.map (arrAt c s)) (hole c s as)) := by
  rw [fullM6HdrMem_carve c ext s as hnd]
  simp only [sep_assoc, sepL_sep_eq_sepL_with]

/-! ## 3. `ExtFrame.rel` Reflexivity, Transitivity & Single-Store Discharge Lemmas -/

/-- Every `ExtFrame` relation is reflexive. -/
public theorem extFrame_rel_refl (f : ExtFrame) (ext : List (BitVec 64)) : f.rel ext ext := by
  cases f with
  | preserveAll => rfl
  | w2aOnly => intro hi; exact ⟨hi, M6ExtW2bPres.refl ext⟩
  | w2bOnly => intro hi; exact ⟨hi, M6ExtW2aPres.refl ext⟩
  | initPres => intro hi; exact hi
  | any => trivial

/-- Every `ExtFrame` relation is transitive. -/
public theorem extFrame_rel_trans (f : ExtFrame) {e1 e2 e3 : List (BitVec 64)}
    (h12 : f.rel e1 e2) (h23 : f.rel e2 e3) : f.rel e1 e3 := by
  cases f with
  | preserveAll => exact h23.trans h12
  | w2aOnly =>
    intro hi
    have ⟨hi2, hp12⟩ := h12 hi
    have ⟨hi3, hp23⟩ := h23 hi2
    exact ⟨hi3, hp12.trans hp23⟩
  | w2bOnly =>
    intro hi
    have ⟨hi2, hp12⟩ := h12 hi
    have ⟨hi3, hp23⟩ := h23 hi2
    exact ⟨hi3, hp12.trans hp23⟩
  | initPres => intro hi; exact h23 (h12 hi)
  | any => trivial

/-- `ExtFrame.preserveAll` implies any `ExtFrame` policy. -/
public theorem extFrame_preserveAll_le (f : ExtFrame) {e1 e2 : List (BitVec 64)}
    (h : ExtFrame.preserveAll.rel e1 e2) : f.rel e1 e2 := by
  subst h
  exact extFrame_rel_refl f _

/-- `ExtFrame.w2aOnly` weakens to `ExtFrame.initPres`. -/
public theorem extFrame_w2aOnly_to_initPres {e1 e2 : List (BitVec 64)}
    (h : ExtFrame.w2aOnly.rel e1 e2) : ExtFrame.initPres.rel e1 e2 :=
  fun hi => (h hi).1

/-- `ExtFrame.w2bOnly` weakens to `ExtFrame.initPres`. -/
public theorem extFrame_w2bOnly_to_initPres {e1 e2 : List (BitVec 64)}
    (h : ExtFrame.w2bOnly.rel e1 e2) : ExtFrame.initPres.rel e1 e2 :=
  fun hi => (h hi).1

/-- Any `ExtFrame` weakens to `ExtFrame.any`. -/
public theorem extFrame_to_any (f : ExtFrame) {e1 e2 : List (BitVec 64)}
    (_ : f.rel e1 e2) : ExtFrame.any.rel e1 e2 :=
  trivial

/-- Updating any `M6HdrExt` word at index `idx ≥ 8` satisfies `ExtFrame.w2aOnly`. -/
public theorem extFrame_w2aOnly_of_set {ext : List (BitVec 64)} {idx : Nat} (v : BitVec 64)
    (hge : 8 ≤ idx) : ExtFrame.w2aOnly.rel ext (ext.set idx v) :=
  fun hi => ⟨hi.set_pos v (by omega), M6ExtW2bPres.set_ge8 v hge⟩

/-- Updating any decision-rate word `1 ≤ idx < 8` satisfies `ExtFrame.w2bOnly`. -/
public theorem extFrame_w2bOnly_of_set {ext : List (BitVec 64)} {idx : Nat} (v : BitVec 64)
    (h1 : 1 ≤ idx) (h8 : idx < 8) : ExtFrame.w2bOnly.rel ext (ext.set idx v) :=
  fun hi => ⟨hi.set_pos v (by omega), M6ExtW2aPres.set_w2b v h1 h8⟩

/-- Updating any non-magic word (`0 < idx`) satisfies `ExtFrame.initPres`. -/
public theorem extFrame_initPres_of_set {ext : List (BitVec 64)} {idx : Nat} (v : BitVec 64)
    (hpos : 0 < idx) : ExtFrame.initPres.rel ext (ext.set idx v) :=
  fun hi => hi.set_pos v hpos

/-- Discharge `ExtFrame.w2aOnly.rel ext ext'` from explicit length, magic, and `M6ExtW2bPres`. -/
public theorem extFrame_w2aOnly_of_pres {ext ext' : List (BitVec 64)}
    (hlen : ext'.length = 288) (h0 : ext'[0]? = some m6Magic)
    (hpres : M6ExtW2bPres ext ext') :
    ExtFrame.w2aOnly.rel ext ext' :=
  fun _ => ⟨⟨hlen, h0⟩, hpres⟩

/-- Discharge `ExtFrame.w2bOnly.rel ext ext'` from length, word-`0` eq, and `M6ExtW2aPres`. -/
public theorem extFrame_w2bOnly_of_pres {ext ext' : List (BitVec 64)}
    (hlen : ext'.length = 288) (h0 : ext'[0]? = ext[0]?)
    (hpres : M6ExtW2aPres ext ext') :
    ExtFrame.w2bOnly.rel ext ext' :=
  fun hi => ⟨⟨hlen, h0.trans hi.2⟩, hpres⟩

/-- Discharge `ExtFrame.initPres.rel ext ext'` from length and word-`0` equality. -/
public theorem extFrame_initPres_of_eq {ext ext' : List (BitVec 64)}
    (hlen : ext'.length = 288) (h0 : ext'[0]? = ext[0]?) :
    ExtFrame.initPres.rel ext ext' :=
  fun hi => ⟨hlen, h0.trans hi.2⟩

end LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
