/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `Proofs.Crypto.X509.X509`

Shared SLRO (`wpRoInd`), `CBS.At`, `meta3Mem`, `BytesReadable`/`X509FrameBytesReadable`,
`x509NullReserved`, stack-allocation, and pure ASN.1 DER / X.509 structural lemmas for all `17`
functions in `Src.Crypto.X509.X509` (`<= std3`, zero `public section`, `framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Separation-Logic, `CBS.At`, `meta3Mem`, & Domain-Preservation Helpers -/

public theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  constructor
  · intro h k ha hb
    have hm : k ∈ a.inter b := by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, hb⟩
    rw [h] at hm; exact absurd hm (by simp)
  · intro h
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.getElem?_empty]
    cases hk : (a.inter b)[k]? with
    | none => rfl
    | some v =>
      have hm : k ∈ a.inter b := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hm
      exact absurd hm.2 (h k hm.1)

public theorem sep_exists_split {A B : Mem 64 → Prop} {m_out : Mem 64} (h : (A ⋆ B) m_out) :
    ∃ m', (Eq m' ⋆ B) m_out ∧ A m' := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h
  exact ⟨ml, sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr⟩, hml⟩

public theorem sep_subst_eq_l {A B : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h1 : (Eq m0 ⋆ A) m1) (h2 : B m0) : (B ⋆ A) m1 := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨ml, mr, hu, hd, hml ▸ h2, hmr⟩

public theorem cbs_At_eq_sep (cbs : CBS) (p : BitVec 64) :
    Eq (cbs.At p) = (cell64 p cbs.data ⋆ cell64 (p + 8#64) cbs.len) := by
  dsimp only [CBS.At, CBS.toBytes, cell64]
  rw [Mem.At_append_sep _ _ p (by simp [Int.toBytes_length]), Int.toBytes_length]

public theorem cbs_At_to_region {cbs : CBS} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (cbs.At p) ⋆ R) m) : (region p 16 ⋆ R) m := by
  rw [cbs_At_eq_sep] at hm
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := p) (by decide)]
  have h1 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm hm : (cell64 p cbs.data ⋆ (cell64 (p + 8#64) cbs.len ⋆ R)) m)
  have h2 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm h1 : (cell64 (p + 8#64) cbs.len ⋆ (region p 8 ⋆ R)) m)
  fperm h2

public theorem region_to_cbs_At {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) : ∃ cbs : CBS, (Eq (cbs.At p) ⋆ R) m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := p) (by decide)] at hm
  obtain ⟨d, hd⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hm : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ R)) m))
  have hd' : (cell64 p d ⋆ (region (p + 8#64) 8 ⋆ R)) m := by simpa only [← cell64_eq_cell] using hd
  obtain ⟨l, hl⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hd' : (region (p + 8#64) 8 ⋆ (cell64 p d ⋆ R)) m))
  have hl' : (cell64 (p + 8#64) l ⋆ (cell64 p d ⋆ R)) m := by simpa only [← cell64_eq_cell] using hl
  refine ⟨⟨d, l⟩, ?_⟩; rw [cbs_At_eq_sep]; fperm hl'

public theorem region_to_cell64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 p v ⋆ R) m := by
  obtain ⟨v, hv⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h) hm)
  exact ⟨v, by simpa only [← cell64_eq_cell] using hv⟩

public theorem region_to_meta3Mem {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) : ∃ m0 m1 m2 : BitVec 64, (meta3Mem p m0 m1 m2 ⋆ R) m := by
  rw [show (24 : Nat) = 16 + 8 from rfl, region_split (a := p) (by decide)] at hm
  obtain ⟨c, hc⟩ := region_to_cbs_At (by fperm hm : (region p 16 ⋆ (region (p + 16#64) 8 ⋆ R)) m)
  obtain ⟨m2, hm2⟩ := region_to_cell64 (by fperm hc : (region (p + 16#64) 8 ⋆ (Eq (c.At p) ⋆ R)) m)
  rw [cbs_At_eq_sep] at hm2
  exact ⟨c.data, c.len, m2, by unfold meta3Mem; fperm hm2⟩

public theorem meta3Mem_to_region {p m0 m1 m2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (meta3Mem p m0 m1 m2 ⋆ R) m) : (region p 24 ⋆ R) m := by
  unfold meta3Mem at hm
  rw [show (24 : Nat) = 16 + 8 from rfl, region_split (a := p) (by decide)]
  have h1 := cbs_At_to_region (cbs := ⟨m0, m1⟩) (p := p)
    (by rw [cbs_At_eq_sep]; fperm hm)
  have h2 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm h1 : (cell64 (p + 16#64) m2 ⋆ (region p 16 ⋆ R)) m)
  fperm h2

public theorem bytes_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m := sep_mono (fun _ h => hl ▸ bytes_to_region h) hm

public theorem load_cell64_ro {ro : RoState} {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : loadVal (roLoadMem ro.mem m) i64 p = some v := by
  rw [cell64_eq_cell] at hm
  exact loadVal_roLoadMem_of_mem (loadVal_cell (t := i64) (by decide) hm)

public theorem load_cbs_data_ro {ro : RoState} {cbs : CBS} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (cbs.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 p = some cbs.data := by
  rw [cbs_At_eq_sep] at hm; exact load_cell64_ro (by fperm hm)

public theorem load_cbs_len_ro {ro : RoState} {cbs : CBS} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (cbs.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (p + 8#64) = some cbs.len := by
  rw [cbs_At_eq_sep] at hm; exact load_cell64_ro (by fperm hm)

/-! ## 2. `BytesReadable`, `X509FrameBytesReadable`, & `x509NullReserved` Helpers -/

public theorem ram_slice {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (h : ∃ R, (Eq (bs.At p) ⋆ R) m) {off len : Nat} (hle : off + len ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    ∃ R, (Eq (((bs.drop off).take len).At (p + BitVec.ofNat 64 off)) ⋆ R) m := by
  obtain ⟨R, hm⟩ := h
  have h1 : bs = bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) := by
    have ha := List.take_append_drop off bs; have hb := List.take_append_drop len (bs.drop off)
    rw [List.drop_drop] at hb; rw [List.append_assoc, hb, ha]
  have l1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have l2 : ((bs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  rw [h1, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1, l2]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take off).length) (by simp [l2]; omega),
    l1, l2] at hm
  exact ⟨Eq ((bs.take off).At p) ⋆
    Eq ((bs.drop (off + len)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 len)) ⋆ R,
    by fperm hm⟩

public theorem bytesReadable_slice {ro : RoState} {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (h : BytesReadable ro m p bs) {off len : Nat} (hle : off + len ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    BytesReadable ro m (p + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  rcases h with hram | ⟨hdisj, hro⟩
  · exact Or.inl (ram_slice hram hle hfit)
  · exact Or.inr ⟨hdisj, ram_slice hro hle hfit⟩

public theorem load_byte_of_bytesReadable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hb : BytesReadable ro m p bs) {i : Nat} (hi : i < bs.length)
    (hfit : bs.length < 2 ^ 64) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  rcases hb with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact Base.load_byte_off_ro ro p bs bs.length i R m rfl hi hfit hm
  · exact Base.load_byte_off_ro_mem ro p bs bs.length i R_ro m hdisj rfl hi hfit hro

public theorem bytesReadable_lift_sep {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {A : Mem 64 → Prop} {m0 m1 : Mem 64} (hm : (Eq m0 ⋆ A) m1)
    (hA_ro : ∀ ma, A ma → ma.inter ro.mem = ∅) (hb : BytesReadable ro m0 p bs) :
    BytesReadable ro m1 p bs := by
  rcases hb with ⟨Rb, hRb⟩ | ⟨hdisj, hro⟩
  · exact Or.inl ⟨Rb ⋆ A, by have h := sep_subst_eq_l hm hRb; fperm h⟩
  · obtain ⟨m0', ma, hu, _, h0, hma⟩ := sep_iff.mp hm; subst h0
    refine Or.inr ⟨?_, hro⟩
    have ha := mem_inter_empty_iff.mp (hA_ro ma hma)
    have h0' := mem_inter_empty_iff.mp hdisj
    refine mem_inter_empty_iff.mpr fun k hk hroK => ?_
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with h1 | h2
    · exact h0' k h1 hroK
    · exact ha k h2 hroK

public theorem bytesReadable_of_frame {ro : RoState} {m : Mem 64} {A R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (hm : (A ⋆ R) m)
    (hfb : X509FrameBytesReadable ro m R p bs) : BytesReadable ro m p bs := by
  rcases hfb with hram | hro
  · obtain ⟨ma, mr, hu, hd, _, hmr⟩ := sep_iff.mp hm
    obtain ⟨R', hR'⟩ := hram mr hmr
    have hm' : (Eq mr ⋆ Eq ma) m :=
      sep_iff.mpr ⟨mr, ma, by rw [union_comm_of_disjoint _ _ (disjoint_symm hd), hu],
        disjoint_symm hd, rfl, rfl⟩
    exact Or.inl ⟨R' ⋆ Eq ma, by have h := sep_subst_eq_l hm' hR'; fperm h⟩
  · exact Or.inr hro

public theorem frameBytesReadable_slice {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (h : X509FrameBytesReadable ro m R p bs)
    {off len : Nat} (hle : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    X509FrameBytesReadable ro m R (p + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  rcases h with hram | ⟨hdisj, hro⟩
  · exact Or.inl fun mr hmr => ram_slice (hram mr hmr) hle hfit
  · exact Or.inr ⟨hdisj, ram_slice hro hle hfit⟩

public theorem frameBytesReadable_of_ram {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (h : X509FrameRamReadable R p bs) :
    X509FrameBytesReadable ro m R p bs := Or.inl h

public theorem frameBytesReadable_of_sep_eq {ro : RoState} {m0 m1 : Mem 64} {A : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (hm : (Eq m0 ⋆ A) m1)
    (hA_ro : ∀ ma, A ma → ma.inter ro.mem = ∅) (hb : BytesReadable ro m0 p bs) :
    X509FrameBytesReadable ro m1 (Eq m0) p bs := by
  rcases hb with hram | ⟨hdisj, hro⟩
  · exact Or.inl fun mr hmr => hmr ▸ hram
  · obtain ⟨m0', ma, hu, _, h0, hma⟩ := sep_iff.mp hm; subst h0
    refine Or.inr ⟨?_, hro⟩
    have ha := mem_inter_empty_iff.mp (hA_ro ma hma)
    have h0' := mem_inter_empty_iff.mp hdisj
    refine mem_inter_empty_iff.mpr fun k hk hroK => ?_
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with h1 | h2
    · exact h0' k h1 hroK
    · exact ha k h2 hroK

public theorem frameBytesReadable_store {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} {t : Ty} {a : BitVec 64} {v : Val t}
    (hst : storeOk m t a) (h : X509FrameBytesReadable ro m R p bs) :
    X509FrameBytesReadable ro (storeMem m t a v) R p bs := by
  rcases h with hram | ⟨hdisj, hro⟩
  · exact Or.inl hram
  · exact Or.inr ⟨storeMem_inter_eq_empty_of_disjoint hdisj hst, hro⟩

public theorem frameBytesReadable_weaken_R {ro : RoState} {m : Mem 64} {R1 R2 : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (h : X509FrameBytesReadable ro m R1 p bs)
    (himp : ∀ mr, R2 mr → ∃ R', (R1 ⋆ R') mr) : X509FrameBytesReadable ro m R2 p bs := by
  rcases h with hram | hro
  · refine Or.inl fun mr hmr => ?_
    obtain ⟨R', hsep⟩ := himp mr hmr
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hsep
    obtain ⟨R'', hR''⟩ := hram m1 hm1
    have h12 : (Eq m1 ⋆ Eq m2) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩
    exact ⟨R'' ⋆ Eq m2, by have h2 := sep_subst_eq_l h12 hR''; fperm h2⟩
  · exact Or.inr hro

public theorem frameBytesReadable_ro_inter {ro : RoState} {m m' : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (h : X509FrameBytesReadable ro m R p bs)
    (hro_keep : m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) :
    X509FrameBytesReadable ro m' R p bs := by
  rcases h with hram | ⟨hdisj, hro⟩
  · exact Or.inl hram
  · exact Or.inr ⟨hro_keep hdisj, hro⟩

public theorem mem_union_inter_empty {m1 m2 r : Mem 64}
    (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅) : (m1.union m2).inter r = ∅ := by
  have h1' := mem_inter_empty_iff.mp h1; have h2' := mem_inter_empty_iff.mp h2
  refine mem_inter_empty_iff.mpr fun k hk hr => ?_
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
  exact hk.elim (fun h => h1' k h hr) (fun h => h2' k h hr)

public theorem mem_of_sep_eq_l {m0 m1 : Mem 64} {A : Mem 64 → Prop} {k : BitVec 64}
    (hm : (Eq m0 ⋆ A) m1) (hk : k ∈ m0) : k ∈ m1 := by
  obtain ⟨m0', ma, hu, _, rfl, _⟩ := sep_iff.mp hm
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hk

public theorem mem_storeMem_of_mem {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t} {k : BitVec 64}
    (hk : k ∈ m) : k ∈ storeMem m t a v := by
  dsimp only [storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact Or.inl hk

public theorem nullReserved_of_sep_eq {ro : RoState} {m0 m1 : Mem 64} {A : Mem 64 → Prop}
    (hn : x509NullReserved ro m0) (hm : (Eq m0 ⋆ A) m1) : x509NullReserved ro m1 :=
  hn.elim (fun h0 => Or.inl (mem_of_sep_eq_l hm h0)) Or.inr

public theorem nullReserved_of_store {ro : RoState} {m : Mem 64} {t : Ty} {a : BitVec 64}
    {v : Val t} (hn : x509NullReserved ro m) : x509NullReserved ro (storeMem m t a v) :=
  hn.elim (fun h0 => Or.inl (mem_storeMem_of_mem h0)) Or.inr

public theorem nullReserved_of_same_dom {ro : RoState} {m1 m2 : Mem 64}
    (hdom : ∀ k, k ∈ m1 ↔ k ∈ m2) (hn : x509NullReserved ro m1) : x509NullReserved ro m2 :=
  hn.elim (fun h0 => Or.inl ((hdom 0#64).mp h0)) Or.inr

public theorem region_same_dom {p : BitVec 64} {n : Nat} {m1 m2 : Mem 64}
    (h1 : region p n m1) (h2 : region p n m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  obtain ⟨bs1, hl1, rfl⟩ := h1; obtain ⟨bs2, hl2, rfl⟩ := h2
  intro k; simp only [mem_At_iff, hl1, hl2]

public theorem sep_same_dom {A1 A2 R : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hA : ∀ ma1 ma2, A1 ma1 → A2 ma2 → ∀ k, k ∈ ma1 ↔ k ∈ ma2)
    (hR : ∀ mr1 mr2, R mr1 → R mr2 → ∀ k, k ∈ mr1 ↔ k ∈ mr2)
    (hm1 : (A1 ⋆ R) m1) (hm2 : (A2 ⋆ R) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  obtain ⟨a1, r1, hu1, _, ha1, hr1⟩ := sep_iff.mp hm1
  obtain ⟨a2, r2, hu2, _, ha2, hr2⟩ := sep_iff.mp hm2
  intro k; rw [← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, hA a1 a2 ha1 ha2 k, hR r1 r2 hr1 hr2 k]

public theorem stackalloc_ne_null {ro : RoState} {m m_all : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hn : x509NullReserved ro m) (hro : (bs.At p).inter ro.mem = ∅)
    (hmall : (Eq m ⋆ bytes p bs) m_all) (hpos : 0 < bs.length) : p ≠ 0#64 := by
  intro hp; subst hp
  have hmem : (0#64 : BitVec 64) ∈ bs.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, hpos, by simp⟩
  rcases hn with hm0 | hro0
  · obtain ⟨m1, m2, _, hd, rfl, h2⟩ := sep_iff.mp hmall
    have hm2 : (0#64 : BitVec 64) ∈ m2 := h2 ▸ hmem
    exact mem_inter_empty_iff.mp hd 0#64 hm0 hm2
  · exact mem_inter_empty_iff.mp hro 0#64 hmem hro0

public theorem mem_inter_ro_of_same_dom {ro : RoState} {m1 m2 : Mem 64}
    (hdom : ∀ k, k ∈ m1 ↔ k ∈ m2) (h1 : m1.inter ro.mem = ∅) : m2.inter ro.mem = ∅ :=
  mem_inter_empty_iff.mpr fun k hk hr => mem_inter_empty_iff.mp h1 k ((hdom k).mpr hk) hr

public theorem region_inter_ro_of_same_len {ro : RoState} {p : BitVec 64} {n : Nat}
    {m1 m2 : Mem 64} (h1 : region p n m1) (h2 : region p n m2) (hdisj : m1.inter ro.mem = ∅) :
    m2.inter ro.mem = ∅ := mem_inter_ro_of_same_dom (region_same_dom h1 h2) hdisj

/-! ## 3. Native `wpRoInd` Combinators (StackAlloc, Join, Loops, Calls, Branches) -/

public theorem wpRoInd_call_has {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs as bs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {f : Sym} {S : Spec as bs} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} (hHas : Γ.Has f S) (P : Post bs)
    (hPre : S (vals args) m P X) (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f args k) m :=
  ⟨P, X, hHas _ _ _ _ hPre, hk, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_jnz_eq0_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t e : Expr Val Cont rs}
    (ht : wpRoInd ro Γ Ψ Q X t m) :
    wpRoInd ro Γ Ψ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var 0#64, Arg.imm 0#64, ()) } fun p =>
                        .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun _ => ht, fun hf => absurd hf (by decide)⟩

public theorem wpRoInd_jnz_eq0_ne {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {v : BitVec 64} {t e : Expr Val Cont rs}
    (hne : v ≠ 0#64) (he : wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var v, Arg.imm 0#64, ()) } fun p =>
                        .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun hf => absurd (beq_iff_eq.mp hf) hne, fun _ => he⟩

public theorem wpRoInd_jnz_ne0_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t e : Expr Val Cont rs}
    (ht : wpRoInd ro Γ Ψ Q X t m) :
    wpRoInd ro Γ Ψ Q X (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                args := (Arg.var 1#32, Arg.imm 0#32, ()) } fun p =>
                        .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun _ => ht, fun hf => absurd hf (by decide)⟩

public theorem wpRoInd_jnz_ne0_0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t e : Expr Val Cont rs}
    (he : wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                args := (Arg.var 0#32, Arg.imm 0#32, ()) } fun p =>
                        .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun ht => absurd ht (by decide), fun _ => he⟩

public theorem wpRoInd_join_group {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) xs m', P xs m' →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) m')
    (hentry : ∀ J : Cont ts, (∀ xs m', P xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  exact hentry J fun xs m' hP => hc1 xs m' (hbody J xs m' hP)

public theorem wpRoInd_loop_pure {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {α : Type}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Prop)
    (hentry : ∀ J : Cont ts, (∀ a, Inv a → J (proj a) m) → wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) a, Inv a → (∀ a', μ a' < μ a → Inv a' → J (proj a') m) →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here (proj a)) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  have hRec : ∀ k a, μ a = k → Inv a → J (proj a) m := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a hk hi
      exact hc1 (proj a) m (hbody J a hi fun a' hlt hi' => ih (μ a') (hk ▸ hlt) a' rfl hi')
  exact hentry J fun a hi => hRec (μ a) a rfl hi

public theorem wpRoInd_loop_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs ml, Inv xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys ml' < μ xs ml → Inv ys ml' → J ys ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  have hRec : ∀ k xs ml, μ xs ml = k → Inv xs ml → J xs ml := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro xs ml hk hi
      exact hc1 xs ml
        (hbody J xs ml hi fun ys ml' hlt hi' => ih (μ ys ml') (hk ▸ hlt) ys ml' rfl hi')
  exact hentry J fun xs ml hi => hRec (μ xs ml) xs ml rfl hi

public theorem wpRoInd_sa_region {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {size align : Nat} {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (m_all : Mem 64),
      (region p size ⋆ H) m_all →
      (m.inter ro.mem = ∅ → m_all.inter ro.mem = ∅) →
      (∀ ms, region p size ms → ms.inter ro.mem = ∅) →
      (x509NullReserved ro m → x509NullReserved ro m_all ∧ (0 < size → p ≠ 0#64)) →
      (∀ p' bs', BytesReadable ro m p' bs' → BytesReadable ro m_all p' bs') →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p size) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out) (body p done) m_all) :
    wpRoInd ro Γ Ψ Q X (.stackalloc size align body k) m := by
  refine ⟨hok, fun p bs _ hlen hro_bs m_all hmall done hdone => ?_⟩
  have hA_ro : ∀ ma, bytes p bs ma → ma.inter ro.mem = ∅ := fun ma hma => by
    unfold bytes at hma; subst hma; exact hro_bs
  have hReg_ro : ∀ ms, region p size ms → ms.inter ro.mem = ∅ := fun ms hms =>
    region_inter_ro_of_same_len ⟨bs, hlen, rfl⟩ hms hro_bs
  have hDisj : m.inter ro.mem = ∅ → m_all.inter ro.mem = ∅ := fun hdm => by
    obtain ⟨m1, m2, hu, _, rfl, h2⟩ := sep_iff.mp hmall
    rw [← hu]; exact mem_union_inter_empty hdm (hA_ro m2 h2)
  have hNull : x509NullReserved ro m → x509NullReserved ro m_all ∧ (0 < size → p ≠ 0#64) :=
    fun hn => ⟨nullReserved_of_sep_eq hn hmall,
      fun hpos => stackalloc_ne_null hn hro_bs hmall (hlen ▸ hpos)⟩
  have hLift : ∀ p' bs', BytesReadable ro m p' bs' → BytesReadable ro m_all p' bs' :=
    fun p' bs' hb => bytesReadable_lift_sep hmall hA_ro hb
  exact hbody p m_all
    (bytes_to_region_sep hlen (by have h := sep_subst_eq_l hmall hm; unfold bytes at h; fperm h))
    hDisj hReg_ro hNull hLift done fun res m_out H' hsep hk =>
      hdone res m_out (let ⟨m', h1, h2⟩ := sep_exists_split hsep; ⟨m', h1, hk m' h2⟩)

public theorem wpRoInd_sa_cbs_init {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64} {dArg lArg : Arg Val i64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (Eq (({ data := dArg.val, len := lArg.val } : CBS).At p) ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (∀ ms, region p 16 ms → ms.inter ro.mem = ∅) →
      (x509NullReserved ro m → x509NullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 16) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 16) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 16 8 (fun p done =>
      .store (t := i64) dArg (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
          fun q => .store (t := i64) lArg (Arg.var q.fst) (body p done))) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun p m1 hm1 hDisj1 hRegRo hNull1 _ done hdone => ?_
  obtain ⟨c0, hm1c⟩ := region_to_cbs_At hm1
  rw [cbs_At_eq_sep] at hm1c
  obtain ⟨hs1, hm2⟩ := store_cell64 dArg.val
    (by fperm hm1c : (cell64 p c0.data ⋆ (cell64 (p + 8#64) c0.len ⋆ H)) m1)
  refine ⟨hs1, ?_⟩
  obtain ⟨hs2, hm3⟩ := store_cell64 lArg.val
    (by fperm hm2 : (cell64 (p + 8#64) c0.len ⋆ (cell64 p dArg.val ⋆ H)) _)
  refine ⟨hs2, ?_⟩
  have hm3c : (Eq (({ data := dArg.val, len := lArg.val } : CBS).At p) ⋆ H)
      (storeMem (storeMem m1 i64 p dArg.val) i64 (p + 8#64) lArg.val) := by
    rw [cbs_At_eq_sep]; fperm hm3
  exact hbody p _ hm3c
    (fun hd => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (hDisj1 hd) hs1) hs2)
    hRegRo
    (fun hn => let ⟨hn1, hp⟩ := hNull1 hn
      ⟨nullReserved_of_store (nullReserved_of_store hn1), hp (by decide)⟩)
    done hdone

public theorem bv_m0_8 : BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 := by decide
public theorem bv_m1_8 : BitVec.signExtend 64 (1 : BitVec 32) * 8 = 8#64 := by decide
public theorem bv_m2_8 : BitVec.signExtend 64 (2 : BitVec 32) * 8 = 16#64 := by decide

private theorem wpRoInd_store_zero64_off {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {mp off old : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hm : (cell64 (mp + off) old ⋆ R) m)
    (hk : ∀ m', storeOk m i64 (mp + off) → m' = storeMem m i64 (mp + off) 0#64 →
      (cell64 (mp + off) 0#64 ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var mp, Arg.imm off, ()) }
      fun q => .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) k) m := by
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  obtain ⟨hs, hm'⟩ := store_cell64 0#64 hm; exact ⟨hs, hk _ hs rfl hm'⟩

private theorem wpRoInd_store_zero64_idx {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {mp off : BitVec 64} {idx : BitVec 32} {old : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hoff : BitVec.signExtend 64 idx * 8 = off) (hm : (cell64 (mp + off) old ⋆ R) m)
    (hk : ∀ m', storeOk m i64 (mp + off) → m' = storeMem m i64 (mp + off) 0#64 →
      (cell64 (mp + off) 0#64 ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm idx, ()) }
      fun a => .let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var a.fst, Arg.imm 8, ()) } fun b =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var mp, Arg.var b.fst, ()) } fun c =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var c.fst) k) m := by
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  rw [hoff]; obtain ⟨hs, hm'⟩ := store_cell64 0#64 hm; exact ⟨hs, hk _ hs rfl hm'⟩

public theorem wpRoInd_sa_meta3 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (region p 24 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (x509NullReserved ro m → x509NullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 24) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 24) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 24) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 24 8 (fun mp done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var mp)
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mp, Arg.imm 8#64, ()) }
        fun q1 => .store (t := i64) (Arg.imm 0#64) (Arg.var q1.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var mp, Arg.imm 16#64, ()) }
          fun q2 => .store (t := i64) (Arg.imm 0#64) (Arg.var q2.fst)
          (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun a0 =>
           .let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var a0.fst, Arg.imm 8, ()) } fun b0 =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var mp, Arg.var b0.fst, ()) } fun c0 =>
           .store (t := i64) (Arg.imm 0#64) (Arg.var c0.fst)
           (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1#32, ()) } fun a1 =>
            .let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var a1.fst, Arg.imm 8, ()) } fun b1 =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var mp, Arg.var b1.fst, ()) } fun c1 =>
            .store (t := i64) (Arg.imm 0#64) (Arg.var c1.fst)
            (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2#32, ()) } fun a2 =>
             .let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var a2.fst, Arg.imm 8, ()) } fun b2 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var mp, Arg.var b2.fst, ()) } fun c2 =>
             .store (t := i64) (Arg.imm 0#64) (Arg.var c2.fst) (body mp done))))))) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun mp m0 hm0 hDisj0 _ hNull0 _ done hdone => ?_
  obtain ⟨v0, v1, v2, hmM⟩ := region_to_meta3Mem hm0
  unfold meta3Mem at hmM
  obtain ⟨s1, h1⟩ := store_cell64 0#64
    (by fperm hmM : (cell64 mp v0 ⋆ (cell64 (mp + 8#64) v1 ⋆ cell64 (mp + 16#64) v2 ⋆ H)) m0)
  refine ⟨s1, ?_⟩; dsimp only [Arg.val]
  refine wpRoInd_store_zero64_off (by fperm h1) fun _ s2 e2 h2 => ?_
  refine wpRoInd_store_zero64_off (by fperm h2) fun _ s3 e3 h3 => ?_
  refine wpRoInd_store_zero64_idx bv_m0_8 (by rw [BitVec.add_zero]; fperm h3) fun _ s4 e4 h4 => ?_
  rw [BitVec.add_zero] at s4 e4 h4
  refine wpRoInd_store_zero64_idx bv_m1_8 (by fperm h4) fun _ s5 e5 h5 => ?_
  refine wpRoInd_store_zero64_idx bv_m2_8 (by fperm h5) fun _ s6 e6 h6 => ?_
  have hReg := meta3Mem_to_region (m0 := 0#64) (m1 := 0#64) (m2 := 0#64)
    (by unfold meta3Mem; fperm h6)
  subst e2 e3 e4 e5 e6
  refine hbody mp _ hReg (fun hd => ?_) (fun hn => ?_) done hdone
  · exact storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint
        (storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint
          (hDisj0 hd) s1) s2) s3) s4) s5) s6
  · obtain ⟨hn0, hp⟩ := hNull0 hn
    exact ⟨nullReserved_of_store (nullReserved_of_store (nullReserved_of_store
      (nullReserved_of_store (nullReserved_of_store (nullReserved_of_store hn0))))),
      hp (by decide)⟩

/-! ## 4. BitVec & Pointer Arithmetic Lemmas -/

public theorem bv8_zext32_eq_iff (a b : UInt8) :
    BitVec.setWidth 32 a.toBitVec = BitVec.setWidth 32 b.toBitVec ↔ a = b := by
  constructor
  · intro h
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rwa [Base.bv_zext_toNat (by decide), Base.bv_zext_toNat (by decide)] at h1
  · rintro rfl; rfl

public theorem bv8_zext64_toNat (b : UInt8) :
    (BitVec.setWidth 64 b.toBitVec).toNat = b.toNat := by
  rw [Base.bv_zext_toNat (by decide), UInt8.toNat_toBitVec]

public theorem bv8_zext32_and_zero_iff (a b : UInt8) :
    (BitVec.setWidth 32 a.toBitVec &&& BitVec.setWidth 32 b.toBitVec) = 0#32 ↔ (a &&& b) = 0 := by
  constructor
  · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, show i < 32 by omega,
      show (0#32 : BitVec 32).getLsbD i = false by simp] at h1
    simpa [UInt8.toBitVec_and, BitVec.getLsbD_and, hi] using h1
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · have h1 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) h
      simp only [UInt8.toBitVec_and, BitVec.getLsbD_and,
        show (0 : UInt8).toBitVec.getLsbD i = false by simp] at h1
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        show (0#32 : BitVec 32).getLsbD i = false by simp]
      simpa using h1
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        BitVec.getLsbD_of_ge a.toBitVec i (by omega),
        show (0#32 : BitVec 32).getLsbD i = false by simp, Bool.false_and, Bool.and_false]

public theorem bv_u16be_or_shl64 (hi lo : UInt8) :
    ((BitVec.setWidth 64 hi.toBitVec <<< 8) ||| BitVec.setWidth 64 lo.toBitVec) =
      BitVec.ofNat 64 (hi.toNat * 256 + lo.toNat) := by
  have hhi : hi.toNat < 256 := hi.toBitVec.isLt
  have hlo : lo.toNat < 256 := lo.toBitVec.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv8_zext64_toNat, bv8_zext64_toNat,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : hi.toNat * 2 ^ 8 < 2 ^ 64),
    show hi.toNat * 2 ^ 8 = hi.toNat <<< 8 from (Nat.shiftLeft_eq hi.toNat 8).symm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.toNat < 2 ^ 8),
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem bv_se3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := by decide

public theorem ptr_add_ne_zero {base : BitVec 64} {len off : Nat}
    (hNe : base ≠ 0#64) (hNoWrap : base.toNat + len < 2 ^ 64) (hOff : off ≤ len) :
    base + BitVec.ofNat 64 off ≠ 0#64 := by
  intro hz
  have hPos : 0 < base.toNat := Nat.pos_of_ne_zero fun h0 => hNe (BitVec.eq_of_toNat_eq h0)
  have h1 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; omega

public theorem ptr_add_no_wrap {base : BitVec 64} {len off sub : Nat}
    (hNoWrap : base.toNat + len < 2 ^ 64) (hFit : off + sub ≤ len) :
    (base + BitVec.ofNat 64 off).toNat + sub < 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 5. Pure ASN.1 DER & X.509 Structural Lemmas -/

public theorem derGetTlv_some_slice {bs val rem : List UInt8} {tag : UInt8}
    (h : derGetTlv bs tag = some (val, rem)) :
    let hdr := bs.length - (val.length + rem.length)
    (hdr = 2 ∨ hdr = 3 ∨ hdr = 4) ∧
    hdr + val.length + rem.length = bs.length ∧
    val = (bs.drop hdr).take val.length ∧
    rem = bs.drop (hdr + val.length) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp [derGetTlv] at h
  · simp [derGetTlv] at h
  · unfold derGetTlv at h
    by_cases ht : (b0 != tag) = true
    · simp [ht] at h
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h80 : b1.toNat < 0x80
      · simp only [h80, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i hge; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hl1 : (rest.take b1.toNat).length = b1.toNat := List.length_take_of_le (by omega)
          have hl2 : (rest.drop b1.toNat).length = rest.length - b1.toNat := List.length_drop
          have hhdr : (b0 :: b1 :: rest).length -
              ((rest.take b1.toNat).length + (rest.drop b1.toNat).length) = 2 := by
            simp only [List.length_cons, hl1, hl2]; omega
          refine ⟨Or.inl hhdr, by simp only [List.length_cons, hl1, hl2]; omega, ?_, ?_⟩
          · rw [hhdr, hl1]; rfl
          · rw [hhdr, hl1, Nat.add_comm]; simp
      · simp only [h80, ↓reduceIte] at h
        by_cases h81 : (b1 == 0x81) = true
        · simp only [h81, ↓reduceIte] at h
          rcases rest with _ | ⟨l1, body⟩
          · simp at h
          · dsimp only at h
            by_cases hbad : (decide (l1.toNat < 0x80) || decide (body.length < l1.toNat)) = true
            · simp [hbad] at h
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at h
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
              rcases h with ⟨rfl, rfl⟩
              have hl1 : (body.take l1.toNat).length = l1.toNat := List.length_take_of_le (by omega)
              have hl2 : (body.drop l1.toNat).length = body.length - l1.toNat := List.length_drop
              have hhdr : (b0 :: b1 :: l1 :: body).length -
                  ((body.take l1.toNat).length + (body.drop l1.toNat).length) = 3 := by
                simp only [List.length_cons, hl1, hl2]; omega
              refine ⟨Or.inr (Or.inl hhdr), by simp only [List.length_cons, hl1, hl2]; omega,
                ?_, ?_⟩
              · rw [hhdr, hl1]; rfl
              · rw [hhdr, hl1, Nat.add_comm]; simp
        · simp only [h81, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h82 : (b1 == 0x82) = true
          · simp only [h82, ↓reduceIte] at h
            rcases rest with _ | ⟨hi, _ | ⟨lo, body⟩⟩
            · simp at h
            · simp at h
            · dsimp only at h
              let n := hi.toNat * 256 + lo.toNat
              by_cases hbad : (decide (n < 256) || decide (body.length < n)) = true
              · simp [n, hbad] at h
              · simp only [n, hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at h
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
                rcases h with ⟨rfl, rfl⟩
                have hl1 : (body.take (hi.toNat * 256 + lo.toNat)).length =
                    hi.toNat * 256 + lo.toNat := List.length_take_of_le (by omega)
                have hl2 : (body.drop (hi.toNat * 256 + lo.toNat)).length =
                    body.length - (hi.toNat * 256 + lo.toNat) := List.length_drop
                have hhdr : (b0 :: b1 :: hi :: lo :: body).length -
                    ((body.take (hi.toNat * 256 + lo.toNat)).length +
                     (body.drop (hi.toNat * 256 + lo.toNat)).length) = 4 := by
                  simp only [List.length_cons, hl1, hl2]; omega
                refine ⟨Or.inr (Or.inr hhdr),
                  by simp only [List.length_cons, hl1, hl2]; omega, ?_, ?_⟩
                · rw [hhdr, hl1]; rfl
                · rw [hhdr, hl1]
                  exact List.drop_drop (l := b0 :: b1 :: hi :: lo :: body)
                    (i := hi.toNat * 256 + lo.toNat) (j := 4)
          · simp [h82] at h

public theorem checkRdnAux_fuel_indep :
    ∀ (f1 f2 : Nat) (bs : List UInt8), bs.length ≤ f1 → bs.length ≤ f2 →
      checkRdnAux f1 bs = checkRdnAux f2 bs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, bs, h1, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | _ + 1, 0, bs, _, h2 => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    unfold checkRdnAux
    by_cases he : bs.isEmpty
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      cases ht1 : derGetTlv bs 0x30 with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨atv, rest⟩
        obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv_some_slice ht1
        have hlt : rest.length < bs.length := by omega
        dsimp only
        cases ht2 : derGetTlv atv 0x06 with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨oid, atv1⟩
          dsimp only
          split
          · rfl
          · split
            · rfl
            · cases ht3 : derGetTlv atv1 (atv1.getD 0 0) with
              | none => rfl
              | some p3 =>
                rcases p3 with ⟨_, r3⟩
                cases r3 with
                | cons _ _ => rfl
                | nil => exact checkRdnAux_fuel_indep f1 f2 rest (by omega) (by omega)

public theorem checkDerNameAux_fuel_indep :
    ∀ (f1 f2 : Nat) (bs : List UInt8), bs.length ≤ f1 → bs.length ≤ f2 →
      checkDerNameAux f1 bs = checkDerNameAux f2 bs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, bs, h1, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | _ + 1, 0, bs, _, h2 => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    unfold checkDerNameAux
    by_cases he : bs.isEmpty
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      cases ht1 : derGetTlv bs 0x31 with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨rdn, rest⟩
        obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv_some_slice ht1
        have hlt : rest.length < bs.length := by omega
        dsimp only
        split
        · rfl
        · exact checkDerNameAux_fuel_indep f1 f2 rest (by omega) (by omega)

public theorem checkV3ExtListFull_fuel_indep :
    ∀ (f1 f2 : Nat) (bs : List UInt8) (st : X509ExtState), bs.length ≤ f1 → bs.length ≤ f2 →
      checkV3ExtListFull f1 bs st = checkV3ExtListFull f2 bs st
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, bs, _, h1, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | _ + 1, 0, bs, _, _, h2 => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | f1 + 1, f2 + 1, bs, st, h1, h2 => by
    unfold checkV3ExtListFull
    by_cases he : bs.isEmpty
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      cases ht1 : derGetTlv bs 0x30 with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨ext0, restExts⟩
        obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv_some_slice ht1
        have hlt : restExts.length < bs.length := by omega
        dsimp only
        cases derGetTlv ext0 0x06 with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨oid, ext1⟩
          dsimp only; split
          · rfl
          · split
            · rfl
            · rename_i crit ext2 _
              cases derGetTlv ext2 0x04 with
              | none => rfl
              | some p3 =>
                rcases p3 with ⟨val, r3⟩
                cases r3 with
                | cons _ _ => rfl
                | nil =>
                  dsimp only
                  split
                  · split
                    · rfl
                    · cases derGetTlv val 0x30 with
                      | none => rfl
                      | some p4 =>
                        rcases p4 with ⟨bc0, r4⟩
                        cases r4 with
                        | cons _ _ => rfl
                        | nil =>
                          dsimp only; split
                          · rfl
                          · rename_i ca bc1 _
                            split
                            · exact checkV3ExtListFull_fuel_indep f1 f2 restExts _
                                (by omega) (by omega)
                            · split
                              · rfl
                              · cases derGetTlv bc1 0x02 with
                                | none => rfl
                                | some p5 =>
                                  rcases p5 with ⟨plBs, r5⟩
                                  cases r5 with
                                  | cons _ _ => rfl
                                  | nil =>
                                    dsimp only; cases parseDerUint64Sat plBs with
                                    | none => rfl
                                    | some pl =>
                                      exact checkV3ExtListFull_fuel_indep f1 f2 restExts _
                                        (by omega) (by omega)
                  · split
                    · split
                      · rfl
                      · cases derGetTlv val 0x03 with
                        | none => rfl
                        | some p4 =>
                          rcases p4 with ⟨kuBits, r4⟩
                          cases r4 with
                          | cons _ _ => rfl
                          | nil =>
                            dsimp only; split
                            · rfl
                            · exact checkV3ExtListFull_fuel_indep f1 f2 restExts _
                                (by omega) (by omega)
                    · split
                      · rfl
                      · exact checkV3ExtListFull_fuel_indep f1 f2 restExts _
                          (by omega) (by omega)

public theorem extractEd25519CertFull_bounds {certDer : List UInt8} {cm db : Nat}
    {ext : ExtractedEd25519Cert} (h : extractEd25519CertFull certDer cm db = some ext) :
    ext.tbsOff + ext.tbsLen ≤ certDer.length ∧ ext.sigOff + 64 ≤ certDer.length ∧
    ext.pub32.length = 32 := by
  unfold extractEd25519CertFull at h; dsimp only at h
  cases h1 : derGetTlv certDer 0x30 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨cSeq, cRem⟩; cases cRem with
    | cons _ _ => simp [h1] at h
    | nil =>
      simp only [h1] at h
      by_cases hGt : cSeq.length > certDer.length
      · simp [hGt] at h
      · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        cases h2 : derGetTlv cSeq 0x30 with
        | none => simp [h2] at h
        | some p2 =>
          rcases p2 with ⟨tbs0, cSeq1⟩; simp only [h2] at h
          by_cases hLe : certDer.length - cSeq1.length ≤ certDer.length - cSeq.length
          · simp [hLe] at h
          · simp only [hLe, decide_false, Bool.false_eq_true, ↓reduceIte] at h
            cases h3 : derGetTlv cSeq1 0x30 with
            | none => simp [h3] at h
            | some p3 =>
              rcases p3 with ⟨sAlg, cSeq2⟩; simp only [h3] at h
              by_cases hAlg : (!isEd25519AlgSeq sAlg) = true
              · simp [hAlg] at h
              · simp only [hAlg, Bool.false_eq_true, ↓reduceIte] at h
                cases h4 : derGetTlv cSeq2 0x03 with
                | none => simp [h4] at h
                | some p4 =>
                  rcases p4 with ⟨sBits, sRem⟩; cases sRem with
                  | cons _ _ => simp [h4] at h
                  | nil =>
                    simp only [h4] at h
                    by_cases hSig : (sBits.length != 65 || sBits.getD 0 1 != 0 ||
                        decide (certDer.length < 64)) = true
                    · rw [hSig] at h; simp at h
                    · rw [Bool.eq_false_iff.mpr hSig] at h
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hSig
                      split at h
                      · cases h
                      · split at h
                        · cases h
                        · rename_i ver tbs1 _
                          cases h5 : derGetTlv tbs1 0x02 with
                          | none => simp [h5] at h
                          | some p5 =>
                            rcases p5 with ⟨serial, tbs2⟩; simp only [h5] at h
                            split at h
                            · cases h
                            · cases h6 : derGetTlv tbs2 0x30 with
                              | none => simp [h6] at h
                              | some p6 =>
                                rcases p6 with ⟨tsa, tbs3⟩; simp only [h6] at h
                                split at h
                                · cases h
                                · cases h7 : derGetTlv tbs3 0x30 with
                                  | none => simp [h7] at h
                                  | some p7 =>
                                    rcases p7 with ⟨iss, tbs4⟩; simp only [h7] at h
                                    split at h
                                    · cases h
                                    · cases h8 : derGetTlv tbs4 0x30 with
                                      | none => simp [h8] at h
                                      | some p8 =>
                                        rcases p8 with ⟨val, tbs5⟩; simp only [h8] at h
                                        cases h9 : parseDerTime14 val with
                                        | none => simp [h9] at h
                                        | some p9 =>
                                          rcases p9 with ⟨nb14, val1⟩; simp only [h9] at h
                                          cases h10 : parseDerTime14 val1 with
                                          | none => simp [h10] at h
                                          | some p10 =>
                                            rcases p10 with ⟨na14, vRem⟩; cases vRem with
                                            | cons _ _ => simp [h10] at h
                                            | nil =>
                                              simp only [h10] at h
                                              split at h
                                              · cases h
                                              · cases h11 : derGetTlv tbs5 0x30 with
                                                | none => simp [h11] at h
                                                | some p11 =>
                                                  rcases p11 with ⟨subj, tbs6⟩; simp only [h11] at h
                                                  split at h
                                                  · cases h
                                                  · cases h12 : derGetTlv tbs6 0x30 with
                                                    | none => simp [h12] at h
                                                    | some p12 =>
                                                      rcases p12 with ⟨spki, tbs7⟩
                                                      simp only [h12] at h
                                                      cases h13 : derGetTlv spki 0x30 with
                                                      | none => simp [h13] at h
                                                      | some p13 =>
                                                        rcases p13 with ⟨sa, spki1⟩
                                                        simp only [h13] at h
                                                        split at h
                                                        · cases h
                                                        · cases h14 : derGetTlv spki1 0x03 with
                                                          | none => simp [h14] at h
                                                          | some p14 =>
                                                            rcases p14 with ⟨pkBits, pkRem⟩
                                                            cases pkRem with
                                                            | cons _ _ => simp [h14] at h
                                                            | nil =>
                                                              simp only [h14] at h
                                                              by_cases hPk : (pkBits.length != 33 ||
                                                                  pkBits.getD 0 1 != 0) = true
                                                              · rw [hPk] at h; simp at h
                                                              · rw [Bool.eq_false_iff.mpr hPk] at h
                                                                simp only [Bool.false_eq_true,
                                                                  ↓reduceIte] at h
                                                                split at h
                                                                · cases h
                                                                · cases h
                                                                  simp only [Bool.or_eq_true,
                                                                    bne_iff_ne, not_or,
                                                                    Decidable.not_not] at hPk
                                                                  dsimp only
                                                                  refine ⟨by omega, by omega,
                                                                    by simp [hPk.1]⟩

public theorem extractTbsNames_bounds {certDer : List UInt8} {ns : ExtractedTbsNames}
    (h : extractTbsNames certDer = some ns) :
    ns.issuerOff + ns.issuerLen ≤ certDer.length ∧
    ns.subjectOff + ns.subjectLen ≤ certDer.length := by
  unfold extractTbsNames at h; dsimp only at h
  cases h1 : derGetTlv certDer 0x30 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨cSeq, cRem⟩; cases cRem with
    | cons _ _ => simp [h1] at h
    | nil =>
      obtain ⟨_, hs1, _, _⟩ := derGetTlv_some_slice h1
      simp only [h1] at h
      cases h2 : derGetTlv cSeq 0x30 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨tbs0, cSeq1⟩
        obtain ⟨_, hs2, _, _⟩ := derGetTlv_some_slice h2
        simp only [h2] at h
        cases h3 : derGetTlv cSeq1 0x30 with
        | none => simp [h3] at h
        | some p3 =>
          rcases p3 with ⟨_, cSeq2⟩; simp only [h3] at h
          cases h4 : derGetTlv cSeq2 0x03 with
          | none => simp [h4] at h
          | some p4 =>
            rcases p4 with ⟨_, sRem⟩; cases sRem with
            | cons _ _ => simp [h4] at h
            | nil =>
              simp only [h4] at h
              have hVerLe : ∀ tbs1,
                  (match tbs0 with
                  | 0xa0 :: _ =>
                    match derGetTlv tbs0 0xa0 with
                    | some (verWrap, tbsRest) =>
                      match derGetTlv verWrap 0x02 with
                      | some ([v], []) => if decide (v.toNat > 2) then none else some tbsRest
                      | _ => none
                    | _ => none
                  | _ => some tbs0) = some tbs1 → tbs1.length ≤ tbs0.length := by
                intro tbs1 hv
                cases hgt : derGetTlv tbs0 0xa0 with
                | none =>
                  split at hv
                  · rw [hgt] at hv; cases hv
                  · cases hv; exact Nat.le_refl _
                | some pv =>
                  rcases pv with ⟨vw, tr⟩
                  obtain ⟨_, hvs, _, _⟩ := derGetTlv_some_slice hgt
                  split at hv
                  · rw [hgt] at hv; dsimp only at hv
                    cases hvi : derGetTlv vw 0x02 with
                    | none => rw [hvi] at hv; cases hv
                    | some pi =>
                      rcases pi with ⟨vi, vr⟩; rw [hvi] at hv
                      rcases vi with _ | ⟨v0, _ | _⟩ <;> try cases hv
                      rcases vr with _ | _ <;> try cases hv
                      by_cases hgt2 : v0.toNat > 2
                      · simp [hgt2] at hv
                      · simp only [hgt2, decide_false, Bool.false_eq_true, ↓reduceIte,
                          Option.some.injEq] at hv
                        subst hv; omega
                  · cases hv; exact Nat.le_refl _
              split at h
              · cases h
              · rename_i tbs1 hVer
                have hL1 : tbs1.length ≤ tbs0.length := hVerLe tbs1 hVer
                cases h5 : derGetTlv tbs1 0x02 with
                | none => simp [h5] at h
                | some p5 =>
                  rcases p5 with ⟨serial, tbs2⟩
                  obtain ⟨_, hs5, _, _⟩ := derGetTlv_some_slice h5
                  simp only [h5] at h
                  split at h
                  · cases h
                  · cases h6 : derGetTlv tbs2 0x30 with
                    | none => simp [h6] at h
                    | some p6 =>
                      rcases p6 with ⟨_, tbs3⟩
                      obtain ⟨_, hs6, _, _⟩ := derGetTlv_some_slice h6
                      simp only [h6] at h
                      cases h7 : derGetTlv tbs3 0x30 with
                      | none => simp [h7] at h
                      | some p7 =>
                        rcases p7 with ⟨issuer, tbs4⟩
                        obtain ⟨_, hs7, _, _⟩ := derGetTlv_some_slice h7
                        simp only [h7] at h
                        split at h
                        · cases h
                        · cases h8 : derGetTlv tbs4 0x30 with
                          | none => simp [h8] at h
                          | some p8 =>
                            rcases p8 with ⟨_, tbs5⟩
                            obtain ⟨_, hs8, _, _⟩ := derGetTlv_some_slice h8
                            simp only [h8] at h
                            cases h9 : derGetTlv tbs5 0x30 with
                            | none => simp [h9] at h
                            | some p9 =>
                              rcases p9 with ⟨subject, tbs6⟩
                              obtain ⟨_, hs9, _, _⟩ := derGetTlv_some_slice h9
                              simp only [h9] at h
                              split at h
                              · cases h
                              · cases h; dsimp only; omega

#assert_std3 sep_exists_split
#assert_std3 sep_subst_eq_l
#assert_std3 cbs_At_eq_sep
#assert_std3 cbs_At_to_region
#assert_std3 region_to_cbs_At
#assert_std3 region_to_cell64
#assert_std3 region_to_meta3Mem
#assert_std3 meta3Mem_to_region
#assert_std3 bytes_to_region_sep
#assert_std3 load_cell64_ro
#assert_std3 load_cbs_data_ro
#assert_std3 load_cbs_len_ro
#assert_std3 mem_inter_empty_iff
#assert_std3 ram_slice
#assert_std3 bytesReadable_slice
#assert_std3 load_byte_of_bytesReadable
#assert_std3 bytesReadable_lift_sep
#assert_std3 bytesReadable_of_frame
#assert_std3 frameBytesReadable_slice
#assert_std3 frameBytesReadable_of_ram
#assert_std3 frameBytesReadable_of_sep_eq
#assert_std3 frameBytesReadable_store
#assert_std3 frameBytesReadable_weaken_R
#assert_std3 frameBytesReadable_ro_inter
#assert_std3 mem_union_inter_empty
#assert_std3 mem_of_sep_eq_l
#assert_std3 mem_storeMem_of_mem
#assert_std3 nullReserved_of_sep_eq
#assert_std3 nullReserved_of_store
#assert_std3 nullReserved_of_same_dom
#assert_std3 region_same_dom
#assert_std3 sep_same_dom
#assert_std3 stackalloc_ne_null
#assert_std3 mem_inter_ro_of_same_dom
#assert_std3 region_inter_ro_of_same_len
#assert_std3 wpRoInd_call_has
#assert_std3 wpRoInd_jnz_eq0_zero
#assert_std3 wpRoInd_jnz_eq0_ne
#assert_std3 wpRoInd_jnz_ne0_1
#assert_std3 wpRoInd_jnz_ne0_0
#assert_std3 wpRoInd_join_group
#assert_std3 wpRoInd_loop_pure
#assert_std3 wpRoInd_loop_inv
#assert_std3 wpRoInd_sa_region
#assert_std3 wpRoInd_sa_cbs_init
#assert_std3 bv_m0_8
#assert_std3 bv_m1_8
#assert_std3 bv_m2_8
#assert_std3 wpRoInd_sa_meta3
#assert_std3 bv8_zext32_eq_iff
#assert_std3 bv8_zext64_toNat
#assert_std3 bv8_zext32_and_zero_iff
#assert_std3 bv_u16be_or_shl64
#assert_std3 bv_se3
#assert_std3 ptr_add_ne_zero
#assert_std3 ptr_add_no_wrap
#assert_std3 derGetTlv_some_slice
#assert_std3 checkRdnAux_fuel_indep
#assert_std3 checkDerNameAux_fuel_indep
#assert_std3 checkV3ExtListFull_fuel_indep
#assert_std3 extractEd25519CertFull_bounds
#assert_std3 extractTbsNames_bounds

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
