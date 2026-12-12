/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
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
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# FrameCalc WP Proof for `qqbar_aberth_isolate_all` (Fn 13) Step Helpers
(`Proofs/QqbarRootsAberthIsoStep.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 13: `qqbar_aberth_isolate_all` (`qqbarAberthIsolateAllSpec`)

Proves full memory safety/framing through the heuristic Aberth-Ehrlich iteration and full
mathematical certification via `qqbar_krawczyk_cert` + pairwise-disjoint `acb_overlaps == 0`.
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
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Private Region Carve, Array-Split, & Soundness Helpers -/

theorem ai_region640_to_acbSlots8 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 640 ⋆ R) m) :
    (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ AcbSlot (p + 240#64) ⋆
     AcbSlot (p + 320#64) ⋆ AcbSlot (p + 400#64) ⋆ AcbSlot (p + 480#64) ⋆
     AcbSlot (p + 560#64) ⋆ R) m := by
  have h1 := region_to_acbSlotsAt 8 p (by decide)
    (by framecalc using hm : (region p (80 * 8) ⋆ R) m)
  simp only [AcbSlotsAt] at h1
  have a2 : p + 80#64 + 80#64 = p + 160#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 160#64 + 80#64 = p + 240#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : p + 240#64 + 80#64 = p + 320#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : p + 320#64 + 80#64 = p + 400#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : p + 400#64 + 80#64 = p + 480#64 := by rw [BitVec.add_assoc]; rfl
  have a7 : p + 480#64 + 80#64 = p + 560#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2, a3, a4, a5, a6, a7] at h1; framecalc using h1

theorem ai_acbSlots8_to_region640 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ AcbSlot (p + 240#64) ⋆
     AcbSlot (p + 320#64) ⋆ AcbSlot (p + 400#64) ⋆ AcbSlot (p + 480#64) ⋆
     AcbSlot (p + 560#64) ⋆ R) m) : (region p 640 ⋆ R) m := by
  have a2 : p + 80#64 + 80#64 = p + 160#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 160#64 + 80#64 = p + 240#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : p + 240#64 + 80#64 = p + 320#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : p + 320#64 + 80#64 = p + 400#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : p + 400#64 + 80#64 = p + 480#64 := by rw [BitVec.add_assoc]; rfl
  have a7 : p + 480#64 + 80#64 = p + 560#64 := by rw [BitVec.add_assoc]; rfl
  have h1 : (AcbSlotsAt p 8 ⋆ R) m := by
    simp only [AcbSlotsAt]; rw [a2, a3, a4, a5, a6, a7]; framecalc using hm
  exact acbSlotsAt_to_region 8 p (by decide) h1

theorem ai_region200_to_arbSlots5 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 200 ⋆ R) m) :
    (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆
     ArbSlot (p + 120#64) ⋆ ArbSlot (p + 160#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hr, hR⟩ := sep_iff.mp hm
  rw [show (200 : Nat) = 40 + 160 by decide, region_split (by decide)] at hr
  obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp hr
  rw [show (160 : Nat) = 40 + 120 by decide, region_split (by decide)] at hb
  obtain ⟨mc, md, hu2, hd2, hc, hd'⟩ := sep_iff.mp hb
  rw [show (120 : Nat) = 40 + 80 by decide, region_split (by decide)] at hd'
  obtain ⟨me, mf, hu3, hd3, he, hf⟩ := sep_iff.mp hd'
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hf
  obtain ⟨mg, mh, hu4, hd4, hg, hh⟩ := sep_iff.mp hf
  have h1 : ((ArbSlot p ⋆ (ArbSlot (p + 40#64) ⋆ (ArbSlot (p + 40#64 + 40#64) ⋆
      (ArbSlot (p + 40#64 + 40#64 + 40#64) ⋆
       ArbSlot (p + 40#64 + 40#64 + 40#64 + 40#64))))) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hu1, hd1, q_region40_to_arbSlot ha,
        sep_iff.mpr ⟨mc, md, hu2, hd2, q_region40_to_arbSlot hc,
          sep_iff.mpr ⟨me, mf, hu3, hd3, q_region40_to_arbSlot he,
            sep_iff.mpr ⟨mg, mh, hu4, hd4, q_region40_to_arbSlot hg,
              q_region40_to_arbSlot hh⟩⟩⟩⟩, hR⟩
  have a2 : p + 40#64 + 40#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 80#64 + 40#64 = p + 120#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : p + 120#64 + 40#64 = p + 160#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2, a3, a4] at h1; framecalc using h1

theorem ai_arbSlots5_to_region200 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆
     ArbSlot (p + 120#64) ⋆ ArbSlot (p + 160#64) ⋆ R) m) : (region p 200 ⋆ R) m := by
  have a2 : p + 40#64 + 40#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 80#64 + 40#64 = p + 120#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : p + 120#64 + 40#64 = p + 160#64 := by rw [BitVec.add_assoc]; rfl
  have h0 : ((ArbSlot p ⋆ (ArbSlot (p + 40#64) ⋆ (ArbSlot (p + 80#64) ⋆
      (ArbSlot (p + 120#64) ⋆ ArbSlot (p + 160#64))))) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
  obtain ⟨mc, md, hu2, hd2, hc, hd'⟩ := sep_iff.mp hb
  obtain ⟨me, mf, hu3, hd3, he, hf⟩ := sep_iff.mp hd'
  obtain ⟨mg, mh, hu4, hd4, hg, hh⟩ := sep_iff.mp hf
  have hr4 : region (p + 120#64) 80 mf := by
    rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide), a4]
    exact sep_iff.mpr ⟨mg, mh, hu4, hd4, q_arbSlot_to_region40 hg, q_arbSlot_to_region40 hh⟩
  have hr3 : region (p + 80#64) 120 md := by
    rw [show (120 : Nat) = 40 + 80 by decide, region_split (by decide), a3]
    exact sep_iff.mpr ⟨me, mf, hu3, hd3, q_arbSlot_to_region40 he, hr4⟩
  have hr2 : region (p + 40#64) 160 mb := by
    rw [show (160 : Nat) = 40 + 120 by decide, region_split (by decide), a2]
    exact sep_iff.mpr ⟨mc, md, hu2, hd2, q_arbSlot_to_region40 hc, hr3⟩
  have hr1 : region p 200 m1 := by
    rw [show (200 : Nat) = 40 + 160 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨ma, mb, hu1, hd1, q_arbSlot_to_region40 ha, hr2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr1, hR⟩

theorem ai_region16_to_magSlot {p : BitVec 64} {m : Mem 64}
    (hm : region p 16 m) : MagSlot p m := by
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 (k := 2) (by decide) hm
  match ws, hlen with
  | [w0, w1], _ =>
    unfold array64 at harr
    exact ⟨w0, w1, by framecalc using harr⟩

theorem ai_magSlot_to_region16 {p : BitVec 64} {m : Mem 64}
    (hm : MagSlot p m) : region p 16 m := by
  obtain ⟨w0, w1, hsep⟩ := hm
  have ha : array64 p [w0, w1] m := by unfold array64; framecalc using hsep
  simpa using array64_to_region (by simp) ha

theorem ai_region48_to_magSlots3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 48 ⋆ R) m) :
    (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ MagSlot (p + 32#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hr, hR⟩ := sep_iff.mp hm
  rw [show (48 : Nat) = 16 + 32 by decide, region_split (by decide)] at hr
  obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp hr
  rw [show (32 : Nat) = 16 + 16 by decide, region_split (by decide)] at hb
  obtain ⟨mc, md, hu2, hd2, hc, hd'⟩ := sep_iff.mp hb
  have a2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2] at hd'
  have h1 : ((MagSlot p ⋆ (MagSlot (p + 16#64) ⋆ MagSlot (p + 32#64))) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hu1, hd1, ai_region16_to_magSlot ha,
        sep_iff.mpr ⟨mc, md, hu2, hd2, ai_region16_to_magSlot hc,
          ai_region16_to_magSlot hd'⟩⟩, hR⟩
  framecalc using h1

theorem ai_magSlots3_to_region48 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ MagSlot (p + 32#64) ⋆ R) m) :
    (region p 48 ⋆ R) m := by
  have a2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h0 : ((MagSlot p ⋆ (MagSlot (p + 16#64) ⋆ MagSlot (p + 32#64))) ⋆ R) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
  obtain ⟨mc, md, hu2, hd2, hc, hd'⟩ := sep_iff.mp hb
  have hr2 : region (p + 16#64) 32 mb := by
    rw [show (32 : Nat) = 16 + 16 by decide, region_split (by decide), a2]
    exact sep_iff.mpr ⟨mc, md, hu2, hd2, ai_magSlot_to_region16 hc, ai_magSlot_to_region16 hd'⟩
  have hr1 : region p 48 m1 := by
    rw [show (48 : Nat) = 16 + 32 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨ma, mb, hu1, hd1, ai_magSlot_to_region16 ha, hr2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr1, hR⟩

theorem ai_magAt_to_slot {p : BitVec 64} {v : Option Rat} {m : Mem 64}
    (hm : MagAt p v m) : MagSlot p m := by
  obtain ⟨man, exp, _, _, hsep⟩ := hm; exact ⟨man, exp, hsep⟩

theorem ai_magAt_loads {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagAt p v ⋆ R) m) :
    ∃ man exp : BitVec 64, MagWord.Wf man exp ∧ MagWord.val man exp = v ∧
      loadVal m i64 p = some man ∧ loadVal m i64 (p + 8#64) = some exp := by
  obtain ⟨m1, m2, hu, hd, ⟨man, exp, hwf, hval, hsep⟩, hR⟩ := sep_iff.mp hm
  have hflat : ((cell64 p man ⋆ cell64 (p + 8#64) exp) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hR⟩
  exact ⟨man, exp, hwf, hval,
    loadVal_cell64 (by framecalc using hflat), loadVal_cell64 (by framecalc using hflat)⟩

theorem ai_arbAt_split_rad {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) :
    ∃ mv : ArfVal, (ArfAt st p mv ⋆ MagSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨mv, rv, _, hsep⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp hsep
  have h1 : ((ArfAt st p mv ⋆ MagSlot (p + 24#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨ma, mb, hu1, hd1, ha, ai_magAt_to_slot hb⟩, hR⟩
  exact ⟨mv, by framecalc using h1⟩

theorem ai_arbAt_to_arfReads {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) :
    ∃ mv : ArfVal, ArfReads st m p mv := by
  obtain ⟨m1, m2, hu1, hd1, ⟨mv, rv, _, hsep⟩, hRest⟩ := sep_iff.mp hm
  obtain ⟨ma, mb, hua, hda, ⟨mW, eW, sW, hwf, hc⟩, hmb⟩ := sep_iff.mp hsep
  have h1 : ((cell64 p mW ⋆ cell64 (p + 8#64) eW ⋆ cell64 (p + 16#64) sW) ⋆
    MagAt (p + 24#64) rv) m1 :=
    sep_iff.mpr ⟨ma, mb, hua, hda, hc, hmb⟩
  have h2 : (((cell64 p mW ⋆ cell64 (p + 8#64) eW ⋆ cell64 (p + 16#64) sW) ⋆
    MagAt (p + 24#64) rv) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu1, hd1, h1, hRest⟩
  exact ⟨mv, mW, eW, sW, hwf,
    loadVal_cell64 (by framecalc using h2),
    loadVal_cell64 (by framecalc using h2),
    loadVal_cell64 (by framecalc using h2)⟩

theorem ai_acbAt_to_arfReads {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) :
    ∃ mvRe mvIm : ArfVal, ArfReads st m p mvRe ∧ ArfReads st m (p + 40#64) mvIm := by
  have hm' : ((ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2) ⋆ R) m := hm
  obtain ⟨mvR, hR⟩ := ai_arbAt_to_arfReads (by framecalc using hm' : (ArbAt st p v.1 ⋆ _) m)
  obtain ⟨mvI, hI⟩ :=
    ai_arbAt_to_arfReads (by framecalc using hm' : (ArbAt st (p + 40#64) v.2 ⋆ _) m)
  exact ⟨mvR, mvI, hR, hI⟩

theorem ai_acbArrayAt_split_lt {st : PoolState} {p : BitVec 64} {vs : List AcbVal}
    {i1 i2 : Nat} (hi1 : i1 < i2) (hi2 : i2 < vs.length) :
    AcbArrayAt st p vs =
      (AcbArrayAt st p (vs.take i1) ⋆
       AcbAt st (p + BitVec.ofNat 64 (80 * i1)) (vs[i1]'(by omega)) ⋆
       AcbArrayAt st (p + BitVec.ofNat 64 (80 * (i1 + 1)))
         ((vs.drop (i1 + 1)).take (i2 - i1 - 1)) ⋆
       AcbAt st (p + BitVec.ofNat 64 (80 * i2)) (vs[i2]'hi2) ⋆
       AcbArrayAt st (p + BitVec.ofNat 64 (80 * (i2 + 1))) (vs.drop (i2 + 1))) := by
  have hlt2 : i2 - i1 - 1 < (vs.drop (i1 + 1)).length := by simp; omega
  have ha1 : p + BitVec.ofNat 64 (80 * (i1 + 1)) + BitVec.ofNat 64 (80 * (i2 - i1 - 1)) =
      p + BitVec.ofNat 64 (80 * i2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have ha2 : p + BitVec.ofNat 64 (80 * (i1 + 1)) + BitVec.ofNat 64 (80 * (i2 - i1 - 1 + 1)) =
      p + BitVec.ofNat 64 (80 * (i2 + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hel : (vs.drop (i1 + 1))[i2 - i1 - 1]'hlt2 = vs[i2]'hi2 := by
    rw [List.getElem_drop]; congr 1; omega
  have hdp : (vs.drop (i1 + 1)).drop (i2 - i1 - 1 + 1) = vs.drop (i2 + 1) := by
    rw [List.drop_drop]; congr 1; omega
  funext m; apply propext
  have h1 := acbArrayAt_split_at (st := st) vs p i1 (by omega) (R := emp) (m := m)
  have h2 := acbArrayAt_split_at (st := st) (vs.drop (i1 + 1))
    (p + BitVec.ofNat 64 (80 * (i1 + 1))) (i2 - i1 - 1) hlt2
    (R := AcbArrayAt st p (vs.take i1) ⋆
      AcbAt st (p + BitVec.ofNat 64 (80 * i1)) (vs[i1]'(by omega)))
    (m := m)
  rw [ha1, ha2, hel, hdp] at h2
  constructor
  · intro hm
    have hA := h1.mp (by framecalc using hm : (AcbArrayAt st p vs ⋆ emp) m)
    have hB := h2.mp (by framecalc using hA :
      (AcbArrayAt st (p + BitVec.ofNat 64 (80 * (i1 + 1))) (vs.drop (i1 + 1)) ⋆ _) m)
    framecalc using hB
  · intro hm
    have hB := h2.mpr (by framecalc using hm)
    have hA := h1.mpr (by framecalc using hB)
    framecalc using hA

theorem ai_acbArrayAt_split_ne {p : BitVec 64} {vs : List AcbVal}
    {i j : Nat} (hi : i < vs.length) (hj : j < vs.length) (hne : i ≠ j) :
    ∃ R : PoolState → Mem 64 → Prop,
      (∀ {s1 s2}, s1.Extends s2 → ∀ m, R s1 m → R s2 m) ∧
      (∀ s, AcbArrayAt s p vs =
        (AcbAt s (p + BitVec.ofNat 64 (80 * i)) (vs[i]'hi) ⋆
         AcbAt s (p + BitVec.ofNat 64 (80 * j)) (vs[j]'hj) ⋆ R s)) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨fun s =>
      AcbArrayAt s p (vs.take i) ⋆
      AcbArrayAt s (p + BitVec.ofNat 64 (80 * (i + 1))) ((vs.drop (i + 1)).take (j - i - 1)) ⋆
      AcbArrayAt s (p + BitVec.ofNat 64 (80 * (j + 1))) (vs.drop (j + 1)), ?_, ?_⟩
    · intro s1 s2 hExt m hm
      have h1 := sep_mono (P := AcbArrayAt s1 p (vs.take i)) (P' := AcbArrayAt s2 p (vs.take i))
        (fun _ h => AcbArrayAt.mono hExt h) (by
          framecalc using hm : (AcbArrayAt s1 p (vs.take i) ⋆ _) m)
      have h2 := sep_mono (P := AcbArrayAt s1 (p + BitVec.ofNat 64 (80 * (i + 1)))
          ((vs.drop (i + 1)).take (j - i - 1)))
        (P' := AcbArrayAt s2 (p + BitVec.ofNat 64 (80 * (i + 1)))
          ((vs.drop (i + 1)).take (j - i - 1)))
        (fun _ h => AcbArrayAt.mono hExt h)
        (by framecalc using h1 : (AcbArrayAt s1 (p + BitVec.ofNat 64 (80 * (i + 1)))
          ((vs.drop (i + 1)).take (j - i - 1)) ⋆ _) m)
      have h3 :=
        sep_mono (P := AcbArrayAt s1 (p + BitVec.ofNat 64 (80 * (j + 1))) (vs.drop (j + 1)))
        (P' := AcbArrayAt s2 (p + BitVec.ofNat 64 (80 * (j + 1))) (vs.drop (j + 1)))
        (fun _ h => AcbArrayAt.mono hExt h)
        (by framecalc using h2 : (AcbArrayAt s1 (p + BitVec.ofNat 64 (80 * (j + 1)))
          (vs.drop (j + 1)) ⋆ _) m)
      framecalc using h3
    · intro s
      funext m; apply propext
      rw [ai_acbArrayAt_split_lt (st := s) (p := p) hlt hj]
      dsimp only
      constructor <;> (intro h; framecalc using h)
  · refine ⟨fun s =>
      AcbArrayAt s p (vs.take j) ⋆
      AcbArrayAt s (p + BitVec.ofNat 64 (80 * (j + 1))) ((vs.drop (j + 1)).take (i - j - 1)) ⋆
      AcbArrayAt s (p + BitVec.ofNat 64 (80 * (i + 1))) (vs.drop (i + 1)), ?_, ?_⟩
    · intro s1 s2 hExt m hm
      have h1 := sep_mono (P := AcbArrayAt s1 p (vs.take j)) (P' := AcbArrayAt s2 p (vs.take j))
        (fun _ h => AcbArrayAt.mono hExt h) (by
          framecalc using hm : (AcbArrayAt s1 p (vs.take j) ⋆ _) m)
      have h2 := sep_mono (P := AcbArrayAt s1 (p + BitVec.ofNat 64 (80 * (j + 1)))
          ((vs.drop (j + 1)).take (i - j - 1)))
        (P' := AcbArrayAt s2 (p + BitVec.ofNat 64 (80 * (j + 1)))
          ((vs.drop (j + 1)).take (i - j - 1)))
        (fun _ h => AcbArrayAt.mono hExt h)
        (by framecalc using h1 : (AcbArrayAt s1 (p + BitVec.ofNat 64 (80 * (j + 1)))
          ((vs.drop (j + 1)).take (i - j - 1)) ⋆ _) m)
      have h3 :=
        sep_mono (P := AcbArrayAt s1 (p + BitVec.ofNat 64 (80 * (i + 1))) (vs.drop (i + 1)))
        (P' := AcbArrayAt s2 (p + BitVec.ofNat 64 (80 * (i + 1))) (vs.drop (i + 1)))
        (fun _ h => AcbArrayAt.mono hExt h)
        (by framecalc using h2 : (AcbArrayAt s1 (p + BitVec.ofNat 64 (80 * (i + 1)))
          (vs.drop (i + 1)) ⋆ _) m)
      framecalc using h3
    · intro s
      funext m; apply propext
      rw [ai_acbArrayAt_split_lt (st := s) (p := p) hgt hi]
      dsimp only
      constructor <;> (intro h; framecalc using h)

theorem ai_arb_ne_of_sep {st : PoolState} {p q : BitVec 64} {vp vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vp ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hm0 : (ArbAt st p vp ⋆ (ArbAt st p vq ⋆ R)) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, h1⟩, hR1⟩ := sep_iff.mp hm0
  obtain ⟨m2a, m2b, hu2, hd2, ⟨_, _, _, h2⟩, hR2⟩ := sep_iff.mp hR1
  obtain ⟨ma, mb, hua, hda, ⟨w1, _, _, _, hc1⟩, hmb⟩ := sep_iff.mp h1
  obtain ⟨mc, md, huc, hdc, ⟨w2, _, _, _, hc2⟩, hmd⟩ := sep_iff.mp h2
  have hm1 : ((cell64 p w1 ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _) ⋆
    MagAt (p + 24#64) _) m1 :=
    sep_iff.mpr ⟨ma, mb, hua, hda, hc1, hmb⟩
  have hm2 : (((cell64 p w2 ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _) ⋆ MagAt (p + 24#64) _) ⋆
    R) m2 :=
    sep_iff.mpr ⟨m2a, m2b, hu2, hd2, sep_iff.mpr ⟨mc, md, huc, hdc, hc2, hmd⟩, hR2⟩
  have hflat := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact cell64_sep_ne (by framecalc using hflat : (cell64 p w1 ⋆ cell64 p w2 ⋆ _) m) rfl

theorem ai_arb_slot_at_ne {st : PoolState} {p q : BitVec 64} {vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hm0 : (ArbSlot p ⋆ (ArbAt st p vq ⋆ R)) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, hR1⟩ := sep_iff.mp hm0
  obtain ⟨ma, mb, hua, hda, ⟨w1, _, _, hc1⟩, hmb⟩ := sep_iff.mp h1
  obtain ⟨m2a, m2b, hu2, hd2, ⟨_, _, _, h2⟩, hR2⟩ := sep_iff.mp hR1
  obtain ⟨mc, md, huc, hdc, ⟨w2, _, _, _, hc2⟩, hmd⟩ := sep_iff.mp h2
  have hm1 : ((cell64 p w1 ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _) ⋆
    MagSlot (p + 24#64)) m1 :=
    sep_iff.mpr ⟨ma, mb, hua, hda, hc1, hmb⟩
  have hm2 : (((cell64 p w2 ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _) ⋆ MagAt (p + 24#64) _) ⋆
    R) m2 :=
    sep_iff.mpr ⟨m2a, m2b, hu2, hd2, sep_iff.mpr ⟨mc, md, huc, hdc, hc2, hmd⟩, hR2⟩
  have hflat := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact cell64_sep_ne (by framecalc using hflat : (cell64 p w1 ⋆ cell64 p w2 ⋆ _) m) rfl

theorem ai_scr_sub_ne_zero {scrPtr : BitVec 64} {scrCap off : Nat}
    (hpos : 0 < scrPtr.toNat) (hfit : scrPtr.toNat + scrCap < 2 ^ 64) (hoff : off ≤ scrCap) :
    scrPtr + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  have hlt : scrPtr.toNat + off < 2 ^ 64 := by omega
  have hlt2 : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt] at h1
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h0n] at h1; omega

/-- Bundled 8-slot `acb_t` workspace at `w`. -/
@[expose] def AiWSlots8 (w : BitVec 64) : Mem 64 → Prop :=
  AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆ AcbSlot (w + 160#64) ⋆ AcbSlot (w + 240#64) ⋆
  AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆ AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64)

/-- Bundled 3-slot `mag_t` workspace at `mw`. -/
@[expose] def AiMwSlots3 (mw : BitVec 64) : Mem 64 → Prop :=
  MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64)

/-- Bundled certification predicate for `d` pairwise-disjoint uniquely-isolating boxes of `P`. -/
@[expose] def AiCertCands (P : FmpzPoly) (d : Nat) (boxes : List AcbVal)
    (zs : List CComplex) : Prop :=
  ∃ (hbl : boxes.length = d) (hzl : zs.length = d),
    (∀ (i : Nat) (hi : i < boxes.length),
      let b := boxes[i]'hi
      let z := zs[i]'(by omega)
      b.contains z ∧ evalZPolyC P z = (0, 0) ∧
      (∀ w : CComplex, b.contains w → evalZPolyC P w = (0, 0) → w = z)) ∧
    (∀ (i j : Nat) (hi : i < boxes.length) (hj : j < boxes.length),
      i ≠ j → ∀ w : CComplex, ¬ ((boxes[i]'hi).contains w ∧ (boxes[j]'hj).contains w))

theorem ai_pairwise_disj_of_lt {boxes : List AcbVal}
    (h : ∀ (i1 i2 : Nat) (h1 : i1 < boxes.length) (h2 : i2 < boxes.length),
      i1 < i2 → ∀ w : CComplex, ¬ ((boxes[i1]'h1).contains w ∧ (boxes[i2]'h2).contains w)) :
    ∀ (i j : Nat) (hi : i < boxes.length) (hj : j < boxes.length),
      i ≠ j → ∀ w : CComplex, ¬ ((boxes[i]'hi).contains w ∧ (boxes[j]'hj).contains w) := by
  intro i j hi hj hne w ⟨hwi, hwj⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact h i j hi hj hlt w ⟨hwi, hwj⟩
  · exact h j i hj hi hgt w ⟨hwj, hwi⟩

/-! ## Single-Call Wrappers (`ArbCtxPtrs`-Preserving) -/

theorem ai_alloc_call {rs : List Ty} {Γ : Env}
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    {ctxPtr poolPtr s0 : BitVec 64} {st : PoolState} {c0 used req al : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hcap : c0 < 2 ^ 58) (hpos : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hle : used ≤ c0)
    (hal : (((if (BitVec.ofNat 64 req).toNat = 0 then 8
      else (BitVec.ofNat 64 req).toNat) + 7) / 8) * 8 = al)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ R) m)
    (hK : ∀ (ptr : BitVec 64) (u : Nat) (m' : Mem 64),
      used + u ≤ c0 → (ptr ≠ 0#64 → u = al ∧ ptr = s0 + BitVec.ofNat 64 used) →
      (ArbCtxPtrs ctxPtr poolPtr st (s0 + BitVec.ofNat 64 (used + u)) (c0 - (used + u)) ⋆
        region (s0 + BitVec.ofNat 64 used) u ⋆ R) m' → wp Γ Q X (k (ptr, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var ctxPtr, Arg.var (BitVec.ofNat 64 req), ()) k) m := by
  obtain ⟨h1, h2, h3, hAcb⟩ := arbCtxPtrs_to_acbCtx hm
  unfold AcbCtxPtrs at hAcb
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 used, c0 - used, _, h1, h2, h3,
    by framecalc using hAcb, fun ptr m' hres => ?_⟩
  dsimp only; rw [hal] at hres
  rcases hres with ⟨h0, hm'⟩ | ⟨hEq, _, hleAl, hm'⟩
  · refine hK ptr 0 m' (by omega) (fun h => absurd h0 h) ?_
    simp only [Nat.add_zero, region_zero]
    have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
      (by
        unfold AcbCtxPtrs; framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st (s0 +
        BitVec.ofNat 64 used) (c0 - used) ⋆ _) m')
    framecalc using hA
  · have hsub := arbCtxPtrs_sub_bounds hcap hpos hfit (by omega : used + al ≤ c0)
    have hadd : s0 + BitVec.ofNat 64 used + BitVec.ofNat 64 al =
        s0 + BitVec.ofNat 64 (used + al) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, show c0 - used - al = c0 - (used + al) by omega] at hm'
    have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2
      (by
        unfold AcbCtxPtrs; framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st (s0 +
        BitVec.ofNat 64 (used + al)) (c0 - (used + al)) ⋆ _) m')
    exact hK ptr al m' (by omega) (fun _ => ⟨rfl, hEq⟩) (by rw [← hEq]; framecalc using hA)

theorem ai_arb_set_si_call {rs : List Ty} {Γ : Env}
    (hSetSi : Γ.Has "arb_set_si" arbSetSiFullSpec)
    {ctxPtr poolPtr scrPtr resPtr v : BitVec 64} {scrCap : Nat} {st : PoolState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
          ArbAt st' resPtr (.ball (RatBall.point (v.toInt : Rat))) ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_set_si"
      (Arg.var poolPtr, Arg.var resPtr, Arg.var v, ()) k) m := by
  obtain ⟨h1, h2, h3, hAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  unfold AcbCtxPtrs at hAcb
  refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hAcb, fun rc st' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
      (by
        unfold AcbCtxPtrs; framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
        _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hA)
  · rintro rfl hm'
    have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
      (by
        unfold AcbCtxPtrs; framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
        _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hA)

theorem ai_arb_div_si_inplace_call {rs : List Ty} {Γ : Env}
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    {ctxPtr poolPtr scrPtr xPtr c prec : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vx : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st xPtr vx ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' xPtr vres ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot xPtr ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div_si"
      (Arg.var ctxPtr, Arg.var xPtr, Arg.var xPtr, Arg.var c, Arg.var prec, ()) k) m := by
  refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf,
    by unfold ArbUnaryPre; simp only [↓reduceIte]; framecalc using hm,
    fun rc st' vres m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl _ hm'
    unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 1#64 st' vres m' h01 hwf' hExt').1 rfl (by framecalc using hm')
  · rintro rfl hm'
    unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 0#64 st' vres m' h01 hwf' hExt').2 rfl (by framecalc using hm')

theorem ai_arb_bin_inplaceL_call {rs : List Ty} {Γ : Env} {nm : Sym}
    {P : CReal → CReal → Prop} {f : CReal → CReal → CReal}
    (hOp : Γ.Has nm (arbBinaryFullSpec P f))
    {ctxPtr poolPtr scrPtr xPtr yPtr prec : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st xPtr vx ⋆
      ArbAt st yPtr vy ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' xPtr vres ⋆
        ArbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot xPtr ⋆
        ArbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) nm
      (Arg.var ctxPtr, Arg.var xPtr, Arg.var xPtr, Arg.var yPtr, Arg.var prec, ()) k) m := by
  have hne : xPtr ≠ yPtr := ai_arb_ne_of_sep (by framecalc using hm :
    (ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf,
    by unfold ArbBinPre; simp only [hne, ↓reduceIte]; framecalc using hm,
    fun rc st' vres m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl _ _ hm'
    unfold ArbBinRest at hm'; simp only [hne, ↓reduceIte] at hm'
    exact (hK 1#64 st' vres m' h01 hwf' hExt').1 rfl (by framecalc using hm')
  · rintro rfl hm'
    unfold ArbBinRest at hm'; simp only [hne, ↓reduceIte] at hm'
    exact (hK 0#64 st' vres m' h01 hwf' hExt').2 rfl (by framecalc using hm')

theorem ai_arb_bin_disj_call {rs : List Ty} {Γ : Env} {nm : Sym}
    {P : CReal → CReal → Prop} {f : CReal → CReal → CReal}
    (hOp : Γ.Has nm (arbBinaryFullSpec P f))
    {ctxPtr poolPtr scrPtr rPtr xPtr yPtr prec : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot rPtr ⋆
      ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' rPtr vres ⋆
        ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot rPtr ⋆
        ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) nm
      (Arg.var ctxPtr, Arg.var rPtr, Arg.var xPtr, Arg.var yPtr, Arg.var prec, ()) k) m := by
  have h1 : rPtr ≠ xPtr := ai_arb_slot_at_ne (by framecalc using hm :
    (ArbSlot rPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
  have h2 : rPtr ≠ yPtr := ai_arb_slot_at_ne (by framecalc using hm :
    (ArbSlot rPtr ⋆ ArbAt st yPtr vy ⋆ _) m)
  have h3 : xPtr ≠ yPtr := ai_arb_ne_of_sep (by framecalc using hm :
    (ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf,
    by unfold ArbBinPre; simp only [h1, h2, h3, ↓reduceIte]; framecalc using hm,
    fun rc st' vres m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl _ _ hm'
    unfold ArbBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    exact (hK 1#64 st' vres m' h01 hwf' hExt').1 rfl (by framecalc using hm')
  · rintro rfl hm'
    unfold ArbBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    exact (hK 0#64 st' vres m' h01 hwf' hExt').2 rfl (by framecalc using hm')

theorem ai_arb_sin_cos_call {rs : List Ty} {Γ : Env}
    (hSinCos : Γ.Has "arb_sin_cos" arbSinCosFullSpec)
    {ctxPtr poolPtr scrPtr sPtr cPtr xPtr prec : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vx : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hprec : prec.toNat ≤ 2 ^ 28) (hsNe0 : sPtr ≠ 0#64) (hcNe0 : cPtr ≠ 0#64)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot sPtr ⋆ ArbSlot cPtr ⋆
      ArbAt st xPtr vx ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vs vc : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' sPtr vs ⋆
        ArbAt st' cPtr vc ⋆ ArbAt st' xPtr vx ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot sPtr ⋆
        ArbSlot cPtr ⋆ ArbAt st' xPtr vx ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sin_cos"
      (Arg.var ctxPtr, Arg.var sPtr, Arg.var cPtr, Arg.var xPtr, Arg.var prec, ()) k) m := by
  have hsx : sPtr ≠ xPtr := ai_arb_slot_at_ne (by framecalc using hm :
    (ArbSlot sPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
  have hcx : cPtr ≠ xPtr := ai_arb_slot_at_ne (by framecalc using hm :
    (ArbSlot cPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
  refine wp_call_spec hSinCos ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec,
    by unfold ArbSinCosPre OptArbSlot; simp only [hsx, hcx, hsNe0, hcNe0, ↓reduceIte]
       framecalc using hm,
    fun rc st' vs vc m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl _ hm'
    unfold OptArbAt ArbSinCosRest at hm'
    simp only [hsNe0, hcNe0, hsx.symm, hcx.symm, or_self, ↓reduceIte] at hm'
    exact (hK 1#64 st' vs vc m' h01 hwf' hExt').1 rfl (by framecalc using hm')
  · rintro rfl hm'
    unfold OptArbSlot ArbSinCosRest at hm'
    simp only [hsNe0, hcNe0, hsx.symm, hcx.symm, or_self, ↓reduceIte] at hm'
    exact (hK 0#64 st' vs vc m' h01 hwf' hExt').2 rfl (by framecalc using hm')

theorem ai_acb_bin_disj_call {rs : List Ty} {Γ : Env} {nm : Sym}
    {P : CComplex → CComplex → Prop} {f : CComplex → CComplex → CComplex}
    (hOp : Γ.Has nm (acbBinaryFullSpec P f))
    {ctxPtr poolPtr scrPtr rPtr xPtr yPtr prec : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot rPtr ⋆
      AcbAt st xPtr vx ⋆ AcbAt st yPtr vy ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' rPtr vres ⋆
        AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot rPtr ⋆
        AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) nm
      (Arg.var ctxPtr, Arg.var rPtr, Arg.var xPtr, Arg.var yPtr, Arg.var prec, ()) k) m := by
  obtain ⟨h1, h2, h3, hAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hOp (Or.inl ?_); dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vx, vy, R, hwf, h1, h2, h3, by framecalc using hAcb,
    fun rc st' vres m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl _ hm'
    have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
      (by framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vres m' h01 hwf' hExt').1 rfl (by framecalc using hA)
  · rintro rfl hm'
    have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
      (by framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vres m' h01 hwf' hExt').2 rfl (by framecalc using hA)

theorem ai_acb_bin_inplaceL_call {rs : List Ty} {Γ : Env} {nm : Sym}
    {P : CComplex → CComplex → Prop} {f : CComplex → CComplex → CComplex}
    (hOp : Γ.Has nm (acbBinaryFullSpec P f))
    {ctxPtr poolPtr scrPtr xPtr yPtr prec : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st xPtr vx ⋆
      AcbAt st yPtr vy ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' xPtr vres ⋆
        AcbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot xPtr ⋆
        AcbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) nm
      (Arg.var ctxPtr, Arg.var xPtr, Arg.var xPtr, Arg.var yPtr, Arg.var prec, ()) k) m := by
  obtain ⟨h1, h2, h3, hAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hOp (Or.inr (Or.inl ?_)); dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vx, vy, R, rfl, hwf, h1, h2, h3, by framecalc using hAcb,
    fun rc st' vres m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl _ hm'
    have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
      (by framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vres m' h01 hwf' hExt').1 rfl (by framecalc using hA)
  · rintro rfl hm'
    have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
      (by framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vres m' h01 hwf' hExt').2 rfl (by framecalc using hA)

theorem ai_acb_inv_disj_call {rs : List Ty} {Γ : Env}
    (hInv : Γ.Has "acb_inv" acbInvFullSpec)
    {ctxPtr poolPtr scrPtr rPtr zPtr prec : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vz : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot rPtr ⋆ AcbAt st zPtr vz ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' rPtr vres ⋆
        AcbAt st' zPtr vz ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot rPtr ⋆
        AcbAt st' zPtr vz ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "acb_inv"
      (Arg.var ctxPtr, Arg.var rPtr, Arg.var zPtr, Arg.var prec, ()) k) m := by
  obtain ⟨h1, h2, h3, hAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hInv (Or.inl ?_); dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vz, R, hwf, h1, h2, h3, by framecalc using hAcb,
    fun rc st' vres m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl _ hm'
    have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
      (by framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vres m' h01 hwf' hExt').1 rfl (by framecalc using hA)
  · rintro rfl hm'
    have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
      (by framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vres m' h01 hwf' hExt').2 rfl (by framecalc using hA)

theorem ai_arf_get_mag_call {rs : List Ty} {Γ : Env}
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    {ctxPtr poolPtr scrPtr resPtr xPtr : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vx : ArfVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [] → Expr Val Cont rs}
    (hwf : st.Wf) (hReads : ArfReads st m xPtr vx)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ MagSlot resPtr ⋆ R) m)
    (hK : ∀ (vr : Option Rat) (m' : Mem 64),
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ MagAt resPtr vr ⋆ R) m' →
        wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
      (Arg.var poolPtr, Arg.var resPtr, Arg.var xPtr, ()) k) m := by
  obtain ⟨h1, h2, h3, hAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  unfold AcbCtxPtrs at hAcb
  refine wp_call_spec hArfGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, _, hwf, hReads, by framecalc using hAcb, fun vr m' _ _ hm' => ?_⟩
  have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
    (by
      unfold AcbCtxPtrs; framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m')
  exact hK vr m' (by framecalc using hA)

theorem ai_mag_max_inplace_call {rs : List Ty} {Γ : Env}
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    {xPtr yPtr : BitVec 64} {vx vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hm : (MagAt xPtr vx ⋆ MagAt yPtr vy ⋆ R) m)
    (hK : ∀ (vz : Option Rat) (m' : Mem 64),
      (MagAt xPtr vz ⋆ MagAt yPtr vy ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_max"
      (Arg.var xPtr, Arg.var xPtr, Arg.var yPtr, ()) k) m := by
  obtain ⟨xm, xe, hxwf, _, hldXm, hldXe⟩ := ai_magAt_loads
    (by framecalc using hm : (MagAt xPtr vx ⋆ _) m)
  obtain ⟨ym, ye, hywf, _, hldYm, hldYe⟩ := ai_magAt_loads
    (by framecalc using hm : (MagAt yPtr vy ⋆ _) m)
  have hSl := sep_mono (P := MagAt xPtr vx) (P' := MagSlot xPtr)
    (fun _ h => ai_magAt_to_slot h) (by framecalc using hm : (MagAt xPtr vx ⋆ _) m)
  refine wp_call_spec hMagMax ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, ym, ye, _, hldXm, hldXe, hldYm, hldYe, hxwf, hywf,
    by framecalc using hSl, fun vz m' _ _ _ hm' => hK vz m' (by framecalc using hm')⟩

theorem ai_overlaps_call {rs : List Ty} {Γ : Env}
    (hOvl : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    {ctxPtr poolPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st xPtr vx ⋆
      AcbAt st yPtr vy ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 0#64 → ∀ w : CComplex, ¬ (vx.contains w ∧ vy.contains w)) →
      (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' xPtr vx ⋆
        AcbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "acb_overlaps"
      (Arg.var ctxPtr, Arg.var xPtr, Arg.var yPtr, ()) k) m := by
  obtain ⟨h1, h2, h3, hAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hOvl (Or.inl ?_); dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vx, vy, R, hwf, h1, h2, h3, by framecalc using hAcb,
    fun rc st' m' h01 hwf' hExt' hdisj hm' => ?_⟩
  have hA := acbCtxPtrs_to_arbCtx h1 h2 h3
    (by framecalc using hm' : (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
  exact hK rc st' m' h01 hwf' hExt' hdisj (by framecalc using hA)

theorem ai_contains_zero_call {rs : List Ty} {Γ : Env}
    (hCZ : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    {ctxPtr poolPtr scrPtr zPtr : BitVec 64} {scrCap : Nat} {st : PoolState}
    {vz : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr vz ⋆ R) m)
    (hK : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
      (Arg.var poolPtr, Arg.var zPtr, ()) k) m := by
  obtain ⟨_, _, _, hAcb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  unfold AcbCtxPtrs at hAcb
  refine wp_call_spec hCZ ?_; dsimp only [vals, Arg.val]
  exact ⟨st, vz, _, hwf, by framecalc using hAcb, fun rc h01 _ => hK rc h01⟩

theorem ai_acb_zero_rad_repack {st : PoolState} {p : BitVec 64} {mvRe mvIm : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfAt st p mvRe ⋆ MagAt (p + 24#64) (some 0) ⋆
      ArfAt st (p + 40#64) mvIm ⋆ MagAt (p + 64#64) (some 0) ⋆ R) m) :
    ∃ v : AcbVal, (AcbAt st p v ⋆ R) m := by
  obtain ⟨v1, h1⟩ := arbAt_zero_rad_repack (by framecalc using hm :
    (ArfAt st p mvRe ⋆ MagAt (p + 24#64) (some 0) ⋆ _) m)
  obtain ⟨v2, h2⟩ := arbAt_zero_rad_repack (p := p + 40#64) (m := m) (by
    rw [show p + 40#64 + 24#64 = p + 64#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using h1)
  refine ⟨(v1, v2), ?_⟩
  have h3 : ((ArbAt st p v1 ⋆ ArbAt st (p + 40#64) v2) ⋆ R) m := by framecalc using h2
  exact h3

theorem ai_eval_poly_ctx_call {rs : List Ty} {Γ : Env}
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    {ctxPtr poolPtr scrPtr rPtr pSfPtr zPtr prec : BitVec 64} {scrCap : Nat} {st : PoolState}
    {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot rPtr ⋆
      WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' rPtr vres ⋆
        WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot rPtr ⋆
        WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_eval_poly_acb"
      (Arg.var ctxPtr, Arg.var rPtr, Arg.var pSfPtr, Arg.var zPtr, Arg.var prec, ()) k) m := by
  refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, P, allocP, dP, vz, R, hwf, hm,
    fun rc st' vres m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl _ hm'; exact (hK 1#64 st' vres m' h01 hwf' hExt').1 rfl hm'
  · rintro rfl hm'; exact (hK 0#64 st' vres m' h01 hwf' hExt').2 rfl hm'

theorem ai_eval_deriv_ctx_call {rs : List Ty} {Γ : Env}
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    {ctxPtr poolPtr scrPtr rPtr pSfPtr zPtr prec : BitVec 64} {scrCap : Nat} {st : PoolState}
    {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot rPtr ⋆
      WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' rPtr vres ⋆
        WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot rPtr ⋆
        WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb"
      (Arg.var ctxPtr, Arg.var rPtr, Arg.var pSfPtr, Arg.var zPtr, Arg.var prec, ()) k) m := by
  refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, P, allocP, dP, vz, R, hwf, hm,
    fun rc st' vres m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl _ hm'; exact (hK 1#64 st' vres m' h01 hwf' hExt').1 rfl hm'
  · rintro rfl hm'; exact (hK 0#64 st' vres m' h01 hwf' hExt').2 rfl hm'

/-! ## Fn 13: `qqbar_aberth_isolate_all` -/

theorem ai_repack_split_at {st : PoolState} {p : BitVec 64} {vs : List AcbVal}
    {i : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hi : i < vs.length)
    (hm : (AcbArrayAt st p (vs.take i) ⋆
      AcbAt st (p + BitVec.ofNat 64 (80 * i)) (vs[i]'hi) ⋆
      AcbArrayAt st (p + BitVec.ofNat 64 (80 * (i + 1))) (vs.drop (i + 1)) ⋆ R) m) :
    (AcbArrayAt st p vs ⋆ R) m :=
  (acbArrayAt_split_at (st := st) vs p i hi (R := R) (m := m)).mpr hm

theorem ai_repack_set_at {st : PoolState} {p : BitVec 64} {vs : List AcbVal}
    {i : Nat} {v : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} (hi : i < vs.length)
    (hm : (AcbArrayAt st p (vs.take i) ⋆
      AcbAt st (p + BitVec.ofNat 64 (80 * i)) v ⋆
      AcbArrayAt st (p + BitVec.ofNat 64 (80 * (i + 1))) (vs.drop (i + 1)) ⋆ R) m) :
    (AcbArrayAt st p (vs.set i v) ⋆ R) m :=
  acbArrayAt_set_at (st := st) (vs := vs) (p := p) (i := i) (hi := hi) (v' := v) (R := R) (m :=
    m) hm

theorem ai_repack_slots3 {p : BitVec 64} {k d : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k < d)
    (hm : (AcbSlotsAt p k ⋆ AcbSlot (p + BitVec.ofNat 64 (80 * k)) ⋆
      AcbSlotsAt (p + BitVec.ofNat 64 (80 * (k + 1))) (d - (k + 1)) ⋆ R) m) :
    (AcbSlotsAt p d ⋆ R) m := by
  have ht : (AcbSlotsAt (p + BitVec.ofNat 64 (80 * k)) (d - k) ⋆ (AcbSlotsAt p k ⋆ R)) m := by
    have hn : d - k = (d - (k + 1)) + 1 := by omega
    rw [hn]
    change (AcbSlot (p + BitVec.ofNat 64 (80 * k)) ⋆
      AcbSlotsAt (p + BitVec.ofNat 64 (80 * k) + 80#64) (d - (k + 1)) ⋆ (AcbSlotsAt p k ⋆ R)) m
    have ha : p + BitVec.ofNat 64 (80 * k) + 80#64 = p + BitVec.ofNat 64 (80 * (k + 1)) := by
      rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
        ← BitVec.ofNat_add, show 80 * k + 80 = 80 * (k + 1) by omega]
    rw [ha]; framecalc using hm
  have ha := (acbSlotsAt_append (p := p) (n1 := k) (n2 := d - k) (R := R) (m := m)).mp
    (by framecalc using ht)
  rw [show k + (d - k) = d by omega] at ha; exact ha

theorem ai_repack_slot_split1 {p : BitVec 64} {k d : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k < d)
    (hm : (ArbSlot (p + BitVec.ofNat 64 (80 * k)) ⋆
      ArbSlot (p + BitVec.ofNat 64 (80 * k) + 40#64) ⋆
      AcbSlotsAt (p + BitVec.ofNat 64 (80 * (k + 1))) (d - (k + 1)) ⋆ R) m) :
    (AcbSlotsAt (p + BitVec.ofNat 64 (80 * k)) (d - k) ⋆ R) m := by
  have hn : d - k = (d - (k + 1)) + 1 := by omega
  rw [hn]
  change (AcbSlot (p + BitVec.ofNat 64 (80 * k)) ⋆
    AcbSlotsAt (p + BitVec.ofNat 64 (80 * k) + 80#64) (d - (k + 1)) ⋆ R) m
  have ha : p + BitVec.ofNat 64 (80 * k) + 80#64 = p + BitVec.ofNat 64 (80 * (k + 1)) := by
    rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
      ← BitVec.ofNat_add, show 80 * k + 80 = 80 * (k + 1) by omega]
  rw [ha]
  change ((ArbSlot (p + BitVec.ofNat 64 (80 * k)) ⋆
    ArbSlot (p + BitVec.ofNat 64 (80 * k) + 40#64)) ⋆
    AcbSlotsAt (p + BitVec.ofNat 64 (80 * (k + 1))) (d - (k + 1)) ⋆ R) m
  framecalc using hm

theorem ai_acbAt_split_rads {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) :
    ∃ mvRe mvIm : ArfVal,
      (ArfAt st p mvRe ⋆ MagSlot (p + 24#64) ⋆ ArfAt st (p + 40#64) mvIm ⋆
       MagSlot (p + 64#64) ⋆ R) m := by
  have h0 : ((ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2) ⋆ R) m := hm
  obtain ⟨mvRe, h1⟩ := ai_arbAt_split_rad (by framecalc using h0 : (ArbAt st p v.1 ⋆ _) m)
  obtain ⟨mvIm, h2⟩ := ai_arbAt_split_rad (by framecalc using h1 : (ArbAt st (p + 40#64) v.2 ⋆ _) m)
  rw [show p + 40#64 + 24#64 = p + 64#64 by rw [BitVec.add_assoc]; rfl] at h2
  exact ⟨mvRe, mvIm, by framecalc using h2⟩

theorem ai_repack_eq {P Q R : Mem 64 → Prop} {m : Mem 64} (heq : P = Q)
    (hm : (Q ⋆ R) m) : (P ⋆ R) m := heq ▸ hm

theorem ai_repack_cands_lt {stO' : PoolState} {cands : BitVec 64}
    {cBoxes : List AcbVal} {i1 i2 : Nat} {R : Mem 64 → Prop} {mO' : Mem 64}
    (hi12 : i1 < i2) (hi2 : i2 < cBoxes.length)
    (hm : (AcbArrayAt stO' cands (cBoxes.take i1) ⋆
      AcbAt stO' (cands + BitVec.ofNat 64 (80 * i1)) (cBoxes[i1]'(by omega)) ⋆
      AcbArrayAt stO' (cands + BitVec.ofNat 64 (80 * (i1 + 1)))
        ((cBoxes.drop (i1 + 1)).take (i2 - i1 - 1)) ⋆
      AcbAt stO' (cands + BitVec.ofNat 64 (80 * i2)) (cBoxes[i2]'hi2) ⋆
      AcbArrayAt stO' (cands + BitVec.ofNat 64 (80 * (i2 + 1))) (cBoxes.drop (i2 + 1)) ⋆ R) mO') :
    (AcbArrayAt stO' cands cBoxes ⋆ R) mO' := by
  rw [ai_acbArrayAt_split_lt (st := stO') (p := cands) hi12 hi2]
  framecalc using hm

theorem ai_split_init_regions {ctxPtr poolPtr scrPtr pts cands w aw mw boxesPtr pSfPtr : BitVec 64}
    {scrCap u1 u2 u3 u4 u5 d allocP : Nat} {st1 : PoolState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hd64 : d ≤ 64)
    (e1 : u1 = 80 * d) (p1 : pts = scrPtr)
    (e2 : u2 = 80 * d) (p2 : cands = scrPtr + BitVec.ofNat 64 (80 * d))
    (e3 : u3 = 640) (p3 : w = scrPtr + BitVec.ofNat 64 (80 * d + 80 * d))
    (e4 : u4 = 200) (p4 : aw = scrPtr + BitVec.ofNat 64 (80 * d + 80 * d + 640))
    (e5 : u5 = 48) (p5 : mw = scrPtr + BitVec.ofNat 64 (80 * d + 80 * d + 640 + 200))
    (hctx6 : (ArbCtxPtrs ctxPtr poolPtr st1
        (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
        (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
      region (scrPtr + BitVec.ofNat 64 0) u1 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 ⋆
      AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP ⋆ R) m6) :
    (ArbCtxPtrs ctxPtr poolPtr st1
      (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
      (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
     AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
     ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
     ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
     AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP ⋆ R) m6 := by
  have hr1 : region (scrPtr + BitVec.ofNat 64 0) u1 = region pts (80 * d) := by simp [p1, e1]
  have hr2 : region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 = region cands (80 * d) := by
    simp [p2, e1, e2]
  have hr3 : region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 = region w 640 := by
    simp [p3, e1, e2, e3]
  have hr4 : region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 = region aw 200 := by
    simp [p4, e1, e2, e3, e4]
  have hr5 : region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 = region mw 48 := by
    simp [p5, e1, e2, e3, e4, e5]
  rw [hr1, hr2, hr3, hr4, hr5] at hctx6
  have hpSl :=
    region_to_acbSlotsAt d pts (by omega) (by framecalc using hctx6 : (region pts (80 * d) ⋆ _) m6)
  have hcSl :=
    region_to_acbSlotsAt d cands (by omega) (by
    framecalc using hpSl : (region cands (80 * d) ⋆ _) m6)
  have haSl := ai_region200_to_arbSlots5 (by framecalc using hcSl : (region aw 200 ⋆ _) m6)
  framecalc using haSl

theorem ai_acbArrayAt_split_eq {st : PoolState} (vs : List AcbVal) (p : BitVec 64)
    (i : Nat) (hi : i < vs.length) :
    AcbArrayAt st p vs =
      (AcbArrayAt st p (vs.take i) ⋆
       AcbAt st (p + BitVec.ofNat 64 (80 * i)) (vs[i]'hi) ⋆
       AcbArrayAt st (p + BitVec.ofNat 64 (80 * (i + 1))) (vs.drop (i + 1))) := by
  funext m; apply propext
  have h := acbArrayAt_split_at (st := st) vs p i hi (R := emp) (m := m)
  constructor
  · intro hm; have h1 := h.mp (by framecalc using hm); framecalc using h1
  · intro hm; have h1 := h.mpr (by framecalc using hm); framecalc using h1


/-! ## Shared State Invariants & Collapse Helpers for `qqbar_aberth_isolate_all` -/

@[expose] def AiAllOkGeom (scrPtr pts cands w aw mw : BitVec 64) (d u1 u2 u3 u4 u5 : Nat) : Prop :=
  u1 = 80 * d ∧ pts = scrPtr ∧
  u2 = 80 * d ∧ cands = scrPtr + BitVec.ofNat 64 (80 * d) ∧
  u3 = 640 ∧ w = scrPtr + BitVec.ofNat 64 (80 * d + 80 * d) ∧
  u4 = 200 ∧ aw = scrPtr + BitVec.ofNat 64 (80 * d + 80 * d + 640) ∧
  u5 = 48 ∧ mw = scrPtr + BitVec.ofNat 64 (80 * d + 80 * d + 640 + 200)

@[expose] def AiOkInv (ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw : BitVec 64)
    (scrCap allocP d u1 u2 u3 u4 u5 : Nat) (st : PoolState) (P : FmpzPoly)
    (dP : BitVec 64 → Prop) (R : Mem 64 → Prop) (ok : BitVec 64) (mJ : Mem 64) : Prop :=
  let uTot := 0 + u1 + u2 + u3 + u4 + u5
  ∃ stJ : PoolState, (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
    (ok = 0#64 →
      (ArbCtxPtrs ctxPtr poolPtr stJ (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
       region scrPtr uTot ⋆ AcbSlotsAt boxesPtr d ⋆
       WithDom (FmpzPolyAtCap stJ pSfPtr P allocP) dP ⋆ R) mJ) ∧
    (ok = 1#64 → ∃ vAw0 vAw1 vAw2 : ArbVal,
      AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 ∧
      (ArbCtxPtrs ctxPtr poolPtr stJ (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
       AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
       ArbAt stJ aw vAw0 ⋆ ArbAt stJ (aw + 40#64) vAw1 ⋆ ArbAt stJ (aw + 80#64) vAw2 ⋆
       ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆
       AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stJ pSfPtr P allocP) dP ⋆ R) mJ)

@[expose] def AiWpState (ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw : BitVec 64)
    (scrCap allocP d u1 u2 u3 u4 u5 : Nat) (st : PoolState) (P : FmpzPoly)
    (dP : BitVec 64 → Prop) (R : Mem 64 → Prop) (certAll okW : BitVec 64) (mW : Mem 64) : Prop :=
  let uTot := 0 + u1 + u2 + u3 + u4 + u5
  ∃ (stW : PoolState) (Pscr : Mem 64 → Prop),
    (certAll = 0#64 ∨ certAll = 1#64) ∧ (okW = 0#64 ∨ okW = 1#64) ∧
    stW.Wf ∧ st.Extends stW ∧
    (certAll = 1#64 → AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 ∧
      ∃ (candBoxes : List AcbVal) (zs : List CComplex),
        AiCertCands P d candBoxes zs ∧
        (∀ mS, Pscr mS → (AcbArrayAt stW cands candBoxes ⋆ region pts (80 * d) ⋆
          region w 640 ⋆ region aw 200 ⋆ region mw 48) mS)) ∧
    (certAll = 0#64 → okW = 1#64 → AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5 ∧
      ∃ (ptsVs : List AcbVal), ptsVs.length = d ∧
        (∀ mS, Pscr mS → (AcbArrayAt stW pts ptsVs ⋆ AcbSlotsAt cands d ⋆
          AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw) mS)) ∧
    (certAll = 0#64 → okW = 0#64 → ∀ mS, Pscr mS → region scrPtr uTot mS) ∧
    (ArbCtxPtrs ctxPtr poolPtr stW (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
     Pscr ⋆ AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stW pSfPtr P allocP) dP ⋆ R) mW

@[expose] def AiKLoopInv (ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw : BitVec 64)
    (scrCap allocP d uTot : Nat) (st : PoolState) (P : FmpzPoly)
    (dP : BitVec 64 → Prop) (R : Mem 64 → Prop) (okK _kK : BitVec 64) (mK : Mem 64) : Prop :=
  ∃ (stK : PoolState) (vm0 : Option Rat),
    (okK = 0#64 ∨ okK = 1#64) ∧ stK.Wf ∧ st.Extends stK ∧
    (okK = 1#64 → ∃ ptsVs : List AcbVal, ptsVs.length = d ∧
      (ArbCtxPtrs ctxPtr poolPtr stK (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
       AcbArrayAt stK pts ptsVs ⋆ AcbSlotsAt cands d ⋆
       AiWSlots8 w ⋆ region aw 200 ⋆
       MagAt mw vm0 ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
       AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stK pSfPtr P allocP) dP ⋆ R) mK) ∧
    (okK = 0#64 →
      (ArbCtxPtrs ctxPtr poolPtr stK (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
       region scrPtr uTot ⋆ AcbSlotsAt boxesPtr d ⋆
       WithDom (FmpzPolyAtCap stK pSfPtr P allocP) dP ⋆ R) mK)

@[expose] def AiIsoPost (ctxPtr poolPtr scrPtr boxesPtr pSfPtr : BitVec 64)
    (scrCap allocP : Nat) (st : PoolState) (P : FmpzPoly)
    (dP : BitVec 64 → Prop) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
    (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
    (rc = 1#64 →
      ∀ (boxes : List AcbVal) (zs : List CComplex),
        (hBoxLen : boxes.length = P.length - 1) → (hZsLen : zs.length = P.length - 1) →
        2 ≤ P.length →
        (∀ (i : Nat) (hi : i < boxes.length),
          let b := boxes[i]'hi
          let z := zs[i]'(by omega)
          b.contains z ∧ evalZPolyC P z = (0, 0) ∧
          (∀ w : CComplex, b.contains w → evalZPolyC P w = (0, 0) → w = z)) →
        (∀ (i j : Nat) (hi : i < boxes.length) (hj : j < boxes.length),
          i ≠ j → ∀ w : CComplex, ¬ ((boxes[i]'hi).contains w ∧ (boxes[j]'hj).contains w)) →
        (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbArrayAt st' boxesPtr boxes ⋆
         WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (1#64, ()) m') ∧
    (rc = 0#64 →
      (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlotsAt boxesPtr (P.length - 1) ⋆
       WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m')

theorem ai_merge5 {scrPtr : BitVec 64} {scrCap u1 u2 u3 u4 u5 : Nat}
    {PX : Mem 64 → Prop} {mX : Mem 64}
    (hcap : scrCap < 2 ^ 58) (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (h : (region (scrPtr + BitVec.ofNat 64 0) u1 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 ⋆
      region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 ⋆ PX) mX) :
    (region scrPtr (0 + u1 + u2 + u3 + u4 + u5) ⋆ PX) mX := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have h1 := region_merge_step (a := 0 + u1) (b := u2) (by omega)
    (by simpa [Nat.zero_add] using (by framecalc using h :
      (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 (0 + u1)) u2 ⋆ _) mX))
  have h2 := region_merge_step (a := 0 + u1 + u2) (b := u3) (by omega)
    (by framecalc using h1 :
      (region scrPtr (0 + u1 + u2) ⋆ region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2)) u3 ⋆ _) mX)
  have h3 := region_merge_step (a := 0 + u1 + u2 + u3) (b := u4) (by omega)
    (by framecalc using h2 :
      (region scrPtr (0 + u1 + u2 + u3) ⋆
       region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3)) u4 ⋆ _) mX)
  have h4 := region_merge_step (a := 0 + u1 + u2 + u3 + u4) (b := u5) (by omega)
    (by framecalc using h3 :
      (region scrPtr (0 + u1 + u2 + u3 + u4) ⋆
       region (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4)) u5 ⋆ _) mX)
  framecalc using h4

theorem ai_collapse_all {scrPtr pts cands w aw mw : BitVec 64}
    {scrCap d u1 u2 u3 u4 u5 : Nat} {PX : Mem 64 → Prop} {mX : Mem 64}
    (hcap : scrCap < 2 ^ 58) (hd64 : d ≤ 64) (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5)
    (h : (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
      region aw 200 ⋆ region mw 48 ⋆ PX) mX) :
    (region scrPtr (0 + u1 + u2 + u3 + u4 + u5) ⋆ PX) mX := by
  obtain ⟨e1, p1, e2, p2, e3, p3, e4, p4, e5, p5⟩ := hG
  have hr1 :=
    acbSlotsAt_to_region d pts (by omega) (by framecalc using h : (AcbSlotsAt pts d ⋆ _) mX)
  have hr2 :=
    acbSlotsAt_to_region d cands (by omega) (by framecalc using hr1 : (AcbSlotsAt cands d ⋆ _) mX)
  rw [p1, p2, p3, p4, p5] at hr2
  exact ai_merge5 hcap hu5 (by
    rw [e1, e2, e3, e4, e5]; simp only [Nat.zero_add]; framecalc using hr2)

theorem ai_collapse_slots {scrPtr pts cands w aw mw : BitVec 64}
    {scrCap d u1 u2 u3 u4 u5 : Nat} {stX : PoolState} {ptsVs : List AcbVal}
    {PX : Mem 64 → Prop} {mX : Mem 64}
    (hcap : scrCap < 2 ^ 58) (hd64 : d ≤ 64) (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5) (hpl : ptsVs.length = d)
    (h : (AcbArrayAt stX pts ptsVs ⋆ AcbSlotsAt cands d ⋆ AiWSlots8 w ⋆
      region aw 200 ⋆ AiMwSlots3 mw ⋆ PX) mX) :
    (region scrPtr (0 + u1 + u2 + u3 + u4 + u5) ⋆ PX) mX := by
  have hps := sep_mono (P := AcbArrayAt stX pts ptsVs) (P' := AcbSlotsAt pts d)
    (fun _ ha => hpl ▸ acbArrayAt_to_slots ha) (by
      framecalc using h : (AcbArrayAt stX pts ptsVs ⋆ _) mX)
  have hwr := ai_acbSlots8_to_region640 (by
    unfold AiWSlots8 at hps; framecalc using hps :
      (AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆ AcbSlot (w + 160#64) ⋆ AcbSlot (w + 240#64) ⋆
       AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆ AcbSlot (w + 480#64) ⋆
       AcbSlot (w + 560#64) ⋆ _) mX)
  have hmr := ai_magSlots3_to_region48 (by
    unfold AiMwSlots3 at hwr; framecalc using hwr :
      (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆ _) mX)
  exact ai_collapse_all hcap hd64 hu5 hG (by framecalc using hmr)

theorem ai_collapse_aw5 {scrPtr pts cands w aw mw : BitVec 64}
    {scrCap d u1 u2 u3 u4 u5 : Nat} {PX : Mem 64 → Prop} {mX : Mem 64}
    (hcap : scrCap < 2 ^ 58) (hd64 : d ≤ 64) (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5)
    (h : (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
      ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
      ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ region mw 48 ⋆ PX) mX) :
    (region scrPtr (0 + u1 + u2 + u3 + u4 + u5) ⋆ PX) mX := by
  have ha := ai_arbSlots5_to_region200 (by framecalc using h :
    (ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ ArbSlot (aw + 80#64) ⋆
     ArbSlot (aw + 120#64) ⋆ ArbSlot (aw + 160#64) ⋆ _) mX)
  exact ai_collapse_all hcap hd64 hu5 hG (by framecalc using ha)

theorem ai_fail_k {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw kI : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st stX : PoolState} {P : FmpzPoly}
    {vmX : Option Rat} {ptsX : List AcbVal}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mX : Mem 64}
    (hcap : scrCap < 2 ^ 58) (hd64 : d ≤ 64) (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5)
    (hwfX : stX.Wf) (hExtX : st.Extends stX) (hplX : ptsX.length = d)
    (hmX : (ArbCtxPtrs ctxPtr poolPtr stX (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
        (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
      AcbArrayAt stX pts ptsX ⋆ AcbSlotsAt cands d ⋆ AiWSlots8 w ⋆ region aw 200 ⋆
      MagAt mw vmX ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
      AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX) :
    AiKLoopInv ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
      scrCap allocP d (0 + u1 + u2 + u3 + u4 + u5) st P dP R 0#64 kI mX := by
  have hmwS := sep_mono (P := MagAt mw vmX) (P' := MagSlot mw) (fun _ h => ai_magAt_to_slot h)
    (by framecalc using hmX : (MagAt mw vmX ⋆ _) mX)
  have hReg := ai_collapse_slots (mX := mX) hcap hd64 hu5 hG hplX
    (by unfold AiMwSlots3; framecalc using hmwS)
  exact ⟨stX, vmX, Or.inl rfl, hwfX, hExtX, fun h => absurd h (by decide),
    fun _ => by framecalc using hReg⟩

/-! ## Step Phases (1–3): Overlaps, Krawczyk Certification, & Aberth Update -/

@[expose] def aiOverlapsLoopExpr {rs : List Ty}
    (ctxPtr cands kCr allOk okK certAll sw dBv : BitVec 64)
    (JnextSw : Cont [i64, i64]) (JsweepExit : Cont [i64, i64, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p_2 =>
    Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_2.fst,
      Arg.imm 0, ()) } fun p_4 =>
    Expr.jnz (Arg.var p_4.fst)
    (Expr.jump JsweepExit (Arg.imm 1, Arg.var okK, Arg.var kCr, Arg.var sw, ()))
    (Expr.jump JnextSw (Arg.var certAll, Arg.var kCr, ()))) Blocks.nil) fun Js_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_2.snd.fst, Arg.var dBv, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_2.fst,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_2.snd.fst, Arg.imm 1,
      ()) } fun p => Expr.group (sig := [[i64, i64]]) (fun _Js_2 => Blocks.cons (fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_2.snd.fst, Arg.imm 1,
      ()) } fun p_3 =>
    Expr.jump Js.fst (Arg.var p.fst, Arg.var p_3.fst, ())) Blocks.nil) fun Js =>
    Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var dBv, ()) } fun p_3 => Expr.jnz (Arg.var p_3.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_2.snd.fst, Arg.imm 80,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cands, Arg.var p_4.fst,
      ()) } fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p_6 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cands, Arg.var p_6.fst,
      ()) } fun p_7 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "acb_overlaps" (Arg.var ctxPtr,
    Arg.var p_5.fst, Arg.var p_7.fst, ()) fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_8.fst,
      Arg.imm 0, ()) } fun p_9 =>
    Expr.jnz (Arg.var p_9.fst) (Expr.jump Js.fst (Arg.imm 0, Arg.var p.fst, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js_2.fst (Arg.var p.fst, ())))
    (Expr.jump Js.fst (Arg.var p_2.fst, Arg.var p.fst, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Js_1.fst ()))
    (Expr.jump Js_1.fst ())) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var allOk, Arg.imm 0, ())

private theorem ai_overlaps_loop_wp {rs : List Ty} {Γ : Env}
    (hOverlaps : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw kCr allOk okK certAll sw : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st stO0 : PoolState} {P : FmpzPoly}
    {ptsVs : List AcbVal} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mAft : Mem 64}
    {Q : Post rs} {X : XPost}
    {JnextSw : Cont [i64, i64]} {JsweepExit : Cont [i64, i64, i64, i64]}
    (hd64 : d ≤ 64) (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5)
    (hptsLen : ptsVs.length = d) (hokK1 : okK = 1#64) (hcaW0 : certAll = 0#64)
    (hao01 : allOk = 0#64 ∨ allOk = 1#64) (hwfO0 : stO0.Wf) (hExt0O0 : st.Extends stO0)
    (hO1_0 : allOk = 1#64 →
      ∃ (cBoxes : List AcbVal) (zBoxes : List CComplex)
        (_ : cBoxes.length = d) (_ : zBoxes.length = d),
        (∀ (i : Nat) (hi : i < cBoxes.length),
          let b := cBoxes[i]'hi
          let z := zBoxes[i]'(by omega)
          b.contains z ∧ evalZPolyC P z = (0, 0) ∧
          ∀ w0, b.contains w0 → evalZPolyC P w0 = (0, 0) → w0 = z) ∧
        (ArbCtxPtrs ctxPtr poolPtr stO0 (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
          (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
         AcbArrayAt stO0 pts ptsVs ⋆ AcbArrayAt stO0 cands cBoxes ⋆
         AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
         AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stO0 pSfPtr P allocP) dP ⋆ R) mAft)
    (hO0_0 : allOk = 0#64 →
      (ArbCtxPtrs ctxPtr poolPtr stO0 (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
        (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
       AcbArrayAt stO0 pts ptsVs ⋆ AcbSlotsAt cands d ⋆
       AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
       AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stO0 pSfPtr P allocP) dP ⋆ R) mAft)
    (hJnextSw : ∀ ca kN mN,
      AiWpState ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
        scrCap allocP d u1 u2 u3 u4 u5 st P dP R 0#64 okK mN → JnextSw (ca, kN, ()) mN)
    (hJsweepExit : ∀ ca okS kS swS mS,
      AiWpState ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
        scrCap allocP d u1 u2 u3 u4 u5 st P dP R ca okS mS → JsweepExit (ca, okS, kS, swS, ()) mS) :
    wp Γ Q X (aiOverlapsLoopExpr ctxPtr cands kCr allOk okK certAll sw
      (BitVec.ofNat 64 d) JnextSw JsweepExit) mAft := by
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  unfold aiOverlapsLoopExpr
  refine wp_loop_vars2 (fun _ i1 => d - i1.toNat)
    (fun allOk1 i1 mO1 =>
      ∃ stO1 : PoolState,
        i1.toNat ≤ d ∧ (allOk1 = 0#64 ∨ allOk1 = 1#64) ∧
        stO1.Wf ∧ st.Extends stO1 ∧
        (allOk1 = 1#64 →
          ∃ (cBoxes : List AcbVal) (zBoxes : List CComplex)
            (_ : cBoxes.length = d) (_ : zBoxes.length = d),
            (∀ (i : Nat) (hi : i < cBoxes.length),
              let b := cBoxes[i]'hi
              let z := zBoxes[i]'(by omega)
              b.contains z ∧ evalZPolyC P z = (0, 0) ∧
              ∀ w0, b.contains w0 → evalZPolyC P w0 = (0, 0) → w0 = z) ∧
            (∀ (a b : Nat) (ha : a < cBoxes.length) (hb : b < cBoxes.length),
              a < i1.toNat → a < b →
              ∀ w0, ¬ ((cBoxes[a]'ha).contains w0 ∧ (cBoxes[b]'hb).contains w0)) ∧
            (ArbCtxPtrs ctxPtr poolPtr stO1
              (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             AcbArrayAt stO1 pts ptsVs ⋆
             AcbArrayAt stO1 cands cBoxes ⋆
             AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
             AcbSlotsAt boxesPtr d ⋆
             WithDom (FmpzPolyAtCap stO1 pSfPtr P allocP) dP ⋆ R) mO1) ∧
        (allOk1 = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr stO1
            (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
           AcbArrayAt stO1 pts ptsVs ⋆ AcbSlotsAt cands d ⋆
           AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
           AcbSlotsAt boxesPtr d ⋆
           WithDom (FmpzPolyAtCap stO1 pSfPtr P allocP) dP ⋆ R) mO1)) ?_ ?_
  · rintro _ allOk1 i1 mO1 hBackO1
      ⟨stO1, hi1Le, hao1_01, hwfO1, hExt0O1, hO1_1, hO1_0'⟩
    refine wp_join0 (fun mFinO =>
      ∃ stF1 : PoolState, stF1.Wf ∧ st.Extends stF1 ∧
        (allOk1 = 1#64 →
          ∃ (cBoxes : List AcbVal) (zBoxes : List CComplex),
            AiCertCands P d cBoxes zBoxes ∧
            (ArbCtxPtrs ctxPtr poolPtr stF1
              (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             AcbArrayAt stF1 pts ptsVs ⋆
             AcbArrayAt stF1 cands cBoxes ⋆
             AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
             AcbSlotsAt boxesPtr d ⋆
             WithDom (FmpzPolyAtCap stF1 pSfPtr P allocP) dP ⋆ R) mFinO) ∧
        (allOk1 = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr stF1
            (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
           AcbArrayAt stF1 pts ptsVs ⋆ AcbSlotsAt cands d ⋆
           AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
           AcbSlotsAt boxesPtr d ⋆
           WithDom (FmpzPolyAtCap stF1 pSfPtr P allocP) dP ⋆ R) mFinO)) ?_ ?_
    · -- `J54(0)`: `if (all_ok != 0) { cert_all = 1; break; }`
      intro _ mFinO ⟨stF1, hwfF1, hExt0F1, hF1, hF0⟩
      fbranch haoFNz haoFZ
      · have hao1 : allOk1 = 1#64 := by
          rcases hao1_01 with h0 | h1; exact absurd h0 haoFNz; exact h1
        obtain ⟨cBoxes, zBoxes, hCertAll, hmF1⟩ := hF1 hao1
        have hptsR := acbSlotsAt_to_region d pts (by omega)
          (sep_mono (P := AcbArrayAt stF1 pts ptsVs) (P' := AcbSlotsAt pts d)
            (fun _ ha => hptsLen ▸ acbArrayAt_to_slots ha)
            (by framecalc using hmF1 : (AcbArrayAt stF1 pts ptsVs ⋆ _) mFinO))
        have hwR := ai_acbSlots8_to_region640
          (by unfold AiWSlots8 at hptsR
              framecalc using hptsR :
                (AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆ AcbSlot (w + 160#64) ⋆
                 AcbSlot (w + 240#64) ⋆ AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
                 AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆ _) mFinO)
        have hmwR := ai_magSlots3_to_region48
          (by unfold AiMwSlots3 at hwR
              framecalc using hwR :
                (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆ _) mFinO)
        exact hJsweepExit 1#64 okK kCr sw mFinO
          ⟨stF1, AcbArrayAt stF1 cands cBoxes ⋆ region pts (80 * d) ⋆
            region w 640 ⋆ region aw 200 ⋆ region mw 48,
           Or.inr rfl, Or.inr hokK1, hwfF1, hExt0F1,
           fun _ => ⟨hG, cBoxes, zBoxes, hCertAll, fun _ h => h⟩,
           fun h => absurd h (by decide),
           fun h => absurd h (by decide),
           by framecalc using hmwR⟩
      · have hmF0 := hF0 haoFZ
        wp_unfold; rw [hcaW0]
        exact hJnextSw 0#64 kCr mFinO
          ⟨stF1, AcbArrayAt stF1 pts ptsVs ⋆ AcbSlotsAt cands d ⋆
            AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw,
           Or.inl rfl, Or.inr hokK1, hwfF1, hExt0F1,
           fun h => absurd h (by decide),
           fun _ _ => ⟨hG, ptsVs, hptsLen, fun _ h => h⟩,
           fun _ h => absurd h (by rw [hokK1]; decide),
           by framecalc using hmF0⟩
    · intro _ hJ54
      fbranch hi1Lt hi1Ge
      · fbranch hao1Nz hao1Z
        · have hi1Nat : i1.toNat < d := by rw [hdBv] at hi1Lt; exact hi1Lt
          have hao1Eq : allOk1 = 1#64 := by
            rcases hao1_01 with h0 | h1; exact absurd h0 hao1Nz; exact h1
          obtain ⟨cBoxes, zBoxes, hcl, hzl, hkr, hprevDisj, hmO1'⟩ :=
            hO1_1 hao1Eq
          have hi1p1 : (i1 + 1#64).toNat = i1.toNat + 1 :=
            q_bv64_add1_toNat (by omega)
          -- Break/exit join `J56(2)` of inner `i2` loop: `(all_ok, i2)`
          refine wp_join_vars2 (fun allOk2 _ mO2 =>
            ∃ stO2 : PoolState,
              (allOk2 = 0#64 ∨ allOk2 = 1#64) ∧
              stO2.Wf ∧ st.Extends stO2 ∧
              (allOk2 = 1#64 →
                (∀ (b : Nat) (hb : b < cBoxes.length),
                  i1.toNat < b → ∀ w0,
                    ¬ ((cBoxes[i1.toNat]'(by omega)).contains w0 ∧
                       (cBoxes[b]'hb).contains w0)) ∧
                (ArbCtxPtrs ctxPtr poolPtr stO2
                  (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                 AcbArrayAt stO2 pts ptsVs ⋆
                 AcbArrayAt stO2 cands cBoxes ⋆
                 AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
                 AcbSlotsAt boxesPtr d ⋆
                 WithDom (FmpzPolyAtCap stO2 pSfPtr P allocP) dP ⋆ R) mO2) ∧
              (allOk2 = 0#64 →
                (ArbCtxPtrs ctxPtr poolPtr stO2
                  (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                 AcbArrayAt stO2 pts ptsVs ⋆ AcbSlotsAt cands d ⋆
                 AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
                 AcbSlotsAt boxesPtr d ⋆
                 WithDom (FmpzPolyAtCap stO2 pSfPtr P allocP) dP ⋆ R) mO2)) ?_ ?_
          · rintro _ allOk2 _ mO2 ⟨stO2, hao2_01, hwfO2, hExt0O2, h2_1, h2_0⟩
            wp_unfold
            refine hBackO1 allOk2 (i1 + 1#64) mO2
              (by rw [hi1p1]; omega)
              ⟨stO2, by rw [hi1p1]; omega, hao2_01, hwfO2, hExt0O2,
                fun h1 => ?_, h2_0⟩
            obtain ⟨hRow, hmRow⟩ := h2_1 h1
            refine ⟨cBoxes, zBoxes, hcl, hzl, hkr, ?_, hmRow⟩
            intro a b ha hb haLt hab
            rw [hi1p1] at haLt
            by_cases haOld : a < i1.toNat
            · exact hprevDisj a b ha hb haOld hab
            · have haEq : a = i1.toNat := by omega
              subst haEq; exact hRow b hb hab
          · intro _ hJ56
            -- Inner `i2` loop `J58(1)`: `i2` from `i1 + 1` to `d`
            refine wp_loop_vars1 (fun i2 => d - i2.toNat)
              (fun i2 mI2 =>
                ∃ stI2 : PoolState,
                  i1.toNat < i2.toNat ∧ i2.toNat ≤ d ∧
                  stI2.Wf ∧ st.Extends stI2 ∧
                  (∀ (b : Nat) (hb : b < cBoxes.length),
                    i1.toNat < b → b < i2.toNat → ∀ w0,
                      ¬ ((cBoxes[i1.toNat]'(by omega)).contains w0 ∧
                         (cBoxes[b]'hb).contains w0)) ∧
                  (ArbCtxPtrs ctxPtr poolPtr stI2
                    (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                   AcbArrayAt stI2 pts ptsVs ⋆
                   AcbArrayAt stI2 cands cBoxes ⋆
                   AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
                   AcbSlotsAt boxesPtr d ⋆
                   WithDom (FmpzPolyAtCap stI2 pSfPtr P allocP) dP ⋆ R) mI2) ?_ ?_
            · rintro _ i2 mI2 hBackI2
                ⟨stI2, hi12, hi2Le, hwfI2, hExt0I2, hRowPre, hmI2⟩
              fbranch hi2Lt hi2Ge
              · have hi2Nat : i2.toNat < d := by rw [hdBv] at hi2Lt; exact hi2Lt
                have hi1_80 : i1 * 80 = BitVec.ofNat 64 (80 * i1.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                    show (80 : BitVec 64).toNat = 80 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hi2_80 : i2 * 80 = BitVec.ofNat 64 (80 * i2.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                    show (80 : BitVec 64).toNat = 80 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hsp2 := ai_acbArrayAt_split_lt (st := stI2)
                  (p := cands) hi12 (by omega : i2.toNat < cBoxes.length)
                rw [hsp2] at hmI2
                wp_unfold; rw [hi1_80, hi2_80]
                refine ai_overlaps_call hOverlaps hwfI2
                  (by framecalc using hmI2)
                  (fun rcO stO' mO' hrcO01 hwfO' hExtO' hDisjO hmO' => ?_)
                have hExt0O' := PoolState.Extends.trans hExt0I2 hExtO'
                have hmO1a := sep_mono (P' := AcbArrayAt stO' pts ptsVs)
                  (fun _ h => AcbArrayAt.mono hExtO' h)
                  (by framecalc using hmO' : (AcbArrayAt stI2 pts ptsVs ⋆ _) mO')
                have hmO1b := sep_mono (P' := WithDom (FmpzPolyAtCap stO' pSfPtr P allocP) dP)
                  (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtO' h)
                  (by
                    framecalc using hmO1a : (WithDom (FmpzPolyAtCap stI2 pSfPtr P allocP) dP ⋆
                    _) mO')
                have hmO1c := sep_mono (P' := AcbArrayAt stO' cands (cBoxes.take i1.toNat))
                  (fun _ h => AcbArrayAt.mono hExtO' h)
                  (by
                    framecalc using hmO1b : (AcbArrayAt stI2 cands (cBoxes.take i1.toNat) ⋆ _) mO')
                have hmO1d :=
                  sep_mono (P' := AcbArrayAt stO' (cands + BitVec.ofNat 64 (80 * (i1.toNat + 1)))
                    ((cBoxes.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)))
                  (fun _ h => AcbArrayAt.mono hExtO' h)
                  (by
                    framecalc using hmO1c : (AcbArrayAt stI2 (cands +
                    BitVec.ofNat 64 (80 * (i1.toNat + 1)))
                    ((cBoxes.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)) ⋆ _) mO')
                have hmO1e :=
                  sep_mono (P' := AcbArrayAt stO' (cands + BitVec.ofNat 64 (80 * (i2.toNat + 1)))
                    (cBoxes.drop (i2.toNat + 1)))
                  (fun _ h => AcbArrayAt.mono hExtO' h)
                  (by
                    framecalc using hmO1d : (AcbArrayAt stI2 (cands +
                    BitVec.ofNat 64 (80 * (i2.toNat + 1)))
                    (cBoxes.drop (i2.toNat + 1)) ⋆ _) mO')
                have hCandsRe := ai_repack_cands_lt hi12 (by omega)
                  (by framecalc using hmO1e :
                    (AcbArrayAt stO' cands (cBoxes.take i1.toNat) ⋆
                     AcbAt stO' (cands + BitVec.ofNat 64 (80 * i1.toNat)) (cBoxes[i1.toNat]'(by
                       omega)) ⋆
                     AcbArrayAt stO' (cands + BitVec.ofNat 64 (80 * (i1.toNat + 1)))
                       ((cBoxes.drop (i1.toNat + 1)).take (i2.toNat - i1.toNat - 1)) ⋆
                     AcbAt stO' (cands + BitVec.ofNat 64 (80 * i2.toNat)) (cBoxes[i2.toNat]'(by
                       omega)) ⋆
                     AcbArrayAt stO' (cands + BitVec.ofNat 64 (80 * (i2.toNat + 1)))
                       (cBoxes.drop (i2.toNat + 1)) ⋆
                     (ArbCtxPtrs ctxPtr poolPtr stO'
                       (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                      AcbArrayAt stO' pts ptsVs ⋆
                      AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
                      AcbSlotsAt boxesPtr d ⋆
                      WithDom (FmpzPolyAtCap stO' pSfPtr P allocP) dP ⋆ R)) mO')
                fbranch hovlNz hovlZ
                · have hcSl := sep_mono (P := AcbArrayAt stO' cands cBoxes)
                    (P' := AcbSlotsAt cands d)
                    (fun _ ha => hcl ▸ acbArrayAt_to_slots ha) hCandsRe
                  exact hJ56 0#64 i2 mO' ⟨stO', Or.inl rfl, hwfO', hExt0O',
                    fun h => absurd h (by decide), fun _ => by framecalc using hcSl⟩
                · have hi2p1 : (i2 + 1#64).toNat = i2.toNat + 1 :=
                    q_bv64_add1_toNat (by omega)
                  wp_unfold
                  refine hBackI2 (i2 + 1#64) mO' (by rw [hi2p1]; omega)
                    ⟨stO', by rw [hi2p1]; omega, by rw [hi2p1]; omega,
                     hwfO', hExt0O', ?_, by framecalc using hCandsRe⟩
                  intro b hb h1b hbLt
                  rw [hi2p1] at hbLt
                  by_cases hbOld : b < i2.toNat
                  · exact hRowPre b hb h1b hbOld
                  · have hbEq : b = i2.toNat := by omega
                    subst hbEq; exact hDisjO hovlZ
              · have hi2Eq : i2.toNat = d := by rw [hdBv] at hi2Ge; omega
                exact hJ56 allOk1 i2 mI2 ⟨stI2, hao1_01, hwfI2, hExt0I2,
                  fun _ => ⟨fun b hb h1b => hRowPre b hb h1b (by omega), hmI2⟩,
                  fun h0 => absurd h0 hao1Nz⟩
            · intro _ hJ; wp_unfold
              exact hJ (i1 + 1#64) mO1 ⟨stO1, by rw [hi1p1]; omega,
                by rw [hi1p1]; omega, hwfO1, hExt0O1,
                fun b _ h1b h2b => absurd h2b (by rw [hi1p1]; omega), hmO1'⟩
        · exact hJ54 mO1 ⟨stO1, hwfO1, hExt0O1,
            fun h1 => absurd (h1.symm.trans hao1Z) (by decide),
            fun _ => hO1_0' hao1Z⟩
      · have hi1Eq : i1.toNat = d := by rw [hdBv] at hi1Ge; omega
        refine hJ54 mO1 ⟨stO1, hwfO1, hExt0O1, fun h1 => ?_, hO1_0'⟩
        obtain ⟨cBoxes, zBoxes, hcl, hzl, hkr, hpd, hm1⟩ := hO1_1 h1
        exact ⟨cBoxes, zBoxes,
          ⟨hcl, hzl, hkr, ai_pairwise_disj_of_lt fun a b ha hb hab =>
            hpd a b ha hb (by omega) hab⟩, hm1⟩
  · intro _ hJ; wp_unfold
    exact hJ allOk 0#64 mAft ⟨stO0, Nat.zero_le _, hao01, hwfO0, hExt0O0,
      fun h1 => by
        obtain ⟨cb, zb, hcl, hzl, hkr, hm1⟩ := hO1_0 h1
        exact ⟨cb, zb, hcl, hzl, hkr,
          fun _ _ _ _ ha => absurd ha (by
            rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega), hm1⟩,
      hO0_0⟩

@[expose] def aiKrawczykCertExpr {rs : List Ty}
    (ctxPtr pSfPtr pts cands okK certAll sw wpr dBv : BitVec 64)
    (JnextSw : Cont [i64, i64]) (JsweepExit : Cont [i64, i64, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p =>
    Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p_1 =>
    aiOverlapsLoopExpr ctxPtr cands p.fst p.snd.fst okK certAll sw dBv JnextSw JsweepExit)
    Blocks.nil) fun Js_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var dBv, ()) } fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p.snd.fst, Arg.imm 0, ()) } fun p_2 =>
    Expr.jnz (Arg.var p_2.fst) (Expr.group (sig := [[i64]]) (fun _Js_2 =>
    Blocks.cons (fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js.fst (Arg.var p.fst, Arg.var p_3.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cands, Arg.var p_3.fst,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p_5.fst,
      ()) } fun p_6 =>
    Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_krawczyk_cert" (Arg.var ctxPtr, Arg.var p_4.fst, Arg.var pSfPtr,
    Arg.var p_6.fst, Arg.var wpr, ()) fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_7.fst,
      Arg.imm 0, ()) } fun p_8 =>
    Expr.jnz (Arg.var p_8.fst) (Expr.jump Js.fst (Arg.imm 0, ()))
    (Expr.jump Js.fst (Arg.var p.snd.fst, ()))) (Expr.jump Js_1.fst ()))
    (Expr.jump Js_1.fst ())) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 1, ())

theorem ai_krawczyk_cert_wp {rs : List Ty} {Γ : Env}
    (hKrawczyk : Γ.Has "qqbar_krawczyk_cert" qqbarKrawczykCertSpec)
    (hOverlaps : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw okK certAll sw wpr : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st stK : PoolState} {P : FmpzPoly}
    {ptsVs : List AcbVal} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mCert : Mem 64}
    {Q : Post rs} {X : XPost}
    {JnextSw : Cont [i64, i64]} {JsweepExit : Cont [i64, i64, i64, i64]}
    (hd64 : d ≤ 64) (hdBv : (BitVec.ofNat 64 d).toNat = d) (_hPge2 : 2 ≤ P.length)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5)
    (hptsLen : ptsVs.length = d) (hokK1 : okK = 1#64) (hcaW0 : certAll = 0#64)
    (hwfK : stK.Wf) (hExt0K : st.Extends stK)
    (hmCert : (ArbCtxPtrs ctxPtr poolPtr stK (scrPtr + BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
      (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
      AcbArrayAt stK pts ptsVs ⋆ AcbSlotsAt cands d ⋆
      AiWSlots8 w ⋆ region aw 200 ⋆
      MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
      AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stK pSfPtr P allocP) dP ⋆ R) mCert)
    (hJnextSw : ∀ ca kN mN,
      AiWpState ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
        scrCap allocP d u1 u2 u3 u4 u5 st P dP R 0#64 okK mN → JnextSw (ca, kN, ()) mN)
    (hJsweepExit : ∀ ca okS kS swS mS,
      AiWpState ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
        scrCap allocP d u1 u2 u3 u4 u5 st P dP R ca okS mS → JsweepExit (ca, okS, kS, swS, ()) mS) :
    wp Γ Q X (aiKrawczykCertExpr ctxPtr pSfPtr pts cands okK certAll sw wpr
      (BitVec.ofNat 64 d) JnextSw JsweepExit) mCert := by
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  unfold aiKrawczykCertExpr
  refine wp_loop_vars2 (fun kCr _ => d - kCr.toNat)
    (fun kCr allOk mCr =>
      ∃ stCr : PoolState,
        kCr.toNat ≤ d ∧ (allOk = 0#64 ∨ allOk = 1#64) ∧
        stCr.Wf ∧ st.Extends stCr ∧
        (allOk = 1#64 →
          ∃ (cPre : List AcbVal) (zPre : List CComplex)
            (_ : cPre.length = kCr.toNat) (_ : zPre.length = kCr.toNat),
            (∀ (i : Nat) (hi : i < cPre.length),
              let b := cPre[i]'hi
              let z := zPre[i]'(by omega)
              b.contains z ∧ evalZPolyC P z = (0, 0) ∧
              ∀ w0, b.contains w0 → evalZPolyC P w0 = (0, 0) → w0 = z) ∧
            (ArbCtxPtrs ctxPtr poolPtr stCr
              (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             AcbArrayAt stCr pts ptsVs ⋆
             AcbArrayAt stCr cands cPre ⋆
             AcbSlotsAt (cands + BitVec.ofNat 64 (80 * kCr.toNat))
               (d - kCr.toNat) ⋆
             AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
             AcbSlotsAt boxesPtr d ⋆
             WithDom (FmpzPolyAtCap stCr pSfPtr P allocP) dP ⋆ R) mCr) ∧
        (allOk = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr stCr
            (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
           AcbArrayAt stCr pts ptsVs ⋆ AcbSlotsAt cands d ⋆
           AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
           AcbSlotsAt boxesPtr d ⋆
           WithDom (FmpzPolyAtCap stCr pSfPtr P allocP) dP ⋆ R) mCr)) ?_ ?_
  · rintro _ kCr allOk mCr hBackCr
      ⟨stCr, hkCrLe, hao01, hwfCr, hExt0Cr, hAo1, hAo0⟩
    refine wp_join0 (fun mAft =>
      (allOk = 1#64 → kCr.toNat = d) ∧
      ∃ stCr2 : PoolState, stCr2.Wf ∧ st.Extends stCr2 ∧
        (allOk = 1#64 →
          ∃ (cBoxes : List AcbVal) (zBoxes : List CComplex)
            (_ : cBoxes.length = d) (_ : zBoxes.length = d),
            (∀ (i : Nat) (hi : i < cBoxes.length),
              let b := cBoxes[i]'hi
              let z := zBoxes[i]'(by omega)
              b.contains z ∧ evalZPolyC P z = (0, 0) ∧
              ∀ w0, b.contains w0 → evalZPolyC P w0 = (0, 0) → w0 = z) ∧
            (ArbCtxPtrs ctxPtr poolPtr stCr2
              (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
             AcbArrayAt stCr2 pts ptsVs ⋆
             AcbArrayAt stCr2 cands cBoxes ⋆
             AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
             AcbSlotsAt boxesPtr d ⋆
             WithDom (FmpzPolyAtCap stCr2 pSfPtr P allocP) dP ⋆ R) mAft) ∧
        (allOk = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr stCr2
            (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
           AcbArrayAt stCr2 pts ptsVs ⋆ AcbSlotsAt cands d ⋆
           AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
           AcbSlotsAt boxesPtr d ⋆
           WithDom (FmpzPolyAtCap stCr2 pSfPtr P allocP) dP ⋆ R) mAft)) ?_ ?_
    · -- `J46(0)`: outer overlaps loop `J50(2)` (`all_ok`, `i1`)
      intro _ mAft ⟨_, stO0, hwfO0, hExt0O0, hO1_0, hO0_0⟩
      exact ai_overlaps_loop_wp hOverlaps hd64 hdBv hG hptsLen hokK1 hcaW0 hao01
        hwfO0 hExt0O0 hO1_0 hO0_0 hJnextSw hJsweepExit
    · -- Condition of Krawczyk loop `J42(2)`: `k < d && all_ok != 0`
      intro _ hJ46
      fbranch hkCrLt hkCrGe
      · fbranch haoCrNz haoCrZ
        · have hkCrNat : kCr.toNat < d := by rw [hdBv] at hkCrLt; exact hkCrLt
          have haoEq1 : allOk = 1#64 := by
            rcases hao01 with h0 | h1; exact absurd h0 haoCrNz; exact h1
          obtain ⟨cPre, zPre, hcPreL, hzPreL, hkrPre, hmCr1⟩ := hAo1 haoEq1
          have hkCr80 : kCr * 80 = BitVec.ofNat 64 (80 * kCr.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
              show (80 : BitVec 64).toNat = 80 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hptsSp := ai_acbArrayAt_split_eq (st := stCr) ptsVs pts kCr.toNat (by omega)
          rw [hptsSp] at hmCr1
          have hcSlSp : AcbSlotsAt (cands + BitVec.ofNat 64 (80 * kCr.toNat))
              (d - kCr.toNat) =
              (AcbSlot (cands + BitVec.ofNat 64 (80 * kCr.toNat)) ⋆
               AcbSlotsAt (cands + BitVec.ofNat 64 (80 * (kCr.toNat + 1)))
                 (d - (kCr.toNat + 1))) := by
            have hdk : d - kCr.toNat = (d - (kCr.toNat + 1)) + 1 := by omega
            conv => lhs; rw [hdk]
            change AcbSlot (cands + BitVec.ofNat 64 (80 * kCr.toNat)) ⋆
              AcbSlotsAt (cands + BitVec.ofNat 64 (80 * kCr.toNat) + 80#64)
                (d - (kCr.toNat + 1)) = _
            rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
              ← BitVec.ofNat_add,
              show 80 * kCr.toNat + 80 = 80 * (kCr.toNat + 1) by omega]
          rw [hcSlSp] at hmCr1
          -- Join `J48(1)` after `if (qqbar_krawczyk_cert == 0) all_ok = 0`
          refine wp_join_vars1 (fun aoN mN =>
            ∃ stN : PoolState, (aoN = 0#64 ∨ aoN = 1#64) ∧
              stN.Wf ∧ st.Extends stN ∧
              (aoN = 1#64 → ∃ (vB : AcbVal) (z0 : CComplex),
                vB.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
                (∀ w0, vB.contains w0 → evalZPolyC P w0 = (0, 0) → w0 = z0) ∧
                (ArbCtxPtrs ctxPtr poolPtr stN
                  (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                 AcbArrayAt stN pts ptsVs ⋆
                 AcbArrayAt stN cands (cPre ++ [vB]) ⋆
                 AcbSlotsAt (cands + BitVec.ofNat 64 (80 * (kCr.toNat + 1)))
                   (d - (kCr.toNat + 1)) ⋆
                 AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
                 AcbSlotsAt boxesPtr d ⋆
                 WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mN) ∧
              (aoN = 0#64 →
                (ArbCtxPtrs ctxPtr poolPtr stN
                  (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
                 AcbArrayAt stN pts ptsVs ⋆ AcbSlotsAt cands d ⋆
                 AiWSlots8 w ⋆ region aw 200 ⋆ AiMwSlots3 mw ⋆
                 AcbSlotsAt boxesPtr d ⋆
                 WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mN)) ?_ ?_
          · rintro _ aoN mN ⟨stN, haoN01, hwfN, hExt0N, hN1, hN0⟩
            have hk1 : (kCr + 1#64).toNat = kCr.toNat + 1 :=
              q_bv64_add1_toNat (by omega)
            wp_unfold
            refine hBackCr (kCr + 1#64) aoN mN (by rw [hk1]; omega)
              ⟨stN, by rw [hk1]; omega, haoN01, hwfN, hExt0N,
                fun h1 => ?_, hN0⟩
            obtain ⟨vB, z0, hc0, hr0, hu0, hmN1⟩ := hN1 h1
            refine ⟨cPre ++ [vB], zPre ++ [z0],
              by simp [hcPreL, hk1], by simp [hzPreL, hk1], ?_,
              by rw [hk1]; exact hmN1⟩
            intro idx hidx
            simp only [List.length_append, List.length_singleton] at hidx
            by_cases hiOld : idx < cPre.length
            · simp only [List.getElem_append_left hiOld,
                List.getElem_append_left (by omega : idx < zPre.length)]
              exact hkrPre idx hiOld
            · have hiEq : idx = cPre.length := by omega
              subst hiEq
              simp only [List.getElem_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem_cons_zero,
                show cPre.length - zPre.length = 0 by omega,
                List.getElem_append_right (by omega : zPre.length ≤ cPre.length)]
              exact ⟨hc0, hr0, hu0⟩
          · intro _ hJ48
            wp_unfold; rw [hkCr80]
            refine wp_call_spec hKrawczyk ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 uTot, scrCap - uTot,
              stCr, P, allocP, dP, ptsVs[kCr.toNat]'(by omega), _, hwfCr,
              by framecalc using hmCr1,
              fun rcK stK' vB mK' _ hwfK' hExtK' => ⟨?_, ?_⟩⟩
            · rintro rfl ⟨z0, hc0, hr0, hu0⟩ hmK'
              have hExt0K' := PoolState.Extends.trans hExt0Cr hExtK'
              have hm1 := sep_mono (P' := AcbArrayAt stK' pts (ptsVs.take kCr.toNat))
                (fun _ h => AcbArrayAt.mono hExtK' h)
                (by framecalc using hmK' : (AcbArrayAt stCr pts (ptsVs.take kCr.toNat) ⋆ _) mK')
              have hm2 :=
                sep_mono (P' := AcbArrayAt stK' (pts + BitVec.ofNat 64 (80 * (kCr.toNat + 1)))
                  (ptsVs.drop (kCr.toNat + 1)))
                (fun _ h => AcbArrayAt.mono hExtK' h)
                (by
                  framecalc using hm1 : (AcbArrayAt stCr (pts +
                  BitVec.ofNat 64 (80 * (kCr.toNat + 1)))
                  (ptsVs.drop (kCr.toNat + 1)) ⋆ _) mK')
              have hm3 := sep_mono (P' := AcbArrayAt stK' cands cPre)
                (fun _ h => AcbArrayAt.mono hExtK' h)
                (by framecalc using hm2 : (AcbArrayAt stCr cands cPre ⋆ _) mK')
              have hPtsRe :=
                ai_repack_split_at (st := stK') (p := pts) (vs := ptsVs) (i := kCr.toNat) (by omega)
                (by framecalc using hm3 :
                  (AcbArrayAt stK' pts (ptsVs.take kCr.toNat) ⋆
                   AcbAt stK' (pts + BitVec.ofNat 64 (80 * kCr.toNat)) (ptsVs[kCr.toNat]'(by
                     omega)) ⋆
                   AcbArrayAt stK' (pts +
                     BitVec.ofNat 64 (80 * (kCr.toNat + 1))) (ptsVs.drop (kCr.toNat + 1)) ⋆ _) mK')
              have hCandApp :=
                (acbArrayAt_append_one (st := stK') (vs := cPre) (v := vB) (p := cands) (m :=
                mK')).mp
                (by rw [hcPreL]; framecalc using hPtsRe)
              fbranch hkFail hkOk
              · exact absurd hkFail (by decide)
              · exact hJ48 allOk mK' ⟨stK', hao01, hwfK', hExt0K',
                  fun _ => ⟨vB, z0, hc0, hr0, hu0, by framecalc using hCandApp⟩,
                  fun h0 => absurd h0 haoCrNz⟩
            · rintro rfl hmK'
              have hExt0K' := PoolState.Extends.trans hExt0Cr hExtK'
              have hm1 := sep_mono (P' := AcbArrayAt stK' pts (ptsVs.take kCr.toNat))
                (fun _ h => AcbArrayAt.mono hExtK' h)
                (by framecalc using hmK' : (AcbArrayAt stCr pts (ptsVs.take kCr.toNat) ⋆ _) mK')
              have hm2 :=
                sep_mono (P' := AcbArrayAt stK' (pts + BitVec.ofNat 64 (80 * (kCr.toNat + 1)))
                  (ptsVs.drop (kCr.toNat + 1)))
                (fun _ h => AcbArrayAt.mono hExtK' h)
                (by
                  framecalc using hm1 : (AcbArrayAt stCr (pts +
                  BitVec.ofNat 64 (80 * (kCr.toNat + 1)))
                  (ptsVs.drop (kCr.toNat + 1)) ⋆ _) mK')
              have hPtsRe :=
                ai_repack_split_at (st := stK') (p := pts) (vs := ptsVs) (i := kCr.toNat) (by omega)
                (by framecalc using hm2 :
                  (AcbArrayAt stK' pts (ptsVs.take kCr.toNat) ⋆
                   AcbAt stK' (pts + BitVec.ofNat 64 (80 * kCr.toNat)) (ptsVs[kCr.toNat]'(by
                     omega)) ⋆
                   AcbArrayAt stK' (pts +
                     BitVec.ofNat 64 (80 * (kCr.toNat + 1))) (ptsVs.drop (kCr.toNat + 1)) ⋆ _) mK')
              have hcPreSl := sep_mono (P := AcbArrayAt stCr cands cPre)
                (P' := AcbSlotsAt cands kCr.toNat)
                (fun _ ha => hcPreL ▸ acbArrayAt_to_slots ha)
                (by framecalc using hPtsRe : (AcbArrayAt stCr cands cPre ⋆ _) mK')
              have hcAllSl := ai_repack_slots3 (p := cands) (k := kCr.toNat) (d := d) (by omega)
                (by framecalc using hcPreSl :
                  (AcbSlotsAt cands kCr.toNat ⋆
                   AcbSlot (cands + BitVec.ofNat 64 (80 * kCr.toNat)) ⋆
                   AcbSlotsAt (cands + BitVec.ofNat 64 (80 * (kCr.toNat + 1))) (d -
                     (kCr.toNat + 1)) ⋆ _) mK')
              fbranch hkFail hkOk
              · exact hJ48 0#64 mK' ⟨stK', Or.inl rfl, hwfK', hExt0K',
                  fun h => absurd h (by decide), fun _ => by framecalc using hcAllSl⟩
              · exact absurd rfl hkOk
        · exact hJ46 mCr ⟨fun h1 => absurd (h1.symm.trans haoCrZ) (by decide),
            stCr, hwfCr, hExt0Cr,
            fun h1 => absurd (h1.symm.trans haoCrZ) (by decide),
            fun _ => hAo0 haoCrZ⟩
      · have hkCrEq : kCr.toNat = d := by rw [hdBv] at hkCrGe; omega
        refine hJ46 mCr ⟨fun _ => hkCrEq, stCr, hwfCr, hExt0Cr, fun h1 => ?_, hAo0⟩
        obtain ⟨cPre, zPre, hcL, hzL, hkr, hm1⟩ := hAo1 h1
        rw [hkCrEq, Nat.sub_self] at hm1; simp only [AcbSlotsAt] at hm1
        exact ⟨cPre, zPre, by omega, by omega, hkr, by framecalc using hm1⟩
  · intro _ hJ; wp_unfold
    exact hJ 0#64 1#64 mCert ⟨stK, Nat.zero_le _, Or.inr rfl, hwfK, hExt0K,
      fun _ => ⟨[], [], rfl, rfl, fun _ hi => absurd hi (by simp), by
        simp only [AcbArrayAt]
        unfold AiMwSlots3; framecalc using hmCert⟩,
      fun h => absurd h (by decide)⟩

@[expose] def aiAberthUpdateExpr {rs : List Ty}
    (ctxPtr poolPtr pts w mw kI okJ ewp wpr : BitVec 64)
    (J38k : Cont [i64]) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 6, ()) } fun p_35 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_35.fst, Arg.imm 80,
      ()) } fun p_36 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_36.fst,
      ()) } fun p_37 =>
    Expr.call (as := [i64]) (bs := []) "acb_one" (Arg.var p_37.fst, ()) fun _p_38 =>
    Expr.group (sig := [[i64]]) (fun _Js_3 => Blocks.cons (fun p_39 =>
    Expr.group (sig := [[i64]]) (fun _Js_4 => Blocks.cons (fun p =>
    Expr.jump J38k (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_39.fst, Arg.imm 0, ()) } fun p_40 =>
    Expr.jnz (Arg.var p_40.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 6, ()) } fun p_41 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_41.fst, Arg.imm 80,
      ()) } fun p_42 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_42.fst,
      ()) } fun p_43 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero" (Arg.var poolPtr,
    Arg.var p_43.fst, ()) fun p_44 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_44.fst, Arg.imm 0, ()) } fun p_45 =>
    Expr.jnz (Arg.var p_45.fst) (Expr.group (sig := [[i64]]) (fun _Js_4 =>
    Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 7, ()) } fun p_46 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_46.fst, Arg.imm 80,
      ()) } fun p_47 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_47.fst,
      ()) } fun p_48 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_49 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_49.fst, Arg.imm 80,
      ()) } fun p_50 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_50.fst,
      ()) } fun p_51 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 6, ()) } fun p_52 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_52.fst, Arg.imm 80,
      ()) } fun p_53 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_53.fst,
      ()) } fun p_54 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_div" (Arg.var ctxPtr,
    Arg.var p_48.fst, Arg.var p_51.fst, Arg.var p_54.fst, Arg.var ewp, ()) fun p_55 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_55.fst, Arg.imm 0, ()) } fun p_56 =>
    Expr.jnz (Arg.var p_56.fst) (Expr.jump Js.fst (Arg.imm 0, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kI, Arg.imm 80,
      ()) } fun p_57 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p_57.fst,
      ()) } fun p_58 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kI, Arg.imm 80,
      ()) } fun p_59 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p_59.fst,
      ()) } fun p_60 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 7, ()) } fun p_61 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_61.fst, Arg.imm 80,
      ()) } fun p_62 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_62.fst,
      ()) } fun p_63 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_sub" (Arg.var ctxPtr,
    Arg.var p_58.fst, Arg.var p_60.fst, Arg.var p_63.fst, Arg.var wpr, ()) fun p_64 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_64.fst, Arg.imm 0, ()) } fun p_65 =>
    Expr.jnz (Arg.var p_65.fst) (Expr.jump Js.fst (Arg.imm 0, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kI, Arg.imm 80,
      ()) } fun p_66 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p_66.fst,
      ()) } fun p_67 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_67.fst, Arg.imm 24,
      ()) } fun p_68 =>
    Expr.call (as := [i64]) (bs := []) "mag_zero" (Arg.var p_68.fst, ()) fun _p_69 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kI, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pts, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 64,
      ()) } fun p =>
    Expr.call (as := [i64]) (bs := []) "mag_zero" (Arg.var p.fst, ()) fun _p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 7, Arg.imm 80,
      ()) } fun p_70 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_70.fst,
      ()) } fun p_71 =>
    Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag" (Arg.var poolPtr, Arg.var p.fst,
    Arg.var p_71.fst, ()) fun _p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 7, Arg.imm 80,
      ()) } fun p_72 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_72.fst,
      ()) } fun p_73 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_73.fst, Arg.imm 40,
      ()) } fun p_74 =>
    Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag" (Arg.var poolPtr, Arg.var p.fst,
    Arg.var p_74.fst, ()) fun _p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_75 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_75.fst, Arg.imm 16,
      ()) } fun p_76 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mw, Arg.var p_76.fst,
      ()) } fun p_77 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_78 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_78.fst, Arg.imm 16,
      ()) } fun p_79 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mw, Arg.var p_79.fst,
      ()) } fun p_80 =>
    Expr.call (as := [i64, i64, i64]) (bs := []) "mag_max" (Arg.var p.fst, Arg.var p_77.fst,
    Arg.var p_80.fst, ()) fun _p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mw, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64, i64]) (bs := []) "mag_max" (Arg.var mw, Arg.var mw,
    Arg.var p.fst, ()) fun _p =>
    Expr.jump Js.fst (Arg.var p_39.fst, ())))) (Expr.jump Js.fst (Arg.var p_39.fst, ())))
    (Expr.jump Js.fst (Arg.var p_39.fst, ()))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var okJ,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 7, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_39 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_39.fst, Arg.imm 80,
      ()) } fun p_40 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_40.fst,
      ()) } fun p_41 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_42 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_42.fst, Arg.imm 80,
      ()) } fun p_43 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_43.fst,
      ()) } fun p_44 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_mul" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_41.fst, Arg.var p_44.fst, Arg.var ewp, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 6, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 6, ()) } fun p_45 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_45.fst, Arg.imm 80,
      ()) } fun p_46 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_46.fst,
      ()) } fun p_47 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 7, ()) } fun p_48 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_48.fst, Arg.imm 80,
      ()) } fun p_49 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.var p_49.fst,
      ()) } fun p_50 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_sub" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_47.fst, Arg.var p_50.fst, Arg.var ewp, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0, ()))
    (Expr.jump Js.fst (Arg.var okJ, ())))) (Expr.jump Js.fst (Arg.var okJ, ()))

set_option maxHeartbeats 600000 in
theorem ai_aberth_update_wp {rs : List Ty} {Γ : Env}
    (hAcbCZ : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec)
    (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    (hAcbOne : Γ.Has "acb_one" acbOneFullSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    {ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw kI okJ ewp wpr : BitVec 64}
    {scrCap allocP d u1 u2 u3 u4 u5 : Nat} {st stJ' : PoolState} {P : FmpzPoly}
    {ptsVs : List AcbVal} {vw2 vw3' : AcbVal} {vmI : Option Rat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mAftJ : Mem 64}
    {Q : Post rs} {X : XPost} {J38k : Cont [i64]}
    (hcap : scrCap < 2 ^ 58) (hd64 : d ≤ 64) (hu5 : 0 + u1 + u2 + u3 + u4 + u5 ≤ scrCap)
    (hG : AiAllOkGeom scrPtr pts cands w aw mw d u1 u2 u3 u4 u5)
    (hptsLen : ptsVs.length = d) (hkINat : kI.toNat < d)
    (hkI80 : kI * 80 = BitVec.ofNat 64 (80 * kI.toNat))
    (hokJ01 : okJ = 0#64 ∨ okJ = 1#64) (hwfJ' : stJ'.Wf) (hExt0J' : st.Extends stJ')
    (hmAftJ : (ArbCtxPtrs ctxPtr poolPtr stJ' (scrPtr +
      BitVec.ofNat 64 (0 + u1 + u2 + u3 + u4 + u5))
      (scrCap - (0 + u1 + u2 + u3 + u4 + u5)) ⋆
      AcbArrayAt stJ' pts ptsVs ⋆ AcbSlotsAt cands d ⋆
      AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
      AcbAt stJ' (w + 160#64) vw2 ⋆
      (if okJ = 1#64 then AcbAt stJ' (w + 240#64) vw3' else AcbSlot (w + 240#64)) ⋆
      AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
      AcbSlot (w + 480#64) ⋆ AcbSlot (w + 560#64) ⋆
      region aw 200 ⋆ MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
      AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stJ' pSfPtr P allocP) dP ⋆ R) mAftJ)
    (hJ38k : ∀ okN mN,
      AiKLoopInv ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
        scrCap allocP d (0 + u1 + u2 + u3 + u4 + u5) st P dP R okN kI mN → J38k (okN, ()) mN) :
    wp Γ Q X (aiAberthUpdateExpr ctxPtr poolPtr pts w mw kI okJ ewp wpr J38k) mAftJ := by
  let uTot : Nat := 0 + u1 + u2 + u3 + u4 + u5
  let kLoopInv := AiKLoopInv ctxPtr poolPtr scrPtr boxesPtr pSfPtr pts cands w aw mw
    scrCap allocP d uTot st P dP R
  have hFailK : ∀ {stX : PoolState} {vmX : Option Rat} {ptsX : List AcbVal} {mX : Mem 64},
      stX.Wf → st.Extends stX → ptsX.length = d →
      (ArbCtxPtrs ctxPtr poolPtr stX (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
       AcbArrayAt stX pts ptsX ⋆ AcbSlotsAt cands d ⋆ AiWSlots8 w ⋆ region aw 200 ⋆
       MagAt mw vmX ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
       AcbSlotsAt boxesPtr d ⋆ WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX →
      kLoopInv 0#64 kI mX := fun {stX vmX ptsX mX} hwfX hExtX hplX hmX =>
    ai_fail_k (kI := kI) hcap hd64 hu5 hG hwfX hExtX hplX hmX
  have h80_2 : BitVec.signExtend 64 (2 : BitVec 32) * 80 = 160#64 := by decide
  have h80_3 : BitVec.signExtend 64 (3 : BitVec 32) * 80 = 240#64 := by decide
  have h80_6 : BitVec.signExtend 64 (6 : BitVec 32) * 80 = 480#64 := by decide
  have h80_7 : BitVec.signExtend 64 (7 : BitVec 32) * 80 = 560#64 := by decide
  have h16_1 : BitVec.signExtend 64 (1 : BitVec 32) * 16 = 16#64 := by decide
  have h16_2 : BitVec.signExtend 64 (2 : BitVec 32) * 16 = 32#64 := by decide
  unfold aiAberthUpdateExpr
  wp_unfold; rw [h80_6]
  refine wp_call_spec hAcbOne ?_; dsimp only [vals, Arg.val]
  refine ⟨stJ', _, hwfJ', by framecalc using hmAftJ, fun mO6 hmO6 => ?_⟩
  -- `J48(1)` after `if (ok != 0 && (acb_mul || acb_sub)) ok = 0`
  refine wp_join_vars1 (fun okM mM =>
    ∃ (stM : PoolState) (vw6 : AcbVal),
      (okM = 0#64 ∨ okM = 1#64) ∧ stM.Wf ∧ st.Extends stM ∧
      (ArbCtxPtrs ctxPtr poolPtr stM
        (scrPtr + BitVec.ofNat 64 uTot) (scrCap - uTot) ⋆
       AcbArrayAt stM pts ptsVs ⋆ AcbSlotsAt cands d ⋆
       AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆
       AcbAt stM (w + 160#64) vw2 ⋆ AcbSlot (w + 240#64) ⋆
       AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆
       (if okM = 1#64 then AcbAt stM (w + 480#64) vw6 else AcbSlot (w + 480#64)) ⋆
       AcbSlot (w + 560#64) ⋆ region aw 200 ⋆
       MagAt mw vmI ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
       AcbSlotsAt boxesPtr d ⋆
       WithDom (FmpzPolyAtCap stM pSfPtr P allocP) dP ⋆ R) mM) ?_ ?_
  · rintro _ okM mM ⟨stM, vw6, hokM01, hwfM, hExt0M, hmM⟩
    -- `J52(1)` after `if (ok != 0 && acb_contains_zero(w + 6) == 0)`
    refine wp_join_vars1 (fun okF mF => kLoopInv okF kI mF) ?_ ?_
    · rintro _ okF mF hInvF; exact hJ38k okF mF hInvF
    · intro _ hJ52
      fbranch hokMNz hokMZ
      · have hokM1 : okM = 1#64 := by
          rcases hokM01 with h0 | h1; exact absurd h0 hokMNz; exact h1
        simp only [hokM1, ↓reduceIte] at hmM
        wp_unfold; rw [h80_6]
        refine ai_contains_zero_call hAcbCZ hwfM
          (by framecalc using hmM) (fun cz6 _ => ?_)
        fbranch hcz6Z hcz6Nz
        · -- `J54(1)`: `if (acb_div || acb_sub) ok = 0 else mag_zero*2; arf_get_mag*2; mag_max*2`
          refine wp_join_vars1 (fun okF mF => kLoopInv okF kI mF) ?_ ?_
          · rintro _ okF mF hInvF; exact hJ52 okF mF hInvF
          · intro _ hJ54k
            wp_unfold; rw [h80_7, h80_2, h80_6]
            refine ai_acb_bin_disj_call hAcbDiv hwfM (by framecalc using hmM)
              (fun rcQ stQ vw7 mQ _ hwfQ hExtMQ => ⟨?_, ?_⟩)
            · rintro rfl hmQ
              have hExt0Q := PoolState.Extends.trans hExt0M hExtMQ
              have hmQ1 := sep_mono (P' := AcbArrayAt stQ pts ptsVs)
                (fun _ h => AcbArrayAt.mono hExtMQ h)
                (by framecalc using hmQ : (AcbArrayAt stM pts ptsVs ⋆ _) mQ)
              have hmQ2 := sep_mono (P' := WithDom (FmpzPolyAtCap stQ pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtMQ h)
                (by framecalc using hmQ1 : (WithDom (FmpzPolyAtCap stM pSfPtr P allocP) dP ⋆ _) mQ)
              have hw2S :=
                q_acbAt_to_slot_sep (by framecalc using hmQ2 : (AcbAt stQ (w + 160#64) vw2 ⋆ _) mQ)
              have hw6S :=
                q_acbAt_to_slot_sep (by framecalc using hw2S : (AcbAt stQ (w + 480#64) vw6 ⋆ _) mQ)
              fbranch hqZ hqNz
              · exact absurd hqZ (by decide)
              · rw [ai_acbArrayAt_split_eq (st := stQ) ptsVs pts kI.toNat (by omega)] at hw6S
                wp_unfold; rw [hkI80, h80_7]
                refine ai_acb_bin_inplaceL_call hAcbSub hwfQ (by framecalc using hw6S)
                  (fun rcS stS vNew mS' _ hwfS hExtQS => ⟨?_, ?_⟩)
                · rintro rfl hmS'
                  have hExt0S := PoolState.Extends.trans hExt0Q hExtQS
                  have hmS1 := sep_mono (P' := AcbArrayAt stS pts (ptsVs.take kI.toNat))
                    (fun _ h => AcbArrayAt.mono hExtQS h)
                    (by framecalc using hmS' : (AcbArrayAt stQ pts (ptsVs.take kI.toNat) ⋆ _) mS')
                  have hmS2 :=
                    sep_mono (P' := AcbArrayAt stS (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1)))
                      (ptsVs.drop (kI.toNat + 1)))
                    (fun _ h => AcbArrayAt.mono hExtQS h)
                    (by
                      framecalc using hmS1 : (AcbArrayAt stQ (pts +
                      BitVec.ofNat 64 (80 * (kI.toNat + 1)))
                      (ptsVs.drop (kI.toNat + 1)) ⋆ _) mS')
                  have hmS3 := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtQS h)
                    (by
                      framecalc using hmS2 : (WithDom (FmpzPolyAtCap stQ pSfPtr P allocP) dP ⋆
                      _) mS')
                  fbranch hsZ hsNz
                  · exact absurd hsZ (by decide)
                  · -- `mag_zero` x 2 on `pts[k]`, `arf_get_mag` x 2 on `w[7]`, `mag_max` x 2
                    obtain ⟨mvRe, mvIm, hmR2⟩ := ai_acbAt_split_rads
                      (by framecalc using hmS3 :
                        (AcbAt stS (pts + BitVec.ofNat 64 (80 * kI.toNat)) vNew ⋆ _) mS')
                    wp_unfold; rw [hkI80]
                    refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
                    refine ⟨_, by framecalc using hmR2, fun mZ1 hmZ1 => ?_⟩
                    wp_unfold; rw [hkI80]
                    refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
                    refine ⟨_, by framecalc using hmZ1, fun mZ2 hmZ2 => ?_⟩
                    obtain ⟨vPt', hmPt'⟩ := ai_acb_zero_rad_repack
                      (p := pts + BitVec.ofNat 64 (80 * kI.toNat))
                      (by framecalc using hmZ2 :
                        (ArfAt stS (pts + BitVec.ofNat 64 (80 * kI.toNat)) _ ⋆
                         MagAt (pts + BitVec.ofNat 64 (80 * kI.toNat) + 24#64) (some 0) ⋆
                         ArfAt stS (pts + BitVec.ofNat 64 (80 * kI.toNat) + 40#64) _ ⋆
                         MagAt (pts + BitVec.ofNat 64 (80 * kI.toNat) + 64#64) (some 0) ⋆ _) mZ2)
                    have hPtsNew :=
                      ai_repack_set_at (st := stS) (p := pts) (vs := ptsVs) (i := kI.toNat) (v :=
                      vPt') (by omega)
                      (by framecalc using hmPt' :
                        (AcbArrayAt stS pts (ptsVs.take kI.toNat) ⋆
                         AcbAt stS (pts + BitVec.ofNat 64 (80 * kI.toNat)) vPt' ⋆
                         AcbArrayAt stS (pts +
                           BitVec.ofNat 64 (80 * (kI.toNat + 1))) (ptsVs.drop (kI.toNat + 1)) ⋆
                           _) mZ2)
                    obtain ⟨mv7R, mv7I, hRd7R, hRd7I⟩ := ai_acbAt_to_arfReads
                      (by framecalc using hPtsNew : (AcbAt stS (w + 560#64) vw7 ⋆ _) mZ2)
                    wp_unfold; rw [h16_1, show (7 : BitVec 64) * 80 = 560#64 from by decide]
                    refine ai_arf_get_mag_call hArfGetMag hwfS hRd7R
                      (by framecalc using hPtsNew) (fun vm1 mG1 hmG1 => ?_)
                    obtain ⟨_, mv7I', _, hRd7I'⟩ := ai_acbAt_to_arfReads
                      (by framecalc using hmG1 : (AcbAt stS (w + 560#64) vw7 ⋆ _) mG1)
                    wp_unfold; rw [h16_2, show (7 : BitVec 64) * 80 = 560#64 from by decide]
                    refine ai_arf_get_mag_call hArfGetMag hwfS hRd7I'
                      (by framecalc using hmG1) (fun vm2 mG2 hmG2 => ?_)
                    wp_unfold; rw [h16_1, h16_2]
                    refine ai_mag_max_inplace_call hMagMax (by framecalc using hmG2)
                      (fun vm12 mMx1 hmMx1 => ?_)
                    wp_unfold; rw [h16_1]
                    refine ai_mag_max_inplace_call hMagMax (by framecalc using hmMx1)
                      (fun vm0' mMx2 hmMx2 => ?_)
                    have hw7S :=
                      q_acbAt_to_slot_sep (by
                      framecalc using hmMx2 : (AcbAt stS (w + 560#64) vw7 ⋆ _) mMx2)
                    have hm1S :=
                      sep_mono (P := MagAt (mw + 16#64) vm12) (P' := MagSlot (mw + 16#64))
                      (fun _ h => ai_magAt_to_slot h)
                      (by framecalc using hw7S : (MagAt (mw + 16#64) vm12 ⋆ _) mMx2)
                    have hm2S := sep_mono (P := MagAt (mw + 32#64) vm2) (P' := MagSlot (mw + 32#64))
                      (fun _ h => ai_magAt_to_slot h)
                      (by framecalc using hm1S : (MagAt (mw + 32#64) vm2 ⋆ _) mMx2)
                    exact hJ54k okM mMx2 ⟨stS, vm0', hokM01, hwfS, hExt0S,
                      fun _ => ⟨ptsVs.set kI.toNat vPt', by simp [hptsLen],
                        by unfold AiWSlots8; framecalc using hm2S⟩,
                      fun h0 => absurd h0 hokMNz⟩
                · rintro rfl hmS'
                  have hExt0S := PoolState.Extends.trans hExt0Q hExtQS
                  have hmS3 := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtQS h)
                    (by
                      framecalc using hmS' : (WithDom (FmpzPolyAtCap stQ pSfPtr P allocP) dP ⋆
                      _) mS')
                  have hw7S :=
                    q_acbAt_to_slot_sep (by
                    framecalc using hmS3 : (AcbAt stS (w + 560#64) vw7 ⋆ _) mS')
                  have hmwS := sep_mono (P := MagAt mw vmI) (P' := MagSlot mw)
                    (fun _ h => ai_magAt_to_slot h)
                    (by framecalc using hw7S : (MagAt mw vmI ⋆ _) mS')
                  have hpPre := sep_mono (P := AcbArrayAt stQ pts (ptsVs.take kI.toNat))
                    (P' := AcbSlotsAt pts kI.toNat)
                    (fun _ ha => by
                      have := acbArrayAt_to_slots ha; rw [List.length_take, Nat.min_eq_left (by
                      omega)] at this; exact this)
                    (by framecalc using hmwS : (AcbArrayAt stQ pts (ptsVs.take kI.toNat) ⋆ _) mS')
                  have hpPost :=
                    sep_mono (P :=
                    AcbArrayAt stQ (pts +
                    BitVec.ofNat 64 (80 * (kI.toNat + 1))) (ptsVs.drop (kI.toNat + 1)))
                    (P' :=
                      AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1))) (d - (kI.toNat + 1)))
                    (fun _ ha => by
                      have := acbArrayAt_to_slots ha; rw [List.length_drop,
                      hptsLen] at this; exact this)
                    (by
                      framecalc using hpPre : (AcbArrayAt stQ (pts +
                      BitVec.ofNat 64 (80 * (kI.toNat + 1))) (ptsVs.drop (kI.toNat + 1)) ⋆ _) mS')
                  have hpAll := ai_repack_slots3 (p := pts) (k := kI.toNat) (d := d) (by omega)
                    (by framecalc using hpPost :
                      (AcbSlotsAt pts kI.toNat ⋆
                       AcbSlot (pts + BitVec.ofNat 64 (80 * kI.toNat)) ⋆
                       AcbSlotsAt (pts + BitVec.ofNat 64 (80 * (kI.toNat + 1))) (d -
                         (kI.toNat + 1)) ⋆ _) mS')
                  have hwR := ai_acbSlots8_to_region640 (by framecalc using hpAll :
                    (AcbSlot w ⋆ AcbSlot (w + 80#64) ⋆ AcbSlot (w + 160#64) ⋆ AcbSlot (w + 240#64) ⋆
                     AcbSlot (w + 320#64) ⋆ AcbSlot (w + 400#64) ⋆ AcbSlot (w + 480#64) ⋆
                     AcbSlot (w + 560#64) ⋆ _) mS')
                  have hmwR := ai_magSlots3_to_region48 (by framecalc using hwR :
                    (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆ _) mS')
                  have hReg := ai_collapse_all hcap hd64 hu5 hG (by framecalc using hmwR :
                    (AcbSlotsAt pts d ⋆ AcbSlotsAt cands d ⋆ region w 640 ⋆
                     region aw 200 ⋆ region mw 48 ⋆ _) mS')
                  fbranch hsZ hsNz
                  · exact hJ54k 0#64 mS' ⟨stS, vmI, Or.inl rfl, hwfS, hExt0S,
                      fun h => absurd h (by decide), fun _ => by framecalc using hReg⟩
                  · exact absurd rfl hsNz
            · rintro rfl hmQ
              have hExt0Q := PoolState.Extends.trans hExt0M hExtMQ
              have hmQ1 := sep_mono (P' := AcbArrayAt stQ pts ptsVs)
                (fun _ h => AcbArrayAt.mono hExtMQ h)
                (by framecalc using hmQ : (AcbArrayAt stM pts ptsVs ⋆ _) mQ)
              have hmQ2 := sep_mono (P' := WithDom (FmpzPolyAtCap stQ pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtMQ h)
                (by framecalc using hmQ1 : (WithDom (FmpzPolyAtCap stM pSfPtr P allocP) dP ⋆ _) mQ)
              have hw2S :=
                q_acbAt_to_slot_sep (by framecalc using hmQ2 : (AcbAt stQ (w + 160#64) vw2 ⋆ _) mQ)
              have hw6S :=
                q_acbAt_to_slot_sep (by framecalc using hw2S : (AcbAt stQ (w + 480#64) vw6 ⋆ _) mQ)
              fbranch hqZ hqNz
              · exact hJ54k 0#64 mQ (hFailK hwfQ hExt0Q hptsLen (by
                  unfold AiWSlots8; framecalc using hw6S))
              · exact absurd rfl hqNz
        · have hw2S :=
            q_acbAt_to_slot_sep (by framecalc using hmM : (AcbAt stM (w + 160#64) vw2 ⋆ _) mM)
          have hw6S :=
            q_acbAt_to_slot_sep (by framecalc using hw2S : (AcbAt stM (w + 480#64) vw6 ⋆ _) mM)
          exact hJ52 okM mM ⟨stM, vmI, hokM01, hwfM, hExt0M,
            fun _ => ⟨ptsVs, hptsLen, by unfold AiWSlots8; framecalc using hw6S⟩,
            fun h0 => absurd h0 hokMNz⟩
      · rw [hokMZ] at hmM; simp only [show (0 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmM
        have hw2S :=
          q_acbAt_to_slot_sep (by framecalc using hmM : (AcbAt stM (w + 160#64) vw2 ⋆ _) mM)
        exact hJ52 okM mM (by
          rw [hokMZ]; exact hFailK hwfM hExt0M hptsLen (by unfold AiWSlots8; framecalc using hw2S))
  · -- Body of `if (ok != 0 && (acb_mul || acb_sub))`
    intro _ hJ48m
    fbranch hokJNz hokJZ
    · have hokJ1 : okJ = 1#64 := by
        rcases hokJ01 with h0 | h1; exact absurd h0 hokJNz; exact h1
      simp only [hokJ1, ↓reduceIte] at hmO6
      wp_unfold; rw [h80_7, h80_2, h80_3]
      refine ai_acb_bin_disj_call hAcbMul hwfJ' (by framecalc using hmO6)
        (fun rcM stM vw7 mM _ hwfM hExtJM => ⟨?_, ?_⟩)
      · rintro rfl hmM
        have hExt0M := PoolState.Extends.trans hExt0J' hExtJM
        have hmM1 := sep_mono (P' := AcbArrayAt stM pts ptsVs)
          (fun _ h => AcbArrayAt.mono hExtJM h)
          (by framecalc using hmM : (AcbArrayAt stJ' pts ptsVs ⋆ _) mM)
        have hmM2 := sep_mono (P' := WithDom (FmpzPolyAtCap stM pSfPtr P allocP) dP)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtJM h)
          (by framecalc using hmM1 : (WithDom (FmpzPolyAtCap stJ' pSfPtr P allocP) dP ⋆ _) mM)
        have hmM3 :=
          sep_mono (P' := AcbAt stM (w + 480#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)))
          (fun _ h => q_acbAt_mono hExtJM h)
          (by
            framecalc using hmM2 : (AcbAt stJ' (w + 480#64) (.ball (RatBall.point 1),
            .ball (RatBall.point 0)) ⋆ _) mM)
        have hw3S :=
          q_acbAt_to_slot_sep (by framecalc using hmM3 : (AcbAt stM (w + 240#64) vw3' ⋆ _) mM)
        fbranch hmZ hmNz
        · exact absurd hmZ (by decide)
        · wp_unfold; rw [h80_6, h80_7]
          refine ai_acb_bin_inplaceL_call hAcbSub hwfM (by framecalc using hw3S)
            (fun rcS stS vw6 mS' _ hwfS hExtMS => ⟨?_, ?_⟩)
          · rintro rfl hmS'
            have hExt0S := PoolState.Extends.trans hExt0M hExtMS
            have hmS1 := sep_mono (P' := AcbArrayAt stS pts ptsVs)
              (fun _ h => AcbArrayAt.mono hExtMS h)
              (by framecalc using hmS' : (AcbArrayAt stM pts ptsVs ⋆ _) mS')
            have hmS2 := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtMS h)
              (by framecalc using hmS1 : (WithDom (FmpzPolyAtCap stM pSfPtr P allocP) dP ⋆ _) mS')
            have hmS3 := sep_mono (P' := AcbAt stS (w + 160#64) vw2)
              (fun _ h => q_acbAt_mono hExtMS h)
              (by framecalc using hmS2 : (AcbAt stM (w + 160#64) vw2 ⋆ _) mS')
            have hw7S :=
              q_acbAt_to_slot_sep (by framecalc using hmS3 : (AcbAt stS (w + 560#64) vw7 ⋆ _) mS')
            fbranch hsZ hsNz
            · exact absurd hsZ (by decide)
            · exact hJ48m okJ mS' ⟨stS, vw6, hokJ01, hwfS, hExt0S,
                by simp only [hokJ1, ↓reduceIte]; framecalc using hw7S⟩
          · rintro rfl hmS'
            have hExt0S := PoolState.Extends.trans hExt0M hExtMS
            have hmS1 := sep_mono (P' := AcbArrayAt stS pts ptsVs)
              (fun _ h => AcbArrayAt.mono hExtMS h)
              (by framecalc using hmS' : (AcbArrayAt stM pts ptsVs ⋆ _) mS')
            have hmS2 := sep_mono (P' := WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP)
              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtMS h)
              (by framecalc using hmS1 : (WithDom (FmpzPolyAtCap stM pSfPtr P allocP) dP ⋆ _) mS')
            have hmS3 := sep_mono (P' := AcbAt stS (w + 160#64) vw2)
              (fun _ h => q_acbAt_mono hExtMS h)
              (by framecalc using hmS2 : (AcbAt stM (w + 160#64) vw2 ⋆ _) mS')
            have hw7S :=
              q_acbAt_to_slot_sep (by framecalc using hmS3 : (AcbAt stS (w + 560#64) vw7 ⋆ _) mS')
            fbranch hsZ hsNz
            · exact hJ48m 0#64 mS' ⟨stS, (.indet, .indet), Or.inl rfl, hwfS, hExt0S,
                by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                   framecalc using hw7S⟩
            · exact absurd rfl hsNz
      · rintro rfl hmM
        have hExt0M := PoolState.Extends.trans hExt0J' hExtJM
        have hmM1 := sep_mono (P' := AcbArrayAt stM pts ptsVs)
          (fun _ h => AcbArrayAt.mono hExtJM h)
          (by framecalc using hmM : (AcbArrayAt stJ' pts ptsVs ⋆ _) mM)
        have hmM2 := sep_mono (P' := WithDom (FmpzPolyAtCap stM pSfPtr P allocP) dP)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtJM h)
          (by framecalc using hmM1 : (WithDom (FmpzPolyAtCap stJ' pSfPtr P allocP) dP ⋆ _) mM)
        have hw6S :=
          q_acbAt_to_slot_sep (by
          framecalc using hmM2 : (AcbAt stJ' (w + 480#64) (.ball (RatBall.point 1),
          .ball (RatBall.point 0)) ⋆ _) mM)
        have hw3S :=
          q_acbAt_to_slot_sep (by framecalc using hw6S : (AcbAt stM (w + 240#64) vw3' ⋆ _) mM)
        fbranch hmZ hmNz
        · exact hJ48m 0#64 mM ⟨stM, (.indet, .indet), Or.inl rfl, hwfM, hExt0M,
            by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
               framecalc using hw3S⟩
        · exact absurd rfl hmNz
    · rw [hokJZ] at hmO6; simp only [show (0 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmO6
      have hw6S :=
        q_acbAt_to_slot_sep (by
        framecalc using hmO6 : (AcbAt stJ' (w + 480#64) (.ball (RatBall.point 1),
        .ball (RatBall.point 0)) ⋆ _) mO6)
      exact hJ48m okJ mO6 ⟨stJ', (.indet, .indet), hokJ01, hwfJ', hExt0J',
        by rw [hokJZ]; simp only [show (0 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
           framecalc using hw6S⟩

end

end LeanQbe.T.Examples.Flint.Proofs
