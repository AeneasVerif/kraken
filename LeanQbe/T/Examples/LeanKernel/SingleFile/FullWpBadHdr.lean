/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Reusable Region-Carving Helpers, Layer-1 Capabilities, & Malformed-Header End-to-End WP
(`SingleFile/FullWpBadHdr`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` imports, `XPost := False`,
`set_option framecalc.check true`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

1. **Reusable Spatial Carving & Non-OOM Helpers:**
   - `region_to_lkRtSlot` (`region rt 1600 → lkRtSlot rt`)
   - `region_to_sfArenaBuf` / `sfArenaBufMem_to_region` (`88` B `LkSfArenaBuf`)
   - `region_to_sfCursorTables` / `sfCursorTablesMem_to_region` (`80` B `LkSfCursor +
   LkSfDecTables`)
   - `bytes_u32_cells_at` (extracts 4 consecutive `cell i8`s from `bytes base bs` at offset `off`
     matching exact LE assembly `BitVec.ofNat 32 (sfReadU32LE bs off)`)
   - `sfArenaSlab_calcNumPages_ge` (`calcNumPages (slabPtr + 1600#64) (sfSlabLen - 1600) ≥ 62`).
2. **Layer-1 Capabilities in `sfCanonΓL1 lkSfRtLiveMod ro`** (automatically transferred to Arm64
   `sfCanonΓL1 lkSfRtLiveSwarMod ro` via `foldFnEnv_rtLive_le_swar`!):
   - `c0_mheap_{init,add_region,malloc,free}`
   - `lk_rt_{init,add_region,destroy}`
   - `lk_sf_cur_u8`, `lk_sf_cur_u32`
   - `lk_sf_decode_file` (short/null and bad-header fast rejection).
3. **End-to-End Malformed-Header `lk_sf_check_arena_native` WP**
   (`lk_sf_check_arena_native_badHdr_wp`): proves for **BOTH** X64 (`lkSfRtLiveMod`) & Arm64
   (`lkSfRtLiveSwarMod`), **BOTH** Plain (`modeV = false`) & Mode-V (`modeV = true`), and **EVERY**
   malformed `LKSF` stream (`sfIsBadLksfHeader bs = true`, infinitely many streams!):
   - Universal across ALL conforming call sites (`ArenaNoWrap`): `rets.1 ≠ 0#64`!
   - Non-null call sites (`slabPtr ≠ 0#64`): exact `rets.1 = 13#64` (NEVER OOMs on `sfSlabLen =
   262144`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpBadHdr leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓplain sfCanonΓ

/-! ## 1. Reusable Spatial Carving, LE Byte Decoding, & Slab Page-Count Lemmas -/

/-- Split `region a (m + n)` into `region a m ⋆ region (a + m) n`. -/
theorem sf_region_split {a : BitVec 64} {n₁ n₂ : Nat} (hfit : n₁ + n₂ ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a (n₁ + n₂) ⋆ R) m) :
    (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m := by
  have heq : region a (n₁ + n₂) = (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂) :=
    region_split hfit
  rw [heq] at hm; framecalc using hm

/-- Merge `region a n₁ ⋆ region (a + n₁) n₂` back into `region a (n₁ + n₂)`. -/
theorem sf_region_merge {a : BitVec 64} {n₁ n₂ : Nat} (hfit : n₁ + n₂ ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂ ⋆ R) m) :
    (region a (n₁ + n₂) ⋆ R) m := by
  have heq : region a (n₁ + n₂) = (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂) :=
    region_split hfit
  rw [heq]; framecalc using hm

/-- Split an `array64 a ws` into `array64 a (ws.take k) ⋆ array64 (a + 8*k) (ws.drop k)`. -/
private theorem array64_split_aux :
    ∀ {ws : List (BitVec 64)} (k : Nat) (a : BitVec 64), k ≤ ws.length →
      array64 a ws = (array64 a (ws.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (ws.drop k))
  | _, 0, a, _ => by
    simp only [List.take_zero, List.drop_zero, Nat.mul_zero, BitVec.add_zero, array64, emp_sep]
  | [], k + 1, _, hk => by cases hk
  | w :: ws, k + 1, a, hk => by
    have ih := array64_split_aux (ws := ws) k (a + 8) (by simp at hk; omega)
    have ha : a + 8 + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add]; congr 2; omega
    rw [ha] at ih
    simp only [List.take_succ_cons, List.drop_succ_cons, array64]
    rw [ih, sep_assoc]

/-- Carve a raw 1600-byte `region rt 1600` into `lkRtSlot rt` (used by `lk_rt_init`). -/
theorem region_to_lkRtSlot {rt : BitVec 64} {m : Mem 64} (h : region rt 1600 m) :
    lkRtSlot rt m := by
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 200 (by decide) h
  have h1 := array64_split_aux (ws := ws) 2 rt (by omega)
  rw [h1] at harr
  have hd2 : (ws.drop 2).length = 198 := by simp [hlen]
  have hd66 : (ws.drop 66).length = 134 := by simp [hlen]
  have hd130 : (ws.drop 130).length = 70 := by simp [hlen]
  have hd194 : (ws.drop 194).length = 6 := by simp [hlen]
  have h2' := array64_split_aux (ws := ws.drop 2) 64 (rt + 16#64) (by omega)
  have h3' := array64_split_aux (ws := ws.drop 66) 64 (rt + 528#64) (by omega)
  have h4' := array64_split_aux (ws := ws.drop 130) 64 (rt + 1040#64) (by omega)
  simp only [List.drop_drop] at h2' h3' h4'
  have ha16 : rt + 16#64 + BitVec.ofNat 64 (8 * 64) = rt + 528#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha528 : rt + 528#64 + BitVec.ofNat 64 (8 * 64) = rt + 1040#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha1040 : rt + 1040#64 + BitVec.ofNat 64 (8 * 64) = rt + 1552#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha16] at h2'; rw [ha528] at h3'; rw [ha1040] at h4'
  change (array64 rt (ws.take 2) ⋆ array64 (rt + 16#64) (ws.drop 2)) m at harr
  rw [h2', h3', h4'] at harr
  have htk2 : (ws.take 2).length = 2 := by simp [hlen]
  rcases hq0 : ws.take 2 with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp [hq0] at htk2
  rw [hq0] at harr
  rcases hq1 : ws.drop 194 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp [hq1] at hd194
  rw [hq1] at harr
  dsimp only [array64] at harr
  have hw_addrs :
      rt + 1552#64 + 8 = rt + 1560#64 ∧
      rt + 1552#64 + 8 + 8 = rt + 1568#64 ∧
      rt + 1552#64 + 8 + 8 + 8 = rt + 1576#64 ∧
      rt + 1552#64 + 8 + 8 + 8 + 8 = rt + 1584#64 ∧
      rt + 1552#64 + 8 + 8 + 8 + 8 + 8 = rt + 1592#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [BitVec.add_assoc]; rfl)
  rw [hw_addrs.2.2.2.2, hw_addrs.2.2.2.1, hw_addrs.2.2.1, hw_addrs.2.1, hw_addrs.1] at harr
  refine ⟨w0, w1, w2, w3, w4, w5, ?_⟩
  have hre : ((cell64 rt a0 ⋆ cell64 (rt + 8#64) a1 ⋆
      array64 (rt + 16#64) ((ws.drop 2).take 64) ⋆
      array64 (rt + 528#64) ((ws.drop 66).take 64) ⋆
      array64 (rt + 1040#64) ((ws.drop 130).take 64)) ⋆
      (cell64 (rt + 1552#64) w0 ⋆ cell64 (rt + 1560#64) w1 ⋆ cell64 (rt + 1568#64) w2 ⋆
       cell64 (rt + 1576#64) w3 ⋆ cell64 (rt + 1584#64) w4 ⋆ cell64 (rt + 1592#64) w5)) m := by
    change (cell64 rt a0 ⋆ (cell64 (rt + 8#64) a1 ⋆ emp) ⋆ _) m at harr
    framecalc using harr
  rcases sep_iff.mp hre with ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hmh : (mheapSlot rt ⋆ (cell64 (rt + 1552#64) w0 ⋆ cell64 (rt + 1560#64) w1 ⋆
      cell64 (rt + 1568#64) w2 ⋆ cell64 (rt + 1576#64) w3 ⋆ cell64 (rt + 1584#64) w4 ⋆
      cell64 (rt + 1592#64) w5)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      ⟨a0, a1, (ws.drop 2).take 64, (ws.drop 66).take 64, (ws.drop 130).take 64,
        by simp [hlen, mheapMaxRegions], by simp [hlen, mheapMaxRegions],
        by simp [hlen, mheapMaxRegions], hm1⟩, hm2⟩
  framecalc using hmh

/-- Carve `region p 8` into two `cell i32` cells (`p` and `p + 4`). -/
theorem region8_to_two_cell32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) :
    ∃ (e0 e1 : BitVec 32), (cell (t := i32) p e0 ⋆ cell (t := i32) (p + 4#64) e1 ⋆ R) m := by
  have hs := sf_region_split (n₁ := 4) (n₂ := 4) (by decide) hm
  have h1 : (region p 4 ⋆ (region (p + 4#64) 4 ⋆ R)) m := by framecalc using hs
  rcases sep_iff.mp h1 with ⟨m1, m2, hu1, hd1, hr1, hm2⟩
  obtain ⟨e0, hc0⟩ := region_to_cell_bits (b := 4) hr1
  rcases sep_iff.mp hm2 with ⟨m2a, m2b, hu2, hd2, hr2, hR⟩
  obtain ⟨e1, hc1⟩ := region_to_cell_bits (b := 4) hr2
  have hres : (cell (t := i32) p e0 ⋆ (cell (t := i32) (p + 4#64) e1 ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu1, hd1, hc0, sep_iff.mpr ⟨m2a, m2b, hu2, hd2, hc1, hR⟩⟩
  exact ⟨e0, e1, by framecalc using hres⟩

/-- Reassemble two `cell i32` cells (`p` and `p + 4`) back into `region p 8`. -/
theorem two_cell32_to_region8 {p : BitVec 64} {e0 e1 : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) p e0 ⋆ cell (t := i32) (p + 4#64) e1 ⋆ R) m) :
    (region p 8 ⋆ R) m := by
  have h1 : (cell (t := i32) p e0 ⋆ (cell (t := i32) (p + 4#64) e1 ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu1, hd1, hc0, hm2⟩
  rcases sep_iff.mp hm2 with ⟨m2a, m2b, hu2, hd2, hc1, hR⟩
  have hreg : (region p 4 ⋆ region (p + 4#64) 4 ⋆ R) m := by
    have htmp : (region p 4 ⋆ (region (p + 4#64) 4 ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu1, hd1, cell_to_region hc0,
        sep_iff.mpr ⟨m2a, m2b, hu2, hd2, cell_to_region hc1, hR⟩⟩
    framecalc using htmp
  exact sf_region_merge (n₁ := 4) (n₂ := 4) (by decide) hreg

/-- Carve `region ab 88` into `sfArenaBufMem ab ...` (`10` u64 + `2` u32). -/
theorem region_to_sfArenaBuf {ab : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region ab 88 ⋆ R) m) :
    ∃ (a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64) (e0 e1 : BitVec 32),
      (sfArenaBufMem ab a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 e0 e1 ⋆ R) m := by
  have hsp := sf_region_split (n₁ := 80) (n₂ := 8) (by decide) hm
  have h1 : (region ab 80 ⋆ (region (ab + 80#64) 8 ⋆ R)) m := by framecalc using hsp
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, hr1, hm2⟩
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 10 (by decide) hr1
  rcases hws : ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ |
    ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hws] at hlen
  rw [hws] at harr
  dsimp only [array64] at harr
  have hm' : (region (ab + 80#64) 8 ⋆ (cell64 ab a0 ⋆ cell64 (ab + 8#64) a1 ⋆
      cell64 (ab + 16#64) b0 ⋆ cell64 (ab + 16#64 + 8#64) b1 ⋆
      cell64 (ab + 16#64 + 16#64) b2 ⋆ cell64 (ab + 16#64 + 24#64) b3 ⋆
      cell64 (ab + 16#64 + 32#64) b4 ⋆ cell64 (ab + 16#64 + 40#64) b5 ⋆
      cell64 (ab + 16#64 + 48#64) b6 ⋆ cell64 (ab + 16#64 + 56#64) b7 ⋆ R)) m := by
    have hnorm : (cell64 ab a0 ⋆ cell64 (ab + 8#64) a1 ⋆
        cell64 (ab + 16#64) b0 ⋆ cell64 (ab + 16#64 + 8#64) b1 ⋆
        cell64 (ab + 16#64 + 16#64) b2 ⋆ cell64 (ab + 16#64 + 24#64) b3 ⋆
        cell64 (ab + 16#64 + 32#64) b4 ⋆ cell64 (ab + 16#64 + 40#64) b5 ⋆
        cell64 (ab + 16#64 + 48#64) b6 ⋆ cell64 (ab + 16#64 + 56#64) b7) m1 := by
      simp only [BitVec.add_assoc] at harr ⊢; framecalc using harr
    have htmp := sep_iff.mpr ⟨m1, m2, hu, hd, hnorm, hm2⟩
    framecalc using htmp
  obtain ⟨e0, e1, hcells⟩ := region8_to_two_cell32 hm'
  refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, ?_⟩
  unfold sfArenaBufMem sfModeVSpecMem
  have ha64 : ab + 16#64 + 64#64 = ab + 80#64 := by rw [BitVec.add_assoc]; rfl
  have ha68 : ab + 16#64 + 68#64 = ab + 80#64 + 4#64 := by
    simp only [BitVec.add_assoc]; rfl
  rw [ha64, ha68]; framecalc using hcells

/-- Reassemble `sfArenaBufMem ab ...` back into `region ab 88`. -/
theorem sfArenaBufMem_to_region {ab a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64} {e0 e1 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (sfArenaBufMem ab a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 e0 e1 ⋆ R) m) :
    (region ab 88 ⋆ R) m := by
  unfold sfArenaBufMem sfModeVSpecMem at hm
  have ha64 : ab + 16#64 + 64#64 = ab + 80#64 := by rw [BitVec.add_assoc]; rfl
  have ha68 : ab + 16#64 + 68#64 = ab + 80#64 + 4#64 := by simp only [BitVec.add_assoc]; rfl
  rw [ha64, ha68] at hm
  have h8 := two_cell32_to_region8 (p := ab + 80#64) (m := m) (by framecalc using hm)
  have h10 : ∀ (p : BitVec 64) (v : BitVec 64) {Q : Mem 64 → Prop} {m' : Mem 64},
      (cell64 p v ⋆ Q) m' → (region p 8 ⋆ Q) m' := fun p v _ _ h => by
    rcases sep_iff.mp h with ⟨m1, m2, hu, hd, hc, hq⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, cell_to_region hc, hq⟩
  have hr : (region ab 8 ⋆ region (ab + 8#64) 8 ⋆ region (ab + 16#64) 8 ⋆
      region (ab + 24#64) 8 ⋆ region (ab + 32#64) 8 ⋆ region (ab + 40#64) 8 ⋆
      region (ab + 48#64) 8 ⋆ region (ab + 56#64) 8 ⋆ region (ab + 64#64) 8 ⋆
      region (ab + 72#64) 8 ⋆ region (ab + 80#64) 8 ⋆ R) m := by
    have hnorm : (cell64 ab a0 ⋆ cell64 (ab + 8#64) a1 ⋆ cell64 (ab + 16#64) b0 ⋆
        cell64 (ab + 24#64) b1 ⋆ cell64 (ab + 32#64) b2 ⋆ cell64 (ab + 40#64) b3 ⋆
        cell64 (ab + 48#64) b4 ⋆ cell64 (ab + 56#64) b5 ⋆ cell64 (ab + 64#64) b6 ⋆
        cell64 (ab + 72#64) b7 ⋆ region (ab + 80#64) 8 ⋆ R) m := by
      simp only [BitVec.add_assoc] at h8 ⊢; framecalc using h8
    have h0 := h10 ab a0 (m' := m) (by framecalc using hnorm)
    have h1 := h10 (ab + 8#64) a1 (m' := m) (by framecalc using h0)
    have h2 := h10 (ab + 16#64) b0 (m' := m) (by framecalc using h1)
    have h3 := h10 (ab + 24#64) b1 (m' := m) (by framecalc using h2)
    have h4 := h10 (ab + 32#64) b2 (m' := m) (by framecalc using h3)
    have h5 := h10 (ab + 40#64) b3 (m' := m) (by framecalc using h4)
    have h6 := h10 (ab + 48#64) b4 (m' := m) (by framecalc using h5)
    have h7 := h10 (ab + 56#64) b5 (m' := m) (by framecalc using h6)
    have h8' := h10 (ab + 64#64) b6 (m' := m) (by framecalc using h7)
    have h9 := h10 (ab + 72#64) b7 (m' := m) (by framecalc using h8')
    framecalc using h9
  have m1 := sf_region_merge (a := ab) (n₁ := 8) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using hr)
  have m2 := sf_region_merge (a := ab) (n₁ := 16) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m1)
  have m3 := sf_region_merge (a := ab) (n₁ := 24) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m2)
  have m4 := sf_region_merge (a := ab) (n₁ := 32) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m3)
  have m5 := sf_region_merge (a := ab) (n₁ := 40) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m4)
  have m6 := sf_region_merge (a := ab) (n₁ := 48) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m5)
  have m7 := sf_region_merge (a := ab) (n₁ := 56) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m6)
  have m8 := sf_region_merge (a := ab) (n₁ := 64) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m7)
  have m9 := sf_region_merge (a := ab) (n₁ := 72) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m8)
  exact sf_region_merge (a := ab) (n₁ := 80) (n₂ := 8) (by decide) (m := m) (by framecalc using m9)

/-- Carve `region st 80` into `sfCursorMem st ... ⋆ lkSfDecTablesMem (st + 32#64) ...`. -/
theorem region_to_sfCursorTables {st : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region st 80 ⋆ R) m) :
    ∃ (c0 c1 c2 : BitVec 64) (c3 c4 : BitVec 32) (t0 t1 t2 t3 t4 t5 : BitVec 64),
      (sfCursorMem st c0 c1 c2 c3 c4 ⋆
       lkSfDecTablesMem (st + 32#64) t0 t1 t2 t3 t4 t5 ⋆ R) m := by
  have hsp1 := sf_region_split (n₁ := 24) (n₂ := 56) (by decide) hm
  have hsp2 := sf_region_split (a := st + 24#64) (n₁ := 8) (n₂ := 48) (by decide) (m := m)
    (by framecalc using hsp1)
  have ha32 : st + 24#64 + 8#64 = st + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha32] at hsp2
  obtain ⟨c3, c4,
    hm32⟩ := region8_to_two_cell32 (p := st + 24#64) (m := m) (by framecalc using hsp2)
  have hA : (region st 24 ⋆ (region (st + 32#64) 48 ⋆
      (cell (t := i32) (st + 24#64) c3 ⋆ cell (t := i32) (st + 24#64 + 4#64) c4 ⋆ R))) m := by
    framecalc using hm32
  rcases sep_iff.mp hA with ⟨m1, m2, hu1, hd1, hr1, hm2⟩
  obtain ⟨ws1, hl1, ha1⟩ := region_to_array64 3 (by decide) hr1
  rcases hws1 : ws1 with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩ <;> simp [hws1] at hl1
  rw [hws1] at ha1
  dsimp only [array64] at ha1
  rcases sep_iff.mp hm2 with ⟨m2a, m2b, hu2, hd2, hr2, hm2b⟩
  obtain ⟨ws2, hl2, ha2⟩ := region_to_array64 6 (by decide) hr2
  rcases hws2 : ws2 with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp [hws2] at hl2
  rw [hws2] at ha2
  dsimp only [array64] at ha2
  refine ⟨c0, c1, c2, c3, c4, t0, t1, t2, t3, t4, t5, ?_⟩
  have hcomb := sep_iff.mpr ⟨m1, m2, hu1, hd1, ha1, sep_iff.mpr ⟨m2a, m2b, hu2, hd2, ha2, hm2b⟩⟩
  unfold sfCursorMem lkSfDecTablesMem
  simp only [BitVec.add_assoc] at hcomb ⊢
  framecalc using hcomb

/-- Reassemble `sfCursorMem st ... ⋆ lkSfDecTablesMem (st + 32#64) ...` back into `region st 80`.
-/
theorem sfCursorTablesMem_to_region {st c0 c1 c2 t0 t1 t2 t3 t4 t5 : BitVec 64}
    {c3 c4 : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (sfCursorMem st c0 c1 c2 c3 c4 ⋆
      lkSfDecTablesMem (st + 32#64) t0 t1 t2 t3 t4 t5 ⋆ R) m) :
    (region st 80 ⋆ R) m := by
  unfold sfCursorMem lkSfDecTablesMem at hm
  have ha28 : st + 28#64 = st + 24#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha28] at hm
  have h8 := two_cell32_to_region8 (p := st + 24#64) (m := m) (by framecalc using hm)
  have h10 : ∀ (p : BitVec 64) (v : BitVec 64) {Q : Mem 64 → Prop} {m' : Mem 64},
      (cell64 p v ⋆ Q) m' → (region p 8 ⋆ Q) m' := fun p v _ _ h => by
    rcases sep_iff.mp h with ⟨m1, m2, hu, hd, hc, hq⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, cell_to_region hc, hq⟩
  have hnorm : (cell64 st c0 ⋆ cell64 (st + 8#64) c1 ⋆ cell64 (st + 16#64) c2 ⋆
      region (st + 24#64) 8 ⋆ cell64 (st + 32#64) t0 ⋆ cell64 (st + 40#64) t1 ⋆
      cell64 (st + 48#64) t2 ⋆ cell64 (st + 56#64) t3 ⋆ cell64 (st + 64#64) t4 ⋆
      cell64 (st + 72#64) t5 ⋆ R) m := by
    simp only [BitVec.add_assoc] at h8 ⊢; framecalc using h8
  have h0 := h10 st c0 (m' := m) (by framecalc using hnorm)
  have h1 := h10 (st + 8#64) c1 (m' := m) (by framecalc using h0)
  have h2 := h10 (st + 16#64) c2 (m' := m) (by framecalc using h1)
  have h3 := h10 (st + 32#64) t0 (m' := m) (by framecalc using h2)
  have h4 := h10 (st + 40#64) t1 (m' := m) (by framecalc using h3)
  have h5 := h10 (st + 48#64) t2 (m' := m) (by framecalc using h4)
  have h6 := h10 (st + 56#64) t3 (m' := m) (by framecalc using h5)
  have h7 := h10 (st + 64#64) t4 (m' := m) (by framecalc using h6)
  have h8' := h10 (st + 72#64) t5 (m' := m) (by framecalc using h7)
  have m1 := sf_region_merge (a := st) (n₁ := 8) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using h8')
  have m2 := sf_region_merge (a := st) (n₁ := 16) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m1)
  have m3 := sf_region_merge (a := st) (n₁ := 24) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m2)
  have m4 := sf_region_merge (a := st) (n₁ := 32) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m3)
  have m5 := sf_region_merge (a := st) (n₁ := 40) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m4)
  have m6 := sf_region_merge (a := st) (n₁ := 48) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m5)
  have m7 := sf_region_merge (a := st) (n₁ := 56) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m6)
  have m8 := sf_region_merge (a := st) (n₁ := 64) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m7)
  exact sf_region_merge (a := st) (n₁ := 72) (n₂ := 8) (by decide) (m := m) (by framecalc using m8)

/-- Extract 4 consecutive `cell i8`s from `bytes base bs` at offset `off` (`off + 4 ≤ bs.length`)
and prove their LE assembly equals `BitVec.ofNat 32 (sfReadU32LE bs off)`! -/
theorem bytes_u32_cells_at {bs : List UInt8} {base : BitVec 64} {off : Nat}
    (hoff : off + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes base bs ⋆ R) m) :
    let b0 := (bs.getD off 0).toBitVec
    let b1 := (bs.getD (off + 1) 0).toBitVec
    let b2 := (bs.getD (off + 2) 0).toBitVec
    let b3 := (bs.getD (off + 3) 0).toBitVec
    (∃ Rb, (cell (t := i8) (base + BitVec.ofNat 64 off) b0 ⋆
            cell (t := i8) (base + (BitVec.ofNat 64 off + 1#64)) b1 ⋆
            cell (t := i8) (base + (BitVec.ofNat 64 off + 2#64)) b2 ⋆
            cell (t := i8) (base + (BitVec.ofNat 64 off + 3#64)) b3 ⋆ Rb) m) ∧
    (b0.setWidth 32 ||| (b1.setWidth 32 <<< 8#32) |||
      (b2.setWidth 32 <<< 16#32) ||| (b3.setWidth 32 <<< 24#32)) =
      BitVec.ofNat 32 (sfReadU32LE bs off) := by
  have hsp : bs = bs.take off ++ [bs[off]'(by omega), bs[off + 1]'(by omega),
      bs[off + 2]'(by omega), bs[off + 3]'(by omega)] ++ bs.drop (off + 4) := by
    have h0 := List.drop_eq_getElem_cons (l := bs) (i := off) (by omega)
    have h1 := List.drop_eq_getElem_cons (l := bs) (i := off + 1) (by omega)
    have h2 := List.drop_eq_getElem_cons (l := bs) (i := off + 2) (by omega)
    have h3 := List.drop_eq_getElem_cons (l := bs) (i := off + 3) (by omega)
    rw [List.append_assoc]
    conv => lhs; rw [← List.take_append_drop off bs]
    congr 1; rw [h0, h1, h2, h3]; rfl
  have hg0 : bs.getD off 0 = bs[off]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hg1 : bs.getD (off + 1) 0 = bs[off + 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hg2 : bs.getD (off + 2) 0 = bs[off + 2]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hg3 : bs.getD (off + 3) 0 = bs[off + 3]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  constructor
  · have hlt : (bs.take off).length = off := List.length_take_of_le (by omega)
    have h1 := Mem.At_append_sep (bs.take off) ([bs[off]'(by omega), bs[off + 1]'(by omega),
        bs[off + 2]'(by omega), bs[off + 3]'(by omega)] ++ bs.drop (off + 4)) base
      (by simp [hlt, List.length_drop]; omega)
    have h2 := Mem.At_append_sep [bs[off]'(by omega)] ([bs[off + 1]'(by omega),
        bs[off + 2]'(by omega), bs[off + 3]'(by omega)] ++ bs.drop (off + 4))
      (base + BitVec.ofNat 64 off) (by simp [List.length_drop]; omega)
    have h3 := Mem.At_append_sep [bs[off + 1]'(by omega)] ([bs[off + 2]'(by omega),
        bs[off + 3]'(by omega)] ++ bs.drop (off + 4))
      (base + (BitVec.ofNat 64 off + 1#64)) (by simp [List.length_drop]; omega)
    have h4 := Mem.At_append_sep [bs[off + 2]'(by omega)] ([bs[off + 3]'(by omega)] ++
        bs.drop (off + 4))
      (base + (BitVec.ofNat 64 off + 2#64)) (by simp [List.length_drop]; omega)
    have h5 := Mem.At_append_sep [bs[off + 3]'(by omega)] (bs.drop (off + 4))
      (base + (BitVec.ofNat 64 off + 3#64)) (by simp [List.length_drop]; omega)
    rw [hlt] at h1
    simp only [List.length_singleton] at h2 h3 h4 h5
    have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + (BitVec.ofNat 64 off + 1#64) :=
      BitVec.add_assoc _ _ _
    have ha2 : base + (BitVec.ofNat 64 off + 1#64) + 1#64 =
        base + (BitVec.ofNat 64 off + 2#64) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have ha3 : base + (BitVec.ofNat 64 off + 2#64) + 1#64 =
        base + (BitVec.ofNat 64 off + 3#64) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [ha1] at h2; rw [ha2] at h3; rw [ha3] at h4
    have hcell : ∀ (a : BitVec 64) (u : UInt8), Eq ([u].At a) = cell (t := i8) a u.toBitVec := by
      intro a u
      change bytes a [u] = cell (t := i8) a u.toBitVec
      rw [LeanQbe.T.FC.cell_i8_eq_bytes]
      congr 1; dsimp only [Int.toBytes]
      have h : (u.toBitVec.toInt.take 8).toNat.toUInt8 = u := by
        cases u with
        | ofBitVec bv =>
          show UInt8.ofNat (bv.toInt.take 8).toNat = UInt8.ofBitVec bv
          rw [UInt8.ofNat]; congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat]; unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]
          have := bv.isLt; split <;> omega
      rw [h]
    have hcomb : bytes base bs =
        (bytes base (bs.take off) ⋆
         cell (t := i8) (base + BitVec.ofNat 64 off) (bs.getD off 0).toBitVec ⋆
         cell (t := i8) (base + (BitVec.ofNat 64 off + 1#64)) (bs.getD (off + 1) 0).toBitVec ⋆
         cell (t := i8) (base + (BitVec.ofNat 64 off + 2#64)) (bs.getD (off + 2) 0).toBitVec ⋆
         cell (t := i8) (base + (BitVec.ofNat 64 off + 3#64)) (bs.getD (off + 3) 0).toBitVec ⋆
         bytes (base + (BitVec.ofNat 64 off + 3#64) + 1#64) (bs.drop (off + 4))) := by
      have hsp' : bs = bs.take off ++ ([bs[off]'(by omega), bs[off + 1]'(by omega),
          bs[off + 2]'(by omega), bs[off + 3]'(by omega)] ++ bs.drop (off + 4)) := by
        rw [← List.append_assoc]; exact hsp
      have hc2 : [bs[off]'(by omega), bs[off + 1]'(by omega), bs[off + 2]'(by omega),
          bs[off + 3]'(by omega)] ++ bs.drop (off + 4) =
          [bs[off]'(by omega)] ++ ([bs[off + 1]'(by omega), bs[off + 2]'(by omega),
          bs[off + 3]'(by omega)] ++ bs.drop (off + 4)) := rfl
      have hc3 : [bs[off + 1]'(by omega), bs[off + 2]'(by omega),
          bs[off + 3]'(by omega)] ++ bs.drop (off + 4) =
          [bs[off + 1]'(by omega)] ++ ([bs[off + 2]'(by omega),
          bs[off + 3]'(by omega)] ++ bs.drop (off + 4)) := rfl
      have hc4 : [bs[off + 2]'(by omega), bs[off + 3]'(by omega)] ++ bs.drop (off + 4) =
          [bs[off + 2]'(by omega)] ++ ([bs[off + 3]'(by omega)] ++ bs.drop (off + 4)) := rfl
      change Eq (bs.At base) = _
      conv => lhs; rw [hsp']
      rw [h1, hc2, h2, hc3, h3, hc4, h4, h5, hcell, hcell, hcell, hcell, hg0, hg1, hg2, hg3]
      dsimp only [bytes]; simp only [sep_assoc]
    rw [hcomb] at hm
    exact ⟨_, by framecalc using hm⟩
  · dsimp only [sfReadU32LE]
    generalize bs.getD off 0 = u0
    generalize bs.getD (off + 1) 0 = u1
    generalize bs.getD (off + 2) 0 = u2
    generalize bs.getD (off + 3) 0 = u3
    apply BitVec.eq_of_toNat_eq
    have h0 := u0.toBitVec.isLt; have h1 := u1.toBitVec.isLt
    have h2 := u2.toBitVec.isLt; have h3 := u3.toBitVec.isLt
    have heq : ∀ u : UInt8, u.toNat = u.toBitVec.toNat := fun _ => rfl
    rw [heq u0, heq u1, heq u2, heq u3]
    have hsh8 : (u1.toBitVec.setWidth 32 <<< 8#32).toNat = 256 * u1.toBitVec.toNat := by
      have h1n : u1.toNat < 256 := h1
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
      omega
    have hsh16 : (u2.toBitVec.setWidth 32 <<< 16#32).toNat = 65536 * u2.toBitVec.toNat := by
      have h2n : u2.toNat < 256 := h2
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
      omega
    have hsh24 : (u3.toBitVec.setWidth 32 <<< 24#32).toNat = 16777216 * u3.toBitVec.toNat := by
      have h3n : u3.toNat < 256 := h3
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
      omega
    have hdisj : ∀ a b : BitVec 32, (a &&& b) = 0#32 → (a ||| b).toNat = a.toNat + b.toNat := by
      intro a b hab
      have hadd := BitVec.add_eq_or_of_and_eq_zero a b hab
      have hlt : a.toNat + b.toNat < 2 ^ 32 := by
        have hxor : (a ||| b).toNat < 2 ^ 32 := (a ||| b).isLt
        rw [← hadd] at hxor; rw [BitVec.toNat_add] at hxor
        exact Classical.byContradiction fun hge => by
          have h1 : ∀ k < 32, (a.getLsbD k && b.getLsbD k) = false := fun k hk => by
            have := congrArg (fun v => v.getLsbD k) hab
            simpa [BitVec.getLsbD_and] using this
          have hbit : ∀ (x : BitVec 32) (n : Nat),
              x.toNat % 2 ^ (n + 1) = x.toNat % 2 ^ n + (if x.getLsbD n then 2 ^ n else 0) := by
            intro x n
            rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1,
              Nat.and_one_is_mod]
            have hdm := Nat.div_add_mod (x.toNat % 2 ^ (n + 1)) (2 ^ n)
            have hm : (x.toNat % 2 ^ (n + 1)) % 2 ^ n = x.toNat % 2 ^ n :=
              Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
            have hd : (x.toNat % 2 ^ (n + 1)) / 2 ^ n = (x.toNat / 2 ^ n) % 2 := by
              rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
            rw [hm, hd] at hdm
            have h2m : (x.toNat / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
            cases hq : ((x.toNat / 2 ^ n) % 2 != 0)
            · have hz : (x.toNat / 2 ^ n) % 2 = 0 := by simpa [bne_iff_ne] using hq
              rw [hz] at hdm; simp only [Nat.mul_zero, Nat.zero_add] at hdm
              simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · have ho : (x.toNat / 2 ^ n) % 2 ≠ 0 := by simpa [bne_iff_ne] using hq
              have h1eq : (x.toNat / 2 ^ n) % 2 = 1 := by omega
              rw [h1eq] at hdm; simp only [Nat.mul_one] at hdm
              simp only [↓reduceIte]; omega
          have hsum : ∀ n, n ≤ 32 → a.toNat % 2 ^ n + b.toNat % 2 ^ n < 2 ^ n := by
            intro n; induction n with
            | zero => intro _; omega
            | succ n ih =>
              intro hn
              have hi := ih (by omega)
              have hk := h1 n (by omega)
              rw [hbit a n, hbit b n, Nat.pow_succ]
              cases ha' : a.getLsbD n <;> cases hb' : b.getLsbD n
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · rw [ha', hb'] at hk; cases hk
          have h32 := hsum 32 (Nat.le_refl 32)
          rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h32
          omega
      rw [← hadd, BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
    have hge8 : ∀ (u : UInt8) (k : Nat), 8 ≤ k → u.toBitVec.getLsbD k = false := fun u k hk => by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le u.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hk))
    have ha01 : (u0.toBitVec.setWidth 32 &&& (u1.toBitVec.setWidth 32 <<< 8#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k
      simp [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
      intro _ hu0 _ hk8 _
      exact absurd hu0 (by rw [hge8 u0 k (by omega)]; decide)
    have ha012 : ((u0.toBitVec.setWidth 32 ||| (u1.toBitVec.setWidth 32 <<< 8#32)) &&&
        (u2.toBitVec.setWidth 32 <<< 16#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k
      simp [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_zero]
      intro _ hlor _ hk16 _
      rcases hlor with ⟨_, hu0⟩ | ⟨_, _, hu1⟩
      · exact absurd hu0 (by rw [hge8 u0 k (by omega)]; decide)
      · exact absurd hu1 (by rw [hge8 u1 (k - 8) (by omega)]; decide)
    have ha0123 : (((u0.toBitVec.setWidth 32 ||| (u1.toBitVec.setWidth 32 <<< 8#32)) |||
        (u2.toBitVec.setWidth 32 <<< 16#32)) &&& (u3.toBitVec.setWidth 32 <<< 24#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k
      simp [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_zero]
      intro _ hlor _ hk24 _
      rcases hlor with (⟨_, hu0⟩ | ⟨_, _, hu1⟩) | ⟨_, _, hu2⟩
      · exact absurd hu0 (by rw [hge8 u0 k (by omega)]; decide)
      · exact absurd hu1 (by rw [hge8 u1 (k - 8) (by omega)]; decide)
      · exact absurd hu2 (by rw [hge8 u2 (k - 16) (by omega)]; decide)
    rw [hdisj _ _ ha0123, hdisj _ _ ha012, hdisj _ _ ha01, hsh8, hsh16, hsh24,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Every 256 KiB runtime slab (`sfSlabLen = 262144`) yields `calcNumPages ≥ 62` buddy pages! -/
theorem sfArenaSlab_calcNumPages_ge (base : BitVec 64) :
    62 ≤ calcNumPages base (sfSlabLen - 1600) := by
  unfold calcNumPages sfSlabLen initPad heapBytes pageStride maxPages
  have h1 : (base.toNat % 16) < 16 := Nat.mod_lt _ (by decide)
  split <;> omega

/-- Every 256 KiB runtime slab satisfies `c0_mheap_add_region`'s minimum region-size threshold. -/
theorem sfArenaSlab_size_ok (base : BitVec 64) :
    initPad base + heapBytes + pageStride ≤ sfSlabLen - 1600 := by
  unfold sfSlabLen initPad heapBytes pageStride
  have h1 : (base.toNat % 16) < 16 := Nat.mod_lt _ (by decide)
  split <;> omega

/-! ## 2. Layer-1 Capabilities in `sfCanonΓL1 lkSfRtLiveMod ro` (Auto-Lifted to Arm64 SWAR!) -/

private theorem env_le_trans {Γ₁ Γ₂ Γ₃ : Env}
    (h12 : Env.le Γ₁ Γ₂) (h23 : Env.le Γ₂ Γ₃) : Env.le Γ₁ Γ₃ :=
  fun g a b x m Q E hg => h23 g a b x m Q E (h12 g a b x m Q E hg)

theorem sfCanonΓL1_has_mheap_init (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "c0_mheap_init" c0MheapInitSpec :=
  fun xs m Q X hs =>
    sfCanonΓL1_embeds_multiHeap ro hnd c0_mheap_init
      (by rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns]))
      (by t_kernel_rfl) xs m Q X X
      (Env.Sat.has_of_noExit_false c0MultiHeapEnv_sat (e := e_c0_mheap_init)
        (by simp [multiHeapSpecs, mheapSpecs]) rfl xs m Q X hs)

theorem sfCanonΓL1_has_mheap_add_region (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "c0_mheap_add_region" c0MheapAddRegionSpec :=
  fun xs m Q X hs =>
    sfCanonΓL1_embeds_multiHeap ro hnd c0_mheap_add_region
      (by rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns]))
      (by t_kernel_rfl) xs m Q X X
      (Env.Sat.has_of_noExit_false c0MultiHeapEnv_sat (e := e_c0_mheap_add_region)
        (by simp [multiHeapSpecs, mheapSpecs]) rfl xs m Q X hs)

theorem sfCanonΓL1_has_mheap_malloc (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "c0_mheap_malloc" c0MheapMallocSpec :=
  fun xs m Q X hs =>
    sfCanonΓL1_embeds_multiHeap ro hnd c0_mheap_malloc
      (by rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns]))
      (by t_kernel_rfl) xs m Q X X
      (Env.Sat.has_of_noExit_false c0MultiHeapEnv_sat (e := e_c0_mheap_malloc)
        (by simp [multiHeapSpecs, mheapSpecs]) rfl xs m Q X hs)

theorem sfCanonΓL1_has_mheap_free (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "c0_mheap_free" c0MheapFreeSpec :=
  fun xs m Q X hs =>
    sfCanonΓL1_embeds_multiHeap ro hnd c0_mheap_free
      (by rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns]))
      (by t_kernel_rfl) xs m Q X X
      (Env.Sat.has_of_noExit_false c0MultiHeapEnv_sat (e := e_c0_mheap_free)
        (by simp [multiHeapSpecs, mheapSpecs]) rfl xs m Q X hs)

private theorem lkRt_sublist_rtCoreEnv :
    List.Sublist (c0MultiHeapMod.fns ++ [lk_rt_init, lk_rt_add_region, lk_rt_destroy])
      lkSfRtCoreEnv_fns := by
  have h1 : List.Sublist [lk_rt_init, lk_rt_add_region, lk_rt_destroy] lkObj_fns := by
    dsimp only [lkObj_fns, lkObjCore_fns]
    refine (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _
      (List.Sublist.cons_cons _ (List.nil_sublist _))))).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  have h2 : List.Sublist (c0MultiHeapMod.fns ++ [lk_rt_init, lk_rt_add_region, lk_rt_destroy])
      lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL : List.Sublist c0MultiHeapMod.fns (c0MultiHeapMod.fns ++ lkMpzLimbPrims) :=
      List.sublist_append_left _ _
    have hR : List.Sublist [lk_rt_init, lk_rt_add_region, lk_rt_destroy] (lkObj_fns ++ lkMpz_fns) :=
      h1.trans (List.sublist_append_left _ _)
    simpa [List.append_assoc] using hL.append hR
  have h3 : List.Sublist lkMpzBridgeMod.fns lkCoreFullMod.fns := by
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
    exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have h4 : List.Sublist lkCoreFullMod.fns lkSfRtCoreEnv_fns := by
    dsimp only [lkSfRtCoreEnv_fns]
    exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _)
  exact h2.trans (h3.trans h4)

theorem sfCanonΓL1_has_rt_init (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rt_init" lkRtInitSpec := by
  have hsub1 : List.Sublist ([c0_mheap_init] ++ [lk_rt_init])
      (c0MultiHeapMod.fns ++ [lk_rt_init, lk_rt_add_region, lk_rt_destroy]) := by
    have hm : List.Sublist [c0_mheap_init] c0MultiHeapMod.fns := by
      rw [c0MultiHeapMod_fns]
      refine (?_ : List.Sublist [c0_mheap_init] c0_mheap_fns).trans (List.sublist_append_right _ _)
      dsimp only [c0_mheap_fns]
      exact List.Sublist.cons_cons _ (List.nil_sublist _)
    exact hm.append (List.Sublist.cons_cons _ (List.nil_sublist _))
  have hsub2 := sublist_rtLive_filter_split (hsub1.trans lkRt_sublist_rtCoreEnv)
  have hlive : ([c0_mheap_init] ++ [lk_rt_init]).filter (fun f => sfIsLiveName f.name) =
      [c0_mheap_init] ++ [lk_rt_init] := by
    apply List.filter_eq_self.mpr; intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with rfl | rfl <;> t_kernel_rfl
  rw [hlive] at hsub2
  have hcalls : lk_rt_init.callsOk (([c0_mheap_init].map Fn.sig) ++ []) [] := by
    have hchk := Module.checkFnsCallsOk_ok [] ([c0_mheap_init].map Fn.sig) [] [lk_rt_init]
      [] lk_rt_init [] (by t_kernel_rfl) rfl
    simpa using hchk
  have hInit := sfCanonΓL1_has_mheap_init ro hnd
  unfold sfCanonΓL1 at hInit ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hsub2 hInit ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hsub2 (fun _ h => nomatch h)
    lk_rt_init_wf hcalls (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_rt_init_wp _ hInit xs m Q _ hs)

theorem sfCanonΓL1_has_rt_add_region (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rt_add_region" lkRtAddRegionSpec := by
  have hsub1 : List.Sublist ([c0_mheap_add_region] ++ [lk_rt_add_region])
      (c0MultiHeapMod.fns ++ [lk_rt_init, lk_rt_add_region, lk_rt_destroy]) := by
    have hm : List.Sublist [c0_mheap_add_region] c0MultiHeapMod.fns := by
      rw [c0MultiHeapMod_fns]
      refine (?_ : List.Sublist [c0_mheap_add_region] c0_mheap_fns).trans
        (List.sublist_append_right _ _)
      dsimp only [c0_mheap_fns]
      exact List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
    exact hm.append (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have hsub2 := sublist_rtLive_filter_split (hsub1.trans lkRt_sublist_rtCoreEnv)
  have hlive : ([c0_mheap_add_region] ++ [lk_rt_add_region]).filter (fun f => sfIsLiveName f.name) =
      [c0_mheap_add_region] ++ [lk_rt_add_region] := by
    apply List.filter_eq_self.mpr; intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with rfl | rfl <;> t_kernel_rfl
  rw [hlive] at hsub2
  have hcalls : lk_rt_add_region.callsOk (([c0_mheap_add_region].map Fn.sig) ++ []) [] := by
    have hchk := Module.checkFnsCallsOk_ok [] ([c0_mheap_add_region].map Fn.sig) []
      [lk_rt_add_region] [] lk_rt_add_region [] (by t_kernel_rfl) rfl
    simpa using hchk
  have hAdd := sfCanonΓL1_has_mheap_add_region ro hnd
  unfold sfCanonΓL1 at hAdd ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hsub2 hAdd ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hsub2 (fun _ h => nomatch h)
    lk_rt_add_region_wf hcalls (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_rt_add_region_wp _ hAdd xs m Q _ hs)

theorem sfCanonΓL1_has_rt_destroy (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rt_destroy" lkRtDestroySpec := by
  have hsub1 : List.Sublist ([c0_mheap_free] ++ [lk_rt_destroy])
      (c0MultiHeapMod.fns ++ [lk_rt_init, lk_rt_add_region, lk_rt_destroy]) := by
    have hm : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns := by
      rw [c0MultiHeapMod_fns]
      refine (?_ : List.Sublist [c0_mheap_free] c0_mheap_fns).trans (List.sublist_append_right _ _)
      dsimp only [c0_mheap_fns]
      repeat (first | exact List.Sublist.cons_cons _ (List.nil_sublist _) | apply List.Sublist.cons)
    exact hm.append (List.Sublist.cons _ (List.Sublist.cons _
      (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have hsub2 := sublist_rtLive_filter_split (hsub1.trans lkRt_sublist_rtCoreEnv)
  have hlive : ([c0_mheap_free] ++ [lk_rt_destroy]).filter (fun f => sfIsLiveName f.name) =
      [c0_mheap_free] ++ [lk_rt_destroy] := by
    apply List.filter_eq_self.mpr; intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with rfl | rfl <;> t_kernel_rfl
  rw [hlive] at hsub2
  have hcalls : lk_rt_destroy.callsOk (([c0_mheap_free].map Fn.sig) ++ []) [] := by
    have hchk := Module.checkFnsCallsOk_ok [] ([c0_mheap_free].map Fn.sig) []
      [lk_rt_destroy] [] lk_rt_destroy [] (by t_kernel_rfl) rfl
    simpa using hchk
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  unfold sfCanonΓL1 at hFr ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hsub2 hFr ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hsub2 (fun _ h => nomatch h)
    lk_rt_destroy_wf hcalls (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_rt_destroy_wp _ hFr xs m Q _ hs)

theorem sfCanonΓL1_has_cur_u32 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_cur_u32" sfCurU32Spec := by
  have hsub1 : List.Sublist ([] ++ [lk_sf_cur_u32]) lkSfDecodeLayer1_fns := by
    dsimp only [List.nil_append, lkSfDecodeLayer1_fns]
    have hm : List.Sublist [lk_sf_cur_u32] lkSfDecPrimSrc_fns := by
      dsimp only [lkSfDecPrimSrc_fns]
      repeat (first | exact List.Sublist.cons_cons _ (List.nil_sublist _) | apply List.Sublist.cons)
    exact hm.trans ((List.sublist_append_right _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
  have hsub2 := sublist_rtLive_filter_split (hsub1.trans lkSfDecodeLayer1_sublist_rtCoreEnv)
  have hlive : ([] ++ [lk_sf_cur_u32]).filter (fun f => sfIsLiveName f.name) =
      [] ++ [lk_sf_cur_u32] := by
    apply List.filter_eq_self.mpr; intro f hf
    simp only [List.nil_append, List.mem_singleton] at hf; subst hf; t_kernel_rfl
  rw [hlive] at hsub2
  have hcalls : lk_sf_cur_u32.callsOk ((List.map Fn.sig []) ++ []) [] := by
    have hchk := Module.checkFnsCallsOk_ok [] [] [] [lk_sf_cur_u32] [] lk_sf_cur_u32 []
      (by t_kernel_rfl) rfl
    simpa using hchk
  unfold sfCanonΓL1
  generalize lkSfRtLiveMod.fns = fnsL at hnd hsub2 ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hsub2 (fun _ h => nomatch h)
    lk_sf_cur_u32_wf hcalls (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => sf_cur_u32_wp _ xs m Q _ hs)

private theorem decodeFile_callees_sublist_rtCoreEnv :
    List.Sublist ([c0_mheap_malloc, c0_mheap_free, lk_sf_cur_u32, lk_sf_free_obj_array,
      lk_sf_alloc_zero_u64s, lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs,
      lk_sf_dec_decl_one] ++ [lk_sf_decode_file]) lkSfRtCoreEnv_fns := by
  have h1 : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]
    refine (?_ : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0_mheap_fns).trans
      (List.sublist_append_right _ _)
    dsimp only [c0_mheap_fns]
    repeat (first | exact List.Sublist.cons_cons _ (List.nil_sublist _)
                  | apply List.Sublist.cons_cons
                  | apply List.Sublist.cons)
  have h2 : List.Sublist [lk_sf_cur_u32, lk_sf_free_obj_array, lk_sf_alloc_zero_u64s,
      lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs] lkSfDecPrimSrc_fns := by
    dsimp only [lkSfDecPrimSrc_fns]
    repeat (first | exact List.Sublist.cons_cons _ (List.nil_sublist _)
                  | apply List.Sublist.cons_cons
                  | apply List.Sublist.cons)
  have h3 : List.Sublist [lk_sf_dec_decl_one, lk_sf_decode_file] lkSfDecDeclSrc_fns := by
    dsimp only [lkSfDecDeclSrc_fns]
    repeat (first | exact List.Sublist.cons_cons _ (List.nil_sublist _)
                  | apply List.Sublist.cons_cons
                  | apply List.Sublist.cons)
  have h23 : List.Sublist ([lk_sf_cur_u32, lk_sf_free_obj_array, lk_sf_alloc_zero_u64s,
      lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs, lk_sf_dec_decl_one, lk_sf_decode_file])
      lkSfDecodeLayer1_fns := by
    dsimp only [lkSfDecodeLayer1_fns]
    have ha : List.Sublist ([lk_sf_cur_u32, lk_sf_free_obj_array, lk_sf_alloc_zero_u64s,
        lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs] ++
        [lk_sf_dec_decl_one, lk_sf_decode_file]) (lkSfDecPrimSrc_fns ++ lkSfDecDeclSrc_fns) :=
      h2.append h3
    have hb : List.Sublist (lkSfDecPrimSrc_fns ++ lkSfDecDeclSrc_fns)
        ((lkSfCanonAxiomSrc_fns ++ lkSfGateSrc_fns) ++ (lkSfDecPrimSrc_fns ++ lkSfDecDeclSrc_fns) ++
         lkSfDecModeVSrc_fns) :=
      (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    have hres := ha.trans hb
    simpa [List.append_assoc] using hres
  have hc : List.Sublist c0MultiHeapMod.fns lkCoreFullMod.fns := by
    have hm : List.Sublist c0MultiHeapMod.fns lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
        (List.sublist_append_left _ _)
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
    exact hm.trans (List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _))
  dsimp only [lkSfRtCoreEnv_fns]
  refine (?_ : List.Sublist [c0_mheap_malloc, c0_mheap_free] _).append h23
  exact (h1.trans hc).trans (List.sublist_append_left _ _ |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _))

private theorem decodeFile_callsOk :
    lk_sf_decode_file.callsOk
      (([c0_mheap_malloc, c0_mheap_free, lk_sf_cur_u32, lk_sf_free_obj_array,
        lk_sf_alloc_zero_u64s, lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs,
        lk_sf_dec_decl_one].map Fn.sig) ++ []) [] := by
  have hchk := Module.checkFnsCallsOk_ok []
    ([c0_mheap_malloc, c0_mheap_free, lk_sf_cur_u32, lk_sf_free_obj_array,
      lk_sf_alloc_zero_u64s, lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs,
      lk_sf_dec_decl_one].map Fn.sig)
    [] [lk_sf_decode_file] [] lk_sf_decode_file [] (by t_kernel_rfl) rfl
  simpa using hchk

private theorem decodeFile_callees_sublist_rtLive :
    List.Sublist ([c0_mheap_malloc, c0_mheap_free, lk_sf_cur_u32, lk_sf_free_obj_array,
      lk_sf_alloc_zero_u64s, lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs,
      lk_sf_dec_decl_one] ++ [lk_sf_decode_file]) lkSfRtLiveMod.fns := by
  have hsub := sublist_rtLive_filter_split decodeFile_callees_sublist_rtCoreEnv
  have hlive : ([c0_mheap_malloc, c0_mheap_free, lk_sf_cur_u32, lk_sf_free_obj_array,
      lk_sf_alloc_zero_u64s, lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs,
      lk_sf_dec_decl_one] ++ [lk_sf_decode_file]).filter (fun f => sfIsLiveName f.name) =
      ([c0_mheap_malloc, c0_mheap_free, lk_sf_cur_u32, lk_sf_free_obj_array,
      lk_sf_alloc_zero_u64s, lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs,
      lk_sf_dec_decl_one] ++ [lk_sf_decode_file]) := by
    apply List.filter_eq_self.mpr; intro f hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> t_kernel_rfl
  rwa [hlive] at hsub

/-- Short/null header rejection specification for `lk_sf_decode_file` inside `sfCanonΓL1`. -/
@[expose] def sfDecodeFileShortSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_, inPtr, inLen, outD, outN, ()) m Q _ =>
    outD ≠ 0#64 ∧ outN ≠ 0#64 ∧ (inPtr = 0#64 ∨ inLen.ult 20#64 = true) ∧
    ∃ (oldD oldN : BitVec 64) (R : Mem 64 → Prop),
      (cell64 outD oldD ⋆ cell64 outN oldN ⋆ R) m ∧
      ∀ m', (cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' → Q (13#32, ()) m'

theorem sfDecodeFileShortSpec_mono : SfSpecMono sfDecodeFileShortSpec := by
  rintro ⟨rt, inPtr, inLen, outD, outN, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h1, h2, h3, d, n, R, hm, hk⟩ himp
  exact ⟨h1, h2, h3, d, n, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

theorem sfCanonΓL1_has_decode_file_short (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file" sfDecodeFileShortSpec := by
  have hsub := decodeFile_callees_sublist_rtLive
  unfold sfCanonΓL1
  generalize lkSfRtLiveMod.fns = fnsL at hnd hsub ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hsub (fun _ h => nomatch h)
    lk_sf_decode_file_wf decodeFile_callsOk (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    fun ⟨rt, inPtr, inLen, outD, outN, ⟨⟩⟩ m Q ⟨h1, h2, h3, d, n, R, hm, hk⟩ =>
      lk_sf_decode_file_short_wp _ rt inPtr inLen outD outN d n R m Q _ h1 h2 h3 hm hk

theorem sfCanonΓL1_has_decode_file_bad_hdr (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file"
      (lkSfDecodeFileBadHdrSpec c0MheapMallocSpec c0MheapFreeSpec sfCurU32Spec) := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hsub := decodeFile_callees_sublist_rtLive
  unfold sfCanonΓL1 at hMal hFr hU32 ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hsub hMal hFr hU32 ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hsub (fun _ h => nomatch h)
    lk_sf_decode_file_wf decodeFile_callsOk (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    fun xs m Q hs =>
      lk_sf_decode_file_bad_hdr_wp _
        (fun _ _ _ _ _ _ h imp => by
          rcases h with ⟨regs, live, R, hm, hk⟩
          exact ⟨regs, live, R, hm, fun p m' hp => imp _ _ (hk p m' hp)⟩)
        (fun ⟨mh, p, ⟨⟩⟩ _ _ _ _ _ h imp => by
          rcases h with ⟨regs, live, R, hb⟩
          refine ⟨regs, live, R, ?_⟩
          by_cases hp : p = 0#64
          · rw [ite_eq_left hp] at hb ⊢; exact ⟨hb.1, fun m' hm' => imp _ _ (hb.2 m' hm')⟩
          · rw [ite_eq_right hp] at hb ⊢
            rcases hb with ⟨cap, hl, hm, hk⟩
            exact ⟨cap, hl, hm, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩)
        sfCurU32Spec_mono hMal hFr hU32 xs m Q _ hs

/-! ## 3. End-to-End Malformed-Header `lk_sf_check_arena_native` Soundness WP (Both ISAs & Modes!)
  -/

/-- Reusable single-region non-OOM lemma directly from `MultiHeapInv mh regs live` +
`SameRegionsGeom [r0] regs` + finite support list `xs` of `live` (`<= std3`). -/
theorem sf_not_multiMayOom_single_region {mh : BitVec 64} {r0 : RegionEntry}
    {regs : List RegionEntry} {live : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : (MultiHeapInv mh regs live ⋆ R) m)
    (hgeom : SameRegionsGeom [r0] regs) {sz : Nat} (xs : List (BitVec 64 × Nat))
    (hsz : sz ≤ 2048)
    (hsup : ∀ q c, live q = some c → (q, c) ∈ xs)
    (hsum : (xs.map (fun e => sfAllocPageSpan e.2)).sum < calcNumPages r0.base r0.cap) :
    ¬ MultiMayOom regs sz := by
  rcases sep_iff.mp hinv with ⟨mH, _, _, _, ⟨st, _, hregs, hmlive, _⟩, _⟩
  cases regs with
  | nil => exact absurd hgeom.1 (by simp)
  | cons r1 rest =>
    cases rest with
    | cons _ _ => exact absurd hgeom.1 (by simp)
    | nil =>
      have hg0 := hgeom.2 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at hg0
      have hliveEq : r1.live = live := by
        rw [← hmlive]; funext q
        dsimp only [multiLive, AllocMap.empty]
        cases r1.live q <;> rfl
      refine not_multiMayOom_small_of_fin_live_sf (r0 := r1) List.mem_cons_self xs hsz
        (fun q c hq => hsup q c (hliveEq ▸ hq)) ?_
      rw [hg0.2.1, hg0.2.2]; exact hsum

/-- `SameRegionsGeom` transitivity helper. -/
theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h1 : SameRegionsGeom r1 r2) (h2 : SameRegionsGeom r2 r3) :
    SameRegionsGeom r1 r3 :=
  ⟨h2.1.trans h1.1, fun i hi1 hi3 => by
    have hlen1 := h1.1
    have hi2 : i < r2.length := by omega
    have a := h1.2 i hi1 hi2
    have b := h2.2 i hi2 hi3
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩⟩

private theorem sf_sep_mono_left {P P' Q : Mem 64 → Prop} {m : Mem 64}
    (himpl : ∀ m', P m' → P' m') (h : (P ⋆ Q) m) : (P' ⋆ Q) m := by
  rcases sep_iff.mp h with ⟨m1, m2, hu, hd, hp, hq⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, himpl m1 hp, hq⟩

private theorem sf_badHdr_afterDec {slabPtr ab filePtr : BitVec 64} {capAb : Nat}
    {bs : List UInt8} {regs1 : List RegionEntry} {rm0 : LkRtMeta}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (habNe : ab ≠ 0#64) (h88 : 88 + (capAb - 88) = capAb) (hfit : 88 + (capAb - 88) ≤ 2 ^ 64)
    (hrm0 : rm0 =
      { delStack := 0#64, delLen := 0, delCap := 0
        liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 })
    (hm5 : (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      region (ab + 88#64) (capAb - 88) ⋆
      (fun mH => ∃ regsF, SameRegionsGeom regs1 regsF ∧
        MultiHeapInv slabPtr regsF (AllocMap.empty.insert ab capAb) mH) ⋆
      lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R) m5) :
    (13#32 : BitVec 32) ≠ 0#32 ∧
    sfCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () m6 =>
      ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
        (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m6 ∧
        sfCps lkRtDestroySpec (slabPtr, ()) (fun () m7 =>
          let r := if (13#32 : BitVec 32).setWidth 64 = 0#64 ∧ leaked ≠ 0#64
            then 13#64 else (13#32 : BitVec 32).setWidth 64
          r ≠ 0#64 ∧ (slabPtr ≠ 0#64 → r = 13#64) ∧ ∃ R', (R ⋆ R') m7) m6) m5 := by
  let PExHeap : Mem 64 → Prop := fun mH =>
    ∃ regsF, SameRegionsGeom regs1 regsF ∧
      MultiHeapInv slabPtr regsF (AllocMap.empty.insert ab capAb) mH
  refine ⟨by decide, ?_⟩
  have hEx : (∃ regsF, SameRegionsGeom regs1 regsF ∧
      (MultiHeapInv slabPtr regsF (AllocMap.empty.insert ab capAb) ⋆
       sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
       region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
       bytes filePtr bs ⋆ R) m5) := by
    have hre : (PExHeap ⋆
        (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
         region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
         bytes filePtr bs ⋆ R)) m5 := by dsimp only [PExHeap]; fperm hm5
    rcases sep_iff.mp hre with ⟨mA, mB, hu, hd, ⟨regsF, hgf, hinvF⟩, hmB⟩
    have hm5' : (MultiHeapInv slabPtr regsF (AllocMap.empty.insert ab capAb) ⋆
        (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
         region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
         bytes filePtr bs ⋆ R)) m5 := sep_iff.mpr ⟨mA, mB, hu, hd, hinvF, hmB⟩
    exact ⟨regsF, hgf, by framecalc using hm5'⟩
  rcases hEx with ⟨regsF, _, hm5F⟩
  have hm5Reg88 := sfArenaBufMem_to_region (m := m5) (by framecalc using hm5F)
  have hm5RegCap : (region ab capAb ⋆
      MultiHeapInv slabPtr regsF (AllocMap.empty.insert ab capAb) ⋆
      lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R) m5 := by
    have hmg := sf_region_merge (a := ab) (n₁ := 88) (n₂ := capAb - 88) hfit
      (m := m5) (by framecalc using hm5Reg88)
    rw [h88] at hmg; framecalc using hmg
  refine ⟨regsF, AllocMap.empty.insert ab capAb,
    lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R, ?_⟩
  rw [ite_eq_right habNe]
  refine ⟨capAb, by simp [AllocMap.insert], by framecalc using hm5RegCap,
    fun regsEnd m6 _ hm6 => ?_⟩
  have hm6' : (cell64 (slabPtr + 1576#64) 0#64 ⋆
      (cell64 (slabPtr + 1552#64) 0#64 ⋆ cell64 (slabPtr + 1560#64) 0#64 ⋆
       cell64 (slabPtr + 1568#64) 0#64 ⋆ cell64 (slabPtr + 1584#64) 0#64 ⋆
       cell64 (slabPtr + 1592#64) 0#64 ⋆
       MultiHeapInv slabPtr regsEnd ((AllocMap.empty.insert ab capAb).erase ab) ⋆
       bytes filePtr bs ⋆ R)) m6 := by
    unfold lkRtMetaMem at hm6; rw [hrm0] at hm6; framecalc using hm6
  refine ⟨0#64, _, hm6', regsEnd, (AllocMap.empty.insert ab capAb).erase ab, rm0,
    bytes filePtr bs ⋆ R, ?_⟩
  rw [ite_eq_left (by rw [hrm0])]
  exact ⟨by framecalc using hm6, fun m7 hm7 =>
    ⟨by decide, fun _ => rfl,
     MultiHeapInv slabPtr regsEnd ((AllocMap.empty.insert ab capAb).erase ab) ⋆
       lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs,
     by framecalc using hm7⟩⟩

/-- **End-to-End Malformed-Header `lk_sf_check_arena_native` Core WP (`<= std3`):**
holds for BOTH X64 (`lkSfRtLiveMod`) & Arm64 (`lkSfRtLiveSwarMod`), BOTH Plain (`modeV = false`)
& Mode-V (`modeV = true`), and EVERY malformed `LKSF` stream (`sfIsBadLksfHeader bs = true`),
proving:
1. Universally across ALL conforming call sites (`slabPtr` / `filePtr` arbitrary, including `0#64`):
   `rets.1 ≠ 0#64` (and `R` is preserved!).
2. On every non-null call site (`slabPtr ≠ 0#64`): exact `rets.1 = 13#64` (NEVER OOMs because
   `sfSlabLen = 262144` guarantees `calcNumPages ≥ 62` live buddy pages)! -/
theorem lk_sf_check_arena_native_badHdr_core
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hL1Ref : ∀ ro, Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (modeV : Bool) (ro : RoState)
    {slabPtr filePtr mvPtr hitsPtr : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hSlabNoWrap : slabPtr.toNat + sfSlabLen < 2 ^ 64)
    (hFileNoWrap : filePtr.toNat + bs.length < 2 ^ 64)
    (hBad : sfIsBadLksfHeader bs = true)
    (hHits : hitsPtr = 0#64 ∨ ∃ (oldH : BitVec 64) (Rh : Mem 64 → Prop),
      (cell64 hitsPtr oldH ⋆ Rh) m ∧
      ∀ m0, (cell64 hitsPtr 0#64 ⋆ Rh) m0 →
        (region slabPtr sfSlabLen ⋆ bytes filePtr bs ⋆ R) m0)
    (hm0_of_zero : hitsPtr = 0#64 → (region slabPtr sfSlabLen ⋆ bytes filePtr bs ⋆ R) m) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
    let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
    Func.wpRoInd ro (Γ ro) (sfAdCodeSpec Γplain Γ ro) lk_sf_check_arena_native.body
      (slabPtr, BitVec.ofNat 64 sfSlabLen, filePtr, BitVec.ofNat 64 bs.length,
       mvPtr, hitsPtr, ()) m
      (fun rets m' =>
        rets.1 ≠ 0#64 ∧ (slabPtr ≠ 0#64 → rets.1 = 13#64) ∧
        ∃ R', (R ⋆ R') m')
      (fun _ _ _ _ => False) := by
  intro Γplain Γ
  have hL1toG : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (Γ ro) :=
    env_le_trans (hL1Ref ro) (sfCanonΓ_of_L1 deps modeV ro)
  have hMal : (Γ ro).Has "c0_mheap_malloc" c0MheapMallocSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_mheap_malloc ro hndRt xs m' Q X hs)
  have hFree : (Γ ro).Has "c0_mheap_free" c0MheapFreeSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_mheap_free ro hndRt xs m' Q X hs)
  have hRtInit : (Γ ro).Has "lk_rt_init" lkRtInitSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_rt_init ro hndRt xs m' Q X hs)
  have hAddReg : (Γ ro).Has "lk_rt_add_region" lkRtAddRegionSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_rt_add_region ro hndRt xs m' Q X hs)
  have hRtDest : (Γ ro).Has "lk_rt_destroy" lkRtDestroySpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_rt_destroy ro hndRt xs m' Q X hs)
  have hDecShort : (Γ ro).Has "lk_sf_decode_file" sfDecodeFileShortSpec := fun xs m' Q X hs =>
    hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_decode_file_short ro hndRt xs m' Q X hs)
  have hDecBad : (Γ ro).Has "lk_sf_decode_file"
      (lkSfDecodeFileBadHdrSpec c0MheapMallocSpec c0MheapFreeSpec sfCurU32Spec) :=
    fun xs m' Q X hs =>
      hL1toG _ _ _ _ _ _ _ (sfCanonΓL1_has_decode_file_bad_hdr ro hndRt xs m' Q X hs)
  have hMalMono : SfSpecMono c0MheapMallocSpec := fun _ _ _ _ _ _ h imp => by
    rcases h with ⟨regs, live, Rm, hm, hk⟩
    exact ⟨regs, live, Rm, hm, fun p m' hp => imp _ _ (hk p m' hp)⟩
  have hFreeMono : SfSpecMono c0MheapFreeSpec := fun ⟨mh, p, ⟨⟩⟩ _ _ _ _ _ h imp => by
    rcases h with ⟨regs, live, Rm, hb⟩
    refine ⟨regs, live, Rm, ?_⟩
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp] at hb ⊢; exact ⟨hb.1, fun m' hm' => imp _ _ (hb.2 m' hm')⟩
    · rw [ite_eq_right hp] at hb ⊢
      rcases hb with ⟨cap, hl, hm, hk⟩
      exact ⟨cap, hl, hm, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩
  have hRtInitMono : SfSpecMono lkRtInitSpec := fun _ _ _ _ _ _ ⟨Rm, hm, hk⟩ imp =>
    ⟨Rm, hm, fun m' hm' => imp _ _ (hk m' hm')⟩
  have hAddRegMono : SfSpecMono lkRtAddRegionSpec := fun _ _ _ _ _ _ ⟨regs, live, Rm, hm, hk⟩ imp =>
    ⟨regs, live, Rm, hm, fun ok m' hok => imp _ _ (hk ok m' hok)⟩
  have hRtDestMono : SfSpecMono lkRtDestroySpec := fun _ _ _ _ _ _ ⟨regs, live, rm, Rm,
    hb⟩ imp => by
    refine ⟨regs, live, rm, Rm, ?_⟩
    by_cases hds : rm.delStack = 0#64
    · rw [ite_eq_left hds] at hb ⊢; exact ⟨hb.1, fun m' hm' => imp _ _ (hb.2 m' hm')⟩
    · rw [ite_eq_right hds] at hb ⊢
      rcases hb with ⟨cap, hl, hm, hk⟩
      exact ⟨cap, hl, hm, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩
  have hRunMem : lk_sf_run_arena_decoded ∈ lkSfAdLayerMod.fns := by
    simp [lkSfAdLayerMod, lkSfAdLayer_fns, lkSfEntrySrc_fns]
  have hCan := sf5StageCanonOk_of_deps deps modeV
  let S_decEither : Spec [i64, i64, i64, i64, i64] [i32] :=
    fun xs m' Q X =>
      sfDecodeFileShortSpec xs m' Q X ∨
      lkSfDecodeFileBadHdrSpec c0MheapMallocSpec c0MheapFreeSpec sfCurU32Spec xs m' Q X
  have hDecEither : (Γ ro).Has "lk_sf_decode_file" S_decEither := fun xs m' Q X h =>
    h.elim (hDecShort xs m' Q X) (hDecBad xs m' Q X)
  have hDecEitherMono : SfSpecMono S_decEither := fun xs m' Q1 Q2 X1 X2 h imp =>
    h.elim (fun h1 => Or.inl (sfDecodeFileShortSpec_mono xs m' Q1 Q2 X1 X2 h1 imp))
      (fun h2 => Or.inr (by
        rcases h2 with ⟨h1, h2, h3, h4, h5, d, n, R0, hm0, hk0⟩
        refine ⟨h1, h2, h3, h4, h5, d, n, R0, hm0, fun m0 hm0' =>
          sfCps_mono hMalMono (hk0 m0 hm0') fun ⟨st, ⟨⟩⟩ m1 hs => ?_⟩
        dsimp only at hs ⊢
        by_cases hst : st = 0#64
        · rw [ite_eq_left hst] at hs ⊢; exact imp _ _ hs
        · rw [ite_eq_right hst] at hs ⊢
          rcases hs with ⟨c0, c1, c2, c3, c4, t0, t1, t2, t3, t4, t5, Rs, hm1, hk2⟩
          exact ⟨c0, c1, c2, c3, c4, t0, t1, t2, t3, t4, t5, Rs, hm1, fun m2 hm2 =>
            sfCps_mono sfCurU32Spec_mono (hk2 m2 hm2) fun ⟨mg, ⟨⟩⟩ m3 h3 =>
            sfCps_mono sfCurU32Spec_mono h3 fun ⟨nn, ⟨⟩⟩ m4 h4 =>
            sfCps_mono sfCurU32Spec_mono h4 fun ⟨nl, ⟨⟩⟩ m5 h5 =>
            sfCps_mono sfCurU32Spec_mono h5 fun ⟨ne, ⟨⟩⟩ m6 h6 =>
            sfCps_mono sfCurU32Spec_mono h6 fun ⟨nd, ⟨⟩⟩ m7 ⟨err, Re, hm7, hbad, hfr7⟩ =>
              ⟨err, Re, hm7, hbad, sfCps_mono hFreeMono hfr7 fun () m8 hq => imp _ _ hq⟩⟩))
  let S_run : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (rt, fp, fl, mp, hp, ()) m' Q _ =>
      sfCps c0MheapMallocSpec (rt, 88#64, ()) (fun (ab, ()) m1 =>
        if ab = 0#64 then Q (15#64, ()) m1
        else ∃ (a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64) (e0 e1 : BitVec 32) (Ra : Mem 64 → Prop),
          (sfArenaBufMem ab a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 e0 e1 ⋆ Ra) m1 ∧
          ∀ m2, (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
            Ra) m2 →
            sfCps S_decEither (rt, fp, fl, ab, ab + 8#64, ()) (fun (drc, ()) m3 =>
              drc ≠ 0#32 ∧
              sfCps c0MheapFreeSpec (rt, ab, ()) (fun () m4 => Q (drc.setWidth 64,
                ()) m4) m3) m2) m'
  have hRunMono : SfSpecMono S_run := fun ⟨rt, fp, fl, mp, hp, ⟨⟩⟩ m' Q1 Q2 _ _ h imp =>
    sfCps_mono hMalMono h fun ⟨ab, ⟨⟩⟩ m1 h1 => by
      dsimp only at h1 ⊢
      by_cases hab : ab = 0#64
      · rw [ite_eq_left hab] at h1 ⊢; exact imp _ _ h1
      · rw [ite_eq_right hab] at h1 ⊢
        rcases h1 with ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, Ra, hm1, hk2⟩
        exact ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, Ra, hm1, fun m2 hm2 =>
          sfCps_mono hDecEitherMono (hk2 m2 hm2) fun ⟨drc, ⟨⟩⟩ m3 ⟨hdrc, hfr⟩ =>
            ⟨hdrc, sfCps_mono hFreeMono hfr fun () m4 hq => imp _ _ hq⟩⟩
  have hConfAd : RoConformsAt lkSfAdLayerMod ro :=
    ⟨List.nodup_nil, fun m' => m' = ro.mem, by simp [lkSfAdLayerMod, rodataMemAt, emp_sep]⟩
  have hRun : (Γ ro).Has "lk_sf_run_arena_decoded" S_run := fun ⟨rt, fp, fl, mp, hp,
    ⟨⟩⟩ m' Q X hs =>
    hCan.hnoex ro _ _ _ _ _ _ _ X
      (hCan.hbody (fn := "lk_sf_run_arena_decoded")
        (as := [i64, i64, i64, i64, i64]) (body := lk_sf_run_arena_decoded.body)
        hRunMem ro hConfAd (rt, fp, fl, mp, hp, ()) m' Q
        (lk_sf_run_arena_decoded_decErr_wp ro (Γ ro) (sfAdCodeSpec Γplain Γ ro)
          hMalMono hFreeMono hDecEitherMono hMal hFree hDecEither
          rt fp fl mp hp m' Q _ hs))
  refine lk_sf_check_arena_native_wp_clean ro (Γ ro) (sfAdCodeSpec Γplain Γ ro)
    hRtInitMono hAddRegMono hRunMono hRtDestMono hRtInit hAddReg hRun hRtDest _ m _ _ ?_
  dsimp only [sfCheckArenaNativeSpec]
  have hMain : ∀ m0, (region slabPtr sfSlabLen ⋆ bytes filePtr bs ⋆ R) m0 →
      if slabPtr = 0#64 ∨ (BitVec.ofNat 64 sfSlabLen).ult 4096#64 = true then
        (15#64 : BitVec 64) ≠ 0#64 ∧ (slabPtr ≠ 0#64 → (15#64 : BitVec 64) = 13#64) ∧
          ∃ R', (R ⋆ R') m0
      else sfCps lkRtInitSpec (slabPtr, ()) (fun () m1 =>
        sfCps lkRtAddRegionSpec (slabPtr, slabPtr + 1600#64,
          BitVec.ofNat 64 sfSlabLen - 1600#64, ()) (fun (regOk, ()) m2 =>
          if regOk = 0#64 then
            sfCps lkRtDestroySpec (slabPtr, ()) (fun () m3 =>
              (15#64 : BitVec 64) ≠ 0#64 ∧ (slabPtr ≠ 0#64 → (15#64 : BitVec 64) = 13#64) ∧
              ∃ R', (R ⋆ R') m3) m2
          else
            sfCps S_run (slabPtr, filePtr, BitVec.ofNat 64 bs.length, mvPtr, hitsPtr, ())
              (fun (rc, ()) m3 =>
              ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
                (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m3 ∧
                sfCps lkRtDestroySpec (slabPtr, ()) (fun () m4 =>
                  let r := if rc = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc
                  r ≠ 0#64 ∧ (slabPtr ≠ 0#64 → r = 13#64) ∧ ∃ R', (R ⋆ R') m4) m3) m2) m1) m0 := by
    intro m0 hm0
    have hUlt4096 : (BitVec.ofNat 64 sfSlabLen).ult 4096#64 = false := by decide
    by_cases hslab : slabPtr = 0#64
    · rw [ite_eq_left (Or.inl hslab)]
      exact ⟨by decide, fun hne => absurd hslab hne, _, by framecalc using hm0⟩
    · have hnotBad : ¬(slabPtr = 0#64 ∨ (BitVec.ofNat 64 sfSlabLen).ult 4096#64 = true) := by
        rw [hUlt4096]; simp [hslab]
      rw [ite_eq_right hnotBad]
      have hsp := sf_region_split (a := slabPtr) (n₁ := 1600) (n₂ := sfSlabLen - 1600)
        (by decide) (m := m0) (R := bytes filePtr bs ⋆ R)
        (by change (region slabPtr (1600 + (sfSlabLen - 1600)) ⋆ bytes filePtr bs ⋆ R) m0 at hm0
            framecalc using hm0)
      have hSlot : (lkRtSlot slabPtr ⋆
          (region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ bytes filePtr bs ⋆ R)) m0 :=
        sf_sep_mono_left (fun _ hr => region_to_lkRtSlot hr) (by framecalc using hsp)
      refine ⟨region (slabPtr + 1600#64) (sfSlabLen - 1600) ⋆ bytes filePtr bs ⋆ R, hSlot,
        fun m1 hm1 => ?_⟩
      have hSubLen : (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat = sfSlabLen - 1600 := by decide
      have hBase1600 : (slabPtr + 1600#64).toNat = slabPtr.toNat + 1600 := by
        rw [BitVec.toNat_add, show (1600#64 : BitVec 64).toNat = 1600 from rfl,
          Nat.mod_eq_of_lt (by unfold sfSlabLen at hSlabNoWrap; omega)]
      let rm0 : LkRtMeta :=
        { delStack := 0#64, delLen := 0, delCap := 0,
          liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }
      refine ⟨[], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R,
        by rw [hSubLen]; framecalc using hm1, fun ok m2 hok => ?_⟩
      rcases hok with ⟨rfl, hfail, _⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
      · exfalso
        rcases hfail with h1 | h2 | h3 | h4 | ⟨r, hr, _⟩
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · rw [hBase1600, hSubLen] at h3; unfold sfSlabLen at hSlabNoWrap h3; omega
        · rw [hSubLen] at h4; exact absurd (sfArenaSlab_size_ok (slabPtr + 1600#64)) (by omega)
        · cases hr
      · dsimp only
        rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
        let r0 : RegionEntry :=
          { h := (slabPtr + 1600#64) + BitVec.ofNat 64 (initPad (slabPtr + 1600#64))
            base := slabPtr + 1600#64
            cap := (BitVec.ofNat 64 sfSlabLen - 1600#64).toNat
            live := AllocMap.empty }
        have hr0_pages : 62 ≤ calcNumPages r0.base r0.cap := by
          dsimp only [r0]; rw [hSubLen]; exact sfArenaSlab_calcNumPages_ge _
        refine ⟨[r0], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R,
          by simpa [r0] using hm2, fun ab m3 hab => ?_⟩
        rcases hab with ⟨rfl, hoom, _⟩ |
          ⟨regs1, capAb, hgeom1, habNe, _, hge88, hcapAbEq, _, _, habNoWrap, _, hm3⟩
        · exfalso
          exact sf_not_multiMayOom_single_region (r0 := r0) (by simpa [r0] using hm2)
            ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ [] (by decide)
            (fun _ _ h => by simp [AllocMap.empty] at h) (by simp; omega) hoom
        · dsimp only
          rw [ite_eq_right habNe]
          have hcapAbLe : capAb ≤ 2048 := by rw [hcapAbEq]; decide
          have h88 : 88 + (capAb - 88) = capAb := by change 88 ≤ capAb at hge88; omega
          have hspAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := capAb - 88)
            (by omega) (m := m3) (R := MultiHeapInv slabPtr regs1 (AllocMap.empty.insert ab capAb) ⋆
              lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R)
            (by rw [h88]; framecalc using hm3)
          obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Buf⟩ :=
            region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hspAb)
          refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1,
            region (ab + 88#64) (capAb - 88) ⋆
              MultiHeapInv slabPtr regs1 (AllocMap.empty.insert ab capAb) ⋆
              lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R,
            by framecalc using hm3Buf, fun m4 hm4 => ?_⟩
          have hab8Ne : ab + 8#64 ≠ 0#64 := fun hz => by
            have := congrArg BitVec.toNat hz
            rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
              BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this
            omega
          let PExHeap : Mem 64 → Prop := fun mH =>
            ∃ regsF, SameRegionsGeom regs1 regsF ∧
              MultiHeapInv slabPtr regsF (AllocMap.empty.insert ab capAb) mH
          have hAfterDec : ∀ m5,
              (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
               region (ab + 88#64) (capAb - 88) ⋆ PExHeap ⋆
               lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R) m5 →
              (13#32 : BitVec 32) ≠ 0#32 ∧
              sfCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () m6 =>
                ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
                  (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m6 ∧
                  sfCps lkRtDestroySpec (slabPtr, ()) (fun () m7 =>
                    let r := if (13#32 : BitVec 32).setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                      then 13#64 else (13#32 : BitVec 32).setWidth 64
                    r ≠ 0#64 ∧ (slabPtr ≠ 0#64 → r = 13#64) ∧ ∃ R', (R ⋆ R') m7) m6) m5 :=
            fun _ hm5 => sf_badHdr_afterDec habNe h88 (by omega) rfl hm5
          by_cases hShort : filePtr = 0#64 ∨ bs.length < 20
          · refine Or.inl ⟨habNe, hab8Ne, ?_, 0#64, 0#64,
              sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
              region (ab + 88#64) (capAb - 88) ⋆
              MultiHeapInv slabPtr regs1 (AllocMap.empty.insert ab capAb) ⋆
              lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R,
              by unfold sfArenaBufMem at hm4; framecalc using hm4, fun m5 hm5 => ?_⟩
            · rcases hShort with rfl | hlt
              · exact Or.inl rfl
              · right; simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64), hlt]
            · apply hAfterDec m5
              have hEx : (PExHeap ⋆
                  (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                   region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
                   bytes filePtr bs ⋆ R)) m5 := by
                have hre : (MultiHeapInv slabPtr regs1 (AllocMap.empty.insert ab capAb) ⋆
                    (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                     region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
                     bytes filePtr bs ⋆ R)) m5 := by
                  unfold sfArenaBufMem; framecalc using hm5
                exact sf_sep_mono_left (fun _ hi => ⟨regs1, ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩,
                  hi⟩)
                  hre
              framecalc using hEx
          · have ⟨hfpNe, hlenGe20⟩ := not_or.mp hShort
            have hlenGe20' : 20 ≤ bs.length := Nat.le_of_not_lt hlenGe20
            have hlenLt264 : bs.length < 2 ^ 64 := by omega
            have hlenUlt : (BitVec.ofNat 64 bs.length).ult 20#64 = false := by
              simp [BitVec.ult, Nat.mod_eq_of_lt hlenLt264]; omega
            refine Or.inr ⟨hslab, hfpNe, habNe, hab8Ne, hlenUlt, 0#64, 0#64,
              sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
              region (ab + 88#64) (capAb - 88) ⋆
              MultiHeapInv slabPtr regs1 (AllocMap.empty.insert ab capAb) ⋆
              lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R,
              by unfold sfArenaBufMem at hm4; framecalc using hm4, fun m5 hm5 => ?_⟩
            refine ⟨regs1, AllocMap.empty.insert ab capAb,
              sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
              region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr bs ⋆ R,
              by unfold sfArenaBufMem; framecalc using hm5, fun stRaw m6 hst => ?_⟩
            rcases hst with ⟨rfl, hoom, _⟩ |
              ⟨regs2, capSt, hgeom2, hstNe, _, hge80, hcapStEq, _, _, _, hliveNone, hm6⟩
            · exfalso
              refine sf_not_multiMayOom_single_region (r0 := r0) (m := m5)
                (by framecalc using hm5) hgeom1
                [(ab, capAb)] (by decide) (fun q c hq => ?_) ?_ hoom
              · dsimp only [AllocMap.insert, AllocMap.empty] at hq
                split at hq
                · next heq => cases hq; exact List.mem_singleton.mpr (Prod.ext heq rfl)
                · cases hq
              · dsimp only [List.map, List.sum, sfAllocPageSpan]
                rw [ite_eq_left hcapAbLe]; simp; omega
            · dsimp only
              rw [ite_eq_right hstNe]
              have hcapStFit : 80 + (capSt - 80) ≤ 2 ^ 64 := by rw [hcapStEq]; decide
              have h80 : 80 + (capSt - 80) = capSt := by change 80 ≤ capSt at hge80; omega
              have hspSt := sf_region_split (a := stRaw) (n₁ := 80) (n₂ := capSt - 80)
                hcapStFit (m := m6)
                (R := MultiHeapInv slabPtr regs2 ((AllocMap.empty.insert ab capAb).insert stRaw
                  capSt) ⋆
                  sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                  region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
                  bytes filePtr bs ⋆ R)
                (by rw [h80]; framecalc using hm6)
              obtain ⟨c0, c1, c2, c3, c4, t0, t1, t2, t3, t4, t5, hm6CT⟩ :=
                region_to_sfCursorTables (st := stRaw) (m := m6) (by framecalc using hspSt)
              refine ⟨c0, c1, c2, c3, c4, t0, t1, t2, t3, t4, t5,
                region (stRaw + 80#64) (capSt - 80) ⋆
                  MultiHeapInv slabPtr regs2 ((AllocMap.empty.insert ab capAb).insert stRaw capSt) ⋆
                  sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                  region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
                  bytes filePtr bs ⋆ R,
                by framecalc using hm6CT, fun m7 hm7 => ?_⟩
              have hStepU32 : ∀ (off : Nat) (hoff : off + 4 ≤ bs.length) (mc : Mem 64)
                  (K : Post [i32]),
                  (sfCursorMem stRaw filePtr (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 off)
                    0#32 0#32 ⋆
                   lkSfDecTablesMem (stRaw + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
                   region (stRaw + 80#64) (capSt - 80) ⋆
                   MultiHeapInv slabPtr regs2
                     ((AllocMap.empty.insert ab capAb).insert stRaw capSt) ⋆
                   sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                   region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
                   bytes filePtr bs ⋆ R) mc →
                  (∀ mc',
                    (sfCursorMem stRaw filePtr (BitVec.ofNat 64 bs.length)
                      (BitVec.ofNat 64 (off + 4)) 0#32 0#32 ⋆
                     lkSfDecTablesMem (stRaw + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
                     region (stRaw + 80#64) (capSt - 80) ⋆
                     MultiHeapInv slabPtr regs2
                       ((AllocMap.empty.insert ab capAb).insert stRaw capSt) ⋆
                     sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                     region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
                     bytes filePtr bs ⋆ R) mc' →
                    K (BitVec.ofNat 32 (sfReadU32LE bs off), ()) mc') →
                  sfCps sfCurU32Spec (stRaw, ()) K mc := by
                intro off hoff mc K hmc hK
                have hnotB : ¬(0#32 ≠ 0#32 ∨
                    (BitVec.ofNat 64 bs.length).ult (BitVec.ofNat 64 off) = true ∨
                    (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 off).ult 4#64 = true) := by
                  have hsub : (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 off).toNat =
                      bs.length - off := by
                    rw [BitVec.toNat_sub_of_le (by
                      simp [BitVec.le_def, Nat.mod_eq_of_lt hlenLt264,
                        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]; omega)]
                    simp [Nat.mod_eq_of_lt hlenLt264, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
                  simp [BitVec.ult, hsub, Nat.mod_eq_of_lt hlenLt264,
                    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
                  omega
                refine ⟨filePtr, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 off, 0#32, 0#32, _,
                  by framecalc using hmc, ?_⟩
                rw [ite_eq_right hnotB]
                have ⟨⟨Rb, hcells⟩, hvalEq⟩ := bytes_u32_cells_at (base := filePtr) (off := off)
                  hoff (by omega) (m := mc) (by framecalc using hmc)
                refine ⟨_, _, _, _, Rb, hcells, fun mc' hmc' => ?_⟩
                rw [hvalEq]
                have hadd4 : BitVec.ofNat 64 off + 4#64 = BitVec.ofNat 64 (off + 4) := by
                  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
                rw [hadd4] at hmc'
                exact hK mc' (by framecalc using hmc')
              refine hStepU32 0 (by omega) m7 _ (by framecalc using hm7) fun m8 hm8 =>
                hStepU32 4 (by omega) m8 _ hm8 fun m9 hm9 =>
                hStepU32 8 (by omega) m9 _ hm9 fun m10 hm10 =>
                hStepU32 12 (by omega) m10 _ hm10 fun m11 hm11 =>
                hStepU32 16 (by omega) m11 _ hm11 fun m12 hm12 => ?_
              refine ⟨0#32, _, by unfold sfCursorMem at hm12; framecalc using hm12, ?_, ?_⟩
              · dsimp only [sfIsBadLksfHeader] at hBad
                have hlt20f : decide (bs.length < 20) = false := by
                  simp [Nat.not_lt.mpr hlenGe20']
                have hRdLt : ∀ k, sfReadU32LE bs k < 2 ^ 32 := fun k => by
                  unfold sfReadU32LE
                  have := (bs.getD k 0).toBitVec.isLt
                  have := (bs.getD (k + 1) 0).toBitVec.isLt
                  have := (bs.getD (k + 2) 0).toBitVec.isLt
                  have := (bs.getD (k + 3) 0).toBitVec.isLt
                  have heq : ∀ u : UInt8, u.toNat = u.toBitVec.toNat := fun _ => rfl
                  simp only [heq]; omega
                have hW64 : ∀ n, n < 2 ^ 32 →
                    ((BitVec.ofNat 32 n).setWidth 64 : BitVec 64).toNat = n := fun n hn => by
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
                    Nat.mod_eq_of_lt (by omega)]
                simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, hlt20f,
                  Bool.false_eq_true, false_or] at hBad
                rcases hBad with (((hM | hN) | hL) | hE) | hD
                · exact Or.inr (Or.inl fun h => hM (by
                    have := congrArg BitVec.toNat h
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hRdLt 0)] at this
                    exact this))
                · exact Or.inr (Or.inr (Or.inl (by
                    simp [BitVec.ult, hW64 _ (hRdLt 4), hN])))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (by
                    simp [BitVec.ult, hW64 _ (hRdLt 8), hL]))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
                    simp [BitVec.ult, hW64 _ (hRdLt 12), hE])))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
                    simp [BitVec.ult, hW64 _ (hRdLt 16), hD])))))
              · have hm12Reg80 := sfCursorTablesMem_to_region (m := m12) (by framecalc using hm12)
                have hm12RegCap : (region stRaw capSt ⋆
                    MultiHeapInv slabPtr regs2
                      ((AllocMap.empty.insert ab capAb).insert stRaw capSt) ⋆
                    sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                    region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
                    bytes filePtr bs ⋆ R) m12 := by
                  have hmg := sf_region_merge (a := stRaw) (n₁ := 80) (n₂ := capSt - 80)
                    hcapStFit (m := m12) (by framecalc using hm12Reg80)
                  rw [h80] at hmg; framecalc using hmg
                refine ⟨regs2, (AllocMap.empty.insert ab capAb).insert stRaw capSt,
                  sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                  region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
                  bytes filePtr bs ⋆ R, ?_⟩
                rw [ite_eq_right hstNe]
                refine ⟨capSt, by simp [AllocMap.insert], by framecalc using hm12RegCap,
                  fun regs3 m13 hgeom3 hm13 => ?_⟩
                have hEr : ((AllocMap.empty.insert ab capAb).insert stRaw capSt).erase stRaw =
                    AllocMap.empty.insert ab capAb := by
                  funext q
                  dsimp only [AllocMap.erase, AllocMap.insert]
                  by_cases hq : q = stRaw
                  · subst hq; simp only [↓reduceIte]; exact hliveNone.symm
                  · simp only [hq, ↓reduceIte]
                rw [hEr] at hm13
                apply hAfterDec m13
                have hEx : (PExHeap ⋆
                    (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                     region (ab + 88#64) (capAb - 88) ⋆ lkRtMetaMem slabPtr rm0 ⋆
                     bytes filePtr bs ⋆ R)) m13 :=
                  sf_sep_mono_left (fun _ hi => ⟨regs3, sameRegionsGeom_trans hgeom2 hgeom3, hi⟩)
                    (by framecalc using hm13)
                framecalc using hEx
  by_cases hh : hitsPtr = 0#64
  · rw [ite_eq_left hh]; exact hMain m (hm0_of_zero hh)
  · rw [ite_eq_right hh]
    rcases hHits with hz | ⟨oldH, Rh, hmH, hkH⟩
    · exact absurd hz hh
    · exact ⟨oldH, Rh, hmH, fun m0 hm0 => hMain m0 (hkH m0 hm0)⟩

end

private theorem lkSfFullWpBadHdr_std3_bundle : True := by
  let _ := @region_to_lkRtSlot
  let _ := @region_to_sfArenaBuf
  let _ := @sfArenaBufMem_to_region
  let _ := @region_to_sfCursorTables
  let _ := @sfCursorTablesMem_to_region
  let _ := @bytes_u32_cells_at
  let _ := @sfArenaSlab_calcNumPages_ge
  let _ := @sf_not_multiMayOom_single_region
  let _ := @sfCanonΓL1_has_mheap_init
  let _ := @sfCanonΓL1_has_mheap_add_region
  let _ := @sfCanonΓL1_has_mheap_malloc
  let _ := @sfCanonΓL1_has_mheap_free
  let _ := @sfCanonΓL1_has_rt_init
  let _ := @sfCanonΓL1_has_rt_add_region
  let _ := @sfCanonΓL1_has_rt_destroy
  let _ := @sfCanonΓL1_has_cur_u32
  let _ := @sfCanonΓL1_has_decode_file_short
  let _ := @sfCanonΓL1_has_decode_file_bad_hdr
  let _ := @lk_sf_check_arena_native_badHdr_core
  trivial

#assert_std3 lkSfFullWpBadHdr_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
