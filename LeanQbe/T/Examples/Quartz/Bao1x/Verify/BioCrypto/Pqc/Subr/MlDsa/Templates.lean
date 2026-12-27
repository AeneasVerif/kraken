/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataPqc
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsPqc
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA Relocatable Subroutine & `CodeTemplate` Structural Certificates
(`BioCrypto.Pqc.Subr.MlDsa.Templates`)

Kernel-checked (`by decide`, zero `sorry`, `<= std3`) `SubImageAt` and `CodeTemplate` structural
maps across the 103 Baochip-1x BIO ML-DSA (FIPS 204) firmware binaries:
1. Chunk-aware `O(subr.size)` `checkBioSubImageAt` / `checkBioTemplateAt` bridge to
   `KrakenKit.SubImageAt`, `KrakenKit.CodeMatchesTemplate`, and `BioIsa.bioCodeMatchesImage`
   (never flattening `.org` zero-gaps inside kernel reduction).
2. Parameterized self-DMA overlay & probe templates for all 9 overlay/probe binaries
   (`w6_overlay_c{0..3}`, `w6_ovl_probe`, `w5_ovl3_c{0..2}`, `w5_ovl3_probe`).
3. Full-binary `CodeTemplate (Fin 4)` for `w6_dz_1bio_c{0..3}` (6 patch sites) and relocatable
   `SubImageAt` maps for `eval_batch_{6,5,4}` across `w6_dz_1bio_c{0..3}` and `w7_dz_*_c{0..3}`,
   and `w5_dz3_4487_c{0..2}`.
4. Relocatable ML-DSA `q = 8380417` NTT/INTT butterfly maps (`.Lr4_ct`, `.Lr4_gs` across all 44
   `w7_{ver,rm,u}` binaries; `.Lr8_ct`, `.Lr8_gs` across all 40 radix-8 binaries; `r4_{ct,gs}3_core`
   and `mont_red_one` across all 7 `resident_1bio_v6` + `lane3_v5` binaries).
5. Kronecker `FNT-257` / `NTT-769` relocatable kernels (`swar_uplant`, `kmul_l6`, and 4-core
   `w7_{fnt257,ntt769}_nttc_c{0..3}` shared compute spans) and `Decompose`/`UseHint` spans.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-! ## 1. Chunk-Aware `BioCryptoImage` Byte/Word Bridge & `SubImageAt` Checker -/

/-- Exact little-endian `.text` byte image of a linked `BioCryptoImage`. -/
def bioImageTextBytes (img : BioCryptoImage) : ByteArray :=
  bioHalfwordsToBytes img.textHalfwords

/-- Exact little-endian `.text` 32-bit word stream of a linked `BioCryptoImage`. -/
def bioImageTextWords (img : BioCryptoImage) : List (BitVec 32) :=
  bioHalfwordsToWords img.textHalfwords

/-- Predicate: core IMEM `im` holds every `.text` word of `img` at word indices `0 .. len - 1`. -/
def BioImemLoaded (img : BioCryptoImage) (im : Imem) : Prop :=
  ∀ (i : Nat) (_ : i < (bioImageTextWords img).length),
    im.readWord (BitVec.ofNat 10 i) = (bioImageTextWords img)[i]

/-- Predicate: core IMEM `im` holds every `.text` word AND every `.rodata` word (starting at
word `img.rodataBase / 4`) of `img`. -/
def BioFullImemLoaded (img : BioCryptoImage) (im : Imem) : Prop :=
  BioImemLoaded img im ∧
  ∀ (i : Nat) (_ : i < img.rodataWords.length),
    im.readWord (BitVec.ofNat 10 (img.rodataBase / 4 + i)) = img.rodataWords[i]

/-- Chunk-aware halfword length of one `BioTextRegion` (never allocates `.haltTrap`). -/
def regionHwCount : BioTextRegion → Nat
  | .exec cs => cs.foldl (fun acc c => acc + c.length) 0
  | .haltTrap n => n
  | .inlinePool ws => 2 * ws.length

/-- Chunk-aware total `.text` halfword count of `rs`. -/
def regionsHwCount (rs : List BioTextRegion) : Nat :=
  rs.foldl (fun acc r => acc + regionHwCount r) 0

/-- Chunk-aware O(chunks + count) slice of `List (List (BitVec 16))` equal to
`(cs.flatten.drop skip).take count`. -/
def sliceChunksHws : List (List (BitVec 16)) → Nat → Nat → List (BitVec 16)
  | _, _, 0 => []
  | [], _, _ => []
  | c :: rest, skip, count =>
    if skip < c.length then
      let taken := (c.drop skip).take count
      taken ++ sliceChunksHws rest 0 (count - taken.length)
    else
      sliceChunksHws rest (skip - c.length) count

/-- Chunk-aware O(count) slice of one `BioTextRegion` equal to
`(r.toHalfwords.drop skip).take count`. -/
def sliceRegionHws : BioTextRegion → Nat → Nat → List (BitVec 16)
  | .exec cs, skip, count => sliceChunksHws cs skip count
  | .haltTrap n, skip, count => List.replicate (min count (n - skip)) 0x0000#16
  | .inlinePool ws, skip, count => ((ws.map word32ToHalfwords).flatten.drop skip).take count

/-- Chunk-aware O(regions + count) slice of `List BioTextRegion` equal to
`((regionsToHalfwords rs).drop skip).take count` (never expands skipped `.haltTrap`!). -/
def sliceRegionsHws : List BioTextRegion → Nat → Nat → List (BitVec 16)
  | _, _, 0 => []
  | [], _, _ => []
  | r :: rest, skip, count =>
    let n := regionHwCount r
    if skip < n then
      let taken := sliceRegionHws r skip count
      taken ++ sliceRegionsHws rest 0 (count - taken.length)
    else
      sliceRegionsHws rest (skip - n) count

/-- Expand a `List (BitVec 16)` to its little-endian `List UInt8` byte list (linear O(N)). -/
def hwsToUInt8List : List (BitVec 16) → List UInt8
  | [] => []
  | h :: rest =>
    UInt8.ofBitVec (h.extractLsb' 0 8) :: UInt8.ofBitVec (h.extractLsb' 8 8) :: hwsToUInt8List rest

/-- Extract an exact `ByteArray` slice `[startOff, endOff)` (even offsets) from `img`'s `.text`
in linear O(endOff - startOff) time without flattening `.haltTrap` regions. -/
def bioTextSliceBytes (img : BioCryptoImage) (startOff endOff : Nat) : ByteArray :=
  ByteArray.mk (hwsToUInt8List (sliceRegionsHws img.textRegions (startOff / 2)
    ((endOff - startOff) / 2))).toArray

/-- Apply one `(off, patch)` overlay to a byte list starting at index `idx` (linear O(N)). -/
def patchUInt8ListAux (off plen : Nat) (patch : ByteArray) : Nat → List UInt8 → List UInt8
  | _, [] => []
  | i, b :: rest =>
    let b' := if off ≤ i && i < off + plen then byteAt patch (i - off) else b
    b' :: patchUInt8ListAux off plen patch (i + 1) rest

/-- Apply a list of patch sites to a byte list in order (linear O(N * |patches|)). -/
def applyPatchesUInt8List (bs : List UInt8) (patches : List (Nat × ByteArray)) : List UInt8 :=
  patches.foldl (fun acc p => patchUInt8ListAux p.1 p.2.size p.2 0 acc) bs

/-- Kernel-decidable O(subr.size) checker for `SubImageAt (bioImageTextBytes img) subr 0#32
(BitVec.ofNat 32 subrOff)` (requires even `subrOff` and even `subr.size`). -/
def checkBioSubImageAt (img : BioCryptoImage) (subr : ByteArray) (subrOff : Nat) : Bool :=
  let nBytes := 2 * regionsHwCount img.textRegions
  decide (nBytes ≤ 2 ^ 32) && decide (subrOff < 2 ^ 32) &&
  decide (subrOff % 2 = 0) && decide (subr.size % 2 = 0) &&
  decide (subrOff + subr.size ≤ nBytes) &&
  (hwsToUInt8List (sliceRegionsHws img.textRegions (subrOff / 2) (subr.size / 2)) ==
    subr.data.toList)

/-- Kernel-decidable O(tmpl.base.size) checker for `CodeMatchesTemplate` (linear O(N)). -/
def checkBioTemplateAt {Param : Type} (img : BioCryptoImage) (t : CodeTemplate Param) (p : Param)
    (tmplOff : Nat) : Bool :=
  let nBytes := 2 * regionsHwCount img.textRegions
  decide (nBytes ≤ 2 ^ 32) && decide (tmplOff < 2 ^ 32) &&
  decide (tmplOff % 2 = 0) && decide (t.base.size % 2 = 0) &&
  decide (tmplOff + t.base.size ≤ nBytes) &&
  (hwsToUInt8List (sliceRegionsHws img.textRegions (tmplOff / 2) (t.base.size / 2)) ==
    applyPatchesUInt8List t.base.data.toList (t.patches p))

end

/-! ### Soundness of Chunk-Aware Checkers -/

private theorem foldl_add_length_eq {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (acc : Nat),
      xs.foldl (fun a x => a + f x) acc = acc + (xs.map f).sum
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_length_eq f xs]
    omega

private theorem regionHwCount_eq (r : BioTextRegion) :
    regionHwCount r = r.toHalfwords.length := by
  cases r with
  | exec cs =>
    simp only [regionHwCount, BioTextRegion.toHalfwords, List.length_flatten,
      foldl_add_length_eq List.length cs 0, Nat.zero_add]
  | haltTrap n => simp [regionHwCount, BioTextRegion.toHalfwords]
  | inlinePool ws =>
    simp only [regionHwCount, BioTextRegion.toHalfwords, List.length_flatten]
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.map_cons, word32ToHalfwords, List.length_cons, List.length_nil,
        List.sum_cons]
      omega

private theorem regionsHwCount_eq (rs : List BioTextRegion) :
    regionsHwCount rs = (regionsToHalfwords rs).length := by
  simp only [regionsHwCount, regionsToHalfwords, List.length_flatten,
    foldl_add_length_eq regionHwCount rs 0, Nat.zero_add]
  congr 1
  induction rs with
  | nil => rfl
  | cons r rest ih => simp [regionHwCount_eq, ih]

private theorem sliceChunksHws_eq :
    ∀ (cs : List (List (BitVec 16))) (skip count : Nat),
      sliceChunksHws cs skip count = (cs.flatten.drop skip).take count
  | _, _, 0 => by simp [sliceChunksHws]
  | [], _, _ + 1 => by simp [sliceChunksHws]
  | c :: rest, skip, count + 1 => by
    unfold sliceChunksHws
    simp only [List.flatten_cons]
    by_cases hk : skip < c.length
    · rw [ite_eq_left hk, List.drop_append_of_le_length (Nat.le_of_lt hk), List.take_append,
        sliceChunksHws_eq rest 0]
      simp only [List.drop_zero, List.length_take, List.length_drop]
      congr 1
      by_cases hle : count + 1 ≤ c.length - skip
      · rw [Nat.min_eq_left hle, Nat.sub_self, show count + 1 - (c.length - skip) = 0 by omega]
      · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
    · rw [ite_eq_right hk, List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_not_lt hk),
        List.nil_append, sliceChunksHws_eq rest]

private theorem sliceRegionHws_eq (r : BioTextRegion) (skip count : Nat) :
    sliceRegionHws r skip count = (r.toHalfwords.drop skip).take count := by
  cases r with
  | exec cs => exact sliceChunksHws_eq cs skip count
  | haltTrap n =>
    simp [sliceRegionHws, BioTextRegion.toHalfwords, List.drop_replicate, List.take_replicate]
  | inlinePool ws => rfl

private theorem sliceRegionsHws_eq :
    ∀ (rs : List BioTextRegion) (skip count : Nat),
      sliceRegionsHws rs skip count = ((regionsToHalfwords rs).drop skip).take count
  | _, _, 0 => by simp [sliceRegionsHws]
  | [], _, _ + 1 => by simp [sliceRegionsHws, regionsToHalfwords]
  | r :: rest, skip, count + 1 => by
    change (if skip < regionHwCount r then
        sliceRegionHws r skip (count + 1) ++
          sliceRegionsHws rest 0 (count + 1 - (sliceRegionHws r skip (count + 1)).length)
      else sliceRegionsHws rest (skip - regionHwCount r) (count + 1)) = _
    have hflat : regionsToHalfwords (r :: rest) = r.toHalfwords ++ regionsToHalfwords rest := rfl
    rw [hflat, regionHwCount_eq]
    by_cases hk : skip < r.toHalfwords.length
    · rw [ite_eq_left hk, List.drop_append_of_le_length (Nat.le_of_lt hk), List.take_append,
        sliceRegionHws_eq, sliceRegionsHws_eq rest 0]
      simp only [List.drop_zero, List.length_take, List.length_drop]
      congr 1
      by_cases hle : count + 1 ≤ r.toHalfwords.length - skip
      · rw [Nat.min_eq_left hle, Nat.sub_self,
          show count + 1 - (r.toHalfwords.length - skip) = 0 by omega]
      · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
    · rw [ite_eq_right hk, List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_not_lt hk),
        List.nil_append, sliceRegionsHws_eq rest]

private theorem hwsToUInt8List_getElem? (hws : List (BitVec 16)) (i : Nat) :
    (hwsToUInt8List hws)[i]? =
      match hws[i / 2]? with
      | none => none
      | some h =>
          some (UInt8.ofBitVec (if i % 2 = 0 then h.extractLsb' 0 8 else h.extractLsb' 8 8)) := by
  induction hws generalizing i with
  | nil => rfl
  | cons h rest ih =>
    unfold hwsToUInt8List
    match i with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have hd : (m + 2) / 2 = m / 2 + 1 := by omega
      have hm : (m + 2) % 2 = m % 2 := by omega
      simp only [List.getElem?_cons_succ, hd, hm, ih m]

private theorem pushHw_size (ba : ByteArray) (h : BitVec 16) :
    ((ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
      (UInt8.ofBitVec (h.extractLsb' 8 8))).size = ba.size + 2 := by
  simp [ByteArray.size_push]

private theorem foldl_pushHw_size (hws : List (BitVec 16)) (ba : ByteArray) :
    (hws.foldl (fun a h => (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
      (UInt8.ofBitVec (h.extractLsb' 8 8))) ba).size = ba.size + 2 * hws.length := by
  induction hws generalizing ba with
  | nil => simp
  | cons h rest ih =>
    simp only [List.foldl_cons, ih, pushHw_size, List.length_cons]
    omega

private theorem byteAt_push (ba : ByteArray) (b : UInt8) (i : Nat) :
    byteAt (ba.push b) i =
      if i < ba.size then byteAt ba i else if i = ba.size then b else 0 := by
  unfold byteAt
  by_cases h1 : i < ba.size
  · have h2 : i < (ba.push b).size := by simp [ByteArray.size_push]; omega
    rw [dite_eq_left h2, ite_eq_left h1, dite_eq_left h1]
    change (ba.data.push b)[i] = ba.data[i]
    exact Array.getElem_push_lt h1
  · by_cases h2 : i = ba.size
    · subst h2
      have hlt : ba.size < (ba.push b).size := by simp [ByteArray.size_push]
      rw [dite_eq_left hlt, ite_eq_right h1, ite_eq_left rfl]
      change (ba.data.push b)[ba.data.size] = b
      exact Array.getElem_push_eq
    · have hge : ¬ i < (ba.push b).size := by simp [ByteArray.size_push]; omega
      rw [dite_eq_right hge, ite_eq_right h1, ite_eq_right h2]

private theorem byteAt_foldl_pushHw (hws : List (BitVec 16)) (ba : ByteArray) (i : Nat) :
    byteAt (hws.foldl (fun a h => (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
      (UInt8.ofBitVec (h.extractLsb' 8 8))) ba) i =
      if i < ba.size then byteAt ba i
      else match hws[(i - ba.size) / 2]? with
        | none => 0
        | some h => UInt8.ofBitVec
            (if (i - ba.size) % 2 = 0 then h.extractLsb' 0 8 else h.extractLsb' 8 8) := by
  induction hws generalizing ba with
  | nil =>
    simp only [List.foldl_nil, List.getElem?_nil]
    by_cases h : i < ba.size
    · simp [h]
    · simp [byteAt, h]
  | cons h rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    let ba1 := (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
      (UInt8.ofBitVec (h.extractLsb' 8 8))
    have hs1 : ba1.size = ba.size + 2 := pushHw_size ba h
    change (if i < ba1.size then byteAt ba1 i else _) = _
    by_cases h0 : i < ba.size
    · have h1 : i < ba1.size := by omega
      rw [ite_eq_left h1, ite_eq_left h0]
      simp only [ba1, byteAt_push, ByteArray.size_push, show i < ba.size + 1 by omega, h0,
        ↓reduceIte]
    · rw [ite_eq_right h0]
      by_cases h1 : i = ba.size
      · subst h1
        rw [ite_eq_left (by omega)]
        simp only [ba1, byteAt_push, ByteArray.size_push, Nat.lt_add_one, Nat.lt_irrefl,
          ↓reduceIte, Nat.sub_self, Nat.zero_div, List.getElem?_cons_zero, Nat.zero_mod]
      · by_cases h2 : i = ba.size + 1
        · subst h2
          rw [ite_eq_left (by omega)]
          simp only [ba1, byteAt_push, ByteArray.size_push, Nat.lt_irrefl, ↓reduceIte,
            show ba.size + 1 - ba.size = 1 by omega, show (1 : Nat) / 2 = 0 by decide,
            List.getElem?_cons_zero, show (1 : Nat) % 2 = 1 by decide, Nat.one_ne_zero]
        · have hge : ¬ i < ba1.size := by omega
          rw [ite_eq_right hge, hs1]
          have hd : (i - ba.size) / 2 = (i - (ba.size + 2)) / 2 + 1 := by omega
          have hm : (i - ba.size) % 2 = (i - (ba.size + 2)) % 2 := by omega
          rw [hd, hm, List.getElem?_cons_succ]

private theorem bioImageTextBytes_size (img : BioCryptoImage) :
    (bioImageTextBytes img).size = 2 * regionsHwCount img.textRegions := by
  unfold bioImageTextBytes bioHalfwordsToBytes BioCryptoImage.textHalfwords
  rw [foldl_pushHw_size, ByteArray.size_empty, Nat.zero_add, regionsHwCount_eq]

private theorem byteAt_eq_data_toList_getD (ba : ByteArray) (i : Nat) :
    byteAt ba i = ba.data.toList.getD i 0 := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]
  by_cases h : i < ba.size
  · rw [dite_eq_left h, Array.getElem?_eq_getElem h]
    rfl
  · rw [dite_eq_right h, Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

private theorem patchUInt8ListAux_eq (off : Nat) (patch : ByteArray) (bs : List UInt8) (idx : Nat) :
    (patchUInt8ListAux off patch.size patch idx bs).length = bs.length ∧
    ∀ k < bs.length,
      (patchUInt8ListAux off patch.size patch idx bs)[k]? =
        some (if off ≤ idx + k ∧ idx + k < off + patch.size
              then byteAt patch (idx + k - off) else bs.getD k 0) := by
  induction bs generalizing idx with
  | nil => exact ⟨rfl, fun _ h => nomatch h⟩
  | cons b rest ih =>
    obtain ⟨hlen, hget⟩ := ih (idx + 1)
    refine ⟨by simp [patchUInt8ListAux, hlen], fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [patchUInt8ListAux, List.getElem?_cons_zero, Nat.add_zero, List.getD_cons_zero,
        Bool.and_eq_true, decide_eq_true_eq]
    | succ k' =>
      simp only [patchUInt8ListAux, List.getElem?_cons_succ, List.getD_cons_succ]
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget k' (Nat.lt_of_succ_lt_succ hk)

private theorem applyPatchesUInt8List_eq (base : ByteArray) (patches : List (Nat × ByteArray)) :
    applyPatchesUInt8List base.data.toList patches = (applyPatches base patches).data.toList := by
  have hgo : ∀ (ps : List (Nat × ByteArray)) (cur : ByteArray),
      ps.foldl (fun acc p => patchUInt8ListAux p.1 p.2.size p.2 0 acc) cur.data.toList =
        (ps.foldl (fun acc p => patchBytes acc p.1 p.2) cur).data.toList := by
    intro ps
    induction ps with
    | nil => exact fun _ => rfl
    | cons p rest ih =>
      intro cur
      simp only [List.foldl_cons]
      have h1 : patchUInt8ListAux p.1 p.2.size p.2 0 cur.data.toList =
          (patchBytes cur p.1 p.2).data.toList := by
        obtain ⟨hlen, hget⟩ := patchUInt8ListAux_eq p.1 p.2 cur.data.toList 0
        apply List.ext_getElem?
        intro k
        by_cases hk : k < cur.size
        · have hkL : k < cur.data.toList.length := by
            rw [Array.length_toList]; exact hk
          rw [hget k hkL]
          have hk' : k < (patchBytes cur p.1 p.2).size := by rw [patchBytes_size]; exact hk
          have hba : byteAt (patchBytes cur p.1 p.2) k = (patchBytes cur p.1 p.2).data[k] := by
            unfold byteAt
            rw [dite_eq_left hk']
            rfl
          rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hk')]
          change some _ = some ((patchBytes cur p.1 p.2).data[k])
          rw [← hba, byteAt_patchBytes, byteAt_eq_data_toList_getD cur k]
          simp only [Nat.zero_add, hk, true_and]
        · have hge1 : (patchUInt8ListAux p.1 p.2.size p.2 0 cur.data.toList).length ≤ k := by
            rw [hlen, Array.length_toList]
            exact Nat.le_of_not_lt hk
          have hge2 : (patchBytes cur p.1 p.2).data.toList.length ≤ k := by
            rw [Array.length_toList]
            have hsz := patchBytes_size cur p.1 p.2
            change (patchBytes cur p.1 p.2).size ≤ k
            omega
          rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
      rw [h1, ih]
  exact hgo patches base

private theorem subImageAt_of_sliceList_eq {img : BioCryptoImage} {subr : ByteArray}
    {subrOff : Nat}
    (hfit : 2 * regionsHwCount img.textRegions ≤ 2 ^ 32)
    (hoff32 : subrOff < 2 ^ 32)
    (hevenOff : subrOff % 2 = 0) (hevenSz : subr.size % 2 = 0)
    (hhi : subrOff + subr.size ≤ 2 * regionsHwCount img.textRegions)
    (heq : hwsToUInt8List (sliceRegionsHws img.textRegions (subrOff / 2) (subr.size / 2)) =
      subr.data.toList) :
    SubImageAt (bioImageTextBytes img) subr 0#32 (BitVec.ofNat 32 subrOff) := by
  have hsz := bioImageTextBytes_size img
  have htoNat : (BitVec.ofNat 32 subrOff).toNat = subrOff := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff32]
  refine ⟨by simpa [hsz] using hfit, by simp, by simpa [htoNat, hsz] using hhi, fun i hi => ?_⟩
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, htoNat]
  have hget := congrArg (fun l => l[i]?) heq
  rw [hwsToUInt8List_getElem?, sliceRegionsHws_eq,
    List.getElem?_take_of_lt (by omega), List.getElem?_drop] at hget
  have hrhs : subr.data.toList[i]? = some (byteAt subr i) := by
    rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hi)]
    unfold byteAt
    rw [dite_eq_left hi]
    rfl
  rw [hrhs] at hget
  unfold bioImageTextBytes bioHalfwordsToBytes BioCryptoImage.textHalfwords
  rw [byteAt_foldl_pushHw, ByteArray.size_empty, ite_eq_right (Nat.not_lt_zero _), Nat.sub_zero]
  have hd : (subrOff + i) / 2 = subrOff / 2 + i / 2 := by omega
  have hm : (subrOff + i) % 2 = i % 2 := by omega
  rw [hd, hm]
  cases h : (regionsToHalfwords img.textRegions)[subrOff / 2 + i / 2]? with
  | none => rw [h] at hget; cases hget
  | some hw =>
    rw [h] at hget
    injection hget

private theorem bioHalfwordsToWords_getElem :
    ∀ (hws : List (BitVec 16)) (w : Nat) (h : 2 * w + 1 < hws.length),
      ∃ hw : w < (bioHalfwordsToWords hws).length,
        (bioHalfwordsToWords hws)[w] =
          (hws[2 * w + 1]'h) ++ (hws[2 * w]'(by omega))
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | _ :: _ :: rest', 0, _ => ⟨by simp [bioHalfwordsToWords], rfl⟩
  | _ :: _ :: rest', w' + 1, hw =>
    let ⟨hw', heq⟩ := bioHalfwordsToWords_getElem rest' w' (by simp at hw; omega)
    ⟨by simp [bioHalfwordsToWords]; exact hw', by
      simp only [bioHalfwordsToWords, List.getElem_cons_succ]
      exact heq⟩

private theorem bioReadByte_local_of_imem (cid : CoreId) (sh : BioSharedState)
    (w : Nat) (lane : Nat) (hw : w < 1024) (hlane : lane < 4) :
    bioReadByte cid sh (BitVec.ofNat 32 (4 * w + lane)) =
      ((sh.imems.get cid).readWord (BitVec.ofNat 10 w)).extractLsb' (8 * lane) 8 := by
  have htop : ((BitVec.ofNat 32 (4 * w + lane) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
    wnf_omega
  have hidx : ((BitVec.ofNat 32 (4 * w + lane) &&& ~~~3#32).extractLsb' 2 10) =
      BitVec.ofNat 10 w := by wnf_omega
  have hl : ((BitVec.ofNat 32 (4 * w + lane)).extractLsb' 0 2).toNat = lane := by wnf_omega
  unfold bioReadByte bioReadWord32 routeAddr
  dsimp only
  rw [htop, hidx, hl]
  have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

@[expose] public section

/-- Bridge from `BioImemLoaded img (sh.imems.get cid)` to `bioCodeMatchesImage cid sh
(bioImageTextBytes img) 0#32` (requires even `.text` word count fitting in 4 KiB IMEM). -/
theorem bioCodeMatchesImage_of_imemLoaded (cid : CoreId) (sh : BioSharedState)
    (img : BioCryptoImage)
    (hfit : regionsHwCount img.textRegions ≤ 2048)
    (heven : regionsHwCount img.textRegions % 2 = 0)
    (hld : BioImemLoaded img (sh.imems.get cid)) :
    bioCodeMatchesImage cid sh (bioImageTextBytes img) 0#32 := by
  have hsz := bioImageTextBytes_size img
  have hlen : img.textHalfwords.length = regionsHwCount img.textRegions := by
    unfold BioCryptoImage.textHalfwords
    exact (regionsHwCount_eq img.textRegions).symm
  refine ⟨by rw [hsz]; simp; omega, fun off hoff => Or.inl (by
      rw [hsz] at hoff
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]
      omega),
    fun off hoff => ?_⟩
  rw [hsz] at hoff
  have hwLt : off / 4 < 1024 := by omega
  have h2w : 2 * (off / 4) + 1 < img.textHalfwords.length := by omega
  obtain ⟨hwLen, hword⟩ := bioHalfwordsToWords_getElem img.textHalfwords (off / 4) h2w
  have haddr : 0#32 + BitVec.ofNat 32 off = BitVec.ofNat 32 (4 * (off / 4) + off % 4) := by
    rw [BitVec.zero_add, show 4 * (off / 4) + off % 4 = off by omega]
  rw [haddr, bioReadByte_local_of_imem cid sh (off / 4) (off % 4) hwLt (by omega),
    hld (off / 4) hwLen]
  change (bioHalfwordsToWords img.textHalfwords)[off / 4].extractLsb' (8 * (off % 4)) 8 = _
  rw [hword]
  unfold bioImageTextBytes bioHalfwordsToBytes
  rw [byteAt_foldl_pushHw, ByteArray.size_empty, ite_eq_right (Nat.not_lt_zero _), Nat.sub_zero]
  have hlane : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases hlane with h0 | h1 | h2 | h3
  · rw [h0, show off / 2 = 2 * (off / 4) by omega, show off % 2 = 0 by omega,
      List.getElem?_eq_getElem (by omega)]
    dsimp only [UInt8.toBitVec_ofBitVec, ↓reduceIte]
    generalize img.textHalfwords[2 * (off / 4) + 1] = hi
    generalize img.textHalfwords[2 * (off / 4)] = lo
    wnf_bv
  · rw [h1, show off / 2 = 2 * (off / 4) by omega, show off % 2 = 1 by omega,
      List.getElem?_eq_getElem (by omega)]
    dsimp only [UInt8.toBitVec_ofBitVec, Nat.one_ne_zero, ↓reduceIte]
    generalize img.textHalfwords[2 * (off / 4) + 1] = hi
    generalize img.textHalfwords[2 * (off / 4)] = lo
    wnf_bv
  · rw [h2, show off / 2 = 2 * (off / 4) + 1 by omega, show off % 2 = 0 by omega,
      List.getElem?_eq_getElem (by omega)]
    dsimp only [UInt8.toBitVec_ofBitVec, ↓reduceIte]
    generalize img.textHalfwords[2 * (off / 4) + 1] = hi
    generalize img.textHalfwords[2 * (off / 4)] = lo
    wnf_bv
  · rw [h3, show off / 2 = 2 * (off / 4) + 1 by omega, show off % 2 = 1 by omega,
      List.getElem?_eq_getElem (by omega)]
    dsimp only [UInt8.toBitVec_ofBitVec, Nat.one_ne_zero, ↓reduceIte]
    generalize img.textHalfwords[2 * (off / 4) + 1] = hi
    generalize img.textHalfwords[2 * (off / 4)] = lo
    wnf_bv

end

@[expose] public section

/-- Soundness of linear `O(subr.size)` `checkBioSubImageAt`. -/
theorem subImageAt_of_checkBio {img : BioCryptoImage} {subr : ByteArray} {subrOff : Nat}
    (h : checkBioSubImageAt img subr subrOff = true) :
    SubImageAt (bioImageTextBytes img) subr 0#32 (BitVec.ofNat 32 subrOff) := by
  unfold checkBioSubImageAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact subImageAt_of_sliceList_eq h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2

/-- Soundness of linear `O(tmpl.base.size)` `checkBioTemplateAt`. -/
theorem codeMatchesTemplate_of_checkBio {Param : Type} {img : BioCryptoImage}
    {t : CodeTemplate Param} {p : Param} {tmplOff : Nat}
    (h : checkBioTemplateAt img t p tmplOff = true) :
    CodeMatchesTemplate (bioImageTextBytes img) 0#32 (BitVec.ofNat 32 tmplOff) t p := by
  unfold checkBioTemplateAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hsz : (t.instantiate p).size = t.base.size := applyPatches_size t.base (t.patches p)
  exact subImageAt_of_sliceList_eq h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2
    (hsz ▸ h.1.1.2) (hsz ▸ h.1.2) (by rw [hsz, h.2, applyPatchesUInt8List_eq]; rfl)

/-! ## 2. Self-DMA Overlay & Probe Templates (All 9 Overlay/Probe Binaries) -/

/-- Canonical 56-byte Core-0 self-DMA overlay loader shared byte-for-byte between
`w6_overlay_c0` (`@ 0x0eb8`) and `w5_ovl3_c0` (`@ 0x0fc0`). -/
def ovlC0LoaderSubr : ByteArray := ByteArray.mk #[
  0xc2, 0x85, 0x7e, 0x84, 0xae, 0x88, 0x01, 0x45, 0x63, 0x86, 0x05, 0x02, 0x42, 0x86, 0xb2,
  0x88, 0x10, 0xc1, 0x42, 0x86, 0xb2, 0x88, 0x50, 0xc1, 0x42, 0x86, 0xb2, 0x88, 0x10, 0xc5,
  0x42, 0x86, 0xb2, 0x88, 0x50, 0xc5, 0x13, 0x05, 0x05, 0x01, 0xe3, 0x12, 0xb5, 0xfe, 0x7e,
  0x85, 0x01, 0x8d, 0x67, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 ]

/-- Parameterized 48-byte middle-core relay loader template (`isCore2 = false` → `w6_overlay_c1`
`x17→x18`; `isCore2 = true` → `w6_overlay_c2` `x18→x19`). -/
def w6OvlMidLoaderTmpl : CodeTemplate Bool :=
  { base := ByteArray.mk #[
      0xc6, 0x85, 0x2e, 0x89, 0x01, 0x45, 0x9d, 0xc1, 0x46, 0x86, 0x32, 0x89, 0x10, 0xc1, 0x46,
      0x86, 0x32, 0x89, 0x50, 0xc1, 0x46, 0x86, 0x32, 0x89, 0x10, 0xc5, 0x46, 0x86, 0x32, 0x89,
      0x50, 0xc5, 0x13, 0x05, 0x05, 0x01, 0xe3, 0x12, 0xb5, 0xfe, 0x67, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00 ]
    patches := fun isC2 =>
      let rx : BitVec 16 := if isC2 then 0x0004#16 else 0x0000#16
      let tx : BitVec 16 := if isC2 then 0x0080#16 else 0x0000#16
      [ patchHalf16 0x00 (0x85c6#16 + rx), patchHalf16 0x02 (0x892e#16 + tx)
      , patchHalf16 0x08 (0x8646#16 + rx), patchHalf16 0x0a (0x8932#16 + tx)
      , patchHalf16 0x0e (0x8646#16 + rx), patchHalf16 0x10 (0x8932#16 + tx)
      , patchHalf16 0x14 (0x8646#16 + rx), patchHalf16 0x16 (0x8932#16 + tx)
      , patchHalf16 0x1a (0x8646#16 + rx), patchHalf16 0x1c (0x8932#16 + tx) ] }

/-- Parameterized 40-byte tail-core sink loader template (`isX19 = true` → `w6_overlay_c3`
`@ 0x0eb8` reading `x19`; `isX19 = false` → `w5_ovl3_c2` `@ 0x0fc0` reading `x18`). -/
def ovlTailLoaderTmpl : CodeTemplate Bool :=
  { base := ByteArray.mk #[
      0xca, 0x85, 0x01, 0x45, 0x63, 0x80, 0x05, 0x02, 0x4a, 0x86, 0x10, 0xc1, 0x4a, 0x86, 0x50,
      0xc1, 0x4a, 0x86, 0x10, 0xc5, 0x4a, 0x86, 0x50, 0xc5, 0x13, 0x05, 0x05, 0x01, 0xe3, 0x16,
      0xb5, 0xfe, 0x67, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 ]
    patches := fun isX19 =>
      let rx : BitVec 16 := if isX19 then 0x0004#16 else 0x0000#16
      [ patchHalf16 0x00 (0x85ca#16 + rx), patchHalf16 0x08 (0x864a#16 + rx)
      , patchHalf16 0x0c (0x864a#16 + rx), patchHalf16 0x10 (0x864a#16 + rx)
      , patchHalf16 0x14 (0x864a#16 + rx) ] }

/-- Canonical 52-byte `w5_ovl3_c1` middle-core relay loader (`@ 0x0fc0`). -/
def w5Ovl3C1LoaderSubr : ByteArray := ByteArray.mk #[
  0xc6, 0x85, 0x2e, 0x89, 0x01, 0x45, 0x01, 0x00, 0x63, 0x84, 0x05, 0x02, 0x46, 0x86, 0x32,
  0x89, 0x10, 0xc1, 0x46, 0x86, 0x32, 0x89, 0x50, 0xc1, 0x46, 0x86, 0x32, 0x89, 0x10, 0xc5,
  0x46, 0x86, 0x32, 0x89, 0x50, 0xc5, 0x13, 0x05, 0x05, 0x01, 0xe3, 0x12, 0xb5, 0xfe, 0x67,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 ]

/-- Complete 64-byte `w6_ovl_probe` and 16-byte `w5_ovl3_probe` binaries, plus their pure
compute slices (`w5Ovl3ProbeBodySubr`, `w6OvlProbePrefixSubr`, `w6OvlProbeSuffixSubr`). -/
def w6OvlProbeSubr : ByteArray := ByteArray.mk #[
  0x37, 0x16, 0x00, 0x00, 0x13, 0x06, 0x86, 0xef, 0x83, 0x26, 0x06, 0x00, 0x03, 0x27, 0x46,
  0x10, 0x63, 0x0e, 0xb5, 0x00, 0x13, 0x08, 0x05, 0x00, 0x13, 0x88, 0x06, 0x00, 0x13, 0x08,
  0x07, 0x00, 0x93, 0x07, 0xa0, 0x0f, 0x93, 0x87, 0xf7, 0xff, 0xe3, 0x9e, 0x07, 0xfe, 0xb7,
  0x10, 0x00, 0x00, 0x93, 0x80, 0x80, 0xeb, 0x67, 0x80, 0x00, 0x00, 0x13, 0x00, 0x00, 0x00,
  0x13, 0x00, 0x00, 0x00 ]

def w5Ovl3ProbeSubr : ByteArray := ByteArray.mk #[
  0xb7, 0x15, 0x00, 0x00, 0x93, 0x85, 0x05, 0x80, 0x23, 0xa0, 0xa5, 0x00, 0x00, 0x00, 0x00,
  0x00 ]

def w5Ovl3ProbeBodySubr : ByteArray := ByteArray.mk #[
  0xb7, 0x15, 0x00, 0x00, 0x93, 0x85, 0x05, 0x80, 0x23, 0xa0, 0xa5, 0x00 ]

def w6OvlProbePrefixSubr : ByteArray := ByteArray.mk #[
  0x37, 0x16, 0x00, 0x00, 0x13, 0x06, 0x86, 0xef, 0x83, 0x26, 0x06, 0x00, 0x03, 0x27, 0x46,
  0x10, 0x63, 0x0e, 0xb5, 0x00 ]

def w6OvlProbeSuffixSubr : ByteArray := ByteArray.mk #[
  0x93, 0x07, 0xa0, 0x0f, 0x93, 0x87, 0xf7, 0xff, 0xe3, 0x9e, 0x07, 0xfe, 0xb7, 0x10, 0x00,
  0x00, 0x93, 0x80, 0x80, 0xeb, 0x67, 0x80, 0x00, 0x00 ]

/-- All 9 self-DMA overlay & probe binaries match their exact `SubImageAt` / `CodeTemplate`
structural maps (`by decide`). -/
theorem mlDsa_overlay_all9_templates :
    SubImageAt (bioImageTextBytes w6_overlay_c0) ovlC0LoaderSubr 0#32 0x0eb8#32 ∧
    CodeMatchesTemplate (bioImageTextBytes w6_overlay_c1) 0#32 0x0eb8#32 w6OvlMidLoaderTmpl false ∧
    CodeMatchesTemplate (bioImageTextBytes w6_overlay_c2) 0#32 0x0eb8#32 w6OvlMidLoaderTmpl true ∧
    CodeMatchesTemplate (bioImageTextBytes w6_overlay_c3) 0#32 0x0eb8#32 ovlTailLoaderTmpl true ∧
    SubImageAt (bioImageTextBytes w6_ovl_probe) w6OvlProbeSubr 0#32 0x0000#32 ∧
    SubImageAt (bioImageTextBytes w5_ovl3_c0) ovlC0LoaderSubr 0#32 0x0fc0#32 ∧
    SubImageAt (bioImageTextBytes w5_ovl3_c1) w5Ovl3C1LoaderSubr 0#32 0x0fc0#32 ∧
    CodeMatchesTemplate (bioImageTextBytes w5_ovl3_c2) 0#32 0x0fc0#32 ovlTailLoaderTmpl false ∧
    SubImageAt (bioImageTextBytes w5_ovl3_probe) w5Ovl3ProbeSubr 0#32 0x0000#32 :=
  ⟨subImageAt_of_checkBio (by decide), codeMatchesTemplate_of_checkBio (by decide),
   codeMatchesTemplate_of_checkBio (by decide), codeMatchesTemplate_of_checkBio (by decide),
   subImageAt_of_checkBio (by decide), subImageAt_of_checkBio (by decide),
   subImageAt_of_checkBio (by decide), codeMatchesTemplate_of_checkBio (by decide),
   subImageAt_of_checkBio (by decide)⟩

/-! ## 3. Danger-Zone Templates (`w6_dz_1bio_c{0..3}`, `w7_dz_{4487,65}_c{0..3}`, `w5_dz3`) -/

/-- Exact 460-byte full-binary `CodeTemplate (Fin 4)` for `w6_dz_1bio_c{0..3}`:
only 6 instruction patch sites across all 4 cores (FIFO `x16+c` + private HW FIFO-empty event
`ev[24 + 2*c]`); the 284-byte `eval_batch_6` kernel at `0x00b0` is 100% unpatched! -/
def w6Dz1BioTemplate : CodeTemplate (Fin 4) :=
  { base := bioTextSliceBytes w6_dz_1bio_c0 0x0000 0x01cc
    patches := fun c =>
      let c32 : BitVec 32 := BitVec.ofNat 32 c.val
      let c16 : BitVec 16 := BitVec.ofNat 16 c.val
      [ patchWord32 0x0c (0x00080493#32 + (c32 <<< 15))
      , patchWord32 0x50 (0x00080413#32 + (c32 <<< 15))
      , patchHalf16 0x62 (0x882a#16 + (c16 <<< 7))
      , patchWord32 0x64 ((1#32 <<< (24 + 2 * c.val)) ||| 0x00000737#32)
      , patchWord32 0x90 (0x00080413#32 + (c32 <<< 15))
      , patchHalf16 0xac (0x8822#16 + (c16 <<< 7)) ] }

/-- Indexed lookup for the 4 `w6_dz_1bio_c{0..3}` binaries. -/
def w6Dz1BioImg : Fin 4 → BioCryptoImage
  | ⟨0, _⟩ => w6_dz_1bio_c0
  | ⟨1, _⟩ => w6_dz_1bio_c1
  | ⟨2, _⟩ => w6_dz_1bio_c2
  | ⟨3, _⟩ => w6_dz_1bio_c3

/-- Standalone 284-byte `eval_batch_6` kernel shared identically by all 4 `w6_dz_1bio_c{0..3}`. -/
def w6DzEvalBatch6Subr : ByteArray := ByteArray.mk #[
  0x83, 0xa1, 0x07, 0x00, 0x03, 0xa2, 0x87, 0x00, 0x83, 0xa2, 0x07, 0x01, 0x03, 0xa3, 0x87,
  0x01, 0x83, 0xa3, 0x07, 0x02, 0x23, 0x20, 0x11, 0x02, 0x80, 0x57, 0xc4, 0x43, 0xc8, 0x47,
  0xcc, 0x4b, 0xd0, 0x4f, 0xd4, 0x53, 0xd8, 0x57, 0x3c, 0x10, 0x22, 0x4d, 0x3e, 0x9d, 0x63,
  0x8c, 0xa7, 0x05, 0x83, 0xc0, 0x07, 0x00, 0x93, 0x87, 0x17, 0x00, 0xb3, 0x8d, 0x11, 0x40,
  0x83, 0x8d, 0x0d, 0x00, 0xb3, 0x84, 0xb4, 0x01, 0xb3, 0x0d, 0x12, 0x40, 0x83, 0x8d, 0x0d,
  0x00, 0x33, 0x05, 0xb5, 0x01, 0xb3, 0x8d, 0x12, 0x40, 0x83, 0x8d, 0x0d, 0x00, 0xb3, 0x85,
  0xb5, 0x01, 0xb3, 0x0d, 0x13, 0x40, 0x83, 0x8d, 0x0d, 0x00, 0x33, 0x06, 0xb6, 0x01, 0xb3,
  0x8d, 0x13, 0x40, 0x83, 0x8d, 0x0d, 0x00, 0xb3, 0x86, 0xb6, 0x01, 0xb3, 0x0d, 0x14, 0x40,
  0x83, 0x8d, 0x0d, 0x00, 0x33, 0x07, 0xb7, 0x01, 0xe3, 0x98, 0xa7, 0xfb, 0x32, 0x4d, 0x3e,
  0x9d, 0x63, 0x8c, 0xa7, 0x05, 0x83, 0xc0, 0x07, 0x00, 0x93, 0x87, 0x17, 0x00, 0xb3, 0x8d,
  0x11, 0x40, 0x83, 0x8d, 0x0d, 0x00, 0xb3, 0x84, 0xb4, 0x41, 0xb3, 0x0d, 0x12, 0x40, 0x83,
  0x8d, 0x0d, 0x00, 0x33, 0x05, 0xb5, 0x41, 0xb3, 0x8d, 0x12, 0x40, 0x83, 0x8d, 0x0d, 0x00,
  0xb3, 0x85, 0xb5, 0x41, 0xb3, 0x0d, 0x13, 0x40, 0x83, 0x8d, 0x0d, 0x00, 0x33, 0x06, 0xb6,
  0x41, 0xb3, 0x8d, 0x13, 0x40, 0x83, 0x8d, 0x0d, 0x00, 0xb3, 0x86, 0xb6, 0x41, 0xb3, 0x0d,
  0x14, 0x40, 0x83, 0x8d, 0x0d, 0x00, 0x33, 0x07, 0xb7, 0x41, 0xe3, 0x98, 0xa7, 0xfb, 0xe2,
  0x40, 0x72, 0x4d, 0x92, 0x47, 0x86, 0x94, 0x06, 0x95, 0x86, 0x95, 0x06, 0x96, 0x86, 0x96,
  0x06, 0x97, 0x82, 0x50, 0x33, 0xb4, 0xa4, 0x01, 0xb3, 0x34, 0xa5, 0x01, 0x33, 0xb5, 0xa5,
  0x01, 0xb3, 0x35, 0xa6, 0x01, 0x33, 0xb6, 0xa6, 0x01, 0xb3, 0x36, 0xa7, 0x01, 0xe1, 0x8f,
  0xe5, 0x8f, 0xe9, 0x8f, 0xed, 0x8f, 0xf1, 0x8f, 0xf5, 0x8f, 0x3e, 0xc2, 0x82, 0x80 ]

/-- Standalone 320-byte `eval_batch_6`, 184-byte `eval_batch_5`, and 164-byte `eval_batch_4`
kernels shared identically across all 8 `w7_dz_{4487,65}_c{0..3}` binaries. -/
def w7DzEvalBatch6Subr : ByteArray := bioTextSliceBytes w7_dz_4487_c0 0x013c 0x027c
def w7DzEvalBatch5Subr : ByteArray := bioTextSliceBytes w7_dz_4487_c0 0x027c 0x0334
def w7DzEvalBatch4Subr : ByteArray := bioTextSliceBytes w7_dz_4487_c0 0x0334 0x03d8

/-- Exact full-binary `CodeTemplate (Fin 4)` certification for all 4 `w6_dz_1bio_c{0..3}`
binaries, plus `eval_batch_6` sub-image framing. -/
private theorem fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

theorem w6_dz_1bio_matches_template (c : Fin 4) :
    CodeMatchesTemplate (bioImageTextBytes (w6Dz1BioImg c)) 0#32 0x0000#32 w6Dz1BioTemplate c ∧
    SubImageAt (bioImageTextBytes (w6Dz1BioImg c)) w6DzEvalBatch6Subr 0#32 0x00b0#32 := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    exact ⟨codeMatchesTemplate_of_checkBio (by decide +kernel),
      subImageAt_of_checkBio (by decide +kernel)⟩

/-- Exact `SubImageAt` certification of `w7DzEvalBatch{6,5,4}` across all 8
`w7_dz_{4487,65}_c{0..3}` binaries. -/
def w7DzBatch6Entries : List (BioCryptoImage × Nat) :=
  [ (w7_dz_4487_c0, 0x013c), (w7_dz_4487_c1, 0x011c), (w7_dz_4487_c2, 0x012c),
    (w7_dz_4487_c3, 0x0124), (w7_dz_65_c0, 0x0118), (w7_dz_65_c1, 0x00f8),
    (w7_dz_65_c2, 0x0108), (w7_dz_65_c3, 0x0100) ]

def w7DzBatch5Entries : List (BioCryptoImage × Nat) :=
  [ (w7_dz_4487_c0, 0x027c), (w7_dz_4487_c1, 0x025c), (w7_dz_4487_c2, 0x026c),
    (w7_dz_4487_c3, 0x0264), (w7_dz_65_c0, 0x0258), (w7_dz_65_c1, 0x0238),
    (w7_dz_65_c2, 0x0248), (w7_dz_65_c3, 0x0240) ]

def w7DzBatch4Entries : List (BioCryptoImage × Nat) :=
  [ (w7_dz_4487_c0, 0x0334), (w7_dz_4487_c1, 0x0314), (w7_dz_4487_c2, 0x0324),
    (w7_dz_4487_c3, 0x031c) ]

theorem w7_dz_evalBatch_subimages :
    (∀ e ∈ w7DzBatch6Entries,
      SubImageAt (bioImageTextBytes e.1) w7DzEvalBatch6Subr 0#32 (BitVec.ofNat 32 e.2)) ∧
    (∀ e ∈ w7DzBatch5Entries,
      SubImageAt (bioImageTextBytes e.1) w7DzEvalBatch5Subr 0#32 (BitVec.ofNat 32 e.2)) ∧
    (∀ e ∈ w7DzBatch4Entries,
      SubImageAt (bioImageTextBytes e.1) w7DzEvalBatch4Subr 0#32 (BitVec.ofNat 32 e.2)) :=
  ⟨fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show w7DzBatch6Entries.all
        (fun x => checkBioSubImageAt x.1 w7DzEvalBatch6Subr x.2) = true by decide +kernel) _ h),
   fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show w7DzBatch5Entries.all
        (fun x => checkBioSubImageAt x.1 w7DzEvalBatch5Subr x.2) = true by decide +kernel) _ h),
   fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show w7DzBatch4Entries.all
        (fun x => checkBioSubImageAt x.1 w7DzEvalBatch4Subr x.2) = true by decide +kernel) _ h)⟩

/-! ## 4. ML-DSA `q = 8380417` NTT / INTT Relocatable Butterfly Subroutines (51 Binaries) -/

/-- Canonical 112-byte radix-4 CT butterfly (`.Lr4_ct`), 148-byte radix-8 CT butterfly (`.Lr8_ct`),
116-byte radix-4 GS butterfly (`.Lr4_gs`), and 152-byte radix-8 GS butterfly (`.Lr8_gs`) —
extracted once from `w7_ver44_c0` and shared byte-for-byte across 44/40 ML-DSA binaries! -/
def mldsaR4CtSubr : ByteArray := ByteArray.mk #[
  0x03, 0x27, 0x06, 0x00, 0xb3, 0x07, 0xd7, 0x02, 0xb3, 0x9d, 0xe4, 0x02, 0xb3, 0x84, 0xf4,
  0x02, 0xb3, 0x94, 0xa4, 0x03, 0xb3, 0x8d, 0x9d, 0x40, 0xb3, 0x84, 0xb3, 0x41, 0xb3, 0x83,
  0xb3, 0x01, 0xb3, 0x1d, 0xe5, 0x02, 0x33, 0x05, 0xf5, 0x02, 0x33, 0x15, 0xa5, 0x03, 0xb3,
  0x8d, 0xad, 0x40, 0x33, 0x05, 0xb4, 0x41, 0x6e, 0x94, 0x58, 0x42, 0xb3, 0x07, 0xd7, 0x02,
  0xb3, 0x1d, 0xe4, 0x02, 0x33, 0x04, 0xf4, 0x02, 0x33, 0x14, 0xa4, 0x03, 0xb3, 0x8d, 0x8d,
  0x40, 0x33, 0x84, 0xb3, 0x41, 0xee, 0x93, 0x18, 0x46, 0xb3, 0x07, 0xd7, 0x02, 0xb3, 0x1d,
  0xe5, 0x02, 0x33, 0x05, 0xf5, 0x02, 0x33, 0x15, 0xa5, 0x03, 0xb3, 0x8d, 0xad, 0x40, 0x33,
  0x85, 0xb4, 0x41, 0xee, 0x94, 0x82, 0x80 ]

def mldsaR8CtSubr : ByteArray := ByteArray.mk #[
  0x06, 0xc6, 0x18, 0x42, 0xb3, 0x07, 0xd7, 0x02, 0xb3, 0x9d, 0xe3, 0x02, 0xb3, 0x83, 0xf3,
  0x02, 0xb3, 0x93, 0xa3, 0x03, 0xb3, 0x8d, 0x7d, 0x40, 0xb3, 0x83, 0xb1, 0x41, 0xb3, 0x81,
  0xb1, 0x01, 0xb3, 0x1d, 0xe4, 0x02, 0x33, 0x04, 0xf4, 0x02, 0x33, 0x14, 0xa4, 0x03, 0xb3,
  0x8d, 0x8d, 0x40, 0x33, 0x04, 0xb2, 0x41, 0x33, 0x02, 0xb2, 0x01, 0xb3, 0x9d, 0xe4, 0x02,
  0xb3, 0x84, 0xf4, 0x02, 0xb3, 0x94, 0xa4, 0x03, 0xb3, 0x8d, 0x9d, 0x40, 0xb3, 0x84, 0xb2,
  0x41, 0xb3, 0x82, 0xb2, 0x01, 0xb3, 0x1d, 0xe5, 0x02, 0x33, 0x05, 0xf5, 0x02, 0x33, 0x15,
  0xa5, 0x03, 0xb3, 0x8d, 0xad, 0x40, 0x33, 0x05, 0xb3, 0x41, 0x6e, 0x93, 0x41, 0x06, 0x25,
  0x37, 0x1e, 0xc8, 0x22, 0xca, 0x26, 0xcc, 0x2a, 0xce, 0x8e, 0x83, 0x12, 0x84, 0x96, 0x84,
  0x1a, 0x85, 0x51, 0x16, 0x11, 0x3f, 0x9e, 0x81, 0x22, 0x82, 0xa6, 0x82, 0x2a, 0x83, 0xc2,
  0x43, 0x52, 0x44, 0xe2, 0x44, 0x72, 0x45, 0xb2, 0x40, 0x71, 0x16, 0x82, 0x80 ]

def mldsaR4GsSubr : ByteArray := ByteArray.mk #[
  0x03, 0x27, 0x86, 0x00, 0xb3, 0x07, 0xd7, 0x02, 0xb3, 0x0d, 0x74, 0x40, 0xb3, 0x83, 0x83,
  0x00, 0x33, 0x94, 0xed, 0x02, 0xb3, 0x8d, 0xfd, 0x02, 0xb3, 0x9d, 0xad, 0x03, 0x33, 0x04,
  0xb4, 0x41, 0xb3, 0x0d, 0x95, 0x40, 0xaa, 0x94, 0x58, 0x42, 0xb3, 0x07, 0xd7, 0x02, 0x33,
  0x95, 0xed, 0x02, 0xb3, 0x8d, 0xfd, 0x02, 0xb3, 0x9d, 0xad, 0x03, 0x33, 0x05, 0xb5, 0x41,
  0xb3, 0x8d, 0x74, 0x40, 0xa6, 0x93, 0x18, 0x42, 0xb3, 0x07, 0xd7, 0x02, 0xb3, 0x94, 0xed,
  0x02, 0xb3, 0x8d, 0xfd, 0x02, 0xb3, 0x9d, 0xad, 0x03, 0xb3, 0x84, 0xb4, 0x41, 0xb3, 0x0d,
  0x85, 0x40, 0x33, 0x04, 0xa4, 0x00, 0x33, 0x95, 0xed, 0x02, 0xb3, 0x8d, 0xfd, 0x02, 0xb3,
  0x9d, 0xad, 0x03, 0x33, 0x05, 0xb5, 0x41, 0x67, 0x80, 0x00, 0x00 ]

def mldsaR8GsSubr : ByteArray := ByteArray.mk #[
  0x23, 0x26, 0x11, 0x00, 0x11, 0x06, 0x59, 0x37, 0x1e, 0xc8, 0x22, 0xca, 0x26, 0xcc, 0x2a,
  0xce, 0x8e, 0x83, 0x12, 0x84, 0x96, 0x84, 0x1a, 0x85, 0x31, 0x06, 0x8d, 0x3f, 0x9e, 0x81,
  0x22, 0x82, 0xa6, 0x82, 0x2a, 0x83, 0xc2, 0x43, 0x52, 0x44, 0xe2, 0x44, 0x72, 0x45, 0x41,
  0x16, 0x18, 0x42, 0xb3, 0x07, 0xd7, 0x02, 0xb3, 0x8d, 0x33, 0x40, 0xb3, 0x81, 0x71, 0x00,
  0xb3, 0x93, 0xed, 0x02, 0xb3, 0x8d, 0xfd, 0x02, 0xb3, 0x9d, 0xad, 0x03, 0xb3, 0x83, 0xb3,
  0x41, 0xb3, 0x0d, 0x44, 0x40, 0x33, 0x02, 0x82, 0x00, 0x33, 0x94, 0xed, 0x02, 0xb3, 0x8d,
  0xfd, 0x02, 0xb3, 0x9d, 0xad, 0x03, 0x33, 0x04, 0xb4, 0x41, 0xb3, 0x8d, 0x54, 0x40, 0xb3,
  0x82, 0x92, 0x00, 0xb3, 0x94, 0xed, 0x02, 0xb3, 0x8d, 0xfd, 0x02, 0xb3, 0x9d, 0xad, 0x03,
  0xb3, 0x84, 0xb4, 0x41, 0xb3, 0x0d, 0x65, 0x40, 0x33, 0x03, 0xa3, 0x00, 0x33, 0x95, 0xed,
  0x02, 0xb3, 0x8d, 0xfd, 0x02, 0xb3, 0x9d, 0xad, 0x03, 0x33, 0x05, 0xb5, 0x41, 0xb2, 0x40,
  0x82, 0x80 ]

/-- Contiguous 528-byte combined `.Lr4_ct + .Lr8_ct + .Lr4_gs + .Lr8_gs` radix-8 NTT/INTT
butterfly library shared byte-for-byte across all 40 radix-8 ML-DSA binaries. -/
def mldsaR8AllSubr : ByteArray := bioTextSliceBytes w7_ver44_c0 0x0588 0x0798

/-- Contiguous 228-byte `.Lr4_ct + .Lr4_gs` radix-4 NTT/INTT butterfly library shared
byte-for-byte across all 4 `w7_ver87_c{0..3}` binaries. -/
def mldsaVer87R4Subr : ByteArray := bioTextSliceBytes w7_ver87_c0 0x0498 0x057c

/-- All 40 radix-8 ML-DSA binaries (`w7_ver{44,65}_c{0..3}`, `w7_rm{44,65,87}_{i32,ovl}_c{0..3}`,
`w7_u{44,65}_sign_c{0..3}`) and the exact byte offset of `mldsaR8AllSubr`. -/
def mldsaR8AllEntries : List (BioCryptoImage × Nat) :=
  [ (w7_ver44_c0, 0x0588), (w7_ver44_c1, 0x0588), (w7_ver44_c2, 0x059c), (w7_ver44_c3, 0x056c)
  , (w7_ver65_c0, 0x04ec), (w7_ver65_c1, 0x04ec), (w7_ver65_c2, 0x04fc), (w7_ver65_c3, 0x04cc)
  , (w7_rm44_i32_c0, 0x06dc), (w7_rm44_i32_c1, 0x06b0), (w7_rm44_i32_c2, 0x06c0),
    (w7_rm44_i32_c3, 0x06bc)
  , (w7_rm44_ovl_c0, 0x06e0), (w7_rm44_ovl_c1, 0x06b4), (w7_rm44_ovl_c2, 0x06c4),
    (w7_rm44_ovl_c3, 0x06c0)
  , (w7_rm65_i32_c0, 0x0588), (w7_rm65_i32_c1, 0x055c), (w7_rm65_i32_c2, 0x056c),
    (w7_rm65_i32_c3, 0x0568)
  , (w7_rm65_ovl_c0, 0x0588), (w7_rm65_ovl_c1, 0x055c), (w7_rm65_ovl_c2, 0x056c),
    (w7_rm65_ovl_c3, 0x0568)
  , (w7_rm87_i32_c0, 0x0464), (w7_rm87_i32_c1, 0x0464), (w7_rm87_i32_c2, 0x0474),
    (w7_rm87_i32_c3, 0x0444)
  , (w7_rm87_ovl_c0, 0x0438), (w7_rm87_ovl_c1, 0x0438), (w7_rm87_ovl_c2, 0x0448),
    (w7_rm87_ovl_c3, 0x0418)
  , (w7_u44_sign_c0, 0x0718), (w7_u44_sign_c1, 0x0720), (w7_u44_sign_c2, 0x072c),
    (w7_u44_sign_c3, 0x06f4)
  , (w7_u65_sign_c0, 0x0654), (w7_u65_sign_c1, 0x065c), (w7_u65_sign_c2, 0x0668),
    (w7_u65_sign_c3, 0x0630) ]

/-- All 4 `w7_ver87_c{0..3}` binaries and the exact byte offset of `mldsaVer87R4Subr`. -/
def mldsaVer87R4Entries : List (BioCryptoImage × Nat) :=
  [ (w7_ver87_c0, 0x0498), (w7_ver87_c1, 0x0498), (w7_ver87_c2, 0x04a8), (w7_ver87_c3, 0x0478) ]

/-- Resident/3-bio ML-DSA radix-4 CT/GS & Montgomery reduction subroutines shared identically
across all 7 `resident_1bio_v6_c{0..3}` + `lane3_v5_c{0..2}` binaries. -/
def residentR4Ct3Subr : ByteArray := ByteArray.mk #[
  0x33, 0x17, 0x56, 0x02, 0x33, 0x06, 0x36, 0x02, 0x33, 0x16, 0xa6, 0x03, 0x33, 0x07, 0xc7,
  0x40, 0x33, 0x06, 0xe5, 0x40, 0x33, 0x05, 0xe5, 0x00, 0x33, 0x97, 0x56, 0x02, 0xb3, 0x86,
  0x36, 0x02, 0xb3, 0x96, 0xa6, 0x03, 0x33, 0x07, 0xd7, 0x40, 0xb3, 0x86, 0xe5, 0x40, 0xb3,
  0x85, 0xe5, 0x00, 0x33, 0x97, 0x65, 0x02, 0xb3, 0x85, 0x45, 0x02, 0xb3, 0x95, 0xa5, 0x03,
  0x33, 0x07, 0xb7, 0x40, 0xb3, 0x05, 0xe5, 0x40, 0x33, 0x05, 0xe5, 0x00, 0x33, 0x97, 0x76,
  0x02, 0xb3, 0x86, 0x96, 0x02, 0xb3, 0x96, 0xa6, 0x03, 0x33, 0x07, 0xd7, 0x40, 0xb3, 0x06,
  0xe6, 0x40, 0x3a, 0x96, 0x82, 0x80 ]

def residentR4Gs3Subr : ByteArray := ByteArray.mk #[
  0x33, 0x87, 0xa5, 0x40, 0x33, 0x05, 0xb5, 0x00, 0xb3, 0x15, 0x77, 0x02, 0x33, 0x07, 0x97,
  0x02, 0x33, 0x17, 0xa7, 0x03, 0xb3, 0x85, 0xe5, 0x40, 0x33, 0x87, 0xc6, 0x40, 0x33, 0x06,
  0xd6, 0x00, 0xb3, 0x16, 0x67, 0x02, 0x33, 0x07, 0x47, 0x02, 0x33, 0x17, 0xa7, 0x03, 0xb3,
  0x86, 0xe6, 0x40, 0x33, 0x07, 0xa6, 0x40, 0x33, 0x05, 0xc5, 0x00, 0x33, 0x16, 0x57, 0x02,
  0x33, 0x07, 0x37, 0x02, 0x33, 0x17, 0xa7, 0x03, 0x33, 0x06, 0xe6, 0x40, 0x33, 0x87, 0xb6,
  0x40, 0xb3, 0x85, 0xd5, 0x00, 0xb3, 0x16, 0x57, 0x02, 0x33, 0x07, 0x37, 0x02, 0x33, 0x17,
  0xa7, 0x03, 0x99, 0x8e, 0x82, 0x80 ]

def residentMontRedOneSubr : ByteArray := ByteArray.mk #[
  0x33, 0x07, 0xb7, 0x03, 0x33, 0x17, 0xa7, 0x03, 0x99, 0x8f, 0x82, 0x80 ]

def residentNttEntries : List (BioCryptoImage × Nat × Nat × Nat) :=
  [ (resident_1bio_v6_c0, 0x034c, 0x03d4, 0x0940)
  , (resident_1bio_v6_c1, 0x034c, 0x03d4, 0x0940)
  , (resident_1bio_v6_c2, 0x034c, 0x03d4, 0x0940)
  , (resident_1bio_v6_c3, 0x034c, 0x03d4, 0x0940)
  , (lane3_v5_c0, 0x035c, 0x03e4, 0x0980)
  , (lane3_v5_c1, 0x0344, 0x03cc, 0x096c)
  , (lane3_v5_c2, 0x0344, 0x03cc, 0x0968) ]

/-- Exact `SubImageAt` certification of ML-DSA `q = 8380417` radix-4/radix-8 NTT & INTT
butterfly subroutines across ALL 51 ML-DSA binaries (`40 + 4 + 7`)! -/
theorem mldsa_ntt_butterflies_subimages :
    (∀ e ∈ mldsaR8AllEntries,
      SubImageAt (bioImageTextBytes e.1) mldsaR8AllSubr 0#32 (BitVec.ofNat 32 e.2)) ∧
    (∀ e ∈ mldsaVer87R4Entries,
      SubImageAt (bioImageTextBytes e.1) mldsaVer87R4Subr 0#32 (BitVec.ofNat 32 e.2)) ∧
    (∀ e ∈ residentNttEntries,
      SubImageAt (bioImageTextBytes e.1) residentR4Ct3Subr 0#32 (BitVec.ofNat 32 e.2.1) ∧
      SubImageAt (bioImageTextBytes e.1) residentR4Gs3Subr 0#32 (BitVec.ofNat 32 e.2.2.1) ∧
      SubImageAt (bioImageTextBytes e.1) residentMontRedOneSubr 0#32 (BitVec.ofNat 32 e.2.2.2)) :=
  ⟨fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show mldsaR8AllEntries.all
        (fun x => checkBioSubImageAt x.1 mldsaR8AllSubr x.2) = true by decide +kernel) _ h),
   fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show mldsaVer87R4Entries.all
        (fun x => checkBioSubImageAt x.1 mldsaVer87R4Subr x.2) = true by decide +kernel) _ h),
   fun _ h =>
      have ha := List.all_eq_true.mp (show residentNttEntries.all
        (fun x => checkBioSubImageAt x.1 residentR4Ct3Subr x.2.1 &&
                  checkBioSubImageAt x.1 residentR4Gs3Subr x.2.2.1 &&
                  checkBioSubImageAt x.1 residentMontRedOneSubr x.2.2.2) = true by
          decide +kernel) _ h
      by
        simp only [Bool.and_eq_true] at ha
        exact ⟨subImageAt_of_checkBio ha.1.1, subImageAt_of_checkBio ha.1.2,
          subImageAt_of_checkBio ha.2⟩⟩

/-! ## 5. Kronecker `FNT-257` & `NTT-769` Relocatable Kernels (10 Binaries) -/

/-- Shared 32-byte SWAR Unsigned Plantard subroutine (`.Lswar_uplant`) in `w7_fnt257_fused`
(`@ 0x00c0`) and `w7_ntt769_fused` (`@ 0x00c8`). -/
def swarUplantSubr : ByteArray := ByteArray.mk #[
  0x13, 0xd4, 0x04, 0x01, 0xb3, 0xf4, 0xb4, 0x00, 0x33, 0x04, 0xb4, 0x03, 0xb3, 0x84, 0xb4,
  0x03, 0x33, 0x34, 0x34, 0x02, 0xb3, 0xb4, 0x34, 0x02, 0x13, 0x14, 0x04, 0x01, 0x45, 0x8c,
  0x82, 0x80 ]

/-- Standalone 132-byte Kronecker `FNT-257` (`sh = 18`) basecase+L6 kernel (`.Lkmul_l6`
in `w7_fnt257_fused @ 0x003c`) and 140-byte `NTT-769` (`sh = 21`) kernel (`@ 0x003c`). -/
def fnt257KmulL6Subr : ByteArray := ByteArray.mk #[
  0x03, 0x23, 0x04, 0x20, 0x33, 0x05, 0x66, 0x02, 0xb3, 0x35, 0x66, 0x02, 0x93, 0xd2, 0x45,
  0x00, 0xb3, 0x82, 0xf2, 0x02, 0xb3, 0xb2, 0xb2, 0x03, 0x2a, 0x86, 0x3a, 0x06, 0x39, 0x82,
  0x16, 0x96, 0x49, 0x81, 0xbd, 0x89, 0xba, 0x05, 0x4d, 0x8d, 0xaa, 0x86, 0x48, 0x40, 0x03,
  0x23, 0x44, 0x20, 0xb3, 0x02, 0x65, 0x02, 0xb3, 0x35, 0x65, 0x02, 0x13, 0xd5, 0x45, 0x00,
  0x33, 0x05, 0xf5, 0x02, 0x33, 0x35, 0xb5, 0x03, 0x13, 0x93, 0xe2, 0x00, 0x13, 0x53, 0xe3,
  0x00, 0xb3, 0x03, 0xa3, 0x40, 0xb3, 0x83, 0xb3, 0x01, 0xbd, 0x89, 0xba, 0x05, 0x93, 0xd2,
  0x22, 0x01, 0x33, 0xe3, 0xb2, 0x00, 0x33, 0x85, 0xc3, 0x40, 0x1e, 0x96, 0x6a, 0x95, 0x33,
  0x05, 0xe5, 0x02, 0x33, 0x35, 0xb5, 0x03, 0xb3, 0x05, 0xd3, 0x40, 0x9a, 0x96, 0xea, 0x95,
  0xb3, 0x85, 0xe5, 0x02, 0xb3, 0xb5, 0xb5, 0x03, 0x67, 0x80, 0x00, 0x00 ]

def ntt769KmulL6Subr : ByteArray := ByteArray.mk #[
  0x03, 0x23, 0x04, 0x20, 0x33, 0x05, 0x66, 0x02, 0xb3, 0x35, 0x66, 0x02, 0x93, 0xd2, 0xa5,
  0x00, 0xb3, 0x82, 0xf2, 0x02, 0xb3, 0xb2, 0xb2, 0x03, 0x2a, 0x86, 0x2e, 0x06, 0x2d, 0x82,
  0x16, 0x96, 0x93, 0xf5, 0xf5, 0x3f, 0x13, 0x55, 0x55, 0x01, 0xae, 0x05, 0x4d, 0x8d, 0xaa,
  0x86, 0x48, 0x40, 0x03, 0x23, 0x44, 0x20, 0xb3, 0x02, 0x65, 0x02, 0xb3, 0x35, 0x65, 0x02,
  0x13, 0xd5, 0xa5, 0x00, 0x33, 0x05, 0xf5, 0x02, 0x33, 0x35, 0xb5, 0x03, 0x13, 0x93, 0xb2,
  0x00, 0x13, 0x53, 0xb3, 0x00, 0xb3, 0x03, 0xa3, 0x40, 0xb3, 0x83, 0xb3, 0x01, 0x93, 0xd2,
  0x52, 0x01, 0x93, 0xf5, 0xf5, 0x3f, 0x93, 0x95, 0xb5, 0x00, 0x33, 0xe3, 0xb2, 0x00, 0x33,
  0x85, 0xc3, 0x40, 0x1e, 0x96, 0x6a, 0x95, 0x33, 0x05, 0xe5, 0x02, 0x33, 0x35, 0xb5, 0x03,
  0xb3, 0x05, 0xd3, 0x40, 0x9a, 0x96, 0xea, 0x95, 0xb3, 0x85, 0xe5, 0x02, 0xb3, 0xb5, 0xb5,
  0x03, 0x67, 0x80, 0x00, 0x00 ]

/-- Shared 140-byte L0..L1 SWAR NTT(c) compute span (`0x0178..0x0204`) identical across ALL 8
cores of `w7_fnt257_nttc_c{0..3}` and `w7_ntt769_nttc_c{0..3}`! -/
def fnt257NttcL01Subr : ByteArray := ByteArray.mk #[
  0x13, 0x54, 0x07, 0x01, 0xb3, 0x74, 0xb7, 0x00, 0x33, 0x04, 0x64, 0x02, 0xb3, 0x84, 0x64,
  0x02, 0x33, 0x34, 0x34, 0x02, 0xb3, 0xb4, 0x34, 0x02, 0x42, 0x04, 0x45, 0x8c, 0x33, 0x07,
  0x86, 0x40, 0x33, 0x06, 0x86, 0x00, 0x13, 0xd4, 0x07, 0x01, 0xb3, 0xf4, 0xb7, 0x00, 0x33,
  0x04, 0x64, 0x02, 0xb3, 0x84, 0x64, 0x02, 0x33, 0x34, 0x34, 0x02, 0xb3, 0xb4, 0x34, 0x02,
  0x42, 0x04, 0x45, 0x8c, 0xb3, 0x87, 0x86, 0x40, 0xb3, 0x86, 0x86, 0x00, 0x13, 0xd4, 0x06,
  0x01, 0xb3, 0xf4, 0xb6, 0x00, 0x33, 0x04, 0x74, 0x02, 0xb3, 0x84, 0x74, 0x02, 0x33, 0x34,
  0x34, 0x02, 0xb3, 0xb4, 0x34, 0x02, 0x42, 0x04, 0x45, 0x8c, 0xb3, 0x06, 0x86, 0x40, 0x33,
  0x06, 0x86, 0x00, 0x13, 0xd4, 0x07, 0x01, 0xb3, 0xf4, 0xb7, 0x00, 0x33, 0x04, 0xa4, 0x03,
  0xb3, 0x84, 0xa4, 0x03, 0x33, 0x34, 0x34, 0x02, 0xb3, 0xb4, 0x34, 0x02, 0x42, 0x04, 0x45,
  0x8c, 0xb3, 0x07, 0x87, 0x40 ]

def ntt769NttcL01Subr : ByteArray := fnt257NttcL01Subr

def fnt257NttcImages : List BioCryptoImage :=
  [w7_fnt257_nttc_c0, w7_fnt257_nttc_c1, w7_fnt257_nttc_c2, w7_fnt257_nttc_c3]

def ntt769NttcImages : List BioCryptoImage :=
  [w7_ntt769_nttc_c0, w7_ntt769_nttc_c1, w7_ntt769_nttc_c2, w7_ntt769_nttc_c3]

/-- Exact `SubImageAt` certification of Kronecker `FNT-257` and `NTT-769` relocatable kernels
across all 10 W7 Kronecker binaries! -/
theorem mldsa_kronecker_subimages :
    SubImageAt (bioImageTextBytes w7_fnt257_fused) fnt257KmulL6Subr 0#32 0x003c#32 ∧
    SubImageAt (bioImageTextBytes w7_fnt257_fused) swarUplantSubr 0#32 0x00c0#32 ∧
    SubImageAt (bioImageTextBytes w7_ntt769_fused) ntt769KmulL6Subr 0#32 0x003c#32 ∧
    SubImageAt (bioImageTextBytes w7_ntt769_fused) swarUplantSubr 0#32 0x00c8#32 ∧
    (∀ img ∈ fnt257NttcImages,
      SubImageAt (bioImageTextBytes img) fnt257NttcL01Subr 0#32 0x0178#32) ∧
    (∀ img ∈ ntt769NttcImages,
      SubImageAt (bioImageTextBytes img) ntt769NttcL01Subr 0#32 0x0178#32) :=
  ⟨subImageAt_of_checkBio (by decide +kernel), subImageAt_of_checkBio (by decide),
   subImageAt_of_checkBio (by decide +kernel), subImageAt_of_checkBio (by decide),
   fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show fnt257NttcImages.all
        (fun x => checkBioSubImageAt x fnt257NttcL01Subr 0x0178) = true by decide +kernel) _ h),
   fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show ntt769NttcImages.all
        (fun x => checkBioSubImageAt x ntt769NttcL01Subr 0x0178) = true by decide +kernel) _ h)⟩

/-! ## 6. `Decompose` & `UseHint` Relocatable Spans (36 Binaries) -/

/-- Canonical 50-byte branchless `Decompose` (`γ₂ = 95232`, ML-DSA-44) inner block shared across
all 8 `w7_rm44_{i32,ovl}_c{0..3}` binaries. -/
def decomp44Subr : ByteArray := ByteArray.mk #[
  0x93, 0x56, 0xf6, 0x41, 0xb3, 0xf6, 0xa6, 0x01, 0x33, 0x06, 0xd6, 0x00, 0xb3, 0x06, 0x76,
  0x00, 0xb3, 0x96, 0x86, 0x02, 0x93, 0xd6, 0xe6, 0x00, 0xb3, 0x8d, 0x66, 0x02, 0x33, 0x06,
  0xb6, 0x41, 0x93, 0xb4, 0xc6, 0x02, 0x93, 0xcd, 0x14, 0x00, 0x33, 0x06, 0xb6, 0x41, 0xb3,
  0x04, 0x90, 0x40, 0xe5, 0x8e ]

/-- Canonical 42-byte branchless `Decompose` (`γ₂ = 261888`, ML-DSA-65/87) inner block shared
across all 16 `w7_rm{65,87}_{i32,ovl}_c{0..3}` binaries. -/
def decomp6587Subr : ByteArray := ByteArray.mk #[
  0xb2, 0x86, 0xfd, 0x86, 0xb3, 0xf6, 0xa6, 0x01, 0x33, 0x06, 0xd6, 0x00, 0xb2, 0x86, 0x9e,
  0x96, 0xb3, 0x96, 0x86, 0x02, 0x93, 0xd6, 0xf6, 0x00, 0xb3, 0x8d, 0x66, 0x02, 0x33, 0x06,
  0xb6, 0x41, 0x93, 0xdd, 0x46, 0x00, 0x33, 0x06, 0xb6, 0x41, 0xbd, 0x8a ]

/-- Canonical complete `Decompose` + sparse `UseHint` inner blocks shared across all 4
`w7_ver44_c{0..3}` (100 B) and all 8 `w7_ver{65,87}_c{0..3}` (64 B) binaries. -/
def ver44DecompUseHintSubr : ByteArray := ByteArray.mk #[
  0x93, 0xd6, 0xf2, 0x41, 0xb3, 0xf6, 0xa6, 0x01, 0xb3, 0x82, 0xd2, 0x00, 0xb3, 0x86, 0x72,
  0x00, 0xb3, 0x96, 0x86, 0x02, 0x93, 0xd6, 0xe6, 0x00, 0x93, 0xbd, 0xc6, 0x02, 0xb3, 0x0d,
  0xb0, 0x41, 0xb3, 0xf6, 0xb6, 0x01, 0x63, 0x80, 0x00, 0x04, 0x93, 0xfd, 0x10, 0x00, 0x93,
  0xd0, 0x10, 0x00, 0x63, 0x8a, 0x0d, 0x02, 0xb3, 0x8d, 0x66, 0x02, 0xb3, 0x82, 0xb2, 0x41,
  0x93, 0x82, 0xf2, 0xff, 0xb3, 0xbd, 0x92, 0x00, 0x63, 0x8a, 0x0d, 0x00, 0x93, 0x86, 0x16,
  0x00, 0x93, 0x0d, 0xc0, 0x02, 0x63, 0x9a, 0xb6, 0x01, 0x81, 0x46, 0x39, 0xa0, 0x63, 0x94,
  0x06, 0x00, 0x93, 0x06, 0xc0, 0x02, 0x93, 0x86, 0xf6, 0xff ]

def ver6587DecompUseHintSubr : ByteArray := ByteArray.mk #[
  0xb2, 0x86, 0xfd, 0x86, 0xb3, 0xf6, 0xa6, 0x01, 0x33, 0x06, 0xd6, 0x00, 0xb2, 0x86, 0x9e,
  0x96, 0xb3, 0x96, 0x86, 0x02, 0xbd, 0x82, 0xbd, 0x8a, 0x63, 0x84, 0x00, 0x02, 0x93, 0xfd,
  0x10, 0x00, 0x93, 0xd0, 0x10, 0x00, 0x63, 0x8e, 0x0d, 0x00, 0xb3, 0x8d, 0x66, 0x02, 0x33,
  0x06, 0xb6, 0x41, 0x13, 0x06, 0xf6, 0xff, 0xb3, 0x3d, 0x96, 0x00, 0x86, 0x0d, 0xfd, 0x1d,
  0xee, 0x96, 0xbd, 0x8a ]

def decomp44Entries : List (BioCryptoImage × Nat) :=
  [ (w7_rm44_i32_c0, 0x0540), (w7_rm44_i32_c1, 0x0538), (w7_rm44_i32_c2, 0x0538),
    (w7_rm44_i32_c3, 0x0534), (w7_rm44_ovl_c0, 0x053c), (w7_rm44_ovl_c1, 0x0534),
    (w7_rm44_ovl_c2, 0x0534), (w7_rm44_ovl_c3, 0x0530) ]

def decomp6587Entries : List (BioCryptoImage × Nat) :=
  [ (w7_rm65_i32_c0, 0x0404), (w7_rm65_i32_c1, 0x03fc), (w7_rm65_i32_c2, 0x03fc),
    (w7_rm65_i32_c3, 0x03f8), (w7_rm65_ovl_c0, 0x03fc), (w7_rm65_ovl_c1, 0x03f4),
    (w7_rm65_ovl_c2, 0x03f4), (w7_rm65_ovl_c3, 0x03f0), (w7_rm87_i32_c0, 0x02d4),
    (w7_rm87_i32_c1, 0x0330), (w7_rm87_i32_c2, 0x0330), (w7_rm87_i32_c3, 0x02c8),
    (w7_rm87_ovl_c0, 0x02a0), (w7_rm87_ovl_c1, 0x02fc), (w7_rm87_ovl_c2, 0x02fc),
    (w7_rm87_ovl_c3, 0x0294) ]

def ver44DecompUseHintEntries : List (BioCryptoImage × Nat) :=
  [ (w7_ver44_c0, 0x03b4), (w7_ver44_c1, 0x0410), (w7_ver44_c2, 0x0414), (w7_ver44_c3, 0x03ac) ]

def ver6587DecompUseHintEntries : List (BioCryptoImage × Nat) :=
  [ (w7_ver65_c0, 0x034c), (w7_ver65_c1, 0x03a8), (w7_ver65_c2, 0x03a8), (w7_ver65_c3, 0x0340),
    (w7_ver87_c0, 0x0338), (w7_ver87_c1, 0x0394), (w7_ver87_c2, 0x0394), (w7_ver87_c3, 0x032c) ]

/-- Exact `SubImageAt` certification of ML-DSA `Decompose` and `UseHint` machine-code spans
across all 36 `w7_rm{44,65,87}_{i32,ovl}_c{0..3}` and `w7_ver{44,65,87}_c{0..3}` binaries! -/
theorem mldsa_decompose_useHint_subimages :
    (∀ e ∈ decomp44Entries,
      SubImageAt (bioImageTextBytes e.1) decomp44Subr 0#32 (BitVec.ofNat 32 e.2)) ∧
    (∀ e ∈ decomp6587Entries,
      SubImageAt (bioImageTextBytes e.1) decomp6587Subr 0#32 (BitVec.ofNat 32 e.2)) ∧
    (∀ e ∈ ver44DecompUseHintEntries,
      SubImageAt (bioImageTextBytes e.1) ver44DecompUseHintSubr 0#32 (BitVec.ofNat 32 e.2)) ∧
    (∀ e ∈ ver6587DecompUseHintEntries,
      SubImageAt (bioImageTextBytes e.1) ver6587DecompUseHintSubr 0#32 (BitVec.ofNat 32 e.2)) :=
  ⟨fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show decomp44Entries.all
        (fun x => checkBioSubImageAt x.1 decomp44Subr x.2) = true by decide +kernel) _ h),
   fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show decomp6587Entries.all
        (fun x => checkBioSubImageAt x.1 decomp6587Subr x.2) = true by decide +kernel) _ h),
   fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show ver44DecompUseHintEntries.all
        (fun x => checkBioSubImageAt x.1 ver44DecompUseHintSubr x.2) = true by decide +kernel) _ h),
   fun _ h => subImageAt_of_checkBio
      (List.all_eq_true.mp (show ver6587DecompUseHintEntries.all
        (fun x => checkBioSubImageAt x.1 ver6587DecompUseHintSubr x.2) = true by
          decide +kernel) _ h)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
