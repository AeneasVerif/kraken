/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256Math
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm

/-!
# Relocatable CT Stepping & Chunk-Aware `SubImageAt` Kit (`P256.Subr.RelocKit`)

Verifies the shared, relocatable NIST P-256 RV32IMC + `{x26, x27}` machine-code field
subroutines ONCE over `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) + `Kraken.SeparationMem` +
`P256FieldMath` (`<= std3`, zero `sorry`, zero `simp` bombs), with 1-line `by decide`
`SubImageAt` / `CodeMatchesTemplate` certificates into the concrete `ImageDataP256` binaries:

1. **Relocatable Symbolic CT Stepping Kit (`RelocKit`):** `pcAt`, `decodeAt`,
   `fetchDecode_reloc`, `stepRelocAlu1`, `reloc_lw_step`, `reloc_sw_step`, `reloc_ret_step`,
   `reloc_j_step`, `reloc_jal_step`, `reloc_bnez_step`, `reloc_beqz_step`, `reloc_bgez_step`,
   and alias-safe 8-limb separation predicates (`Fe8`, `fe8At`, `Fe8Readable`).
2. **Shared Lazy Fold Helpers:** `.Llazy_fold_add_reg` (92 B, shared byte-for-byte in **17**
   P-256 binaries) and `.Llazy_fold_sub_reg` (92 B, shared byte-for-byte in **10** binaries).
3. **Shared Lazy Field Arithmetic:** `fe_add`, `fe_sub` (`CodeTemplate`, **8** binaries),
   `fe_cneg_p` (84 B, **12** binaries), `fe_freeze` (`CodeTemplate`, **7** binaries),
   `csub_n` / `sub8_buf` / `csel8`, `.Lmont_red8_lazy` (`CodeTemplate`, **7** binaries),
   `fe_mul` (`FE_MUL_COMPACT`, **3** binaries), and `fe_sqr` (`FE_SQR_COMPACT`, **6** binaries).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Relocatable `ByteCtStep` Helpers, Alignment, & `BioCryptoImage` Slicing -/

/-- Linked `.text` byte stream of a `BioCryptoImage`. -/
noncomputable def bioImageBytes (img : BioCryptoImage) : ByteArray :=
  bioHalfwordsToBytes img.textHalfwords

/-- Chunk-aware O(chunks) halfword drop-and-take on `List (List (BitVec 16))`. -/
noncomputable def chunksSliceHws : List (List (BitVec 16)) → Nat → Nat → List (BitVec 16)
  | [], _, _ => []
  | _, _, 0 => []
  | c :: rest, skip, count =>
    let n := c.length
    if skip < n then
      let taken := (c.drop skip).take count
      let rem := count - taken.length
      if rem = 0 then taken else taken ++ chunksSliceHws rest 0 rem
    else
      chunksSliceHws rest (skip - n) count

/-- Chunk-aware O(chunks) halfword slice on `BioTextRegion` list (recursion depth ≤ 64). -/
noncomputable def regionsSliceHws : List BioTextRegion → Nat → Nat → List (BitVec 16)
  | [], _, _ => []
  | _, _, 0 => []
  | r :: rest, skip, count =>
    match r with
    | .exec cs =>
      let n := (cs.map List.length).sum
      if skip < n then
        let taken := chunksSliceHws cs skip count
        let rem := count - taken.length
        if rem = 0 then taken else taken ++ regionsSliceHws rest 0 rem
      else
        regionsSliceHws rest (skip - n) count
    | .haltTrap n =>
      if skip < n then
        let k := min (n - skip) count
        let taken := List.replicate k 0x0000#16
        let rem := count - k
        if rem = 0 then taken else taken ++ regionsSliceHws rest 0 rem
      else
        regionsSliceHws rest (skip - n) count
    | .inlinePool ws =>
      let hws := (ws.map word32ToHalfwords).flatten
      let n := hws.length
      if skip < n then
        let taken := (hws.drop skip).take count
        let rem := count - taken.length
        if rem = 0 then taken else taken ++ regionsSliceHws rest 0 rem
      else
        regionsSliceHws rest (skip - n) count

/-- Fast chunk-aware halfword slice `[startOff, endOff)` (even byte offsets) of a BIO image. -/
noncomputable def bioSliceHws (img : BioCryptoImage) (startOff endOff : Nat) : List (BitVec 16) :=
  regionsSliceHws img.textRegions (startOff / 2) ((endOff - startOff) / 2)

/-- Linked `.text` byte slice `[startOff, endOff)` (even byte offsets) of a `BioCryptoImage`. -/
noncomputable def bioSliceBytes (img : BioCryptoImage) (startOff endOff : Nat) : ByteArray :=
  bioHalfwordsToBytes (bioSliceHws img startOff endOff)

/-- Fast chunk-aware halfword count of `img.textRegions`. -/
noncomputable def bioRegionsHwLen (rs : List BioTextRegion) : Nat :=
  (rs.map fun
    | .exec cs => (cs.map List.length).sum
    | .haltTrap n => n
    | .inlinePool ws => ws.length * 2).sum

private theorem list_drop_take_append {α : Type} (xs ys : List α) (skip count : Nat) :
    ((xs ++ ys).drop skip).take count =
      if skip < xs.length then
        let taken := (xs.drop skip).take count
        let rem := count - taken.length
        if rem = 0 then taken else taken ++ ys.take rem
      else
        (ys.drop (skip - xs.length)).take count := by
  by_cases h : skip < xs.length
  · simp only [h, ↓reduceIte, List.drop_append_of_le_length (Nat.le_of_lt h), List.take_append]
    have hlen : ((xs.drop skip).take count).length = min count (xs.length - skip) := by
      simp [List.length_take, List.length_drop]
    by_cases hrem : count - ((xs.drop skip).take count).length = 0
    · simp only [hrem, ↓reduceIte]
      have h0 : count - (xs.drop skip).length = 0 := by
        simp [List.length_drop, hlen] at hrem ⊢
        omega
      rw [h0, List.take_zero, List.append_nil]
    · simp only [hrem, ↓reduceIte]
      have h1 : count - (xs.drop skip).length = count - ((xs.drop skip).take count).length := by
        simp [List.length_drop, hlen]; omega
      rw [h1]
  · simp only [h, ↓reduceIte, List.drop_append]
    have h1 : xs.drop skip = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [h1]

private theorem chunksSliceHws_eq (cs : List (List (BitVec 16))) :
    ∀ skip count, chunksSliceHws cs skip count = (cs.flatten.drop skip).take count := by
  induction cs with
  | nil => intro skip count; cases count <;> simp [chunksSliceHws]
  | cons c rest ih =>
    intro skip count
    cases count with
    | zero => simp [chunksSliceHws]
    | succ k =>
      unfold chunksSliceHws
      simp only [List.flatten_cons]
      rw [list_drop_take_append]
      split
      · dsimp only
        split
        · rfl
        · rw [ih 0]; simp
      · exact ih (skip - c.length) (k + 1)

private theorem regionToHalfwords_len (r : BioTextRegion) :
    r.toHalfwords.length =
      match r with
      | .exec cs => (cs.map List.length).sum
      | .haltTrap n => n
      | .inlinePool ws => ws.length * 2 := by
  cases r with
  | exec cs => simp [BioTextRegion.toHalfwords, List.length_flatten]
  | haltTrap n => simp [BioTextRegion.toHalfwords]
  | inlinePool ws =>
    simp only [BioTextRegion.toHalfwords, List.length_flatten, List.map_map]
    induction ws with
    | nil => rfl
    | cons w rest ih => simp [word32ToHalfwords, ih]; omega

private theorem regionsToHalfwords_len_eq (rs : List BioTextRegion) :
    (regionsToHalfwords rs).length = bioRegionsHwLen rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [regionsToHalfwords, List.map_cons, List.flatten_cons, List.length_append,
      bioRegionsHwLen, List.sum_cons, regionToHalfwords_len]
    exact congrArg (_ + ·) ih

private theorem regionsSliceHws_eq (rs : List BioTextRegion) :
    ∀ skip count,
      regionsSliceHws rs skip count = ((regionsToHalfwords rs).drop skip).take count := by
  induction rs with
  | nil => intro skip count; cases count <;> simp [regionsSliceHws, regionsToHalfwords]
  | cons r rest ih =>
    intro skip count
    cases count with
    | zero => simp [regionsSliceHws]
    | succ k =>
      cases r with
      | exec cs =>
        simp only [regionsSliceHws, regionsToHalfwords, List.map_cons, List.flatten_cons]
        rw [list_drop_take_append, regionToHalfwords_len (.exec cs)]
        dsimp only [BioTextRegion.toHalfwords]
        split
        · rw [chunksSliceHws_eq]
          split
          · rfl
          · rw [ih 0]; simp [regionsToHalfwords]
        · exact ih (skip - (cs.map List.length).sum) (k + 1)
      | haltTrap n =>
        simp only [regionsSliceHws, regionsToHalfwords, List.map_cons, List.flatten_cons]
        rw [list_drop_take_append, regionToHalfwords_len (.haltTrap n)]
        dsimp only [BioTextRegion.toHalfwords]
        split
        · have hdt : ((List.replicate n 0x0000#16).drop skip).take (k + 1) =
              List.replicate (min (n - skip) (k + 1)) 0x0000#16 := by
            simp [List.drop_replicate, List.take_replicate, Nat.min_comm]
          rw [hdt, List.length_replicate]
          split
          · rfl
          · rw [ih 0]; simp [regionsToHalfwords]
        · exact ih (skip - n) (k + 1)
      | inlinePool ws =>
        simp only [regionsSliceHws, regionsToHalfwords, List.map_cons, List.flatten_cons,
          BioTextRegion.toHalfwords]
        rw [list_drop_take_append]
        dsimp only
        split
        · split
          · rfl
          · rw [ih 0]; simp [regionsToHalfwords]
        · exact ih (skip - (ws.map word32ToHalfwords).flatten.length) (k + 1)

private theorem bioHalfwordsToBytes_fold_eq (hws : List (BitVec 16)) (ba : ByteArray) :
    (hws.foldl (fun acc h =>
      let b0 := UInt8.ofBitVec (h.extractLsb' 0 8)
      let b1 := UInt8.ofBitVec (h.extractLsb' 8 8)
      (acc.push b0).push b1) ba).size = ba.size + 2 * hws.length ∧
    (∀ i, i < ba.size →
      byteAt (hws.foldl (fun acc h =>
        let b0 := UInt8.ofBitVec (h.extractLsb' 0 8)
        let b1 := UInt8.ofBitVec (h.extractLsb' 8 8)
        (acc.push b0).push b1) ba) i = byteAt ba i) ∧
    (∀ i (hi : i < 2 * hws.length),
      byteAt (hws.foldl (fun acc h =>
        let b0 := UInt8.ofBitVec (h.extractLsb' 0 8)
        let b1 := UInt8.ofBitVec (h.extractLsb' 8 8)
        (acc.push b0).push b1) ba) (ba.size + i) =
      let h := hws[i / 2]'(by omega)
      if i % 2 = 0 then UInt8.ofBitVec (h.extractLsb' 0 8)
      else UInt8.ofBitVec (h.extractLsb' 8 8)) := by
  induction hws generalizing ba with
  | nil =>
    refine ⟨by simp, fun _ _ => rfl, fun _ hi => by simp at hi⟩
  | cons h rest ih =>
    let b0 := UInt8.ofBitVec (h.extractLsb' 0 8)
    let b1 := UInt8.ofBitVec (h.extractLsb' 8 8)
    let ba' := (ba.push b0).push b1
    have hsz : ba'.size = ba.size + 2 := by
      simp [ba', ByteArray.size_push]
    have hbyte : ∀ j, j < ba'.size →
        byteAt ba' j =
          if j < ba.size then byteAt ba j
          else if j = ba.size then b0
          else b1 := fun j hj => by
      have hj1 : j < ((ba.push b0).push b1).size := hj
      unfold byteAt
      rw [dite_eq_left hj1]
      by_cases hlt : j < ba.size
      · rw [dite_eq_left hlt]
        simp only [hlt, ↓reduceIte]
        have hlt1 : j < (ba.push b0).size := by simp [ByteArray.size_push]; omega
        change ((ba.data.push b0).push b1)[j] = ba.data[j]
        rw [Array.getElem_push_lt hlt1, Array.getElem_push_lt hlt]
      · by_cases heq : j = ba.size
        · subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte]
          have hlt1 : ba.size < (ba.push b0).size := by simp [ByteArray.size_push]
          change ((ba.data.push b0).push b1)[ba.size] = b0
          rw [Array.getElem_push_lt hlt1]
          exact Array.getElem_push_eq
        · have heq1 : j = (ba.data.push b0).size := by
            have h1 : j < ba.size + 2 := hsz ▸ hj
            have h2 : ba.size = ba.data.size := rfl
            have h3 : (ba.data.push b0).size = ba.data.size + 1 := Array.size_push ..
            omega
          simp only [hlt, heq, ↓reduceIte]
          change ((ba.data.push b0).push b1)[j] = b1
          subst heq1
          exact Array.getElem_push_eq
    obtain ⟨ihSz, ihPre, ihSuf⟩ := ih ba'
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.foldl_cons, List.length_cons]
      rw [ihSz, hsz]
      omega
    · intro i hi
      simp only [List.foldl_cons]
      rw [ihPre i (by omega), hbyte i (by omega), ite_eq_left hi]
    · intro i hi
      simp only [List.foldl_cons]
      by_cases h2 : i < 2
      · rw [ihPre (ba.size + i) (by omega), hbyte (ba.size + i) (by omega)]
        have hge : ¬ (ba.size + i < ba.size) := by omega
        simp only [hge, ↓reduceIte]
        have h01 : i = 0 ∨ i = 1 := by omega
        rcases h01 with rfl | rfl <;> simp [b0, b1]
      · have hi' : i - 2 < 2 * rest.length := by simp at hi; omega
        have heq : ba.size + i = ba'.size + (i - 2) := by omega
        rw [heq, ihSuf (i - 2) hi']
        have hdiv : i / 2 = (i - 2) / 2 + 1 := by omega
        have hmod : i % 2 = (i - 2) % 2 := by omega
        simp only [hdiv, hmod, List.getElem_cons_succ]

/-- **Fast O(chunks) `SubImageAt` Certificate Builder (`subImageAt_bioImage_of_hwSlice`):**
discharges `SubImageAt (bioImageBytes img) (bioHalfwordsToBytes subrHws) 0#32 addr` in ~2 ms via
chunk-aware halfword comparison (zero `ByteArray.push` explosion in kernel `decide`!). -/
theorem subImageAt_bioImage_of_hwSlice {img : BioCryptoImage} {subrHws : List (BitVec 16)}
    {startOff : Nat}
    (heven : startOff % 2 = 0)
    (hfit : bioRegionsHwLen img.textRegions * 2 < 2 ^ 32)
    (hhi : startOff + subrHws.length * 2 ≤ bioRegionsHwLen img.textRegions * 2)
    (hslice : regionsSliceHws img.textRegions (startOff / 2) subrHws.length = subrHws) :
    SubImageAt (bioImageBytes img) (bioHalfwordsToBytes subrHws) 0#32
      (BitVec.ofNat 32 startOff) := by
  have himg := bioHalfwordsToBytes_fold_eq img.textHalfwords ByteArray.empty
  have hsub := bioHalfwordsToBytes_fold_eq subrHws ByteArray.empty
  have hlenImg : img.textHalfwords.length = bioRegionsHwLen img.textRegions :=
    regionsToHalfwords_len_eq img.textRegions
  have hszImg : (bioImageBytes img).size = 2 * img.textHalfwords.length := by
    simpa [bioImageBytes, bioHalfwordsToBytes] using himg.1
  have hszSub : (bioHalfwordsToBytes subrHws).size = 2 * subrHws.length := by
    simpa [bioHalfwordsToBytes] using hsub.1
  have hstartLt : startOff < 2 ^ 32 := by omega
  have hsubBaseNat : (BitVec.ofNat 32 startOff).toNat = startOff := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hstartLt
  have htake : (img.textHalfwords.drop (startOff / 2)).take subrHws.length = subrHws := by
    rw [BioCryptoImage.textHalfwords, ← regionsSliceHws_eq]
    exact hslice
  have hbound : startOff + subrHws.length * 2 ≤ 2 * img.textHalfwords.length := by
    rw [hlenImg]; omega
  have hstartLt : startOff < 2 ^ 32 := by omega
  have hsubBaseNat : (BitVec.ofNat 32 startOff).toNat = startOff := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hstartLt
  refine ⟨by rw [hszImg, hlenImg]; simp only [BitVec.toNat_ofNat]; omega,
    by simp, by rw [hszImg, hszSub, hlenImg, hsubBaseNat]; simp only [BitVec.toNat_ofNat]; omega,
    fun i hi => ?_⟩
  rw [hszSub] at hi
  rw [hsubBaseNat, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero]
  have hidxImg : startOff + i < 2 * img.textHalfwords.length := by omega
  have h1 := himg.2.2 (startOff + i) hidxImg
  have h2 := hsub.2.2 i hi
  simp only [ByteArray.size_empty, Nat.zero_add] at h1 h2
  unfold bioImageBytes bioHalfwordsToBytes
  rw [h1, h2]
  have hdiv : (startOff + i) / 2 = startOff / 2 + i / 2 := by omega
  have hmod : (startOff + i) % 2 = i % 2 := by omega
  have hltSub : i / 2 < subrHws.length := by omega
  have hltImg : (startOff + i) / 2 < img.textHalfwords.length := by omega
  have hhw : img.textHalfwords[(startOff + i) / 2]'hltImg = subrHws[i / 2]'hltSub := by
    have hget : ((img.textHalfwords.drop (startOff / 2)).take subrHws.length)[i / 2]'(by
        rw [htake]; exact hltSub) = subrHws[i / 2]'hltSub := by
      simp only [htake]
    rw [List.getElem_take, List.getElem_drop] at hget
    simpa only [hdiv] using hget
  rw [hhw, hmod]

/-- 64-bit zero-extended PC at byte offset `off` relative to relocatable `base : BitVec 32`. -/
noncomputable def pcAt (base : BitVec 32) (off : Nat) : Int64 :=
  Int64.ofBitVec ((base + BitVec.ofNat 32 off).zeroExtend 64)

/-- Base-independent concrete RV32IMC instruction decode at byte offset `off` of `subr`. -/
noncomputable def decodeAt (subr : ByteArray) (off : Nat) : Option (Nat × Instr) :=
  if off % 2 = 0 then
    if off + 2 ≤ subr.size then
      let hw := readU16LE subr off
      if hw.extractLsb' 0 2 == 3#2 then
        if off + 4 ≤ subr.size then
          (decode32 .RV32 (readU32LE subr off)).map fun ins => (4, ins)
        else none
      else (decode16 .RV32 hw).map fun ins => (2, ins)
    else none
  else none

/-- Standard `--strict-std3`-clean 32-bit word alignment under constant 4-byte-aligned offset
(avoids `Kraken.RISCV.isAligned_add_of_aligned` and its `ToExpr` match splitter). -/
theorem isAligned32_add_const {a : BitVec 32} (hal : isAligned .W32 a = true)
    (k : Nat) (hk : k % 4 = 0) :
    isAligned .W32 (a + BitVec.ofNat 32 k) = true := by
  rw [isAligned_iff_mod] at hal ⊢
  simp only [MemWidth.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] at hal ⊢
  omega

/-- Standard `--strict-std3`-clean 32-bit word alignment under signed 4-byte-aligned offset. -/
theorem isAligned32_add_signed {a : BitVec 32} (hal : isAligned .W32 a = true)
    (d : Int) (hd : d % 4 = 0) :
    isAligned .W32 (a + BitVec.ofInt 32 d) = true := by
  rw [isAligned_iff_mod] at hal ⊢
  simp only [MemWidth.bytes, BitVec.toNat_add, BitVec.toNat_ofInt] at hal ⊢
  have h4 : (2 ^ 32 : Int) % 4 = 0 := by decide
  have hm : (d % (2 ^ 32 : Int)).toNat % 4 = 0 := by omega
  omega

theorem pcAt_toNat {base : BitVec 32} {off : Nat} (hfit : base.toNat + off < 2 ^ 32) :
    (pcAt base off).toUInt64.toNat = base.toNat + off := by
  unfold pcAt
  have hadd : (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  change ((base + BitVec.ofNat 32 off).setWidth 64).toNat = base.toNat + off
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hadd]

theorem pcAt_setWidth32 (base : BitVec 32) (off : Nat) :
    (pcAt base off).toBitVec.setWidth 32 = base + BitVec.ofNat 32 off := by
  unfold pcAt
  apply BitVec.eq_of_toNat_eq
  change (((base + BitVec.ofNat 32 off).setWidth 64).setWidth 32).toNat =
    (base + BitVec.ofNat 32 off).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (base + BitVec.ofNat 32 off).isLt (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt (base + BitVec.ofNat 32 off).isLt]

theorem pcAt_add_off (base : BitVec 32) (off sz : Nat) :
    Int64.ofBitVec ((base + BitVec.ofNat 32 off + BitVec.ofNat 32 sz).zeroExtend 64) =
      pcAt base (off + sz) := by
  unfold pcAt
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem pcAt_nextPc (base : BitVec 32) (off sz : Nat) :
    Int64.ofBitVec
        ((((pcAt base off).toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64) =
      pcAt base (off + sz) := by
  rw [pcAt_setWidth32, pcAt_add_off]

theorem pcAt_add_int {base : BitVec 32} {off : Nat} {delta : Int}
    (hlo : 0 ≤ (off : Int) + delta) (hhi : base.toNat + ((off : Int) + delta).toNat < 2 ^ 32)
    (hfit : base.toNat + off < 2 ^ 32) :
    pcAt base off + Int64.ofInt delta = pcAt base ((off : Int) + delta).toNat := by
  unfold pcAt
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  change ((base + BitVec.ofNat 32 off).setWidth 64 + BitVec.ofInt 64 delta).toNat =
    ((base + BitVec.ofNat 32 ((off : Int) + delta).toNat).setWidth 64).toNat
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hb : base.toNat < 2 ^ 32 := base.isLt
  have h1 : (base.toNat + off % 2 ^ 32) % 2 ^ 32 = base.toNat + off := by omega
  have h2 : (base.toNat + ((off : Int) + delta).toNat % 2 ^ 32) % 2 ^ 32 =
      base.toNat + ((off : Int) + delta).toNat := by omega
  rw [h1, h2, Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + ((off : Int) + delta).toNat < 2 ^ 64)]
  have hnn : 0 ≤ delta % (2 ^ 64 : Int) := Int.emod_nonneg delta (by decide)
  have hcast : ((delta % (2 ^ 64 : Int)).toNat : Int) = delta % (2 ^ 64 : Int) :=
    Int.toNat_of_nonneg hnn
  have hd : (((base.toNat + off + (delta % (2 ^ 64 : Int)).toNat) % 2 ^ 64 : Nat) : Int) =
      ((base.toNat + ((off : Int) + delta).toNat : Nat) : Int) := by
    simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_pow, hcast]
    change ((base.toNat : Int) + (off : Int) + delta % (2 ^ 64 : Int)) % (2 ^ 64 : Int) =
      (base.toNat : Int) + (((off : Int) + delta).toNat : Int)
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  exact Int.ofNat.inj (by simpa [show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by decide] using hd)

/-- Relocatable `fetchDecode` theorem: proves `fetchDecode` for ANY aligned `subrBase` with no
32-bit wraparound from a single concrete `decodeAt subr off = some (sz, ins)` check. -/
theorem fetchDecode_reloc {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {ins : Instr}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ins)) :
    fetchDecode Config.rv32imc subr subrBase (pcAt subrBase off) = some (sz, ins) := by
  have hpcNat : (pcAt subrBase off).toUInt64.toNat = subrBase.toNat + off :=
    pcAt_toNat (by omega)
  have hin : pcInImage subrBase subr.size (pcAt subrBase off) :=
    ⟨hfit, by omega, by omega⟩
  have hdiff : (pcAt subrBase off).toUInt64.toNat - subrBase.toNat = off := by omega
  unfold decodeAt at hdec
  split at hdec
  · rename_i hoff2
    have hpcAl : (pcAt subrBase off).toUInt64.toNat % 2 = 0 := by omega
    unfold fetchDecode
    simp only [hin, Config.rv32imc, Config.ialign, Config.hasExt32, hpcAl, hdiff, ↓reduceIte]
    split at hdec
    · rename_i h2
      simp only [h2, ↓reduceIte]
      dsimp only at hdec
      split at hdec
      · rename_i h32
        simp only [h32, ↓reduceIte]
        split at hdec
        · rename_i h4
          simp only [h4, ↓reduceIte]
          cases hd : decode32 .RV32 (readU32LE subr off) with
          | none => rw [hd] at hdec; cases hdec
          | some i => rw [hd] at hdec; exact hdec
        · cases hdec
      · rename_i h16
        simp only [h16]
        cases hd : decode16 .RV32 (readU16LE subr off) with
        | none => rw [hd] at hdec; cases hdec
        | some i => rw [hd] at hdec; exact hdec
    · cases hdec
  · cases hdec

/-- Relocatable `decodeAt` invariance across unpatched slots of a `CodeTemplate`. -/
theorem decodeAt_template_of_disjoint {Param : Type} (t : CodeTemplate Param) (p : Param)
    (off : Nat) (hdisj : patchDisjoint (t.patches p) off 4 = true) :
    decodeAt (t.instantiate p) off = decodeAt t.base off := by
  have hdisj2 : patchDisjoint (t.patches p) off 2 = true := by
    unfold patchDisjoint at hdisj ⊢
    rw [List.all_eq_true] at hdisj ⊢
    intro q hq
    have := hdisj q hq
    simp only [decide_eq_true_eq] at this ⊢
    omega
  unfold decodeAt
  rw [show (t.instantiate p).size = t.base.size from applyPatches_size t.base (t.patches p),
    readU16LE_instantiate_of_disjoint t p off hdisj2,
    readU32LE_instantiate_of_disjoint t p off hdisj]

/-! ## 2. 8-Limb Field Element Representation (`Fe8`, `fe8At`, `Fe8Readable`) -/

/-- `8 × 32`-bit little-endian limb tuple representing a field element in `[0, 2^256)`. -/
structure Fe8 where
  l0 : BitVec 32
  l1 : BitVec 32
  l2 : BitVec 32
  l3 : BitVec 32
  l4 : BitVec 32
  l5 : BitVec 32
  l6 : BitVec 32
  l7 : BitVec 32
  deriving DecidableEq, Repr

/-- Convert `Fe8` to its 8-word little-endian list. -/
noncomputable def Fe8.toList (x : Fe8) : List (BitVec 32) :=
  [x.l0, x.l1, x.l2, x.l3, x.l4, x.l5, x.l6, x.l7]

/-- Positional integer value `∑_{i=0}^7 l_i · 2^(32·i) ∈ [0, 2^256)`. -/
noncomputable def Fe8.val (x : Fe8) : Nat :=
  x.l0.toNat +
  2 ^ 32 * x.l1.toNat +
  2 ^ 64 * x.l2.toNat +
  2 ^ 96 * x.l3.toNat +
  2 ^ 128 * x.l4.toNat +
  2 ^ 160 * x.l5.toNat +
  2 ^ 192 * x.l6.toNat +
  2 ^ 224 * x.l7.toNat

theorem Fe8.val_eq_evalWords32 (x : Fe8) : x.val = evalWords32 x.toList := by
  unfold Fe8.val Fe8.toList evalWords32
  simp only [evalRadix, List.map_cons, List.map_nil]
  omega

theorem Fe8.val_lt (x : Fe8) : x.val < 2 ^ 256 := by
  rw [Fe8.val_eq_evalWords32]
  exact evalWords32_8_lt rfl

/-- Exact 32-byte separation predicate for an 8-limb `Fe8` stored at `a .. a + 28`. -/
noncomputable def fe8At (a : BitVec 32) (x : Fe8) : Mem 32 → Prop :=
  Eq ((UInt32.ofBitVec x.l0).At a) ⋆
  Eq ((UInt32.ofBitVec x.l1).At (a + 4#32)) ⋆
  Eq ((UInt32.ofBitVec x.l2).At (a + 8#32)) ⋆
  Eq ((UInt32.ofBitVec x.l3).At (a + 12#32)) ⋆
  Eq ((UInt32.ofBitVec x.l4).At (a + 16#32)) ⋆
  Eq ((UInt32.ofBitVec x.l5).At (a + 20#32)) ⋆
  Eq ((UInt32.ofBitVec x.l6).At (a + 24#32)) ⋆
  Eq ((UInt32.ofBitVec x.l7).At (a + 28#32))

/-- Alias-safe read-only predicate: each of the 8 limbs of `x` is readable at `a + 4*i` in `dm`
(holds regardless of whether `a` aliases output `a0` or the other input `a2`!). -/
noncomputable def Fe8Readable (dm : Mem 32) (a : BitVec 32) (x : Fe8) : Prop :=
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l0).At a) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l1).At (a + 4#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l2).At (a + 8#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l3).At (a + 12#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l4).At (a + 16#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l5).At (a + 20#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l6).At (a + 24#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec x.l7).At (a + 28#32)) ⋆ R)

theorem fe8Readable_of_sep {dm : Mem 32} {a : BitVec 32} {x : Fe8} {R : Mem 32 → Prop}
    (h : dm =⋆ fe8At a x ⋆ R) : Fe8Readable dm a x := by
  unfold fe8At at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact ⟨_, by ecancel⟩

/-! ## 3. Reflective Relocatable ALU + Memory + Control-Flow CT Stepping Rules -/

/-- Pure register-only RV32IM ALU operation predicate (zero memory access, zero control flow,
zero extra `CtProfile.bao1x` leakage beyond `.fetch`). -/
noncomputable def isAluOp32 : Operation → Bool
  | .LUI _ (.int64 _) => true
  | .ADDI _ _ (.int64 _) | .SLTI _ _ (.int64 _) | .SLTIU _ _ (.int64 _)
  | .XORI _ _ (.int64 _) | .ORI _ _ (.int64 _) | .ANDI _ _ (.int64 _) => true
  | .SLLI _ _ sh | .SRLI _ _ sh | .SRAI _ _ sh => decide (sh < 32)
  | .ADD _ _ _ | .SUB _ _ _ | .SLL _ _ _ | .SLT _ _ _ | .SLTU _ _ _
  | .XOR _ _ _ | .SRL _ _ _ | .SRA _ _ _ | .OR _ _ _ | .AND _ _ _
  | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _ => true
  | _ => false

/-- Exact register-file transformer for any RV32IM ALU operation satisfying `isAluOp32`. -/
noncomputable def evalAluOp32 (op : Operation) (rf : RegFile 32) : RegFile 32 :=
  match op with
  | .LUI rd (.int64 imm) => rf.set rd ((imm.toBitVec.setWidth 32) <<< 12)
  | .ADDI rd rs1 (.int64 imm) => rf.set rd (rf.get rs1 + imm.toBitVec.setWidth 32)
  | .SLTI rd rs1 (.int64 imm) =>
    rf.set rd (cond ((rf.get rs1).slt (imm.toBitVec.setWidth 32)) 1#32 0#32)
  | .SLTIU rd rs1 (.int64 imm) =>
    rf.set rd (cond ((rf.get rs1).ult (imm.toBitVec.setWidth 32)) 1#32 0#32)
  | .XORI rd rs1 (.int64 imm) => rf.set rd (rf.get rs1 ^^^ imm.toBitVec.setWidth 32)
  | .ORI rd rs1 (.int64 imm) => rf.set rd (rf.get rs1 ||| imm.toBitVec.setWidth 32)
  | .ANDI rd rs1 (.int64 imm) => rf.set rd (rf.get rs1 &&& imm.toBitVec.setWidth 32)
  | .SLLI rd rs1 sh => rf.set rd (rf.get rs1 <<< sh)
  | .SRLI rd rs1 sh => rf.set rd ((rf.get rs1).ushiftRight sh)
  | .SRAI rd rs1 sh => rf.set rd ((rf.get rs1).sshiftRight sh)
  | .ADD rd rs1 rs2 => rf.set rd (rf.get rs1 + rf.get rs2)
  | .SUB rd rs1 rs2 => rf.set rd (rf.get rs1 - rf.get rs2)
  | .SLL rd rs1 rs2 => rf.set rd (rf.get rs1 <<< ((rf.get rs2).toNat % 32))
  | .SLT rd rs1 rs2 => rf.set rd (cond ((rf.get rs1).slt (rf.get rs2)) 1#32 0#32)
  | .SLTU rd rs1 rs2 => rf.set rd (cond ((rf.get rs1).ult (rf.get rs2)) 1#32 0#32)
  | .XOR rd rs1 rs2 => rf.set rd (rf.get rs1 ^^^ rf.get rs2)
  | .SRL rd rs1 rs2 => rf.set rd ((rf.get rs1).ushiftRight ((rf.get rs2).toNat % 32))
  | .SRA rd rs1 rs2 => rf.set rd ((rf.get rs1).sshiftRight ((rf.get rs2).toNat % 32))
  | .OR rd rs1 rs2 => rf.set rd (rf.get rs1 ||| rf.get rs2)
  | .AND rd rs1 rs2 => rf.set rd (rf.get rs1 &&& rf.get rs2)
  | .MUL rd rs1 rs2 => rf.set rd (rf.get rs1 * rf.get rs2)
  | .MULH rd rs1 rs2 => rf.set rd (rvMulh (rf.get rs1) (rf.get rs2))
  | .MULHSU rd rs1 rs2 => rf.set rd (rvMulhsu (rf.get rs1) (rf.get rs2))
  | .MULHU rd rs1 rs2 => rf.set rd (rvMulhu (rf.get rs1) (rf.get rs2))
  | _ => rf

/-- Decode `n` consecutive pure-ALU instructions from `subr` starting at `off`. -/
noncomputable def decodeAluBlock (subr : ByteArray) :
    Nat → Nat → Option (List (Nat × Operation))
  | _, 0 => some []
  | off, n + 1 =>
    match decodeAt subr off with
    | some (sz, ins) =>
      if isAluOp32 ins.op then
        (decodeAluBlock subr (off + sz) n).map fun rest => (sz, ins.op) :: rest
      else none
    | none => none

/-- Fold `evalAluOp32` across a list of decoded ALU operations. -/
noncomputable def evalAluOps (rf : RegFile 32) : List (Nat × Operation) → RegFile 32
  | [] => rf
  | (_, op) :: rest => evalAluOps (evalAluOp32 op rf) rest

/-- Total byte size of a decoded instruction block. -/
noncomputable def blockByteSize : List (Nat × Operation) → Nat
  | [] => 0
  | (sz, _) :: rest => sz + blockByteSize rest

/-- Fetch-only `CtProfile.bao1x` leakage trace of a decoded pure-ALU block at `base + off`. -/
noncomputable def aluBlockLeak (base : BitVec 32) :
    Nat → List (Nat × Operation) → LeakTrace 32
  | _, [] => []
  | off, (sz, _) :: rest =>
      .fetch (base + BitVec.ofNat 32 off) sz :: aluBlockLeak base (off + sz) rest

private theorem int64_ofInt_toInt (delta : Int64) : Int64.ofInt delta.toInt = delta :=
  Int64.toBitVec_inj.mp BitVec.ofInt_toInt

/-- Relocatable 1-step pure-ALU rule under `CtProfile.bao1x`. -/
theorem reloc_alu_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {ins : Instr}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size) (hdec : decodeAt subr off = some (sz, ins))
    (halu : isAluOp32 ins.op = true)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := evalAluOp32 ins.op d.regs }, pcAt subrBase (off + sz)⟩,
        tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  have hpc32 : (pcAt subrBase off).toBitVec.setWidth 32 = subrBase + BitVec.ofNat 32 off :=
    pcAt_setWidth32 subrBase off
  cases ins with
  | mk op =>
    cases op with
    | LUI rd imm =>
      cases imm <;> simp only [isAluOp32] at halu <;> try cases halu
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        MachineData.setReg, Operation.leakEvents, Operation.ctClass, ConstExpr.interp!,
        Kraken.Effects.All]
      rw [hpc32, pcAt_add_off, BitVec.signExtend_eq]
      exact hcont
    | ADDI rd rs1 imm | XORI rd rs1 imm | ORI rd rs1 imm | ANDI rd rs1 imm =>
      cases imm <;> simp only [isAluOp32] at halu <;> try cases halu
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        MachineData.setReg, Operation.leakEvents, Operation.ctClass, ConstExpr.interp!,
        Kraken.Effects.All]
      rw [hpc32, pcAt_add_off]
      exact hcont
    | SLTI rd rs1 imm | SLTIU rd rs1 imm =>
      cases imm <;> simp only [isAluOp32] at halu <;> try cases halu
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        MachineData.setReg, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All]
      rw [hpc32, pcAt_add_off, ← Bool.cond_eq_ite]
      dsimp only [ConstExpr.interp!]
      exact hcont
    | SLLI rd rs1 sh | SRLI rd rs1 sh | SRAI rd rs1 sh =>
      simp only [isAluOp32] at halu
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        MachineData.setReg, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All]
      rw [show decide (sh < Config.rv32imc.bits) = true from halu]
      dsimp only [MachineData.setReg, Kraken.Effects.All]
      rw [hpc32, pcAt_add_off]
      exact hcont
    | SLT _ _ _ | SLTU _ _ _ =>
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        MachineData.setReg, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All]
      rw [hpc32, pcAt_add_off, ← Bool.cond_eq_ite]
      exact hcont
    | ADD _ _ _ | SUB _ _ _ | SLL _ _ _
    | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
    | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ =>
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        MachineData.setReg, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All]
      rw [hpc32, pcAt_add_off]
      exact hcont
    | _ => simp only [isAluOp32] at halu; cases halu

/-- **Relocatable Multi-Instruction Reflective ALU-Block Rule (`reloc_aluBlock_step`):**
steps a concrete list `ops` of pure-ALU RV32IM instructions in ONE theorem call from a single
`decodeAluBlock subr off ops.length = some ops` check (`by decide`) for ANY aligned `subrBase`
(zero unreduced `decodeAt` / `Reg.ofBitVec5` terms in the continuation!). -/
theorem reloc_aluBlock_step {subr : ByteArray} {subrBase : BitVec 32} {off : Nat}
    (ops : List (Nat × Operation)) {d : MachineData 32} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hblk : decodeAluBlock subr off ops.length = some ops)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := evalAluOps d.regs ops }, pcAt subrBase (off + blockByteSize ops)⟩,
        tr ++ aluBlockLeak subrBase off ops⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  induction ops generalizing off d tr with
  | nil => simpa [evalAluOps, blockByteSize, aluBlockLeak] using hcont
  | cons hd rest ih =>
    rcases hd with ⟨sz, op⟩
    simp only [List.length_cons, decodeAluBlock] at hblk
    cases hdec : decodeAt subr off with
    | none => rw [hdec] at hblk; cases hblk
    | some p =>
      rcases p with ⟨sz', ins⟩
      rw [hdec] at hblk
      cases halu : isAluOp32 ins.op with
      | false => simp [halu] at hblk
      | true =>
        simp only [halu, ↓reduceIte, Option.map_eq_some_iff] at hblk
        rcases hblk with ⟨rest', hrest, hcons⟩
        injection hcons with hhd htl
        injection hhd with hsz hop
        subst hsz hop htl
        have hoff : off < subr.size := by
          unfold decodeAt at hdec
          split at hdec
          · split at hdec
            · omega
            · cases hdec
          · cases hdec
        refine reloc_alu_step hal hfit hoff hdec halu ?_
        refine ih hrest ?_
        simpa only [evalAluOps, blockByteSize, aluBlockLeak, Nat.add_assoc, List.append_assoc,
          List.singleton_append] using hcont

/-- Relocatable 32-bit word load (`LW rd, imm(rs1)`) step under `CtProfile.bao1x`. -/
theorem reloc_lw_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rd rs1 : Reg} {imm : Int64} {v : BitVec 32} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.LW rd ⟨rs1, .int64 imm⟩⟩))
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec v).At (d.regs.get rs1 + imm.toBitVec.setWidth 32)) ⋆ R)
    (hmal : isAligned .W32 (d.regs.get rs1 + imm.toBitVec.setWidth 32) = true)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := d.regs.set rd v }, pcAt subrBase (off + sz)⟩,
        tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz,
          .load (d.regs.get rs1 + imm.toBitVec.setWidth 32) .W32]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    MemExpr.eval, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All]
  rw [pcAt_setWidth32, pcAt_add_off, load_all_u32_sep hmem hmal]
  dsimp only [MachineData.setReg, Kraken.Effects.All]
  rw [BitVec.signExtend_eq]
  exact hcont

/-- Relocatable 32-bit word store (`SW rs2, imm(rs1)`) step under `CtProfile.bao1x`. -/
theorem reloc_sw_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rs2 rs1 : Reg} {imm : Int64} {old : BitVec 32} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.SW rs2 ⟨rs1, .int64 imm⟩⟩))
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec old).At (d.regs.get rs1 + imm.toBitVec.setWidth 32)) ⋆ R)
    (hmal : isAligned .W32 (d.regs.get rs1 + imm.toBitVec.setWidth 32) = true)
    (hcont : ∀ dm',
      (dm' =⋆ Eq ((UInt32.ofBitVec (d.regs.get rs2)).At
        (d.regs.get rs1 + imm.toBitVec.setWidth 32)) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ d with dmem := dm' }, pcAt subrBase (off + sz)⟩,
          tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz,
            .store (d.regs.get rs1 + imm.toBitVec.setWidth 32) .W32]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    MemExpr.eval, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All]
  rw [pcAt_setWidth32, pcAt_add_off]
  refine store_all_u32_sep_cont hmem hmal fun dm' hdm' => ?_
  exact hcont dm' (by simpa only [BitVec.setWidth_eq] using hdm')

private theorem bv32_and_not1_even (v : BitVec 32) : (v &&& ~~~1#32).toNat % 2 = 0 := by
  have hb : (v &&& ~~~1#32).getLsbD 0 = false := by
    rw [BitVec.getLsbD_and]
    simp
  rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hb
  omega

private theorem setWidth32_zeroExtend64 (v : BitVec 32) :
    (Int64.ofBitVec (v.zeroExtend 64)).toBitVec.setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  change ((v.setWidth 64).setWidth 32).toNat = v.toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt v.isLt]

private theorem pcAt_even {base : BitVec 32} {off : Nat}
    (hal : base.toNat % 2 = 0) (hoff : off % 2 = 0) :
    ((pcAt base off).toBitVec.setWidth 32).toNat % 2 = 0 := by
  rw [pcAt_setWidth32, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Relocatable `jr rs1` (`JALR x0, rs1, 0`) step under `CtProfile.bao1x`. -/
theorem reloc_jr_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat} {rs1 : Reg}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.JALR .x0 rs1 (.int64 0)⟩))
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, Int64.ofBitVec (((d.regs.get rs1) &&& ~~~1#32).zeroExtend 64)⟩,
        tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz,
          .jalr ((d.regs.get rs1) &&& ~~~1#32)]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    MachineData.setReg, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass,
    Kraken.Effects.All]
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have hx0 : ∀ v, d.regs.set .x0 v = d.regs := fun v => by simp [RegFile.set]
  have hpc32 : (pcAt subrBase off).toBitVec.setWidth 32 = subrBase + BitVec.ofNat 32 off :=
    pcAt_setWidth32 subrBase off
  have hadd0 : d.regs.get rs1 + (0 : Int64).toBitVec.setWidth 32 = d.regs.get rs1 := by
    rw [h0, BitVec.add_zero]
  rw [hpc32]
  change Kraken.Effects.All
    (fun ms' => Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      { ms := ms', leak := tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz,
        .jalr ((d.regs.get rs1 + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32)] })
    (if ((Int64.ofBitVec (((d.regs.get rs1 + (0 : Int64).toBitVec.setWidth 32) &&&
        ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32).toNat % 2 = 0
      then Kraken.Effects.done
        { data := { d with regs := d.regs.set .x0 _ },
          pc := Int64.ofBitVec (((Int64.ofBitVec (((d.regs.get rs1 +
            (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth
            32).zeroExtend 64) }
      else _)
  rw [hadd0, setWidth32_zeroExtend64, bv32_and_not1_even, ite_eq_left rfl, hx0]
  exact hcont

/-- Relocatable `ret` (`JALR x0, ra, 0`) step under `CtProfile.bao1x`. -/
theorem reloc_ret_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64)⟩,
        tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz,
          .jalr ((d.regs.get .ra) &&& ~~~1#32)]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ :=
  reloc_jr_step hal hfit hoff hdec hcont

/-- Relocatable unconditional jump (`JAL rd, delta`) step under `CtProfile.bao1x`. -/
theorem reloc_jal_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rd : Reg} {delta : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.JAL rd (.int64 delta)⟩))
    (hlo : 0 ≤ (off : Int) + delta.toInt)
    (hhi : subrBase.toNat + ((off : Int) + delta.toInt).toNat < 2 ^ 32)
    (hpar : ((off : Int) + delta.toInt).toNat % 2 = 0)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := d.regs.set rd (subrBase + BitVec.ofNat 32 (off + sz)) },
          pcAt subrBase ((off : Int) + delta.toInt).toNat⟩,
        tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .jump]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    MachineData.setReg, ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass,
    Kraken.Effects.All]
  have hbt : pcAt subrBase off + delta = pcAt subrBase ((off : Int) + delta.toInt).toNat := by
    conv => lhs; rw [← int64_ofInt_toInt delta]
    exact pcAt_add_int hlo hhi (by omega)
  have hev := pcAt_even hal hpar
  change Kraken.Effects.All
    (fun ms' => Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      { ms := ms', leak := tr ++ [.fetch ((pcAt subrBase off).toBitVec.setWidth 32) sz, .jump] })
    (if ((pcAt subrBase off + delta).toBitVec.setWidth 32).toNat % 2 = 0
      then Kraken.Effects.done
        { data := { d with regs := d.regs.set rd ((Int64.ofBitVec
            (((pcAt subrBase off).toBitVec.setWidth 32 +
              BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32) },
          pc := Int64.ofBitVec (((pcAt subrBase off + delta).toBitVec.setWidth 32).zeroExtend 64) }
      else _)
  rw [hbt, hev, ite_eq_left rfl, pcAt_nextPc, pcAt_setWidth32, pcAt_setWidth32, pcAt_setWidth32]
  exact hcont

/-- Relocatable conditional branch (`BNE rs1, rs2, delta`) step under `CtProfile.bao1x`. -/
theorem reloc_bne_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {delta : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.BNE rs1 rs2 (.int64 delta)⟩))
    (hlo : (d.regs.get rs1 != d.regs.get rs2) = true → 0 ≤ (off : Int) + delta.toInt)
    (hhi : (d.regs.get rs1 != d.regs.get rs2) = true →
      subrBase.toNat + ((off : Int) + delta.toInt).toNat < 2 ^ 32)
    (hpar : (d.regs.get rs1 != d.regs.get rs2) = true → ((off : Int) + delta.toInt).toNat % 2 = 0)
    (hcont :
      let taken := d.regs.get rs1 != d.regs.get rs2
      let nextPc :=
        if taken then pcAt subrBase ((off : Int) + delta.toInt).toNat
        else pcAt subrBase (off + sz)
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, nextPc⟩, tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
    Kraken.Effects.All]
  rw [pcAt_nextPc, pcAt_setWidth32]
  cases ht : (d.regs.get rs1 != d.regs.get rs2) with
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hcont ⊢
    exact hcont
  | true =>
    simp only [ht, ↓reduceIte] at hcont ⊢
    have hbt : pcAt subrBase off + delta = pcAt subrBase ((off : Int) + delta.toInt).toNat := by
      conv => lhs; rw [← int64_ofInt_toInt delta]
      exact pcAt_add_int (hlo ht) (hhi ht) (by omega)
    have hev := pcAt_even hal (hpar ht)
    rw [hbt]
    change Kraken.Effects.All _
      (if ((pcAt subrBase ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).toNat % 2 = 0
        then Kraken.Effects.done
          { data := d,
            pc := Int64.ofBitVec (((pcAt subrBase
              ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).zeroExtend 64) }
        else _)
    rw [hev, ite_eq_left rfl, pcAt_setWidth32]
    exact hcont

/-- Relocatable conditional branch (`BEQ rs1, rs2, delta`) step under `CtProfile.bao1x`. -/
theorem reloc_beq_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {delta : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.BEQ rs1 rs2 (.int64 delta)⟩))
    (hlo : (d.regs.get rs1 == d.regs.get rs2) = true → 0 ≤ (off : Int) + delta.toInt)
    (hhi : (d.regs.get rs1 == d.regs.get rs2) = true →
      subrBase.toNat + ((off : Int) + delta.toInt).toNat < 2 ^ 32)
    (hpar : (d.regs.get rs1 == d.regs.get rs2) = true → ((off : Int) + delta.toInt).toNat % 2 = 0)
    (hcont :
      let taken := d.regs.get rs1 == d.regs.get rs2
      let nextPc :=
        if taken then pcAt subrBase ((off : Int) + delta.toInt).toNat
        else pcAt subrBase (off + sz)
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, nextPc⟩, tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
    Kraken.Effects.All]
  rw [pcAt_nextPc, pcAt_setWidth32]
  cases ht : (d.regs.get rs1 == d.regs.get rs2) with
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hcont ⊢
    exact hcont
  | true =>
    simp only [ht, ↓reduceIte] at hcont ⊢
    have hbt : pcAt subrBase off + delta = pcAt subrBase ((off : Int) + delta.toInt).toNat := by
      conv => lhs; rw [← int64_ofInt_toInt delta]
      exact pcAt_add_int (hlo ht) (hhi ht) (by omega)
    have hev := pcAt_even hal (hpar ht)
    rw [hbt]
    change Kraken.Effects.All _
      (if ((pcAt subrBase ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).toNat % 2 = 0
        then Kraken.Effects.done
          { data := d,
            pc := Int64.ofBitVec (((pcAt subrBase
              ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).zeroExtend 64) }
        else _)
    rw [hev, ite_eq_left rfl, pcAt_setWidth32]
    exact hcont

/-- Relocatable conditional branch (`BGE rs1, rs2, delta`) step under `CtProfile.bao1x`. -/
theorem reloc_bge_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {delta : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.BGE rs1 rs2 (.int64 delta)⟩))
    (hlo : (!(d.regs.get rs1).slt (d.regs.get rs2)) = true → 0 ≤ (off : Int) + delta.toInt)
    (hhi : (!(d.regs.get rs1).slt (d.regs.get rs2)) = true →
      subrBase.toNat + ((off : Int) + delta.toInt).toNat < 2 ^ 32)
    (hpar : (!(d.regs.get rs1).slt (d.regs.get rs2)) = true →
      ((off : Int) + delta.toInt).toNat % 2 = 0)
    (hcont :
      let taken := !(d.regs.get rs1).slt (d.regs.get rs2)
      let nextPc :=
        if taken then pcAt subrBase ((off : Int) + delta.toInt).toNat
        else pcAt subrBase (off + sz)
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, nextPc⟩, tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
    Kraken.Effects.All]
  rw [pcAt_nextPc, pcAt_setWidth32]
  cases ht : (!(d.regs.get rs1).slt (d.regs.get rs2)) with
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hcont ⊢
    exact hcont
  | true =>
    simp only [ht, ↓reduceIte] at hcont ⊢
    have hbt : pcAt subrBase off + delta = pcAt subrBase ((off : Int) + delta.toInt).toNat := by
      conv => lhs; rw [← int64_ofInt_toInt delta]
      exact pcAt_add_int (hlo ht) (hhi ht) (by omega)
    have hev := pcAt_even hal (hpar ht)
    rw [hbt]
    change Kraken.Effects.All _
      (if ((pcAt subrBase ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).toNat % 2 = 0
        then Kraken.Effects.done
          { data := d,
            pc := Int64.ofBitVec (((pcAt subrBase
              ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).zeroExtend 64) }
        else _)
    rw [hev, ite_eq_left rfl, pcAt_setWidth32]
    exact hcont


/-! ## 4. Compact BitVec Carry/Borrow & Offset Helpers -/

theorem bv32_add_carry_nat (a b : BitVec 32) :
    let s := a + b
    let c : BitVec 32 := cond (s.ult b) 1#32 0#32
    s.toNat + 2 ^ 32 * c.toNat = a.toNat + b.toNat ∧ c.toNat ≤ 1 := by
  have h := u32_add_carry_spec b a
  rw [BitVec.add_comm, Nat.add_comm b.toNat] at h
  simpa only [Bool.cond_eq_ite] using h

theorem bv32_sub_borrow_nat (a b : BitVec 32) :
    let d := a - b
    let c : BitVec 32 := cond (a.ult b) 1#32 0#32
    d.toNat + b.toNat = a.toNat + 2 ^ 32 * c.toNat ∧ c.toNat ≤ 1 := by
  simpa only [Bool.cond_eq_ite] using u32_sub_borrow_spec a b

theorem bv32_sub_toNat_of_le {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt
  rw [BitVec.toNat_sub]
  omega

theorem bv32_add_toNat_of_lt {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  omega

theorem i64_setWidth32_ofNat (n : Nat) :
    (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n).toNat % 2 ^ 32 = n % 2 ^ 32
  rw [BitVec.toNat_ofNat]
  have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h64, Nat.mod_mul_right_mod]

/-- Relocatable `LW rd, off(rs1)` with nonnegative `off : Nat` directly in `BitVec.ofNat 32`. -/
theorem reloc_lw_off {subr : ByteArray} {subrBase : BitVec 32} {pcOff sz off : Nat}
    {rd rs1 : Reg} {v : BitVec 32} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : pcOff < subr.size)
    (hdec : decodeAt subr pcOff = some (sz, ⟨.LW rd ⟨rs1, .int64 (Int64.ofNat off)⟩⟩))
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec v).At (d.regs.get rs1 + BitVec.ofNat 32 off)) ⋆ R)
    (hmal : isAligned .W32 (d.regs.get rs1 + BitVec.ofNat 32 off) = true)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := d.regs.set rd v }, pcAt subrBase (pcOff + sz)⟩,
        tr ++ [.fetch (subrBase + BitVec.ofNat 32 pcOff) sz,
          .load (d.regs.get rs1 + BitVec.ofNat 32 off) .W32]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase pcOff⟩, tr⟩ := by
  refine reloc_lw_step (v := v) (R := R) hal hfit hoff hdec ?_ ?_ ?_
  · rwa [i64_setWidth32_ofNat]
  · rwa [i64_setWidth32_ofNat]
  · rwa [i64_setWidth32_ofNat]

/-- Relocatable `SW rs2, off(rs1)` with nonnegative `off : Nat` directly in `BitVec.ofNat 32`. -/
theorem reloc_sw_off {subr : ByteArray} {subrBase : BitVec 32} {pcOff sz off : Nat}
    {rs2 rs1 : Reg} {old : BitVec 32} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : pcOff < subr.size)
    (hdec : decodeAt subr pcOff = some (sz, ⟨.SW rs2 ⟨rs1, .int64 (Int64.ofNat off)⟩⟩))
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec old).At (d.regs.get rs1 + BitVec.ofNat 32 off)) ⋆ R)
    (hmal : isAligned .W32 (d.regs.get rs1 + BitVec.ofNat 32 off) = true)
    (hcont : ∀ dm',
      (dm' =⋆ Eq ((UInt32.ofBitVec (d.regs.get rs2)).At
        (d.regs.get rs1 + BitVec.ofNat 32 off)) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ d with dmem := dm' }, pcAt subrBase (pcOff + sz)⟩,
          tr ++ [.fetch (subrBase + BitVec.ofNat 32 pcOff) sz,
            .store (d.regs.get rs1 + BitVec.ofNat 32 off) .W32]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase pcOff⟩, tr⟩ := by
  refine reloc_sw_step (old := old) (R := R) hal hfit hoff hdec ?_ ?_ fun dm' hdm' => ?_
  · rwa [i64_setWidth32_ofNat]
  · rwa [i64_setWidth32_ofNat]
  · rw [i64_setWidth32_ofNat] at hdm' ⊢
    exact hcont dm' hdm'

/-! ## 5. Fast Halfword-Direct Decoding (`decodeHwsAt` — Zero `ByteArray.push` in `decide`!) -/

/-- Direct RV32IMC decode at halfword index `idx` of a `List (BitVec 16)` (O(idx), zero
`ByteArray.push` construction in kernel `decide`!). -/
noncomputable def decodeHwsAt (hws : List (BitVec 16)) (idx : Nat) : Option (Nat × Instr) :=
  match hws[idx]? with
  | none => none
  | some hw =>
    if hw.extractLsb' 0 2 == 3#2 then
      match hws[idx + 1]? with
      | none => none
      | some hi => (decode32 .RV32 (hi ++ hw)).map fun ins => (4, ins)
    else (decode16 .RV32 hw).map fun ins => (2, ins)

/-- Direct `n`-instruction pure-ALU block decode on `List (BitVec 16)` at halfword `idx`. -/
noncomputable def decodeHwsAluBlock (hws : List (BitVec 16)) :
    Nat → Nat → Option (List (Nat × Operation))
  | _, 0 => some []
  | idx, n + 1 =>
    match decodeHwsAt hws idx with
    | some (sz, ins) =>
      if isAluOp32 ins.op then
        (decodeHwsAluBlock hws (idx + sz / 2) n).map fun rest => (sz, ins.op) :: rest
      else none
    | none => none

theorem size_bioHalfwordsToBytes (hws : List (BitVec 16)) :
    (bioHalfwordsToBytes hws).size = 2 * hws.length := by
  simpa [bioHalfwordsToBytes] using (bioHalfwordsToBytes_fold_eq hws ByteArray.empty).1

private theorem readU16LE_bioHalfwordsToBytes (hws : List (BitVec 16)) (idx : Nat)
    (hi : idx < hws.length) :
    readU16LE (bioHalfwordsToBytes hws) (2 * idx) = hws[idx] := by
  have hb := (bioHalfwordsToBytes_fold_eq hws ByteArray.empty).2.2
  have h0 := hb (2 * idx) (by omega)
  have h1 := hb (2 * idx + 1) (by omega)
  simp only [ByteArray.size_empty, Nat.zero_add,
    show (2 * idx) / 2 = idx by omega, show (2 * idx) % 2 = 0 by omega,
    show (2 * idx + 1) / 2 = idx by omega, show (2 * idx + 1) % 2 = 1 by omega,
    ↓reduceIte, show ¬ (1 = 0) by decide] at h0 h1
  unfold readU16LE
  change (byteAt (bioHalfwordsToBytes hws) (2 * idx + 1)).toBitVec ++
      (byteAt (bioHalfwordsToBytes hws) (2 * idx)).toBitVec = hws[idx]
  unfold bioHalfwordsToBytes
  rw [h0, h1, UInt8.toBitVec_ofBitVec, UInt8.toBitVec_ofBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> simp_all <;> omega

private theorem readU32LE_bioHalfwordsToBytes (hws : List (BitVec 16)) (idx : Nat)
    (hi : idx + 1 < hws.length) :
    readU32LE (bioHalfwordsToBytes hws) (2 * idx) = hws[idx + 1] ++ hws[idx]'(by omega) := by
  have hb := (bioHalfwordsToBytes_fold_eq hws ByteArray.empty).2.2
  have h0 := hb (2 * idx) (by omega)
  have h1 := hb (2 * idx + 1) (by omega)
  have h2 := hb (2 * idx + 2) (by omega)
  have h3 := hb (2 * idx + 3) (by omega)
  simp only [ByteArray.size_empty, Nat.zero_add,
    show (2 * idx) / 2 = idx by omega, show (2 * idx) % 2 = 0 by omega,
    show (2 * idx + 1) / 2 = idx by omega, show (2 * idx + 1) % 2 = 1 by omega,
    show (2 * idx + 2) / 2 = idx + 1 by omega, show (2 * idx + 2) % 2 = 0 by omega,
    show (2 * idx + 3) / 2 = idx + 1 by omega, show (2 * idx + 3) % 2 = 1 by omega,
    ↓reduceIte, show ¬ (1 = 0) by decide] at h0 h1 h2 h3
  unfold readU32LE
  change (byteAt (bioHalfwordsToBytes hws) (2 * idx + 3)).toBitVec ++
    ((byteAt (bioHalfwordsToBytes hws) (2 * idx + 2)).toBitVec ++
      ((byteAt (bioHalfwordsToBytes hws) (2 * idx + 1)).toBitVec ++
        (byteAt (bioHalfwordsToBytes hws) (2 * idx)).toBitVec)) =
    hws[idx + 1] ++ hws[idx]'(by omega)
  unfold bioHalfwordsToBytes
  rw [h0, h1, h2, h3, UInt8.toBitVec_ofBitVec, UInt8.toBitVec_ofBitVec,
    UInt8.toBitVec_ofBitVec, UInt8.toBitVec_ofBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : k < 8
  · simp [h8, show k < 16 by omega, show k < 24 by omega]
  · by_cases h16 : k < 16
    · simp [h8, h16, show k < 24 by omega, show k - 8 < 8 by omega,
        show 8 + (k - 8) = k by omega]
    · by_cases h24 : k < 24
      · simp [h16, h24, show k - 16 < 8 by omega]
      · simp [h16, h24, show k - 24 < 8 by omega, show 8 + (k - 24) = k - 16 by omega]

/-- Exact equivalence between `decodeAt (bioHalfwordsToBytes hws) off` and fast `decodeHwsAt`. -/
theorem decodeAt_bioHalfwordsToBytes (hws : List (BitVec 16)) (off : Nat) (he : off % 2 = 0) :
    decodeAt (bioHalfwordsToBytes hws) off = decodeHwsAt hws (off / 2) := by
  have hoff : off = 2 * (off / 2) := by omega
  unfold decodeAt decodeHwsAt
  rw [size_bioHalfwordsToBytes]
  simp only [he, ↓reduceIte]
  by_cases h1 : off / 2 < hws.length
  · have h2 : off + 2 ≤ 2 * hws.length := by omega
    simp only [h2, ↓reduceIte, List.getElem?_eq_getElem h1]
    have hu16 : readU16LE (bioHalfwordsToBytes hws) off = hws[off / 2] := by
      conv => lhs; rw [hoff]
      exact readU16LE_bioHalfwordsToBytes hws (off / 2) h1
    rw [hu16]
    split
    · by_cases h3 : off / 2 + 1 < hws.length
      · have h4 : off + 4 ≤ 2 * hws.length := by omega
        simp only [h4, ↓reduceIte, List.getElem?_eq_getElem h3]
        have hu32 : readU32LE (bioHalfwordsToBytes hws) off = hws[off / 2 + 1] ++ hws[off / 2] := by
          conv => lhs; rw [hoff]
          exact readU32LE_bioHalfwordsToBytes hws (off / 2) h3
        rw [hu32]
      · have h4 : ¬ (off + 4 ≤ 2 * hws.length) := by omega
        simp only [h4, ↓reduceIte, List.getElem?_eq_none (by omega : hws.length ≤ off / 2 + 1)]
    · rfl
  · have h2 : ¬ (off + 2 ≤ 2 * hws.length) := by omega
    simp only [h2, ↓reduceIte, List.getElem?_eq_none (by omega : hws.length ≤ off / 2)]

/-- Fast `decodeAt` constructor discharging via `decodeHwsAt` (zero `ByteArray.push`). -/
theorem decodeAt_of_hws {hws : List (BitVec 16)} {off sz : Nat} {ins : Instr}
    (he : off % 2 = 0) (h : decodeHwsAt hws (off / 2) = some (sz, ins)) :
    decodeAt (bioHalfwordsToBytes hws) off = some (sz, ins) :=
  (decodeAt_bioHalfwordsToBytes hws off he).trans h

/-- Fast `decodeAluBlock` constructor via `decodeHwsAluBlock` (zero `ByteArray.push`). -/
theorem decodeAluBlock_of_hws {hws : List (BitVec 16)} {off : Nat} {ops : List (Nat × Operation)}
    (he : off % 2 = 0) (h : decodeHwsAluBlock hws (off / 2) ops.length = some ops) :
    decodeAluBlock (bioHalfwordsToBytes hws) off ops.length = some ops := by
  have haux : ∀ n off, off % 2 = 0 →
      decodeAluBlock (bioHalfwordsToBytes hws) off n = decodeHwsAluBlock hws (off / 2) n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro off he'
      unfold decodeAluBlock decodeHwsAluBlock
      rw [decodeAt_bioHalfwordsToBytes hws off he']
      cases hdec : decodeHwsAt hws (off / 2) with
      | none => rfl
      | some p =>
        rcases p with ⟨sz, ins⟩
        have hsz2 : sz = 2 ∨ sz = 4 := by
          unfold decodeHwsAt at hdec
          cases h0 : hws[off / 2]? with
          | none => rw [h0] at hdec; cases hdec
          | some hw =>
            rw [h0] at hdec
            dsimp only at hdec
            split at hdec
            · cases h1 : hws[off / 2 + 1]? with
              | none => rw [h1] at hdec; cases hdec
              | some hi =>
                rw [h1] at hdec
                cases hd : decode32 .RV32 (hi ++ hw) <;> simp [hd] at hdec
                exact Or.inr hdec.1.symm
            · cases hd : decode16 .RV32 hw <;> simp [hd] at hdec
              exact Or.inl hdec.1.symm
        dsimp only
        split
        · have he2 : (off + sz) % 2 = 0 := by omega
          have hdiv : (off + sz) / 2 = off / 2 + sz / 2 := by omega
          rw [ih (off + sz) he2, hdiv]
        · rfl
  exact (haux ops.length off he).trans h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
