/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataX25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.StaticCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Shared Foundation for 3-BIO X25519 (`X25519_3Bio.Common`)

Zero-Kraken-TCB public foundation for all 3 linked Baochip-1x BIO X25519 firmware images
(`x25519_3core_c0`, `x25519_3core_c1`, `x25519_3core_c2`):

1. **Parametric Linked-Image Descriptor (`CoreImg`):**
   Covers all 3 cores (`c0Img`, `c1Img`, `c2Img`) with O(chunks) halfword lookup (`hwAt`),
   `bioDecode` lookup (`decodeAt`), stack-disjointness (`isStackAddrFor`), and direct bridge
   from `VexPerspective.TargetImemsLoaded .x25519_3bio`.
2. **Kahn-Aware Per-Core Execution Predicate (`CommEvent`, `StepMatchesComm`, `CoreExec`,
   `CorePark`):**
   Completely decouples per-core instruction proofs (`Core0*`, `Core1*`, `Core2*`) from
   `BioSharedState` while capturing exact blocking/stepping semantics for FIFOs (`x16..x19`),
   events (`x28..x30`), `x31` clock reads, final halt trap, and infinite park loops.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

@[expose] public section

/-! ## 1. Parametric Per-Core Linked-Image Descriptor (`CoreImg`) -/

/-- Static descriptor for one Baochip-1x BIO `.text`-only firmware image loaded at word `0`. -/
structure CoreImg where
  img : BioCryptoImage
  nHws : Nat
  nWords : Nat
  textBytes : Nat
  stackBaseWord : Nat
  hTextBytes : textBytes = 2 * nHws
  hWords : nWords = (nHws + 1) / 2
  hHwsLen : img.textHalfwords.length = nHws
  hNoRodata : img.rodataWords = []
  hStackGe : nWords ≤ stackBaseWord
  hStackLe : stackBaseWord ≤ 1024

/-- All halfword chunks (`≤ 64` halfwords each) of `ci.img`. -/
def CoreImg.hwChunks (ci : CoreImg) : List (List (BitVec 16)) :=
  (ci.img.textRegions.map regionToHwChunks).flatten

/-- Fast O(chunks) halfword lookup in `ci.img`. -/
def CoreImg.hwAt (ci : CoreImg) (idx : Nat) : BitVec 16 :=
  chunksGetHw ci.hwChunks idx

/-- Fast `bioDecode` at even byte PC `pc` in `ci.img`. -/
def CoreImg.decodeAt (ci : CoreImg) (pc : Nat) : Option DecodedBioInstr :=
  let idx := pc / 2
  let lo := ci.hwAt idx
  let hi := ci.hwAt (idx + 1)
  bioDecode lo (hi ++ lo)

/-- Core local RAM `im` holds every 32-bit word of `ci.img` at word indices `0 .. ci.nWords - 1`. -/
def CoreImg.Loaded (ci : CoreImg) (im : Imem) : Prop :=
  ImemMatchesImage im ci.img

/-- Stack word-aligned address predicate for `ci` (`4 * ci.stackBaseWord ≤ a < 0x1000`). -/
def CoreImg.isStackAddr (ci : CoreImg) (a : BitVec 32) : Prop :=
  4 * ci.stackBaseWord ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.toNat % 4 = 0

theorem CoreImg.isStackAddr_to_local (ci : CoreImg) {a : BitVec 32} (h : ci.isStackAddr a) :
    isLocalWordAddr a :=
  ⟨h.2.1, h.2.2⟩

theorem CoreImg.isStackAddr_wordIdx_ge (ci : CoreImg) {a : BitVec 32} (h : ci.isStackAddr a) :
    ci.stackBaseWord ≤ (a.extractLsb' 2 10).toNat := by
  have ⟨h1, h2, _⟩ := h
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem CoreImg.imemWords_length (ci : CoreImg) :
    (imemWordsOfImage ci.img).length = ci.nWords := by
  simp only [imemWordsOfImage, ci.hNoRodata, List.append_nil,
    packHalfwordsToWords32_length, ci.hHwsLen, ci.hWords]

theorem CoreImg.loaded_writeWord_stack (ci : CoreImg) {im : Imem} (him : ci.Loaded im)
    {idx : BitVec 10} (hge : ci.stackBaseWord ≤ idx.toNat) (v : BitVec 32) :
    ci.Loaded (im.writeWord idx v) := by
  intro i hi
  rw [ci.imemWords_length] at hi
  have hne : idx ≠ BitVec.ofNat 10 i := fun heq => by
    have := congrArg BitVec.toNat heq
    have hlt : i < 2 ^ 10 := by have := ci.hStackGe; have := ci.hStackLe; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    have := ci.hStackGe; omega
  rw [WordMem.readWord_writeWord_ne im hne v]
  exact him i (by rw [ci.imemWords_length]; exact hi)

private theorem regionToHwChunks_flatten' (r : BioTextRegion) :
    (regionToHwChunks r).flatten = r.toHalfwords := by
  cases r with
  | exec _ => rfl
  | haltTrap _ => simp [regionToHwChunks, BioTextRegion.toHalfwords]
  | inlinePool _ => simp [regionToHwChunks, BioTextRegion.toHalfwords]

private theorem hwChunks_flatten (ci : CoreImg) :
    ci.hwChunks.flatten = ci.img.textHalfwords := by
  unfold CoreImg.hwChunks BioCryptoImage.textHalfwords regionsToHalfwords
  induction ci.img.textRegions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatten_append,
      regionToHwChunks_flatten', ih]

private theorem chunksGetHw_eq_flatten' :
    ∀ (cs : List (List (BitVec 16))) (idx : Nat) (h : idx < cs.flatten.length),
      chunksGetHw cs idx = cs.flatten[idx]'h
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: rest, idx, h => by
    simp only [chunksGetHw, List.flatten_cons]
    by_cases hlt : idx < c.length
    · simp only [hlt, ↓reduceIte, List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [hlt, ↓reduceIte]
      have hge : c.length ≤ idx := Nat.le_of_not_lt hlt
      have hrest : idx - c.length < rest.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at h; omega
      rw [chunksGetHw_eq_flatten' rest (idx - c.length) hrest, List.getElem_append_right hge]

theorem CoreImg.hwAt_eq (ci : CoreImg) (idx : Nat) (hi : idx < ci.nHws) :
    ci.hwAt idx = ci.img.textHalfwords[idx]'(by rw [ci.hHwsLen]; exact hi) := by
  unfold CoreImg.hwAt
  have hlen : ci.hwChunks.flatten.length = ci.nHws := by
    rw [hwChunks_flatten, ci.hHwsLen]
  have h1 := chunksGetHw_eq_flatten' ci.hwChunks idx (by omega)
  rw [h1]
  have hf := hwChunks_flatten ci
  grind

private theorem packHalfwordsToWords32_getElem :
    ∀ (hws : List (BitVec 16)) (i : Nat) (h1 : 2 * i < hws.length),
      (packHalfwordsToWords32 hws)[i]'(by rw [packHalfwordsToWords32_length]; omega) =
        (if h2 : 2 * i + 1 < hws.length then hws[2 * i + 1]'h2 else 0#16) ++ hws[2 * i]'h1
  | [], _, h1 => absurd h1 (Nat.not_lt_zero _)
  | [lo], 0, _ => rfl
  | [lo], i + 1, h1 => by simp at h1
  | lo :: hi :: rest, 0, _ => by simp [packHalfwordsToWords32]
  | lo :: hi :: rest, i + 1, h1 => by
    simp only [packHalfwordsToWords32, List.getElem_cons_succ]
    have h1' : 2 * i < rest.length := by simp at h1; omega
    have ih := packHalfwordsToWords32_getElem rest i h1'
    have hcond : (2 * (i + 1) + 1 < (lo :: hi :: rest).length) ↔ (2 * i + 1 < rest.length) := by
      simp; omega
    rw [ih]
    by_cases h2 : 2 * i + 1 < rest.length
    · have h2' : 2 * (i + 1) + 1 < (lo :: hi :: rest).length := hcond.mpr h2
      simp only [h2, h2', ↓reduceDIte]
      grind
    · have h2' : ¬(2 * (i + 1) + 1 < (lo :: hi :: rest).length) := mt hcond.mp h2
      simp only [h2, h2', ↓reduceDIte]
      grind

theorem CoreImg.loaded_readWord (ci : CoreImg) {im : Imem} (hload : ci.Loaded im)
    {i : Nat} (hi : 2 * i < ci.nHws) :
    im.readWord (BitVec.ofNat 10 i) =
      (if 2 * i + 1 < ci.nHws then ci.hwAt (2 * i + 1) else 0#16) ++ ci.hwAt (2 * i) := by
  have hiW : i < (imemWordsOfImage ci.img).length := by
    rw [ci.imemWords_length, ci.hWords]; omega
  rw [hload i hiW]
  simp only [imemWordsOfImage, ci.hNoRodata, List.append_nil]
  have hget := packHalfwordsToWords32_getElem ci.img.textHalfwords i
    (by rw [ci.hHwsLen]; exact hi)
  rw [hget, ci.hwAt_eq (2 * i) hi]
  by_cases h2 : 2 * i + 1 < ci.nHws
  · have h2' : 2 * i + 1 < ci.img.textHalfwords.length := by rw [ci.hHwsLen]; exact h2
    simp only [h2, h2', ↓reduceDIte, ↓reduceIte, ci.hwAt_eq (2 * i + 1) h2]
  · have h2' : ¬(2 * i + 1 < ci.img.textHalfwords.length) := by rw [ci.hHwsLen]; exact h2
    simp only [h2, h2', ↓reduceDIte, ↓reduceIte]

theorem bioReadWord32_of_local_cid (cid : CoreId) {sh : BioSharedState} {a : BitVec 32}
    (h : a.toNat < 0x1000) :
    bioReadWord32 cid sh a = (sh.imems.get cid).readWord (a.extractLsb' 2 10) := by
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]

theorem bioWriteWord32_of_local_cid (cid : CoreId) (sh : BioSharedState) {a : BitVec 32}
    (h : a.toNat < 0x1000) (v : BitVec 32) :
    bioWriteWord32 cid sh a v =
      { sh with imems :=
        sh.imems.set cid ((sh.imems.get cid).writeWord (a.extractLsb' 2 10) v) } := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]
  simp only [WordMem.writeMasked, show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, mergeWordMask_all]

private theorem extractLsb'_lo16' (hi lo : BitVec 16) : (hi ++ lo).extractLsb' 0 16 = lo := by grind
private theorem extractLsb'_hi16' (hi lo : BitVec 16) : (hi ++ lo).extractLsb' 16 16 = hi := by
    grind

theorem CoreImg.bioFetchHalf_eq (ci : CoreImg) (cid : CoreId) {sh : BioSharedState}
    (hload : ci.Loaded (sh.imems.get cid))
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < ci.textBytes) :
    bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32) = ci.hwAt (pc / 2) := by
  have hTB := ci.hTextBytes
  have hStk := ci.hStackGe
  have hLe := ci.hStackLe
  have hW := ci.hWords
  have hpcLt : pc < 0x1000 := by omega
  have hmask := bv32_even_and_not1 heven (by omega)
  have hlt1000 : (BitVec.ofNat 32 pc).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]; omega
  have hidx : (BitVec.ofNat 32 pc).extractLsb' 2 10 = BitVec.ofNat 10 (pc / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hb1 : (BitVec.ofNat 32 pc).getLsbD 1 = decide ((pc / 2) % 2 = 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)]
    by_cases hm : (pc / 2) % 2 = 1 <;> simp [hm]
  rw [hmask]; unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_of_local_cid cid hlt1000, hidx, ci.loaded_readWord hload (by omega), hb1]
  by_cases hm : (pc / 2) % 2 = 1
  · have h2 : pc / 2 < ci.nHws := by omega
    simp only [hm, decide_true, ↓reduceIte, extractLsb'_hi16',
      show 2 * (pc / 4) + 1 = pc / 2 by omega, h2]
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, extractLsb'_lo16',
      show 2 * (pc / 4) = pc / 2 by omega]

theorem CoreImg.bioFetchWord32_eq (ci : CoreImg) (cid : CoreId) {sh : BioSharedState}
    (hload : ci.Loaded (sh.imems.get cid))
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc + 2 < ci.textBytes) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32) =
      ci.hwAt (pc / 2 + 1) ++ ci.hwAt (pc / 2) := by
  have hTB := ci.hTextBytes; have hStk := ci.hStackGe; have hLe := ci.hStackLe; have hW := ci.hWords
  have hmask := bv32_even_and_not1 heven (by omega)
  have hadd2 : BitVec.ofNat 32 pc + 2#32 = BitVec.ofNat 32 (pc + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hmask2 := bv32_even_and_not1 (pc := pc + 2) (by omega) (by omega)
  have h1 := ci.bioFetchHalf_eq cid hload heven (by omega)
  have h2 := ci.bioFetchHalf_eq cid hload (pc := pc + 2) (by omega) hlt
  rw [hmask] at h1 ⊢; rw [hmask2] at h2
  rw [show (pc + 2) / 2 = pc / 2 + 1 by omega] at h2
  unfold bioFetchWord32
  rw [hadd2]
  exact (congrArg (· ++ _) h2).trans (congrArg (_ ++ ·) h1)

theorem CoreImg.bioDecode_eq (ci : CoreImg) (cid : CoreId) {sh : BioSharedState}
    (hload : ci.Loaded (sh.imems.get cid))
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < ci.textBytes)
    (h16 : pc + 2 < ci.textBytes ∨ (ci.hwAt (pc / 2)).extractLsb' 0 2 ≠ 3#2) :
    bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
              (bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) =
      ci.decodeAt pc := by
  rw [ci.bioFetchHalf_eq cid hload heven hlt]
  rcases h16 with hlt2 | hcomp
  · rw [ci.bioFetchWord32_eq cid hload heven hlt2]; rfl
  · unfold CoreImg.decodeAt bioDecode
    simp [beq_false_of_ne hcomp]

/-! ## 2. Concrete Descriptors for `x25519_3core_c{0,1,2}` -/

theorem c0_hws_len : x25519_3core_c0.textHalfwords.length = 1926 := by
  have h := (checkBioCryptoImage_sound _ x25519_3core_c0_cert).2.2.1
  have hb : x25519_3core_c0.textBytes = 3852 := rfl
  rw [hb] at h; omega

theorem c1_hws_len : x25519_3core_c1.textHalfwords.length = 1965 := by
  have h := (checkBioCryptoImage_sound _ x25519_3core_c1_cert).2.2.1
  have hb : x25519_3core_c1.textBytes = 3930 := rfl
  rw [hb] at h; omega

theorem c2_hws_len : x25519_3core_c2.textHalfwords.length = 1882 := by
  have h := (checkBioCryptoImage_sound _ x25519_3core_c2_cert).2.2.1
  have hb : x25519_3core_c2.textBytes = 3764 := rfl
  rw [hb] at h; omega

/-- Core 0 (`x25519_3core_c0`): 3,852 B `.text` (`963` words), `208 B` peak stack (`≥ 972`). -/
def c0Img : CoreImg where
  img := x25519_3core_c0
  nHws := 1926
  nWords := 963
  textBytes := 3852
  stackBaseWord := 972
  hTextBytes := rfl
  hWords := rfl
  hHwsLen := c0_hws_len
  hNoRodata := rfl
  hStackGe := by decide
  hStackLe := by decide

/-- Core 1 (`x25519_3core_c1`): 3,930 B `.text` (`983` words), `156 B` peak stack (`≥ 985`). -/
def c1Img : CoreImg where
  img := x25519_3core_c1
  nHws := 1965
  nWords := 983
  textBytes := 3930
  stackBaseWord := 985
  hTextBytes := rfl
  hWords := rfl
  hHwsLen := c1_hws_len
  hNoRodata := rfl
  hStackGe := by decide
  hStackLe := by decide

/-- Core 2 (`x25519_3core_c2`): 3,764 B `.text` (`941` words), `196 B` peak stack (`≥ 975`). -/
def c2Img : CoreImg where
  img := x25519_3core_c2
  nHws := 1882
  nWords := 941
  textBytes := 3764
  stackBaseWord := 975
  hTextBytes := rfl
  hWords := rfl
  hHwsLen := c2_hws_len
  hNoRodata := rfl
  hStackGe := by decide
  hStackLe := by decide

theorem targetImemsLoaded_x25519_3bio_iff (imems : Vec4 Imem) :
    TargetImemsLoaded .x25519_3bio imems ↔
      c0Img.Loaded (imems.get 0) ∧ c1Img.Loaded (imems.get 1) ∧ c2Img.Loaded (imems.get 2) := by
  constructor
  · intro h
    exact ⟨h 0 x25519_3core_c0 rfl, h 1 x25519_3core_c1 rfl, h 2 x25519_3core_c2 rfl⟩
  · rintro ⟨h0, h1, h2⟩ cid img hci
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => cases hci; exact h0
    | 1, _ => cases hci; exact h1
    | 2, _ => cases hci; exact h2
    | 3, _ => cases hci

/-! ## 3. Kahn-Aware Per-Core Execution Predicate (`CommEvent`, `CoreExec`, `CorePark`) -/

/-- Exact shared-state communication action performed by one retired BIO instruction. -/
inductive CommEvent where
  | local
  | push (fid : FifoId) (val : BitVec 32)
  | pop (fid : FifoId) (val : BitVec 32)
  | setEv (mask : BitVec 24)
  | clrEv (mask : BitVec 24)
  | waitEv (mask : BitVec 32) (obs : BitVec 32)
  | readClk (obs : BitVec 30)
  | halt
  deriving DecidableEq, Repr

/-- Exact `BioIsa.stepCore` single-step specification for core `cid` performing `ev` from
`(c, im)` to `(c', im')`, decoupled from any specific `BioSharedState` (and proving
`NoQuantumAccess` & `NoGpioAccess` unconditionally). -/
def StepMatchesComm (ci : CoreImg) (cid : CoreId) (c : BioCoreState) (im : Imem)
    (c' : BioCoreState) (im' : Imem) (ev : CommEvent) : Prop :=
  ci.Loaded im ∧ ci.Loaded im' ∧ c.trapped = false ∧ c.pendingWb = none ∧
  (∀ sh : BioSharedState, sh.imems.get cid = im → NoQuantumAccess cid c sh) ∧
  match ev with
  | .local =>
    c'.trapped = false ∧ c'.pendingWb = none ∧
    ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
      stepCore cid c sh { quantum := false, clkCount := clk } =
        (c', { sh with imems := sh.imems.set cid im' }, .stepped)
  | .push fid val =>
    im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
      ((sh.fifos.get fid).writable = false →
        stepCore cid c sh { quantum := false, clkCount := clk } =
          (c, sh, .blocked (.fifoFull fid))) ∧
      ((sh.fifos.get fid).writable = true →
        stepCore cid c sh { quantum := false, clkCount := clk } =
          (c', { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }, .stepped))
  | .pop fid val =>
    im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
      ((sh.fifos.get fid).readable = false →
        stepCore cid c sh { quantum := false, clkCount := clk } =
          (c, sh, .blocked (.fifoEmpty fid))) ∧
      (∀ rest, (sh.fifos.get fid).entries = val :: rest →
        stepCore cid c sh { quantum := false, clkCount := clk } =
          (c', { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped))
  | .setEv mask =>
    im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
      stepCore cid c sh { quantum := false, clkCount := clk } =
        (c', { sh with eventBits := sh.eventBits ||| mask }, .stepped)
  | .clrEv mask =>
    im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
      stepCore cid c sh { quantum := false, clkCount := clk } =
        (c', { sh with eventBits := sh.eventBits &&& ~~~mask }, .stepped)
  | .waitEv mask obs =>
    im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧ mask ≠ 0#32 ∧
    ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
      ((mask &&& sh.aggregatedEvents) = 0#32 →
        stepCore cid c sh { quantum := false, clkCount := clk } =
          (c, sh, .blocked .event)) ∧
      ((mask &&& sh.aggregatedEvents) ≠ 0#32 → sh.aggregatedEvents = obs →
        stepCore cid c sh { quantum := false, clkCount := clk } = (c', sh, .stepped))
  | .readClk obs =>
    im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    ∀ sh : BioSharedState, sh.imems.get cid = im →
      stepCore cid c sh { quantum := false, clkCount := obs } = (c', sh, .stepped)
  | .halt =>
    im' = im ∧ c'.trapped = true ∧
    ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
      stepCore cid c sh { quantum := false, clkCount := clk } = (c', sh, .trapped)

/-- Inductive multi-step per-core Kahn execution recording exact `(pc, CommEvent)` at every step. -/
inductive CoreExec (ci : CoreImg) (cid : CoreId) :
    List (BitVec 32 × CommEvent) → BioCoreState → Imem → BioCoreState → Imem → Prop where
  | nil (c : BioCoreState) (im : Imem) : CoreExec ci cid [] c im c im
  | cons {c₀ c₁ c₂ : BioCoreState} {im₀ im₁ im₂ : Imem} {ev : CommEvent}
      {rest : List (BitVec 32 × CommEvent)}
      (hStep : StepMatchesComm ci cid c₀ im₀ c₁ im₁ ev)
      (hRest : CoreExec ci cid rest c₁ im₁ c₂ im₂) :
      CoreExec ci cid ((c₀.pc, ev) :: rest) c₀ im₀ c₂ im₂

theorem CoreExec.single {ci : CoreImg} {cid : CoreId} {c₀ c₁ : BioCoreState} {im₀ im₁ : Imem}
    {ev : CommEvent} (h : StepMatchesComm ci cid c₀ im₀ c₁ im₁ ev) :
    CoreExec ci cid [(c₀.pc, ev)] c₀ im₀ c₁ im₁ :=
  .cons h (.nil c₁ im₁)

theorem CoreExec.trans {ci : CoreImg} {cid : CoreId} {s₁ s₂ : List (BitVec 32 × CommEvent)}
    {c₀ c₁ c₂ : BioCoreState} {im₀ im₁ im₂ : Imem}
    (h₁ : CoreExec ci cid s₁ c₀ im₀ c₁ im₁) (h₂ : CoreExec ci cid s₂ c₁ im₁ c₂ im₂) :
    CoreExec ci cid (s₁ ++ s₂) c₀ im₀ c₂ im₂ := by
  induction h₁ with
  | nil _ _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

/-- Permanent self-loop park predicate for Cores 1 & 2 (`j .Lc{1,2}_done`): every step is a
no-op on `(c, sh)` with `trapped = false`, `NoQuantumAccess`, and `NoGpioAccess`. -/
def CorePark (cid : CoreId) (c : BioCoreState) (im : Imem) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧
  ∀ (sh : BioSharedState) (clk : BitVec 30), sh.imems.get cid = im →
    NoQuantumAccess cid c sh ∧
    stepCore cid c sh { quantum := false, clkCount := clk } = (c, sh, .stepped)

/-- Extract the intermediate `(BioCoreState, Imem)` reached after taking `k` steps of a
`CoreExec` trace (`0 ≤ k ≤ trace.length`). -/
theorem CoreExec.atStep {ci : CoreImg} {cid : CoreId} {ts : List (BitVec 32 × CommEvent)}
    {c₀ c₁ : BioCoreState} {im₀ im₁ : Imem} (h : CoreExec ci cid ts c₀ im₀ c₁ im₁) :
    (k : Nat) → k ≤ ts.length →
      ∃ c im, CoreExec ci cid (ts.take k) c₀ im₀ c im ∧ CoreExec ci cid (ts.drop k) c im c₁ im₁
  | 0, _ => ⟨c₀, im₀, .nil c₀ im₀, h⟩
  | k + 1, hk =>
    match h with
    | .cons hStep hRest =>
      let ⟨c, im, hPre, hPost⟩ := hRest.atStep k (Nat.le_of_succ_le_succ hk)
      ⟨c, im, .cons hStep hPre, hPost⟩

theorem CoreExec.first_pc {ci : CoreImg} {cid : CoreId} {pc : BitVec 32} {ev : CommEvent}
    {rest : List (BitVec 32 × CommEvent)} {c₀ c₁ : BioCoreState} {im₀ im₁ : Imem}
    (h : CoreExec ci cid ((pc, ev) :: rest) c₀ im₀ c₁ im₁) : c₀.pc = pc := by
  cases h; rfl

theorem CoreExec.first_step {ci : CoreImg} {cid : CoreId} {pc : BitVec 32} {ev : CommEvent}
    {rest : List (BitVec 32 × CommEvent)} {c₀ c₁ : BioCoreState} {im₀ im₁ : Imem}
    (h : CoreExec ci cid ((pc, ev) :: rest) c₀ im₀ c₁ im₁) :
    ∃ c' im', StepMatchesComm ci cid c₀ im₀ c' im' ev ∧ CoreExec ci cid rest c' im' c₁ im₁ := by
  cases h with
  | cons hs hr => exact ⟨_, _, hs, hr⟩

theorem CoreExec.single_inv {ci : CoreImg} {cid : CoreId} {pc : BitVec 32} {ev : CommEvent}
    {c₀ c₁ : BioCoreState} {im₀ im₁ : Imem}
    (h : CoreExec ci cid [(pc, ev)] c₀ im₀ c₁ im₁) :
    StepMatchesComm ci cid c₀ im₀ c₁ im₁ ev := by
  cases h with
  | cons hs hr => cases hr; exact hs

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
