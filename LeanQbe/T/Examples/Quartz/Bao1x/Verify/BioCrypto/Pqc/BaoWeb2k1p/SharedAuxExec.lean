/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakF1600Exec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SpongeMath
import Kraken.OmniSemantics

/-!
# Relocatable Shared Aux Subroutines (`Pqc.BaoWeb2k1p.SharedAuxExec`)

Proves all 5 shared subroutines in `sharedAuxImg` (`+0x000..+0x168`) ONCE parametrically over
any linked image `img` containing `sharedAuxImg` at `auxBase` and `sharedCoreImg` at
`coreBase = auxBase + 0x1e8#32` (matching both `c0TextImg` at `0x208`/`0x3f0` and `c1TextImg` at
`0x17c`/`0x364`):

1. **`resetState_ct`** (`.Lreset_state`, `+0x0dc..+0x108`): initializes `stk[8..57]` to
   `encodeCompState keccakZeroState` in constant time.
2. **`saveSeedR_ct`** (`.Lsave_seed_r`, `+0x108..+0x120`): copies `OUT_BUF[8..15]` (`stk[123..130]`)
   to `K_SEED_BUF` (`stk[235..242]`) in constant time.
3. **`permInit_ct`** (`.Lperm_init`, `+0x120..+0x134`): calls `keccak_f1600`, sets `tp = sp + 32`
   and `gp = 0x00121106#32`, restores `ra`, in constant time.
4. **`unpackLanes_ct`** (`.Lunpack_lanes`, `+0x134..+0x168`): unpacks `n` lanes from
   `encodeCompState st` into `stk[outIdx .. outIdx + 2*n)` via `.Lload_bi_masks` + `from_bi_fast`,
   in constant time.
5. **`sampChk_ct` & `sampNtt_ct`** (`.Lsamp_ntt_start` & `.Lsamp_chk`, `+0x000..+0x0dc`):
   executes FIPS 203 Alg. 7 `SampleNTT` rejection sampling from squeezed SHAKE128 blocks, writing
   256 packed `u16` coefficients into `OUT_BUF` (`stk[115..242]`, which overlaps `K_SEED_BUF` at
   `stk[235..242]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Sub-Image Slices & Pure Stack-Update Helpers -/

noncomputable def sampNttImg : ByteArray := sliceFast sharedAuxWords 0 0 55
noncomputable def resetStateImg : ByteArray := sliceFast sharedAuxWords 3 7 11
noncomputable def saveSeedRImg : ByteArray := sliceFast sharedAuxWords 4 2 6
noncomputable def permInitImg : ByteArray := sliceFast sharedAuxWords 4 8 5
noncomputable def unpackLanesImg : ByteArray := sliceFast sharedAuxWords 4 13 13

theorem subImageAt_trans {big mid sub : ByteArray} {bBig bMid bSub : BitVec 32}
    (h1 : SubImageAt big mid bBig bMid) (h2 : SubImageAt mid sub bMid bSub) :
    SubImageAt big sub bBig bSub := by
  rcases h1 with ⟨hf1, hle1, hhi1, hb1⟩
  rcases h2 with ⟨hf2, hle2, hhi2, hb2⟩
  refine ⟨hf1, Nat.le_trans hle1 hle2, by omega, fun i hi => ?_⟩
  have hlt : bSub.toNat - bMid.toNat + i < mid.size := by omega
  have hidx : bSub.toNat - bBig.toNat + i =
    bMid.toNat - bBig.toNat + (bSub.toNat - bMid.toNat + i) := by
    omega
  rw [hidx, hb1 _ hlt, hb2 i hi]

theorem subImageAt_sampNtt {img : ByteArray} {auxBase : BitVec 32}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase) (hfit : auxBase.toNat + 360 ≤ 0x1000) :
    SubImageAt img sampNttImg 0#32 auxBase := by
  have h := subImageAt_sliceFast sharedAuxWords auxBase 0 0 55
    (by rw [sharedAuxWords_len]; omega) (by rw [sharedAuxWords_len]; decide)
  rw [show auxBase + BitVec.ofNat 32 (4 * (16 * 0 + 0)) = auxBase by simp] at h
  exact subImageAt_trans haux (by simpa [sharedAuxImg, sampNttImg] using h)

theorem subImageAt_resetState {img : ByteArray} {auxBase : BitVec 32}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase) (hfit : auxBase.toNat + 360 ≤ 0x1000) :
    SubImageAt img resetStateImg 0#32 (auxBase + 0x0dc#32) := by
  have h := subImageAt_sliceFast sharedAuxWords auxBase 3 7 11
    (by rw [sharedAuxWords_len]; omega) (by rw [sharedAuxWords_len]; decide)
  exact subImageAt_trans haux (by simpa [sharedAuxImg, resetStateImg] using h)

theorem subImageAt_saveSeedR {img : ByteArray} {auxBase : BitVec 32}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase) (hfit : auxBase.toNat + 360 ≤ 0x1000) :
    SubImageAt img saveSeedRImg 0#32 (auxBase + 0x108#32) := by
  have h := subImageAt_sliceFast sharedAuxWords auxBase 4 2 6
    (by rw [sharedAuxWords_len]; omega) (by rw [sharedAuxWords_len]; decide)
  exact subImageAt_trans haux (by simpa [sharedAuxImg, saveSeedRImg] using h)

theorem subImageAt_permInit {img : ByteArray} {auxBase : BitVec 32}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase) (hfit : auxBase.toNat + 360 ≤ 0x1000) :
    SubImageAt img permInitImg 0#32 (auxBase + 0x120#32) := by
  have h := subImageAt_sliceFast sharedAuxWords auxBase 4 8 5
    (by rw [sharedAuxWords_len]; omega) (by rw [sharedAuxWords_len]; decide)
  exact subImageAt_trans haux (by simpa [sharedAuxImg, permInitImg] using h)

theorem subImageAt_unpackLanes {img : ByteArray} {auxBase : BitVec 32}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase) (hfit : auxBase.toNat + 360 ≤ 0x1000) :
    SubImageAt img unpackLanesImg 0#32 (auxBase + 0x134#32) := by
  have h := subImageAt_sliceFast sharedAuxWords auxBase 4 13 13
    (by rw [sharedAuxWords_len]; omega) (by rw [sharedAuxWords_len]; decide)
  exact subImageAt_trans haux (by simpa [sharedAuxImg, unpackLanesImg] using h)

/-- Copy `n` stack words from `[src, src + n)` into `[dst, dst + n)`. -/
noncomputable def copyStkRange (stk : List (BitVec 32)) (src dst : Nat) : Nat → List (BitVec 32)
  | 0 => stk
  | n + 1 =>
    let stk1 := stk.set dst (stk.getD src 0#32)
    copyStkRange stk1 (src + 1) (dst + 1) n

theorem copyStkRange_length (stk : List (BitVec 32)) (src dst n : Nat) :
    (copyStkRange stk src dst n).length = stk.length := by
  induction n generalizing stk src dst with
  | zero => rfl
  | succ m ih => rw [copyStkRange, ih, List.length_set]

private theorem bv32_add_word_eq (base : BitVec 32) (a c d : Nat) (h : 4 * a + c = 4 * d) :
    base + BitVec.ofNat 32 (4 * a) + BitVec.ofNat 32 c = base + BitVec.ofNat 32 (4 * d) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

private theorem u64_ext_lo_hi (a b : UInt64) (hlo : u64Lo a = u64Lo b) (hhi : u64Hi a = u64Hi b) :
    a = b := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  by_cases h32 : j < 32
  · have h := congrArg (fun x => x.getLsbD j) hlo
    simpa [u64Lo, BitVec.getLsbD_extractLsb', h32] using h
  · have h := congrArg (fun x => x.getLsbD (j - 32)) hhi
    simpa [u64Hi, BitVec.getLsbD_extractLsb', show j - 32 < 32 by omega,
      show 32 + (j - 32) = j by omega] using h

theorem copyStkRange_getElem_inside (stk : List (BitVec 32)) (src dst n j : Nat)
    (hdisj : src + n ≤ dst ∨ dst + n ≤ src)
    (hsrc : src + n ≤ stk.length) (hdst : dst + n ≤ stk.length) (hj : j < n) :
    (copyStkRange stk src dst n)[dst + j]'(by rw [copyStkRange_length]; omega) =
      stk[src + j]'(by omega) := by
  induction n generalizing stk src dst j with
  | zero => omega
  | succ m ih =>
    unfold copyStkRange
    cases j with
    | zero =>
      have hpres : ∀ (s : List (BitVec 32)) (a b k : Nat) (h : dst < s.length),
          dst < b → (copyStkRange s a b k)[dst]'(by rw [copyStkRange_length]; exact h) = s[dst]'h :=
            by
        intro s a b k; induction k generalizing s a b with
        | zero => intro _ _; rfl
        | succ r ihr =>
          intro h hlt; unfold copyStkRange
          rw [ihr _ _ _ (by rw [List.length_set]; exact h) (by omega),
            List.getElem_set_ne (by omega)]
      have h0 : (copyStkRange (stk.set dst (stk.getD src 0#32)) (src + 1) (dst + 1) m)[dst + 0]'(by
          rw [copyStkRange_length, List.length_set]; omega) =
        (copyStkRange (stk.set dst (stk.getD src 0#32)) (src + 1) (dst + 1) m)[dst]'(by
          rw [copyStkRange_length, List.length_set]; omega) := rfl
      rw [h0, hpres _ (src + 1) (dst + 1) m (by rw [List.length_set]; omega) (by omega),
        List.getElem_set_self]
      have hs0 : stk[src + 0]'(by omega) = stk[src]'(by omega) := rfl
      rw [hs0]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        omega : src < stk.length)]
    | succ j' =>
      have h1 := ih (stk.set dst (stk.getD src 0#32)) (src + 1) (dst + 1) j'
        (by omega) (by rw [List.length_set]; omega) (by rw [List.length_set]; omega) (by omega)
      have hL : (copyStkRange (stk.set dst (stk.getD src 0#32)) (src + 1) (dst + 1) m)[dst + (j' +
        1)]'(by
          rw [copyStkRange_length, List.length_set]; omega) =
        (copyStkRange (stk.set dst (stk.getD src 0#32)) (src + 1) (dst + 1) m)[(dst + 1) + j']'(by
          rw [copyStkRange_length, List.length_set]; omega) := by congr 1; omega
      have hR : stk[src + (j' + 1)]'(by omega) = stk[(src + 1) + j']'(by omega) := by congr 1; omega
      rw [hL, hR, h1, List.getElem_set_ne (by omega)]

theorem copyStkRange_getElem_outside (stk : List (BitVec 32)) (src dst n i : Nat)
    (hi : i < stk.length) (hout : i < dst ∨ dst + n ≤ i) :
    (copyStkRange stk src dst n)[i]'(by rw [copyStkRange_length]; exact hi) = stk[i]'hi := by
  induction n generalizing stk src dst with
  | zero => rfl
  | succ m ih =>
    unfold copyStkRange
    rw [ih _ (src + 1) (dst + 1) (by rw [List.length_set]; exact hi) (by omega),
      List.getElem_set_ne (by omega)]

/-- Write a list of 32-bit words into `stk` starting at slot `dst`. -/
noncomputable def writeStkWords (stk : List (BitVec 32)) (dst : Nat) :
    List (BitVec 32) → List (BitVec 32)
  | [] => stk
  | w :: ws => writeStkWords (stk.set dst w) (dst + 1) ws

theorem writeStkWords_length (stk : List (BitVec 32)) (dst : Nat) (ws : List (BitVec 32)) :
    (writeStkWords stk dst ws).length = stk.length := by
  induction ws generalizing stk dst with
  | nil => rfl
  | cons w rest ih => rw [writeStkWords, ih, List.length_set]

theorem writeStkWords_getElem_outside (stk : List (BitVec 32)) (dst : Nat) (ws : List (BitVec 32))
    (i : Nat) (hi : i < stk.length) (hout : i < dst ∨ dst + ws.length ≤ i) :
    (writeStkWords stk dst ws)[i]'(by rw [writeStkWords_length]; exact hi) = stk[i]'hi := by
  induction ws generalizing stk dst with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons] at hout
    unfold writeStkWords
    rw [ih _ (dst + 1) (by rw [List.length_set]; exact hi) (by omega),
      List.getElem_set_ne (by omega)]

theorem writeStkWords_getElem_inside (stk : List (BitVec 32)) (dst : Nat) (ws : List (BitVec 32))
    (j : Nat) (hj : j < ws.length) (hfit : dst + ws.length ≤ stk.length) :
    (writeStkWords stk dst ws)[dst + j]'(by rw [writeStkWords_length]; omega) = ws[j]'hj := by
  induction ws generalizing stk dst j with
  | nil => cases hj
  | cons w rest ih =>
    simp only [List.length_cons] at hj hfit
    unfold writeStkWords
    cases j with
    | zero =>
      have h0 : (writeStkWords (stk.set dst w) (dst + 1) rest)[dst + 0]'(by
          rw [writeStkWords_length, List.length_set]; omega) =
        (writeStkWords (stk.set dst w) (dst + 1) rest)[dst]'(by
          rw [writeStkWords_length, List.length_set]; omega) := rfl
      rw [h0, writeStkWords_getElem_outside _ (dst + 1) rest dst
        (by rw [List.length_set]; omega) (Or.inl (by omega)), List.getElem_set_self]
      rfl
    | succ j' =>
      have hL : (writeStkWords (stk.set dst w) (dst + 1) rest)[dst + (j' + 1)]'(by
          rw [writeStkWords_length, List.length_set]; omega) =
        (writeStkWords (stk.set dst w) (dst + 1) rest)[(dst + 1) + j']'(by
          rw [writeStkWords_length, List.length_set]; omega) := by congr 1; omega
      rw [hL]
      exact ih (stk.set dst w) (dst + 1) j' (by omega) (by rw [List.length_set]; omega)

theorem writeStkWords_append (stk : List (BitVec 32)) (dst : Nat) (xs ys : List (BitVec 32)) :
    writeStkWords stk dst (xs ++ ys) =
      writeStkWords (writeStkWords stk dst xs) (dst + xs.length) ys := by
  induction xs generalizing stk dst with
  | nil => simp [writeStkWords]
  | cons x rest ih =>
    simp only [List.cons_append, writeStkWords, List.length_cons, ih]
    rw [show dst + 1 + rest.length = dst + (rest.length + 1) by omega]

/-- Unpacked 32-bit words for lanes `[lane0, lane0 + n)` of `st`. -/
noncomputable def unpackLaneWords (st : KeccakState) (lane0 : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 =>
    u64Lo (st.getD lane0 0) :: u64Hi (st.getD lane0 0) :: unpackLaneWords st (lane0 + 1) n

theorem unpackLaneWords_length (st : KeccakState) (lane0 n : Nat) :
    (unpackLaneWords st lane0 n).length = 2 * n := by
  induction n generalizing lane0 with
  | zero => rfl
  | succ m ih => simp [unpackLaneWords, ih]; omega

theorem wordsLEBytes_unpackLaneWords (st : KeccakState) (lane0 n : Nat) :
    wordsLEBytes (unpackLaneWords st lane0 n) =
      ((List.range n).map fun j => storeU64LE (st.getD (lane0 + j) 0)).flatten := by
  induction n generalizing lane0 with
  | zero => rfl
  | succ m ih =>
    unfold unpackLaneWords
    rw [show u64Lo (st.getD lane0 0) :: u64Hi (st.getD lane0 0) :: unpackLaneWords st (lane0 +
      1) m =
      [u64Lo (st.getD lane0 0), u64Hi (st.getD lane0 0)] ++
        unpackLaneWords st (lane0 + 1) m from rfl,
      wordsLEBytes_append, ih (lane0 + 1)]
    have hhead : wordsLEBytes [u64Lo (st.getD lane0 0), u64Hi (st.getD lane0 0)] =
        storeU64LE (st.getD lane0 0) := by
      rw [storeU64LE_eq_word32_pair]; simp [wordsLEBytes]
    rw [hhead, List.range_succ_eq_map, List.map_cons, List.flatten_cons, Nat.add_zero]
    congr 1; rw [List.map_map]
    congr 1; apply List.map_congr_left; intro j _
    simp [Nat.add_assoc, Nat.add_comm 1 j]

/-! ## 2. Relocatable `.Lreset_state` Proof (`resetState_ct`) -/

/-- Helper: set the 12 complemented lane words to `0xffffffff#32` on top of any buffer `s0`. -/
noncomputable def setComp12 (s0 : List (BitVec 32)) : List (BitVec 32) :=
  (((((((((((s0.set 9 0xffffffff#32).set 34 0xffffffff#32).set 10 0xffffffff#32).set 35
    0xffffffff#32).set
    16 0xffffffff#32).set 41 0xffffffff#32).set 20 0xffffffff#32).set 45 0xffffffff#32).set
    25 0xffffffff#32).set 50 0xffffffff#32).set 28 0xffffffff#32).set 53 0xffffffff#32

/-- Exact 12-word complemented-lane initialization applied by `.Lreset_state`. -/
noncomputable def applyCompZero (stk : List (BitVec 32)) : List (BitVec 32) :=
  setComp12 (zeroStkRange stk 8 50)

theorem setComp12_length (s0 : List (BitVec 32)) : (setComp12 s0).length = s0.length := by
  simp [setComp12]

theorem applyCompZero_length (stk : List (BitVec 32)) : (applyCompZero stk).length = stk.length :=
  by
  simp [applyCompZero, setComp12_length, zeroStkRange_length]

private theorem setComp12_getElem (s0 : List (BitVec 32)) (hlen : s0.length = 244) (j : Nat)
    (hj : j < 244) :
    (setComp12 s0)[j]'(by rw [setComp12_length, hlen]; exact hj) =
      if j = 9 ∨ j = 34 ∨ j = 10 ∨ j = 35 ∨ j = 16 ∨ j = 41 ∨
         j = 20 ∨ j = 45 ∨ j = 25 ∨ j = 50 ∨ j = 28 ∨ j = 53 then 0xffffffff#32
      else s0[j]'(by rw [hlen]; exact hj) := by
  unfold setComp12
  by_cases h53 : j = 53; · subst h53; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h53)]
  by_cases h28 : j = 28; · subst h28; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h28)]
  by_cases h50 : j = 50; · subst h50; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h50)]
  by_cases h25 : j = 25; · subst h25; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h25)]
  by_cases h45 : j = 45; · subst h45; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h45)]
  by_cases h20 : j = 20; · subst h20; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h20)]
  by_cases h41 : j = 41; · subst h41; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h41)]
  by_cases h16 : j = 16; · subst h16; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h16)]
  by_cases h35 : j = 35; · subst h35; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h35)]
  by_cases h10 : j = 10; · subst h10; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h10)]
  by_cases h34 : j = 34; · subst h34; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h34)]
  by_cases h9 : j = 9; · subst h9; simp [List.getElem_set_self]
  rw [List.getElem_set_ne (Ne.symm h9)]
  simp [h9, h34, h10, h35, h16, h41, h20, h45, h25, h50, h28, h53]

theorem applyCompZero_hasBiBuf (stk : List (BitVec 32)) (hlen : stk.length = 244) :
    HasBiBuf (applyCompZero stk) 8 (encodeCompState keccakZeroState) := by
  rw [encodeCompState_zero]
  have hlenZ : (zeroStkRange stk 8 50).length = 244 := by rw [zeroStkRange_length, hlen]
  have hiffE : ∀ i : Fin 25,
      (8 + i.val = 9 ∨ 8 + i.val = 34 ∨ 8 + i.val = 10 ∨ 8 + i.val = 35 ∨ 8 + i.val = 16 ∨
       8 + i.val = 41 ∨ 8 + i.val = 20 ∨ 8 + i.val = 45 ∨ 8 + i.val = 25 ∨ 8 + i.val = 50 ∨
       8 + i.val = 28 ∨ 8 + i.val = 53) ↔ compBit i.val = true := by decide
  have hiffO : ∀ i : Fin 25,
      (8 + 25 + i.val = 9 ∨ 8 + 25 + i.val = 34 ∨ 8 + 25 + i.val = 10 ∨ 8 + 25 + i.val = 35 ∨
       8 + 25 + i.val = 16 ∨ 8 + 25 + i.val = 41 ∨ 8 + 25 + i.val = 20 ∨ 8 + 25 + i.val = 45 ∨
       8 + 25 + i.val = 25 ∨ 8 + 25 + i.val = 50 ∨ 8 + 25 + i.val = 28 ∨ 8 + 25 + i.val = 53) ↔
       compBit i.val = true := by decide
  refine ⟨by rw [applyCompZero_length, hlen], by decide, fun i => ?_, fun i => ?_⟩
  · have hi := i.isLt; unfold applyCompZero
    rw [setComp12_getElem _ hlenZ (8 + i.val) (by omega),
      zeroStkRange_getElem_inside stk 8 50 (8 + i.val) (by omega) (by omega) (by omega)]
    by_cases h : compBit i.val = true
    · simp [h, (hiffE i).mpr h]
    · simp [h, show ¬ (8 + i.val = 9 ∨ _) from fun hc => h ((hiffE i).mp hc)]
  · have hi := i.isLt; unfold applyCompZero
    rw [setComp12_getElem _ hlenZ (8 + 25 + i.val) (by omega),
      zeroStkRange_getElem_inside stk 8 50 (8 + 25 + i.val) (by omega) (by omega) (by omega)]
    by_cases h : compBit i.val = true
    · simp [h, (hiffO i).mpr h]
    · simp [h, show ¬ (8 + 25 + i.val = 9 ∨ _) from fun hc => h ((hiffO i).mp hc)]

theorem applyCompZero_getElem_outside (stk : List (BitVec 32)) (hlen : stk.length = 244)
    (i : Nat) (hi : i < stk.length) (hout : i < 8 ∨ 58 ≤ i) :
    (applyCompZero stk)[i]'(by rw [applyCompZero_length]; exact hi) = stk[i]'hi := by
  have hlenZ : (zeroStkRange stk 8 50).length = 244 := by rw [zeroStkRange_length, hlen]
  change (setComp12 (zeroStkRange stk 8 50))[i]'(by rw [setComp12_length, hlenZ]; omega) = stk[i]'hi
  rw [setComp12_getElem _ hlenZ i (by omega)]
  have hno : ¬ (i = 9 ∨ i = 34 ∨ i = 10 ∨ i = 35 ∨ i = 16 ∨ i = 41 ∨
      i = 20 ∨ i = 45 ∨ i = 25 ∨ i = 50 ∨ i = 28 ∨ i = 53) := by omega
  simp only [hno, ↓reduceIte]
  exact zeroStkRange_getElem_outside stk 8 50 i hi (by omega)

/-- Public secret-independent `LeakTrace 32` of `.Lreset_state` (166 steps). -/
noncomputable def resetStateLeakTrace (auxBase : BitVec 32) : LeakTrace 32 :=
  let b := auxBase + 0x0dc#32
  let init : LeakTrace 32 := [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2]
  let loop : LeakTrace 32 := ((List.range 50).map fun k =>
    [.fetch (b + 4#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * (8 + k))) .W32,
     .fetch (b + 8#32) 4, .fetch (b + 12#32) 4, .branch (k < 49)]).flatten
  let tail : LeakTrace 32 :=
    [.fetch (b + 16#32) 2,
     .fetch (b + 18#32) 2, .store (kStkBase + 36#32) .W32,
     .fetch (b + 20#32) 2, .store (kStkBase + 136#32) .W32,
     .fetch (b + 22#32) 2, .store (kStkBase + 40#32) .W32,
     .fetch (b + 24#32) 2, .store (kStkBase + 140#32) .W32,
     .fetch (b + 26#32) 2, .store (kStkBase + 64#32) .W32,
     .fetch (b + 28#32) 2, .store (kStkBase + 164#32) .W32,
     .fetch (b + 30#32) 2, .store (kStkBase + 80#32) .W32,
     .fetch (b + 32#32) 2, .store (kStkBase + 180#32) .W32,
     .fetch (b + 34#32) 2, .store (kStkBase + 100#32) .W32,
     .fetch (b + 36#32) 2, .store (kStkBase + 200#32) .W32,
     .fetch (b + 38#32) 2, .store (kStkBase + 112#32) .W32,
     .fetch (b + 40#32) 2, .store (kStkBase + 212#32) .W32,
     .fetch (b + 42#32) 2]
  init ++ loop ++ tail

/-- **Relocatable `CTByteSem` Theorem for `.Lreset_state`** (`auxBase + 0x0dc`):
initializes `stk[8..57]` to `encodeCompState keccakZeroState`, preserves all stack words outside
`stk[8..57]` and all registers except `a0, a1`, with 100% constant-time `LeakTrace 32`. -/
theorem resetState_ct {img : ByteArray} {auxBase roBase : BitVec 32} {rf : RegFile 32}
    {stk ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase)
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 360 ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hsp : rf.get .sp = kStkBase) (hstkLen : stk.length = 244)
    (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' dm',
      HasBiBuf (applyCompZero stk) 8 (encodeCompState keccakZeroState) →
      (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → rf'.get r = rf.get r) →
      (dm' =⋆ Eq (words32Mem kStkBase (applyCompZero stk)) ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
         tr ++ resetStateLeakTrace auxBase ++ [.jalr (rf.get .ra &&& ~~~1#32)]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (auxBase + 0x0dc#32)⟩, tr⟩ := by
  let b := auxBase + 0x0dc#32
  have hsub := subImageAt_resetState haux hfitAux
  have hsz : resetStateImg.size = 44 := by decide
  have halB : b.toNat % 4 = 0 := by
    dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitB : b.toNat + resetStateImg.size ≤ 0x1000 := by
    rw [hsz]; dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hf0 : fetchAtOff resetStateImg 0 = some (2, ⟨.ADDI .a0 .sp (.int64 32)⟩) := by decide
  have hf1 : fetchAtOff resetStateImg 2 = some (2, ⟨.ADDI .a1 .sp (.int64 232)⟩) := by decide
  have hf2 : fetchAtOff resetStateImg 4 = some (4, ⟨.SW .x0 ⟨.a0, .int64 0⟩⟩) := by decide
  have hf3 : fetchAtOff resetStateImg 8 = some (4, ⟨.ADDI .a0 .a0 (.int64 4)⟩) := by decide
  have hf4 : fetchAtOff resetStateImg 12 = some (4, ⟨.BNE .a0 .a1 (.int64 (-8))⟩) := by decide
  have hRunSub : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x resetStateImg b)
      (fun stF => ∃ rf' dm',
        stF = ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
          tr ++ resetStateLeakTrace auxBase ++ [.jalr (rf.get .ra &&& ~~~1#32)]⟩ ∧
        (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → rf'.get r = rf.get r) ∧
        (dm' =⋆ Eq (words32Mem kStkBase (applyCompZero stk)) ⋆ Eq (words32Mem roBase ro) ⋆ R))
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (b + 0#32)⟩, tr⟩ := by
    let rf0 := (rf.set .a0 (kStkBase + 32#32)).set .a1 (kStkBase + 232#32)
    have hInit : evalAluBlock resetStateImg b 2 0 rf =
        some (4, rf0, [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2]) := by
      have hi32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
      have hi232 : (232 : Int64).toBitVec.setWidth 32 = 232#32 := by decide
      cases rf; dsimp only [RegFile.get] at hsp; subst hsp
      simp +decide only [evalAluBlock, ↓reduceIte, hf0, hf1, stepFlatOp, ConstExpr.interp!,
        hi32, hi232, RegFile.get, RegFile.set, List.cons_append, List.nil_append, rf0]
    refine evalAluBlock_sound halB hfitB hInit ?_
    let loopTr : Nat → LeakTrace 32 := fun m => ((List.range m).map fun k =>
      [.fetch (b + 4#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * (8 + k))) .W32,
       .fetch (b + 8#32) 4, .fetch (b + 12#32) 4, .branch (k < 49)]).flatten
    have hLoop : ∀ (rem : Nat), rem ≤ 50 →
        ∀ (rfC : RegFile 32) (dmC : Mem 32),
          rfC.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (8 + (50 - rem))) →
          rfC.get .a1 = kStkBase + 232#32 →
          (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → rfC.get r = rf.get r) →
          (dmC =⋆ Eq (words32Mem kStkBase (zeroStkRange stk 8 (50 - rem))) ⋆
            Eq (words32Mem roBase ro) ⋆ R) →
          Eventually (byteStepCT Config.rv32imc CtProfile.bao1x resetStateImg b)
            (fun stF => ∃ rf' dm',
              stF = ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
                tr ++ resetStateLeakTrace auxBase ++ [.jalr (rf.get .ra &&& ~~~1#32)]⟩ ∧
              (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → rf'.get r = rf.get r) ∧
              (dm' =⋆ Eq (words32Mem kStkBase (applyCompZero stk)) ⋆ Eq (words32Mem roBase ro) ⋆ R))
            ⟨⟨{ regs := rfC, dmem := dmC, csrs := csrs },
              pcOf32 (b + (if rem == 0 then 16#32 else 4#32))⟩,
             tr ++ [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2] ++ loopTr (50 - rem)⟩ := by
      intro rem; induction rem with
      | zero =>
        intro _ rfE dmE _ _ hfrE hdmE
        simp only [Nat.sub_zero, beq_self_eq_true, ↓reduceIte] at hdmE ⊢
        -- 13 tail instructions (`+16..+42`) + `c.jr ra` (`+42`)
        have hfT0 : fetchAtOff resetStateImg 16 = some (2, ⟨.ADDI .a0 .x0 (.int64 (-1))⟩) := by
          decide
        have hfT1 : fetchAtOff resetStateImg 18 = some (2, ⟨.SW .a0 ⟨.sp, .int64 36⟩⟩) := by decide
        have hfT2 : fetchAtOff resetStateImg 20 = some (2, ⟨.SW .a0 ⟨.sp, .int64 136⟩⟩) := by decide
        have hfT3 : fetchAtOff resetStateImg 22 = some (2, ⟨.SW .a0 ⟨.sp, .int64 40⟩⟩) := by decide
        have hfT4 : fetchAtOff resetStateImg 24 = some (2, ⟨.SW .a0 ⟨.sp, .int64 140⟩⟩) := by decide
        have hfT5 : fetchAtOff resetStateImg 26 = some (2, ⟨.SW .a0 ⟨.sp, .int64 64⟩⟩) := by decide
        have hfT6 : fetchAtOff resetStateImg 28 = some (2, ⟨.SW .a0 ⟨.sp, .int64 164⟩⟩) := by decide
        have hfT7 : fetchAtOff resetStateImg 30 = some (2, ⟨.SW .a0 ⟨.sp, .int64 80⟩⟩) := by decide
        have hfT8 : fetchAtOff resetStateImg 32 = some (2, ⟨.SW .a0 ⟨.sp, .int64 180⟩⟩) := by decide
        have hfT9 : fetchAtOff resetStateImg 34 = some (2, ⟨.SW .a0 ⟨.sp, .int64 100⟩⟩) := by decide
        have hfT10 : fetchAtOff resetStateImg 36 = some (2, ⟨.SW .a0 ⟨.sp, .int64 200⟩⟩) := by
          decide
        have hfT11 : fetchAtOff resetStateImg 38 = some (2, ⟨.SW .a0 ⟨.sp, .int64 112⟩⟩) := by
          decide
        have hfT12 : fetchAtOff resetStateImg 40 = some (2, ⟨.SW .a0 ⟨.sp, .int64 212⟩⟩) := by
          decide
        have hfT13 : fetchAtOff resetStateImg 42 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
        let stkZ := zeroStkRange stk 8 50
        have hlenZ : stkZ.length = 244 := by rw [zeroStkRange_length, hstkLen]
        let rfF := rfE.set .a0 0xffffffff#32
        let stkM := (((((stkZ.set 9 0xffffffff#32).set 34 0xffffffff#32).set 10 0xffffffff#32).set
          35 0xffffffff#32).set 16 0xffffffff#32).set 41 0xffffffff#32
        let tailA : LeakTrace 32 :=
          [.fetch (b + 16#32) 2, .fetch (b + 18#32) 2, .store (kStkBase + 36#32) .W32,
           .fetch (b + 20#32) 2, .store (kStkBase + 136#32) .W32,
           .fetch (b + 22#32) 2, .store (kStkBase + 40#32) .W32,
           .fetch (b + 24#32) 2, .store (kStkBase + 140#32) .W32,
           .fetch (b + 26#32) 2, .store (kStkBase + 64#32) .W32,
           .fetch (b + 28#32) 2, .store (kStkBase + 164#32) .W32]
        let tailB : LeakTrace 32 :=
          [.fetch (b + 30#32) 2, .store (kStkBase + 80#32) .W32,
           .fetch (b + 32#32) 2, .store (kStkBase + 180#32) .W32,
           .fetch (b + 34#32) 2, .store (kStkBase + 100#32) .W32,
           .fetch (b + 36#32) 2, .store (kStkBase + 200#32) .W32,
           .fetch (b + 38#32) 2, .store (kStkBase + 112#32) .W32,
           .fetch (b + 40#32) 2, .store (kStkBase + 212#32) .W32]
        let hHintA : Nat → Operation → FlatHint := fun k _ =>
          match k with
          | 1 => .stk 9 | 2 => .stk 34 | 3 => .stk 10 | 4 => .stk 35
          | 5 => .stk 16 | 6 => .stk 41 | _ => .none
        let hHintB : Nat → Operation → FlatHint := fun k _ =>
          match k with
          | 0 => .stk 20 | 1 => .stk 45 | 2 => .stk 25 | 3 => .stk 50
          | 4 => .stk 28 | 5 => .stk 53 | _ => .none
        have hspE : rfE.get .sp = kStkBase := (hfrE .sp (by decide) (by decide)).trans hsp
        have hTailA : ∀ (s : List (BitVec 32)), s.length = 244 →
            evalAutoBlock resetStateImg b kStkBase roBase hHintA 7 0 16 rfE s ro =
              some (30, rfF,
                (((((s.set 9 0xffffffff#32).set 34 0xffffffff#32).set 10 0xffffffff#32).set
                35 0xffffffff#32).set 16 0xffffffff#32).set 41 0xffffffff#32, tailA) := by
          intro s hs
          have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
          have h36 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
          have h136 : (136 : Int64).toBitVec.setWidth 32 = 136#32 := by decide
          have h40 : (40 : Int64).toBitVec.setWidth 32 = 40#32 := by decide
          have h140 : (140 : Int64).toBitVec.setWidth 32 = 140#32 := by decide
          have h64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
          have h164 : (164 : Int64).toBitVec.setWidth 32 = 164#32 := by decide
          cases rfE; dsimp only [RegFile.get] at hspE; subst hspE
          simp +decide only [evalAutoBlock, ↓reduceIte, hfT0, hfT1, hfT2, hfT3, hfT4, hfT5, hfT6,
            stepFlatOp, hHintA, MemExpr.eval, ConstExpr.interp!, hm1, h36, h136, h40, h140, h64,
            h164, RegFile.get, RegFile.set, BitVec.zero_add, List.length_set, hs,
            List.cons_append, List.nil_append, rfF, tailA, kStkBase]
        have hTailB : ∀ (s : List (BitVec 32)), s.length = 244 →
            evalAutoBlock resetStateImg b kStkBase roBase hHintB 6 0 30 rfF s ro =
              some (42, rfF,
                (((((s.set 20 0xffffffff#32).set 45 0xffffffff#32).set 25 0xffffffff#32).set
                50 0xffffffff#32).set 28 0xffffffff#32).set 53 0xffffffff#32, tailB) := by
          intro s hs
          have h80 : (80 : Int64).toBitVec.setWidth 32 = 80#32 := by decide
          have h180 : (180 : Int64).toBitVec.setWidth 32 = 180#32 := by decide
          have h100 : (100 : Int64).toBitVec.setWidth 32 = 100#32 := by decide
          have h200 : (200 : Int64).toBitVec.setWidth 32 = 200#32 := by decide
          have h112 : (112 : Int64).toBitVec.setWidth 32 = 112#32 := by decide
          have h212 : (212 : Int64).toBitVec.setWidth 32 = 212#32 := by decide
          cases rfE; dsimp only [RegFile.get] at hspE; subst hspE
          simp +decide only [evalAutoBlock, ↓reduceIte, hfT7, hfT8, hfT9, hfT10, hfT11, hfT12,
            stepFlatOp, hHintB, MemExpr.eval, ConstExpr.interp!, h80, h180, h100, h200, h112, h212,
            RegFile.get, RegFile.set, List.length_set, hs, List.cons_append, List.nil_append,
            rfF, tailB, kStkBase]
        refine evalAutoBlock_sound halB hfitB (by decide)
          (by rw [hlenZ]; decide) halRo hfitRo hdmE (hTailA stkZ hlenZ) fun dmM hdmM => ?_
        have hlenM : stkM.length = 244 := by simp [stkM, hlenZ]
        refine evalAutoBlock_sound halB hfitB (by decide) (by rw [hlenM]; decide) halRo hfitRo
          hdmM (hTailB stkM hlenM) fun dmF hdmF => ?_
        have hstkEq :
          (((((stkM.set 20 0xffffffff#32).set 45 0xffffffff#32).set 25 0xffffffff#32).set
            50 0xffffffff#32).set 28 0xffffffff#32).set 53 0xffffffff#32 = applyCompZero stk := rfl
        rw [hstkEq] at hdmF
        have hraF : rfF.get .ra = rf.get .ra := by
          dsimp only [rfF]; rw [RegFile.get_set_of_ne _ (by decide)]
          exact hfrE .ra (by decide) (by decide)
        refine stepReloc_jalr0 halB hfitB (by rw [hsz]; decide) hfT13 (hraF ▸ hretEven) ?_
        rw [hraF, RegFile.set_x0]
        refine .done _ ⟨rfF, dmF, ?_, fun r hr0 hr1 => ?_, hdmF⟩
        · simp only [resetStateLeakTrace, b, loopTr, tailA, tailB, List.append_assoc,
            List.cons_append, List.nil_append]
        · dsimp only [rfF]; rw [RegFile.get_set_of_ne _ hr0.symm]; exact hfrE r hr0 hr1
      | succ rem' ih =>
        intro hle rfC dmC ha0C ha1C hfrC hdmC
        have hne0 : (rem' + 1 == 0) = false := rfl
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        let k := 50 - (rem' + 1)
        let idx := 8 + k
        let rfN := rfC.set .a0 (kStkBase + BitVec.ofNat 32 (4 * (idx + 1)))
        let hHint2 : Nat → Operation → FlatHint := fun j _ => if j == 0 then .stk idx else .none
        let Δstep : LeakTrace 32 :=
          [.fetch (b + 4#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * idx)) .W32,
           .fetch (b + 8#32) 4]
        have h2 : evalAutoBlock resetStateImg b kStkBase roBase hHint2 2 0 4
            rfC (zeroStkRange stk 8 k) ro =
            some (12, rfN, (zeroStkRange stk 8 k).set idx 0#32, Δstep) := by
          have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
          have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
          have hAddr0 : rfC.get .a0 + 0#32 = kStkBase + BitVec.ofNat 32 (4 * idx) := by
            rw [BitVec.add_zero, ha0C]
          have hAddr4 : rfC.get .a0 + 4#32 = kStkBase + BitVec.ofNat 32 (4 * (idx + 1)) := by
            rw [ha0C, BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hltIdx : idx < (zeroStkRange stk 8 k).length := by
            rw [zeroStkRange_length, hstkLen]; omega
          simp +decide only [evalAutoBlock, ↓reduceIte, hf2, hf3, stepFlatOp, hHint2, MemExpr.eval,
            ConstExpr.interp!, hi0, hi4, RegFile.get_x0, hltIdx, hAddr0, hAddr4, beq_self_eq_true,
            List.cons_append, List.nil_append, rfN, Δstep]
        refine evalAutoBlock_sound halB hfitB (by decide)
          (by rw [zeroStkRange_length, hstkLen]; decide) halRo hfitRo hdmC h2 fun dmN hdmN => ?_
        have hBack : b + 12#32 + (-8 : Int64).toBitVec.setWidth 32 = b + 4#32 := by
          rw [BitVec.add_assoc]; rfl
        have hFall : b + 12#32 + 4#32 = b + 16#32 := by rw [BitVec.add_assoc]; rfl
        refine stepReloc_bne halB hfitB (by rw [hsz]; decide) hf4
          (fun _ => by rw [hBack]; exact even_add_const b 4 halB (by omega) (by decide)) ?_
        dsimp only
        have ha0N : rfN.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (idx + 1)) :=
          RegFile.get_set_same _ (by decide) _
        have ha1N : rfN.get .a1 = kStkBase + 232#32 := by
          dsimp only [rfN]; rw [RegFile.get_set_of_ne _ (by decide)]; exact ha1C
        have hstkNext : (zeroStkRange stk 8 k).set idx 0#32 = zeroStkRange stk 8 (50 - rem') := by
          have hstepZ : ∀ (s : List (BitVec 32)) (a n : Nat),
              (zeroStkRange s a n).set (a + n) 0#32 = zeroStkRange s a (n + 1) := by
            intro s a n; induction n generalizing s a with
            | zero => simp [zeroStkRange]
            | succ m ihm =>
              unfold zeroStkRange
              rw [show a + (m + 1) = (a + 1) + m by omega, ihm (s.set a 0#32) (a + 1)]
          rw [show 50 - rem' = k + 1 by omega, ← hstepZ stk 8 k]
        have htaken : (rfN.get .a0 != rfN.get .a1) = decide (k < 49) := by
          rw [ha0N, ha1N]
          cases rem' with
          | zero =>
            have hk49 : k = 49 := by omega
            have heq : kStkBase + BitVec.ofNat 32 (4 * (idx + 1)) = kStkBase + 232#32 := by
              rw [show 4 * (idx + 1) = 232 by omega]
            simp [heq, hk49]
          | succ rem'' =>
            have hklt : k < 49 := by omega
            have hne : kStkBase + BitVec.ofNat 32 (4 * (idx + 1)) ≠ kStkBase + 232#32 := by
              intro h; have hn := congrArg BitVec.toNat h
              simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
            simp [hne, hklt]
        have hpcN : (if (rfN.get .a0 != rfN.get .a1) = true then
              b + 12#32 + (-8 : Int64).toBitVec.setWidth 32 else b + 12#32 + 4#32) =
            b + (if rem' == 0 then 16#32 else 4#32) := by
          rw [htaken, hBack, hFall]
          cases rem' with
          | zero => simp [k]
          | succ n =>
            have hklt : k < 49 := by omega
            have hne : (n + 1 == 0) = false := rfl
            simp only [hklt, hne, decide_true, Bool.false_eq_true, ↓reduceIte]
        have htrN : tr ++ [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2] ++ loopTr k ++ Δstep ++
            [.fetch (b + 12#32) 4, .branch (rfN.get .a0 != rfN.get .a1)] =
            tr ++ [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2] ++ loopTr (50 - rem') := by
          rw [htaken, show 50 - rem' = k + 1 by omega]; dsimp only [loopTr]
          rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
            List.flatten_singleton]
          simp only [Δstep, idx, List.append_assoc, List.cons_append, List.nil_append]
        rw [hpcN, htrN]
        refine ih (by omega) rfN dmN
          (by rw [ha0N, show idx + 1 = 8 + (50 - rem') by omega]) ha1N
          (fun r hr0 hr1 =>
            by dsimp only [rfN]; rw [RegFile.get_set_of_ne _ hr0.symm]; exact hfrC r hr0 hr1)
          (hstkNext ▸ hdmN)
    have hL0 := hLoop 50 (Nat.le_refl 50) rf0 dm
      (by
        dsimp only [rf0]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
      (by dsimp only [rf0]; rw [RegFile.get_set_same _ (by decide)])
      (fun r hr0 hr1 => by
        dsimp only [rf0]; rw [RegFile.get_set_of_ne _ hr1.symm, RegFile.get_set_of_ne _ hr0.symm])
      hmem
    simpa [loopTr, List.append_nil] using hL0
  rw [show auxBase + 0x0dc#32 = b + 0#32 by dsimp only [b]; exact (BitVec.add_zero b).symm]
  refine eventually_bind (eventually_byteStepCT_subimage hsub hRunSub) ?_
  rintro _ ⟨rf', dm', rfl, hfr', hdm'⟩
  exact hcont rf' dm' (applyCompZero_hasBiBuf stk hstkLen) hfr' hdm'

/-! ## 3. Relocatable `.Lsave_seed_r` Proof (`saveSeedR_ct`) -/

/-- Public secret-independent `LeakTrace 32` of `.Lsave_seed_r` (44 steps). -/
noncomputable def saveSeedRLeakTrace (auxBase : BitVec 32) : LeakTrace 32 :=
  let b := auxBase + 0x108#32
  let init : LeakTrace 32 := [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2, .fetch (b + 4#32) 4]
  let loop : LeakTrace 32 := ((List.range 8).map fun k =>
    [.fetch (b + 8#32) 2, .load (kStkBase + BitVec.ofNat 32 (4 * (123 + k))) .W32,
     .fetch (b + 10#32) 2, .store (kStkBase + BitVec.ofNat 32 (4 * (235 + k))) .W32,
     .fetch (b + 12#32) 2, .fetch (b + 14#32) 2, .fetch (b + 16#32) 4, .branch (k < 7)]).flatten
  init ++ loop ++ [.fetch (b + 20#32) 4]

/-- **Relocatable `CTByteSem` Theorem for `.Lsave_seed_r`** (`auxBase + 0x108`):
copies `OUT_BUF[8..15]` (`stk[123..130]`) to `K_SEED_BUF` (`stk[235..242]`) in constant time. -/
theorem saveSeedR_ct {img : ByteArray} {auxBase roBase : BitVec 32} {rf : RegFile 32}
    {stk ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase)
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 360 ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hsp : rf.get .sp = kStkBase) (hstkLen : stk.length = 244)
    (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' dm',
      (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a5 → rf'.get r = rf.get r) →
      (dm' =⋆ Eq (words32Mem kStkBase (copyStkRange stk 123 235 8)) ⋆
        Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
         tr ++ saveSeedRLeakTrace auxBase ++ [.jalr (rf.get .ra &&& ~~~1#32)]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (auxBase + 0x108#32)⟩, tr⟩ := by
  let b := auxBase + 0x108#32
  have hsub := subImageAt_saveSeedR haux hfitAux
  have hsz : saveSeedRImg.size = 24 := by decide
  have halB : b.toNat % 4 = 0 := by
    dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitB : b.toNat + saveSeedRImg.size ≤ 0x1000 := by
    rw [hsz]; dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hf0 : fetchAtOff saveSeedRImg 0 = some (2, ⟨.ADDI .a0 .sp (.int64 492)⟩) := by decide
  have hf1 : fetchAtOff saveSeedRImg 2 = some (2, ⟨.ADDI .a1 .sp (.int64 940)⟩) := by decide
  have hf2 : fetchAtOff saveSeedRImg 4 = some (4, ⟨.ADDI .a2 .a1 (.int64 32)⟩) := by decide
  have hf3 : fetchAtOff saveSeedRImg 8 = some (2, ⟨.LW .a5 ⟨.a0, .int64 0⟩⟩) := by decide
  have hf4 : fetchAtOff saveSeedRImg 10 = some (2, ⟨.SW .a5 ⟨.a1, .int64 0⟩⟩) := by decide
  have hf5 : fetchAtOff saveSeedRImg 12 = some (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩) := by decide
  have hf6 : fetchAtOff saveSeedRImg 14 = some (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩) := by decide
  have hf7 : fetchAtOff saveSeedRImg 16 = some (4, ⟨.BNE .a1 .a2 (.int64 (-8))⟩) := by decide
  have hf8 : fetchAtOff saveSeedRImg 20 = some (4, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  have hRunSub : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x saveSeedRImg b)
      (fun stF => ∃ rf' dm',
        stF = ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
          tr ++ saveSeedRLeakTrace auxBase ++ [.jalr (rf.get .ra &&& ~~~1#32)]⟩ ∧
        (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a5 → rf'.get r = rf.get r) ∧
        (dm' =⋆ Eq (words32Mem kStkBase (copyStkRange stk 123 235 8)) ⋆
          Eq (words32Mem roBase ro) ⋆ R))
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (b + 0#32)⟩, tr⟩ := by
    let rf0 := ((rf.set .a0 (kStkBase + 492#32)).set .a1 (kStkBase + 940#32)).set .a2
      (kStkBase + 972#32)
    have hInit : evalAluBlock saveSeedRImg b 3 0 rf =
        some (8, rf0, [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2, .fetch (b + 4#32) 4]) := by
      have hi492 : (492 : Int64).toBitVec.setWidth 32 = 492#32 := by decide
      have hi940 : (940 : Int64).toBitVec.setWidth 32 = 940#32 := by decide
      have hi32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
      have h972 : (kStkBase + 940#32) + 32#32 = kStkBase + 972#32 := by decide
      cases rf; dsimp only [RegFile.get] at hsp; subst hsp
      simp +decide only [evalAluBlock, ↓reduceIte, hf0, hf1, hf2, stepFlatOp, ConstExpr.interp!,
        hi492, hi940, hi32, h972, RegFile.get, RegFile.set, List.cons_append, List.nil_append, rf0]
    refine evalAluBlock_sound halB hfitB hInit ?_
    let loopTr : Nat → LeakTrace 32 := fun m => ((List.range m).map fun k =>
      [.fetch (b + 8#32) 2, .load (kStkBase + BitVec.ofNat 32 (4 * (123 + k))) .W32,
       .fetch (b + 10#32) 2, .store (kStkBase + BitVec.ofNat 32 (4 * (235 + k))) .W32,
       .fetch (b + 12#32) 2, .fetch (b + 14#32) 2, .fetch (b + 16#32) 4, .branch (k < 7)]).flatten
    have hLoop : ∀ (rem : Nat), rem ≤ 8 →
        ∀ (rfC : RegFile 32) (dmC : Mem 32),
          rfC.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (123 + (8 - rem))) →
          rfC.get .a1 = kStkBase + BitVec.ofNat 32 (4 * (235 + (8 - rem))) →
          rfC.get .a2 = kStkBase + 972#32 →
          (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a5 → rfC.get r = rf.get r) →
          (dmC =⋆ Eq (words32Mem kStkBase (copyStkRange stk 123 235 (8 - rem))) ⋆
            Eq (words32Mem roBase ro) ⋆ R) →
          Eventually (byteStepCT Config.rv32imc CtProfile.bao1x saveSeedRImg b)
            (fun stF => ∃ rf' dm',
              stF = ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
                tr ++ saveSeedRLeakTrace auxBase ++ [.jalr (rf.get .ra &&& ~~~1#32)]⟩ ∧
              (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a5 → rf'.get r = rf.get r) ∧
              (dm' =⋆ Eq (words32Mem kStkBase (copyStkRange stk 123 235 8)) ⋆
                Eq (words32Mem roBase ro) ⋆ R))
            ⟨⟨{ regs := rfC, dmem := dmC, csrs := csrs },
              pcOf32 (b + (if rem == 0 then 20#32 else 8#32))⟩,
             tr ++ [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2, .fetch (b + 4#32) 4] ++
               loopTr (8 - rem)⟩ := by
      intro rem; induction rem with
      | zero =>
        intro _ rfE dmE _ _ _ hfrE hdmE
        simp only [Nat.sub_zero, beq_self_eq_true, ↓reduceIte] at hdmE ⊢
        have hraE : rfE.get .ra = rf.get .ra :=
          hfrE .ra (by decide) (by decide) (by decide) (by decide)
        refine stepReloc_jalr0 halB hfitB (by rw [hsz]; decide) hf8 (hraE ▸ hretEven) ?_
        rw [hraE, RegFile.set_x0]
        refine .done _ ⟨rfE, dmE, ?_, hfrE, hdmE⟩
        congr 1
        simp only [saveSeedRLeakTrace, b, loopTr, List.append_assoc, List.cons_append,
          List.nil_append]
      | succ rem' ih =>
        intro hle rfC dmC ha0C ha1C ha2C hfrC hdmC
        have hne0 : (rem' + 1 == 0) = false := rfl
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        let k := 8 - (rem' + 1)
        let sIdx := 123 + k
        let dIdx := 235 + k
        let stkC := copyStkRange stk 123 235 k
        have hsLt : sIdx < stkC.length := by rw [copyStkRange_length, hstkLen]; omega
        have hdLt : dIdx < stkC.length := by rw [copyStkRange_length, hstkLen]; omega
        let v := stkC[sIdx]'hsLt
        let rfN := ((rfC.set .a5 v).set .a0 (kStkBase + BitVec.ofNat 32 (4 * (sIdx + 1)))).set .a1
          (kStkBase + BitVec.ofNat 32 (4 * (dIdx + 1)))
        let hHint4 : Nat → Operation → FlatHint := fun j _ =>
          match j with | 0 => .stk sIdx | 1 => .stk dIdx | _ => .none
        let Δstep : LeakTrace 32 :=
          [.fetch (b + 8#32) 2, .load (kStkBase + BitVec.ofNat 32 (4 * sIdx)) .W32,
           .fetch (b + 10#32) 2, .store (kStkBase + BitVec.ofNat 32 (4 * dIdx)) .W32,
           .fetch (b + 12#32) 2, .fetch (b + 14#32) 2]
        have h4 : evalAutoBlock saveSeedRImg b kStkBase roBase hHint4 4 0 8 rfC stkC ro =
            some (16, rfN, stkC.set dIdx v, Δstep) := by
          have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
          have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
          have hA0 : rfC.get .a0 + 0#32 = kStkBase + BitVec.ofNat 32 (4 * sIdx) := by
            rw [BitVec.add_zero, ha0C]
          have hA1 : rfC.get .a1 + 0#32 = kStkBase + BitVec.ofNat 32 (4 * dIdx) := by
            rw [BitVec.add_zero, ha1C]
          have hA0' : rfC.get .a0 + 4#32 = kStkBase + BitVec.ofNat 32 (4 * (sIdx + 1)) := by
            rw [ha0C, BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hA1' : rfC.get .a1 + 4#32 = kStkBase + BitVec.ofNat 32 (4 * (dIdx + 1)) := by
            rw [ha1C, BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          cases rfC
          dsimp only [RegFile.get] at hA0 hA1 hA0' hA1'
          simp +decide only [evalAutoBlock, ↓reduceIte, ↓reduceDIte, hf3, hf4, hf5, hf6,
            stepFlatOp, hHint4, MemExpr.eval, ConstExpr.interp!, hi0, hi4, hsLt, hdLt,
            RegFile.get, RegFile.set, hA0, hA1, hA0', hA1', beq_self_eq_true,
            List.cons_append, List.nil_append, rfN, Δstep, v]
        refine evalAutoBlock_sound halB hfitB (by decide)
          (by rw [copyStkRange_length, hstkLen]; decide) halRo hfitRo hdmC h4 fun dmN hdmN => ?_
        have hBack : b + 16#32 + (-8 : Int64).toBitVec.setWidth 32 = b + 8#32 := by
          rw [BitVec.add_assoc]; rfl
        have hFall : b + 16#32 + 4#32 = b + 20#32 := by rw [BitVec.add_assoc]; rfl
        refine stepReloc_bne halB hfitB (by rw [hsz]; decide) hf7
          (fun _ => by rw [hBack]; exact even_add_const b 8 halB (by omega) (by decide)) ?_
        dsimp only
        have ha0N : rfN.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (sIdx + 1)) := by
          dsimp only [rfN]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)]
        have ha1N : rfN.get .a1 = kStkBase + BitVec.ofNat 32 (4 * (dIdx + 1)) :=
          RegFile.get_set_same _ (by decide) _
        have ha2N : rfN.get .a2 = kStkBase + 972#32 := by
          dsimp only [rfN]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide)]; exact ha2C
        have hstkNext : stkC.set dIdx v = copyStkRange stk 123 235 (8 - rem') := by
          have hstepC : ∀ (s : List (BitVec 32)) (a b n : Nat),
              (copyStkRange s a b n).set (b + n) ((copyStkRange s a b n).getD (a + n) 0#32) =
                copyStkRange s a b (n + 1) := by
            intro s a b n; induction n generalizing s a b with
            | zero => simp [copyStkRange]
            | succ m ihm =>
              unfold copyStkRange
              have h1 : b + (m + 1) = (b + 1) + m := by omega
              have h2 : a + (m + 1) = (a + 1) + m := by omega
              rw [h1, h2]
              exact ihm (s.set b (s.getD a 0#32)) (a + 1) (b + 1)
          have hv : v = stkC.getD sIdx 0#32 := by
            dsimp only [v]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsLt]
          rw [show 8 - rem' = k + 1 by omega, hv, ← hstepC stk 123 235 k]
        have htaken : (rfN.get .a1 != rfN.get .a2) = decide (k < 7) := by
          rw [ha1N, ha2N]
          cases rem' with
          | zero =>
            have hk7 : k = 7 := by omega
            have heq : kStkBase + BitVec.ofNat 32 (4 * (dIdx + 1)) = kStkBase + 972#32 := by
              rw [show 4 * (dIdx + 1) = 972 by omega]
            simp [heq, hk7]
          | succ rem'' =>
            have hklt : k < 7 := by omega
            have hne : kStkBase + BitVec.ofNat 32 (4 * (dIdx + 1)) ≠ kStkBase + 972#32 := by
              intro h; have hn := congrArg BitVec.toNat h
              simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
            simp [hne, hklt]
        have hpcN : (if (rfN.get .a1 != rfN.get .a2) = true then
              b + 16#32 + (-8 : Int64).toBitVec.setWidth 32 else b + 16#32 + 4#32) =
            b + (if rem' == 0 then 20#32 else 8#32) := by
          rw [htaken, hBack, hFall]
          cases rem' with
          | zero => simp [k]
          | succ n =>
            have hklt : k < 7 := by omega
            have hne : (n + 1 == 0) = false := rfl
            simp only [hklt, hne, decide_true, Bool.false_eq_true, ↓reduceIte]
        have htrN : tr ++ [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2, .fetch (b + 4#32) 4] ++
            loopTr k ++ Δstep ++ [.fetch (b + 16#32) 4, .branch (rfN.get .a1 != rfN.get .a2)] =
            tr ++ [.fetch (b + 0#32) 2, .fetch (b + 2#32) 2, .fetch (b + 4#32) 4] ++
              loopTr (8 - rem') := by
          rw [htaken, show 8 - rem' = k + 1 by omega]; dsimp only [loopTr]
          rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
            List.flatten_singleton]
          simp only [Δstep, sIdx, dIdx, List.append_assoc, List.cons_append, List.nil_append]
        rw [hpcN, htrN]
        refine ih (by omega) rfN dmN
          (by rw [ha0N, show sIdx + 1 = 123 + (8 - rem') by omega])
          (by rw [ha1N, show dIdx + 1 = 235 + (8 - rem') by omega]) ha2N
          (fun r hr0 hr1 hr2 hr5 => by
            dsimp only [rfN]
            rw [RegFile.get_set_of_ne _ hr1.symm, RegFile.get_set_of_ne _ hr0.symm,
              RegFile.get_set_of_ne _ hr5.symm]; exact hfrC r hr0 hr1 hr2 hr5)
          (hstkNext ▸ hdmN)
    have hL0 := hLoop 8 (Nat.le_refl 8) rf0 dm
      (by dsimp only [rf0]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (by dsimp only [rf0]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
      (by dsimp only [rf0]; rw [RegFile.get_set_same _ (by decide)])
      (fun r hr0 hr1 hr2 _ => by
        dsimp only [rf0]; rw [RegFile.get_set_of_ne _ hr2.symm, RegFile.get_set_of_ne _ hr1.symm,
          RegFile.get_set_of_ne _ hr0.symm]) hmem
    simpa [loopTr, List.append_nil] using hL0
  rw [show auxBase + 0x108#32 = b + 0#32 by dsimp only [b]; exact (BitVec.add_zero b).symm]
  refine eventually_bind (eventually_byteStepCT_subimage hsub hRunSub) ?_
  rintro _ ⟨rf', dm', rfl, hfr', hdm'⟩
  exact hcont rf' dm' hfr' hdm'

/-! ## 4. Relocatable `.Lperm_init` Proof (`permInit_ct`) -/

/-- Public secret-independent `LeakTrace 32` of `.Lperm_init`. -/
noncomputable def permInitLeakTrace (auxBase : BitVec 32) : LeakTrace 32 :=
  let b := auxBase + 0x120#32
  let coreBase := auxBase + 0x1e8#32
  [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32, .fetch (b + 2#32) 2, .jump] ++
  kF1600LeakTrace coreBase (coreBase + 0x6e8#32) ++ [.jalr (b + 4#32)] ++
  [.fetch (b + 4#32) 4, .fetch (b + 8#32) 4, .fetch (b + 12#32) 4,
   .fetch (b + 16#32) 2, .load (kStkBase + 24#32) .W32, .fetch (b + 18#32) 2]

/-- **Relocatable `CTByteSem` Theorem for `.Lperm_init`** (`auxBase + 0x120`):
runs `keccak_f1600` on `stk[8..57]`, sets `tp = kStkBase + 32#32` and `gp = 0x00121106#32`,
restores `ra, sp, s0, s1`, preserves `stk[0..5]` and `stk[7]` and `stk[115..243]`, with 100%
constant-time `LeakTrace 32`. -/
theorem permInit_ct {img : ByteArray} {auxBase : BitVec 32} {st : KeccakState} {rf : RegFile 32}
    {stk : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase)
    (hcore : SubImageAt img sharedCoreImg 0#32 (auxBase + 0x1e8#32))
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 0x1e8 + 1768 + 212 ≤ 0x1000)
    (hsp : rf.get .sp = kStkBase) (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (auxBase + 0x1e8#32 + 0x6e8#32) sharedRodataWords) ⋆ R)
    (hcont : ∀ rf' stk' dm',
      (hbuf' : HasBiBuf stk' 8 (encodeCompState (keccakF1600 st))) →
      rf'.get .ra = rf.get .ra → rf'.get .sp = kStkBase →
      rf'.get .s0 = rf.get .s0 → rf'.get .s1 = rf.get .s1 →
      rf'.get .tp = kStkBase + 32#32 → rf'.get .gp = 0x00121106#32 →
      (∀ i (hi : i < 244), (i < 8 ∧ i ≠ 6 ∨ 115 ≤ i) →
        stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (auxBase + 0x1e8#32 + 0x6e8#32) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
         tr ++ permInitLeakTrace auxBase ++ [.jalr (rf.get .ra &&& ~~~1#32)]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (auxBase + 0x120#32)⟩, tr⟩ := by
  let b := auxBase + 0x120#32
  let coreBase := auxBase + 0x1e8#32
  let roBase := coreBase + 0x6e8#32
  have hfitCore : coreBase.toNat + 1768 ≤ 0x1000 := by
    dsimp only [coreBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitRo : roBase.toNat + 4 * sharedRodataWords.length ≤ 0x1000 := by
    rw [sharedRodataWords_len]
    dsimp only [roBase, coreBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsubP := subImageAt_permInit haux (by omega)
  have hszP : permInitImg.size = 20 := by decide
  have halB : b.toNat % 4 = 0 := by
    dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitB : b.toNat + permInitImg.size ≤ 0x1000 := by
    rw [hszP]; dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halCore : coreBase.toNat % 4 = 0 := by
    dsimp only [coreBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halRo : roBase.toNat % 4 = 0 := by
    dsimp only [roBase, coreBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hf0 : fetchAtOff permInitImg 0 = some (2, ⟨.SW .ra ⟨.sp, .int64 24⟩⟩) := by decide
  have hf1 : fetchAtOff permInitImg 2 = some (2, ⟨.JAL .ra (.int64 442)⟩) := by decide
  have hf2 : fetchAtOff permInitImg 4 = some (4, ⟨.ADDI .tp .sp (.int64 32)⟩) := by decide
  have hf3 : fetchAtOff permInitImg 8 = some (4, ⟨.LUI .gp (.int64 289)⟩) := by decide
  have hf4 : fetchAtOff permInitImg 12 = some (4, ⟨.ADDI .gp .gp (.int64 262)⟩) := by decide
  have hf5 : fetchAtOff permInitImg 16 = some (2, ⟨.LW .ra ⟨.sp, .int64 24⟩⟩) := by decide
  have hf6 : fetchAtOff permInitImg 18 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  -- Step 1: `sw ra, 24(sp); jal ra, keccak_f1600`
  have hStep1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x permInitImg b)
      (fun st1 => ∃ dm1, st1 = ⟨⟨{ regs := rf.set .ra (b + 4#32), dmem := dm1, csrs := csrs },
        pcOf32 (coreBase + 0x0f4#32)⟩,
        tr ++ [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32, .fetch (b + 2#32) 2, .jump]⟩ ∧
        (dm1 =⋆ Eq (words32Mem kStkBase (stk.set 6 (rf.get .ra))) ⋆
          Eq (words32Mem roBase sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (b + 0#32)⟩, tr⟩ := by
    have hhi24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
    have h1Eval : evalAutoBlock permInitImg b kStkBase roBase (fun _ _ => .stk 6) 1 0 0
        rf stk sharedRodataWords =
        some (2, rf, stk.set 6 (rf.get .ra), [.fetch (b + 0#32) 2,
          .store (kStkBase + 24#32) .W32]) := by
      have hlen := hbuf.stkLen
      cases rf; dsimp only [RegFile.get] at hsp; subst hsp
      simp +decide only [evalAutoBlock, ↓reduceIte, hf0, stepFlatOp, MemExpr.eval,
        ConstExpr.interp!, hhi24, RegFile.get, hlen, beq_self_eq_true, List.cons_append,
        List.nil_append, kStkBase]
    refine evalAutoBlock_sound halB hfitB (by decide) (by rw [hbuf.stkLen]; decide) halRo hfitRo
      hmem h1Eval fun dm1 hdm1 => ?_
    have htgt : b + 2#32 + (442 : Int64).toBitVec.setWidth 32 = coreBase + 0x0f4#32 := by
      have hi442 : (442 : Int64).toBitVec.setWidth 32 = 442#32 := by decide
      rw [hi442]; dsimp only [b, coreBase]
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    refine stepReloc_jal halB hfitB (by rw [hszP]; decide) hf1
      (by rw [htgt]; exact even_add_const coreBase 0x0f4 halCore (by omega) (by decide)) ?_
    dsimp only
    rw [htgt, show b + 2#32 + 2#32 = b + 4#32 by
        rw [BitVec.add_assoc, show (2#32 : BitVec 32) + 2#32 = 4#32 by decide],
      List.append_assoc]
    exact .done _ ⟨dm1, rfl, hdm1⟩
  rw [show auxBase + 0x120#32 = b + 0#32 by dsimp only [b]; exact (BitVec.add_zero b).symm]
  refine eventually_bind (eventually_byteStepCT_subimage hsubP hStep1) ?_
  rintro _ ⟨dm1, rfl, hdm1⟩
  -- Step 2: `keccak_f1600` on `sharedCoreImg` at `coreBase`
  have hret1 : ((rf.set .ra (b + 4#32)).get .ra &&& ~~~1#32) = b + 4#32 := by
    rw [RegFile.get_set_same _ (by decide)]
    exact even_and_not1 _ (even_add_const b 4 halB (by omega) (by decide))
  have hlen0 : stk.length = 244 := hbuf.stkLen
  have hbuf1 : HasBiBuf (stk.set 6 (rf.get .ra)) 8 (encodeCompState st) :=
    ⟨by rw [List.length_set, hlen0], by decide,
     fun i => by have := i.isLt; rw [List.getElem_set_ne (by omega)]; exact hbuf.evenOk i,
     fun i => by have := i.isLt; rw [List.getElem_set_ne (by omega)]; exact hbuf.oddOk i⟩
  have hKRun : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg coreBase)
      (fun st2 => ∃ rf2 stk2 dm2,
        st2 = ⟨⟨{ regs := rf2, dmem := dm2, csrs := csrs }, pcOf32 (b + 4#32)⟩,
          tr ++ [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32, .fetch (b + 2#32) 2, .jump] ++
          kF1600LeakTrace coreBase roBase ++ [.jalr (b + 4#32)]⟩ ∧
        ∃ hbuf2 : HasBiBuf stk2 8 (encodeCompState (keccakF1600 st)),
        rf2.get .sp = kStkBase ∧ rf2.get .s0 = rf.get .s0 ∧ rf2.get .s1 = rf.get .s1 ∧
        stk2[6]'(by rw [hbuf2.stkLen]; omega) = rf.get .ra ∧
        (∀ i (hi : i < 244), (i < 8 ∧ i ≠ 6 ∨ 115 ≤ i) →
          stk2[i]'(by rw [hbuf2.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) ∧
        (dm2 =⋆ Eq (words32Mem kStkBase stk2) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rf.set .ra (b + 4#32), dmem := dm1, csrs := csrs },
        pcOf32 (coreBase + 0x0f4#32)⟩,
       tr ++ [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32, .fetch (b + 2#32) 2, .jump]⟩ :=
         by
    refine keccakF1600_ct halCore hfitCore hfitRo
      (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hsp)
      (by rw [hret1]; exact even_add_const b 4 halB (by omega) (by decide))
      hbuf1 hdm1 fun rf2 stk2 dm2 hbuf2 _ hsp2 hs02 hs12 hpres2 hdm2 => ?_
    rw [hret1]
    refine .done _ ⟨rf2, stk2, dm2, rfl, hbuf2, hsp2,
      hs02.trans (RegFile.get_set_of_ne rf (by decide) _),
      hs12.trans (RegFile.get_set_of_ne rf (by decide) _),
      (hpres2 6 (by omega) (Or.inl (by decide))).trans (by simp),
      fun i hi hout => (hpres2 i hi (by omega)).trans
        (List.getElem_set_ne (by omega) _), hdm2⟩
  refine eventually_bind (eventually_byteStepCT_subimage hcore hKRun) ?_
  rintro _ ⟨rf2, stk2, dm2, rfl, hbuf2, hsp2, hs02, hs12, h6eq, hpres2, hdm2⟩
  -- Step 3: `addi tp, sp, 32; lui gp, 289; addi gp, gp, 262; lw ra, 24(sp); jr ra`
  let rf3 := ((rf2.set .tp (kStkBase + 32#32)).set .gp 0x00121106#32).set .ra (rf.get .ra)
  let tail4 : LeakTrace 32 :=
    [.fetch (b + 4#32) 4, .fetch (b + 8#32) 4, .fetch (b + 12#32) 4,
     .fetch (b + 16#32) 2, .load (kStkBase + 24#32) .W32]
  have hStep3 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x permInitImg b)
      (fun st3 => ∃ dm3, st3 = ⟨⟨{ regs := rf3, dmem := dm3, csrs := csrs },
        pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
        tr ++ permInitLeakTrace auxBase ++ [.jalr (rf.get .ra &&& ~~~1#32)]⟩ ∧
        (dm3 =⋆ Eq (words32Mem kStkBase stk2) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rf2, dmem := dm2, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 4)⟩,
       tr ++ [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32, .fetch (b + 2#32) 2, .jump] ++
       kF1600LeakTrace coreBase roBase ++ [.jalr (b + 4#32)]⟩ := by
    have h4Eval : evalAutoBlock permInitImg b kStkBase roBase (fun k _ =>
      if k == 3 then .stk 6 else .none)
        4 0 4 rf2 stk2 sharedRodataWords = some (18, rf3, stk2, tail4) := by
      have hlen2 := hbuf2.stkLen
      have h6 : stk2[6]'(by rw [hlen2]; omega) = rf.get .ra := h6eq
      have hi32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
      have hi289 : (289 : Int64).toBitVec.setWidth 32 = 289#32 := by decide
      have hi262 : (262 : Int64).toBitVec.setWidth 32 = 262#32 := by decide
      have hi24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
      have hgpEq : (289#32 <<< 12) + 262#32 = 0x00121106#32 := by decide
      cases rf2; dsimp only [RegFile.get] at hsp2; subst hsp2
      simp +decide only [evalAutoBlock, ↓reduceIte, ↓reduceDIte, hf2, hf3, hf4, hf5, stepFlatOp,
        MemExpr.eval, ConstExpr.interp!, hi32, hi289, hi262, hi24, hgpEq, RegFile.get, RegFile.set,
        hlen2, h6, List.cons_append, List.nil_append, rf3, tail4, kStkBase]
    refine evalAutoBlock_sound halB hfitB (by decide) (by rw [hbuf2.stkLen]; decide) halRo hfitRo
      hdm2 h4Eval fun dm3 hdm3 => ?_
    have hra3 : rf3.get .ra = rf.get .ra := RegFile.get_set_same _ (by decide) _
    refine stepReloc_jalr0 halB hfitB (by rw [hszP]; decide) hf6 (hra3 ▸ hretEven) ?_
    rw [hra3, RegFile.set_x0]
    refine .done _ ⟨dm3, ?_, hdm3⟩
    simp only [permInitLeakTrace, b, coreBase, roBase, tail4, List.append_assoc, List.cons_append,
      List.nil_append]
  refine eventually_bind (eventually_byteStepCT_subimage hsubP hStep3) ?_
  rintro _ ⟨dm3, rfl, hdm3⟩
  exact hcont rf3 stk2 dm3 hbuf2 (RegFile.get_set_same _ (by decide) _)
    (by dsimp only [rf3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hsp2)
    (by dsimp only [rf3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs02)
    (by dsimp only [rf3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs12)
    (by dsimp only [rf3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    (by dsimp only [rf3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)])
    hpres2 hdm3

/-! ## 5. Relocatable `.Lunpack_lanes` Proof (`unpackLanes_ct`) -/

/-- Public secret-independent `LeakTrace 32` of `.Lunpack_lanes` for `count` lanes starting at
`lane0` writing into `outIdx`. -/
noncomputable def unpackLanesLeakTrace (auxBase retPc : BitVec 32)
    (lane0 outIdx count : Nat) : LeakTrace 32 :=
  let b := auxBase + 0x134#32
  let coreBase := auxBase + 0x1e8#32
  let init : LeakTrace 32 :=
    [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32, .fetch (b + 2#32) 2, .jump] ++
    loadBiMasksLeak coreBase (b + 4#32)
  let laneBody : Nat → LeakTrace 32 := fun k =>
    let l := lane0 + k
    let o := outIdx + 2 * k
    [.fetch (b + 4#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (8 + l))) .W32,
     .fetch (b + 8#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (33 + l))) .W32,
     .fetch (b + 12#32) 4, .fetch (b + 16#32) 4, .fetch (b + 20#32) 4,
     .fetch (b + 24#32) 4, .fetch (b + 28#32) 2, .fetch (b + 30#32) 2, .jump] ++
    fromBiFastLeak coreBase (b + 32#32) ++
    [.fetch (b + 32#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * o)) .W32,
     .fetch (b + 36#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * (o + 1))) .W32,
     .fetch (b + 40#32) 2, .fetch (b + 42#32) 2,
     .fetch (b + 44#32) 4, .branch (k + 1 < count)]
  init ++ ((List.range count).map laneBody).flatten ++
    [.fetch (b + 48#32) 2, .load (kStkBase + 24#32) .W32, .fetch (b + 50#32) 2, .jalr retPc]

/-- **Relocatable `CTByteSem` Theorem for `.Lunpack_lanes`** (`auxBase + 0x134`):
unpacks `count` (`1 ≤ count`, `lane0 + count ≤ 25`) lanes starting at `lane0` from
`encodeCompState st` into `stk[outIdx .. outIdx + 2*count)` (disjoint from `stk[8..57]` and
`stk[6]`), returning to `ra` with exact `(u64Lo, u64Hi)` words and exact secret-independent
`LeakTrace 32` `unpackLanesLeakTrace auxBase (ra &&& ~~~1#32) lane0 outIdx count`. -/
private theorem unpackLanes_prologue_ct {auxBase : BitVec 32} {rf : RegFile 32}
    {stk : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 0x1e8 + 1768 + 212 ≤ 0x1000)
    (hlen : stk.length = 244) (hsp : rf.get .sp = kStkBase)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (auxBase + 0x1e8#32 + 0x6e8#32) sharedRodataWords) ⋆ R) :
    let b := auxBase + 0x134#32
    let coreBase := auxBase + 0x1e8#32
    let roBase := coreBase + 0x6e8#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x unpackLanesImg b)
      (fun st1 => ∃ dm1, st1 = ⟨⟨{ regs := rf.set .ra (b + 4#32), dmem := dm1, csrs := csrs },
        pcOf32 (coreBase + 0#32)⟩,
        tr ++ [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32, .fetch (b + 2#32) 2, .jump]⟩ ∧
        (dm1 =⋆ Eq (words32Mem kStkBase (stk.set 6 (rf.get .ra))) ⋆
          Eq (words32Mem roBase sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (b + 0#32)⟩, tr⟩ := by
  intro b coreBase roBase
  have hszU : unpackLanesImg.size = 52 := by decide
  have halB : b.toNat % 4 = 0 := by
    dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitB : b.toNat + unpackLanesImg.size ≤ 0x1000 := by
    rw [hszU]; dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halRo : roBase.toNat % 4 = 0 := by
    dsimp only [roBase, coreBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitRo : roBase.toNat + 4 * sharedRodataWords.length ≤ 0x1000 := by
    rw [sharedRodataWords_len]; dsimp only [roBase, coreBase]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hf0 : fetchAtOff unpackLanesImg 0 = some (2, ⟨.SW .ra ⟨.sp, .int64 24⟩⟩) := by decide
  have hf1 : fetchAtOff unpackLanesImg 2 = some (2, ⟨.JAL .ra (.int64 178)⟩) := by decide
  have hhi24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have h1Eval : evalAutoBlock unpackLanesImg b kStkBase roBase (fun _ _ => .stk 6) 1 0 0
      rf stk sharedRodataWords =
      some (2, rf, stk.set 6 (rf.get .ra), [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32]) :=
        by
    cases rf; dsimp only [RegFile.get] at hsp; subst hsp
    simp +decide only [evalAutoBlock, ↓reduceIte, hf0, stepFlatOp, MemExpr.eval,
      ConstExpr.interp!, hhi24, RegFile.get, hlen, beq_self_eq_true, List.cons_append,
      List.nil_append, kStkBase]
  refine evalAutoBlock_sound halB hfitB (by decide) (by rw [hlen]; decide) halRo hfitRo
    hmem h1Eval fun dm1 hdm1 => ?_
  have htgt : b + 2#32 + (178 : Int64).toBitVec.setWidth 32 = coreBase + 0#32 := by
    dsimp only [b, coreBase]; rw [BitVec.add_zero, BitVec.add_assoc, BitVec.add_assoc]; rfl
  refine stepReloc_jal halB hfitB (by rw [hszU]; decide) hf1
    (by rw [htgt, BitVec.add_zero]; dsimp only [coreBase]
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ?_
  rw [htgt, show b + 2#32 + 2#32 = b + 4#32 by rw [BitVec.add_assoc]; rfl, List.append_assoc]
  exact .done _ ⟨dm1, rfl, hdm1⟩

private theorem unpackLanes_epilogue_ct {auxBase retRa : BitVec 32} {rfN : RegFile 32}
    {stkN : List (BitVec 32)} {dmN : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop}
    {trN : LeakTrace 32}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 0x1e8 + 1768 + 212 ≤ 0x1000)
    (hlenN : stkN.length = 244) (hspN : rfN.get .sp = kStkBase)
    (h6N : stkN[6]'(by rw [hlenN]; omega) = retRa)
    (hretEven : (retRa &&& ~~~1#32).toNat % 2 = 0)
    (hdmN : dmN =⋆ Eq (words32Mem kStkBase stkN) ⋆
      Eq (words32Mem (auxBase + 0x1e8#32 + 0x6e8#32) sharedRodataWords) ⋆ R) :
    let b := auxBase + 0x134#32
    let roBase := auxBase + 0x1e8#32 + 0x6e8#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x unpackLanesImg b)
      (fun stE => ∃ dmE, stE = ⟨⟨{ regs := rfN.set .ra retRa, dmem := dmE, csrs := csrs },
        pcOf32 (retRa &&& ~~~1#32)⟩,
        trN ++ [.fetch (b + 48#32) 2, .load (kStkBase + 24#32) .W32,
          .fetch (b + 50#32) 2, .jalr (retRa &&& ~~~1#32)]⟩ ∧
        (dmE =⋆ Eq (words32Mem kStkBase stkN) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rfN, dmem := dmN, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 48)⟩, trN⟩ := by
  intro b roBase
  have hszU : unpackLanesImg.size = 52 := by decide
  have halB : b.toNat % 4 = 0 := by
    dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitB : b.toNat + unpackLanesImg.size ≤ 0x1000 := by
    rw [hszU]; dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halRo : roBase.toNat % 4 = 0 := by
    dsimp only [roBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitRo : roBase.toNat + 4 * sharedRodataWords.length ≤ 0x1000 := by
    rw [sharedRodataWords_len]; dsimp only [roBase]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hf15 : fetchAtOff unpackLanesImg 48 = some (2, ⟨.LW .ra ⟨.sp, .int64 24⟩⟩) := by decide
  have hf16 : fetchAtOff unpackLanesImg 50 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  have hEpiEval : evalAutoBlock unpackLanesImg b kStkBase roBase (fun _ _ => .stk 6) 1 0 48
      rfN stkN sharedRodataWords =
      some (50, rfN.set .ra retRa, stkN, [.fetch (b + 48#32) 2, .load (kStkBase + 24#32) .W32]) :=
        by
    have hi24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
    have h24eq : (kStkBase + 24#32 == kStkBase + BitVec.ofNat 32 (4 * 6)) = true := by decide
    cases rfN; dsimp only [RegFile.get] at hspN; subst hspN
    simp +decide only [evalAutoBlock, ↓reduceIte, ↓reduceDIte, hf15, stepFlatOp,
      MemExpr.eval, ConstExpr.interp!, hi24, h24eq, RegFile.get, RegFile.set, hlenN, h6N,
      List.append_nil]
  refine evalAutoBlock_sound halB hfitB (by decide) (by rw [hlenN]; decide) halRo hfitRo hdmN
    hEpiEval fun dmE hdmE => ?_
  have hraE : (rfN.set .ra retRa).get .ra = retRa := RegFile.get_set_same _ (by decide) _
  refine stepReloc_jalr0 halB hfitB (by rw [hszU]; decide) hf16 (hraE ▸ hretEven) ?_
  rw [hraE, RegFile.set_x0, List.append_assoc]
  exact .done _ ⟨dmE, rfl, hdmE⟩

private theorem unpackLanes_store_branch_ct {auxBase : BitVec 32}
    {lane0 outIdx count k rem' : Nat} {lo hi : BitVec 32} {rfB : RegFile 32}
    {stkC : List (BitVec 32)} {dmA : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop}
    {trPre : LeakTrace 32}
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 0x1e8 + 1768 + 212 ≤ 0x1000)
    (hlenC : stkC.length = 244) (hkDef : k = count - (rem' + 1)) (hremLe : rem' + 1 ≤ count)
    (hlaneFit : lane0 + count ≤ 25) (houtFit : outIdx + 2 * count ≤ 244)
    (ha0B : rfB.get .a0 = lo) (ha1B : rfB.get .a1 = hi)
    (htpB : rfB.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + (lane0 + k))))
    (ht1B : rfB.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (outIdx + 2 * k)))
    (ht2B : rfB.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)))
    (hdmA : dmA =⋆ Eq (words32Mem kStkBase stkC) ⋆
      Eq (words32Mem (auxBase + 0x1e8#32 + 0x6e8#32) sharedRodataWords) ⋆ R) :
    let b := auxBase + 0x134#32
    let roBase := auxBase + 0x1e8#32 + 0x6e8#32
    let l := lane0 + k
    let o := outIdx + 2 * k
    let stkN := (stkC.set o lo).set (o + 1) hi
    let rfN := (rfB.set .tp (kStkBase + BitVec.ofNat 32 (4 * (8 + l + 1)))).set .t1
      (kStkBase + BitVec.ofNat 32 (4 * (o + 2)))
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x unpackLanesImg b)
      (fun stC => ∃ dmN,
        stC = ⟨⟨{ regs := rfN, dmem := dmN, csrs := csrs },
          pcOf32 (b + (if rem' == 0 then 48#32 else 4#32))⟩,
          trPre ++ [.fetch (b + 32#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * o)) .W32,
            .fetch (b + 36#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * (o + 1))) .W32,
            .fetch (b + 40#32) 2, .fetch (b + 42#32) 2,
            .fetch (b + 44#32) 4, .branch (k + 1 < count)]⟩ ∧
        (dmN =⋆ Eq (words32Mem kStkBase stkN) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rfB, dmem := dmA, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 32)⟩, trPre⟩ := by
  intro b roBase l o stkN rfN
  have hszU : unpackLanesImg.size = 52 := by decide
  have halB : b.toNat % 4 = 0 := by
    dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitB : b.toNat + unpackLanesImg.size ≤ 0x1000 := by
    rw [hszU]; dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halRo : roBase.toNat % 4 = 0 := by
    dsimp only [roBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitRo : roBase.toNat + 4 * sharedRodataWords.length ≤ 0x1000 := by
    rw [sharedRodataWords_len]; dsimp only [roBase]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hf10 : fetchAtOff unpackLanesImg 32 = some (4, ⟨.SW .a0 ⟨.t1, .int64 0⟩⟩) := by decide
  have hf11 : fetchAtOff unpackLanesImg 36 = some (4, ⟨.SW .a1 ⟨.t1, .int64 4⟩⟩) := by decide
  have hf12 : fetchAtOff unpackLanesImg 40 = some (2, ⟨.ADDI .tp .tp (.int64 4)⟩) := by decide
  have hf13 : fetchAtOff unpackLanesImg 42 = some (2, ⟨.ADDI .t1 .t1 (.int64 8)⟩) := by decide
  have hf14 : fetchAtOff unpackLanesImg 44 = some (4, ⟨.BNE .tp .t2 (.int64 (-40))⟩) := by decide
  let ΔC4 : LeakTrace 32 :=
    [.fetch (b + 32#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * o)) .W32,
     .fetch (b + 36#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * (o + 1))) .W32,
     .fetch (b + 40#32) 2, .fetch (b + 42#32) 2]
  let hHintC : Nat → Operation → FlatHint := fun j _ =>
    match j with | 0 => .stk o | 1 => .stk (o + 1) | _ => .none
  have hCEval : evalAutoBlock unpackLanesImg b kStkBase roBase hHintC 4 0 32
      rfB stkC sharedRodataWords = some (44, rfN, stkN, ΔC4) := by
    have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    have ho0 : o < stkC.length := by omega
    have ho1 : o + 1 < stkC.length := by omega
    have hA0 : rfB.get .t1 + 0#32 = kStkBase + BitVec.ofNat 32 (4 * o) := by
      rw [BitVec.add_zero, ht1B]
    have hA1 : rfB.get .t1 + 4#32 = kStkBase + BitVec.ofNat 32 (4 * (o + 1)) := by
      rw [ht1B]; exact bv32_add_word_eq kStkBase o 4 (o + 1) (by omega)
    have hTp' : rfB.get .tp + 4#32 = kStkBase + BitVec.ofNat 32 (4 * (8 + l + 1)) := by
      rw [htpB]; exact bv32_add_word_eq kStkBase (8 + l) 4 (8 + l + 1) (by omega)
    have hT1' : rfB.get .t1 + 8#32 = kStkBase + BitVec.ofNat 32 (4 * (o + 2)) := by
      rw [ht1B]; exact bv32_add_word_eq kStkBase o 8 (o + 2) (by omega)
    cases rfB; dsimp only [RegFile.get] at ha0B ha1B hA0 hA1 hTp' hT1'
    simp +decide only [evalAutoBlock, ↓reduceIte, hf10, hf11, hf12, hf13,
      stepFlatOp, hHintC, MemExpr.eval, ConstExpr.interp!, hi0, hi4, hi8, ho0, ho1,
      List.length_set, hA0, hA1, hTp', hT1', ha0B, ha1B, RegFile.get, RegFile.set,
      beq_self_eq_true, List.cons_append, List.nil_append, rfN, stkN, ΔC4]
  refine evalAutoBlock_sound halB hfitB (by decide) (by rw [hlenC]; decide) halRo hfitRo
    hdmA hCEval fun dmN hdmN => ?_
  have hBack : b + 44#32 + (-40 : Int64).toBitVec.setWidth 32 = b + 4#32 := by
    rw [BitVec.add_assoc]; rfl
  have hFall : b + 44#32 + 4#32 = b + 48#32 := by rw [BitVec.add_assoc]; rfl
  refine stepReloc_bne halB hfitB (by rw [hszU]; decide) hf14
    (fun _ => by rw [hBack]; exact even_add_const b 4 halB (by omega) (by decide)) ?_
  dsimp only
  have htpN : rfN.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + l + 1)) := by
    dsimp only [rfN]; rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  have ht2N : rfN.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)) := by
    dsimp only [rfN]; rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
    exact ht2B
  have htaken : (rfN.get .tp != rfN.get .t2) = decide (k + 1 < count) := by
    rw [htpN, ht2N]
    cases rem' with
    | zero =>
      have heq : 8 + l + 1 = 8 + lane0 + count := by omega
      have hltf : ¬ (k + 1 < count) := by omega
      simp [heq, hltf]
    | succ rem'' =>
      have hlt : k + 1 < count := by omega
      have hne : kStkBase + BitVec.ofNat 32 (4 * (8 + l + 1)) ≠
          kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)) := by
        intro h; have hn := congrArg BitVec.toNat h
        simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
      simp [hne, hlt]
  have hpcN : (if (rfN.get .tp != rfN.get .t2) = true then
        b + 44#32 + (-40 : Int64).toBitVec.setWidth 32 else b + 44#32 + 4#32) =
      b + (if rem' == 0 then 48#32 else 4#32) := by
    rw [htaken, hBack, hFall]
    cases rem' with
    | zero =>
      have hlt : ¬ (k + 1 < count) := by omega
      simp only [hlt, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    | succ n =>
      have hlt : k + 1 < count := by omega
      have hne : (n + 1 == 0) = false := rfl
      simp only [hlt, hne, decide_true, Bool.false_eq_true, ↓reduceIte]
  rw [hpcN, htaken, List.append_assoc]
  exact .done _ ⟨dmN, rfl, hdmN⟩

theorem unpackLanes_ct {img : ByteArray} {auxBase : BitVec 32} {st : KeccakState}
    {lane0 outIdx count : Nat} {rf : RegFile 32} {stk : List (BitVec 32)}
    {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (haux : SubImageAt img sharedAuxImg 0#32 auxBase)
    (hcore : SubImageAt img sharedCoreImg 0#32 (auxBase + 0x1e8#32))
    (halAux : auxBase.toNat % 4 = 0) (hfitAux : auxBase.toNat + 0x1e8 + 1768 + 212 ≤ 0x1000)
    (hcntPos : 1 ≤ count) (hlaneFit : lane0 + count ≤ 25)
    (houtDisj : 58 ≤ outIdx) (houtFit : outIdx + 2 * count ≤ 244)
    (hsp : rf.get .sp = kStkBase)
    (htp : rf.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0)))
    (ht1 : rf.get .t1 = kStkBase + BitVec.ofNat 32 (4 * outIdx))
    (ht2 : rf.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)))
    (hgp : rf.get .gp = 0x00121106#32 >>> lane0)
    (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (auxBase + 0x1e8#32 + 0x6e8#32) sharedRodataWords) ⋆ R)
    (hcont : ∀ rf' stk' dm',
      stk' = writeStkWords (stk.set 6 (rf.get .ra)) outIdx (unpackLaneWords st lane0 count) →
      HasBiBuf stk' 8 (encodeCompState st) →
      rf'.get .ra = rf.get .ra → rf'.get .sp = kStkBase →
      rf'.get .s1 = rf.get .s1 →
      rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)) →
      rf'.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (outIdx + 2 * count)) →
      rf'.get .gp = 0x00121106#32 >>> (lane0 + count) →
      HasBiMasks rf' →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (auxBase + 0x1e8#32 + 0x6e8#32) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
         tr ++ unpackLanesLeakTrace auxBase (rf.get .ra &&& ~~~1#32) lane0 outIdx count⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (auxBase + 0x134#32)⟩, tr⟩ := by
  let b := auxBase + 0x134#32
  let coreBase := auxBase + 0x1e8#32
  let roBase := coreBase + 0x6e8#32
  have hfitCore : coreBase.toNat + 1768 + 212 ≤ 0x1000 := by
    dsimp only [coreBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitRo : roBase.toNat + 4 * sharedRodataWords.length ≤ 0x1000 := by
    rw [sharedRodataWords_len]
    dsimp only [roBase, coreBase]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsubU := subImageAt_unpackLanes haux (by omega)
  have hszU : unpackLanesImg.size = 52 := by decide
  have halB : b.toNat % 4 = 0 := by
    dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitB : b.toNat + unpackLanesImg.size ≤ 0x1000 := by
    rw [hszU]; dsimp only [b]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halCore : coreBase.toNat % 4 = 0 := by
    dsimp only [coreBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halRo : roBase.toNat % 4 = 0 := by
    dsimp only [roBase, coreBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hf2 : fetchAtOff unpackLanesImg 4 = some (4, ⟨.LW .a0 ⟨.tp, .int64 0⟩⟩) := by decide
  have hf3 : fetchAtOff unpackLanesImg 8 = some (4, ⟨.LW .a1 ⟨.tp, .int64 100⟩⟩) := by decide
  have hf4 : fetchAtOff unpackLanesImg 12 = some (4, ⟨.ANDI .a5 .gp (.int64 1)⟩) := by decide
  have hf5 : fetchAtOff unpackLanesImg 16 = some (4, ⟨.SRLI .gp .gp 1⟩) := by decide
  have hf6 : fetchAtOff unpackLanesImg 20 = some (4, ⟨.SUB .a5 .x0 .a5⟩) := by decide
  have hf7 : fetchAtOff unpackLanesImg 24 = some (4, ⟨.XOR .a0 .a0 .a5⟩) := by decide
  have hf8 : fetchAtOff unpackLanesImg 28 = some (2, ⟨.XOR .a1 .a1 .a5⟩) := by decide
  have hf9 : fetchAtOff unpackLanesImg 30 = some (2, ⟨.JAL .ra (.int64 258)⟩) := by decide
  let initTr : LeakTrace 32 :=
    [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32, .fetch (b + 2#32) 2, .jump] ++
    loadBiMasksLeak coreBase (b + 4#32)
  let laneTr : Nat → LeakTrace 32 := fun k =>
    let l := lane0 + k; let o := outIdx + 2 * k
    [.fetch (b + 4#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (8 + l))) .W32,
     .fetch (b + 8#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (33 + l))) .W32,
     .fetch (b + 12#32) 4, .fetch (b + 16#32) 4, .fetch (b + 20#32) 4,
     .fetch (b + 24#32) 4, .fetch (b + 28#32) 2, .fetch (b + 30#32) 2, .jump] ++
    fromBiFastLeak coreBase (b + 32#32) ++
    [.fetch (b + 32#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * o)) .W32,
     .fetch (b + 36#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * (o + 1))) .W32,
     .fetch (b + 40#32) 2, .fetch (b + 42#32) 2,
     .fetch (b + 44#32) 4, .branch (k + 1 < count)]
  -- Step 1: `sw ra, 24(sp); jal ra, .Lload_bi_masks`
  rw [show auxBase + 0x134#32 = b + 0#32 by dsimp only [b]; exact (BitVec.add_zero b).symm]
  refine eventually_bind (eventually_byteStepCT_subimage hsubU
    (unpackLanes_prologue_ct halAux hfitAux hbuf.stkLen hsp hmem)) ?_
  rintro _ ⟨dm1, rfl, hdm1⟩
  -- Step 2: `.Lload_bi_masks` on `sharedCoreImg`
  have hret1 : ((rf.set .ra (b + 4#32)).get .ra &&& ~~~1#32) = b + 4#32 := by
    rw [RegFile.get_set_same _ (by decide)]
    exact even_and_not1 _ (even_add_const b 4 halB (by omega) (by decide))
  have hLbmRun : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg coreBase)
      (fun st2 => ∃ dm2 rf2, st2 = ⟨⟨{ regs := rf2, dmem := dm2, csrs := csrs },
        pcOf32 (b + 4#32)⟩, tr ++ initTr⟩ ∧
        HasBiMasks rf2 ∧
        (∀ r : Reg, r ≠ .a5 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .s0 →
          rf2.get r = (rf.set .ra (b + 4#32)).get r) ∧
        (dm2 =⋆ Eq (words32Mem kStkBase (stk.set 6 (rf.get .ra))) ⋆
          Eq (words32Mem roBase sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rf.set .ra (b + 4#32), dmem := dm1, csrs := csrs }, pcOf32 (coreBase + 0#32)⟩,
       tr ++ [.fetch (b + 0#32) 2, .store (kStkBase + 24#32) .W32, .fetch (b + 2#32) 2, .jump]⟩ :=
         by
    refine loadBiMasks_ct halCore hfitCore (by rw [List.length_set, hbuf.stkLen])
      (by rw [hret1]; exact even_add_const b 4 halB (by omega) (by decide))
      hdm1 fun dm2 rf2 Δ2 hdm2 ⟨hm2, hfr2, hΔ2⟩ => ?_
    rw [hret1] at hΔ2 ⊢; rw [hΔ2, List.append_assoc]
    exact .done _ ⟨dm2, rf2, rfl, hm2, hfr2, hdm2⟩
  refine eventually_bind (eventually_byteStepCT_subimage hcore hLbmRun) ?_
  rintro _ ⟨dm2, rf2, rfl, hm2, hfr2, hdm2⟩
  -- Step 3: lane loop (`rem = count .. 1`)
  let stk0 := stk.set 6 (rf.get .ra)
  have hstk0Len : stk0.length = 244 := by rw [List.length_set, hbuf.stkLen]
  have hbuf0 : HasBiBuf stk0 8 (encodeCompState st) :=
    ⟨hstk0Len, by decide,
     fun i => by rw [List.getElem_set_ne (by omega)]; exact hbuf.evenOk i,
     fun i => by rw [List.getElem_set_ne (by omega)]; exact hbuf.oddOk i⟩
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ count →
      ∀ (rfC : RegFile 32) (dmC : Mem 32),
        HasBiMasks rfC →
        rfC.get .sp = kStkBase → rfC.get .s1 = rf.get .s1 →
        rfC.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + (count - rem))) →
        rfC.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (outIdx + 2 * (count - rem))) →
        rfC.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)) →
        rfC.get .gp = 0x00121106#32 >>> (lane0 + (count - rem)) →
        (dmC =⋆ Eq (words32Mem kStkBase (writeStkWords stk0 outIdx (unpackLaneWords st lane0 (count
          - rem)))) ⋆
          Eq (words32Mem roBase sharedRodataWords) ⋆ R) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32) post
          ⟨⟨{ regs := rfC, dmem := dmC, csrs := csrs }, pcOf32 (b + 4#32)⟩,
           tr ++ initTr ++ ((List.range (count - rem)).map laneTr).flatten⟩ := by
    intro rem; induction rem with
    | zero => intro h; omega
    | succ rem' ih =>
      intro _ hle rfC dmC hmC hspC hs1C htpC ht1C ht2C hgpC hdmC
      let k := count - (rem' + 1)
      let l := lane0 + k
      let o := outIdx + 2 * k
      let stkC := writeStkWords stk0 outIdx (unpackLaneWords st lane0 k)
      have hstkCLen : stkC.length = 244 := by rw [writeStkWords_length, hstk0Len]
      have hlLt : l < 25 := by omega
      have hEIdx : 8 + l < stkC.length := by omega
      have hOIdx : 33 + l < stkC.length := by omega
      have hEVal : stkC[8 + l]'hEIdx = (encodeCompState st).1 ⟨l, hlLt⟩ := by
        dsimp only [stkC]
        rw [writeStkWords_getElem_outside stk0 outIdx _ (8 + l) (by omega) (Or.inl (by omega))]
        exact hbuf0.evenOk ⟨l, hlLt⟩
      have hOVal : stkC[33 + l]'hOIdx = (encodeCompState st).2 ⟨l, hlLt⟩ := by
        dsimp only [stkC]
        rw [writeStkWords_getElem_outside stk0 outIdx _ (33 + l) (by omega) (Or.inl (by omega))]
        exact hbuf0.oddOk ⟨l, hlLt⟩
      let m : BitVec 32 := if (0x00121106#32).getLsbD l then 0xffffffff#32 else 0#32
      have hmEq : 0#32 - ((0x00121106#32 >>> l) &&& 1#32) = m := by
        dsimp only [m]
        have hlsb : ((0x00121106#32 >>> l) &&& 1#32) =
            if (0x00121106#32).getLsbD l then 1#32 else 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
          cases j with
          | zero => cases (0x00121106#32).getLsbD l <;> simp
          | succ j' =>
            have h1j : (1#32 : BitVec 32).getLsbD (j' + 1) = false := by
              simp [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by
                have : 2 ≤ 2 ^ (j' + 1) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
                  (Nat.pow_le_pow_right (by decide) (by omega))
                omega)
            cases (0x00121106#32).getLsbD l <;> simp [h1j]
        rw [hlsb]; cases (0x00121106#32).getLsbD l <;> decide
      have hgpNext : (0x00121106#32 >>> l) >>> 1 = 0x00121106#32 >>> (l + 1) := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]
      let eM := (encodeCompState st).1 ⟨l, hlLt⟩ ^^^ m
      let oM := (encodeCompState st).2 ⟨l, hlLt⟩ ^^^ m
      let rfA := ((((rfC.set .a0 eM).set .a1 oM).set .a5 m).set .gp (0x00121106#32 >>> (l + 1)))
      let rfMid := rfA.set .ra (b + 32#32)
      let ΔA : LeakTrace 32 :=
        [.fetch (b + 4#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (8 + l))) .W32,
         .fetch (b + 8#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (33 + l))) .W32,
         .fetch (b + 12#32) 4, .fetch (b + 16#32) 4, .fetch (b + 20#32) 4,
         .fetch (b + 24#32) 4, .fetch (b + 28#32) 2, .fetch (b + 30#32) 2, .jump]
      -- Sub-step A: 7 insns (`+4..+30`) + `c.jal from_bi_fast` (`+30`)
      have hStepA : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x unpackLanesImg b)
          (fun stA => ∃ dmA, stA = ⟨⟨{ regs := rfMid, dmem := dmA, csrs := csrs },
            pcOf32 (coreBase + 0x06c#32)⟩,
            tr ++ initTr ++ ((List.range k).map laneTr).flatten ++ ΔA⟩ ∧
            (dmA =⋆ Eq (words32Mem kStkBase stkC) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R))
          ⟨⟨{ regs := rfC, dmem := dmC, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 4)⟩,
           tr ++ initTr ++ ((List.range k).map laneTr).flatten⟩ := by
        let hHintA : Nat → Operation → FlatHint := fun j _ =>
          match j with | 0 => .stk (8 + l) | 1 => .stk (33 + l) | _ => .none
        let ΔA7 : LeakTrace 32 :=
          [.fetch (b + 4#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (8 + l))) .W32,
           .fetch (b + 8#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (33 + l))) .W32,
           .fetch (b + 12#32) 4, .fetch (b + 16#32) 4, .fetch (b + 20#32) 4,
           .fetch (b + 24#32) 4, .fetch (b + 28#32) 2]
        have hAEval : evalAutoBlock unpackLanesImg b kStkBase roBase hHintA 7 0 4
            rfC stkC sharedRodataWords = some (30, rfA, stkC, ΔA7) := by
          have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
          have hi100 : (100 : Int64).toBitVec.setWidth 32 = 100#32 := by decide
          have hi1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
          have hAE : rfC.get .tp + 0#32 = kStkBase + BitVec.ofNat 32 (4 * (8 + l)) := by
            rw [BitVec.add_zero, htpC, show 8 + lane0 + k = 8 + l by omega]
          have hAO : rfC.get .tp + 100#32 = kStkBase + BitVec.ofNat 32 (4 * (33 + l)) := by
            rw [htpC]
            exact bv32_add_word_eq kStkBase (8 + lane0 + k) 100 (33 + l) (by omega)
          have hgpL : rfC.get .gp = 0x00121106#32 >>> l := hgpC
          cases rfC; dsimp only [RegFile.get] at hAE hAO hgpL
          simp +decide only [evalAutoBlock, ↓reduceIte, ↓reduceDIte, hf2, hf3, hf4, hf5, hf6, hf7,
            hf8, stepFlatOp, hHintA, MemExpr.eval, ConstExpr.interp!, hi0, hi100, hi1,
            hEIdx, hOIdx, hAE, hAO, hEVal, hOVal, hgpL, hmEq, hgpNext, RegFile.get, RegFile.set,
            beq_self_eq_true, List.cons_append, List.nil_append, rfA, eM, oM, ΔA7]
        refine evalAutoBlock_sound halB hfitB (by decide) (by rw [hstkCLen]; decide) halRo hfitRo
          hdmC hAEval fun dmA hdmA => ?_
        have htgt : b + 30#32 + (258 : Int64).toBitVec.setWidth 32 = coreBase + 0x06c#32 := by
          have hi258 : (258 : Int64).toBitVec.setWidth 32 = 258#32 := by decide
          rw [hi258]; dsimp only [b, coreBase]
          rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
        refine stepReloc_jal halB hfitB (by rw [hszU]; decide) hf9
          (by rw [htgt]; exact even_add_const coreBase 0x06c halCore (by omega) (by decide)) ?_
        dsimp only
        rw [htgt, show b + 30#32 + 2#32 = b + 32#32 by
            rw [BitVec.add_assoc, show (30#32 : BitVec 32) + 2#32 = 32#32 by decide]]
        exact .done _ ⟨dmA, by
          simp only [rfMid, ΔA, ΔA7, List.append_assoc, List.cons_append, List.nil_append], hdmA⟩
      refine eventually_bind (eventually_byteStepCT_subimage hsubU hStepA) ?_
      rintro _ ⟨dmA, rfl, hdmA⟩
      -- Sub-step B: `from_bi_fast` on `sharedCoreImg`
      have hretB : (rfMid.get .ra &&& ~~~1#32) = b + 32#32 := by
        dsimp only [rfMid]; rw [RegFile.get_set_same _ (by decide)]
        exact even_and_not1 _ (even_add_const b 32 halB (by omega) (by decide))
      have hmMid : HasBiMasks rfMid := by
        have hkeep : ∀ r : Reg, r ≠ .ra → r ≠ .gp → r ≠ .a5 → r ≠ .a1 → r ≠ .a0 →
            rfMid.get r = rfC.get r := fun r h1 h2 h3 h4 h5 => by
          dsimp only [rfMid, rfA]
          rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h2.symm,
            RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h4.symm,
            RegFile.get_set_of_ne _ h5.symm]
        exact ⟨(hkeep .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmC.1,
          (hkeep .a3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmC.2.1,
          (hkeep .a4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmC.2.2.1,
          (hkeep .s0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmC.2.2.2⟩
      have hUnp := unpackLane_encodeCompState st ⟨l, hlLt⟩
      have hFromBi : fromBi eM oM = st.getD l 0 := by
        have h1 : (biShuf32 (biSwap16 eM oM).1, biShuf32 (biSwap16 eM oM).2) =
            (u64Lo (fromBi eM oM), u64Hi (fromBi eM oM)) := biSwap16_shuf_eq_fromBi eM oM
        have h2 : (u64Lo (fromBi eM oM), u64Hi (fromBi eM oM)) =
            (u64Lo (st.getD l 0), u64Hi (st.getD l 0)) := h1.symm.trans hUnp
        exact u64_ext_lo_hi _ _ (congrArg Prod.fst h2) (congrArg Prod.snd h2)
      have hBRun : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg coreBase)
          (fun stB => ∃ rfB, stB = ⟨⟨{ regs := rfB, dmem := dmA, csrs := csrs },
            pcOf32 (b + 32#32)⟩,
            tr ++ initTr ++ ((List.range k).map laneTr).flatten ++ ΔA ++
              fromBiFastLeak coreBase (b + 32#32)⟩ ∧
            rfB.get .a0 = u64Lo (st.getD l 0) ∧ rfB.get .a1 = u64Hi (st.getD l 0) ∧
            HasBiMasks rfB ∧
            (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a5 → r ≠ .t0 → r ≠ .x26 →
              rfB.get r = rfMid.get r))
          ⟨⟨{ regs := rfMid, dmem := dmA, csrs := csrs }, pcOf32 (coreBase + 0x06c#32)⟩,
           tr ++ initTr ++ ((List.range k).map laneTr).flatten ++ ΔA⟩ := by
        refine fromBiFast_ct halCore (by omega) hmMid
          (by rw [hretB]; exact even_add_const b 32 halB (by omega) (by decide))
          fun rfB ΔB ⟨ha0B, ha1B, hmB, hfrB, hΔB⟩ => ?_
        rw [hretB] at hΔB ⊢; rw [hΔB]
        have hmA0 : rfMid.get .a0 = eM := by
          dsimp only [rfMid, rfA]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)]
        have hmA1 : rfMid.get .a1 = oM := by
          dsimp only [rfMid, rfA]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
        rw [hmA0, hmA1, hFromBi] at ha0B ha1B
        exact .done _ ⟨rfB, rfl, ha0B, ha1B, hmB, hfrB⟩
      refine eventually_bind (eventually_byteStepCT_subimage hcore hBRun) ?_
      rintro _ ⟨rfB, rfl, ha0B, ha1B, hmB, hfrB⟩
      -- Sub-step C: store `(a0, a1)` to `(o, o+1)`, advance `tp += 4, t1 += 8`, `bne tp, t2`
      let stkN := (stkC.set o (u64Lo (st.getD l 0))).set (o + 1) (u64Hi (st.getD l 0))
      let rfN := (rfB.set .tp (kStkBase + BitVec.ofNat 32 (4 * (8 + l + 1)))).set .t1
        (kStkBase + BitVec.ofNat 32 (4 * (o + 2)))
      have hstkNextEq : stkN = writeStkWords stk0 outIdx (unpackLaneWords st lane0 (k + 1)) := by
        have huApp : unpackLaneWords st lane0 (k + 1) =
            unpackLaneWords st lane0 k ++ [u64Lo (st.getD l 0), u64Hi (st.getD l 0)] := by
          have go : ∀ (a n : Nat), unpackLaneWords st a (n + 1) =
              unpackLaneWords st a n ++ [u64Lo (st.getD (a + n) 0), u64Hi (st.getD (a + n) 0)] := by
            intro a n; induction n generalizing a with
            | zero => simp [unpackLaneWords]
            | succ m ihm =>
              unfold unpackLaneWords
              rw [ihm (a + 1), show a + 1 + m = a + (m + 1) by omega]; rfl
          exact go lane0 k
        rw [huApp, writeStkWords_append, unpackLaneWords_length]
        rfl
      have htpB : rfB.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + l)) := by
        rw [hfrB .tp (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [rfMid, rfA]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), htpC, show 8 + lane0 + k = 8 + l by omega]
      have ht1B : rfB.get .t1 = kStkBase + BitVec.ofNat 32 (4 * o) := by
        rw [hfrB .t1 (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [rfMid, rfA]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), ht1C]
      have ht2B : rfB.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)) := by
        rw [hfrB .t2 (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [rfMid, rfA]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), ht2C]
      have hspB : rfB.get .sp = kStkBase := by
        rw [hfrB .sp (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [rfMid, rfA]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hspC]
      have hs1B : rfB.get .s1 = rf.get .s1 := by
        rw [hfrB .s1 (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [rfMid, rfA]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hs1C]
      have hgpB : rfB.get .gp = 0x00121106#32 >>> (l + 1) := by
        rw [hfrB .gp (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [rfMid, rfA]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      refine eventually_bind (eventually_byteStepCT_subimage hsubU
        (unpackLanes_store_branch_ct halAux hfitAux hstkCLen rfl hle hlaneFit houtFit
          ha0B ha1B htpB ht1B ht2B hdmA)) ?_
      rintro _ ⟨dmN, rfl, hdmN⟩
      have htrN : tr ++ initTr ++ ((List.range k).map laneTr).flatten ++ ΔA ++
          fromBiFastLeak coreBase (b + 32#32) ++
          [.fetch (b + 32#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * o)) .W32,
           .fetch (b + 36#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * (o + 1))) .W32,
           .fetch (b + 40#32) 2, .fetch (b + 42#32) 2,
           .fetch (b + 44#32) 4, .branch (k + 1 < count)] =
          tr ++ initTr ++ ((List.range (k + 1)).map laneTr).flatten := by
        dsimp only [laneTr]
        rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton]
        simp only [ΔA, l, o, List.append_assoc, List.cons_append, List.nil_append]
      rw [htrN]
      have hmN : HasBiMasks rfN := by
        have hk : ∀ r : Reg, r ≠ .t1 → r ≠ .tp → rfN.get r = rfB.get r := fun r h1 h2 => by
          dsimp only [rfN]; rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h2.symm]
        exact ⟨(hk .a2 (by decide) (by decide)).trans hmB.1,
          (hk .a3 (by decide) (by decide)).trans hmB.2.1,
          (hk .a4 (by decide) (by decide)).trans hmB.2.2.1,
          (hk .s0 (by decide) (by decide)).trans hmB.2.2.2⟩
      have hspN : rfN.get .sp = kStkBase := by
        dsimp only [rfN]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide)]
        exact hspB
      have hs1N : rfN.get .s1 = rf.get .s1 := by
        dsimp only [rfN]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide)]
        exact hs1B
      have hgpN : rfN.get .gp = 0x00121106#32 >>> (l + 1) := by
        dsimp only [rfN]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide)]
        exact hgpB
      have htpN : rfN.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + l + 1)) := by
        dsimp only [rfN]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)]
      have ht1N : rfN.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (o + 2)) :=
        RegFile.get_set_same _ (by decide) _
      have ht2N : rfN.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)) := by
        dsimp only [rfN]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide)]
        exact ht2B
      cases rem' with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte]
        have hkC : k + 1 = count := by omega
        rw [hkC] at hstkNextEq ⊢
        -- Epilogue: `lw ra, 24(sp); jr ra`
        let rfEnd := rfN.set .ra (rf.get .ra)
        have hlenN : stkN.length = 244 := by rw [hstkNextEq, writeStkWords_length, hstk0Len]
        have h6N : stkN[6]'(by rw [hlenN]; omega) = rf.get .ra := by
          have h6W : (writeStkWords stk0 outIdx (unpackLaneWords st lane0 count))[6]'(by
              rw [writeStkWords_length, hstk0Len]; omega) = rf.get .ra :=
            (writeStkWords_getElem_outside stk0 outIdx _ 6 (by omega)
              (Or.inl (by omega))).trans (by simp [stk0])
          simpa only [hstkNextEq] using h6W
        refine eventually_bind (eventually_byteStepCT_subimage hsubU
          (unpackLanes_epilogue_ct halAux hfitAux hlenN hspN h6N hretEven hdmN)) ?_
        rintro _ ⟨dmE, rfl, hdmE⟩
        have htrEpi : tr ++ initTr ++ ((List.range count).map laneTr).flatten ++
            [.fetch (b + 48#32) 2, .load (kStkBase + 24#32) .W32,
              .fetch (b + 50#32) 2, .jalr (rf.get .ra &&& ~~~1#32)] =
            tr ++ unpackLanesLeakTrace auxBase (rf.get .ra &&& ~~~1#32) lane0 outIdx count := by
          simp only [unpackLanesLeakTrace, initTr, laneTr, b, coreBase, List.append_assoc,
            List.cons_append, List.nil_append]
        rw [htrEpi]
        have hbufEnd : HasBiBuf stkN 8 (encodeCompState st) := by
          rw [hstkNextEq]
          refine ⟨by rw [writeStkWords_length, hstk0Len], by decide, fun i => ?_, fun i => ?_⟩
          · rw [writeStkWords_getElem_outside stk0 outIdx _ (8 +
              i.val) (by omega) (Or.inl (by omega))]
            exact hbuf0.evenOk i
          · rw [writeStkWords_getElem_outside stk0 outIdx _ (33 +
              i.val) (by omega) (Or.inl (by omega))]
            exact hbuf0.oddOk i
        exact hcont rfEnd stkN dmE hstkNextEq hbufEnd (RegFile.get_set_same _ (by decide) _)
          (by dsimp only [rfEnd]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hspN)
          (by dsimp only [rfEnd]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hs1N)
          (by dsimp only [rfEnd]; rw [RegFile.get_set_of_ne _ (by decide), htpN,
              show 8 + l + 1 = 8 + lane0 + count by omega])
          (by dsimp only [rfEnd]; rw [RegFile.get_set_of_ne _ (by decide), ht1N,
              show o + 2 = outIdx + 2 * count by omega])
          (by dsimp only [rfEnd]; rw [RegFile.get_set_of_ne _ (by decide), hgpN,
              show l + 1 = lane0 + count by omega])
          ⟨by dsimp only [rfEnd]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hmN.1,
           by dsimp only [rfEnd]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hmN.2.1,
           by dsimp only [rfEnd]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hmN.2.2.1,
           by dsimp only [rfEnd]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hmN.2.2.2⟩ hdmE
      | succ rem'' =>
        have hne0 : (rem'' + 1 == 0) = false := rfl
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        have hkEq : k + 1 = count - (rem'' + 1) := by omega
        rw [hkEq] at hstkNextEq ⊢
        refine ih (by omega) (by omega) rfN dmN hmN hspN hs1N
          (by rw [htpN, show 8 + l + 1 = 8 + lane0 + (count - (rem'' + 1)) by omega])
          (by rw [ht1N, show o + 2 = outIdx + 2 * (count - (rem'' + 1)) by omega]) ht2N
          (by rw [hgpN, show l + 1 = lane0 + (count - (rem'' + 1)) by omega]) (hstkNextEq ▸ hdmN)
  have hL0 := hLoop count hcntPos (Nat.le_refl count) rf2 dm2 hm2
    (by rw [hfr2 .sp (by decide) (by decide) (by decide) (by decide) (by decide),
        RegFile.get_set_of_ne _ (by decide)]; exact hsp)
    (by rw [hfr2 .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
        RegFile.get_set_of_ne _ (by decide)])
    (by rw [hfr2 .tp (by decide) (by decide) (by decide) (by decide) (by decide),
        RegFile.get_set_of_ne _ (by decide), htp, Nat.sub_self, Nat.add_zero])
    (by rw [hfr2 .t1 (by decide) (by decide) (by decide) (by decide) (by decide),
        RegFile.get_set_of_ne _ (by decide), ht1, Nat.sub_self, Nat.mul_zero, Nat.add_zero])
    (by rw [hfr2 .t2 (by decide) (by decide) (by decide) (by decide) (by decide),
        RegFile.get_set_of_ne _ (by decide), ht2])
    (by rw [hfr2 .gp (by decide) (by decide) (by decide) (by decide) (by decide),
        RegFile.get_set_of_ne _ (by decide), hgp, Nat.sub_self, Nat.add_zero])
    (by simpa [Nat.sub_self, unpackLaneWords, writeStkWords] using hdm2)
  simpa [Nat.sub_self] using hL0

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
