/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SpongeMath

/-!
# Word-Level Absorb/Squeeze Equivalence to `BoringSsl.Ref.MlKem768` (`SpongeAbsorbMath`)

Pure zero-Kraken-TCB algebraic bridge proving that the exact word-level Keccak absorb, pad,
squeeze, cached-seed PRF, `SampleNTT`, and fused `H`-then-`G` operations executed by
`baoweb_2k1p_768_c0` and `baoweb_2k1p_768_c1` equal `BoringSsl.Ref.MlKem768.{keccakSponge,
sha3_256, sha3_512, shake128, shake256, prfEta2, kdfJ, sampleNTT}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. Little-Endian Word Encoding & Pure Word-Level Sponge Operations -/

/-- `ws` encodes byte message `msg` as `(msg.length + 3) / 4` little-endian 32-bit words,
with any unused trailing bytes in the final word equal to `0`. -/
def WordsEncodeBytes (ws : List (BitVec 32)) (msg : List UInt8) : Prop :=
  ws.length = (msg.length + 3) / 4 ∧
  wordsLEBytes ws = msg ++ List.replicate (4 * ws.length - msg.length) 0

theorem wordsEncodeBytes_of_exact {ws : List (BitVec 32)} :
    WordsEncodeBytes ws (wordsLEBytes ws) := by
  refine ⟨by rw [wordsLEBytes_length]; omega, ?_⟩
  rw [wordsLEBytes_length, Nat.sub_self]
  simp

theorem wordsEncodeBytes_nil : WordsEncodeBytes [] [] := ⟨rfl, rfl⟩

theorem wordsEncodeBytes_append_full {a b : List (BitVec 32)} {m : List UInt8}
    (hb : WordsEncodeBytes b m) :
    WordsEncodeBytes (a ++ b) (wordsLEBytes a ++ m) := by
  have hb1 := hb.1
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, wordsLEBytes_length]
    omega
  · rw [wordsLEBytes_append, hb.2, List.append_assoc]
    have hsub : 4 * (a ++ b).length - (wordsLEBytes a ++ m).length = 4 * b.length - m.length := by
      simp only [List.length_append, wordsLEBytes_length]
      omega
    rw [hsub]

/-- Pure 32-bit word unpacking of `n` consecutive 64-bit lanes starting at `lane0`. -/
def laneWords (st : KeccakState) (lane0 : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => u64Lo (st.getD lane0 0) :: u64Hi (st.getD lane0 0) :: laneWords st (lane0 + 1) n

theorem laneWords_length (st : KeccakState) (lane0 n : Nat) :
    (laneWords st lane0 n).length = 2 * n := by
  induction n generalizing lane0 with
  | zero => rfl
  | succ n ih =>
    simp only [laneWords, List.length_cons, ih]
    omega

theorem wordsLEBytes_laneWords (st : KeccakState) (lane0 n : Nat) :
    wordsLEBytes (laneWords st lane0 n) =
      ((List.range n).map fun k => storeU64LE (st.getD (lane0 + k) 0)).flatten := by
  induction n generalizing lane0 with
  | zero => rfl
  | succ n ih =>
    simp only [laneWords, wordsLEBytes, List.map_cons, List.flatten_cons, List.range_succ_eq_map,
      List.map_map, Function.comp_def, Nat.add_zero]
    rw [← List.append_assoc, ← storeU64LE_eq_word32_pair]
    congr 1
    have h1 := ih (lane0 + 1)
    unfold wordsLEBytes at h1
    rw [h1]
    congr 1
    apply List.map_congr_left
    intro k _
    congr 2
    omega

/-- Single 64-bit lane XOR into `st` at index `lane`. -/
def xorLane (st : KeccakState) (lane : Nat) (lo hi : BitVec 32) : KeccakState :=
  st.set lane (st.getD lane 0 ^^^ u64OfWords lo hi)

/-- High-bit `0x8000000000000000` pad XOR into the final rate lane `rateLanes - 1`. -/
def xorHighPad (st : KeccakState) (rateLanes : Nat) : KeccakState :=
  st.set (rateLanes - 1) (st.getD (rateLanes - 1) 0 ^^^ (0x8000000000000000 : UInt64))

theorem xorLane_length (st : KeccakState) (lane : Nat) (lo hi : BitVec 32) :
    (xorLane st lane lo hi).length = st.length := List.length_set

theorem xorHighPad_length (st : KeccakState) (rateLanes : Nat) :
    (xorHighPad st rateLanes).length = st.length := List.length_set

/-- Exact `(a0, a1)` words computed by `.Labs_tail` for `0 ≤ rem < 8`, domain byte `dom`,
and remaining tail FIFO words `ws`. -/
def bioTailLaneWords (rem : Nat) (dom : UInt8) (ws : List (BitVec 32)) :
    BitVec 32 × BitVec 32 :=
  let t1 : BitVec 32 := BitVec.ofNat 32 dom.toNat <<< (8 * (rem % 4))
  if 4 ≤ rem then
    let a0 := ws.getD 0 0#32
    let a1 := (if rem == 4 then 0#32 else ws.getD 1 0#32) ^^^ t1
    (a0, a1)
  else
    let a0 := (if rem == 0 then 0#32 else ws.getD 0 0#32) ^^^ t1
    (a0, 0#32)

/-- Word-level absorb state machine mirroring `.Labs_blk_init .. .Labs_pad_xor`,
stopping right before the final `keccakF1600`. -/
noncomputable def bioAbsorbLoop (rateLanes : Nat) (dom : UInt8) :
    Nat → Nat → KeccakState → List (BitVec 32) → KeccakState
  | lane, inLen, st, ws =>
    if 8 ≤ inLen then
      let st1 := xorLane st lane (ws.getD 0 0#32) (ws.getD 1 0#32)
      let lane1 := lane + 1
      if lane1 == rateLanes then
        bioAbsorbLoop rateLanes dom 0 (inLen - 8) (keccakF1600 st1) (ws.drop 2)
      else
        bioAbsorbLoop rateLanes dom lane1 (inLen - 8) st1 (ws.drop 2)
    else
      let (a0, a1) := bioTailLaneWords inLen dom ws
      xorHighPad (xorLane st lane a0 a1) rateLanes
termination_by _ inLen _ _ => inLen

/-- Unpermuted post-absorb-pad state starting from `keccakZeroState`. -/
noncomputable def bioAbsorbPad (rateLanes : Nat) (dom : UInt8) (inLen : Nat)
    (ws : List (BitVec 32)) : KeccakState :=
  bioAbsorbLoop rateLanes dom 0 inLen keccakZeroState ws

/-- Word-level squeeze loop mirroring `.Lsqz_gen_blk`:
starting from unpermuted post-absorb-pad state `st`, permutes and unpacks `outWords` (even)
words in chunks of up to `2 * rateLanes` words. -/
noncomputable def bioSqueezeLoop (rateLanes : Nat) : Nat → KeccakState → List (BitVec 32)
  | 0, _ => []
  | remWords + 1, st =>
    if _ : rateLanes = 0 then []
    else
      let st1 := keccakF1600 st
      let cnt := min rateLanes ((remWords + 2) / 2)
      laneWords st1 0 cnt ++ bioSqueezeLoop rateLanes (remWords + 1 - 2 * cnt) st1
termination_by remWords _ => remWords
decreasing_by
  have h1 : 1 ≤ min rateLanes ((remWords + 2) / 2) := by omega
  omega

theorem bioSqueezeLoop_length (rateLanes : Nat) (hpos : 0 < rateLanes)
    (remWords : Nat) (st : KeccakState) (hev : remWords % 2 = 0) :
    (bioSqueezeLoop rateLanes remWords st).length = remWords := by
  match remWords with
  | 0 => simp [bioSqueezeLoop]
  | m + 1 =>
    rw [bioSqueezeLoop]
    have hne : rateLanes ≠ 0 := by omega
    simp only [hne, ↓reduceDIte, List.length_append, laneWords_length]
    let cnt := min rateLanes ((m + 2) / 2)
    have hcntPos : 1 ≤ cnt := by dsimp only [cnt]; omega
    have hle : 2 * cnt ≤ m + 1 := by dsimp only [cnt]; omega
    have hev' : (m + 1 - 2 * cnt) % 2 = 0 := by omega
    rw [bioSqueezeLoop_length rateLanes hpos (m + 1 - 2 * cnt) (keccakF1600 st) hev']
    omega
termination_by remWords
decreasing_by
  have _ : 1 ≤ min rateLanes ((m + 2) / 2) := by omega
  omega

/-! ## 2. Exact `xorRateBlock` & `keccakPad` Equivalence -/

private theorem keccakZeroState_len : keccakZeroState.length = 25 := rfl

private theorem keccakF1600_len (st : KeccakState) : (keccakF1600 st).length = 25 := by
  unfold keccakF1600
  have h1 : ∀ r s, (keccakRound r s).length = 25 := fun r s => by
    unfold keccakRound keccakIota
    have hchi : (keccakChi (keccakRhoPi (keccakTheta s))).length = 25 := by
      unfold keccakChi; simp
    cases h : keccakChi (keccakRhoPi (keccakTheta s)) with
    | nil => rw [h] at hchi; cases hchi
    | cons x xs => rw [h] at hchi; simpa using hchi
  have go : ∀ (rs : List Nat) (s : KeccakState), s.length = 25 →
      (rs.foldl (fun acc r => keccakRound r acc) s).length = 25 := by
    intro rs
    induction rs with
    | nil => intro s hs; exact hs
    | cons r tl ih => intro s _; exact ih (keccakRound r s) (h1 r s)
  have hne : List.range 24 = 0 :: (List.range 24).tail := by decide
  rw [hne, List.foldl_cons]
  exact go (List.range 24).tail (keccakRound 0 st) (h1 0 st)

private theorem loadU64LE_drop_eq (bs : List UInt8) (off : Nat) :
    loadU64LE bs off = loadU64LE (bs.drop off) 0 := by
  unfold loadU64LE
  congr 1
  funext acc j
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem loadU64LE_take_append (blk rest : List UInt8) (off : Nat)
    (h : off + 8 ≤ blk.length) :
    loadU64LE (blk ++ rest) off = loadU64LE blk off := by
  unfold loadU64LE
  have go : ∀ (js : List Nat) (acc : UInt64), (∀ j ∈ js, j < 8) →
      js.foldl (fun a j => a ||| (UInt64.ofNat ((blk ++ rest).getD (off + j) 0).toNat <<<
          UInt64.ofNat (8 * j))) acc =
      js.foldl (fun a j => a ||| (UInt64.ofNat (blk.getD (off + j) 0).toNat <<<
          UInt64.ofNat (8 * j))) acc := by
    intro js
    induction js with
    | nil => intro _ _; rfl
    | cons j tl ih =>
      intro acc hj
      have hj8 : j < 8 := hj j (.head _)
      have hg : (blk ++ rest).getD (off + j) 0 = blk.getD (off + j) 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : off + j < blk.length)]
      simp only [List.foldl_cons, hg]
      exact ih _ fun x hx => hj x (.tail _ hx)
  exact go (List.range 8) 0 fun j hj => List.mem_range.mp hj

private theorem loadU64LE_append_zeros (bs : List UInt8) (k off : Nat) :
    loadU64LE (bs ++ List.replicate k (0 : UInt8)) off = loadU64LE bs off := by
  unfold loadU64LE
  have go : ∀ (js : List Nat) (acc : UInt64),
      js.foldl (fun a j => a ||| (UInt64.ofNat
          ((bs ++ List.replicate k (0 : UInt8)).getD (off + j) 0).toNat <<<
          UInt64.ofNat (8 * j))) acc =
      js.foldl (fun a j => a ||| (UInt64.ofNat (bs.getD (off + j) 0).toNat <<<
          UInt64.ofNat (8 * j))) acc := by
    intro js
    induction js with
    | nil => intro _; rfl
    | cons j tl ih =>
      intro acc
      have hg : (bs ++ List.replicate k (0 : UInt8)).getD (off + j) 0 =
          bs.getD (off + j) 0 := by
        simp only [List.getD_eq_getElem?_getD]
        by_cases h : off + j < bs.length
        · rw [List.getElem?_append_left h]
        · have hle : bs.length ≤ off + j := Nat.not_lt.mp h
          rw [List.getElem?_append_right hle, List.getElem?_eq_none hle, List.getElem?_replicate]
          split <;> rfl
      simp only [List.foldl_cons, hg]
      exact ih _
  exact go (List.range 8) 0

private theorem getElem_xorLane (st : KeccakState) (hlen : st.length = 25)
    (lane i : Nat) (hi : i < 25) (lo hiW : BitVec 32) :
    (xorLane st lane lo hiW).getD i 0 =
      if i = lane then st.getD i 0 ^^^ u64OfWords lo hiW else st.getD i 0 := by
  unfold xorLane
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = lane
  · subst h
    have hlt : i < st.length := by omega
    simp [hlt]
  · have hne : lane ≠ i := fun he => h he.symm
    simp [h, hne]

private theorem word32LEBytes_xor_dom (w : BitVec 32) (dom : UInt8) (r : Nat) (hr : r < 4)
    (hzero : (word32LEBytes w).drop r = List.replicate (4 - r) 0) :
    word32LEBytes (w ^^^ (BitVec.ofNat 32 dom.toNat <<< (8 * r))) =
      (word32LEBytes w).take r ++ [dom] ++ List.replicate (3 - r) 0 := by
  have hb : ∀ k, k < 4 →
      ((w ^^^ (BitVec.ofNat 32 dom.toNat <<< (8 * r))).extractLsb' (8 * k) 8) =
        if k = r then (w.extractLsb' (8 * k) 8) ^^^ dom.toBitVec
        else w.extractLsb' (8 * k) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and]
    by_cases hkr : k = r
    · subst hkr
      have hge : ¬ (8 * k + j < 8 * k) := by omega
      have hlt32 : 8 * k + j < 32 := by omega
      have hsub : 8 * k + j - 8 * k = j := by omega
      have hbit : dom.toNat.testBit j = dom.toBitVec.getLsbD j := rfl
      simp only [hge, hlt32, hsub, hbit, hj, show j < 32 by omega, decide_true, decide_false,
        Bool.not_false, Bool.true_and, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb']
    · have hfalse : (!decide (8 * k + j < 8 * r) &&
          (decide (8 * k + j - 8 * r < 32) &&
            dom.toNat.testBit (8 * k + j - 8 * r))) = false := by
        by_cases hlt : 8 * k + j < 8 * r
        · simp [hlt]
        · have hge8 : 8 ≤ 8 * k + j - 8 * r := by omega
          have hdomLt : dom.toNat < 2 ^ (8 * k + j - 8 * r) :=
            Nat.lt_of_lt_of_le dom.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hge8)
          simp [hlt, Nat.testBit_lt_two_pow hdomLt]
      simp only [hkr, ↓reduceIte, Bool.and_assoc, hfalse, Bool.and_false, Bool.xor_false,
        BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  have hzk : ∀ k, r ≤ k → k < 4 → w.extractLsb' (8 * k) 8 = 0#8 := by
    intro k hge hk
    have hmem := congrArg (fun l => l.getD (k - r) 0) hzero
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_replicate,
      show r + (k - r) = k by omega, show k - r < 4 - r by omega, ↓reduceIte] at hmem
    have hget : (word32LEBytes w)[k]? = some (UInt8.ofBitVec (w.extractLsb' (8 * k) 8)) := by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    rw [hget] at hmem
    exact congrArg UInt8.toBitVec hmem
  have hdomByte : UInt8.ofBitVec (0#8 ^^^ dom.toBitVec) = dom := by
    apply UInt8.eq_of_toBitVec_eq
    simp [BitVec.zero_xor]
  have hzByte : ∀ k, r ≤ k → k < 4 → UInt8.ofBitVec (w.extractLsb' (8 * k) 8) = 0 := fun k h1 h2 =>
    by
    rw [hzk k h1 h2]; rfl
  have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr4 with rfl | rfl | rfl | rfl
  · simp only [word32LEBytes, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
      hb 3 (by decide),
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (3 : Nat) ≠ 0 by decide, hzk 0 (by decide) (by decide), hdomByte,
      hzByte 1 (by decide) (by decide), hzByte 2 (by decide) (by decide),
      hzByte 3 (by decide) (by decide)]
    rfl
  · simp only [word32LEBytes, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
      hb 3 (by decide),
      ↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 1 by decide, hzk 1 (by decide) (by decide), hdomByte,
      hzByte 2 (by decide) (by decide), hzByte 3 (by decide) (by decide)]
    rfl
  · simp only [word32LEBytes, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
      hb 3 (by decide),
      ↓reduceIte, show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide,
      show (3 : Nat) ≠ 2 by decide, hzk 2 (by decide) (by decide), hdomByte,
      hzByte 3 (by decide) (by decide)]
    rfl
  · simp only [word32LEBytes, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
      hb 3 (by decide),
      ↓reduceIte, show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 3 by decide,
      show (2 : Nat) ≠ 3 by decide, hzk 3 (by decide) (by decide), hdomByte]
    rfl

private theorem bioTailLaneWords_eq_loadU64LE (msg : List UInt8) (ws : List (BitVec 32))
    (dom : UInt8) (hlt : msg.length < 8) (henc : WordsEncodeBytes ws msg) :
    let (a0, a1) := bioTailLaneWords msg.length dom ws
    u64OfWords a0 a1 = loadU64LE (msg ++ [dom]) 0 := by
  rcases henc with ⟨hlen, hbytes⟩
  unfold bioTailLaneWords
  dsimp only
  rw [← loadU64LE_word32_pair]
  by_cases h4 : 4 ≤ msg.length
  · simp only [h4, ↓reduceIte]
    by_cases heq4 : msg.length = 4
    · have hlen1 : ws.length = 1 := by omega
      rcases ws with _ | ⟨w0, _ | _⟩
      all_goals try (simp at hlen1)
      simp only [heq4, beq_self_eq_true, ↓reduceIte, List.getD_cons_zero,
        BitVec.zero_xor, Nat.mod_self, Nat.mul_zero, BitVec.shiftLeft_zero]
      have hm0 : word32LEBytes w0 = msg := by simpa [wordsLEBytes, heq4] using hbytes
      have hdom : word32LEBytes (BitVec.ofNat 32 dom.toNat) = [dom] ++ List.replicate 3 0 := by
        simpa using word32LEBytes_xor_dom 0#32 dom 0 (by decide) rfl
      rw [hm0, hdom, ← List.append_assoc, loadU64LE_append_zeros]
    · have hne4 : (msg.length == 4) = false := by simp [heq4]
      have hlen2 : ws.length = 2 := by omega
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩
      all_goals try (simp at hlen2)
      simp only [hne4, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      have hbytes' : word32LEBytes w0 ++ word32LEBytes w1 =
          msg ++ List.replicate (8 - msg.length) 0 := by
        simpa [wordsLEBytes] using hbytes
      have hmod : msg.length % 4 = msg.length - 4 := by omega
      rw [hmod]
      have hzero1 : (word32LEBytes w1).drop (msg.length - 4) =
          List.replicate (4 - (msg.length - 4)) 0 := by
        have hdrop := congrArg (List.drop msg.length) hbytes'
        rw [List.drop_append, word32LEBytes_length,
          List.drop_eq_nil_of_le (by rw [word32LEBytes_length]; omega), List.nil_append,
          List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append,
          Nat.sub_self, List.drop_zero] at hdrop
        simpa [show 8 - msg.length = 4 - (msg.length - 4) by omega] using hdrop
      rw [word32LEBytes_xor_dom w1 dom (msg.length - 4) (by omega) hzero1]
      have htake : word32LEBytes w0 ++ (word32LEBytes w1).take (msg.length - 4) = msg := by
        have ht := congrArg (List.take msg.length) hbytes'
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
          List.take_append, word32LEBytes_length,
          List.take_of_length_le (by rw [word32LEBytes_length]; omega)] at ht
        exact ht
      rw [← List.append_assoc, ← List.append_assoc, htake, loadU64LE_append_zeros]
  · simp only [h4, ↓reduceIte]
    have hmod : msg.length % 4 = msg.length := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases heq0 : msg.length = 0
    · have hmNil : msg = [] := List.eq_nil_of_length_eq_zero heq0
      subst hmNil
      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte, BitVec.zero_xor,
        Nat.mul_zero, BitVec.shiftLeft_zero, List.nil_append]
      have hdom : word32LEBytes (BitVec.ofNat 32 dom.toNat) = [dom] ++ List.replicate 3 0 := by
        simpa using word32LEBytes_xor_dom 0#32 dom 0 (by decide) rfl
      have hz0 : word32LEBytes 0#32 = List.replicate 4 0 := rfl
      rw [hdom, hz0, loadU64LE_append_zeros, loadU64LE_append_zeros]
    · have hne0 : (msg.length == 0) = false := by simp [heq0]
      have hlen1 : ws.length = 1 := by omega
      rcases ws with _ | ⟨w0, _ | _⟩
      all_goals try (simp at hlen1)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero]
      have hbytes' : word32LEBytes w0 = msg ++ List.replicate (4 - msg.length) 0 := by
        simpa [wordsLEBytes] using hbytes
      have hzero0 : (word32LEBytes w0).drop msg.length = List.replicate (4 - msg.length) 0 := by
        rw [hbytes', List.drop_append_of_le_length (Nat.le_refl _),
          List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append]
      rw [word32LEBytes_xor_dom w0 dom msg.length (by omega) hzero0]
      have htake : (word32LEBytes w0).take msg.length = msg := by
        rw [hbytes', List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have hz0 : word32LEBytes 0#32 = List.replicate 4 0 := rfl
      rw [htake, hz0, loadU64LE_append_zeros, loadU64LE_append_zeros]

private theorem loadU64LE_getLsbD (l : List UInt8) (off b : Nat) (hb : b < 64) :
    (loadU64LE l off).toBitVec.getLsbD b = (l.getD (off + b / 8) 0).toBitVec.getLsbD (b % 8) := by
  unfold loadU64LE
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr8]
  dsimp only [List.foldl_cons, List.foldl_nil]
  have hsh : ∀ (u : UInt8) (j : Nat), j < 8 →
      ((UInt64.ofNat u.toNat <<< UInt64.ofNat (8 * j)).toBitVec).getLsbD b =
        (decide (b / 8 = j) && u.toBitVec.getLsbD (b % 8)) := by
    intro u j hj
    have hm : ((UInt64.ofNat (8 * j)).toBitVec % 64).toNat = 8 * j := by
      have h1 : (UInt64.ofNat (8 * j)).toBitVec = BitVec.ofNat 64 (8 * j) := rfl
      rw [h1, show (64 : BitVec 64) = 64#64 from rfl, BitVec.toNat_umod, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', hm, BitVec.getLsbD_shiftLeft,
      decide_eq_true hb, Bool.true_and]
    have hof : (UInt64.ofNat u.toNat).toBitVec = BitVec.ofNat 64 u.toNat := rfl
    rw [hof, BitVec.getLsbD_ofNat]
    by_cases hbj : b / 8 = j
    · have hbit : u.toNat.testBit (b % 8) = u.toBitVec.getLsbD (b % 8) := rfl
      simp [hbj, show ¬ (b < 8 * j) by omega, show b - 8 * j = b % 8 by omega,
        show b % 8 < 64 by omega, hbit]
    · by_cases hltj : b < 8 * j
      · simp [hbj, hltj]
      · have huLt : u.toNat < 2 ^ (b - 8 * j) :=
          Nat.lt_of_lt_of_le u.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [hbj, hltj, Nat.testBit_lt_two_pow huLt]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or,
    show (0 : UInt64).toBitVec = 0#64 from rfl, BitVec.getLsbD_zero, Bool.false_or,
    hsh _ 0 (by decide), hsh _ 1 (by decide), hsh _ 2 (by decide), hsh _ 3 (by decide),
    hsh _ 4 (by decide), hsh _ 5 (by decide), hsh _ 6 (by decide), hsh _ 7 (by decide)]
  have hdiv : b / 8 = 0 ∨ b / 8 = 1 ∨ b / 8 = 2 ∨ b / 8 = 3 ∨
      b / 8 = 4 ∨ b / 8 = 5 ∨ b / 8 = 6 ∨ b / 8 = 7 := by omega
  rcases hdiv with h | h | h | h | h | h | h | h <;> simp [h]

private theorem loadU64LE_pad_high_bit (bs : List UInt8) (rateLanes : Nat)
    (dom : UInt8) (hdom : dom.toNat < 128) (hrPos : 0 < rateLanes)
    (hlt : bs.length < 8 * rateLanes) :
    let padded := keccakPad (8 * rateLanes) dom bs
    ∀ i < rateLanes,
      loadU64LE padded (8 * i) =
        (if i = bs.length / 8 then loadU64LE ((bs.drop (8 * i)) ++ [dom]) 0
         else if i < bs.length / 8 then loadU64LE bs (8 * i) else 0) ^^^
        (if i = rateLanes - 1 then (0x8000000000000000 : UInt64) else 0) := by
  intro padded i hi
  have hrem : bs.length % (8 * rateLanes) = bs.length := Nat.mod_eq_of_lt hlt
  have hbyte : ∀ k, k < 8 * rateLanes →
      padded.getD k 0 =
        if k < bs.length then bs.getD k 0
        else if k = bs.length ∧ k = 8 * rateLanes - 1 then dom ||| 0x80
        else if k = bs.length then dom
        else if k = 8 * rateLanes - 1 then 0x80
        else 0 := by
    intro k hk
    unfold padded keccakPad
    simp only [hrem]
    by_cases hp1 : 8 * rateLanes - bs.length = 1
    · simp only [hp1, beq_self_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
      by_cases hkb : k < bs.length
      · rw [List.getElem?_append_left hkb]; simp [hkb]
      · have hkeq : k = bs.length := by omega
        have hkEnd : k = 8 * rateLanes - 1 := by omega
        subst hkeq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        simp [hkEnd]
    · have hp1f : (8 * rateLanes - bs.length == 1) = false := by simp [hp1]
      simp only [hp1f, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.append_assoc]
      by_cases hkb : k < bs.length
      · rw [List.getElem?_append_left hkb]; simp [hkb]
      · rw [List.getElem?_append_right (by omega)]
        by_cases hkeq : k = bs.length
        · subst hkeq; simp [show bs.length ≠ 8 * rateLanes - 1 by omega]
        · have hd : k - bs.length = (k - bs.length - 1) + 1 := by omega
          simp only [List.cons_append, List.nil_append]
          rw [hd, List.getElem?_cons_succ]
          by_cases hkEnd : k = 8 * rateLanes - 1
          · subst hkEnd
            rw [List.getElem?_append_right (by simp; omega)]
            have hidx0 : 8 * rateLanes - 1 - bs.length - 1 - (8 * rateLanes - bs.length - 2) = 0 :=
              by
              omega
            simp only [List.length_replicate, hidx0, List.getElem?_cons_zero, Option.getD_some,
              hkb, hkeq, ↓reduceIte, false_and]
          · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
            simp [show k - bs.length - 1 < 8 * rateLanes - bs.length - 2 by omega, hkb, hkeq, hkEnd]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor, loadU64LE_getLsbD padded (8 * i) b hb,
    hbyte (8 * i + b / 8) (by omega)]
  have hbit63 : (0x8000000000000000 : UInt64).toBitVec.getLsbD b = decide (b = 63) := by
    have h1 : (0x8000000000000000 : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 63) := by decide
    rw [h1, BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and, Nat.testBit_two_pow]
    simp [eq_comm]
  have hdom7 : dom.toBitVec.getLsbD 7 = false := Nat.testBit_lt_two_pow hdom
  have h80 : (0x80 : UInt8).toBitVec.getLsbD (b % 8) = decide (b % 8 = 7) := by
    have h8 : b % 8 = 0 ∨ b % 8 = 1 ∨ b % 8 = 2 ∨ b % 8 = 3 ∨
        b % 8 = 4 ∨ b % 8 = 5 ∨ b % 8 = 6 ∨ b % 8 = 7 := by omega
    rcases h8 with h | h | h | h | h | h | h | h <;> simp [h] <;> decide
  have hz64 : (0 : UInt64).toBitVec.getLsbD b = false := by
    change (0#64).getLsbD b = false; exact BitVec.getLsbD_zero
  have hz8 : (0 : UInt8).toBitVec.getLsbD (b % 8) = false := by
    change (0#8).getLsbD (b % 8) = false; exact BitVec.getLsbD_zero
  by_cases hiEq : i = bs.length / 8
  · simp only [hiEq, ↓reduceIte, loadU64LE_getLsbD _ 0 b hb, Nat.zero_add]
    have hdrop : (bs.drop (8 * (bs.length / 8)) ++ [dom]).getD (b / 8) 0 =
        if 8 * (bs.length / 8) + b / 8 < bs.length then bs.getD (8 * (bs.length / 8) + b / 8) 0
        else if 8 * (bs.length / 8) + b / 8 = bs.length then dom else 0 := by
      simp only [List.getD_eq_getElem?_getD]
      by_cases hlt1 : 8 * (bs.length / 8) + b / 8 < bs.length
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop]; simp [hlt1]
      · rw [List.getElem?_append_right (by simp; omega)]
        by_cases heq1 : 8 * (bs.length / 8) + b / 8 = bs.length
        · simp [heq1, show b / 8 - (bs.length - 8 * (bs.length / 8)) = 0 by omega]
        · rw [List.getElem?_eq_none (by simp; omega)]; simp [hlt1, heq1]
    rw [hdrop]
    by_cases hiEnd : bs.length / 8 = rateLanes - 1
    · rw [hiEnd]
      simp only [↓reduceIte, hbit63]
      by_cases hkb : 8 * (rateLanes - 1) + b / 8 < bs.length
      · simp [hkb, show b ≠ 63 by omega]
      · rw [ite_eq_right hkb, ite_eq_right hkb]
        by_cases hkeq : 8 * (rateLanes - 1) + b / 8 = bs.length
        · by_cases hkEnd : 8 * (rateLanes - 1) + b / 8 = 8 * rateLanes - 1
          · rw [ite_eq_left ⟨hkeq, hkEnd⟩, ite_eq_left hkeq, UInt8.toBitVec_or,
              BitVec.getLsbD_or, h80]
            by_cases hb7 : b % 8 = 7
            · have hb63 : b = 63 := by omega
              simp only [hb63, decide_true, Bool.or_true, hdom7, Bool.false_xor]
            · simp only [hb7, decide_false, Bool.or_false, show b ≠ 63 by omega, Bool.xor_false]
          · rw [ite_eq_right (fun h => hkEnd h.2), ite_eq_left hkeq, ite_eq_left hkeq]
            simp only [show b ≠ 63 by omega, decide_false, Bool.xor_false]
        · rw [ite_eq_right (fun h => hkeq h.1), ite_eq_right hkeq, ite_eq_right hkeq]
          by_cases hkEnd : 8 * (rateLanes - 1) + b / 8 = 8 * rateLanes - 1
          · rw [ite_eq_left hkEnd, h80, hz8, Bool.false_xor]
            have hiff : (b % 8 = 7) ↔ (b = 63) := by omega
            simp [hiff]
          · rw [ite_eq_right hkEnd, hz8]
            simp only [show b ≠ 63 by omega, decide_false, Bool.false_xor]
    · simp only [hiEnd, ↓reduceIte, show 8 * (bs.length / 8) + b / 8 ≠ 8 * rateLanes - 1 by omega,
        and_false, hz64, Bool.xor_false]
  · by_cases hiLt : i < bs.length / 8
    · simp only [hiEq, hiLt, ↓reduceIte, show 8 * i + b / 8 < bs.length by omega,
        show i ≠ rateLanes - 1 by omega, loadU64LE_getLsbD bs (8 * i) b hb, hz64, Bool.xor_false]
    · simp only [hiEq, hiLt, show ¬ (8 * i + b / 8 < bs.length) by omega,
        show 8 * i + b / 8 ≠ bs.length by omega, false_and, ↓reduceIte, hz64, Bool.false_xor]
      by_cases hiEnd : i = rateLanes - 1
      · simp only [hiEnd, ↓reduceIte, hbit63]
        by_cases hkEnd : 8 * (rateLanes - 1) + b / 8 = 8 * rateLanes - 1
        · simp only [hkEnd, ↓reduceIte, h80]
          have hiff : (b % 8 = 7) ↔ (b = 63) := by omega
          simp [hiff]
        · simp only [hkEnd, ↓reduceIte, show b ≠ 63 by omega, decide_false, hz8]
      · simp only [hiEnd, ↓reduceIte, show 8 * i + b / 8 ≠ 8 * rateLanes - 1 by omega, hz64, hz8]

private theorem wordsEncodeBytes_drop8 {w0 w1 : BitVec 32} {rest : List (BitVec 32)}
    {m : List UInt8} (h8 : 8 ≤ m.length) (henc : WordsEncodeBytes (w0 :: w1 :: rest) m) :
    u64OfWords w0 w1 = loadU64LE m 0 ∧ WordsEncodeBytes rest (m.drop 8) := by
  have h2 : wordsLEBytes (w0 :: w1 :: rest) =
      (word32LEBytes w0 ++ word32LEBytes w1) ++ wordsLEBytes rest := by
    simp [wordsLEBytes, List.append_assoc]
  have hlen8 : (word32LEBytes w0 ++ word32LEBytes w1).length = 8 := by
    rw [List.length_append, word32LEBytes_length, word32LEBytes_length]
  have hpair : word32LEBytes w0 ++ word32LEBytes w1 = m.take 8 := by
    have h1 := congrArg (List.take 8) henc.2
    rw [h2, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.take_append_of_le_length h8] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · rw [← loadU64LE_word32_pair, hpair]
    have h := loadU64LE_take_append (m.take 8) (m.drop 8) 0 (by simp; omega)
    rw [List.take_append_drop] at h
    exact h.symm
  · have h1 := henc.1
    simp only [List.length_cons, List.length_drop] at h1 ⊢
    omega
  · have h1 := congrArg (List.drop 8) henc.2
    rw [h2, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_append_of_le_length h8] at h1
    have hsub : 4 * (rest.length + 1 + 1) - m.length = 4 * rest.length - (m.length - 8) := by omega
    simpa [hsub] using h1

private theorem bioAbsorbLoop_lastBlock (rateLanes : Nat) (dom : UInt8)
    (hdom : dom.toNat < 128) (hrPos : 0 < rateLanes) (hrLe : rateLanes ≤ 25)
    (lane : Nat) (blkRem : List UInt8) (st : KeccakState) (ws : List (BitVec 32))
    (hstLen : st.length = 25) (hlaneLe : lane ≤ rateLanes)
    (hremLt : blkRem.length < 8 * (rateLanes - lane)) (henc : WordsEncodeBytes ws blkRem) :
    bioAbsorbLoop rateLanes dom lane blkRem.length st ws =
      (List.range 25).map fun i =>
        if lane ≤ i ∧ i < rateLanes then
          let idx := i - lane
          st.getD i 0 ^^^
            ((if idx = blkRem.length / 8 then loadU64LE ((blkRem.drop (8 * idx)) ++ [dom]) 0
              else if idx < blkRem.length / 8 then loadU64LE blkRem (8 * idx) else 0) ^^^
             (if i = rateLanes - 1 then (0x8000000000000000 : UInt64) else 0))
        else st.getD i 0 := by
  rw [bioAbsorbLoop]
  by_cases h8 : 8 ≤ blkRem.length
  · simp only [h8, ↓reduceIte]
    have hwsGe : 2 ≤ ws.length := by have := henc.1; omega
    rcases ws with _ | ⟨w0, _ | ⟨w1, rest⟩⟩
    · simp at hwsGe
    · simp at hwsGe
    · have hlaneLt : lane < rateLanes := by omega
      have hlane1Ne : (lane + 1 == rateLanes) = false := by simp [beq_eq_false_iff_ne]; omega
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero,
        hlane1Ne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hu64, hencRest⟩ := wordsEncodeBytes_drop8 h8 henc
      have hlenDrop : (blkRem.drop 8).length = blkRem.length - 8 := List.length_drop
      rw [← hlenDrop, bioAbsorbLoop_lastBlock rateLanes dom hdom hrPos hrLe (lane + 1)
          (blkRem.drop 8) (xorLane st lane w0 w1) rest
          (by rw [xorLane_length, hstLen]) (by omega) (by omega) hencRest]
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi25 : i < 25 := by simp at hi; exact hi
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem_xorLane st hstLen lane i hi25 w0 w1]
      by_cases hil : i = lane
      · subst hil
        have hnot1 : ¬ (i + 1 ≤ i) := by omega
        have hneE : i ≠ rateLanes - 1 := by omega
        have h0lt : 0 < blkRem.length / 8 := by omega
        have h0ne : 0 ≠ blkRem.length / 8 := by omega
        simp [hnot1, hlaneLt, hneE, h0lt, h0ne, hu64]
      · by_cases hge : lane + 1 ≤ i ∧ i < rateLanes
        · have hge' : lane ≤ i ∧ i < rateLanes := ⟨by omega, hge.2⟩
          have hdiv : (blkRem.length - 8) / 8 = blkRem.length / 8 - 1 := by omega
          have hidx1 : i - (lane + 1) = i - lane - 1 := by omega
          have heqIff : (i - lane - 1 = blkRem.length / 8 - 1) ↔
              (i - lane = blkRem.length / 8) := by omega
          have hltIff : (i - lane - 1 < blkRem.length / 8 - 1) ↔
              (i - lane < blkRem.length / 8) := by omega
          have hdropEq : (blkRem.drop 8).drop (8 * (i - lane - 1)) =
              blkRem.drop (8 * (i - lane)) := by
            rw [List.drop_drop, show 8 + 8 * (i - lane - 1) = 8 * (i - lane) by omega]
          have hloadEq : loadU64LE (blkRem.drop 8) (8 * (i - lane - 1)) =
              loadU64LE blkRem (8 * (i - lane)) := by
            rw [loadU64LE_drop_eq, List.drop_drop,
              show 8 + 8 * (i - lane - 1) = 8 * (i - lane) by omega, ← loadU64LE_drop_eq]
          simp [hil, hge, hge', hlenDrop, hdiv, hidx1, heqIff, hltIff, hdropEq, hloadEq]
        · simp [hil, hge, show ¬ (lane ≤ i ∧ i < rateLanes) by omega]
  · simp only [h8, ↓reduceIte]
    have hlaneLt : lane < rateLanes := by omega
    have hu := bioTailLaneWords_eq_loadU64LE blkRem ws dom (by omega) henc
    rcases htw : bioTailLaneWords blkRem.length dom ws with ⟨a0, a1⟩
    rw [htw] at hu
    dsimp only at hu ⊢
    have hst1Len : (xorLane st lane a0 a1).length = 25 := by rw [xorLane_length, hstLen]
    apply List.ext_getElem (by rw [xorHighPad_length, hst1Len]; simp)
    intro i hi _
    have hi25 : i < 25 := by rw [xorHighPad_length, hst1Len] at hi; exact hi
    have hgetL : (xorHighPad (xorLane st lane a0 a1) rateLanes)[i]'hi =
        (xorHighPad (xorLane st lane a0 a1) rateLanes).getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hgetL, List.getElem_map, List.getElem_range]
    unfold xorHighPad
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set, hst1Len]
    have hdiv0 : blkRem.length / 8 = 0 := by omega
    by_cases hiEnd : i = rateLanes - 1
    · subst hiEnd
      have hlt25 : rateLanes - 1 < 25 := by omega
      simp only [hlt25, ↓reduceIte]
      rw [show (xorLane st lane a0 a1)[rateLanes - 1]?.getD 0 =
          (xorLane st lane a0 a1).getD (rateLanes - 1) 0 from rfl,
        getElem_xorLane st hstLen lane (rateLanes - 1) hlt25 a0 a1]
      have hin : lane ≤ rateLanes - 1 ∧ rateLanes - 1 < rateLanes := ⟨by omega, by omega⟩
      simp only [hin, hdiv0]
      by_cases hle : rateLanes - 1 = lane
      · simp [hle, hu, UInt64.xor_assoc]
      · simp [hle, show rateLanes - 1 - lane ≠ 0 by omega, UInt64.zero_xor]
    · simp only [show rateLanes - 1 ≠ i by omega, ↓reduceIte]
      rw [show (xorLane st lane a0 a1)[i]?.getD 0 = (xorLane st lane a0 a1).getD i 0 from rfl,
        getElem_xorLane st hstLen lane i hi25 a0 a1]
      by_cases hil : i = lane
      · subst hil; simp [hlaneLt, hiEnd, hdiv0, hu]
      · by_cases hin : lane ≤ i ∧ i < rateLanes
        · simp [hil, hin, hiEnd, show i - lane ≠ blkRem.length / 8 by omega,
            show ¬ (i - lane < blkRem.length / 8) by omega]
        · simp [hil, hin]
termination_by blkRem.length
decreasing_by
  simp only [List.length_drop]; omega

private theorem bioAbsorbLoop_fullBlock (rateLanes : Nat) (dom : UInt8)
    (hrPos : 0 < rateLanes) (hrLe : rateLanes ≤ 25)
    (lane : Nat) (msg : List UInt8) (st : KeccakState) (ws : List (BitVec 32))
    (hstLen : st.length = 25) (hlaneLt : lane < rateLanes)
    (hlenGe : 8 * (rateLanes - lane) ≤ msg.length) (henc : WordsEncodeBytes ws msg) :
    bioAbsorbLoop rateLanes dom lane msg.length st ws =
      let blkLen := 8 * (rateLanes - lane)
      let stBlk : KeccakState := (List.range 25).map fun i =>
        if lane ≤ i ∧ i < rateLanes then
          st.getD i 0 ^^^ loadU64LE msg (8 * (i - lane))
        else st.getD i 0
      bioAbsorbLoop rateLanes dom 0 (msg.length - blkLen) (keccakF1600 stBlk)
        (ws.drop (2 * (rateLanes - lane))) := by
  rw [bioAbsorbLoop]
  have h8 : 8 ≤ msg.length := by omega
  simp only [h8, ↓reduceIte]
  have hwsGe : 2 ≤ ws.length := by have := henc.1; omega
  rcases ws with _ | ⟨w0, _ | ⟨w1, rest⟩⟩
  · simp at hwsGe
  · simp at hwsGe
  · simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    obtain ⟨hu64, hencRest⟩ := wordsEncodeBytes_drop8 h8 henc
    by_cases hlast : lane + 1 = rateLanes
    · simp only [hlast, beq_self_eq_true, ↓reduceIte,
        show rateLanes - lane = 1 by omega, Nat.mul_one]
      congr 2
      apply List.ext_getElem (by rw [xorLane_length, hstLen]; simp)
      intro i hi _
      have hi25 : i < 25 := by rw [xorLane_length, hstLen] at hi; exact hi
      have hg : (xorLane st lane w0 w1)[i]'hi = (xorLane st lane w0 w1).getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hg, List.getElem_map, List.getElem_range, getElem_xorLane st hstLen lane i hi25]
      by_cases hil : i = lane
      · subst hil; simp [hlaneLt, hu64]
      · simp [hil, show ¬ (lane ≤ i ∧ i < rateLanes) by omega]
    · have hne : (lane + 1 == rateLanes) = false := by simp [beq_eq_false_iff_ne]; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hlenDrop : (msg.drop 8).length = msg.length - 8 := List.length_drop
      rw [← hlenDrop, bioAbsorbLoop_fullBlock rateLanes dom hrPos hrLe (lane + 1)
          (msg.drop 8) (xorLane st lane w0 w1) rest
          (by rw [xorLane_length, hstLen]) (by omega) (by omega) hencRest]
      dsimp only
      have hsub1 : (msg.drop 8).length - 8 * (rateLanes - (lane + 1)) =
          msg.length - 8 * (rateLanes - lane) := by omega
      have hdropW : rest.drop (2 * (rateLanes - (lane + 1))) =
          (w0 :: w1 :: rest).drop (2 * (rateLanes - lane)) := by
        rw [show 2 * (rateLanes - lane) = 2 * (rateLanes - (lane + 1)) + 2 by omega]
        simp [List.drop_succ_cons]
      rw [hsub1, hdropW]
      congr 2
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi25 : i < 25 := by simp at hi; exact hi
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem_xorLane st hstLen lane i hi25 w0 w1]
      by_cases hil : i = lane
      · subst hil; simp [show ¬ (i + 1 ≤ i) by omega, hlaneLt, hu64]
      · by_cases hge : lane + 1 ≤ i ∧ i < rateLanes
        · have hge' : lane ≤ i ∧ i < rateLanes := ⟨by omega, hge.2⟩
          have hld : loadU64LE (msg.drop 8) (8 * (i - (lane + 1))) =
              loadU64LE msg (8 * (i - lane)) := by
            rw [loadU64LE_drop_eq, List.drop_drop,
              show 8 + 8 * (i - (lane + 1)) = 8 * (i - lane) by omega, ← loadU64LE_drop_eq]
          simp [hil, hge, hge', hld]
        · simp [hil, hge, show ¬ (lane ≤ i ∧ i < rateLanes) by omega]
termination_by rateLanes - lane
decreasing_by omega

private theorem keccakF1600_bioAbsorbLoop_eq (rateLanes : Nat) (dom : UInt8)
    (hdom : dom.toNat < 128) (hrPos : 0 < rateLanes) (hrLe : rateLanes ≤ 25)
    (m : List UInt8) (st : KeccakState) (w : List (BitVec 32))
    (hstLen : st.length = 25) (hw : WordsEncodeBytes w m) :
    let rate := 8 * rateLanes
    let padded := keccakPad rate dom m
    keccakF1600 (bioAbsorbLoop rateLanes dom 0 m.length st w) =
      keccakAbsorbAux rate (padded.length / rate) st padded := by
  dsimp only
  have hmodLt : m.length % (8 * rateLanes) < 8 * rateLanes := Nat.mod_lt m.length (by omega)
  have hpadLen : (keccakPad (8 * rateLanes) dom m).length =
      m.length + (8 * rateLanes - m.length % (8 * rateLanes)) := by
    unfold keccakPad
    dsimp only
    by_cases h1 : 8 * rateLanes - m.length % (8 * rateLanes) = 1
    · simp [h1]
    · have hf : (8 * rateLanes - m.length % (8 * rateLanes) == 1) = false := by simp [h1]
      simp [hf]; omega
  by_cases hfull : 8 * rateLanes ≤ m.length
  · rw [bioAbsorbLoop_fullBlock rateLanes dom hrPos hrLe 0 m st w hstLen hrPos
        (by simpa using hfull) hw]
    dsimp only
    have hstBlk : ((List.range 25).map fun i =>
        if 0 ≤ i ∧ i < rateLanes then st.getD i 0 ^^^ loadU64LE m (8 * (i - 0))
        else st.getD i 0) =
        xorRateBlock st ((keccakPad (8 * rateLanes) dom m).take (8 * rateLanes)) (8 * rateLanes) :=
          by
      unfold xorRateBlock
      rw [show 8 * rateLanes / 8 = rateLanes by omega]
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map, List.getElem_range, Nat.zero_le, true_and, Nat.sub_zero]
      by_cases hil : i < rateLanes
      · simp only [hil, ↓reduceIte]
        congr 1
        have htakePad : (keccakPad (8 * rateLanes) dom m).take (8 * rateLanes) =
            m.take (8 * rateLanes) := by
          unfold keccakPad; dsimp only
          split <;> simp [List.take_append_of_le_length hfull, List.append_assoc]
        rw [htakePad]
        have h := loadU64LE_take_append (m.take (8 * rateLanes)) (m.drop (8 * rateLanes)) (8 * i)
          (by simp; omega)
        rw [List.take_append_drop] at h
        exact h
      · simp [hil]
    rw [hstBlk]
    have hdropPad : (keccakPad (8 * rateLanes) dom m).drop (8 * rateLanes) =
        keccakPad (8 * rateLanes) dom (m.drop (8 * rateLanes)) := by
      unfold keccakPad; dsimp only
      have hmodEq : (m.drop (8 * rateLanes)).length % (8 * rateLanes) =
          m.length % (8 * rateLanes) := by
        rw [List.length_drop, ← Nat.mod_eq_sub_mod hfull]
      rw [hmodEq]
      split <;> simp [List.drop_append_of_le_length hfull, List.append_assoc]
    have hdropW : WordsEncodeBytes (w.drop (2 * rateLanes)) (m.drop (8 * rateLanes)) := by
      refine ⟨by have := hw.1; simp at this ⊢; omega, ?_⟩
      have h1 := congrArg (List.drop (8 * rateLanes)) hw.2
      have hsplitW : wordsLEBytes w = wordsLEBytes (w.take (2 * rateLanes)) ++
          wordsLEBytes (w.drop (2 * rateLanes)) := by
        rw [← wordsLEBytes_append, List.take_append_drop]
      have htwLen : (wordsLEBytes (w.take (2 * rateLanes))).length = 8 * rateLanes := by
        rw [wordsLEBytes_length, List.length_take_of_le (by have := hw.1; omega)]; omega
      rw [hsplitW, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_append_of_le_length hfull] at h1
      have hsub : 4 * w.length - m.length =
          4 * (w.drop (2 * rateLanes)).length - (m.drop (8 * rateLanes)).length := by
        have := hw.1; simp; omega
      simpa [hsub] using h1
    have hblocks : (keccakPad (8 * rateLanes) dom m).length / (8 * rateLanes) =
        (keccakPad (8 * rateLanes) dom (m.drop (8 * rateLanes))).length / (8 * rateLanes) + 1 := by
      rw [← hdropPad, List.length_drop, hpadLen]
      have := Nat.div_eq_sub_div (by omega : 0 < 8 * rateLanes)
        (by omega : 8 * rateLanes ≤ m.length + (8 * rateLanes - m.length % (8 * rateLanes)))
      omega
    have hnotEmp : (keccakPad (8 * rateLanes) dom m).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      have hpos : 0 < (keccakPad (8 * rateLanes) dom m).length := by rw [hpadLen]; omega
      exact ⟨(keccakPad (8 * rateLanes) dom m)[0]'hpos, List.getElem_mem hpos⟩
    rw [hblocks, keccakAbsorbAux]
    simp only [hnotEmp, Bool.false_eq_true, ↓reduceIte, hdropPad]
    have hlenD : (m.drop (8 * rateLanes)).length = m.length - 8 * rateLanes := List.length_drop
    rw [Nat.sub_zero, ← hlenD]
    exact keccakF1600_bioAbsorbLoop_eq rateLanes dom hdom hrPos hrLe (m.drop (8 * rateLanes))
      (keccakF1600 (xorRateBlock st
        ((keccakPad (8 * rateLanes) dom m).take (8 * rateLanes)) (8 * rateLanes)))
      (w.drop (2 * rateLanes)) (keccakF1600_len _) hdropW
  · have hlt : m.length < 8 * rateLanes := by omega
    have hpadLenEq : (keccakPad (8 * rateLanes) dom m).length = 8 * rateLanes := by
      rw [hpadLen, Nat.mod_eq_of_lt hlt]; omega
    have hdiv1 : (keccakPad (8 * rateLanes) dom m).length / (8 * rateLanes) = 1 := by
      rw [hpadLenEq]; exact Nat.div_self (by omega)
    have hnotEmp : (keccakPad (8 * rateLanes) dom m).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      have hpos : 0 < (keccakPad (8 * rateLanes) dom m).length := by rw [hpadLenEq]; omega
      exact ⟨(keccakPad (8 * rateLanes) dom m)[0]'hpos, List.getElem_mem hpos⟩
    have htakeAll : (keccakPad (8 * rateLanes) dom m).take (8 * rateLanes) =
        keccakPad (8 * rateLanes) dom m := List.take_of_length_le (by omega)
    rw [hdiv1, keccakAbsorbAux]
    simp only [hnotEmp, Bool.false_eq_true, ↓reduceIte, htakeAll]
    rw [keccakAbsorbAux]
    congr 1
    rw [bioAbsorbLoop_lastBlock rateLanes dom hdom hrPos hrLe 0 m st w hstLen
        (Nat.zero_le _) (by simpa using hlt) hw]
    unfold xorRateBlock
    rw [show 8 * rateLanes / 8 = rateLanes by omega]
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range, Nat.zero_le, true_and, Nat.sub_zero]
    by_cases hil : i < rateLanes
    · simp only [hil, ↓reduceIte]
      congr 1
      exact (loadU64LE_pad_high_bit m rateLanes dom hdom hrPos hlt i hil).symm
    · simp [hil]
termination_by m.length
decreasing_by
  simp only [List.length_drop]; omega

/-- **Main Absorb Equivalence (`keccakF1600_bioAbsorbPad_eq`):**
Applying `keccakF1600` to `bioAbsorbPad rateLanes dom msg.length ws` equals
`BoringSsl.Ref.MlKem768.keccakAbsorbAux (8 * rateLanes) (padded.length / (8 * rateLanes))
keccakZeroState padded`. -/
theorem keccakF1600_bioAbsorbPad_eq (rateLanes : Nat) (dom : UInt8)
    (hdom : dom.toNat < 128) (hrPos : 0 < rateLanes) (hrLe : rateLanes ≤ 25)
    (msg : List UInt8) (ws : List (BitVec 32)) (henc : WordsEncodeBytes ws msg) :
    let rate := 8 * rateLanes
    let padded := keccakPad rate dom msg
    keccakF1600 (bioAbsorbPad rateLanes dom msg.length ws) =
      keccakAbsorbAux rate (padded.length / rate) keccakZeroState padded :=
  keccakF1600_bioAbsorbLoop_eq rateLanes dom hdom hrPos hrLe msg keccakZeroState ws
    keccakZeroState_len henc

/-! ## 3. Exact Squeeze & Full `keccakSponge` Equivalence -/

private theorem flatten_storeU64LE_length (st : KeccakState) (xs : List Nat) :
    ((xs.map fun i => storeU64LE (st.getD i 0)).flatten).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, ih]
    have hs : (storeU64LE (st.getD a 0)).length = 8 := by simp [storeU64LE]
    omega

private theorem range_split (k n : Nat) (hk : k ≤ n) :
    List.range n = List.range k ++ (List.range n).drop k := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  have hin : i < n := by simp at hi; exact hi
  rw [List.getElem_range]
  by_cases hik : i < k
  · rw [List.getElem_append_left (by simp; exact hik), List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_range]
    simp only [List.length_range]
    omega

private theorem keccakSqueezeAux_eq_append (rateLanes : Nat) (hrPos : 0 < rateLanes)
    (remWords : Nat) (st : KeccakState) (hev : remWords % 2 = 0) :
    wordsLEBytes (bioSqueezeLoop rateLanes remWords st) =
      (keccakSqueezeAux (8 * rateLanes)
        ((4 * remWords + 8 * rateLanes - 1) / (8 * rateLanes)) (keccakF1600 st)).take
        (4 * remWords) := by
  match remWords with
  | 0 => simp [bioSqueezeLoop, wordsLEBytes]
  | m + 1 =>
    rw [bioSqueezeLoop]
    have hne : rateLanes ≠ 0 := by omega
    simp only [hne, ↓reduceDIte, wordsLEBytes_append, wordsLEBytes_laneWords]
    let cnt := min rateLanes ((m + 2) / 2)
    have hcntPos : 1 ≤ cnt := by dsimp only [cnt]; omega
    have hle : 2 * cnt ≤ m + 1 := by dsimp only [cnt]; omega
    have hblkSplit : (4 * (m + 1) + 8 * rateLanes - 1) / (8 * rateLanes) =
        (4 * (m + 1 - 2 * cnt) + 8 * rateLanes - 1) / (8 * rateLanes) + 1 := by
      by_cases hlast : m + 1 ≤ 2 * rateLanes
      · have hcntEq : cnt = (m + 1) / 2 := by dsimp only [cnt]; omega
        have hrem0 : m + 1 - 2 * cnt = 0 := by omega
        rw [hrem0]
        have h0 : (4 * 0 + 8 * rateLanes - 1) / (8 * rateLanes) = 0 :=
          Nat.div_eq_of_lt (by omega)
        have h1 : (4 * (m + 1) + 8 * rateLanes - 1) / (8 * rateLanes) = 1 := by
          have hsub := Nat.div_eq_sub_div (by omega : 0 < 8 * rateLanes)
            (by omega : 8 * rateLanes ≤ 4 * (m + 1) + 8 * rateLanes - 1)
          have hlt := Nat.div_eq_of_lt
            (by omega : 4 * (m + 1) + 8 * rateLanes - 1 - 8 * rateLanes < 8 * rateLanes)
          omega
        rw [h0, h1]
      · have hcntEq : cnt = rateLanes := by dsimp only [cnt]; omega
        have hsub : 4 * (m + 1 - 2 * cnt) + 8 * rateLanes - 1 =
            (4 * (m + 1) + 8 * rateLanes - 1) - 8 * rateLanes := by omega
        rw [hsub]
        have := Nat.div_eq_sub_div (by omega : 0 < 8 * rateLanes)
          (by omega : 8 * rateLanes ≤ 4 * (m + 1) + 8 * rateLanes - 1)
        omega
    rw [hblkSplit, keccakSqueezeAux]
    dsimp only
    rw [show 8 * rateLanes / 8 = rateLanes by omega]
    have hblkLen : (((List.range rateLanes).map fun i =>
        storeU64LE ((keccakF1600 st).getD i 0)).flatten).length = 8 * rateLanes := by
      rw [flatten_storeU64LE_length, List.length_range]
    have htakePrefix : ∀ k ≤ rateLanes,
        (((List.range rateLanes).map fun i =>
            storeU64LE ((keccakF1600 st).getD i 0)).flatten).take (8 * k) =
          ((List.range k).map fun i =>
            storeU64LE ((keccakF1600 st).getD i 0)).flatten := by
      intro k hk
      have hsp := congrArg (fun rs => (rs.map fun i =>
          storeU64LE ((keccakF1600 st).getD i 0)).flatten) (range_split k rateLanes hk)
      rw [hsp, List.map_append, List.flatten_append]
      have hl1 : (((List.range k).map fun i =>
          storeU64LE ((keccakF1600 st).getD i 0)).flatten).length = 8 * k := by
        rw [flatten_storeU64LE_length, List.length_range]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    by_cases hlast : m + 1 ≤ 2 * rateLanes
    · have hcntEq : cnt = (m + 1) / 2 := by dsimp only [cnt]; omega
      have hrem0 : m + 1 - 2 * cnt = 0 := by omega
      have h4eq : 4 * (m + 1) = 8 * cnt := by omega
      change (((List.range cnt).map fun k =>
        storeU64LE ((keccakF1600 st).getD (0 + k) 0)).flatten) ++
          wordsLEBytes (bioSqueezeLoop rateLanes (m + 1 - 2 * cnt) (keccakF1600 st)) = _
      rw [hrem0, bioSqueezeLoop, wordsLEBytes, List.map_nil, List.flatten_nil, List.append_nil,
        List.take_append_of_le_length (by omega), h4eq, htakePrefix cnt (by omega)]
      simp
    · have hcntEq : cnt = rateLanes := by dsimp only [cnt]; omega
      have hev' : (m + 1 - 2 * cnt) % 2 = 0 := by omega
      change (((List.range cnt).map fun k =>
        storeU64LE ((keccakF1600 st).getD (0 + k) 0)).flatten) ++
          wordsLEBytes (bioSqueezeLoop rateLanes (m + 1 - 2 * cnt) (keccakF1600 st)) = _
      have htake1 : (((List.range rateLanes).map fun i =>
          storeU64LE ((keccakF1600 st).getD i 0)).flatten).take (4 * (m + 1)) =
          ((List.range rateLanes).map fun i => storeU64LE ((keccakF1600 st).getD i 0)).flatten :=
        List.take_of_length_le (by rw [hblkLen]; omega)
      rw [keccakSqueezeAux_eq_append rateLanes hrPos (m + 1 - 2 * cnt) (keccakF1600 st) hev',
        List.take_append, hblkLen, htake1]
      simp [hcntEq, show 4 * (m + 1) - 8 * rateLanes = 4 * (m + 1 - 2 * rateLanes) by omega]
termination_by remWords
decreasing_by
  have : 1 ≤ min rateLanes ((m + 2) / 2) := by omega
  omega

/-- **Master FIPS 202 Sponge Equivalence (`wordsLEBytes_bioSponge_eq`):**
For ANY `rateLanes ∈ {9, 17, 21}`, `dom ∈ {0x06, 0x1f}`, even `outWords`, and byte message
`msg` encoded as 32-bit LE words `ws`, `bioSqueezeLoop` after `bioAbsorbPad` equals
`BoringSsl.Ref.MlKem768.keccakSponge (8 * rateLanes) dom (4 * outWords) msg`. -/
theorem wordsLEBytes_bioSponge_eq (rateLanes : Nat) (dom : UInt8)
    (hdom : dom.toNat < 128) (hrPos : 0 < rateLanes) (hrLe : rateLanes ≤ 25)
    (outWords : Nat) (hev : outWords % 2 = 0)
    (msg : List UInt8) (ws : List (BitVec 32)) (henc : WordsEncodeBytes ws msg) :
    wordsLEBytes (bioSqueezeLoop rateLanes outWords (bioAbsorbPad rateLanes dom msg.length ws)) =
      keccakSponge (8 * rateLanes) dom (4 * outWords) msg := by
  rw [keccakSqueezeAux_eq_append rateLanes hrPos outWords _ hev,
    keccakF1600_bioAbsorbPad_eq rateLanes dom hdom hrPos hrLe msg ws henc]
  rfl

/-! ## 4. Specializations: `H`, `G`, `SHAKE256`, `J`, Cached-Seed `PRF_η2`, `SampleNTT`,
  `H`-then-`G` -/

theorem bioSponge_sha3_256 (msg : List UInt8) (ws : List (BitVec 32))
    (henc : WordsEncodeBytes ws msg) :
    wordsLEBytes (bioSqueezeLoop 17 8 (bioAbsorbPad 17 0x06 msg.length ws)) = sha3_256 msg :=
  wordsLEBytes_bioSponge_eq 17 0x06 (by decide) (by decide) (by decide) 8 rfl msg ws henc

theorem bioSponge_sha3_512 (msg : List UInt8) (ws : List (BitVec 32))
    (henc : WordsEncodeBytes ws msg) :
    wordsLEBytes (bioSqueezeLoop 9 16 (bioAbsorbPad 9 0x06 msg.length ws)) = sha3_512 msg :=
  wordsLEBytes_bioSponge_eq 9 0x06 (by decide) (by decide) (by decide) 16 rfl msg ws henc

theorem bioSponge_shake256 (outWords : Nat) (hev : outWords % 2 = 0)
    (msg : List UInt8) (ws : List (BitVec 32)) (henc : WordsEncodeBytes ws msg) :
    wordsLEBytes (bioSqueezeLoop 17 outWords (bioAbsorbPad 17 0x1f msg.length ws)) =
      shake256 (4 * outWords) msg :=
  wordsLEBytes_bioSponge_eq 17 0x1f (by decide) (by decide) (by decide) outWords hev msg ws henc

theorem bioSponge_kdfJ (msg : List UInt8) (ws : List (BitVec 32))
    (henc : WordsEncodeBytes ws msg) :
    wordsLEBytes (bioSqueezeLoop 17 8 (bioAbsorbPad 17 0x1f msg.length ws)) = kdfJ msg :=
  bioSponge_shake256 8 rfl msg ws henc

/-- Exact unpermuted post-absorb-pad state constructed by `.Lprf_abs` from 8-word cached seed
`seedWords` (`K_SEED_BUF`) and 8-bit `nonce`. -/
def bioPrfCachedState (seedWords : List (BitVec 32)) (nonce : UInt8) : KeccakState :=
  let s0 := xorLane keccakZeroState 0 (seedWords.getD 0 0#32) (seedWords.getD 1 0#32)
  let s1 := xorLane s0 1 (seedWords.getD 2 0#32) (seedWords.getD 3 0#32)
  let s2 := xorLane s1 2 (seedWords.getD 4 0#32) (seedWords.getD 5 0#32)
  let s3 := xorLane s2 3 (seedWords.getD 6 0#32) (seedWords.getD 7 0#32)
  let s4 := xorLane s3 4 (BitVec.ofNat 32 nonce.toNat ||| 0x1f00#32) 0#32
  xorHighPad s4 17

/-- **Cached-Seed PRF Equivalence (`bioPrfCachedState_eq_absorbPad`):**
`.Lprf_abs` reading `K_SEED_BUF` (8 words) + `nonce` equals `bioAbsorbPad 17 0x1f 33
(seedWords ++ [BitVec.ofNat 32 nonce.toNat])`. -/
theorem bioPrfCachedState_eq_absorbPad (seedWords : List (BitVec 32)) (hlen : seedWords.length = 8)
    (nonce : UInt8) :
    bioPrfCachedState seedWords nonce =
      bioAbsorbPad 17 0x1f 33 (seedWords ++ [BitVec.ofNat 32 nonce.toNat]) := by
  rcases seedWords with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    tl⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen)
  cases tl with
  | cons _ _ => simp at hlen
  | nil =>
    have hxor : BitVec.ofNat 32 nonce.toNat ||| 0x1f00#32 =
        BitVec.ofNat 32 nonce.toNat ^^^ (BitVec.ofNat 32 (0x1f : UInt8).toNat <<< 8) := by
      have h1f : BitVec.ofNat 32 (0x1f : UInt8).toNat <<< 8 = 0x1f00#32 := by decide
      rw [h1f]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hj,
        decide_true, Bool.true_and]
      by_cases h8 : j < 8
      · have hzero : Nat.testBit 7936 j = false := by
          have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hzero]; simp
      · have hlt : nonce.toNat < 2 ^ j :=
          Nat.lt_of_lt_of_le nonce.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt]; simp
    unfold bioPrfCachedState bioAbsorbPad
    rw [bioAbsorbLoop]
    simp only [show 8 ≤ 33 by decide, ↓reduceIte, List.cons_append, List.getD_cons_zero,
      List.getD_cons_succ, List.drop_succ_cons, List.drop_zero,
      show (0 + 1 == 17) = false by decide, Bool.false_eq_true]
    rw [bioAbsorbLoop]
    simp only [show 8 ≤ 25 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
      List.drop_succ_cons, List.drop_zero, show (1 + 1 == 17) = false by decide, Bool.false_eq_true]
    rw [bioAbsorbLoop]
    simp only [show 8 ≤ 17 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
      List.drop_succ_cons, List.drop_zero, show (2 + 1 == 17) = false by decide, Bool.false_eq_true]
    rw [bioAbsorbLoop]
    simp only [show 8 ≤ 9 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
      List.drop_succ_cons, List.drop_zero, show (3 + 1 == 17) = false by decide, Bool.false_eq_true]
    rw [bioAbsorbLoop]
    simp only [show ¬ (8 ≤ 1) by decide, ↓reduceIte, bioTailLaneWords, show ¬ (4 ≤ 1) by decide,
      show (1 == 0) = false by decide, Bool.false_eq_true]
    simp [hxor]

theorem bioPrfCached_eq_prfEta2 (seedWords : List (BitVec 32)) (hlen : seedWords.length = 8)
    (nonce : UInt8) :
    wordsLEBytes (bioSqueezeLoop 17 32 (bioPrfCachedState seedWords nonce)) =
      prfEta2 (wordsLEBytes seedWords) nonce := by
  rw [bioPrfCachedState_eq_absorbPad seedWords hlen nonce]
  have henc : WordsEncodeBytes (seedWords ++ [BitVec.ofNat 32 nonce.toNat])
      (wordsLEBytes seedWords ++ [nonce]) := by
    have h1 : WordsEncodeBytes [BitVec.ofNat 32 nonce.toNat] [nonce] := by
      refine ⟨by simp, ?_⟩
      simpa [wordsLEBytes] using word32LEBytes_xor_dom 0#32 nonce 0 (by decide) rfl
    exact wordsEncodeBytes_append_full h1
  have hlen33 : (wordsLEBytes seedWords ++ [nonce]).length = 33 := by
    simp [wordsLEBytes_length, hlen]
  rw [← hlen33]
  exact bioSponge_shake256 32 rfl _ _ henc

/-- **SampleNTT Bridge (`sampleNTTScan_bioAbsorbPad_eq`):**
`bioAbsorbPad 21 0x1f (rho ++ [b0, b1]).length ws` feeds `sampNtt_ct` the exact same SHAKE128
stream as `BoringSsl.Ref.MlKem768.sampleNTT rho b0 b1 maxBlocks`. -/
theorem sampleNTTScan_bioAbsorbPad_eq (rho : List UInt8) (b0 b1 : UInt8)
    (ws : List (BitVec 32)) (maxBlocks : Nat)
    (henc : WordsEncodeBytes ws (rho ++ [b0, b1])) :
    sampleNTTScan (keccakSqueezeAux 168 maxBlocks
      (keccakF1600 (bioAbsorbPad 21 0x1f (rho ++ [b0, b1]).length ws))) [] =
    sampleNTT rho b0 b1 maxBlocks := by
  unfold sampleNTT shake128 keccakSponge
  have hlen : (keccakSqueezeAux 168 maxBlocks
      (keccakAbsorbAux 168 ((keccakPad 168 0x1f (rho ++ [b0, b1])).length / 168)
        keccakZeroState (keccakPad 168 0x1f (rho ++ [b0, b1])))).length = maxBlocks * 168 := by
    have go : ∀ (n : Nat) (s : KeccakState), (keccakSqueezeAux 168 n s).length = n * 168 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro s
        simp only [keccakSqueezeAux, List.length_append, ih, flatten_storeU64LE_length,
          List.length_range]
        omega
    exact go maxBlocks _
  have hblks : (maxBlocks * 168 + 168 - 1) / 168 = maxBlocks := by
    cases maxBlocks with
    | zero => decide
    | succ k => omega
  rw [hblks, List.take_of_length_le (by omega),
    keccakF1600_bioAbsorbPad_eq 21 0x1f (by decide) (by decide) (by decide)
      (rho ++ [b0, b1]) ws henc]

/-- Exact 8-lane `G(m || H(ek))` absorb-pad state constructed by `.Lhg_abs` on Core 0. -/
def bioHgAbsorbState (mhWords : List (BitVec 32)) : KeccakState :=
  let s := (List.range 8).foldl
    (fun st k => xorLane st k (mhWords.getD (2 * k) 0#32) (mhWords.getD (2 * k + 1) 0#32))
    keccakZeroState
  xorHighPad (xorLane s 8 6#32 0#32) 9

/-- **Fused `H`-then-`G` Equivalence (`bioHg_eq_sha3_512`):**
`.Lh_then_g_sqz` on `mWords` (8 words) and `ekWords` computes exact `H(ek) = sha3_256 ek` and
`G(m || H(ek)) = sha3_512 (wordsLEBytes mWords ++ sha3_256 ek)`. -/
theorem bioHg_eq_sha3_512 (mWords : List (BitVec 32)) (hmLen : mWords.length = 8)
    (ek : List UInt8) (ekWords : List (BitVec 32)) (henc : WordsEncodeBytes ekWords ek) :
    let hWords := laneWords (keccakF1600 (bioAbsorbPad 17 0x06 ek.length ekWords)) 0 4
    let gWords := laneWords (keccakF1600 (bioHgAbsorbState (mWords ++ hWords))) 0 8
    wordsLEBytes hWords = sha3_256 ek ∧
    wordsLEBytes gWords = sha3_512 (wordsLEBytes mWords ++ sha3_256 ek) := by
  have hhEq : laneWords (keccakF1600 (bioAbsorbPad 17 0x06 ek.length ekWords)) 0 4 =
      bioSqueezeLoop 17 8 (bioAbsorbPad 17 0x06 ek.length ekWords) := by
    rw [bioSqueezeLoop]
    simp only [show (17 : Nat) ≠ 0 by decide, ↓reduceDIte,
      show min 17 ((7 + 2) / 2) = 4 by decide, show 7 + 1 - 2 * 4 = 0 by decide,
      bioSqueezeLoop, List.append_nil]
  have hhBytes : wordsLEBytes
      (laneWords (keccakF1600 (bioAbsorbPad 17 0x06 ek.length ekWords)) 0 4) =
      sha3_256 ek := by
    rw [hhEq]
    exact bioSponge_sha3_256 ek ekWords henc
  refine ⟨hhBytes, ?_⟩
  let hWords := laneWords (keccakF1600 (bioAbsorbPad 17 0x06 ek.length ekWords)) 0 4
  have hhLen : hWords.length = 8 := by simp [hWords, laneWords_length]
  have hmhLen : (mWords ++ hWords).length = 16 := by simp [hmLen, hhLen]
  have hmhBytesLen : (wordsLEBytes (mWords ++ hWords)).length = 64 := by
    rw [wordsLEBytes_length, hmhLen]
  have hstEq : bioHgAbsorbState (mWords ++ hWords) =
      bioAbsorbPad 9 0x06 64 (mWords ++ hWords) := by
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    unfold bioHgAbsorbState bioAbsorbPad
    rw [hr8]
    simp only [List.foldl_cons, List.foldl_nil]
    rcases hmhs : mWords ++ hWords with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
      _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14,
      _ | ⟨w15, tl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (rw [hmhs] at hmhLen; simp at hmhLen)
    cases tl with
    | cons _ _ => cases hmhLen
    | nil =>
      rw [bioAbsorbLoop]
      simp only [show 8 ≤ 64 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, show (0 + 1 == 9) = false by decide,
          Bool.false_eq_true]
      rw [bioAbsorbLoop]
      simp only [show 8 ≤ 56 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, show (1 + 1 == 9) = false by decide,
          Bool.false_eq_true]
      rw [bioAbsorbLoop]
      simp only [show 8 ≤ 48 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, show (2 + 1 == 9) = false by decide,
          Bool.false_eq_true]
      rw [bioAbsorbLoop]
      simp only [show 8 ≤ 40 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, show (3 + 1 == 9) = false by decide,
          Bool.false_eq_true]
      rw [bioAbsorbLoop]
      simp only [show 8 ≤ 32 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, show (4 + 1 == 9) = false by decide,
          Bool.false_eq_true]
      rw [bioAbsorbLoop]
      simp only [show 8 ≤ 24 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, show (5 + 1 == 9) = false by decide,
          Bool.false_eq_true]
      rw [bioAbsorbLoop]
      simp only [show 8 ≤ 16 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, show (6 + 1 == 9) = false by decide,
          Bool.false_eq_true]
      rw [bioAbsorbLoop]
      simp only [show 8 ≤ 8 by decide, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, show (7 + 1 == 9) = false by decide,
          Bool.false_eq_true]
      rw [bioAbsorbLoop]
      simp [bioTailLaneWords]
  have hgEq : laneWords (keccakF1600 (bioHgAbsorbState (mWords ++ hWords))) 0 8 =
      bioSqueezeLoop 9 16 (bioAbsorbPad 9 0x06 64 (mWords ++ hWords)) := by
    rw [hstEq, bioSqueezeLoop]
    simp only [show (9 : Nat) ≠ 0 by decide, ↓reduceDIte,
      show min 9 ((15 + 2) / 2) = 8 by decide, show 15 + 1 - 2 * 8 = 0 by decide,
      bioSqueezeLoop, List.append_nil]
  rw [hgEq, ← hmhBytesLen, bioSponge_sha3_512 _ (mWords ++ hWords) wordsEncodeBytes_of_exact,
    wordsLEBytes_append, hhBytes]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
