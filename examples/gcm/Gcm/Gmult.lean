import Gcm.Spec
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser

open Kraken (WellFormedLayout)
open Kraken.X64.Parser
open Polynomial

namespace Gcm

attribute [local kstep]
  AvxOperation.interp AvxRegOrMem.interp AvxShiftCount.interp
  MachineData.setAvx MachineData.setAvxLegacy MachineData.setAvxReg MachineData.setAvxLegacyReg
  RegZmms.get RegZmms.get512 RegZmms.set RegZmms.setLegacy RegZmms.set512
  AvxReg.base AvxWidth.bits

private theorem ofNat_replaceLow_toNat {n m : Nat} (x : BitVec m) (v : BitVec n) (h : n ≤ m) :
    BitVec.ofNat n (x.replaceLow v).toNat = v := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, BitVec.replaceLow,
    BitVec.testBit_toNat, BitVec.getLsbD_setWidth, show i < m by omega, BitVec.append_eq,
    BitVec.getLsbD_append, ↓reduceIte]

@[local ksimp]
private theorem ofNat_replaceLow_512 (x : BitVec 512) (v : BitVec 128) :
    BitVec.ofNat 128 (BitVec.replaceLow x v).toNat = v :=
  ofNat_replaceLow_toNat x v (by omega)

@[local ksimp]
private theorem ofNat_replaceLow_zmm (x : ZmmValue) (v : BitVec 128) :
    BitVec.ofNat 128 (BitVec.replaceLow x v).toNat = v :=
  ofNat_replaceLow_toNat x v (by omega)

/-! ### Exact BoringSSL `gcm_gmult_clmul` computational core (gen/bcm/ghash-x86_64-linux.S:182-220) -/

def gcmGmultClmulCore : Program := ⸨prog|
  pshufb %xmm5, %xmm0
  movdqa %xmm0, %xmm1
  pshufd $78, %xmm0, %xmm3
  pxor %xmm0, %xmm3
  pclmulqdq $0x00, %xmm2, %xmm0
  pclmulqdq $0x11, %xmm2, %xmm1
  pclmulqdq $0x00, %xmm4, %xmm3
  pxor %xmm0, %xmm3
  pxor %xmm1, %xmm3
  movdqa %xmm3, %xmm4
  psrldq $8, %xmm3
  pslldq $8, %xmm4
  pxor %xmm3, %xmm1
  pxor %xmm4, %xmm0
  movdqa %xmm0, %xmm4
  movdqa %xmm0, %xmm3
  psllq $5, %xmm0
  pxor %xmm0, %xmm3
  psllq $1, %xmm0
  pxor %xmm3, %xmm0
  psllq $57, %xmm0
  movdqa %xmm0, %xmm3
  pslldq $8, %xmm0
  psrldq $8, %xmm3
  pxor %xmm4, %xmm0
  pxor %xmm3, %xmm1
  movdqa %xmm0, %xmm4
  psrlq $1, %xmm0
  pxor %xmm4, %xmm1
  pxor %xmm0, %xmm4
  psrlq $5, %xmm0
  pxor %xmm4, %xmm0
  psrlq $1, %xmm0
  pxor %xmm1, %xmm0
  pshufb %xmm5, %xmm0⸩

/-! ### Bitvector / SIMD helper lemmas -/

private theorem clmulQwords_128 (a b : BitVec 128) (imm : BitVec 8) :
    BitVec.clmulQwords (w := .W128) a b imm =
      BitVec.clmul
        (if imm.getLsbD 0 then a.extractLsb' 64 64 else a.extractLsb' 0 64)
        (if imm.getLsbD 4 then b.extractLsb' 64 64 else b.extractLsb' 0 64) := by
  ext k hk
  dsimp only [AvxWidth.bits] at hk
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.clmulQwords, getLsbD_ofLanes, AvxWidth.bits, LaneWidth.bits, hk, ↓reduceDIte,
    show k / 128 = 0 by omega, show k % 128 = k by omega, BitVec.lane,
    BitVec.toBitVec64x2, BitVec.toLanes, Lanes.ofFn, Tuple.ofFn]
  have ha : a.extractLsb' 0 128 = a := by
    ext i hi; rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]; simp [hi]
  have hb : b.extractLsb' 0 128 = b := by
    ext i hi; rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]; simp [hi]
  simp [ha, hb]

private theorem shuffleDwords_78_extract0 (a : BitVec 128) :
    (BitVec.shuffleDwords (w := .W128) a 78#8).extractLsb' 0 64 = a.extractLsb' 64 64 := by
  ext k hk
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.shuffleDwords, getLsbD_ofLanes, AvxWidth.bits, LaneWidth.bits,
    show k < 128 by omega, ↓reduceDIte, BitVec.lane]
  have hdiv : k / 32 = 0 ∨ k / 32 = 1 := by omega
  rcases hdiv with h | h <;> simp [h, show k % 32 < 32 by omega] <;> congr 1 <;> omega

private theorem bswap128_bswap128 (b : BitVec 128) : bswap128 (bswap128 b) = b := by
  ext k hk
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  rw [getLsbD_bswap128 _ k hk]
  unfold ghashBit
  have hlt : 8 * ((127 - k) / 8) + (7 - (127 - k) % 8) < 128 := by omega
  rw [getLsbD_bswap128 _ _ hlt]
  unfold ghashBit
  congr 1
  omega

private theorem mapLanes_W64_128 (f : BitVec 64 → BitVec 64) (a : BitVec 128)
    (h : LaneWidth.W64.bits < AvxWidth.W128.bits) :
    a.mapLanes (simdW := .W128) .W64 f h = f (a.extractLsb' 64 64) ++ f (a.extractLsb' 0 64) := by
  ext k hk
  dsimp only [AvxWidth.bits] at hk
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.mapLanes, BitVec.toLanes, Lanes.map, Lanes.toBitVec, getLsbD_ofLanes,
    AvxWidth.bits, LaneWidth.bits, hk, ↓reduceDIte, BitVec.getLsbD_append]
  by_cases h64 : k < 64
  · have hdiv : k / 64 = 0 := by omega
    have hmod : k % 64 = k := by omega
    simp [h64, hdiv, hmod, Lanes.get, Lanes.ofFn, Tuple.ofFn, Tuple.get]
  · have hdiv : k / 64 = 1 := by omega
    have hmod : k % 64 = k - 64 := by omega
    have hget : ∀ (x y : BitVec 64) (p : k / 64 < 2), Tuple.get (n := 2) (x, y) ⟨k / 64, p⟩ = y := by
      intro x y p
      have : (⟨k / 64, p⟩ : Fin 2) = 1 := Fin.ext hdiv
      rw [this]; rfl
    have hget1 : ∀ (x y : BitVec 64), Tuple.get (n := 2) (x, y) 1 = y := fun _ _ => rfl
    simp [h64, hmod, Lanes.get, Lanes.ofFn, Tuple.ofFn, hget, hget1]

private theorem shiftLeft_64_128 (a : BitVec 128) :
    a <<< 64 = a.extractLsb' 0 64 ++ 0#64 := by
  ext k hk
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_zero, hk, decide_true, Bool.true_and]
  by_cases h64 : k < 64
  · simp [h64]
  · simp [h64, show k - 64 < 64 by omega]

private theorem ushiftRight_64_128 (a : BitVec 128) :
    a >>> 64 = 0#64 ++ a.extractLsb' 64 64 := by
  ext k hk
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_zero]
  by_cases h64 : k < 64
  · simp [h64, show 64 + k = k + 64 by omega]
  · simp [h64, BitVec.getLsbD_of_ge a (64 + k) (by omega)]

/-! ### Exact polynomial identities for 64-bit shift-XOR reduction -/

private theorem toPoly_shift_split_64 (u : BitVec 64) (s : Nat) (hs : s ≤ 64) :
    toPoly (u <<< (64 - s)) + toPoly (u >>> s) * X ^ 64 = toPoly u * X ^ (64 - s) := by
  ext k
  rw [coeff_add, coeff_mul_X_pow', coeff_mul_X_pow', coeff_toPoly, coeff_toPoly]
  by_cases hk : k < 64
  · have hge : ¬ (64 ≤ k) := by omega
    rw [if_neg hge, add_zero, BitVec.getLsbD_shiftLeft, coeff_toPoly]
    by_cases hks : 64 - s ≤ k
    · simp [hk, hks, show ¬ (k < 64 - s) by omega]
    · simp [hk, hks, show k < 64 - s by omega]
  · have hge : 64 ≤ k := by omega
    have h1 : 64 - s ≤ k := by omega
    rw [if_pos hge, if_pos h1, BitVec.getLsbD_of_ge _ _ hge, if_neg (by decide), zero_add,
      BitVec.getLsbD_ushiftRight]
    have heq : s + (k - 64) = k - (64 - s) := by omega
    rw [heq, coeff_toPoly]

private theorem toPoly_reduce64 (u : BitVec 64) :
    let d : BitVec 64 := (u ^^^ (u <<< 5) ^^^ ((u <<< 5) <<< 1)) <<< 57
    let r : BitVec 64 := (u ^^^ (u >>> 1) ^^^ ((u >>> 1) >>> 5)) >>> 1 ^^^ u
    toPoly d + toPoly r * X ^ 64 = toPoly u * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) := by
  intro d r
  have hd : d = (u <<< 57) ^^^ (u <<< 62) ^^^ (u <<< 63) := by
    ext i hi
    simp only [d, BitVec.getElem_shiftLeft, BitVec.getElem_xor]
    by_cases h1 : i < 57
    · simp [h1, show i < 62 by omega, show i < 63 by omega]
    · by_cases h2 : i < 62
      · simp [h1, h2, show i < 63 by omega, show i - 57 < 5 by omega,
          show i - 57 - 1 < 5 by omega]
      · by_cases h3 : i < 63
        · simp [h1, h2, h3, show ¬ (i - 57 < 5) by omega, show ¬ (i - 57 < 1) by omega,
            show i - 57 - 1 < 5 by omega, show i - 57 - 5 = i - 62 by omega]
        · simp [h1, h2, h3, show ¬ (i - 57 < 5) by omega, show ¬ (i - 57 < 1) by omega,
            show ¬ (i - 57 - 1 < 5) by omega, show i - 57 - 5 = i - 62 by omega,
            show i - 57 - 1 - 5 = i - 63 by omega]
  have hr : r = u ^^^ (u >>> 1) ^^^ (u >>> 2) ^^^ (u >>> 7) := by
    ext i hi
    simp only [r, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
    have h1 : 1 + (1 + i) = 2 + i := by omega
    have h2 : 1 + (5 + (1 + i)) = 7 + i := by omega
    rw [h1, h2]
    cases u.getLsbD i <;> cases u.getLsbD (1 + i) <;> cases u.getLsbD (2 + i) <;>
      cases u.getLsbD (7 + i) <;> rfl
  rw [hd, hr]
  simp only [toPoly_xor]
  have h57 := toPoly_shift_split_64 u 7 (by omega)
  have h62 := toPoly_shift_split_64 u 2 (by omega)
  have h63 := toPoly_shift_split_64 u 1 (by omega)
  have h1 : toPoly (u <<< 57) + toPoly (u >>> 7) * X ^ 64 = toPoly u * X ^ 57 := h57
  have h2 : toPoly (u <<< 62) + toPoly (u >>> 2) * X ^ 64 = toPoly u * X ^ 62 := h62
  have h3 : toPoly (u <<< 63) + toPoly (u >>> 1) * X ^ 64 = toPoly u * X ^ 63 := h63
  have hsum :
      (toPoly (u <<< 57) + toPoly (u <<< 62) + toPoly (u <<< 63)) +
        (toPoly u + toPoly (u >>> 1) + toPoly (u >>> 2) + toPoly (u >>> 7)) * X ^ 64 =
      toPoly u * X ^ 64 +
        (toPoly (u <<< 57) + toPoly (u >>> 7) * X ^ 64) +
        (toPoly (u <<< 62) + toPoly (u >>> 2) * X ^ 64) +
        (toPoly (u <<< 63) + toPoly (u >>> 1) * X ^ 64) := by ring
  rw [hsum, h1, h2, h3]
  ring

private theorem phase1_zero_on_high57 (u : BitVec 64) :
    let d := (u ^^^ (u <<< 5) ^^^ ((u <<< 5) <<< 1)) <<< 57
    (d ^^^ (d <<< 5) ^^^ ((d <<< 5) <<< 1)) <<< 57 = 0#64 := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_xor, BitVec.getElem_zero]
  by_cases h : i < 57
  · simp [h]
  · simp [h, show i - 57 < 57 by omega, show i - 57 - 5 < 57 by omega,
      show i - 57 - 1 - 5 < 57 by omega]

private theorem extractLsb'_0_append (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 0 64 = lo := by
  ext i hi'
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

private theorem extractLsb'_64_append (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 64 64 = hi := by
  ext i hi'
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega]

private theorem xor_append (a₁ a₀ b₁ b₀ : BitVec 64) :
    (a₁ ++ a₀) ^^^ (b₁ ++ b₀) = (a₁ ^^^ b₁) ++ (a₀ ^^^ b₀) := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
  split <;> rfl

private theorem split128_eq (a : BitVec 128) :
    a.extractLsb' 64 64 ++ a.extractLsb' 0 64 = a := by
  ext k hk
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> rename_i h
  · simp [h]
  · simp [show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega]

/-! ### Phase 1 + Phase 2 Montgomery reduction on `(L, H)` -/

private theorem twoPhaseReduce_poly (L H : BitVec 128) :
    let t0 := L.mapLanes (simdW := .W128) .W64 (fun x => x <<< 5)
    let t1 := L ^^^ t0
    let t2 := t0.mapLanes (simdW := .W128) .W64 (fun x => x <<< 1)
    let t3 := t2 ^^^ t1
    let d  := t3.mapLanes (simdW := .W128) .W64 (fun x => x <<< 57)
    let L' := (d <<< 64) ^^^ L
    let H' := H ^^^ (d >>> 64)
    let p0 := L'.mapLanes (simdW := .W128) .W64 (fun x => x >>> 1)
    let p1 := H' ^^^ L'
    let p2 := L' ^^^ p0
    let p3 := p0.mapLanes (simdW := .W128) .W64 (fun x => x >>> 5)
    let p4 := p3 ^^^ p2
    let p5 := p4.mapLanes (simdW := .W128) .W64 (fun x => x >>> 1)
    let out := p5 ^^^ p1
    ∃ q, X ^ 128 * toPoly out = toPoly H * X ^ 128 + toPoly L + q * ghashRefModPoly := by
  intro t0 t1 t2 t3 d L' H' p0 p1 p2 p3 p4 p5 out
  set L₀ := L.extractLsb' 0 64
  set L₁ := L.extractLsb' 64 64
  set d₀ : BitVec 64 := (L₀ ^^^ (L₀ <<< 5) ^^^ ((L₀ <<< 5) <<< 1)) <<< 57
  set d₁ : BitVec 64 := (L₁ ^^^ (L₁ <<< 5) ^^^ ((L₁ <<< 5) <<< 1)) <<< 57
  set L₁' : BitVec 64 := L₁ ^^^ d₀
  have hL_split : L = L₁ ++ L₀ := (split128_eq L).symm
  have ht0 : t0 = (L₁ <<< 5) ++ (L₀ <<< 5) := mapLanes_W64_128 _ L _
  have ht1 : t1 = (L₁ ^^^ (L₁ <<< 5)) ++ (L₀ ^^^ (L₀ <<< 5)) := by
    simp only [t1, ht0]; conv_lhs => rw [hL_split]; exact xor_append _ _ _ _
  have ht2 : t2 = ((L₁ <<< 5) <<< 1) ++ ((L₀ <<< 5) <<< 1) := by
    simp only [t2, mapLanes_W64_128, ht0, extractLsb'_0_append, extractLsb'_64_append]
  have ht3 : t3 = (((L₁ <<< 5) <<< 1) ^^^ (L₁ ^^^ (L₁ <<< 5))) ++
                  (((L₀ <<< 5) <<< 1) ^^^ (L₀ ^^^ (L₀ <<< 5))) := by
    simp only [t3, ht2, ht1, xor_append]
  have hd_eq : d = d₁ ++ d₀ := by
    simp only [d, mapLanes_W64_128, ht3, extractLsb'_0_append, extractLsb'_64_append, d₀, d₁]
    rw [BitVec.xor_comm ((L₁ <<< 5) <<< 1), BitVec.xor_comm ((L₀ <<< 5) <<< 1)]
  have hL'_eq : L' = L₁' ++ L₀ := by
    simp only [L', hd_eq, shiftLeft_64_128, extractLsb'_0_append]
    conv_lhs => rw [hL_split]
    rw [xor_append, BitVec.zero_xor]
    exact congrArg (· ++ L₀) (BitVec.xor_comm d₀ L₁)
  have hH'_eq : H' = H ^^^ (0#64 ++ d₁) := by
    simp only [H', hd_eq, ushiftRight_64_128, extractLsb'_64_append]
  set r₀ : BitVec 64 := (L₀ ^^^ (L₀ >>> 1) ^^^ ((L₀ >>> 1) >>> 5)) >>> 1 ^^^ L₀
  set r₁ : BitVec 64 := (L₁' ^^^ (L₁' >>> 1) ^^^ ((L₁' >>> 1) >>> 5)) >>> 1 ^^^ L₁'
  have hout_eq : out = H' ^^^ (r₁ ++ r₀) := by
    have hp0 : p0 = (L₁' >>> 1) ++ (L₀ >>> 1) := by
      simp only [p0, mapLanes_W64_128, hL'_eq, extractLsb'_0_append, extractLsb'_64_append]
    have hp2 : p2 = (L₁' ^^^ (L₁' >>> 1)) ++ (L₀ ^^^ (L₀ >>> 1)) := by
      simp only [p2, hL'_eq, hp0, xor_append]
    have hp3 : p3 = ((L₁' >>> 1) >>> 5) ++ ((L₀ >>> 1) >>> 5) := by
      simp only [p3, mapLanes_W64_128, hp0, extractLsb'_0_append, extractLsb'_64_append]
    have hp4 : p4 = (((L₁' >>> 1) >>> 5) ^^^ (L₁' ^^^ (L₁' >>> 1))) ++
                    (((L₀ >>> 1) >>> 5) ^^^ (L₀ ^^^ (L₀ >>> 1))) := by
      simp only [p4, hp3, hp2, xor_append]
    have hp5 : p5 = ((L₁' ^^^ (L₁' >>> 1) ^^^ ((L₁' >>> 1) >>> 5)) >>> 1) ++
                    ((L₀ ^^^ (L₀ >>> 1) ^^^ ((L₀ >>> 1) >>> 5)) >>> 1) := by
      simp only [p5, mapLanes_W64_128, hp4, extractLsb'_0_append, extractLsb'_64_append]
      rw [BitVec.xor_comm ((L₁' >>> 1) >>> 5), BitVec.xor_comm ((L₀ >>> 1) >>> 5)]
    simp only [out, p1, hp5, hL'_eq]
    ext k hk
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
    by_cases h64 : k < 64
    · simp only [h64, ↓reduceIte, r₀, BitVec.getLsbD_xor]
      cases H'.getLsbD k <;> cases L₀.getLsbD k <;>
        cases ((L₀ ^^^ (L₀ >>> 1) ^^^ ((L₀ >>> 1) >>> 5)) >>> 1).getLsbD k <;> rfl
    · simp only [h64, ↓reduceIte, r₁, BitVec.getLsbD_xor]
      cases H'.getLsbD k <;> cases L₁'.getLsbD (k - 64) <;>
        cases ((L₁' ^^^ (L₁' >>> 1) ^^^ ((L₁' >>> 1) >>> 5)) >>> 1).getLsbD (k - 64) <;> rfl
  -- Key observation: `d(L₁') = d(L₁ ^^^ d₀) = d(L₁) = d₁` because `d₀` only has bits in `[57..63]`.
  have hd₁' : (L₁' ^^^ (L₁' <<< 5) ^^^ ((L₁' <<< 5) <<< 1)) <<< 57 = d₁ := by
    have h0 := phase1_zero_on_high57 L₀
    have hlin : ((L₁ ^^^ d₀) ^^^ ((L₁ ^^^ d₀) <<< 5) ^^^ (((L₁ ^^^ d₀) <<< 5) <<< 1)) <<< 57 =
        d₁ ^^^ ((d₀ ^^^ (d₀ <<< 5) ^^^ ((d₀ <<< 5) <<< 1)) <<< 57) := by
      have hsh : ∀ (x y : BitVec 64) (n : Nat), (x ^^^ y) <<< n = (x <<< n) ^^^ (y <<< n) := by
        intro x y n
        ext i hi
        simp only [BitVec.getElem_shiftLeft, BitVec.getElem_xor]
        cases decide (i < n) <;> simp
      simp only [d₁, hsh]
      have h6 : ∀ a b c d e f : BitVec 64,
          ((a ^^^ b) ^^^ (c ^^^ d)) ^^^ (e ^^^ f) = (a ^^^ c ^^^ e) ^^^ (b ^^^ d ^^^ f) := by
        intro a b c d e f; ext i hi; simp only [BitVec.getElem_xor]
        cases a[i] <;> cases b[i] <;> cases c[i] <;> cases d[i] <;> cases e[i] <;> cases f[i] <;> rfl
      exact h6 _ _ _ _ _ _
    rw [show L₁' = L₁ ^^^ d₀ from rfl, hlin, h0, BitVec.xor_zero]
  have hred0 := toPoly_reduce64 L₀
  have hred1 := toPoly_reduce64 L₁'
  dsimp only at hred0 hred1
  rw [hd₁'] at hred1
  -- Now finish in 5 lines of `Polynomial (ZMod 2)` algebra!
  refine ⟨toPoly L₀ + toPoly L₁' * X ^ 64, ?_⟩
  rw [hout_eq, hH'_eq, toPoly_xor, toPoly_xor, toPoly_append, toPoly_append, toPoly_zero,
    zero_mul, add_zero, toPoly_split128 L]
  have hL₁'poly : toPoly L₁' = toPoly L₁ + toPoly d₀ := toPoly_xor L₁ d₀
  have hmod : ghashRefModPoly = X ^ 64 * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) + 1 := by
    unfold ghashRefModPoly; ring
  have hcancel : ∀ a : Polynomial (ZMod 2), a + a = 0 := add_self_zmod2
  -- Rewrite `toPoly d₀` and `toPoly d₁` using `hred0` and `hred1`!
  have hd0_eq : toPoly d₀ = toPoly L₀ * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) + toPoly r₀ * X ^ 64 := by
    have := congrArg (· + toPoly r₀ * X ^ 64) hred0
    have hc : toPoly d₀ + toPoly r₀ * X ^ 64 + toPoly r₀ * X ^ 64 = toPoly d₀ := by
      have : toPoly d₀ + toPoly r₀ * X ^ 64 + toPoly r₀ * X ^ 64 =
          toPoly d₀ + (toPoly r₀ * X ^ 64 + toPoly r₀ * X ^ 64) := by ring
      rw [this, hcancel, add_zero]
    rw [hc] at this
    exact this
  have hd1_eq : toPoly d₁ = toPoly L₁' * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) + toPoly r₁ * X ^ 64 := by
    have := congrArg (· + toPoly r₁ * X ^ 64) hred1
    have hc : toPoly d₁ + toPoly r₁ * X ^ 64 + toPoly r₁ * X ^ 64 = toPoly d₁ := by
      have : toPoly d₁ + toPoly r₁ * X ^ 64 + toPoly r₁ * X ^ 64 =
          toPoly d₁ + (toPoly r₁ * X ^ 64 + toPoly r₁ * X ^ 64) := by ring
      rw [this, hcancel, add_zero]
    rw [hc] at this
    exact this
  have hL₁_eq : toPoly L₁ = toPoly L₁' + toPoly d₀ := by
    have := congrArg (· + toPoly d₀) hL₁'poly
    have hc : toPoly L₁ + toPoly d₀ + toPoly d₀ = toPoly L₁ := by
      have : toPoly L₁ + toPoly d₀ + toPoly d₀ = toPoly L₁ + (toPoly d₀ + toPoly d₀) := by ring
      rw [this, hcancel, add_zero]
    rw [hc] at this
    exact this.symm
  rw [hmod, hL₁_eq, hd1_eq, hd0_eq]
  have htwo : ∀ a : Polynomial (ZMod 2), 2 * a = 0 := fun a => by
    have : (2 : Polynomial (ZMod 2)) * a = a + a := by ring
    rw [this, hcancel]
  have hdiff :
      X ^ 128 * (toPoly H + toPoly L₁' * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) + toPoly r₁ * X ^ 64 +
          (toPoly r₀ + toPoly r₁ * X ^ 64)) +
        (toPoly H * X ^ 128 +
          (toPoly L₀ + (toPoly L₁' + (toPoly L₀ * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) +
            toPoly r₀ * X ^ 64)) * X ^ 64) +
          (toPoly L₀ + toPoly L₁' * X ^ 64) * (X ^ 64 * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) + 1)) =
      2 * (X ^ 128 * toPoly H + X ^ 128 * toPoly r₀ + X ^ 192 * toPoly r₁ +
           toPoly L₀ + X ^ 64 * toPoly L₁' +
           X ^ 64 * toPoly L₀ * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) +
           X ^ 128 * toPoly L₁' * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57)) := by ring
  have hzero :
      X ^ 128 * (toPoly H + (toPoly L₁' * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) + toPoly r₁ * X ^ 64) +
          (toPoly r₀ + toPoly r₁ * X ^ 64)) +
        (toPoly H * X ^ 128 +
          (toPoly L₀ + (toPoly L₁' + (toPoly L₀ * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) +
            toPoly r₀ * X ^ 64)) * X ^ 64) +
          (toPoly L₀ + toPoly L₁' * X ^ 64) * (X ^ 64 * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) + 1)) = 0 := by
    have : X ^ 128 * (toPoly H + (toPoly L₁' * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) + toPoly r₁ * X ^ 64) +
          (toPoly r₀ + toPoly r₁ * X ^ 64)) =
        X ^ 128 * (toPoly H + toPoly L₁' * (X ^ 64 + X ^ 63 + X ^ 62 + X ^ 57) + toPoly r₁ * X ^ 64 +
          (toPoly r₀ + toPoly r₁ * X ^ 64)) := by ring
    rw [this, hdiff, htwo]
  have hfin : ∀ a b : Polynomial (ZMod 2), a + b = 0 → a = b := fun a b hab => by
    have := congrArg (· + b) hab
    have hc : a + b + b = a := by
      have : a + b + b = a + (b + b) := by ring
      rw [this, hcancel, add_zero]
    rw [hc, zero_add] at this
    exact this
  exact hfin _ _ hzero

/-! ### Main Theorem: Full BoringSSL `gcm_gmult_clmul` Core Correctness -/

theorem gcmGmultClmulCore_correct [WellFormedLayout gcmGmultClmulCore] (h_block : BitVec 128) :
    FragmentSpec gcmGmultClmulCore
      (fun s =>
        let h_tbl := s.zmms.zmm2.take 128
        let salt := s.zmms.zmm4.take 128
        let mask := s.zmms.zmm5.take 128
        mask = bswapMask ∧
        salt.extractLsb' 0 64 = h_tbl.extractLsb' 0 64 ^^^ h_tbl.extractLsb' 64 64 ∧
        ∃ q₁, toPoly h_tbl = X * toPoly (bswap128 h_block) + q₁ * ghashRefModPoly)
      (fun s s' =>
        ghashPoly (s'.zmms.zmm0.take 128) =
          (ghashPoly (s.zmms.zmm0.take 128) * ghashPoly h_block) %ₘ ghashModPoly) := by
  intro s ⟨hmask, hsalt, hh⟩
  kprologue gcmGmultClmulCore with s
  sym => kstep; tactic =>
    refine .done _ ⟨rfl, ?_⟩
    dsimp +zetaDelta only [BitVec.take, Nat.shiftRight_zero] at hmask hsalt hh ⊢
    simp only [ofNat_replaceLow_512]
    have hmask' : BitVec.ofNat 128 zmms.zmm5.toNat = bswapMask := hmask
    have hsalt' : (BitVec.ofNat 128 zmms.zmm4.toNat).extractLsb' 0 64 =
        (BitVec.ofNat 128 zmms.zmm2.toNat).extractLsb' 0 64 ^^^
        (BitVec.ofNat 128 zmms.zmm2.toNat).extractLsb' 64 64 := hsalt
    have hh' : ∃ q₁, toPoly (BitVec.ofNat 128 zmms.zmm2.toNat) =
        X * toPoly (bswap128 h_block) + q₁ * ghashRefModPoly := hh
    generalize BitVec.ofNat 128 zmms.zmm0.toNat = x_block
    generalize BitVec.ofNat 128 zmms.zmm2.toNat = h_tbl at hsalt' hh' ⊢
    generalize BitVec.ofNat 128 zmms.zmm4.toNat = salt at hsalt' ⊢
    generalize BitVec.ofNat 128 zmms.zmm5.toNat = mask at hmask' ⊢
    subst hmask'
    -- Unfold the immediate selectors of `pclmulqdq` and concrete shift counts.
    have h00 : (0#8).getLsbD 0 = false := by decide
    have h04 : (0#8).getLsbD 4 = false := by decide
    have h10 : (17#8).getLsbD 0 = true := by decide
    have h14 : (17#8).getLsbD 4 = true := by decide
    simp only [clmulQwords_128, h00, h04, h10, h14, Bool.false_eq_true, ↓reduceIte]
    -- Let `a = bswap128 x_block`, `lo`, `hi`, `mid`, `L`, `H`.
    change ghashPoly (bswap128 _) = _
    apply ghash_of_reflected_mul hh'
    rw [bswap128_bswap128]
    set a := bswap128 x_block
    set lo := BitVec.clmul (a.extractLsb' 0 64) (h_tbl.extractLsb' 0 64)
    set hi := BitVec.clmul (a.extractLsb' 64 64) (h_tbl.extractLsb' 64 64)
    set mid := BitVec.clmul ((BitVec.shuffleDwords (w := .W128) a 78#8 ^^^ a).extractLsb' 0 64)
      (salt.extractLsb' 0 64) ^^^ lo ^^^ hi
    set L := lo ^^^ (mid <<< 64)
    set H := hi ^^^ (mid >>> 64)
    -- Step 1: Karatsuba + 256-bit recombination in `Polynomial (ZMod 2)`!
    have hkarat : toPoly H * X ^ 128 + toPoly L = toPoly a * toPoly h_tbl := by
      have hmid_poly : toPoly mid =
          toPoly (a.extractLsb' 0 64) * toPoly (h_tbl.extractLsb' 64 64) +
          toPoly (a.extractLsb' 64 64) * toPoly (h_tbl.extractLsb' 0 64) := by
        simp only [mid, lo, hi, BitVec.extractLsb'_xor, shuffleDwords_78_extract0, hsalt',
          toPoly_xor, toPoly_clmul]
        have h2 : ∀ p : Polynomial (ZMod 2), 2 * p = 0 := fun p => by
          have : (2 : Polynomial (ZMod 2)) * p = p + p := by ring
          rw [this, add_self_zmod2]
        have heq :
            (toPoly (a.extractLsb' 64 64) + toPoly (a.extractLsb' 0 64)) *
              (toPoly (h_tbl.extractLsb' 0 64) + toPoly (h_tbl.extractLsb' 64 64)) +
            toPoly (a.extractLsb' 0 64) * toPoly (h_tbl.extractLsb' 0 64) +
            toPoly (a.extractLsb' 64 64) * toPoly (h_tbl.extractLsb' 64 64) =
            toPoly (a.extractLsb' 0 64) * toPoly (h_tbl.extractLsb' 64 64) +
            toPoly (a.extractLsb' 64 64) * toPoly (h_tbl.extractLsb' 0 64) +
            2 * (toPoly (a.extractLsb' 0 64) * toPoly (h_tbl.extractLsb' 0 64) +
              toPoly (a.extractLsb' 64 64) * toPoly (h_tbl.extractLsb' 64 64)) := by ring
        rw [heq, h2, add_zero]
      have hmid_split : toPoly (mid <<< 64) + toPoly (mid >>> 64) * X ^ 128 = toPoly mid * X ^ 64 := by
        rw [shiftLeft_64_128, ushiftRight_64_128, toPoly_append, toPoly_append, toPoly_zero,
          zero_add, zero_mul, add_zero, toPoly_split128 mid]
        ring
      have hL : toPoly L = toPoly lo + toPoly (mid <<< 64) := toPoly_xor _ _
      have hH : toPoly H = toPoly hi + toPoly (mid >>> 64) := toPoly_xor _ _
      rw [hL, hH, toPoly_split128 a, toPoly_split128 h_tbl]
      have hre : (toPoly hi + toPoly (mid >>> 64)) * X ^ 128 + (toPoly lo + toPoly (mid <<< 64)) =
          toPoly lo + (toPoly (mid <<< 64) + toPoly (mid >>> 64) * X ^ 128) + toPoly hi * X ^ 128 := by
        ring
      rw [hre, hmid_split, hmid_poly]
      simp only [lo, hi, toPoly_clmul]
      ring
    -- Step 2: 2-phase shift-XOR Montgomery reduction!
    obtain ⟨q, hq⟩ := twoPhaseReduce_poly L H
    refine ⟨q, ?_⟩
    rw [← hkarat]
    exact hq

end Gcm
