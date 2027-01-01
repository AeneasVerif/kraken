module

public import LeanQbe.T.Amd64.IselVecLemmas2

/-!
# `Float.Model` `binary64` Semantic Bridges for SysV x64 Scalar `f64`

Pure `Float.Model` / `BitVec 64` bridges connecting Kraken's scalar `binary64` semantics
(`sseBinOp64`, `sseSqrt64`, `sseFma231_64`, `sseUcomisdFlags`, `sseCvtSi2Sd`, `sseTruncToInt`,
`sseCvtTsd2Si`) to `LeanQbe.T` `OpCode.wp` (`floatResultWp`, `fcmpLeaf`, `truncToInt`, `ofInt`),
including exact RN-even `u64 → f64` via `vfmadd231sd` and branchless `f64 → u64` via `vsubsd`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Float.Model Kraken.X64
open scoped LeanQbe.T.BvHom

private theorem sign64_ofBitVec_toBitVec (s : UnpackedFloat.Sign) :
    UnpackedFloat.Sign.ofBitVec s.toBitVec = s := by
  cases s <;> decide

private theorem sign64_toBitVec_ofBitVec (b : BitVec 1) :
    (UnpackedFloat.Sign.ofBitVec b).toBitVec = b := by
  by_cases h : b = 0#1
  · subst h; rfl
  · have h1 : b = 1#1 := BitVec.eq_of_toNat_eq (by
      have hlt : b.toNat < 2 := b.isLt
      have h0 : b.toNat ≠ 0 := fun ht => h (BitVec.eq_of_toNat_eq ht)
      change b.toNat = 1; omega)
    subst h1; rfl

private theorem unpackSign_packComponents_binary64 (s : UnpackedFloat.Sign)
    (e : BitVec 11) (m : BitVec 52) :
    UnpackedFloat.unpackSign (spec := .binary64) (UnpackedFloat.packComponents .binary64 s e m) =
      s.toBitVec := by
  bv_bit_grind [UnpackedFloat.unpackSign, UnpackedFloat.packComponents]

private theorem unpackExponent_packComponents_binary64 (s : UnpackedFloat.Sign)
    (e : BitVec 11) (m : BitVec 52) :
    UnpackedFloat.unpackExponent (spec := .binary64)
      (UnpackedFloat.packComponents .binary64 s e m) = e := by
  bv_bit_grind [UnpackedFloat.unpackExponent, UnpackedFloat.packComponents]

private theorem unpackMantissa_packComponents_binary64 (s : UnpackedFloat.Sign)
    (e : BitVec 11) (m : BitVec 52) :
    UnpackedFloat.unpackMantissa (spec := .binary64)
      (UnpackedFloat.packComponents .binary64 s e m) = m := by
  bv_bit_grind [UnpackedFloat.unpackMantissa, UnpackedFloat.packComponents]

private theorem packComponents_unpack_binary64_eq (a : BitVec 64) :
    UnpackedFloat.packComponents .binary64
      (UnpackedFloat.Sign.ofBitVec (UnpackedFloat.unpackSign (spec := .binary64) a))
      (UnpackedFloat.unpackExponent (spec := .binary64) a)
      (UnpackedFloat.unpackMantissa (spec := .binary64) a) = a := by
  bv_bit_grind [UnpackedFloat.packComponents, sign64_toBitVec_ofBitVec,
    UnpackedFloat.unpackSign, UnpackedFloat.unpackExponent, UnpackedFloat.unpackMantissa]

private theorem unpack_not_isNaN_of_exp_ne64 {b : BitVec 64}
    (h : UnpackedFloat.unpackExponent (spec := .binary64) b ≠ -1#11) :
    (UnpackedFloat.unpack .binary64 b).isNaN = false := by
  dsimp only [UnpackedFloat.unpack]
  simp only [h, ↓reduceIte]
  by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) b = 0#11 <;>
    simp only [h0, ↓reduceIte]
  · by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52 <;>
      simp only [hm] <;> rfl
  · rfl

private theorem unpack_notANumber_binary64 :
    UnpackedFloat.unpack .binary64 (UnpackedFloat.packedNaN .binary64) = .notANumber := rfl

private theorem unpack_packedInfinity_binary64 (s : UnpackedFloat.Sign) :
    UnpackedFloat.unpack .binary64 (UnpackedFloat.packedInfinity .binary64 s) = .infinity s := by
  cases s <;> rfl

private theorem unpack_packedZero_binary64 (s : UnpackedFloat.Sign) :
    UnpackedFloat.unpack .binary64 (UnpackedFloat.packedZero .binary64 s) = .zero s := by
  cases s <;> rfl

public theorem isNaN_unpack_pack_binary64 (u : UnpackedFloat) :
    (UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 u)).isNaN = u.isNaN := by
  cases u with
  | notANumber => dsimp only [UnpackedFloat.pack]; rw [unpack_notANumber_binary64]
  | infinity s => dsimp only [UnpackedFloat.pack]; rw [unpack_packedInfinity_binary64]
  | zero s => dsimp only [UnpackedFloat.pack]; rw [unpack_packedZero_binary64]
  | finite s m e hm =>
    dsimp only [UnpackedFloat.pack]
    have h11 : Format.binary64.exponentBits = 11 := rfl
    have h52 : Format.binary64.mantissaBitsWithoutImplicit = 52 := rfl
    by_cases hinf : 2 ^ Format.binary64.exponentBits ≤
        (e + ↑Format.binary64.exponentBias +
          ↑Format.binary64.mantissaBitsWithoutImplicit).toNat + 1
    · simp only [eq_true hinf, ↓reduceIte, unpack_packedInfinity_binary64]; rfl
    · simp only [eq_false hinf, ↓reduceIte]
      by_cases hm53 : m.log2 + 1 = Format.binary64.mantissaBits
      · simp only [eq_true hm53, ↓reduceIte]
        refine unpack_not_isNaN_of_exp_ne64 ?_
        rw [unpackExponent_packComponents_binary64]; intro h
        have hv := congrArg BitVec.toNat h
        have hlt : (e + ↑Format.binary64.exponentBias + ↑(52 : Nat)).toNat < 2047 := by
          rw [h11, h52] at hinf; omega
        have hmod : (e + ↑Format.binary64.exponentBias + ↑(52 : Nat)).toNat % 2 ^ 11 =
            (e + ↑Format.binary64.exponentBias + ↑(52 : Nat)).toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [BitVec.toNat_ofNat, hmod] at hv
        have h2047 : (-1#11 : BitVec 11).toNat = 2047 := rfl
        omega
      · simp only [eq_false hm53, ↓reduceIte]
        refine unpack_not_isNaN_of_exp_ne64 ?_
        rw [unpackExponent_packComponents_binary64]; decide

private theorem unpack_pack_normal_binary64 (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (hlog : m.log2 = 52) (he1 : -1074 ≤ e) (he2 : e ≤ 971) :
    UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 (.finite s m e hm)) =
      .finite s m e hm := by
  have hge52 : 2 ^ 52 ≤ m := (Nat.le_log2 (Nat.ne_of_gt hm)).mp (by omega)
  have hlt53 : m < 2 ^ 53 := (Nat.log2_lt (Nat.ne_of_gt hm)).mp (by omega)
  have hbi_nat : (e + ↑Format.binary64.exponentBias +
      ↑Format.binary64.mantissaBitsWithoutImplicit).toNat = (e + 1075).toNat := by
    change (e + ↑1023 + ↑52).toNat = _; congr 1; omega
  have hbi_pos : 1 ≤ (e + 1075).toNat := by omega
  have hbi_lt : (e + 1075).toNat < 2047 := by omega
  dsimp only [UnpackedFloat.pack]
  rw [hbi_nat]
  have hnotinf : ¬(2 ^ Format.binary64.exponentBits ≤ (e + 1075).toNat + 1) := by
    change ¬(2048 ≤ (e + 1075).toNat + 1); omega
  have hm53 : m.log2 + 1 = Format.binary64.mantissaBits := by
    change m.log2 + 1 = 53; omega
  simp only [eq_false hnotinf, eq_true hm53, ↓reduceIte]
  dsimp only [UnpackedFloat.unpack]
  rw [unpackExponent_packComponents_binary64]
  have hene1 : BitVec.ofNat 11 (e + 1075).toNat ≠ -1#11 := by
    intro h; have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (by omega : (e + 1075).toNat < 2 ^ 11)] at this; omega
  have hene0 : BitVec.ofNat 11 (e + 1075).toNat ≠ 0#11 := by
    intro h; have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (by omega : (e + 1075).toNat < 2 ^ 11)] at this; omega
  simp only [eq_false hene1, eq_false hene0, ↓reduceIte]
  congr 1
  · rw [unpackSign_packComponents_binary64, sign64_ofBitVec_toBitVec]
  · rw [unpackMantissa_packComponents_binary64]
    have h53 : (1#1 ++ BitVec.ofNat 52 m : BitVec 53) = BitVec.ofNat 53 m := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, show i < 53 from hi, decide_true,
        Bool.true_and]
      by_cases hi52 : i < 52
      · simp [hi52]
      · have hi_eq : i = 52 := by omega
        subst hi_eq
        simp only [show ¬(52 < 52) by omega, ↓reduceIte, Nat.sub_self]
        change true = m.testBit 52
        unfold Nat.testBit
        rw [Nat.shiftRight_eq_div_pow, show m / 2 ^ 52 = 1 by omega]; rfl
    rw [h53, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt53]
  · have hmod : (BitVec.ofNat 11 (e + 1075).toNat).toNat = (e + 1075).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; change ↑(e + 1075).toNat - (↑1023 + ↑52) = e; omega

public theorem pack_unpack_binary64_of_not_isNaN (a : BitVec 64)
    (hna : (UnpackedFloat.unpack .binary64 a).isNaN = false) :
    UnpackedFloat.pack .binary64 (UnpackedFloat.unpack .binary64 a) = a := by
  unfold UnpackedFloat.unpack at hna ⊢
  by_cases hexp1 : UnpackedFloat.unpackExponent (spec := .binary64) a = -1#11
  · by_cases hman0 : UnpackedFloat.unpackMantissa (spec := .binary64) a = 0#52
    · simp only [eq_true hexp1, eq_true hman0, ↓reduceIte]
      dsimp only [UnpackedFloat.pack, UnpackedFloat.packedInfinity]
      have h := packComponents_unpack_binary64_eq a; rwa [hexp1, hman0] at h
    · simp only [hexp1, hman0, ↓reduceIte] at hna
      dsimp only [UnpackedFloat.isNaN] at hna; cases hna
  · by_cases hexp0 : UnpackedFloat.unpackExponent (spec := .binary64) a = 0#11
    · by_cases hman0 : UnpackedFloat.unpackMantissa (spec := .binary64) a = 0#52
      · simp only [eq_false hexp1, eq_true hexp0, eq_true hman0, ↓reduceIte]
        dsimp only [UnpackedFloat.pack, UnpackedFloat.packedZero]
        have h := packComponents_unpack_binary64_eq a; rwa [hexp0, hman0] at h
      · simp only [eq_false hexp1, eq_true hexp0, ↓reduceIte, hman0, ↓reduceDIte]
        dsimp only [UnpackedFloat.pack]
        have hnz : (UnpackedFloat.unpackMantissa (spec := .binary64) a).toNat ≠ 0 :=
          fun h => hman0 (BitVec.eq_of_toNat_eq (by simpa using h))
        have hlog : (UnpackedFloat.unpackMantissa (spec := .binary64) a).toNat.log2 < 52 :=
          (Nat.log2_lt hnz).mpr (UnpackedFloat.unpackMantissa (spec := .binary64) a).isLt
        have hbi : (↑(UnpackedFloat.unpackExponent (spec := .binary64) a).toNat -
            (↑Format.binary64.exponentBias + ↑(52 : Nat)) +
            1 + ↑Format.binary64.exponentBias + ↑(52 : Nat) : Int).toNat = 1 := by
          rw [hexp0]; decide
        have hne53 : ¬((UnpackedFloat.unpackMantissa (spec := .binary64) a).toNat.log2 + 1 =
            Format.binary64.mantissaBits) := by
          change _ ≠ 53; omega
        rw [hbi]
        simp only [show ¬(2 ^ 11 ≤ (1 : Nat) + 1) from by decide, eq_false hne53, ↓reduceIte,
          show BitVec.ofNat Format.binary64.mantissaBitsWithoutImplicit
            (UnpackedFloat.unpackMantissa (spec := .binary64) a).toNat =
            UnpackedFloat.unpackMantissa (spec := .binary64) a from
              BitVec.eq_of_toNat_eq (by simp)]
        have h := packComponents_unpack_binary64_eq a; rwa [hexp0] at h
    · simp only [eq_false hexp1, eq_false hexp0, ↓reduceIte]
      dsimp only [UnpackedFloat.pack]
      have hbi_eq : (↑(UnpackedFloat.unpackExponent (spec := .binary64) a).toNat -
          (↑Format.binary64.exponentBias + ↑(52 : Nat)) +
          ↑Format.binary64.exponentBias + ↑(52 : Nat) : Int).toNat =
          (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat := by
        change (↑(UnpackedFloat.unpackExponent (spec := .binary64) a).toNat -
          (↑1023 + ↑52) + ↑1023 + ↑52 : Int).toNat = _; omega
      have hexp_lt : (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat < 2047 := by
        have hlt11 : (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat < 2 ^ 11 :=
          (UnpackedFloat.unpackExponent (spec := .binary64) a).isLt
        have hne : (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat ≠ 2047 :=
          fun h => hexp1 (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      have h52_bit :
          (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).getLsbD 52 =
            true := by
        rw [BitVec.getLsbD_append]; simp
      have hge :
          2 ^ 52 ≤
            (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat := by
        rcases Nat.lt_or_ge
            (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat
            (2 ^ 52) with hlt | h
        · have hsh :
              (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat >>>
                52 = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          have hfalse :
              (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).getLsbD 52 =
                false := by
            unfold BitVec.getLsbD Nat.testBit; rw [hsh]; decide
          rw [hfalse] at h52_bit; exact absurd h52_bit Bool.false_ne_true
        · exact h
      have hlt53 :
          (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat < 2 ^ 53 :=
        (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).isLt
      have hlog_ge := (Nat.le_log2 (by omega)).mpr hge
      have hlog_lt := (Nat.log2_lt (by omega)).mpr hlt53
      have heq53 :
          (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat.log2 + 1 =
          Format.binary64.mantissaBits := by
        change _ = 53; omega
      rw [hbi_eq]
      simp only [show ¬(2 ^ 11 ≤ (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat + 1)
          by omega, eq_true heq53, ↓reduceIte]
      have hexp_eq : BitVec.ofNat 11 (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat =
          UnpackedFloat.unpackExponent (spec := .binary64) a := BitVec.eq_of_toNat_eq (by simp)
      have hman_eq : BitVec.ofNat 52
            (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat =
          UnpackedFloat.unpackMantissa (spec := .binary64) a := by
        bv_bit_grind [BitVec.getLsbD_ofNat, BitVec.testBit_toNat]
      rw [hexp_eq, hman_eq, packComponents_unpack_binary64_eq]

private theorem isFloatNaN_quiet64 (a : BitVec 64) (h : isFloatNaN .d a = true) :
    isFloatNaN .d (a ||| 0x0008000000000000#64) = true := by
  simp only [isFloatNaN, unpackFloat, Fmt.format, BitVec.cast_eq] at h ⊢
  unfold UnpackedFloat.unpack at h ⊢
  by_cases hexp : UnpackedFloat.unpackExponent (spec := .binary64) a = -1#11
  · have hexp' :
        UnpackedFloat.unpackExponent (spec := .binary64) (a ||| 0x0008000000000000#64) = -1#11 := by
      rw [← hexp]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h0 : (0x0008000000000000#64 : BitVec 64).getLsbD (52 + i) = false := by
        have hi11 : i < 11 := hi
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | decide | omega
      simp [UnpackedFloat.unpackExponent, show i < 11 from hi, h0]
    have hman' :
        UnpackedFloat.unpackMantissa (spec := .binary64) (a ||| 0x0008000000000000#64) ≠ 0#52 := by
      intro hz; have h51 := congrArg (fun bv : BitVec 52 => bv.getLsbD 51) hz
      simp [UnpackedFloat.unpackMantissa] at h51
    simp only [hexp', hman', ↓reduceIte]
    rfl
  · simp only [eq_false hexp, ↓reduceIte] at h
    by_cases hexp0 : UnpackedFloat.unpackExponent (spec := .binary64) a = 0#11
    · simp only [eq_true hexp0, ↓reduceIte] at h
      by_cases hman0 : UnpackedFloat.unpackMantissa (spec := .binary64) a = 0#52 <;>
        simp only [hman0] at h <;>
        · dsimp only [UnpackedFloat.isNaN] at h; cases h
    · simp only [eq_false hexp0, ↓reduceIte] at h
      dsimp only [UnpackedFloat.isNaN] at h; cases h

private theorem toFloat64_isNaN_eq (a : BitVec 64) :
    a.toFloat64.isNaN = isFloatNaN .d a := by
  dsimp only [BitVec.toFloat64, Float.isNaN, Float.Model.isNaN, Float.Model.unpack,
    isFloatNaN, unpackFloat]
  exact isNaN_unpack_pack_binary64 (UnpackedFloat.unpack .binary64 a)

private theorem toFloat64_toModel_unpack (a : BitVec 64) (h : isFloatNaN .d a = false) :
    a.toFloat64.toModel.unpack = unpackFloat .d a := by
  dsimp only [BitVec.toFloat64, Float.Model.unpack, unpackFloat]
  change UnpackedFloat.unpack .binary64
    (UnpackedFloat.pack .binary64 (UnpackedFloat.unpack .binary64 a)) = _
  rw [pack_unpack_binary64_of_not_isNaN a h]; rfl

private theorem unpack_eq_notANumber_of_isFloatNaN64 {a : BitVec 64} (h : isFloatNaN .d a = true) :
    unpackFloat .d a = .notANumber := by
  dsimp only [isFloatNaN] at h
  cases hu : unpackFloat .d a <;> rw [hu] at h <;> first | rfl | (cases h)

private theorem sseBinOp64_floatResultWp (op : Float → Float → Float)
    (mop : Float.Model.Format → UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (hop_bits : ∀ x y : Float, (op x y).toBitVec =
      UnpackedFloat.pack .binary64 (mop .binary64 x.toModel.unpack y.toModel.unpack))
    (hop_nanL : ∀ y : UnpackedFloat, mop .binary64 .notANumber y = .notANumber)
    (hop_nanR : ∀ x : UnpackedFloat, mop .binary64 x .notANumber = .notANumber)
    (a b : BitVec 64) (k : BitVec 64 → Prop) :
    floatResultWp .d (mop .binary64 (unpackFloat .d a) (unpackFloat .d b)) k →
    k (sseBinOp64 op a b) := by
  intro hk
  dsimp only [sseBinOp64]
  rw [toFloat64_isNaN_eq a, toFloat64_isNaN_eq b]
  by_cases ha : isFloatNaN .d a = true
  · rw [unpack_eq_notANumber_of_isFloatNaN64 ha, hop_nanL] at hk
    simpa [ha] using hk _ (isFloatNaN_quiet64 a ha)
  · have ha' := Bool.eq_false_iff.mpr ha
    by_cases hb : isFloatNaN .d b = true
    · rw [unpack_eq_notANumber_of_isFloatNaN64 hb, hop_nanR] at hk
      simpa [ha', hb] using hk _ (isFloatNaN_quiet64 b hb)
    · have hb' := Bool.eq_false_iff.mpr hb
      simp only [ha', hb', Bool.false_eq_true, ↓reduceIte]
      have hpack : (op a.toFloat64 b.toFloat64).toBitVec =
          packFloat .d (mop .binary64 (unpackFloat .d a) (unpackFloat .d b)) := by
        rw [hop_bits, toFloat64_toModel_unpack a ha', toFloat64_toModel_unpack b hb']; rfl
      have hnan : (op a.toFloat64 b.toFloat64).isNaN =
          (mop .binary64 (unpackFloat .d a) (unpackFloat .d b)).isNaN := by
        dsimp only [Float.isNaN, Float.Model.isNaN, Float.Model.unpack]
        change UnpackedFloat.isNaN (UnpackedFloat.unpack .binary64 (op _ _).toBitVec) = _
        rw [hpack]; exact isNaN_unpack_pack_binary64 _
      rw [hnan]
      dsimp only [floatResultWp] at hk
      by_cases hres : (mop .binary64 (unpackFloat .d a) (unpackFloat .d b)).isNaN = true
      · simp only [hres, ↓reduceIte] at hk ⊢; exact hk _ (by decide)
      · have hres' := Bool.eq_false_iff.mpr hres
        simp only [hres', Bool.false_eq_true, ↓reduceIte] at hk ⊢; rwa [hpack]

public theorem sseBinOp64_add_wp (a b : BitVec 64) (k : BitVec 64 → Prop) :
    floatResultWp .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) k →
    k (sseBinOp64 (· + ·) a b) :=
  sseBinOp64_floatResultWp (· + ·) UnpackedFloat.add
    (fun _ _ => rfl) (fun _ => rfl) (fun x => by cases x <;> rfl) a b k

public theorem sseBinOp64_sub_wp (a b : BitVec 64) (k : BitVec 64 → Prop) :
    floatResultWp .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) k →
    k (sseBinOp64 (· - ·) a b) :=
  sseBinOp64_floatResultWp (· - ·) UnpackedFloat.sub
    (fun _ _ => rfl) (fun _ => rfl) (fun x => by cases x <;> rfl) a b k

public theorem sseBinOp64_mul_wp (a b : BitVec 64) (k : BitVec 64 → Prop) :
    floatResultWp .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) k →
    k (sseBinOp64 (· * ·) a b) :=
  sseBinOp64_floatResultWp (· * ·) UnpackedFloat.mul
    (fun _ _ => rfl) (fun _ => rfl) (fun x => by cases x <;> rfl) a b k

public theorem sseBinOp64_div_wp (a b : BitVec 64) (k : BitVec 64 → Prop) :
    floatResultWp .d (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b)) k →
    k (sseBinOp64 (· / ·) a b) :=
  sseBinOp64_floatResultWp (· / ·) UnpackedFloat.div
    (fun _ _ => rfl) (fun _ => rfl) (fun x => by cases x <;> rfl) a b k

public theorem sseSqrt64_wp (a : BitVec 64) (k : BitVec 64 → Prop) :
    floatResultWp .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d a)) k →
    k (sseSqrt64 a) := by
  intro hk
  dsimp only [sseSqrt64]
  rw [toFloat64_isNaN_eq a]
  by_cases ha : isFloatNaN .d a = true
  · rw [unpack_eq_notANumber_of_isFloatNaN64 ha] at hk
    simpa [ha] using hk _ (isFloatNaN_quiet64 a ha)
  · have ha' := Bool.eq_false_iff.mpr ha
    simp only [ha', Bool.false_eq_true, ↓reduceIte]
    have hpack : a.toFloat64.sqrt.toBitVec =
        packFloat .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d a)) := by
      change UnpackedFloat.pack .binary64
        (UnpackedFloat.sqrt .binary64 a.toFloat64.toModel.unpack) = _
      rw [toFloat64_toModel_unpack a ha']; rfl
    have hnan : a.toFloat64.sqrt.isNaN =
        (UnpackedFloat.sqrt .binary64 (unpackFloat .d a)).isNaN := by
      dsimp only [Float.isNaN, Float.Model.isNaN, Float.Model.unpack]
      change UnpackedFloat.isNaN (UnpackedFloat.unpack .binary64 a.toFloat64.sqrt.toBitVec) = _
      rw [hpack]; exact isNaN_unpack_pack_binary64 _
    rw [hnan]
    dsimp only [floatResultWp] at hk
    by_cases hres : (UnpackedFloat.sqrt .binary64 (unpackFloat .d a)).isNaN = true
    · simp only [hres, ↓reduceIte] at hk ⊢; exact hk _ (by decide)
    · have hres' := Bool.eq_false_iff.mpr hres
      simp only [hres', Bool.false_eq_true, ↓reduceIte] at hk ⊢; rwa [hpack]

public theorem sseFma231_64_wp (a b c : BitVec 64) (k : BitVec 64 → Prop) :
    floatResultWp .d
      (UnpackedFloat.fma .binary64 (unpackFloat .d a) (unpackFloat .d b) (unpackFloat .d c)) k →
    k (sseFma231_64 c a b) := by
  intro hk
  dsimp only [sseFma231_64]
  rw [toFloat64_isNaN_eq a, toFloat64_isNaN_eq b, toFloat64_isNaN_eq c]
  by_cases ha : isFloatNaN .d a = true
  · rw [unpack_eq_notANumber_of_isFloatNaN64 ha] at hk
    simpa [ha] using hk _ (isFloatNaN_quiet64 a ha)
  · have ha' := Bool.eq_false_iff.mpr ha
    by_cases hb : isFloatNaN .d b = true
    · have hfn : UnpackedFloat.fma .binary64 (unpackFloat .d a) .notANumber (unpackFloat .d c) =
          .notANumber := by cases unpackFloat .d a <;> rfl
      rw [unpack_eq_notANumber_of_isFloatNaN64 hb, hfn] at hk
      simpa [ha', hb] using hk _ (isFloatNaN_quiet64 b hb)
    · have hb' := Bool.eq_false_iff.mpr hb
      by_cases hc : isFloatNaN .d c = true
      · have hfn : UnpackedFloat.fma .binary64 (unpackFloat .d a) (unpackFloat .d b)
            .notANumber = .notANumber := by
          cases unpackFloat .d a <;> cases unpackFloat .d b <;> rfl
        rw [unpack_eq_notANumber_of_isFloatNaN64 hc, hfn] at hk
        simpa [ha', hb', hc] using hk _ (isFloatNaN_quiet64 c hc)
      · have hc' := Bool.eq_false_iff.mpr hc
        simp only [ha', hb', hc', Bool.false_eq_true, ↓reduceIte]
        dsimp only [floatResultWp, unpackFloat, packFloat, Fmt.format, BitVec.cast_eq] at hk ⊢
        by_cases hres : (UnpackedFloat.fma .binary64
            (UnpackedFloat.unpack .binary64 a) (UnpackedFloat.unpack .binary64 b)
            (UnpackedFloat.unpack .binary64 c)).isNaN = true
        · simp only [hres, ↓reduceIte] at hk ⊢; exact hk _ (by decide)
        · have hres' := Bool.eq_false_iff.mpr hres
          simp only [hres', Bool.false_eq_true, ↓reduceIte] at hk ⊢; exact hk

private theorem sign_compare_swap (s₁ s₂ : UnpackedFloat.Sign) :
    compare s₂ s₁ = (compare s₁ s₂).swap := by
  cases s₁ <;> cases s₂ <;> rfl

private theorem nat_compare_swap (a b : Nat) :
    compare b a = (compare a b).swap := by
  simp only [Ord.compare, compareOfLessAndEq]
  rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
  · simp only [show ¬(b < a) by omega, show b ≠ a by omega, hlt, ↓reduceIte]; rfl
  · simp only [show ¬(a < a) by omega, ↓reduceIte]; rfl
  · simp only [hgt, show ¬(a < b) by omega, show a ≠ b by omega, ↓reduceIte]; rfl

private theorem int_compare_swap (a b : Int) :
    compare b a = (compare a b).swap := by
  simp only [Ord.compare, compareOfLessAndEq]
  by_cases hlt : a < b
  · simp only [show ¬(b < a) by omega, show b ≠ a by omega, hlt, ↓reduceIte]; rfl
  · by_cases heq : a = b
    · subst heq; simp only [show ¬(a < a) by omega, ↓reduceIte]; rfl
    · simp only [show b < a by omega, hlt, heq, ↓reduceIte]; rfl

private theorem ordering_then_swap (x y : Ordering) :
    (x.swap.then y.swap) = (x.then y).swap := by
  cases x <;> cases y <;> rfl

private theorem unpacked_compare_swap (u v : UnpackedFloat) :
    UnpackedFloat.compare v u = (UnpackedFloat.compare u v).map Ordering.swap := by
  cases u with
  | notANumber => cases v <;> rfl
  | infinity s1 =>
    cases v with
    | infinity s2 =>
      dsimp only [UnpackedFloat.compare, Option.map]; rw [sign_compare_swap]
    | notANumber | zero _ | finite _ _ _ _ => cases s1 <;> rfl
  | zero s1 =>
    cases v with
    | finite s2 _ _ _ | infinity s2 => cases s2 <;> rfl
    | notANumber | zero _ => rfl
  | finite s1 m1 e1 h1 =>
    cases v with
    | notANumber | zero _ => cases s1 <;> rfl
    | infinity s2 => cases s2 <;> rfl
    | finite s2 m2 e2 h2 =>
      dsimp only [UnpackedFloat.compare, Option.map]
      cases s1 <;> cases s2
      · simp only [Option.some.injEq]
        rw [int_compare_swap, nat_compare_swap, ordering_then_swap]
      · rfl
      · rfl
      · simp only [Option.some.injEq]
        rw [int_compare_swap, nat_compare_swap, ordering_then_swap]

public theorem ucomisd_cond_eq (a b : BitVec 64) :
    CondCode.a.interp (sseUcomisdFlags a b) = fcmpLeaf .gt .d a b ∧
    CondCode.nc.interp (sseUcomisdFlags a b) = fcmpLeaf .ge .d a b ∧
    CondCode.a.interp (sseUcomisdFlags b a) = fcmpLeaf .lt .d a b ∧
    CondCode.nc.interp (sseUcomisdFlags b a) = fcmpLeaf .le .d a b ∧
    CondCode.np.interp (sseUcomisdFlags a b) = fcmpLeaf .ord .d a b ∧
    CondCode.p.interp (sseUcomisdFlags a b) = fcmpLeaf .uno .d a b ∧
    (CondCode.z.interp (sseUcomisdFlags a b) && CondCode.np.interp (sseUcomisdFlags a b)) =
      fcmpLeaf .eq .d a b ∧
    (CondCode.nz.interp (sseUcomisdFlags a b) || CondCode.p.interp (sseUcomisdFlags a b)) =
      fcmpLeaf .ne .d a b := by
  dsimp only [sseUcomisdFlags, fcmpLeaf, unpackFloat, Fmt.format, BitVec.cast_eq]
  have hsw := unpacked_compare_swap
    (UnpackedFloat.unpack .binary64 a) (UnpackedFloat.unpack .binary64 b)
  simp only [hsw]
  generalize UnpackedFloat.compare (UnpackedFloat.unpack .binary64 a)
      (UnpackedFloat.unpack .binary64 b) = oc
  cases oc with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some ord => cases ord <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem sseTruncToInt_eq_truncToInt (u : UnpackedFloat) :
    sseTruncToInt u = truncToInt u := by
  cases u with
  | notANumber | infinity _ | zero _ => rfl
  | finite s m e hm =>
    dsimp only [sseTruncToInt, truncToInt]
    cases s <;> rfl

/-! ## Exact `binary64` rounding lemmas for `uitofp 64 .d` and `fptoui .d 64` -/

private theorem log2_mul_two_pow {m : Nat} (hm : 0 < m) :
    ∀ k : Nat, (m * 2 ^ k).log2 = m.log2 + k
  | 0 => by simp
  | k + 1 => by
    have hpos : 0 < m * 2 ^ k := Nat.mul_pos hm (Nat.two_pow_pos k)
    have h2 : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (m * 2 ^ k) 2]
    rw [h2, Nat.log2_two_mul (Nat.ne_of_gt hpos), log2_mul_two_pow hm k]; omega

private theorem shiftRightOne_exact_mul2 (m : Nat) :
    UnpackedFloat.ExtendedMantissa.shiftRightOne
        (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (m * 2) .exact) =
      UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m .exact := by
  simp [UnpackedFloat.ExtendedMantissa.shiftRightOne,
    UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]

private theorem nat_repeat_succ_right {α : Type} (f : α → α) :
    ∀ (n : Nat) (a : α), Nat.iterate f (n + 1) a = Nat.iterate f n (f a)
  | 0, _ => rfl
  | n + 1, a => congrArg f (nat_repeat_succ_right f n a)

private theorem shiftRight_exact_pow2 (m : Nat) :
    ∀ k : Nat,
      (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (m * 2 ^ k) .exact >>> k) =
        UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m .exact
  | 0 => by simp [Nat.pow_zero]; rfl
  | k + 1 => by
    change Nat.iterate UnpackedFloat.ExtendedMantissa.shiftRightOne (k + 1)
      (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (m * 2 ^ (k + 1)) .exact) = _
    rw [nat_repeat_succ_right, Nat.pow_succ, ← Nat.mul_assoc, shiftRightOne_exact_mul2]
    exact shiftRight_exact_pow2 m k

private theorem shiftRight_add (em : UnpackedFloat.ExtendedMantissa) (a b : Nat) :
    (em >>> (a + b)) = (em >>> a) >>> b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change Nat.iterate UnpackedFloat.ExtendedMantissa.shiftRightOne (a + b + 1) em =
      UnpackedFloat.ExtendedMantissa.shiftRightOne
        (Nat.iterate UnpackedFloat.ExtendedMantissa.shiftRightOne b (em >>> a))
    exact congrArg UnpackedFloat.ExtendedMantissa.shiftRightOne ih

private theorem totalExponent_mul_pow2 {m : Nat} (hm : 0 < m) (k : Nat) (e : Int) :
    totalExponent (m * 2 ^ k) (e - k) = totalExponent m e := by
  dsimp only [totalExponent]
  rw [log2_mul_two_pow hm k]; omega

private theorem targetExponent_binary64 (m : Nat) (e : Int) :
    Format.binary64.targetExponent (totalExponent m e) = max (↑m.log2 + e - 52) (-1074) := by
  dsimp only [Format.targetExponent, totalExponent, Format.minExponent, Format.mantissaBits,
    Format.binary64]
  omega

private theorem shiftToTargetExponent_mul_pow2 (spec : Format) {m : Nat} (hm : 0 < m)
    (k : Nat) (e : Int) :
    let te := spec.targetExponent (totalExponent m e)
    let p1 := UnpackedFloat.decreaseExponent (m * 2 ^ k) (e - k) te
    let p2 := UnpackedFloat.decreaseExponent m e te
    UnpackedFloat.shiftToTargetExponent spec p1.1 p1.2 .exact =
      UnpackedFloat.shiftToTargetExponent spec p2.1 p2.2 .exact := by
  dsimp only [UnpackedFloat.decreaseExponent, UnpackedFloat.shiftToTargetExponent,
    UnpackedFloat.shiftToExponent]
  let te := spec.targetExponent (totalExponent m e)
  have h1 : (m * 2 ^ k) <<< (e - ↑k - te).toNat = m * 2 ^ (k + (e - ↑k - te).toNat) := by
    rw [Nat.shiftLeft_eq, Nat.mul_assoc, Nat.pow_add]
  have h2 : m <<< (e - te).toNat = m * 2 ^ (e - te).toNat := Nat.shiftLeft_eq _ _
  have hte1 : totalExponent (m * 2 ^ (k + (e - ↑k - te).toNat)) (e - ↑k - ↑(e - ↑k - te).toNat) =
      totalExponent m e := by
    rw [show e - ↑k - ↑(e - ↑k - te).toNat = e - ↑(k + (e - ↑k - te).toNat) by omega,
      totalExponent_mul_pow2 hm]
  have hte2 : totalExponent (m * 2 ^ (e - te).toNat) (e - ↑(e - te).toNat) =
      totalExponent m e := totalExponent_mul_pow2 hm _ _
  rw [h1, h2, hte1, hte2]
  change (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy
        (m * 2 ^ (k + (e - ↑k - te).toNat)) .exact >>>
        (te - (e - ↑k - ↑(e - ↑k - te).toNat)).toNat,
      e - ↑k - ↑(e - ↑k - te).toNat + ↑(te - (e - ↑k - ↑(e - ↑k - te).toNat)).toNat) =
    (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy
        (m * 2 ^ (e - te).toNat) .exact >>>
        (te - (e - ↑(e - te).toNat)).toNat,
      e - ↑(e - te).toNat + ↑(te - (e - ↑(e - te).toNat)).toNat)
  by_cases hlt : te ≤ e - ↑k
  · have hsh1 : (te - (e - ↑k - ↑(e - ↑k - te).toNat)).toNat = 0 := by omega
    have hsh2 : (te - (e - ↑(e - te).toNat)).toNat = 0 := by omega
    have he1 : e - ↑k - ↑(e - ↑k - te).toNat = te := by omega
    have he2 : e - ↑(e - te).toNat = te := by omega
    have hk : k + (e - ↑k - te).toNat = (e - te).toNat := by omega
    rw [hk, hsh1, hsh2, he1, he2]
  · have hz1 : (e - ↑k - te).toNat = 0 := by omega
    rw [hz1, Nat.add_zero]
    by_cases hle : te ≤ e
    · have hsh1 : (te - (e - ↑k - ↑(0 : Nat))).toNat = k - (e - te).toNat := by omega
      have hsh2 : (te - (e - ↑(e - te).toNat)).toNat = 0 := by omega
      have he1 : e - ↑k - ↑(0 : Nat) + ↑(k - (e - te).toNat) = te := by omega
      have he2 : e - ↑(e - te).toNat + ↑(0 : Nat) = te := by omega
      have hsplit : m * 2 ^ k = (m * 2 ^ (e - te).toNat) * 2 ^ (k - (e - te).toNat) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [hsh1, hsh2, hsplit, shiftRight_exact_pow2, he1, he2]; rfl
    · have hz2 : (e - te).toNat = 0 := by omega
      have hsh1 : (te - (e - ↑k - ↑(0 : Nat))).toNat = k + (te - e).toNat := by omega
      have hsh2 : (te - (e - ↑(0 : Nat))).toNat = (te - e).toNat := by omega
      have he1 : e - ↑k - ↑(0 : Nat) + ↑(k + (te - e).toNat) = e + ↑(te - e).toNat := by omega
      have he2 : e - ↑(0 : Nat) + ↑(te - e).toNat = e + ↑(te - e).toNat := by omega
      rw [hz2, Nat.pow_zero, Nat.mul_one, hsh1, hsh2, shiftRight_add, shiftRight_exact_pow2,
        he1, he2]

private theorem round_mul_pow2 (spec : Format) (s : UnpackedFloat.Sign) {m : Nat} (hm : 0 < m)
    (k : Nat) (e : Int) :
    UnpackedFloat.round spec s (m * 2 ^ k) (e - k) = UnpackedFloat.round spec s m e := by
  dsimp only [UnpackedFloat.round]
  rw [totalExponent_mul_pow2 hm k e]
  have hst := shiftToTargetExponent_mul_pow2 spec hm k e
  dsimp only at hst
  dsimp only [UnpackedFloat.roundWithAccuracy]
  rw [hst]

private theorem shiftToTargetExponent_fixed (spec : Format) (m : Nat) (e : Int)
    (hfix : spec.targetExponent (totalExponent m e) = e) :
    UnpackedFloat.shiftToTargetExponent spec m e .exact =
      (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m .exact, e) := by
  dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
  rw [hfix, Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]; rfl

private theorem roundWithAccuracy_fixed (spec : Format) (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (hfix : spec.targetExponent (totalExponent m e) = e) :
    UnpackedFloat.roundWithAccuracy spec s m e .exact = .finite s m e hm := by
  unfold UnpackedFloat.roundWithAccuracy
  rw [shiftToTargetExponent_fixed spec m e hfix]
  have hrm : (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m .exact).roundedMantissa = m :=
    rfl
  dsimp only; rw [hrm, shiftToTargetExponent_fixed spec m e hfix]
  have hnz : m ≠ 0 := Nat.ne_of_gt hm
  dsimp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
  exact dite_eq_right (fun hz => absurd hz hnz)

private theorem compare_pos_int_zero {n : Nat} (hpos : 0 < n) : compare (n : Int) 0 = .gt := by
  simp only [Ord.compare, compareOfLessAndEq, show ¬((n : Int) < 0) by omega,
    show (n : Int) ≠ 0 by omega, ↓reduceIte]

private theorem normalize_small_exact (n : Nat) (e : Int) (hpos : 0 < n) (hlt : n < 2 ^ 52)
    (he1 : -1022 ≤ e) (he2 : e ≤ 971) :
    UnpackedFloat.normalize .binary64 (n : Int) e .positive =
      .finite .positive (n * 2 ^ (52 - n.log2)) (e - (52 - n.log2 : Nat))
        (Nat.mul_pos hpos (Nat.two_pow_pos _)) := by
  have hlog : n.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr hlt
  dsimp only [UnpackedFloat.normalize]; rw [compare_pos_int_zero hpos]
  have hnt : (n : Int).toNat = n := rfl
  rw [hnt]
  dsimp only [UnpackedFloat.round, UnpackedFloat.decreaseExponent]
  rw [targetExponent_binary64]
  have hte : max (↑n.log2 + e - 52) (-1074 : Int) = e - ↑(52 - n.log2) := by omega
  have hsh : (e - (e - ↑(52 - n.log2))).toNat = 52 - n.log2 := by omega
  rw [hte, hsh, Nat.shiftLeft_eq]
  have hfix : Format.binary64.targetExponent
      (totalExponent (n * 2 ^ (52 - n.log2)) (e - ↑(52 - n.log2))) = e - ↑(52 - n.log2) := by
    rw [targetExponent_binary64, log2_mul_two_pow hpos]; omega
  exact roundWithAccuracy_fixed .binary64 .positive _ _ _ hfix

private theorem unpack_two32 :
    UnpackedFloat.unpack .binary64 0x41F0000000000000#64 =
      .finite .positive (2 ^ 52) (-20) (Nat.two_pow_pos 52) := by
  dsimp only [UnpackedFloat.unpack]
  have he : UnpackedFloat.unpackExponent (spec := .binary64) 0x41F0000000000000#64 = 1055#11 := rfl
  rw [he]
  simp only [show (1055#11 : BitVec 11) ≠ -1#11 by decide,
    show (1055#11 : BitVec 11) ≠ 0#11 by decide, ↓reduceIte]
  rfl

private theorem unpack_two63 :
    UnpackedFloat.unpack .binary64 0x43E0000000000000#64 =
      .finite .positive (2 ^ 52) 11 (Nat.two_pow_pos 52) := by
  dsimp only [UnpackedFloat.unpack]
  have he : UnpackedFloat.unpackExponent (spec := .binary64) 0x43E0000000000000#64 = 1086#11 := rfl
  rw [he]
  simp only [show (1086#11 : BitVec 11) ≠ -1#11 by decide,
    show (1086#11 : BitVec 11) ≠ 0#11 by decide, ↓reduceIte]
  rfl

private theorem roundWithAccuracy_eq_round_of_le (spec : Format) (s : UnpackedFloat.Sign)
    (m : Nat) (e : Int) (hle : e ≤ spec.targetExponent (totalExponent m e)) :
    UnpackedFloat.roundWithAccuracy spec s m e .exact = UnpackedFloat.round spec s m e := by
  dsimp only [UnpackedFloat.round, UnpackedFloat.decreaseExponent]
  have hz : (e - spec.targetExponent (totalExponent m e)).toNat = 0 := by omega
  rw [hz]; simp

private theorem round_binary64_not_isNaN (s : UnpackedFloat.Sign) (m : Nat) (e : Int) :
    (UnpackedFloat.round .binary64 s m e).isNaN = false := by
  dsimp only [UnpackedFloat.round, UnpackedFloat.roundWithAccuracy]
  split <;> rfl

private theorem fma_finite_pos_pos_pos (spec : Format) (m1 m2 m3 : Nat) (e1 e2 e3 : Int)
    (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3) :
    UnpackedFloat.fma spec (.finite .positive m1 e1 h1) (.finite .positive m2 e2 h2)
      (.finite .positive m3 e3 h3) =
    UnpackedFloat.normalize spec
      ((((m1 * m2) <<< (e1 + e2 - min (e1 + e2) e3).toNat : Nat) : Int) +
        ((m3 <<< (e3 - min (e1 + e2) e3).toNat : Nat) : Int))
      (min (e1 + e2) e3) .positive := rfl

private theorem normalize_ofNat_pos (spec : Format) {n : Nat} (hpos : 0 < n) (e : Int) :
    UnpackedFloat.normalize spec (n : Int) e .positive =
      UnpackedFloat.round spec .positive n e := by
  unfold UnpackedFloat.normalize; rw [compare_pos_int_zero hpos]; rfl

private theorem fma_finite_pos_pos_zero (spec : Format) (m1 m2 : Nat) (e1 e2 : Int)
    (h1 : 0 < m1) (h2 : 0 < m2) (sz : UnpackedFloat.Sign) :
    UnpackedFloat.fma spec (.finite .positive m1 e1 h1) (.finite .positive m2 e2 h2) (.zero sz) =
    UnpackedFloat.roundWithAccuracy spec .positive (m1 * m2) (e1 + e2) .exact := rfl

private theorem fma_hi_two32_lo (hi lo : Nat) (hhi_lt : hi < 2 ^ 32) (hlo_lt : lo < 2 ^ 32) :
    UnpackedFloat.fma .binary64 (UnpackedFloat.ofInt .binary64 (hi : Int))
      (.finite .positive (2 ^ 52) (-20) (Nat.two_pow_pos 52))
      (UnpackedFloat.ofInt .binary64 (lo : Int)) =
    UnpackedFloat.ofInt .binary64 ((hi * 2 ^ 32 + lo : Nat) : Int) := by
  have hlt32_52 : 2 ^ 32 < 2 ^ 52 := Nat.pow_lt_pow_right (by decide) (by decide)
  rcases Nat.eq_zero_or_pos hi with rfl | hhi_pos
  · simp only [Nat.zero_mul, Nat.zero_add, Int.ofNat_zero]
    have hz0 : UnpackedFloat.ofInt .binary64 (0 : Int) = .zero .positive := rfl
    rw [hz0]
    rcases Nat.eq_zero_or_pos lo with rfl | hlo_pos
    · rfl
    · dsimp only [UnpackedFloat.ofInt]
      rw [normalize_small_exact lo 0 hlo_pos (Nat.lt_trans hlo_lt hlt32_52) (by decide) (by decide)]
      rfl
  · have hhi_norm := normalize_small_exact hi 0 hhi_pos (Nat.lt_trans hhi_lt hlt32_52)
      (by decide) (by decide)
    have hhi_log : hi.log2 < 32 := (Nat.log2_lt (Nat.ne_of_gt hhi_pos)).mpr hhi_lt
    let k1 : Nat := 52 - hi.log2
    have hhi_eq : UnpackedFloat.ofInt .binary64 (hi : Int) =
        .finite .positive (hi * 2 ^ k1) (-(k1 : Int))
          (Nat.mul_pos hhi_pos (Nat.two_pow_pos _)) := by
      dsimp only [UnpackedFloat.ofInt]; rw [hhi_norm]; congr 1; exact Int.zero_sub _
    rw [hhi_eq]
    rcases Nat.eq_zero_or_pos lo with rfl | hlo_pos
    · rw [Nat.add_zero]
      have hlo_z : UnpackedFloat.ofInt .binary64 ((0 : Nat) : Int) = .zero .positive := rfl
      rw [hlo_z, fma_finite_pos_pos_zero]
      have hm12 : (hi * 2 ^ k1) * 2 ^ 52 = (hi * 2 ^ 32) * 2 ^ (k1 + 20) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
        congr 2; omega
      have hpos_x : 0 < hi * 2 ^ 32 := Nat.mul_pos hhi_pos (Nat.two_pow_pos 32)
      have he_eq : -(k1 : Int) + (-20) = 0 - ↑(k1 + 20) := by omega
      have hle_te : -(k1 : Int) + (-20) ≤
          Format.binary64.targetExponent
            (totalExponent (hi * 2 ^ k1 * 2 ^ 52) (-(k1 : Int) + (-20))) := by
        rw [hm12, he_eq, totalExponent_mul_pow2 hpos_x, targetExponent_binary64,
          log2_mul_two_pow hhi_pos 32]
        dsimp only [k1]; omega
      rw [roundWithAccuracy_eq_round_of_le .binary64 .positive _ _ hle_te, hm12, he_eq,
        round_mul_pow2 .binary64 .positive hpos_x (k1 + 20) 0]
      exact (normalize_ofNat_pos .binary64 hpos_x 0).symm
    · have hlo_norm := normalize_small_exact lo 0 hlo_pos (Nat.lt_trans hlo_lt hlt32_52)
        (by decide) (by decide)
      have hlo_log : lo.log2 < 32 := (Nat.log2_lt (Nat.ne_of_gt hlo_pos)).mpr hlo_lt
      let k3 : Nat := 52 - lo.log2
      have hlo_eq : UnpackedFloat.ofInt .binary64 (lo : Int) =
          .finite .positive (lo * 2 ^ k3) (-(k3 : Int))
            (Nat.mul_pos hlo_pos (Nat.two_pow_pos _)) := by
        dsimp only [UnpackedFloat.ofInt]; rw [hlo_norm]; congr 1; exact Int.zero_sub _
      rw [hlo_eq, fma_finite_pos_pos_pos]
      let se : Int := min (-(k1 : Int) + (-20)) (-(k3 : Int))
      let sNat : Nat := (-se).toNat
      have hse_eq : se = -(sNat : Int) := by dsimp only [sNat, se]; omega
      have hsh1 : k1 + 52 + (-(k1 : Int) + (-20) - se).toNat = 32 + sNat := by
        dsimp only [sNat, se, k1, k3]; omega
      have hsh3 : k3 + (-(k3 : Int) - se).toNat = sNat := by
        dsimp only [sNat, se, k1, k3]; omega
      have hp1 : ((hi * 2 ^ k1) * 2 ^ 52) <<< (-(k1 : Int) + (-20) - se).toNat =
          (hi * 2 ^ 32) * 2 ^ sNat := by
        rw [Nat.shiftLeft_eq, Nat.mul_assoc hi, ← Nat.pow_add, Nat.mul_assoc hi, ← Nat.pow_add,
          Nat.mul_assoc hi, ← Nat.pow_add, hsh1]
      have hp3 : (lo * 2 ^ k3) <<< (-(k3 : Int) - se).toNat = lo * 2 ^ sNat := by
        rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, hsh3]
      dsimp only [se] at hp1 hp3
      rw [hp1, hp3]
      have hsum_nat : (hi * 2 ^ 32) * 2 ^ sNat + lo * 2 ^ sNat =
          (hi * 2 ^ 32 + lo) * 2 ^ sNat := (Nat.add_mul ..).symm
      have hpos_x : 0 < hi * 2 ^ 32 + lo := Nat.add_pos_right _ hlo_pos
      have hsum_int : ((hi * 2 ^ 32 * 2 ^ sNat : Nat) : Int) + (lo * 2 ^ sNat : Nat) =
          (((hi * 2 ^ 32 + lo) * 2 ^ sNat : Nat) : Int) :=
        (Int.natCast_add _ _).symm.trans (congrArg Nat.cast hsum_nat)
      rw [hsum_int]
      have hse_eq' : min (-(k1 : Int) + (-20)) (-(k3 : Int)) = 0 - ↑sNat := by
        dsimp only [sNat, se] at hse_eq ⊢; omega
      rw [hse_eq', normalize_ofNat_pos .binary64 (Nat.mul_pos hpos_x (Nat.two_pow_pos sNat)),
        UnpackedFloat.ofInt, normalize_ofNat_pos .binary64 hpos_x]
      exact round_mul_pow2 .binary64 .positive hpos_x sNat 0

public theorem uitofp64_fma_exact (x : BitVec 64) :
    sseFma231_64
      (sseCvtSi2Sd (n := .W64) ((x.setWidth 32).setWidth 64))
      (sseCvtSi2Sd (n := .W64) (x >>> 32))
      0x41F0000000000000#64 =
    packFloat .d (UnpackedFloat.ofInt .binary64 x.toNat) := by
  let hi : Nat := x.toNat / 2 ^ 32
  let lo : Nat := x.toNat % 2 ^ 32
  have hhi_lt : hi < 2 ^ 32 := by have := x.isLt; omega
  have hlo_lt : lo < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hx_eq : x.toNat = hi * 2 ^ 32 + lo := by omega
  have hhi_int : (x >>> 32).toInt = (hi : Int) := by
    have hnat : (x >>> 32).toNat = hi := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    rw [BitVec.toInt_eq_toNat_cond, hnat]; split <;> omega
  have hlo_int : ((x.setWidth 32).setWidth 64).toInt = (lo : Int) := by
    have hnat : ((x.setWidth 32).setWidth 64).toNat = lo := by
      simp only [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 32))
        (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [BitVec.toInt_eq_toNat_cond, hnat]; split <;> omega
  have hunpack_small : ∀ n : Nat, n < 2 ^ 32 →
      UnpackedFloat.unpack .binary64
        (UnpackedFloat.pack .binary64 (UnpackedFloat.ofInt .binary64 (n : Int))) =
      UnpackedFloat.ofInt .binary64 (n : Int) := by
    intro n hlt
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rfl
    · have hlt52 : n < 2 ^ 52 := Nat.lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
      have hnorm := normalize_small_exact n 0 hpos hlt52 (by decide) (by decide)
      have hlog : n.log2 < 32 := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr hlt
      dsimp only [UnpackedFloat.ofInt]; rw [hnorm]
      exact unpack_pack_normal_binary64 .positive _ _ _
        (by rw [log2_mul_two_pow hpos]; omega) (by omega) (by omega)
  have hhi_u : UnpackedFloat.unpack .binary64 (sseCvtSi2Sd (n := .W64) (x >>> 32)) =
      UnpackedFloat.ofInt .binary64 (hi : Int) := by
    dsimp only [sseCvtSi2Sd]; rw [hhi_int]; exact hunpack_small hi hhi_lt
  have hlo_u : UnpackedFloat.unpack .binary64
      (sseCvtSi2Sd (n := .W64) ((x.setWidth 32).setWidth 64)) =
      UnpackedFloat.ofInt .binary64 (lo : Int) := by
    dsimp only [sseCvtSi2Sd]; rw [hlo_int]; exact hunpack_small lo hlo_lt
  have hnan_of : ∀ n : Nat, (UnpackedFloat.ofInt .binary64 (n : Int)).isNaN = false := by
    intro n; rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rfl
    · dsimp only [UnpackedFloat.ofInt, UnpackedFloat.normalize]
      rw [compare_pos_int_zero hpos]; exact round_binary64_not_isNaN .positive n 0
  have hnan_c :
      (sseCvtSi2Sd (n := .W64) ((x.setWidth 32).setWidth 64)).toFloat64.isNaN = false := by
    rw [toFloat64_isNaN_eq]; dsimp only [isFloatNaN, unpackFloat, Fmt.format, BitVec.cast_eq]
    rw [hlo_u]; exact hnan_of lo
  have hnan_a : (sseCvtSi2Sd (n := .W64) (x >>> 32)).toFloat64.isNaN = false := by
    rw [toFloat64_isNaN_eq]; dsimp only [isFloatNaN, unpackFloat, Fmt.format, BitVec.cast_eq]
    rw [hhi_u]; exact hnan_of hi
  have hnan_b : (0x41F0000000000000#64 : BitVec 64).toFloat64.isNaN = false := by
    rw [toFloat64_isNaN_eq]; dsimp only [isFloatNaN, unpackFloat, Fmt.format, BitVec.cast_eq]
    rw [unpack_two32]; rfl
  dsimp only [sseFma231_64]
  rw [hnan_c, hnan_a, hnan_b, hhi_u, hlo_u, unpack_two32]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [fma_hi_two32_lo hi lo hhi_lt hlo_lt, ← hx_eq, hnan_of x.toNat]
  rfl

private theorem unpacked_binary64_bounds (a : BitVec 64) (s : UnpackedFloat.Sign)
    (m : Nat) (e : Int) (hm : 0 < m)
    (hu : UnpackedFloat.unpack .binary64 a = .finite s m e hm) :
    (e = -1074 ∧ m < 2 ^ 52) ∨ (2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971) := by
  dsimp only [UnpackedFloat.unpack] at hu
  by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) a = -1#11
  · simp only [eq_true h1, ↓reduceIte] at hu
    by_cases hm0 : UnpackedFloat.unpackMantissa (spec := .binary64) a = 0#52 <;>
      simp [hm0] at hu
  · simp only [eq_false h1, ↓reduceIte] at hu
    by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) a = 0#11
    · simp only [eq_true h0, ↓reduceIte] at hu
      by_cases hm0 : UnpackedFloat.unpackMantissa (spec := .binary64) a = 0#52
      · simp [hm0] at hu
      · simp only [hm0, ↓reduceDIte, UnpackedFloat.finite.injEq] at hu
        obtain ⟨_, rfl, rfl⟩ := hu
        left; refine ⟨?_, (UnpackedFloat.unpackMantissa (spec := .binary64) a).isLt⟩
        rw [h0]; decide
    · simp only [eq_false h0, ↓reduceIte, UnpackedFloat.finite.injEq] at hu
      obtain ⟨_, rfl, rfl⟩ := hu
      right
      have hge : 2 ^ 52 ≤
          (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat := by
        have h52_bit :
            (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).getLsbD 52 =
              true := by
          rw [BitVec.getLsbD_append]; simp
        rcases Nat.lt_or_ge
            (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat
            (2 ^ 52) with hlt | h
        · have hsh :
              (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat >>>
                52 = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          have hfalse :
              (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).getLsbD 52 =
                false := by
            unfold BitVec.getLsbD Nat.testBit; rw [hsh]; decide
          rw [hfalse] at h52_bit; exact absurd h52_bit Bool.false_ne_true
        · exact h
      have hlt :
          (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).toNat < 2 ^ 53 :=
        (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) a : BitVec 53).isLt
      have he_lt : (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat < 2047 := by
        have h2048 : (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat < 2 ^ 11 :=
          (UnpackedFloat.unpackExponent (spec := .binary64) a).isLt
        have hne : (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat ≠ 2047 :=
          fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      have he_pos : 1 ≤ (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat := by
        have hne : (UnpackedFloat.unpackExponent (spec := .binary64) a).toNat ≠ 0 :=
          fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      refine ⟨hge, hlt, ?_, ?_⟩ <;>
        change _ ≤ _ <;>
        (dsimp only [Format.binary64, Format.exponentBias]; omega)

private theorem sseTruncToInt_normalize_11 (d : Nat) (hd_lt : d < 2 ^ 52) :
    sseTruncToInt (UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 (UnpackedFloat.normalize .binary64 (d : Int) 11 .positive))) =
    some ((d * 2 ^ 11 : Nat) : Int) := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hz : UnpackedFloat.normalize .binary64 ((0 : Nat) : Int) 11 .positive =
        .zero .positive := rfl
    rw [hz, Nat.zero_mul]; dsimp only [UnpackedFloat.pack]
    rw [unpack_packedZero_binary64]; rfl
  · have hnorm := normalize_small_exact d 11 hdpos hd_lt (by omega) (by omega)
    have hdlog : d.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt hdpos)).mpr hd_lt
    rw [hnorm, unpack_pack_normal_binary64 .positive _ _ _
      (by rw [log2_mul_two_pow hdpos]; omega) (by omega) (by omega)]
    dsimp only [sseTruncToInt]
    by_cases hk11 : 52 - d.log2 ≤ 11
    · rw [ite_eq_left (show (0 : Int) ≤ 11 - ↑(52 - d.log2) by omega)]
      rw [Nat.mul_assoc, ← Nat.pow_add,
        show (52 - d.log2) + (11 - ↑(52 - d.log2) : Int).toNat = 11 by omega]
    · rw [ite_eq_right (show ¬((0 : Int) ≤ 11 - ↑(52 - d.log2)) by omega)]
      have hsplit : d * 2 ^ (52 - d.log2) = (d * 2 ^ 11) * 2 ^ (52 - d.log2 - 11) := by
        rw [Nat.mul_assoc, ← Nat.pow_add,
          show 11 + (52 - d.log2 - 11) = 52 - d.log2 by omega]
      rw [show (-(11 - ↑(52 - d.log2) : Int)).toNat = 52 - d.log2 - 11 by omega, hsplit,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

private theorem xor_msb64_of_lt63 (d m : Nat) (hd_lt : d < 2 ^ 52) (hm_eq : m = d + 2 ^ 52) :
    BitVec.ofInt 64 ((d * 2 ^ 11 : Nat) : Int) ^^^ 0x8000000000000000#64 =
      BitVec.ofInt 64 ((m * 2 ^ 11 : Nat) : Int) := by
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  have hd_lt63 : d * 2 ^ 11 < 2 ^ 63 := by
    have : d * 2 ^ 11 < 2 ^ 52 * 2 ^ 11 := Nat.mul_lt_mul_of_pos_right hd_lt (Nat.two_pow_pos 11)
    omega
  have hm_eq_sum : m * 2 ^ 11 = d * 2 ^ 11 + 2 ^ 63 := by rw [hm_eq]; omega
  rw [hm_eq_sum]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and]
  have hmsb_nat : (0x8000000000000000 : Nat) = 2 ^ 63 := rfl
  change ((d * 2 ^ 11).testBit i ^^ (0x8000000000000000 : Nat).testBit i) =
    (d * 2 ^ 11 + 2 ^ 63).testBit i
  rw [hmsb_nat, Nat.testBit_two_pow]
  by_cases h63 : i = 63
  · subst h63
    simp only [decide_true, Bool.xor_true]
    have h0 : (d * 2 ^ 11).testBit 63 = false := by
      unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hd_lt63]; rfl
    have h1 : (d * 2 ^ 11 + 2 ^ 63).testBit 63 = true := by
      unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow,
        show (d * 2 ^ 11 + 2 ^ 63) / 2 ^ 63 = 1 by omega]; rfl
    rw [h0, h1]; rfl
  · simp only [show 63 ≠ i by omega, decide_false, Bool.xor_false]
    unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have h2split : 2 ^ 63 = 2 ^ (63 - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (d * 2 ^ 11 + 2 ^ 63) / 2 ^ i = d * 2 ^ 11 / 2 ^ i + 2 ^ (63 - i) := by
      rw [h2split, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have heven : 2 ^ (63 - i) = 2 * 2 ^ (62 - i) := by
      rw [show 63 - i = (62 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv, heven, Nat.and_comm 1, Nat.and_comm 1,
      Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]

private theorem sseCvtTsd2Si_W64_of_trunc (b : BitVec 64) (z : Int)
    (ht : sseTruncToInt (UnpackedFloat.unpack .binary64 b) = some z)
    (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < (2 ^ 63 : Int)) :
    sseCvtTsd2Si .W64 b = BitVec.ofInt 64 z := by
  unfold sseCvtTsd2Si; rw [ht]; exact ite_eq_left ⟨hlo, hhi⟩

public theorem fptoui64_branchless_exact (a : BitVec 64) (z : Int)
    (ht : truncToInt (unpackFloat .d a) = some z) (hz0 : 0 ≤ z) (hz1 : z < 2 ^ 64) :
    (if CondCode.nc.interp (sseUcomisdFlags a 0x43E0000000000000#64) then
      sseCvtTsd2Si .W64 (sseBinOp64 (· - ·) a 0x43E0000000000000#64) ^^^ 0x8000000000000000#64
    else
      sseCvtTsd2Si .W64 a) = BitVec.ofInt 64 z := by
  have htu : sseTruncToInt (UnpackedFloat.unpack .binary64 a) = some z := by
    rw [sseTruncToInt_eq_truncToInt]; exact ht
  by_cases hlt63 : z < 2 ^ 63
  · have hcf : CondCode.nc.interp (sseUcomisdFlags a 0x43E0000000000000#64) = false := by
      dsimp only [sseUcomisdFlags]; rw [unpack_two63]
      cases hu : UnpackedFloat.unpack .binary64 a with
      | notANumber | infinity _ => rw [hu] at htu; cases htu
      | zero _ => rfl
      | finite s m e hm =>
        cases s with
        | negative => rfl
        | positive =>
          rcases unpacked_binary64_bounds a .positive m e hm hu with ⟨rfl, _⟩ | ⟨hge, _, _, _⟩
          · dsimp only [UnpackedFloat.compare]; rfl
          · have he_lt : e < 11 := by
              by_cases hlt11 : e < 11
              · exact hlt11
              · rw [hu] at htu; dsimp only [sseTruncToInt] at htu
                simp only [show 0 ≤ e by omega, ↓reduceIte, Option.some.injEq] at htu
                have hp : 2 ^ 11 ≤ 2 ^ e.toNat := Nat.pow_le_pow_right (by decide) (by omega)
                have hmul : 2 ^ 52 * 2 ^ 11 ≤ m * 2 ^ e.toNat := Nat.mul_le_mul hge hp
                omega
            have hcmp : compare e 11 = .lt := by
              simp only [Ord.compare, compareOfLessAndEq, he_lt, ↓reduceIte]
            dsimp only [UnpackedFloat.compare]; rw [hcmp]; rfl
    rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [sseCvtTsd2Si, Width.bits]; rw [htu]
    have hrange : -(2 ^ (64 - 1) : Int) ≤ z ∧ z < (2 ^ (64 - 1) : Int) := by omega
    simp only [hrange, and_self, ↓reduceIte]
  · have hz_ge : 2 ^ 63 ≤ z := by omega
    cases hu : UnpackedFloat.unpack .binary64 a with
    | notANumber | infinity _ => rw [hu] at htu; cases htu
    | zero _ => rw [hu] at htu; cases htu; omega
    | finite s m e hm =>
      cases s with
      | negative =>
        rw [hu] at htu; dsimp only [sseTruncToInt] at htu; cases htu; omega
      | positive =>
        have hbd := unpacked_binary64_bounds a .positive m e hm hu
        have he11 : e = 11 ∧ 2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ z = (m * 2 ^ 11 : Nat) := by
          rw [hu] at htu; dsimp only [sseTruncToInt] at htu
          rcases hbd with ⟨rfl, hmlt⟩ | ⟨hge, hlt53, _, _⟩
          · simp only [show ¬(0 : Int) ≤ -1074 by omega, ↓reduceIte, Option.some.injEq] at htu
            have hpow : 2 ^ 52 ≤ 2 ^ (-(-1074 : Int)).toNat :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hdiv : m / 2 ^ (-(-1074 : Int)).toNat = 0 :=
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hmlt hpow)
            rw [hdiv] at htu; omega
          · by_cases he0 : 0 ≤ e
            · simp only [he0, ↓reduceIte, Option.some.injEq] at htu
              have hen : e.toNat = 11 := by
                rcases Nat.lt_trichotomy e.toNat 11 with hlt11 | h11 | hgt11
                · have hp : 2 ^ e.toNat ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
                  have hm1 : m * 2 ^ e.toNat < 2 ^ 53 * 2 ^ 10 :=
                    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt53 (Nat.two_pow_pos _))
                      (Nat.mul_le_mul_left _ hp)
                  omega
                · exact h11
                · have hp : 2 ^ 12 ≤ 2 ^ e.toNat := Nat.pow_le_pow_right (by decide) (by omega)
                  have hm1 : 2 ^ 52 * 2 ^ 12 ≤ m * 2 ^ e.toNat := Nat.mul_le_mul hge hp
                  omega
              exact ⟨by omega, hge, hlt53, by rw [← htu, hen]⟩
            · simp only [he0, ↓reduceIte, Option.some.injEq] at htu
              have hdiv : m / 2 ^ (-e).toNat ≤ m := Nat.div_le_self _ _
              omega
        obtain ⟨rfl, hge52, hlt53, hz_eq⟩ := he11
        have hcf : CondCode.nc.interp (sseUcomisdFlags a 0x43E0000000000000#64) = true := by
          dsimp only [sseUcomisdFlags]; rw [hu, unpack_two63]
          dsimp only [UnpackedFloat.compare]
          have h11 : compare (11 : Int) 11 = .eq := rfl
          rw [h11]; dsimp only [Ordering.then]; simp only [Ord.compare, compareOfLessAndEq]
          by_cases hmeq : m = 2 ^ 52
          · simp only [hmeq, Nat.lt_irrefl, ↓reduceIte]; rfl
          · simp only [show ¬(m < 2 ^ 52) by omega, hmeq, ↓reduceIte]; rfl
        rw [hcf]; simp only [↓reduceIte]
        have hsub_bits : sseBinOp64 (· - ·) a 0x43E0000000000000#64 =
            UnpackedFloat.pack .binary64
              (UnpackedFloat.normalize .binary64 (((m - 2 ^ 52 : Nat) : Int)) 11 .positive) := by
          have hna : isFloatNaN .d a = false := by
            dsimp only [isFloatNaN, unpackFloat, Fmt.format, BitVec.cast_eq]; rw [hu]; rfl
          have hnb : isFloatNaN .d 0x43E0000000000000#64 = false := by
            dsimp only [isFloatNaN, unpackFloat, Fmt.format, BitVec.cast_eq]
            rw [unpack_two63]; rfl
          have hsub_u : UnpackedFloat.sub .binary64 (UnpackedFloat.unpack .binary64 a)
              (UnpackedFloat.unpack .binary64 0x43E0000000000000#64) =
              UnpackedFloat.normalize .binary64 (((m - 2 ^ 52 : Nat) : Int)) 11 .positive := by
            rw [hu, unpack_two63]
            dsimp only [UnpackedFloat.sub, UnpackedFloat.decreaseExponent, UnpackedFloat.Sign.apply]
            have hmin : min (11 : Int) 11 = 11 := rfl
            rw [hmin]; simp only [Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero]
            congr 1; omega
          dsimp only [sseBinOp64]
          rw [toFloat64_isNaN_eq a, toFloat64_isNaN_eq 0x43E0000000000000#64, hna, hnb]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hpack : (a.toFloat64 - (0x43E0000000000000#64 : BitVec 64).toFloat64).toBitVec =
              UnpackedFloat.pack .binary64
                (UnpackedFloat.normalize .binary64 (((m - 2 ^ 52 : Nat) : Int)) 11 .positive) := by
            change UnpackedFloat.pack .binary64
              (UnpackedFloat.sub .binary64 a.toFloat64.toModel.unpack
                (0x43E0000000000000#64 : BitVec 64).toFloat64.toModel.unpack) = _
            rw [toFloat64_toModel_unpack a hna, toFloat64_toModel_unpack _ hnb]
            exact congrArg (UnpackedFloat.pack .binary64) hsub_u
          have hnan_r : (a.toFloat64 - (0x43E0000000000000#64 : BitVec 64).toFloat64).isNaN =
              false := by
            dsimp only [Float.isNaN, Float.Model.isNaN, Float.Model.unpack]
            change UnpackedFloat.isNaN (UnpackedFloat.unpack .binary64 (_ : Float).toBitVec) = false
            rw [hpack, isNaN_unpack_pack_binary64]
            rcases Nat.eq_zero_or_pos (m - 2 ^ 52) with hd0 | hdpos
            · rw [hd0]; rfl
            · rw [normalize_small_exact (m - 2 ^ 52) 11 hdpos (by omega) (by omega) (by omega)]
              rfl
          rw [hnan_r]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hpack
        rw [hsub_bits]
        have hd_lt : m - 2 ^ 52 < 2 ^ 52 := by omega
        have hd_lt63 : (m - 2 ^ 52) * 2 ^ 11 < 2 ^ 63 := by
          have : (m - 2 ^ 52) * 2 ^ 11 < 2 ^ 52 * 2 ^ 11 :=
            Nat.mul_lt_mul_of_pos_right hd_lt (Nat.two_pow_pos 11)
          omega
        rw [sseCvtTsd2Si_W64_of_trunc _ _ (sseTruncToInt_normalize_11 _ hd_lt)
          (by omega) (by omega), hz_eq]
        exact xor_msb64_of_lt63 (m - 2 ^ 52) m hd_lt (by omega)

/-- Single-lane `vcvtps2pd` (`binary32 → binary64`) refines `convertFloat .s .d` for all inputs
(normals, subnormals, `±0.0`, `±∞`, and quieted NaNs). -/
public theorem sseCvtPs2PdLane_sound (a : BitVec 32) {P : BitVec 64 → Prop}
    (hw : convertFloat .s .d a P) : P (sseCvtPs2PdLane a) := by
  dsimp only [convertFloat, sseCvtPs2PdLane, unpackFloat, packFloat, Fmt.format, BitVec.cast_eq]
    at hw ⊢
  cases hu : UnpackedFloat.unpack .binary32 a with
  | notANumber =>
    simp only [hu] at hw
    apply hw
    simp only [isFloatNaN, unpackFloat, Fmt.format, BitVec.cast_eq]
    unfold UnpackedFloat.unpack
    have hexp : UnpackedFloat.unpackExponent (spec := .binary64)
        (((a.extractLsb' 31 1).setWidth 64 <<< 63) ||| 0x7ff8000000000000#64 |||
          ((a.extractLsb' 0 22).setWidth 64 <<< 29)) = -1#11 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi11 : i < 11 := hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · simp [UnpackedFloat.unpackExponent]
      · omega
    have hman : UnpackedFloat.unpackMantissa (spec := .binary64)
        (((a.extractLsb' 31 1).setWidth 64 <<< 63) ||| 0x7ff8000000000000#64 |||
          ((a.extractLsb' 0 22).setWidth 64 <<< 29)) ≠ 0#52 := by
      intro hz; have h51 := congrArg (fun bv : BitVec 52 => bv.getLsbD 51) hz
      simp [UnpackedFloat.unpackMantissa] at h51
    simp only [hexp, hman, ↓reduceIte]; rfl
  | finite _ _ _ _ | infinity _ | zero _ =>
    simp only [hu] at hw; exact hw

end LeanQbe.T.Amd64
