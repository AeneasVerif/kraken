module

public import LeanQbe.T.Amd64.IselVecLemmas1

/-!
# SysV x64 Vector Target Verification — Part 2

* Pure `Float32.Model` / `sseBinOp` ↔ `liftFloatRel2` (`v4f32`) soundness (`addps`/`subps`).
* Balanced `32`-bit SIMD vector & shuffle `BitVec` bridges (`vpaddd`, `vpternlogd`, `vprord`,
  `vpsrld`, `pshufd`, `pshufb`, `palignr`, `pblendw`, `mkpair`/`unpair`).
* Single-instruction `Directive.FallsTo` lemmas and `x64Emit*` weak-precondition combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std Kraken.X64
open scoped LeanQbe.T.Amd64.IselStep

/-! ## 1. `Float32.Model` / `sseBinOp` soundness (`addps`, `subps` on `v4f32`) -/

section FloatBridge

open Float.Model

private theorem extractLsb'_append_lo {w1 w2 : Nat} (hi : BitVec w2) (lo : BitVec w1) :
    (hi ++ lo).extractLsb' 0 w1 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, ↓reduceIte]

private theorem extractLsb'_append_ge {w1 w2 k m : Nat} (hi : BitVec w2) (lo : BitVec w1) :
    (hi ++ lo).extractLsb' (w1 + k) m = hi.extractLsb' k m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have hge : ¬(w1 + (k + i) < w1) := Nat.not_lt.mpr (Nat.le_add_right w1 _)
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, BitVec.getLsbD_append,
    Nat.add_assoc, hge, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extractLsb'_append_hi {w1 w2 : Nat} (hi : BitVec w2) (lo : BitVec w1) :
    (hi ++ lo).extractLsb' w1 w2 = hi := by
  have h := extractLsb'_append_ge (k := 0) (m := w2) hi lo
  rw [Nat.add_zero] at h; rw [h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi', decide_true, Bool.true_and]

private theorem append_extractLsb'_eq {w1 w2 : Nat} (a : BitVec (w2 + w1)) :
    a.extractLsb' w1 w2 ++ a.extractLsb' 0 w1 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases hlt : i < w1
  · simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb', Nat.zero_add,
      decide_true, Bool.true_and]
  · have hle := Nat.le_of_not_lt hlt
    have hsub : i - w1 < w2 := Nat.sub_lt_left_of_lt_add hle (Nat.add_comm w1 w2 ▸ hi)
    simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and,
      Nat.add_sub_of_le hle]

private theorem sign_toBitVec_ofBitVec (b : BitVec 1) :
    (UnpackedFloat.Sign.ofBitVec b).toBitVec = b := by
  by_cases h : b = 0#1
  · subst h; rfl
  · have h1 : b = 1#1 := BitVec.eq_of_toNat_eq (by
      have h0 : b.toNat ≠ 0 := fun ht => h (BitVec.eq_of_toNat_eq ht)
      exact Nat.le_antisymm (Nat.le_of_lt_succ b.isLt) (Nat.pos_of_ne_zero h0))
    subst h1; rfl

private theorem unpackExponent_packComponents_binary32 (s : UnpackedFloat.Sign)
    (e : BitVec 8) (m : BitVec 23) :
    UnpackedFloat.unpackExponent (spec := .binary32)
      (UnpackedFloat.packComponents .binary32 s e m) = e := by
  dsimp only [UnpackedFloat.unpackExponent, UnpackedFloat.packComponents]
  exact (extractLsb'_append_ge (k := 0) (m := 8) (s.toBitVec ++ e) m).trans
    (extractLsb'_append_lo s.toBitVec e)

private theorem unpack_not_isNaN_of_exp_ne {b : BitVec 32}
    (h : UnpackedFloat.unpackExponent (spec := .binary32) b ≠ -1#8) :
    (UnpackedFloat.unpack .binary32 b).isNaN = false := by
  dsimp only [UnpackedFloat.unpack]
  simp only [h, ↓reduceIte]
  by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary32) b = 0#8 <;>
    simp only [h0, ↓reduceIte]
  · by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary32) b = 0#23 <;>
      simp only [hm] <;> rfl
  · rfl

private theorem packComponents_unpack_eq (a : BitVec 32) :
    UnpackedFloat.packComponents .binary32
      (UnpackedFloat.Sign.ofBitVec (UnpackedFloat.unpackSign (spec := .binary32) a))
      (UnpackedFloat.unpackExponent (spec := .binary32) a)
      (UnpackedFloat.unpackMantissa (spec := .binary32) a) = a := by
  dsimp only [UnpackedFloat.packComponents, UnpackedFloat.unpackSign, UnpackedFloat.unpackExponent,
    UnpackedFloat.unpackMantissa]
  rw [sign_toBitVec_ofBitVec]
  have h1 : a.extractLsb' 31 1 ++ a.extractLsb' 23 8 = a.extractLsb' 23 9 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases hlt : i < 8
    · simp only [hlt, ↓reduceIte, hi, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb']
    · have hi8 : i = 8 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt)
      subst hi8; simp only [show ¬(8 < 8) from by decide, ↓reduceIte, BitVec.getLsbD_extractLsb',
        show 8 - 8 < 1 from by decide, hi, decide_true, Bool.true_and]
  rw [h1]; exact append_extractLsb'_eq (w1 := 23) (w2 := 9) a

private theorem unpack_notANumber_of_packedNaN :
    UnpackedFloat.unpack .binary32 (UnpackedFloat.packedNaN .binary32) = .notANumber := rfl

private theorem unpack_packedInfinity (s : UnpackedFloat.Sign) :
    UnpackedFloat.unpack .binary32 (UnpackedFloat.packedInfinity .binary32 s) = .infinity s := by
  cases s <;> rfl

private theorem unpack_packedZero (s : UnpackedFloat.Sign) :
    UnpackedFloat.unpack .binary32 (UnpackedFloat.packedZero .binary32 s) = .zero s := by
  cases s <;> rfl

private theorem isNaN_unpack_pack_binary32 (u : UnpackedFloat) :
    (UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32 u)).isNaN = u.isNaN := by
  cases u with
  | notANumber => dsimp only [UnpackedFloat.pack]; rw [unpack_notANumber_of_packedNaN]
  | infinity s => dsimp only [UnpackedFloat.pack]; rw [unpack_packedInfinity]
  | zero s => dsimp only [UnpackedFloat.pack]; rw [unpack_packedZero]
  | finite s m e hm =>
    dsimp only [UnpackedFloat.pack]
    by_cases hinf : 2 ^ Format.binary32.exponentBits ≤
        (e + ↑Format.binary32.exponentBias + ↑Format.binary32.mantissaBitsWithoutImplicit).toNat + 1
    · simp only [eq_true hinf, ↓reduceIte, unpack_packedInfinity]; rfl
    · simp only [eq_false hinf, ↓reduceIte]
      by_cases hm24 : m.log2 + 1 = Format.binary32.mantissaBits
      · simp only [eq_true hm24, ↓reduceIte]
        refine unpack_not_isNaN_of_exp_ne ?_
        rw [unpackExponent_packComponents_binary32]; intro h
        have hv := congrArg BitVec.toNat h
        have hlt : (e + ↑Format.binary32.exponentBias + ↑(23 : Nat)).toNat < 255 :=
          Nat.lt_of_succ_lt_succ (Nat.lt_of_not_ge hinf)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))] at hv
        exact Nat.ne_of_lt hlt hv
      · simp only [eq_false hm24, ↓reduceIte]
        refine unpack_not_isNaN_of_exp_ne ?_
        rw [unpackExponent_packComponents_binary32]; decide

private theorem pack_unpack_of_not_isNaN (a : BitVec 32)
    (hna : (UnpackedFloat.unpack .binary32 a).isNaN = false) :
    UnpackedFloat.pack .binary32 (UnpackedFloat.unpack .binary32 a) = a := by
  unfold UnpackedFloat.unpack at hna ⊢
  by_cases hexp1 : UnpackedFloat.unpackExponent (spec := .binary32) a = -1#8
  · by_cases hman0 : UnpackedFloat.unpackMantissa (spec := .binary32) a = 0#23
    · simp only [eq_true hexp1, eq_true hman0, ↓reduceIte]
      dsimp only [UnpackedFloat.pack, UnpackedFloat.packedInfinity]
      have h := packComponents_unpack_eq a; rwa [hexp1, hman0] at h
    · simp only [hexp1, hman0, ↓reduceIte] at hna
      dsimp only [UnpackedFloat.isNaN] at hna; cases hna
  · by_cases hexp0 : UnpackedFloat.unpackExponent (spec := .binary32) a = 0#8
    · by_cases hman0 : UnpackedFloat.unpackMantissa (spec := .binary32) a = 0#23
      · simp only [eq_false hexp1, eq_true hexp0, eq_true hman0, ↓reduceIte]
        dsimp only [UnpackedFloat.pack, UnpackedFloat.packedZero]
        have h := packComponents_unpack_eq a; rwa [hexp0, hman0] at h
      · simp only [eq_false hexp1, eq_true hexp0, ↓reduceIte, hman0, ↓reduceDIte]
        dsimp only [UnpackedFloat.pack]
        have hnz : (UnpackedFloat.unpackMantissa (spec := .binary32) a).toNat ≠ 0 :=
          fun h => hman0 (BitVec.eq_of_toNat_eq (by simpa using h))
        have hlog : (UnpackedFloat.unpackMantissa (spec := .binary32) a).toNat.log2 < 23 :=
          (Nat.log2_lt hnz).mpr (UnpackedFloat.unpackMantissa (spec := .binary32) a).isLt
        have hbi : (↑(UnpackedFloat.unpackExponent (spec := .binary32) a).toNat -
            (↑Format.binary32.exponentBias + ↑(23 : Nat)) +
            1 + ↑Format.binary32.exponentBias + ↑(23 : Nat) : Int).toNat = 1 := by
          rw [hexp0]; decide
        have hne24 : ¬((UnpackedFloat.unpackMantissa (spec := .binary32) a).toNat.log2 + 1 =
            Format.binary32.mantissaBits) := Nat.ne_of_lt (Nat.succ_lt_succ hlog)
        rw [hbi]
        simp only [show ¬(2 ^ 8 ≤ (1 : Nat) + 1) from by decide, eq_false hne24, ↓reduceIte,
          show BitVec.ofNat Format.binary32.mantissaBitsWithoutImplicit
            (UnpackedFloat.unpackMantissa (spec := .binary32) a).toNat =
            UnpackedFloat.unpackMantissa (spec := .binary32) a from BitVec.eq_of_toNat_eq (by simp)]
        have h := packComponents_unpack_eq a; rwa [hexp0] at h
    · simp only [eq_false hexp1, eq_false hexp0, ↓reduceIte]
      dsimp only [UnpackedFloat.pack]
      have hbi_eq : (↑(UnpackedFloat.unpackExponent (spec := .binary32) a).toNat -
          (↑Format.binary32.exponentBias + ↑(23 : Nat)) +
          ↑Format.binary32.exponentBias + ↑(23 : Nat) : Int).toNat =
          (UnpackedFloat.unpackExponent (spec := .binary32) a).toNat := by
        have hadd : ∀ (x : Nat), ((x : Int) - (127 + 23) + 127 + 23).toNat = x := fun x => by
          rw [Int.add_assoc, Int.sub_add_cancel]; rfl
        exact hadd _
      have hexp_lt : (UnpackedFloat.unpackExponent (spec := .binary32) a).toNat < 255 :=
        Nat.lt_of_le_of_ne
          (Nat.le_of_lt_succ (UnpackedFloat.unpackExponent (spec := .binary32) a).isLt)
          fun h => hexp1 (BitVec.eq_of_toNat_eq (by simpa using h))
      let m24 : BitVec 24 := 1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary32) a
      have h23_bit : m24.getLsbD 23 = true := by
        dsimp only [m24]; rw [BitVec.getLsbD_append]; simp
      have hge : 2 ^ 23 ≤ m24.toNat := by
        rcases Nat.lt_or_ge m24.toNat (2 ^ 23) with hlt | h
        · have hsh : m24.toNat >>> 23 = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          have hfalse : m24.getLsbD 23 = false := by
            unfold BitVec.getLsbD Nat.testBit; rw [hsh]; decide
          exact absurd (hfalse ▸ h23_bit) Bool.false_ne_true
        · exact h
      have hnz24 : m24.toNat ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge)
      have hlog_ge : 23 ≤ m24.toNat.log2 := (Nat.le_log2 hnz24).mpr hge
      have hlog_lt : m24.toNat.log2 < 24 := (Nat.log2_lt hnz24).mpr m24.isLt
      have heq24 : m24.toNat.log2 + 1 = Format.binary32.mantissaBits :=
        congrArg Nat.succ (Nat.le_antisymm (Nat.le_of_lt_succ hlog_lt) hlog_ge)
      have hnot_inf : ¬(2 ^ 8 ≤ (UnpackedFloat.unpackExponent (spec := .binary32) a).toNat + 1) :=
        Nat.not_le.mpr (Nat.succ_lt_succ hexp_lt)
      dsimp only [m24] at heq24
      rw [hbi_eq]
      simp only [hnot_inf, eq_true heq24, ↓reduceIte]
      have hexp_eq : BitVec.ofNat 8 (UnpackedFloat.unpackExponent (spec := .binary32) a).toNat =
          UnpackedFloat.unpackExponent (spec := .binary32) a := BitVec.eq_of_toNat_eq (by simp)
      have hman_eq : BitVec.ofNat 23 m24.toNat =
          UnpackedFloat.unpackMantissa (spec := .binary32) a := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [m24, BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_append,
          hi, decide_true, Bool.true_and, ↓reduceIte]
      rw [hexp_eq, hman_eq, packComponents_unpack_eq]

private theorem isFloatNaN_quiet (a : BitVec 32) (h : isFloatNaN .s a = true) :
    isFloatNaN .s (a ||| 0x400000#32) = true := by
  simp only [isFloatNaN, unpackFloat, Fmt.format, BitVec.cast_eq] at h ⊢
  unfold UnpackedFloat.unpack at h ⊢
  by_cases hexp : UnpackedFloat.unpackExponent (spec := .binary32) a = -1#8
  · have hexp' : UnpackedFloat.unpackExponent (spec := .binary32) (a ||| 0x400000#32) = -1#8 := by
      rw [← hexp]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h0 : (0x400000#32 : BitVec 32).getLsbD (23 + i) = false := by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 8 i))
      simp only [UnpackedFloat.unpackExponent, BitVec.getLsbD_extractLsb', hi, decide_true,
        Bool.true_and, BitVec.getLsbD_or, h0, Bool.or_false]
    have hman' : UnpackedFloat.unpackMantissa (spec := .binary32) (a ||| 0x400000#32) ≠ 0#23 := by
      intro hz; have h22 := congrArg (fun bv : BitVec 23 => bv.getLsbD 22) hz
      simp [UnpackedFloat.unpackMantissa] at h22
    simp only [hexp', hman', ↓reduceIte]; rfl
  · simp only [eq_false hexp, ↓reduceIte] at h
    by_cases hexp0 : UnpackedFloat.unpackExponent (spec := .binary32) a = 0#8
    · simp only [eq_true hexp0, ↓reduceIte] at h
      by_cases hman0 : UnpackedFloat.unpackMantissa (spec := .binary32) a = 0#23 <;>
        simp only [hman0] at h <;> (dsimp only [UnpackedFloat.isNaN] at h; cases h)
    · simp only [eq_false hexp0, ↓reduceIte] at h; dsimp only [UnpackedFloat.isNaN] at h; cases h

private theorem toFloat32_isNaN_eq (a : BitVec 32) :
    a.toFloat32.isNaN = isFloatNaN .s a := by
  dsimp only [BitVec.toFloat32, Float32.isNaN, Float32.Model.isNaN, Float32.Model.unpack,
    isFloatNaN, unpackFloat]
  exact isNaN_unpack_pack_binary32 (UnpackedFloat.unpack .binary32 a)

private theorem toFloat32_toModel_unpack (a : BitVec 32) (h : isFloatNaN .s a = false) :
    a.toFloat32.toModel.unpack = unpackFloat .s a := by
  dsimp only [BitVec.toFloat32, Float32.Model.unpack, unpackFloat]
  change UnpackedFloat.unpack .binary32
    (UnpackedFloat.pack .binary32 (UnpackedFloat.unpack .binary32 a)) = _
  rw [pack_unpack_of_not_isNaN a h]; rfl

private theorem sseBinOp_floatResultWp (op : Float32 → Float32 → Float32)
    (mop : Float.Model.Format → UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (hop_bits : ∀ x y : Float32, (op x y).toBitVec =
      UnpackedFloat.pack .binary32 (mop .binary32 x.toModel.unpack y.toModel.unpack))
    (hop_nanL : ∀ y : UnpackedFloat, mop .binary32 .notANumber y = .notANumber)
    (hop_nanR : ∀ x : UnpackedFloat, mop .binary32 x .notANumber = .notANumber)
    (a b : BitVec 32) (k : BitVec 32 → Prop) :
    floatResultWp .s (mop .binary32 (unpackFloat .s a) (unpackFloat .s b)) k →
    k (sseBinOp op a b) := by
  intro hk
  dsimp only [sseBinOp]
  rw [toFloat32_isNaN_eq a, toFloat32_isNaN_eq b]
  by_cases ha : isFloatNaN .s a = true
  · have hna : unpackFloat .s a = .notANumber := by
      dsimp only [isFloatNaN] at ha
      cases h : unpackFloat .s a <;> rw [h] at ha <;> first | rfl | (cases ha)
    rw [hna, hop_nanL] at hk
    simpa [ha] using hk _ (isFloatNaN_quiet a ha)
  · have ha' := Bool.eq_false_iff.mpr ha
    by_cases hb : isFloatNaN .s b = true
    · have hnb : unpackFloat .s b = .notANumber := by
        dsimp only [isFloatNaN] at hb
        cases h : unpackFloat .s b <;> rw [h] at hb <;> first | rfl | (cases hb)
      rw [hnb, hop_nanR] at hk
      simpa [ha', hb] using hk _ (isFloatNaN_quiet b hb)
    · have hb' := Bool.eq_false_iff.mpr hb
      simp only [ha', hb', Bool.false_eq_true, ↓reduceIte]
      have hpack : (op a.toFloat32 b.toFloat32).toBitVec =
          packFloat .s (mop .binary32 (unpackFloat .s a) (unpackFloat .s b)) := by
        rw [hop_bits, toFloat32_toModel_unpack a ha', toFloat32_toModel_unpack b hb']; rfl
      have hnan : (op a.toFloat32 b.toFloat32).isNaN =
          (mop .binary32 (unpackFloat .s a) (unpackFloat .s b)).isNaN := by
        dsimp only [Float32.isNaN, Float32.Model.isNaN, Float32.Model.unpack]
        change UnpackedFloat.isNaN (UnpackedFloat.unpack .binary32 (op _ _).toBitVec) = _
        rw [hpack]; exact isNaN_unpack_pack_binary32 _
      rw [hnan]
      dsimp only [floatResultWp] at hk
      by_cases hres : (mop .binary32 (unpackFloat .s a) (unpackFloat .s b)).isNaN = true
      · simp only [hres, ↓reduceIte] at hk ⊢; exact hk _ (by decide)
      · have hres' := Bool.eq_false_iff.mpr hres
        simp only [hres', Bool.false_eq_true, ↓reduceIte] at hk ⊢; rwa [hpack]

public theorem sseBinOp_add_wp (a b : BitVec 32) (k : BitVec 32 → Prop) :
    floatResultWp .s (UnpackedFloat.add .binary32 (unpackFloat .s a) (unpackFloat .s b)) k →
    k (sseBinOp (· + ·) a b) :=
  sseBinOp_floatResultWp (· + ·) UnpackedFloat.add
    (fun _ _ => rfl) (fun _ => rfl) (fun x => by cases x <;> rfl) a b k

public theorem sseBinOp_sub_wp (a b : BitVec 32) (k : BitVec 32 → Prop) :
    floatResultWp .s (UnpackedFloat.sub .binary32 (unpackFloat .s a) (unpackFloat .s b)) k →
    k (sseBinOp (· - ·) a b) :=
  sseBinOp_floatResultWp (· - ·) UnpackedFloat.sub
    (fun _ _ => rfl) (fun _ => rfl) (fun x => by cases x <;> rfl) a b k

public theorem x64IsF32Vec_size_pos {t : Ty} (h : x64IsF32Vec t = true) : 32 ≤ t.size := by
  induction t with
  | bool | bits _ => dsimp only [x64IsF32Vec] at h; cases h
  | float f => cases f <;> dsimp only [x64IsF32Vec] at h <;> first | decide | cases h
  | pair a b iha _ =>
    dsimp only [x64IsF32Vec] at h; rw [Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.le_trans (iha h.2) (Nat.le_add_right a.size b.size)

public theorem x64IsF32Vec_128_eq {t : Ty} (hf : x64IsF32Vec t = true) (hsz : t.size = 128) :
    t = v4f32 := by
  have half_eq : ∀ {a : Ty} {m : Nat}, a.size + a.size = m + m → a.size = m := fun {a m} h => by
    have : 2 * a.size = 2 * m := by rw [Nat.two_mul, Nat.two_mul]; exact h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
  have f32_64 : ∀ u, x64IsF32Vec u = true → u.size = 64 → u = .pair (.float .s) (.float .s) := by
    intro u hu husz
    cases u with
    | bool | bits _ => dsimp only [x64IsF32Vec] at hu; cases hu
    | float f =>
      cases f <;> dsimp only [x64IsF32Vec, Ty.size, Fmt.width] at hu husz
      all_goals first | exact absurd hu Bool.false_ne_true | exact absurd husz (by decide)
    | pair c d =>
      dsimp only [x64IsF32Vec] at hu; rw [Bool.and_eq_true, beq_iff_eq] at hu
      rcases hu with ⟨rfl, hc⟩; have hc32 : c.size = 32 := half_eq husz
      cases c with
      | bool | bits _ => dsimp only [x64IsF32Vec] at hc; cases hc
      | float f => cases f <;> (dsimp only [x64IsF32Vec] at hc; first | rfl | cases hc)
      | pair e f =>
        dsimp only [x64IsF32Vec] at hc; rw [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨rfl, he⟩
        have h64 : 64 ≤ e.size + e.size :=
          Nat.add_le_add (x64IsF32Vec_size_pos he) (x64IsF32Vec_size_pos he)
        dsimp only [Ty.size] at hc32; rw [hc32] at h64; exact absurd h64 (by decide)
  cases t with
  | bool | bits _ => dsimp only [x64IsF32Vec] at hf; cases hf
  | float f =>
    cases f <;> dsimp only [x64IsF32Vec, Ty.size, Fmt.width] at hf hsz
    all_goals first | exact absurd hf Bool.false_ne_true | exact absurd hsz (by decide)
  | pair a b =>
    dsimp only [x64IsF32Vec] at hf; rw [Bool.and_eq_true, beq_iff_eq] at hf
    rcases hf with ⟨rfl, ha⟩; rw [f32_64 a ha (half_eq hsz)]

end FloatBridge

/-! ## 2. Balanced SIMD vector & shuffle `BitVec` bridges -/

section BitVecBridges

private theorem x64IsI32Vec_bits (n : Nat) : x64IsI32Vec (.bits n) = (n == 32) := by
  by_cases hn : n = 32
  · subst hn; rfl
  · rw [beq_eq_false_iff_ne.mpr hn]
    delta x64IsI32Vec x64IsI32Vec.match_1 x64IsI32Vec._sparseCasesOn_1 x64IsI32Vec._f
    dsimp only; rw [dite_eq_right (fun h => absurd h hn)]

private theorem x64UniformI32Splat?_bits32 (x : BitVec 32) :
    x64UniformI32Splat? (.bits 32) x = some (x.toNat % 32) := rfl

public theorem x64IsI32Vec_dvd_32 {t : Ty} (h : x64IsI32Vec t = true) : 32 ∣ t.size := by
  induction t with
  | bool | float _ => dsimp only [x64IsI32Vec] at h; cases h
  | bits n =>
    by_cases hn : n = 32
    · subst hn; exact ⟨1, rfl⟩
    · rw [x64IsI32Vec_bits, beq_eq_false_iff_ne.mpr hn] at h; cases h
  | pair a b iha _ =>
    dsimp only [x64IsI32Vec] at h; rw [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, ha⟩; obtain ⟨k, hk⟩ := iha ha
    exact ⟨k + k, by dsimp only [Ty.size]; rw [hk, Nat.mul_add]⟩

public theorem x64IsF32Vec_dvd_32 {t : Ty} (h : x64IsF32Vec t = true) : 32 ∣ t.size := by
  induction t with
  | bool | bits _ => dsimp only [x64IsF32Vec] at h; cases h
  | float f => cases f <;> dsimp only [x64IsF32Vec] at h <;> first | exact ⟨1, rfl⟩ | cases h
  | pair a b iha _ =>
    dsimp only [x64IsF32Vec] at h; rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, hk⟩ := iha h.2
    exact ⟨k + k, by dsimp only [Ty.size]; rw [← h.1, hk, Nat.mul_add]⟩

public theorem x64IsVecBits_dvd_32 {t : Ty} (h : x64IsVecBits t = true) : 32 ∣ t.size :=
  (Bool.or_eq_true_iff.mp h).elim x64IsI32Vec_dvd_32 x64IsF32Vec_dvd_32

public theorem x64IsVecBits_pair_elim {a b : Ty} (h : x64IsVecBits (.pair a b) = true) :
    x64IsVecBits a = true ∧ x64IsVecBits b = true := by
  dsimp only [x64IsVecBits] at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h1 | h1
  · dsimp only [x64IsI32Vec] at h1; rw [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨rfl, ha⟩
    exact ⟨Bool.or_eq_true_iff.mpr (.inl ha), Bool.or_eq_true_iff.mpr (.inl ha)⟩
  · dsimp only [x64IsF32Vec] at h1; rw [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨rfl, ha⟩
    exact ⟨Bool.or_eq_true_iff.mpr (.inr ha), Bool.or_eq_true_iff.mpr (.inr ha)⟩

public theorem x64IsVecBits_pos {t : Ty} (h : x64IsVecBits t = true) : 0 < t.size := by
  induction t with
  | bool => dsimp only [x64IsVecBits, x64IsI32Vec, x64IsF32Vec] at h; cases h
  | bits n =>
    by_cases hn : n = 32
    · subst hn; decide
    · dsimp only [x64IsVecBits, x64IsF32Vec] at h
      rw [x64IsI32Vec_bits, beq_eq_false_iff_ne.mpr hn] at h; cases h
  | float f => cases f <;> decide
  | pair a b iha _ =>
    exact Nat.lt_of_lt_of_le (iha (x64IsVecBits_pair_elim h).1) (Nat.le_add_right a.size b.size)

public theorem toBits_lift1_not {t : Ty} (h : x64IsVecBits t = true) (g : Bool → Bool) (x : Val t) :
    toBits t (lift1 (~~~ ·) g t x) = ~~~(toBits t x) := by
  induction t with
  | bool => dsimp only [x64IsVecBits, x64IsI32Vec, x64IsF32Vec] at h; cases h
  | bits _ | float _ => rfl
  | pair a b iha ihb =>
    obtain ⟨ha, hb⟩ := x64IsVecBits_pair_elim h
    dsimp only [lift1, toBits]; rw [iha ha x.1, ihb hb x.2]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and]
    by_cases hlt : i < a.size
    · simp only [hlt, ↓reduceIte, decide_true, Bool.true_and]
    · have hsub : i - a.size < b.size := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hi
      simp only [hlt, ↓reduceIte, hsub, decide_true, Bool.true_and]

public theorem toBits_lift2_bitwise
    (op : ∀ {n}, BitVec n → BitVec n → BitVec n) (opb : Bool → Bool → Bool)
    (hop : ∀ {n} (u v : BitVec n) i, i < n → (op u v).getLsbD i = opb (u.getLsbD i) (v.getLsbD i))
    {t : Ty} (h : x64IsVecBits t = true) (g : Bool → Bool → Bool) (x y : Val t) :
    toBits t (lift2 op g t x y) = op (toBits t x) (toBits t y) := by
  induction t with
  | bool => dsimp only [x64IsVecBits, x64IsI32Vec, x64IsF32Vec] at h; cases h
  | bits _ | float _ => rfl
  | pair a b iha ihb =>
    obtain ⟨ha, hb⟩ := x64IsVecBits_pair_elim h
    dsimp only [lift2, toBits]; rw [iha ha x.1 y.1, ihb hb x.2 y.2]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_cast, hop _ _ i hi, BitVec.getLsbD_cast, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases hlt : i < a.size
    · simp only [hlt, ↓reduceIte]; exact hop _ _ i hlt
    · simp only [hlt, ↓reduceIte]
      exact hop _ _ (i - a.size) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hi)

public theorem toBits_lift3_ternlog {t : Ty} (h : x64IsVecBits t = true) (imm : BitVec 8)
    (g : Bool → Bool → Bool → Bool) (a b c : Val t) :
    toBits t (lift3 (fun x y z => LeanQbe.T.ternaryLogic x y z imm) g t a b c) =
      BitVec.ternaryLogic (toBits t a) (toBits t b) (toBits t c) imm := by
  induction t with
  | bool => dsimp only [x64IsVecBits, x64IsI32Vec, x64IsF32Vec] at h; cases h
  | bits _ | float _ => rfl
  | pair s u ihs ihu =>
    obtain ⟨hs, hu⟩ := x64IsVecBits_pair_elim h
    dsimp only [lift3, toBits]; rw [ihs hs a.1 b.1 c.1, ihu hu a.2 b.2 c.2]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_cast, getLsbD_ternaryLogic _ _ _ imm i hi]
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hlt : i < s.size
    · simp only [hlt, ↓reduceIte]; exact getLsbD_ternaryLogic _ _ _ imm i hlt
    · simp only [hlt, ↓reduceIte]
      exact getLsbD_ternaryLogic _ _ _ imm (i - s.size)
        (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hi)

private theorem ternaryLogic_bin2 {w : Nat} (a b : BitVec w) (imm : BitVec 8) (rhs : BitVec w)
    (h : ∀ i, i < w →
      imm.getLsbD (4 * (a.getLsbD i).toNat + 2 * (b.getLsbD i).toNat + (b.getLsbD i).toNat) =
        rhs.getLsbD i) :
    BitVec.ternaryLogic a b b imm = rhs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ternaryLogic a b b imm i hi]; exact h i hi

public theorem ternaryLogic_0x33 {w : Nat} (a x : BitVec w) :
    BitVec.ternaryLogic a x x 0x33#8 = ~~~x :=
  ternaryLogic_bin2 a x 0x33#8 (~~~x) fun i hi => by
    simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases x.getLsbD i <;> rfl

public theorem ternaryLogic_0xC0 {w : Nat} (a b : BitVec w) :
    BitVec.ternaryLogic a b b 0xC0#8 = a &&& b :=
  ternaryLogic_bin2 a b 0xC0#8 (a &&& b) fun i _ => by
    rw [BitVec.getLsbD_and]; cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

public theorem ternaryLogic_0xFC {w : Nat} (a b : BitVec w) :
    BitVec.ternaryLogic a b b 0xFC#8 = a ||| b :=
  ternaryLogic_bin2 a b 0xFC#8 (a ||| b) fun i _ => by
    rw [BitVec.getLsbD_or]; cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

public theorem ternaryLogic_0x3C {w : Nat} (a b : BitVec w) :
    BitVec.ternaryLogic a b b 0x3C#8 = a ^^^ b :=
  ternaryLogic_bin2 a b 0x3C#8 (a ^^^ b) fun i _ => by
    rw [BitVec.getLsbD_xor]; cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

public theorem ternlog_keep_flip {w : Nat} (x bvB bvC : BitVec w) (imm : BitVec 8) :
    (x &&& (BitVec.ternaryLogic (BitVec.allOnes w) bvB bvC imm ^^^
        BitVec.ternaryLogic 0#w bvB bvC imm)) ^^^ BitVec.ternaryLogic 0#w bvB bvC imm =
      BitVec.ternaryLogic x bvB bvC imm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_ternaryLogic _ bvB bvC imm i hi,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hi, decide_true]
  cases x.getLsbD i <;> cases bvB.getLsbD i <;> cases bvC.getLsbD i <;> simp

private theorem getLsbD_bvOfLanes_fold {w c : Nat} (f : Nat → BitVec c) (hpos : 0 < c) :
    ∀ (n i : Nat), i < w →
      ((List.range n).foldl (fun acc j => acc ||| ((f j).setWidth w <<< (c * j))) 0#w).getLsbD i =
        if i / c < n then (f (i / c)).getLsbD (i % c) else false
  | 0, _, _ => by simp only [List.range_zero, List.foldl_nil, BitVec.getLsbD_zero, Nat.not_lt_zero,
      ↓reduceIte]
  | n + 1, i, hi => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := getLsbD_bvOfLanes_fold f hpos n i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      ih, hi, decide_true, Bool.true_and]
    have hcn : c * n = n * c := Nat.mul_comm c n
    rcases Nat.lt_or_ge i (c * n) with hlt | hge
    · have hd1 : i / c < n := (Nat.div_lt_iff_lt_mul hpos).mpr (hcn ▸ hlt)
      simp only [hlt, hd1, Nat.lt_succ_of_lt hd1, ↓reduceIte, decide_true, Bool.not_true,
        Bool.false_and, Bool.or_false]
    · have hge1 : ¬(i / c < n) :=
        fun h => Nat.not_lt.mpr hge (hcn ▸ (Nat.div_lt_iff_lt_mul hpos).mp h)
      have hnotlt : ¬(i < c * n) := Nat.not_lt.mpr hge
      rcases Nat.lt_or_ge i (c * (n + 1)) with hlt2 | hge2
      · have hdiv_lt : i / c < n + 1 :=
          (Nat.div_lt_iff_lt_mul hpos).mpr (Nat.mul_comm c (n + 1) ▸ hlt2)
        have hdiv_ge : n ≤ i / c := by
          have := Nat.div_le_div_right (c := c) hge
          rwa [Nat.mul_comm c n, Nat.mul_div_cancel _ hpos] at this
        have hdiv : i / c = n := Nat.le_antisymm (Nat.le_of_lt_succ hdiv_lt) hdiv_ge
        have hsub : i - c * n = i % c := by
          have hdm := Nat.div_add_mod i c; rw [hdiv] at hdm
          conv => lhs; rw [← hdm]
          exact Nat.add_sub_cancel_left _ _
        have hmod_lt : i % c < w := Nat.lt_of_le_of_lt (Nat.mod_le i c) hi
        simp only [hge1, hdiv_lt, hnotlt, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and,
          Bool.false_or]
        simp only [hdiv, hsub, hmod_lt, decide_true, Bool.true_and]
      · have hge2' : ¬(i / c < n + 1) := fun h =>
          Nat.not_lt.mpr hge2 (Nat.mul_comm (n + 1) c ▸ (Nat.div_lt_iff_lt_mul hpos).mp h)
        have hgec : c ≤ i - c * n := Nat.le_sub_of_add_le' (Nat.mul_succ c n ▸ hge2)
        simp only [hge1, hge2', ↓reduceIte, Bool.false_or, BitVec.getLsbD_of_ge (f n) _ hgec,
          Bool.and_false]

public theorem bvOfLanes_eq_ofLanes (simdW : AvxWidth) (laneW : LaneWidth)
    (f : Nat → BitVec laneW.bits) (h : laneW.bits ≤ simdW.bits) :
    LeanQbe.T.bvOfLanes simdW.bits laneW.bits f =
      BitVec.ofLanes simdW laneW (fun j => f j.val) h := by
  have hpos : 0 < laneW.bits := by cases laneW <;> decide
  have hmul := LaneWidth.bits_mul_div laneW simdW h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [LeanQbe.T.bvOfLanes, getLsbD_bvOfLanes_fold f hpos _ i hi, getLsbD_ofLanes _ h i hi]
  have hlt : i / laneW.bits < simdW.bits / laneW.bits :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (Nat.mul_comm laneW.bits _ ▸ hmul.symm ▸ hi)
  simp [hlt]

private theorem lane32_zero (a : BitVec 32) : a.lane 32 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.lane, Nat.mul_zero, BitVec.getLsbD_extractLsb', Nat.zero_add, hj, decide_true,
    Bool.true_and]

private theorem lane32_append_lo {w1 w2 k1 i : Nat} (a2 : BitVec w2) (a1 : BitVec w1)
    (hk1 : w1 = 32 * k1) (hi : i < w1) :
    (a2 ++ a1).lane 32 (i / 32) = a1.lane 32 (i / 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hlt : 32 * (i / 32) + j < w1 := by
    have hq : i / 32 < k1 := Nat.div_lt_of_lt_mul (hk1 ▸ hi)
    have h1 : 32 * (i / 32) + 32 ≤ 32 * k1 :=
      Nat.mul_succ 32 (i / 32) ▸ Nat.mul_le_mul_left 32 hq
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (hk1 ▸ h1)
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    BitVec.getLsbD_append, hlt, ↓reduceIte]

private theorem lane32_append_hi {w1 w2 k1 i : Nat} (a2 : BitVec w2) (a1 : BitVec w1)
    (hk1 : w1 = 32 * k1) (hge : w1 ≤ i) :
    (a2 ++ a1).lane 32 (i / 32) = a2.lane 32 (i / 32 - k1) := by
  have hdiv : k1 ≤ i / 32 := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
    (by rw [Nat.mul_comm, ← hk1]; exact hge)
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hle : w1 ≤ 32 * (i / 32) := hk1 ▸ Nat.mul_le_mul_left 32 hdiv
  have hnot : ¬(32 * (i / 32) + j < w1) := Nat.not_lt.mpr (Nat.le_trans hle (Nat.le_add_right _ j))
  have hsub : 32 * (i / 32) + j - w1 = 32 * (i / 32 - k1) + j := by
    rw [Nat.sub_add_comm hle, hk1, ← Nat.mul_sub]
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    BitVec.getLsbD_append, hnot, ↓reduceIte, hsub]

private theorem lane_cast {n m : Nat} (h : n = m) (v : BitVec n) (c k : Nat) :
    (v.cast h).lane c k = v.lane c k := by
  subst h; rfl

private theorem getLsbD_toBits_lift2_i32 {t : Ty} (ht : x64IsI32Vec t = true)
    (op : ∀ {n}, BitVec n → BitVec n → BitVec n) (g : Bool → Bool → Bool)
    (a b : Val t) : ∀ (i : Nat), i < t.size →
    (toBits t (lift2 op g t a b)).getLsbD i =
      (op ((toBits t a).lane 32 (i / 32)) ((toBits t b).lane 32 (i / 32))).getLsbD (i % 32) := by
  induction t with
  | bool | float _ => dsimp only [x64IsI32Vec] at ht; cases ht
  | bits n =>
    intro i hi
    by_cases hn : n = 32
    · subst hn
      have hi32 : i < 32 := hi
      dsimp only [toBits, lift2]
      rw [Nat.div_eq_of_lt hi32, Nat.mod_eq_of_lt hi32, lane32_zero, lane32_zero]
    · rw [x64IsI32Vec_bits, beq_eq_false_iff_ne.mpr hn] at ht; cases ht
  | pair x y ihx ihy =>
    intro i hi
    dsimp only [x64IsI32Vec] at ht; rw [Bool.and_eq_true, beq_iff_eq] at ht; obtain ⟨rfl, hx⟩ := ht
    obtain ⟨k, hk⟩ := x64IsI32Vec_dvd_32 hx
    dsimp only [lift2, toBits]
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hil : i < x.size
    · simp only [hil, ↓reduceIte]
      rw [ihx hx a.1 b.1 i hil, lane_cast, lane_cast,
        lane32_append_lo (toBits x a.2) (toBits x a.1) hk hil,
        lane32_append_lo (toBits x b.2) (toBits x b.1) hk hil]
    · have hge := Nat.le_of_not_lt hil
      have hlt2 : i - x.size < x.size := by dsimp only [Ty.size] at hi; omega
      have h1' : i = (i - x.size) + 32 * k := by rw [← hk, Nat.sub_add_cancel hge]
      have hsub_div : (i - x.size) / 32 = i / 32 - k := by
        have h2 := congrArg (· / 32) h1'
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 32)] at h2; rw [h2, Nat.add_sub_cancel]
      have hsub_mod : (i - x.size) % 32 = i % 32 := by
        have h2 := congrArg (· % 32) h1'; rw [Nat.add_mul_mod_self_left] at h2; exact h2.symm
      simp only [hil, ↓reduceIte]
      rw [ihy hx a.2 b.2 (i - x.size) hlt2, hsub_div, hsub_mod, lane_cast, lane_cast,
        lane32_append_hi (toBits x a.2) (toBits x a.1) hk hge,
        lane32_append_hi (toBits x b.2) (toBits x b.1) hk hge]

private theorem ofBits_v4f32_pack (w0 w1 w2 w3 : BitVec 32) :
    ofBits v4f32 ((w3 ++ w2) ++ (w1 ++ w0)) = ((w0, w1), (w2, w3)) := by
  dsimp only [ofBits, v4f32, Fmt.width, Ty.size]
  simp only [extractLsb'_append_lo, extractLsb'_append_hi]

public theorem sseBinOp_v4f32_spec (op : Float32 → Float32 → Float32)
    (mop : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (hlane : ∀ x y k, floatResultWp .s (mop .binary32 (unpackFloat .s x) (unpackFloat .s y)) k →
      k (sseBinOp op x y))
    (a b : Val v4f32) (P : Val v4f32 → Prop)
    (hwp : liftFloatRel2 mop v4f32 a b P) :
    P (ofBits v4f32 (BitVec.packedBinOp (simdW := .W128) .W32 (sseBinOp op)
      (toBits v4f32 a) (toBits v4f32 b))) := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  have hpack : BitVec.packedBinOp (simdW := .W128) .W32 (sseBinOp op)
      ((a3 ++ a2) ++ (a1 ++ a0)) ((b3 ++ b2) ++ (b1 ++ b0)) =
      ((sseBinOp op a3 b3 ++ sseBinOp op a2 b2) ++
       (sseBinOp op a1 b1 ++ sseBinOp op a0 b0)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi128 : i < 128 := hi
    rw [getLsbD_packedBinOp .W32 _ _ _ (by decide) i hi]
    by_cases h1 : i < 32
    · have h2 : i < 64 := by omega
      have hd : i / 32 = 0 := Nat.div_eq_of_lt h1
      have hm : i % 32 = i := Nat.mod_eq_of_lt h1
      rw [hd, hm]
      have hl : ∀ x0 x1 x2 x3 : BitVec 32, (((x3 ++ x2) ++ (x1 ++ x0)).lane 32 0) = x0 := by
        intro x0 x1 x2 x3; apply BitVec.eq_of_getLsbD_eq; intro j hj
        have h64 : j < 64 := by omega
        simp only [BitVec.lane, Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_append, hj, h64, decide_true, Bool.true_and, ↓reduceIte]
      rw [hl, hl]
      simp only [BitVec.getLsbD_append, h1, h2, ↓reduceIte]
    · by_cases h2 : i < 64
      · have hd : i / 32 = 1 := by omega
        have hm : i % 32 = i - 32 := by omega
        rw [hd, hm]
        have hl : ∀ x0 x1 x2 x3 : BitVec 32, (((x3 ++ x2) ++ (x1 ++ x0)).lane 32 1) = x1 := by
          intro x0 x1 x2 x3; apply BitVec.eq_of_getLsbD_eq; intro j hj
          have h32 : ¬(32 + j < 32) := by omega
          have h64 : 32 + j < 64 := by omega
          have hsub : 32 + j - 32 = j := by omega
          simp only [BitVec.lane, Nat.mul_one, BitVec.getLsbD_extractLsb',
            BitVec.getLsbD_append, hj, h32, h64, hsub, decide_true, Bool.true_and, ↓reduceIte]
        rw [hl, hl]
        simp only [BitVec.getLsbD_append, h1, h2, ↓reduceIte]
      · by_cases h3 : i < 96
        · have hd : i / 32 = 2 := by omega
          have hm : i % 32 = i - 64 := by omega
          have hsub : i - 64 < 32 := by omega
          rw [hd, hm]
          have hl : ∀ x0 x1 x2 x3 : BitVec 32, (((x3 ++ x2) ++ (x1 ++ x0)).lane 32 2) = x2 := by
            intro x0 x1 x2 x3; apply BitVec.eq_of_getLsbD_eq; intro j hj
            have h64 : ¬(64 + j < 64) := by omega
            have hsub2 : 64 + j - 64 = j := by omega
            simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
              hj, h64, hsub2, decide_true, Bool.true_and, ↓reduceIte]
          rw [hl, hl]
          simp only [BitVec.getLsbD_append, h2, hsub, ↓reduceIte]
        · have hd : i / 32 = 3 := by omega
          have hm : i % 32 = i - 96 := by omega
          have hsub : ¬(i - 64 < 32) := by omega
          have hsub2 : i - 64 - 32 = i - 96 := by omega
          rw [hd, hm]
          have hl : ∀ x0 x1 x2 x3 : BitVec 32, (((x3 ++ x2) ++ (x1 ++ x0)).lane 32 3) = x3 := by
            intro x0 x1 x2 x3; apply BitVec.eq_of_getLsbD_eq; intro j hj
            have h64 : ¬(96 + j < 64) := by omega
            have h32 : ¬(96 + j - 64 < 32) := by omega
            have hsub3 : 96 + j - 64 - 32 = j := by omega
            simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
              hj, h64, h32, hsub3, decide_true, Bool.true_and, ↓reduceIte]
          rw [hl, hl]
          simp only [BitVec.getLsbD_append, h2, hsub, hsub2, ↓reduceIte]
  have hexpr : ofBits v4f32 (BitVec.packedBinOp (simdW := .W128) .W32 (sseBinOp op)
      (toBits v4f32 ((a0, a1), (a2, a3))) (toBits v4f32 ((b0, b1), (b2, b3)))) =
      ((sseBinOp op a0 b0, sseBinOp op a1 b1), (sseBinOp op a2 b2, sseBinOp op a3 b3)) := by
    change ofBits v4f32 (BitVec.packedBinOp (simdW := .W128) .W32 (sseBinOp op)
      ((a3 ++ a2) ++ (a1 ++ a0)) ((b3 ++ b2) ++ (b1 ++ b0))) = _
    rw [hpack, ofBits_v4f32_pack]
  dsimp only [liftFloatRel2, Fmt.format] at hwp; rw [hexpr]
  exact hlane a3 b3 _ (hlane a2 b2 _ (hlane a1 b1 _ (hlane a0 b0 _ hwp)))

public theorem toBits_lift2_add {t : Ty} {simdW : AvxWidth} (ht : x64IsI32Vec t = true)
    (hsz : t.size = simdW.bits) (g : Bool → Bool → Bool) (a b : Val t) :
    (toBits t (lift2 (· + ·) g t a b)).cast hsz =
      BitVec.packedBinOp (simdW := simdW) .W32 (· + ·)
        ((toBits t a).cast hsz) ((toBits t b).cast hsz) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_cast, getLsbD_toBits_lift2_i32 ht _ g a b i (hsz ▸ hi),
    getLsbD_packedBinOp .W32 _ _ _ (by cases simdW <;> decide) i hi, lane_cast, lane_cast]

private theorem x64UniformI32Splat?_pair {x : Ty} {cb : Val (.pair x x)} {cnt : Nat}
    (h : x64UniformI32Splat? (.pair x x) cb = some cnt) :
    x64UniformI32Splat? x cb.1 = some cnt ∧ x64UniformI32Splat? x cb.2 = some cnt := by
  dsimp only [x64UniformI32Splat?] at h; simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨c1, hx1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨c2, hx2, h⟩
  cases heq : (c1 == c2) with
  | false => rw [heq, ite_eq_right Bool.false_ne_true] at h; cases h
  | true =>
    rw [heq, ite_eq_left rfl] at h; cases Option.some.inj h
    exact ⟨hx1, (beq_iff_eq.mp heq) ▸ hx2⟩

private theorem lane32_toBits_uniform {t : Ty} (ht : x64IsI32Vec t = true) {cb : Val t} {cnt : Nat}
    (hsplat : x64UniformI32Splat? t cb = some cnt) :
    ∀ (k : Nat), 32 * k < t.size → ((toBits t cb).lane 32 k).toNat % 32 = cnt := by
  induction t with
  | bool | float _ => dsimp only [x64IsI32Vec] at ht; cases ht
  | bits n =>
    intro k hk
    by_cases hn : n = 32
    · subst hn; rw [x64UniformI32Splat?_bits32] at hsplat; cases Option.some.inj hsplat
      have hk0 : k = 0 := by dsimp only [Ty.size] at hk; omega
      subst hk0; dsimp only [toBits]; rw [lane32_zero]
    · rw [x64IsI32Vec_bits, beq_eq_false_iff_ne.mpr hn] at ht; cases ht
  | pair x y ihx ihy =>
    intro k hk
    dsimp only [x64IsI32Vec] at ht; rw [Bool.and_eq_true, beq_iff_eq] at ht; obtain ⟨rfl, hx⟩ := ht
    obtain ⟨hs1, hs2⟩ := x64UniformI32Splat?_pair hsplat
    obtain ⟨m, hm⟩ := x64IsI32Vec_dvd_32 hx
    by_cases hlt : 32 * k < x.size
    · have hdiv : (32 * k) / 32 = k := Nat.mul_div_right k (by decide)
      have hl : (toBits (.pair x x) cb).lane 32 k = (toBits x cb.1).lane 32 k := by
        dsimp only [toBits]; rw [lane_cast]
        have h := lane32_append_lo (toBits x cb.2) (toBits x cb.1) hm hlt
        rwa [hdiv] at h
      rw [hl]; exact ihx hx hs1 k hlt
    · have hge := Nat.le_of_not_lt hlt
      have hdiv : (32 * k) / 32 = k := Nat.mul_div_right k (by decide)
      have hl : (toBits (.pair x x) cb).lane 32 k = (toBits x cb.2).lane 32 (k - m) := by
        dsimp only [toBits]; rw [lane_cast]
        have h := lane32_append_hi (toBits x cb.2) (toBits x cb.1) hm hge
        rwa [hdiv] at h
      rw [hl]; exact ihy hx hs2 (k - m) (by dsimp only [Ty.size] at hk; omega)

public theorem toBits_lift2_splat32 (op : ∀ {n}, BitVec n → BitVec n → BitVec n)
    (f : Nat → BitVec 32 → BitVec 32) (cnt : Nat)
    (hstep : ∀ x y : BitVec 32, y.toNat % 32 = cnt → op x y = f cnt x)
    {t : Ty} {simdW : AvxWidth} (ht : x64IsI32Vec t = true) (hsz : t.size = simdW.bits)
    (g : Bool → Bool → Bool) (a cb : Val t)
    (hsplat : x64UniformI32Splat? t cb = some cnt) :
    (toBits t (lift2 op g t a cb)).cast hsz =
      ((toBits t a).cast hsz).mapLanes (simdW := simdW) .W32 (f cnt) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < t.size := hsz ▸ hi
  have hlt : 32 * (i / 32) < t.size := by omega
  rw [BitVec.getLsbD_cast, getLsbD_toBits_lift2_i32 ht _ g a cb i hi',
    getLsbD_mapLanes .W32 _ _ (by cases simdW <;> decide) i hi,
    hstep _ _ (lane32_toBits_uniform ht hsplat (i / 32) hlt), lane_cast]

public theorem x64UniformI32Splat?_lt32 {t : Ty} {cb : Val t} {cnt : Nat}
    (ht : x64IsI32Vec t = true) (h : x64UniformI32Splat? t cb = some cnt) : cnt < 32 := by
  induction t with
  | bool | float _ => dsimp only [x64IsI32Vec] at ht; cases ht
  | bits n =>
    by_cases hn : n = 32
    · subst hn; rw [x64UniformI32Splat?_bits32] at h; cases Option.some.inj h
      exact Nat.mod_lt _ (by decide)
    · rw [x64IsI32Vec_bits, beq_eq_false_iff_ne.mpr hn] at ht; cases ht
  | pair x y ihx _ =>
    dsimp only [x64IsI32Vec] at ht; rw [Bool.and_eq_true, beq_iff_eq] at ht; obtain ⟨rfl, hx⟩ := ht
    exact ihx hx (x64UniformI32Splat?_pair h).1

public theorem shuffleDwords_eq {w : AvxWidth} (a : BitVec w.bits) (imm : BitVec 8) :
    LeanQbe.T.shuffleDwords a imm = a.shuffleDwords imm :=
  bvOfLanes_eq_ofLanes w .W32 _ (by cases w <;> decide)
public theorem shuffleBytes_eq {w : AvxWidth} (a m : BitVec w.bits) :
    LeanQbe.T.shuffleBytes a m = a.shuffleBytes m :=
  bvOfLanes_eq_ofLanes w .W8 _ (by cases w <;> decide)
public theorem alignBytes_eq {w : AvxWidth} (hi lo : BitVec w.bits) (imm : BitVec 8) :
    LeanQbe.T.alignBytes hi lo imm = hi.alignBytes lo imm :=
  bvOfLanes_eq_ofLanes w .W8 _ (by cases w <;> decide)
public theorem blendWords_eq {w : AvxWidth} (a b : BitVec w.bits) (imm : BitVec 8) :
    LeanQbe.T.blendWords a b imm = a.blendWords b imm :=
  bvOfLanes_eq_ofLanes w .W16 _ (by cases w <;> decide)

end BitVecBridges

/-! ## 3. Single-instruction `Directive.FallsTo` and generic `x64Vop` combinators -/

section OpSpecs

private theorem x64Vpaddd_fallsTo (w : SlotWidth) (vd s1 s2 : RegMm) (s : MachineData) :
    Directive.FallsTo
      (x64Avx w (.vpadd .W32 (.avx (x64AvxRegOf w vd)) (.avx (x64AvxRegOf w s1))
        (.avx (x64AvxRegOf w s2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (x64AvxRegOf w vd)
        (BitVec.packedBinOp (simdW := x64AwOf w) .W32 (· + ·)
          ((s.zmms.get512 s1).setWidth (x64AwOf w).bits)
          ((s.zmms.get512 s2).setWidth (x64AwOf w).bits))) }) := by
  intro _ p next jmp P hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg,
    Width.toLaneWidth]
  simp only [RegZmms.get_eq_setWidth, x64AvxRegOf_base]
  exact hk _ rfl

public theorem x64Vprord_fallsTo (w : SlotWidth) (vd vs : RegMm) (cnt : Nat) (hcnt : cnt < 32)
    (s : MachineData) :
    Directive.FallsTo
      (x64Avx w (.vpror .W32 (.avx (x64AvxRegOf w vd)) (.avx (x64AvxRegOf w vs))
        (.int64 (Int64.ofNat cnt)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (x64AvxRegOf w vd)
        (((s.zmms.get512 vs).setWidth (x64AwOf w).bits).mapLanes (simdW := x64AwOf w) .W32
          (·.rotateRight cnt))) }) := by
  intro _ _ _ _ _ hk
  have himm : ((Int64.ofNat cnt).toBitVec.take 8).toNat % 32 = cnt := by
    rw [Int64_toBitVec_ofNat, take_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hcnt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcnt (by decide)), Nat.mod_eq_of_lt hcnt]
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg,
    ConstExpr.interp!, Width.toLaneWidth, Width.bits]
  simp only [RegZmms.get_eq_setWidth, x64AvxRegOf_base, himm]
  exact hk _ rfl

public theorem x64Vpsrld_fallsTo (w : SlotWidth) (vd vs : RegMm) (cnt : Nat) (hcnt : cnt < 32)
    (s : MachineData) :
    Directive.FallsTo
      (x64Avx w (.vpsrl .W32 (.avx (x64AvxRegOf w vd)) (.avx (x64AvxRegOf w vs))
        (.imm8 (.int64 (Int64.ofNat cnt))))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (x64AvxRegOf w vd)
        (((s.zmms.get512 vs).setWidth (x64AwOf w).bits).mapLanes (simdW := x64AwOf w) .W32
          (· >>> cnt))) }) := by
  intro _ _ _ _ _ hk
  have himm : ((Int64.ofNat cnt).toBitVec.take 8).toNat = cnt := by
    rw [Int64_toBitVec_ofNat, take_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hcnt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hcnt (by decide))]
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg, ConstExpr.interp!, Width.toLaneWidth, Width.bits]
  simp only [RegZmms.get_eq_setWidth, x64AvxRegOf_base, himm, hcnt, ↓reduceIte]
  exact hk _ rfl

public theorem x64Pshufb_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.pshufb (.avx (.xmm vd)) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.setLegacy (.xmm vd)
        (((s.zmms.get512 vd).setWidth 128).shuffleBytes ((s.zmms.get512 vs).setWidth 128))) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    MachineData.setAvxLegacyReg]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]; exact hk _ rfl

public theorem x64Palignr_fallsTo (vd vs : RegMm) (imm : BitVec 8) (s : MachineData) :
    Directive.FallsTo
      (x64Avx128 (.palignr (.avx (.xmm vd)) (.avx (.xmm vs)) (.int64 (Int64.ofNat imm.toNat)))) s
      (fun s' => s' = { s with zmms := (s.zmms.setLegacy (.xmm vd)
        (BitVec.alignBytes ((s.zmms.get512 vd).setWidth 128)
          ((s.zmms.get512 vs).setWidth 128) imm)) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    MachineData.setAvxLegacyReg, ConstExpr.interp!]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth, Int64_toBitVec_ofNat, imm8_take imm]
  exact hk _ rfl

public theorem x64Pblendw_fallsTo (vd vs : RegMm) (imm : BitVec 8) (s : MachineData) :
    Directive.FallsTo
      (x64Avx128 (.pblendw (.avx (.xmm vd)) (.avx (.xmm vs)) (.int64 (Int64.ofNat imm.toNat)))) s
      (fun s' => s' = { s with zmms := (s.zmms.setLegacy (.xmm vd)
        (((s.zmms.get512 vd).setWidth 128).blendWords
          ((s.zmms.get512 vs).setWidth 128) imm)) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    MachineData.setAvxLegacyReg, ConstExpr.interp!]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth, Int64_toBitVec_ofNat, imm8_take imm]
  exact hk _ rfl

public theorem x64Addps_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.addps (.avx (.xmm vd)) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.setLegacy (.xmm vd)
        (BitVec.packedBinOp (simdW := .W128) .W32 (sseBinOp (· + ·))
          ((s.zmms.get512 vd).setWidth 128) ((s.zmms.get512 vs).setWidth 128))) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    MachineData.setAvxLegacyReg]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]; exact hk _ rfl

public theorem x64Subps_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.subps (.avx (.xmm vd)) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.setLegacy (.xmm vd)
        (BitVec.packedBinOp (simdW := .W128) .W32 (sseBinOp (· - ·))
          ((s.zmms.get512 vd).setWidth 128) ((s.zmms.get512 vs).setWidth 128))) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    MachineData.setAvxLegacyReg]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]; exact hk _ rfl

public theorem x64VmovOut64_reg_fallsTo (rd : Reg64) (vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vmovOut .W64 (.reg (q rd)) (.xmm vs))) s
      (fun s' => s' = { s with regs := s.regs.set64 rd ((s.zmms.get512 vs).setWidth 64) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]; dsimp only [AvxOperation.interp]
  rw [RegZmms.get_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

public theorem x64Mov32_fallsTo (rd rs : Reg64) (s : MachineData) :
    Directive.FallsTo (ins32 (.mov (.reg (d rd)) (.reg (d rs)))) s (fun s' => s' =
      { s with regs := s.regs.set64 rd (BitVec.setWidth 64 ((s.regs.get64 rs).setWidth 32)) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]; exact hk _ rfl

private theorem shift32_mask_eq : ((Int64.toBitVec 32).take 8).toNat &&& 63 = 32 := by decide

public theorem x64Shl32Imm_fallsTo (r : Reg64) (s : MachineData) :
    Directive.FallsTo (ins (.shl (.reg (q r)) (.imm8 (.int64 32)))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        s'.regs = s.regs.set64 r (s.regs.get64 r <<< (32 : Nat))) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp, shift32_mask_eq, show (32 == 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, show (32 < 64) by decide, show (32 == 1) = false from rfl]
  intro _ _; exact hk _ ⟨rfl, rfl, rfl⟩

public theorem x64Shr32Imm_fallsTo (r : Reg64) (s : MachineData) :
    Directive.FallsTo (ins (.shr (.reg (q r)) (.imm8 (.int64 32)))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        s'.regs = s.regs.set64 r ((s.regs.get64 r).ushiftRight 32)) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp, shift32_mask_eq, show (32 == 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, show (32 < 64) by decide, show (32 == 1) = false from rfl]
  intro _ _; exact hk _ ⟨rfl, rfl, rfl⟩

public theorem x64Or64_fallsTo (rd rs : Reg64) (s : MachineData) :
    Directive.FallsTo (ins (.or (.reg (q rd)) (.reg (q rs)))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        s'.regs = s.regs.set64 rd (s.regs.get64 rd ||| s.regs.get64 rs)) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]; intro _; exact hk _ ⟨rfl, rfl, rfl⟩

public theorem regMm_beq_true {a b : RegMm} (h : a = b) : (a == b) = true := by
  subst h; cases a <;> rfl

private noncomputable def regMmOfCtorIdx? : Nat → Option RegMm
  | 0 => some .mm0 | 1 => some .mm1 | 2 => some .mm2 | 3 => some .mm3 | 4 => some .mm4
  | 5 => some .mm5 | 6 => some .mm6 | 7 => some .mm7 | 8 => some .mm8 | 9 => some .mm9
  | 10 => some .mm10 | 11 => some .mm11 | 12 => some .mm12 | 13 => some .mm13 | 14 => some .mm14
  | 15 => some .mm15 | 16 => some .mm16 | 17 => some .mm17 | 18 => some .mm18 | 19 => some .mm19
  | 20 => some .mm20 | 21 => some .mm21 | 22 => some .mm22 | 23 => some .mm23 | 24 => some .mm24
  | 25 => some .mm25 | 26 => some .mm26 | 27 => some .mm27 | 28 => some .mm28 | 29 => some .mm29
  | 30 => some .mm30 | 31 => some .mm31 | _ => none

private theorem regMmOfCtorIdx_ctorIdx (r : RegMm) : regMmOfCtorIdx? r.ctorIdx = some r := by
  cases r <;> rfl

public theorem regMm_eq_of_beq {a b : RegMm} (h : (a == b) = true) : a = b := by
  have he : a.ctorIdx = b.ctorIdx := Nat.eq_of_beq_eq_true (by exact h)
  have ha := regMmOfCtorIdx_ctorIdx a
  rw [he, regMmOfCtorIdx_ctorIdx] at ha
  exact Option.some.inj ha.symm

public theorem regMm_beq_false {a b : RegMm} (h : a ≠ b) : (a == b) = false := by
  cases he : (a == b) with | false => rfl | true => exact absurd (regMm_eq_of_beq he) h

public theorem setWidth_of_eq {m n : Nat} (h : m = n) (x : BitVec m) :
    x.setWidth n = x.cast h := by subst h; exact BitVec.setWidth_eq x

public theorem setWidth_vecHolds {t : Ty} {w : Nat} (hw : t.size = w)
    (v : BitVec 512) (val : Val t) (hh : VecHolds v t val) :
    v.setWidth w = (toBits t val).cast hw := by subst hw; exact hh.2

public theorem setWidth_ternaryLogic {m w : Nat} (hle : w ≤ m)
    (a b c : BitVec m) (imm : BitVec 8) :
    (BitVec.ternaryLogic a b c imm).setWidth w =
      BitVec.ternaryLogic (a.setWidth w) (b.setWidth w) (c.setWidth w) imm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have him : i < m := Nat.lt_of_lt_of_le hi hle
  rw [BitVec.getLsbD_setWidth, getLsbD_ternaryLogic _ _ _ imm i him,
    getLsbD_ternaryLogic _ _ _ imm i hi]
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]

public theorem x64IsI32Vec_not_hasFloat {t : Ty} (h : x64IsI32Vec t = true) :
    t.hasFloat = false := by
  induction t with
  | bool | float _ => dsimp only [x64IsI32Vec] at h; cases h
  | bits _ => rfl
  | pair a b iha _ =>
    dsimp only [x64IsI32Vec] at h; rw [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, ha⟩; dsimp only [Ty.hasFloat]; rw [iha ha]; rfl

@[expose] public def VecStepFrame (vd : RegMm) (s s' : MachineData) : Prop :=
  s'.dmem = s.dmem ∧ s'.status = s.status ∧
    (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
    (∀ vr, vr ∉ vd :: x64VecScratch → s'.zmms.get512 vr = s.zmms.get512 vr)

public theorem VecStepFrame.refl (vd : RegMm) (s : MachineData) : VecStepFrame vd s s :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

public theorem VecStepFrame.trans {vd : RegMm} {s s1 s2 : MachineData}
    (h1 : VecStepFrame vd s s1) (h2 : VecStepFrame vd s1 s2) : VecStepFrame vd s s2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
    fun v hv => (h2.2.2.2 v hv).trans (h1.2.2.2 v hv)⟩

public theorem VecStepFrame.r (s s' : MachineData) {vd : RegMm} (h : VecStepFrame vd s s')
    {vr : RegMm} (hvr : vr ≠ vd) (hvs : vr ∉ x64VecScratch) :
    s'.zmms.get512 vr = s.zmms.get512 vr :=
  h.2.2.2 vr fun hm => (List.mem_cons.mp hm).elim hvr hvs

@[expose] public def pargVecs {t : Ty} : PArg Reg64 RegMm CondCode t → List RegMm
  | .vec v => [v]
  | _ => []

private theorem mm14_mem_sc : RegMm.mm14 ∈ x64VecScratch := List.mem_cons_self
private theorem mm15_mem_sc : RegMm.mm15 ∈ x64VecScratch :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem mm14_mem_cons (vd : RegMm) : RegMm.mm14 ∈ vd :: x64VecScratch :=
  List.mem_cons_of_mem _ mm14_mem_sc
private theorem mm15_mem_cons (vd : RegMm) : RegMm.mm15 ∈ vd :: x64VecScratch :=
  List.mem_cons_of_mem _ mm15_mem_sc

public theorem x64Vmov_step [Host] (w : SlotWidth) (d vs vd : RegMm)
    (hd : d ∈ vd :: x64VecScratch) (s : MachineData) :
    @Program.wp _ (x64Vmov w d vs)
      (fun s' => VecStepFrame vd s s' ∧ (∀ vr, vr ≠ d → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 d).setWidth w.bits = (s.zmms.get512 vs).setWidth w.bits)
      (fun _ _ => False) s :=
  Program.wp.mono (x64Vmov_wp w d vs s) fun _ ⟨hdmem, hst, hg, hz, hval⟩ =>
    ⟨⟨hdmem, hst, fun _ _ => hg ▸ rfl, fun vr hvr => hz vr fun e => hvr (e ▸ hd)⟩, hz, hval⟩

public theorem x64Vmovi_step [Host] (tmp : RegMm) (w : SlotWidth) (d vd : RegMm)
    (hd : d ∈ vd :: x64VecScratch) (htmp : tmp ∈ vd :: x64VecScratch) (hne : tmp ≠ d)
    (c : BitVec 512) {p : List Instr} (hv : x64VmoviWithIns tmp w d c = some p)
    (s : MachineData) :
    @Program.wp _ (emitClean p)
      (fun s' => VecStepFrame vd s s' ∧
        (∀ vr, vr ≠ d → vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 d).setWidth w.bits = c.setWidth w.bits)
      (fun _ _ => False) s :=
  Program.wp.mono (x64VmoviWith_wp (w := w) (c := c) (code := emitClean p)
      (by dsimp only [x64VmoviWith, emitCleanOpt]; rw [hv]; rfl) hne s)
    fun _ ⟨hd', hs', hr', hz', hval⟩ =>
      ⟨⟨hd', hs', hr', fun vr hvr => hz' vr (fun e => hvr (e ▸ hd)) (fun e => hvr (e ▸ htmp))⟩,
        hz', hval⟩

public theorem x64Vmovi_step_cast [Host] (tmp : RegMm) (w : SlotWidth) {t : Ty}
    (ht : t.size = w.bits) (d vd : RegMm) (hd : d ∈ vd :: x64VecScratch)
    (htmp : tmp ∈ vd :: x64VecScratch) (hne : tmp ≠ d) (va : Val t) {p : List Instr}
    (hv : x64VmoviWithIns tmp w d ((toBits t va).setWidth 512) = some p) (s : MachineData) :
    @Program.wp _ (emitClean p)
      (fun s' => VecStepFrame vd s s' ∧
        (∀ vr, vr ≠ d → vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 d).setWidth w.bits = (toBits t va).cast ht)
      (fun _ _ => False) s :=
  Program.wp.mono (x64Vmovi_step tmp w d vd hd htmp hne _ hv s) fun _ ⟨hf, hz, hval⟩ =>
    ⟨hf, hz, hval.trans (setWidth_512_cast ht _)⟩

public theorem x64Vmovi_scratch_step [Host] (tmp d vd : RegMm) (w : SlotWidth) {t : Ty}
    (ht : t.size = w.bits) (hd : d ∈ x64VecScratch) (htmp : tmp ∈ x64VecScratch)
    (hne : tmp ≠ d) (va : Val t) {p : List Instr}
    (hv : x64VmoviWithIns tmp w d ((toBits t va).setWidth 512) = some p) (s : MachineData) :
    @Program.wp _ (emitClean p)
      (fun s' => VecStepFrame vd s s' ∧
        (∀ vr, vr ∉ x64VecScratch → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 d).setWidth w.bits = (toBits t va).cast ht)
      (fun _ _ => False) s :=
  Program.wp.mono (x64Vmovi_step_cast tmp w ht d vd
      (List.mem_cons_of_mem _ hd) (List.mem_cons_of_mem _ htmp) hne va hv s)
    fun _ ⟨hf, hz, hval⟩ =>
      ⟨hf, fun vr hvr => hz vr (fun e => hvr (e ▸ hd)) (fun e => hvr (e ▸ htmp)), hval⟩

public theorem x64Vmov_self_or_step [Host] (w : SlotWidth) (vd rx : RegMm) (s : MachineData)
    {val : BitVec w.bits} (hx : (s.zmms.get512 rx).setWidth w.bits = val) :
    @Program.wp _ (if rx == vd then [] else x64Vmov w vd rx)
      (fun s' => VecStepFrame vd s s' ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth w.bits = val)
      (fun _ _ => False) s := by
  by_cases hrx : rx = vd
  · subst rx; rw [regMm_beq_true rfl, ite_eq_left rfl]
    exact Program.wp_nil ⟨VecStepFrame.refl vd s, fun _ _ => rfl, hx⟩
  · rw [regMm_beq_false hrx, ite_eq_right Bool.false_ne_true]
    exact Program.wp.mono (x64Vmov_step w vd rx vd List.mem_cons_self s)
      fun _ ⟨hf, hz, hv⟩ => ⟨hf, hz, hv.trans hx⟩

public theorem x64FallsTo_widen {h : Host} {k : Nat} {c : List Directive}
    {g1 g2 : List Reg64} {v1 v2 : List RegMm} {f : FlagMask} {s : MachineData}
    {Q R : MachineData → Prop} {post : MachineState → Prop}
    (hg : ∀ r ∈ g1, r ∈ g2) (hv : ∀ vr ∈ v1, vr ∈ v2)
    (hft : x64Mach.FallsTo x64CondReads h k c g1 v1 f s Q post) (hq : ∀ s', Q s' → R s') :
    x64Mach.FallsTo x64CondReads h k c g2 v2 f s R post :=
  fun hc hk => hft hc fun s' hqs hfr => hk s' (hq s' hqs)
    ⟨fun r hr => hfr.1 r fun hm => hr (hg r hm), fun vr hr => hfr.2.1 vr fun hm => hr (hv vr hm),
     hfr.2.2⟩

public theorem vecOpFallsTo {h : Host} {k : Nat} {c : List Directive} {vd : RegMm} {t : Ty}
    {out : Val t} {s : MachineData} {post : MachineState → Prop}
    (ht : t.size ≤ 512)
    (hwp : @Program.wp h c (fun s' => VecStepFrame vd s s' ∧
      (s'.zmms.get512 vd).setWidth t.size = toBits t out) (fun _ _ => False) s) :
    x64Mach.FallsTo x64CondReads h k c ([] ++ x64Scratch) ([vd] ++ x64VecScratch) maskNone s
      (fun s' => (∃ (rvs : Tup Val [t]), rvs = (out, ()) ∧
        TRel (x64Mach.PDstHolds s') (.vec vd, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post :=
  vecFallsTo_of_wp <| Program.wp.mono hwp fun _ ⟨⟨hd, hs, hr, hz⟩, hval⟩ =>
    ⟨⟨⟨(out, ()), rfl, TRel.cons ⟨ht, hval⟩ .nil⟩, hd⟩,
      vecFrame_upd (fun r hrm => hr r (ne_of_not_mem_x64Scratch hrm).1) hz (.inr hs)⟩

public theorem x64EmitUnary_wp [Host] (w : SlotWidth) {t : Ty} (ht : t.size = w.bits)
    {vd : RegMm} {pa : PArg Reg64 RegMm CondCode t} {va : Val t} {c : List Instr} {s : MachineData}
    {emit : RegMm → RegMm → Instr} {upd : BitVec 512 → BitVec w.bits → BitVec 512}
    {res : BitVec w.bits → BitVec t.size}
    (hupd : ∀ old x, (upd old x).setWidth t.size = res x)
    (hemit : ∀ d src st, Directive.FallsTo (.instr (emit d src)) st
      (fun st' => st'.dmem = st.dmem ∧ st'.status = st.status ∧ st'.regs = st.regs ∧
        (∀ vr, vr ≠ d → st'.zmms.get512 vr = st.zmms.get512 vr) ∧
        st'.zmms.get512 d = upd (st.zmms.get512 d) ((st.zmms.get512 src).setWidth w.bits)))
    (hc : x64EmitUnaryIns w t vd pa emit = some c) (hvd : vd ∉ x64VecScratch)
    (hhold : x64Mach.PArgHolds s t pa va) :
    @Program.wp _ (emitClean c) (fun s' => VecStepFrame vd s s' ∧
      (s'.zmms.get512 vd).setWidth t.size = res ((toBits t va).cast ht)) (fun _ _ => False) s := by
  have hne14 : .mm14 ≠ vd := (ne_of_not_mem_x64VecScratch hvd).1.symm
  have step_unary : ∀ (s1 : MachineData) (src : RegMm),
      (s1.zmms.get512 src).setWidth w.bits = (toBits t va).cast ht →
      @Program.wp _ [.instr (emit vd src)] (fun s' => VecStepFrame vd s1 s' ∧
        (s'.zmms.get512 vd).setWidth t.size = res ((toBits t va).cast ht))
        (fun _ _ => False) s1 := fun s1 src hsrc =>
    Program.wp.mono (Directive.FallsTo.wp (hemit vd src s1)) fun _ ⟨hd, hs, hr, hz, hres⟩ =>
      ⟨⟨hd, hs, fun _ _ => hr ▸ rfl, fun v hv => hz v (fun e => hv (e ▸ List.mem_cons_self))⟩,
        by rw [hres, hsrc, hupd]⟩
  cases pa with
  | gpr _ | flag _ => dsimp only [x64EmitUnaryIns] at hc; cases hc
  | vec vr =>
    dsimp only [x64EmitUnaryIns] at hc; cases Option.some.inj hc
    exact step_unary s vr (setWidth_vecHolds ht _ _ hhold)
  | imm ca =>
    rcases hhold with rfl; dsimp only [x64EmitUnaryIns] at hc
    rcases Option.map_eq_some_iff.mp hc with ⟨p, hv, rfl⟩
    rw [emitClean_append, emitClean_cons, emitClean_nil]
    refine Program.wp.append (x64Vmovi_step_cast .mm14 w ht vd vd List.mem_cons_self
      (mm14_mem_cons vd) hne14 ca hv s) ?_
    rintro s1 ⟨hf1, _, hv1⟩
    exact Program.wp.mono (step_unary s1 vd hv1) fun _ ⟨hf2, hres⟩ => ⟨hf1.trans hf2, hres⟩

public theorem x64EmitVpaddd_wp [Host] (w : SlotWidth) (hw : w ≠ .w64) {t : Ty}
    (ht : t.size = w.bits) {vd : RegMm} {pa pb : PArg Reg64 RegMm CondCode t} {va vb : Val t}
    {c : List Instr} {s : MachineData} (hc : x64EmitVpadddIns w t vd pa pb = some c)
    (hvd : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch) (hpbV : ∀ vr ∈ pargVecs pb, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s t pa va) (hhb : x64Mach.PArgHolds s t pb vb) :
    @Program.wp _ (emitClean c) (fun s' => VecStepFrame vd s s' ∧
      (s'.zmms.get512 vd).setWidth t.size =
        (BitVec.packedBinOp (simdW := x64AwOf w) .W32 (· + ·)
          ((toBits t va).cast (ht.trans (x64AwOf_bits_of_ne_w64 hw).symm))
          ((toBits t vb).cast (ht.trans (x64AwOf_bits_of_ne_w64 hw).symm))).cast
            (ht.trans (x64AwOf_bits_of_ne_w64 hw).symm).symm)
      (fun _ _ => False) s := by
  have hne14d : .mm14 ≠ vd := (ne_of_not_mem_x64VecScratch hvd).1.symm
  have hne145 : (.mm14 : RegMm) ≠ .mm15 := by decide
  have htaw : t.size = (x64AwOf w).bits := ht.trans (x64AwOf_bits_of_ne_w64 hw).symm
  have step_padd : ∀ (s1 : MachineData) (r1 r2 : RegMm),
      (s1.zmms.get512 r1).setWidth w.bits = (toBits t va).cast ht →
      (s1.zmms.get512 r2).setWidth w.bits = (toBits t vb).cast ht →
      @Program.wp _ [x64Avx w (.vpadd .W32 (.avx (x64AvxRegOf w vd))
          (.avx (x64AvxRegOf w r1)) (.avx (x64AvxRegOf w r2)))]
        (fun s' => VecStepFrame vd s1 s' ∧ (s'.zmms.get512 vd).setWidth t.size =
          (BitVec.packedBinOp (simdW := x64AwOf w) .W32 (· + ·)
            ((toBits t va).cast htaw) ((toBits t vb).cast htaw)).cast htaw.symm)
        (fun _ _ => False) s1 := fun s1 r1 r2 ha hb => by
    refine Program.wp.mono (Directive.FallsTo.wp (x64Vpaddd_fallsTo w vd r1 r2 s1)) ?_
    rintro _ rfl
    refine ⟨⟨rfl, rfl, fun _ _ => rfl, fun vr hvr =>
      RegZmms.get512_set_avx_of_ne _ w (fun e => by subst e; exact hvr List.mem_cons_self) _⟩, ?_⟩
    rw [RegZmms.get512_set_avx_same, BitVec.setWidth_setWidth_of_le _ (ht ▸ w.bits_le_512)]
    cases w with
    | w64 => exact absurd rfl hw
    | w128 | w256 | w512 =>
      dsimp only [x64AwOf, AvxWidth.bits] at *; rw [setWidth_of_eq htaw.symm, ha, hb]
  cases pa with
  | gpr _ | flag _ => dsimp only [x64EmitVpadddIns] at hc; cases hc
  | vec r1 =>
    have hr1 := hpaV r1 List.mem_cons_self
    cases pb with
    | gpr _ | flag _ => dsimp only [x64EmitVpadddIns] at hc; cases hc
    | vec r2 =>
      dsimp only [x64EmitVpadddIns] at hc; cases Option.some.inj hc
      exact step_padd s r1 r2 (setWidth_vecHolds ht _ _ hha) (setWidth_vecHolds ht _ _ hhb)
    | imm cb =>
      rcases hhb with rfl; dsimp only [x64EmitVpadddIns] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨p, hv, rfl⟩
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine Program.wp.append (x64Vmovi_scratch_step .mm14 .mm15 vd w ht
        mm15_mem_sc mm14_mem_sc hne145 cb hv s) fun s1 ⟨hf1, hz1, hv1⟩ =>
        Program.wp.mono (step_padd s1 r1 .mm15
          (by rw [hz1 r1 hr1]; exact setWidth_vecHolds ht _ _ hha) hv1)
          fun _ ⟨hf2, hres⟩ => ⟨hf1.trans hf2, hres⟩
  | imm ca =>
    rcases hha with rfl
    cases pb with
    | gpr _ | flag _ => dsimp only [x64EmitVpadddIns] at hc; cases hc
    | vec r2 =>
      have hr2 := hpbV r2 List.mem_cons_self; dsimp only [x64EmitVpadddIns] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨p, hv, rfl⟩
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine Program.wp.append (x64Vmovi_scratch_step .mm14 .mm15 vd w ht
        mm15_mem_sc mm14_mem_sc hne145 ca hv s) fun s1 ⟨hf1, hz1, hv1⟩ =>
        Program.wp.mono (step_padd s1 .mm15 r2 hv1
          (by rw [hz1 r2 hr2]; exact setWidth_vecHolds ht _ _ hhb))
          fun _ ⟨hf2, hres⟩ => ⟨hf1.trans hf2, hres⟩
    | imm cb =>
      rcases hhb with rfl; dsimp only [x64EmitVpadddIns] at hc
      simp only [Option.bind_eq_bind] at hc
      rcases Option.bind_eq_some_iff.mp hc with ⟨p1, hv1, hc⟩
      rcases Option.bind_eq_some_iff.mp hc with ⟨p2, hv2, hc⟩; cases Option.some.inj hc
      simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
      refine Program.wp.append (x64Vmovi_step_cast .mm14 w ht vd vd List.mem_cons_self
        (mm14_mem_cons vd) hne14d ca hv1 s) fun s1 ⟨hf1, _, hvd1⟩ =>
        Program.wp.append (x64Vmovi_scratch_step .mm14 .mm15 vd w ht
          mm15_mem_sc mm14_mem_sc hne145 cb hv2 s1) fun s2 ⟨hf2, hz2, hv2s⟩ =>
        Program.wp.mono (step_padd s2 vd .mm15 (by rw [hz2 vd hvd, hvd1]) hv2s)
          fun _ ⟨hf3, hres⟩ => ⟨(hf1.trans hf2).trans hf3, hres⟩

public theorem x64EmitBinInPlace_wp [Host] (w : SlotWidth) {t : Ty} (ht : t.size = w.bits)
    {vd : RegMm} {pa pb : PArg Reg64 RegMm CondCode t} {va vb : Val t} {c : List Instr}
    {s : MachineData} {emit : RegMm → RegMm → Instr}
    {upd : BitVec 512 → BitVec w.bits → BitVec w.bits → BitVec 512}
    {res : BitVec w.bits → BitVec w.bits → BitVec t.size}
    (hupd : ∀ old x y, (upd old x y).setWidth t.size = res x y)
    (hemit : ∀ d src st, Directive.FallsTo (.instr (emit d src)) st
      (fun st' => st'.dmem = st.dmem ∧ st'.status = st.status ∧ st'.regs = st.regs ∧
        (∀ vr, vr ≠ d → st'.zmms.get512 vr = st.zmms.get512 vr) ∧
        st'.zmms.get512 d = upd (st.zmms.get512 d)
          ((st.zmms.get512 d).setWidth w.bits) ((st.zmms.get512 src).setWidth w.bits)))
    (hc : x64EmitBinInPlaceIns w t vd pa pb emit = some c) (hvd : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch) (hpbV : ∀ vr ∈ pargVecs pb, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s t pa va) (hhb : x64Mach.PArgHolds s t pb vb) :
    @Program.wp _ (emitClean c) (fun s' => VecStepFrame vd s s' ∧
      (s'.zmms.get512 vd).setWidth t.size = res ((toBits t va).cast ht) ((toBits t vb).cast ht))
      (fun _ _ => False) s := by
  have hne14d : .mm14 ≠ vd := (ne_of_not_mem_x64VecScratch hvd).1.symm
  have hne15d : .mm15 ≠ vd := (ne_of_not_mem_x64VecScratch hvd).2.symm
  have hne145 : (.mm14 : RegMm) ≠ .mm15 := by decide
  have finish : ∀ (s1 : MachineData) (src : RegMm),
      (s1.zmms.get512 vd).setWidth w.bits = (toBits t va).cast ht →
      (s1.zmms.get512 src).setWidth w.bits = (toBits t vb).cast ht →
      @Program.wp _ [.instr (emit vd src)] (fun s' => VecStepFrame vd s1 s' ∧
        (s'.zmms.get512 vd).setWidth t.size = res ((toBits t va).cast ht) ((toBits t vb).cast ht))
        (fun _ _ => False) s1 := fun s1 src hvd1 hsrc1 =>
    Program.wp.mono (Directive.FallsTo.wp (hemit vd src s1)) fun _ ⟨hd', hs', hr', hz', hres⟩ =>
      ⟨⟨hd', hs', fun _ _ => hr' ▸ rfl, fun v hvm => hz' v (fun e => hvm (e ▸ List.mem_cons_self))⟩,
        by rw [hres, hvd1, hsrc1, hupd]⟩
  cases pa with
  | gpr _ | flag _ => dsimp only [x64EmitBinInPlaceIns] at hc; cases hc
  | vec r1 =>
    have hr1 := hpaV r1 List.mem_cons_self
    cases pb with
    | gpr _ | flag _ => dsimp only [x64EmitBinInPlaceIns] at hc; cases hc
    | vec r2 =>
      dsimp only [x64EmitBinInPlaceIns] at hc; cases Option.some.inj hc
      by_cases h1 : r1 = vd
      · subst h1; rw [regMm_beq_true rfl, ite_eq_left rfl, emitClean_cons, emitClean_nil]
        exact finish s r2 (setWidth_vecHolds ht _ _ hha) (setWidth_vecHolds ht _ _ hhb)
      · rw [regMm_beq_false h1, ite_eq_right Bool.false_ne_true]
        by_cases h2 : r2 = vd
        · subst h2
          simp only [regMm_beq_true rfl, ↓reduceIte, emitClean_append, emitClean_cons,
            emitClean_nil, List.append_assoc]
          refine Program.wp.append (x64Vmov_step w .mm15 r2 r2 (mm15_mem_cons r2) s)
            fun s1 ⟨hf1, hz1, h15⟩ =>
            Program.wp.append (x64Vmov_step w r2 r1 r2 List.mem_cons_self s1)
              fun s2 ⟨hf2, hz2, hrd2⟩ =>
            Program.wp.mono (finish s2 .mm15
              (by rw [hrd2, hz1 r1 (ne_of_not_mem_x64VecScratch hr1).2]
                  exact setWidth_vecHolds ht _ _ hha)
              (by rw [hz2 .mm15 hne15d, h15]; exact setWidth_vecHolds ht _ _ hhb))
              fun _ ⟨hf3, hres⟩ => ⟨(hf1.trans hf2).trans hf3, hres⟩
        · simp only [regMm_beq_false h2, Bool.false_eq_true, ↓reduceIte, emitClean_append,
            emitClean_cons, emitClean_nil]
          refine Program.wp.append (x64Vmov_step w vd r1 vd List.mem_cons_self s)
            fun s1 ⟨hf1, hz1, hrd1⟩ =>
            Program.wp.mono (finish s1 r2 (by rw [hrd1]; exact setWidth_vecHolds ht _ _ hha)
              (by rw [hz1 r2 h2]; exact setWidth_vecHolds ht _ _ hhb))
              fun _ ⟨hf2, hres⟩ => ⟨hf1.trans hf2, hres⟩
    | imm cb =>
      rcases hhb with rfl; dsimp only [x64EmitBinInPlaceIns] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨p, hv, rfl⟩
      simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil, List.append_assoc]
      refine Program.wp.append (x64Vmovi_scratch_step .mm14 .mm15 vd w ht
        mm15_mem_sc mm14_mem_sc hne145 cb hv s) fun s1 ⟨hf1, hz1, h15⟩ =>
        Program.wp.append (x64Vmov_self_or_step w vd r1 s1 (val := (toBits t va).cast ht)
          (by rw [hz1 r1 hr1]; exact setWidth_vecHolds ht _ _ hha)) fun s2 ⟨hf2, hz2, hrd2⟩ =>
        Program.wp.mono (finish s2 .mm15 hrd2 (by rw [hz2 .mm15 hne15d, h15]))
          fun _ ⟨hf3, hres⟩ => ⟨(hf1.trans hf2).trans hf3, hres⟩
  | imm ca =>
    rcases hha with rfl
    cases pb with
    | gpr _ | flag _ => dsimp only [x64EmitBinInPlaceIns] at hc; cases hc
    | vec r2 =>
      have hr2 := hpbV r2 List.mem_cons_self; dsimp only [x64EmitBinInPlaceIns] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨p, hv, rfl⟩
      by_cases h2 : r2 = vd
      · subst h2
        simp only [regMm_beq_true rfl, ↓reduceIte, emitClean_append, emitClean_cons,
          emitClean_nil, List.append_assoc]
        refine Program.wp.append (x64Vmov_step w .mm15 r2 r2 (mm15_mem_cons r2) s)
          fun s1 ⟨hf1, _, h15⟩ =>
          Program.wp.append (x64Vmovi_step_cast .mm14 w ht r2 r2 List.mem_cons_self
            (mm14_mem_cons r2) hne14d ca hv s1) fun s2 ⟨hf2, hz2, hrd2⟩ =>
          Program.wp.mono (finish s2 .mm15 hrd2
            (by rw [hz2 .mm15 hne15d hne145.symm, h15]; exact setWidth_vecHolds ht _ _ hhb))
            fun _ ⟨hf3, hres⟩ => ⟨(hf1.trans hf2).trans hf3, hres⟩
      · simp only [regMm_beq_false h2, Bool.false_eq_true, ↓reduceIte, emitClean_append,
          emitClean_cons, emitClean_nil]
        refine Program.wp.append (x64Vmovi_step_cast .mm14 w ht vd vd List.mem_cons_self
          (mm14_mem_cons vd) hne14d ca hv s) fun s1 ⟨hf1, hz1, hrd1⟩ =>
          Program.wp.mono (finish s1 r2 hrd1
            (by rw [hz1 r2 h2 (ne_of_not_mem_x64VecScratch hr2).1]
                exact setWidth_vecHolds ht _ _ hhb))
            fun _ ⟨hf2, hres⟩ => ⟨hf1.trans hf2, hres⟩
    | imm cb =>
      rcases hhb with rfl; dsimp only [x64EmitBinInPlaceIns] at hc
      simp only [Option.bind_eq_bind] at hc
      rcases Option.bind_eq_some_iff.mp hc with ⟨p1, hv1, hc⟩
      rcases Option.bind_eq_some_iff.mp hc with ⟨p2, hv2, hc⟩; cases Option.some.inj hc
      simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
      refine Program.wp.append (x64Vmovi_step_cast .mm14 w ht vd vd List.mem_cons_self
        (mm14_mem_cons vd) hne14d ca hv1 s) fun s1 ⟨hf1, _, hrd1⟩ =>
        Program.wp.append (x64Vmovi_scratch_step .mm14 .mm15 vd w ht
          mm15_mem_sc mm14_mem_sc hne145 cb hv2 s1) fun s2 ⟨hf2, hz2, h15⟩ =>
        Program.wp.mono (finish s2 .mm15 (by rw [hz2 vd hvd, hrd1]) h15)
          fun _ ⟨hf3, hres⟩ => ⟨(hf1.trans hf2).trans hf3, hres⟩

public theorem x64TernlogD_step [Host] (w : SlotWidth) (vd dst s2 s3 : RegMm)
    (hd : dst ∈ vd :: x64VecScratch) (imm : BitVec 8) (st : MachineData) :
    @Program.wp _ [x64TernlogD w dst s2 s3 imm]
      (fun st' => VecStepFrame vd st st' ∧
        (st'.zmms.get512 dst).setWidth w.bits = BitVec.ternaryLogic
          ((st.zmms.get512 dst).setWidth w.bits) ((st.zmms.get512 s2).setWidth w.bits)
          ((st.zmms.get512 s3).setWidth w.bits) imm)
      (fun _ _ => False) st := by
  refine Program.wp.mono (Directive.FallsTo.wp (x64Vpternlogd_fallsTo w dst s2 s3 imm st)) ?_
  rintro _ rfl
  refine ⟨⟨rfl, rfl, fun _ _ => rfl, fun vr hvr =>
    RegZmms.get512_set_avx_of_ne _ w (fun e => by subst e; exact hvr hd) _⟩, ?_⟩
  rw [RegZmms.get512_set_avx_same, BitVec.setWidth_setWidth_of_le _ w.bits_le_512,
    setWidth_ternaryLogic (x64W_bits_le_awBits w),
    BitVec.setWidth_setWidth_of_le _ (x64W_bits_le_awBits w),
    BitVec.setWidth_setWidth_of_le _ (x64W_bits_le_awBits w),
    BitVec.setWidth_setWidth_of_le _ (x64W_bits_le_awBits w)]

public theorem x64TernlogD_step_ty [Host] (w : SlotWidth) {t : Ty} (ht : t.size = w.bits)
    (vd s2 s3 : RegMm) (a b c : BitVec t.size) (imm : BitVec 8) (st : MachineData)
    (h1 : (st.zmms.get512 vd).setWidth w.bits = a.setWidth w.bits)
    (h2 : (st.zmms.get512 s2).setWidth w.bits = b.setWidth w.bits)
    (h3 : (st.zmms.get512 s3).setWidth w.bits = c.setWidth w.bits) :
    @Program.wp _ [x64TernlogD w vd s2 s3 imm]
      (fun s' => VecStepFrame vd st s' ∧
        (s'.zmms.get512 vd).setWidth t.size = BitVec.ternaryLogic a b c imm)
      (fun _ _ => False) st := by
  refine Program.wp.mono (x64TernlogD_step w vd vd s2 s3 List.mem_cons_self imm st) ?_
  rintro s' ⟨hf, hvd'⟩; refine ⟨hf, ?_⟩
  have h0 : (s'.zmms.get512 vd).setWidth w.bits =
      BitVec.ternaryLogic (a.setWidth w.bits) (b.setWidth w.bits) (c.setWidth w.bits) imm := by
    rw [hvd', h1, h2, h3]
  have h1' := congrArg (BitVec.setWidth t.size) h0
  rw [BitVec.setWidth_setWidth_of_le _ (Nat.le_of_eq ht),
    setWidth_ternaryLogic (Nat.le_of_eq ht),
    BitVec.setWidth_setWidth_of_le _ (Nat.le_of_eq ht),
    BitVec.setWidth_setWidth_of_le _ (Nat.le_of_eq ht),
    BitVec.setWidth_setWidth_of_le _ (Nat.le_of_eq ht),
    BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq] at h1'
  exact h1'

public theorem x64EmitTernlog1Vec_wp [Host] (w : SlotWidth) {vd rx : RegMm}
    {f0 f1 x : BitVec 512} {c : List Instr} {s : MachineData}
    (hc : x64EmitTernlog1VecIns w vd rx f0 f1 = some c) (hvd : vd ∉ x64VecScratch)
    (hx : (s.zmms.get512 rx).setWidth w.bits = x.setWidth w.bits) :
    @Program.wp _ (emitClean c) (fun s' => VecStepFrame vd s s' ∧
      (s'.zmms.get512 vd).setWidth w.bits = ((x &&& (f1 ^^^ f0)) ^^^ f0).setWidth w.bits)
      (fun _ _ => False) s := by
  have hne14d : .mm14 ≠ vd := (ne_of_not_mem_x64VecScratch hvd).1.symm
  have hne15d : .mm15 ≠ vd := (ne_of_not_mem_x64VecScratch hvd).2.symm
  have hne145 : (.mm14 : RegMm) ≠ .mm15 := by decide
  dsimp only [x64EmitTernlog1VecIns] at hc; simp only [Option.bind_eq_bind] at hc
  rcases Option.bind_eq_some_iff.mp hc with ⟨pk, hk, hc⟩
  rcases Option.bind_eq_some_iff.mp hc with ⟨pf, hf, hc⟩; cases Option.some.inj hc
  simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil,
    List.append_assoc, List.cons_append, List.nil_append]
  refine Program.wp.append (x64Vmov_self_or_step w vd rx s hx) fun s1 ⟨hf1, hvd1⟩ =>
    Program.wp.append (x64Vmovi_step .mm14 w .mm15 vd (mm15_mem_cons vd)
      (mm14_mem_cons vd) hne145 _ hk s1) fun s2 ⟨hf2, hz2, h15_2⟩ =>
    Program.wp.cons (x64TernlogD_step w vd vd .mm15 .mm15 List.mem_cons_self 0xC0#8 s2)
      fun s3 ⟨hf3, hvd3⟩ =>
    Program.wp.append (x64Vmovi_step .mm14 w .mm15 vd (mm15_mem_cons vd)
      (mm14_mem_cons vd) hne145 _ hf s3) fun s4 ⟨hf4, hz4, h15_4⟩ =>
    Program.wp.mono (x64TernlogD_step w vd vd .mm15 .mm15 List.mem_cons_self 0x3C#8 s4)
      fun _ ⟨hf5, hvd5⟩ => ⟨(((hf1.trans hf2).trans hf3).trans hf4).trans hf5, by
        rw [hvd5, ternaryLogic_0x3C, hz4 vd hne15d.symm hne14d.symm, hvd3, ternaryLogic_0xC0,
          hz2 vd hne15d.symm hne14d.symm, hvd1.2, h15_2, h15_4,
          ← BitVec.setWidth_and, ← BitVec.setWidth_xor]⟩

public theorem t_ternaryLogic_eq {w : Nat} (a b c : BitVec w) (imm : BitVec 8) :
    ternaryLogic a b c imm = BitVec.ternaryLogic a b c imm := rfl

public theorem ternlog_3reg_wp [Host] (w : SlotWidth) {t : Ty} (ht : t.size = w.bits)
    {vd ra sb sc : RegMm} {a b c : BitVec t.size} {imm : BitVec 8} {st : MachineData}
    (hvd : vd ∉ x64VecScratch) (hra : ra ∉ x64VecScratch)
    (hsb15 : sb ≠ .mm15) (hsc15 : sc ≠ .mm15)
    (ha : (st.zmms.get512 ra).setWidth w.bits = a.setWidth w.bits)
    (hb : (st.zmms.get512 sb).setWidth w.bits = b.setWidth w.bits)
    (hc : (st.zmms.get512 sc).setWidth w.bits = c.setWidth w.bits) :
    @Program.wp _ (if ra == vd then [x64TernlogD w vd sb sc imm]
      else if sb != vd && sc != vd then x64Vmov w vd ra ++ [x64TernlogD w vd sb sc imm]
      else x64Vmov w .mm15 vd ++ x64Vmov w vd ra ++
        [x64TernlogD w vd (if sb == vd then .mm15 else sb) (if sc == vd then .mm15 else sc) imm])
      (fun s' => VecStepFrame vd st s' ∧
        (s'.zmms.get512 vd).setWidth t.size = BitVec.ternaryLogic a b c imm)
      (fun _ _ => False) st := by
  have h15d : (.mm15 : RegMm) ≠ vd := (ne_of_not_mem_x64VecScratch hvd).2.symm
  have h15a : ra ≠ .mm15 := (ne_of_not_mem_x64VecScratch hra).2
  by_cases had : ra = vd
  · subst ra; rw [regMm_beq_true rfl, ite_eq_left rfl]
    exact x64TernlogD_step_ty w ht vd sb sc a b c imm st ha hb hc
  · rw [regMm_beq_false had, ite_eq_right Bool.false_ne_true]
    by_cases hbc : sb ≠ vd ∧ sc ≠ vd
    · simp only [bne, regMm_beq_false hbc.1, regMm_beq_false hbc.2,
        Bool.not_false, Bool.and_self, ↓reduceIte]
      refine Program.wp.append (x64Vmov_step w vd ra vd List.mem_cons_self st)
        fun s1 ⟨hf1, hz1, hvd1⟩ =>
        Program.wp.mono (x64TernlogD_step_ty w ht vd sb sc a b c imm s1
          (hvd1.trans ha) (by rw [hz1 sb hbc.1, hb]) (by rw [hz1 sc hbc.2, hc]))
          fun _ ⟨hf2, hres⟩ => ⟨hf1.trans hf2, hres⟩
    · have hnot : (sb != vd && sc != vd) = false := by
        cases hbd : (sb == vd) <;> cases hcd : (sc == vd)
        · exact absurd ⟨(fun e => by rw [regMm_beq_true e] at hbd; cases hbd),
            fun e => by rw [regMm_beq_true e] at hcd; cases hcd⟩ hbc
        all_goals simp [bne, hbd, hcd]
      rw [hnot, ite_eq_right Bool.false_ne_true, List.append_assoc]
      refine Program.wp.append (x64Vmov_step w .mm15 vd vd (mm15_mem_cons vd) st)
        fun s1 ⟨hf1, hz1, h15⟩ =>
        Program.wp.append (x64Vmov_step w vd ra vd List.mem_cons_self s1)
          fun s2 ⟨hf2, hz2, hvd2⟩ => ?_
      have hsrc : ∀ (r : RegMm) (val : BitVec t.size), r ≠ .mm15 →
          (st.zmms.get512 r).setWidth w.bits = val.setWidth w.bits →
          (s2.zmms.get512 (if r == vd then .mm15 else r)).setWidth w.bits =
            val.setWidth w.bits := fun r val hr15 hrval => by
        by_cases hrd : r = vd
        · subst hrd; rw [regMm_beq_true rfl, ite_eq_left rfl, hz2 .mm15 h15d, h15, hrval]
        · rw [regMm_beq_false hrd, ite_eq_right Bool.false_ne_true, hz2 r hrd, hz1 r hr15, hrval]
      exact Program.wp.mono (x64TernlogD_step_ty w ht vd _ _ a b c imm s2
        (by rw [hvd2, hz1 ra h15a, ha]) (hsrc sb b hsb15 hb) (hsrc sc c hsc15 hc))
        fun _ ⟨hf3, hres⟩ => ⟨(hf1.trans hf2).trans hf3, hres⟩

private theorem pargVecs_eq_vecs {t : Ty} (p : PArg Reg64 RegMm CondCode t) :
    pargVecs p = p.vecs := by cases p <;> rfl

public theorem pargVecs_sub_2_1 {a b : Ty} (pa : PArg Reg64 RegMm CondCode a)
    (pb : PArg Reg64 RegMm CondCode b) : ∀ vr ∈ pargVecs pa,
    vr ∈ tupArgVecs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [a, b]) (pa, pb, ()) :=
  fun _ h => List.mem_append_left _ (by dsimp only; rwa [← pargVecs_eq_vecs])

public theorem pargVecs_sub_2_2 {a b : Ty} (pa : PArg Reg64 RegMm CondCode a)
    (pb : PArg Reg64 RegMm CondCode b) : ∀ vr ∈ pargVecs pb,
    vr ∈ tupArgVecs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [a, b]) (pa, pb, ()) :=
  fun _ h => List.mem_append_right _
    (List.mem_append_left _ (by dsimp only; rwa [← pargVecs_eq_vecs]))

public theorem pargVecs_sub_3_1 {a b c : Ty} (pa : PArg Reg64 RegMm CondCode a)
    (pb : PArg Reg64 RegMm CondCode b) (pc : PArg Reg64 RegMm CondCode c) : ∀ vr ∈ pargVecs pa,
    vr ∈ tupArgVecs (R := Reg64) (V := RegMm) (C := CondCode)
      (ts := [a, b, c]) (pa, pb, pc, ()) :=
  fun _ h => List.mem_append_left _ (by dsimp only; rwa [← pargVecs_eq_vecs])

public theorem pargVecs_sub_3_2 {a b c : Ty} (pa : PArg Reg64 RegMm CondCode a)
    (pb : PArg Reg64 RegMm CondCode b) (pc : PArg Reg64 RegMm CondCode c) : ∀ vr ∈ pargVecs pb,
    vr ∈ tupArgVecs (R := Reg64) (V := RegMm) (C := CondCode)
      (ts := [a, b, c]) (pa, pb, pc, ()) :=
  fun _ h => List.mem_append_right _
    (List.mem_append_left _ (by dsimp only; rwa [← pargVecs_eq_vecs]))

public theorem pargVecs_sub_3_3 {a b c : Ty} (pa : PArg Reg64 RegMm CondCode a)
    (pb : PArg Reg64 RegMm CondCode b) (pc : PArg Reg64 RegMm CondCode c) : ∀ vr ∈ pargVecs pc,
    vr ∈ tupArgVecs (R := Reg64) (V := RegMm) (C := CondCode)
      (ts := [a, b, c]) (pa, pb, pc, ()) :=
  fun _ h => List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ (by dsimp only; rwa [← pargVecs_eq_vecs])))

public theorem vecOpFallsTo_P {h : Host} {k : Nat} {c : List Directive} {vd : RegMm} {t : Ty}
    {out : Val t} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (ht : t.size ≤ 512) (hp : P (out, ()))
    (hwp : @Program.wp h c (fun s' => VecStepFrame vd s s' ∧
      (s'.zmms.get512 vd).setWidth t.size = toBits t out) (fun _ _ => False) s) :
    x64Mach.FallsTo x64CondReads h k c ([] ++ x64Scratch) ([vd] ++ x64VecScratch) maskNone s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  x64FallsTo_widen (fun _ h => h) (fun _ h => h) (vecOpFallsTo ht hwp)
    (fun _ ⟨⟨rvs, hrv, htr⟩, hm⟩ => ⟨⟨rvs, hrv ▸ hp, htr⟩, hm⟩)

public theorem fallsTo_mono {d : Directive} {s : MachineData} {P Q : MachineData → Prop}
    (h : Directive.FallsTo d s P) (hpq : ∀ s', P s' → Q s') : Directive.FallsTo d s Q :=
  fun {_} p next jmp R hk => h p next jmp R fun s' hp => hk s' (hpq s' hp)

end OpSpecs

end LeanQbe.T.Amd64
