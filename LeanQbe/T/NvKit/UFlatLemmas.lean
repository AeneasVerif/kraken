/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.UFlat
import LeanQbe.T.FlatLemmas

/-!
# Untyped Flat IR Soundness & Completeness Step Lemmas (`NvKit.UFlatLemmas`)

Arch-free (`0` ISA imports, `<= std3`) bridge between `compileU`/`compileOp` and typed `TFlat`
denotation + `OpCode.wp`:
- `EnvRel`: pointwise correspondence between `Γ : List Ty`, typed `vs`, and untyped `uvs`.
- `compileUArg_eval` & `compileUArgs_eval`: operand evaluation correspondence.
- Bit-level equivalence lemmas for all scalar `UOp1`/`UOp2`/`UOp2D`/`UOp2R2`/`UOp3`/`UOp3R2`
  operations (`subW`, `negW`, `sextW`, `ashrW`, `rotlW`, `rotrW`, `bswapW`, `clzAux`, `ctzAux`,
  `popcntAux`, `sdivW`, `sremW`, `evalUCmp`, `evalUBoolCmp`, `addc`, `subb`, `umulw`).
- `compileOp_step`: unified bidirectional `OpCode.wp ↔` step theorem used by both soundness
  (`interpUMemo_wp_sound`) and completeness (`interpUMemo_wp_complete`) in `NvKit.Shard`.
-/

set_option autoImplicit false

namespace LeanQbe.T.NvKit

open LeanQbe.T

public section

/-! ## 1. `UWidth` Arithmetic Identities & `EnvRel` -/

private theorem uadd (a b : Nat) : Nat.add a b = a + b := rfl
private theorem usub (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem umul (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem udiv_eq (a b : Nat) : Nat.div a b = a / b := rfl
private theorem umod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private theorem ushr (x k : Nat) : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
private theorem ushl (x k : Nat) : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k
private theorem uland_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem ulor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl

theorem UWidth.mod_eq (w : UWidth) : w.mod = 2 ^ w.bits := by cases w <;> rfl
theorem UWidth.mask_eq (w : UWidth) : w.mask = 2 ^ w.bits - 1 := by cases w <;> rfl
theorem UWidth.signBit_eq (w : UWidth) : w.signBit = 2 ^ (w.bits - 1) := by cases w <;> rfl
theorem UWidth.shiftMask_eq (w : UWidth) : w.shiftMask = w.bits - 1 := by cases w <;> rfl
theorem UWidth.bits_pos (w : UWidth) : 0 < w.bits := by cases w <;> decide

private theorem land_mask (w : UWidth) (x : Nat) : Nat.land x w.mask = x % 2 ^ w.bits := by
  rw [uland_eq, w.mask_eq]; exact Nat.and_two_pow_sub_one_eq_mod x w.bits

private theorem land_255 (x : Nat) : Nat.land x 255 = x % 256 := by
  rw [uland_eq]; exact Nat.and_two_pow_sub_one_eq_mod x 8

private theorem land_1 (x : Nat) : Nat.land x 1 = x % 2 := by
  rw [uland_eq]; exact Nat.and_two_pow_sub_one_eq_mod x 1

private theorem land_shiftMask (w : UWidth) (x : Nat) : Nat.land x w.shiftMask = x % w.bits := by
  rw [uland_eq]; cases w
  · exact Nat.and_two_pow_sub_one_eq_mod x 3
  · exact Nat.and_two_pow_sub_one_eq_mod x 4
  · exact Nat.and_two_pow_sub_one_eq_mod x 5
  · exact Nat.and_two_pow_sub_one_eq_mod x 6

private theorem ble_false_lt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  have hiff : (Nat.ble a b = true) ↔ a ≤ b := by rw [Nat.ble_eq]
  rw [h] at hiff
  have hnot : ¬ (a ≤ b) := fun hle => by cases hiff.mpr hle
  omega

private theorem beq_false_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; subst heq; rw [Nat.beq_refl] at h; cases h

private theorem bv_getLsbD_eq {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = x.toNat.testBit i := rfl

private theorem bv_getLsbD_of_ge {w : Nat} (a : BitVec w) {j : Nat} (hj : w ≤ j) :
    a.getLsbD j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hj))

private theorem msb_iff_signBit {w : UWidth} (x : BitVec w.bits) :
    Nat.ble w.signBit x.toNat = x.msb := by
  rw [BitVec.msb_eq_decide]
  cases h : Nat.ble w.signBit x.toNat
  · have hlt := ble_false_lt h
    rw [w.signBit_eq] at hlt
    simp [show ¬ (2 ^ (w.bits - 1) ≤ x.toNat) by omega]
  · have hle := Nat.le_of_ble_eq_true h
    rw [w.signBit_eq] at hle
    simp [hle]

private theorem castTy_refl {V : Ty → Type} : ∀ (t : Ty) (v : V t), castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => by dsimp only [castTy]; simp
  | .float _, _ => by dsimp only [castTy]; simp
  | .pair a b, v => by
    dsimp only [castTy]
    cases h1 : tyDecEq a a with
    | isFalse hne => exact absurd rfl hne
    | isTrue heq1 =>
      cases h2 : tyDecEq b b with
      | isFalse hne => exact absurd rfl hne
      | isTrue heq2 =>
        have h1' : heq1 = rfl := rfl
        have h2' : heq2 = rfl := rfl
        subst h1'; subst h2'; rfl

/-- Pointwise correspondence relating type context `Γ`, typed runtime environment `vs`,
and untyped `Nat` environment `uvs`. -/
inductive EnvRel : List Ty → List ((t : Ty) × Val t) → List Nat → Prop where
  | nil : EnvRel [] [] []
  | cons {t : Ty} {v : Val t} {n : Nat} {Γ : List Ty}
      {vs : List ((u : Ty) × Val u)} {uvs : List Nat} :
      ValRep t v n → EnvRel Γ vs uvs → EnvRel (t :: Γ) (⟨t, v⟩ :: vs) (n :: uvs)

theorem EnvRel.pushTup :
    {ts : List Ty} → {xs : Tup Val ts} → {ns : List Nat} →
    {Γ : List Ty} → {vs : List ((u : Ty) × Val u)} → {uvs : List Nat} →
    TupValRep xs ns → EnvRel Γ vs uvs →
    EnvRel (pushTypes ts Γ) (LeanQbe.T.pushTup xs vs) (pushListRev ns uvs)
  | [], (), _, _, _, _, hns, henv => by subst hns; exact henv
  | _ :: ts', (_, xs), _ :: ns, _, _, _, ⟨hv, hxs⟩, henv =>
    EnvRel.pushTup (ts := ts') (xs := xs) (ns := ns) hxs (.cons hv henv)

theorem EnvRel.lookup {Γ : List Ty} {vs : List ((u : Ty) × Val u)} {uvs : List Nat}
    (henv : EnvRel Γ vs uvs) :
    ∀ {i : Nat} {t t' : Ty}, listGet? Γ i = some t' → t'.beq t = true →
      ∃ v : Val t, ∃ n : Nat,
        lookupV vs t i = some v ∧ listGetNat uvs i = some n ∧ ValRep t v n := by
  induction henv with
  | nil => intro i _ _ h; cases i <;> cases h
  | @cons t0 v0 n0 Γ' vs' uvs' hv0 _ ih =>
    intro i t t' hget hbeq
    cases i with
    | zero =>
      dsimp only [listGet?] at hget; cases hget
      have heq : t0 = t := Ty.beq_iff_eq.mp hbeq
      subst heq
      exact ⟨v0, n0, by dsimp only [lookupV, listGet?]; exact castTy_refl t0 v0, rfl, hv0⟩
    | succ i' => exact ih hget hbeq

theorem compileUArg_eval {Γ : List Ty} {vs : List ((u : Ty) × Val u)} {uvs : List Nat}
    (henv : EnvRel Γ vs uvs) {t : Ty} {a : Arg K t} {ua : UArg}
    (hc : compileUArg Γ t a = some ua) :
    ∃ (da : Arg Val t) (n : Nat),
      denoteArg vs a = some da ∧ evalUArg uvs ua = some n ∧ ValRep t da.val n := by
  cases a with
  | var i =>
    dsimp only [compileUArg] at hc
    cases hg : listGet? Γ i with
    | none => rw [hg] at hc; cases hc
    | some t' =>
      rw [hg] at hc; dsimp only at hc
      cases hb : t'.beq t with
      | false => rw [hb] at hc; cases hc
      | true =>
        rw [hb] at hc; cases hc
        obtain ⟨v, n, hlv, hln, hrep⟩ := EnvRel.lookup henv hg hb
        exact ⟨.var v, n, by dsimp only [denoteArg]; rw [hlv], hln, hrep⟩
  | imm c =>
    dsimp only [compileUArg] at hc
    cases his : isBitOrBool t with
    | false => rw [his] at hc; cases hc
    | true =>
      rw [his] at hc; cases hc
      refine ⟨.imm c, valToNat t c, rfl, rfl, ?_⟩
      cases t with
      | bool => rfl
      | bits _ => rfl
      | float _ => cases his
      | pair _ _ => cases his

theorem compileUArgs_eval {Γ : List Ty} {vs : List ((u : Ty) × Val u)} {uvs : List Nat}
    (henv : EnvRel Γ vs uvs) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {uargs : List UArg} →
    compileUArgs Γ args = some uargs →
    ∃ (dargs : Tup (Arg Val) ts) (ns : List Nat),
      denoteArgs vs args = some dargs ∧ evalUArgs uvs uargs = some ns ∧
      TupValRep (vals dargs) ns
  | [], (), _, hc => by cases hc; exact ⟨(), [], rfl, rfl, rfl⟩
  | _ :: _, (a, as), _, hc => by
    dsimp only [compileUArgs] at hc
    cases h1 : compileUArg Γ _ a with
    | none => rw [h1] at hc; cases hc
    | some ua =>
      rw [h1] at hc; dsimp only at hc
      cases h2 : compileUArgs Γ as with
      | none => rw [h2] at hc; cases hc
      | some uas =>
        rw [h2] at hc; cases hc
        obtain ⟨da, n, hda, hua, hr1⟩ := compileUArg_eval henv h1
        obtain ⟨das, ns, hdas, huas, hr2⟩ := compileUArgs_eval henv h2
        exact ⟨(da, das), n :: ns,
          by dsimp only [denoteArgs]; rw [hda, hdas],
          by dsimp only [evalUArgs]; rw [hua, huas],
          ⟨hr1, hr2⟩⟩

/-! ## 2. Scalar Bit-Vector Operation Equivalence Lemmas -/

private theorem subW_eq {w : UWidth} (a b : BitVec w.bits) :
    subW w a.toNat b.toNat = (a - b).toNat := by
  dsimp only [subW]; rw [BitVec.toNat_sub]; simp only [uadd, usub, w.mod_eq]
  have ha := a.isLt; have hb := b.isLt
  cases h : Nat.ble b.toNat a.toNat <;> dsimp only
  · have hlt := ble_false_lt h
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hle := Nat.le_of_ble_eq_true h
    rw [show 2 ^ w.bits - b.toNat + a.toNat = 2 ^ w.bits + (a.toNat - b.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem negW_eq {w : UWidth} (a : BitVec w.bits) :
    negW w a.toNat = (-a).toNat := by
  dsimp only [negW]; rw [BitVec.toNat_neg, usub, w.mod_eq]
  have ha := a.isLt
  cases h : Nat.beq a.toNat 0 <;> dsimp only
  · have hne := beq_false_ne h
    rw [Nat.mod_eq_of_lt (by omega)]
  · have heq := Nat.eq_of_beq_eq_true h
    rw [heq, Nat.sub_zero, Nat.mod_self]

private theorem sextW_eq {src dst : UWidth} (hle : src.bits ≤ dst.bits) (a : BitVec src.bits) :
    sextW src dst a.toNat = (a.signExtend dst.bits).toNat := by
  dsimp only [sextW]
  rw [msb_iff_signBit a, BitVec.toNat_signExtend, uadd, usub, src.mod_eq, dst.mod_eq,
    BitVec.toNat_setWidth]
  have ha := a.isLt
  have hpow : 2 ^ src.bits ≤ 2 ^ dst.bits := Nat.pow_le_pow_right (by decide) hle
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)]
  cases a.msb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem ashrW_eq {w : UWidth} (a b : BitVec w.bits) :
    ashrW w a.toNat b.toNat = (a.sshiftRight (b.toNat % w.bits)).toNat := by
  dsimp only [ashrW]
  rw [land_shiftMask, msb_iff_signBit a, BitVec.toNat_sshiftRight, usub, w.mask_eq]
  cases a.msb <;> rfl

private theorem rotlW_eq {w : UWidth} (a b : BitVec w.bits) :
    rotlW w a.toNat b.toNat = (a.rotateLeft (b.toNat % w.bits)).toNat := by
  dsimp only [rotlW]
  rw [land_shiftMask]
  have hk_lt : b.toNat % w.bits < w.bits := Nat.mod_lt _ w.bits_pos
  generalize b.toNat % w.bits = k at hk_lt ⊢
  have hkm : k % w.bits = k := Nat.mod_eq_of_lt hk_lt
  cases hk0 : Nat.beq k 0 <;> dsimp only
  · have hlt : Nat.lor (Nat.land (Nat.shiftLeft a.toNat k) w.mask)
        (Nat.shiftRight a.toNat (Nat.sub w.bits k)) < 2 ^ w.bits := by
      rw [ulor_eq, land_mask, ushr, usub]
      apply Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    have hbv : BitVec.ofNat w.bits (Nat.lor (Nat.land (Nat.shiftLeft a.toNat k) w.mask)
        (Nat.shiftRight a.toNat (Nat.sub w.bits k))) = a.rotateLeft k := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_rotateLeft, hkm, ulor_eq, land_mask,
        Nat.testBit_or, Nat.testBit_mod_two_pow, ushl, ushr, usub]
      have h1 : (a.toNat * 2 ^ k).testBit i = (a.toNat <<< k).testBit i := by rw [Nat.shiftLeft_eq]
      have h2 : (a.toNat / 2 ^ (w.bits - k)).testBit i = (a.toNat >>> (w.bits - k)).testBit i := by
        rw [Nat.shiftRight_eq_div_pow]
      rw [h1, h2, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      simp only [hi, decide_true, Bool.true_and, ← bv_getLsbD_eq]
      by_cases hik : i < k
      · simp only [hik, ↓reduceIte, show ¬ (k ≤ i) by omega, decide_false, Bool.false_and,
          Bool.false_or]
      · simp only [hik, ↓reduceIte, show k ≤ i by omega, decide_true, Bool.true_and]
        have hge : w.bits ≤ (w.bits - k) + i := by omega
        rw [bv_getLsbD_of_ge a hge, Bool.or_false]
    have hto := congrArg BitVec.toNat hbv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hto
    exact hto
  · have hk' : k = 0 := Nat.eq_of_beq_eq_true hk0
    rw [hk', BitVec.toNat_rotateLeft]
    have hshr : a.toNat >>> w.bits = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt a.isLt
    simp [hshr]

private theorem rotrW_eq {w : UWidth} (a b : BitVec w.bits) :
    rotrW w a.toNat b.toNat = (a.rotateRight (b.toNat % w.bits)).toNat := by
  dsimp only [rotrW]
  rw [land_shiftMask]
  have hk_lt : b.toNat % w.bits < w.bits := Nat.mod_lt _ w.bits_pos
  generalize b.toNat % w.bits = k at hk_lt ⊢
  have hkm : k % w.bits = k := Nat.mod_eq_of_lt hk_lt
  cases hk0 : Nat.beq k 0 <;> dsimp only
  · have hlt : Nat.lor (Nat.shiftRight a.toNat k)
        (Nat.land (Nat.shiftLeft a.toNat (Nat.sub w.bits k)) w.mask) < 2 ^ w.bits := by
      rw [ulor_eq, land_mask, ushr]
      apply Nat.or_lt_two_pow
      · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
      · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hbv : BitVec.ofNat w.bits (Nat.lor (Nat.shiftRight a.toNat k)
        (Nat.land (Nat.shiftLeft a.toNat (Nat.sub w.bits k)) w.mask)) = a.rotateRight k := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_rotateRight, hkm, ulor_eq, land_mask,
        Nat.testBit_or, Nat.testBit_mod_two_pow, ushl, ushr, usub]
      have h1 : (a.toNat / 2 ^ k).testBit i = (a.toNat >>> k).testBit i := by
        rw [Nat.shiftRight_eq_div_pow]
      have h2 : (a.toNat * 2 ^ (w.bits - k)).testBit i = (a.toNat <<< (w.bits - k)).testBit i := by
        rw [Nat.shiftLeft_eq]
      rw [h1, h2, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      simp only [hi, decide_true, Bool.true_and, ← bv_getLsbD_eq]
      by_cases hik : i < w.bits - k
      · simp only [hik, ↓reduceIte, show ¬ (w.bits - k ≤ i) by omega, decide_false,
          Bool.false_and, Bool.or_false]
      · simp only [hik, ↓reduceIte, show w.bits - k ≤ i by omega, decide_true, Bool.true_and]
        have hge : w.bits ≤ k + i := by omega
        rw [bv_getLsbD_of_ge a hge, Bool.false_or]
    have hto := congrArg BitVec.toNat hbv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hto
    exact hto
  · have hk' : k = 0 := Nat.eq_of_beq_eq_true hk0
    rw [hk', BitVec.toNat_rotateRight]
    have hshl : a.toNat <<< w.bits % 2 ^ w.bits = 0 := by
      rw [Nat.shiftLeft_eq, Nat.mul_mod_left]
    simp [hshl]

private theorem lor_shift_add {a b k : Nat} (hb : b < 2 ^ k) :
    Nat.lor (Nat.shiftLeft a k) b = a * 2 ^ k + b := by
  change (a <<< k) ||| b = a * 2 ^ k + b
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

private theorem bswapBits_go_toNat {w : Nat} (x : BitVec w) :
    ∀ n, (bswapBits.go x (n + 1)).toNat =
      (bswapBits.go x n).toNat * 256 + (x.toNat / 2 ^ (8 * n)) % 256 := by
  intro n
  dsimp only [bswapBits.go]
  rw [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat]
  have hb : (x.toNat >>> (8 * n)) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

private theorem bswapW_eq {w : UWidth} (a : BitVec w.bits) :
    bswapW w a.toNat = (bswapBits a).toNat := by
  have g0 : (bswapBits.go a 0).toNat = 0 := rfl
  have g1 : (bswapBits.go a 1).toNat = (bswapBits.go a 0).toNat * 256 + a.toNat % 256 := by
    simpa using bswapBits_go_toNat a 0
  have g2 : (bswapBits.go a 2).toNat =
      (bswapBits.go a 1).toNat * 256 + (a.toNat / 2 ^ 8) % 256 := bswapBits_go_toNat a 1
  have g3 : (bswapBits.go a 3).toNat =
      (bswapBits.go a 2).toNat * 256 + (a.toNat / 2 ^ 16) % 256 := bswapBits_go_toNat a 2
  have g4 : (bswapBits.go a 4).toNat =
      (bswapBits.go a 3).toNat * 256 + (a.toNat / 2 ^ 24) % 256 := bswapBits_go_toNat a 3
  have g5 : (bswapBits.go a 5).toNat =
      (bswapBits.go a 4).toNat * 256 + (a.toNat / 2 ^ 32) % 256 := bswapBits_go_toNat a 4
  have g6 : (bswapBits.go a 6).toNat =
      (bswapBits.go a 5).toNat * 256 + (a.toNat / 2 ^ 40) % 256 := bswapBits_go_toNat a 5
  have g7 : (bswapBits.go a 7).toNat =
      (bswapBits.go a 6).toNat * 256 + (a.toNat / 2 ^ 48) % 256 := bswapBits_go_toNat a 6
  have g8 : (bswapBits.go a 8).toNat =
      (bswapBits.go a 7).toNat * 256 + (a.toNat / 2 ^ 56) % 256 := bswapBits_go_toNat a 7
  cases w
  · have ha : a.toNat < 2 ^ 8 := a.isLt
    dsimp only [bswapW, bswapBits]
    rw [BitVec.toNat_setWidth, show UWidth.w8.bits / 8 = 1 from rfl, g1, g0]
    change a.toNat = (0 * 256 + a.toNat % 256) % 2 ^ 8; omega
  · have ha : a.toNat < 2 ^ 16 := a.isLt
    dsimp only [bswapW, bswapBits]
    rw [BitVec.toNat_setWidth, show UWidth.w16.bits / 8 = 2 from rfl, g2, g1, g0]
    rw [land_255, ushr, lor_shift_add (k := 8) (by omega)]
    have hm1 : a.toNat / 2 ^ 8 % 256 = a.toNat / 2 ^ 8 := Nat.mod_eq_of_lt (by omega)
    rw [hm1]; change _ = _ % 2 ^ 16; omega
  · have ha : a.toNat < 2 ^ 32 := a.isLt
    dsimp only [bswapW, bswapBits]
    rw [BitVec.toNat_setWidth, show UWidth.w32.bits / 8 = 4 from rfl, g4, g3, g2, g1, g0]
    simp only [land_255, ushr]
    have hb3 : a.toNat / 2 ^ 24 < 256 := by omega
    rw [lor_shift_add (k := 8) hb3,
      lor_shift_add (k := 16) (by omega),
      lor_shift_add (k := 24) (by omega)]
    have hm3 : a.toNat / 2 ^ 24 % 256 = a.toNat / 2 ^ 24 := Nat.mod_eq_of_lt hb3
    rw [hm3]; change _ = _ % 2 ^ 32; omega
  · have ha : a.toNat < 2 ^ 64 := a.isLt
    dsimp only [bswapW, bswapBits]
    rw [BitVec.toNat_setWidth, show UWidth.w64.bits / 8 = 8 from rfl,
      g8, g7, g6, g5, g4, g3, g2, g1, g0]
    simp only [land_255, ushr]
    have hb7 : a.toNat / 2 ^ 56 < 256 := by omega
    rw [lor_shift_add (k := 8) hb7,
      lor_shift_add (k := 16) (by omega),
      lor_shift_add (k := 24) (by omega),
      lor_shift_add (k := 32) (by omega),
      lor_shift_add (k := 40) (by omega),
      lor_shift_add (k := 48) (by omega),
      lor_shift_add (k := 56) (by omega)]
    have hm7 : a.toNat / 2 ^ 56 % 256 = a.toNat / 2 ^ 56 := Nat.mod_eq_of_lt hb7
    rw [hm7]; change _ = _ % 2 ^ 64; omega

private theorem clzAux_eq : ∀ (n a : Nat), a < 2 ^ n →
    clzAux n a = if a = 0 then n else n - (a.log2 + 1)
  | 0, a, ha => by
    have h0 : a = 0 := by omega
    subst h0; rfl
  | n + 1, a, ha => by
    dsimp only [clzAux]
    have hbit : Nat.land (Nat.shiftRight a n) 1 = (a / 2 ^ n) % 2 := by
      rw [land_1, ushr]
    rw [hbit]
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    by_cases hhi : 2 ^ n ≤ a
    · have hq : a / 2 ^ n = 1 := by
        have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
        have h1 : 1 ≤ a / 2 ^ n := Nat.div_pos hhi hp
        have h2 : a / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
        omega
      rw [hq]; dsimp only
      have ha0 : a ≠ 0 := by have := Nat.pow_pos (a := 2) (n := n) (by decide); omega
      have hlog : a.log2 = n := by
        have hle : n ≤ a.log2 := (Nat.le_log2 ha0).mpr hhi
        have hlt : a.log2 < n + 1 := (Nat.log2_lt ha0).mpr ha
        omega
      simp [ha0, hlog]
    · have hq : a / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq]; dsimp only; rw [uadd, clzAux_eq n a (by omega)]
      by_cases ha0 : a = 0
      · simp [ha0]; omega
      · have hlog : a.log2 < n := (Nat.log2_lt ha0).mpr (by omega)
        simp [ha0]; omega

private theorem clz_eq {w : UWidth} (a : BitVec w.bits) :
    clzAux w.bits a.toNat = a.clz.toNat := by
  rw [clzAux_eq w.bits a.toNat a.isLt, BitVec.toNat_clz]
  by_cases h0 : a = 0
  · subst h0; simp
  · have hne : a.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
    have hne0 : a ≠ 0#w.bits := h0
    simp [hne0, hne]

private theorem clzAux_of_getLsbD {w : Nat} (x : BitVec w) :
    ∀ k ≤ w, clzAux k x.toNat =
      match k with
      | 0 => 0
      | k' + 1 => if x.getLsbD k' then 0 else 1 + clzAux k' x.toNat := by
  intro k _
  cases k with
  | zero => rfl
  | succ k' =>
    dsimp only [clzAux]
    have hbit : Nat.land (Nat.shiftRight x.toNat k') 1 = (x.getLsbD k').toNat := by
      rw [bv_getLsbD_eq, Nat.testBit, land_1, ushr, ← Nat.shiftRight_eq_div_pow,
        Nat.and_comm 1 _, Nat.and_two_pow_sub_one_eq_mod (n := 1)]
      cases Nat.mod_two_eq_zero_or_one (x.toNat >>> k') with
      | inl h => rw [h]; rfl
      | inr h => rw [h]; rfl
    cases hb : x.getLsbD k' <;> rw [hb] at hbit <;> rw [hbit] <;> rfl

private theorem ctzAux_eq_clzAux_rev {w : Nat} (x : BitVec w) :
    ∀ (k : Nat), k ≤ w → ctzAux k (x.toNat / 2 ^ (w - k)) = clzAux k x.reverse.toNat
  | 0, _ => rfl
  | k + 1, hk => by
    rw [clzAux_of_getLsbD x.reverse (k + 1) hk]
    dsimp only [ctzAux]
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD]
    have hlt : k < w := by omega
    have hbit : Nat.land (x.toNat / 2 ^ (w - (k + 1))) 1 = (x.getLsbD (w - 1 - k)).toNat := by
      have hidx : w - (k + 1) = w - 1 - k := by omega
      rw [hidx, bv_getLsbD_eq, Nat.testBit, land_1, ← Nat.shiftRight_eq_div_pow,
        Nat.and_comm 1 _, Nat.and_two_pow_sub_one_eq_mod (n := 1)]
      cases Nat.mod_two_eq_zero_or_one (x.toNat >>> (w - 1 - k)) with
      | inl h => rw [h]; rfl
      | inr h => rw [h]; rfl
    have hdiv : Nat.shiftRight (x.toNat / 2 ^ (w - (k + 1))) 1 = x.toNat / 2 ^ (w - k) := by
      rw [ushr, Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (w - (k + 1)).succ = w - k by omega]
    simp only [hlt, decide_true, Bool.true_and]
    cases hb : x.getLsbD (w - 1 - k)
    · rw [hb] at hbit; rw [hbit, hdiv]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [uadd, ctzAux_eq_clzAux_rev x k (by omega)]; rfl
    · rw [hb] at hbit; rw [hbit]; rfl

private theorem ctz_eq {w : UWidth} (a : BitVec w.bits) :
    ctzAux w.bits a.toNat = a.reverse.clz.toNat := by
  have h := ctzAux_eq_clzAux_rev a w.bits (Nat.le_refl _)
  rw [Nat.sub_self, Nat.pow_zero, Nat.div_one] at h
  rw [h, clz_eq a.reverse]

private theorem popcntAux_add_step : ∀ (k a : Nat),
    popcntAux (k + 1) a = popcntAux k a + (a.testBit k).toNat
  | 0, a => by
    dsimp only [popcntAux]
    rw [uadd, Nat.add_zero, Nat.zero_add, Nat.testBit_zero, land_1]
    cases Nat.mod_two_eq_zero_or_one a with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl
  | k + 1, a => by
    change Nat.add (Nat.land a 1) (popcntAux (k + 1) (Nat.shiftRight a 1)) =
      Nat.add (Nat.land a 1) (popcntAux k (Nat.shiftRight a 1)) + (a.testBit (k + 1)).toNat
    rw [uadd, uadd, popcntAux_add_step k (Nat.shiftRight a 1), Nat.testBit_succ, ← Nat.add_assoc]
    rfl

private theorem cpopNatRec_eq {w : Nat} (x : BitVec w) :
    ∀ (k acc : Nat), x.cpopNatRec k acc = acc + popcntAux k x.toNat
  | 0, acc => by dsimp only [BitVec.cpopNatRec, popcntAux]; omega
  | k + 1, acc => by
    rw [BitVec.cpopNatRec, cpopNatRec_eq x k, popcntAux_add_step k x.toNat, bv_getLsbD_eq]
    omega

private theorem popcnt_eq {w : UWidth} (a : BitVec w.bits) :
    popcntAux w.bits a.toNat = a.cpop.toNat := by
  rw [BitVec.toNat_cpop, cpopNatRec_eq a w.bits 0, Nat.zero_add]

private theorem signedKey_lt_iff {w : UWidth} (a b : BitVec w.bits) :
    signedKey w a.toNat < signedKey w b.toNat ↔ a.slt b = true := by
  dsimp only [signedKey]
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [uadd, usub, w.signBit_eq]
  have ha := a.isLt; have hb := b.isLt
  have h2 : 2 * 2 ^ (w.bits - 1) = 2 ^ w.bits := by cases w <;> decide
  cases h1 : Nat.ble (2 ^ (w.bits - 1)) a.toNat <;>
    cases h2' : Nat.ble (2 ^ (w.bits - 1)) b.toNat <;> dsimp only
  · have := ble_false_lt h1; have := ble_false_lt h2'
    simp only [show 2 * a.toNat < 2 ^ w.bits by omega, show 2 * b.toNat < 2 ^ w.bits by omega,
      ↓reduceIte]; omega
  · have := ble_false_lt h1; have := Nat.le_of_ble_eq_true h2'
    simp only [show 2 * a.toNat < 2 ^ w.bits by omega, show ¬ (2 * b.toNat < 2 ^ w.bits) by omega,
      ↓reduceIte]; omega
  · have := Nat.le_of_ble_eq_true h1; have := ble_false_lt h2'
    simp only [show ¬ (2 * a.toNat < 2 ^ w.bits) by omega, show 2 * b.toNat < 2 ^ w.bits by omega,
      ↓reduceIte]; omega
  · have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2'
    simp only [show ¬ (2 * a.toNat < 2 ^ w.bits) by omega,
      show ¬ (2 * b.toNat < 2 ^ w.bits) by omega, ↓reduceIte]; omega

private theorem signedKey_le_iff {w : UWidth} (a b : BitVec w.bits) :
    signedKey w a.toNat ≤ signedKey w b.toNat ↔ a.sle b = true := by
  dsimp only [signedKey]
  rw [BitVec.sle_iff_toInt_le, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [uadd, usub, w.signBit_eq]
  have ha := a.isLt; have hb := b.isLt
  have h2 : 2 * 2 ^ (w.bits - 1) = 2 ^ w.bits := by cases w <;> decide
  cases h1 : Nat.ble (2 ^ (w.bits - 1)) a.toNat <;>
    cases h2' : Nat.ble (2 ^ (w.bits - 1)) b.toNat <;> dsimp only
  · have := ble_false_lt h1; have := ble_false_lt h2'
    simp only [show 2 * a.toNat < 2 ^ w.bits by omega, show 2 * b.toNat < 2 ^ w.bits by omega,
      ↓reduceIte]; omega
  · have := ble_false_lt h1; have := Nat.le_of_ble_eq_true h2'
    simp only [show 2 * a.toNat < 2 ^ w.bits by omega, show ¬ (2 * b.toNat < 2 ^ w.bits) by omega,
      ↓reduceIte]; omega
  · have := Nat.le_of_ble_eq_true h1; have := ble_false_lt h2'
    simp only [show ¬ (2 * a.toNat < 2 ^ w.bits) by omega, show 2 * b.toNat < 2 ^ w.bits by omega,
      ↓reduceIte]; omega
  · have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2'
    simp only [show ¬ (2 * a.toNat < 2 ^ w.bits) by omega,
      show ¬ (2 * b.toNat < 2 ^ w.bits) by omega, ↓reduceIte]; omega

private theorem boolToNat_eq (b : Bool) : boolToNat b = b.toNat := by cases b <;> rfl

private theorem evalUCmp_eq {w : UWidth} (o : CmpOp) (a b : BitVec w.bits) :
    evalUCmp o w a.toNat b.toNat = (o.evalBits a b).toNat := by
  cases o <;> dsimp only [evalUCmp, CmpOp.evalBits]
  · rw [boolToNat_eq]; cases h : Nat.beq a.toNat b.toNat
    · have := beq_false_ne h; simp [show a ≠ b from fun e => this (congrArg BitVec.toNat e)]
    · have := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h); simp [this]
  · cases h : Nat.beq a.toNat b.toNat
    · have := beq_false_ne h; simp [show a ≠ b from fun e => this (congrArg BitVec.toNat e)]
    · have := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h); simp [this]
  · rw [BitVec.ult]; cases h : Nat.ble b.toNat a.toNat
    · have := ble_false_lt h; simp [this]
    · have := Nat.le_of_ble_eq_true h; simp [show ¬ (a.toNat < b.toNat) by omega]
  · rw [boolToNat_eq, BitVec.ule]; cases h : Nat.ble a.toNat b.toNat
    · have := ble_false_lt h; simp [show ¬ (a.toNat ≤ b.toNat) by omega]
    · have := Nat.le_of_ble_eq_true h; simp [this]
  · rw [BitVec.ult]; cases h : Nat.ble a.toNat b.toNat
    · have := ble_false_lt h; simp [this]
    · have := Nat.le_of_ble_eq_true h; simp [show ¬ (b.toNat < a.toNat) by omega]
  · rw [boolToNat_eq, BitVec.ule]; cases h : Nat.ble b.toNat a.toNat
    · have := ble_false_lt h; simp [show ¬ (b.toNat ≤ a.toNat) by omega]
    · have := Nat.le_of_ble_eq_true h; simp [this]
  · cases h : Nat.ble (signedKey w b.toNat) (signedKey w a.toNat)
    · have hlt := (signedKey_lt_iff a b).mp (ble_false_lt h); rw [hlt]; rfl
    · have hge := Nat.le_of_ble_eq_true h
      cases hs : a.slt b
      · rfl
      · have := (signedKey_lt_iff a b).mpr hs; omega
  · rw [boolToNat_eq]; cases h : Nat.ble (signedKey w a.toNat) (signedKey w b.toNat)
    · have hgt := ble_false_lt h
      cases hs : a.sle b
      · rfl
      · have := (signedKey_le_iff a b).mpr hs; omega
    · have hle := (signedKey_le_iff a b).mp (Nat.le_of_ble_eq_true h); rw [hle]
  · cases h : Nat.ble (signedKey w a.toNat) (signedKey w b.toNat)
    · have hlt := (signedKey_lt_iff b a).mp (ble_false_lt h); rw [hlt]; rfl
    · have hge := Nat.le_of_ble_eq_true h
      cases hs : b.slt a
      · rfl
      · have := (signedKey_lt_iff b a).mpr hs; omega
  · rw [boolToNat_eq]; cases h : Nat.ble (signedKey w b.toNat) (signedKey w a.toNat)
    · have hgt := ble_false_lt h
      cases hs : b.sle a
      · rfl
      · have := (signedKey_le_iff b a).mpr hs; omega
    · have hle := (signedKey_le_iff b a).mp (Nat.le_of_ble_eq_true h); rw [hle]

private theorem evalUBoolCmp_eq (o : CmpOp) (a b : Bool) :
    evalUBoolCmp o a.toNat b.toNat = (o.evalBool a b).toNat := by
  cases o <;> cases a <;> cases b <;> rfl

private theorem neg_toNat_of_msb {w : UWidth} (x : BitVec w.bits) (hx : x.msb = true) :
    (-x).toNat = w.mod - x.toNat := by
  rw [← msb_iff_signBit] at hx
  have hge := Nat.le_of_ble_eq_true hx
  rw [w.signBit_eq] at hge
  have hxpos : 0 < x.toNat := by cases w <;> dsimp [UWidth.bits] at hge ⊢ <;> omega
  have hlt := x.isLt
  rw [BitVec.toNat_neg, w.mod_eq, Nat.mod_eq_of_lt (by omega)]

private theorem bv_udiv_toNat {n : Nat} (x y : BitVec n) : (x.udiv y).toNat = x.toNat / y.toNat :=
  BitVec.toNat_udiv

private theorem bv_umod_toNat {n : Nat} (x y : BitVec n) : (x.umod y).toNat = x.toNat % y.toNat :=
  BitVec.toNat_umod

private theorem sdivW_eq {w : UWidth} (a b : BitVec w.bits) :
    sdivW w a.toNat b.toNat = (a.sdiv b).toNat := by
  dsimp only [sdivW, BitVec.sdiv]
  rw [msb_iff_signBit a, msb_iff_signBit b]
  have ha := a.isLt
  cases hma : a.msb <;> cases hmb : b.msb <;> dsimp only
  · rw [udiv_eq, land_mask, bv_udiv_toNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]; rfl
  · rw [usub, ← neg_toNat_of_msb b hmb, udiv_eq, land_mask,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha),
      ← bv_udiv_toNat]
    exact negW_eq (a.udiv (-b))
  · rw [usub, ← neg_toNat_of_msb a hma, udiv_eq, land_mask,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (-a).isLt),
      ← bv_udiv_toNat]
    exact negW_eq ((-a).udiv b)
  · rw [usub, usub, ← neg_toNat_of_msb a hma, ← neg_toNat_of_msb b hmb, udiv_eq, land_mask,
      bv_udiv_toNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (-a).isLt)]; rfl

private theorem sremW_eq {w : UWidth} (a b : BitVec w.bits) :
    sremW w a.toNat b.toNat = (a.srem b).toNat := by
  dsimp only [sremW, BitVec.srem]
  rw [msb_iff_signBit a, msb_iff_signBit b]
  cases hma : a.msb <;> cases hmb : b.msb <;> dsimp only
  · rw [umod_eq, bv_umod_toNat]
  · rw [usub, ← neg_toNat_of_msb b hmb, umod_eq, bv_umod_toNat]; rfl
  · rw [usub, ← neg_toNat_of_msb a hma, umod_eq, ← bv_umod_toNat]
    exact negW_eq ((-a).umod b)
  · rw [usub, usub, ← neg_toNat_of_msb a hma, ← neg_toNat_of_msb b hmb, umod_eq, ← bv_umod_toNat]
    exact negW_eq ((-a).umod (-b))

private theorem sdivDefined_iff {w : UWidth} (a b : BitVec w.bits) :
    sdivDefined a b = true ↔
      Nat.beq b.toNat 0 = false ∧
      (Nat.beq a.toNat w.signBit && Nat.beq b.toNat w.mask) = false := by
  dsimp only [sdivDefined]
  have hint : (BitVec.intMin w.bits).toNat = w.signBit := by cases w <;> decide
  have hall : (BitVec.allOnes w.bits).toNat = w.mask := by cases w <;> decide
  have hb0 : (b != 0) = true ↔ Nat.beq b.toNat 0 = false := by
    cases hb : Nat.beq b.toNat 0
    · have hne := beq_false_ne hb
      have hne' : b ≠ 0#w.bits := fun e => hne (by rw [e]; rfl)
      simp [bne_iff_ne, hne']
    · have heq : b = 0 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb)
      simp [heq]
  have hov : (a == BitVec.intMin w.bits && b == BitVec.allOnes w.bits) =
      (Nat.beq a.toNat w.signBit && Nat.beq b.toNat w.mask) := by
    have ha : (a == BitVec.intMin w.bits) = Nat.beq a.toNat w.signBit := by
      rw [← hint]
      cases h : Nat.beq a.toNat (BitVec.intMin w.bits).toNat
      · have := beq_false_ne h
        simp [show a ≠ BitVec.intMin w.bits from fun e => this (congrArg BitVec.toNat e)]
      · have := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h); simp [this]
    have hb : (b == BitVec.allOnes w.bits) = Nat.beq b.toNat w.mask := by
      rw [← hall]
      cases h : Nat.beq b.toNat (BitVec.allOnes w.bits).toNat
      · have := beq_false_ne h
        simp [show b ≠ BitVec.allOnes w.bits from fun e => this (congrArg BitVec.toNat e)]
      · have := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h); simp [this]
    rw [ha, hb]
  rw [Bool.and_eq_true, Bool.not_eq_true', hb0, hov]

/-! ## 3. Modular Helpers & Unified Bidirectional `compileOp_step` Theorem -/

private theorem compileOp1_finish {Γ : List Ty} {t : Ty} {a : Arg K t} {ua : UArg}
    {vs : List ((u : Ty) × Val u)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    (ha : compileUArg Γ t a = some ua)
    {op1 : UOp1} {tblD utbl cache go ls uk s out}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (.let1 op1 ua uk) s = some out) :
    ∃ (da : Arg Val t) (av : Nat),
      denoteArg vs a = some da ∧ ValRep t da.val av ∧
      interpUMemoStep tblD utbl cache go ls (evalUOp1 op1 av :: uvs) uk s = some out := by
  obtain ⟨da, av, hda, hua, hrep⟩ := compileUArg_eval henv ha
  dsimp only [interpUMemoStep] at hrun; rw [hua] at hrun
  exact ⟨da, av, hda, hrep, hrun⟩

private theorem compileOp2_finish {Γ : List Ty} {t u : Ty} {a : Arg K t} {b : Arg K u}
    {ua ub : UArg} {vs : List ((x : Ty) × Val x)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    (ha : compileUArg Γ t a = some ua) (hb : compileUArg Γ u b = some ub)
    {op2 : UOp2} {tblD utbl cache go ls uk s out}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (.let2 op2 ua ub uk) s = some out) :
    ∃ (da : Arg Val t) (db : Arg Val u) (av bv : Nat),
      denoteArg vs a = some da ∧ denoteArg vs b = some db ∧
      ValRep t da.val av ∧ ValRep u db.val bv ∧
      interpUMemoStep tblD utbl cache go ls (evalUOp2 op2 av bv :: uvs) uk s = some out := by
  obtain ⟨da, av, hda, hua, hrepa⟩ := compileUArg_eval henv ha
  obtain ⟨db, bv, hdb, hub, hrepb⟩ := compileUArg_eval henv hb
  dsimp only [interpUMemoStep] at hrun; rw [hua, hub] at hrun
  exact ⟨da, db, av, bv, hda, hdb, hrepa, hrepb, hrun⟩

private theorem compileOp2D_finish {Γ : List Ty} {t u : Ty} {a : Arg K t} {b : Arg K u}
    {ua ub : UArg} {vs : List ((x : Ty) × Val x)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    (ha : compileUArg Γ t a = some ua) (hb : compileUArg Γ u b = some ub)
    {op2 : UOp2D} {tblD utbl cache go ls uk s out}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (.let2D op2 ua ub uk) s = some out) :
    ∃ (da : Arg Val t) (db : Arg Val u) (av bv rv : Nat),
      denoteArg vs a = some da ∧ denoteArg vs b = some db ∧
      ValRep t da.val av ∧ ValRep u db.val bv ∧
      evalUOp2D op2 av bv = some rv ∧
      interpUMemoStep tblD utbl cache go ls (rv :: uvs) uk s = some out := by
  obtain ⟨da, av, hda, hua, hrepa⟩ := compileUArg_eval henv ha
  obtain ⟨db, bv, hdb, hub, hrepb⟩ := compileUArg_eval henv hb
  dsimp only [interpUMemoStep] at hrun; rw [hua, hub] at hrun; dsimp only at hrun
  cases hev : evalUOp2D op2 av bv with
  | none => rw [hev] at hrun; cases hrun
  | some rv => rw [hev] at hrun; exact ⟨da, db, av, bv, rv, hda, hdb, hrepa, hrepb, hev, hrun⟩

private theorem compileOp_bitcast_rep {t u : Ty} {v : Val t} {av : Nat}
    (ht : isBitOrBool t = true) (hu : isBitOrBool u = true)
    (hsz : t.size = u.size) (hrep : ValRep t v av) :
    ValRep u (ofBits u ((toBits t v).cast hsz)) av := by
  cases t <;> cases u <;> try cases ht <;> try cases hu
  · dsimp only [ValRep, toBits, ofBits] at hrep ⊢
    cases v <;> rw [hrep] <;> simp [BitVec.ofBool]
  · dsimp only [Ty.size] at hsz; subst hsz
    dsimp only [ValRep, toBits, ofBits] at hrep ⊢; rw [hrep]; cases v <;> rfl
  · dsimp only [Ty.size] at hsz; subst hsz
    dsimp only [ValRep, toBits, ofBits] at hrep ⊢; rw [hrep]
    have hvlt := v.isLt
    change v.toNat = ((v.cast rfl).getLsbD 0).toNat
    rw [BitVec.getLsbD_cast, bv_getLsbD_eq, Nat.testBit_zero]
    cases Nat.mod_two_eq_zero_or_one v.toNat with
    | inl h0 => rw [h0]; simp; omega
    | inr h1 => rw [h1]; simp; omega
  · dsimp only [Ty.size] at hsz; subst hsz
    dsimp only [ValRep, toBits, ofBits] at hrep ⊢; exact hrep

private theorem compileOp1_neg_step {Γ : List Ty} {t : Ty} {args : Tup (Arg K) [t]}
    {mk : UFlat → UFlat} (hcomp : compileOpCode Γ (.neg t) args = some mk)
    {vs : List ((u : Ty) × Val u)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    {tblD utbl cache go ls uk s out}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (mk uk) s = some out) :
    ∃ (dargs : Tup (Arg Val) [t]) (r : Tup Val [t]) (ns : List Nat),
      denoteArgs vs args = some dargs ∧ TupValRep r ns ∧
      interpUMemoStep tblD utbl cache go ls (pushListRev ns uvs) uk s = some out ∧
      (∀ P : Tup Val [t] → Prop, (OpCode.neg t).wp (vals dargs) P ↔ P r) := by
  rcases args with ⟨a, ⟨⟩⟩
  dsimp only [compileOpCode] at hcomp
  cases t with
  | bool =>
    dsimp only at hcomp
    cases ha : compileUArg Γ .bool a <;> rw [ha] at hcomp <;> cases hcomp
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    exact ⟨(da, ()), (da.val, ()), [av],
      by dsimp only [denoteArgs]; rw [hda], ⟨hrep, rfl⟩, hrun', fun _ => Iff.rfl⟩
  | bits w =>
    dsimp only at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      rw [hw, ha] at hcomp <;> try cases hcomp
    rename_i uw ua; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    dsimp only [ValRep] at hrep; subst hrep
    exact ⟨(da, ()), (-da.val, ()), [evalUOp1 (.neg uw) da.val.toNat],
      by dsimp only [denoteArgs]; rw [hda], ⟨negW_eq da.val, rfl⟩, hrun', fun _ => Iff.rfl⟩
  | float _ => cases hcomp
  | pair _ _ => cases hcomp

private theorem compileOp1_not_step {Γ : List Ty} {t : Ty} {args : Tup (Arg K) [t]}
    {mk : UFlat → UFlat} (hcomp : compileOpCode Γ (.not t) args = some mk)
    {vs : List ((u : Ty) × Val u)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    {tblD utbl cache go ls uk s out}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (mk uk) s = some out) :
    ∃ (dargs : Tup (Arg Val) [t]) (r : Tup Val [t]) (ns : List Nat),
      denoteArgs vs args = some dargs ∧ TupValRep r ns ∧
      interpUMemoStep tblD utbl cache go ls (pushListRev ns uvs) uk s = some out ∧
      (∀ P : Tup Val [t] → Prop, (OpCode.not t).wp (vals dargs) P ↔ P r) := by
  rcases args with ⟨a, ⟨⟩⟩
  dsimp only [compileOpCode] at hcomp
  cases t with
  | bool =>
    dsimp only at hcomp
    cases ha : compileUArg Γ .bool a <;> rw [ha] at hcomp <;> cases hcomp
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    dsimp only [ValRep] at hrep; subst hrep
    refine ⟨(da, ()), (!da.val, ()), [evalUOp1 .bnot da.val.toNat],
      by dsimp only [denoteArgs]; rw [hda], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
    cases da.val <;> rfl
  | bits w =>
    dsimp only at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      rw [hw, ha] at hcomp <;> try cases hcomp
    rename_i uw ua; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    dsimp only [ValRep] at hrep; subst hrep
    refine ⟨(da, ()), (~~~da.val, ()), [evalUOp1 (.not uw) da.val.toNat],
      by dsimp only [denoteArgs]; rw [hda], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
    dsimp only [ValRep, evalUOp1]; rw [BitVec.toNat_not, usub, uw.mask_eq]
  | float _ => cases hcomp
  | pair _ _ => cases hcomp

private theorem compileOp2_bin_step {Γ : List Ty} {t : Ty} {args : Tup (Arg K) [t, t]}
    {code : OpCode [t, t] [t]}
    {mk : UFlat → UFlat} (hcomp : compileOpCode Γ code args = some mk)
    (hcode : code = .add t ∨ code = .sub t ∨ code = .mul t ∨
      code = .and t ∨ code = .or t ∨ code = .xor t)
    {vs : List ((u : Ty) × Val u)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    {tblD utbl cache go ls uk s out}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (mk uk) s = some out) :
    ∃ (dargs : Tup (Arg Val) [t, t]) (r : Tup Val [t]) (ns : List Nat),
      denoteArgs vs args = some dargs ∧ TupValRep r ns ∧
      interpUMemoStep tblD utbl cache go ls (pushListRev ns uvs) uk s = some out ∧
      (∀ P : Tup Val [t] → Prop, code.wp (vals dargs) P ↔ P r) := by
  rcases args with ⟨a, b, ⟨⟩⟩
  rcases hcode with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases ha : compileUArg Γ .bool a <;> cases hb : compileUArg Γ .bool b <;>
        rw [ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      refine ⟨(da, db, ()), (da.val ^^ db.val, ()), [evalUOp2 .xor da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
      cases da.val <;> cases db.val <;> rfl
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
      rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      refine ⟨(da, db, ()), (da.val + db.val, ()), [evalUOp2 (.add uw) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
      dsimp only [ValRep, evalUOp2]; rw [BitVec.toNat_add, land_mask, uadd]
    | _ => cases hcomp
  · dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases ha : compileUArg Γ .bool a <;> cases hb : compileUArg Γ .bool b <;>
        rw [ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      refine ⟨(da, db, ()), (da.val ^^ db.val, ()), [evalUOp2 .xor da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
      cases da.val <;> cases db.val <;> rfl
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
      rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      exact ⟨(da, db, ()), (da.val - db.val, ()), [evalUOp2 (.sub uw) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨subW_eq da.val db.val, rfl⟩, hrun',
        fun _ => Iff.rfl⟩
    | _ => cases hcomp
  · dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases ha : compileUArg Γ .bool a <;> cases hb : compileUArg Γ .bool b <;>
        rw [ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      refine ⟨(da, db, ()), (da.val && db.val, ()), [evalUOp2 .and da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
      cases da.val <;> cases db.val <;> rfl
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
      rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      refine ⟨(da, db, ()), (da.val * db.val, ()), [evalUOp2 (.mul uw) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
      dsimp only [ValRep, evalUOp2]; rw [BitVec.toNat_mul, land_mask, umul]
    | _ => cases hcomp
  · dsimp only [compileOpCode] at hcomp
    cases his : isBitOrBool t <;> cases ha : compileUArg Γ t a <;>
      cases hb : compileUArg Γ t b <;> rw [his, ha, hb] at hcomp <;> try cases hcomp
    obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
    refine ⟨(da, db, ()), (lift2 (· &&& ·) (· && ·) t da.val db.val, ()),
      [evalUOp2 .and av bv], by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun',
      fun _ => Iff.rfl⟩
    cases t <;> try cases his
    · dsimp only [ValRep] at hra hrb; subst hra; subst hrb; cases da.val <;> cases db.val <;> rfl
    · dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      dsimp only [ValRep, evalUOp2, lift2]; rw [BitVec.toNat_and]; rfl
  · dsimp only [compileOpCode] at hcomp
    cases his : isBitOrBool t <;> cases ha : compileUArg Γ t a <;>
      cases hb : compileUArg Γ t b <;> rw [his, ha, hb] at hcomp <;> try cases hcomp
    obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
    refine ⟨(da, db, ()), (lift2 (· ||| ·) (· || ·) t da.val db.val, ()),
      [evalUOp2 .or av bv], by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun',
      fun _ => Iff.rfl⟩
    cases t <;> try cases his
    · dsimp only [ValRep] at hra hrb; subst hra; subst hrb; cases da.val <;> cases db.val <;> rfl
    · dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      dsimp only [ValRep, evalUOp2, lift2]; rw [BitVec.toNat_or]; rfl
  · dsimp only [compileOpCode] at hcomp
    cases his : isBitOrBool t <;> cases ha : compileUArg Γ t a <;>
      cases hb : compileUArg Γ t b <;> rw [his, ha, hb] at hcomp <;> try cases hcomp
    obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
    refine ⟨(da, db, ()), (lift2 (· ^^^ ·) (· ^^ ·) t da.val db.val, ()),
      [evalUOp2 .xor av bv], by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun',
      fun _ => Iff.rfl⟩
    cases t <;> try cases his
    · dsimp only [ValRep] at hra hrb; subst hra; subst hrb; cases da.val <;> cases db.val <;> rfl
    · dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      dsimp only [ValRep, evalUOp2, lift2]; rw [BitVec.toNat_xor]; rfl

private theorem compileOp2_shift_step {Γ : List Ty} {t : Ty} {args : Tup (Arg K) [t, t]}
    {code : OpCode [t, t] [t]}
    {mk : UFlat → UFlat} (hcomp : compileOpCode Γ code args = some mk)
    (hcode : code = .shl t ∨ code = .lshr t ∨ code = .ashr t ∨ code = .rotl t ∨ code = .rotr t)
    {vs : List ((u : Ty) × Val u)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    {tblD utbl cache go ls uk s out}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (mk uk) s = some out) :
    ∃ (dargs : Tup (Arg Val) [t, t]) (r : Tup Val [t]) (ns : List Nat),
      denoteArgs vs args = some dargs ∧ TupValRep r ns ∧
      interpUMemoStep tblD utbl cache go ls (pushListRev ns uvs) uk s = some out ∧
      (∀ P : Tup Val [t] → Prop, code.wp (vals dargs) P ↔ P r) := by
  rcases args with ⟨a, b, ⟨⟩⟩
  rcases hcode with rfl | rfl | rfl | rfl | rfl
  · dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases ha : compileUArg Γ .bool a <;> cases hb : compileUArg Γ .bool b <;>
        rw [ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨da, db, av, _, hda, hdb, hra, _, hrun'⟩ := compileOp2_finish henv ha hb hrun
      exact ⟨(da, db, ()), (da.val, ()), [av],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨hra, rfl⟩, hrun', fun _ => Iff.rfl⟩
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
      rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      refine ⟨(da, db, ()), (da.val <<< (db.val.toNat % uw.bits), ()),
        [evalUOp2 (.shl uw) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
      dsimp only [ValRep, evalUOp2]; rw [BitVec.toNat_shiftLeft, land_mask, land_shiftMask]; rfl
    | _ => cases hcomp
  · dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases ha : compileUArg Γ .bool a <;> cases hb : compileUArg Γ .bool b <;>
        rw [ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨da, db, av, _, hda, hdb, hra, _, hrun'⟩ := compileOp2_finish henv ha hb hrun
      exact ⟨(da, db, ()), (da.val, ()), [av],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨hra, rfl⟩, hrun', fun _ => Iff.rfl⟩
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
      rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      refine ⟨(da, db, ()), (da.val >>> (db.val.toNat % uw.bits), ()),
        [evalUOp2 (.lshr uw) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
      dsimp only [ValRep, evalUOp2]; rw [BitVec.toNat_ushiftRight, land_shiftMask]; rfl
    | _ => cases hcomp
  · dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases ha : compileUArg Γ .bool a <;> cases hb : compileUArg Γ .bool b <;>
        rw [ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨da, db, av, _, hda, hdb, hra, _, hrun'⟩ := compileOp2_finish henv ha hb hrun
      exact ⟨(da, db, ()), (da.val, ()), [av],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨hra, rfl⟩, hrun', fun _ => Iff.rfl⟩
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
      rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      exact ⟨(da, db, ()), (da.val.sshiftRight (db.val.toNat % uw.bits), ()),
        [evalUOp2 (.ashr uw) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨ashrW_eq da.val db.val, rfl⟩, hrun',
        fun _ => Iff.rfl⟩
    | _ => cases hcomp
  · dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases ha : compileUArg Γ .bool a <;> cases hb : compileUArg Γ .bool b <;>
        rw [ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨da, db, av, _, hda, hdb, hra, _, hrun'⟩ := compileOp2_finish henv ha hb hrun
      exact ⟨(da, db, ()), (da.val, ()), [av],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨hra, rfl⟩, hrun', fun _ => Iff.rfl⟩
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
      rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      exact ⟨(da, db, ()), (da.val.rotateLeft (db.val.toNat % uw.bits), ()),
        [evalUOp2 (.rotl uw) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨rotlW_eq da.val db.val, rfl⟩, hrun',
        fun _ => Iff.rfl⟩
    | _ => cases hcomp
  · dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases ha : compileUArg Γ .bool a <;> cases hb : compileUArg Γ .bool b <;>
        rw [ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨da, db, av, _, hda, hdb, hra, _, hrun'⟩ := compileOp2_finish henv ha hb hrun
      exact ⟨(da, db, ()), (da.val, ()), [av],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨hra, rfl⟩, hrun', fun _ => Iff.rfl⟩
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
      rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      exact ⟨(da, db, ()), (da.val.rotateRight (db.val.toNat % uw.bits), ()),
        [evalUOp2 (.rotr uw) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨rotrW_eq da.val db.val, rfl⟩, hrun',
        fun _ => Iff.rfl⟩
    | _ => cases hcomp

private theorem compileOp2_div_step {Γ : List Ty} {w : Nat}
    {args : Tup (Arg K) [.bits w, .bits w]} {code : OpCode [.bits w, .bits w] [.bits w]}
    {mk : UFlat → UFlat} (hcomp : compileOpCode Γ code args = some mk)
    (hcode : code = .udiv w ∨ code = .urem w ∨ code = .sdiv w ∨ code = .srem w ∨
      code = .udiv0 w ∨ code = .sdiv0 w)
    {vs : List ((u : Ty) × Val u)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    {tblD utbl cache go ls uk s out}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (mk uk) s = some out) :
    ∃ (dargs : Tup (Arg Val) [.bits w, .bits w]) (r : Tup Val [.bits w]) (ns : List Nat),
      denoteArgs vs args = some dargs ∧ TupValRep r ns ∧
      interpUMemoStep tblD utbl cache go ls (pushListRev ns uvs) uk s = some out ∧
      (∀ P : Tup Val [.bits w] → Prop, code.wp (vals dargs) P ↔ P r) := by
  rcases args with ⟨a, b, ⟨⟩⟩
  rcases hcode with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [compileOpCode] at hcomp
    cases ha : compileUArg Γ (.bits w) a <;> cases hb : compileUArg Γ (.bits w) b <;>
      rw [ha, hb] at hcomp <;> try cases hcomp
    obtain ⟨da, db, av, bv, rv, hda, hdb, hra, hrb, hev, hrun'⟩ :=
      compileOp2D_finish henv ha hb hrun
    dsimp only [ValRep] at hra hrb; subst hra; subst hrb
    dsimp only [evalUOp2D] at hev
    cases hb0 : Nat.beq db.val.toNat 0 <;> rw [hb0] at hev <;> cases hev
    have hne : db.val ≠ 0 := fun e => beq_false_ne hb0 (by rw [e]; rfl)
    refine ⟨(da, db, ()), (da.val / db.val, ()), [Nat.div da.val.toNat db.val.toNat],
      by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun',
      fun P => by dsimp only [OpCode.wp, vals]; exact and_iff_right hne⟩
    dsimp only [ValRep]; rw [BitVec.toNat_udiv]; rfl
  · dsimp only [compileOpCode] at hcomp
    cases ha : compileUArg Γ (.bits w) a <;> cases hb : compileUArg Γ (.bits w) b <;>
      rw [ha, hb] at hcomp <;> try cases hcomp
    obtain ⟨da, db, av, bv, rv, hda, hdb, hra, hrb, hev, hrun'⟩ :=
      compileOp2D_finish henv ha hb hrun
    dsimp only [ValRep] at hra hrb; subst hra; subst hrb
    dsimp only [evalUOp2D] at hev
    cases hb0 : Nat.beq db.val.toNat 0 <;> rw [hb0] at hev <;> cases hev
    have hne : db.val ≠ 0 := fun e => beq_false_ne hb0 (by rw [e]; rfl)
    refine ⟨(da, db, ()), (da.val % db.val, ()), [Nat.mod da.val.toNat db.val.toNat],
      by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun',
      fun P => by dsimp only [OpCode.wp, vals]; exact and_iff_right hne⟩
    dsimp only [ValRep]; rw [BitVec.toNat_umod]; rfl
  · dsimp only [compileOpCode] at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
    rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, db, av, bv, rv, hda, hdb, hra, hrb, hev, hrun'⟩ :=
      compileOp2D_finish henv ha hb hrun
    dsimp only [ValRep] at hra hrb; subst hra; subst hrb
    dsimp only [evalUOp2D] at hev
    cases hb0 : Nat.beq db.val.toNat 0 <;> rw [hb0] at hev <;> try cases hev
    cases hov : (Nat.beq da.val.toNat uw.signBit && Nat.beq db.val.toNat uw.mask) <;>
      rw [hov] at hev <;> try cases hev
    have hdef : sdivDefined da.val db.val = true := (sdivDefined_iff da.val db.val).mpr ⟨hb0, hov⟩
    exact ⟨(da, db, ()), (da.val.sdiv db.val, ()), [sdivW uw da.val.toNat db.val.toNat],
      by dsimp only [denoteArgs]; rw [hda, hdb], ⟨sdivW_eq da.val db.val, rfl⟩, hrun',
      fun P => by dsimp only [OpCode.wp, vals]; exact and_iff_right hdef⟩
  · dsimp only [compileOpCode] at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
    rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, db, av, bv, rv, hda, hdb, hra, hrb, hev, hrun'⟩ :=
      compileOp2D_finish henv ha hb hrun
    dsimp only [ValRep] at hra hrb; subst hra; subst hrb
    dsimp only [evalUOp2D] at hev
    cases hb0 : Nat.beq db.val.toNat 0 <;> rw [hb0] at hev <;> try cases hev
    cases hov : (Nat.beq da.val.toNat uw.signBit && Nat.beq db.val.toNat uw.mask) <;>
      rw [hov] at hev <;> try cases hev
    have hdef : sdivDefined da.val db.val = true := (sdivDefined_iff da.val db.val).mpr ⟨hb0, hov⟩
    exact ⟨(da, db, ()), (da.val.srem db.val, ()), [sremW uw da.val.toNat db.val.toNat],
      by dsimp only [denoteArgs]; rw [hda, hdb], ⟨sremW_eq da.val db.val, rfl⟩, hrun',
      fun P => by dsimp only [OpCode.wp, vals]; exact and_iff_right hdef⟩
  · dsimp only [compileOpCode] at hcomp
    cases ha : compileUArg Γ (.bits w) a <;> cases hb : compileUArg Γ (.bits w) b <;>
      rw [ha, hb] at hcomp <;> try cases hcomp
    obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
    dsimp only [ValRep] at hra hrb; subst hra; subst hrb
    refine ⟨(da, db, ()), (if db.val = 0 then 0 else da.val / db.val, ()),
      [evalUOp2 .udiv0 da.val.toNat db.val.toNat],
      by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
    dsimp only [ValRep, evalUOp2]
    cases hb0 : Nat.beq db.val.toNat 0 <;> dsimp only
    · have hne : db.val ≠ 0 := fun e => beq_false_ne hb0 (by rw [e]; rfl)
      simp only [hne, ↓reduceIte, BitVec.toNat_udiv]; rfl
    · have heq : db.val = 0 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb0)
      simp only [heq, ↓reduceIte]; rfl
  · dsimp only [compileOpCode] at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
    rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
    dsimp only [ValRep] at hra hrb; subst hra; subst hrb
    refine ⟨(da, db, ()), (if db.val = 0 then 0 else da.val.sdiv db.val, ()),
      [evalUOp2 (.sdiv0 uw) da.val.toNat db.val.toNat],
      by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
    dsimp only [ValRep, evalUOp2]
    cases hb0 : Nat.beq db.val.toNat 0 <;> dsimp only
    · have hne : db.val ≠ 0 := fun e => beq_false_ne hb0 (by rw [e]; rfl)
      simp only [hne, ↓reduceIte]; exact sdivW_eq da.val db.val
    · have heq : db.val = 0 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb0)
      simp only [heq, ↓reduceIte]; rfl

private theorem compileOp3_carry_step {Γ : List Ty} {w : Nat}
    {args : Tup (Arg K) [.bits w, .bits w, .bool]}
    {code : OpCode [.bits w, .bits w, .bool] [.bits w, .bool]}
    {mk : UFlat → UFlat} (hcomp : compileOpCode Γ code args = some mk)
    (hcode : code = .addc w ∨ code = .subb w)
    {vs : List ((u : Ty) × Val u)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    {tblD utbl cache go ls uk s out}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (mk uk) s = some out) :
    ∃ (dargs : Tup (Arg Val) [.bits w, .bits w, .bool]) (r : Tup Val [.bits w, .bool])
      (ns : List Nat),
      denoteArgs vs args = some dargs ∧ TupValRep r ns ∧
      interpUMemoStep tblD utbl cache go ls (pushListRev ns uvs) uk s = some out ∧
      (∀ P : Tup Val [.bits w, .bool] → Prop, code.wp (vals dargs) P ↔ P r) := by
  rcases args with ⟨a, b, c, ⟨⟩⟩
  rcases hcode with rfl | rfl
  · dsimp only [compileOpCode] at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      cases hb : compileUArg Γ (.bits w) b <;> cases hc : compileUArg Γ .bool c <;>
      rw [hw, ha, hb, hc] at hcomp <;> try cases hcomp
    rename_i uw ua ub uc; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, av, hda, hua, hra⟩ := compileUArg_eval henv ha
    obtain ⟨db, bv, hdb, hub, hrb⟩ := compileUArg_eval henv hb
    obtain ⟨dc, cv, hdc, huc, hrc⟩ := compileUArg_eval henv hc
    dsimp only [ValRep] at hra hrb hrc; subst hra; subst hrb; subst hrc
    dsimp only [interpUMemoStep] at hrun; rw [hua, hub, huc] at hrun
    dsimp only [evalUOp3R2] at hrun
    refine ⟨(da, db, dc, ()),
      (da.val + db.val + BitVec.ofNat uw.bits dc.val.toNat,
       decide (2 ^ uw.bits ≤ da.val.toNat + db.val.toNat + dc.val.toNat), ()),
      [Nat.land (Nat.add (Nat.add da.val.toNat db.val.toNat) dc.val.toNat) uw.mask,
       boolToNat (Nat.ble uw.mod (Nat.add (Nat.add da.val.toNat db.val.toNat) dc.val.toNat))],
      by dsimp only [denoteArgs]; rw [hda, hdb, hdc], ⟨?_, ?_, rfl⟩, hrun, fun _ => Iff.rfl⟩
    · dsimp only [ValRep]
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, land_mask, uadd, uadd,
        Nat.mod_add_mod, Nat.add_mod_mod]
    · dsimp only [ValRep]; rw [boolToNat_eq, uadd, uadd, uw.mod_eq]
      cases h : Nat.ble (2 ^ uw.bits) (da.val.toNat + db.val.toNat + dc.val.toNat)
      · have := ble_false_lt h
        have hn : ¬ (2 ^ uw.bits ≤ da.val.toNat + db.val.toNat + dc.val.toNat) := by omega
        simp [hn]
      · have := Nat.le_of_ble_eq_true h; simp [this]
  · dsimp only [compileOpCode] at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      cases hb : compileUArg Γ (.bits w) b <;> cases hc : compileUArg Γ .bool c <;>
      rw [hw, ha, hb, hc] at hcomp <;> try cases hcomp
    rename_i uw ua ub uc; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, av, hda, hua, hra⟩ := compileUArg_eval henv ha
    obtain ⟨db, bv, hdb, hub, hrb⟩ := compileUArg_eval henv hb
    obtain ⟨dc, cv, hdc, huc, hrc⟩ := compileUArg_eval henv hc
    dsimp only [ValRep] at hra hrb hrc; subst hra; subst hrb; subst hrc
    dsimp only [interpUMemoStep] at hrun; rw [hua, hub, huc] at hrun
    dsimp only [evalUOp3R2] at hrun
    refine ⟨(da, db, dc, ()),
      (da.val - db.val - BitVec.ofNat uw.bits dc.val.toNat,
       decide (da.val.toNat < db.val.toNat + dc.val.toNat), ()),
      [subW uw (subW uw da.val.toNat db.val.toNat) dc.val.toNat,
       match Nat.ble (Nat.add db.val.toNat dc.val.toNat) da.val.toNat with
       | true => 0 | false => 1],
      by dsimp only [denoteArgs]; rw [hda, hdb, hdc], ⟨?_, ?_, rfl⟩, hrun, fun _ => Iff.rfl⟩
    · dsimp only [ValRep]
      have hcn : (BitVec.ofNat uw.bits dc.val.toNat).toNat = dc.val.toNat := by
        rw [BitVec.toNat_ofNat]
        have h2 : 2 ≤ 2 ^ uw.bits := by cases uw <;> decide
        exact Nat.mod_eq_of_lt (by cases dc.val <;> dsimp [Bool.toNat] <;> omega)
      have h2 := subW_eq (da.val - db.val) (BitVec.ofNat uw.bits dc.val.toNat)
      rw [hcn, ← subW_eq da.val db.val] at h2
      exact h2
    · dsimp only [ValRep]; rw [uadd]
      cases h : Nat.ble (db.val.toNat + dc.val.toNat) da.val.toNat
      · have := ble_false_lt h; simp [this]
      · have := Nat.le_of_ble_eq_true h
        have hn : ¬ (da.val.toNat < db.val.toNat + dc.val.toNat) := by omega
        simp [hn]

/-- Exact bidirectional step theorem for unary/binary/ternary compiled scalar ops:
relates `compileOp Γ op = some mk` and `interpUMemoStep` to `denoteArgs` and `OpCode.wp`. -/
theorem compileOp_step {Γ : List Ty} {ts : List Ty} {op : Op K ts} {mk : UFlat → UFlat}
    (hcomp : compileOp Γ op = some mk)
    {vs : List ((t : Ty) × Val t)} {uvs : List Nat} (henv : EnvRel Γ vs uvs)
    {tblD : Nat} {utbl : UTbl} {cache : List UCallMemo} {go}
    {ls : List UFrame} {uk : UFlat} {s : WSlab} {out : List Nat × WSlab}
    (hrun : interpUMemoStep tblD utbl cache go ls uvs (mk uk) s = some out) :
    ∃ (dargs : Tup (Arg Val) op.sig) (r : Tup Val ts) (ns : List Nat),
      denoteArgs vs op.args = some dargs ∧
      TupValRep r ns ∧
      interpUMemoStep tblD utbl cache go ls (pushListRev ns uvs) uk s = some out ∧
      (∀ P : Tup Val ts → Prop, op.code.wp (vals dargs) P ↔ P r) := by
  rcases op with ⟨code, args⟩
  dsimp only [compileOp] at hcomp
  cases code with
  | copy t =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases his : isBitOrBool t <;> cases ha : compileUArg Γ t a <;>
      rw [his, ha] at hcomp <;> try cases hcomp
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    exact ⟨(da, ()), (da.val, ()), [av],
      by dsimp only [denoteArgs]; rw [hda], ⟨hrep, rfl⟩, hrun', fun _ => Iff.rfl⟩
  | neg t => exact compileOp1_neg_step hcomp henv hrun
  | not t => exact compileOp1_not_step hcomp henv hrun
  | bswap t =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases t with
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        rw [hw, ha] at hcomp <;> try cases hcomp
      rename_i uw ua; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
      dsimp only [ValRep] at hrep; subst hrep
      have hok : (Ty.bits uw.bits).bswapOk = true := by cases uw <;> decide
      refine ⟨(da, ()), (bswapBits da.val, ()), [evalUOp1 (.bswap uw) da.val.toNat],
        by dsimp only [denoteArgs]; rw [hda], ⟨bswapW_eq da.val, rfl⟩, hrun', fun _ => ?_⟩
      dsimp only [OpCode.wp, vals]
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lift1]
    | _ => cases hcomp
  | clz w =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      rw [hw, ha] at hcomp <;> try cases hcomp
    rename_i uw ua; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    dsimp only [ValRep] at hrep; subst hrep
    exact ⟨(da, ()), (da.val.clz, ()), [evalUOp1 (.clz uw) da.val.toNat],
      by dsimp only [denoteArgs]; rw [hda], ⟨clz_eq da.val, rfl⟩, hrun', fun _ => Iff.rfl⟩
  | ctz w =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      rw [hw, ha] at hcomp <;> try cases hcomp
    rename_i uw ua; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    dsimp only [ValRep] at hrep; subst hrep
    exact ⟨(da, ()), (da.val.reverse.clz, ()), [evalUOp1 (.ctz uw) da.val.toNat],
      by dsimp only [denoteArgs]; rw [hda], ⟨ctz_eq da.val, rfl⟩, hrun', fun _ => Iff.rfl⟩
  | popcnt w =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      rw [hw, ha] at hcomp <;> try cases hcomp
    rename_i uw ua; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    dsimp only [ValRep] at hrep; subst hrep
    exact ⟨(da, ()), (da.val.cpop, ()), [evalUOp1 (.popcnt uw) da.val.toNat],
      by dsimp only [denoteArgs]; rw [hda], ⟨popcnt_eq da.val, rfl⟩, hrun', fun _ => Iff.rfl⟩
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases hle : Nat.ble m n <;> cases ha : compileUArg Γ (.bits m) a <;>
      rw [hle, ha] at hcomp <;> try cases hcomp
    have hmn : m ≤ n := Nat.le_of_ble_eq_true hle
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    dsimp only [ValRep] at hrep; subst hrep
    refine ⟨(da, ()), (da.val.setWidth n, ()), [da.val.toNat],
      by dsimp only [denoteArgs]; rw [hda], ⟨?_, rfl⟩, hrun',
      fun P => by dsimp only [OpCode.wp, vals]; exact and_iff_right hmn⟩
    dsimp only [ValRep]; rw [BitVec.toNat_setWidth]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le da.val.isLt
      (Nat.pow_le_pow_right (by decide) hmn))).symm
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases hle : Nat.ble m n <;> cases hm : toUWidth m <;> cases hn : toUWidth n <;>
      cases ha : compileUArg Γ (.bits m) a <;>
      rw [hle, hm, hn, ha] at hcomp <;> try cases hcomp
    rename_i wm wn ua
    have hmb := toUWidth_bits hm; have hnb := toUWidth_bits hn; subst hmb; subst hnb
    have hmn : wm.bits ≤ wn.bits := Nat.le_of_ble_eq_true hle
    by_cases heq : wm == wn
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hcomp; subst hcomp
      have hweq : wm = wn := eq_of_beq heq; subst hweq
      obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
      dsimp only [ValRep] at hrep; subst hrep
      refine ⟨(da, ()), (da.val.signExtend wm.bits, ()), [da.val.toNat],
        by dsimp only [denoteArgs]; rw [hda], ⟨?_, rfl⟩, hrun',
        fun P => by dsimp only [OpCode.wp, vals]; exact and_iff_right hmn⟩
      dsimp only [ValRep]; rw [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl _),
        BitVec.setWidth_eq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcomp; subst hcomp
      obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
      dsimp only [ValRep] at hrep; subst hrep
      exact ⟨(da, ()), (da.val.signExtend wn.bits, ()), [evalUOp1 (.sext wm wn) da.val.toNat],
        by dsimp only [denoteArgs]; rw [hda], ⟨sextW_eq hmn da.val, rfl⟩, hrun',
        fun P => by dsimp only [OpCode.wp, vals]; exact and_iff_right hmn⟩
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases hle : Nat.ble n m <;> cases hn : toUWidth n <;> cases ha : compileUArg Γ (.bits m) a <;>
      rw [hle, hn, ha] at hcomp <;> try cases hcomp
    rename_i wn ua; have hnb := toUWidth_bits hn; subst hnb
    have hnm : wn.bits ≤ m := Nat.le_of_ble_eq_true hle
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    dsimp only [ValRep] at hrep; subst hrep
    refine ⟨(da, ()), (da.val.setWidth wn.bits, ()), [evalUOp1 (.trunc wn) da.val.toNat],
      by dsimp only [denoteArgs]; rw [hda], ⟨?_, rfl⟩, hrun',
      fun P => by dsimp only [OpCode.wp, vals]; exact and_iff_right hnm⟩
    dsimp only [ValRep, evalUOp1]; rw [BitVec.toNat_setWidth, land_mask]
  | ofBool n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases hle : Nat.ble 1 n <;> cases ha : compileUArg Γ .bool a <;>
      rw [hle, ha] at hcomp <;> try cases hcomp
    have hn1 : 1 ≤ n := Nat.le_of_ble_eq_true hle
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    dsimp only [ValRep] at hrep; subst hrep
    refine ⟨(da, ()), (BitVec.ofNat n da.val.toNat, ()), [da.val.toNat],
      by dsimp only [denoteArgs]; rw [hda], ⟨?_, rfl⟩, hrun', fun _ => Iff.rfl⟩
    dsimp only [ValRep]; rw [BitVec.toNat_ofNat]
    have hlt : da.val.toNat < 2 ^ n := by
      have h2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
      cases da.val <;> dsimp [Bool.toNat] <;> omega
    exact (Nat.mod_eq_of_lt hlt).symm
  | bitcast t u hsz =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases ht : isBitOrBool t <;> cases hu : isBitOrBool u <;> cases ha : compileUArg Γ t a <;>
      rw [ht, hu, ha] at hcomp <;> try cases hcomp
    obtain ⟨da, av, hda, hrep, hrun'⟩ := compileOp1_finish henv ha hrun
    exact ⟨(da, ()), (ofBits u ((toBits t da.val).cast hsz), ()), [av],
      by dsimp only [denoteArgs]; rw [hda],
      ⟨compileOp_bitcast_rep ht hu hsz hrep, rfl⟩, hrun', fun _ => Iff.rfl⟩
  | add t => exact compileOp2_bin_step hcomp (Or.inl rfl) henv hrun
  | sub t => exact compileOp2_bin_step hcomp (Or.inr (Or.inl rfl)) henv hrun
  | mul t => exact compileOp2_bin_step hcomp (Or.inr (Or.inr (Or.inl rfl))) henv hrun
  | and t => exact compileOp2_bin_step hcomp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) henv hrun
  | or t =>
    exact compileOp2_bin_step hcomp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) henv hrun
  | xor t =>
    exact compileOp2_bin_step hcomp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) henv hrun
  | shl t => exact compileOp2_shift_step hcomp (Or.inl rfl) henv hrun
  | lshr t => exact compileOp2_shift_step hcomp (Or.inr (Or.inl rfl)) henv hrun
  | ashr t => exact compileOp2_shift_step hcomp (Or.inr (Or.inr (Or.inl rfl))) henv hrun
  | rotl t => exact compileOp2_shift_step hcomp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) henv hrun
  | rotr t => exact compileOp2_shift_step hcomp (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) henv hrun
  | cmp o t _ hmask =>
    cases hmask
    rcases args with ⟨a, b, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases ha : compileUArg Γ .bool a <;> cases hb : compileUArg Γ .bool b <;>
        rw [ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      exact ⟨(da, db, ()), (o.evalBool da.val db.val, ()),
        [evalUOp2 (.bcmp o) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨evalUBoolCmp_eq o da.val db.val, rfl⟩, hrun',
        fun _ => Iff.rfl⟩
    | bits w =>
      dsimp only at hcomp
      cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
      rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
      obtain ⟨da, db, av, bv, hda, hdb, hra, hrb, hrun'⟩ := compileOp2_finish henv ha hb hrun
      dsimp only [ValRep] at hra hrb; subst hra; subst hrb
      exact ⟨(da, db, ()), (o.evalBits da.val db.val, ()),
        [evalUOp2 (.cmp o uw) da.val.toNat db.val.toNat],
        by dsimp only [denoteArgs]; rw [hda, hdb], ⟨evalUCmp_eq o da.val db.val, rfl⟩, hrun',
        fun _ => Iff.rfl⟩
    | _ => cases hcomp
  | udiv w => exact compileOp2_div_step hcomp (Or.inl rfl) henv hrun
  | urem w => exact compileOp2_div_step hcomp (Or.inr (Or.inl rfl)) henv hrun
  | sdiv w => exact compileOp2_div_step hcomp (Or.inr (Or.inr (Or.inl rfl))) henv hrun
  | srem w => exact compileOp2_div_step hcomp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) henv hrun
  | udiv0 w =>
    exact compileOp2_div_step hcomp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) henv hrun
  | sdiv0 w =>
    exact compileOp2_div_step hcomp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) henv hrun
  | umulw w =>
    rcases args with ⟨a, b, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases hw : toUWidth w <;> cases ha : compileUArg Γ (.bits w) a <;>
      cases hb : compileUArg Γ (.bits w) b <;> rw [hw, ha, hb] at hcomp <;> try cases hcomp
    rename_i uw ua ub; have hwb := toUWidth_bits hw; subst hwb
    obtain ⟨da, av, hda, hua, hra⟩ := compileUArg_eval henv ha
    obtain ⟨db, bv, hdb, hub, hrb⟩ := compileUArg_eval henv hb
    dsimp only [ValRep] at hra hrb; subst hra; subst hrb
    dsimp only [interpUMemoStep] at hrun; rw [hua, hub] at hrun
    dsimp only [evalUOp2R2] at hrun
    refine ⟨(da, db, ()),
      (da.val * db.val, BitVec.ofNat uw.bits (da.val.toNat * db.val.toNat / 2 ^ uw.bits), ()),
      [Nat.land (Nat.mul da.val.toNat db.val.toNat) uw.mask,
       Nat.shiftRight (Nat.mul da.val.toNat db.val.toNat) uw.bits],
      by dsimp only [denoteArgs]; rw [hda, hdb], ⟨?_, ?_, rfl⟩, hrun, fun _ => Iff.rfl⟩
    · dsimp only [ValRep]; rw [BitVec.toNat_mul, land_mask, umul]
    · dsimp only [ValRep]; rw [BitVec.toNat_ofNat, ushr, umul]
      have hlt : da.val.toNat * db.val.toNat / 2 ^ uw.bits < 2 ^ uw.bits := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        exact Nat.mul_lt_mul_of_lt_of_lt da.val.isLt db.val.isLt
      exact (Nat.mod_eq_of_lt hlt).symm
  | select t =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases his : isBitOrBool t <;> cases hc : compileUArg Γ .bool c <;>
      cases ha : compileUArg Γ t a <;> cases hb : compileUArg Γ t b <;>
      rw [his, hc, ha, hb] at hcomp <;> try cases hcomp
    obtain ⟨dc, cv, hdc, huc, hrc⟩ := compileUArg_eval henv hc
    obtain ⟨da, av, hda, hua, hra⟩ := compileUArg_eval henv ha
    obtain ⟨db, bv, hdb, hub, hrb⟩ := compileUArg_eval henv hb
    dsimp only [ValRep] at hrc; subst hrc
    dsimp only [interpUMemoStep] at hrun; rw [huc, hua, hub] at hrun
    refine ⟨(dc, da, db, ()), (if dc.val then da.val else db.val, ()),
      [evalUOp3 .select dc.val.toNat av bv],
      by dsimp only [denoteArgs]; rw [hdc, hda, hdb], ⟨?_, rfl⟩, hrun, fun _ => Iff.rfl⟩
    cases dc.val <;> dsimp only [evalUOp3, Bool.toNat]
    · exact hrb
    · exact hra
  | blend t _ hmask =>
    cases hmask
    rcases args with ⟨c, a, b, ⟨⟩⟩
    dsimp only [compileOpCode] at hcomp
    cases t with
    | bool =>
      dsimp only at hcomp
      cases hc : compileUArg Γ .bool c <;> cases ha : compileUArg Γ .bool a <;>
        cases hb : compileUArg Γ .bool b <;> rw [hc, ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨dc, cv, hdc, huc, hrc⟩ := compileUArg_eval henv hc
      obtain ⟨da, av, hda, hua, hra⟩ := compileUArg_eval henv ha
      obtain ⟨db, bv, hdb, hub, hrb⟩ := compileUArg_eval henv hb
      dsimp only [ValRep] at hrc; subst hrc
      dsimp only [interpUMemoStep] at hrun; rw [huc, hua, hub] at hrun
      refine ⟨(dc, da, db, ()), (if dc.val then da.val else db.val, ()),
        [evalUOp3 .select dc.val.toNat av bv],
        by dsimp only [denoteArgs]; rw [hdc, hda, hdb], ⟨?_, rfl⟩, hrun, fun _ => Iff.rfl⟩
      cases dc.val <;> dsimp only [evalUOp3, Bool.toNat]
      · exact hrb
      · exact hra
    | bits w =>
      dsimp only at hcomp
      cases hc : compileUArg Γ .bool c <;> cases ha : compileUArg Γ (.bits w) a <;>
        cases hb : compileUArg Γ (.bits w) b <;> rw [hc, ha, hb] at hcomp <;> try cases hcomp
      obtain ⟨dc, cv, hdc, huc, hrc⟩ := compileUArg_eval henv hc
      obtain ⟨da, av, hda, hua, hra⟩ := compileUArg_eval henv ha
      obtain ⟨db, bv, hdb, hub, hrb⟩ := compileUArg_eval henv hb
      dsimp only [ValRep] at hrc; subst hrc
      dsimp only [interpUMemoStep] at hrun; rw [huc, hua, hub] at hrun
      refine ⟨(dc, da, db, ()), (if dc.val then da.val else db.val, ()),
        [evalUOp3 .select dc.val.toNat av bv],
        by dsimp only [denoteArgs]; rw [hdc, hda, hdb], ⟨?_, rfl⟩, hrun, fun _ => Iff.rfl⟩
      cases dc.val <;> dsimp only [evalUOp3, Bool.toNat]
      · exact hrb
      · exact hra
    | _ => cases hcomp
  | addc w => exact compileOp3_carry_step hcomp (Or.inl rfl) henv hrun
  | subb w => exact compileOp3_carry_step hcomp (Or.inr rfl) henv hrun
  | _ => cases hcomp

end

end LeanQbe.T.NvKit
