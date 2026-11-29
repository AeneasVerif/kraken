module

public import LeanQbe.T.Arm64.Asm.Encode
public import LeanQbe.T.Arm64.Asm.Decode

/-!
# AArch64 M0 Constructive `decode (encode i) = some i` Roundtrip Proof

Proves `decode_encode_eq_some : ∀ i, WfM0 i → decode (encodeResolved i) = some i`
across all 8 disjoint ARMv8-A classes (68 codegen-reachable + 3 frame/align ctors),
using only standard Lean axioms (`propext`, `Quot.sound` / `Classical.choice` at most),
with zero `sorry`, `native_decide`, `bv_decide`, `import all`, or `maxHeartbeats`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.Asm

/-! ## 1. `BitVec.extractLsb'` Over `++` Slice Lemmas -/

private theorem extractLsb'_append_lo {n m : Nat} (a : BitVec n) (b : BitVec m)
    {lo len : Nat} (h : Nat.ble (lo + len) m = true) :
    (a ++ b).extractLsb' lo len = b.extractLsb' lo len := by
  have h' : lo + len ≤ m := Nat.le_of_ble_eq_true h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hlt : lo + i < m := by omega
  simp [hi, hlt]

private theorem extractLsb'_append_hi {n m : Nat} (a : BitVec n) (b : BitVec m)
    {lo len : Nat} (h : Nat.ble m lo = true) :
    (a ++ b).extractLsb' lo len = a.extractLsb' (lo - m) len := by
  have h' : m ≤ lo := Nat.le_of_ble_eq_true h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hge : ¬ (lo + i < m) := by omega
  have hsub : lo + i - m = lo - m + i := by omega
  simp [hi, hge, hsub]

private theorem extractLsb'_self {n : Nat} (a : BitVec n) :
    a.extractLsb' 0 n = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-! ## 2. Enum Codec Roundtrip Lemmas -/

private theorem decWidth_encWidth (w : RegWidth) : decWidth (encWidth w) = w := by
  cases w <;> rfl

private theorem decXReg_enc (r : XReg) : decXRegOrSp (encXReg r) = .reg r := by
  cases r <;> rfl

private theorem decXRegOrSp_enc (r : XRegOrSp) : decXRegOrSp (encXRegOrSp r) = r := by
  cases r with
  | reg x => exact decXReg_enc x
  | SP => rfl

private theorem decXRegOrZr_enc (r : XRegOrXzr) : decXRegOrZr (encXRegOrZr r) = r := by
  cases r with
  | reg x => simp [decXRegOrZr, encXRegOrZr, decXReg_enc]
  | XZR => rfl

private theorem decRegOrSp_enc {w : RegWidth} (r : RegOrSp w) :
    decRegOrSp w (encRegOrSp r) = r := by
  cases r with
  | low x _ => simp [decRegOrSp, encRegOrSp, decXRegOrSp_enc]

private theorem decRegOrZr_enc {w : RegWidth} (r : RegOrZr w) :
    decRegOrZr w (encRegOrZr r) = r := by
  cases r with
  | low x _ => simp [decRegOrZr, encRegOrZr, decXRegOrZr_enc]

private theorem decCond_enc (c : CondCode) : decCond (encCond c) = c := by
  cases c <;> rfl

private theorem decImmShift_enc (s : ImmShift) : decImmShift (encImmShift s) = s := by
  cases s <;> rfl

private theorem decMovShift_enc {w : RegWidth} (s : MovShift w) :
    decMovShift w (encMovShift s) = some s := by
  cases s <;> (try cases w) <;> rfl

private theorem decShiftType_enc (s : ShiftType) : decShiftType (encShiftType s) = s := by
  cases s <;> rfl

private theorem decExtendType_enc (t : ExtendType) : decExtendType (encExtendType t) = t := by
  cases t <;> rfl

private theorem decExtendAmount_enc (a : ExtendAmount) :
    decExtendAmount (encExtendAmount a) = some a := by
  cases a <;> rfl

private theorem decMemExtendType_enc (t : MemExtendType) :
    decMemExtendType (encMemExtendType t) = some t := by
  cases t <;> rfl

private theorem decMemExtendAmount_enc (scale : Nat) (amt : MemExtendAmount)
    (hok : (scale = 1 ∧ amt = .E0) ∨ (scale = 2 ∧ (amt = .E0 ∨ amt = .E1)) ∨
           (scale = 4 ∧ (amt = .E0 ∨ amt = .E2)) ∨ (scale = 8 ∧ (amt = .E0 ∨ amt = .E3))) :
    decMemExtendAmount scale (encMemExtendS scale amt) = amt := by
  rcases hok with ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rfl
  · rcases h with rfl | rfl <;> rfl
  · rcases h with rfl | rfl <;> rfl
  · rcases h with rfl | rfl <;> rfl

/-! ## 3. Logical Bitmask Roundtrip Lemma -/

private theorem decodeBitMask_encodeLogicalElem (w : RegWidth) (vNat : Nat)
    (sizes : List Nat) (n : BitVec 1) (immr imms : BitVec 6)
    (h : encodeLogicalElem w vNat sizes = some (n, immr, imms)) :
    decodeBitMask w n immr imms = some (BitVec.ofNat 64 vNat) := by
  induction sizes with
  | nil => simp [encodeLogicalElem] at h
  | cons e rest ih =>
    unfold encodeLogicalElem at h
    dsimp only at h
    by_cases hskip : (vNat != repeatElemNat w.bits e (vNat &&& (1 <<< e - 1)) ||
        (vNat &&& (1 <<< e - 1)) == 0 || (vNat &&& (1 <<< e - 1)) == (1 <<< e - 1)) = true
    · simp only [hskip, ↓reduceIte] at h; exact ih h
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      let pat := vNat &&& (1 <<< e - 1)
      let r := (if pat &&& 1 == 0 then e - ctzStep pat e
        else e - bitLenStep ((1 <<< e - 1) ^^^ pat) e) % e
      let d := bitLenStep (rorNat pat e ((e - r) % e)) e
      let sBits := (0x3f ^^^ ((2 * e - 1) &&& 0x3f)) ||| (d - 1)
      by_cases hdec : (decodeBitMask w (if e == 64 then 1#1 else 0#1)
          (BitVec.ofNat 6 r) (BitVec.ofNat 6 sBits) == some (BitVec.ofNat 64 vNat)) = true
      · dsimp only [pat, r, d, sBits] at hdec
        simp only [hdec, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact beq_iff_eq.mp hdec
      · dsimp only [pat, r, d, sBits] at hdec
        simp only [hdec, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h

theorem decodeBitMask_encodeLogicalImm (w : RegWidth) (v : BitVec 64)
    (n : BitVec 1) (immr imms : BitVec 6)
    (h : encodeLogicalImm w v = some (n, immr, imms)) :
    decodeBitMask w n immr imms = some v := by
  unfold encodeLogicalImm at h
  dsimp only at h
  by_cases hw32 : (w == .W32 && decide (v.toNat ≥ 2 ^ 32)) = true
  · simp only [hw32, ↓reduceIte] at h; contradiction
  · simp only [hw32, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hzero : (v.toNat == 0 || v.toNat == (1 <<< w.bits - 1)) = true
    · simp only [hzero, ↓reduceIte] at h; contradiction
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at h
      have hdb := decodeBitMask_encodeLogicalElem w v.toNat _ n immr imms h
      simpa [BitVec.ofNat_toNat] using hdb

/-! ## 4. Per-Format Field Extraction Helper & Family Lemmas -/

macro "peel_field" : tactic =>
  `(tactic| (
    simp only [field]
    repeat (
      first
      | (rw [extractLsb'_append_lo _ _ rfl])
      | (rw [extractLsb'_append_hi _ _ rfl]; try simp only [Nat.reduceSub])
    )
    first
    | exact extractLsb'_self _
    | decide))

private theorem tbz_bit_reconstruct (w : RegWidth) (bit : BitVec 6)
    (hwf : if w == .W32 then bit.toNat < 32 else 32 ≤ bit.toNat) :
    (bit.extractLsb' 5 1 ++ bit.extractLsb' 0 5) = bit ∧
    decWidth (bit.extractLsb' 5 1) = w := by
  have hjoin : bit.extractLsb' 5 1 ++ bit.extractLsb' 0 5 = bit := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h5 : i < 5
    · simp [h5]
    · have hi5 : i = 5 := by omega
      subst hi5; simp
  refine ⟨hjoin, ?_⟩
  have hbit5 : bit.extractLsb' 5 1 = encWidth w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [BitVec.getLsbD_extractLsb', Nat.add_zero]
    cases w
    · change bit.toNat < 32 at hwf
      have h5 : bit.toNat / 2 ^ 5 % 2 = 0 := by omega
      have hlt : bit.getLsbD 5 = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq, h5]; rfl
      rw [hlt]; rfl
    · change 32 ≤ bit.toNat at hwf
      have hb : bit.toNat < 64 := bit.isLt
      have h5 : bit.toNat / 2 ^ 5 % 2 = 1 := by omega
      have ht : bit.getLsbD 5 = true := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq, h5]; rfl
      rw [ht]; rfl
  rw [hbit5, decWidth_encWidth]

private theorem decode_encodeAddSubImm_ok (op s : BitVec 1) (w : RegWidth) (rd5 rn5 : BitVec 5)
    (imm12 : BitVec 12) (sh : ImmShift) :
    decode (encodeAddSubImm op s w rd5 rn5 imm12 sh) =
      match op.toNat, s.toNat with
      | 0, 0 => some (.addImm w (decRegOrSp w rd5) (decRegOrSp w rn5) imm12 sh)
      | 0, 1 => some (.addsImm w (decRegOrZr w rd5) (decRegOrSp w rn5) imm12 sh)
      | 1, 0 => some (.subImm w (decRegOrSp w rd5) (decRegOrSp w rn5) imm12 sh)
      | 1, 1 => some (.subsImm w (decRegOrZr w rd5) (decRegOrSp w rn5) imm12 sh)
      | _, _ => none := by
  let word := encWidth w ++ op ++ s ++ 0b100010#6 ++ encImmShift sh ++ imm12 ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1000#4 := by dsimp only [word]; peel_field
  have h23 : field word 23 6 = 0b100010#6 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hop : field word 30 1 = op := by dsimp only [word]; peel_field
  have hs : field word 29 1 = s := by dsimp only [word]; peel_field
  have hsh : field word 22 1 = encImmShift sh := by dsimp only [word]; peel_field
  have himm : field word 10 12 = imm12 := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1000 := by rw [h0]; rfl
  have h23n : (field word 23 6).toNat = 0b100010 := by rw [h23]; rfl
  rw [decode, h0n]; change decodeClass1 word = _
  rw [decodeClass1, h23n]
  rw [hw, hop, hs, hsh, himm, hrn, hrd, decWidth_encWidth, decImmShift_enc]; rfl

private theorem decode_encodeLogicalImmWord_ok (opc : BitVec 2) (w : RegWidth)
    (rd5 rn5 : BitVec 5) (imm : BitVec 64) (n : BitVec 1) (r s : BitVec 6)
    (hlog : encodeLogicalImm w imm = some (n, r, s)) :
    decode (encodeLogicalImmWord opc w rd5 rn5 imm) =
      match opc.toNat with
      | 0 => some (.andImm w (decRegOrSp w rd5) (decRegOrZr w rn5) imm)
      | 1 => some (.orrImm w (decRegOrSp w rd5) (decRegOrZr w rn5) imm)
      | 2 => some (.eorImm w (decRegOrSp w rd5) (decRegOrZr w rn5) imm)
      | 3 => some (.andsImm w (decRegOrZr w rd5) (decRegOrZr w rn5) imm)
      | _ => none := by
  dsimp only [encodeLogicalImmWord]; rw [hlog]; dsimp only [Option.getD]
  let word := encWidth w ++ opc ++ 0b100100#6 ++ n ++ r ++ s ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1001#4 := by dsimp only [word]; peel_field
  have h23 : field word 23 6 = 0b100100#6 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hopc : field word 29 2 = opc := by dsimp only [word]; peel_field
  have hn : field word 22 1 = n := by dsimp only [word]; peel_field
  have hr : field word 16 6 = r := by dsimp only [word]; peel_field
  have hs : field word 10 6 = s := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1001 := by rw [h0]; rfl
  have h23n : (field word 23 6).toNat = 0b100100 := by rw [h23]; rfl
  have hdb := decodeBitMask_encodeLogicalImm w imm n r s hlog
  rw [decode, h0n]; change decodeClass1 word = _
  rw [decodeClass1, h23n, hw, hopc, hn, hr, hs, hrn, hrd, decWidth_encWidth]
  refine Eq.trans (b := match decodeBitMask w n r s with
    | none => none
    | some im => match opc.toNat with
      | 0 => some (.andImm w (decRegOrSp w rd5) (decRegOrZr w rn5) im)
      | 1 => some (.orrImm w (decRegOrSp w rd5) (decRegOrZr w rn5) im)
      | 2 => some (.eorImm w (decRegOrSp w rd5) (decRegOrZr w rn5) im)
      | 3 => some (.andsImm w (decRegOrZr w rd5) (decRegOrZr w rn5) im)
      | _ => none) rfl ?_
  rw [hdb]

private theorem decode_encodeMovWide_ok (opc : BitVec 2) (w : RegWidth) (rd5 : BitVec 5)
    (imm16 : BitVec 16) (sh : MovShift w) :
    decode (encodeMovWide opc w rd5 imm16 sh) =
      match opc.toNat with
      | 0 => some (.movn w (decRegOrZr w rd5) imm16 sh)
      | 2 => some (.movz w (decRegOrZr w rd5) imm16 sh)
      | 3 => some (.movk w (decRegOrZr w rd5) imm16 sh)
      | _ => none := by
  let word := encWidth w ++ opc ++ 0b100101#6 ++ encMovShift sh ++ imm16 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1001#4 := by dsimp only [word]; peel_field
  have h23 : field word 23 6 = 0b100101#6 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hopc : field word 29 2 = opc := by dsimp only [word]; peel_field
  have hsh : field word 21 2 = encMovShift sh := by dsimp only [word]; peel_field
  have himm : field word 5 16 = imm16 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1001 := by rw [h0]; rfl
  have h23n : (field word 23 6).toNat = 0b100101 := by rw [h23]; rfl
  rw [decode, h0n]; change decodeClass1 word = _
  rw [decodeClass1, h23n, hw, hopc, hsh, himm, hrd, decWidth_encWidth]
  refine Eq.trans (b := match decMovShift w (encMovShift sh) with
    | none => none
    | some s => match opc.toNat with
      | 0 => some (.movn w (decRegOrZr w rd5) imm16 s)
      | 2 => some (.movz w (decRegOrZr w rd5) imm16 s)
      | 3 => some (.movk w (decRegOrZr w rd5) imm16 s)
      | _ => none) rfl ?_
  rw [decMovShift_enc]

private theorem decode_encodeBitfield_ok (opc : BitVec 2) (w : RegWidth) (rd5 rn5 : BitVec 5)
    (immr imms : BitVec 6) (hw32 : w = .W32 → immr.toNat < 32 ∧ imms.toNat < 32) :
    decode (encodeBitfield opc w rd5 rn5 immr imms) =
      match opc.toNat with
      | 0 => some (.sbfm w (decRegOrZr w rd5) (decRegOrZr w rn5) immr imms)
      | 2 => some (.ubfm w (decRegOrZr w rd5) (decRegOrZr w rn5) immr imms)
      | _ => none := by
  let word := encWidth w ++ opc ++ 0b100110#6 ++ encWidth w ++ immr ++ imms ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1001#4 := by dsimp only [word]; peel_field
  have h23 : field word 23 6 = 0b100110#6 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hopc : field word 29 2 = opc := by dsimp only [word]; peel_field
  have hn : field word 22 1 = encWidth w := by dsimp only [word]; peel_field
  have hr : field word 16 6 = immr := by dsimp only [word]; peel_field
  have hs : field word 10 6 = imms := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1001 := by rw [h0]; rfl
  have h23n : (field word 23 6).toNat = 0b100110 := by rw [h23]; rfl
  have hneq : (encWidth w != encWidth w) = false := by cases w <;> rfl
  have hwcond : (w == .W32 && (decide (immr.toNat ≥ 32) || decide (imms.toNat ≥ 32))) = false := by
    cases w
    · have hlt := hw32 rfl
      have h1 : decide (immr.toNat ≥ 32) = false := decide_eq_false (by omega)
      have h2 : decide (imms.toNat ≥ 32) = false := decide_eq_false (by omega)
      rw [h1, h2]; rfl
    · rfl
  rw [decode, h0n]; change decodeClass1 word = _
  rw [decodeClass1, h23n, hw, hopc, hn, hr, hs, hrn, hrd, decWidth_encWidth]
  refine Eq.trans (b := if encWidth w != encWidth w then none
    else if w == .W32 && (decide (immr.toNat ≥ 32) || decide (imms.toNat ≥ 32)) then none
    else match opc.toNat with
      | 0 => some (.sbfm w (decRegOrZr w rd5) (decRegOrZr w rn5) immr imms)
      | 2 => some (.ubfm w (decRegOrZr w rd5) (decRegOrZr w rn5) immr imms)
      | _ => none) rfl ?_
  rw [hneq, hwcond]; rfl

private theorem decode_encodeExtr_ok (w : RegWidth) (rd5 rn5 rm5 : BitVec 5) (lsb : BitVec 6)
    (hw32 : w = .W32 → lsb.toNat < 32) :
    decode (encodeExtr w rd5 rn5 rm5 lsb) =
      some (.extr w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) lsb) := by
  let word := encWidth w ++ 0b00100111#8 ++ encWidth w ++ 0#1 ++ rm5 ++ lsb ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1001#4 := by dsimp only [word]; peel_field
  have h23 : field word 23 6 = 0b100111#6 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hopc : field word 29 2 = 0#2 := by dsimp only [word]; peel_field
  have hn : field word 22 1 = encWidth w := by dsimp only [word]; peel_field
  have ho0 : field word 21 1 = 0#1 := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have hlsb : field word 10 6 = lsb := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1001 := by rw [h0]; rfl
  have h23n : (field word 23 6).toNat = 0b100111 := by rw [h23]; rfl
  have hc1 : (0#2 != 0#2 || encWidth w != encWidth w || 0#1 != 0#1) = false := by
    cases w <;> rfl
  have hwcond : (w == .W32 && decide (lsb.toNat ≥ 32)) = false := by
    cases w
    · have hlt := hw32 rfl
      have h1 : decide (lsb.toNat ≥ 32) = false := decide_eq_false (by omega)
      rw [h1]; rfl
    · rfl
  rw [decode, h0n]; change decodeClass1 word = _
  rw [decodeClass1, h23n, hw, hopc, hn, ho0, hrm, hlsb, hrn, hrd, decWidth_encWidth]
  refine Eq.trans (b := if 0#2 != 0#2 || encWidth w != encWidth w || 0#1 != 0#1 then none
    else if w == .W32 && decide (lsb.toNat ≥ 32) then none
    else some (.extr w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) lsb)) rfl ?_
  rw [hc1, hwcond]; rfl

private theorem decode_encodeUncondBranch_ok (op : BitVec 1) (imm26 : BitVec 26) :
    decode (encodeUncondBranch op imm26) =
      if op == 0#1 then some (.b imm26) else some (.bl imm26) := by
  let word := op ++ 0b00101#5 ++ imm26
  change decode word = _
  have h26 : field word 26 3 = 0b101#3 := by dsimp only [word]; peel_field
  have h29 : field word 29 2 = 0#2 := by dsimp only [word]; peel_field
  have h31 : field word 31 1 = op := by dsimp only [word]; peel_field
  have himm : field word 0 26 = imm26 := by dsimp only [word]; peel_field
  have h0or : field word 25 4 = 0b1010#4 ∨ field word 25 4 = 0b1011#4 := by
    have hb0 : (field word 25 4).getLsbD 1 = true := by
      have := congrArg (fun bv => bv.getLsbD 0) h26
      simpa [field, BitVec.getLsbD_extractLsb'] using this
    have hb1 : (field word 25 4).getLsbD 2 = false := by
      have := congrArg (fun bv => bv.getLsbD 1) h26
      simpa [field, BitVec.getLsbD_extractLsb'] using this
    have hb2 : (field word 25 4).getLsbD 3 = true := by
      have := congrArg (fun bv => bv.getLsbD 2) h26
      simpa [field, BitVec.getLsbD_extractLsb'] using this
    cases h0 : (field word 25 4).getLsbD 0
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      match i with
      | 0 => exact h0 | 1 => exact hb0 | 2 => exact hb1 | 3 => exact hb2 | _ + 4 => omega
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      match i with
      | 0 => exact h0 | 1 => exact hb0 | 2 => exact hb1 | 3 => exact hb2 | _ + 4 => omega
  have h29n : (field word 29 2).toNat = 0 := by rw [h29]; rfl
  rcases h0or with h0 | h0
  · have h0n : (field word 25 4).toNat = 0b1010 := by rw [h0]; rfl
    rw [decode, h0n]; change decodeClass2 word = _
    rw [decodeClass2, h29n]; dsimp only
    rw [h31, himm]; rfl
  · have h0n : (field word 25 4).toNat = 0b1011 := by rw [h0]; rfl
    rw [decode, h0n]; change decodeClass2 word = _
    rw [decodeClass2, h29n]; dsimp only
    rw [h31, himm]; rfl

private theorem decode_encodeCondBranch_ok (cc : CondCode) (imm19 : BitVec 19) :
    decode (encodeCondBranch cc imm19) = some (.bCond cc imm19) := by
  let word := 0b01010100#8 ++ imm19 ++ 0#1 ++ encCond cc
  change decode word = _
  have h0 : field word 25 4 = 0b1010#4 := by dsimp only [word]; peel_field
  have h29 : field word 29 2 = 2#2 := by dsimp only [word]; peel_field
  have h31 : field word 31 1 = 0#1 := by dsimp only [word]; peel_field
  have h24 : field word 24 2 = 0#2 := by dsimp only [word]; peel_field
  have h4 : field word 4 1 = 0#1 := by dsimp only [word]; peel_field
  have himm : field word 5 19 = imm19 := by dsimp only [word]; peel_field
  have hcc : field word 0 4 = encCond cc := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1010 := by rw [h0]; rfl
  have h29n : (field word 29 2).toNat = 2 := by rw [h29]; rfl
  rw [decode, h0n]; change decodeClass2 word = _
  rw [decodeClass2, h29n]; dsimp only
  rw [h31, h24, h4, himm, hcc, decCond_enc]; rfl

private theorem decode_encodeCmpBranch_ok (op : BitVec 1) (w : RegWidth) (rt5 : BitVec 5)
    (imm19 : BitVec 19) :
    decode (encodeCmpBranch op w rt5 imm19) =
      if op == 0#1 then some (.cbz w (decRegOrZr w rt5) imm19)
      else some (.cbnz w (decRegOrZr w rt5) imm19) := by
  let word := encWidth w ++ 0b011010#6 ++ op ++ imm19 ++ rt5
  change decode word = _
  have h0 : field word 25 4 = 0b1010#4 := by dsimp only [word]; peel_field
  have h29 : field word 29 2 = 1#2 := by dsimp only [word]; peel_field
  have h25 : field word 25 1 = 0#1 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hop : field word 24 1 = op := by dsimp only [word]; peel_field
  have himm : field word 5 19 = imm19 := by dsimp only [word]; peel_field
  have hrt : field word 0 5 = rt5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1010 := by rw [h0]; rfl
  have h29n : (field word 29 2).toNat = 1 := by rw [h29]; rfl
  rw [decode, h0n]; change decodeClass2 word = _
  rw [decodeClass2, h29n]
  rw [h25, hw, hop, himm, hrt, decWidth_encWidth]; rfl

private theorem decode_encodeTestBranch_ok (op : BitVec 1) (w : RegWidth) (bit : BitVec 6)
    (rt5 : BitVec 5) (imm14 : BitVec 14)
    (hwf : if w == .W32 then bit.toNat < 32 else 32 ≤ bit.toNat) :
    decode (encodeTestBranch op bit rt5 imm14) =
      if op == 0#1 then some (.tbz w (decRegOrZr w rt5) bit imm14)
      else some (.tbnz w (decRegOrZr w rt5) bit imm14) := by
  let word := bit.extractLsb' 5 1 ++ 0b011011#6 ++ op ++ bit.extractLsb' 0 5 ++ imm14 ++ rt5
  change decode word = _
  have h0 : field word 25 4 = 0b1011#4 := by dsimp only [word]; peel_field
  have h29 : field word 29 2 = 1#2 := by dsimp only [word]; peel_field
  have h25 : field word 25 1 = 1#1 := by dsimp only [word]; peel_field
  have h31 : field word 31 1 = bit.extractLsb' 5 1 := by dsimp only [word]; peel_field
  have hop : field word 24 1 = op := by dsimp only [word]; peel_field
  have h19 : field word 19 5 = bit.extractLsb' 0 5 := by dsimp only [word]; peel_field
  have himm : field word 5 14 = imm14 := by dsimp only [word]; peel_field
  have hrt : field word 0 5 = rt5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1011 := by rw [h0]; rfl
  have h29n : (field word 29 2).toNat = 1 := by rw [h29]; rfl
  rcases tbz_bit_reconstruct w bit hwf with ⟨hjoin, hdw⟩
  rw [decode, h0n]; change decodeClass2 word = _
  rw [decodeClass2, h29n, h25, h31, hop, h19, himm, hrt]
  refine Eq.trans (b :=
    let b := bit.extractLsb' 5 1 ++ bit.extractLsb' 0 5
    let w' := decWidth (bit.extractLsb' 5 1)
    if op == 0#1 then some (.tbz w' (decRegOrZr w' rt5) b imm14)
    else some (.tbnz w' (decRegOrZr w' rt5) b imm14)) rfl ?_
  rw [hjoin, hdw]

private theorem decode_encodeRegBranch_ok (opc : BitVec 4) (rn5 : BitVec 5) :
    decode (encodeRegBranch opc rn5) =
      match opc.toNat with
      | 0 => some (.br (decRegOrZr .W64 rn5))
      | 1 => some (.blr (decRegOrZr .W64 rn5))
      | 2 => some (.ret (decRegOrZr .W64 rn5))
      | _ => none := by
  let word := 0b1101011#7 ++ opc ++ 0b11111000000#11 ++ rn5 ++ 0b00000#5
  change decode word = _
  have h0 : field word 25 4 = 0b1011#4 := by dsimp only [word]; peel_field
  have h29 : field word 29 2 = 2#2 := by dsimp only [word]; peel_field
  have h31 : field word 31 1 = 1#1 := by dsimp only [word]; peel_field
  have h25 : field word 25 1 = 1#1 := by dsimp only [word]; peel_field
  have h10 : field word 10 11 = 0b11111000000#11 := by dsimp only [word]; peel_field
  have h05 : field word 0 5 = 0#5 := by dsimp only [word]; peel_field
  have hopc : field word 21 4 = opc := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1011 := by rw [h0]; rfl
  have h29n : (field word 29 2).toNat = 2 := by rw [h29]; rfl
  have hneq : (word == 0xd503201f#32) = false := by
    have hbit25 : (0xd503201f#32 : BitVec 32).extractLsb' 25 1 = 0#1 := rfl
    apply Bool.eq_false_iff.mpr
    intro heq
    have hf := congrArg (fun x => field x 25 1) (beq_iff_eq.mp heq)
    change field word 25 1 = (0xd503201f#32).extractLsb' 25 1 at hf
    rw [h25, hbit25] at hf
    contradiction
  rw [decode, h0n]; change decodeClass2 word = _
  rw [decodeClass2, h29n, h31, hneq, h25, h10, h05, hopc, hrn]; rfl

private theorem decode_encodeLdrLit_ok (opc : BitVec 2) (imm19 : BitVec 19) (rt5 : BitVec 5) :
    decode (encodeLdrLit opc imm19 rt5) =
      match opc.toNat with
      | 0 => some (.ldr .W32 (decRegOrZr .W32 rt5) (.lit imm19))
      | 1 => some (.ldr .W64 (decRegOrZr .W64 rt5) (.lit imm19))
      | 2 => some (.ldrsw (decRegOrZr .W64 rt5) (.lit imm19))
      | _ => none := by
  let word := opc ++ 0b011000#6 ++ imm19 ++ rt5
  change decode word = _
  have h0 : field word 25 4 = 0b1100#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 6 = 0b011000#6 := by dsimp only [word]; peel_field
  have hopc : field word 30 2 = opc := by dsimp only [word]; peel_field
  have himm : field word 5 19 = imm19 := by dsimp only [word]; peel_field
  have hrt : field word 0 5 = rt5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1100 := by rw [h0]; rfl
  have h24n : (field word 24 6).toNat = 0b011000 := by rw [h24]; rfl
  rw [decode, h0n]; change decodeClass3 word = _
  rw [decodeClass3, h24n, hopc, himm, hrt]; rfl

private theorem decode_encodePairMem_ok (opc : BitVec 2) (l : BitVec 1) (imm7 : BitVec 7)
    (rt2 rn rt1 : BitVec 5) :
    decode (encodePairMem opc l imm7 rt2 rn rt1) =
      match opc.toNat with
      | 0 =>
        let r1 := decRegOrZr .W32 rt1; let r2 := decRegOrZr .W32 rt2
        let b := decRegOrSp .W64 rn
        if l == 1#1 then some (.ldp .W32 r1 r2 b imm7) else some (.stp .W32 r1 r2 b imm7)
      | 2 =>
        let r1 := decRegOrZr .W64 rt1; let r2 := decRegOrZr .W64 rt2
        let b := decRegOrSp .W64 rn
        if l == 1#1 then some (.ldp .W64 r1 r2 b imm7) else some (.stp .W64 r1 r2 b imm7)
      | _ => none := by
  let word := opc ++ 0b1010010#7 ++ l ++ imm7 ++ rt2 ++ rn ++ rt1
  change decode word = _
  have h0 : field word 25 4 = 0b0100#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 6 = 0b101001#6 := by dsimp only [word]; peel_field
  have h23 : field word 23 1 = 0#1 := by dsimp only [word]; peel_field
  have hopc : field word 30 2 = opc := by dsimp only [word]; peel_field
  have hl : field word 22 1 = l := by dsimp only [word]; peel_field
  have himm : field word 15 7 = imm7 := by dsimp only [word]; peel_field
  have hrt2 : field word 10 5 = rt2 := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn := by dsimp only [word]; peel_field
  have hrt1 : field word 0 5 = rt1 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b0100 := by rw [h0]; rfl
  have h24n : (field word 24 6).toNat = 0b101001 := by rw [h24]; rfl
  rw [decode, h0n]; change decodeClass3 word = _
  rw [decodeClass3, h24n, h23, hopc, hl, himm, hrt2, hrn, hrt1]
  rcases opc with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, _ => omega

private theorem decode_encodeUimmMem_ok (size opc : BitVec 2) (imm12 : BitVec 12)
    (rn5 rt5 : BitVec 5) :
    decode (encodeUimmMem size opc imm12 rn5 rt5) =
      decodeScalarMem size opc rt5
        { base := decRegOrSp .W64 rn5, off := .uimm12 imm12 } := by
  let word := size ++ 0b111001#6 ++ opc ++ imm12 ++ rn5 ++ rt5
  change decode word = _
  have h0 : field word 25 4 = 0b1100#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 6 = 0b111001#6 := by dsimp only [word]; peel_field
  have hsz : field word 30 2 = size := by dsimp only [word]; peel_field
  have hopc : field word 22 2 = opc := by dsimp only [word]; peel_field
  have himm : field word 10 12 = imm12 := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrt : field word 0 5 = rt5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1100 := by rw [h0]; rfl
  have h24n : (field word 24 6).toNat = 0b111001 := by rw [h24]; rfl
  rw [decode, h0n]; change decodeClass3 word = _
  rw [decodeClass3, h24n, hsz, hopc, himm, hrn, hrt]; rfl

private theorem decode_encodeRegMem_ok (size opc : BitVec 2) (rm5 : BitVec 5) (ext : MemExtend)
    (rn5 rt5 : BitVec 5)
    (hwf : let sc := scaleOfMemSize size
           (sc = 1 ∧ ext.amount = .E0) ∨ (sc = 2 ∧ (ext.amount = .E0 ∨ ext.amount = .E1)) ∨
           (sc = 4 ∧ (ext.amount = .E0 ∨ ext.amount = .E2)) ∨
           (sc = 8 ∧ (ext.amount = .E0 ∨ ext.amount = .E3))) :
    decode (encodeRegMem size opc (scaleOfMemSize size) rm5 ext rn5 rt5) =
      decodeScalarMem size opc rt5
        { base := decRegOrSp .W64 rn5, off := .reg (decXRegOrZr rm5) ext } := by
  let word := size ++ 0b111000#6 ++ opc ++ 1#1 ++ rm5 ++
    encMemExtendType ext.type ++ encMemExtendS (scaleOfMemSize size) ext.amount ++ 0b10#2 ++
    rn5 ++ rt5
  change decode word = _
  have h0 : field word 25 4 = 0b1100#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 6 = 0b111000#6 := by dsimp only [word]; peel_field
  have h21 : field word 21 1 = 1#1 := by dsimp only [word]; peel_field
  have h10 : field word 10 2 = 0b10#2 := by dsimp only [word]; peel_field
  have hsz : field word 30 2 = size := by dsimp only [word]; peel_field
  have hopc : field word 22 2 = opc := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have hety : field word 13 3 = encMemExtendType ext.type := by dsimp only [word]; peel_field
  have hes : field word 12 1 = encMemExtendS (scaleOfMemSize size) ext.amount := by
    dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrt : field word 0 5 = rt5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1100 := by rw [h0]; rfl
  have h24n : (field word 24 6).toNat = 0b111000 := by rw [h24]; rfl
  have hok := decMemExtendAmount_enc (scaleOfMemSize size) ext.amount hwf
  rw [decode, h0n]; change decodeClass3 word = _
  rw [decodeClass3, h24n, h21, h10, hsz, hopc, hrm, hety, hes, hrn, hrt]
  refine Eq.trans (b :=
    match decMemExtendType (encMemExtendType ext.type) with
    | none => none
    | some extTy =>
      let amt := decMemExtendAmount (scaleOfMemSize size)
        (encMemExtendS (scaleOfMemSize size) ext.amount)
      decodeScalarMem size opc rt5
        { base := decRegOrSp .W64 rn5
          off := .reg (decXRegOrZr rm5) { type := extTy, amount := amt } })
    rfl ?_
  rw [decMemExtendType_enc, hok]

private theorem decode_encodeAddSubExt_ok (op s : BitVec 1) (w : RegWidth)
    (rd5 rn5 rm5 : BitVec 5) (ext : Extend) :
    decode (encodeAddSubExt op s w rd5 rn5 rm5 ext) =
      match op.toNat, s.toNat with
      | 0, 0 =>
        some (.addExt w (decRegOrSp w rd5) (decRegOrSp w rn5) (decXRegOrZr rm5) ext)
      | 0, 1 =>
        some (.addsExt w (decRegOrZr w rd5) (decRegOrSp w rn5) (decXRegOrZr rm5) ext)
      | 1, 0 =>
        some (.subExt w (decRegOrSp w rd5) (decRegOrSp w rn5) (decXRegOrZr rm5) ext)
      | 1, 1 =>
        some (.subsExt w (decRegOrZr w rd5) (decRegOrSp w rn5) (decXRegOrZr rm5) ext)
      | _, _ => none := by
  let word := encWidth w ++ op ++ s ++ 0b01011001#8 ++ rm5 ++
    encExtendType ext.type ++ encExtendAmount ext.amount ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b0101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 1#1 := by dsimp only [word]; peel_field
  have h21 : field word 21 1 = 1#1 := by dsimp only [word]; peel_field
  have h22 : field word 22 2 = 0#2 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hop : field word 30 1 = op := by dsimp only [word]; peel_field
  have hs : field word 29 1 = s := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have hety : field word 13 3 = encExtendType ext.type := by dsimp only [word]; peel_field
  have heamt : field word 10 3 = encExtendAmount ext.amount := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b0101 := by rw [h0]; rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass4 word else decodeClass5 word) = _
  rw [h24]; change decodeClass4 word = _
  rw [decodeClass4, hw, hop, hs, h21, h22, hrm, hety, heamt, hrn, hrd, decWidth_encWidth]
  refine Eq.trans (b :=
    match decExtendAmount (encExtendAmount ext.amount) with
    | none => none
    | some amt =>
      let e : Extend := { type := decExtendType (encExtendType ext.type), amount := amt }
      match op.toNat, s.toNat with
      | 0, 0 => some (.addExt w (decRegOrSp w rd5) (decRegOrSp w rn5) (decXRegOrZr rm5) e)
      | 0, 1 => some (.addsExt w (decRegOrZr w rd5) (decRegOrSp w rn5) (decXRegOrZr rm5) e)
      | 1, 0 => some (.subExt w (decRegOrSp w rd5) (decRegOrSp w rn5) (decXRegOrZr rm5) e)
      | 1, 1 => some (.subsExt w (decRegOrZr w rd5) (decRegOrSp w rn5) (decXRegOrZr rm5) e)
      | _, _ => none) rfl ?_
  rw [decExtendAmount_enc, decExtendType_enc]

private theorem decode_encodeAddSubSh_ok (op s : BitVec 1) (w : RegWidth)
    (rd5 rn5 rm5 : BitVec 5) (sh : ShiftType) (amt : BitVec 6)
    (hsh : sh ≠ .ROR) (hw32 : w = .W32 → amt.toNat < 32) :
    decode (encodeAddSubSh op s w rd5 rn5 rm5 sh amt) =
      match op.toNat, s.toNat with
      | 0, 0 =>
        some (.addSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 0, 1 =>
        some (.addsSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 1, 0 =>
        some (.subSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 1, 1 =>
        some (.subsSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | _, _ => none := by
  let word := encWidth w ++ op ++ s ++ 0b01011#5 ++ encShiftType sh ++ 0#1 ++
    rm5 ++ amt ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b0101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 1#1 := by dsimp only [word]; peel_field
  have h21 : field word 21 1 = 0#1 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hop : field word 30 1 = op := by dsimp only [word]; peel_field
  have hs : field word 29 1 = s := by dsimp only [word]; peel_field
  have hshb : field word 22 2 = encShiftType sh := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have hamt : field word 10 6 = amt := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b0101 := by rw [h0]; rfl
  have hshn : (encShiftType sh == 3#2) = false := by cases sh <;> simp_all [encShiftType]
  have hwcond : (w == .W32 && decide (amt.toNat ≥ 32)) = false := by
    cases w
    · have hlt := hw32 rfl
      have h1 : decide (amt.toNat ≥ 32) = false := decide_eq_false (by omega)
      rw [h1]; rfl
    · rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass4 word else decodeClass5 word) = _
  rw [h24]; change decodeClass4 word = _
  rw [decodeClass4, hw, hop, hs, h21, hshb, hrm, hamt, hrn, hrd, decWidth_encWidth]
  refine Eq.trans (b :=
    if encShiftType sh == 3#2 then none
    else if w == .W32 && decide (amt.toNat ≥ 32) then none
    else let sh' := decShiftType (encShiftType sh)
      match op.toNat, s.toNat with
      | 0, 0 => some (.addSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh' amt)
      | 0, 1 => some (.addsSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh' amt)
      | 1, 0 => some (.subSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh' amt)
      | 1, 1 => some (.subsSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh' amt)
      | _, _ => none) rfl ?_
  rw [hshn, hwcond, decShiftType_enc]; rfl

private theorem decode_encodeLogicalSh_ok (opc : BitVec 2) (n : BitVec 1) (w : RegWidth)
    (rd5 rn5 rm5 : BitVec 5) (sh : ShiftType) (amt : BitVec 6)
    (hw32 : w = .W32 → amt.toNat < 32) :
    decode (encodeLogicalSh opc n w rd5 rn5 rm5 sh amt) =
      match opc.toNat, n.toNat with
      | 0, 0 =>
        some (.andSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 1, 0 =>
        some (.orrSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 1, 1 =>
        some (.ornSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 2, 0 =>
        some (.eorSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 3, 0 =>
        some (.andsSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | _, _ => none := by
  let word := encWidth w ++ opc ++ 0b01010#5 ++ encShiftType sh ++ n ++
    rm5 ++ amt ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b0101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 0#1 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hopc : field word 29 2 = opc := by dsimp only [word]; peel_field
  have hshb : field word 22 2 = encShiftType sh := by dsimp only [word]; peel_field
  have hn : field word 21 1 = n := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have hamt : field word 10 6 = amt := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b0101 := by rw [h0]; rfl
  have hwcond : (w == .W32 && decide (amt.toNat ≥ 32)) = false := by
    cases w
    · have hlt := hw32 rfl
      have h1 : decide (amt.toNat ≥ 32) = false := decide_eq_false (by omega)
      rw [h1]; rfl
    · rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass4 word else decodeClass5 word) = _
  rw [h24]; change decodeClass5 word = _
  rw [decodeClass5, hw, hopc, hshb, hn, hrm, hamt, hrn, hrd, decWidth_encWidth, decShiftType_enc]
  refine Eq.trans (b := if w == .W32 && decide (amt.toNat ≥ 32) then none
    else match opc.toNat, n.toNat with
      | 0, 0 => some (.andSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 1, 0 => some (.orrSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 1, 1 => some (.ornSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 2, 0 => some (.eorSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | 3, 0 => some (.andsSh w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) sh amt)
      | _, _ => none) rfl ?_
  rw [hwcond]; rfl

private theorem decode_encodeCarry_ok (op : BitVec 1) (w : RegWidth) (rd5 rn5 rm5 : BitVec 5) :
    decode (encodeCarry op w rd5 rn5 rm5) =
      if op == 0#1 then some (.adcs w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5))
      else some (.sbcs w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5)) := by
  let word := encWidth w ++ op ++ 0b111010000#9 ++ rm5 ++ 0b000000#6 ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 0#1 := by dsimp only [word]; peel_field
  have h21 : field word 21 3 = 0#3 := by dsimp only [word]; peel_field
  have h29 : field word 29 1 = 1#1 := by dsimp only [word]; peel_field
  have h10 : field word 10 6 = 0#6 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hop : field word 30 1 = op := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1101 := by rw [h0]; rfl
  have h21n : (field word 21 3).toNat = 0 := by rw [h21]; rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass8 word
    else if field word 21 3 == 6#3 then decodeClass7 word else decodeClass6 word) = _
  rw [h24, h21]; change decodeClass6 word = _
  rw [decodeClass6, h21n, hw, hop, h29, h10, hrm, hrn, hrd, decWidth_encWidth]; rfl

private theorem decode_encodeCcmpReg_ok (w : RegWidth) (rn5 rm5 : BitVec 5)
    (nzcv : BitVec 4) (cc : CondCode) :
    decode (encodeCcmpReg w rn5 rm5 nzcv cc) =
      some (.ccmpReg w (decRegOrZr w rn5) (decRegOrZr w rm5) nzcv cc) := by
  let word := encWidth w ++ 0b1111010010#10 ++ rm5 ++ encCond cc ++ 0b00#2 ++ rn5 ++ 0#1 ++ nzcv
  change decode word = _
  have h0 : field word 25 4 = 0b1101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 0#1 := by dsimp only [word]; peel_field
  have h21 : field word 21 3 = 2#3 := by dsimp only [word]; peel_field
  have h29 : field word 29 1 = 1#1 := by dsimp only [word]; peel_field
  have h30 : field word 30 1 = 1#1 := by dsimp only [word]; peel_field
  have h11 : field word 11 1 = 0#1 := by dsimp only [word]; peel_field
  have h10 : field word 10 1 = 0#1 := by dsimp only [word]; peel_field
  have h4 : field word 4 1 = 0#1 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have hcc : field word 12 4 = encCond cc := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hnzcv : field word 0 4 = nzcv := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1101 := by rw [h0]; rfl
  have h21n : (field word 21 3).toNat = 2 := by rw [h21]; rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass8 word
    else if field word 21 3 == 6#3 then decodeClass7 word else decodeClass6 word) = _
  rw [h24, h21]; change decodeClass6 word = _
  rw [decodeClass6, h21n, hw, h30, h29, h11, h10, h4, hrm, hcc, hrn, hnzcv,
    decWidth_encWidth, decCond_enc]; rfl

private theorem decode_encodeCcmpImm_ok (op : BitVec 1) (w : RegWidth) (rn5 imm5 : BitVec 5)
    (nzcv : BitVec 4) (cc : CondCode) :
    decode (encodeCcmpImm op w rn5 imm5 nzcv cc) =
      if op == 1#1 then some (.ccmpImm w (decRegOrZr w rn5) imm5 nzcv cc)
      else some (.ccmnImm w (decRegOrZr w rn5) imm5 nzcv cc) := by
  let word := encWidth w ++ op ++ 0b111010010#9 ++ imm5 ++ encCond cc ++
    0b10#2 ++ rn5 ++ 0#1 ++ nzcv
  change decode word = _
  have h0 : field word 25 4 = 0b1101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 0#1 := by dsimp only [word]; peel_field
  have h21 : field word 21 3 = 2#3 := by dsimp only [word]; peel_field
  have h29 : field word 29 1 = 1#1 := by dsimp only [word]; peel_field
  have hop : field word 30 1 = op := by dsimp only [word]; peel_field
  have h11 : field word 11 1 = 1#1 := by dsimp only [word]; peel_field
  have h10 : field word 10 1 = 0#1 := by dsimp only [word]; peel_field
  have h4 : field word 4 1 = 0#1 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have himm : field word 16 5 = imm5 := by dsimp only [word]; peel_field
  have hcc : field word 12 4 = encCond cc := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hnzcv : field word 0 4 = nzcv := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1101 := by rw [h0]; rfl
  have h21n : (field word 21 3).toNat = 2 := by rw [h21]; rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass8 word
    else if field word 21 3 == 6#3 then decodeClass7 word else decodeClass6 word) = _
  rw [h24, h21]; change decodeClass6 word = _
  rw [decodeClass6, h21n, hw, hop, h29, h11, h10, h4, himm, hcc, hrn, hnzcv,
    decWidth_encWidth, decCond_enc]; rfl

private theorem decode_encodeCondSel_ok (op o2 : BitVec 1) (w : RegWidth)
    (rd5 rn5 rm5 : BitVec 5) (cc : CondCode) :
    decode (encodeCondSel op o2 w rd5 rn5 rm5 cc) =
      match op.toNat, o2.toNat with
      | 0, 0 =>
        some (.csel w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) cc)
      | 0, 1 =>
        some (.csinc w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) cc)
      | 1, 0 =>
        some (.csinv w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) cc)
      | 1, 1 =>
        some (.csneg w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) cc)
      | _, _ => none := by
  let word := encWidth w ++ op ++ 0b011010100#9 ++ rm5 ++ encCond cc ++
    0#1 ++ o2 ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 0#1 := by dsimp only [word]; peel_field
  have h21 : field word 21 3 = 4#3 := by dsimp only [word]; peel_field
  have h29 : field word 29 1 = 0#1 := by dsimp only [word]; peel_field
  have h11 : field word 11 1 = 0#1 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hop : field word 30 1 = op := by dsimp only [word]; peel_field
  have ho2 : field word 10 1 = o2 := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have hcc : field word 12 4 = encCond cc := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1101 := by rw [h0]; rfl
  have h21n : (field word 21 3).toNat = 4 := by rw [h21]; rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass8 word
    else if field word 21 3 == 6#3 then decodeClass7 word else decodeClass6 word) = _
  rw [h24, h21]; change decodeClass6 word = _
  rw [decodeClass6, h21n, hw, hop, ho2, h29, h11, hrm, hcc, hrn, hrd,
    decWidth_encWidth, decCond_enc]; rfl

private theorem decode_encodeDp2_ok (opcode : BitVec 6) (w : RegWidth)
    (rd5 rn5 rm5 : BitVec 5) :
    decode (encodeDp2 opcode w rd5 rn5 rm5) =
      match opcode.toNat with
      | 2 => some (.udiv w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5))
      | 3 => some (.sdiv w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5))
      | 8 => some (.lslv w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5))
      | 9 => some (.lsrv w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5))
      | 10 => some (.asrv w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5))
      | 11 => some (.rorv w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5))
      | _ => none := by
  let word := encWidth w ++ 0b0011010110#10 ++ rm5 ++ opcode ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 0#1 := by dsimp only [word]; peel_field
  have h21 : field word 21 3 = 0b110#3 := by dsimp only [word]; peel_field
  have h29 : field word 29 2 = 0#2 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have hop : field word 10 6 = opcode := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1101 := by rw [h0]; rfl
  have h29n : (field word 29 2).toNat = 0 := by rw [h29]; rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass8 word
    else if field word 21 3 == 6#3 then decodeClass7 word else decodeClass6 word) = _
  rw [h24, h21]; change decodeClass7 word = _
  rw [decodeClass7]; dsimp only
  rw [h29n, hw, hrm, hop, hrn, hrd, decWidth_encWidth]; rfl

private theorem decode_encodeDp1_ok (opcode : BitVec 6) (w : RegWidth) (rd5 rn5 : BitVec 5) :
    decode (encodeDp1 opcode w rd5 rn5) =
      match opcode.toNat with
      | 0 => some (.rbit w (decRegOrZr w rd5) (decRegOrZr w rn5))
      | 1 => some (.rev16 w (decRegOrZr w rd5) (decRegOrZr w rn5))
      | 2 => if w == .W32 then some (.rev .W32 (decRegOrZr .W32 rd5) (decRegOrZr .W32 rn5))
             else none
      | 3 => if w == .W64 then some (.rev .W64 (decRegOrZr .W64 rd5) (decRegOrZr .W64 rn5))
             else none
      | 4 => some (.clz w (decRegOrZr w rd5) (decRegOrZr w rn5))
      | 5 => some (.cls w (decRegOrZr w rd5) (decRegOrZr w rn5))
      | _ => none := by
  let word := encWidth w ++ 0b101101011000000#15 ++ opcode ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 0#1 := by dsimp only [word]; peel_field
  have h21 : field word 21 3 = 0b110#3 := by dsimp only [word]; peel_field
  have h29 : field word 29 2 = 2#2 := by dsimp only [word]; peel_field
  have h16 : field word 16 5 = 0#5 := by dsimp only [word]; peel_field
  have hw : field word 31 1 = encWidth w := by dsimp only [word]; peel_field
  have hop : field word 10 6 = opcode := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1101 := by rw [h0]; rfl
  have h29n : (field word 29 2).toNat = 2 := by rw [h29]; rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass8 word
    else if field word 21 3 == 6#3 then decodeClass7 word else decodeClass6 word) = _
  rw [h24, h21]; change decodeClass7 word = _
  rw [decodeClass7]; dsimp only
  rw [h29n, hw, h16, hop, hrn, hrd, decWidth_encWidth]; rfl

private theorem decode_encodeDp3_ok (sf : BitVec 1) (op31 : BitVec 3) (o0 : BitVec 1)
    (rd5 rn5 rm5 ra5 : BitVec 5) :
    decode (encodeDp3 sf op31 o0 rd5 rn5 rm5 ra5) =
      let w := decWidth sf
      match sf.toNat, op31.toNat, o0.toNat with
      | _, 0, 0 =>
        some (.madd w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5)
          (decRegOrZr w ra5))
      | _, 0, 1 =>
        some (.msub w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5)
          (decRegOrZr w ra5))
      | 1, 1, 0 =>
        some (.smaddl (decRegOrZr .W64 rd5) (decRegOrZr .W32 rn5)
          (decRegOrZr .W32 rm5) (decRegOrZr .W64 ra5))
      | 1, 5, 0 =>
        some (.umaddl (decRegOrZr .W64 rd5) (decRegOrZr .W32 rn5)
          (decRegOrZr .W32 rm5) (decRegOrZr .W64 ra5))
      | 1, 2, 0 =>
        if ra5 == 31#5 then
          some (.smulh (decRegOrZr .W64 rd5) (decRegOrZr .W64 rn5) (decRegOrZr .W64 rm5))
        else none
      | 1, 6, 0 =>
        if ra5 == 31#5 then
          some (.umulh (decRegOrZr .W64 rd5) (decRegOrZr .W64 rn5) (decRegOrZr .W64 rm5))
        else none
      | _, _, _ => none := by
  let word := sf ++ 0b0011011#7 ++ op31 ++ rm5 ++ o0 ++ ra5 ++ rn5 ++ rd5
  change decode word = _
  have h0 : field word 25 4 = 0b1101#4 := by dsimp only [word]; peel_field
  have h24 : field word 24 1 = 1#1 := by dsimp only [word]; peel_field
  have h29 : field word 29 2 = 0#2 := by dsimp only [word]; peel_field
  have hsf : field word 31 1 = sf := by dsimp only [word]; peel_field
  have hop31 : field word 21 3 = op31 := by dsimp only [word]; peel_field
  have hrm : field word 16 5 = rm5 := by dsimp only [word]; peel_field
  have ho0 : field word 15 1 = o0 := by dsimp only [word]; peel_field
  have hra : field word 10 5 = ra5 := by dsimp only [word]; peel_field
  have hrn : field word 5 5 = rn5 := by dsimp only [word]; peel_field
  have hrd : field word 0 5 = rd5 := by dsimp only [word]; peel_field
  have h0n : (field word 25 4).toNat = 0b1101 := by rw [h0]; rfl
  rw [decode, h0n]
  change (if field word 24 1 == 1#1 then decodeClass8 word
    else if field word 21 3 == 6#3 then decodeClass7 word else decodeClass6 word) = _
  rw [h24]; change decodeClass8 word = _
  rw [decodeClass8, h29, hsf, hop31, hrm, ho0, hra, hrn, hrd]; rfl

/-! ## 5. Class Roundtrip Proofs & Main Theorem -/

private theorem decode_encode_class1 (i : ResolvedInstr) (hwf : WfM0 i) :
    (match i with
    | .addImm .. | .addsImm .. | .subImm .. | .subsImm ..
    | .andImm .. | .orrImm .. | .eorImm .. | .andsImm ..
    | .movn .. | .movz .. | .movk ..
    | .sbfm .. | .ubfm .. | .extr .. => decode (encodeResolved i) = some i
    | _ => True) := by
  cases i with
  | addImm w rd rn imm12 sh | addsImm w rd rn imm12 sh
  | subImm w rd rn imm12 sh | subsImm w rd rn imm12 sh =>
    simp only [encodeResolved]
    rw [decode_encodeAddSubImm_ok]
    simp only [decRegOrSp_enc, decRegOrZr_enc]; rfl
  | andImm w rd rn imm | orrImm w rd rn imm | eorImm w rd rn imm | andsImm w rd rn imm =>
    rcases hwf with ⟨_, hsome⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨⟨n, r, s⟩, hlog⟩
    simp only [encodeResolved]
    rw [decode_encodeLogicalImmWord_ok _ w _ _ imm n r s hlog]
    simp only [decRegOrSp_enc, decRegOrZr_enc]; rfl
  | movn w rd imm16 sh | movz w rd imm16 sh | movk w rd imm16 sh =>
    simp only [encodeResolved]
    rw [decode_encodeMovWide_ok]
    simp only [decRegOrZr_enc]; rfl
  | sbfm w rd rn immr imms | ubfm w rd rn immr imms =>
    simp only [encodeResolved]
    rw [decode_encodeBitfield_ok _ w _ _ immr imms hwf]
    simp only [decRegOrZr_enc]; rfl
  | extr w rd rn rm lsb =>
    simp only [encodeResolved]
    rw [decode_encodeExtr_ok w _ _ _ lsb hwf]
    simp only [decRegOrZr_enc]
  | _ => trivial

private theorem decode_encode_class2 (i : ResolvedInstr) (hwf : WfM0 i) :
    (match i with
    | .b .. | .bl .. | .bCond .. | .cbz .. | .cbnz ..
    | .tbz .. | .tbnz .. | .br .. | .blr .. | .ret .. | .nop => decode (encodeResolved i) = some i
    | _ => True) := by
  cases i with
  | b imm26 | bl imm26 =>
    simp only [encodeResolved]; rw [decode_encodeUncondBranch_ok]; rfl
  | bCond cc imm19 =>
    simp only [encodeResolved]; rw [decode_encodeCondBranch_ok]
  | cbz w rt imm19 | cbnz w rt imm19 =>
    simp only [encodeResolved]; rw [decode_encodeCmpBranch_ok]
    simp only [decRegOrZr_enc]; rfl
  | tbz w rt bit imm14 | tbnz w rt bit imm14 =>
    simp only [encodeResolved]; rw [decode_encodeTestBranch_ok _ w bit _ imm14 hwf]
    simp only [decRegOrZr_enc]; rfl
  | br rn | blr rn | ret rn =>
    simp only [encodeResolved]; rw [decode_encodeRegBranch_ok]
    simp only [decRegOrZr_enc]; rfl
  | nop => simp only [encodeResolved]; rfl
  | _ => trivial

private theorem decode_encode_class3_mem (i : ResolvedInstr) (hwf : WfM0 i) :
    (match i with
    | .ldr .. | .str .. | .ldp .. | .stp ..
    | .ldrb .. | .strb .. | .ldrsb .. | .ldrh .. | .strh .. | .ldrsh .. | .ldrsw .. =>
      decode (encodeResolved i) = some i
    | _ => True) := by
  cases i with
  | ldr w rt src =>
    cases src with
    | lit imm19 =>
      cases w
      · simp only [encodeResolved]; rw [decode_encodeLdrLit_ok]; simp only [decRegOrZr_enc]; rfl
      · simp only [encodeResolved]; rw [decode_encodeLdrLit_ok]; simp only [decRegOrZr_enc]; rfl
    | addr a =>
      rcases a with ⟨base, off⟩
      cases off with
      | uimm12 imm12 =>
        cases w
        · simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
          simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
        · simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
          simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
      | reg rm ext =>
        cases w
        · change ext.amount = .E0 ∨ ext.amount = .E2 at hwf
          simp only [encodeResolved, encodeMemAddr]
          change decode (encodeRegMem 2#2 1#2 (scaleOfMemSize 2#2) _ ext _ _) = _
          rw [decode_encodeRegMem_ok 2#2 1#2 (encXRegOrZr rm) ext _ _
            (.inr (.inr (.inl ⟨rfl, hwf⟩)))]
          simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
        · change ext.amount = .E0 ∨ ext.amount = .E3 at hwf
          simp only [encodeResolved, encodeMemAddr]
          change decode (encodeRegMem 3#2 1#2 (scaleOfMemSize 3#2) _ ext _ _) = _
          rw [decode_encodeRegMem_ok 3#2 1#2 (encXRegOrZr rm) ext _ _
            (.inr (.inr (.inr ⟨rfl, hwf⟩)))]
          simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
  | str w rt a =>
    rcases a with ⟨base, off⟩
    cases off with
    | uimm12 imm12 =>
      cases w
      · simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
        simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
      · simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
        simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
    | reg rm ext =>
      cases w
      · change ext.amount = .E0 ∨ ext.amount = .E2 at hwf
        simp only [encodeResolved, encodeMemAddr]
        change decode (encodeRegMem 2#2 0#2 (scaleOfMemSize 2#2) _ ext _ _) = _
        rw [decode_encodeRegMem_ok 2#2 0#2 (encXRegOrZr rm) ext _ _ (.inr (.inr (.inl ⟨rfl, hwf⟩)))]
        simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
      · change ext.amount = .E0 ∨ ext.amount = .E3 at hwf
        simp only [encodeResolved, encodeMemAddr]
        change decode (encodeRegMem 3#2 0#2 (scaleOfMemSize 3#2) _ ext _ _) = _
        rw [decode_encodeRegMem_ok 3#2 0#2 (encXRegOrZr rm) ext _ _ (.inr (.inr (.inr ⟨rfl, hwf⟩)))]
        simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
  | ldp w rt1 rt2 rn imm7 | stp w rt1 rt2 rn imm7 =>
    cases w
    · simp only [encodeResolved]; rw [decode_encodePairMem_ok]
      simp only [decRegOrSp_enc, decRegOrZr_enc]; rfl
    · simp only [encodeResolved]; rw [decode_encodePairMem_ok]
      simp only [decRegOrSp_enc, decRegOrZr_enc]; rfl
  | ldrb rt a | strb rt a =>
    rcases a with ⟨base, off⟩
    cases off with
    | uimm12 imm12 =>
      simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
      simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
    | reg rm ext =>
      change ext.amount = .E0 at hwf
      simp only [encodeResolved, encodeMemAddr]
      change decode (encodeRegMem 0#2 _ (scaleOfMemSize 0#2) _ ext _ _) = _
      rw [decode_encodeRegMem_ok 0#2 _ (encXRegOrZr rm) ext _ _ (.inl ⟨rfl, hwf⟩)]
      simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
  | ldrsb w rt a =>
    rcases a with ⟨base, off⟩
    cases off with
    | uimm12 imm12 =>
      cases w
      · simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
        simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
      · simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
        simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
    | reg rm ext =>
      change ext.amount = .E0 at hwf
      cases w
      · simp only [encodeResolved, encodeMemAddr]
        change decode (encodeRegMem 0#2 _ (scaleOfMemSize 0#2) _ ext _ _) = _
        rw [decode_encodeRegMem_ok 0#2 _ (encXRegOrZr rm) ext _ _ (.inl ⟨rfl, hwf⟩)]
        simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
      · simp only [encodeResolved, encodeMemAddr]
        change decode (encodeRegMem 0#2 _ (scaleOfMemSize 0#2) _ ext _ _) = _
        rw [decode_encodeRegMem_ok 0#2 _ (encXRegOrZr rm) ext _ _ (.inl ⟨rfl, hwf⟩)]
        simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
  | ldrh rt a | strh rt a =>
    rcases a with ⟨base, off⟩
    cases off with
    | uimm12 imm12 =>
      simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
      simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
    | reg rm ext =>
      change ext.amount = .E0 ∨ ext.amount = .E1 at hwf
      simp only [encodeResolved, encodeMemAddr]
      change decode (encodeRegMem 1#2 _ (scaleOfMemSize 1#2) _ ext _ _) = _
      rw [decode_encodeRegMem_ok 1#2 _ (encXRegOrZr rm) ext _ _ (.inr (.inl ⟨rfl, hwf⟩))]
      simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
  | ldrsh w rt a =>
    rcases a with ⟨base, off⟩
    cases off with
    | uimm12 imm12 =>
      cases w
      · simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
        simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
      · simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
        simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
    | reg rm ext =>
      change ext.amount = .E0 ∨ ext.amount = .E1 at hwf
      cases w
      · simp only [encodeResolved, encodeMemAddr]
        change decode (encodeRegMem 1#2 _ (scaleOfMemSize 1#2) _ ext _ _) = _
        rw [decode_encodeRegMem_ok 1#2 _ (encXRegOrZr rm) ext _ _ (.inr (.inl ⟨rfl, hwf⟩))]
        simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
      · simp only [encodeResolved, encodeMemAddr]
        change decode (encodeRegMem 1#2 _ (scaleOfMemSize 1#2) _ ext _ _) = _
        rw [decode_encodeRegMem_ok 1#2 _ (encXRegOrZr rm) ext _ _ (.inr (.inl ⟨rfl, hwf⟩))]
        simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
  | ldrsw rt src =>
    cases src with
    | lit imm19 =>
      simp only [encodeResolved]; rw [decode_encodeLdrLit_ok]
      simp only [decRegOrZr_enc]; rfl
    | addr a =>
      rcases a with ⟨base, off⟩
      cases off with
      | uimm12 imm12 =>
        simp only [encodeResolved, encodeMemAddr]; rw [decode_encodeUimmMem_ok]
        simp only [decodeScalarMem, decRegOrSp_enc, decRegOrZr_enc]; rfl
      | reg rm ext =>
        change ext.amount = .E0 ∨ ext.amount = .E2 at hwf
        simp only [encodeResolved, encodeMemAddr]
        change decode (encodeRegMem 2#2 2#2 (scaleOfMemSize 2#2) _ ext _ _) = _
        rw [decode_encodeRegMem_ok 2#2 2#2 (encXRegOrZr rm) ext _ _ (.inr (.inr (.inl ⟨rfl, hwf⟩)))]
        simp only [decodeScalarMem, decXRegOrZr_enc, decRegOrSp_enc, decRegOrZr_enc]; rfl
  | _ => trivial

private theorem decode_encode_class45 (i : ResolvedInstr) (hwf : WfM0 i) :
    (match i with
    | .addExt .. | .addsExt .. | .subExt .. | .subsExt ..
    | .addSh .. | .addsSh .. | .subSh .. | .subsSh ..
    | .andSh .. | .orrSh .. | .ornSh .. | .eorSh .. | .andsSh .. =>
      decode (encodeResolved i) = some i
    | _ => True) := by
  cases i with
  | addExt w rd rn rm ext | addsExt w rd rn rm ext
  | subExt w rd rn rm ext | subsExt w rd rn rm ext =>
    simp only [encodeResolved]; rw [decode_encodeAddSubExt_ok]
    simp only [decRegOrSp_enc, decRegOrZr_enc, decXRegOrZr_enc]; rfl
  | addSh w rd rn rm sh amt | addsSh w rd rn rm sh amt
  | subSh w rd rn rm sh amt | subsSh w rd rn rm sh amt =>
    rcases hwf with ⟨hsh, hw32⟩
    simp only [encodeResolved]; rw [decode_encodeAddSubSh_ok _ _ w _ _ _ sh amt hsh hw32]
    simp only [decRegOrZr_enc]; rfl
  | andSh w rd rn rm sh amt | orrSh w rd rn rm sh amt | ornSh w rd rn rm sh amt
  | eorSh w rd rn rm sh amt | andsSh w rd rn rm sh amt =>
    simp only [encodeResolved]; rw [decode_encodeLogicalSh_ok _ _ w _ _ _ sh amt hwf]
    simp only [decRegOrZr_enc]; rfl
  | _ => trivial

private theorem decode_encode_class678 (i : ResolvedInstr) :
    (match i with
    | .adcs .. | .sbcs .. | .ccmpReg .. | .ccmpImm .. | .ccmnImm ..
    | .csel .. | .csinc .. | .csinv .. | .csneg ..
    | .udiv .. | .sdiv .. | .lslv .. | .lsrv .. | .asrv .. | .rorv ..
    | .rbit .. | .rev16 .. | .rev .. | .clz .. | .cls ..
    | .madd .. | .msub .. | .smaddl .. | .umaddl .. | .smulh .. | .umulh .. =>
      decode (encodeResolved i) = some i
    | _ => True) := by
  cases i with
  | adcs w rd rn rm | sbcs w rd rn rm =>
    simp only [encodeResolved]; rw [decode_encodeCarry_ok]
    simp only [decRegOrZr_enc]; rfl
  | ccmpReg w rn rm nzcv cc =>
    simp only [encodeResolved]; rw [decode_encodeCcmpReg_ok]
    simp only [decRegOrZr_enc]
  | ccmpImm w rn imm5 nzcv cc | ccmnImm w rn imm5 nzcv cc =>
    simp only [encodeResolved]; rw [decode_encodeCcmpImm_ok]
    simp only [decRegOrZr_enc]; rfl
  | csel w rd rn rm cc | csinc w rd rn rm cc | csinv w rd rn rm cc | csneg w rd rn rm cc =>
    simp only [encodeResolved]; rw [decode_encodeCondSel_ok]
    simp only [decRegOrZr_enc]; rfl
  | udiv w rd rn rm | sdiv w rd rn rm | lslv w rd rn rm
  | lsrv w rd rn rm | asrv w rd rn rm | rorv w rd rn rm =>
    simp only [encodeResolved]; rw [decode_encodeDp2_ok]
    simp only [decRegOrZr_enc]; rfl
  | rbit w rd rn | rev16 w rd rn | clz w rd rn | cls w rd rn =>
    simp only [encodeResolved]; rw [decode_encodeDp1_ok]
    simp only [decRegOrZr_enc]; rfl
  | rev w rd rn =>
    cases w
    · simp only [encodeResolved]; rw [decode_encodeDp1_ok]; simp only [decRegOrZr_enc]; rfl
    · simp only [encodeResolved]; rw [decode_encodeDp1_ok]; simp only [decRegOrZr_enc]; rfl
  | madd w rd rn rm ra | msub w rd rn rm ra =>
    cases w
    · simp only [encodeResolved]; rw [decode_encodeDp3_ok]; dsimp only [encWidth, decWidth]
      simp only [decRegOrZr_enc]; rfl
    · simp only [encodeResolved]; rw [decode_encodeDp3_ok]; dsimp only [encWidth, decWidth]
      simp only [decRegOrZr_enc]; rfl
  | smaddl rd rn rm ra | umaddl rd rn rm ra =>
    simp only [encodeResolved]; rw [decode_encodeDp3_ok]
    simp only [decRegOrZr_enc]; rfl
  | smulh rd rn rm | umulh rd rn rm =>
    simp only [encodeResolved]; rw [decode_encodeDp3_ok]
    simp only [decRegOrZr_enc]; rfl
  | _ => trivial

/-- Constructive roundtrip theorem for all 68+3 M0 AArch64 instructions. -/
theorem decode_encode_eq_some (i : ResolvedInstr) (hwf : WfM0 i) :
    decode (encodeResolved i) = some i := by
  have h1 := decode_encode_class1 i hwf
  have h2 := decode_encode_class2 i hwf
  have h3 := decode_encode_class3_mem i hwf
  have h4 := decode_encode_class45 i hwf
  have h6 := decode_encode_class678 i
  cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h6

/-- Trap 1 width-erasure lemma: `.TBZ`/`.TBNZ` `.W64` with `bit < 32` encodes identically
to `.W32`. -/
theorem tbz_width_erasure (rt : XRegOrXzr) (bit : BitVec 6) (imm14 : BitVec 14) :
    encodeResolved (.tbz .W64 (.low rt .W64) bit imm14) =
      encodeResolved (.tbz .W32 (.low rt .W32) bit imm14) := rfl

end LeanQbe.T.Arm64.Asm
