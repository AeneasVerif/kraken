module

public import LeanQbe.T.Amd64.Asm.Decode

/-!
# x86-64 M0 Constructive `decode (encode i ++ rest) = some (i, rest)` Roundtrip Proof

Proves `decode_encode_eq_some` across all 46 reachable `Kraken.X64.Operation` constructors and
1..12-byte `.p2align 5,,12` NOPs using only standard Lean axioms (`<= std3`), with zero
`sorry`, `native_decide`, `bv_decide`, `import all`, or `maxHeartbeats`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Asm

/-! ## 1. Little-Endian & Bitfield Codec Roundtrip Lemmas -/

private theorem toNat_u8 (v : BitVec 8) : (u8 v).toNat = v.toNat := by
  simp only [u8, UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

private theorem toNat_ofNat_and_ff (x : Nat) : (UInt8.ofNat (x &&& 0xff)).toNat = x % 256 := by
  simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat,
    show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem lor_shiftLeft_add {a b k : Nat} (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = b * 2 ^ k + a := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]

private theorem readU8_u8 (v : BitVec 8) (rest : List UInt8) :
    readU8 (u8 v :: rest) = some (v, rest) := by
  simp only [readU8, toNat_u8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem readU16LE_u16LE (v : BitVec 16) (rest : List UInt8) :
    readU16LE (u16LE v ++ rest) = some (v, rest) := by
  simp only [u16LE, List.cons_append, List.nil_append, readU16LE, toNat_ofNat_and_ff]
  congr 1; refine Prod.ext ?_ rfl
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hv : v.toNat < 65536 := v.isLt; rw [lor_shiftLeft_add (k := 8) (by omega)]; omega

private theorem pack4_bytes (x : Nat) (hx : x < 2 ^ 32) :
    ((UInt8.ofNat (x &&& 0xff)).toNat ||| (UInt8.ofNat (x >>> 8 &&& 0xff)).toNat <<< 8 |||
     (UInt8.ofNat (x >>> 16 &&& 0xff)).toNat <<< 16 |||
     (UInt8.ofNat (x >>> 24 &&& 0xff)).toNat <<< 24) = x := by
  simp only [toNat_ofNat_and_ff, Nat.shiftRight_eq_div_pow]
  have h16 (z : Nat) : z <<< 16 = (z <<< 8) <<< 8 := Nat.shiftLeft_add z 8 8
  have h24 (z : Nat) : z <<< 24 = ((z <<< 8) <<< 8) <<< 8 := by
    rw [← Nat.shiftLeft_add, ← Nat.shiftLeft_add]
  rw [Nat.or_assoc, Nat.or_assoc]
  rw [h16, h24, ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_or_distrib]
  rw [lor_shiftLeft_add (k := 8) (by omega), lor_shiftLeft_add (k := 8) (by omega),
    lor_shiftLeft_add (k := 8) (by omega)]; omega

private theorem readU32LE_u32LE (v : BitVec 32) (rest : List UInt8) :
    readU32LE (u32LE v ++ rest) = some (v, rest) := by
  simp only [u32LE, List.cons_append, List.nil_append, readU32LE]
  congr 1; refine Prod.ext ?_ rfl; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, pack4_bytes v.toNat v.isLt, Nat.mod_eq_of_lt v.isLt]

private theorem readU64LE_u64LE (v : BitVec 64) (rest : List UInt8) :
    readU64LE (u64LE v ++ rest) = some (v, rest) := by
  simp only [u64LE, u32LE, List.cons_append, List.nil_append, readU64LE]
  congr 1; refine Prod.ext ?_ rfl; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  have hlo : (v.toNat &&& 0xffffffff) % 2 ^ 32 = v.toNat % 2 ^ 32 := by
    rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hhi : (v.toNat >>> 32) % 2 ^ 32 = v.toNat / 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [hlo, hhi, pack4_bytes (v.toNat % 2 ^ 32) (by omega),
    pack4_bytes (v.toNat / 2 ^ 32) (by omega), lor_shiftLeft_add (k := 32) (by omega)]; omega

private theorem u8_zeroExtend_truncate_8 (v : BitVec 32) (hv : v.toNat < 256) :
    (v.truncate 8).zeroExtend 32 = v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := v.isLt; omega

private theorem readImmWidth_emitImmWidth (w : Width) (v : BitVec 32) (rest : List UInt8)
    (hw : (w = .W8 → v.toNat < 256) ∧ (w = .W16 → v.toNat < 65536)) :
    readImmWidth w (emitImmWidth w v ++ rest) = some (v, rest) := by
  have hv : v.toNat < 2 ^ 32 := v.isLt
  cases w
  · have h8 := hw.1 rfl
    simp only [emitImmWidth, List.cons_append, List.nil_append, readImmWidth, readU8_u8]
    change some (BitVec.zeroExtend 32 (BitVec.truncate 8 v), rest) = some (v, rest)
    congr 1; refine Prod.ext ?_ rfl; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]; omega
  · have h16 := hw.2 rfl
    simp only [emitImmWidth, readImmWidth, readU16LE_u16LE]
    change some (BitVec.zeroExtend 32 (BitVec.truncate 16 v), rest) = some (v, rest)
    congr 1; refine Prod.ext ?_ rfl; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]; omega
  · exact readU32LE_u32LE v rest
  · exact readU32LE_u32LE v rest

private theorem readImm8SignExt_u8 (w : Width) (v : BitVec 32) (rest : List UInt8)
    (hw : w ≠ .W8) (hw16 : w = .W16 → v.toNat < 65536) (h8 : fitsImm8 w v = true) :
    readImm8SignExt w (u8 (v.truncate 8) :: rest) = some (v, rest) := by
  have hv : v.toNat < 2 ^ 32 := v.isLt
  simp only [readImm8SignExt, readU8_u8]
  cases w
  · exact absurd rfl hw
  · have h16 := hw16 rfl; simp only [fitsImm8, beq_iff_eq] at h8
    change some ((((v.truncate 8).signExtend 16).zeroExtend 32), rest) = some (v, rest)
    rw [h8]; congr 1; refine Prod.ext ?_ rfl; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]; omega
  · simp only [fitsImm8, beq_iff_eq] at h8; exact congrArg (fun x => some (x, rest)) h8
  · simp only [fitsImm8, beq_iff_eq] at h8; exact congrArg (fun x => some (x, rest)) h8

/-! ## 2. Enum, Register & REX Codec Roundtrip Lemmas -/

private theorem decReg64_encReg64 (r : Reg64) : decReg64 (encReg64 r) = r := by cases r <;> rfl
private theorem regOfBit3_enc (r : Reg64) : regOfBit3 (regHi1 r) (regLo3 r) = r := by
  cases r <;> rfl
private theorem decCond_enc (c_ : CondCode) : decCond (encCond c_) = c_ := by cases c_ <;> rfl
private theorem decScale_enc (w : Width) : decScale (encScale w) = w := by cases w <;> rfl
private theorem decAluKind_enc (k : AluKind) : decAluKind (encAluKind k) = k := by cases k <;> rfl
private theorem decUnaryKind?_enc (k : UnaryKind) : decUnaryKind? (encUnaryKind k) = some k := by
  cases k <;> rfl
private theorem decIncDecKind?_enc (k : IncDecKind) :
    decIncDecKind? (encIncDecKind k) = some k := by cases k <;> rfl
private theorem decShiftKind?_enc (k : ShiftKind) :
    decShiftKind? (encShiftKind k) = some k := by cases k <;> rfl
private theorem rexBits_rexByte? (w r x b n8 : Bool) :
    let rex? := rexByte? w r x b n8
    ( (match rex? with | some v => (v &&& 8) != 0 | none => false) = w ∧
      (match rex? with | some v => (v &&& 4) != 0 | none => false) = r ∧
      (match rex? with | some v => (v &&& 2) != 0 | none => false) = x ∧
      (match rex? with | some v => (v &&& 1) != 0 | none => false) = b ) := by
  cases w <;> cases r <;> cases x <;> cases b <;> cases n8 <;> exact ⟨rfl, rfl, rfl, rfl⟩
private theorem rexByte?_hiNibble (w r x b n8 : Bool) (v : UInt8)
    (h : rexByte? w r x b n8 = some v) : v &&& 0xF0 = 0x40 := by
  cases w <;> cases r <;> cases x <;> cases b <;> cases n8 <;>
    simp only [rexByte?] at h <;> (try contradiction) <;> cases h <;> rfl

/-! ## 3. ModR/M, SIB & Memory Operand Roundtrip Lemmas -/

private theorem mrm_extract (mod : BitVec 2) (reg rm : BitVec 3) :
    let b := BitVec.ofNat 8 (mkModRM mod reg rm).toNat
    b.extractLsb' 6 2 = mod ∧ b.extractLsb' 3 3 = reg ∧ b.extractLsb' 0 3 = rm := by
  have hb : BitVec.ofNat 8 (mkModRM mod reg rm).toNat = mod ++ reg ++ rm := by
    simp only [mkModRM, toNat_u8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hb]; refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  · have h1 : ¬ (6 + i < 3) := by omega
    have h2 : ¬ (6 + i - 3 < 3) := by omega
    have h3 : 6 + i - 3 - 3 = i := by omega
    simp [hi, h1, h2, h3]
  · have h1 : ¬ (3 + i < 3) := by omega
    simp [hi, h1]
  · simp [hi]

private theorem sib_extract (ss : BitVec 2) (idx base : BitVec 3) :
    let b := BitVec.ofNat 8 (mkSIB ss idx base).toNat
    b.extractLsb' 6 2 = ss ∧ b.extractLsb' 3 3 = idx ∧ b.extractLsb' 0 3 = base :=
  mrm_extract ss idx base

private theorem decodeDisp_dispBytes (disp : ResolvedDisp) (rest : List UInt8) :
    decodeDisp (dispMod disp) (dispBytes disp ++ rest) = some (disp, rest) := by
  cases disp with
  | none => rfl
  | disp8 d =>
    simp only [dispMod, dispBytes, List.cons_append, List.nil_append, decodeDisp, readU8_u8]; rfl
  | disp32 d => simp only [dispMod, dispBytes, decodeDisp, readU32LE_u32LE]; rfl

private theorem regLo3_eq_4_iff (r : Reg64) : (regLo3 r == 4#3) = (r == .rsp || r == .r12) := by
  cases r <;> rfl

private theorem regLo3_eq_5_iff (r : Reg64) : (regLo3 r == 5#3) = (r == .rbp || r == .r13) := by
  cases r <;> rfl

private theorem decodeRm_encodeMemAddr (a : ResolvedMemAddr) (reg3 : BitVec 3) (rest : List UInt8)
    (hwf : WfMemAddr a) :
    decodeRm (addrRexXB a).1 (addrRexXB a).2 (encodeMemAddr reg3 a ++ rest) =
      some (reg3, .mem a, rest) := by
  cases a with
  | baseDisp base disp =>
    by_cases h4 : base = .rsp ∨ base = .r12
    · have hcond : (base == .rsp || base == .r12) = true := by rcases h4 with rfl | rfl <;> rfl
      have hm := mrm_extract (dispMod disp) reg3 4#3
      have hs := sib_extract 0#2 4#3 4#3
      have hxb : addrRexXB (.baseDisp base disp) = (false, base == .r12) := by
        rcases h4 with rfl | rfl <;> rfl
      have hbase : regOfBit3 (base == .r12) 4#3 = base := by rcases h4 with rfl | rfl <;> rfl
      have hmodne : (dispMod disp == 3#2) = false := by cases disp <;> rfl
      have hsib : (dispMod disp == 0#2 && 4#3 == 5#3) = false := by cases disp <;> rfl
      simp only [encodeMemAddr, hcond, ↓reduceIte, List.cons_append, List.nil_append, decodeRm, hxb]
      rw [hm.1, hm.2.1, hm.2.2]
      simp only [hmodne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rw [hs.1, hs.2.1, hs.2.2]
      simp only [hsib, Bool.false_eq_true, ↓reduceIte, Bool.not_false, beq_self_eq_true,
        Bool.and_self, hbase, hcond, decodeDisp_dispBytes]; rfl
    · have hcond : (base == .rsp || base == .r12) = false := by
        cases base <;> first | exact absurd (Or.inl rfl) h4 | exact absurd (Or.inr rfl) h4 | rfl
      have hnot4 : (regLo3 base == 4#3) = false := by rw [regLo3_eq_4_iff]; exact hcond
      have hmod5 : (dispMod disp == 0#2 && regLo3 base == 5#3) = false := by
        cases disp with
        | none =>
          have hne5 : base ≠ .rbp ∧ base ≠ .r13 := hwf
          have h5 : (regLo3 base == 5#3) = false := by
            rw [regLo3_eq_5_iff]
            cases base <;> first | exact absurd rfl hne5.1 | exact absurd rfl hne5.2 | rfl
          simp [dispMod, h5]
        | disp8 _ => rfl
        | disp32 _ => rfl
      have hm := mrm_extract (dispMod disp) reg3 (regLo3 base)
      have hmodne : (dispMod disp == 3#2) = false := by cases disp <;> rfl
      simp only [encodeMemAddr, hcond, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        decodeRm, addrRexXB]; rw [hm.1, hm.2.1, hm.2.2]
      simp only [hmodne, Bool.false_eq_true, ↓reduceIte, hnot4, hmod5, regOfBit3_enc,
        List.nil_append, decodeDisp_dispBytes]; rfl
  | sib base idx sc disp =>
    rcases hwf with ⟨hidxRsp, hno5⟩
    have hm := mrm_extract (dispMod disp) reg3 4#3
    have hs := sib_extract (encScale sc) (regLo3 idx) (regLo3 base)
    have hmodne : (dispMod disp == 3#2) = false := by cases disp <;> rfl
    have hmod5 : (dispMod disp == 0#2 && regLo3 base == 5#3) = false := by
      cases disp with
      | none =>
        have hne5 := hno5 rfl
        have h5 : (regLo3 base == 5#3) = false := by
          rw [regLo3_eq_5_iff]
          cases base <;> first | exact absurd rfl hne5.1 | exact absurd rfl hne5.2 | rfl
        simp [dispMod, h5]
      | disp8 _ => rfl
      | disp32 _ => rfl
    have hidxNotRsp : (!regHi1 idx && regLo3 idx == 4#3) = false := by
      cases idx <;> first | exact absurd rfl hidxRsp | rfl
    simp only [encodeMemAddr, List.cons_append, decodeRm, addrRexXB]; rw [hm.1, hm.2.1, hm.2.2]
    simp only [hmodne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; rw [hs.1, hs.2.1, hs.2.2]
    simp only [hmod5, Bool.false_eq_true, ↓reduceIte, hidxNotRsp, regOfBit3_enc, decScale_enc,
      List.nil_append, decodeDisp_dispBytes]; rfl
  | idxOnly idx sc disp32 =>
    have hm := mrm_extract 0#2 reg3 4#3
    have hs := sib_extract (encScale sc) (regLo3 idx) 5#3
    have hidxNotRsp : (!regHi1 idx && regLo3 idx == 4#3) = false := by
      cases idx <;> first | exact absurd rfl hwf | rfl
    simp only [encodeMemAddr, List.cons_append, decodeRm, addrRexXB]; rw [hm.1, hm.2.1, hm.2.2]
    simp only [show (0#2 == 3#2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [hs.1, hs.2.1, hs.2.2]
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hidxNotRsp, Bool.false_eq_true,
      List.nil_append, readU32LE_u32LE, regOfBit3_enc, decScale_enc]; rfl
  | ripRel disp32 =>
    have hm := mrm_extract 0#2 reg3 5#3
    simp only [encodeMemAddr, List.cons_append, decodeRm, addrRexXB]; rw [hm.1, hm.2.1, hm.2.2]
    simp only [show (0#2 == 3#2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show (5#3 == 4#3) = false from rfl, beq_self_eq_true, Bool.and_self,
      List.nil_append, readU32LE_u32LE]; rfl

private theorem decodeMemAddr_encodeMemAddr (a : ResolvedMemAddr) (reg3 : BitVec 3)
    (rest : List UInt8) (hwf : WfMemAddr a) :
    decodeMemAddr (addrRexXB a).1 (addrRexXB a).2 (encodeMemAddr reg3 a ++ rest) =
      some (reg3, a, rest) := by
  simp only [decodeMemAddr, decodeRm_encodeMemAddr a reg3 rest hwf]; rfl
private theorem decodeRm_encodeRm (rm : ResolvedRm) (reg3 : BitVec 3) (rest : List UInt8)
    (hwf : WfRm rm) :
    decodeRm (rmRexXB rm).1 (rmRexXB rm).2 (encodeRm reg3 rm ++ rest) =
      some (reg3, rm, rest) := by
  cases rm with
  | reg r =>
    have hm := mrm_extract 3#2 reg3 (regLo3 r)
    simp only [encodeRm, List.cons_append, List.nil_append, decodeRm, rmRexXB]
    rw [hm.1, hm.2.1, hm.2.2]; simp only [beq_self_eq_true, ↓reduceIte, regOfBit3_enc]; rfl
  | mem a => exact decodeRm_encodeMemAddr a reg3 rest hwf
/-! ## 4. NOP, Prefix & VEX3 Lemmas -/
private theorem decodeNop_encodeNop (len : NopLen) (rest : List UInt8) :
    decodeNop (encodeNop len ++ rest) = some (.nop len, rest) := by cases len <;> rfl

private theorem parsePrefixes_emit (h66 hF3 : Bool) (rex? : Option UInt8)
    (hrex : ∀ r, rex? = some r → r &&& 0xF0 = 0x40) (op : UInt8) (tail rest : List UInt8)
    (hop : op ≠ 0x66 ∧ op ≠ 0xF3 ∧ op &&& 0xF0 ≠ 0x40) :
    parsePrefixes (emitLegacyPrefixes h66 hF3 rex? ++ (op :: tail) ++ rest) =
      (h66, hF3, rex?, op :: (tail ++ rest)) := by
  rcases hop with ⟨h1, h2, h3⟩
  have h3b : ((op &&& 0xF0) == 0x40) = false := beq_false_of_ne h3
  cases rex? with
  | none => cases h66 <;> cases hF3 <;> simp [emitLegacyPrefixes, parsePrefixes, h1, h2, h3b]
  | some r =>
    have hr := hrex r rfl
    have hr66 : r ≠ 0x66 := by intro e; subst e; simp at hr
    have hrF3 : r ≠ 0xF3 := by intro e; subst e; simp at hr
    have hrb : ((r &&& 0xF0) == 0x40) = true := beq_iff_eq.mpr hr
    cases h66 <;> cases hF3 <;> simp [emitLegacyPrefixes, parsePrefixes, hr66, hrF3, hrb]

private theorem vex3_extract (rBit xBit bBit : Bool) (mmmmm : BitVec 5) (wBit : Bool)
    (vvvv : BitVec 4) (pp : BitVec 2) (tail rest : List UInt8) :
    match encodeVex3 rBit xBit bBit mmmmm wBit vvvv pp ++ tail ++ rest with
    | 0xC4 :: b1Byte :: b2Byte :: _rest' =>
      let b1 := BitVec.ofNat 8 b1Byte.toNat; let b2 := BitVec.ofNat 8 b2Byte.toNat
      (!b1.getLsbD 7) = rBit ∧ (!b1.getLsbD 6) = xBit ∧ (!b1.getLsbD 5) = bBit ∧
      b1.extractLsb' 0 5 = mmmmm ∧ b2.getLsbD 7 = wBit ∧
      ~~~(b2.extractLsb' 3 4) = vvvv ∧ b2.getLsbD 2 = false ∧ b2.extractLsb' 0 2 = pp
    | _ => False := by
  dsimp only [encodeVex3]
  simp only [List.cons_append, List.nil_append, toNat_u8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases rBit <;> (simp only [BitVec.getLsbD_append]; simp)
  · cases xBit <;> (simp only [BitVec.getLsbD_append]; simp)
  · cases bBit <;> (simp only [BitVec.getLsbD_append]; simp)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
  · cases wBit <;> (simp only [BitVec.getLsbD_append]; simp)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬ (3 + i < 2) := by omega
    have h2 : ¬ (3 + i - 2 < 1) := by omega
    have h4 : 3 + i - 2 - 1 = i := by omega
    simp [hi, h1, h2, h4]
  · simp only [BitVec.getLsbD_append]; simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]

/-! ## 5. Family Roundtrip Theorems -/

private theorem decodeLegacy_of_body (i : ResolvedInstr) (rest : List UInt8)
    (hop : match encodeLegacyBody i with
      | op :: _ => op ≠ 0x66 ∧ op ≠ 0xF3 ∧ op &&& 0xF0 ≠ 0x40
      | [] => False)
    (hrex : ∀ r, expectedRex? i = some r → r &&& 0xF0 = 0x40)
    (hbody : decodeLegacyBody (has66 i) (hasF3 i)
        (match expectedRex? i with | some v => (v &&& 8) != 0 | none => false)
        (match expectedRex? i with | some v => (v &&& 4) != 0 | none => false)
        (match expectedRex? i with | some v => (v &&& 2) != 0 | none => false)
        (match expectedRex? i with | some v => (v &&& 1) != 0 | none => false)
        (encodeLegacyBody i ++ rest) = some (i, rest))
    (hnotnop : decodeNop (emitLegacyPrefixes (has66 i) (hasF3 i) (expectedRex? i) ++
        encodeLegacyBody i ++ rest) = none)
    (hnotvex : match emitLegacyPrefixes (has66 i) (hasF3 i) (expectedRex? i) ++
        encodeLegacyBody i ++ rest with | 0xC4 :: _ => False | _ => True) :
    decode (emitLegacyPrefixes (has66 i) (hasF3 i) (expectedRex? i) ++
        encodeLegacyBody i ++ rest) = some (i, rest) := by
  cases hbd : encodeLegacyBody i with
  | nil => simp [hbd] at hop
  | cons op tail =>
    rw [hbd] at hop
    have hp := parsePrefixes_emit (has66 i) (hasF3 i) (expectedRex? i) hrex op tail rest hop
    simp only [decode]
    rw [← hbd, hnotnop]
    dsimp only
    split
    · next heq => rw [heq] at hnotvex; exact False.elim hnotvex
    · rw [hbd, hp]
      dsimp only
      rw [← List.cons_append, ← hbd]
      erw [hbody]
      simp

private theorem rex40_ne (r : UInt8) (hr : r &&& 0xF0 = 0x40) :
    r ≠ 0x0F ∧ r ≠ 0x2E ∧ r ≠ 0x66 ∧ r ≠ 0x90 ∧ r ≠ 0xC4 ∧ r ≠ 0xF3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp at hr

private theorem emitLegacyPrefixes_nonNop_nonVex_single (h66 hF3 : Bool)
    (rex? : Option UInt8) (hrex : ∀ r, rex? = some r → r &&& 0xF0 = 0x40)
    (op : UInt8)
    (hop : op ≠ 0x0F ∧ op ≠ 0x2E ∧ op ≠ 0x66 ∧ op ≠ 0x90 ∧ op ≠ 0xC4 ∧ op ≠ 0xF3)
    (tail rest : List UInt8) :
    decodeNop (emitLegacyPrefixes h66 hF3 rex? ++ op :: tail ++ rest) = none ∧
    (match emitLegacyPrefixes h66 hF3 rex? ++ op :: tail ++ rest with
      | 0xC4 :: _ => False | _ => True) := by
  rcases hop with ⟨h0f, h2e, h66', h90, hc4, hf3⟩
  cases rex? with
  | none =>
    cases h66 <;> cases hF3 <;>
      simp [emitLegacyPrefixes, decodeNop, h0f, h2e, h66', h90, hc4]
  | some r =>
    have hr := rex40_ne r (hrex r rfl)
    cases h66 <;> cases hF3 <;>
      simp [emitLegacyPrefixes, decodeNop, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
        hr.2.2.2.2.1]

private theorem emitLegacyPrefixes_nonNop_nonVex_0F (h66 hF3 : Bool)
    (rex? : Option UInt8) (hrex : ∀ r, rex? = some r → r &&& 0xF0 = 0x40)
    (op2 : UInt8) (hop2 : op2 ≠ 0x1F) (tail rest : List UInt8) :
    decodeNop (emitLegacyPrefixes h66 hF3 rex? ++ (0x0F :: op2 :: tail) ++ rest) = none ∧
    (match emitLegacyPrefixes h66 hF3 rex? ++ (0x0F :: op2 :: tail) ++ rest with
      | 0xC4 :: _ => False | _ => True) := by
  cases rex? with
  | none =>
    cases h66 <;> cases hF3 <;>
      simp [emitLegacyPrefixes, decodeNop, hop2]
  | some r =>
    have hr := rex40_ne r (hrex r rfl)
    cases h66 <;> cases hF3 <;>
      simp [emitLegacyPrefixes, decodeNop, hop2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
        hr.2.2.2.2.1]

private theorem decodeLegacy_of_rex_single (i : ResolvedInstr) (rest : List UInt8)
    (w r x b n8 : Bool) (hrexeq : expectedRex? i = rexByte? w r x b n8)
    (hleg : encodeResolved i =
      emitLegacyPrefixes (has66 i) (hasF3 i) (expectedRex? i) ++ encodeLegacyBody i)
    (hop : match encodeLegacyBody i with
      | op :: _ =>
        op ≠ 0x0F ∧ op ≠ 0x2E ∧ op ≠ 0x66 ∧ op ≠ 0x90 ∧ op ≠ 0xC4 ∧ op ≠ 0xF3 ∧
        op &&& 0xF0 ≠ 0x40
      | [] => False)
    (hbody : decodeLegacyBody (has66 i) (hasF3 i) w r x b (encodeLegacyBody i ++ rest) =
      some (i, rest)) :
    decode (encodeResolved i ++ rest) = some (i, rest) := by
  rw [hleg]
  cases hbd : encodeLegacyBody i with
  | nil => simp [hbd] at hop
  | cons op tail =>
    rw [hbd] at hop
    have hrex : ∀ v, expectedRex? i = some v → v &&& 0xF0 = 0x40 := by
      intro v hv; rw [hrexeq] at hv; exact rexByte?_hiNibble w r x b n8 v hv
    have hnv := emitLegacyPrefixes_nonNop_nonVex_single (has66 i) (hasF3 i)
      (expectedRex? i) hrex op
      ⟨hop.1, hop.2.1, hop.2.2.1, hop.2.2.2.1, hop.2.2.2.2.1, hop.2.2.2.2.2.1⟩ tail rest
    rw [← hbd] at hnv ⊢
    have hrb := rexBits_rexByte? w r x b n8
    rw [← hrexeq] at hrb
    refine decodeLegacy_of_body i rest ?_ hrex ?_ hnv.1 hnv.2
    · rw [hbd]; exact ⟨hop.2.2.1, hop.2.2.2.2.2.1, hop.2.2.2.2.2.2⟩
    · dsimp only at hrb
      rw [hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2]
      exact hbody

private def legacyHeadB (op : UInt8) : Bool :=
  op != 0x0F && op != 0x2E && op != 0x66 && op != 0x90 &&
    op != 0xC4 && op != 0xF3 && ((op &&& 0xF0) != 0x40)

private theorem legacyHeadB_sound (op : UInt8) (h : legacyHeadB op = true) :
    op ≠ 0x0F ∧ op ≠ 0x2E ∧ op ≠ 0x66 ∧ op ≠ 0x90 ∧ op ≠ 0xC4 ∧ op ≠ 0xF3 ∧
      op &&& 0xF0 ≠ 0x40 := by
  simp only [legacyHeadB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem decodeLegacy_of_rex_0F (i : ResolvedInstr) (rest : List UInt8)
    (w r x b n8 : Bool) (hrexeq : expectedRex? i = rexByte? w r x b n8)
    (hleg : encodeResolved i =
      emitLegacyPrefixes (has66 i) (hasF3 i) (expectedRex? i) ++ encodeLegacyBody i)
    (hop : match encodeLegacyBody i with
      | 0x0F :: op2 :: _ => op2 ≠ 0x1F
      | _ => False)
    (hbody : decodeLegacyBody (has66 i) (hasF3 i) w r x b (encodeLegacyBody i ++ rest) =
      some (i, rest)) :
    decode (encodeResolved i ++ rest) = some (i, rest) := by
  rw [hleg]
  cases hbd : encodeLegacyBody i with
  | nil => simp [hbd] at hop
  | cons op1 tail1 =>
    cases tail1 with
    | nil => simp [hbd] at hop
    | cons op2 tail =>
      rw [hbd] at hop
      by_cases h0f : op1 = 0x0F
      · subst h0f
        have hrex : ∀ v, expectedRex? i = some v → v &&& 0xF0 = 0x40 := by
          intro v hv; rw [hrexeq] at hv; exact rexByte?_hiNibble w r x b n8 v hv
        have hnv := emitLegacyPrefixes_nonNop_nonVex_0F (has66 i) (hasF3 i)
          (expectedRex? i) hrex op2 hop tail rest
        rw [← hbd] at hnv ⊢
        have hrb := rexBits_rexByte? w r x b n8
        rw [← hrexeq] at hrb
        refine decodeLegacy_of_body i rest ?_ hrex ?_ hnv.1 hnv.2
        · rw [hbd]; exact ⟨by decide, by decide, by decide⟩
        · dsimp only at hrb
          rw [hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2]
          exact hbody
      · exfalso
        split at hop
        · next h1 => cases h1; exact h0f rfl
        · exact hop

private theorem aluOp_props (k : AluKind) (sub : Nat) (hsub : sub ≤ 5) :
    let op := UInt8.ofNat ((encAluKind k).toNat * 8 + sub)
    op ≤ 0x3D ∧ op.toNat &&& 7 = sub ∧ BitVec.ofNat 3 (op.toNat >>> 3) = encAluKind k ∧
      legacyHeadB op = true := by
  cases k <;>
    (have hs : sub = 0 ∨ sub = 1 ∨ sub = 2 ∨ sub = 3 ∨ sub = 4 ∨ sub = 5 := by omega
     rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem condOp_ne_1F (base : Nat) (h : base = 0x40 ∨ base = 0x80 ∨ base = 0x90)
    (cc : CondCode) : UInt8.ofNat (base + (encCond cc).toNat) ≠ 0x1F := by
  rcases h with rfl | rfl | rfl <;> cases cc <;> decide

private theorem cond70_head_ok (cc : CondCode) :
    legacyHeadB (UInt8.ofNat (0x70 + (encCond cc).toNat)) = true := by cases cc <;> decide

private theorem movImm_head_ok (r : Reg64) :
    legacyHeadB (UInt8.ofNat (0xB0 + (regLo3 r).toNat)) = true ∧
    legacyHeadB (UInt8.ofNat (0xB8 + (regLo3 r).toNat)) = true := by cases r <;> decide

private theorem pushPop_head_ok (r : Reg64) :
    legacyHeadB (UInt8.ofNat (0x50 + (regLo3 r).toNat)) = true ∧
    legacyHeadB (UInt8.ofNat (0x58 + (regLo3 r).toNat)) = true := by cases r <;> decide

private theorem decodeLegacy_50_step (h66 hF3 rexW rexR rexX rexB : Bool) (r0 : Reg64)
    (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB
        (UInt8.ofNat (0x50 + (regLo3 r0).toNat) :: r) =
      some (.push (regOfBit3 rexB (regLo3 r0)), r) := by cases r0 <;> rfl

private theorem decodeLegacy_58_step (h66 hF3 rexW rexR rexX rexB : Bool) (r0 : Reg64)
    (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB
        (UInt8.ofNat (0x58 + (regLo3 r0).toNat) :: r) =
      some (.pop (regOfBit3 rexB (regLo3 r0)), r) := by cases r0 <;> rfl

private theorem beq_rm_rax_false (dst : ResolvedRm) (h : dst ≠ .reg .rax) :
    (dst == .reg .rax) = false := by
  cases dst with
  | reg r => cases r <;> first | exact absurd rfl h | rfl
  | mem _ => rfl

private theorem width_beq (a b : Width) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl
private theorem width_bne (a b : Width) : (a != b) = decide (a ≠ b) := by
  cases a <;> cases b <;> rfl

private theorem decodeLegacy_0F_step (h66 hF3 rexW rexR rexX rexB : Bool) (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB (0x0F :: r) =
      decodeTwoByte h66 hF3 rexW rexR rexX rexB r := rfl

private theorem beq_width_false (a b : Width) (h : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

private theorem decodeLegacy_alu_step (h66 hF3 rexW rexR rexX rexB : Bool) (op : UInt8)
    (rest : List UInt8) (h0f : op ≠ 0x0F) (hle : op ≤ 0x3D) (hand : (op.toNat &&& 7) ≤ 5) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB (op :: rest) =
      decodeAluOp (if h66 then .W16 else if rexW then .W64 else .W32) rexR rexX rexB op rest := by
  rw [decodeLegacyBody]
  simp [beq_false_of_ne h0f, hle, hand]

private theorem decodeLegacy_jcc8_step (h66 hF3 rexW rexR rexX rexB : Bool)
    (cc : CondCode) (rest : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB
        (UInt8.ofNat (0x70 + (encCond cc).toNat) :: rest) =
      (do let (d8, r2) ← readU8 rest; pure (.jcc8 cc d8, r2)) := by cases cc <;> rfl

private theorem decodeTwoByte_jcc32_step (h66 hF3 rexW rexR rexX rexB : Bool)
    (cc : CondCode) (rest : List UInt8) :
    decodeTwoByte h66 hF3 rexW rexR rexX rexB
        (UInt8.ofNat (0x80 + (encCond cc).toNat) :: rest) =
      (do let (d32, r2) ← readU32LE rest; pure (.jcc32 cc d32, r2)) := by cases cc <;> rfl

private theorem decodeAluOp_0 (w : Width) (rexR rexX rexB : Bool) (k : AluKind)
    (rest : List UInt8) :
    decodeAluOp w rexR rexX rexB (UInt8.ofNat ((encAluKind k).toNat * 8)) rest =
      (do let (reg3, dst, r2) ← decodeRm rexX rexB rest
          pure (.alu k .W8 dst (.reg (regOfBit3 rexR reg3)), r2)) := by cases k <;> rfl

private theorem decodeAluOp_1 (w : Width) (rexR rexX rexB : Bool) (k : AluKind)
    (rest : List UInt8) :
    decodeAluOp w rexR rexX rexB (UInt8.ofNat ((encAluKind k).toNat * 8 + 1)) rest =
      (do let (reg3, dst, r2) ← decodeRm rexX rexB rest
          pure (.alu k w dst (.reg (regOfBit3 rexR reg3)), r2)) := by cases k <;> rfl

private theorem decodeAluOp_2 (w : Width) (rexR rexX rexB : Bool) (k : AluKind)
    (rest : List UInt8) :
    decodeAluOp w rexR rexX rexB (UInt8.ofNat ((encAluKind k).toNat * 8 + 2)) rest =
      (do let (reg3, a, r2) ← decodeMemAddr rexX rexB rest
          pure (.alu k .W8 (.reg (regOfBit3 rexR reg3)) (.mem a), r2)) := by cases k <;> rfl

private theorem decodeAluOp_3 (w : Width) (rexR rexX rexB : Bool) (k : AluKind)
    (rest : List UInt8) :
    decodeAluOp w rexR rexX rexB (UInt8.ofNat ((encAluKind k).toNat * 8 + 3)) rest =
      (do let (reg3, a, r2) ← decodeMemAddr rexX rexB rest
          pure (.alu k w (.reg (regOfBit3 rexR reg3)) (.mem a), r2)) := by cases k <;> rfl

private theorem decodeAluOp_4 (w : Width) (rexR rexX rexB : Bool) (k : AluKind)
    (rest : List UInt8) :
    decodeAluOp w rexR rexX rexB (UInt8.ofNat ((encAluKind k).toNat * 8 + 4)) rest =
      (do let (b, r2) ← readU8 rest
          pure (.alu k .W8 (.reg .rax) (.imm (b.zeroExtend 32)), r2)) := by cases k <;> rfl

private theorem decodeAluOp_5 (w : Width) (rexR rexX rexB : Bool) (k : AluKind)
    (rest : List UInt8) :
    decodeAluOp w rexR rexX rexB (UInt8.ofNat ((encAluKind k).toNat * 8 + 5)) rest =
      (do let (v, r2) ← readImmWidth w rest
          if fitsImm8 w v then none else pure (.alu k w (.reg .rax) (.imm v), r2)) := by
  cases k <;> rfl

private theorem expectedRex?_alu_imm (k : AluKind) (w : Width) (dst : ResolvedRm) (v : BitVec 32) :
    expectedRex? (.alu k w dst (.imm v)) =
      (if w == .W8 && dst == .reg .rax then none
       else if w != .W8 && !fitsImm8 w v && dst == .reg .rax then
         rexByte? (w == .W64) false false false false
       else rexByte? (w == .W64) false (rmRexXB dst).1 (rmRexXB dst).2 (rmNeed8 w dst)) := rfl

private theorem decodeLegacy_alu_80 (x b : Bool) (r2 : List UInt8) :
    decodeLegacyBody false false false false x b (0x80 :: r2) =
      (do let (reg3, dst', r3) ← decodeRm x b r2
          if dst' == .reg .rax then none
          else do let (b8, r4) ← readU8 r3
                  pure (.alu (decAluKind reg3) .W8 dst' (.imm (b8.zeroExtend 32)), r4)) := rfl

private theorem decodeLegacy_alu_83 (h66f w64f x b : Bool) (r2 : List UInt8) :
    decodeLegacyBody h66f false w64f false x b (0x83 :: r2) =
      (do let (reg3, dst', r3) ← decodeRm x b r2
          let w' := if h66f then .W16 else if w64f then .W64 else .W32
          let (v', r4) ← readImm8SignExt w' r3
          pure (.alu (decAluKind reg3) w' dst' (.imm v'), r4)) := rfl

private theorem decodeLegacy_alu_81 (h66f w64f x b : Bool) (r2 : List UInt8) :
    decodeLegacyBody h66f false w64f false x b (0x81 :: r2) =
      (do let (reg3, dst', r3) ← decodeRm x b r2
          let w' := if h66f then .W16 else if w64f then .W64 else .W32
          let (v', r4) ← readImmWidth w' r3
          if fitsImm8 w' v' || dst' == .reg .rax then none
          else pure (.alu (decAluKind reg3) w' dst' (.imm v'), r4)) := rfl

private theorem decodeWidth_eq (w : Width) (hw : w ≠ .W8) :
    (if w == .W16 then Width.W16 else if w == .W64 then .W64 else .W32) = w := by
  cases w <;> first | exact absurd rfl hw | rfl

private theorem rmNeed8_ne (w : Width) (hw : w ≠ .W8) (rm : ResolvedRm) :
    rmNeed8 w rm = false := by cases w <;> cases rm <;> first | exact absurd rfl hw | rfl

private theorem decode_encode_alu_reg (k : AluKind) (w : Width) (dst : ResolvedRm) (r : Reg64)
    (hdst : WfRm dst) (rest : List UInt8) :
    decode (encodeResolved (.alu k w dst (.reg r)) ++ rest) =
      some (.alu k w dst (.reg r), rest) := by
  have hrm := decodeRm_encodeRm dst (regLo3 r) rest hdst
  by_cases hw8 : w = .W8
  · subst hw8; have hp := aluOp_props k 0 (by omega)
    have henc : encodeLegacyBody (.alu k .W8 dst (.reg r)) =
        [UInt8.ofNat ((encAluKind k).toNat * 8 + 0)] ++ encodeRm (regLo3 r) dst := rfl
    refine decodeLegacy_of_rex_single _ rest false (regHi1 r) (rmRexXB dst).1 (rmRexXB dst).2
      (rmNeed8 .W8 dst || isLow8Rex r) rfl rfl (by rw [henc]; exact legacyHeadB_sound _ hp.2.2.2) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, has66, hasF3]
    rw [decodeLegacy_alu_step _ _ _ _ _ _ _ _ (legacyHeadB_sound _ hp.2.2.2).1 hp.1
      (by rw [hp.2.1]; decide)]
    rw [Nat.add_zero, decodeAluOp_0, hrm]; simp [regOfBit3_enc]
  · have hw8B : (w == .W8) = false := beq_width_false w .W8 hw8
    have hp := aluOp_props k 1 (by omega)
    have henc : encodeLegacyBody (.alu k w dst (.reg r)) =
        [UInt8.ofNat ((encAluKind k).toNat * 8 + 1)] ++ encodeRm (regLo3 r) dst := by
      dsimp only [encodeLegacyBody]; simp [hw8B]
    have hrex : expectedRex? (.alu k w dst (.reg r)) =
        rexByte? (w == .W64) (regHi1 r) (rmRexXB dst).1 (rmRexXB dst).2 false := by
      dsimp only [expectedRex?]; rw [rmNeed8_ne w hw8, hw8B]; rfl
    refine decodeLegacy_of_rex_single _ rest (w == .W64) (regHi1 r)
      (rmRexXB dst).1 (rmRexXB dst).2 false hrex rfl
      (by rw [henc]; exact legacyHeadB_sound _ hp.2.2.2) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, hasF3]
    rw [decodeLegacy_alu_step _ _ _ _ _ _ _ _ (legacyHeadB_sound _ hp.2.2.2).1 hp.1
      (by rw [hp.2.1]; decide)]
    rw [decodeAluOp_1, hrm]; dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [show has66 (.alu k w dst (.reg r)) = (w == .W16) from by cases w <;> rfl,
      decodeWidth_eq w hw8]
    simp [regOfBit3_enc]

private theorem decode_encode_alu_mem (k : AluKind) (w : Width) (d : Reg64) (a : ResolvedMemAddr)
    (haWf : WfMemAddr a) (rest : List UInt8) :
    decode (encodeResolved (.alu k w (.reg d) (.mem a)) ++ rest) =
      some (.alu k w (.reg d) (.mem a), rest) := by
  have ha := decodeMemAddr_encodeMemAddr a (regLo3 d) rest haWf
  by_cases hw8 : w = .W8
  · subst hw8; have hp := aluOp_props k 2 (by omega)
    have henc : encodeLegacyBody (.alu k .W8 (.reg d) (.mem a)) =
        [UInt8.ofNat ((encAluKind k).toNat * 8 + 2)] ++ encodeMemAddr (regLo3 d) a := rfl
    refine decodeLegacy_of_rex_single _ rest false (regHi1 d) (addrRexXB a).1 (addrRexXB a).2
      (isLow8Rex d) rfl rfl (by rw [henc]; exact legacyHeadB_sound _ hp.2.2.2) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, has66, hasF3]
    rw [decodeLegacy_alu_step _ _ _ _ _ _ _ _ (legacyHeadB_sound _ hp.2.2.2).1 hp.1
      (by rw [hp.2.1]; decide), decodeAluOp_2, ha]; simp [regOfBit3_enc]
  · have hw8B : (w == .W8) = false := beq_width_false w .W8 hw8
    have hp := aluOp_props k 3 (by omega)
    have henc : encodeLegacyBody (.alu k w (.reg d) (.mem a)) =
        [UInt8.ofNat ((encAluKind k).toNat * 8 + 3)] ++ encodeMemAddr (regLo3 d) a := by
      dsimp only [encodeLegacyBody]; simp [hw8B]
    have hrex : expectedRex? (.alu k w (.reg d) (.mem a)) =
        rexByte? (w == .W64) (regHi1 d) (addrRexXB a).1 (addrRexXB a).2 false := by
      dsimp only [expectedRex?]; rw [hw8B]; rfl
    refine decodeLegacy_of_rex_single _ rest (w == .W64) (regHi1 d)
      (addrRexXB a).1 (addrRexXB a).2 false hrex rfl
      (by rw [henc]; exact legacyHeadB_sound _ hp.2.2.2) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, hasF3]
    rw [decodeLegacy_alu_step _ _ _ _ _ _ _ _ (legacyHeadB_sound _ hp.2.2.2).1 hp.1
      (by rw [hp.2.1]; decide), decodeAluOp_3, ha]
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [show has66 (.alu k w (.reg d) (.mem a)) = (w == .W16) from by cases w <;> rfl,
      decodeWidth_eq w hw8]
    simp [regOfBit3_enc]

private theorem decode_encode_alu_imm8 (k : AluKind) (dst : ResolvedRm) (v : BitVec 32)
    (hdst : WfRm dst) (hv8 : v.toNat < 256) (rest : List UInt8) :
    decode (encodeResolved (.alu k .W8 dst (.imm v)) ++ rest) =
      some (.alu k .W8 dst (.imm v), rest) := by
  by_cases hrax : dst = .reg .rax
  · subst hrax; have hp := aluOp_props k 4 (by omega)
    have henc : encodeLegacyBody (.alu k .W8 (.reg .rax) (.imm v)) =
        [UInt8.ofNat ((encAluKind k).toNat * 8 + 4), u8 (v.truncate 8)] := rfl
    refine decodeLegacy_of_rex_single _ rest false false false false false rfl rfl
      (by rw [henc]; exact legacyHeadB_sound _ hp.2.2.2) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, has66, hasF3]
    rw [decodeLegacy_alu_step _ _ _ _ _ _ _ _ (legacyHeadB_sound _ hp.2.2.2).1 hp.1
      (by rw [hp.2.1]; decide), decodeAluOp_4, readU8_u8]; simp [u8_zeroExtend_truncate_8 v hv8]
  · have hraxB : (dst == .reg .rax) = false := beq_rm_rax_false dst hrax
    have hrexeq : expectedRex? (.alu k .W8 dst (.imm v)) =
        rexByte? false false (rmRexXB dst).1 (rmRexXB dst).2 (rmNeed8 .W8 dst) := by
      rw [expectedRex?_alu_imm]; simp [width_beq, width_bne, hraxB]
    have henc : encodeLegacyBody (.alu k .W8 dst (.imm v)) =
        [0x80] ++ encodeRm (encAluKind k) dst ++ [u8 (v.truncate 8)] := by
      dsimp only [encodeLegacyBody]; simp [width_beq, hraxB]
    refine decodeLegacy_of_rex_single _ rest false false (rmRexXB dst).1 (rmRexXB dst).2
      (rmNeed8 .W8 dst) hrexeq rfl (by rw [henc]; exact legacyHeadB_sound _ rfl) ?_
    have hrm := decodeRm_encodeRm dst (encAluKind k) (u8 (v.truncate 8) :: rest) hdst
    rw [henc]; simp only [has66, hasF3, List.cons_append, List.nil_append, List.append_assoc]
    rw [decodeLegacy_alu_80, hrm]
    simp [hraxB, decAluKind_enc, readU8_u8, u8_zeroExtend_truncate_8 v hv8]

private theorem decode_encode_alu_imm_wide (k : AluKind) (w : Width) (dst : ResolvedRm)
    (v : BitVec 32) (hw8 : w ≠ .W8) (hdst : WfRm dst) (hv16 : w = .W16 → v.toNat < 65536)
    (rest : List UInt8) :
    decode (encodeResolved (.alu k w dst (.imm v)) ++ rest) =
      some (.alu k w dst (.imm v), rest) := by
  have hw8B : (w == .W8) = false := beq_width_false w .W8 hw8
  have hw8Ne : (w != .W8) = true := by cases w <;> first | exact absurd rfl hw8 | rfl
  by_cases hfit : fitsImm8 w v = true
  · have hrexeq : expectedRex? (.alu k w dst (.imm v)) =
        rexByte? (w == .W64) false (rmRexXB dst).1 (rmRexXB dst).2 (rmNeed8 w dst) := by
      rw [expectedRex?_alu_imm]; simp [hw8B, hw8Ne, hfit]
    have henc : encodeLegacyBody (.alu k w dst (.imm v)) =
        [0x83] ++ encodeRm (encAluKind k) dst ++ [u8 (v.truncate 8)] := by
      dsimp only [encodeLegacyBody]; simp [hw8B, hfit]
    refine decodeLegacy_of_rex_single _ rest (w == .W64) false (rmRexXB dst).1 (rmRexXB dst).2
      (rmNeed8 w dst) hrexeq rfl (by rw [henc]; exact legacyHeadB_sound _ rfl) ?_
    have hrm := decodeRm_encodeRm dst (encAluKind k) (u8 (v.truncate 8) :: rest) hdst
    have himm := readImm8SignExt_u8 w v rest hw8 hv16 hfit
    rw [henc]; simp only [List.cons_append, List.nil_append, List.append_assoc, hasF3]
    rw [decodeLegacy_alu_83, hrm]; dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [show has66 (.alu k w dst (.imm v)) = (w == .W16) from by cases w <;> rfl,
      decodeWidth_eq w hw8, decAluKind_enc, himm]
  · have hfitB : fitsImm8 w v = false := Bool.eq_false_iff.mpr hfit
    by_cases hrax : dst = .reg .rax
    · subst hrax; have hp := aluOp_props k 5 (by omega)
      have hraxT : (ResolvedRm.reg .rax == ResolvedRm.reg .rax) = true := rfl
      have henc : encodeLegacyBody (.alu k w (.reg .rax) (.imm v)) =
          [UInt8.ofNat ((encAluKind k).toNat * 8 + 5)] ++ emitImmWidth w v := by
        dsimp only [encodeLegacyBody]; simp [hw8B, hfitB, hraxT]
      have hrexeq : expectedRex? (.alu k w (.reg .rax) (.imm v)) =
          rexByte? (w == .W64) false false false false := by
        rw [expectedRex?_alu_imm]; simp [hw8B, hw8Ne, hfitB, hraxT]
      refine decodeLegacy_of_rex_single _ rest (w == .W64) false false false false hrexeq rfl
        (by rw [henc]; exact legacyHeadB_sound _ hp.2.2.2) ?_
      have himm := readImmWidth_emitImmWidth w v rest ⟨fun h => absurd h hw8, hv16⟩
      rw [henc]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [decodeLegacy_alu_step _ _ _ _ _ _ _ _ (legacyHeadB_sound _ hp.2.2.2).1 hp.1
        (by rw [hp.2.1]; decide), decodeAluOp_5]; dsimp only [Bind.bind, Option.bind, Pure.pure]
      rw [show has66 (.alu k w (.reg .rax) (.imm v)) = (w == .W16) from by cases w <;> rfl,
        decodeWidth_eq w hw8, himm]; simp [hfitB]
    · have hraxB : (dst == .reg .rax) = false := beq_rm_rax_false dst hrax
      have hrexeq : expectedRex? (.alu k w dst (.imm v)) =
          rexByte? (w == .W64) false (rmRexXB dst).1 (rmRexXB dst).2 (rmNeed8 w dst) := by
        rw [expectedRex?_alu_imm]; simp [hw8B, hw8Ne, hfitB, hraxB]
      have henc : encodeLegacyBody (.alu k w dst (.imm v)) =
          [0x81] ++ encodeRm (encAluKind k) dst ++ emitImmWidth w v := by
        dsimp only [encodeLegacyBody]; simp [hw8B, hfitB, hraxB]
      refine decodeLegacy_of_rex_single _ rest (w == .W64) false (rmRexXB dst).1 (rmRexXB dst).2
        (rmNeed8 w dst) hrexeq rfl (by rw [henc]; exact legacyHeadB_sound _ rfl) ?_
      have hrm := decodeRm_encodeRm dst (encAluKind k) (emitImmWidth w v ++ rest) hdst
      have himm := readImmWidth_emitImmWidth w v rest ⟨fun h => absurd h hw8, hv16⟩
      rw [henc]; simp only [List.cons_append, List.nil_append, List.append_assoc, hasF3]
      rw [decodeLegacy_alu_81, hrm]; dsimp only [Bind.bind, Option.bind, Pure.pure]
      rw [show has66 (.alu k w dst (.imm v)) = (w == .W16) from by cases w <;> rfl,
        decodeWidth_eq w hw8, decAluKind_enc, himm]; simp [hfitB, hraxB]

private theorem decode_encode_alu (k : AluKind) (w : Width) (dst : ResolvedRm)
    (src : ResolvedOperand) (hwf : WfM0 (.alu k w dst src)) (rest : List UInt8) :
    decode (encodeResolved (.alu k w dst src) ++ rest) = some (.alu k w dst src, rest) := by
  rcases hwf with ⟨hdst, hsrc, hnm⟩
  cases src with
  | reg r => exact decode_encode_alu_reg k w dst r hdst rest
  | mem a =>
    cases dst with
    | mem _ => simp [ResolvedRm.isMem, ResolvedOperand.isMem] at hnm
    | reg d => exact decode_encode_alu_mem k w d a hsrc rest
  | imm v =>
    rcases hsrc with ⟨hv8, hv16⟩
    by_cases hw8 : w = .W8
    · subst hw8; exact decode_encode_alu_imm8 k dst v hdst (hv8 rfl) rest
    · exact decode_encode_alu_imm_wide k w dst v hw8 hdst hv16 rest

private theorem decodeLegacy_FF_step (h66 hF3 rexW rexR rexX rexB : Bool) (r2 : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB (0xFF :: r2) =
      (do let (reg3, dst, r3) ← decodeRm rexX rexB r2
          let w := if h66 then .W16 else if rexW then .W64 else .W32
          if reg3 == 0#3 || reg3 == 1#3 then do
            let ik ← decIncDecKind? reg3
            pure (.incDec ik w dst, r3)
          else if reg3 == 2#3 then pure (.callInd dst, r3)
          else if reg3 == 4#3 then pure (.jmpInd dst, r3)
          else none) := by
  rw [decodeLegacyBody]
  repeat (first | rw [ite_eq_right (fun h => absurd h (by decide))] |
    rw [ite_eq_left (by decide)])
  simp only [show ((0xFF : UInt8) == 0xFE) = false from rfl, Bool.false_eq_true, ↓reduceIte]

private theorem decodeVex3_step (rBit xBit bBit : Bool) (mmmmm : BitVec 5) (wBit : Bool)
    (vvvv : BitVec 4) (pp : BitVec 2) (op : UInt8) (tail rest : List UInt8) :
    decode (encodeVex3 rBit xBit bBit mmmmm wBit vvvv pp ++ op :: (tail ++ rest)) =
      (let w : Width := if wBit then .W64 else .W32
       match mmmmm.toNat, op with
       | 2, 0xF7 =>
         let k? : Option Bmi2ShiftKind := match pp.toNat with
           | 1 => some .shlx | 2 => some .sarx | 3 => some .shrx | _ => none
         do let k ← k?
            let (reg3, src1, rest1) ← decodeRm xBit bBit (tail ++ rest)
            if rmRexXB src1 != (xBit, bBit) then none
            else pure (.bmi2Shift k w (regOfBit3 rBit reg3) src1 (decReg64 vvvv), rest1)
       | 2, 0xF6 =>
         if pp != 3#2 then none
         else do
           let (reg3, src, rest1) ← decodeRm xBit bBit (tail ++ rest)
           if rmRexXB src != (xBit, bBit) then none
           else pure (.mulx w (regOfBit3 rBit reg3) (decReg64 vvvv) src, rest1)
       | 3, 0xF0 =>
         if pp != 3#2 || vvvv != 0#4 then none
         else do
           let (reg3, src, rest1) ← decodeRm xBit bBit (tail ++ rest)
           if rmRexXB src != (xBit, bBit) then none
           else do let (imm, rest2) ← readU8 rest1
                   pure (.rorx w (regOfBit3 rBit reg3) src imm, rest2)
       | _, _ => none) := by
  have hv := vex3_extract rBit xBit bBit mmmmm wBit vvvv pp (op :: tail) rest
  dsimp only [encodeVex3] at hv ⊢
  simp only [List.cons_append, List.nil_append] at hv ⊢
  rcases hv with ⟨hr, hx, hb, hm, hw, hvvv, hl, hpp⟩
  simp only [decode]
  have hnop : decodeNop (0xC4 ::
      u8 ((((if rBit then 0#1 else 1#1) ++ (if xBit then 0#1 else 1#1)) ++
        (if bBit then 0#1 else 1#1)) ++ mmmmm) ::
      u8 ((((if wBit then 1#1 else 0#1) ++ ~~~vvvv) ++ 0#1) ++ pp) :: op :: (tail ++ rest)) =
      none := rfl
  rw [hnop]; simp only [decodeVex3]; rw [hr, hx, hb, hm, hw, hvvv, hl, hpp]
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true)]; rfl

private theorem decode_encode_ctrl_vex_nop (i : ResolvedInstr) (hwf : WfM0 i) (rest : List UInt8)
    (hi : match i with
      | .bmi2Shift .. | .rorx .. | .mulx ..
      | .jcc8 .. | .jcc32 .. | .jmp8 .. | .jmp32 .. | .jmpInd ..
      | .call32 .. | .callInd .. | .push .. | .pop .. | .ret | .nop .. => True
      | _ => False) :
    decode (encodeResolved i ++ rest) = some (i, rest) := by
  cases i with
  | nop len => simp only [encodeResolved, decode, decodeNop_encodeNop len rest]
  | push r =>
    have henc : encodeLegacyBody (.push r) = [UInt8.ofNat (0x50 + (regLo3 r).toNat)] := rfl
    refine decodeLegacy_of_rex_single _ rest false false false (regHi1 r) false rfl rfl
      (by rw [henc]; exact legacyHeadB_sound _ (pushPop_head_ok r).1) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, has66, hasF3]
    rw [decodeLegacy_50_step, regOfBit3_enc]
  | pop r =>
    have henc : encodeLegacyBody (.pop r) = [UInt8.ofNat (0x58 + (regLo3 r).toNat)] := rfl
    refine decodeLegacy_of_rex_single _ rest false false false (regHi1 r) false rfl rfl
      (by rw [henc]; exact legacyHeadB_sound _ (pushPop_head_ok r).2) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, has66, hasF3]
    rw [decodeLegacy_58_step, regOfBit3_enc]
  | ret =>
    refine decodeLegacy_of_rex_single _ rest false false false false false rfl rfl
      (legacyHeadB_sound _ rfl) rfl
  | jmp8 rel =>
    refine decodeLegacy_of_rex_single _ rest false false false false false rfl rfl
      (legacyHeadB_sound _ rfl) ?_
    dsimp only [encodeLegacyBody]; simp only [has66, hasF3, List.cons_append, List.nil_append]
    rw [show decodeLegacyBody false false false false false false (0xEB :: u8 rel :: rest) =
      (do let (d8, r2) ← readU8 (u8 rel :: rest); pure (.jmp8 d8, r2)) from rfl, readU8_u8]; rfl
  | jmp32 rel =>
    refine decodeLegacy_of_rex_single _ rest false false false false false rfl rfl
      (legacyHeadB_sound _ rfl) ?_
    dsimp only [encodeLegacyBody]; simp only [has66, hasF3, List.cons_append, List.nil_append]
    rw [show decodeLegacyBody false false false false false false (0xE9 :: (u32LE rel ++ rest)) =
      (do let (d32, r2) ← readU32LE (u32LE rel ++ rest); pure (.jmp32 d32, r2)) from rfl,
      readU32LE_u32LE]; rfl
  | call32 rel =>
    refine decodeLegacy_of_rex_single _ rest false false false false false rfl rfl
      (legacyHeadB_sound _ rfl) ?_
    dsimp only [encodeLegacyBody]; simp only [has66, hasF3, List.cons_append, List.nil_append]
    rw [show decodeLegacyBody false false false false false false (0xE8 :: (u32LE rel ++ rest)) =
      (do let (d32, r2) ← readU32LE (u32LE rel ++ rest); pure (.call32 d32, r2)) from rfl,
      readU32LE_u32LE]; rfl
  | jcc8 cc rel =>
    refine decodeLegacy_of_rex_single _ rest false false false false false rfl rfl
      (legacyHeadB_sound _ (cond70_head_ok cc)) ?_
    dsimp only [encodeLegacyBody]; simp only [has66, hasF3, List.cons_append]
    rw [decodeLegacy_jcc8_step, readU8_u8]; rfl
  | jcc32 cc rel =>
    refine decodeLegacy_of_rex_0F _ rest false false false false false rfl rfl
      (condOp_ne_1F 0x80 (Or.inr (Or.inl rfl)) cc) ?_
    dsimp only [encodeLegacyBody]; simp only [has66, hasF3, List.cons_append, List.nil_append]
    rw [decodeLegacy_0F_step, decodeTwoByte_jcc32_step, readU32LE_u32LE]; rfl
  | jmpInd target =>
    refine decodeLegacy_of_rex_single _ rest false false (rmRexXB target).1 (rmRexXB target).2
      false rfl rfl (legacyHeadB_sound _ rfl) ?_
    have hrm := decodeRm_encodeRm target 4#3 rest hwf
    dsimp only [encodeLegacyBody]; simp only [has66, hasF3, List.cons_append, List.nil_append]
    rw [decodeLegacy_FF_step, hrm]; rfl
  | callInd target =>
    refine decodeLegacy_of_rex_single _ rest false false (rmRexXB target).1 (rmRexXB target).2
      false rfl rfl (legacyHeadB_sound _ rfl) ?_
    have hrm := decodeRm_encodeRm target 2#3 rest hwf
    dsimp only [encodeLegacyBody]; simp only [has66, hasF3, List.cons_append, List.nil_append]
    rw [decodeLegacy_FF_step, hrm]; rfl
  | bmi2Shift k w dst src1 src2 =>
    rcases hwf with ⟨hw, hsrc1⟩
    have hrm := decodeRm_encodeRm src1 (regLo3 dst) rest hsrc1
    cases k <;> rcases hw with rfl | rfl <;>
      (dsimp only [encodeResolved]; simp only [List.append_assoc, List.cons_append, List.nil_append]
       rw [decodeVex3_step, show (2#5).toNat = 2 from rfl]
       first | rw [show (1#2).toNat = 1 from rfl] | rw [show (2#2).toNat = 2 from rfl]
             | rw [show (3#2).toNat = 3 from rfl]
       dsimp only; rw [hrm]; simp [width_beq, regOfBit3_enc, decReg64_encReg64])
  | rorx w dst src imm =>
    rcases hwf with ⟨hw, hsrc⟩
    have hrm := decodeRm_encodeRm src (regLo3 dst) (u8 imm :: rest) hsrc
    dsimp only [encodeResolved]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeVex3_step, show (3#5).toNat = 3 from rfl]; dsimp only; rw [hrm]
    rcases hw with rfl | rfl <;> simp [width_beq, readU8_u8, regOfBit3_enc]
  | mulx w hi' lo src =>
    rcases hwf with ⟨hw, hsrc⟩
    have hrm := decodeRm_encodeRm src (regLo3 hi') rest hsrc
    dsimp only [encodeResolved]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeVex3_step, show (2#5).toNat = 2 from rfl]; dsimp only; rw [hrm]
    rcases hw with rfl | rfl <;> simp [width_beq, regOfBit3_enc, decReg64_encReg64]
  | _ => exact absurd hi (by simp)

private theorem decodeLegacy_F6_F7_step (h66 hF3 rexW rexR rexX rexB : Bool)
    (op : UInt8) (hop : op = 0xF6 ∨ op = 0xF7) (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB (op :: r) =
      (do let w' := if op == 0xF6 then .W8
            else if h66 then .W16 else if rexW then .W64 else .W32
          let (reg3, dst, r2) ← decodeRm rexX rexB r
          if reg3 == 0#3 then
            if dst == .reg .rax then none
            else do let (v, r3) ← readImmWidth w' r2; pure (.test w' dst (.imm v), r3)
          else do let uk ← decUnaryKind? reg3; pure (.unary uk w' dst, r2)) := by
  rcases hop with rfl | rfl <;>
    (rw [decodeLegacyBody]
     repeat (first | rw [ite_eq_right (fun h => absurd h (by decide))] |
       rw [ite_eq_left (by decide)]))

private theorem decodeLegacy_shift_step (h66 hF3 rexW rexR rexX rexB : Bool) (op : UInt8)
    (hop : op = 0xC0 ∨ op = 0xC1 ∨ op = 0xD0 ∨ op = 0xD1 ∨ op = 0xD2 ∨ op = 0xD3)
    (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB (op :: r) =
      (do let w' := if op == 0xC0 || op == 0xD0 || op == 0xD2 then .W8
            else if h66 then .W16 else if rexW then .W64 else .W32
          let (reg3, dst, r2) ← decodeRm rexX rexB r
          let k ← decShiftKind? reg3
          if op == 0xC0 || op == 0xC1 then do
            let (c, r3) ← readU8 r2
            if c == 1#8 then none else pure (.shift k w' dst (.imm8 c), r3)
          else if op == 0xD0 || op == 0xD1 then pure (.shift k w' dst (.imm8 1#8), r2)
          else pure (.shift k w' dst .cl, r2)) := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [decodeLegacyBody]
     repeat (first | rw [ite_eq_right (fun h => absurd h (by decide))] |
       rw [ite_eq_left (by decide)]))

private theorem decodeTwoByte_double_step (h66 hF3 rexW rexR rexX rexB : Bool)
    (op2 : UInt8) (hop2 : op2 = 0xA4 ∨ op2 = 0xA5 ∨ op2 = 0xAC ∨ op2 = 0xAD)
    (r : List UInt8) :
    decodeTwoByte h66 hF3 rexW rexR rexX rexB (op2 :: r) =
      (do let k : DoubleShiftKind := if op2 == 0xA4 || op2 == 0xA5 then .shld else .shrd
          let w := if h66 then .W16 else if rexW then .W64 else .W32
          let (reg3, dst, r2) ← decodeRm rexX rexB r
          let src := regOfBit3 rexR reg3
          if op2 == 0xA4 || op2 == 0xAC then do
            let (c, r3) ← readU8 r2; pure (.doubleShift k w dst src (.imm8 c), r3)
          else pure (.doubleShift k w dst src .cl, r2)) := by
  rcases hop2 with rfl | rfl | rfl | rfl <;> rfl

private theorem decodeTwoByte_bitcnt_step (h66 rexW rexR rexX rexB : Bool)
    (op2 : UInt8) (hop2 : op2 = 0xB8 ∨ op2 = 0xBC ∨ op2 = 0xBD) (r : List UInt8) :
    decodeTwoByte h66 true rexW rexR rexX rexB (op2 :: r) =
      (do let k : BitcntKind :=
            if op2 == 0xB8 then .popcnt else if op2 == 0xBC then .tzcnt else .lzcnt
          let w := if h66 then .W16 else if rexW then .W64 else .W32
          let (reg3, src, r2) ← decodeRm rexX rexB r
          pure (.bitcnt k w (regOfBit3 rexR reg3) src, r2)) := by
  rcases hop2 with rfl | rfl | rfl <;> rfl

private theorem decodeTwoByte_38_F6_step (h66 hF3 rexW rexR rexX rexB : Bool) (r : List UInt8) :
    decodeTwoByte h66 hF3 rexW rexR rexX rexB (0x38 :: 0xF6 :: r) =
      (do let wCarry := if rexW then .W64 else .W32
          let k ← if h66 && !hF3 then some AdcxKind.adcx
                  else if !h66 && hF3 then some AdcxKind.adox else none
          let (reg3, src, r2) ← decodeRm rexX rexB r
          pure (.adcCarry k wCarry (regOfBit3 rexR reg3) src, r2)) := rfl

private theorem decodeTwoByte_bswap_step (h66 hF3 rexW rexR rexX rexB : Bool) (dst : Reg64)
    (rest : List UInt8) :
    decodeTwoByte h66 hF3 rexW rexR rexX rexB
        (UInt8.ofNat (0xC8 + (regLo3 dst).toNat) :: rest) =
      some (.bswap (if rexW then .W64 else .W32) (regOfBit3 rexB (regLo3 dst)), rest) := by
  cases dst <;> rfl

private theorem unary_ne0 (k : UnaryKind) : (encUnaryKind k == 0#3) = false := by cases k <;> rfl

private theorem incDec_ok (k : IncDecKind) :
    (encIncDecKind k == 0#3 || encIncDecKind k == 1#3) = true := by cases k <;> rfl

private theorem decodeLegacy_FE_step (x b : Bool) (r2 : List UInt8) :
    decodeLegacyBody false false false false x b (0xFE :: r2) =
      (do let (reg3, dst', r3) ← decodeRm x b r2
          let ik ← decIncDecKind? reg3
          pure (.incDec ik .W8 dst', r3)) := by
  rw [decodeLegacyBody]
  repeat (first | rw [ite_eq_right (fun h => absurd h (by decide))] |
    rw [ite_eq_left (by decide)])
  simp only [show ((0xFE : UInt8) == 0xFE) = true from rfl, ↓reduceIte]

private theorem bswap_ne_1F (r : Reg64) : UInt8.ofNat (0xC8 + (regLo3 r).toNat) ≠ 0x1F := by
  cases r <;> decide

private theorem decode_encode_shift (k : ShiftKind) (w : Width) (dst : ResolvedRm)
    (cnt : ResolvedShiftCount) (hwf : WfRm dst) (rest : List UInt8) :
    decode (encodeResolved (.shift k w dst cnt) ++ rest) =
      some (.shift k w dst cnt, rest) := by
  have go : ∀ op tail,
      encodeLegacyBody (.shift k w dst cnt) = [op] ++ encodeRm (encShiftKind k) dst ++ tail →
      legacyHeadB op = true →
      decodeLegacyBody (has66 (.shift k w dst cnt)) false (w == .W64) false
        (rmRexXB dst).1 (rmRexXB dst).2 ([op] ++ encodeRm (encShiftKind k) dst ++ tail ++ rest) =
        some (.shift k w dst cnt, rest) →
      decode (encodeResolved (.shift k w dst cnt) ++ rest) = some (.shift k w dst cnt, rest) := by
    intro op tail henc hhead hbody
    refine decodeLegacy_of_rex_single _ rest (w == .W64) false (rmRexXB dst).1 (rmRexXB dst).2
      (rmNeed8 w dst) rfl rfl (by rw [henc]; exact legacyHeadB_sound _ hhead) ?_
    rw [henc]; simp only [hasF3, List.append_assoc] at hbody ⊢; exact hbody
  have hop_ite : ∀ a b : UInt8,
      (a = 0xC0 ∨ a = 0xC1 ∨ a = 0xD0 ∨ a = 0xD1 ∨ a = 0xD2 ∨ a = 0xD3) →
      (b = 0xC0 ∨ b = 0xC1 ∨ b = 0xD0 ∨ b = 0xD1 ∨ b = 0xD2 ∨ b = 0xD3) →
      (if w == .W8 then a else b) = 0xC0 ∨ (if w == .W8 then a else b) = 0xC1 ∨
      (if w == .W8 then a else b) = 0xD0 ∨ (if w == .W8 then a else b) = 0xD1 ∨
      (if w == .W8 then a else b) = 0xD2 ∨ (if w == .W8 then a else b) = 0xD3 := by
    intro _ _ ha hb
    cases w <;> simp only [width_beq, decide_true, ↓reduceIte] <;> first | exact ha | exact hb
  cases cnt with
  | cl =>
    refine go (if w == .W8 then 0xD2 else 0xD3) []
      (by dsimp only [encodeLegacyBody]; simp only [List.append_nil]) (by cases w <;> rfl) ?_
    have hrm := decodeRm_encodeRm dst (encShiftKind k) rest hwf
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [decodeLegacy_shift_step _ _ _ _ _ _ _ (hop_ite 0xD2 0xD3 (by decide) (by decide)), hrm]
    dsimp only [Bind.bind, Option.bind]; rw [decShiftKind?_enc]; cases w <;> simp [has66, width_beq]
  | imm8 c =>
    by_cases hc1 : c = 1#8
    · subst hc1
      refine go (if w == .W8 then 0xD0 else 0xD1) []
        (by dsimp only [encodeLegacyBody]
            rw [show (1#8 == 1#8) = true from rfl, ite_eq_left rfl, List.append_nil])
        (by cases w <;> rfl) ?_
      have hrm := decodeRm_encodeRm dst (encShiftKind k) rest hwf
      simp only [List.cons_append, List.nil_append, List.append_nil]
      rw [decodeLegacy_shift_step _ _ _ _ _ _ _ (hop_ite 0xD0 0xD1 (by decide) (by decide)), hrm]
      dsimp only [Bind.bind, Option.bind]; rw [decShiftKind?_enc]
      cases w <;> simp [has66, width_beq]
    · have hc1B : (c == 1#8) = false := beq_false_of_ne hc1
      refine go (if w == .W8 then 0xC0 else 0xC1) [u8 c]
        (by dsimp only [encodeLegacyBody]; cases w <;> simp [hc1B]) (by cases w <;> rfl) ?_
      have hrm := decodeRm_encodeRm dst (encShiftKind k) (u8 c :: rest) hwf
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [decodeLegacy_shift_step _ _ _ _ _ _ _ (hop_ite 0xC0 0xC1 (by decide) (by decide)), hrm]
      dsimp only [Bind.bind, Option.bind]; rw [decShiftKind?_enc]
      have h1 : ((if w == .W8 then (0xC0 : UInt8) else 0xC1) == 0xC0 ||
          (if w == .W8 then (0xC0 : UInt8) else 0xC1) == 0xC1) = true := by cases w <;> decide
      rw [h1]; dsimp only [Bind.bind, Option.bind, Pure.pure]
      rw [ite_eq_left rfl, readU8_u8]; dsimp only [Bind.bind, Option.bind, Pure.pure]
      rw [hc1B]; cases w <;> simp [has66, width_beq]

private theorem decode_encode_unary_shift_bit_carry (i : ResolvedInstr) (hwf : WfM0 i)
    (rest : List UInt8)
    (hi : match i with
      | .unary .. | .incDec .. | .shift .. | .doubleShift ..
      | .bitcnt .. | .adcCarry .. | .bswap .. => True
      | _ => False) :
    decode (encodeResolved i ++ rest) = some (i, rest) := by
  cases i with
  | unary k w dst =>
    have hrm := decodeRm_encodeRm dst (encUnaryKind k) rest hwf
    have henc : encodeLegacyBody (.unary k w dst) =
        [if w == .W8 then 0xF6 else 0xF7] ++ encodeRm (encUnaryKind k) dst := rfl
    refine decodeLegacy_of_rex_single _ rest (w == .W64) false (rmRexXB dst).1 (rmRexXB dst).2
      (rmNeed8 w dst) rfl rfl (by rw [henc]; cases w <;> exact legacyHeadB_sound _ rfl) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, hasF3]
    rw [decodeLegacy_F6_F7_step _ _ _ _ _ _ _ (by cases w <;> decide), hrm]
    dsimp only [Bind.bind, Option.bind]; rw [unary_ne0, decUnaryKind?_enc]
    dsimp only [Bind.bind, Option.bind, Pure.pure]; cases w <;> simp [has66, width_beq]
  | incDec k w dst =>
    have hrm := decodeRm_encodeRm dst (encIncDecKind k) rest hwf
    have henc : encodeLegacyBody (.incDec k w dst) =
        [if w == .W8 then 0xFE else 0xFF] ++ encodeRm (encIncDecKind k) dst := rfl
    refine decodeLegacy_of_rex_single _ rest (w == .W64) false (rmRexXB dst).1 (rmRexXB dst).2
      (rmNeed8 w dst) rfl rfl (by rw [henc]; cases w <;> exact legacyHeadB_sound _ rfl) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, hasF3]
    by_cases hw8 : w = .W8
    · subst hw8; dsimp only [has66]
      rw [show (Width.W8 == Width.W64) = false from rfl,
        show (Width.W8 == Width.W8) = true from rfl,
        ite_eq_left rfl, decodeLegacy_FE_step, hrm]
      dsimp only [Bind.bind, Option.bind]; rw [decIncDecKind?_enc]; rfl
    · have hw8B : (w == .W8) = false := beq_width_false w .W8 hw8
      simp only [hw8B, Bool.false_eq_true, ↓reduceIte]
      rw [decodeLegacy_FF_step, hrm]; dsimp only [Bind.bind, Option.bind]
      rw [incDec_ok, decIncDecKind?_enc]
      cases w <;> first | exact absurd rfl hw8 | simp [has66, width_beq]
  | shift k w dst cnt => exact decode_encode_shift k w dst cnt hwf rest
  | doubleShift k w dst src cnt =>
    rcases hwf with ⟨hw, hdst⟩
    cases k <;> cases cnt with
    | cl =>
      refine decodeLegacy_of_rex_0F _ rest (w == .W64) (regHi1 src)
        (rmRexXB dst).1 (rmRexXB dst).2 false rfl rfl
        (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
      have hrm := decodeRm_encodeRm dst (regLo3 src) rest hdst
      dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [decodeLegacy_0F_step, decodeTwoByte_double_step _ _ _ _ _ _ _ (by decide), hrm]
      dsimp only [Bind.bind, Option.bind, Pure.pure]
      cases w <;> first | exact absurd rfl hw | simp [has66, width_beq, regOfBit3_enc]
    | imm8 c =>
      refine decodeLegacy_of_rex_0F _ rest (w == .W64) (regHi1 src)
        (rmRexXB dst).1 (rmRexXB dst).2 false rfl rfl
        (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
      have hrm := decodeRm_encodeRm dst (regLo3 src) (u8 c :: rest) hdst
      dsimp only [encodeLegacyBody]
      simp only [List.cons_append, List.nil_append, List.append_assoc, hasF3]
      rw [decodeLegacy_0F_step, decodeTwoByte_double_step _ _ _ _ _ _ _ (by decide), hrm]
      dsimp only [Bind.bind, Option.bind, Pure.pure]
      (first | rw [show ((0xA4 : UInt8) == 0xA4 || (0xA4 : UInt8) == 0xAC) = true from rfl,
                 ite_eq_left rfl]
             | rw [show ((0xAC : UInt8) == 0xA4 || (0xAC : UInt8) == 0xAC) = true from rfl,
                 ite_eq_left rfl])
      rw [readU8_u8]; dsimp only [Bind.bind, Option.bind, Pure.pure]
      cases w <;> first | exact absurd rfl hw | simp [has66, width_beq, regOfBit3_enc]
  | bitcnt k w dst src =>
    rcases hwf with ⟨hw, hsrc⟩
    have hrm := decodeRm_encodeRm src (regLo3 dst) rest hsrc
    cases k <;>
      (refine decodeLegacy_of_rex_0F _ rest (w == .W64) (regHi1 dst)
        (rmRexXB src).1 (rmRexXB src).2 false rfl rfl
        (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
       dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
       rw [decodeLegacy_0F_step, decodeTwoByte_bitcnt_step _ _ _ _ _ _ (by decide), hrm]
       dsimp only [Bind.bind, Option.bind, Pure.pure]
       cases w <;> first | exact absurd rfl hw | simp [has66, width_beq, regOfBit3_enc])
  | adcCarry k w dst src =>
    rcases hwf with ⟨hw, hsrc⟩
    have hrm := decodeRm_encodeRm src (regLo3 dst) rest hsrc
    refine decodeLegacy_of_rex_0F _ rest (w == .W64) (regHi1 dst)
      (rmRexXB src).1 (rmRexXB src).2 false rfl rfl
      (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
    dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append]
    rw [decodeLegacy_0F_step, decodeTwoByte_38_F6_step, hrm]
    dsimp only [Bind.bind, Option.bind, has66, hasF3]
    cases k <;> rcases hw with rfl | rfl <;> simp [width_beq, regOfBit3_enc]
  | bswap w dst =>
    have henc : encodeLegacyBody (.bswap w dst) =
        [0x0F, UInt8.ofNat (0xC8 + (regLo3 dst).toNat)] := rfl
    refine decodeLegacy_of_rex_0F _ rest (w == .W64) false false (regHi1 dst) false rfl rfl
      (by rw [henc]; exact bswap_ne_1F dst) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append]
    rw [decodeLegacy_0F_step, decodeTwoByte_bswap_step, regOfBit3_enc]
    rcases hwf with rfl | rfl <;> rfl
  | _ => exact absurd hi (by simp)

private theorem decodeLegacy_88_89_step (h66 hF3 rexW rexR rexX rexB : Bool) (op : UInt8)
    (hop : op = 0x88 ∨ op = 0x89) (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB (op :: r) =
      (do let w' := if op == 0x88 then .W8 else if h66 then .W16 else if rexW then .W64 else .W32
          let (reg3, dst, r2) ← decodeRm rexX rexB r
          pure (.mov w' dst (.reg (regOfBit3 rexR reg3)), r2)) := by
  rcases hop with rfl | rfl <;> rfl

private theorem decodeLegacy_8A_8B_step (h66 hF3 rexW rexR rexX rexB : Bool) (op : UInt8)
    (hop : op = 0x8A ∨ op = 0x8B) (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB (op :: r) =
      (do let w' := if op == 0x8A then .W8 else if h66 then .W16 else if rexW then .W64 else .W32
          let (reg3, a, r2) ← decodeMemAddr rexX rexB r
          pure (.mov w' (.reg (regOfBit3 rexR reg3)) (.mem a), r2)) := by
  rcases hop with rfl | rfl <;> rfl

private theorem decodeLegacy_C6_C7_step (h66 hF3 rexW rexR rexX rexB : Bool) (op : UInt8)
    (hop : op = 0xC6 ∨ op = 0xC7) (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB (op :: r) =
      (do let w' := if op == 0xC6 then .W8 else if h66 then .W16 else if rexW then .W64 else .W32
          let (reg3, dst, r2) ← decodeRm rexX rexB r
          if reg3 != 0#3 then none
          else if w' != .W64 && !dst.isMem then none
          else do let (v, r3) ← readImmWidth w' r2; pure (.mov w' dst (.imm v), r3)) := by
  rcases hop with rfl | rfl <;> rfl

private theorem decodeLegacy_B0_step (h66 hF3 rexW rexR rexX rexB : Bool) (r0 : Reg64)
    (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB
        (UInt8.ofNat (0xB0 + (regLo3 r0).toNat) :: r) =
      (do let (b, r2) ← readU8 r
          pure (.mov .W8 (.reg (regOfBit3 rexB (regLo3 r0))) (.imm (b.zeroExtend 32)), r2)) := by
  cases r0 <;> rfl

private theorem decodeLegacy_B8_step (h66 hF3 rexW rexR rexX rexB : Bool) (r0 : Reg64)
    (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB
        (UInt8.ofNat (0xB8 + (regLo3 r0).toNat) :: r) =
      (let w := if h66 then .W16 else if rexW then .W64 else .W32
       let r_ := regOfBit3 rexB (regLo3 r0)
       if rexW then do let (imm, r2) ← readU64LE r
                       if fitsImm32 imm then none else pure (.movAbs r_ imm, r2)
       else do let (v, r2) ← readImmWidth w r; pure (.mov w (.reg r_) (.imm v), r2)) := by
  cases r0 <;> rfl

private theorem decode_encode_mov (w : Width) (dst : ResolvedRm) (src : ResolvedOperand)
    (hwf : WfM0 (.mov w dst src)) (rest : List UInt8) :
    decode (encodeResolved (.mov w dst src) ++ rest) = some (.mov w dst src, rest) := by
  rcases hwf with ⟨hdst, hsrc, hnm⟩
  cases src with
  | reg r =>
    have hrm := decodeRm_encodeRm dst (regLo3 r) rest hdst
    refine decodeLegacy_of_rex_single _ rest (w == .W64) (regHi1 r) (rmRexXB dst).1 (rmRexXB dst).2
      (rmNeed8 w dst || (w == .W8 && isLow8Rex r)) rfl rfl
      (by dsimp only [encodeLegacyBody]; cases w <;> exact legacyHeadB_sound _ rfl) ?_
    dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
    rw [decodeLegacy_88_89_step _ _ _ _ _ _ _ (by cases w <;> decide), hrm]
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    cases w <;> simp [has66, width_beq, regOfBit3_enc]
  | mem a =>
    cases dst with
    | mem _ => simp [ResolvedRm.isMem, ResolvedOperand.isMem] at hnm
    | reg d =>
      have ha := decodeMemAddr_encodeMemAddr a (regLo3 d) rest hsrc
      refine decodeLegacy_of_rex_single _ rest (w == .W64) (regHi1 d) (addrRexXB a).1
        (addrRexXB a).2 (w == .W8 && isLow8Rex d) rfl rfl
        (by dsimp only [encodeLegacyBody]; cases w <;> exact legacyHeadB_sound _ rfl) ?_
      dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [decodeLegacy_8A_8B_step _ _ _ _ _ _ _ (by cases w <;> decide), ha]
      dsimp only [Bind.bind, Option.bind, Pure.pure]
      cases w <;> simp [has66, width_beq, regOfBit3_enc]
  | imm v =>
    cases dst with
    | mem a =>
      have ha := decodeRm_encodeRm (.mem a) 0#3 (emitImmWidth w v ++ rest) hdst
      dsimp only [rmRexXB] at ha
      refine decodeLegacy_of_rex_single _ rest (w == .W64) false (addrRexXB a).1 (addrRexXB a).2
        false rfl rfl (by dsimp only [encodeLegacyBody]; cases w <;> exact legacyHeadB_sound _ rfl)
        ?_
      dsimp only [encodeLegacyBody]
      simp only [List.cons_append, List.nil_append, List.append_assoc, hasF3]
      rw [decodeLegacy_C6_C7_step _ _ _ _ _ _ _ (by cases w <;> decide)]
      dsimp only [encodeRm] at ha; rw [ha]; dsimp only [Bind.bind, Option.bind]
      have himm := readImmWidth_emitImmWidth w v rest hsrc
      cases w <;> simp [has66, width_beq, width_bne, ResolvedRm.isMem, himm]
    | reg r =>
      by_cases hw64 : w = .W64
      · subst hw64
        have hrm := decodeRm_encodeRm (.reg r) 0#3 (u32LE v ++ rest) hdst
        dsimp only [rmRexXB] at hrm
        refine decodeLegacy_of_rex_single _ rest true false false (regHi1 r) false rfl rfl
          (legacyHeadB_sound _ rfl) ?_
        dsimp only [encodeLegacyBody]
        rw [show (Width.W64 == Width.W64) = true from rfl, ite_eq_left rfl]
        simp only [List.cons_append, List.nil_append, List.append_assoc, has66, hasF3]
        rw [decodeLegacy_C6_C7_step _ _ _ _ _ _ _ (Or.inr rfl), hrm]
        dsimp only [Bind.bind, Option.bind]; simp [width_bne, readImmWidth, readU32LE_u32LE]
      · have hrex : expectedRex? (.mov w (.reg r) (.imm v)) =
            rexByte? false false false (regHi1 r) (w == .W8 && isLow8Rex r) := by
          dsimp only [expectedRex?]; simp [beq_width_false w .W64 hw64]
        by_cases hw8 : w = .W8
        · subst hw8
          refine decodeLegacy_of_rex_single _ rest false false false (regHi1 r) (isLow8Rex r)
            hrex rfl (legacyHeadB_sound _ (movImm_head_ok r).1) ?_
          dsimp only [encodeLegacyBody, emitImmWidth]
          rw [show (Width.W8 == Width.W64) = false from rfl,
            ite_eq_right (fun h => absurd h Bool.false_ne_true),
            show (Width.W8 == Width.W8) = true from rfl, ite_eq_left rfl]
          simp only [List.cons_append, List.nil_append, has66, hasF3]
          rw [decodeLegacy_B0_step, readU8_u8]
          simp [regOfBit3_enc, u8_zeroExtend_truncate_8 v (hsrc.1 rfl)]
        · have henc : encodeLegacyBody (.mov w (.reg r) (.imm v)) =
              [UInt8.ofNat (0xB8 + (regLo3 r).toNat)] ++ emitImmWidth w v := by
            dsimp only [encodeLegacyBody]
            simp [beq_width_false w .W64 hw64, beq_width_false w .W8 hw8]
          refine decodeLegacy_of_rex_single _ rest false false false (regHi1 r) false
            (by rw [hrex]; cases w <;> first | exact absurd rfl hw8 | rfl) rfl
            (by rw [henc]; exact legacyHeadB_sound _ (movImm_head_ok r).2) ?_
          have himm := readImmWidth_emitImmWidth w v rest hsrc
          rw [henc]; simp only [List.cons_append, List.nil_append, hasF3]
          rw [decodeLegacy_B8_step]; cases w <;>
            first | exact absurd rfl hw8 | exact absurd rfl hw64 | simp [has66, himm, regOfBit3_enc]

private theorem decodeTwoByte_movx_step (h66 hF3 rexW rexR rexX rexB : Bool) (op2 : UInt8)
    (hop2 : op2 = 0xB6 ∨ op2 = 0xB7 ∨ op2 = 0xBE ∨ op2 = 0xBF) (r : List UInt8) :
    decodeTwoByte h66 hF3 rexW rexR rexX rexB (op2 :: r) =
      (do let w := if h66 then .W16 else if rexW then .W64 else .W32
          let wSrc : Width := if op2 == 0xB6 || op2 == 0xBE then .W8 else .W16
          let isSx := op2 == 0xBE || op2 == 0xBF
          let validPair := (wSrc == .W8 && w != .W8) || (wSrc == .W16 && (w == .W32 || w == .W64))
          if !validPair then none
          else do let (reg3, src, r2) ← decodeRm rexX rexB r; let dst := regOfBit3 rexR reg3
                  pure (if isSx then .movsx w wSrc dst src else .movzx w wSrc dst src, r2)) := by
  rcases hop2 with rfl | rfl | rfl | rfl <;> rfl

private theorem decodeLegacy_69_6B_step (h66 hF3 rexW rexR rexX rexB : Bool) (op : UInt8)
    (hop : op = 0x69 ∨ op = 0x6B) (r : List UInt8) :
    decodeLegacyBody h66 hF3 rexW rexR rexX rexB (op :: r) =
      (do let w := if h66 then .W16 else if rexW then .W64 else .W32
          let (reg3, rm, r2) ← decodeRm rexX rexB r; let dst := regOfBit3 rexR reg3
          if rm != .reg dst then none
          else if op == 0x6B then do let (v, r3) ← readImm8SignExt w r2
                                     pure (.imul2 w dst (.imm v), r3)
          else do let (v, r3) ← readImmWidth w r2
                  if fitsImm8 w v then none else pure (.imul2 w dst (.imm v), r3)) := by
  rcases hop with rfl | rfl <;> rfl

private theorem decodeTwoByte_AF_step (h66 hF3 rexW rexR rexX rexB : Bool) (r2 : List UInt8) :
    decodeTwoByte h66 hF3 rexW rexR rexX rexB (0xAF :: r2) =
      (do let w' := if h66 then .W16 else if rexW then .W64 else .W32
          let (reg3, src', r3) ← decodeRm rexX rexB r2
          let opd := match src' with | .reg r => ResolvedOperand.reg r | .mem a => .mem a
          pure (.imul2 w' (regOfBit3 rexR reg3) opd, r3)) := rfl

private theorem decode_encode_movx_cond_lea_test_imul (i : ResolvedInstr) (hwf : WfM0 i)
    (rest : List UInt8)
    (hi : match i with
      | .movAbs .. | .movsx .. | .movzx .. | .setcc .. | .cmovcc .. | .lea ..
      | .test .. | .imul2 .. => True
      | _ => False) :
    decode (encodeResolved i ++ rest) = some (i, rest) := by
  cases i with
  | movAbs dst imm =>
    have henc : encodeLegacyBody (.movAbs dst imm) =
        [UInt8.ofNat (0xB8 + (regLo3 dst).toNat)] ++ u64LE imm := rfl
    refine decodeLegacy_of_rex_single _ rest true false false (regHi1 dst) false rfl rfl
      (by rw [henc]; exact legacyHeadB_sound _ (movImm_head_ok dst).2) ?_
    rw [henc]; simp only [List.cons_append, List.nil_append, has66, hasF3]
    rw [decodeLegacy_B8_step, ite_eq_left rfl, readU64LE_u64LE]
    dsimp only [Bind.bind, Option.bind]; rw [hwf]; simp [regOfBit3_enc]
  | movsx wDst wSrc dst src =>
    rcases hwf with ⟨hp, hsrc⟩
    have hrm := decodeRm_encodeRm src (regLo3 dst) rest hsrc
    rcases hp with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, rfl⟩
    · refine decodeLegacy_of_rex_0F _ rest (wDst == .W64) (regHi1 dst) (rmRexXB src).1
        (rmRexXB src).2 (rmNeed8 .W8 src) rfl rfl
        (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
      dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [decodeLegacy_0F_step, decodeTwoByte_movx_step _ _ _ _ _ _ _ (by decide), hrm]
      cases wDst <;> first | exact absurd rfl hw | simp [has66, width_beq, width_bne, regOfBit3_enc]
    · refine decodeLegacy_of_rex_0F _ rest (wDst == .W64) (regHi1 dst) (rmRexXB src).1
        (rmRexXB src).2 false (by cases src <;> rfl) rfl
        (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
      dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [decodeLegacy_0F_step, decodeTwoByte_movx_step _ _ _ _ _ _ _ (by decide), hrm]
      rcases hw with rfl | rfl <;> simp [has66, width_beq, width_bne, regOfBit3_enc]
    · refine decodeLegacy_of_rex_single _ rest true (regHi1 dst) (rmRexXB src).1 (rmRexXB src).2
        false (by cases src <;> rfl) rfl (legacyHeadB_sound _ rfl) ?_
      dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, has66, hasF3]
      rw [show ∀ a b d e f g, decodeLegacyBody a b true d e f (0x63 :: g) =
        (do let (reg3, src', r3) ← decodeRm e f g
            pure (.movsx .W64 .W32 (regOfBit3 d reg3) src', r3)) from fun _ _ _ _ _ _ => rfl,
        hrm]; simp [regOfBit3_enc]
  | movzx wDst wSrc dst src =>
    rcases hwf with ⟨hp, hsrc⟩
    have hrm := decodeRm_encodeRm src (regLo3 dst) rest hsrc
    rcases hp with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    · refine decodeLegacy_of_rex_0F _ rest (wDst == .W64) (regHi1 dst) (rmRexXB src).1
        (rmRexXB src).2 (rmNeed8 .W8 src) rfl rfl
        (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
      dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [decodeLegacy_0F_step, decodeTwoByte_movx_step _ _ _ _ _ _ _ (by decide), hrm]
      cases wDst <;> first | exact absurd rfl hw | simp [has66, width_beq, width_bne, regOfBit3_enc]
    · refine decodeLegacy_of_rex_0F _ rest (wDst == .W64) (regHi1 dst) (rmRexXB src).1
        (rmRexXB src).2 false (by cases src <;> rfl) rfl
        (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
      dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [decodeLegacy_0F_step, decodeTwoByte_movx_step _ _ _ _ _ _ _ (by decide), hrm]
      rcases hw with rfl | rfl <;> simp [has66, width_beq, width_bne, regOfBit3_enc]
  | setcc cc dst =>
    have hrm := decodeRm_encodeRm dst 0#3 rest hwf
    refine decodeLegacy_of_rex_0F _ rest false false (rmRexXB dst).1 (rmRexXB dst).2
      (rmNeed8 .W8 dst) rfl rfl (condOp_ne_1F 0x90 (Or.inr (Or.inr rfl)) cc) ?_
    dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, has66, hasF3]
    rw [decodeLegacy_0F_step, show ∀ a b c d e f r2,
      decodeTwoByte a b c d e f (UInt8.ofNat (0x90 + (encCond cc).toNat) :: r2) =
        (do let (reg3, dst', r3) ← decodeRm e f r2
            if reg3 != 0#3 then none else pure (.setcc cc dst', r3)) from
      fun _ _ _ _ _ _ _ => by cases cc <;> rfl, hrm]; simp
  | cmovcc w cc dst src =>
    rcases hwf with ⟨hw, hsrc⟩
    have hrm := decodeRm_encodeRm src (regLo3 dst) rest hsrc
    refine decodeLegacy_of_rex_0F _ rest (w == .W64) (regHi1 dst) (rmRexXB src).1 (rmRexXB src).2
      false rfl rfl (condOp_ne_1F 0x40 (Or.inl rfl) cc) ?_
    dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
    rw [decodeLegacy_0F_step, show ∀ a b c d e f r2,
      decodeTwoByte a b c d e f (UInt8.ofNat (0x40 + (encCond cc).toNat) :: r2) =
        (do let w' := if a then .W16 else if c then .W64 else .W32
            let (reg3, src', r3) ← decodeRm e f r2
            pure (.cmovcc w' cc (regOfBit3 d reg3) src', r3)) from
      fun _ _ _ _ _ _ _ => by cases cc <;> rfl, hrm]
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    cases w <;> first | exact absurd rfl hw | simp [has66, width_beq, regOfBit3_enc]
  | lea w dst src =>
    rcases hwf with ⟨hw, hsrc⟩
    have ha := decodeMemAddr_encodeMemAddr src (regLo3 dst) rest hsrc
    refine decodeLegacy_of_rex_single _ rest (w == .W64) (regHi1 dst) (addrRexXB src).1
      (addrRexXB src).2 false rfl rfl (legacyHeadB_sound _ rfl) ?_
    dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
    rw [show ∀ a b c d e f r2, decodeLegacyBody a b c d e f (0x8D :: r2) =
      (do let w' := if a then .W16 else if c then .W64 else .W32
          let (reg3, a', r3) ← decodeMemAddr e f r2; pure (.lea w' (regOfBit3 d reg3) a', r3))
      from fun _ _ _ _ _ _ _ => rfl, ha]
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    cases w <;> first | exact absurd rfl hw | simp [has66, width_beq, regOfBit3_enc]
  | test w a b =>
    rcases hwf with ⟨haWf, hbWf, hnbm⟩
    cases b with
    | mem _ => simp [ResolvedOperand.isMem] at hnbm
    | reg r =>
      have h84 : ∀ h66 hF3 rexW rexR rexX rexB op r2, (op = 0x84 ∨ op = 0x85) →
          decodeLegacyBody h66 hF3 rexW rexR rexX rexB (op :: r2) =
            (do let w' := if op == 0x84 then .W8 else if h66 then .W16
                          else if rexW then .W64 else .W32
                let (reg3, a', r3) ← decodeRm rexX rexB r2
                pure (.test w' a' (.reg (regOfBit3 rexR reg3)), r3)) := by
        intro _ _ _ _ _ _ op r2 hop; rcases hop with rfl | rfl <;> rfl
      have henc : encodeLegacyBody (.test w a (.reg r)) =
          [if w == .W8 then 0x84 else 0x85] ++ encodeRm (regLo3 r) a := rfl
      have hrm := decodeRm_encodeRm a (regLo3 r) rest haWf
      refine decodeLegacy_of_rex_single _ rest (w == .W64) (regHi1 r) (rmRexXB a).1 (rmRexXB a).2
        (rmNeed8 w a || (w == .W8 && isLow8Rex r)) rfl rfl
        (by rw [henc]; cases w <;> exact legacyHeadB_sound _ rfl) ?_
      rw [henc]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [h84 _ _ _ _ _ _ _ _ (by cases w <;> decide), hrm]
      dsimp only [Bind.bind, Option.bind, Pure.pure]
      cases w <;> simp [has66, width_beq, regOfBit3_enc]
    | imm v =>
      by_cases hrax : a = .reg .rax
      · subst hrax
        refine decodeLegacy_of_rex_single _ rest (w == .W64) false false false false rfl rfl
          (by dsimp only [encodeLegacyBody]; cases w <;> exact legacyHeadB_sound _ rfl) ?_
        have himm := readImmWidth_emitImmWidth w v rest hbWf
        dsimp only [encodeLegacyBody]
        rw [show (ResolvedRm.reg .rax == ResolvedRm.reg .rax) = true from rfl, ite_eq_left rfl]
        simp only [List.cons_append, List.nil_append, hasF3]
        rw [show ∀ a b c d e f op r2, (op = 0xA8 ∨ op = 0xA9) →
          decodeLegacyBody a b c d e f (op :: r2) =
            (do let w' := if op == 0xA8 then .W8 else if a then .W16 else if c then .W64 else .W32
                let (v', r3) ← readImmWidth w' r2; pure (.test w' (.reg .rax) (.imm v'), r3))
          from fun _ _ _ _ _ _ op r2 hop => by rcases hop with rfl | rfl <;> rfl]
        · cases w <;> simp [has66, width_beq, himm]
        · cases w <;> decide
      · have hraxB : (a == .reg .rax) = false := beq_rm_rax_false a hrax
        have hrex : expectedRex? (.test w a (.imm v)) =
            rexByte? (w == .W64) false (rmRexXB a).1 (rmRexXB a).2 (rmNeed8 w a) := by
          dsimp only [expectedRex?]; simp [hraxB]
        have henc : encodeLegacyBody (.test w a (.imm v)) =
            [if w == .W8 then 0xF6 else 0xF7] ++ encodeRm 0#3 a ++ emitImmWidth w v := by
          dsimp only [encodeLegacyBody]; simp [hraxB]
        refine decodeLegacy_of_rex_single _ rest (w == .W64) false (rmRexXB a).1 (rmRexXB a).2
          (rmNeed8 w a) hrex rfl (by rw [henc]; cases w <;> exact legacyHeadB_sound _ rfl) ?_
        have hrm := decodeRm_encodeRm a 0#3 (emitImmWidth w v ++ rest) haWf
        have himm := readImmWidth_emitImmWidth w v rest hbWf
        rw [henc]; simp only [List.cons_append, List.nil_append, List.append_assoc, hasF3]
        rw [decodeLegacy_F6_F7_step _ _ _ _ _ _ _ (by cases w <;> decide), hrm]
        dsimp only [Bind.bind, Option.bind]
        simp only [beq_self_eq_true, ↓reduceIte, hraxB, Bool.false_eq_true]
        cases w <;> simp [has66, width_beq, himm]
  | imul2 w dst src =>
    rcases hwf with ⟨hw, hsrc⟩
    cases src with
    | reg r =>
      have hrm := decodeRm_encodeRm (.reg r) (regLo3 dst) rest trivial
      dsimp only [rmRexXB] at hrm
      refine decodeLegacy_of_rex_0F _ rest (w == .W64) (regHi1 dst) false (regHi1 r) false rfl rfl
        (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
      dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [decodeLegacy_0F_step, decodeTwoByte_AF_step, hrm]
      dsimp only [Bind.bind, Option.bind, Pure.pure]
      cases w <;> first | exact absurd rfl hw | simp [has66, width_beq, regOfBit3_enc]
    | mem a =>
      have hrm := decodeRm_encodeRm (.mem a) (regLo3 dst) rest hsrc
      dsimp only [rmRexXB, encodeRm] at hrm
      refine decodeLegacy_of_rex_0F _ rest (w == .W64) (regHi1 dst) (addrRexXB a).1 (addrRexXB a).2
        false rfl rfl (by dsimp only [encodeLegacyBody]; simp only [List.cons_append]; decide) ?_
      dsimp only [encodeLegacyBody]; simp only [List.cons_append, List.nil_append, hasF3]
      rw [decodeLegacy_0F_step, decodeTwoByte_AF_step, hrm]
      dsimp only [Bind.bind, Option.bind, Pure.pure]
      cases w <;> first | exact absurd rfl hw | simp [has66, width_beq, regOfBit3_enc]
    | imm v =>
      have hne : (ResolvedRm.reg dst != ResolvedRm.reg dst) = false := by cases dst <;> rfl
      by_cases hfit : fitsImm8 w v = true
      · have henc : encodeLegacyBody (.imul2 w dst (.imm v)) =
            [0x6B] ++ encodeRm (regLo3 dst) (.reg dst) ++ [u8 (v.truncate 8)] := by
          dsimp only [encodeLegacyBody]; simp [hfit]
        have hrm := decodeRm_encodeRm (.reg dst) (regLo3 dst) (u8 (v.truncate 8) :: rest) trivial
        dsimp only [rmRexXB] at hrm
        have himm := readImm8SignExt_u8 w v rest hw hsrc.2 hfit
        refine decodeLegacy_of_rex_single _ rest (w == .W64) (regHi1 dst) false (regHi1 dst) false
          rfl rfl (by rw [henc]; exact legacyHeadB_sound _ rfl) ?_
        rw [henc]; simp only [List.cons_append, List.nil_append, List.append_assoc, hasF3]
        rw [decodeLegacy_69_6B_step _ _ _ _ _ _ _ (Or.inr rfl), hrm]
        dsimp only [Bind.bind, Option.bind]; rw [regOfBit3_enc, hne]
        cases w <;> first | exact absurd rfl hw | simp [has66, width_beq, himm]
      · have hfitB : fitsImm8 w v = false := Bool.eq_false_iff.mpr hfit
        have henc : encodeLegacyBody (.imul2 w dst (.imm v)) =
            [0x69] ++ encodeRm (regLo3 dst) (.reg dst) ++ emitImmWidth w v := by
          dsimp only [encodeLegacyBody]; simp [hfitB]
        have hrm := decodeRm_encodeRm (.reg dst) (regLo3 dst) (emitImmWidth w v ++ rest) trivial
        dsimp only [rmRexXB] at hrm
        have himm := readImmWidth_emitImmWidth w v rest hsrc
        refine decodeLegacy_of_rex_single _ rest (w == .W64) (regHi1 dst) false (regHi1 dst) false
          rfl rfl (by rw [henc]; exact legacyHeadB_sound _ rfl) ?_
        rw [henc]; simp only [List.cons_append, List.nil_append, List.append_assoc, hasF3]
        rw [decodeLegacy_69_6B_step _ _ _ _ _ _ _ (Or.inl rfl), hrm]
        dsimp only [Bind.bind, Option.bind]; rw [regOfBit3_enc, hne]
        cases w <;> first | exact absurd rfl hw | simp [has66, width_beq, himm, hfitB]
  | _ => exact absurd hi (by simp)

/-- Constructive roundtrip correctness of the x86-64 M0 encoder/decoder pair: for every
well-formed `ResolvedInstr` `i`, decoding `encodeResolved i ++ rest` recovers `some (i, rest)`. -/
theorem decode_encode_eq_some (i : ResolvedInstr) (hwf : WfM0 i) (rest : List UInt8) :
    decode (encodeResolved i ++ rest) = some (i, rest) := by
  match i, hwf with
  | .alu k w dst src, hwf => exact decode_encode_alu k w dst src hwf rest
  | .mov w dst src, hwf => exact decode_encode_mov w dst src hwf rest
  | .unary .., hwf | .incDec .., hwf | .shift .., hwf | .doubleShift .., hwf
  | .bitcnt .., hwf | .adcCarry .., hwf | .bswap .., hwf =>
    exact decode_encode_unary_shift_bit_carry _ hwf rest trivial
  | .bmi2Shift .., hwf | .rorx .., hwf | .mulx .., hwf | .jcc8 .., hwf | .jcc32 .., hwf
  | .jmp8 .., hwf | .jmp32 .., hwf | .jmpInd .., hwf | .call32 .., hwf | .callInd .., hwf
  | .push .., hwf | .pop .., hwf | .ret, hwf | .nop .., hwf =>
    exact decode_encode_ctrl_vex_nop _ hwf rest trivial
  | .movAbs .., hwf | .movsx .., hwf | .movzx .., hwf | .setcc .., hwf
  | .cmovcc .., hwf | .lea .., hwf | .test .., hwf | .imul2 .., hwf =>
    exact decode_encode_movx_cond_lea_test_imul _ hwf rest trivial

/-- Exact encoded byte length of 64-bit register `push` (`1` byte for `rax..rdi`, `2` bytes with
`0x41` `REX.B` for `r8..r15`). -/
theorem encodeResolved_push_length (r : Reg64) :
    (encodeResolved (.push r)).length = if regHi1 r then 2 else 1 := by
  cases r <;> rfl

/-- Exact encoded byte length of 64-bit register `pop` (`1` byte for `rax..rdi`, `2` bytes with
`0x41` `REX.B` for `r8..r15`). -/
theorem encodeResolved_pop_length (r : Reg64) :
    (encodeResolved (.pop r)).length = if regHi1 r then 2 else 1 := by
  cases r <;> rfl

/-- `encodeResolved (.push r)` is always non-empty (`1..2` bytes). -/
theorem encodeResolved_push_ne_nil (r : Reg64) : encodeResolved (.push r) ≠ [] := by
  cases r <;> exact List.cons_ne_nil _ _

/-- `encodeResolved (.pop r)` is always non-empty (`1..2` bytes). -/
theorem encodeResolved_pop_ne_nil (r : Reg64) : encodeResolved (.pop r) ≠ [] := by
  cases r <;> exact List.cons_ne_nil _ _

end LeanQbe.T.Amd64.Asm