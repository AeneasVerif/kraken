module

public import Kraken.RISCV.Encode

/-!
# RV32C 16-Bit Compressed Encoder & Kernel Round-Trip Proof

Implements `encode16`, `encodeHalfwords`, `encodeHalfwordsWithRvc`, `decodeHalfwordStream`,
and `encodeProgramHalfwords` covering every 16-bit RV32C compressed instruction decoded by
`Kraken.RISCV.decode16` (all 27 RV32C integer forms across quadrants C0, C1, and C2; `.RV64`
returns `none` matching `expandRvc .RV64 = none`).

All soundness theorems (`expandRvc_encode16`, `decode16_encode16`,
`decodeHalfwords_encodeHalfwords`, `decodeHalfwords_encodeHalfwordsWithRvc`,
`encodeProgramHalfwords_decodes`) are kernel-checked under pure standard axioms (`<= std3`).
-/

@[expose] public section

namespace Kraken.RISCV

/-! ## Prime Register & Immediate Range Helpers -/

/-- Map an RV32C prime register (`x8..x15`) to its 3-bit compressed index `0..7#3`. -/
def Reg.toPrime? : Reg → Option (BitVec 3)
  | .x8  => some 0#3
  | .x9  => some 1#3
  | .x10 => some 2#3
  | .x11 => some 3#3
  | .x12 => some 4#3
  | .x13 => some 5#3
  | .x14 => some 6#3
  | .x15 => some 7#3
  | _    => none

/-- Signed 6-bit immediate range `[-32, 31]` (`C.ADDI`, `C.LI`, `C.ANDI`). -/
def fitsSigned6 (i : Int64) : Bool :=
  decide ((-32 : Int) ≤ i.toInt) && decide (i.toInt < 32)

/-- Non-zero 10-bit unsigned word-aligned immediate `[4, 1020]` (`C.ADDI4SPN`). -/
def fitsAddi4spn (i : Int64) : Bool :=
  decide ((4 : Int) ≤ i.toInt) && decide (i.toInt < 1024) && decide (i.toInt % 4 = 0)

/-- Non-zero 10-bit signed 16-byte-aligned immediate `[-512, 496] \ {0}` (`C.ADDI16SP`). -/
def fitsAddi16sp (i : Int64) : Bool :=
  decide ((-512 : Int) ≤ i.toInt) && decide (i.toInt < 512) &&
  decide (i.toInt ≠ 0) && decide (i.toInt % 16 = 0)

/-- 7-bit unsigned word-aligned offset `[0, 124]` (`C.LW`, `C.SW`). -/
def fitsLwSwOff (i : Int64) : Bool :=
  decide ((0 : Int) ≤ i.toInt) && decide (i.toInt < 128) && decide (i.toInt % 4 = 0)

/-- 8-bit unsigned word-aligned stack offset `[0, 252]` (`C.LWSP`, `C.SWSP`). -/
def fitsLwspSwspOff (i : Int64) : Bool :=
  decide ((0 : Int) ≤ i.toInt) && decide (i.toInt < 256) && decide (i.toInt % 4 = 0)

/-- Canonical unshifted 20-bit upper immediate representable by `C.LUI`:
`[1, 31]` or `[0xfffe0, 0xfffff]` (matching `BitVec.signExtend 20 imm6` with `imm6 ≠ 0`). -/
def fitsCLuiImm20 (i : Int64) : Bool :=
  (decide ((1 : Int) ≤ i.toInt) && decide (i.toInt < 32)) ||
  (decide ((0xfffe0 : Int) ≤ i.toInt) && decide (i.toInt ≤ 0xfffff))

/-- Signed 12-bit even jump offset `[-2048, 2046]` (`C.J`, `C.JAL`). -/
def fitsCJal12 (i : Int64) : Bool :=
  decide ((-2048 : Int) ≤ i.toInt) && decide (i.toInt < 2048) && decide (i.toInt % 2 = 0)

/-- Signed 9-bit even branch offset `[-256, 254]` (`C.BEQZ`, `C.BNEZ`). -/
def fitsCBranch9 (i : Int64) : Bool :=
  decide ((-256 : Int) ≤ i.toInt) && decide (i.toInt < 256) && decide (i.toInt % 2 = 0)

/-! ## 16-Bit RV32C Format Constructors -/

/-- `C.ADDI4SPN rd', nzuimm` (quadrant 0, funct3 = 0). -/
def encCAddi4spn (rdp : BitVec 3) (u : BitVec 10) : BitVec 16 :=
  0#3 ++ (u.extractLsb' 4 2 ++ (u.extractLsb' 6 4 ++
    (u.extractLsb' 2 1 ++ (u.extractLsb' 3 1 ++ (rdp ++ 0#2)))))

/-- `C.LW`/`C.SW` (quadrant 0, funct3 = 2 or 6). -/
def encCLwSw (f3 : BitVec 3) (rs1p r2p : BitVec 3) (u : BitVec 7) : BitVec 16 :=
  f3 ++ (u.extractLsb' 3 3 ++ (rs1p ++
    (u.extractLsb' 2 1 ++ (u.extractLsb' 6 1 ++ (r2p ++ 0#2)))))

/-- CI-format helper for `C.ADDI`/`C.LI`/`C.LUI` (quadrant 1). -/
def encCI1 (f3 : BitVec 3) (rd : BitVec 5) (imm6 : BitVec 6) : BitVec 16 :=
  f3 ++ (imm6.extractLsb' 5 1 ++ (rd ++ (imm6.extractLsb' 0 5 ++ 1#2)))

/-- `C.ADDI16SP nzimm` (quadrant 1, funct3 = 3, rd = x2). -/
def encCAddi16sp (imm10 : BitVec 10) : BitVec 16 :=
  3#3 ++ (imm10.extractLsb' 9 1 ++ (2#5 ++
    (imm10.extractLsb' 4 1 ++ (imm10.extractLsb' 6 1 ++
      (imm10.extractLsb' 7 2 ++ (imm10.extractLsb' 5 1 ++ 1#2))))))

/-- `C.J`/`C.JAL` (quadrant 1, funct3 = 5 or 1). -/
def encCJ (f3 : BitVec 3) (imm12 : BitVec 12) : BitVec 16 :=
  f3 ++ (imm12.extractLsb' 11 1 ++ (imm12.extractLsb' 4 1 ++
    (imm12.extractLsb' 8 2 ++ (imm12.extractLsb' 10 1 ++
      (imm12.extractLsb' 6 1 ++ (imm12.extractLsb' 7 1 ++
        (imm12.extractLsb' 1 3 ++ (imm12.extractLsb' 5 1 ++ 1#2))))))))

/-- `C.SRLI`/`C.SRAI` (quadrant 1, funct3 = 4, sub = 0 or 1). -/
def encCShiftR (sub : BitVec 2) (rdp : BitVec 3) (sh5 : BitVec 5) : BitVec 16 :=
  4#3 ++ (0#1 ++ (sub ++ (rdp ++ (sh5 ++ 1#2))))

/-- `C.ANDI` (quadrant 1, funct3 = 4, sub = 2). -/
def encCAndi (rdp : BitVec 3) (imm6 : BitVec 6) : BitVec 16 :=
  4#3 ++ (imm6.extractLsb' 5 1 ++ (2#2 ++ (rdp ++ (imm6.extractLsb' 0 5 ++ 1#2))))

/-- `C.SUB`/`C.XOR`/`C.OR`/`C.AND` (quadrant 1, funct3 = 4, sub = 3). -/
def encCAlu (f2 : BitVec 2) (rdp rs2p : BitVec 3) : BitVec 16 :=
  4#3 ++ (0#1 ++ (3#2 ++ (rdp ++ (f2 ++ (rs2p ++ 1#2)))))

/-- `C.BEQZ`/`C.BNEZ` (quadrant 1, funct3 = 6 or 7). -/
def encCB (f3 : BitVec 3) (rs1p : BitVec 3) (imm9 : BitVec 9) : BitVec 16 :=
  f3 ++ (imm9.extractLsb' 8 1 ++ (imm9.extractLsb' 3 2 ++ (rs1p ++
    (imm9.extractLsb' 6 2 ++ (imm9.extractLsb' 1 2 ++ (imm9.extractLsb' 5 1 ++ 1#2))))))

/-- `C.SLLI` (quadrant 2, funct3 = 0). -/
def encCSlli (rd : BitVec 5) (sh5 : BitVec 5) : BitVec 16 :=
  0#3 ++ (0#1 ++ (rd ++ (sh5 ++ 2#2)))

/-- `C.LWSP` (quadrant 2, funct3 = 2). -/
def encCLwsp (rd : BitVec 5) (u : BitVec 8) : BitVec 16 :=
  2#3 ++ (u.extractLsb' 5 1 ++ (rd ++ (u.extractLsb' 2 3 ++ (u.extractLsb' 6 2 ++ 2#2))))

/-- CR-format helper for `C.JR`/`C.MV`/`C.JALR`/`C.ADD` (quadrant 2, funct3 = 4). -/
def encCR (b12 : BitVec 1) (rd rs2 : BitVec 5) : BitVec 16 :=
  4#3 ++ (b12 ++ (rd ++ (rs2 ++ 2#2)))

/-- `C.SWSP` (quadrant 2, funct3 = 6). -/
def encCSwsp (rs2 : BitVec 5) (u : BitVec 8) : BitVec 16 :=
  6#3 ++ (u.extractLsb' 2 4 ++ (u.extractLsb' 6 2 ++ (rs2 ++ 2#2)))

/-! ## RV32C 16-Bit Encoder & Auto-Compressing Halfword Encoder -/

def encode16Addi (rd rs1 : Reg) (imm : ConstExpr) : Option (BitVec 16) :=
  match imm with
  | .int64 i =>
    if rd == .x0 && rs1 == .x0 && i.toBitVec == 0#64 then
      some 0x0001#16
    else if rd == rs1 && rd != .x0 && fitsSigned6 i && i.toBitVec != 0#64 then
      some (encCI1 0#3 rd.toBitVec5 (i.toBitVec.extractLsb' 0 6))
    else if rd == .x2 && rs1 == .x2 && fitsAddi16sp i then
      some (encCAddi16sp (i.toBitVec.extractLsb' 0 10))
    else if rs1 == .x0 && rd != .x0 && fitsSigned6 i then
      some (encCI1 2#3 rd.toBitVec5 (i.toBitVec.extractLsb' 0 6))
    else if rs1 == .x2 && fitsAddi4spn i then
      match rd.toPrime? with
      | some rdp => some (encCAddi4spn rdp (i.toBitVec.extractLsb' 0 10))
      | none => none
    else none
  | _ => none

def encode16Lw (rd : Reg) (src : MemExpr) : Option (BitVec 16) :=
  match src.offset with
  | .int64 i =>
    if src.base == .x2 && rd != .x0 && fitsLwspSwspOff i then
      some (encCLwsp rd.toBitVec5 (i.toBitVec.extractLsb' 0 8))
    else if fitsLwSwOff i then
      match src.base.toPrime?, rd.toPrime? with
      | some rs1p, some rdp => some (encCLwSw 2#3 rs1p rdp (i.toBitVec.extractLsb' 0 7))
      | _, _ => none
    else none
  | _ => none

def encode16Sw (rs2 : Reg) (dst : MemExpr) : Option (BitVec 16) :=
  match dst.offset with
  | .int64 i =>
    if dst.base == .x2 && fitsLwspSwspOff i then
      some (encCSwsp rs2.toBitVec5 (i.toBitVec.extractLsb' 0 8))
    else if fitsLwSwOff i then
      match dst.base.toPrime?, rs2.toPrime? with
      | some rs1p, some rs2p => some (encCLwSw 6#3 rs1p rs2p (i.toBitVec.extractLsb' 0 7))
      | _, _ => none
    else none
  | _ => none

def encode16Alu (f2 : BitVec 2) (rd rs1 rs2 : Reg) : Option (BitVec 16) :=
  if rd == rs1 then
    match rd.toPrime?, rs2.toPrime? with
    | some rdp, some rs2p => some (encCAlu f2 rdp rs2p)
    | _, _ => none
  else none

def encode16Branch (f3 : BitVec 3) (rs1 rs2 : Reg) (tgt : ConstExpr) : Option (BitVec 16) :=
  match tgt with
  | .int64 i =>
    if rs2 == .x0 && fitsCBranch9 i then
      match rs1.toPrime? with
      | some rs1p => some (encCB f3 rs1p (i.toBitVec.extractLsb' 0 9))
      | none => none
    else none
  | _ => none

def encode16ShiftR (sub : BitVec 2) (rd rs1 : Reg) (shamt : Nat) : Option (BitVec 16) :=
  if rd == rs1 && 0 < shamt && shamt < 32 then
    match rd.toPrime? with
    | some rdp => some (encCShiftR sub rdp (BitVec.ofNat 5 shamt))
    | none => none
  else none

/-- Encode a canonical `Instr` into a 16-bit RV32C compressed halfword when representable
without HINT encodings. Returns `none` on `.RV64` (matching `expandRvc .RV64 = none`),
on unresolved immediates, or on instructions without a non-HINT RV32C encoding. -/
def encode16 (x : Xlen) (ins : Instr) : Option (BitVec 16) :=
  match x with
  | .RV64 => none
  | .RV32 =>
    match ins.op with
    | .ADDI rd rs1 imm => encode16Addi rd rs1 imm
    | .LUI rd imm =>
      match imm with
      | .int64 i =>
        if rd != .x0 && rd != .x2 && fitsCLuiImm20 i then
          some (encCI1 3#3 rd.toBitVec5 (i.toBitVec.extractLsb' 0 6))
        else none
      | _ => none
    | .JAL rd target =>
      match target with
      | .int64 i =>
        if rd == .x1 && fitsCJal12 i then some (encCJ 1#3 (i.toBitVec.extractLsb' 0 12))
        else if rd == .x0 && fitsCJal12 i then some (encCJ 5#3 (i.toBitVec.extractLsb' 0 12))
        else none
      | _ => none
    | .JALR rd rs1 off =>
      match off with
      | .int64 i =>
        if i.toBitVec == 0#64 && rs1 != .x0 then
          if rd == .x0 then some (encCR 0#1 rs1.toBitVec5 0#5)
          else if rd == .x1 then some (encCR 1#1 rs1.toBitVec5 0#5)
          else none
        else none
      | _ => none
    | .BEQ rs1 rs2 tgt => encode16Branch 6#3 rs1 rs2 tgt
    | .BNE rs1 rs2 tgt => encode16Branch 7#3 rs1 rs2 tgt
    | .LW rd src => encode16Lw rd src
    | .SW rs2 dst => encode16Sw rs2 dst
    | .SLLI rd rs1 shamt =>
      if rd == rs1 && rd != .x0 && 0 < shamt && shamt < 32 then
        some (encCSlli rd.toBitVec5 (BitVec.ofNat 5 shamt))
      else none
    | .SRLI rd rs1 shamt => encode16ShiftR 0#2 rd rs1 shamt
    | .SRAI rd rs1 shamt => encode16ShiftR 1#2 rd rs1 shamt
    | .ANDI rd rs1 imm =>
      match imm with
      | .int64 i =>
        if rd == rs1 && fitsSigned6 i then
          match rd.toPrime? with
          | some rdp => some (encCAndi rdp (i.toBitVec.extractLsb' 0 6))
          | none => none
        else none
      | _ => none
    | .ADD rd rs1 rs2 =>
      if rd != .x0 && rs2 != .x0 then
        if rs1 == .x0 then some (encCR 0#1 rd.toBitVec5 rs2.toBitVec5)
        else if rs1 == rd then some (encCR 1#1 rd.toBitVec5 rs2.toBitVec5)
        else none
      else none
    | .SUB rd rs1 rs2 => encode16Alu 0#2 rd rs1 rs2
    | .XOR rd rs1 rs2 => encode16Alu 1#2 rd rs1 rs2
    | .OR rd rs1 rs2 => encode16Alu 2#2 rd rs1 rs2
    | .AND rd rs1 rs2 => encode16Alu 3#2 rd rs1 rs2
    | .EBREAK => some 0x9002#16
    | _ => none

/-- Encode `ins` as 16-bit compressed when `rvc = true` and `encode16` succeeds, otherwise fall
back to 32-bit `encode32` split into little-endian halfwords `[lo16, hi16]`. -/
def encodeHalfwordsWithRvc (x : Xlen) (rvc : Bool) (ins : Instr) : Option (List (BitVec 16)) :=
  if rvc then
    match encode16 x ins with
    | some h => some [h]
    | none => (encode32 x ins).map fun w => [w.extractLsb' 0 16, w.extractLsb' 16 16]
  else
    (encode32 x ins).map fun w => [w.extractLsb' 0 16, w.extractLsb' 16 16]

/-- Auto-compressing RV32IMC halfword encoder (tries `encode16`, falls back to `encode32`). -/
def encodeHalfwords (x : Xlen) (ins : Instr) : Option (List (BitVec 16)) :=
  encodeHalfwordsWithRvc x true ins

/-- Decode a mixed 16-bit/32-bit little-endian halfword stream into instructions. -/
def decodeHalfwordStream (x : Xlen) : List (BitVec 16) → Option (List Instr)
  | [] => some []
  | [lo] =>
    if lo.extractLsb' 0 2 == 3#2 then none
    else (decode16 x lo).map fun ins => [ins]
  | lo :: hi :: rest =>
    if lo.extractLsb' 0 2 == 3#2 then do
      let ins ← decode32 x (hi ++ lo)
      let tail ← decodeHalfwordStream x rest
      some (ins :: tail)
    else do
      let ins ← decode16 x lo
      let tail ← decodeHalfwordStream x (hi :: rest)
      some (ins :: tail)

/-- Encode a list of instructions into a mixed 16-bit/32-bit halfword stream. -/
def encodeProgramHalfwords (x : Xlen) : List Instr → Option (List (BitVec 16))
  | [] => some []
  | ins :: rest => do
    let hws ← encodeHalfwords x ins
    let tail ← encodeProgramHalfwords x rest
    some (hws ++ tail)

/-! ## BitVec & Register Helper Lemmas (`<= std3`) -/

private theorem reg_beq_iff (a b : Reg) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem reg_bne_iff (a b : Reg) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem reg_toBitVec5_eq_zero_iff (r : Reg) : r.toBitVec5 = 0#5 ↔ r = .x0 := by
  cases r <;> decide

private theorem reg_toBitVec5_eq_two_iff (r : Reg) : r.toBitVec5 = 2#5 ↔ r = .x2 := by
  cases r <;> decide

private theorem reg_toBitVec5_of_prime {r : Reg} {p : BitVec 3} (h : r.toPrime? = some p) :
    r.toBitVec5 = 1#2 ++ p := by
  cases r <;> simp [Reg.toPrime?] at h <;> subst h <;> decide

private theorem getElem_eq_getLsbD {w : Nat} (x : BitVec w) (k : Nat) (hk : k < w) :
    x[k] = x.getLsbD k :=
  (BitVec.getLsbD_eq_getElem hk).symm

private theorem extract_append_lo {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' 0 n = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_append, hi]

private theorem extract_append_hi {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' n m = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hge : ¬(n + i < n) := by omega
  simp [BitVec.getLsbD_append, hi, hge]

private theorem extract_append_lt {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (h : s + len ≤ n) : (a ++ b).extractLsb' s len = b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : s + i < n := by omega
  simp [BitVec.getLsbD_append, hi, hlt]

local macro "bv_extract" id:ident : tactic =>
  `(tactic| (
    unfold $id:ident
    repeat first
      | rw [extract_append_lo]
      | rw [extract_append_hi]
      | rw [extract_append_lt _ _ (by omega)]))

private theorem int64_toBitVec_getElem_false_of_mod {i : Int64} {k : Nat}
    (hk : 1 ≤ k) (hk64 : k ≤ 64) (hmod : i.toInt % (2 ^ k : Int) = 0)
    (j : Nat) (hj : j < k) : i.toBitVec[j]'(by omega) = false := by
  have hnat : i.toBitVec.toNat % 2 ^ k = 0 := by
    have htoInt : i.toInt = i.toBitVec.toInt := rfl
    rw [htoInt, BitVec.toInt_eq_toNat_cond] at hmod
    have hpowNat : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hpowInt : ((2 ^ 64 : Nat) : Int) =
        ((2 ^ k : Nat) : Int) * ((2 ^ (64 - k) : Nat) : Int) := by
      exact_mod_cast hpowNat
    have hcast : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by simp
    split at hmod
    · exact Int.ofNat_eq_zero.mp (by simpa [Int.natCast_emod, hcast] using hmod)
    · rw [← hcast, hpowInt, Int.sub_mul_emod_self_left] at hmod
      exact Int.ofNat_eq_zero.mp (by simpa [Int.natCast_emod] using hmod)
  have hmodj : i.toBitVec.toNat % 2 ^ (j + 1) = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega))
      (Nat.dvd_of_mod_eq_zero hnat))
  have hdiv : i.toBitVec.toNat / 2 ^ j % 2 = 0 := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmodj
    rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ j),
      Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
    omega
  rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  rfl

private theorem toInt_extractLsb'_eq {n : Nat} (hn1 : 1 ≤ n) (hn64 : n ≤ 64) (i : Int64)
    (hlo : -(2 ^ (n - 1) : Int) ≤ i.toInt) (hhi : i.toInt < (2 ^ (n - 1) : Int)) :
    (i.toBitVec.extractLsb' 0 n).toInt = i.toInt := by
  have hbv : i.toBitVec.toInt = i.toInt := rfl
  rw [BitVec.toInt_eq_toNat_cond] at hbv
  rw [BitVec.toInt_eq_toNat_cond, show (i.toBitVec.extractLsb' 0 n).toNat =
    i.toBitVec.toNat % 2 ^ n by simp [BitVec.extractLsb']]
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h1 : 2 ^ n = 2 ^ ((n - 1) + 1) := by
      congr 1
      omega
    rw [h1, Nat.pow_succ, Nat.mul_comm]
  have hpow2Int : ((2 ^ n : Nat) : Int) = 2 * (2 ^ (n - 1) : Int) := by
    have := congrArg (Nat.cast (R := Int)) hpow2
    simpa using this
  have hhalf : ((2 ^ (n - 1) : Nat) : Int) = (2 ^ (n - 1) : Int) := by simp
  split at hbv
  · rw [Nat.mod_eq_of_lt (by omega : i.toBitVec.toNat < 2 ^ n)]
    split <;> omega
  · have hlt64 : i.toBitVec.toNat < 2 ^ 64 := i.toBitVec.isLt
    have hpow64 : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hle64 : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hn64
    have hge2 : 2 ^ 64 - 2 ^ n ≤ i.toBitVec.toNat := by omega
    have hlt2 : i.toBitVec.toNat - (2 ^ 64 - 2 ^ n) < 2 ^ n := by omega
    have hmod : i.toBitVec.toNat % 2 ^ n = i.toBitVec.toNat - (2 ^ 64 - 2 ^ n) := by
      have h1 : 1 ≤ 2 ^ (64 - n) := Nat.one_le_pow _ _ (by omega)
      have hmul : 2 ^ n * (2 ^ (64 - n) - 1) = 2 ^ 64 - 2 ^ n := by
        rw [Nat.mul_sub, Nat.mul_one, ← hpow64]
      have hrew : i.toBitVec.toNat =
          (i.toBitVec.toNat - (2 ^ 64 - 2 ^ n)) + 2 ^ n * (2 ^ (64 - n) - 1) := by omega
      calc i.toBitVec.toNat % 2 ^ n
        _ = ((i.toBitVec.toNat - (2 ^ 64 - 2 ^ n)) + 2 ^ n * (2 ^ (64 - n) - 1)) % 2 ^ n :=
            congrArg (· % 2 ^ n) hrew
        _ = (i.toBitVec.toNat - (2 ^ 64 - 2 ^ n)) % 2 ^ n := Nat.add_mul_mod_self_left _ _ _
        _ = i.toBitVec.toNat - (2 ^ 64 - 2 ^ n) := Nat.mod_eq_of_lt hlt2
    rw [hmod]
    split <;> omega

private theorem signExtend_extractLsb'_eq_extractLsb' {k m : Nat} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hm : m ≤ 64) (i : Int64)
    (hlo : -(2 ^ (k - 1) : Int) ≤ i.toInt) (hhi : i.toInt < (2 ^ (k - 1) : Int)) :
    (i.toBitVec.extractLsb' 0 k).signExtend m = i.toBitVec.extractLsb' 0 m := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le hkm]
  have hpow : (2 ^ (k - 1) : Int) ≤ 2 ^ (m - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  rw [toInt_extractLsb'_eq hk (by omega) i hlo hhi,
    toInt_extractLsb'_eq (by omega) hm i (by omega) (by omega)]

private theorem zeroExtend_extractLsb'_eq_extractLsb' {k m : Nat} (hkm : k ≤ m)
    (i : Int64) (hlo : (0 : Int) ≤ i.toInt) (hhi : i.toInt < (2 ^ k : Int)) :
    (0#(m - k) ++ i.toBitVec.extractLsb' 0 k).cast (by omega) = i.toBitVec.extractLsb' 0 m := by
  apply BitVec.eq_of_toNat_eq
  have htoNat : i.toBitVec.toNat = i.toInt.toNat := by
    have hbv : i.toBitVec.toInt = i.toInt := rfl
    rw [BitVec.toInt_eq_toNat_cond] at hbv
    split at hbv <;> omega
  have hpowCast : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by simp
  have hlt : i.toBitVec.toNat < 2 ^ k := by omega
  have hltm : i.toBitVec.toNat < 2 ^ m :=
    Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hkm)
  simp [BitVec.toNat_append, BitVec.extractLsb', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hltm]

private theorem extract_zero_low_bit {k : Nat} {i : Int64} {u : BitVec k}
    (hu : i.toBitVec.extractLsb' 0 k = u) {j : Nat} (hj : j < k) (hj64 : j < 64)
    (h0 : i.toBitVec[j]'hj64 = false) : u.getLsbD j = false := by
  rw [← hu, BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_eq_getElem hj64]
  simp [hj, h0]

/-! ## Per-Format `expandRvc` Expansion Lemmas -/

private theorem expandRvc_encCAddi4spn (rdp : BitVec 3) (i : Int64) (hf : fitsAddi4spn i = true) :
    expandRvc .RV32 (encCAddi4spn rdp (i.toBitVec.extractLsb' 0 10)) =
      some (encI (i.toBitVec.extractLsb' 0 12) 2#5 0#3 (1#2 ++ rdp) opImm) := by
  simp only [fitsAddi4spn, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨hlo, hhi⟩, hmod⟩
  generalize hu : i.toBitVec.extractLsb' 0 10 = u
  have hu0b : u.getLsbD 0 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 2) (by omega) (by omega) hmod 0 (by omega))
  have hu1b : u.getLsbD 1 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 2) (by omega) (by omega) hmod 1 (by omega))
  have hnz : (encCAddi4spn rdp u).extractLsb' 5 8 ≠ 0#8 := by
    intro hzero
    have hsub : ∀ p, p < 8 → ((encCAddi4spn rdp u).extractLsb' 5 8).getLsbD p = false := by
      intro p _
      rw [hzero]
      simp
    have hu0 : u = 0#10 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit : ∀ p (hp : p < 8),
          ((encCAddi4spn rdp u).extractLsb' 5 8).getLsbD p = false := hsub
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
          j = 8 ∨ j = 9) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu0b
      · exact hu1b
      · have h := hbit 1 (by omega)
        simp only [encCAddi4spn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h
        simpa using h
      · have h := hbit 0 (by omega)
        simp only [encCAddi4spn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h
        simpa using h
      · have h := hbit 6 (by omega)
        simp only [encCAddi4spn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h
        simpa using h
      · have h := hbit 7 (by omega)
        simp only [encCAddi4spn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h
        simpa using h
      · have h := hbit 2 (by omega)
        simp only [encCAddi4spn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h
        simpa using h
      · have h := hbit 3 (by omega)
        simp only [encCAddi4spn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h
        simpa using h
      · have h := hbit 4 (by omega)
        simp only [encCAddi4spn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h
        simpa using h
      · have h := hbit 5 (by omega)
        simp only [encCAddi4spn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] at h
        simpa using h
    have htoNat : i.toBitVec.toNat = i.toInt.toNat := by
      have hbv : i.toBitVec.toInt = i.toInt := rfl
      rw [BitVec.toInt_eq_toNat_cond] at hbv
      split at hbv <;> omega
    have huNat : u.toNat = i.toBitVec.toNat := by
      rw [← hu]
      simp [BitVec.extractLsb', Nat.mod_eq_of_lt (by omega : i.toBitVec.toNat < 1024)]
    rw [hu0] at huNat
    simp at huNat
    omega
  have hop : (encCAddi4spn rdp u).extractLsb' 0 2 = 0#2 := by bv_extract encCAddi4spn
  have hf3 : (encCAddi4spn rdp u).extractLsb' 13 3 = 0#3 := by bv_extract encCAddi4spn
  have hrdp : (encCAddi4spn rdp u).extractLsb' 2 3 = rdp := by bv_extract encCAddi4spn
  have hleg : rvcLegal (encCAddi4spn rdp u) = true := by
    unfold rvcLegal
    simp [hop, hf3, hnz]
  have himm : 0#2 ++ ((encCAddi4spn rdp u).extractLsb' 7 4 ++
      ((encCAddi4spn rdp u).extractLsb' 11 2 ++
        ((encCAddi4spn rdp u).extractLsb' 5 1 ++ ((encCAddi4spn rdp u).extractLsb' 6 1 ++ 0#2)))) =
      i.toBitVec.extractLsb' 0 12 := by
    rw [← zeroExtend_extractLsb'_eq_extractLsb' (k := 10) (m := 12) (by omega)
      i (by omega) (by omega), hu]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [encCAddi4spn, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    · simpa [hu0b]
    · simpa [hu1b]
    all_goals simp
  unfold expandRvc
  simp [hleg, hop, hf3, hrdp, himm]

private theorem expandRvc_encCLwSw (f3 : BitVec 3) (hf3 : f3 = 2#3 ∨ f3 = 6#3)
    (rs1p r2p : BitVec 3) (i : Int64) (hf : fitsLwSwOff i = true) :
    expandRvc .RV32 (encCLwSw f3 rs1p r2p (i.toBitVec.extractLsb' 0 7)) =
      some (if f3 == 2#3 then
        encI (i.toBitVec.extractLsb' 0 12) (1#2 ++ rs1p) 2#3 (1#2 ++ r2p) opLoad
      else
        encS (i.toBitVec.extractLsb' 0 12) (1#2 ++ r2p) (1#2 ++ rs1p) 2#3 opStore) := by
  simp only [fitsLwSwOff, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨hlo, hhi⟩, hmod⟩
  generalize hu : i.toBitVec.extractLsb' 0 7 = u
  have hu0b : u.getLsbD 0 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 2) (by omega) (by omega) hmod 0 (by omega))
  have hu1b : u.getLsbD 1 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 2) (by omega) (by omega) hmod 1 (by omega))
  have hop : (encCLwSw f3 rs1p r2p u).extractLsb' 0 2 = 0#2 := by bv_extract encCLwSw
  have hf3e : (encCLwSw f3 rs1p r2p u).extractLsb' 13 3 = f3 := by bv_extract encCLwSw
  have hrs1 : (encCLwSw f3 rs1p r2p u).extractLsb' 7 3 = rs1p := by bv_extract encCLwSw
  have hrs2 : (encCLwSw f3 rs1p r2p u).extractLsb' 2 3 = r2p := by bv_extract encCLwSw
  have hleg : rvcLegal (encCLwSw f3 rs1p r2p u) = true := by
    unfold rvcLegal
    rcases hf3 with rfl | rfl <;> simp [hop, hf3e]
  have himm : 0#5 ++ ((encCLwSw f3 rs1p r2p u).extractLsb' 5 1 ++
      ((encCLwSw f3 rs1p r2p u).extractLsb' 10 3 ++
        ((encCLwSw f3 rs1p r2p u).extractLsb' 6 1 ++ 0#2))) =
      i.toBitVec.extractLsb' 0 12 := by
    rw [← zeroExtend_extractLsb'_eq_extractLsb' (k := 7) (m := 12) (by omega) i hlo hhi, hu]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [encCLwSw, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    · simpa [hu0b]
    · simpa [hu1b]
    all_goals simp
  unfold expandRvc
  rcases hf3 with rfl | rfl <;> simp [hleg, hop, hf3e, hrs1, hrs2, himm]

private theorem ci1_fields (f3 : BitVec 3) (rd : BitVec 5) (imm6 : BitVec 6) :
    (encCI1 f3 rd imm6).extractLsb' 0 2 = 1#2 ∧
    (encCI1 f3 rd imm6).extractLsb' 13 3 = f3 ∧
    (encCI1 f3 rd imm6).extractLsb' 7 5 = rd ∧
    (encCI1 f3 rd imm6).extractLsb' 12 1 ++ (encCI1 f3 rd imm6).extractLsb' 2 5 = imm6 := by
  refine ⟨by bv_extract encCI1, by bv_extract encCI1, by bv_extract encCI1, ?_⟩
  have hb12 : (encCI1 f3 rd imm6).extractLsb' 12 1 = imm6.extractLsb' 5 1 := by bv_extract encCI1
  have hrs2 : (encCI1 f3 rd imm6).extractLsb' 2 5 = imm6.extractLsb' 0 5 := by bv_extract encCI1
  rw [hb12, hrs2]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> simp_all <;> omega

private theorem expandRvc_encCI1_addi_li (f3 : BitVec 3) (hf3 : f3 = 0#3 ∨ f3 = 2#3)
    (rd : BitVec 5) (i : Int64) (hf : fitsSigned6 i = true) :
    expandRvc .RV32 (encCI1 f3 rd (i.toBitVec.extractLsb' 0 6)) =
      some (encI (i.toBitVec.extractLsb' 0 12) (if f3 == 0#3 then rd else 0#5) 0#3 rd opImm) := by
  simp only [fitsSigned6, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hop, hf3e, hrd, himm6⟩ := ci1_fields f3 rd (i.toBitVec.extractLsb' 0 6)
  have hse := signExtend_extractLsb'_eq_extractLsb' (k := 6) (m := 12) (by omega) (by omega)
    (by omega) i hf.1 hf.2
  have hleg : rvcLegal (encCI1 f3 rd (i.toBitVec.extractLsb' 0 6)) = true := by
    unfold rvcLegal
    rcases hf3 with rfl | rfl <;> simp [hop, hf3e]
  unfold expandRvc
  rcases hf3 with rfl | rfl <;> simp [hleg, hop, hf3e, hrd, himm6, hse]

private theorem expandRvc_encCI1_lui (rd : BitVec 5) (hrd2 : rd ≠ 2#5) (i : Int64)
    (hf : fitsCLuiImm20 i = true) :
    expandRvc .RV32 (encCI1 3#3 rd (i.toBitVec.extractLsb' 0 6)) =
      some (encU (i.toBitVec.extractLsb' 0 20) rd opLui) := by
  simp only [fitsCLuiImm20, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hop, hf3, hrd, himm6⟩ := ci1_fields 3#3 rd (i.toBitVec.extractLsb' 0 6)
  have htoNat : i.toBitVec.toNat = i.toInt.toNat := by
    have hbv : i.toBitVec.toInt = i.toInt := rfl
    rw [BitVec.toInt_eq_toNat_cond] at hbv
    split at hbv <;> omega
  have hnz : i.toBitVec.extractLsb' 0 6 ≠ 0#6 := by
    intro h0
    have hmod : i.toBitVec.toNat % 64 = 0 := by
      have := congrArg BitVec.toNat h0
      simpa [BitVec.extractLsb'] using this
    omega
  have hse : (i.toBitVec.extractLsb' 0 6).signExtend 20 = i.toBitVec.extractLsb' 0 20 := by
    apply BitVec.eq_of_toNat_eq
    have hlt20 : i.toBitVec.toNat < 2 ^ 20 := by omega
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [BitVec.signExtend, BitVec.toInt_eq_toNat_cond, BitVec.extractLsb',
        Nat.mod_eq_of_lt (by omega : i.toBitVec.toNat < 64), Nat.mod_eq_of_lt hlt20]
      split <;> omega
    · have hmod6 : i.toBitVec.toNat % 64 = i.toBitVec.toNat - (2 ^ 20 - 64) := by
        have hrew : i.toBitVec.toNat = (i.toBitVec.toNat - (2 ^ 20 - 64)) + 64 * (2 ^ 14 - 1) := by
          omega
        calc i.toBitVec.toNat % 64
          _ = ((i.toBitVec.toNat - (2 ^ 20 - 64)) + 64 * (2 ^ 14 - 1)) % 64 :=
              congrArg (· % 64) hrew
          _ = (i.toBitVec.toNat - (2 ^ 20 - 64)) % 64 := Nat.add_mul_mod_self_left _ _ _
          _ = i.toBitVec.toNat - (2 ^ 20 - 64) := Nat.mod_eq_of_lt (by omega)
      have hge32 : ¬(2 * (i.toBitVec.toNat - (2 ^ 20 - 64)) < 64) := by omega
      simp [BitVec.signExtend, BitVec.toInt_eq_toNat_cond, BitVec.extractLsb', hmod6,
        Nat.mod_eq_of_lt hlt20, hge32]
      omega
  have hleg : rvcLegal (encCI1 3#3 rd (i.toBitVec.extractLsb' 0 6)) = true := by
    unfold rvcLegal
    simp [hop, hf3, himm6, hnz]
  unfold expandRvc
  simp [hleg, hop, hf3, hrd, hrd2, himm6, hse]

private theorem expandRvc_encCAddi16sp (i : Int64) (hf : fitsAddi16sp i = true) :
    expandRvc .RV32 (encCAddi16sp (i.toBitVec.extractLsb' 0 10)) =
      some (encI (i.toBitVec.extractLsb' 0 12) 2#5 0#3 2#5 opImm) := by
  simp only [fitsAddi16sp, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨⟨hlo, hhi⟩, hne⟩, hmod⟩
  have hlo4 : ∀ j (hj : j < 4), i.toBitVec[j]'(by omega) = false :=
    int64_toBitVec_getElem_false_of_mod (k := 4) (by omega) (by omega) hmod
  generalize hu : i.toBitVec.extractLsb' 0 10 = u
  have hu0b : u.getLsbD 0 = false :=
    extract_zero_low_bit hu (by omega) (by omega) (hlo4 0 (by omega))
  have hu1b : u.getLsbD 1 = false :=
    extract_zero_low_bit hu (by omega) (by omega) (hlo4 1 (by omega))
  have hu2b : u.getLsbD 2 = false :=
    extract_zero_low_bit hu (by omega) (by omega) (hlo4 2 (by omega))
  have hu3b : u.getLsbD 3 = false :=
    extract_zero_low_bit hu (by omega) (by omega) (hlo4 3 (by omega))
  have hop : (encCAddi16sp u).extractLsb' 0 2 = 1#2 := by bv_extract encCAddi16sp
  have hf3 : (encCAddi16sp u).extractLsb' 13 3 = 3#3 := by bv_extract encCAddi16sp
  have hrd : (encCAddi16sp u).extractLsb' 7 5 = 2#5 := by bv_extract encCAddi16sp
  have himm6 : (encCAddi16sp u).extractLsb' 12 1 ++
      ((encCAddi16sp u).extractLsb' 3 2 ++ ((encCAddi16sp u).extractLsb' 5 1 ++
        ((encCAddi16sp u).extractLsb' 2 1 ++ (encCAddi16sp u).extractLsb' 6 1))) =
      u.extractLsb' 4 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [encCAddi16sp, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    all_goals simp
  have hnz : (encCAddi16sp u).extractLsb' 12 1 ++ (encCAddi16sp u).extractLsb' 2 5 ≠ 0#6 := by
    intro hzero
    have hsub : ∀ p, p < 6 →
        ((encCAddi16sp u).extractLsb' 12 1 ++ (encCAddi16sp u).extractLsb' 2 5).getLsbD p =
          false := by
      intro p _
      rw [hzero]
      simp
    have hu0 : u = 0#10 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
          j = 8 ∨ j = 9) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu0b
      · exact hu1b
      · exact hu2b
      · exact hu3b
      · have h := hsub 4 (by omega)
        simp only [encCAddi16sp, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] at h
        simpa using h
      · have h := hsub 0 (by omega)
        simp only [encCAddi16sp, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] at h
        simpa using h
      · have h := hsub 3 (by omega)
        simp only [encCAddi16sp, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] at h
        simpa using h
      · have h := hsub 1 (by omega)
        simp only [encCAddi16sp, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] at h
        simpa using h
      · have h := hsub 2 (by omega)
        simp only [encCAddi16sp, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] at h
        simpa using h
      · have h := hsub 5 (by omega)
        simp only [encCAddi16sp, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] at h
        simpa using h
    have hse := signExtend_extractLsb'_eq_extractLsb' (k := 10) (m := 64) (by omega) (by omega)
      (by omega) i hlo hhi
    have h64 : i.toBitVec.extractLsb' 0 64 = i.toBitVec := by
      apply BitVec.eq_of_getElem_eq
      intro j hj
      simp
    rw [hu, hu0, h64] at hse
    have hi0 : i.toBitVec = 0#64 := by simpa using hse.symm
    have : i.toInt = 0 := by
      show i.toBitVec.toInt = 0
      rw [hi0]
      rfl
    exact hne this
  have hleg : rvcLegal (encCAddi16sp u) = true := by
    unfold rvcLegal
    simp [hop, hf3, hnz]
  have himm : BitVec.signExtend 8 (u.extractLsb' 4 6) ++ 0#4 = i.toBitVec.extractLsb' 0 12 := by
    rw [← signExtend_extractLsb'_eq_extractLsb' (k := 10) (m := 12) (by omega) (by omega)
      (by omega) i hlo hhi, hu]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, BitVec.msb_eq_getLsbD_last]
    · simpa [hu0b]
    · simpa [hu1b]
    · simpa [hu2b]
    · simpa [hu3b]
    all_goals simp
  unfold expandRvc
  simp [hleg, hop, hf3, hrd, himm6, himm]

private theorem expandRvc_encCJ (f3 : BitVec 3) (hf3 : f3 = 1#3 ∨ f3 = 5#3)
    (i : Int64) (hf : fitsCJal12 i = true) :
    expandRvc .RV32 (encCJ f3 (i.toBitVec.extractLsb' 0 12)) =
      some (encJ (i.toBitVec.extractLsb' 0 21) (if f3 == 1#3 then 1#5 else 0#5)) := by
  simp only [fitsCJal12, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨hlo, hhi⟩, hmod⟩
  generalize hu : i.toBitVec.extractLsb' 0 12 = u
  have hu0b : u.getLsbD 0 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 1) (by omega) (by omega) hmod 0 (by omega))
  have hop : (encCJ f3 u).extractLsb' 0 2 = 1#2 := by bv_extract encCJ
  have hf3e : (encCJ f3 u).extractLsb' 13 3 = f3 := by bv_extract encCJ
  have hleg : rvcLegal (encCJ f3 u) = true := by
    unfold rvcLegal
    rcases hf3 with rfl | rfl <;> simp [hop, hf3e]
  have himm12 : (encCJ f3 u).extractLsb' 12 1 ++ ((encCJ f3 u).extractLsb' 8 1 ++
      ((encCJ f3 u).extractLsb' 9 2 ++ ((encCJ f3 u).extractLsb' 6 1 ++
        ((encCJ f3 u).extractLsb' 7 1 ++ ((encCJ f3 u).extractLsb' 2 1 ++
          ((encCJ f3 u).extractLsb' 11 1 ++ ((encCJ f3 u).extractLsb' 3 3 ++ 0#1))))))) = u := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [encCJ, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_zero]
    · simpa [hu0b]
    all_goals simp
  have hse : u.signExtend 21 = i.toBitVec.extractLsb' 0 21 := by
    rw [← hu]
    exact signExtend_extractLsb'_eq_extractLsb' (k := 12) (m := 21) (by omega) (by omega)
      (by omega) i hlo hhi
  unfold expandRvc
  rcases hf3 with rfl | rfl <;> simp [hleg, hop, hf3e, himm12, hse]

private theorem expandRvc_encCShiftR (sub : BitVec 2) (hsub : sub = 0#2 ∨ sub = 1#2)
    (rdp : BitVec 3) (sh5 : BitVec 5) :
    expandRvc .RV32 (encCShiftR sub rdp sh5) =
      some (encI ((if sub == 0#2 then 0#7 else 0b0100000#7) ++ sh5)
        (1#2 ++ rdp) 5#3 (1#2 ++ rdp) opImm) := by
  have hop : (encCShiftR sub rdp sh5).extractLsb' 0 2 = 1#2 := by bv_extract encCShiftR
  have hf3 : (encCShiftR sub rdp sh5).extractLsb' 13 3 = 4#3 := by bv_extract encCShiftR
  have hsube : (encCShiftR sub rdp sh5).extractLsb' 10 2 = sub := by bv_extract encCShiftR
  have hrdp : (encCShiftR sub rdp sh5).extractLsb' 7 3 = rdp := by bv_extract encCShiftR
  have hrs2 : (encCShiftR sub rdp sh5).extractLsb' 2 5 = sh5 := by bv_extract encCShiftR
  have hb12d : (encCShiftR sub rdp sh5)[12] = false := by
    rw [getElem_eq_getLsbD]
    simp only [encCShiftR, BitVec.getLsbD_append]
    rfl
  have hleg : rvcLegal (encCShiftR sub rdp sh5) = true := by
    unfold rvcLegal
    simp [hop, hf3, hb12d]
  unfold expandRvc
  rcases hsub with rfl | rfl <;> simp [hleg, hop, hf3, hsube, hrdp, hrs2]

private theorem expandRvc_encCAndi (rdp : BitVec 3) (i : Int64) (hf : fitsSigned6 i = true) :
    expandRvc .RV32 (encCAndi rdp (i.toBitVec.extractLsb' 0 6)) =
      some (encI (i.toBitVec.extractLsb' 0 12) (1#2 ++ rdp) 7#3 (1#2 ++ rdp) opImm) := by
  simp only [fitsSigned6, Bool.and_eq_true, decide_eq_true_eq] at hf
  generalize himm : i.toBitVec.extractLsb' 0 6 = imm6
  have hop : (encCAndi rdp imm6).extractLsb' 0 2 = 1#2 := by bv_extract encCAndi
  have hf3 : (encCAndi rdp imm6).extractLsb' 13 3 = 4#3 := by bv_extract encCAndi
  have hsub : (encCAndi rdp imm6).extractLsb' 10 2 = 2#2 := by bv_extract encCAndi
  have hrdp : (encCAndi rdp imm6).extractLsb' 7 3 = rdp := by bv_extract encCAndi
  have himm6 : (encCAndi rdp imm6).extractLsb' 12 1 ++ (encCAndi rdp imm6).extractLsb' 2 5 =
      imm6 := by
    have h1 : (encCAndi rdp imm6).extractLsb' 12 1 = imm6.extractLsb' 5 1 := by bv_extract encCAndi
    have h2 : (encCAndi rdp imm6).extractLsb' 2 5 = imm6.extractLsb' 0 5 := by bv_extract encCAndi
    rw [h1, h2]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> simp_all <;> omega
  have hleg : rvcLegal (encCAndi rdp imm6) = true := by
    unfold rvcLegal
    simp [hop, hf3, hsub]
  have hse : imm6.signExtend 12 = i.toBitVec.extractLsb' 0 12 := by
    rw [← himm]
    exact signExtend_extractLsb'_eq_extractLsb' (k := 6) (m := 12) (by omega) (by omega)
      (by omega) i hf.1 hf.2
  unfold expandRvc
  simp [hleg, hop, hf3, hsub, hrdp, himm6, hse]

private theorem expandRvc_encCAlu (f2 : BitVec 2) (rdp rs2p : BitVec 3) :
    expandRvc .RV32 (encCAlu f2 rdp rs2p) =
      some (encR (if f2 == 0#2 then 0b0100000#7 else 0#7) (1#2 ++ rs2p) (1#2 ++ rdp)
        (if f2 == 0#2 then 0#3 else if f2 == 1#2 then 4#3 else if f2 == 2#2 then 6#3 else 7#3)
        (1#2 ++ rdp) opReg) := by
  have hop : (encCAlu f2 rdp rs2p).extractLsb' 0 2 = 1#2 := by bv_extract encCAlu
  have hf3 : (encCAlu f2 rdp rs2p).extractLsb' 13 3 = 4#3 := by bv_extract encCAlu
  have hsub : (encCAlu f2 rdp rs2p).extractLsb' 10 2 = 3#2 := by bv_extract encCAlu
  have hrdp : (encCAlu f2 rdp rs2p).extractLsb' 7 3 = rdp := by bv_extract encCAlu
  have hf2e : (encCAlu f2 rdp rs2p).extractLsb' 5 2 = f2 := by bv_extract encCAlu
  have hrs2p : (encCAlu f2 rdp rs2p).extractLsb' 2 3 = rs2p := by bv_extract encCAlu
  have hb12d : (encCAlu f2 rdp rs2p)[12] = false := by
    rw [getElem_eq_getLsbD]
    simp only [encCAlu, BitVec.getLsbD_append]
    rfl
  have hleg : rvcLegal (encCAlu f2 rdp rs2p) = true := by
    unfold rvcLegal
    simp [hop, hf3, hb12d]
  unfold expandRvc
  simp [hleg, hop, hf3, hsub, hrdp, hf2e, hrs2p]

private theorem expandRvc_encCB (f3 : BitVec 3) (hf3 : f3 = 6#3 ∨ f3 = 7#3)
    (rs1p : BitVec 3) (i : Int64) (hf : fitsCBranch9 i = true) :
    expandRvc .RV32 (encCB f3 rs1p (i.toBitVec.extractLsb' 0 9)) =
      some (encB (i.toBitVec.extractLsb' 0 13) 0#5 (1#2 ++ rs1p)
        (if f3 == 6#3 then 0#3 else 1#3)) := by
  simp only [fitsCBranch9, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨hlo, hhi⟩, hmod⟩
  generalize hu : i.toBitVec.extractLsb' 0 9 = u
  have hu0b : u.getLsbD 0 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 1) (by omega) (by omega) hmod 0 (by omega))
  have hop : (encCB f3 rs1p u).extractLsb' 0 2 = 1#2 := by bv_extract encCB
  have hf3e : (encCB f3 rs1p u).extractLsb' 13 3 = f3 := by bv_extract encCB
  have hrs1 : (encCB f3 rs1p u).extractLsb' 7 3 = rs1p := by bv_extract encCB
  have hleg : rvcLegal (encCB f3 rs1p u) = true := by
    unfold rvcLegal
    rcases hf3 with rfl | rfl <;> simp [hop, hf3e]
  have himm9 : (encCB f3 rs1p u).extractLsb' 12 1 ++ ((encCB f3 rs1p u).extractLsb' 5 2 ++
      ((encCB f3 rs1p u).extractLsb' 2 1 ++ ((encCB f3 rs1p u).extractLsb' 10 2 ++
        ((encCB f3 rs1p u).extractLsb' 3 2 ++ 0#1)))) = u := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [encCB, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_zero]
    · simpa [hu0b]
    all_goals simp
  have hse : u.signExtend 13 = i.toBitVec.extractLsb' 0 13 := by
    rw [← hu]
    exact signExtend_extractLsb'_eq_extractLsb' (k := 9) (m := 13) (by omega) (by omega)
      (by omega) i hlo hhi
  unfold expandRvc
  rcases hf3 with rfl | rfl <;> simp [hleg, hop, hf3e, hrs1, himm9, hse]

private theorem expandRvc_encCSlli (rd : BitVec 5) (sh5 : BitVec 5) :
    expandRvc .RV32 (encCSlli rd sh5) = some (encI (0#7 ++ sh5) rd 1#3 rd opImm) := by
  have hop : (encCSlli rd sh5).extractLsb' 0 2 = 2#2 := by bv_extract encCSlli
  have hf3 : (encCSlli rd sh5).extractLsb' 13 3 = 0#3 := by bv_extract encCSlli
  have hrd : (encCSlli rd sh5).extractLsb' 7 5 = rd := by bv_extract encCSlli
  have hrs2 : (encCSlli rd sh5).extractLsb' 2 5 = sh5 := by bv_extract encCSlli
  have hb12d : (encCSlli rd sh5)[12] = false := by
    rw [getElem_eq_getLsbD]
    simp only [encCSlli, BitVec.getLsbD_append]
    rfl
  have hleg : rvcLegal (encCSlli rd sh5) = true := by
    unfold rvcLegal
    simp [hop, hf3, hb12d]
  unfold expandRvc
  simp [hleg, hop, hf3, hrd, hrs2]

private theorem expandRvc_encCLwsp (rd : BitVec 5) (hrd0 : rd ≠ 0#5) (i : Int64)
    (hf : fitsLwspSwspOff i = true) :
    expandRvc .RV32 (encCLwsp rd (i.toBitVec.extractLsb' 0 8)) =
      some (encI (i.toBitVec.extractLsb' 0 12) 2#5 2#3 rd opLoad) := by
  simp only [fitsLwspSwspOff, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨hlo, hhi⟩, hmod⟩
  generalize hu : i.toBitVec.extractLsb' 0 8 = u
  have hu0b : u.getLsbD 0 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 2) (by omega) (by omega) hmod 0 (by omega))
  have hu1b : u.getLsbD 1 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 2) (by omega) (by omega) hmod 1 (by omega))
  have hop : (encCLwsp rd u).extractLsb' 0 2 = 2#2 := by bv_extract encCLwsp
  have hf3 : (encCLwsp rd u).extractLsb' 13 3 = 2#3 := by bv_extract encCLwsp
  have hrd : (encCLwsp rd u).extractLsb' 7 5 = rd := by bv_extract encCLwsp
  have hleg : rvcLegal (encCLwsp rd u) = true := by
    unfold rvcLegal
    simp [hop, hf3, hrd, hrd0]
  have himm : 0#4 ++ ((encCLwsp rd u).extractLsb' 2 2 ++
      ((encCLwsp rd u).extractLsb' 12 1 ++ ((encCLwsp rd u).extractLsb' 4 3 ++ 0#2))) =
      i.toBitVec.extractLsb' 0 12 := by
    rw [← zeroExtend_extractLsb'_eq_extractLsb' (k := 8) (m := 12) (by omega) i hlo hhi, hu]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [encCLwsp, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    · simpa [hu0b]
    · simpa [hu1b]
    all_goals simp
  unfold expandRvc
  simp [hleg, hop, hf3, hrd, himm]

private theorem expandRvc_encCR (b12 : BitVec 1) (rd rs2 : BitVec 5)
    (hok : b12 = 1#1 ∨ rs2 ≠ 0#5 ∨ rd ≠ 0#5) :
    expandRvc .RV32 (encCR b12 rd rs2) =
      some (if rs2 == 0#5 then
        if b12 != 0#1 then
          if rd != 0#5 then encI 0#12 rd 0#3 1#5 opJalr else 0x00100073#32
        else encI 0#12 rd 0#3 0#5 opJalr
      else encR 0#7 rs2 (if b12 != 0#1 then rd else 0#5) 0#3 rd opReg) := by
  have hop : (encCR b12 rd rs2).extractLsb' 0 2 = 2#2 := by bv_extract encCR
  have hf3 : (encCR b12 rd rs2).extractLsb' 13 3 = 4#3 := by bv_extract encCR
  have hb12 : (encCR b12 rd rs2).extractLsb' 12 1 = b12 := by bv_extract encCR
  have hrd : (encCR b12 rd rs2).extractLsb' 7 5 = rd := by bv_extract encCR
  have hrs2 : (encCR b12 rd rs2).extractLsb' 2 5 = rs2 := by bv_extract encCR
  have hb12d : (encCR b12 rd rs2)[12] = b12[0] := by
    rw [getElem_eq_getLsbD, getElem_eq_getLsbD]
    simp only [encCR, BitVec.getLsbD_append]
    simp
  have hleg : rvcLegal (encCR b12 rd rs2) = true := by
    unfold rvcLegal
    rcases hok with rfl | hne | hne
    · simp [hop, hf3, hb12d]
    · simp [hop, hf3, hrs2, hne]
    · simp [hop, hf3, hrd, hne]
  unfold expandRvc
  simp [hleg, hop, hf3, hb12, hrd, hrs2]

private theorem expandRvc_encCSwsp (rs2 : BitVec 5) (i : Int64)
    (hf : fitsLwspSwspOff i = true) :
    expandRvc .RV32 (encCSwsp rs2 (i.toBitVec.extractLsb' 0 8)) =
      some (encS (i.toBitVec.extractLsb' 0 12) rs2 2#5 2#3 opStore) := by
  simp only [fitsLwspSwspOff, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨hlo, hhi⟩, hmod⟩
  generalize hu : i.toBitVec.extractLsb' 0 8 = u
  have hu0b : u.getLsbD 0 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 2) (by omega) (by omega) hmod 0 (by omega))
  have hu1b : u.getLsbD 1 = false := extract_zero_low_bit hu (by omega) (by omega)
    (int64_toBitVec_getElem_false_of_mod (k := 2) (by omega) (by omega) hmod 1 (by omega))
  have hop : (encCSwsp rs2 u).extractLsb' 0 2 = 2#2 := by bv_extract encCSwsp
  have hf3 : (encCSwsp rs2 u).extractLsb' 13 3 = 6#3 := by bv_extract encCSwsp
  have hrs2 : (encCSwsp rs2 u).extractLsb' 2 5 = rs2 := by bv_extract encCSwsp
  have hleg : rvcLegal (encCSwsp rs2 u) = true := by
    unfold rvcLegal
    simp [hop, hf3]
  have himm : 0#4 ++ ((encCSwsp rs2 u).extractLsb' 7 2 ++
      ((encCSwsp rs2 u).extractLsb' 9 4 ++ 0#2)) = i.toBitVec.extractLsb' 0 12 := by
    rw [← zeroExtend_extractLsb'_eq_extractLsb' (k := 8) (m := 12) (by omega) i hlo hhi, hu]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [encCSwsp, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    · simpa [hu0b]
    · simpa [hu1b]
    all_goals simp
  unfold expandRvc
  simp [hleg, hop, hf3, hrs2, himm]

/-! ## Range Subsumption Helpers (16-Bit Range → 32-Bit Range) -/

private theorem fitsSigned12_of_fitsSigned6 {i : Int64} (h : fitsSigned6 i = true) :
    fitsSigned12 i = true := by
  simp only [fitsSigned6, fitsSigned12, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem fitsSigned12_of_fitsAddi16sp {i : Int64} (h : fitsAddi16sp i = true) :
    fitsSigned12 i = true := by
  simp only [fitsAddi16sp, fitsSigned12, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem fitsSigned12_of_fitsAddi4spn {i : Int64} (h : fitsAddi4spn i = true) :
    fitsSigned12 i = true := by
  simp only [fitsAddi4spn, fitsSigned12, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem fitsSigned12_of_fitsLwSwOff {i : Int64} (h : fitsLwSwOff i = true) :
    fitsSigned12 i = true := by
  simp only [fitsLwSwOff, fitsSigned12, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem fitsSigned12_of_fitsLwspSwspOff {i : Int64} (h : fitsLwspSwspOff i = true) :
    fitsSigned12 i = true := by
  simp only [fitsLwspSwspOff, fitsSigned12, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem fitsImm20_of_fitsCLuiImm20 {i : Int64} (h : fitsCLuiImm20 i = true) :
    fitsImm20 i = true := by
  simp only [fitsCLuiImm20, fitsImm20, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem fitsJal21_of_fitsCJal12 {i : Int64} (h : fitsCJal12 i = true) :
    fitsJal21 i = true := by
  simp only [fitsCJal12, fitsJal21, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem fitsBranch13_of_fitsCBranch9 {i : Int64} (h : fitsCBranch9 i = true) :
    fitsBranch13 i = true := by
  simp only [fitsCBranch9, fitsBranch13, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-! ## Core Round-Trip Theorems (`<= std3`) -/

/-- Every 16-bit halfword emitted by `encode16` expands via `expandRvc` to the exact 32-bit
word emitted by `encode32`. -/
theorem expandRvc_encode16 (x : Xlen) (ins : Instr) (h : BitVec 16)
    (he : encode16 x ins = some h) :
    ∃ w : BitVec 32, expandRvc x h = some w ∧ encode32 x ins = some w := by
  cases x with
  | RV64 => simp [encode16] at he
  | RV32 =>
    rcases ins with ⟨op⟩
    cases op
    all_goals try simp [encode16, encode16Addi, encode16Lw, encode16Sw, encode16Alu,
      encode16Branch, encode16ShiftR, reg_beq_iff, reg_bne_iff] at he
    case ADDI rd rs1 imm =>
      cases imm
      all_goals try simp at he
      rename_i i
      split at he
      · rcases ‹(rd = .x0 ∧ rs1 = .x0) ∧ i.toBitVec = 0#64› with ⟨⟨rfl, rfl⟩, hi0⟩
        have : i = 0 := Int64.toBitVec_inj.mp hi0
        subst this
        injection he with he
        subst he
        exact ⟨encI 0#12 0#5 0#3 0#5 opImm, by decide, by decide⟩
      · split at he
        · rcases ‹((rd = rs1 ∧ rd ≠ .x0) ∧ fitsSigned6 i = true) ∧ ¬i.toBitVec = 0#64› with
            ⟨⟨⟨rfl, _⟩, hf6⟩, _⟩
          injection he with he
          subst he
          exact ⟨_, by simpa using expandRvc_encCI1_addi_li 0#3 (Or.inl rfl) rd.toBitVec5 i hf6,
            by simp [encode32, encodeImm12, fitsSigned12_of_fitsSigned6 hf6]⟩
        · split at he
          · rcases ‹(rd = .x2 ∧ rs1 = .x2) ∧ fitsAddi16sp i = true› with ⟨⟨rfl, rfl⟩, hf16⟩
            injection he with he
            subst he
            exact ⟨_, expandRvc_encCAddi16sp i hf16, by
              simp [encode32, encodeImm12, fitsSigned12_of_fitsAddi16sp hf16]
              rfl⟩
          · split at he
            · rcases ‹(rs1 = .x0 ∧ rd ≠ .x0) ∧ fitsSigned6 i = true› with ⟨⟨rfl, _⟩, hf6⟩
              injection he with he
              subst he
              exact ⟨_, by simpa using expandRvc_encCI1_addi_li 2#3 (Or.inr rfl) rd.toBitVec5 i hf6,
                by
                  simp [encode32, encodeImm12, fitsSigned12_of_fitsSigned6 hf6]
                  rfl⟩
            · split at he
              · rcases ‹rs1 = .x2 ∧ fitsAddi4spn i = true› with ⟨rfl, hf4⟩
                cases hp : rd.toPrime? with
                | none => simp [hp] at he
                | some rdp =>
                  simp [hp] at he
                  subst he
                  exact ⟨_, expandRvc_encCAddi4spn rdp i hf4, by
                    simp [encode32, encodeImm12, fitsSigned12_of_fitsAddi4spn hf4,
                      reg_toBitVec5_of_prime hp]
                    rfl⟩
              · simp at he
    case LUI rd imm =>
      cases imm
      all_goals try simp at he
      rename_i i
      rcases he with ⟨⟨⟨_, hrd2⟩, hfl⟩, rfl⟩
      have hrd2' : rd.toBitVec5 ≠ 2#5 := fun h => hrd2 ((reg_toBitVec5_eq_two_iff rd).mp h)
      exact ⟨_, expandRvc_encCI1_lui rd.toBitVec5 hrd2' i hfl, by
        simp [encode32, encodeImm20, fitsImm20_of_fitsCLuiImm20 hfl]⟩
    case JAL rd target =>
      cases target
      all_goals try simp at he
      rename_i i
      split at he
      · rcases ‹rd = .x1 ∧ fitsCJal12 i = true› with ⟨rfl, hfj⟩
        injection he with he
        subst he
        exact ⟨_, by simpa using expandRvc_encCJ 1#3 (Or.inl rfl) i hfj, by
          simp [encode32, encodeJal21, fitsJal21_of_fitsCJal12 hfj]
          rfl⟩
      · split at he
        · rcases ‹rd = .x0 ∧ fitsCJal12 i = true› with ⟨rfl, hfj⟩
          injection he with he
          subst he
          exact ⟨_, by simpa using expandRvc_encCJ 5#3 (Or.inr rfl) i hfj, by
            simp [encode32, encodeJal21, fitsJal21_of_fitsCJal12 hfj]
            rfl⟩
        · simp at he
    case JALR rd rs1 off =>
      cases off
      all_goals try simp at he
      rename_i i
      rcases he with ⟨⟨hi0, hrs1⟩, he⟩
      have : i = 0 := Int64.toBitVec_inj.mp hi0
      subst this
      have hrs1' : rs1.toBitVec5 ≠ 0#5 := fun h => hrs1 ((reg_toBitVec5_eq_zero_iff rs1).mp h)
      split at he
      · subst ‹rd = .x0›
        injection he with he
        subst he
        exact ⟨_, by simpa using expandRvc_encCR 0#1 rs1.toBitVec5 0#5 (Or.inr (Or.inr hrs1')), by
          simp [encode32, encodeImm12, fitsSigned12]
          rfl⟩
      · split at he
        · subst ‹rd = .x1›
          injection he with he
          subst he
          exact ⟨_, by simpa [hrs1'] using expandRvc_encCR 1#1 rs1.toBitVec5 0#5 (Or.inl rfl), by
            simp [encode32, encodeImm12, fitsSigned12]
            rfl⟩
        · simp at he
    case BEQ rs1 rs2 target =>
      cases target
      all_goals try simp at he
      rename_i i
      rcases he with ⟨⟨rfl, hfb⟩, he⟩
      cases hp : rs1.toPrime? with
      | none => simp [hp] at he
      | some rs1p =>
        simp [hp] at he
        subst he
        exact ⟨_, by simpa using expandRvc_encCB 6#3 (Or.inl rfl) rs1p i hfb, by
          simp [encode32, encodeBranch13, fitsBranch13_of_fitsCBranch9 hfb,
            reg_toBitVec5_of_prime hp]
          rfl⟩
    case BNE rs1 rs2 target =>
      cases target
      all_goals try simp at he
      rename_i i
      rcases he with ⟨⟨rfl, hfb⟩, he⟩
      cases hp : rs1.toPrime? with
      | none => simp [hp] at he
      | some rs1p =>
        simp [hp] at he
        subst he
        exact ⟨_, by simpa using expandRvc_encCB 7#3 (Or.inr rfl) rs1p i hfb, by
          simp [encode32, encodeBranch13, fitsBranch13_of_fitsCBranch9 hfb,
            reg_toBitVec5_of_prime hp]
          rfl⟩
    case LW rd src =>
      rcases src with ⟨rs1, off⟩
      cases off
      all_goals try simp at he
      rename_i i
      split at he
      · rcases ‹(rs1 = .x2 ∧ rd ≠ .x0) ∧ fitsLwspSwspOff i = true› with ⟨⟨rfl, hrd0⟩, hflw⟩
        injection he with he
        subst he
        have hrd0' : rd.toBitVec5 ≠ 0#5 := fun h => hrd0 ((reg_toBitVec5_eq_zero_iff rd).mp h)
        exact ⟨_, expandRvc_encCLwsp rd.toBitVec5 hrd0' i hflw, by
          simp [encode32, encodeImm12, fitsSigned12_of_fitsLwspSwspOff hflw]
          rfl⟩
      · split at he
        · rename_i _ hflw
          cases hp1 : rs1.toPrime? with
          | none => simp [hp1] at he
          | some rs1p =>
            cases hp2 : rd.toPrime? with
            | none => simp [hp1, hp2] at he
            | some rdp =>
              simp [hp1, hp2] at he
              subst he
              exact ⟨_, by simpa using expandRvc_encCLwSw 2#3 (Or.inl rfl) rs1p rdp i hflw, by
                simp [encode32, encodeImm12, fitsSigned12_of_fitsLwSwOff hflw,
                  reg_toBitVec5_of_prime hp1, reg_toBitVec5_of_prime hp2]⟩
        · simp at he
    case SW rs2 dst =>
      rcases dst with ⟨rs1, off⟩
      cases off
      all_goals try simp at he
      rename_i i
      split at he
      · rcases ‹rs1 = .x2 ∧ fitsLwspSwspOff i = true› with ⟨rfl, hfsw⟩
        injection he with he
        subst he
        exact ⟨_, expandRvc_encCSwsp rs2.toBitVec5 i hfsw, by
          simp [encode32, encodeImm12, fitsSigned12_of_fitsLwspSwspOff hfsw]
          rfl⟩
      · split at he
        · rename_i _ hfsw
          cases hp1 : rs1.toPrime? with
          | none => simp [hp1] at he
          | some rs1p =>
            cases hp2 : rs2.toPrime? with
            | none => simp [hp1, hp2] at he
            | some rs2p =>
              simp [hp1, hp2] at he
              subst he
              exact ⟨_, by simpa using expandRvc_encCLwSw 6#3 (Or.inr rfl) rs1p rs2p i hfsw, by
                simp [encode32, encodeImm12, fitsSigned12_of_fitsLwSwOff hfsw,
                  reg_toBitVec5_of_prime hp1, reg_toBitVec5_of_prime hp2]⟩
        · simp at he
    case ANDI rd rs1 imm =>
      cases imm
      all_goals try simp at he
      rename_i i
      rcases he with ⟨⟨rfl, hf6⟩, he⟩
      cases hp : rd.toPrime? with
      | none => simp [hp] at he
      | some rdp =>
        simp [hp] at he
        subst he
        exact ⟨_, expandRvc_encCAndi rdp i hf6, by
          simp [encode32, encodeImm12, fitsSigned12_of_fitsSigned6 hf6,
            reg_toBitVec5_of_prime hp]⟩
    case SLLI rd rs1 shamt =>
      rcases he with ⟨⟨⟨⟨rfl, _⟩, _⟩, hlt⟩, rfl⟩
      exact ⟨_, expandRvc_encCSlli rd.toBitVec5 (BitVec.ofNat 5 shamt), by simp [encode32, hlt]⟩
    case SRLI rd rs1 shamt =>
      rcases he with ⟨⟨⟨rfl, _⟩, hlt⟩, he⟩
      cases hp : rd.toPrime? with
      | none => simp [hp] at he
      | some rdp =>
        simp [hp] at he
        subst he
        exact ⟨_, by simpa using expandRvc_encCShiftR 0#2 (Or.inl rfl) rdp (BitVec.ofNat 5 shamt),
          by simp [encode32, hlt, reg_toBitVec5_of_prime hp]⟩
    case SRAI rd rs1 shamt =>
      rcases he with ⟨⟨⟨rfl, _⟩, hlt⟩, he⟩
      cases hp : rd.toPrime? with
      | none => simp [hp] at he
      | some rdp =>
        simp [hp] at he
        subst he
        exact ⟨_, by simpa using expandRvc_encCShiftR 1#2 (Or.inr rfl) rdp (BitVec.ofNat 5 shamt),
          by simp [encode32, hlt, reg_toBitVec5_of_prime hp]⟩
    case ADD rd rs1 rs2 =>
      rcases he with ⟨⟨_, hrs2⟩, he⟩
      have hrs2' : rs2.toBitVec5 ≠ 0#5 := fun h => hrs2 ((reg_toBitVec5_eq_zero_iff rs2).mp h)
      split at he
      · subst ‹rs1 = .x0›
        injection he with he
        subst he
        have hcr := expandRvc_encCR 0#1 rd.toBitVec5 rs2.toBitVec5 (Or.inr (Or.inl hrs2'))
        exact ⟨_, by simpa [hrs2'] using hcr, by
          simp [encode32]
          rfl⟩
      · split at he
        · subst ‹rs1 = rd›
          injection he with he
          subst he
          have hcr := expandRvc_encCR 1#1 rs1.toBitVec5 rs2.toBitVec5 (Or.inl rfl)
          exact ⟨_, by simpa [hrs2'] using hcr, by simp [encode32]⟩
        · simp at he
    case SUB rd rs1 rs2 =>
      rcases he with ⟨rfl, he⟩
      cases hp1 : rd.toPrime? with
      | none => simp [hp1] at he
      | some rdp =>
        cases hp2 : rs2.toPrime? with
        | none => simp [hp1, hp2] at he
        | some rs2p =>
          simp [hp1, hp2] at he
          subst he
          exact ⟨_, by simpa using expandRvc_encCAlu 0#2 rdp rs2p, by
            simp [encode32, reg_toBitVec5_of_prime hp1, reg_toBitVec5_of_prime hp2]⟩
    case XOR rd rs1 rs2 =>
      rcases he with ⟨rfl, he⟩
      cases hp1 : rd.toPrime? with
      | none => simp [hp1] at he
      | some rdp =>
        cases hp2 : rs2.toPrime? with
        | none => simp [hp1, hp2] at he
        | some rs2p =>
          simp [hp1, hp2] at he
          subst he
          exact ⟨_, by simpa using expandRvc_encCAlu 1#2 rdp rs2p, by
            simp [encode32, reg_toBitVec5_of_prime hp1, reg_toBitVec5_of_prime hp2]⟩
    case OR rd rs1 rs2 =>
      rcases he with ⟨rfl, he⟩
      cases hp1 : rd.toPrime? with
      | none => simp [hp1] at he
      | some rdp =>
        cases hp2 : rs2.toPrime? with
        | none => simp [hp1, hp2] at he
        | some rs2p =>
          simp [hp1, hp2] at he
          subst he
          exact ⟨_, by simpa using expandRvc_encCAlu 2#2 rdp rs2p, by
            simp [encode32, reg_toBitVec5_of_prime hp1, reg_toBitVec5_of_prime hp2]⟩
    case AND rd rs1 rs2 =>
      rcases he with ⟨rfl, he⟩
      cases hp1 : rd.toPrime? with
      | none => simp [hp1] at he
      | some rdp =>
        cases hp2 : rs2.toPrime? with
        | none => simp [hp1, hp2] at he
        | some rs2p =>
          simp [hp1, hp2] at he
          subst he
          exact ⟨_, by simpa using expandRvc_encCAlu 3#2 rdp rs2p, by
            simp [encode32, reg_toBitVec5_of_prime hp1, reg_toBitVec5_of_prime hp2]⟩
    case EBREAK =>
      subst he
      exact ⟨0x00100073#32, by decide, by simp [encode32]⟩

/-- Kernel-checked RV32C 16-bit encoder/decoder round-trip theorem (`<= std3`). -/
theorem decode16_encode16 (x : Xlen) (ins : Instr) (h : BitVec 16)
    (he : encode16 x ins = some h) : decode16 x h = some ins := by
  obtain ⟨w, hw, he32⟩ := expandRvc_encode16 x ins h he
  simp [decode16, hw, decode32_encode32 x ins w he32]

/-- Every 16-bit halfword emitted by `encode16` has low 2 bits `≠ 3#2`. -/
theorem encode16_lo2_ne_three (x : Xlen) (ins : Instr) (h : BitVec 16)
    (he : encode16 x ins = some h) : (h.extractLsb' 0 2 == 3#2) = false := by
  obtain ⟨w, hw, _⟩ := expandRvc_encode16 x ins h he
  cases x with
  | RV64 => simp [expandRvc] at hw
  | RV32 =>
    unfold expandRvc at hw
    cases hleg : rvcLegal h with
    | false => simp [hleg] at hw
    | true =>
      unfold rvcLegal at hleg
      by_cases h3 : h.extractLsb' 0 2 == 3#2
      · have h0 : (h.extractLsb' 0 2 == 0#2) = false := by
          rw [beq_iff_eq.mp h3]
          rfl
        have h1 : (h.extractLsb' 0 2 == 1#2) = false := by
          rw [beq_iff_eq.mp h3]
          rfl
        have h2 : (h.extractLsb' 0 2 == 2#2) = false := by
          rw [beq_iff_eq.mp h3]
          rfl
        simp [h0, h1, h2] at hleg
      · simpa using h3

/-- Every 32-bit word emitted by `encode32` has low 2 bits `= 3#2` (non-compressed opcode). -/
theorem encode32_lo2_eq_three (x : Xlen) (ins : Instr) (w : BitVec 32)
    (he : encode32 x ins = some w) : (w.extractLsb' 0 16).extractLsb' 0 2 = 3#2 := by
  have hdec := decode32_encode32 x ins w he
  have hlo : (w.extractLsb' 0 16).extractLsb' 0 2 = (rvOpcode w).extractLsb' 0 2 := by
    unfold rvOpcode
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [hj]
  rw [hlo]
  unfold decode32 at hdec
  dsimp only at hdec
  repeat
    first
    | (split at hdec
       case isTrue h =>
         rw [beq_iff_eq.mp h]
         rfl)
    | contradiction

private theorem split_join_word32 (w : BitVec 32) :
    w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> simp_all <;> omega

/-- Prepending a single encoded instruction's halfwords to any decodable halfword stream
prepends that instruction to the decoded instruction stream. -/
theorem decodeHalfwordStream_append_encodeHalfwordsWithRvc (x : Xlen) (rvc : Bool) (ins : Instr)
    (hws tail : List (BitVec 16)) (rest : List Instr)
    (he : encodeHalfwordsWithRvc x rvc ins = some hws)
    (ht : decodeHalfwordStream x tail = some rest) :
    decodeHalfwordStream x (hws ++ tail) = some (ins :: rest) := by
  have h32 : ∀ w, encode32 x ins = some w →
      decodeHalfwordStream x ([w.extractLsb' 0 16, w.extractLsb' 16 16] ++ tail) =
        some (ins :: rest) := by
    intro w hw
    simp only [List.cons_append, List.nil_append, decodeHalfwordStream,
      encode32_lo2_eq_three x ins w hw, beq_self_eq_true, ↓reduceIte,
      split_join_word32, decode32_encode32 x ins w hw, ht]
    rfl
  unfold encodeHalfwordsWithRvc at he
  split at he
  · cases h16 : encode16 x ins with
    | some h =>
      simp [h16] at he
      subst he
      cases tail with
      | nil =>
        simp [decodeHalfwordStream, encode16_lo2_ne_three x ins h h16,
          decode16_encode16 x ins h h16] at ht ⊢
        cases ht
        rfl
      | cons t ts =>
        simp [decodeHalfwordStream, encode16_lo2_ne_three x ins h h16,
          decode16_encode16 x ins h h16, ht]
    | none =>
      simp only [h16, Option.map_eq_some_iff] at he
      rcases he with ⟨w, hw, rfl⟩
      exact h32 w hw
  · simp only [Option.map_eq_some_iff] at he
    rcases he with ⟨w, hw, rfl⟩
    exact h32 w hw

/-- Round-trip theorem for `encodeHalfwordsWithRvc` (covering both `.option rvc` and
`.option norvc`). -/
theorem decodeHalfwords_encodeHalfwordsWithRvc (x : Xlen) (rvc : Bool) (ins : Instr)
    (hws : List (BitVec 16)) (he : encodeHalfwordsWithRvc x rvc ins = some hws) :
    decodeHalfwordStream x hws = some [ins] := by
  simpa using decodeHalfwordStream_append_encodeHalfwordsWithRvc x rvc ins hws [] [] he rfl

/-- Round-trip theorem for auto-compressing `encodeHalfwords` (16-bit RV32C when compressible,
else 32-bit `[lo16, hi16]`). -/
theorem decodeHalfwords_encodeHalfwords (x : Xlen) (ins : Instr) (hws : List (BitVec 16))
    (he : encodeHalfwords x ins = some hws) :
    decodeHalfwordStream x hws = some [ins] :=
  decodeHalfwords_encodeHalfwordsWithRvc x true ins hws he

/-- Multi-instruction program encoding soundness: any program encoded by `encodeProgramHalfwords`
decodes back instruction-for-instruction via `decodeHalfwordStream`. -/
theorem encodeProgramHalfwords_decodes (x : Xlen) (insns : List Instr)
    (hws : List (BitVec 16)) (he : encodeProgramHalfwords x insns = some hws) :
    decodeHalfwordStream x hws = some insns := by
  induction insns generalizing hws with
  | nil =>
    simp [encodeProgramHalfwords] at he
    subst he
    rfl
  | cons ins rest ih =>
    simp only [encodeProgramHalfwords, Bind.bind, Option.bind_eq_some_iff] at he
    rcases he with ⟨h1, hh1, h2, hh2, hEq⟩
    injection hEq with hEq
    subst hEq
    exact decodeHalfwordStream_append_encodeHalfwordsWithRvc x true ins h1 h2 rest hh1 (ih h2 hh2)

end Kraken.RISCV
