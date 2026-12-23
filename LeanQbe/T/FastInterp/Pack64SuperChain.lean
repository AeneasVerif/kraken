/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.Pack64Dec
public import LeanQbe.T.FastInterp.VMStep
public import LeanQbe.T.FastInterp.CallBank
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.SuperOpLemmas

/-!
# Chain-Validated Specialized Superinstruction Executors (`Pack64SuperChain`)

Declaratively generated `@[expose, always_inline]` scalar executors for all `K=32`
superinstructions in `superTable`, preserving zero runtime alias checks, exact `skipDead`
dead-store omission, and bit-identical `Pack64VMStep` hot dispatch.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Arithmetic, Size, Offset, & Shared Chain-Extraction Helpers -/

private theorem chain_pcByte_add8 (pc : USize) : (pc + 1) * 8 = pc * 8 + 8 := by
  apply USize.toBitVec_inj.mp
  have h1 : (1 : USize).toBitVec = 1#System.Platform.numBits := rfl
  have h8 : (8 : USize).toBitVec = 8#System.Platform.numBits := rfl
  rw [USize.toBitVec_mul, USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_mul, h1, h8,
    BitVec.add_mul]; simp

private theorem chain_pcByte_add16 (pc : USize) : (pc + 2) * 8 = pc * 8 + 16 := by
  apply USize.toBitVec_inj.mp
  have h2 : (2 : USize).toBitVec = 2#System.Platform.numBits := rfl
  have h8 : (8 : USize).toBitVec = 8#System.Platform.numBits := rfl
  have h16 : (16 : USize).toBitVec = 16#System.Platform.numBits := rfl
  rw [USize.toBitVec_mul, USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_mul, h2, h8, h16,
    BitVec.add_mul]
  have hmul : (2#System.Platform.numBits) * (8#System.Platform.numBits) =
    16#System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [hmul]

public theorem chain_add8_add8 (o : USize) : (o + 8) + 8 = o + 16 := by
  apply USize.toBitVec_inj.mp
  have h8 : (8 : USize).toBitVec = 8#System.Platform.numBits := rfl
  have h16 : (16 : USize).toBitVec = 16#System.Platform.numBits := rfl
  rw [USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_add, h8, h16, BitVec.add_assoc]
  have hsum : (8#System.Platform.numBits) + (8#System.Platform.numBits) =
      16#System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [hsum]

public theorem chain_add8_add16 (o : USize) : (o + 8) + 16 = o + 24 := by
  apply USize.toBitVec_inj.mp
  have h8 : (8 : USize).toBitVec = 8#System.Platform.numBits := rfl
  have h16 : (16 : USize).toBitVec = 16#System.Platform.numBits := rfl
  have h24 : (24 : USize).toBitVec = 24#System.Platform.numBits := rfl
  rw [USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_add, h8, h16, h24, BitVec.add_assoc]
  have hsum : (8#System.Platform.numBits) + (16#System.Platform.numBits) =
      24#System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [hsum]

private theorem usize_ofNat_toNat_lt {k : Nat} (hk : k < 2 ^ 32) :
    (USize.ofNat k).toNat = k := by
  rw [USize.toNat_ofNat', ← USize.size_eq_two_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk USize.le_size)

private theorem nat_lt_usize_of_lt_u32 {k : Nat} (hk : k < 2 ^ 32) : k < USize.size :=
  USize.size_eq_two_pow.symm ▸ Nat.lt_of_lt_of_le hk USize.le_size

public theorem chain_add8_shl1 (o : USize) : (o + 8) + ((8 : USize) <<< (1 : USize)) = o + 24 := by
  have hsh : ((8 : USize) <<< (1 : USize)) = 16 := by
    apply USize.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have h1 : (1 : USize).toNat = 1 := usize_ofNat_toNat_lt (by decide)
    have h8 : (8 : USize).toNat = 8 := usize_ofNat_toNat_lt (by decide)
    have h16 : (16 : USize).toNat = 16 := usize_ofNat_toNat_lt (by decide)
    have h1m : 1 % System.Platform.numBits = 1 := by
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    rw [USize.toNat_toBitVec, USize.toNat_toBitVec, USize.toNat_shiftLeft, h8, h1, h16, h1m]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [hsh]; exact chain_add8_add16 o

private theorem chain_pc_add_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} {k : Nat} (h : pc.toNat + k < P.code.size) :
    (pc + USize.ofNat k).toNat = pc.toNat + k := by
  have hc : P.code.size < 2 ^ 32 := Nat.lt_trans (checkMeta_code_lt hm) (by decide)
  have hsum : pc.toNat + k < 2 ^ 32 := Nat.lt_trans h hc
  have hof : (USize.ofNat k).toNat = k :=
    usize_ofNat_toNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k pc.toNat) hsum)
  rw [USize.toNat_add, hof, Nat.mod_eq_of_lt (nat_lt_usize_of_lt_u32 hsum)]

private theorem chain_pc_add1_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 1 < P.code.size) : (pc + 1).toNat = pc.toNat + 1 :=
  chain_pc_add_toNat hm (k := 1) h

private theorem chain_pc_add2_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 2 < P.code.size) : (pc + 2).toNat = pc.toNat + 2 :=
  chain_pc_add_toNat hm (k := 2) h

private theorem chain_idx_lt {w : ByteArray} {off : USize} {k idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hk : k < 8) (hi : idx = off.toNat + k) : idx < w.size :=
  hi ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off.toNat) hf

private theorem chain_pb0_eq_getElem {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hi : idx = off.toNat) :
    @pb0 w off hf =
      w[idx]'(chain_idx_lt hf (k := 0) (by decide) (by rw [Nat.add_zero]; exact hi)) := by
  cases hi; rfl

private theorem chain_sb_k_eq_getElem {w : ByteArray} {off : USize} {k idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) (hk : k < 8)
    (hi : idx = off.toNat + k) :
    w.uget (off + USize.ofNat k) (super_usize_add_lt hf hz hk) =
      w[idx]'(chain_idx_lt hf hk hi) := by
  have hof : (USize.ofNat k).toNat = k :=
    usize_ofNat_toNat_lt (Nat.lt_trans hk (by decide))
  have hsum : off.toNat + k < USize.size :=
    nat_lt_usize_of_lt_u32 (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hf) hz)
  have hto : (off + USize.ofNat k).toNat = idx := by
    rw [USize.toNat_add, hof, Nat.mod_eq_of_lt hsum, hi]
  change w[(off + USize.ofNat k).toNat]'(super_usize_add_lt hf hz hk) =
    w[idx]'(chain_idx_lt hf hk hi)
  congr 1

private theorem chain_sb1_eq {w : ByteArray} {off : USize} {idx : Nat} (hf : off.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 1) :
    sb1 w off hf hz = w[idx]'(chain_idx_lt hf (by decide) hi) :=
  chain_sb_k_eq_getElem hf hz (k := 1) (by decide) hi
private theorem chain_sb2_eq {w : ByteArray} {off : USize} {idx : Nat} (hf : off.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 2) :
    sb2 w off hf hz = w[idx]'(chain_idx_lt hf (by decide) hi) :=
  chain_sb_k_eq_getElem hf hz (k := 2) (by decide) hi
private theorem chain_sb3_eq {w : ByteArray} {off : USize} {idx : Nat} (hf : off.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 3) :
    sb3 w off hf hz = w[idx]'(chain_idx_lt hf (by decide) hi) :=
  chain_sb_k_eq_getElem hf hz (k := 3) (by decide) hi
private theorem chain_sb4_eq {w : ByteArray} {off : USize} {idx : Nat} (hf : off.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 4) :
    sb4 w off hf hz = w[idx]'(chain_idx_lt hf (by decide) hi) :=
  chain_sb_k_eq_getElem hf hz (k := 4) (by decide) hi
private theorem chain_sb5_eq {w : ByteArray} {off : USize} {idx : Nat} (hf : off.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 5) :
    sb5 w off hf hz = w[idx]'(chain_idx_lt hf (by decide) hi) :=
  chain_sb_k_eq_getElem hf hz (k := 5) (by decide) hi

public theorem chain_u8_toUInt16_eq {a b : UInt8} (h : a = b) : a.toUInt16 = b.toUInt16 :=
  congrArg UInt8.toUInt16 h
public theorem chain_u8_toUInt16_ne {a b : UInt8} (h : a ≠ b) : a.toUInt16 ≠ b.toUInt16 :=
  fun heq =>
  h (UInt8.toNat.inj (by have := congrArg UInt16.toNat heq; simpa only [UInt8.toNat_toUInt16] using
    this))
public theorem chain_lt_of_eq {a b : ByteArray} (h : a.size =
  b.size) (hb : b.size < USize.size) : a.size < USize.size := h ▸ hb
public theorem chain_slotOk_of_eq {hi1 hi2 : ByteArray} {s : Slot} (hsz : hi1.size =
  hi2.size) (h : Frame.SlotOk hi1 s) : Frame.SlotOk hi2 s := by
  unfold Frame.SlotOk at h ⊢; rw [← hsz]; exact h
public theorem chain_slotOk_set {hi : ByteArray} {d s : Slot} {v : UInt64} {hd : Frame.SlotOk hi d}
  {hhi : hi.size < USize.size} (hs : Frame.SlotOk (Frame.set hi d v hd hhi) s) : Frame.SlotOk hi
    s :=
  chain_slotOk_of_eq (Frame.set_size hi d v hd hhi) hs
public theorem chain_slotOk_to_set {hi : ByteArray} {d s : Slot} {v : UInt64}
  {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size} (hs : Frame.SlotOk hi s) : Frame.SlotOk
    (Frame.set hi d v hd hhi) s :=
  chain_slotOk_of_eq (Frame.set_size hi d v hd hhi).symm hs
public theorem chain_set_lt {hi : ByteArray} {d : Slot} {v : UInt64} {hd : Frame.SlotOk hi d}
  {hhi : hi.size < USize.size} : (Frame.set hi d v hd hhi).size < USize.size :=
  chain_lt_of_eq (Frame.set_size hi d v hd hhi) hhi

private theorem chain_isCallOrRet_decodeBaseWord (k : BaseKind) (w : ByteArray) (off : USize)
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    isCallOrRet (decodeBaseWord k w off hf hz) = false := by cases k <;> rfl

private theorem chain_instrSafe_prog {P1 P2 : Prog} (k : BaseKind) (w : ByteArray)
    (off : USize) (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) {s : VM.State}
    (h : VM.InstrSafe P1 s (decodeBaseWord k w off hf hz)) :
    VM.InstrSafe P2 s (decodeBaseWord k w off hf hz) := by cases k <;> exact h

private theorem chain_stepSafeAux_prog {P1 P2 : Prog} {pc : USize} {hi mem : ByteArray}
    {ins : Instr} (hcr : isCallOrRet ins = false)
    (h1 : VM.InstrSafe P1 ⟨pc, hi, mem, [], 0⟩ ins) (h2 : VM.InstrSafe P2 ⟨pc, hi, mem, [], 0⟩ ins)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    VM.stepSafeAux P1 P1.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun h => Bool.noConfusion h) ins h1 =
    VM.stepSafeAux P2 P2.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun h => Bool.noConfusion h) ins h2 := by
  cases ins <;> first | rfl | (exact Bool.noConfusion hcr) | (exact False.elim h1)

private theorem chain_cast_hins {P : Prog} {s : VM.State} {i1 i2 : Instr}
    (heq : i1 = i2) (h : VM.InstrSafe P s i1) : VM.InstrSafe P s i2 := heq ▸ h

private theorem chain_stepBank_of_instr_eq {P : Prog} {c : BankCfg} (hc : BankSafe P c)
    {ins : Instr} (heq : P.code.uget c.pc hc.hpc = ins) (hins : VM.InstrSafe P c.toState ins) :
    stepBank P c hc = stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl P.roBase rfl
      c.pc c.hi c.mem c.bank hc.hmem hc.hhi hc.hbank ins hins := by
  unfold stepBank
  revert hins
  have heq' : P.code[c.pc.toNat]'hc.hpc = ins := heq
  rw [← heq']
  intro _
  rfl

private theorem chain_stepBank_of_baseAux {P : Prog} {pc : USize} {hi mem : ByteArray}
    {bank : CallBank} (hc : BankSafe P ⟨pc, hi, mem, bank⟩)
    {k : BaseKind} {w : ByteArray} {off : USize} {hf : off.toNat + 8 ≤ w.size}
      {hz : w.size < superWordsLimit}
    (hcode : P.code.uget pc hc.hpc = decodeBaseWord k w off hf hz)
    {hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k w off hf hz)}
    {pc' : USize} {hi' mem' : ByteArray}
    (haux : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hc.hmem hc.hhi
      superNilPoolOk false (fun h => Bool.noConfusion h) (decodeBaseWord k w off hf hz) hins =
      .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    stepBank P ⟨pc, hi, mem, bank⟩ hc = .next pc' hi' mem' bank := by
  rw [chain_stepBank_of_instr_eq hc hcode (chain_cast_hins hcode hc.hins)]
  unfold stepBankAux; simp only [chain_isCallOrRet_decodeBaseWord k w off hf hz, ↓reduceDIte]
  rw [stepBankNonCall_eq_stepSafeAux P P.fns rfl pc hi mem hc.hmem hc.hhi _
    (chain_isCallOrRet_decodeBaseWord k w off hf hz), haux]; rfl

private theorem chain_decodeBaseWord_off {k : BaseKind} {w : ByteArray} {o1 o2 : USize}
    (heq : o1 = o2) (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size)
      (hz : w.size < superWordsLimit) :
    decodeBaseWord k w o1 h1 hz = decodeBaseWord k w o2 h2 hz := by cases heq; rfl

private theorem chain_pb0_off {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) : @pb0 w o1 h1 = @pb0 w o2 h2 := by
      cases heq; rfl

private theorem chain_superDescOfOp?_base (k : BaseKind) : superDescOfOp? k.opcode = none := by
  cases k <;> decide

private theorem chain_code_first {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpcB : pcByte = (pcByte >>> 3) * 8) (hbh : BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩)
    {hf1 : pcByte.toNat + 8 ≤ pp.words.size} {desc : SuperDesc}
    (hdesc : superDescOfOp? (@pb0 pp.words pcByte hf1) = some desc)
    (hnc : desc.shape.firstKind.usesConsts = false) :
    P.code.uget (pcByte >>> 3) hbh.bankSafe.hpc =
      decodeBaseWord desc.shape.firstKind pp.words pcByte hf1
        (checkMeta_words_lt (checkPacked_sound hchk).1) := by
  have hm := (checkPacked_sound hchk).1
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc' : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc :=
    (congrArg superDescOfOp? (chain_pb0_off hpcB.symm hf1' hf1)).trans hdesc
  exact (decodeBaseWord_of_checkPacked hchk hbh.bankSafe.hpc hdesc' hnc).symm.trans
    (chain_decodeBaseWord_off hpcB.symm hf1' hf1 (checkMeta_words_lt hm))

private theorem chain_instrSafe_empty {P : Prog} {pc : USize} {hi mem : ByteArray} {bank : CallBank}
    (hc : BankSafe P ⟨pc, hi, mem, bank⟩) {k : BaseKind} {w : ByteArray} {off : USize}
    {hf : off.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    (hcode : P.code.uget pc hc.hpc = decodeBaseWord k w off hf hz) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pc, hi, mem, [], 0⟩
      (decodeBaseWord k w off hf hz) :=
  chain_instrSafe_prog k w off hf hz
    (instrSafe_decodeBaseWord_irrel k w off hf hz pc pc hi mem bank.toStack [] bank.retCount 0
      (chain_cast_hins hcode hc.hins))

private theorem chain_bankHalts_step {P : Prog} {pc : USize} {hi mem : ByteArray} {bank : CallBank}
    (hbh : BankHalts P ⟨pc, hi, mem, bank⟩) {k : BaseKind} {w : ByteArray} {off : USize}
    {hf : off.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    (hcode : P.code.uget pc hbh.bankSafe.hpc = decodeBaseWord k w off hf hz)
    {hh : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pc, hi, mem, [], 0⟩
        (decodeBaseWord k w off hf hz)}
    {pc' : USize} {hi' mem' : ByteArray}
    (haux : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩
      hbh.bankSafe.hmem hbh.bankSafe.hhi superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k w off hf hz) hh = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    BankHalts P ⟨pc', hi', mem', bank⟩ :=
  hbh.next (chain_stepBank_of_baseAux hbh.bankSafe hcode
    ((chain_stepSafeAux_prog (chain_isCallOrRet_decodeBaseWord k w off hf hz)
      (chain_instrSafe_prog (P2 := P) k w off hf hz hh) hh hbh.bankSafe.hmem hbh.bankSafe.hhi).trans
        haux))

private theorem chain_mul8_lt {n m sz : Nat} (h : n < m) (hsz : sz = m * 8) : n * 8 < sz :=
  hsz ▸ Nat.mul_lt_mul_of_pos_right h (by decide)

private theorem chain_mul8_add8_le {n m sz : Nat} (h : n < m) (hsz : sz = m * 8) :
    n * 8 + 8 ≤ sz := by
  rw [hsz, ← Nat.succ_mul]; exact Nat.mul_le_mul_right 8 h

private theorem chain_code_next {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pc : USize} (hpc : pc.toNat < P.code.size) {k : BaseKind} {off : USize} (hoff : off = pc * 8)
    (hf : off.toNat + 8 ≤ pp.words.size)
    (hbyte : pp.words[pc.toNat * 8]'(chain_mul8_lt hpc
        (checkMeta_words_size (checkPacked_sound hchk).1)) = k.opcode)
    (hnc : k.usesConsts = false := by decide) :
    P.code.uget pc hpc =
      decodeBaseWord k pp.words off hf (checkMeta_words_lt (checkPacked_sound hchk).1) := by
  have hm := (checkPacked_sound hchk).1; have hf' : (pc * 8).toNat + 8 ≤ pp.words.size := hoff ▸ hf
  have hop : @pb0 pp.words (pc * 8) hf' = k.opcode := by
    rw [chain_pb0_eq_getElem hf' (pack_pc_mul8_toNat hm hpc).symm]; exact hbyte
  exact (decodeBaseWord_of_decodeWord hop (decodeWord_of_checkPacked_base hchk hpc (hop ▸
    chain_superDescOfOp?_base k)) hnc).trans
    (chain_decodeBaseWord_off hoff.symm hf' hf (checkMeta_words_lt hm))

private theorem chain_descW {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pcByte : USize} (hpcB : pcByte = (pcByte >>> 3) * 8) (hpc : (pcByte >>> 3).toNat < P.code.size)
    {hf1 : pcByte.toNat + 8 ≤ pp.words.size} {desc : SuperDesc}
    (hdesc : superDescOfOp? (@pb0 pp.words pcByte hf1) = some desc) :
    superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(chain_mul8_lt hpc
      (checkMeta_words_size (checkPacked_sound hchk).1))) = some desc := by
  rw [← chain_pb0_eq_getElem hf1 (by rw [← pack_pc_mul8_toNat (checkPacked_sound hchk).1 hpc,
    ← hpcB])]
  exact hdesc

private theorem chain_off8_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte : USize} (hpcB : pcByte = (pcByte >>> 3) * 8)
      (hlt : (pcByte >>> 3).toNat + 1 < P.code.size) :
    ((pcByte >>> 3).toNat + 1) * 8 = (pcByte + 8).toNat := by
  have hpc1 : ((pcByte >>> 3) + 1).toNat < P.code.size := by
    rw [chain_pc_add1_toNat hm hlt]; exact hlt
  rw [show pcByte + (8 : USize) = ((pcByte >>> 3) + 1) * 8 by rw [chain_pcByte_add8, ← hpcB],
      pack_pc_mul8_toNat hm hpc1, chain_pc_add1_toNat hm hlt]

private theorem chain_off16_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte : USize} (hpcB : pcByte = (pcByte >>> 3) * 8)
      (hlt : (pcByte >>> 3).toNat + 2 < P.code.size) :
    ((pcByte >>> 3).toNat + 2) * 8 = (pcByte + 16).toNat := by
  have hpc2 : ((pcByte >>> 3) + 2).toNat < P.code.size := by
    rw [chain_pc_add2_toNat hm hlt]; exact hlt
  rw [show pcByte + (16 : USize) = ((pcByte >>> 3) + 2) * 8 by rw [chain_pcByte_add16, ← hpcB],
      pack_pc_mul8_toNat hm hpc2, chain_pc_add2_toNat hm hlt]

/-! ## 2. Erased `Chain2Inv` / `Chain3Inv` Contracts & Extraction Lemmas -/

/-- Erased `Prop`-only contract for chain-validated 2-op superinstruction executors. -/
@[expose] public def Chain2Inv (w : ByteArray) (pcByte : USize) (hi mem : ByteArray)
    (k1 k2 : BaseKind) (ch : SuperChain) : Prop :=
  k2.usesConsts = false ∧
  ∃ (P : Prog) (pp : PackedProg) (bank : CallBank),
    checkPacked P pp = true ∧ w = pp.words ∧ pcByte = (pcByte >>> 3) * 8 ∧
    BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ ∧
    ∃ (hf1 : pcByte.toNat + 8 ≤ w.size) (desc : SuperDesc),
      superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧ desc.shape = .pair k1 k2 ∧
      desc.chain = ch ∧ k1.usesConsts = false

/-- Erased `Prop`-only contract for chain-validated 3-op superinstruction executors. -/
@[expose] public def Chain3Inv (w : ByteArray) (pcByte : USize) (hi mem : ByteArray)
    (k1 k2 k3 : BaseKind) (ch : SuperChain) : Prop :=
  k2.usesConsts = false ∧ k3.usesConsts = false ∧
  ∃ (P : Prog) (pp : PackedProg) (bank : CallBank),
    checkPacked P pp = true ∧ w = pp.words ∧ pcByte = (pcByte >>> 3) * 8 ∧
    BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ ∧
    ∃ (hf1 : pcByte.toNat + 8 ≤ w.size) (desc : SuperDesc),
      superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧ desc.shape = .triple k1 k2 k3 ∧
      desc.chain = ch ∧ k1.usesConsts = false

private theorem chain_pair_props_core {P : Prog} {pp : PackedProg} {bank : CallBank}
    {pcByte : USize} {hi mem : ByteArray} {k1 k2 : BaseKind}
    (hchk : checkPacked P pp = true) (hpcB : pcByte = (pcByte >>> 3) * 8)
    (hbh : BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩)
    {hf1 : pcByte.toNat + 8 ≤ pp.words.size} {desc : SuperDesc}
    (hdesc : superDescOfOp? (@pb0 pp.words pcByte hf1) = some desc)
    (hsh : desc.shape = .pair k1 k2) :
    hi.size < USize.size ∧ mem.size < USize.size ∧ pp.words.size < superWordsLimit ∧
      pcByte.toNat + 8 ≤ pp.words.size ∧ (pcByte + 8).toNat + 8 ≤ pp.words.size := by
  have hm := (checkPacked_sound hchk).1; have hs := hbh.bankSafe
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc (chain_descW hchk hpcB hs.hpc hdesc)
  rw [hsh] at hm1; obtain ⟨h1Nat, _, _, _, _⟩ := hm1
  have h2 := chain_off8_toNat hm hpcB h1Nat
  exact ⟨hs.hhi, hs.hmem, checkMeta_words_lt hm, hf1, h2 ▸ chain_mul8_add8_le h1Nat hwv⟩

private theorem chain_pair_hch_core {P : Prog} {pp : PackedProg} {bank : CallBank}
    {pcByte : USize} {hi mem : ByteArray} {k1 k2 : BaseKind} {ch : SuperChain}
    (hchk : checkPacked P pp = true) (hpcB : pcByte = (pcByte >>> 3) * 8)
    (hbh : BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩)
    {hf1 : pcByte.toNat + 8 ≤ pp.words.size} {hf2 : (pcByte + 8).toNat + 8 ≤ pp.words.size}
    {hz : pp.words.size < superWordsLimit} {desc : SuperDesc}
    (hdesc : superDescOfOp? (@pb0 pp.words pcByte hf1) = some desc)
    (hsh : desc.shape = .pair k1 k2) (hchEq : desc.chain = ch) :
    checkSuperChainPairBytes ch (sb1 pp.words pcByte hf1 hz)
      (sb1 pp.words (pcByte + 8) hf2 hz) (sb2 pp.words (pcByte + 8) hf2 hz)
      (sb3 pp.words (pcByte + 8) hf2 hz) (sb4 pp.words (pcByte + 8) hf2 hz) = true := by
  have hm := (checkPacked_sound hchk).1; have hs := hbh.bankSafe
  have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
  have hcs := verifySuperWords_chain_sound (checkPacked_verifySuperWords hchk) hs.hpc
    (chain_descW hchk hpcB hs.hpc hdesc)
  rw [hsh, hchEq] at hcs; obtain ⟨h1Nat, hchW⟩ := hcs
  have hidx2 := chain_off8_toNat hm hpcB h1Nat
  unfold checkSuperChainPairWords at hchW
  rw [chain_sb1_eq hf1 hz (congrArg (· + 1) hidx1),
      chain_sb1_eq hf2 hz (congrArg (· + 1) hidx2),
      chain_sb2_eq hf2 hz (congrArg (· + 2) hidx2),
      chain_sb3_eq hf2 hz (congrArg (· + 3) hidx2),
      chain_sb4_eq hf2 hz (congrArg (· + 4) hidx2)]
  exact hchW

private theorem chain_h1_core {P : Prog} {pp : PackedProg} {bank : CallBank}
    {pcByte : USize} {hi mem : ByteArray} {k1 : BaseKind}
    (hchk : checkPacked P pp = true) (hpcB : pcByte = (pcByte >>> 3) * 8)
    (hbh : BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩)
    {hf1 : pcByte.toNat + 8 ≤ pp.words.size} {hz : pp.words.size < superWordsLimit}
    {desc : SuperDesc} (hdesc : superDescOfOp? (@pb0 pp.words pcByte hf1) = some desc)
    (hfk : desc.shape.firstKind = k1) (hnc1 : k1.usesConsts = false) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pcByte >>> 3, hi, mem, [], 0⟩
      (decodeBaseWord k1 pp.words pcByte hf1 hz) := by
  have hcode1 := chain_code_first hchk hpcB hbh hdesc (hfk.symm ▸ hnc1)
  rw [hfk] at hcode1
  exact chain_instrSafe_empty hbh.bankSafe hcode1

private theorem chain_step_next_safe {P : Prog} {pp : PackedProg} {bank : CallBank}
    {pcByte : USize} {hi mem hi1 mem1 : ByteArray} {k1 k2 : BaseKind}
    (hchk : checkPacked P pp = true) (hpcB : pcByte = (pcByte >>> 3) * 8)
    (hbh : BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩)
    {hf1 : pcByte.toNat + 8 ≤ pp.words.size} {hf2 : (pcByte + 8).toNat + 8 ≤ pp.words.size}
    {hz : pp.words.size < superWordsLimit} {desc : SuperDesc}
    (hdesc : superDescOfOp? (@pb0 pp.words pcByte hf1) = some desc)
    (hfk : desc.shape.firstKind = k1) (hnc1 : k1.usesConsts = false) (hnc2 : k2.usesConsts = false)
    {h1Nat : (pcByte >>> 3).toNat + 1 < P.code.size}
    (hbyte2 : pp.words[((pcByte >>> 3).toNat + 1) * 8]'(chain_mul8_lt h1Nat
      (checkMeta_words_size (checkPacked_sound hchk).1)) = k2.opcode)
    {hh1 : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pcByte >>> 3, hi, mem, [], 0⟩
      (decodeBaseWord k1 pp.words pcByte hf1 hz)}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hbh.bankSafe.hmem hbh.bankSafe.hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k1 pp.words pcByte hf1 hz) hh1 =
        .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨(pcByte >>> 3) + 1, hi1, mem1, [], 0⟩
      (decodeBaseWord k2 pp.words (pcByte + 8) hf2 hz) := by
  have hm := (checkPacked_sound hchk).1
  have hcode1 := chain_code_first hchk hpcB hbh hdesc (hfk.symm ▸ hnc1)
  rw [hfk] at hcode1
  have hp1 := chain_bankHalts_step hbh hcode1 (hh := hh1) haux1
  exact chain_instrSafe_empty hp1.bankSafe
    (chain_code_next hchk hp1.bankSafe.hpc (by rw [chain_pcByte_add8, ← hpcB]) hf2
      (by simpa only [chain_pc_add1_toNat hm h1Nat] using hbyte2) hnc2)

private theorem chain_step2_next_safe {P : Prog} {pp : PackedProg} {bank : CallBank}
    {pcByte : USize} {hi mem hi1 mem1 hi2 mem2 : ByteArray} {k1 k2 k3 : BaseKind}
    (hchk : checkPacked P pp = true) (hpcB : pcByte = (pcByte >>> 3) * 8)
    (hbh : BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩)
    {hf1 : pcByte.toNat + 8 ≤ pp.words.size} {hf2 : (pcByte + 8).toNat + 8 ≤ pp.words.size}
    {hf3 : (pcByte + 16).toNat + 8 ≤ pp.words.size}
    {hz : pp.words.size < superWordsLimit} {desc : SuperDesc}
    (hdesc : superDescOfOp? (@pb0 pp.words pcByte hf1) = some desc)
    (hsh : desc.shape = .triple k1 k2 k3) (hnc1 : k1.usesConsts = false)
    (hnc2 : k2.usesConsts = false) (hnc3 : k3.usesConsts = false)
    (hhi1 : hi1.size < USize.size) (hmem1 : mem1.size < USize.size)
    {hh1 : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pcByte >>> 3, hi, mem, [], 0⟩
      (decodeBaseWord k1 pp.words pcByte hf1 hz)}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hbh.bankSafe.hmem hbh.bankSafe.hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k1 pp.words pcByte hf1 hz) hh1 =
        .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    {hh2 : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨(pcByte >>> 3) + 1, hi1, mem1, [], 0⟩
      (decodeBaseWord k2 pp.words (pcByte + 8) hf2 hz)}
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1
      ⟨[], [], 0, 0⟩ hmem1 hhi1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k2 pp.words (pcByte + 8) hf2 hz) hh2 =
        .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨(pcByte >>> 3) + 2, hi2, mem2, [], 0⟩
      (decodeBaseWord k3 pp.words (pcByte + 16) hf3 hz) := by
  have hm := (checkPacked_sound hchk).1; have hs := hbh.bankSafe
  have hcode1 := chain_code_first hchk hpcB hbh hdesc (by rw [hsh]; exact hnc1)
  rw [hsh] at hcode1
  have hp1 := chain_bankHalts_step hbh hcode1 (hh := hh1) haux1
  have ⟨_, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc (chain_descW hchk hpcB hs.hpc hdesc)
  rw [hsh] at hm1; obtain ⟨h2Nat, _, _, _, _, hbyte2, hbyte3⟩ := hm1
  have hcode2 := chain_code_next hchk hp1.bankSafe.hpc (by rw [chain_pcByte_add8, ← hpcB]) hf2
    (by simpa only [chain_pc_add1_toNat hm (pc := pcByte >>> 3) (Nat.lt_of_succ_lt h2Nat)] using
      hbyte2) hnc2
  have hp2 := chain_bankHalts_step hp1 hcode2 (hh := hh2) haux2
  exact chain_instrSafe_empty hp2.bankSafe
    (chain_code_next hchk hp2.bankSafe.hpc (by rw [chain_pcByte_add16, ← hpcB]) hf3
      (by simpa only [chain_pc_add2_toNat hm h2Nat] using hbyte3) hnc3)

public theorem Chain2Inv.props {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
  {k1 k2 : BaseKind} {ch : SuperChain}
    (h : Chain2Inv w pcByte hi mem k1 k2 ch) :
    hi.size < USize.size ∧ mem.size < USize.size ∧ w.size < superWordsLimit ∧
      pcByte.toNat + 8 ≤ w.size ∧ (pcByte + 8).toNat + 8 ≤ w.size := by
  obtain ⟨_, P, pp, bank, hchk, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _, _⟩ := h
  exact chain_pair_props_core hchk hpcB hbh hdesc hsh

public theorem Chain2Inv.h1 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray} {k1 k2 : BaseKind}
  {ch : SuperChain}
    (h : Chain2Inv w pcByte hi mem k1 k2 ch) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pcByte >>> 3, hi, mem, [],
      0⟩ (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) := by
  obtain ⟨_, P, pp, bank, hchk, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _, hnc1⟩ := h
  exact chain_h1_core hchk hpcB hbh hdesc (by rw [hsh]; rfl) hnc1

public theorem Chain2Inv.h2 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray} {k1 k2 : BaseKind}
  {ch : SuperChain}
    (h : Chain2Inv w pcByte hi mem k1 k2 ch) {hi1 mem1 : ByteArray}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ h.props.2.1 h.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) h.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨(pcByte >>> 3) + 1, hi1, mem1, [],
      0⟩ (decodeBaseWord k2 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1) := by
  have hh1 := h.h1; have hhf2 := h.props.2.2.2.2
  obtain ⟨hnc2, P, pp, bank, hchk, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _, hnc1⟩ := h
  have ⟨_, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hm1 := hvs (pcByte >>> 3).toNat hbh.bankSafe.hpc desc
    (chain_descW hchk hpcB hbh.bankSafe.hpc hdesc)
  rw [hsh] at hm1; obtain ⟨h1Nat, _, _, _, hbyte2⟩ := hm1
  exact chain_step_next_safe hchk hpcB hbh hdesc (by rw [hsh]; rfl) hnc1 hnc2 (h1Nat := h1Nat)
    hbyte2 (hh1 := hh1) haux1

public theorem Chain2Inv.hch {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
  {k1 k2 : BaseKind} {ch : SuperChain}
    (h : Chain2Inv w pcByte hi mem k1 k2 ch) :
    checkSuperChainPairBytes ch (sb1 w pcByte h.props.2.2.2.1 h.props.2.2.1)
      (sb1 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1)
      (sb2 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1)
      (sb3 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1)
      (sb4 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1) = true := by
  obtain ⟨_, P, pp, bank, hchk, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, hchEq, _⟩ := h
  exact chain_pair_hch_core hchk hpcB hbh hdesc hsh hchEq

public theorem Chain3Inv.props {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
  {k1 k2 k3 : BaseKind} {ch : SuperChain}
    (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch) :
    hi.size < USize.size ∧ mem.size < USize.size ∧ w.size < superWordsLimit ∧
    pcByte.toNat + 8 ≤ w.size ∧ (pcByte + 8).toNat + 8 ≤ w.size ∧
      (pcByte + 16).toNat + 8 ≤ w.size := by
  obtain ⟨_, _, P, pp, bank, hchk, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _, _⟩ := h
  have hm := (checkPacked_sound hchk).1; have hs := hbh.bankSafe
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc (chain_descW hchk hpcB hs.hpc hdesc)
  rw [hsh] at hm1; obtain ⟨h2Nat, _, _, _, _, _, _⟩ := hm1
  have h1Nat : (pcByte >>> 3).toNat + 1 < P.code.size := Nat.lt_of_succ_lt h2Nat
  have h2 := chain_off8_toNat hm hpcB h1Nat
  have h3 := chain_off16_toNat hm hpcB h2Nat
  exact ⟨hs.hhi, hs.hmem, checkMeta_words_lt hm, hf1,
    h2 ▸ chain_mul8_add8_le h1Nat hwv, h3 ▸ chain_mul8_add8_le h2Nat hwv⟩

public theorem Chain3Inv.h1 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
  {k1 k2 k3 : BaseKind} {ch : SuperChain}
    (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pcByte >>> 3, hi, mem, [],
      0⟩ (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) := by
  obtain ⟨_, _, P, pp, bank, hchk, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _, hnc1⟩ := h
  exact chain_h1_core hchk hpcB hbh hdesc (by rw [hsh]; rfl) hnc1

public theorem Chain3Inv.h2 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
  {k1 k2 k3 : BaseKind} {ch : SuperChain}
    (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch) {hi1 mem1 : ByteArray}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ h.props.2.1 h.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) h.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨(pcByte >>> 3) + 1, hi1, mem1, [],
      0⟩ (decodeBaseWord k2 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1) := by
  have hh1 := h.h1; have hhf2 := h.props.2.2.2.2.1
  obtain ⟨hnc2, _, P, pp, bank, hchk, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _, hnc1⟩ := h
  have ⟨_, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hm1 := hvs (pcByte >>> 3).toNat hbh.bankSafe.hpc desc
    (chain_descW hchk hpcB hbh.bankSafe.hpc hdesc)
  rw [hsh] at hm1; obtain ⟨h2Nat, _, _, _, _, hbyte2, _⟩ := hm1
  exact chain_step_next_safe hchk hpcB hbh hdesc (by rw [hsh]; rfl) hnc1 hnc2
    (h1Nat := Nat.lt_of_succ_lt h2Nat) hbyte2 (hh1 := hh1) haux1

public theorem Chain3Inv.h3 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
  {k1 k2 k3 : BaseKind} {ch : SuperChain}
    (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch) {hi1 mem1 hi2 mem2 : ByteArray}
      (hhi1 : hi1.size < USize.size) (hmem1 : mem1.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ h.props.2.1 h.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) h.h1 =
          .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1
        ⟨[], [], 0,
      0⟩ hmem1 hhi1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
        (decodeBaseWord k2 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1) (h.h2 haux1) =
          .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨(pcByte >>> 3) + 2, hi2, mem2, [],
      0⟩ (decodeBaseWord k3 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1) := by
  have hh1 := h.h1; have hh2 := h.h2 haux1
  obtain ⟨hnc2, hnc3, P, pp, bank, hchk, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _, hnc1⟩ := h
  exact chain_step2_next_safe hchk hpcB hbh hdesc hsh hnc1 hnc2 hnc3 hhi1 hmem1
    (hh1 := hh1) haux1 (hh2 := hh2) haux2

public theorem Chain3Inv.hch {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
  {k1 k2 k3 : BaseKind} {ch : SuperChain}
    (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch) :
    checkSuperChainTripleBytes ch (sb1 w pcByte h.props.2.2.2.1 h.props.2.2.1)
      (sb1 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1)
      (sb2 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1)
        (sb3 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1)
      (sb1 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1)
        (sb2 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1)
      (sb3 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1)
        (sb4 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1)
      (sb5 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1) = true := by
  obtain ⟨_, _, P, pp, bank, hchk, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, hchEq, _⟩ := h
  have hm := (checkPacked_sound hchk).1; have hs := hbh.bankSafe
  have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
  have hcs := verifySuperWords_chain_sound (checkPacked_verifySuperWords hchk) hs.hpc
    (chain_descW hchk hpcB hs.hpc hdesc)
  rw [hsh, hchEq] at hcs; obtain ⟨h2Nat, hchW⟩ := hcs; dsimp only at h2Nat
  have hidx2 := chain_off8_toNat hm hpcB (Nat.lt_of_succ_lt h2Nat)
  have hidx3 := chain_off16_toNat hm hpcB h2Nat
  unfold checkSuperChainTripleWords at hchW
  rw [chain_sb1_eq _ _ (congrArg (· + 1) hidx1),
      chain_sb1_eq _ _ (congrArg (· + 1) hidx2),
      chain_sb2_eq _ _ (congrArg (· + 2) hidx2),
      chain_sb3_eq _ _ (congrArg (· + 3) hidx2),
      chain_sb1_eq _ _ (congrArg (· + 1) hidx3),
      chain_sb2_eq _ _ (congrArg (· + 2) hidx3),
      chain_sb3_eq _ _ (congrArg (· + 3) hidx3),
      chain_sb4_eq _ _ (congrArg (· + 4) hidx3),
      chain_sb5_eq _ _ (congrArg (· + 5) hidx3)]
  exact hchW

/-- Erased `Prop`-only contract for chain-validated 2-op superinstructions whose second word
reads an 8-bit constant-pool entry (`consts`). -/
@[expose] public def Chain2C8Inv (consts w : ByteArray) (pcByte : USize) (hi mem : ByteArray)
    (k1 : BaseKind) (op2 : UInt8) (ch : SuperChain) : Prop :=
  ∃ (P : Prog) (pp : PackedProg) (bank : CallBank),
    checkPacked P pp = true ∧ consts = pp.consts ∧ w = pp.words ∧ pcByte = (pcByte >>> 3) * 8 ∧
    BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ ∧
    ∃ (hf1 : pcByte.toNat + 8 ≤ w.size) (desc : SuperDesc) (k2 : BaseKind),
      superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧ desc.shape = .pair k1 k2 ∧
      k2.opcode = op2 ∧ desc.chain = ch ∧ k1.usesConsts = false

public theorem Chain2C8Inv.props {consts w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 : BaseKind} {op2 : UInt8} {ch : SuperChain}
    (h : Chain2C8Inv consts w pcByte hi mem k1 op2 ch) :
    hi.size < USize.size ∧ mem.size < USize.size ∧ w.size < superWordsLimit ∧
      pcByte.toNat + 8 ≤ w.size ∧ (pcByte + 8).toNat + 8 ≤ w.size := by
  obtain ⟨P, pp, bank, hchk, _, rfl, hpcB, hbh, hf1, desc, k2, hdesc, hsh, _, _, _⟩ := h
  exact chain_pair_props_core hchk hpcB hbh hdesc hsh

public theorem Chain2C8Inv.h1 {consts w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 : BaseKind} {op2 : UInt8} {ch : SuperChain}
    (h : Chain2C8Inv consts w pcByte hi mem k1 op2 ch) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pcByte >>> 3, hi, mem, [],
      0⟩ (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) := by
  obtain ⟨P, pp, bank, hchk, _, rfl, hpcB, hbh, hf1, desc, k2, hdesc, hsh, _, _, hnc1⟩ := h
  exact chain_h1_core hchk hpcB hbh hdesc (by rw [hsh]; rfl) hnc1

private theorem chain_pb2_eq_sb2 {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    pb2 w o1 h1 hz = sb2 w o2 h2 hz := by subst heq; rfl

public theorem Chain2C8Inv.hcb50 {consts w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 : BaseKind} {ch : SuperChain}
    (h : Chain2C8Inv consts w pcByte hi mem k1 50 ch) :
    (sb2 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1).toNat * 8 + 8 ≤ consts.size := by
  have hhf2 := h.props.2.2.2.2
  obtain ⟨P, pp, bank, hchk, rfl, rfl, hpcB, hbh, hf1, desc, k2, hdesc, hsh, hop2, _, _⟩ := h
  have hm := (checkPacked_sound hchk).1; have hs := hbh.bankSafe
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc (chain_descW hchk hpcB hs.hpc hdesc)
  rw [hsh] at hm1; obtain ⟨h1Nat, _, _, _, hbyte2⟩ := hm1
  have hpc1 : ((pcByte >>> 3) + 1).toNat < P.code.size := by
    rw [chain_pc_add1_toNat hm h1Nat]; exact h1Nat
  have ho2 : ((pcByte >>> 3) + 1) * 8 = pcByte + 8 := by rw [chain_pcByte_add8, ← hpcB]
  have hf2' : (((pcByte >>> 3) + 1) * 8).toNat + 8 ≤ pp.words.size := ho2 ▸ hhf2
  have hop : @pb0 pp.words (((pcByte >>> 3) + 1) * 8) hf2' = 50 := by
    rw [chain_pb0_eq_getElem hf2' (pack_pc_mul8_toNat hm hpc1).symm]
    have hbyte2' : pp.words[((pcByte >>> 3) + 1).toNat * 8]'(chain_mul8_lt hpc1 hwv) =
        k2.opcode := by
      simpa only [chain_pc_add1_toNat hm h1Nat] using hbyte2
    exact hbyte2'.trans hop2
  have hdec := decodeWord_of_checkPacked_base hchk hpc1 (by rw [hop]; decide)
  have hb := dec_op50_bound hop hdec
  rw [chain_pb2_eq_sb2 ho2 hf2' hhf2 (checkMeta_words_lt hm)] at hb
  exact hb

public theorem Chain2C8Inv.hch {consts w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 : BaseKind} {op2 : UInt8} {ch : SuperChain}
    (h : Chain2C8Inv consts w pcByte hi mem k1 op2 ch) :
    checkSuperChainPairBytes ch (sb1 w pcByte h.props.2.2.2.1 h.props.2.2.1)
      (sb1 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1)
      (sb2 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1)
      (sb3 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1)
      (sb4 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1) = true := by
  obtain ⟨P, pp, bank, hchk, _, rfl, hpcB, hbh, hf1, desc, k2, hdesc, hsh, _, hchEq, _⟩ := h
  exact chain_pair_hch_core hchk hpcB hbh hdesc hsh hchEq

/-- Erased `Prop`-only contract for EBB 2-op superinstructions whose first word is `.jtstC8`
reading an 8-bit constant-pool entry (`consts`, `op 173`). -/
@[expose] public def Chain2C8FirstInv (consts w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (k2 : BaseKind) (ch : SuperChain) : Prop :=
  k2.usesConsts = false ∧
  ∃ (P : Prog) (pp : PackedProg) (bank : CallBank),
    checkPacked P pp = true ∧ consts = pp.consts ∧ w = pp.words ∧ pcByte = (pcByte >>> 3) * 8 ∧
    BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ ∧
    ∃ (hf1 : pcByte.toNat + 8 ≤ w.size) (desc : SuperDesc),
      superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧
      desc.shape = .pair .jtstC8 k2 ∧ desc.chain = ch

private theorem chain_ps1_eq_ss1 {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    ps1 w o1 h1 hz = ss1 w o2 h2 hz := by subst heq; rfl

private theorem chain_uget64_u8_congr {consts : ByteArray} {a b : UInt8} (heq : a = b)
    (ha : (a.toUSize * 8).toNat + 8 ≤ consts.size)
    (hb : (b.toUSize * 8).toNat + 8 ≤ consts.size) :
    consts.ugetUInt64LE (a.toUSize * 8) ha = consts.ugetUInt64LE (b.toUSize * 8) hb := by
  subst heq; rfl

private theorem chain_frame_get_slot {hi : ByteArray} {s1 s2 : Slot} (heq : s1 = s2)
    {h1 : Frame.SlotOk hi s1} {h2 : Frame.SlotOk hi s2} {hhi : hi.size < USize.size} :
    Frame.get hi s1 h1 hhi = Frame.get hi s2 h2 hhi := by
  subst heq; rfl

public theorem Chain2C8FirstInv.props {consts w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {k2 : BaseKind} {ch : SuperChain}
    (h : Chain2C8FirstInv consts w pcByte hi mem k2 ch) :
    hi.size < USize.size ∧ mem.size < USize.size ∧ w.size < superWordsLimit ∧
      pcByte.toNat + 8 ≤ w.size ∧ (pcByte + 8).toNat + 8 ≤ w.size := by
  obtain ⟨_, P, pp, bank, hchk, _, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  exact chain_pair_props_core hchk hpcB hbh hdesc hsh

public theorem Chain2C8FirstInv.hcb {consts w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {k2 : BaseKind} {ch : SuperChain}
    (h : Chain2C8FirstInv consts w pcByte hi mem k2 ch) :
    (sb2 w pcByte h.props.2.2.2.1 h.props.2.2.1).toNat * 8 + 8 ≤ consts.size := by
  have hhf1 := h.props.2.2.2.1
  obtain ⟨_, P, pp, bank, hchk, rfl, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  have hm := (checkPacked_sound hchk).1; have hs := hbh.bankSafe
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc' : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc :=
    (congrArg superDescOfOp? (chain_pb0_off hpcB.symm hf1' hf1)).trans hdesc
  have hdec := decodeJtstC8_of_checkPacked hchk hs.hpc hdesc' (by rw [hsh]; rfl)
  have hb := decCTgt_bound hdec
  rw [chain_pb2_eq_sb2 hpcB.symm hf1' hhf1 (checkMeta_words_lt hm)] at hb
  exact hb

public theorem Chain2C8FirstInv.hs1 {consts w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {k2 : BaseKind} {ch : SuperChain}
    (h : Chain2C8FirstInv consts w pcByte hi mem k2 ch) :
    Frame.SlotOk hi (ss1 w pcByte h.props.2.2.2.1 h.props.2.2.1) := by
  have hhf1 := h.props.2.2.2.1
  obtain ⟨_, P, pp, bank, hchk, rfl, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  have hm := (checkPacked_sound hchk).1; have hs := hbh.bankSafe
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc' : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc :=
    (congrArg superDescOfOp? (chain_pb0_off hpcB.symm hf1' hf1)).trans hdesc
  have hdec := decodeJtstC8_of_checkPacked hchk hs.hpc hdesc' (by rw [hsh]; rfl)
  have hcode1 := decCTgt_eq hdec
  have hins : Frame.SlotOk hi (ps1 pp.words ((pcByte >>> 3) * 8) hf1' (checkMeta_words_lt hm)) :=
    chain_cast_hins hcode1 hs.hins
  rwa [chain_ps1_eq_ss1 hpcB.symm hf1' hhf1 (checkMeta_words_lt hm)] at hins

private theorem chain_jtstC8_step_false {P : Prog} {pc : USize} {hi mem : ByteArray}
    {bank : CallBank} (hs : BankSafe P ⟨pc, hi, mem, bank⟩)
    {s1 : Slot} {mask : UInt64} {tgt : UInt32}
    (hcode : P.code.uget pc hs.hpc = .jtst s1 mask tgt)
    {hs1 : Frame.SlotOk hi s1}
    (hcond : ¬ ((Frame.get hi s1 hs1 hs.hhi &&& mask) != 0) = true) :
    stepBank P ⟨pc, hi, mem, bank⟩ hs = .next (pc + 1) hi mem bank := by
  rw [chain_stepBank_of_instr_eq hs hcode (chain_cast_hins hcode hs.hins)]
  dsimp only [stepBankAux, stepBankNonCall, isCallOrRet, VM.stepSafeAux, BankOut.ofLoopOut]
  simp only [↓reduceDIte]
  rw [ite_eq_right hcond]

public theorem Chain2C8FirstInv.h2 {consts w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {k2 : BaseKind} {ch : SuperChain}
    (h : Chain2C8FirstInv consts w pcByte hi mem k2 ch)
    (hcond : ¬ ((Frame.get hi (ss1 w pcByte h.props.2.2.2.1 h.props.2.2.1) h.hs1 h.props.1 &&&
      consts.ugetUInt64LE ((sb2 w pcByte h.props.2.2.2.1 h.props.2.2.1).toUSize * 8)
        (pack_u8_mul8_le h.hcb)) != 0) = true) :
    VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨(pcByte >>> 3) + 1, hi, mem, [],
      0⟩ (decodeBaseWord k2 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1) := by
  have hhf1 := h.props.2.2.2.1; have hhf2 := h.props.2.2.2.2
  have hhs1 := h.hs1; have hhcb := h.hcb
  obtain ⟨hnc2, P, pp, bank, hchk, rfl, rfl, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  have hm := (checkPacked_sound hchk).1; have hs := hbh.bankSafe
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc' : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc :=
    (congrArg superDescOfOp? (chain_pb0_off hpcB.symm hf1' hf1)).trans hdesc
  have hdec := decodeJtstC8_of_checkPacked hchk hs.hpc hdesc' (by rw [hsh]; rfl)
  have hcode1 := decCTgt_eq hdec
  have hs1Eq := chain_ps1_eq_ss1 hpcB.symm hf1' hhf1 (checkMeta_words_lt hm)
  have hb2Eq := chain_pb2_eq_sb2 hpcB.symm hf1' hhf1 (checkMeta_words_lt hm)
  have hmEq := chain_uget64_u8_congr hb2Eq
    (pack_u8_mul8_le (decCTgt_bound hdec)) (pack_u8_mul8_le hhcb)
  have hgetEq : Frame.get hi (ps1 pp.words ((pcByte >>> 3) * 8) hf1' (checkMeta_words_lt hm))
      (chain_cast_hins hcode1 hs.hins) hs.hhi =
      Frame.get hi (ss1 pp.words pcByte hhf1 (checkMeta_words_lt hm)) hhs1 hs.hhi :=
    chain_frame_get_slot hs1Eq
  have hstep1 := chain_jtstC8_step_false hs hcode1
    (hs1 := chain_cast_hins hcode1 hs.hins) (by rw [hgetEq, hmEq]; exact hcond)
  have hp1 := hbh.next hstep1
  have ⟨_, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc (chain_descW hchk hpcB hs.hpc hdesc)
  rw [hsh] at hm1; obtain ⟨h1Nat, _, _, _, hbyte2⟩ := hm1
  exact chain_instrSafe_empty hp1.bankSafe
    (chain_code_next hchk hp1.bankSafe.hpc (by rw [chain_pcByte_add8,
      ← hpcB]) hhf2 (by simpa only [chain_pc_add1_toNat hm h1Nat] using hbyte2) hnc2)

public theorem st4_size_lt {mem : ByteArray} {a : USize} {v : UInt64} {ha : a.toNat + 3 < mem.size}
    {hmem : mem.size < USize.size} : (st4 mem a v ha hmem).size < USize.size := by
  unfold st4; rw [ByteArray.size_usetUInt32LE]; exact hmem

/-! ## 3. Straight-Line Frame Writes, Declarative `aux_*`, & Slot-Forwarding Lemmas -/

@[expose, always_inline] public def cset2 (hi : ByteArray) (hhi : hi.size < USize.size)
    (d0 d1 : Slot) (v0 v1 : UInt64) (hd0 : Frame.SlotOk hi d0)
      (hd1 : Frame.SlotOk hi d1) : ByteArray :=
  let hi1 := Frame.set hi d0 v0 hd0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
  Frame.set hi1 d1 v1 (chain_slotOk_of_eq hsz1.symm hd1) (chain_lt_of_eq hsz1 hhi)

@[expose, always_inline] public def cset3 (hi : ByteArray) (hhi : hi.size < USize.size)
    (d0 d1 d2 : Slot) (v0 v1 v2 : UInt64)
    (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) (hd2 : Frame.SlotOk hi d2) : ByteArray :=
  let hi1 := Frame.set hi d0 v0 hd0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
  let hi2 := Frame.set hi1 d1 v1 (chain_slotOk_of_eq hsz1.symm hd1) (chain_lt_of_eq hsz1 hhi)
  have hsz2 : hi2.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz1
  Frame.set hi2 d2 v2 (chain_slotOk_of_eq hsz2.symm hd2) (chain_lt_of_eq hsz2 hhi)

@[expose, always_inline] public def cset4 (hi : ByteArray) (hhi : hi.size < USize.size)
    (d0 d1 d2 d3 : Slot) (v0 v1 v2 v3 : UInt64)
    (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) (hd2 : Frame.SlotOk hi d2)
      (hd3 : Frame.SlotOk hi d3) : ByteArray :=
  let hi1 := Frame.set hi d0 v0 hd0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
  let hi2 := Frame.set hi1 d1 v1 (chain_slotOk_of_eq hsz1.symm hd1) (chain_lt_of_eq hsz1 hhi)
  have hsz2 : hi2.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz1
  let hi3 := Frame.set hi2 d2 v2 (chain_slotOk_of_eq hsz2.symm hd2) (chain_lt_of_eq hsz2 hhi)
  have hsz3 : hi3.size = hi.size := (Frame.set_size _ _ _ _ _).trans hsz2
  Frame.set hi3 d3 v3 (chain_slotOk_of_eq hsz3.symm hd3) (chain_lt_of_eq hsz3 hhi)

public theorem aux_ok {hi : ByteArray} {s : Slot} (h : Frame.SlotOk hi s) : Frame.SlotOk hi s := h
public theorem aux_lt {a b : Nat} (h : a < b) : a < b := h

public theorem aux_step2 {k : BaseKind} {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
      {hmem : mem.size < USize.size}
    {hs : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pc + 1, hi, mem, [], 0⟩
        (decodeBaseWord k w o hf hz)}
    (h : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0,
      0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) hs =
        .next ((pc + 1) + 1) hi' mem' ⟨[], [], 0, 0⟩) :
    VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩
      hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) hs =
        .next (pc + 2) hi' mem' ⟨[], [], 0, 0⟩ :=
  usize_add_one_add_one pc ▸ h

public theorem aux_step3 {k : BaseKind} {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
      {hmem : mem.size < USize.size}
    {hs : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pc + 2, hi, mem, [], 0⟩
        (decodeBaseWord k w o hf hz)}
    (h : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0,
      0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) hs =
        .next ((pc + 2) + 1) hi' mem' ⟨[], [], 0, 0⟩) :
    VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩
      hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) hs =
        .next (pc + 3) hi' mem' ⟨[], [], 0, 0⟩ :=
  usize_add_two_add_one pc ▸ h

public theorem aux_br_step2 {k : BaseKind} {w : ByteArray} {o pc tgt : USize}
  {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
      {hmem : mem.size < USize.size}
    {c : Prop} [Decidable c] {hs : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩
      ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord k w o hf hz)}
    (h : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0,
      0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) hs =
        .next (if c then tgt else (pc + 1) + 1) hi' mem' ⟨[], [], 0, 0⟩) :
    VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩
      hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) hs =
        .next (if c then tgt else pc + 2) hi' mem' ⟨[], [], 0, 0⟩ :=
  usize_add_one_add_one pc ▸ h

public theorem aux_br_step3 {k : BaseKind} {w : ByteArray} {o pc tgt : USize}
  {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
      {hmem : mem.size < USize.size}
    {c : Prop} [Decidable c] {hs : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩
      ⟨pc + 2, hi, mem, [], 0⟩ (decodeBaseWord k w o hf hz)}
    (h : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0,
      0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) hs =
        .next (if c then tgt else (pc + 2) + 1) hi' mem' ⟨[], [], 0, 0⟩) :
    VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩
      hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord k w o hf hz) hs =
        .next (if c then tgt else pc + 3) hi' mem' ⟨[], [], 0, 0⟩ :=
  usize_add_two_add_one pc ▸ h

local macro "as1" : term =>
  `(ss1 $(Lean.mkIdent `w) $(Lean.mkIdent `o) $(Lean.mkIdent `hf) $(Lean.mkIdent `hz))
local macro "as2" : term =>
  `(ss2 $(Lean.mkIdent `w) $(Lean.mkIdent `o) $(Lean.mkIdent `hf) $(Lean.mkIdent `hz))
local macro "as3" : term =>
  `(ss3 $(Lean.mkIdent `w) $(Lean.mkIdent `o) $(Lean.mkIdent `hf) $(Lean.mkIdent `hz))
local macro "as4" : term =>
  `(ss4 $(Lean.mkIdent `w) $(Lean.mkIdent `o) $(Lean.mkIdent `hf) $(Lean.mkIdent `hz))
local macro "ab2u" : term =>
  `((sb2 $(Lean.mkIdent `w) $(Lean.mkIdent `o) $(Lean.mkIdent `hf) $(Lean.mkIdent `hz)).toUInt64)
local macro "ab3u" : term =>
  `((sb3 $(Lean.mkIdent `w) $(Lean.mkIdent `o) $(Lean.mkIdent `hf) $(Lean.mkIdent `hz)).toUInt64)
local macro "aimm" : term =>
  `(simm $(Lean.mkIdent `w) $(Lean.mkIdent `o) $(Lean.mkIdent `hf) $(Lean.mkIdent `hz))
local macro "aimmu" : term =>
  `((simm $(Lean.mkIdent `w) $(Lean.mkIdent `o) $(Lean.mkIdent `hf) $(Lean.mkIdent `hz)).toUInt64)

local macro "def_aux!" k:ident pcOut:term:max hiOut:term:max memOut:term:max : command => do
  let thm := Lean.mkIdent (.mkSimple s!"aux_{k.getId}")
  let ctor := Lean.mkIdent (`BaseKind ++ k.getId)
  let w := Lean.mkIdent `w; let o := Lean.mkIdent `o; let pc := Lean.mkIdent `pc
  let hf := Lean.mkIdent `hf; let hz := Lean.mkIdent `hz; let hi := Lean.mkIdent `hi
  let mem := Lean.mkIdent `mem; let hhi := Lean.mkIdent `hhi; let hmem := Lean.mkIdent `hmem
  let hs := Lean.mkIdent `hs
  `(public theorem $thm {$w : ByteArray} {$o $pc : USize} {$hf : ($o).toNat + 8 ≤ ($w).size}
        {$hz : ($w).size < superWordsLimit} {$hi $mem : ByteArray}
        {$hhi : ($hi).size < USize.size} {$hmem : ($mem).size < USize.size}
        ($hs : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨$pc, $hi, $mem, [],
          0⟩ (decodeBaseWord $ctor $w $o $hf $hz)) :
        VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl $pc $hi $mem ⟨[], [], 0, 0⟩
          $hmem $hhi superNilPoolOk
          false (fun hm => Bool.noConfusion hm) (decodeBaseWord $ctor $w $o $hf $hz) $hs =
          .next $pcOut $hiOut $memOut ⟨[], [], 0, 0⟩ := by
      first
      | rfl
      | (dsimp only [decodeBaseWord, VM.stepSafeAux, cset2];
         first | rfl | simp only [u64_and_allOnes_eq] | simp only [superLd4_and_ffffffff]
               | simp only [superLd1_and_ff] | simp only [Bool.false_eq_true, ↓reduceDIte]
               | (rw [VM.vmEvalCmp_eq]; dsimp only [evalCmp, evalCmpBool];
                  try simp only [decide_eq_true_eq])))

def_aux! shlI64    (pc + 1) (Frame.set hi as1 (Frame.get hi as2 (aux_ok hs.2) hhi <<< ab3u)
  (aux_ok hs.1) hhi) mem
def_aux! shlI32    (pc + 1) (Frame.set hi as1 ((Frame.get hi as2 (aux_ok hs.2) hhi <<< ab3u)
  &&& 0xffffffff) (aux_ok hs.1) hhi) mem
def_aux! lshrI     (pc + 1) (Frame.set hi as1 (Frame.get hi as2 (aux_ok hs.2) hhi >>> ab3u)
  (aux_ok hs.1) hhi) mem
def_aux! addM64    (pc + 1) (Frame.set hi as1 (Frame.get hi as2 (aux_ok hs.2.1) hhi + Frame.get hi
  as3 (aux_ok hs.2.2) hhi) (aux_ok hs.1) hhi) mem
def_aux! addI64    (pc + 1) (Frame.set hi as1 (Frame.get hi as2 (aux_ok hs.2) hhi + aimmu)
  (aux_ok hs.1) hhi) mem
def_aux! addI32    (pc + 1) (Frame.set hi as1 ((Frame.get hi as2 (aux_ok hs.2) hhi + aimmu)
  &&& 0xffffffff) (aux_ok hs.1) hhi) mem
def_aux! or        (pc + 1) (Frame.set hi as1 (Frame.get hi as2 (aux_ok hs.2.1) hhi ||| Frame.get hi
  as3 (aux_ok hs.2.2) hhi) (aux_ok hs.1) hhi) mem
def_aux! andI32    (pc + 1) (Frame.set hi as1 (Frame.get hi as2 (aux_ok hs.2) hhi &&& aimmu)
  (aux_ok hs.1) hhi) mem
def_aux! mov       (pc + 1) (Frame.set hi as1 (Frame.get hi as2 (aux_ok hs.2) hhi) (aux_ok hs.1)
  hhi) mem
def_aux! movI32    (pc + 1) (Frame.set hi as1 aimmu (aux_ok hs) hhi) mem
def_aux! cmpIult32 (pc + 1) (Frame.set hi as1 (if Frame.get hi as2 (aux_ok hs.2) hhi < aimmu
  then 1 else 0) (aux_ok hs.1) hhi) mem
def_aux! cmpIuge32 (pc + 1) (Frame.set hi as1 (if aimmu ≤ Frame.get hi as2 (aux_ok hs.2) hhi
  then 1 else 0) (aux_ok hs.1) hhi) mem
def_aux! ld1       (pc + 1) (Frame.set hi as1 (ld1 mem (Frame.get hi as2 (aux_ok hs.2.1)
  hhi).toUSize (aux_lt (hs.2.2 hhi hs.2.1))) (aux_ok hs.1) hhi) mem
def_aux! ld4       (pc + 1) (Frame.set hi as1 (ld4 mem (Frame.get hi as2 (aux_ok hs.2.1)
  hhi).toUSize (aux_lt (hs.2.2 hhi hs.2.1)) hmem) (aux_ok hs.1) hhi) mem
def_aux! ld8       (pc + 1) (Frame.set hi as1 (ld8 mem (Frame.get hi as2 (aux_ok hs.2.1)
  hhi).toUSize (aux_lt (hs.2.2 hhi hs.2.1)) hmem) (aux_ok hs.1) hhi) mem
def_aux! ld1x      (pc + 1) (Frame.set hi as1 (ld1 mem (Frame.get hi as2 (aux_ok hs.2.1) hhi +
  Frame.get hi as3 (aux_ok hs.2.2.1) hhi + aimmu).toUSize
    (aux_lt (hs.2.2.2 hhi hs.2.1 hs.2.2.1))) (aux_ok hs.1) hhi) mem
def_aux! ld4x      (pc + 1) (Frame.set hi as1 (ld4 mem (Frame.get hi as2 (aux_ok hs.2.1) hhi +
  (Frame.get hi as3 (aux_ok hs.2.2.1) hhi <<< 2) + aimmu).toUSize
    (aux_lt (hs.2.2.2 hhi hs.2.1 hs.2.2.1)) hmem) (aux_ok hs.1) hhi) mem
def_aux! st1       (pc + 1) hi (st1 mem (Frame.get hi as2 (aux_ok hs.2.1) hhi).toUSize (Frame.get hi
  as1 (aux_ok hs.1) hhi) (aux_lt (hs.2.2 hhi hs.2.1)))
def_aux! st4       (pc + 1) hi (st4 mem (Frame.get hi as2 (aux_ok hs.2.1) hhi).toUSize (Frame.get hi
  as1 (aux_ok hs.1) hhi) (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
def_aux! st8       (pc + 1) hi (st8 mem (Frame.get hi as2 (aux_ok hs.2.1) hhi).toUSize (Frame.get hi
  as1 (aux_ok hs.1) hhi) (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
def_aux! jmp       (aimm >>> 3).toUSize hi mem
def_aux! jult      (if Frame.get hi as1 (aux_ok hs.1) hhi < Frame.get hi as2 (aux_ok hs.2) hhi then
  (aimm >>> 3).toUSize else pc + 1) hi mem
def_aux! juge      (if Frame.get hi as2 (aux_ok hs.2) hhi ≤ Frame.get hi as1 (aux_ok hs.1) hhi then
  (aimm >>> 3).toUSize else pc + 1) hi mem
def_aux! jnz       (if Frame.get hi as1 (aux_ok hs) hhi != 0 then (aimm >>> 3).toUSize else pc + 1)
  hi mem
def_aux! jeqI8     (if Frame.get hi as1 (aux_ok hs) hhi == ab2u then (aimm >>> 3).toUSize
  else pc + 1) hi mem
def_aux! jneI8     (if Frame.get hi as1 (aux_ok hs) hhi != ab2u then (aimm >>> 3).toUSize
  else pc + 1) hi mem
def_aux! st4x      (pc + 1) hi (st4 mem (Frame.get hi as2 (aux_ok hs.2.1) hhi +
  (Frame.get hi as3 (aux_ok hs.2.2.1) hhi <<< 2) + aimmu).toUSize
  (Frame.get hi as1 (aux_ok hs.1) hhi) (aux_lt (hs.2.2.2 hhi hs.2.1 hs.2.2.1)) hmem)
def_aux! jne       (if Frame.get hi as1 (aux_ok hs.1) hhi != Frame.get hi as2 (aux_ok hs.2) hhi then
  (aimm >>> 3).toUSize else pc + 1) hi mem
def_aux! jtst8     (if (Frame.get hi as1 (aux_ok hs) hhi &&& ab2u) != 0 then
  (aimm >>> 3).toUSize else pc + 1) hi mem
def_aux! jntst8    (if (Frame.get hi as1 (aux_ok hs) hhi &&& ab2u) == 0 then
  (aimm >>> 3).toUSize else pc + 1) hi mem
def_aux! select    (pc + 1) (Frame.set hi as1 (if Frame.get hi as2 (aux_ok hs.2.1) hhi != 0 then
  Frame.get hi as3 (aux_ok hs.2.2.1) hhi else Frame.get hi as4 (aux_ok hs.2.2.2) hhi)
  (aux_ok hs.1) hhi) mem
def_aux! cmpEq     (pc + 1) (Frame.set hi as1 (if Frame.get hi as2 (aux_ok hs.2.1) hhi ==
  Frame.get hi as3 (aux_ok hs.2.2) hhi then 1 else 0) (aux_ok hs.1) hhi) mem
def_aux! cmpUlt    (pc + 1) (Frame.set hi as1 (if Frame.get hi as2 (aux_ok hs.2.1) hhi <
  Frame.get hi as3 (aux_ok hs.2.2) hhi then 1 else 0) (aux_ok hs.1) hhi) mem
def_aux! cmpUgt    (pc + 1) (Frame.set hi as1 (if Frame.get hi as3 (aux_ok hs.2.2) hhi <
  Frame.get hi as2 (aux_ok hs.2.1) hhi then 1 else 0) (aux_ok hs.1) hhi) mem
def_aux! cmpUge    (pc + 1) (Frame.set hi as1 (if Frame.get hi as3 (aux_ok hs.2.2) hhi ≤
  Frame.get hi as2 (aux_ok hs.2.1) hhi then 1 else 0) (aux_ok hs.1) hhi) mem
def_aux! cmpIeq32  (pc + 1) (Frame.set hi as1 (if Frame.get hi as2 (aux_ok hs.2) hhi ==
  aimmu then 1 else 0) (aux_ok hs.1) hhi) mem
def_aux! cmpIne32  (pc + 1) (Frame.set hi as1 (if Frame.get hi as2 (aux_ok hs.2) hhi !=
  aimmu then 1 else 0) (aux_ok hs.1) hhi) mem
def_aux! ld8d      (pc + 1) (Frame.set hi as1 (ld8 mem (Frame.get hi as2 (aux_ok hs.2.1) hhi +
  aimmu).toUSize (aux_lt (hs.2.2 hhi hs.2.1)) hmem) (aux_ok hs.1) hhi) mem
def_aux! subI64    (pc + 1) (Frame.set hi as1 (Frame.get hi as2 (aux_ok hs.2) hhi - aimmu)
  (aux_ok hs.1) hhi) mem
def_aux! orI32     (pc + 1) (Frame.set hi as1 (Frame.get hi as2 (aux_ok hs.2) hhi ||| aimmu)
  (aux_ok hs.1) hhi) mem
def_aux! jsgt8     (if (Frame.get hi as1 (aux_ok hs) hhi &&& 0xff) - 1 < 0x7f then
  (aimm >>> 3).toUSize else pc + 1) hi mem

public theorem aux_subb {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
  {hz : w.size < superWordsLimit}
    {hi mem : ByteArray} {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[], #[], #[], 0, 0⟩ ⟨pc, hi, mem, [], 0⟩
        (decodeBaseWord .subb w o hf hz)) :
    let va := Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2.1) hhi
    let vb := Frame.get hi (ss4 w o hf hz) (aux_ok hs.2.2.2.1) hhi
    let cin : UInt64 := (decide (Frame.get hi (ss5 w o hf hz) (aux_ok hs.2.2.2.2) hhi !=
      0)).toUInt64
    let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl pc hi mem
        ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .subb w o hf hz) hs =
      .next (pc + 1) (cset2 hi hhi (ss1 w o hf hz) (ss2 w o hf hz) (va - vb - cin) r1 (aux_ok hs.1)
        (aux_ok hs.2.1)) mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux, cset2]; simp only [u64_and_allOnes_eq]

public theorem frame_get_set_same' {hi : ByteArray} {d s : Slot} {v : UInt64}
  {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    (heq : s = d) {hs : Frame.SlotOk (Frame.set hi d v hd hhi) s}
      {hhi' : (Frame.set hi d v hd hhi).size < USize.size} :
    Frame.get (Frame.set hi d v hd hhi) s hs hhi' = v := by
      subst heq; exact Frame.get_set_same hi s v hd hhi

public theorem frame_get_set_other' {hi : ByteArray} {d s : Slot} {v : UInt64}
  {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    (hne : d ≠ s) (hs : Frame.SlotOk hi s) {hs' : Frame.SlotOk (Frame.set hi d v hd hhi) s}
      {hhi' : (Frame.set hi d v hd hhi).size < USize.size} :
    Frame.get (Frame.set hi d v hd hhi) s hs' hhi' = Frame.get hi s hs hhi :=
      Frame.get_set_other hi d s v hne hd hs hhi

public theorem chain_addr_eq {a b : UInt64} {k m : Nat} (h : a =
  b) (ha : a.toUSize.toNat + k < m) : b.toUSize.toNat + k < m := h ▸ ha
public theorem chain_addr1_eq {a b : UInt64} {m : Nat} (h : a =
  b) (ha : a.toUSize.toNat < m) : b.toUSize.toNat < m := h ▸ ha
public theorem chain_bin_congr (f : UInt64 → UInt64 → UInt64) {a a' b b' : UInt64} (ha : a =
  a') (hb : b = b') : f a b = f a' b' := by subst ha; subst hb; rfl

public theorem frame_get_set2_other_other {hi : ByteArray} {d1 d2 s : Slot} {v1 v2 : UInt64}
    {hd1 : Frame.SlotOk hi d1} {hhi : hi.size < USize.size}
      {hd2 : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) d2}
    {hhi1 : (Frame.set hi d1 v1 hd1 hhi).size < USize.size}
    {hs2 : Frame.SlotOk (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 hhi1) s}
    {hhi2 : (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 hhi1).size < USize.size}
    (hne2 : d2 ≠ s) (hne1 : d1 ≠ s) (hs : Frame.SlotOk hi s) :
    Frame.get (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 hhi1) s hs2 hhi2 =
      Frame.get hi s hs hhi :=
  (Frame.get_set_other _ d2 s v2 hne2 hd2 (chain_slotOk_to_set hs) hhi1).trans
    (Frame.get_set_other hi d1 s v1 hne1 hd1 hs hhi)

public theorem frame_get_set2_other_same {hi : ByteArray} {d1 d2 s : Slot} {v1 v2 : UInt64}
    {hd1 : Frame.SlotOk hi d1} {hhi : hi.size < USize.size}
      {hd2 : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) d2}
    {hhi1 : (Frame.set hi d1 v1 hd1 hhi).size < USize.size}
    {hs2 : Frame.SlotOk (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 hhi1) s}
    {hhi2 : (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 hhi1).size < USize.size}
    (hne2 : d2 ≠ s) (heq1 : s = d1) :
    Frame.get (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 hhi1) s hs2 hhi2 = v1 := by
  subst heq1
  exact (Frame.get_set_other _ d2 s v2 hne2 hd2 (chain_slotOk_to_set hd1) hhi1).trans
    (Frame.get_set_same hi s v1 hd1 hhi)

public theorem frame_get_set2_same_add {hi : ByteArray} {d1 d2 a2 b2 s : Slot} {v1 : UInt64}
    {hd1 : Frame.SlotOk hi d1} {hhi : hi.size < USize.size}
    {ha2' : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) a2}
      {hb2' : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) b2}
    {hd2 : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) d2}
      {hhi1 : (Frame.set hi d1 v1 hd1 hhi).size < USize.size}
    {hs2 : Frame.SlotOk (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2
      (Frame.get (Frame.set hi d1 v1 hd1 hhi) a2 ha2' hhi1 + Frame.get (Frame.set hi d1 v1 hd1 hhi)
        b2 hb2' hhi1) hd2 hhi1) s}
    {hhi2 : (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2
      (Frame.get (Frame.set hi d1 v1 hd1 hhi) a2 ha2' hhi1 + Frame.get (Frame.set hi d1 v1 hd1 hhi)
        b2 hb2' hhi1) hd2 hhi1).size < USize.size}
    (heq2 : s = d2) (hne1 : d1 ≠ a2) (heq1 : b2 = d1) (ha2 : Frame.SlotOk hi a2) :
    Frame.get (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2
      (Frame.get (Frame.set hi d1 v1 hd1 hhi) a2 ha2' hhi1 + Frame.get (Frame.set hi d1 v1 hd1 hhi)
        b2 hb2' hhi1) hd2 hhi1) s hs2 hhi2 =
      Frame.get hi a2 ha2 hhi + v1 := by
  subst heq2
  subst heq1
  rw [Frame.get_set_same, Frame.get_set_other hi b2 a2 v1 hne1 hd1 ha2 hhi, Frame.get_set_same]

private theorem chain_ok1 {hi : ByteArray} {d s : Slot} {v : UInt64}
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk (Frame.set hi d v hd hhi) s) : Frame.SlotOk hi s :=
  chain_slotOk_of_eq (Frame.set_size hi d v hd hhi) hs

private theorem chain_ok2 {hi : ByteArray} {d1 d2 s : Slot} {v1 v2 : UInt64}
    (hd1 : Frame.SlotOk hi d1) (hhi : hi.size < USize.size)
    (hd2 : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) d2)
    (hs : Frame.SlotOk (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 chain_set_lt) s) :
    Frame.SlotOk hi s :=
  chain_slotOk_of_eq (Frame.set_size hi d1 v1 hd1 hhi)
    (chain_slotOk_of_eq (Frame.set_size _ d2 v2 hd2 chain_set_lt) hs)

@[expose, always_inline] public def Chain2Inv.withProps {α : Type}
    {w : ByteArray} {pcByte : USize} {hi mem : ByteArray} {k1 k2 : BaseKind} {ch : SuperChain}
    (hInv : Chain2Inv w pcByte hi mem k1 k2 ch)
    (k : (hhi : hi.size < USize.size) → (hmem : mem.size < USize.size) →
         (hz : w.size < superWordsLimit) → (hf1 : pcByte.toNat + 8 ≤ w.size) →
         (hf2 : (pcByte + 8).toNat + 8 ≤ w.size) → α) : α :=
  k hInv.props.1 hInv.props.2.1 hInv.props.2.2.1 hInv.props.2.2.2.1 hInv.props.2.2.2.2

@[expose, always_inline] public def Chain3Inv.withProps {α : Type}
    {w : ByteArray} {pcByte : USize} {hi mem : ByteArray} {k1 k2 k3 : BaseKind} {ch : SuperChain}
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 ch)
    (k : (hhi : hi.size < USize.size) → (hmem : mem.size < USize.size) →
         (hz : w.size < superWordsLimit) → (hf1 : pcByte.toNat + 8 ≤ w.size) →
         (hf2 : (pcByte + 8).toNat + 8 ≤ w.size) → (hf3 : (pcByte + 16).toNat + 8 ≤ w.size) →
         α) : α :=
  k hInv.props.1 hInv.props.2.1 hInv.props.2.2.1 hInv.props.2.2.2.1
    hInv.props.2.2.2.2.1 hInv.props.2.2.2.2.2

private theorem chain_pair_addr_same {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k : Nat} {k1 k2 : BaseKind}
    (hInv : Chain2Inv w pcByte hi mem k1 k2 .pairD1EqS2)
    (hhi : hi.size < USize.size) {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hs2_21 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hs2_22 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) →
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz)
        hs2_21 chain_set_lt).toUSize.toNat + k < mem.size) :
    v1.toUSize.toNat + k < mem.size := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  exact chain_addr_eq (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm) (hs := hs2_21)
    (hhi' := chain_set_lt)) (hs2_22 chain_set_lt hs2_21)

private theorem chain_pair_addr_other {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k : Nat} {k1 k2 : BaseKind}
    (hInv : Chain2Inv w pcByte hi mem k1 k2 .pairD1EqS1NeS2)
    {hhi : hi.size < USize.size} {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz))
    (hs2_21 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hs2_22 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) →
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz)
        hs2_21 chain_set_lt).toUSize.toNat + k < mem.size) :
    (Frame.get hi (ss2 w (pcByte + 8) hf2 hz) ha2Ok hhi).toUSize.toNat + k < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  exact chain_addr_eq (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) ha2Ok (hs' := hs2_21)
    (hhi' := chain_set_lt)) (hs2_22 chain_set_lt hs2_21)

private theorem chain_tri_shlAddLd_addr {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k : Nat} {k1 k2 k3 : BaseKind}
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 .triShlAddLd)
    {hhi : hi.size < USize.size} {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    {hf3 : (pcByte + 16).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (ha2' : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hb2' : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss3 w (pcByte + 8) hf2 hz))
    (hd2 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss1 w (pcByte + 8) hf2 hz))
    (ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz))
    (hs3_21 : Frame.SlotOk (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss1 w (pcByte + 8) hf2 hz)
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) ha2'
        chain_set_lt + Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss3 w (pcByte + 8) hf2 hz) hb2' chain_set_lt) hd2 chain_set_lt)
      (ss2 w (pcByte + 16) hf3 hz))
    (hs3_22 : (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss1 w (pcByte + 8) hf2 hz)
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) ha2'
        chain_set_lt + Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss3 w (pcByte + 8) hf2 hz) hb2' chain_set_lt) hd2 chain_set_lt).size < USize.size →
      Frame.SlotOk (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss1 w (pcByte + 8) hf2 hz)
        (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) ha2'
          chain_set_lt + Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
          (ss3 w (pcByte + 8) hf2 hz) hb2' chain_set_lt) hd2 chain_set_lt)
        (ss2 w (pcByte + 16) hf3 hz) →
      (Frame.get (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss1 w (pcByte + 8) hf2 hz)
        (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) ha2'
          chain_set_lt + Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
          (ss3 w (pcByte + 8) hf2 hz) hb2' chain_set_lt) hd2 chain_set_lt)
        (ss2 w (pcByte + 16) hf3 hz) hs3_21 (chain_set_lt (hhi := chain_set_lt))).toUSize.toNat +
        k < mem.size) :
    (Frame.get hi (ss2 w (pcByte + 8) hf2 hz) ha2Ok hhi + v1).toUSize.toNat + k < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  exact chain_addr_eq (frame_get_set2_same_add (hd2 := hd2)
    (chain_u8_toUInt16_eq hch.2.symm) (chain_u8_toUInt16_ne hch.1.2)
    (chain_u8_toUInt16_eq hch.1.1.symm) ha2Ok)
    (hs3_22 (chain_set_lt (hhi := chain_set_lt)) hs3_21)

private theorem chain_pairAny_addr {hi mem : ByteArray} {d1 a2 : Slot} {v1 : UInt64} {k : Nat}
    (hd1 : Frame.SlotOk hi d1) {hhi : hi.size < USize.size} (ha2Ok : Frame.SlotOk hi a2)
    (hs2_21 : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) a2)
    (hs2_22 : (Frame.set hi d1 v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) a2 →
      (Frame.get (Frame.set hi d1 v1 hd1 hhi) a2 hs2_21 chain_set_lt).toUSize.toNat + k <
        mem.size) :
    (if a2 == d1 then v1 else Frame.get hi a2 ha2Ok hhi).toUSize.toNat + k < mem.size := by
  by_cases heq : a2 = d1
  · simp only [heq, beq_self_eq_true, ↓reduceIte]
    exact chain_addr_eq (frame_get_set_same' heq (hs := hs2_21) (hhi' := chain_set_lt))
      (hs2_22 chain_set_lt hs2_21)
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
    exact chain_addr_eq (frame_get_set_other' (Ne.symm heq) ha2Ok (hs' := hs2_21)
      (hhi' := chain_set_lt)) (hs2_22 chain_set_lt hs2_21)

private theorem chain_ebb_step_neg {c : Prop} [Decidable c] (hc : ¬ c)
    {t f : USize} {hi mem : ByteArray} {r : VM.LoopOut}
    (h : r = .next (if c then t else f) hi mem ⟨[], [], 0, 0⟩) :
    r = .next f hi mem ⟨[], [], 0, 0⟩ := by
  rw [ite_eq_right hc] at h; exact h

/-! ## 4. All `K=32` Chain-Validated Specialized `@[always_inline]` Executors -/

local macro "w1_s1" : term =>
  `(ss1 $(Lean.mkIdent `w) $(Lean.mkIdent `pcByte) $(Lean.mkIdent `hf1) $(Lean.mkIdent `hz))
local macro "w1_s2" : term =>
  `(ss2 $(Lean.mkIdent `w) $(Lean.mkIdent `pcByte) $(Lean.mkIdent `hf1) $(Lean.mkIdent `hz))
local macro "w1_s3" : term =>
  `(ss3 $(Lean.mkIdent `w) $(Lean.mkIdent `pcByte) $(Lean.mkIdent `hf1) $(Lean.mkIdent `hz))
local macro "w1_b2u" : term =>
  `((sb2 $(Lean.mkIdent `w) $(Lean.mkIdent `pcByte) $(Lean.mkIdent `hf1)
      $(Lean.mkIdent `hz)).toUInt64)
local macro "w1_b3u" : term =>
  `((sb3 $(Lean.mkIdent `w) $(Lean.mkIdent `pcByte) $(Lean.mkIdent `hf1)
      $(Lean.mkIdent `hz)).toUInt64)
local macro "w1_immu" : term =>
  `((simm $(Lean.mkIdent `w) $(Lean.mkIdent `pcByte) $(Lean.mkIdent `hf1)
      $(Lean.mkIdent `hz)).toUInt64)
local macro "w1_imms" : term =>
  `((simm $(Lean.mkIdent `w) $(Lean.mkIdent `pcByte) $(Lean.mkIdent `hf1)
      $(Lean.mkIdent `hz)).toUSize)
local macro "w2_s1" : term =>
  `(ss1 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 8) $(Lean.mkIdent `hf2) $(Lean.mkIdent `hz))
local macro "w2_s2" : term =>
  `(ss2 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 8) $(Lean.mkIdent `hf2) $(Lean.mkIdent `hz))
local macro "w2_s3" : term =>
  `(ss3 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 8) $(Lean.mkIdent `hf2) $(Lean.mkIdent `hz))
local macro "w2_s4" : term =>
  `(ss4 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 8) $(Lean.mkIdent `hf2) $(Lean.mkIdent `hz))
local macro "w2_b1_u16" : term =>
  `((sb1 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 8) $(Lean.mkIdent `hf2)
      $(Lean.mkIdent `hz)).toUInt16)
local macro "w2_b2u" : term =>
  `((sb2 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 8) $(Lean.mkIdent `hf2)
      $(Lean.mkIdent `hz)).toUInt64)
local macro "w2_b3u" : term =>
  `((sb3 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 8) $(Lean.mkIdent `hf2)
      $(Lean.mkIdent `hz)).toUInt64)
local macro "w2_immu" : term =>
  `((simm $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 8) $(Lean.mkIdent `hf2)
      $(Lean.mkIdent `hz)).toUInt64)
local macro "w2_imms" : term =>
  `((simm $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 8) $(Lean.mkIdent `hf2)
      $(Lean.mkIdent `hz)).toUSize)
local macro "w3_s1" : term =>
  `(ss1 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 16) $(Lean.mkIdent `hf3) $(Lean.mkIdent `hz))
local macro "w3_s2" : term =>
  `(ss2 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 16) $(Lean.mkIdent `hf3) $(Lean.mkIdent `hz))
local macro "w3_s4" : term =>
  `(ss4 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 16) $(Lean.mkIdent `hf3) $(Lean.mkIdent `hz))
local macro "w3_s5" : term =>
  `(ss5 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 16) $(Lean.mkIdent `hf3) $(Lean.mkIdent `hz))
local macro "w3_b2u" : term =>
  `((sb2 $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 16) $(Lean.mkIdent `hf3)
      $(Lean.mkIdent `hz)).toUInt64)
local macro "w3_immu" : term =>
  `((simm $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 16) $(Lean.mkIdent `hf3)
      $(Lean.mkIdent `hz)).toUInt64)
local macro "w3_imms" : term =>
  `((simm $(Lean.mkIdent `w) ($(Lean.mkIdent `pcByte) + 16) $(Lean.mkIdent `hf3)
      $(Lean.mkIdent `hz)).toUSize)
local macro "pc2" : term => `($(Lean.mkIdent `pcFall))
local macro "pc3" : term => `($(Lean.mkIdent `pcFall))

local macro "def_sup2!" n:num k1:term:max k2:term:max ch:term:max body:term : command => do
  let fn := Lean.mkIdent (.mkSimple s!"execSup{n.getNat}")
  let w := Lean.mkIdent `w; let pcByte := Lean.mkIdent `pcByte; let pcFall := Lean.mkIdent `pcFall
  let hi := Lean.mkIdent `hi; let mem := Lean.mkIdent `mem
  let hInv := Lean.mkIdent `hInv; let cont := Lean.mkIdent `cont
  let hhi := Lean.mkIdent `hhi; let hmem := Lean.mkIdent `hmem; let hz := Lean.mkIdent `hz
  let hf1 := Lean.mkIdent `hf1; let hf2 := Lean.mkIdent `hf2
  `(set_option linter.unusedVariables false in
    @[expose, always_inline] public def $fn {α : Type} ($w : ByteArray) ($pcByte $pcFall : USize)
        ($hi $mem : ByteArray) ($hInv : Chain2Inv $w $pcByte $hi $mem $k1 $k2 $ch)
        ($cont : USize → ByteArray → ByteArray → α) : α :=
      Chain2Inv.withProps $hInv fun $hhi $hmem $hz $hf1 $hf2 => $body)

local macro "def_sup3!" n:num k1:term:max k2:term:max k3:term:max ch:term:max body:term : command =>
  do
  let fn := Lean.mkIdent (.mkSimple s!"execSup{n.getNat}")
  let w := Lean.mkIdent `w; let pcByte := Lean.mkIdent `pcByte; let pcFall := Lean.mkIdent `pcFall
  let hi := Lean.mkIdent `hi; let mem := Lean.mkIdent `mem
  let hInv := Lean.mkIdent `hInv; let cont := Lean.mkIdent `cont
  let hhi := Lean.mkIdent `hhi; let hmem := Lean.mkIdent `hmem; let hz := Lean.mkIdent `hz
  let hf1 := Lean.mkIdent `hf1; let hf2 := Lean.mkIdent `hf2; let hf3 := Lean.mkIdent `hf3
  `(set_option linter.unusedVariables false in
    @[expose, always_inline] public def $fn {α : Type} ($w : ByteArray) ($pcByte $pcFall : USize)
        ($hi $mem : ByteArray) ($hInv : Chain3Inv $w $pcByte $hi $mem $k1 $k2 $k3 $ch)
        ($cont : USize → ByteArray → ByteArray → α) : α :=
      Chain3Inv.withProps $hInv fun $hhi $hmem $hz $hf1 $hf2 $hf3 => $body)

local macro "def_sup2_if!" n:num k1:term:max k2:term:max ch:term:max body:term : command => do
  let fn := Lean.mkIdent (.mkSimple s!"execSup{n.getNat}")
  let w := Lean.mkIdent `w; let pcByte := Lean.mkIdent `pcByte; let pcFall := Lean.mkIdent `pcFall
  let hi := Lean.mkIdent `hi; let mem := Lean.mkIdent `mem
  let hInv := Lean.mkIdent `hInv; let cont := Lean.mkIdent `cont
  let hhi := Lean.mkIdent `hhi; let hmem := Lean.mkIdent `hmem; let hz := Lean.mkIdent `hz
  let hf1 := Lean.mkIdent `hf1; let hf2 := Lean.mkIdent `hf2
  `(set_option linter.unusedVariables false in
    @[expose, always_inline] public def $fn {α : Type} ($w : ByteArray) ($pcByte $pcFall : USize)
        ($hi $mem : ByteArray) ($hInv : Chain2Inv $w $pcByte $hi $mem $k1 $k2 $ch)
        ($cont : USize → ByteArray → ByteArray → α) : α :=
      have hp := ($hInv).props; have $hhi := hp.1; have $hmem := hp.2.1; have $hz := hp.2.2.1
      have $hf1 := hp.2.2.2.1; have $hf2 := hp.2.2.2.2
      $body)

local macro "def_sup3_if!" n:num k1:term:max k2:term:max k3:term:max ch:term:max
    body:term : command => do
  let fn := Lean.mkIdent (.mkSimple s!"execSup{n.getNat}")
  let w := Lean.mkIdent `w; let pcByte := Lean.mkIdent `pcByte; let pcFall := Lean.mkIdent `pcFall
  let hi := Lean.mkIdent `hi; let mem := Lean.mkIdent `mem
  let hInv := Lean.mkIdent `hInv; let cont := Lean.mkIdent `cont
  let hhi := Lean.mkIdent `hhi; let hmem := Lean.mkIdent `hmem; let hz := Lean.mkIdent `hz
  let hf1 := Lean.mkIdent `hf1; let hf2 := Lean.mkIdent `hf2; let hf3 := Lean.mkIdent `hf3
  `(set_option linter.unusedVariables false in
    @[expose, always_inline] public def $fn {α : Type} ($w : ByteArray) ($pcByte $pcFall : USize)
        ($hi $mem : ByteArray) ($hInv : Chain3Inv $w $pcByte $hi $mem $k1 $k2 $k3 $ch)
        ($cont : USize → ByteArray → ByteArray → α) : α :=
      have hp := ($hInv).props; have $hhi := hp.1; have $hmem := hp.2.1; have $hz := hp.2.2.1
      have $hf1 := hp.2.2.2.1; have $hf2 := hp.2.2.2.2.1; have $hf3 := hp.2.2.2.2.2
      $body)

local macro "sup_p_ld!" n:num k1:term:max k2:term:max aux1:ident ldFn:ident v1:term:max : command =>
  do
  let hi := Lean.mkIdent `hi; let mem := Lean.mkIdent `mem; let pcFall := Lean.mkIdent `pcFall
  let hInv := Lean.mkIdent `hInv; let cont := Lean.mkIdent `cont; let hhi := Lean.mkIdent `hhi
  let hmem := Lean.mkIdent `hmem
  `(def_sup2! $n $k1 $k2 .pairD1EqS2
      (let v1 := $v1
       let v2 := $ldFn $mem v1.toUSize
         (by have hs1 := ($hInv).h1; have hs2 := ($hInv).h2 ($aux1 hs1)
             exact chain_pair_addr_same $hInv $hhi hs1.1 hs2.2.1 hs2.2.2) $hmem
       $cont $pcFall (cset2 $hi $hhi w1_s1 w2_s1 v1 v2 (by exact ($hInv).h1.1)
         (by have hs1 := ($hInv).h1; exact chain_ok1 hs1.1 $hhi (($hInv).h2 ($aux1 hs1)).1)) $mem))

local macro "sup_p_st4!" n:num k1:term:max aux1:ident v1:term:max dstOk:term:max : command => do
  let hi := Lean.mkIdent `hi; let mem := Lean.mkIdent `mem; let pcFall := Lean.mkIdent `pcFall
  let hInv := Lean.mkIdent `hInv; let cont := Lean.mkIdent `cont; let hhi := Lean.mkIdent `hhi
  let hmem := Lean.mkIdent `hmem
  `(def_sup2! $n $k1 .st4 .pairD1EqS1NeS2
      (let v1 := $v1
       let addr := Frame.get $hi w2_s2
         (by have hs1 := ($hInv).h1
             exact chain_ok1 ($dstOk hs1) $hhi (($hInv).h2 ($aux1 hs1)).2.1) $hhi
       $cont $pcFall (Frame.set $hi w1_s1 v1 (by exact $dstOk ($hInv).h1) $hhi)
         (st4 $mem addr.toUSize v1
           (by have hs1 := ($hInv).h1; have hs2 := ($hInv).h2 ($aux1 hs1)
               exact chain_pair_addr_other $hInv ($dstOk hs1)
                 (chain_ok1 ($dstOk hs1) $hhi hs2.2.1) hs2.2.1 hs2.2.2) $hmem)))

private theorem sup2_ok {w hi mem : ByteArray} {pcByte : USize} {k3 : BaseKind}
    (hInv : Chain3Inv w pcByte hi mem .shlI64 .addM64 k3 .triShlAddLd)
    (hk3 : k3 = .ld8 ∨ k3 = .ld4) :
    let hp := hInv.props; let hz := hp.2.2.1
    let hf2 := hp.2.2.2.2.1; let hf3 := hp.2.2.2.2.2
    Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz) ∧
    Frame.SlotOk hi (ss1 w (pcByte + 8) hf2 hz) ∧
    Frame.SlotOk hi (ss1 w (pcByte + 16) hf3 hz) := by
  have hp := hInv.props; have hhi := hp.1; have hmem := hp.2.1
  have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_shlI64 hs1)
  have hs3 := hInv.h3 chain_set_lt hmem (aux_shlI64 hs1) (aux_step2 (aux_addM64 hs2))
  rcases hk3 with rfl | rfl
  · exact ⟨chain_ok1 hs1.1 hhi hs2.2.1, chain_ok1 hs1.1 hhi hs2.1,
      chain_ok2 hs1.1 hhi hs2.1 hs3.1⟩
  · exact ⟨chain_ok1 hs1.1 hhi hs2.2.1, chain_ok1 hs1.1 hhi hs2.1,
      chain_ok2 hs1.1 hhi hs2.1 hs3.1⟩

def_sup3! 2 .shlI64 .addM64 .ld8 .triShlAddLd
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi <<< w1_b3u
   let v2 := Frame.get hi w2_s2 (by exact (sup2_ok hInv (.inl rfl)).1) hhi + v1
   let v3 := ld8 mem v2.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_shlI64 hs1)
         have hs3 := hInv.h3 chain_set_lt hmem (aux_shlI64 hs1) (aux_step2 (aux_addM64 hs2))
         exact chain_tri_shlAddLd_addr hInv hs1.1 hs2.2.1 hs2.2.2 hs2.1
           (chain_ok1 hs1.1 hhi hs2.2.1) hs3.2.1 hs3.2.2) hmem
   cont pc3 (cset2 hi hhi w2_s1 w3_s1 v2 v3
     (by exact (sup2_ok hInv (.inl rfl)).2.1) (by exact (sup2_ok hInv (.inl rfl)).2.2)) mem)

def_sup2! 5 .shlI64 .addM64 .pairD1EqS3NeS2
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi <<< w1_b3u
   let v2 := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_shlI64 hs1)).2.1) hhi + v1
   cont pc2 (cset2 hi hhi w1_s1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_shlI64 hs1)).1)) mem)

def_sup3! 7 .shlI64 .addM64 .ld4 .triShlAddLd
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi <<< w1_b3u
   let v2 := Frame.get hi w2_s2 (by exact (sup2_ok hInv (.inr rfl)).1) hhi + v1
   let v3 := ld4 mem v2.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_shlI64 hs1)
         have hs3 := hInv.h3 chain_set_lt hmem (aux_shlI64 hs1) (aux_step2 (aux_addM64 hs2))
         exact chain_tri_shlAddLd_addr hInv hs1.1 hs2.2.1 hs2.2.2 hs2.1
           (chain_ok1 hs1.1 hhi hs2.2.1) hs3.2.1 hs3.2.2) hmem
   cont pc3 (cset2 hi hhi w2_s1 w3_s1 v2 v3
     (by exact (sup2_ok hInv (.inr rfl)).2.1) (by exact (sup2_ok hInv (.inr rfl)).2.2)) mem)

private theorem chain_tri_other2_addr {hi mem : ByteArray} {d1 d2 a3 : Slot} {v1 v2 : UInt64}
    {k : Nat} (hd1 : Frame.SlotOk hi d1) {hhi : hi.size < USize.size}
    (hd2 : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) d2)
    (hne1 : d1 ≠ a3) (hne2 : d2 ≠ a3) (ha3Ok : Frame.SlotOk hi a3)
    (hs3_21 : Frame.SlotOk (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 chain_set_lt) a3)
    (hs3_22 : (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 chain_set_lt).size < USize.size →
      Frame.SlotOk (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 chain_set_lt) a3 →
      (Frame.get (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 chain_set_lt) a3
        hs3_21 (chain_set_lt (hhi := chain_set_lt))).toUSize.toNat + k < mem.size) :
    (Frame.get hi a3 ha3Ok hhi).toUSize.toNat + k < mem.size :=
  chain_addr_eq (frame_get_set2_other_other (hd1 := hd1) (hd2 := hd2) (hhi1 := chain_set_lt)
    hne2 hne1 ha3Ok) (hs3_22 (chain_set_lt (hhi := chain_set_lt)) hs3_21)

private theorem chain_tri_shlOrSt8_addr {w hi mem : ByteArray} {pcByte : USize} {v1 v2 : UInt64}
    {k : Nat} {k1 k2 k3 : BaseKind}
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 .triShlOrSt8)
    {hhi : hi.size < USize.size} {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    {hf3 : (pcByte + 16).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hd2 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss1 w (pcByte + 8) hf2 hz))
    (ha3Ok : Frame.SlotOk hi (ss2 w (pcByte + 16) hf3 hz))
    (hs3_21 : Frame.SlotOk (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt) (ss2 w (pcByte + 16) hf3 hz))
    (hs3_22 : (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt).size < USize.size →
      Frame.SlotOk (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt) (ss2 w (pcByte + 16) hf3 hz) →
      (Frame.get (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt) (ss2 w (pcByte + 16) hf3 hz)
        hs3_21 (chain_set_lt (hhi := chain_set_lt))).toUSize.toNat + k < mem.size) :
    (Frame.get hi (ss2 w (pcByte + 16) hf3 hz) ha3Ok hhi).toUSize.toNat + k < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  exact chain_tri_other2_addr hd1 hd2 (chain_u8_toUInt16_ne hch.2) (chain_u8_toUInt16_ne hch.1.2)
    ha3Ok hs3_21 hs3_22

private theorem chain_tri_addLdSt8_addr2 {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k : Nat} {k1 k2 k3 : BaseKind}
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 .triAddLdSt8)
    (hhi : hi.size < USize.size) {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hs2_21 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hs2_22 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) →
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz)
        hs2_21 chain_set_lt).toUSize.toNat + k < mem.size) :
    v1.toUSize.toNat + k < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  exact chain_addr_eq (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.symm) (hs := hs2_21)
    (hhi' := chain_set_lt)) (hs2_22 chain_set_lt hs2_21)

private theorem chain_tri_addLdSt8_addr3 {w hi mem : ByteArray} {pcByte : USize} {v1 v2 : UInt64}
    {k : Nat} {k1 k2 k3 : BaseKind}
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 .triAddLdSt8)
    {hhi : hi.size < USize.size} {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    {hf3 : (pcByte + 16).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hd2 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss1 w (pcByte + 8) hf2 hz))
    (ha3Ok : Frame.SlotOk hi (ss2 w (pcByte + 16) hf3 hz))
    (hs3_21 : Frame.SlotOk (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt) (ss2 w (pcByte + 16) hf3 hz))
    (hs3_22 : (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt).size < USize.size →
      Frame.SlotOk (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt) (ss2 w (pcByte + 16) hf3 hz) →
      (Frame.get (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt) (ss2 w (pcByte + 16) hf3 hz)
        hs3_21 (chain_set_lt (hhi := chain_set_lt))).toUSize.toNat + k < mem.size) :
    (Frame.get hi (ss2 w (pcByte + 16) hf3 hz) ha3Ok hhi).toUSize.toNat + k < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  exact chain_tri_other2_addr hd1 hd2 (chain_u8_toUInt16_ne hch.2) (chain_u8_toUInt16_ne hch.1.2)
    ha3Ok hs3_21 hs3_22

private theorem chain_tri_addMovSt1_addr {w hi mem : ByteArray} {pcByte : USize} {v1 v2 : UInt64}
    {k1 k2 k3 : BaseKind} (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 .triAddMovSt1)
    (hhi : hi.size < USize.size) {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    {hf3 : (pcByte + 16).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hd2 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss1 w (pcByte + 8) hf2 hz))
    (hs3_21 : Frame.SlotOk (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt) (ss2 w (pcByte + 16) hf3 hz))
    (hs3_22 : (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt).size < USize.size →
      Frame.SlotOk (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt) (ss2 w (pcByte + 16) hf3 hz) →
      (Frame.get (Frame.set (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
        (ss1 w (pcByte + 8) hf2 hz) v2 hd2 chain_set_lt) (ss2 w (pcByte + 16) hf3 hz)
        hs3_21 (chain_set_lt (hhi := chain_set_lt))).toUSize.toNat < mem.size) :
    v1.toUSize.toNat < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have hne : (sb1 w (pcByte + 8) hf2 hz).toUInt16 ≠ (sb2 w (pcByte + 16) hf3 hz).toUInt16 := by
    rw [← chain_u8_toUInt16_eq hch.2]; exact Ne.symm (chain_u8_toUInt16_ne hch.1.1)
  exact chain_addr1_eq (frame_get_set2_other_same (hd1 := hd1) (hd2 := hd2)
    (hhi1 := chain_set_lt) hne (chain_u8_toUInt16_eq hch.2.symm))
    (hs3_22 (chain_set_lt (hhi := chain_set_lt)) hs3_21)

private theorem chain_tri_addLdBr_addr {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k1 k2 k3 : BaseKind} (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 .triAddLdBr)
    (hhi : hi.size < USize.size) {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hs2_21 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hs2_22 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) →
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz)
        hs2_21 chain_set_lt).toUSize.toNat < mem.size) :
    v1.toUSize.toNat < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq] at hch
  exact chain_addr1_eq (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := hs2_21)
    (hhi' := chain_set_lt)) (hs2_22 chain_set_lt hs2_21)

private theorem chain_tri_addLdSubb_addr {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k : Nat} {k1 k2 k3 : BaseKind}
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 .triAddLdSubb)
    (hhi : hi.size < USize.size) {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hs2_21 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hs2_22 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) →
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz)
        hs2_21 chain_set_lt).toUSize.toNat + k < mem.size) :
    v1.toUSize.toNat + k < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  exact chain_addr_eq (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.1.1.symm)
    (hs := hs2_21) (hhi' := chain_set_lt)) (hs2_22 chain_set_lt hs2_21)

private theorem chain_pair_ld4x_addr {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k1 k2 : BaseKind} (hInv : Chain2Inv w pcByte hi mem k1 k2 .pairD1EqS3NeS2)
    {hhi : hi.size < USize.size} {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz))
    (hs2_21 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hs2_221 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss3 w (pcByte + 8) hf2 hz))
    (hs2_222 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss3 w (pcByte + 8) hf2 hz) →
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz)
          hs2_21 chain_set_lt +
        (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss3 w (pcByte + 8) hf2 hz)
          hs2_221 chain_set_lt <<< 2) +
        (simm w (pcByte + 8) hf2 hz).toUInt64).toUSize.toNat + 3 < mem.size) :
    (Frame.get hi (ss2 w (pcByte + 8) hf2 hz) hb2Ok hhi + (v1 <<< 2) +
      (simm w (pcByte + 8) hf2 hz).toUInt64).toUSize.toNat + 3 < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  exact chain_addr_eq (congrArg (· + (simm w (pcByte + 8) hf2 hz).toUInt64)
    (chain_bin_congr (fun b i => b + (i <<< 2))
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hb2Ok (hs' := hs2_21)
        (hhi' := chain_set_lt))
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := hs2_221)
        (hhi' := chain_set_lt))))
    (hs2_222 chain_set_lt hs2_21 hs2_221)

private theorem chain_tri_ld1x_addr {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k1 k2 k3 : BaseKind} (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 .triOpLd1xBr)
    {hhi : hi.size < USize.size} {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz))
    (hs2_21 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hs2_221 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss3 w (pcByte + 8) hf2 hz))
    (hs2_222 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss3 w (pcByte + 8) hf2 hz) →
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz)
          hs2_21 chain_set_lt +
        Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss3 w (pcByte + 8) hf2 hz)
          hs2_221 chain_set_lt +
        (simm w (pcByte + 8) hf2 hz).toUInt64).toUSize.toNat < mem.size) :
    (Frame.get hi (ss2 w (pcByte + 8) hf2 hz) hb2Ok hhi + v1 +
      (simm w (pcByte + 8) hf2 hz).toUInt64).toUSize.toNat < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  exact chain_addr1_eq (congrArg (· + (simm w (pcByte + 8) hf2 hz).toUInt64)
    (chain_bin_congr (· + ·)
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) hb2Ok (hs' := hs2_21)
        (hhi' := chain_set_lt))
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm) (hs := hs2_221)
        (hhi' := chain_set_lt))))
    (hs2_222 chain_set_lt hs2_21 hs2_221)

private theorem chain_pair_ld8d_addr {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k1 k2 : BaseKind} (hInv : Chain2Inv w pcByte hi mem k1 k2 .pairD1NeS2)
    {hhi : hi.size < USize.size} {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz))
    (hs2_21 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hs2_22 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) →
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz)
          hs2_21 chain_set_lt +
        (simm w (pcByte + 8) hf2 hz).toUInt64).toUSize.toNat + 7 < mem.size) :
    (Frame.get hi (ss2 w (pcByte + 8) hf2 hz) hb2Ok hhi +
      (simm w (pcByte + 8) hf2 hz).toUInt64).toUSize.toNat + 7 < mem.size := by
  have hch := hInv.hch; simp only [checkSuperChainPairBytes, bne_iff_ne] at hch
  exact chain_addr_eq (congrArg (· + (simm w (pcByte + 8) hf2 hz).toUInt64)
    (frame_get_set_other' (chain_u8_toUInt16_ne hch) hb2Ok (hs' := hs2_21) (hhi' := chain_set_lt)))
    (hs2_22 chain_set_lt hs2_21)

private theorem chain_pair_ld4x2_addr {w hi mem : ByteArray} {pcByte : USize} {v1 : UInt64}
    {k1 k2 : BaseKind} (hInv : Chain2Inv w pcByte hi mem k1 k2 .pairD1NeS2NeS3)
    {hhi : hi.size < USize.size} {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size} {hf2 : (pcByte + 8).toNat + 8 ≤ w.size}
    (hd1 : Frame.SlotOk hi (ss1 w pcByte hf1 hz))
    (hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz))
    (hi2Ok : Frame.SlotOk hi (ss3 w (pcByte + 8) hf2 hz))
    (hs2_21 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss2 w (pcByte + 8) hf2 hz))
    (hs2_221 : Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi)
      (ss3 w (pcByte + 8) hf2 hz))
    (hs2_222 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi).size < USize.size →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz) →
      Frame.SlotOk (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss3 w (pcByte + 8) hf2 hz) →
      (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss2 w (pcByte + 8) hf2 hz)
          hs2_21 chain_set_lt +
        (Frame.get (Frame.set hi (ss1 w pcByte hf1 hz) v1 hd1 hhi) (ss3 w (pcByte + 8) hf2 hz)
          hs2_221 chain_set_lt <<< 2) +
        (simm w (pcByte + 8) hf2 hz).toUInt64).toUSize.toNat + 3 < mem.size) :
    (Frame.get hi (ss2 w (pcByte + 8) hf2 hz) hb2Ok hhi +
      (Frame.get hi (ss3 w (pcByte + 8) hf2 hz) hi2Ok hhi <<< 2) +
      (simm w (pcByte + 8) hf2 hz).toUInt64).toUSize.toNat + 3 < mem.size := by
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, bne_iff_ne] at hch
  exact chain_addr_eq (congrArg (· + (simm w (pcByte + 8) hf2 hz).toUInt64)
    (chain_bin_congr (fun b i => b + (i <<< 2))
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.1) hb2Ok (hs' := hs2_21)
        (hhi' := chain_set_lt))
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hi2Ok (hs' := hs2_221)
        (hhi' := chain_set_lt))))
    (hs2_222 chain_set_lt hs2_21 hs2_221)

def_sup2! 8  .addI32 .jmp .none
  (let v1 := (Frame.get hi w1_s2 (by exact hInv.h1.2) hhi + w1_immu) &&& 0xffffffff
   cont w2_imms (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

def_sup3! 14 .shlI64 .or .st8 .triShlOrSt8
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi <<< w1_b3u
   let v2 := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_shlI64 hs1)).2.1) hhi ||| v1
   let addr := Frame.get hi w3_s2
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_shlI64 hs1)
         have hs3 := hInv.h3 chain_set_lt hmem (aux_shlI64 hs1) (aux_step2 (aux_or hs2))
         exact chain_ok2 hs1.1 hhi hs2.1 hs3.2.1) hhi
   cont pc3 hi (st8 mem addr.toUSize v2
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_shlI64 hs1)
         have hs3 := hInv.h3 chain_set_lt hmem (aux_shlI64 hs1) (aux_step2 (aux_or hs2))
         exact chain_tri_shlOrSt8_addr hInv hs1.1 hs2.1
           (chain_ok2 hs1.1 hhi hs2.1 hs3.2.1) hs3.2.1 hs3.2.2) hmem))

def_sup2! 15 .addI64 .jult .pairD1NeS1NeS2
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi + w1_immu
   let pc' : USize :=
     if Frame.get hi w2_s1
          (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addI64 hs1)).1) hhi <
        Frame.get hi w2_s2
          (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addI64 hs1)).2) hhi
     then w2_imms else pc2
   cont pc' (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

def_sup2! 19 .addI64 .jmp .none
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi + w1_immu
   cont w2_imms (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)
sup_p_ld! 20 .addI64 .ld4 aux_addI64 ld4 (Frame.get hi w1_s2 (by exact hInv.h1.2) hhi + w1_immu)
def_sup2_if! 23 .cmpIult32 .jnz .pairD1EqS1
  (if Frame.get hi w1_s2 (by exact hInv.h1.2) hhi < w1_immu then cont w2_imms hi mem else cont
    pc2 hi mem)
sup_p_st4! 24 .movI32 aux_movI32 w1_immu id
sup_p_ld! 30 .addM64 .ld4 aux_addM64 ld4
  (Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi + Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi)

def_sup3! 33 .addI32 .shlI64 .addM64 .triAddI32ShlAdd
  (let v1 := (Frame.get hi w1_s2 (by exact hInv.h1.2) hhi + w1_immu) &&& 0xffffffff
   let v2 := v1 <<< w2_b3u
   let v3 := Frame.get hi w3_s2
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addI32 hs1)
         have hs3 := hInv.h3 chain_set_lt hmem (aux_addI32 hs1) (aux_step2 (aux_shlI64 hs2))
         exact chain_ok2 hs1.1 hhi hs2.1 hs3.2.1) hhi + v2
   cont pc3 (Frame.set hi w3_s1 v3
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addI32 hs1)
         have hs3 := hInv.h3 chain_set_lt hmem (aux_addI32 hs1) (aux_step2 (aux_shlI64 hs2))
         exact chain_ok2 hs1.1 hhi hs2.1 hs3.1) hhi) mem)

def_sup2! 36 .mov .jmp .none
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi
   cont w2_imms (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

def_sup3! 38 .addM64 .ld8 .st8 .triAddLdSt8
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi
   let v2 := ld8 mem v1.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addM64 hs1)
         exact chain_tri_addLdSt8_addr2 hInv hhi hs1.1 hs2.2.1 hs2.2.2) hmem
   let addr3 := Frame.get hi w3_s2
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addM64 hs1)
         have hs3 := hInv.h3 chain_set_lt hmem (aux_addM64 hs1) (aux_step2 (aux_ld8 hs2))
         exact chain_ok2 hs1.1 hhi hs2.1 hs3.2.1) hhi
   cont pc3 hi (st8 mem addr3.toUSize v2
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addM64 hs1)
         have hs3 := hInv.h3 chain_set_lt hmem (aux_addM64 hs1) (aux_step2 (aux_ld8 hs2))
         exact chain_tri_addLdSt8_addr3 hInv hs1.1 hs2.1
           (chain_ok2 hs1.1 hhi hs2.1 hs3.2.1) hs3.2.1 hs3.2.2) hmem))

def_sup3! 40 .addM64 .movI32 .st1 .triAddMovSt1
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi
   let v2 := w2_immu
   cont pc3 (Frame.set hi w2_s1 v2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addM64 hs1))) hhi)
     (st1 mem v1.toUSize v2
       (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addM64 hs1)
           have hs3 := hInv.h3 chain_set_lt hmem (aux_addM64 hs1) (aux_step2 (aux_movI32 hs2))
           exact chain_tri_addMovSt1_addr hInv hhi hs1.1 hs2 hs3.2.1 hs3.2.2)))

def_sup2! 43 .movI32 .movI32 .none
  (cont pc2 (cset2 hi hhi w1_s1 w2_s1 w1_immu w2_immu (by exact hInv.h1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1 hhi (hInv.h2 (aux_movI32 hs1)))) mem)

def_sup2! 52 .addI64 .ld8 .pairAny
  (let d1 := w1_s1; let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi + w1_immu
   let a2 := w2_s2
   let addr := if a2 == d1 then v1 else Frame.get hi a2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addI64 hs1)).2.1) hhi
   let v2 := ld8 mem addr.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addI64 hs1)
         exact chain_pairAny_addr hs1.1 (chain_ok1 hs1.1 hhi hs2.2.1) hs2.2.1 hs2.2.2) hmem
   cont pc2 (cset2 hi hhi d1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addI64 hs1)).1)) mem)

def_sup2! 53 .lshrI .juge .pairD1EqS1NeS2
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi >>> w1_b3u
   let pc' : USize :=
     if Frame.get hi w2_s2
          (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_lshrI hs1)).2) hhi ≤ v1
     then w2_imms else pc2
   cont pc' (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

def_sup3! 54 .addM64 .ld1 .jeqI8 .triAddLdBr
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi
   let v2 := ld1 mem v1.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addM64 hs1)
         exact chain_tri_addLdBr_addr hInv hhi hs1.1 hs2.2.1 hs2.2.2)
   let pc' : USize := if v2 == w3_b2u then w3_imms else pc3
   cont pc' (cset2 hi hhi w1_s1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addM64 hs1)).1)) mem)

def_sup2! 55 .movI32 .jmp .none
  (cont w2_imms (Frame.set hi w1_s1 w1_immu (by exact hInv.h1) hhi) mem)
def_sup2_if! 56 .cmpIuge32 .jnz .pairD1EqS1
  (if w1_immu ≤ Frame.get hi w1_s2 (by exact hInv.h1.2) hhi then cont w2_imms hi mem else cont
    pc2 hi mem)

def_sup3! 59 .st8 .addI32 .jmp .none
  (let vv := Frame.get hi w1_s1 (by exact hInv.h1.1) hhi
   let addr := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi
   let mem' := st8 mem addr.toUSize vv
     (by have hs1 := hInv.h1; exact hs1.2.2 hhi hs1.2.1) hmem
   let v2 := (Frame.get hi w2_s2
     (by exact (hInv.h2 (aux_st8 hInv.h1)).2) hhi + w2_immu) &&& 0xffffffff
   cont w3_imms (Frame.set hi w2_s1 v2 (by exact (hInv.h2 (aux_st8 hInv.h1)).1) hhi) mem')

private theorem sup60_ok {w hi mem : ByteArray} {pcByte : USize}
    (hInv : Chain3Inv w pcByte hi mem .addM64 .ld8 .subb .triAddLdSubb) :
    let hp := hInv.props; let hz := hp.2.2.1; let hf1 := hp.2.2.2.1
    let hf2 := hp.2.2.2.2.1; let hf3 := hp.2.2.2.2.2
    Frame.SlotOk hi (ss1 w pcByte hf1 hz) ∧ Frame.SlotOk hi (ss2 w pcByte hf1 hz) ∧
    Frame.SlotOk hi (ss3 w pcByte hf1 hz) ∧ Frame.SlotOk hi (ss1 w (pcByte + 8) hf2 hz) ∧
    Frame.SlotOk hi (ss1 w (pcByte + 16) hf3 hz) ∧ Frame.SlotOk hi (ss2 w (pcByte + 16) hf3 hz) ∧
    Frame.SlotOk hi (ss4 w (pcByte + 16) hf3 hz) ∧
    Frame.SlotOk hi (ss5 w (pcByte + 16) hf3 hz) := by
  have hp := hInv.props; have hhi := hp.1; have hmem := hp.2.1
  have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addM64 hs1)
  have hs3 := hInv.h3 chain_set_lt hmem (aux_addM64 hs1) (aux_step2 (aux_ld8 hs2))
  exact ⟨hs1.1, hs1.2.1, hs1.2.2, chain_ok1 hs1.1 hhi hs2.1,
    chain_ok2 hs1.1 hhi hs2.1 hs3.1, chain_ok2 hs1.1 hhi hs2.1 hs3.2.1,
    chain_ok2 hs1.1 hhi hs2.1 hs3.2.2.2.1, chain_ok2 hs1.1 hhi hs2.1 hs3.2.2.2.2⟩

private theorem sup60_addr {w hi mem : ByteArray} {pcByte : USize}
    (hInv : Chain3Inv w pcByte hi mem .addM64 .ld8 .subb .triAddLdSubb)
    {hhi : hi.size < USize.size} {hz : w.size < superWordsLimit}
    {hf1 : pcByte.toNat + 8 ≤ w.size}
    (h2 : Frame.SlotOk hi (ss2 w pcByte hf1 hz)) (h3 : Frame.SlotOk hi (ss3 w pcByte hf1 hz)) :
    (Frame.get hi (ss2 w pcByte hf1 hz) h2 hhi +
      Frame.get hi (ss3 w pcByte hf1 hz) h3 hhi).toUSize.toNat + 7 < mem.size := by
  have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addM64 hs1)
  exact chain_tri_addLdSubb_addr hInv hhi hs1.1 hs2.2.1 hs2.2.2

def_sup3! 60 .addM64 .ld8 .subb .triAddLdSubb
  (let v1 := Frame.get hi w1_s2 (by exact (sup60_ok hInv).2.1) hhi +
     Frame.get hi w1_s3 (by exact (sup60_ok hInv).2.2.1) hhi
   let va := ld8 mem v1.toUSize (by exact sup60_addr hInv _ _) hmem
   let vb := Frame.get hi w3_s4 (by exact (sup60_ok hInv).2.2.2.2.2.2.1) hhi
   let cin : UInt64 :=
     (decide (Frame.get hi w3_s5 (by exact (sup60_ok hInv).2.2.2.2.2.2.2) hhi != 0)).toUInt64
   let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
   cont pc3 (cset4 hi hhi w1_s1 w2_s1 w3_s1 w3_s2 v1 va (va - vb - cin) r1
     (by exact (sup60_ok hInv).1) (by exact (sup60_ok hInv).2.2.2.1)
     (by exact (sup60_ok hInv).2.2.2.2.1) (by exact (sup60_ok hInv).2.2.2.2.2.1)) mem)

def_sup2! 62 .ld4x .addI64 .pairD1NeS2
  (let addr := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     (Frame.get hi w1_s3 (by exact hInv.h1.2.2.1) hhi <<< 2) + w1_immu
   let v1 := ld4 mem addr.toUSize
     (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
   let v2 := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4x hs1)).2) hhi + w2_immu
   cont pc2 (cset2 hi hhi w1_s1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4x hs1)).1)) mem)

sup_p_st4! 63 .ld4x aux_ld4x
  (ld4 mem (Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
    (Frame.get hi w1_s3 (by exact hInv.h1.2.2.1) hhi <<< 2) + w1_immu).toUSize
    (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem) And.left

def_sup2! 64 .addM64 .ld4x .pairD1EqS3NeS2
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi
   let addr := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addM64 hs1)).2.1) hhi +
     (v1 <<< 2) + w2_immu
   let v2 := ld4 mem addr.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addM64 hs1)
         exact chain_pair_ld4x_addr hInv hs1.1 (chain_ok1 hs1.1 hhi hs2.2.1)
           hs2.2.1 hs2.2.2.1 hs2.2.2.2) hmem
   cont pc2 (cset2 hi hhi w1_s1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addM64 hs1)).1)) mem)

def_sup3! 69 .ld4 .addI64 .andI32 .triLdAddAnd
  (let v1 := ld4 mem (Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi).toUSize
     (by have hs1 := hInv.h1; exact hs1.2.2 hhi hs1.2.1) hmem
   let v2 := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4 hs1)).2) hhi + w2_immu
   let v3 := v1 &&& w3_immu
   cont pc3 (cset3 hi hhi w1_s1 w2_s1 w3_s1 v1 v2 v3 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4 hs1)).1)
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_ld4 hs1)
         have hs3 := hInv.h3 chain_set_lt hmem (aux_ld4 hs1) (aux_step2 (aux_addI64 hs2))
         exact chain_ok2 hs1.1 hhi hs2.1 hs3.1)) mem)

def_sup3_if! 71 .shlI32 .ld1x .jeqI8 .triOpLd1xBr
  (let v1 := (Frame.get hi w1_s2 (by exact hInv.h1.2) hhi <<< w1_b3u) &&& 0xffffffff
   let addr := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_shlI32 hs1)).2.1) hhi +
     v1 + w2_immu
   let v2 := ld1 mem addr.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_shlI32 hs1)
         exact chain_tri_ld1x_addr hInv hs1.1 (chain_ok1 hs1.1 hhi hs2.2.1)
           hs2.2.1 hs2.2.2.1 hs2.2.2.2)
   if v2 == w3_b2u then cont w3_imms hi mem else cont pc3 hi mem)

sup_p_ld! 73 .addM64 .ld8 aux_addM64 ld8
  (Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi + Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi)

def_sup3! 76 .ld4x .ld1x .jneI8 .triOpLd1xBr
  (let a1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     (Frame.get hi w1_s3 (by exact hInv.h1.2.2.1) hhi <<< 2) + w1_immu
   let v1 := ld4 mem a1.toUSize
     (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
   let a2 := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4x hs1)).2.1) hhi +
     v1 + w2_immu
   let v2 := ld1 mem a2.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_ld4x hs1)
         exact chain_tri_ld1x_addr hInv hs1.1 (chain_ok1 hs1.1 hhi hs2.2.1)
           hs2.2.1 hs2.2.2.1 hs2.2.2.2)
   let pc' : USize := if v2 != w3_b2u then w3_imms else pc3
   cont pc' (cset2 hi hhi w1_s1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4x hs1)).1)) mem)

def_sup2! 79 .addI32 .jult .pairD1EqS1NeS2
  (let v1 := (Frame.get hi w1_s2 (by exact hInv.h1.2) hhi + w1_immu) &&& 0xffffffff
   let pc' : USize :=
     if v1 < Frame.get hi w2_s2
          (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addI32 hs1)).2) hhi
     then w2_imms else pc2
   cont pc' (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

/-! ## 5. Kissat-Hot Pure-Lean Superinstruction Executors (`143..155`) -/

set_option linter.unusedVariables false in
@[expose, always_inline] public def execSup143 {α : Type} (consts w : ByteArray)
    (pcByte pcFall : USize)
    (hi mem : ByteArray) (hInv : Chain2C8Inv consts w pcByte hi mem .ld4x 50 .pairD1EqS1)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props; have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  let addr := Frame.get hi (ss2 w pcByte hf1 hz) (by exact hInv.h1.2.1) hhi +
    (Frame.get hi (ss3 w pcByte hf1 hz) (by exact hInv.h1.2.2.1) hhi <<< 2) +
    (simm w pcByte hf1 hz).toUInt64
  let v1 := ld4 mem addr.toUSize
    (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
  let mask := consts.ugetUInt64LE ((sb2 w (pcByte + 8) hf2 hz).toUSize * 8)
    (pack_u8_mul8_le hInv.hcb50)
  let pc' : USize :=
    if (v1 &&& mask) != 0 then (simm w (pcByte + 8) hf2 hz).toUSize else pcFall
  cont pc' (Frame.set hi (ss1 w pcByte hf1 hz) v1 (by exact hInv.h1.1) hhi) mem

def_sup2! 144 .ld4x .jtst8 .pairD1EqS1
  (let addr := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     (Frame.get hi w1_s3 (by exact hInv.h1.2.2.1) hhi <<< 2) + w1_immu
   let v1 := ld4 mem addr.toUSize
     (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
   let pc' : USize := if (v1 &&& w2_b2u) != 0 then w2_imms else pc2
   cont pc' (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

def_sup2! 145 .ld1x .jntst8 .pairD1EqS1
  (let addr := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     Frame.get hi w1_s3 (by exact hInv.h1.2.2.1) hhi + w1_immu
   let v1 := ld1 mem addr.toUSize
     (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1)
   let pc' : USize := if (v1 &&& w2_b2u) == 0 then w2_imms else pc2
   cont pc' (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

def_sup2! 146 .st4x .st4x .none
  (let v1 := Frame.get hi w1_s1 (by exact hInv.h1.1) hhi
   let a1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     (Frame.get hi w1_s3 (by exact hInv.h1.2.2.1) hhi <<< 2) + w1_immu
   let mem1 := st4 mem a1.toUSize v1
     (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
   let v2 := Frame.get hi w2_s1 (by exact (hInv.h2 (aux_st4x hInv.h1)).1) hhi
   let a2 := Frame.get hi w2_s2 (by exact (hInv.h2 (aux_st4x hInv.h1)).2.1) hhi +
     (Frame.get hi w2_s3 (by exact (hInv.h2 (aux_st4x hInv.h1)).2.2.1) hhi <<< 2) + w2_immu
   let mem2 := st4 mem1 a2.toUSize v2
     (by have hs2 := hInv.h2 (aux_st4x hInv.h1); exact hs2.2.2.2 hhi hs2.2.1 hs2.2.2.1) st4_size_lt
   cont pc2 hi mem2)

def_sup2! 147 .ld4x .jne .pairD1EqS1NeS2
  (let addr := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     (Frame.get hi w1_s3 (by exact hInv.h1.2.2.1) hhi <<< 2) + w1_immu
   let v1 := ld4 mem addr.toUSize
     (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
   let v2 := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4x hs1)).2) hhi
   let pc' : USize := if v1 != v2 then w2_imms else pc2
   cont pc' (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

def_sup2! 148 .st4x .addI64 .none
  (let v1 := Frame.get hi w1_s1 (by exact hInv.h1.1) hhi
   let a1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     (Frame.get hi w1_s3 (by exact hInv.h1.2.2.1) hhi <<< 2) + w1_immu
   let mem1 := st4 mem a1.toUSize v1
     (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
   let v2 := Frame.get hi w2_s2 (by exact (hInv.h2 (aux_st4x hInv.h1)).2) hhi + w2_immu
   cont pc2 (Frame.set hi w2_s1 v2 (by exact (hInv.h2 (aux_st4x hInv.h1)).1) hhi) mem1)

private theorem sup_cmp_sel_ok {w hi mem : ByteArray} {pcByte : USize} {k1 : BaseKind}
    (hInv : Chain2Inv w pcByte hi mem k1 .select .pairD1EqS2NeS3NeS4) {v1 : UInt64}
    {hd1 : Frame.SlotOk hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)}
    (haux : VM.stepSafeAux ⟨#[], #[], #[], #[], #[], 0, 0⟩ #[] rfl (pcByte >>> 3) hi mem
      ⟨[], [], 0, 0⟩ hInv.props.2.1 hInv.props.1 superNilPoolOk
      false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
      .next ((pcByte >>> 3) + 1)
        (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1 hd1 hInv.props.1)
        mem ⟨[], [], 0, 0⟩) :
    let hp := hInv.props; let hz := hp.2.2.1; let hf2 := hp.2.2.2.2
    Frame.SlotOk hi (ss1 w (pcByte + 8) hf2 hz) ∧
    Frame.SlotOk hi (ss3 w (pcByte + 8) hf2 hz) ∧
    Frame.SlotOk hi (ss4 w (pcByte + 8) hf2 hz) := by
  have hs2 := hInv.h2 haux
  exact ⟨chain_ok1 hd1 hInv.props.1 hs2.1, chain_ok1 hd1 hInv.props.1 hs2.2.2.1,
    chain_ok1 hd1 hInv.props.1 hs2.2.2.2⟩

local macro "sup_p_cmp_sel!" n:num k1:term:max aux1:ident condExpr:term:max : command => do
  let hi := Lean.mkIdent `hi; let mem := Lean.mkIdent `mem; let pcFall := Lean.mkIdent `pcFall
  let hInv := Lean.mkIdent `hInv; let cont := Lean.mkIdent `cont; let hhi := Lean.mkIdent `hhi
  `(def_sup2! $n $k1 .select .pairD1EqS2NeS3NeS4
      (let b : Bool := $condExpr
       let v1 : UInt64 := b.toUInt64
       let va := Frame.get $hi w2_s3 (by exact (sup_cmp_sel_ok $hInv ($aux1 ($hInv).h1)).2.1) $hhi
       let vb := Frame.get $hi w2_s4 (by exact (sup_cmp_sel_ok $hInv ($aux1 ($hInv).h1)).2.2) $hhi
       let v2 := vb ^^^ ((va ^^^ vb) &&& (0 - v1))
       $cont $pcFall (Frame.set $hi w2_s1 v2
         (by exact (sup_cmp_sel_ok $hInv ($aux1 ($hInv).h1)).1) $hhi) $mem))

sup_p_cmp_sel! 149 .cmpUgt    aux_cmpUgt
  (decide (Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi <
    Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi))
sup_p_cmp_sel! 150 .cmpUlt    aux_cmpUlt
  (decide (Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi <
    Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi))
sup_p_cmp_sel! 151 .cmpIne32  aux_cmpIne32
  (Frame.get hi w1_s2 (by exact hInv.h1.2) hhi != w1_immu)
sup_p_cmp_sel! 152 .cmpIeq32  aux_cmpIeq32
  (Frame.get hi w1_s2 (by exact hInv.h1.2) hhi == w1_immu)
sup_p_cmp_sel! 153 .cmpUge    aux_cmpUge
  (decide (Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi ≤
    Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi))
sup_p_cmp_sel! 154 .cmpIuge32 aux_cmpIuge32
  (decide (w1_immu ≤ Frame.get hi w1_s2 (by exact hInv.h1.2) hhi))
sup_p_cmp_sel! 155 .cmpEq     aux_cmpEq
  (Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi == Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi)

/-! ## 6. `FI-SUPEROP-KISSAT-2` Straight-Line Superinstructions (`156..165`) -/

def_sup2! 156 .ld8d .ld8d .pairD1NeS2
  (let a1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi + w1_immu
   let v1 := ld8 mem a1.toUSize (by have hs1 := hInv.h1; exact hs1.2.2 hhi hs1.2.1) hmem
   let a2 := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld8d hs1)).2.1) hhi + w2_immu
   let v2 := ld8 mem a2.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_ld8d hs1)
         exact chain_pair_ld8d_addr hInv hs1.1 (chain_ok1 hs1.1 hhi hs2.2.1) hs2.2.1 hs2.2.2) hmem
   cont pc2 (cset2 hi hhi w1_s1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld8d hs1)).1)) mem)

def_sup2! 157 .ld8d .jeqI8 .pairD1EqS1
  (let a1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi + w1_immu
   let v1 := ld8 mem a1.toUSize (by have hs1 := hInv.h1; exact hs1.2.2 hhi hs1.2.1) hmem
   let pc' : USize := if v1 == w2_b2u then w2_imms else pc2
   cont pc' (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

def_sup3! 158 .addM64 .ld1 .jsgt8 .triAddLdBr
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     Frame.get hi w1_s3 (by exact hInv.h1.2.2) hhi
   let v2 := ld1 mem v1.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_addM64 hs1)
         exact chain_tri_addLdBr_addr hInv hhi hs1.1 hs2.2.1 hs2.2.2)
   let pc' : USize := if v2 - 1 < 0x7f then w3_imms else pc3
   cont pc' (cset2 hi hhi w1_s1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_addM64 hs1)).1)) mem)

def_sup2! 159 .lshrI .ld4x .pairD1EqS3NeS2
  (let v1 := Frame.get hi w1_s2 (by exact hInv.h1.2) hhi >>> w1_b3u
   let addr := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_lshrI hs1)).2.1) hhi +
     (v1 <<< 2) + w2_immu
   let v2 := ld4 mem addr.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_lshrI hs1)
         exact chain_pair_ld4x_addr hInv hs1.1 (chain_ok1 hs1.1 hhi hs2.2.1)
           hs2.2.1 hs2.2.2.1 hs2.2.2.2) hmem
   cont pc2 (cset2 hi hhi w1_s1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_lshrI hs1)).1)) mem)

def_sup2! 160 .ld4x .ld4x .pairD1NeS2NeS3
  (let a1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi +
     (Frame.get hi w1_s3 (by exact hInv.h1.2.2.1) hhi <<< 2) + w1_immu
   let v1 := ld4 mem a1.toUSize
     (by have hs1 := hInv.h1; exact hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
   let a2 := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4x hs1)).2.1) hhi +
     (Frame.get hi w2_s3
       (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4x hs1)).2.2.1) hhi <<<
       2) + w2_immu
   let v2 := ld4 mem a2.toUSize
     (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_ld4x hs1)
         exact chain_pair_ld4x2_addr hInv hs1.1 (chain_ok1 hs1.1 hhi hs2.2.1)
           (chain_ok1 hs1.1 hhi hs2.2.2.1) hs2.2.1 hs2.2.2.1 hs2.2.2.2) hmem
   cont pc2 (cset2 hi hhi w1_s1 w2_s1 v1 v2 (by exact hInv.h1.1)
     (by have hs1 := hInv.h1; exact chain_ok1 hs1.1 hhi (hInv.h2 (aux_ld4x hs1)).1)) mem)

def_sup2! 161 .ld8 .jeqI8 .pairD1EqS1
  (let v1 := ld8 mem (Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi).toUSize
     (by have hs1 := hInv.h1; exact hs1.2.2 hhi hs1.2.1) hmem
   let pc' : USize := if v1 == w2_b2u then w2_imms else pc2
   cont pc' (Frame.set hi w1_s1 v1 (by exact hInv.h1.1) hhi) mem)

def_sup2! 162 .movI32 .st8 .pairD1EqS1NeS2
  (let v1 := w1_immu
   let addr := Frame.get hi w2_s2
     (by have hs1 := hInv.h1; exact chain_ok1 hs1 hhi (hInv.h2 (aux_movI32 hs1)).2.1) hhi
   cont pc2 (Frame.set hi w1_s1 v1 (by exact hInv.h1) hhi)
     (st8 mem addr.toUSize v1
       (by have hs1 := hInv.h1; have hs2 := hInv.h2 (aux_movI32 hs1)
           exact chain_pair_addr_other hInv hs1 (chain_ok1 hs1 hhi hs2.2.1)
             hs2.2.1 hs2.2.2) hmem))

def_sup2! 163 .st4 .st4 .none
  (let v1 := Frame.get hi w1_s1 (by exact hInv.h1.1) hhi
   let a1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi
   let mem1 := st4 mem a1.toUSize v1 (by have hs1 := hInv.h1; exact hs1.2.2 hhi hs1.2.1) hmem
   let v2 := Frame.get hi w2_s1 (by exact (hInv.h2 (aux_st4 hInv.h1)).1) hhi
   let a2 := Frame.get hi w2_s2 (by exact (hInv.h2 (aux_st4 hInv.h1)).2.1) hhi
   let mem2 := st4 mem1 a2.toUSize v2
     (by have hs2 := hInv.h2 (aux_st4 hInv.h1); exact hs2.2.2 hhi hs2.2.1) st4_size_lt
   cont pc2 hi mem2)

sup_p_st4! 164 .orI32 aux_orI32 (Frame.get hi w1_s2 (by exact hInv.h1.2) hhi ||| w1_immu) And.left

def_sup2! 165 .st4 .addI64 .none
  (let v1 := Frame.get hi w1_s1 (by exact hInv.h1.1) hhi
   let a1 := Frame.get hi w1_s2 (by exact hInv.h1.2.1) hhi
   let mem1 := st4 mem a1.toUSize v1 (by have hs1 := hInv.h1; exact hs1.2.2 hhi hs1.2.1) hmem
   let v2 := Frame.get hi w2_s2 (by exact (hInv.h2 (aux_st4 hInv.h1)).2) hhi + w2_immu
   cont pc2 (Frame.set hi w2_s1 v2 (by exact (hInv.h2 (aux_st4 hInv.h1)).1) hhi) mem1)

/-! ## 7. General `EBB-SUPER-1` Conditional-Branch Fallthrough Executors (`166..173`) -/

def_sup2_if! 166 .jeqI8 .jeqI8 .none
  (if hcond : Frame.get hi w1_s1 (by exact hInv.h1) hhi == w1_b2u then
     cont w1_imms hi mem
   else
     let pc' : USize :=
       if Frame.get hi w2_s1 (by
         exact hInv.h2 (hi1 := hi) (mem1 := mem)
           (chain_ebb_step_neg hcond (aux_jeqI8 (hhi := hhi) (hmem := hmem) hInv.h1))) hhi ==
           w2_b2u
       then w2_imms else pc2
     cont pc' hi mem)

def_sup2_if! 167 .jeqI8 .movI32 .none
  (if hcond : Frame.get hi w1_s1 (by exact hInv.h1) hhi == w1_b2u then
     cont w1_imms hi mem
   else
     cont pc2 (Frame.set hi w2_s1 w2_immu (by
       exact hInv.h2 (hi1 := hi) (mem1 := mem)
         (chain_ebb_step_neg hcond (aux_jeqI8 (hhi := hhi) (hmem := hmem) hInv.h1))) hhi) mem)

def_sup2_if! 168 .jeqI8 .ld8d .none
  (if hcond : Frame.get hi w1_s1 (by exact hInv.h1) hhi == w1_b2u then
     cont w1_imms hi mem
   else
     let addr := Frame.get hi w2_s2 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_jeqI8 (hhi := hhi) (hmem := hmem) hInv.h1))).2.1) hhi +
       w2_immu
     let v2 := ld8 mem addr.toUSize (by
       have hs2 := hInv.h2 (hi1 := hi) (mem1 := mem)
         (chain_ebb_step_neg hcond (aux_jeqI8 (hhi := hhi) (hmem := hmem) hInv.h1))
       exact hs2.2.2 hhi hs2.2.1) hmem
     cont pc2 (Frame.set hi w2_s1 v2 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_jeqI8 (hhi := hhi) (hmem := hmem) hInv.h1))).1) hhi) mem)

def_sup2_if! 169 .jeqI8 .subI64 .none
  (if hcond : Frame.get hi w1_s1 (by exact hInv.h1) hhi == w1_b2u then
     cont w1_imms hi mem
   else
     let v2 := Frame.get hi w2_s2 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_jeqI8 (hhi := hhi) (hmem := hmem) hInv.h1))).2) hhi - w2_immu
     cont pc2 (Frame.set hi w2_s1 v2 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_jeqI8 (hhi := hhi) (hmem := hmem) hInv.h1))).1) hhi) mem)

def_sup2_if! 170 .juge .st4x .none
  (if hcond : Frame.get hi w1_s2 (by exact hInv.h1.2) hhi ≤
       Frame.get hi w1_s1 (by exact hInv.h1.1) hhi then
     cont w1_imms hi mem
   else
     let v2 := Frame.get hi w2_s1 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_juge (hhi := hhi) (hmem := hmem) hInv.h1))).1) hhi
     let addr := Frame.get hi w2_s2 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_juge (hhi := hhi) (hmem := hmem) hInv.h1))).2.1) hhi +
       (Frame.get hi w2_s3 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
         (chain_ebb_step_neg hcond (aux_juge (hhi := hhi) (hmem := hmem) hInv.h1))).2.2.1) hhi <<<
         2) + w2_immu
     cont pc2 hi (st4 mem addr.toUSize v2 (by
       have hs2 := hInv.h2 (hi1 := hi) (mem1 := mem)
         (chain_ebb_step_neg hcond (aux_juge (hhi := hhi) (hmem := hmem) hInv.h1))
       exact hs2.2.2.2 hhi hs2.2.1 hs2.2.2.1) hmem))

def_sup2_if! 171 .jneI8 .ld1x .none
  (if hcond : Frame.get hi w1_s1 (by exact hInv.h1) hhi != w1_b2u then
     cont w1_imms hi mem
   else
     let addr := Frame.get hi w2_s2 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_jneI8 (hhi := hhi) (hmem := hmem) hInv.h1))).2.1) hhi +
       Frame.get hi w2_s3 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
         (chain_ebb_step_neg hcond (aux_jneI8 (hhi := hhi) (hmem := hmem) hInv.h1))).2.2.1) hhi +
       w2_immu
     let v2 := ld1 mem addr.toUSize (by
       have hs2 := hInv.h2 (hi1 := hi) (mem1 := mem)
         (chain_ebb_step_neg hcond (aux_jneI8 (hhi := hhi) (hmem := hmem) hInv.h1))
       exact hs2.2.2.2 hhi hs2.2.1 hs2.2.2.1)
     cont pc2 (Frame.set hi w2_s1 v2 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_jneI8 (hhi := hhi) (hmem := hmem) hInv.h1))).1) hhi) mem)

def_sup2_if! 172 .jtst8 .ld4x .none
  (if hcond : (Frame.get hi w1_s1 (by exact hInv.h1) hhi &&& w1_b2u) != 0 then
     cont w1_imms hi mem
   else
     let addr := Frame.get hi w2_s2 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_jtst8 (hhi := hhi) (hmem := hmem) hInv.h1))).2.1) hhi +
       (Frame.get hi w2_s3 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
         (chain_ebb_step_neg hcond (aux_jtst8 (hhi := hhi) (hmem := hmem) hInv.h1))).2.2.1) hhi <<<
         2) + w2_immu
     let v2 := ld4 mem addr.toUSize (by
       have hs2 := hInv.h2 (hi1 := hi) (mem1 := mem)
         (chain_ebb_step_neg hcond (aux_jtst8 (hhi := hhi) (hmem := hmem) hInv.h1))
       exact hs2.2.2.2 hhi hs2.2.1 hs2.2.2.1) hmem
     cont pc2 (Frame.set hi w2_s1 v2 (by exact (hInv.h2 (hi1 := hi) (mem1 := mem)
       (chain_ebb_step_neg hcond (aux_jtst8 (hhi := hhi) (hmem := hmem) hInv.h1))).1) hhi) mem)

set_option linter.unusedVariables false in
@[expose, always_inline] public def execSup173 {α : Type} (consts w : ByteArray)
    (pcByte pcFall : USize) (hi mem : ByteArray)
    (hInv : Chain2C8FirstInv consts w pcByte hi mem .ld4x .none)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props; have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  let mask := consts.ugetUInt64LE ((sb2 w pcByte hf1 hz).toUSize * 8)
    (pack_u8_mul8_le hInv.hcb)
  if hcond : (Frame.get hi (ss1 w pcByte hf1 hz) hInv.hs1 hhi &&& mask) != 0 then
    cont (simm w pcByte hf1 hz).toUSize hi mem
  else
    let addr := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) (by exact (hInv.h2 hcond).2.1) hhi +
      (Frame.get hi (ss3 w (pcByte + 8) hf2 hz) (by exact (hInv.h2 hcond).2.2.1) hhi <<< 2) +
      (simm w (pcByte + 8) hf2 hz).toUInt64
    let v2 := ld4 mem addr.toUSize
      (by have hs2 := hInv.h2 hcond; exact hs2.2.2.2 hhi hs2.2.1 hs2.2.2.1) hmem
    cont pcFall (Frame.set hi (ss1 w (pcByte + 8) hf2 hz) v2 (by exact (hInv.h2 hcond).1) hhi) mem

end LeanQbe.T.FastInterp
