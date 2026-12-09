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

Replaces generic `BaseWrite` alias-checking `execSuper*Core` arms with direct, chain-validated
`@[expose, always_inline]` scalar executors for all `K=32` superinstructions in `superTable`:
* Register chaining validated once in `checkPacked` (`verifySuperWords`) -> **zero** runtime
  slot-compare branches or `cmov`s.
* Dead intermediate destinations validated once in `checkPacked` (`verifySuperDead`) -> **zero**
  intermediate `Frame.set` stores (and zero `hi` exclusivity checks on branch/store-terminated
  superops with `skipDead > 0`).
* 100% `@[expose, always_inline]` with zero non-inline runtime symbols, so `Pack64VMStep.c` and
  `Pack64VM.c` remain self-contained under `PACK64_VM_CLOSURE_MODULES`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Arithmetic, Size & Offset Helpers -/

public theorem chain_pcByte_add8 (pc : USize) : (pc + 1) * 8 = pc * 8 + 8 := by
  apply USize.toBitVec_inj.mp
  have h1 : ((1 : USize) : USize).toBitVec = 1#System.Platform.numBits := rfl
  have h8 : ((8 : USize) : USize).toBitVec = 8#System.Platform.numBits := rfl
  rw [USize.toBitVec_mul, USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_mul, h1, h8,
    BitVec.add_mul]
  simp

public theorem chain_pcByte_add16 (pc : USize) : (pc + 2) * 8 = pc * 8 + 16 := by
  apply USize.toBitVec_inj.mp
  have h2 : ((2 : USize) : USize).toBitVec = 2#System.Platform.numBits := rfl
  have h8 : ((8 : USize) : USize).toBitVec = 8#System.Platform.numBits := rfl
  have h16 : ((16 : USize) : USize).toBitVec = 16#System.Platform.numBits := rfl
  rw [USize.toBitVec_mul, USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_mul, h2, h8, h16,
    BitVec.add_mul]
  have hmul : (2#System.Platform.numBits) * (8#System.Platform.numBits) =
      16#System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [hmul]

public theorem chain_pc_add1_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 1 < P.code.size) : (pc + 1).toNat = pc.toNat + 1 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1_lt : 1 < 2 ^ System.Platform.numBits := by omega
  have hsum : pc.toNat + 1 < 2 ^ System.Platform.numBits := by omega
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using h1_lt)
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt hsum]

public theorem chain_pc_add2_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 2 < P.code.size) : (pc + 2).toNat = pc.toNat + 2 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h2_lt : 2 < 2 ^ System.Platform.numBits := by omega
  have hsum : pc.toNat + 2 < 2 ^ System.Platform.numBits := by omega
  have h2 : (2 : USize).toNat = 2 := by
    change 2 % USize.size = 2
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using h2_lt)
  rw [USize.toNat_add, h2, Nat.mod_eq_of_lt hsum]

private theorem chain_pb0_eq_getElem {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hi : idx = off.toNat) :
    @pb0 w off hf = w[idx]'(by omega) := by
  cases hi; rfl

private theorem chain_sb_k_eq_getElem {w : ByteArray} {off : USize} {k idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) (hk : k < 8)
    (hi : idx = off.toNat + k) :
    w.uget (off + USize.ofNat k) (super_usize_add_lt hf hz hk) = w[idx]'(by omega) := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  unfold superWordsLimit at hz
  have hk_lt : k < 2 ^ System.Platform.numBits := by omega
  have hof : (USize.ofNat k).toNat = k := by
    change k % USize.size = k
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using hk_lt)
  have hsum : off.toNat + k < 2 ^ System.Platform.numBits := by omega
  have hto : (off + USize.ofNat k).toNat = idx := by
    rw [USize.toNat_add, hof, Nat.mod_eq_of_lt hsum, hi]
  change w[(off + USize.ofNat k).toNat]'(super_usize_add_lt hf hz hk) = w[idx]'(by omega)
  congr 1

private theorem chain_sb1_eq {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 1) :
    sb1 w off hf hz = w[idx]'(by omega) := chain_sb_k_eq_getElem hf hz (k := 1) (by decide) hi

private theorem chain_sb2_eq {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 2) :
    sb2 w off hf hz = w[idx]'(by omega) := chain_sb_k_eq_getElem hf hz (k := 2) (by decide) hi

private theorem chain_sb3_eq {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 3) :
    sb3 w off hf hz = w[idx]'(by omega) := chain_sb_k_eq_getElem hf hz (k := 3) (by decide) hi

private theorem chain_sb4_eq {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 4) :
    sb4 w off hf hz = w[idx]'(by omega) := chain_sb_k_eq_getElem hf hz (k := 4) (by decide) hi

private theorem chain_sb5_eq {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) (hi : idx = off.toNat + 5) :
    sb5 w off hf hz = w[idx]'(by omega) := chain_sb_k_eq_getElem hf hz (k := 5) (by decide) hi

public theorem chain_u8_toUInt16_eq {a b : UInt8} (h : a = b) : a.toUInt16 = b.toUInt16 :=
  congrArg UInt8.toUInt16 h

public theorem chain_u8_toUInt16_ne {a b : UInt8} (h : a ≠ b) : a.toUInt16 ≠ b.toUInt16 := by
  intro heq
  apply h
  have := congrArg UInt16.toNat heq
  simp only [UInt8.toNat_toUInt16] at this
  exact UInt8.toNat.inj this

public theorem chain_lt_of_eq {a b : ByteArray} (h : a.size = b.size) (hb : b.size < USize.size) :
    a.size < USize.size := h ▸ hb

public theorem chain_slotOk_of_eq {hi1 hi2 : ByteArray} {s : Slot}
    (hsz : hi1.size = hi2.size) (h : Frame.SlotOk hi1 s) : Frame.SlotOk hi2 s := by
  unfold Frame.SlotOk at h ⊢; omega

public theorem chain_slotOk_set {hi : ByteArray} {d s : Slot} {v : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    (hs : Frame.SlotOk (Frame.set hi d v hd hhi) s) : Frame.SlotOk hi s :=
  chain_slotOk_of_eq (Frame.set_size hi d v hd hhi) hs

public theorem chain_slotOk_to_set {hi : ByteArray} {d s : Slot} {v : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    (hs : Frame.SlotOk hi s) : Frame.SlotOk (Frame.set hi d v hd hhi) s :=
  chain_slotOk_of_eq (Frame.set_size hi d v hd hhi).symm hs

public theorem chain_set_lt {hi : ByteArray} {d : Slot} {v : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size} :
    (Frame.set hi d v hd hhi).size < USize.size :=
  chain_lt_of_eq (Frame.set_size hi d v hd hhi) hhi

public theorem chain_isCallOrRet_decodeBaseWord (k : BaseKind) (w : ByteArray) (off : USize)
    (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    isCallOrRet (decodeBaseWord k w off hf hz) = false := by
  cases k <;> rfl

public theorem chain_instrSafe_prog {P1 P2 : Prog} (k : BaseKind) (w : ByteArray)
    (off : USize) (hf : off.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) {s : VM.State}
    (h : VM.InstrSafe P1 s (decodeBaseWord k w off hf hz)) :
    VM.InstrSafe P2 s (decodeBaseWord k w off hf hz) := by
  cases k <;> exact h

public theorem chain_stepSafeAux_prog {P1 P2 : Prog} {pc : USize} {hi mem : ByteArray}
    {ins : Instr} (hcr : isCallOrRet ins = false)
    (h1 : VM.InstrSafe P1 ⟨pc, hi, mem, [], 0⟩ ins)
    (h2 : VM.InstrSafe P2 ⟨pc, hi, mem, [], 0⟩ ins)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    VM.stepSafeAux P1 P1.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun h => Bool.noConfusion h) ins h1 =
    VM.stepSafeAux P2 P2.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun h => Bool.noConfusion h) ins h2 := by
  cases ins <;> first | rfl | (simp [isCallOrRet] at hcr) | (exact False.elim h1)

private theorem chain_cast_hins {P : Prog} {s : VM.State} {i1 i2 : Instr}
    (heq : i1 = i2) (h : VM.InstrSafe P s i1) : VM.InstrSafe P s i2 :=
  heq ▸ h

private theorem chain_stepBank_of_instr_eq {P : Prog} {c : BankCfg} (hc : BankSafe P c)
    {ins : Instr} (heq : P.code.uget c.pc hc.hpc = ins)
    (hins : VM.InstrSafe P c.toState ins) :
    stepBank P c hc =
      stepBankAux P P.fns rfl c.pc c.hi c.mem c.bank hc.hmem hc.hhi hc.hbank ins hins := by
  unfold stepBank
  revert hins
  have heq' : P.code[c.pc.toNat]'hc.hpc = ins := heq
  rw [← heq']
  intro hins'
  rfl

public theorem chain_stepBank_of_baseAux {P : Prog} {pc : USize} {hi mem : ByteArray}
    {bank : CallBank} (hc : BankSafe P ⟨pc, hi, mem, bank⟩)
    {k : BaseKind} {w : ByteArray} {off : USize}
    {hf : off.toNat + 8 ≤ w.size} {hz : w.size < superWordsLimit}
    (hcode : P.code.uget pc hc.hpc = decodeBaseWord k w off hf hz)
    {hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k w off hf hz)}
    {pc' : USize} {hi' mem' : ByteArray}
    (haux : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hc.hmem hc.hhi
      superNilPoolOk false (fun h => Bool.noConfusion h)
      (decodeBaseWord k w off hf hz) hins = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    stepBank P ⟨pc, hi, mem, bank⟩ hc = .next pc' hi' mem' bank := by
  rw [chain_stepBank_of_instr_eq hc hcode (chain_cast_hins hcode hc.hins)]
  unfold stepBankAux
  have hcr := chain_isCallOrRet_decodeBaseWord k w off hf hz
  simp only [hcr, ↓reduceDIte]
  rw [haux]
  rfl

private theorem chain_decodeBaseWord_off {k : BaseKind} {w : ByteArray} {o1 o2 : USize}
    (heq : o1 = o2) (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit) :
    decodeBaseWord k w o1 h1 hz = decodeBaseWord k w o2 h2 hz := by cases heq; rfl

private theorem chain_pb0_off {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) :
    @pb0 w o1 h1 = @pb0 w o2 h2 := by cases heq; rfl

private theorem chain_superDescOfOp?_base (k : BaseKind) : superDescOfOp? k.opcode = none := by
  cases k <;> decide

/-! ## 2. Erased `Chain2Inv` / `Chain3Inv` Contracts & Extraction Lemmas -/

/-- Erased `Prop`-only contract for chain-validated 2-op superinstruction executors. -/
@[expose] public def Chain2Inv (w : ByteArray) (pcByte : USize) (hi mem : ByteArray)
    (k1 k2 : BaseKind) (ch : SuperChain) : Prop :=
  ∃ (P : Prog) (pp : PackedProg) (bank : CallBank),
    checkPacked P pp = true ∧ w = pp.words ∧
    pcByte = (pcByte >>> 3) * 8 ∧
    BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ ∧
    ∃ (hf1 : pcByte.toNat + 8 ≤ w.size) (desc : SuperDesc),
      superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧
      desc.shape = .pair k1 k2 ∧ desc.chain = ch

/-- Erased `Prop`-only contract for chain-validated 3-op superinstruction executors. -/
@[expose] public def Chain3Inv (w : ByteArray) (pcByte : USize) (hi mem : ByteArray)
    (k1 k2 k3 : BaseKind) (ch : SuperChain) : Prop :=
  ∃ (P : Prog) (pp : PackedProg) (bank : CallBank),
    checkPacked P pp = true ∧ w = pp.words ∧
    pcByte = (pcByte >>> 3) * 8 ∧
    BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ ∧
    ∃ (hf1 : pcByte.toNat + 8 ≤ w.size) (desc : SuperDesc),
      superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3 ∧ desc.chain = ch

public theorem Chain2Inv.props {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 k2 : BaseKind} {ch : SuperChain} (h : Chain2Inv w pcByte hi mem k1 k2 ch) :
    hi.size < USize.size ∧ mem.size < USize.size ∧ w.size < superWordsLimit ∧
    pcByte.toNat + 8 ≤ w.size ∧ (pcByte + 8).toNat + 8 ≤ w.size := by
  obtain ⟨P, pp, bank, hchk, hw, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hs := hbh.bankSafe
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by omega)) = some desc := by
    rw [← chain_pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc hdescW
  rw [hsh] at hm1
  obtain ⟨h1Nat, _, _, _⟩ := hm1
  have hpc1 : ((pcByte >>> 3) + 1).toNat < P.code.size := by
    rw [chain_pc_add1_toNat hm h1Nat]; exact h1Nat
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [chain_pcByte_add8, ← hpcB]
  have hf2 : (pcByte + 8).toNat + 8 ≤ pp.words.size := by
    rw [ho2, pack_pc_mul8_toNat hm hpc1, hwv]; omega
  exact ⟨hs.hhi, hs.hmem, checkMeta_words_lt hm, hf1, hf2⟩

public theorem Chain2Inv.h1 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 k2 : BaseKind} {ch : SuperChain} (h : Chain2Inv w pcByte hi mem k1 k2 ch) :
    VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pcByte >>> 3, hi, mem, [], 0⟩
      (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) := by
  obtain ⟨P, pp, bank, hchk, hw, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hs := hbh.bankSafe
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc' : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc :=
    (congrArg superDescOfOp? (chain_pb0_off hpcB.symm hf1' hf1)).trans hdesc
  have hraw := decodeBaseWord_of_checkPacked hchk hs.hpc hdesc'
  rw [hsh] at hraw
  have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc =
      decodeBaseWord k1 pp.words pcByte hf1 (checkMeta_words_lt hm) :=
    hraw.symm.trans (chain_decodeBaseWord_off hpcB.symm hf1' hf1 (checkMeta_words_lt hm))
  exact chain_instrSafe_prog k1 pp.words pcByte hf1 (checkMeta_words_lt hm)
    (instrSafe_decodeBaseWord_irrel k1 pp.words pcByte hf1 (checkMeta_words_lt hm)
      (pcByte >>> 3) (pcByte >>> 3) hi mem bank.toStack [] bank.retCount 0
      (chain_cast_hins hcode1 hs.hins))

public theorem Chain2Inv.h2 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 k2 : BaseKind} {ch : SuperChain} (h : Chain2Inv w pcByte hi mem k1 k2 ch)
    {hi1 mem1 : ByteArray}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩
      h.props.2.1 h.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) h.h1 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩) :
    VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨(pcByte >>> 3) + 1, hi1, mem1, [], 0⟩
      (decodeBaseWord k2 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1) := by
  have hh1 := h.h1
  have hhf2 := h.props.2.2.2.2
  obtain ⟨P, pp, bank, hchk, hw, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hs := hbh.bankSafe
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc' : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc :=
    (congrArg superDescOfOp? (chain_pb0_off hpcB.symm hf1' hf1)).trans hdesc
  have hraw := decodeBaseWord_of_checkPacked hchk hs.hpc hdesc'
  rw [hsh] at hraw
  have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc =
      decodeBaseWord k1 pp.words pcByte hf1 (checkMeta_words_lt hm) :=
    hraw.symm.trans (chain_decodeBaseWord_off hpcB.symm hf1' hf1 (checkMeta_words_lt hm))
  have hins1P := chain_instrSafe_prog (P2 := P) k1 pp.words pcByte hf1 (checkMeta_words_lt hm) hh1
  have haux1P := (chain_stepSafeAux_prog (chain_isCallOrRet_decodeBaseWord k1 _ _ _ _)
    hins1P hh1 hs.hmem hs.hhi).trans haux1
  have hp1 := hbh.next (chain_stepBank_of_baseAux hs hcode1 haux1P)
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by omega)) = some desc := by
    rw [← chain_pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc hdescW
  rw [hsh] at hm1
  obtain ⟨h1Nat, _, _, hbyte2⟩ := hm1
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [chain_pcByte_add8, ← hpcB]
  have hf2' : (((pcByte >>> 3) + 1) * 8).toNat + 8 ≤ pp.words.size := ho2 ▸ hhf2
  have hidx2 : ((pcByte >>> 3).toNat + 1) * 8 = (((pcByte >>> 3) + 1) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hp1.bankSafe.hpc, chain_pc_add1_toNat hm h1Nat]
  have hop2 : @pb0 pp.words (((pcByte >>> 3) + 1) * 8) hf2' = k2.opcode := by
    rw [chain_pb0_eq_getElem hf2' hidx2]; exact hbyte2
  have hdec2 := decodeWord_of_checkPacked_base hchk hp1.bankSafe.hpc
    (hop2 ▸ chain_superDescOfOp?_base k2)
  have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hp1.bankSafe.hpc =
      decodeBaseWord k2 pp.words (pcByte + 8) hhf2 (checkMeta_words_lt hm) :=
    (decodeBaseWord_of_decodeWord hop2 hdec2).trans
      (chain_decodeBaseWord_off ho2.symm hf2' hhf2 (checkMeta_words_lt hm))
  exact chain_instrSafe_prog k2 pp.words (pcByte + 8) hhf2 (checkMeta_words_lt hm)
    (instrSafe_decodeBaseWord_irrel k2 pp.words (pcByte + 8) hhf2 (checkMeta_words_lt hm)
      ((pcByte >>> 3) + 1) ((pcByte >>> 3) + 1) hi1 mem1 bank.toStack [] bank.retCount 0
      (chain_cast_hins hcode2 hp1.bankSafe.hins))

public theorem Chain2Inv.hch {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 k2 : BaseKind} {ch : SuperChain} (h : Chain2Inv w pcByte hi mem k1 k2 ch) :
    checkSuperChainPairBytes ch
      (sb1 w pcByte h.props.2.2.2.1 h.props.2.2.1)
      (sb1 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1)
      (sb2 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1)
      (sb3 w (pcByte + 8) h.props.2.2.2.2 h.props.2.2.1) = true := by
  obtain ⟨P, pp, bank, hchk, hw, hpcB, hbh, hf1, desc, hdesc, hsh, hchEq⟩ := h
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hs := hbh.bankSafe
  have hwv := checkMeta_words_size hm
  have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by omega)) = some desc := by
    rw [← chain_pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hcs := verifySuperWords_chain_sound (checkPacked_verifySuperWords hchk) hs.hpc hdescW
  rw [hsh, hchEq] at hcs
  obtain ⟨h1Nat, hchW⟩ := hcs
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [chain_pcByte_add8, ← hpcB]
  have hpc1 : ((pcByte >>> 3) + 1).toNat < P.code.size := by
    rw [chain_pc_add1_toNat hm h1Nat]; exact h1Nat
  have hidx2 : ((pcByte >>> 3).toNat + 1) * 8 = (pcByte + 8).toNat := by
    rw [ho2, pack_pc_mul8_toNat hm hpc1, chain_pc_add1_toNat hm h1Nat]
  unfold checkSuperChainPairWords at hchW
  rw [chain_sb1_eq _ _ (by omega : (pcByte >>> 3).toNat * 8 + 1 = pcByte.toNat + 1),
      chain_sb1_eq _ _ (by omega : ((pcByte >>> 3).toNat + 1) * 8 + 1 = (pcByte + 8).toNat + 1),
      chain_sb2_eq _ _ (by omega : ((pcByte >>> 3).toNat + 1) * 8 + 2 = (pcByte + 8).toNat + 2),
      chain_sb3_eq _ _ (by omega : ((pcByte >>> 3).toNat + 1) * 8 + 3 = (pcByte + 8).toNat + 3)]
  exact hchW

public theorem Chain3Inv.props {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 k2 k3 : BaseKind} {ch : SuperChain} (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch) :
    hi.size < USize.size ∧ mem.size < USize.size ∧ w.size < superWordsLimit ∧
    pcByte.toNat + 8 ≤ w.size ∧ (pcByte + 8).toNat + 8 ≤ w.size ∧
    (pcByte + 16).toNat + 8 ≤ w.size := by
  obtain ⟨P, pp, bank, hchk, hw, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hs := hbh.bankSafe
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by omega)) = some desc := by
    rw [← chain_pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc hdescW
  rw [hsh] at hm1
  obtain ⟨h2Nat, _, _, _, _, _, _⟩ := hm1
  have h1Nat : (pcByte >>> 3).toNat + 1 < P.code.size := by omega
  have hpc1 : ((pcByte >>> 3) + 1).toNat < P.code.size := by
    rw [chain_pc_add1_toNat hm h1Nat]; exact h1Nat
  have hpc2 : ((pcByte >>> 3) + 2).toNat < P.code.size := by
    rw [chain_pc_add2_toNat hm h2Nat]; exact h2Nat
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [chain_pcByte_add8, ← hpcB]
  have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
    rw [chain_pcByte_add16, ← hpcB]
  have hf2 : (pcByte + 8).toNat + 8 ≤ pp.words.size := by
    rw [ho2, pack_pc_mul8_toNat hm hpc1, hwv]; omega
  have hf3 : (pcByte + 16).toNat + 8 ≤ pp.words.size := by
    rw [ho3, pack_pc_mul8_toNat hm hpc2, hwv]; omega
  exact ⟨hs.hhi, hs.hmem, checkMeta_words_lt hm, hf1, hf2, hf3⟩

public theorem Chain3Inv.h1 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 k2 k3 : BaseKind} {ch : SuperChain} (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch) :
    VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pcByte >>> 3, hi, mem, [], 0⟩
      (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) := by
  obtain ⟨P, pp, bank, hchk, hw, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hs := hbh.bankSafe
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc' : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc :=
    (congrArg superDescOfOp? (chain_pb0_off hpcB.symm hf1' hf1)).trans hdesc
  have hraw := decodeBaseWord_of_checkPacked hchk hs.hpc hdesc'
  rw [hsh] at hraw
  have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc =
      decodeBaseWord k1 pp.words pcByte hf1 (checkMeta_words_lt hm) :=
    hraw.symm.trans (chain_decodeBaseWord_off hpcB.symm hf1' hf1 (checkMeta_words_lt hm))
  exact chain_instrSafe_prog k1 pp.words pcByte hf1 (checkMeta_words_lt hm)
    (instrSafe_decodeBaseWord_irrel k1 pp.words pcByte hf1 (checkMeta_words_lt hm)
      (pcByte >>> 3) (pcByte >>> 3) hi mem bank.toStack [] bank.retCount 0
      (chain_cast_hins hcode1 hs.hins))

public theorem Chain3Inv.h2 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 k2 k3 : BaseKind} {ch : SuperChain} (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch)
    {hi1 mem1 : ByteArray}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩
      h.props.2.1 h.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) h.h1 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩) :
    VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨(pcByte >>> 3) + 1, hi1, mem1, [], 0⟩
      (decodeBaseWord k2 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1) := by
  have hh1 := h.h1
  have hhf2 := h.props.2.2.2.2.1
  obtain ⟨P, pp, bank, hchk, hw, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hs := hbh.bankSafe
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc' : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc :=
    (congrArg superDescOfOp? (chain_pb0_off hpcB.symm hf1' hf1)).trans hdesc
  have hraw := decodeBaseWord_of_checkPacked hchk hs.hpc hdesc'
  rw [hsh] at hraw
  have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc =
      decodeBaseWord k1 pp.words pcByte hf1 (checkMeta_words_lt hm) :=
    hraw.symm.trans (chain_decodeBaseWord_off hpcB.symm hf1' hf1 (checkMeta_words_lt hm))
  have hins1P := chain_instrSafe_prog (P2 := P) k1 pp.words pcByte hf1 (checkMeta_words_lt hm) hh1
  have haux1P := (chain_stepSafeAux_prog (chain_isCallOrRet_decodeBaseWord k1 _ _ _ _)
    hins1P hh1 hs.hmem hs.hhi).trans haux1
  have hp1 := hbh.next (chain_stepBank_of_baseAux hs hcode1 haux1P)
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by omega)) = some desc := by
    rw [← chain_pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc hdescW
  rw [hsh] at hm1
  obtain ⟨h2Nat, _, _, _, _, hbyte2, _⟩ := hm1
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [chain_pcByte_add8, ← hpcB]
  have hf2' : (((pcByte >>> 3) + 1) * 8).toNat + 8 ≤ pp.words.size := ho2 ▸ hhf2
  have hidx2 : ((pcByte >>> 3).toNat + 1) * 8 = (((pcByte >>> 3) + 1) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hp1.bankSafe.hpc, chain_pc_add1_toNat hm (by omega)]
  have hop2 : @pb0 pp.words (((pcByte >>> 3) + 1) * 8) hf2' = k2.opcode := by
    rw [chain_pb0_eq_getElem hf2' hidx2]; exact hbyte2
  have hdec2 := decodeWord_of_checkPacked_base hchk hp1.bankSafe.hpc
    (hop2 ▸ chain_superDescOfOp?_base k2)
  have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hp1.bankSafe.hpc =
      decodeBaseWord k2 pp.words (pcByte + 8) hhf2 (checkMeta_words_lt hm) :=
    (decodeBaseWord_of_decodeWord hop2 hdec2).trans
      (chain_decodeBaseWord_off ho2.symm hf2' hhf2 (checkMeta_words_lt hm))
  exact chain_instrSafe_prog k2 pp.words (pcByte + 8) hhf2 (checkMeta_words_lt hm)
    (instrSafe_decodeBaseWord_irrel k2 pp.words (pcByte + 8) hhf2 (checkMeta_words_lt hm)
      ((pcByte >>> 3) + 1) ((pcByte >>> 3) + 1) hi1 mem1 bank.toStack [] bank.retCount 0
      (chain_cast_hins hcode2 hp1.bankSafe.hins))

public theorem Chain3Inv.h3 {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 k2 k3 : BaseKind} {ch : SuperChain} (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch)
    {hi1 mem1 hi2 mem2 : ByteArray} (hhi1 : hi1.size < USize.size) (hmem1 : mem1.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩
      h.props.2.1 h.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte h.props.2.2.2.1 h.props.2.2.1) h.h1 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩
      hmem1 hhi1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k2 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1) (h.h2 haux1) =
      .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩) :
    VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨(pcByte >>> 3) + 2, hi2, mem2, [], 0⟩
      (decodeBaseWord k3 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1) := by
  have hh1 := h.h1
  have hh2 := h.h2 haux1
  have hhf2 := h.props.2.2.2.2.1
  have hhf3 := h.props.2.2.2.2.2
  obtain ⟨P, pp, bank, hchk, hw, hpcB, hbh, hf1, desc, hdesc, hsh, _⟩ := h
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hs := hbh.bankSafe
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := hpcB ▸ hf1
  have hdesc' : superDescOfOp? (@pb0 pp.words ((pcByte >>> 3) * 8) hf1') = some desc :=
    (congrArg superDescOfOp? (chain_pb0_off hpcB.symm hf1' hf1)).trans hdesc
  have hraw := decodeBaseWord_of_checkPacked hchk hs.hpc hdesc'
  rw [hsh] at hraw
  have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc =
      decodeBaseWord k1 pp.words pcByte hf1 (checkMeta_words_lt hm) :=
    hraw.symm.trans (chain_decodeBaseWord_off hpcB.symm hf1' hf1 (checkMeta_words_lt hm))
  have hins1P := chain_instrSafe_prog (P2 := P) k1 pp.words pcByte hf1 (checkMeta_words_lt hm) hh1
  have haux1P := (chain_stepSafeAux_prog (chain_isCallOrRet_decodeBaseWord k1 _ _ _ _)
    hins1P hh1 hs.hmem hs.hhi).trans haux1
  have hp1 := hbh.next (chain_stepBank_of_baseAux hs hcode1 haux1P)
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by omega)) = some desc := by
    rw [← chain_pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hm1 := hvs (pcByte >>> 3).toNat hs.hpc desc hdescW
  rw [hsh] at hm1
  obtain ⟨h2Nat, _, _, _, _, hbyte2, hbyte3⟩ := hm1
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [chain_pcByte_add8, ← hpcB]
  have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
    rw [chain_pcByte_add16, ← hpcB]
  have hf2' : (((pcByte >>> 3) + 1) * 8).toNat + 8 ≤ pp.words.size := ho2 ▸ hhf2
  have hf3' : (((pcByte >>> 3) + 2) * 8).toNat + 8 ≤ pp.words.size := ho3 ▸ hhf3
  have hidx2 : ((pcByte >>> 3).toNat + 1) * 8 = (((pcByte >>> 3) + 1) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hp1.bankSafe.hpc, chain_pc_add1_toNat hm (by omega)]
  have hop2 : @pb0 pp.words (((pcByte >>> 3) + 1) * 8) hf2' = k2.opcode := by
    rw [chain_pb0_eq_getElem hf2' hidx2]; exact hbyte2
  have hdec2 := decodeWord_of_checkPacked_base hchk hp1.bankSafe.hpc
    (hop2 ▸ chain_superDescOfOp?_base k2)
  have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hp1.bankSafe.hpc =
      decodeBaseWord k2 pp.words (pcByte + 8) hhf2 (checkMeta_words_lt hm) :=
    (decodeBaseWord_of_decodeWord hop2 hdec2).trans
      (chain_decodeBaseWord_off ho2.symm hf2' hhf2 (checkMeta_words_lt hm))
  have hins2P := chain_instrSafe_prog (P2 := P) k2 pp.words (pcByte + 8) hhf2
    (checkMeta_words_lt hm) hh2
  have haux2P := (chain_stepSafeAux_prog (chain_isCallOrRet_decodeBaseWord k2 _ _ _ _)
    hins2P hh2 hmem1 hhi1).trans haux2
  have hp2 := hp1.next (chain_stepBank_of_baseAux hp1.bankSafe hcode2 haux2P)
  have hidx3 : ((pcByte >>> 3).toNat + 2) * 8 = (((pcByte >>> 3) + 2) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hp2.bankSafe.hpc, chain_pc_add2_toNat hm h2Nat]
  have hop3 : @pb0 pp.words (((pcByte >>> 3) + 2) * 8) hf3' = k3.opcode := by
    rw [chain_pb0_eq_getElem hf3' hidx3]; exact hbyte3
  have hdec3 := decodeWord_of_checkPacked_base hchk hp2.bankSafe.hpc
    (hop3 ▸ chain_superDescOfOp?_base k3)
  have hcode3 : P.code.uget ((pcByte >>> 3) + 2) hp2.bankSafe.hpc =
      decodeBaseWord k3 pp.words (pcByte + 16) hhf3 (checkMeta_words_lt hm) :=
    (decodeBaseWord_of_decodeWord hop3 hdec3).trans
      (chain_decodeBaseWord_off ho3.symm hf3' hhf3 (checkMeta_words_lt hm))
  exact chain_instrSafe_prog k3 pp.words (pcByte + 16) hhf3 (checkMeta_words_lt hm)
    (instrSafe_decodeBaseWord_irrel k3 pp.words (pcByte + 16) hhf3 (checkMeta_words_lt hm)
      ((pcByte >>> 3) + 2) ((pcByte >>> 3) + 2) hi2 mem2 bank.toStack [] bank.retCount 0
      (chain_cast_hins hcode3 hp2.bankSafe.hins))

public theorem Chain3Inv.hch {w : ByteArray} {pcByte : USize} {hi mem : ByteArray}
    {k1 k2 k3 : BaseKind} {ch : SuperChain} (h : Chain3Inv w pcByte hi mem k1 k2 k3 ch) :
    checkSuperChainTripleBytes ch
      (sb1 w pcByte h.props.2.2.2.1 h.props.2.2.1)
      (sb1 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1)
      (sb2 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1)
      (sb3 w (pcByte + 8) h.props.2.2.2.2.1 h.props.2.2.1)
      (sb1 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1)
      (sb2 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1)
      (sb3 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1)
      (sb4 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1)
      (sb5 w (pcByte + 16) h.props.2.2.2.2.2 h.props.2.2.1) = true := by
  obtain ⟨P, pp, bank, hchk, hw, hpcB, hbh, hf1, desc, hdesc, hsh, hchEq⟩ := h
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hs := hbh.bankSafe
  have hwv := checkMeta_words_size hm
  have hidx1 : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hs.hpc, ← hpcB]
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by omega)) = some desc := by
    rw [← chain_pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hcs := verifySuperWords_chain_sound (checkPacked_verifySuperWords hchk) hs.hpc hdescW
  rw [hsh, hchEq] at hcs
  obtain ⟨h2Nat, hchW⟩ := hcs
  dsimp only at h2Nat
  have h1Nat : (pcByte >>> 3).toNat + 1 < P.code.size := by omega
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [chain_pcByte_add8, ← hpcB]
  have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
    rw [chain_pcByte_add16, ← hpcB]
  have hpc1 : ((pcByte >>> 3) + 1).toNat < P.code.size := by
    rw [chain_pc_add1_toNat hm h1Nat]; exact h1Nat
  have hpc2 : ((pcByte >>> 3) + 2).toNat < P.code.size := by
    rw [chain_pc_add2_toNat hm h2Nat]; exact h2Nat
  have hidx2 : ((pcByte >>> 3).toNat + 1) * 8 = (pcByte + 8).toNat := by
    rw [ho2, pack_pc_mul8_toNat hm hpc1, chain_pc_add1_toNat hm h1Nat]
  have hidx3 : ((pcByte >>> 3).toNat + 2) * 8 = (pcByte + 16).toNat := by
    rw [ho3, pack_pc_mul8_toNat hm hpc2, chain_pc_add2_toNat hm h2Nat]
  unfold checkSuperChainTripleWords at hchW
  rw [chain_sb1_eq _ _ (by omega : (pcByte >>> 3).toNat * 8 + 1 = pcByte.toNat + 1),
      chain_sb1_eq _ _ (by omega : ((pcByte >>> 3).toNat + 1) * 8 + 1 = (pcByte + 8).toNat + 1),
      chain_sb2_eq _ _ (by omega : ((pcByte >>> 3).toNat + 1) * 8 + 2 = (pcByte + 8).toNat + 2),
      chain_sb3_eq _ _ (by omega : ((pcByte >>> 3).toNat + 1) * 8 + 3 = (pcByte + 8).toNat + 3),
      chain_sb1_eq _ _ (by omega : ((pcByte >>> 3).toNat + 2) * 8 + 1 = (pcByte + 16).toNat + 1),
      chain_sb2_eq _ _ (by omega : ((pcByte >>> 3).toNat + 2) * 8 + 2 = (pcByte + 16).toNat + 2),
      chain_sb3_eq _ _ (by omega : ((pcByte >>> 3).toNat + 2) * 8 + 3 = (pcByte + 16).toNat + 3),
      chain_sb4_eq _ _ (by omega : ((pcByte >>> 3).toNat + 2) * 8 + 4 = (pcByte + 16).toNat + 4),
      chain_sb5_eq _ _ (by omega : ((pcByte >>> 3).toNat + 2) * 8 + 5 = (pcByte + 16).toNat + 5)]
  exact hchW

/-! ## 3. Straight-Line Frame-Write & Step-Aux Proof Helpers -/

@[expose, always_inline] public def cset2 (hi : ByteArray) (hhi : hi.size < USize.size)
    (d0 d1 : Slot) (v0 v1 : UInt64)
    (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : ByteArray :=
  let hi1 := Frame.set hi d0 v0 hd0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
  Frame.set hi1 d1 v1 (chain_slotOk_of_eq hsz1.symm hd1) (chain_lt_of_eq hsz1 hhi)

@[expose, always_inline] public def cset3 (hi : ByteArray) (hhi : hi.size < USize.size)
    (d0 d1 d2 : Slot) (v0 v1 v2 : UInt64)
    (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) (hd2 : Frame.SlotOk hi d2) : ByteArray :=
  let hi1 := Frame.set hi d0 v0 hd0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
  have hhi1 : hi1.size < USize.size := chain_lt_of_eq hsz1 hhi
  have hd1' : Frame.SlotOk hi1 d1 := chain_slotOk_of_eq hsz1.symm hd1
  let hi2 := Frame.set hi1 d1 v1 hd1' hhi1
  have hsz2 : hi2.size = hi.size := (Frame.set_size hi1 d1 v1 hd1' hhi1).trans hsz1
  Frame.set hi2 d2 v2 (chain_slotOk_of_eq hsz2.symm hd2) (chain_lt_of_eq hsz2 hhi)

@[expose, always_inline] public def cset4 (hi : ByteArray) (hhi : hi.size < USize.size)
    (d0 d1 d2 d3 : Slot) (v0 v1 v2 v3 : UInt64)
    (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1)
    (hd2 : Frame.SlotOk hi d2) (hd3 : Frame.SlotOk hi d3) : ByteArray :=
  let hi1 := Frame.set hi d0 v0 hd0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
  have hhi1 : hi1.size < USize.size := chain_lt_of_eq hsz1 hhi
  have hd1' : Frame.SlotOk hi1 d1 := chain_slotOk_of_eq hsz1.symm hd1
  let hi2 := Frame.set hi1 d1 v1 hd1' hhi1
  have hsz2 : hi2.size = hi.size := (Frame.set_size hi1 d1 v1 hd1' hhi1).trans hsz1
  have hhi2 : hi2.size < USize.size := chain_lt_of_eq hsz2 hhi
  have hd2' : Frame.SlotOk hi2 d2 := chain_slotOk_of_eq hsz2.symm hd2
  let hi3 := Frame.set hi2 d2 v2 hd2' hhi2
  have hsz3 : hi3.size = hi.size := (Frame.set_size hi2 d2 v2 hd2' hhi2).trans hsz2
  Frame.set hi3 d3 v3 (chain_slotOk_of_eq hsz3.symm hd3) (chain_lt_of_eq hsz3 hhi)

public theorem aux_ok {hi : ByteArray} {s : Slot} (h : Frame.SlotOk hi s) : Frame.SlotOk hi s := h
public theorem aux_lt {a b : Nat} (h : a < b) : a < b := h

public theorem aux_shlI64 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .shlI64 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .shlI64 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi <<< (sb3 w o hf hz).toUInt64)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  simp only [u64_and_allOnes_eq]

public theorem aux_addM64 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .addM64 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .addM64 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi +
            Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2) hhi)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  simp only [u64_and_allOnes_eq]

public theorem aux_addI64 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .addI64 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .addI64 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi + (simm w o hf hz).toUInt64)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  simp only [u64_and_allOnes_eq]

public theorem aux_addI32 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .addI32 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .addI32 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          ((Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi + (simm w o hf hz).toUInt64) &&&
            0xffffffff)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := rfl

public theorem aux_shlI32 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .shlI32 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .shlI32 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          ((Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi <<< (sb3 w o hf hz).toUInt64) &&&
            0xffffffff)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := rfl

public theorem aux_or {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .or w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .or w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi |||
            Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2) hhi)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := rfl

public theorem aux_movI32 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .movI32 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .movI32 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz) (simm w o hf hz).toUInt64 (aux_ok hs) hhi)
        mem ⟨[], [], 0, 0⟩ := rfl

public theorem aux_ld4 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .ld4 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld4 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (ld4 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
            (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  simp only [superLd4_and_ffffffff]

public theorem aux_ld8 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .ld8 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld8 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (ld8 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
            (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  simp only [u64_and_allOnes_eq]

public theorem aux_ld4x {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .ld4x w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld4x w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (ld4 mem
            (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi +
              (Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2.1) hhi <<< 2) +
              (simm w o hf hz).toUInt64).toUSize
            (aux_lt (hs.2.2.2 hhi hs.2.1 hs.2.2.1)) hmem)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  simp only [superLd4_and_ffffffff]

public theorem aux_st8 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .st8 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .st8 w o hf hz) hs =
      .next (pc + 1) hi
        (st8 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
          (Frame.get hi (ss1 w o hf hz) (aux_ok hs.1) hhi) (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
        ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  simp only [Bool.false_eq_true, ↓reduceDIte]

public theorem aux_lshrI {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .lshrI w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .lshrI w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi >>> (sb3 w o hf hz).toUInt64)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := rfl

public theorem aux2_addM64 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩
      (decodeBaseWord .addM64 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .addM64 w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi +
            Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2) hhi)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_one_add_one] using aux_addM64 hs

public theorem aux2_or {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .or w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .or w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi |||
            Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2) hhi)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_one_add_one] using aux_or hs

public theorem aux2_shlI64 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩
      (decodeBaseWord .shlI64 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .shlI64 w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi <<< (sb3 w o hf hz).toUInt64)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_one_add_one] using aux_shlI64 hs

public theorem aux2_ld8 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .ld8 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld8 w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          (ld8 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
            (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_one_add_one] using aux_ld8 hs

public theorem aux2_movI32 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩
      (decodeBaseWord .movI32 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .movI32 w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz) (simm w o hf hz).toUInt64 (aux_ok hs) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_one_add_one] using aux_movI32 hs

public theorem aux2_addI64 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩
      (decodeBaseWord .addI64 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .addI64 w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi + (simm w o hf hz).toUInt64)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_one_add_one] using aux_addI64 hs

public theorem frame_get_set_same' {hi : ByteArray} {d s : Slot} {v : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    (heq : s = d) {hs : Frame.SlotOk (Frame.set hi d v hd hhi) s}
    {hhi' : (Frame.set hi d v hd hhi).size < USize.size} :
    Frame.get (Frame.set hi d v hd hhi) s hs hhi' = v := by
  subst heq; exact Frame.get_set_same hi s v hd hhi

public theorem frame_get_set_other' {hi : ByteArray} {d s : Slot} {v : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    (hne : d ≠ s) (hs : Frame.SlotOk hi s)
    {hs' : Frame.SlotOk (Frame.set hi d v hd hhi) s}
    {hhi' : (Frame.set hi d v hd hhi).size < USize.size} :
    Frame.get (Frame.set hi d v hd hhi) s hs' hhi' = Frame.get hi s hs hhi :=
  Frame.get_set_other hi d s v hne hd hs hhi

public theorem chain_addr_eq {a b : UInt64} {k m : Nat} (h : a = b) (ha : a.toUSize.toNat + k < m) :
    b.toUSize.toNat + k < m := h ▸ ha

public theorem chain_addr1_eq {a b : UInt64} {m : Nat} (h : a = b) (ha : a.toUSize.toNat < m) :
    b.toUSize.toNat < m := h ▸ ha

public theorem chain_bin_congr (f : UInt64 → UInt64 → UInt64) {a a' b b' : UInt64}
    (ha : a = a') (hb : b = b') : f a b = f a' b' := by
  subst ha; subst hb; rfl

public theorem frame_get_set2_other_other {hi : ByteArray} {d1 d2 s : Slot} {v1 v2 : UInt64}
    {hd1 : Frame.SlotOk hi d1} {hhi : hi.size < USize.size}
    {hd2 : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) d2}
    {hhi1 : (Frame.set hi d1 v1 hd1 hhi).size < USize.size}
    {hs2 : Frame.SlotOk (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 hhi1) s}
    {hhi2 : (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 hhi1).size < USize.size}
    (hne2 : d2 ≠ s) (hne1 : d1 ≠ s) (hs : Frame.SlotOk hi s) :
    Frame.get (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2 hhi1) s hs2 hhi2 =
      Frame.get hi s hs hhi := by
  have hs1 : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) s := chain_slotOk_to_set hs
  exact (Frame.get_set_other _ d2 s v2 hne2 hd2 hs1 hhi1).trans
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
  have hs1 : Frame.SlotOk (Frame.set hi s v1 hd1 hhi) s := chain_slotOk_to_set hd1
  exact (Frame.get_set_other _ d2 s v2 hne2 hd2 hs1 hhi1).trans
    (Frame.get_set_same hi s v1 hd1 hhi)

public theorem frame_get_set2_same_add {hi : ByteArray} {d1 d2 a2 b2 s : Slot} {v1 : UInt64}
    {hd1 : Frame.SlotOk hi d1} {hhi : hi.size < USize.size}
    {ha2' : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) a2}
    {hb2' : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) b2}
    {hd2 : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) d2}
    {hhi1 : (Frame.set hi d1 v1 hd1 hhi).size < USize.size}
    {hs2 : Frame.SlotOk (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2
      (Frame.get (Frame.set hi d1 v1 hd1 hhi) a2 ha2' hhi1 +
        Frame.get (Frame.set hi d1 v1 hd1 hhi) b2 hb2' hhi1) hd2 hhi1) s}
    {hhi2 : (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2
      (Frame.get (Frame.set hi d1 v1 hd1 hhi) a2 ha2' hhi1 +
        Frame.get (Frame.set hi d1 v1 hd1 hhi) b2 hb2' hhi1) hd2 hhi1).size < USize.size}
    (heq2 : s = d2) (hne1 : d1 ≠ a2) (heq1 : b2 = d1) (ha2 : Frame.SlotOk hi a2) :
    Frame.get (Frame.set (Frame.set hi d1 v1 hd1 hhi) d2
      (Frame.get (Frame.set hi d1 v1 hd1 hhi) a2 ha2' hhi1 +
        Frame.get (Frame.set hi d1 v1 hd1 hhi) b2 hb2' hhi1) hd2 hhi1) s hs2 hhi2 =
      Frame.get hi a2 ha2 hhi + v1 := by
  subst heq2; subst heq1
  rw [Frame.get_set_same, Frame.get_set_other hi b2 a2 v1 hne1 hd1 ha2 hhi, Frame.get_set_same]

/-! ## 4. All `K=32` Chain-Validated Specialized `@[always_inline]` Executors -/

local macro "cok" h:term : tactic =>
  `(tactic| (have h_ := $h; dsimp only [VM.InstrSafe, decodeBaseWord, Frame.SlotOk] at h_ ⊢;
             (try rw [Frame.set_size] at h_); (try rw [Frame.set_size] at h_); exact h_))

local macro "cset2_lt" h:term : tactic =>
  `(tactic| ((try dsimp only); exact chain_set_lt (hhi := $h)))

/-- `op=2`: `shlI64 + addM64 + ld8` (`triShlAddLd`, `skipDead = 1`: skips dead `d1`!). -/
@[expose, always_inline] public def execSup2 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .shlI64 .addM64 .ld8 .triShlAddLd)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi <<< (sb3 w pcByte hf1 hz).toUInt64
  have hs2 := hInv.h2 (aux_shlI64 hs1)
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz) := by cok hs2.2.1
  have hd2Ok : Frame.SlotOk hi (ss1 w (pcByte + 8) hf2 hz) := by cok hs2.1
  let v2 := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) ha2Ok hhi + v1
  have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hmem (aux_shlI64 hs1) (aux2_addM64 hs2)
  have haddr : v2.toUSize.toNat + 7 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    refine chain_addr_eq ?_ (hs3.2.2 (by cset2_lt hhi1) hs3.2.1)
    exact frame_get_set2_same_add (hd2 := aux_ok hs2.1) (chain_u8_toUInt16_eq hch.2.symm)
      (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_eq hch.1.1.symm) ha2Ok
  have hd3Ok : Frame.SlotOk hi (ss1 w (pcByte + 16) hf3 hz) := by cok hs3.1
  let v3 := ld8 mem v2.toUSize haddr hmem
  cont (pcByte + 24)
    (cset2 hi hhi (ss1 w (pcByte + 8) hf2 hz) (ss1 w (pcByte + 16) hf3 hz) v2 v3 hd2Ok hd3Ok) mem

/-- `op=5`: `shlI64 + addM64` (`pairD1EqS3NeS2`). -/
@[expose, always_inline] public def execSup5 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .shlI64 .addM64 .pairD1EqS3NeS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi <<< (sb3 w pcByte hf1 hz).toUInt64
  have hs2 := hInv.h2 (aux_shlI64 hs1)
  let v2 := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) (by cok hs2.2.1) hhi + v1
  cont (pcByte + 16)
    (cset2 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz)
      v1 v2 hs1.1 (by cok hs2.1)) mem

/-- `op=7`: `shlI64 + addM64 + ld4` (`triShlAddLd`, 0 alias checks). -/
@[expose, always_inline] public def execSup7 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .shlI64 .addM64 .ld4 .triShlAddLd)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi <<< (sb3 w pcByte hf1 hz).toUInt64
  have hs2 := hInv.h2 (aux_shlI64 hs1)
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz) := by cok hs2.2.1
  have hd2Ok : Frame.SlotOk hi (ss1 w (pcByte + 8) hf2 hz) := by cok hs2.1
  let v2 := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) ha2Ok hhi + v1
  have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hmem (aux_shlI64 hs1) (aux2_addM64 hs2)
  have haddr : v2.toUSize.toNat + 3 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    refine chain_addr_eq ?_ (hs3.2.2 (by cset2_lt hhi1) hs3.2.1)
    exact frame_get_set2_same_add (hd2 := aux_ok hs2.1) (chain_u8_toUInt16_eq hch.2.symm)
      (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_eq hch.1.1.symm) ha2Ok
  have hd3Ok : Frame.SlotOk hi (ss1 w (pcByte + 16) hf3 hz) := by cok hs3.1
  let v3 := ld4 mem v2.toUSize haddr hmem
  cont (pcByte + 24)
    (cset3 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz) (ss1 w (pcByte + 16) hf3 hz)
      v1 v2 v3 hs1.1 hd2Ok hd3Ok) mem

/-- `op=8`: `addI32 + jmp` (`none`). -/
@[expose, always_inline] public def execSup8 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .addI32 .jmp .none)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := (Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi + (simm w pcByte hf1 hz).toUInt64) &&&
    0xffffffff
  cont (simm w (pcByte + 8) hf2 hz).toUSize (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi) mem

/-- `op=14`: `shlI64 + or + st8` (`triShlOrSt8`, `skipDead = 3`: 0 `Frame.set`!). -/
@[expose, always_inline] public def execSup14 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .shlI64 .or .st8 .triShlOrSt8)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi <<< (sb3 w pcByte hf1 hz).toUInt64
  have hs2 := hInv.h2 (aux_shlI64 hs1)
  let v2 := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) (by cok hs2.2.1) hhi ||| v1
  have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hmem (aux_shlI64 hs1) (aux2_or hs2)
  have ha3Ok : Frame.SlotOk hi (ss2 w (pcByte + 16) hf3 hz) := by cok hs3.2.1
  let addr := Frame.get hi (ss2 w (pcByte + 16) hf3 hz) ha3Ok hhi
  have haddr : addr.toUSize.toNat + 7 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    refine chain_addr_eq ?_ (hs3.2.2 (by cset2_lt hhi1) hs3.2.1)
    exact frame_get_set2_other_other (hd1 := aux_ok hs1.1) (hd2 := aux_ok hs2.1) (hhi1 := hhi1)
      (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_ne hch.2) ha3Ok
  cont (pcByte + 24) hi (st8 mem addr.toUSize v2 haddr hmem)

/-- `op=15`: `addI64 + jult` (`pairD1NeS1NeS2`). -/
@[expose, always_inline] public def execSup15 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .addI64 .jult .pairD1NeS1NeS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi + (simm w pcByte hf1 hz).toUInt64
  have hs2 := hInv.h2 (aux_addI64 hs1)
  let pc' : USize :=
    if Frame.get hi (ss1 w (pcByte + 8) hf2 hz) (by cok hs2.1) hhi <
       Frame.get hi (ss2 w (pcByte + 8) hf2 hz) (by cok hs2.2) hhi
    then (simm w (pcByte + 8) hf2 hz).toUSize else pcByte + 16
  cont pc' (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi) mem

/-- `op=19`: `addI64 + jmp` (`none`). -/
@[expose, always_inline] public def execSup19 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .addI64 .jmp .none)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi + (simm w pcByte hf1 hz).toUInt64
  cont (simm w (pcByte + 8) hf2 hz).toUSize (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi) mem

/-- `op=20`: `addI64 + ld4` (`pairD1EqS2`). -/
@[expose, always_inline] public def execSup20 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .addI64 .ld4 .pairD1EqS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi + (simm w pcByte hf1 hz).toUInt64
  have hs2 := hInv.h2 (aux_addI64 hs1)
  have haddr : v1.toUSize.toNat + 3 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
    have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
    exact chain_addr_eq
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm) (hs := hs2.2.1) (hhi' := hhi1))
      (hs2.2.2 hhi1 hs2.2.1)
  let v2 := ld4 mem v1.toUSize haddr hmem
  cont (pcByte + 16)
    (cset2 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz)
      v1 v2 hs1.1 (by cok hs2.1)) mem

/-- `op=23`: `cmpIult32 + jnz` (`pairD1EqS1`, `skipDead = 1`: 0 `Frame.set`, 0 COW!). -/
@[expose, always_inline] public def execSup23 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .cmpIult32 .jnz .pairD1EqS1)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  if Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi < (simm w pcByte hf1 hz).toUInt64 then
    cont (simm w (pcByte + 8) hf2 hz).toUSize hi mem
  else
    cont (pcByte + 16) hi mem

/-- `op=24`: `movI32 + st4` (`pairD1EqS1NeS2`). -/
@[expose, always_inline] public def execSup24 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .movI32 .st4 .pairD1EqS1NeS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := (simm w pcByte hf1 hz).toUInt64
  have hs2 := hInv.h2 (aux_movI32 hs1)
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz) := by cok hs2.2.1
  let addr := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) ha2Ok hhi
  have haddr : addr.toUSize.toNat + 3 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1 hhi).size < USize.size := chain_set_lt
    exact chain_addr_eq
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) ha2Ok (hs' := hs2.2.1) (hhi' := hhi1))
      (hs2.2.2 hhi1 hs2.2.1)
  cont (pcByte + 16) (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1 hhi)
    (st4 mem addr.toUSize v1 haddr hmem)

/-- `op=30`: `addM64 + ld4` (`pairD1EqS2`). -/
@[expose, always_inline] public def execSup30 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .addM64 .ld4 .pairD1EqS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2 hhi
  have hs2 := hInv.h2 (aux_addM64 hs1)
  have haddr : v1.toUSize.toNat + 3 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
    have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
    exact chain_addr_eq
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm) (hs := hs2.2.1) (hhi' := hhi1))
      (hs2.2.2 hhi1 hs2.2.1)
  let v2 := ld4 mem v1.toUSize haddr hmem
  cont (pcByte + 16)
    (cset2 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz)
      v1 v2 hs1.1 (by cok hs2.1)) mem

/-- `op=33`: `addI32 + shlI64 + addM64` (`triAddI32ShlAdd`, `skipDead = 3`: 1 `Frame.set`!). -/
@[expose, always_inline] public def execSup33 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .addI32 .shlI64 .addM64 .triAddI32ShlAdd)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := (Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi + (simm w pcByte hf1 hz).toUInt64) &&&
    0xffffffff
  let v2 := v1 <<< (sb3 w (pcByte + 8) hf2 hz).toUInt64
  have hs2 := hInv.h2 (aux_addI32 hs1)
  have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hmem (aux_addI32 hs1) (aux2_shlI64 hs2)
  let v3 := Frame.get hi (ss2 w (pcByte + 16) hf3 hz) (by cok hs3.2.1) hhi + v2
  cont (pcByte + 24)
    (Frame.set hi (ss1 w (pcByte + 16) hf3 hz) v3 (by cok hs3.1) hhi) mem

/-- `op=36`: `mov + jmp` (`none`). -/
@[expose, always_inline] public def execSup36 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .mov .jmp .none)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi
  cont (simm w (pcByte + 8) hf2 hz).toUSize (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi) mem

/-- `op=38`: `addM64 + ld8 + st8` (`triAddLdSt8`, `skipDead = 3`: 0 `Frame.set`!). -/
@[expose, always_inline] public def execSup38 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .addM64 .ld8 .st8 .triAddLdSt8)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2 hhi
  have hs2 := hInv.h2 (aux_addM64 hs1)
  have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
  have hch := hInv.hch
  have haddr2 : v1.toUSize.toNat + 7 < mem.size := by
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    exact chain_addr_eq
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.symm) (hs := hs2.2.1) (hhi' := hhi1))
      (hs2.2.2 hhi1 hs2.2.1)
  let v2 := ld8 mem v1.toUSize haddr2 hmem
  have hs3 := hInv.h3 hhi1 hmem (aux_addM64 hs1) (aux2_ld8 hs2)
  have ha3Ok : Frame.SlotOk hi (ss2 w (pcByte + 16) hf3 hz) := by cok hs3.2.1
  let addr3 := Frame.get hi (ss2 w (pcByte + 16) hf3 hz) ha3Ok hhi
  have haddr3 : addr3.toUSize.toNat + 7 < mem.size := by
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    refine chain_addr_eq ?_ (hs3.2.2 (by cset2_lt hhi1) hs3.2.1)
    exact frame_get_set2_other_other (hd1 := aux_ok hs1.1) (hd2 := aux_ok hs2.1) (hhi1 := hhi1)
      (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_ne hch.2) ha3Ok
  cont (pcByte + 24) hi (st8 mem addr3.toUSize v2 haddr3 hmem)

/-- `op=40`: `addM64 + movI32 + st1` (`triAddMovSt1`, `skipDead = 1`: skips dead `d1`!). -/
@[expose, always_inline] public def execSup40 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .addM64 .movI32 .st1 .triAddMovSt1)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2 hhi
  have hs2 := hInv.h2 (aux_addM64 hs1)
  let v2 := (simm w (pcByte + 8) hf2 hz).toUInt64
  have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hmem (aux_addM64 hs1) (aux2_movI32 hs2)
  have ha3Ok : Frame.SlotOk hi (ss2 w (pcByte + 16) hf3 hz) := by cok hs3.2.1
  have haddr : v1.toUSize.toNat < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    have hne : (sb1 w (pcByte + 8) hf2 hz).toUInt16 ≠ (sb2 w (pcByte + 16) hf3 hz).toUInt16 := by
      rw [← chain_u8_toUInt16_eq hch.2]; exact Ne.symm (chain_u8_toUInt16_ne hch.1.1)
    refine chain_addr1_eq ?_ (hs3.2.2 (by cset2_lt hhi1) hs3.2.1)
    exact frame_get_set2_other_same (hd1 := aux_ok hs1.1) (hd2 := aux_ok hs2) (hhi1 := hhi1)
      hne (chain_u8_toUInt16_eq hch.2.symm)
  cont (pcByte + 24) (Frame.set hi (ss1 w (pcByte + 8) hf2 hz) v2 (by cok hs2) hhi)
    (st1 mem v1.toUSize v2 haddr)

/-- `op=43`: `movI32 + movI32` (`none`). -/
@[expose, always_inline] public def execSup43 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .movI32 .movI32 .none)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  have hs2 := hInv.h2 (aux_movI32 hs1)
  cont (pcByte + 16)
    (cset2 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz)
      (simm w pcByte hf1 hz).toUInt64 (simm w (pcByte + 8) hf2 hz).toUInt64
      hs1 (by cok hs2)) mem

/-- `op=49`: `st8 + addI64 + jmp` (`none`). -/
@[expose, always_inline] public def execSup49 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .st8 .addI64 .jmp .none)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let vv := Frame.get hi (ss1 w pcByte hf1 hz) hs1.1 hhi
  let addr := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi
  let mem' := st8 mem addr.toUSize vv (hs1.2.2 hhi hs1.2.1) hmem
  have hs2 := hInv.h2 (aux_st8 hs1)
  let v2 := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) hs2.2 hhi +
    (simm w (pcByte + 8) hf2 hz).toUInt64
  cont (simm w (pcByte + 16) hf3 hz).toUSize
    (Frame.set hi (ss1 w (pcByte + 8) hf2 hz) v2 hs2.1 hhi) mem'

/-- `op=52`: `addI64 + ld8` (`pairAny`: direct 1-cmp scalar check, 0 `BaseWrite`). -/
@[expose, always_inline] public def execSup52 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .addI64 .ld8 .pairAny)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let d1 := ss1 w pcByte hf1 hz
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi + (simm w pcByte hf1 hz).toUInt64
  have hs2 := hInv.h2 (aux_addI64 hs1)
  let a2 := ss2 w (pcByte + 8) hf2 hz
  have ha2Ok : Frame.SlotOk hi a2 := by cok hs2.2.1
  let addr := if a2 == d1 then v1 else Frame.get hi a2 ha2Ok hhi
  have haddr : addr.toUSize.toNat + 7 < mem.size := by
    have hhi1 : (Frame.set hi d1 v1 hs1.1 hhi).size < USize.size := chain_set_lt
    dsimp only [addr]
    by_cases heq : a2 = d1
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      exact chain_addr_eq (frame_get_set_same' heq (hs := hs2.2.1) (hhi' := hhi1))
        (hs2.2.2 hhi1 hs2.2.1)
    · have hb : (a2 == d1) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact chain_addr_eq
        (frame_get_set_other' (Ne.symm heq) ha2Ok (hs' := hs2.2.1) (hhi' := hhi1))
        (hs2.2.2 hhi1 hs2.2.1)
  let v2 := ld8 mem addr.toUSize haddr hmem
  cont (pcByte + 16)
    (cset2 hi hhi d1 (ss1 w (pcByte + 8) hf2 hz) v1 v2 hs1.1 (by cok hs2.1)) mem

/-- `op=53`: `lshrI + juge` (`pairD1EqS1NeS2`). -/
@[expose, always_inline] public def execSup53 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .lshrI .juge .pairD1EqS1NeS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi >>> (sb3 w pcByte hf1 hz).toUInt64
  have hs2 := hInv.h2 (aux_lshrI hs1)
  let pc' : USize :=
    if Frame.get hi (ss2 w (pcByte + 8) hf2 hz) (by cok hs2.2) hhi ≤ v1
    then (simm w (pcByte + 8) hf2 hz).toUSize else pcByte + 16
  cont pc' (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi) mem

/-- `op=54`: `addM64 + ld1 + jeqI8` (`triAddLdBr`). -/
@[expose, always_inline] public def execSup54 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .addM64 .ld1 .jeqI8 .triAddLdBr)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2 hhi
  have hs2 := hInv.h2 (aux_addM64 hs1)
  have haddr : v1.toUSize.toNat < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq] at hch
    have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
    exact chain_addr1_eq
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm) (hs := hs2.2.1) (hhi' := hhi1))
      (hs2.2.2 hhi1 hs2.2.1)
  let v2 := ld1 mem v1.toUSize haddr
  let pc' : USize :=
    if v2 == (sb2 w (pcByte + 16) hf3 hz).toUInt64 then (simm w (pcByte + 16) hf3 hz).toUSize
    else pcByte + 24
  cont pc'
    (cset2 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz) v1 v2 hs1.1 (by cok hs2.1))
    mem

/-- `op=55`: `movI32 + jmp` (`none`). -/
@[expose, always_inline] public def execSup55 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .movI32 .jmp .none)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  cont (simm w (pcByte + 8) hf2 hz).toUSize
    (Frame.set hi (ss1 w pcByte hf1 hz) (simm w pcByte hf1 hz).toUInt64 hs1 hhi) mem

/-- `op=56`: `cmpIuge32 + jnz` (`pairD1EqS1`, `skipDead = 1`: 0 `Frame.set`, 0 COW!). -/
@[expose, always_inline] public def execSup56 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .cmpIuge32 .jnz .pairD1EqS1)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  if (simm w pcByte hf1 hz).toUInt64 ≤ Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi then
    cont (simm w (pcByte + 8) hf2 hz).toUSize hi mem
  else
    cont (pcByte + 16) hi mem

/-- `op=59`: `st8 + addI32 + jmp` (`none`). -/
@[expose, always_inline] public def execSup59 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .st8 .addI32 .jmp .none)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let vv := Frame.get hi (ss1 w pcByte hf1 hz) hs1.1 hhi
  let addr := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi
  let mem' := st8 mem addr.toUSize vv (hs1.2.2 hhi hs1.2.1) hmem
  have hs2 := hInv.h2 (aux_st8 hs1)
  let v2 := (Frame.get hi (ss2 w (pcByte + 8) hf2 hz) hs2.2 hhi +
    (simm w (pcByte + 8) hf2 hz).toUInt64) &&& 0xffffffff
  cont (simm w (pcByte + 16) hf3 hz).toUSize
    (Frame.set hi (ss1 w (pcByte + 8) hf2 hz) v2 hs2.1 hhi) mem'

/-- `op=60`: `addM64 + ld8 + subb` (`triAddLdSubb`). -/
@[expose, always_inline] public def execSup60 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .addM64 .ld8 .subb .triAddLdSubb)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2 hhi
  have hs2 := hInv.h2 (aux_addM64 hs1)
  have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
  have haddr : v1.toUSize.toNat + 7 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    exact chain_addr_eq
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.1.1.1.symm) (hs := hs2.2.1) (hhi' := hhi1))
      (hs2.2.2 hhi1 hs2.2.1)
  let va := ld8 mem v1.toUSize haddr hmem
  have hs3 := hInv.h3 hhi1 hmem (aux_addM64 hs1) (aux2_ld8 hs2)
  let vb := Frame.get hi (ss4 w (pcByte + 16) hf3 hz) (by cok hs3.2.2.2.1) hhi
  let cin : UInt64 := (decide (Frame.get hi (ss5 w (pcByte + 16) hf3 hz)
    (by cok hs3.2.2.2.2) hhi != 0)).toUInt64
  let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
  cont (pcByte + 24)
    (cset4 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz)
      (ss1 w (pcByte + 16) hf3 hz) (ss2 w (pcByte + 16) hf3 hz)
      v1 va (va - vb - cin) r1 hs1.1 (by cok hs2.1) (by cok hs3.1) (by cok hs3.2.1)) mem

/-- `op=62`: `ld4x + addI64` (`pairD1NeS2`). -/
@[expose, always_inline] public def execSup62 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .ld4x .addI64 .pairD1NeS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let addr := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    (Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2.1 hhi <<< 2) + (simm w pcByte hf1 hz).toUInt64
  let v1 := ld4 mem addr.toUSize (hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
  have hs2 := hInv.h2 (aux_ld4x hs1)
  let v2 := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) (by cok hs2.2) hhi +
    (simm w (pcByte + 8) hf2 hz).toUInt64
  cont (pcByte + 16)
    (cset2 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz)
      v1 v2 hs1.1 (by cok hs2.1)) mem

/-- `op=63`: `ld4x + st4` (`pairD1EqS1NeS2`). -/
@[expose, always_inline] public def execSup63 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .ld4x .st4 .pairD1EqS1NeS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let a1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    (Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2.1 hhi <<< 2) + (simm w pcByte hf1 hz).toUInt64
  let v1 := ld4 mem a1.toUSize (hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
  have hs2 := hInv.h2 (aux_ld4x hs1)
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz) := by cok hs2.2.1
  let a2 := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) ha2Ok hhi
  have haddr2 : a2.toUSize.toNat + 3 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
    exact chain_addr_eq
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) ha2Ok (hs' := hs2.2.1) (hhi' := hhi1))
      (hs2.2.2 hhi1 hs2.2.1)
  cont (pcByte + 16) (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi)
    (st4 mem a2.toUSize v1 haddr2 hmem)

/-- `op=64`: `addM64 + ld4x` (`pairD1EqS3NeS2`). -/
@[expose, always_inline] public def execSup64 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .addM64 .ld4x .pairD1EqS3NeS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2 hhi
  have hs2 := hInv.h2 (aux_addM64 hs1)
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz) := by cok hs2.2.1
  let addr := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) hb2Ok hhi + (v1 <<< 2) +
    (simm w (pcByte + 8) hf2 hz).toUInt64
  have haddr : addr.toUSize.toNat + 3 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
    have h1 := frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hb2Ok
      (hs' := hs2.2.1) (hhi' := hhi1)
    have h2 := frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm)
      (hs := hs2.2.2.1) (hhi' := hhi1)
    exact chain_addr_eq
      (congrArg (fun x => x + (simm w (pcByte + 8) hf2 hz).toUInt64)
        (chain_bin_congr (fun b i => b + (i <<< 2)) h1 h2))
      (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1)
  let v2 := ld4 mem addr.toUSize haddr hmem
  cont (pcByte + 16)
    (cset2 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz)
      v1 v2 hs1.1 (by cok hs2.1)) mem

/-- `op=69`: `ld4 + addI64 + andI32` (`triLdAddAnd`). -/
@[expose, always_inline] public def execSup69 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .ld4 .addI64 .andI32 .triLdAddAnd)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := ld4 mem (Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi).toUSize
    (hs1.2.2 hhi hs1.2.1) hmem
  have hs2 := hInv.h2 (aux_ld4 hs1)
  let v2 := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) (by cok hs2.2) hhi +
    (simm w (pcByte + 8) hf2 hz).toUInt64
  have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hmem (aux_ld4 hs1) (aux2_addI64 hs2)
  let v3 := v1 &&& (simm w (pcByte + 16) hf3 hz).toUInt64
  cont (pcByte + 24)
    (cset3 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz) (ss1 w (pcByte + 16) hf3 hz)
      v1 v2 v3 hs1.1 (by cok hs2.1) (by cok hs3.1)) mem

/-- `op=71`: `shlI32 + ld1x + jeqI8` (`triOpLd1xBr`, `skipDead = 3`: 0 `Frame.set`, 0 COW!). -/
@[expose, always_inline] public def execSup71 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .shlI32 .ld1x .jeqI8 .triOpLd1xBr)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let v1 := (Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi <<< (sb3 w pcByte hf1 hz).toUInt64) &&&
    0xffffffff
  have hs2 := hInv.h2 (aux_shlI32 hs1)
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz) := by cok hs2.2.1
  let addr := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) hb2Ok hhi + v1 +
    (simm w (pcByte + 8) hf2 hz).toUInt64
  have haddr : addr.toUSize.toNat < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
    have h1 := frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) hb2Ok
      (hs' := hs2.2.1) (hhi' := hhi1)
    have h2 := frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm)
      (hs := hs2.2.2.1) (hhi' := hhi1)
    exact chain_addr1_eq
      (congrArg (fun x => x + (simm w (pcByte + 8) hf2 hz).toUInt64)
        (chain_bin_congr (· + ·) h1 h2))
      (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1)
  let v2 := ld1 mem addr.toUSize haddr
  if v2 == (sb2 w (pcByte + 16) hf3 hz).toUInt64 then
    cont (simm w (pcByte + 16) hf3 hz).toUSize hi mem
  else cont (pcByte + 24) hi mem

/-- `op=73`: `addM64 + ld8` (`pairD1EqS2`). -/
@[expose, always_inline] public def execSup73 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .addM64 .ld8 .pairD1EqS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2 hhi
  have hs2 := hInv.h2 (aux_addM64 hs1)
  have haddr : v1.toUSize.toNat + 7 < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
    have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
    exact chain_addr_eq
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.symm) (hs := hs2.2.1) (hhi' := hhi1))
      (hs2.2.2 hhi1 hs2.2.1)
  let v2 := ld8 mem v1.toUSize haddr hmem
  cont (pcByte + 16)
    (cset2 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz)
      v1 v2 hs1.1 (by cok hs2.1)) mem

/-- `op=76`: `ld4x + ld1x + jneI8` (`triOpLd1xBr`). -/
@[expose, always_inline] public def execSup76 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain3Inv w pcByte hi mem .ld4x .ld1x .jneI8 .triOpLd1xBr)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hmem := hp.2.1; have hz := hp.2.2.1
  have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2.1; have hf3 := hp.2.2.2.2.2
  have hs1 := hInv.h1
  let a1 := Frame.get hi (ss2 w pcByte hf1 hz) hs1.2.1 hhi +
    (Frame.get hi (ss3 w pcByte hf1 hz) hs1.2.2.1 hhi <<< 2) + (simm w pcByte hf1 hz).toUInt64
  let v1 := ld4 mem a1.toUSize (hs1.2.2.2 hhi hs1.2.1 hs1.2.2.1) hmem
  have hs2 := hInv.h2 (aux_ld4x hs1)
  have hb2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hf2 hz) := by cok hs2.2.1
  let a2 := Frame.get hi (ss2 w (pcByte + 8) hf2 hz) hb2Ok hhi + v1 +
    (simm w (pcByte + 8) hf2 hz).toUInt64
  have haddr2 : a2.toUSize.toNat < mem.size := by
    have hch := hInv.hch
    simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
    have hhi1 : (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi).size < USize.size := chain_set_lt
    have h1 := frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) hb2Ok
      (hs' := hs2.2.1) (hhi' := hhi1)
    have h2 := frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm)
      (hs := hs2.2.2.1) (hhi' := hhi1)
    exact chain_addr1_eq
      (congrArg (fun x => x + (simm w (pcByte + 8) hf2 hz).toUInt64)
        (chain_bin_congr (· + ·) h1 h2))
      (hs2.2.2.2 hhi1 hs2.2.1 hs2.2.2.1)
  let v2 := ld1 mem a2.toUSize haddr2
  let pc' : USize :=
    if v2 != (sb2 w (pcByte + 16) hf3 hz).toUInt64 then (simm w (pcByte + 16) hf3 hz).toUSize
    else pcByte + 24
  cont pc'
    (cset2 hi hhi (ss1 w pcByte hf1 hz) (ss1 w (pcByte + 8) hf2 hz) v1 v2 hs1.1 (by cok hs2.1))
    mem

/-- `op=79`: `addI32 + jult` (`pairD1EqS1NeS2`). -/
@[expose, always_inline] public def execSup79 {α : Type} (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (hInv : Chain2Inv w pcByte hi mem .addI32 .jult .pairD1EqS1NeS2)
    (cont : USize → ByteArray → ByteArray → α) : α :=
  have hp := hInv.props
  have hhi := hp.1; have hz := hp.2.2.1; have hf1 := hp.2.2.2.1; have hf2 := hp.2.2.2.2
  have hs1 := hInv.h1
  let v1 := (Frame.get hi (ss2 w pcByte hf1 hz) hs1.2 hhi + (simm w pcByte hf1 hz).toUInt64) &&&
    0xffffffff
  have hs2 := hInv.h2 (aux_addI32 hs1)
  let pc' : USize :=
    if v1 < Frame.get hi (ss2 w (pcByte + 8) hf2 hz) (by cok hs2.2) hhi
    then (simm w (pcByte + 8) hf2 hz).toUSize else pcByte + 16
  cont pc' (Frame.set hi (ss1 w pcByte hf1 hz) v1 hs1.1 hhi) mem

end LeanQbe.T.FastInterp
